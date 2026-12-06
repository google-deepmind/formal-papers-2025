module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlong Tang, Guoce Xin, "Meeting a
   Challenge raised by Ekhad and Zeilberger related to Stern's Triangle", arXiv:2506.13375,
   https://arxiv.org/abs/2506.13375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2506_13375.SternTriangle

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Conditional Transfer Matrix Method for Modified Stern Polynomials

Formalization of the conditional transformation matrix method of Tang and Xin for computing
$\omega(n)$, together with $\omega(0), \dots, \omega(20)$, the reduction of $\omega(10000)$, and
boundary sharpness at $n = 1, m = 3$, proved in Lean with standard axioms.

## Main declarations

* `IteratedLaurent2`, `IteratedLaurent3`, `iterVarU`, `iterVarX`, `iterVarV`, `ctV`, `ctX2`,
  `ctU1`, `ctU2`, `ctU3`, `ctX3`, `ctUV`, `ctUVX`: iterated Laurent series rings
  $K(\!(u)\!)(\!(x)\!)(\!(v)\!)$, indeterminates $u, x, v$, and $K$-linear constant-term maps.
* `inv_one_sub_iterVarX_div_iterVarU`, `inv_one_sub_iterVarV_div_iterVarX`,
  `ctU3_iterVarU_zpow_mul_inv`, `ctV_iterVarV_zpow_mul_inv`, `substUX`, `ctU3_mul_inv_eq_substUX`,
  `ctV_mul_inv_eq_sum_support`: geometric series kernels and constant-term substitution identities.
* `auxKPoly`, `diagProduct_auxKPoly`, `auxKUX`, `auxKInvVX`, `omegaSeq_eq_ctUVX`: auxiliary
  product $K_n(u, x)$, diagonal specialization $K_n(x, x) = G_n(x)$, and $\mathrm{CT}$ formula.
* `phiState`, `transferMatrixA`, `ctUVX_phiState_add`, `constTerm_psiState_add`,
  `constTerm_psiState_ne_at_boundary`, `omegaSeq_10000_eq_constTerm_transferMatrixB`,
  `omegaInitialTable`, `omegaSeq_eq_omegaInitialTable`: conditional transfer matrix recurrences,
  boundary sharpness, $\omega(10000)$ reduction, and $\omega(0), \dots, \omega(20)$.

## Source correspondence

* Section 1 (`stern_s_triangle6.tex`, lines 145-151): `omegaInitialTable`,
  `omegaSeq_eq_omegaInitialTable`.
* Section 3 (`stern_s_triangle6.tex`, lines 243-287, Lemmas 3.1-3.2): `IteratedLaurent2`,
  `IteratedLaurent3`, `iterVarU`, `iterVarX`, `iterVarV`, `ctV`..`ctUVX`,
  `inv_one_sub_iterVarX_div_iterVarU`, `inv_one_sub_iterVarV_div_iterVarX`,
  `ctU3_iterVarU_zpow_mul_inv`, `ctV_iterVarV_zpow_mul_inv`, `substUX`, `ctU3_mul_inv_eq_substUX`,
  `ctU3_sum_range_mul_inv`, `ctU3_powerSeries_mul_inv`, `ctV_mul_inv_eq_sum_support`,
  `ctV_sum_range_mul_inv`, `auxKPoly`, `diagProduct_auxKPoly`, `auxKUX`, `auxKInvVX`,
  `omegaSeq_eq_ctUVX`.
* Section 3 (`stern_s_triangle6.tex`, lines 289-374, Proposition 3.3 and Theorem 3.4):
  `phiState`, `transferMatrixA`, `ctUVX_phiState_add`, `ctUVX_phiState_add_real`,
  `ctUV_phiState`, `ctUV_transferMatrixA_pow_mulVec_phiState`, `constTerm_psiState_add`,
  `constTerm_psiState_ne_at_boundary`, `omegaSeq_10000_eq_constTerm_psiState`,
  `omegaSeq_10000_eq_constTerm_transferMatrixB`.

-/

public section

namespace Papers.arxiv_2506_13375

open scoped Matrix
open PaperLib

/-! ### Iterated formal Laurent series $K(\!(u)\!)(\!(x)\!)(\!(v)\!)$ and coordinate variables -/

/-- Two-variable iterated formal Laurent series ring $K(\!(u)\!)(\!(x)\!)$. -/
abbrev IteratedLaurent2 (K : Type*) [Zero K] := LaurentSeries (LaurentSeries K)
/-- Three-variable iterated formal Laurent series ring $K(\!(u)\!)(\!(x)\!)(\!(v)\!)$. -/
abbrev IteratedLaurent3 (K : Type*) [Zero K] := LaurentSeries (IteratedLaurent2 K)
/-- Scoped field instance shortcut for $K(\!(u)\!)(\!(x)\!)$ over a field $K$. -/
noncomputable scoped instance instFieldIteratedLaurent2 {K : Type*} [Field K] :
    Field (IteratedLaurent2 K) := HahnSeries.instField
/-- Scoped field instance shortcut for $K(\!(u)\!)(\!(x)\!)(\!(v)\!)$ over a field $K$. -/
noncomputable scoped instance instFieldIteratedLaurent3 {K : Type*} [Field K] :
    Field (IteratedLaurent3 K) := HahnSeries.instField
/-- Innermost coordinate indeterminate $u \in K(\!(u)\!)(\!(x)\!)(\!(v)\!)$. -/
noncomputable def iterVarU (K : Type*) [Zero K] [One K] : IteratedLaurent3 K :=
  HahnSeries.single 0 (HahnSeries.single 0 (HahnSeries.single 1 1))
/-- Middle coordinate indeterminate $x \in K(\!(u)\!)(\!(x)\!)(\!(v)\!)$. -/
noncomputable def iterVarX (K : Type*) [Zero K] [One K] : IteratedLaurent3 K :=
  HahnSeries.single 0 (HahnSeries.single 1 1)
/-- Outermost coordinate indeterminate $v \in K(\!(u)\!)(\!(x)\!)(\!(v)\!)$. -/
noncomputable def iterVarV (K : Type*) [Zero K] [One K] : IteratedLaurent3 K :=
  HahnSeries.single 1 1
/-- Definitional unfolding of `iterVarU`. -/
theorem iterVarU_def (K : Type*) [Zero K] [One K] :
    iterVarU K = HahnSeries.single 0 (HahnSeries.single 0 (HahnSeries.single 1 1)) := by rfl
/-- Definitional unfolding of `iterVarX`. -/
theorem iterVarX_def (K : Type*) [Zero K] [One K] :
    iterVarX K = HahnSeries.single 0 (HahnSeries.single 1 1) := by rfl
/-- Definitional unfolding of `iterVarV`. -/
theorem iterVarV_def (K : Type*) [Zero K] [One K] : iterVarV K = HahnSeries.single 1 1 := by rfl
private theorem iterVarU_eq_C (K : Type*) [Semiring K] :
    iterVarU K = HahnSeries.C (HahnSeries.C (HahnSeries.single 1 1)) := by
  simp [iterVarU_def, HahnSeries.C_apply]
private theorem iterVarX_eq_C (K : Type*) [Semiring K] :
    iterVarX K = HahnSeries.C (HahnSeries.single 1 1) := by simp [iterVarX_def, HahnSeries.C_apply]
/-- Over any nontrivial semiring $K$, the coordinate variable $u$ is nonzero. -/
theorem iterVarU_ne_zero (K : Type*) [Semiring K] [Nontrivial K] : iterVarU K ≠ 0 :=
  HahnSeries.single_ne_zero (HahnSeries.single_ne_zero (HahnSeries.single_ne_zero one_ne_zero))
/-- Over any nontrivial semiring $K$, the coordinate variable $x$ is nonzero. -/
theorem iterVarX_ne_zero (K : Type*) [Semiring K] [Nontrivial K] : iterVarX K ≠ 0 :=
  HahnSeries.single_ne_zero (HahnSeries.single_ne_zero one_ne_zero)
/-- Over any nontrivial semiring $K$, the coordinate variable $v$ is nonzero. -/
theorem iterVarV_ne_zero (K : Type*) [Semiring K] [Nontrivial K] :
    iterVarV K ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
/-- The coordinate variable $u$ is a unit in `IteratedLaurent3 K`. -/
@[simp] theorem isUnit_iterVarU (K : Type*) [Semiring K] : IsUnit (iterVarU K) := ⟨⟨iterVarU K,
  HahnSeries.single 0 (HahnSeries.single 0 (HahnSeries.single (-1 : ℤ) 1)),
  by simp [iterVarU_def], by simp [iterVarU_def]⟩, rfl⟩
/-- The coordinate variable $x$ is a unit in `IteratedLaurent3 K`. -/
@[simp] theorem isUnit_iterVarX (K : Type*) [Semiring K] : IsUnit (iterVarX K) := ⟨⟨iterVarX K,
  HahnSeries.single 0 (HahnSeries.single (-1 : ℤ) 1),
  by simp [iterVarX_def], by simp [iterVarX_def]⟩, rfl⟩
/-- The coordinate variable $v$ is a unit in `IteratedLaurent3 K`. -/
@[simp] theorem isUnit_iterVarV (K : Type*) [Semiring K] : IsUnit (iterVarV K) := ⟨⟨iterVarV K,
  HahnSeries.single (-1 : ℤ) 1, by simp [iterVarV_def], by simp [iterVarV_def]⟩, rfl⟩
/-- Explicit representation of $u^k$ in `IteratedLaurent3 K` over a field $K$. -/
@[simp, grind =] theorem iterVarU_zpow (K : Type*) [Field K] (k : ℤ) :
    iterVarU K ^ k = HahnSeries.C (HahnSeries.C (HahnSeries.single k 1)) := by
  rw [iterVarU_eq_C, ← map_zpow₀, ← map_zpow₀, ← RatFunc.single_zpow]
/-- Explicit representation of $x^k$ in `IteratedLaurent3 K` over a field $K$. -/
@[simp, grind =] theorem iterVarX_zpow (K : Type*) [Field K] (k : ℤ) :
    iterVarX K ^ k = HahnSeries.C (HahnSeries.single k 1) := by
  rw [iterVarX_eq_C, ← map_zpow₀, ← RatFunc.single_zpow]
/-- Explicit representation of $v^k$ in `IteratedLaurent3 K` over a field $K$. -/
@[simp, grind =] theorem iterVarV_zpow (K : Type*) [Field K] (k : ℤ) :
    iterVarV K ^ k = HahnSeries.single k 1 := (RatFunc.single_zpow k).symm
/-- Explicit representation of $u^{-1}$ in `IteratedLaurent3 K` over a field $K$. -/
theorem iterVarU_inv (K : Type*) [Field K] : (iterVarU K)⁻¹ =
    HahnSeries.C (HahnSeries.C (HahnSeries.single (-1) 1)) := by simpa using iterVarU_zpow K (-1)
/-- Explicit representation of $x^{-1}$ in `IteratedLaurent3 K` over a field $K$. -/
theorem iterVarX_inv (K : Type*) [Field K] :
    (iterVarX K)⁻¹ = HahnSeries.C (HahnSeries.single (-1) 1) := by simpa using iterVarX_zpow K (-1)
/-- Explicit representation of $v^{-1}$ in `IteratedLaurent3 K` over a field $K$. -/
theorem iterVarV_inv (K : Type*) [Field K] :
    (iterVarV K)⁻¹ = HahnSeries.single (-1) 1 := by simpa using iterVarV_zpow K (-1)

/-! ### Constant-term $K$-linear operators and six-way commutativity -/

private noncomputable def mapLaurentLinear {K U V : Type*} [Semiring K]
    [AddCommMonoid U] [AddCommMonoid V] [Module K U] [Module K V]
    (g : U →ₗ[K] V) : LaurentSeries U →ₗ[K] LaurentSeries V where
  toFun f := f.map g; map_add' _ _ := HahnSeries.map_add g.toAddMonoidHom
  map_smul' _ _ := HahnSeries.map_smul g
/-- Outer constant-term $K$-linear operator $\mathrm{CT}_v$. -/
noncomputable def ctV (K : Type*) [Semiring K] : IteratedLaurent3 K →ₗ[K] IteratedLaurent2 K :=
  HahnSeries.coeff.linearMap 0
/-- Outer constant-term $K$-linear operator on `IteratedLaurent2 K`. -/
noncomputable def ctX2 (K : Type*) [Semiring K] : IteratedLaurent2 K →ₗ[K] LaurentSeries K :=
  HahnSeries.coeff.linearMap 0
/-- Constant-term $K$-linear operator on univariate formal Laurent series. -/
noncomputable def ctU1 (K : Type*) [Semiring K] : LaurentSeries K →ₗ[K] K :=
  HahnSeries.coeff.linearMap 0
/-- Inner constant-term $K$-linear operator on `IteratedLaurent2 K`. -/
noncomputable def ctU2 (K : Type*) [Semiring K] : IteratedLaurent2 K →ₗ[K] LaurentSeries K :=
  mapLaurentLinear (ctU1 K)
/-- Innermost constant-term $K$-linear operator $\mathrm{CT}_u$. -/
noncomputable def ctU3 (K : Type*) [Semiring K] : IteratedLaurent3 K →ₗ[K] IteratedLaurent2 K :=
  mapLaurentLinear (ctU2 K)
/-- Middle constant-term $K$-linear operator $\mathrm{CT}_x$. -/
noncomputable def ctX3 (K : Type*) [Semiring K] : IteratedLaurent3 K →ₗ[K] IteratedLaurent2 K :=
  mapLaurentLinear (ctX2 K)
/-- Joint $(u, v)$-constant-term $K$-linear operator $\mathrm{CT}_{u, v}$. -/
noncomputable def ctUV (K : Type*) [Semiring K] : IteratedLaurent3 K →ₗ[K] LaurentSeries K :=
  (ctU2 K).comp (ctV K)
/-- Triple constant-term $K$-linear operator $\mathrm{CT}_{u, v, x}$. -/
noncomputable def ctUVX (K : Type*) [Semiring K] : IteratedLaurent3 K →ₗ[K] K where
  toFun f := ((f.coeff 0).coeff 0).coeff 0; map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Definitional unfolding of `ctV`. -/
theorem ctV_def (K : Type*) [Semiring K] : ctV K = HahnSeries.coeff.linearMap 0 := by rfl
/-- Definitional unfolding of `ctX2`. -/
theorem ctX2_def (K : Type*) [Semiring K] : ctX2 K = HahnSeries.coeff.linearMap 0 := by rfl
/-- Definitional unfolding of `ctU1`. -/
theorem ctU1_def (K : Type*) [Semiring K] : ctU1 K = HahnSeries.coeff.linearMap 0 := by rfl
/-- Definitional unfolding of `ctU2` via `HahnSeries.map`. -/
theorem ctU2_def (K : Type*) [Semiring K] (f : IteratedLaurent2 K) :
    ctU2 K f = f.map (ctU1 K) := by rfl
/-- Definitional unfolding of `ctU3` via `HahnSeries.map`. -/
theorem ctU3_def (K : Type*) [Semiring K] (f : IteratedLaurent3 K) :
    ctU3 K f = f.map (ctU2 K) := by rfl
/-- Definitional unfolding of `ctX3` via `HahnSeries.map`. -/
theorem ctX3_def (K : Type*) [Semiring K] (f : IteratedLaurent3 K) :
    ctX3 K f = f.map (ctX2 K) := by rfl
/-- Definitional unfolding of `ctUV`. -/
theorem ctUV_def (K : Type*) [Semiring K] : ctUV K = (ctU2 K).comp (ctV K) := by rfl
/-- Definitional unfolding of `ctUVX`. -/
theorem ctUVX_def (K : Type*) [Semiring K] (f : IteratedLaurent3 K) :
    ctUVX K f = ((f.coeff 0).coeff 0).coeff 0 := by rfl
/-- Evaluation of `ctV` extracts `f.coeff 0`. -/
@[simp, grind =] theorem ctV_apply {K : Type*} [Semiring K] (f : IteratedLaurent3 K) :
    ctV K f = f.coeff 0 := by rfl
/-- Evaluation of `ctX2` extracts `f.coeff 0`. -/
@[simp, grind =] theorem ctX2_apply {K : Type*} [Semiring K] (f : IteratedLaurent2 K) :
    ctX2 K f = f.coeff 0 := by rfl
/-- Evaluation of `ctU1` extracts `f.coeff 0`. -/
@[simp, grind =] theorem ctU1_apply {K : Type*} [Semiring K] (f : LaurentSeries K) :
    ctU1 K f = f.coeff 0 := by rfl
/-- Coefficientwise evaluation of `ctU2`. -/
@[simp, grind =] theorem coeff_ctU2 {K : Type*} [Semiring K] (f : IteratedLaurent2 K) (m : ℤ) :
    (ctU2 K f).coeff m = (f.coeff m).coeff 0 := by rfl
/-- Coefficientwise evaluation of `ctU3`. -/
@[simp, grind =] theorem coeff_ctU3 {K : Type*} [Semiring K] (f : IteratedLaurent3 K) (c : ℤ) :
    (ctU3 K f).coeff c = ctU2 K (f.coeff c) := by rfl
/-- Coefficientwise evaluation of `ctX3`. -/
@[simp, grind =] theorem coeff_ctX3 {K : Type*} [Semiring K] (f : IteratedLaurent3 K) (c : ℤ) :
    (ctX3 K f).coeff c = (f.coeff c).coeff 0 := by rfl
/-- Coefficientwise evaluation of `ctUV`. -/
@[simp, grind =] theorem coeff_ctUV {K : Type*} [Semiring K] (f : IteratedLaurent3 K) (m : ℤ) :
    (ctUV K f).coeff m = ((f.coeff 0).coeff m).coeff 0 := by rfl
/-- Evaluation of `ctUVX` extracts `((f.coeff 0).coeff 0).coeff 0`. -/
@[simp, grind =] theorem ctUVX_apply {K : Type*} [Semiring K] (f : IteratedLaurent3 K) :
    ctUVX K f = ((f.coeff 0).coeff 0).coeff 0 := by rfl
/-- Pointwise decomposition $\mathrm{CT}_{u, v, x}(f) = \mathrm{CT}_x(\mathrm{CT}_{u, v}(f))$. -/
theorem ctUVX_eq_ctU1_ctUV {K : Type*} [Semiring K] (f : IteratedLaurent3 K) :
    ctUVX K f = ctU1 K (ctUV K f) := by rfl
/-- Commutativity of inner and outer constant-term extraction on `IteratedLaurent2 K`. -/
theorem ctU1_comp_ctX2_eq_ctU1_comp_ctU2 (K : Type*) [Semiring K] :
    (ctU1 K).comp (ctX2 K) = (ctU1 K).comp (ctU2 K) := by ext f; rfl
/-- Commutativity $\mathrm{CT}_u \circ \mathrm{CT}_v = \mathrm{CT}_v \circ \mathrm{CT}_u$. -/
theorem ctU2_comp_ctV_eq_ctX2_comp_ctU3 (K : Type*) [Semiring K] :
    (ctU2 K).comp (ctV K) = (ctX2 K).comp (ctU3 K) := by ext f m; rfl
/-- Commutativity $\mathrm{CT}_x \circ \mathrm{CT}_v = \mathrm{CT}_v \circ \mathrm{CT}_x$. -/
theorem ctX2_comp_ctV_eq_ctX2_comp_ctX3 (K : Type*) [Semiring K] :
    (ctX2 K).comp (ctV K) = (ctX2 K).comp (ctX3 K) := by ext f i; rfl
/-- Commutativity $\mathrm{CT}_u \circ \mathrm{CT}_x = \mathrm{CT}_x \circ \mathrm{CT}_u$. -/
theorem ctU2_comp_ctX3_eq_ctU2_comp_ctU3 (K : Type*) [Semiring K] :
    (ctU2 K).comp (ctX3 K) = (ctU2 K).comp (ctU3 K) := by ext f c; rfl
/-- Decomposition $\mathrm{CT}_{u, v, x} = \mathrm{CT}_x \circ \mathrm{CT}_{u, v}$. -/
theorem ctU1_comp_ctUV (K : Type*) [Semiring K] : (ctU1 K).comp (ctUV K) = ctUVX K := by ext f; rfl
/-- Triple constant-term ordering $(v, x, u)$ equals `ctUVX`. -/
theorem ctU1_comp_ctX2_comp_ctV (K : Type*) [Semiring K] :
    (ctU1 K).comp ((ctX2 K).comp (ctV K)) = ctUVX K := by ext f; rfl
/-- Triple constant-term ordering $(v, u, x)$ equals `ctUVX`. -/
theorem ctU1_comp_ctU2_comp_ctV (K : Type*) [Semiring K] :
    (ctU1 K).comp ((ctU2 K).comp (ctV K)) = ctUVX K := by ext f; rfl
/-- Triple constant-term ordering $(x, v, u)$ equals `ctUVX`. -/
theorem ctU1_comp_ctX2_comp_ctX3 (K : Type*) [Semiring K] :
    (ctU1 K).comp ((ctX2 K).comp (ctX3 K)) = ctUVX K := by ext f; rfl
/-- Triple constant-term ordering $(x, u, v)$ equals `ctUVX`. -/
theorem ctU1_comp_ctU2_comp_ctX3 (K : Type*) [Semiring K] :
    (ctU1 K).comp ((ctU2 K).comp (ctX3 K)) = ctUVX K := by ext f; rfl
/-- Triple constant-term ordering $(u, v, x)$ equals `ctUVX`. -/
theorem ctU1_comp_ctX2_comp_ctU3 (K : Type*) [Semiring K] :
    (ctU1 K).comp ((ctX2 K).comp (ctU3 K)) = ctUVX K := by ext f; rfl
/-- Triple constant-term ordering $(u, x, v)$ equals `ctUVX`. -/
theorem ctU1_comp_ctU2_comp_ctU3 (K : Type*) [Semiring K] :
    (ctU1 K).comp ((ctU2 K).comp (ctU3 K)) = ctUVX K := by ext f; rfl

/-! ### Geometric series expansions and substitution kernels (Section 3, Lemma 3.1) -/

private theorem one_sub_C_mul_X_mul_geom {R : Type*} [CommRing R] (r : R) :
    (1 - PowerSeries.C r * PowerSeries.X) * PowerSeries.mk (fun i ↦ r ^ i) = 1 := by
  ext n; cases n with
  | zero => simp
  | succ n =>
    rw [sub_mul, map_sub, one_mul, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ', sub_self, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)]
private theorem one_sub_single_one_mul_ofPowerSeries {S : Type*} [CommRing S] :
    (1 - HahnSeries.single (1 : ℤ) (HahnSeries.single (-1 : ℤ) (1 : S)) :
        LaurentSeries (LaurentSeries S)) * HahnSeries.ofPowerSeries ℤ (LaurentSeries S)
        (PowerSeries.mk fun i ↦ HahnSeries.single (-(i : ℤ)) (1 : S)) = 1 := by
  set r : LaurentSeries S := HahnSeries.single (-1 : ℤ) (1 : S)
  have hpow : (fun i : ℕ ↦ HahnSeries.single (-(i : ℤ)) (1 : S)) = fun i ↦ r ^ i := by
    ext i; dsimp [r]; rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow]; simp
  have h1 : (1 - HahnSeries.single (1 : ℤ) r : LaurentSeries (LaurentSeries S)) =
      HahnSeries.ofPowerSeries ℤ (LaurentSeries S) (1 - PowerSeries.C r * PowerSeries.X) := by
    simp [HahnSeries.C_apply]
  rw [hpow, h1, ← map_mul, one_sub_C_mul_X_mul_geom, map_one]
/-- Geometric series expansion $(1 - x/u)^{-1} = \sum_{i \ge 0} (x/u)^i$ in `IteratedLaurent3 K`. -/
theorem inv_one_sub_iterVarX_div_iterVarU (K : Type*) [Field K] : (1 - iterVarX K / iterVarU K)⁻¹ =
    HahnSeries.C (HahnSeries.ofPowerSeries ℤ (LaurentSeries K)
      (PowerSeries.mk fun i ↦ HahnSeries.single (-(i : ℤ)) (1 : K))) := by
  apply inv_eq_of_mul_eq_one_right
  have hdiv : iterVarX K / iterVarU K =
      HahnSeries.C (HahnSeries.single (1 : ℤ) (HahnSeries.single (-1 : ℤ) (1 : K))) := by
    rw [iterVarX_def, iterVarU_def]; simp [HahnSeries.C_apply]
  rw [hdiv, ← map_one HahnSeries.C, ← map_sub, ← map_mul, one_sub_single_one_mul_ofPowerSeries,
    map_one]
/-- Geometric series expansion $(1 - v/x)^{-1} = \sum_{i \ge 0} (v/x)^i$ in `IteratedLaurent3 K`. -/
theorem inv_one_sub_iterVarV_div_iterVarX (K : Type*) [Field K] : (1 - iterVarV K / iterVarX K)⁻¹ =
    HahnSeries.ofPowerSeries ℤ (IteratedLaurent2 K)
      (PowerSeries.mk fun i ↦ HahnSeries.single (-(i : ℤ)) (1 : LaurentSeries K)) := by
  apply inv_eq_of_mul_eq_one_right
  have hdiv : iterVarV K / iterVarX K =
      HahnSeries.single (1 : ℤ) (HahnSeries.single (-1 : ℤ) (1 : LaurentSeries K)) := by
    rw [iterVarV_def, iterVarX_def]; simp
  rw [hdiv, one_sub_single_one_mul_ofPowerSeries]
private theorem coeff_ofPowerSeries_neg_single {S : Type*} [Semiring S] (m : ℤ) :
    (HahnSeries.ofPowerSeries ℤ (LaurentSeries S)
        (PowerSeries.mk fun i ↦ HahnSeries.single (-(i : ℤ)) (1 : S))).coeff m =
      if 0 ≤ m then HahnSeries.single (-m) (1 : S) else 0 := by
  rw [PowerSeries.coeff_coe]
  by_cases hm : 0 ≤ m
  · rw [ite_eq_right (not_lt.mpr hm), ite_eq_left hm, PowerSeries.coeff_mk,
      Int.natAbs_of_nonneg hm]
  · rw [ite_eq_left (not_le.mp hm), ite_eq_right hm]
/-- Kernel $\mathrm{CT}_u [u^k (1 - x/u)^{-1}] = x^k$ ($k \ge 0$) or $0$ ($k < 0$). -/
theorem ctU3_iterVarU_zpow_mul_inv (K : Type*) [Field K] (k : ℤ) :
    ctU3 K (iterVarU K ^ k * (1 - iterVarX K / iterVarU K)⁻¹) =
      if 0 ≤ k then HahnSeries.C (HahnSeries.single k 1) else 0 := by
  rw [iterVarU_zpow, inv_one_sub_iterVarX_div_iterVarU, ← map_mul]
  ext c m; rw [coeff_ctU3, coeff_ctU2]
  by_cases hc : c = 0
  · subst hc
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_single_zero_mul,
      coeff_ofPowerSeries_neg_single]
    by_cases hm : 0 ≤ m
    · rw [ite_eq_left hm, HahnSeries.single_mul_single, one_mul, HahnSeries.coeff_single]
      by_cases hk : 0 ≤ k
      · rw [ite_eq_left hk, HahnSeries.coeff_single_same, HahnSeries.coeff_single]
        by_cases hmk : m = k
        · subst hmk; simp
        · rw [ite_eq_right (by omega), ite_eq_right hmk]
      · rw [ite_eq_right hk, HahnSeries.coeff_zero, HahnSeries.coeff_zero]
        exact ite_eq_right (by omega)
    · rw [ite_eq_right hm, mul_zero, HahnSeries.coeff_zero]
      by_cases hk : 0 ≤ k
      · rw [ite_eq_left hk, HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne (by omega)]
      · simp [hk]
  · by_cases hk : 0 ≤ k <;> simp [HahnSeries.C_apply, hc, hk]
/-- Kernel $\mathrm{CT}_v [v^k (1 - v/x)^{-1}] = x^k$ ($k \le 0$) or $0$ ($k > 0$). -/
theorem ctV_iterVarV_zpow_mul_inv (K : Type*) [Field K] (k : ℤ) :
    ctV K (iterVarV K ^ k * (1 - iterVarV K / iterVarX K)⁻¹) =
      if k ≤ 0 then HahnSeries.single k 1 else 0 := by
  rw [iterVarV_zpow, inv_one_sub_iterVarV_div_iterVarX, ctV_apply, HahnSeries.coeff_single_mul,
    one_mul, zero_sub, coeff_ofPowerSeries_neg_single, neg_neg]
  by_cases hk : k ≤ 0
  · rw [ite_eq_left (neg_nonneg.mpr hk), ite_eq_left hk]
  · rw [ite_eq_right (fun h ↦ hk (neg_nonneg.mp h)), ite_eq_right hk]
/-- Diagonal substitution $u \mapsto x$ sending $Q \in K(\!(u)\!)(\!(x)\!)$ to $K(\!(x)\!)$. -/
noncomputable def substUX2 (K : Type*) [AddCommMonoid K] (Q : IteratedLaurent2 K) :
    LaurentSeries K := by classical
  exact if h : BddBelow (Function.support fun n : ℤ ↦ ∑ᶠ m : ℤ, (Q.coeff m).coeff (n - m)) then
    HahnSeries.ofSuppBddBelow (fun n : ℤ ↦ ∑ᶠ m : ℤ, (Q.coeff m).coeff (n - m)) h else 0
/-- Definitional unfolding of `substUX2`. -/
theorem substUX2_def (K : Type*) [AddCommMonoid K] (Q : IteratedLaurent2 K) : substUX2 K Q = (by
    classical exact if h :
        BddBelow (Function.support fun n : ℤ ↦ ∑ᶠ m : ℤ, (Q.coeff m).coeff (n - m)) then
      HahnSeries.ofSuppBddBelow (fun n : ℤ ↦ ∑ᶠ m : ℤ, (Q.coeff m).coeff (n - m)) h else 0) := by
  rfl
/-- Zero preservation of `substUX2`. -/
@[simp] theorem substUX2_zero (K : Type*) [AddCommMonoid K] : substUX2 K 0 = 0 := by
  classical ext n; rw [substUX2_def]; split_ifs <;> simp
/-- Fiberwise substitution $u \mapsto x$ from $K(\!(u)\!)(\!(x)\!)(\!(v)\!)$. -/
noncomputable def substUX (K : Type*) [Semiring K] (P : IteratedLaurent3 K) : IteratedLaurent2 K :=
  P.map (ZeroHom.mk (substUX2 K) (substUX2_zero K))
/-- Definitional unfolding of `substUX`. -/
theorem substUX_def (K : Type*) [Semiring K] (P : IteratedLaurent3 K) :
    substUX K P = P.map (ZeroHom.mk (substUX2 K) (substUX2_zero K)) := by rfl
private theorem substUX2_coeff_of_nonneg {K : Type*} [Semiring K] (Q : IteratedLaurent2 K)
    (hQ : ∀ m i : ℤ, i < 0 → (Q.coeff m).coeff i = 0) (n : ℤ) :
    (substUX2 K Q).coeff n = ∑ m ∈ Finset.Icc Q.order n, (Q.coeff m).coeff (n - m) := by classical
  have hsum_eq : ∀ r : ℤ, (∑ᶠ m : ℤ, (Q.coeff m).coeff (r - m)) =
      ∑ m ∈ Finset.Icc Q.order r, (Q.coeff m).coeff (r - m) := fun r ↦ by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc Q.order r)]
    intro m hm; rw [Function.mem_support] at hm; rw [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨by by_contra hlt; exact hm (by
        rw [HahnSeries.coeff_eq_zero_of_lt_order (not_le.mp hlt), HahnSeries.coeff_zero]),
      by by_contra hgt; exact hm (hQ m (r - m) (by omega))⟩
  have hbdd : BddBelow (Function.support fun r : ℤ ↦ ∑ᶠ m : ℤ, (Q.coeff m).coeff (r - m)) := by
    refine ⟨Q.order, fun r hr ↦ ?_⟩; rw [Function.mem_support, hsum_eq r] at hr; by_contra hlt
    exact hr (Finset.sum_eq_zero fun m hm ↦ absurd (Finset.mem_Icc.mp hm).1 (by
      have := (Finset.mem_Icc.mp hm).2; omega))
  rw [substUX2_def, dite_eq_left hbdd, HahnSeries.ofSuppBddBelow_coeff, hsum_eq n]
/-- Coefficient formula for `substUX` on series without negative powers of $u$. -/
theorem coeff_substUX_of_neg_eq_zero {K : Type*} [Semiring K] {P : IteratedLaurent3 K}
    (hP : ∀ c m i : ℤ, i < 0 → ((P.coeff c).coeff m).coeff i = 0) (c n : ℤ) :
    ((substUX K P).coeff c).coeff n =
      ∑ m ∈ Finset.Icc (P.coeff c).order n, ((P.coeff c).coeff m).coeff (n - m) := by
  rw [substUX_def, HahnSeries.map_coeff]; exact substUX2_coeff_of_nonneg (P.coeff c) (hP c) n
/-- Constant-term identity $\mathrm{CT}_u [P (1 - x/u)^{-1}] = P|_{u=x}$ for $u$-nonnegative $P$. -/
theorem ctU3_mul_inv_eq_substUX {K : Type*} [Field K] {P : IteratedLaurent3 K}
    (hP : ∀ c m i : ℤ, i < 0 → ((P.coeff c).coeff m).coeff i = 0) :
    ctU3 K (P * (1 - iterVarX K / iterVarU K)⁻¹) = substUX K P := by
  ext c n; rw [coeff_substUX_of_neg_eq_zero hP c n, inv_one_sub_iterVarX_div_iterVarU, coeff_ctU3,
    coeff_ctU2, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero]
  set Q := P.coeff c
  set G := HahnSeries.ofPowerSeries ℤ (LaurentSeries K)
    (PowerSeries.mk fun i ↦ HahnSeries.single (-(i : ℤ)) (1 : K))
  rw [HahnSeries.coeff_mul, HahnSeries.coeff_sum]
  have hterm : ∀ pq ∈ Finset.antidiagonal Q.isPWO_support G.isPWO_support n,
      (Q.coeff pq.1 * G.coeff pq.2).coeff 0 = (Q.coeff pq.1).coeff (n - pq.1) := by
    rintro ⟨m, j⟩ hmj; obtain ⟨_, hjG, hsum⟩ := Finset.mem_antidiagonal.mp hmj
    have hG_m := coeff_ofPowerSeries_neg_single (S := K) j
    have hj_nonneg : 0 ≤ j := by by_contra hlt; exact hjG (by rw [hG_m, ite_eq_right hlt])
    rw [hG_m, ite_eq_left hj_nonneg, HahnSeries.coeff_mul_single, mul_one, zero_sub, neg_neg,
      show j = n - m by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun pq : ℤ × ℤ ↦
    (Q.coeff pq.1).coeff (n - pq.1)) (g := fun m ↦ (m, n - m)) (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
  refine Finset.sum_subset (fun ⟨m, j⟩ hpq ↦ ?_) (fun pq hpq hnot ↦ ?_)
  · obtain ⟨hmQ, hjG, hsum⟩ := Finset.mem_antidiagonal.mp hpq
    have hG_m := coeff_ofPowerSeries_neg_single (S := K) j
    have hj_nonneg : 0 ≤ j := by by_contra hlt; exact hjG (by rw [hG_m, ite_eq_right hlt])
    exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr
      ⟨HahnSeries.order_le_of_coeff_ne_zero hmQ, by omega⟩, Prod.ext rfl (by omega)⟩
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hpq
    have hm_le : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hG_ne : G.coeff (n - m) ≠ 0 := by
      rw [coeff_ofPowerSeries_neg_single, ite_eq_left (by omega)]
      exact HahnSeries.single_ne_zero one_ne_zero
    have hQ_zero : Q.coeff m = 0 := by
      by_contra hne; exact hnot (Finset.mem_antidiagonal.mpr ⟨hne, hG_ne, by omega⟩)
    change (Q.coeff m).coeff (n - m) = 0; rw [hQ_zero, HahnSeries.coeff_zero]
/-- Embedding $K(\!(x)\!) \hookrightarrow K(\!(u)\!)(\!(x)\!)$ of $u$-constant series. -/
noncomputable def embedUFree2 (K : Type*) [Semiring K] :
    LaurentSeries K →+* IteratedLaurent2 K where
  toFun g := g.map (HahnSeries.C : K →+* LaurentSeries K).toNonUnitalRingHom
  map_one' := by
    ext m n
    have h1 : (HahnSeries.C : K →+* LaurentSeries K).toNonUnitalRingHom 1 = 1 :=
      map_one (HahnSeries.C : K →+* LaurentSeries K)
    by_cases hm : m = 0 <;> simp [hm, h1]
  map_mul' _ _ := HahnSeries.map_mul (HahnSeries.C : K →+* LaurentSeries K).toNonUnitalRingHom
  map_zero' := by ext m; simp
  map_add' _ _ := by ext m; simp
/-- Embedding $K(\!(x)\!)(\!(v)\!) \hookrightarrow K(\!(u)\!)(\!(x)\!)(\!(v)\!)$ ($u$-free). -/
noncomputable def embedUFree3 (K : Type*) [Semiring K] :
    IteratedLaurent2 K →+* IteratedLaurent3 K where
  toFun h := h.map (embedUFree2 K).toNonUnitalRingHom
  map_one' := by
    ext c m n
    have h1 : (embedUFree2 K).toNonUnitalRingHom 1 = 1 := map_one (embedUFree2 K)
    by_cases hc : c = 0 <;> simp [hc, h1]
  map_mul' _ _ := HahnSeries.map_mul (embedUFree2 K).toNonUnitalRingHom
  map_zero' := by ext c; simp
  map_add' _ _ := by ext c; simp
/-- Definitional unfolding of `embedUFree2`. -/
theorem embedUFree2_def (K : Type*) [Semiring K] (g : LaurentSeries K) :
    embedUFree2 K g = g.map (HahnSeries.C : K →+* LaurentSeries K).toNonUnitalRingHom := by rfl
/-- Definitional unfolding of `embedUFree3`. -/
theorem embedUFree3_def (K : Type*) [Semiring K] (h : IteratedLaurent2 K) :
    embedUFree3 K h = h.map (embedUFree2 K).toNonUnitalRingHom := by rfl
private theorem ctU2_embedUFree2_mul {K : Type*} [Semiring K]
    (g : LaurentSeries K) (Q : IteratedLaurent2 K) :
    ctU2 K (embedUFree2 K g * Q) = g * ctU2 K Q := by
  ext m
  have hs1 : (embedUFree2 K g).support ⊆ g.support := fun k hk ↦ by
    contrapose hk; simp only [HahnSeries.mem_support, not_not] at hk ⊢; simp [embedUFree2_def, hk]
  have hs2 : (ctU2 K Q).support ⊆ Q.support := fun k hk ↦ by
    contrapose hk; simp only [HahnSeries.mem_support, not_not] at hk ⊢; simp [coeff_ctU2, hk]
  rw [coeff_ctU2, HahnSeries.coeff_mul_left' g.isPWO_support hs1,
    HahnSeries.coeff_mul_right' Q.isPWO_support hs2, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [embedUFree2_def, HahnSeries.map_coeff, coeff_ctU2]
  change (HahnSeries.C (g.coeff pq.1) * Q.coeff pq.2).coeff 0 = _
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
/-- Linearity of $\mathrm{CT}_u$ over $u$-free coefficients in $K(\!(x)\!)(\!(v)\!)$. -/
theorem ctU3_embedUFree3_mul {K : Type*} [Semiring K]
    (a : IteratedLaurent2 K) (G : IteratedLaurent3 K) :
    ctU3 K (embedUFree3 K a * G) = a * ctU3 K G := by
  refine HahnSeries.ext (funext fun c ↦ ?_)
  have hs1 : (embedUFree3 K a).support ⊆ a.support := fun k hk ↦ by
    contrapose hk; simp only [HahnSeries.mem_support, not_not] at hk ⊢; simp [embedUFree3_def, hk]
  have hs2 : (ctU3 K G).support ⊆ G.support := fun k hk ↦ by
    contrapose hk; simp only [HahnSeries.mem_support, not_not] at hk ⊢; simp [coeff_ctU3, hk]
  rw [coeff_ctU3, HahnSeries.coeff_mul_left' a.isPWO_support hs1,
    HahnSeries.coeff_mul_right' G.isPWO_support hs2, map_sum (ctU2 K)]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [embedUFree3_def, HahnSeries.map_coeff, coeff_ctU3]
  exact ctU2_embedUFree2_mul (a.coeff pq.1) (G.coeff pq.2)
/-- Finite-sum $u$-substitution $\mathrm{CT}_u [(\sum_{i < d} a_i u^i)(1 - x/u)^{-1}]$. -/
theorem ctU3_sum_range_mul_inv {K : Type*} [Field K] (a : ℕ → IteratedLaurent2 K) (d : ℕ) :
    ctU3 K ((∑ i ∈ Finset.range d, embedUFree3 K (a i) * iterVarU K ^ i) *
        (1 - iterVarX K / iterVarU K)⁻¹) =
      ∑ i ∈ Finset.range d, a i * HahnSeries.C (HahnSeries.single (i : ℤ) 1) := by
  rw [Finset.sum_mul, map_sum (ctU3 K)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, ctU3_embedUFree3_mul, ← zpow_natCast, ctU3_iterVarU_zpow_mul_inv,
    ite_eq_left (Int.natCast_nonneg i)]
/-- Power-series $u$-substitution $\mathrm{CT}_u [P(u)(1 - x/u)^{-1}] = P(x)$. -/
theorem ctU3_powerSeries_mul_inv {K : Type*} [Field K] (P : PowerSeries K) :
    ctU3 K (HahnSeries.C (HahnSeries.C (HahnSeries.ofPowerSeries ℤ K P)) *
        (1 - iterVarX K / iterVarU K)⁻¹) = HahnSeries.C (HahnSeries.ofPowerSeries ℤ K P) := by
  have hP : ∀ c m i : ℤ, i < 0 →
      (((HahnSeries.C (HahnSeries.C (HahnSeries.ofPowerSeries ℤ K P)) :
        IteratedLaurent3 K).coeff c).coeff m).coeff i = 0 := fun c m i hi ↦ by
    by_cases hc : c = 0
    · subst hc; rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]
      by_cases hm : m = 0
      · subst hm; rw [HahnSeries.C_apply, HahnSeries.coeff_single_same,
          PowerSeries.coeff_coe, ite_eq_left hi]
      · simp [HahnSeries.C_apply, hm]
    · simp [HahnSeries.C_apply, hc]
  rw [ctU3_mul_inv_eq_substUX hP]; ext c n; rw [coeff_substUX_of_neg_eq_zero hP c n]
  by_cases hc : c = 0
  · subst hc; simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same]
    by_cases hn : 0 ≤ n
    · rw [Finset.sum_eq_single 0 (fun b _ hb0 ↦ by
        rw [HahnSeries.coeff_single_of_ne hb0, HahnSeries.coeff_zero])]
      · rw [HahnSeries.coeff_single_same, sub_zero]
      · intro h0
        have hord : (HahnSeries.single (0 : ℤ) (HahnSeries.ofPowerSeries ℤ K P)).order ≤ 0 := by
          by_cases hP0 : HahnSeries.ofPowerSeries ℤ K P = 0 <;> simp [hP0]
        exact absurd (Finset.mem_Icc.mpr ⟨hord, hn⟩) h0
    · have hrhs : (HahnSeries.ofPowerSeries ℤ K P).coeff n = 0 := by
        rw [PowerSeries.coeff_coe, ite_eq_left (not_le.mp hn)]
      rw [hrhs]; refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb0 : b = 0
      · subst hb0; rw [HahnSeries.coeff_single_same, sub_zero, hrhs]
      · rw [HahnSeries.coeff_single_of_ne hb0, HahnSeries.coeff_zero]
  · simp [HahnSeries.C_apply, hc]
/-- Any $N \in K(\!(u)\!)(\!(x)\!)(\!(v)\!)$ with no positive powers of $v$ has finite support. -/
theorem finite_support_of_coeff_gt_zero {K : Type*} [Zero K] {N : IteratedLaurent3 K}
    (hN : ∀ i : ℤ, 0 < i → N.coeff i = 0) : N.support.Finite := by
  refine (Finset.finite_toSet (Finset.Icc N.order 0)).subset fun i hi ↦ ?_
  rw [Finset.coe_Icc, Set.mem_Icc]
  exact ⟨HahnSeries.order_le_of_coeff_ne_zero hi,
    by by_contra hpos; exact hi (hN i (not_le.mp hpos))⟩
/-- Substitution $\mathrm{CT}_v [N (1 - v/x)^{-1}] = \sum_{i \in [N.\mathrm{order}, 0]} N_i x^i$. -/
theorem ctV_mul_inv_eq_sum_Icc {K : Type*} [Field K] {N : IteratedLaurent3 K}
    (hN : ∀ i : ℤ, 0 < i → N.coeff i = 0) :
    ctV K (N * (1 - iterVarV K / iterVarX K)⁻¹) =
      ∑ i ∈ Finset.Icc N.order 0, N.coeff i * HahnSeries.single i 1 := by
  have hN_eq : N = ∑ i ∈ Finset.Icc N.order 0, HahnSeries.C (N.coeff i) * iterVarV K ^ i := by
    refine HahnSeries.ext (funext fun j ↦ ?_); rw [HahnSeries.coeff_sum]
    have hterm : ∀ i : ℤ, (HahnSeries.C (N.coeff i) * iterVarV K ^ i).coeff j =
        if i = j then N.coeff i else 0 := fun i ↦ by
      rw [iterVarV_zpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
        HahnSeries.coeff_single]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    simp_rw [hterm]; by_cases hj : j ∈ Finset.Icc N.order 0
    · rw [Finset.sum_ite_eq' (Finset.Icc N.order 0) j, ite_eq_left hj]
    · rw [Finset.sum_ite_eq' (Finset.Icc N.order 0) j, ite_eq_right hj]
      exact (not_and_or.mp (Finset.mem_Icc.not.mp hj)).elim
        (fun hlt ↦ HahnSeries.coeff_eq_zero_of_lt_order (not_le.mp hlt))
        (fun hgt ↦ hN j (not_le.mp hgt))
  conv_lhs => rw [hN_eq]
  rw [Finset.sum_mul, map_sum (ctV K)]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hpull : ∀ g : IteratedLaurent3 K,
      ctV K (HahnSeries.C (N.coeff i) * g) = N.coeff i * ctV K g := fun g ↦ by
    rw [ctV_apply, ctV_apply, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
  rw [mul_assoc, hpull, ctV_iterVarV_zpow_mul_inv, ite_eq_left (Finset.mem_Icc.mp hi).2]
/-- Substitution $\mathrm{CT}_v [N (1 - v/x)^{-1}] = \sum_{i \in \mathrm{supp}(N)} N_i x^i$. -/
theorem ctV_mul_inv_eq_sum_support {K : Type*} [Field K] {N : IteratedLaurent3 K}
    (hN : ∀ i : ℤ, 0 < i → N.coeff i = 0) :
    ctV K (N * (1 - iterVarV K / iterVarX K)⁻¹) =
      ∑ i ∈ (finite_support_of_coeff_gt_zero hN).toFinset, N.coeff i * HahnSeries.single i 1 := by
  rw [ctV_mul_inv_eq_sum_Icc hN]; symm
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hnot ↦ ?_)
  · rw [Set.Finite.mem_toFinset] at hi
    exact Finset.mem_Icc.mpr ⟨HahnSeries.order_le_of_coeff_ne_zero hi,
      by by_contra hpos; exact hi (hN i (not_le.mp hpos))⟩
  · rw [Set.Finite.mem_toFinset, HahnSeries.mem_support, not_not] at hnot; rw [hnot, zero_mul]
/-- Finite-sum $v$-substitution $\mathrm{CT}_v [(\sum_{i < d} b_i v^{-i})(1 - v/x)^{-1}]$. -/
theorem ctV_sum_range_mul_inv {K : Type*} [Field K] (b : ℕ → IteratedLaurent2 K) (d : ℕ) :
    ctV K ((∑ i ∈ Finset.range d, HahnSeries.C (b i) * iterVarV K ^ (-(i : ℤ))) *
        (1 - iterVarV K / iterVarX K)⁻¹) =
      ∑ i ∈ Finset.range d, b i * HahnSeries.single (-(i : ℤ)) 1 := by
  rw [Finset.sum_mul, map_sum (ctV K)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpull : ∀ g : IteratedLaurent3 K,
      ctV K (HahnSeries.C (b i) * g) = b i * ctV K g := fun g ↦ by
    rw [ctV_apply, ctV_apply, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
  rw [mul_assoc, hpull, ctV_iterVarV_zpow_mul_inv,
    ite_eq_left (neg_nonpos.mpr (Int.natCast_nonneg i))]

/-! ### Auxiliary product $K_n(u, x)$ and triple constant-term formula for $\omega(n)$ -/

/-- Bivariate Laurent polynomial $K_n(u, x) = \prod_{i=0}^{n-1} (1 + u x^{2^i} + u x^{2^{i+1}})$. -/
noncomputable def auxKPoly (n : ℕ) : LaurentPolynomial.BivariateLaurent ℤ :=
  ∏ i ∈ Finset.range n, (1 + LaurentPolynomial.varX ℤ * LaurentPolynomial.monomial ℤ 0 (2 ^ i : ℤ) +
    LaurentPolynomial.varX ℤ * LaurentPolynomial.monomial ℤ 0 (2 ^ (i + 1) : ℤ))
/-- Definitional unfolding of `auxKPoly`. -/
theorem auxKPoly_def (n : ℕ) : auxKPoly n =
    ∏ i ∈ Finset.range n,
      (1 + LaurentPolynomial.varX ℤ * LaurentPolynomial.monomial ℤ 0 (2 ^ i : ℤ) +
        LaurentPolynomial.varX ℤ * LaurentPolynomial.monomial ℤ 0 (2 ^ (i + 1) : ℤ)) := by rfl
/-- At $n = 0$, `auxKPoly 0 = 1`. -/
@[simp, grind =] theorem auxKPoly_zero : auxKPoly 0 = 1 := by simp [auxKPoly_def]
/-- Multiplicative step of `auxKPoly`. -/
theorem auxKPoly_succ (n : ℕ) : auxKPoly (n + 1) = auxKPoly n *
    (1 + LaurentPolynomial.varX ℤ * LaurentPolynomial.monomial ℤ 0 (2 ^ n : ℤ) +
      LaurentPolynomial.varX ℤ * LaurentPolynomial.monomial ℤ 0 (2 ^ (n + 1) : ℤ)) := by
  rw [auxKPoly_def, auxKPoly_def, Finset.prod_range_succ]
/-- Diagonal specialization $K_n(x, x) = G_n(x)$ in `LaurentPolynomial ℤ`. -/
@[simp, grind =] theorem diagProduct_auxKPoly (n : ℕ) :
    LaurentPolynomial.diagProduct (auxKPoly n) = modSternLaurent n := by
  induction n with
  | zero => rw [auxKPoly_zero, map_one, modSternLaurent_zero]
  | succ n ih =>
    rw [auxKPoly_succ, map_mul, ih, modSternLaurent_succ]; congr 1
    simp only [map_add, map_one, map_mul, LaurentPolynomial.diagProduct_varX,
      LaurentPolynomial.diagProduct_monomial, zero_add, ← LaurentPolynomial.T_add,
      add_comm (1 : ℤ)]
/-- Auxiliary product $K_n(u, x)$ in `IteratedLaurent3 K`. -/
noncomputable def auxKUX (K : Type*) [Field K] (n : ℕ) : IteratedLaurent3 K :=
  ∏ i ∈ Finset.range n,
    (1 + iterVarU K * iterVarX K ^ (2 ^ i : ℤ) + iterVarU K * iterVarX K ^ (2 ^ (i + 1) : ℤ))
/-- Auxiliary product $K_n(v^{-1}, x^{-1})$ in `IteratedLaurent3 K`. -/
noncomputable def auxKInvVX (K : Type*) [Field K] (n : ℕ) : IteratedLaurent3 K :=
  ∏ i ∈ Finset.range n, (1 + (iterVarV K)⁻¹ * (iterVarX K)⁻¹ ^ (2 ^ i : ℤ) +
    (iterVarV K)⁻¹ * (iterVarX K)⁻¹ ^ (2 ^ (i + 1) : ℤ))
/-- Definitional unfolding of `auxKUX`. -/
theorem auxKUX_def (K : Type*) [Field K] (n : ℕ) : auxKUX K n =
    ∏ i ∈ Finset.range n,
      (1 + iterVarU K * iterVarX K ^ (2 ^ i : ℤ) +
        iterVarU K * iterVarX K ^ (2 ^ (i + 1) : ℤ)) := by rfl
/-- Definitional unfolding of `auxKInvVX`. -/
theorem auxKInvVX_def (K : Type*) [Field K] (n : ℕ) : auxKInvVX K n =
    ∏ i ∈ Finset.range n, (1 + (iterVarV K)⁻¹ * (iterVarX K)⁻¹ ^ (2 ^ i : ℤ) +
      (iterVarV K)⁻¹ * (iterVarX K)⁻¹ ^ (2 ^ (i + 1) : ℤ)) := by rfl
/-- At $n = 0$, `auxKUX K 0 = 1`. -/
@[simp, grind =] theorem auxKUX_zero (K : Type*) [Field K] : auxKUX K 0 = 1 := by simp [auxKUX_def]
/-- At $n = 0$, `auxKInvVX K 0 = 1`. -/
@[simp, grind =] theorem auxKInvVX_zero (K : Type*) [Field K] : auxKInvVX K 0 = 1 := by
  simp [auxKInvVX_def]
/-- Multiplicative step of `auxKUX`. -/
theorem auxKUX_succ (K : Type*) [Field K] (n : ℕ) : auxKUX K (n + 1) = auxKUX K n *
    (1 + iterVarU K * iterVarX K ^ (2 ^ n : ℤ) + iterVarU K * iterVarX K ^ (2 ^ (n + 1) : ℤ)) := by
  rw [auxKUX_def, auxKUX_def, Finset.prod_range_succ]
/-- Multiplicative step of `auxKInvVX`. -/
theorem auxKInvVX_succ (K : Type*) [Field K] (n : ℕ) : auxKInvVX K (n + 1) = auxKInvVX K n *
    (1 + (iterVarV K)⁻¹ * (iterVarX K)⁻¹ ^ (2 ^ n : ℤ) +
      (iterVarV K)⁻¹ * (iterVarX K)⁻¹ ^ (2 ^ (n + 1) : ℤ)) := by
  rw [auxKInvVX_def, auxKInvVX_def, Finset.prod_range_succ]
/-- Canonical ring homomorphism embedding $\mathbb{Z}[x, x^{-1}]$ into $K(\!(x)\!)$. -/
noncomputable def laurentPolyToSeries (K : Type*) [CommRing K] :
    LaurentPolynomial ℤ →+* LaurentSeries K :=
  LaurentPolynomial.eval₂ (HahnSeries.C.comp (Int.castRingHom K))
    ⟨HahnSeries.single (1 : ℤ) (1 : K), HahnSeries.single (-1 : ℤ) (1 : K), by simp, by simp⟩
/-- Definitional unfolding of `laurentPolyToSeries`. -/
theorem laurentPolyToSeries_def (K : Type*) [CommRing K] :
    laurentPolyToSeries K = LaurentPolynomial.eval₂ (HahnSeries.C.comp (Int.castRingHom K))
      ⟨HahnSeries.single (1 : ℤ) (1 : K), HahnSeries.single (-1 : ℤ) (1 : K),
        by simp, by simp⟩ := by rfl
private theorem single_one_unit_zpow {K : Type*} [CommRing K] (s : ℤ) :
    (((⟨HahnSeries.single (1 : ℤ) (1 : K), HahnSeries.single (-1 : ℤ) (1 : K),
        by simp, by simp⟩ : (LaurentSeries K)ˣ) ^ s : (LaurentSeries K)ˣ) : LaurentSeries K) =
      HahnSeries.single s (1 : K) := by
  cases s with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    change HahnSeries.single (-1 : ℤ) (1 : K) ^ (n + 1) = _
    rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow]; congr 2; omega
/-- Coefficientwise action of `laurentPolyToSeries K` casts each integer coefficient to $K$. -/
@[simp, grind =] theorem coeff_laurentPolyToSeries {K : Type*} [CommRing K]
    (L : LaurentPolynomial ℤ) (m : ℤ) : (laurentPolyToSeries K L).coeff m = (L.coeff m : K) := by
  induction L using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Int.cast_add]
  | C_mul_T s c =>
    rw [laurentPolyToSeries_def, LaurentPolynomial.eval₂_C_mul_T, RingHom.comp_apply,
      Int.coe_castRingHom, HahnSeries.C_apply, single_one_unit_zpow, HahnSeries.single_mul_single,
      zero_add, mul_one, HahnSeries.coeff_single, LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.T_apply]
    by_cases hms : m = s
    · subst hms; simp
    · simp [hms, Ne.symm hms]
/-- Constant term of `laurentPolyToSeries K L` equals `(constTerm ℤ L : K)`. -/
@[grind =] theorem ctU1_laurentPolyToSeries {K : Type*} [CommRing K]
    (L : LaurentPolynomial ℤ) : ctU1 K (laurentPolyToSeries K L) = (constTerm ℤ L : K) := by
  rw [ctU1_apply, coeff_laurentPolyToSeries, constTerm_apply]
private theorem ctU2_single_mul {K : Type*} [Semiring K] (s : ℤ) (Y : IteratedLaurent2 K) :
    ctU2 K (HahnSeries.single s (1 : LaurentSeries K) * Y) =
      HahnSeries.single s (1 : K) * ctU2 K Y := by
  ext m; rw [coeff_ctU2, HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_single_mul,
    one_mul, coeff_ctU2]
private inductive CorrespondsUWX {K : Type*} [Field K] :
    IteratedLaurent3 K → LaurentPolynomial ℤ → Prop
  | monomial (c : ℤ) (s : ℤ) (a b : ℕ) : CorrespondsUWX
      ((c : IteratedLaurent3 K) * iterVarX K ^ s * iterVarU K ^ a * ((iterVarV K)⁻¹) ^ b)
      (LaurentPolynomial.C c * LaurentPolynomial.T (s + (a : ℤ) - (b : ℤ)))
  | zero : CorrespondsUWX 0 0
  | add {F₁ F₂ L₁ L₂} :
      CorrespondsUWX F₁ L₁ → CorrespondsUWX F₂ L₂ → CorrespondsUWX (F₁ + F₂) (L₁ + L₂)
private theorem CorrespondsUWX.one {K : Type*} [Field K] : CorrespondsUWX (K := K) 1 1 := by
  simpa using CorrespondsUWX.monomial (K := K) 1 0 0 0
private theorem CorrespondsUWX.natCast {K : Type*} [Field K] (m : ℕ) :
    CorrespondsUWX (K := K) (m : IteratedLaurent3 K) (m : LaurentPolynomial ℤ) := by
  simpa using CorrespondsUWX.monomial (K := K) (m : ℤ) 0 0 0
private theorem CorrespondsUWX.varX {K : Type*} [Field K] (s : ℤ) :
    CorrespondsUWX (iterVarX K ^ s) (LaurentPolynomial.T s) := by
  simpa using CorrespondsUWX.monomial (K := K) 1 s 0 0
private theorem CorrespondsUWX.varU {K : Type*} [Field K] :
    CorrespondsUWX (iterVarU K) (LaurentPolynomial.T 1) := by
  simpa using CorrespondsUWX.monomial (K := K) 1 0 1 0
private theorem CorrespondsUWX.invVarV {K : Type*} [Field K] :
    CorrespondsUWX ((iterVarV K)⁻¹) (LaurentPolynomial.T (-1)) := by
  simpa using CorrespondsUWX.monomial (K := K) 1 0 0 1
private theorem CorrespondsUWX.mul {K : Type*} [Field K] {F₁ F₂ : IteratedLaurent3 K}
    {L₁ L₂ : LaurentPolynomial ℤ} (h₁ : CorrespondsUWX F₁ L₁) (h₂ : CorrespondsUWX F₂ L₂) :
    CorrespondsUWX (F₁ * F₂) (L₁ * L₂) := by
  induction h₁ with
  | zero => rw [zero_mul, zero_mul]; exact .zero
  | add _ _ ih₁ ih₂ => rw [add_mul, add_mul]; exact ih₁.add ih₂
  | monomial c₁ s₁ a₁ b₁ =>
    induction h₂ with
    | zero => rw [mul_zero, mul_zero]; exact .zero
    | add _ _ ih₁ ih₂ => rw [mul_add, mul_add]; exact ih₁.add ih₂
    | monomial c₂ s₂ a₂ b₂ =>
      have hF : ((c₁ : IteratedLaurent3 K) * iterVarX K ^ s₁ * iterVarU K ^ a₁ *
            ((iterVarV K)⁻¹) ^ b₁) * ((c₂ : IteratedLaurent3 K) * iterVarX K ^ s₂ *
            iterVarU K ^ a₂ * ((iterVarV K)⁻¹) ^ b₂) = (((c₁ * c₂ : ℤ) : IteratedLaurent3 K) *
            iterVarX K ^ (s₁ + s₂) * iterVarU K ^ (a₁ + a₂) * ((iterVarV K)⁻¹) ^ (b₁ + b₂)) := by
        rw [Int.cast_mul, zpow_add₀ (iterVarX_ne_zero K), pow_add, pow_add]; ring
      have hL : LaurentPolynomial.C c₁ * LaurentPolynomial.T (s₁ + (a₁ : ℤ) - (b₁ : ℤ)) *
          (LaurentPolynomial.C c₂ * LaurentPolynomial.T (s₂ + (a₂ : ℤ) - (b₂ : ℤ))) =
          LaurentPolynomial.C (c₁ * c₂) *
            LaurentPolynomial.T ((s₁ + s₂) + ((a₁ + a₂ : ℕ) : ℤ) - ((b₁ + b₂ : ℕ) : ℤ)) := by
        rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add]; congr 2; push_cast; ring
      rw [hF, hL]; exact .monomial (c₁ * c₂) (s₁ + s₂) (a₁ + a₂) (b₁ + b₂)
private theorem CorrespondsUWX.sum {K : Type*} [Field K] {ι : Type*} (S : Finset ι)
    (F : ι → IteratedLaurent3 K) (L : ι → LaurentPolynomial ℤ)
    (h : ∀ i ∈ S, CorrespondsUWX (F i) (L i)) : CorrespondsUWX (∑ i ∈ S, F i) (∑ i ∈ S, L i) := by
  classical induction S using Finset.induction_on with
  | empty => simp [CorrespondsUWX.zero]
  | insert i S hiS ih =>
    rw [Finset.sum_insert hiS, Finset.sum_insert hiS]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
private theorem CorrespondsUWX.ctUV_mul_kernels {K : Type*} [Field K]
    {F : IteratedLaurent3 K} {L : LaurentPolynomial ℤ} (h : CorrespondsUWX F L) :
    ctUV K (F * (1 - iterVarX K / iterVarU K)⁻¹ * (1 - iterVarV K / iterVarX K)⁻¹) =
      laurentPolyToSeries K L := by
  induction h with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [add_mul, add_mul, map_add, map_add, ih₁, ih₂]
  | monomial c s a b =>
    set U_term := iterVarU K ^ (a : ℤ) * (1 - iterVarX K / iterVarU K)⁻¹
    set V_term := iterVarV K ^ (-(b : ℤ)) * (1 - iterVarV K / iterVarX K)⁻¹
    have hsmul : (c : IteratedLaurent3 K) * iterVarX K ^ s * iterVarU K ^ a *
        ((iterVarV K)⁻¹) ^ b * (1 - iterVarX K / iterVarU K)⁻¹ *
        (1 - iterVarV K / iterVarX K)⁻¹ =
        c • (HahnSeries.C (HahnSeries.single s (1 : LaurentSeries K) * (U_term.coeff 0)) *
          V_term) := by
      have hu : iterVarU K ^ a * (1 - iterVarX K / iterVarU K)⁻¹ =
          HahnSeries.C (U_term.coeff 0) := by
        dsimp [U_term]; rw [← zpow_natCast, iterVarU_zpow, inv_one_sub_iterVarX_div_iterVarU,
          ← map_mul, HahnSeries.C_apply, HahnSeries.coeff_single_same, ← HahnSeries.C_apply]
      have hv : ((iterVarV K)⁻¹) ^ b = iterVarV K ^ (-(b : ℤ)) := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [zsmul_eq_mul, hv, iterVarX_zpow]
      calc (c : IteratedLaurent3 K) * HahnSeries.C (HahnSeries.single s 1) * iterVarU K ^ a *
              iterVarV K ^ (-(b : ℤ)) * (1 - iterVarX K / iterVarU K)⁻¹ *
              (1 - iterVarV K / iterVarX K)⁻¹
          = (c : IteratedLaurent3 K) * (HahnSeries.C (HahnSeries.single s 1) *
              (iterVarU K ^ a * (1 - iterVarX K / iterVarU K)⁻¹) * V_term) := by
              dsimp [V_term]; ring
        _ = _ := by rw [hu, ← map_mul]
    have hV : V_term.coeff 0 = HahnSeries.single (-(b : ℤ)) (1 : LaurentSeries K) := by
      simpa [V_term] using ctV_iterVarV_zpow_mul_inv K (-(b : ℤ))
    have hU : ctU2 K (U_term.coeff 0) = HahnSeries.single (a : ℤ) (1 : K) := by
      rw [← coeff_ctU3 U_term 0]; dsimp [U_term]
      rw [ctU3_iterVarU_zpow_mul_inv, ite_eq_left (Int.natCast_nonneg a), HahnSeries.C_apply,
        HahnSeries.coeff_single_same]
    rw [hsmul, map_zsmul, ctUV_def, LinearMap.comp_apply, ctV_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul, hV,
      mul_comm (HahnSeries.single s (1 : LaurentSeries K)), mul_assoc,
      HahnSeries.single_mul_single, one_mul, mul_comm _ (HahnSeries.single _ _), ctU2_single_mul,
      hU, HahnSeries.single_mul_single, one_mul]
    ext m; rw [HahnSeries.coeff_smul, zsmul_eq_mul, coeff_laurentPolyToSeries,
      LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, HahnSeries.coeff_single,
      show s + -(b : ℤ) + (a : ℤ) = s + (a : ℤ) - (b : ℤ) by ring]
    by_cases hm : m = s + (a : ℤ) - (b : ℤ)
    · subst hm; simp
    · simp [hm, Ne.symm hm]
private theorem correspondsUWX_auxKUX {K : Type*} [Field K] (n : ℕ) :
    CorrespondsUWX (auxKUX K n) (modSternLaurent n) := by
  induction n with
  | zero => rw [auxKUX_zero, modSternLaurent_zero]; exact .one
  | succ n ih =>
    rw [auxKUX_succ, modSternLaurent_succ]; refine ih.mul ?_
    rw [show (1 : LaurentPolynomial ℤ) + LaurentPolynomial.T ((2 ^ n : ℤ) + 1) +
        LaurentPolynomial.T ((2 ^ (n + 1) : ℤ) + 1) =
        1 + LaurentPolynomial.T 1 * LaurentPolynomial.T (2 ^ n : ℤ) +
          LaurentPolynomial.T 1 * LaurentPolynomial.T (2 ^ (n + 1) : ℤ) by
      simp only [← LaurentPolynomial.T_add, add_comm (1 : ℤ)]]
    exact (CorrespondsUWX.one.add (CorrespondsUWX.varU.mul (.varX _))).add
      (CorrespondsUWX.varU.mul (.varX _))
private theorem correspondsUWX_auxKInvVX {K : Type*} [Field K] (n : ℕ) :
    CorrespondsUWX (auxKInvVX K n) (LaurentPolynomial.invert (modSternLaurent n)) := by
  induction n with
  | zero => rw [auxKInvVX_zero, modSternLaurent_zero, map_one]; exact .one
  | succ n ih =>
    rw [auxKInvVX_succ, modSternLaurent_succ, map_mul]; refine ih.mul ?_
    have h1 : LaurentPolynomial.invert
        ((1 : LaurentPolynomial ℤ) + LaurentPolynomial.T ((2 ^ n : ℤ) + 1) +
          LaurentPolynomial.T ((2 ^ (n + 1) : ℤ) + 1)) =
        1 + LaurentPolynomial.T (-1) * LaurentPolynomial.T (-(2 ^ n : ℤ)) +
          LaurentPolynomial.T (-1) * LaurentPolynomial.T (-(2 ^ (n + 1) : ℤ)) := by
      simp only [map_add, map_one, LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add]
      congr 2 <;> [congr 1; skip] <;> ring
    rw [h1, inv_zpow, ← zpow_neg, inv_zpow, ← zpow_neg]
    exact (CorrespondsUWX.one.add (CorrespondsUWX.invVarV.mul (.varX _))).add
      (CorrespondsUWX.invVarV.mul (.varX _))
/-- Triple constant-term formula $\omega(n) = \mathrm{CT}_{u, v, x}[K_n(u, x) K_n(v^{-1}, x^{-1})
(1 - x/u)^{-1}(1 - v/x)^{-1}]$ over any field $K$. -/
theorem omegaSeq_eq_ctUVX {K : Type*} [Field K] (n : ℕ) : (omegaSeq n : K) =
    ctUVX K (auxKUX K n * auxKInvVX K n *
      (1 - iterVarX K / iterVarU K)⁻¹ * (1 - iterVarV K / iterVarX K)⁻¹) := by
  have hcorr := (correspondsUWX_auxKUX (K := K) n).mul (correspondsUWX_auxKInvVX (K := K) n)
  rw [ctUVX_eq_ctU1_ctUV, hcorr.ctUV_mul_kernels, ctU1_laurentPolyToSeries,
    ← omegaSeq_eq_constTerm, Int.cast_natCast]
/-- Triple constant-term formula for $\omega(n)$ in $\mathbb{R}(\!(u)\!)(\!(x)\!)(\!(v)\!)$. -/
theorem omegaSeq_eq_ctUVX_real (n : ℕ) :
    (omegaSeq n : ℝ) = ctUVX ℝ (auxKUX ℝ n * auxKInvVX ℝ n *
      (1 - iterVarX ℝ / iterVarU ℝ)⁻¹ * (1 - iterVarV ℝ / iterVarX ℝ)⁻¹) := by
  have h := omegaSeq_eq_ctUVX (K := ℝ) n; convert h using 2
/-- Triple constant-term formula for $\omega(n)$ in $\mathbb{Q}(\!(u)\!)(\!(x)\!)(\!(v)\!)$. -/
theorem omegaSeq_eq_ctUVX_rat (n : ℕ) :
    (omegaSeq n : ℚ) = ctUVX ℚ (auxKUX ℚ n * auxKInvVX ℚ n *
      (1 - iterVarX ℚ / iterVarU ℚ)⁻¹ * (1 - iterVarV ℚ / iterVarX ℚ)⁻¹) := omegaSeq_eq_ctUVX n

/-! ### Five-state vector $\Phi_n$, matrix $A$, Proposition 3.3, and Theorem 3.4 -/

/-- Five-component state vector $\Phi_n$ in `IteratedLaurent3 K`. -/
noncomputable def phiState (K : Type*) [Field K] (n : ℕ) : Fin 5 → IteratedLaurent3 K :=
  fun i ↦ iterVarX K ^ (psiIdx i * (2 ^ n : ℤ)) * auxKUX K n * auxKInvVX K n *
    (1 - iterVarX K / iterVarU K)⁻¹ * (1 - iterVarV K / iterVarX K)⁻¹
/-- Definitional unfolding of `phiState`. -/
theorem phiState_def (K : Type*) [Field K] (n : ℕ) : phiState K n = fun i ↦
    iterVarX K ^ (psiIdx i * (2 ^ n : ℤ)) * auxKUX K n * auxKInvVX K n *
      (1 - iterVarX K / iterVarU K)⁻¹ * (1 - iterVarV K / iterVarX K)⁻¹ := by rfl
/-- Evaluation of `phiState K n` at component $i \in \mathrm{Fin}\, 5$. -/
@[simp, grind =] theorem phiState_apply {K : Type*} [Field K] (n : ℕ) (i : Fin 5) :
    phiState K n i = iterVarX K ^ (psiIdx i * (2 ^ n : ℤ)) * auxKUX K n * auxKInvVX K n *
      (1 - iterVarX K / iterVarU K)⁻¹ * (1 - iterVarV K / iterVarX K)⁻¹ := by rfl
/-- The $5 \times 5$ transformation matrix $A$ over `IteratedLaurent3 K`. -/
noncomputable def transferMatrixA (K : Type*) [Field K] :
    Matrix (Fin 5) (Fin 5) (IteratedLaurent3 K) := Matrix.of
  ![![iterVarU K, 0, 0, 0, 0],
    ![1 + 2 * (iterVarU K / iterVarV K), iterVarU K + iterVarU K / iterVarV K, iterVarU K, 0, 0],
    ![(iterVarV K)⁻¹, (iterVarV K)⁻¹ + iterVarU K / iterVarV K,
      1 + 2 * (iterVarU K / iterVarV K), iterVarU K + iterVarU K / iterVarV K, iterVarU K],
    ![0, 0, (iterVarV K)⁻¹, (iterVarV K)⁻¹ + iterVarU K / iterVarV K,
      1 + 2 * (iterVarU K / iterVarV K)],
    ![0, 0, 0, 0, (iterVarV K)⁻¹]]
/-- Definitional unfolding of `transferMatrixA`. -/
theorem transferMatrixA_def (K : Type*) [Field K] : transferMatrixA K = Matrix.of
  ![![iterVarU K, 0, 0, 0, 0],
    ![1 + 2 * (iterVarU K / iterVarV K), iterVarU K + iterVarU K / iterVarV K, iterVarU K, 0, 0],
    ![(iterVarV K)⁻¹, (iterVarV K)⁻¹ + iterVarU K / iterVarV K,
      1 + 2 * (iterVarU K / iterVarV K), iterVarU K + iterVarU K / iterVarV K, iterVarU K],
    ![0, 0, (iterVarV K)⁻¹, (iterVarV K)⁻¹ + iterVarU K / iterVarV K,
      1 + 2 * (iterVarU K / iterVarV K)],
    ![0, 0, 0, 0, (iterVarV K)⁻¹]] := by rfl
/-- Row `0` of `transferMatrixA`. -/
@[simp, grind =] theorem transferMatrixA_zero (K : Type*) [Field K] :
    transferMatrixA K 0 = ![iterVarU K, 0, 0, 0, 0] := by rfl
/-- Row `1` of `transferMatrixA`. -/
@[simp, grind =] theorem transferMatrixA_one (K : Type*) [Field K] : transferMatrixA K 1 =
    ![1 + 2 * (iterVarU K / iterVarV K), iterVarU K + iterVarU K / iterVarV K,
      iterVarU K, 0, 0] := by rfl
/-- Row `2` of `transferMatrixA`. -/
@[simp, grind =] theorem transferMatrixA_two (K : Type*) [Field K] : transferMatrixA K 2 =
    ![(iterVarV K)⁻¹, (iterVarV K)⁻¹ + iterVarU K / iterVarV K,
      1 + 2 * (iterVarU K / iterVarV K), iterVarU K + iterVarU K / iterVarV K, iterVarU K] := by rfl
/-- Row `3` of `transferMatrixA`. -/
@[simp, grind =] theorem transferMatrixA_three (K : Type*) [Field K] : transferMatrixA K 3 =
    ![0, 0, (iterVarV K)⁻¹, (iterVarV K)⁻¹ + iterVarU K / iterVarV K,
      1 + 2 * (iterVarU K / iterVarV K)] := by rfl
/-- Row `4` of `transferMatrixA`. -/
@[simp, grind =] theorem transferMatrixA_four (K : Type*) [Field K] :
    transferMatrixA K 4 = ![0, 0, 0, 0, (iterVarV K)⁻¹] := by rfl
private theorem correspondsUWX_transferMatrixA {K : Type*} [Field K] (i j : Fin 5) :
    CorrespondsUWX (transferMatrixA K i j) (transferMatrixB i j) := by
  have huv : CorrespondsUWX (iterVarU K / iterVarV K) 1 := by
    have hT : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    rw [div_eq_mul_inv, ← hT]; exact CorrespondsUWX.varU.mul .invVarV
  have h12uv : CorrespondsUWX (1 + 2 * (iterVarU K / iterVarV K)) 3 := by
    rw [show (3 : LaurentPolynomial ℤ) = 1 + (2 : ℕ) * 1 by norm_num]
    exact CorrespondsUWX.one.add ((CorrespondsUWX.natCast 2).mul huv)
  have hu_uv := CorrespondsUWX.varU.add huv; have hinv_uv := CorrespondsUWX.invVarV.add huv
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      transferMatrixA_zero, transferMatrixA_one, transferMatrixA_two,
      transferMatrixA_three, transferMatrixA_four, transferMatrixB_zero, transferMatrixB_one,
      transferMatrixB_two, transferMatrixB_three, transferMatrixB_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  all_goals first
    | exact .zero | exact .varU | exact .invVarV | exact h12uv | exact hu_uv | exact hinv_uv
private theorem correspondsUWX_transferMatrixA_pow {K : Type*} [Field K] (m : ℕ) (i j : Fin 5) :
    CorrespondsUWX ((transferMatrixA K ^ m) i j) ((transferMatrixB ^ m) i j) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hij : i = j
    · subst hij; simp [CorrespondsUWX.one]
    · simp [hij, CorrespondsUWX.zero]
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact CorrespondsUWX.sum Finset.univ _ _ fun r _ ↦
      (ih i r).mul (correspondsUWX_transferMatrixA r j)
private theorem correspondsUWX_phiCore {K : Type*} [Field K] (n : ℕ) (j : Fin 5) :
    CorrespondsUWX (iterVarX K ^ (psiIdx j * (2 ^ n : ℤ)) * (auxKUX K n * auxKInvVX K n))
      (psiState n j) := by
  rw [psiState_apply]
  exact (CorrespondsUWX.varX _).mul ((correspondsUWX_auxKUX n).mul (correspondsUWX_auxKInvVX n))
/-- Applying $\mathrm{CT}_{u, v}$ to $\Phi_n$ over any field $K$ yields `psiState n`. -/
theorem ctUV_phiState {K : Type*} [Field K] (n : ℕ) (i : Fin 5) :
    ctUV K (phiState K n i) = laurentPolyToSeries K (psiState n i) := by
  have hassoc : phiState K n i =
      (iterVarX K ^ (psiIdx i * (2 ^ n : ℤ)) * (auxKUX K n * auxKInvVX K n)) *
        (1 - iterVarX K / iterVarU K)⁻¹ * (1 - iterVarV K / iterVarX K)⁻¹ := by
    rw [phiState_apply]; ring
  rw [hassoc, (correspondsUWX_phiCore n i).ctUV_mul_kernels]
/-- Applying $\mathrm{CT}_{u, v}$ to $A^m \Phi_n$ over any field $K$ yields $B^m \Psi_n$. -/
theorem ctUV_transferMatrixA_pow_mulVec_phiState {K : Type*} [Field K] (m n : ℕ) (i : Fin 5) :
    ctUV K (((transferMatrixA K ^ m) *ᵥ phiState K n) i) =
      laurentPolyToSeries K (((transferMatrixB ^ m) *ᵥ psiState n) i) := by
  have hlhs : ((transferMatrixA K ^ m) *ᵥ phiState K n) i =
      (∑ j : Fin 5, (transferMatrixA K ^ m) i j *
        (iterVarX K ^ (psiIdx j * (2 ^ n : ℤ)) * (auxKUX K n * auxKInvVX K n))) *
        (1 - iterVarX K / iterVarU K)⁻¹ * (1 - iterVarV K / iterVarX K)⁻¹ := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [phiState_apply]; ring
  rw [hlhs, Matrix.mulVec, dotProduct]
  exact (CorrespondsUWX.sum Finset.univ _ _ fun j _ ↦
    (correspondsUWX_transferMatrixA_pow m i j).mul (correspondsUWX_phiCore n j)).ctUV_mul_kernels
private theorem modSternLaurent_succ_mul_invert (n : ℕ) :
    modSternLaurent (n + 1) * LaurentPolynomial.invert (modSternLaurent (n + 1)) =
      (LaurentPolynomial.T (-1 - 2 * (2 ^ n : ℤ)) + LaurentPolynomial.T (-1 - (2 ^ n : ℤ)) +
        LaurentPolynomial.T (-(2 ^ n : ℤ)) + 3 + LaurentPolynomial.T (2 ^ n : ℤ) +
        LaurentPolynomial.T (1 + (2 ^ n : ℤ)) + LaurentPolynomial.T (1 + 2 * (2 ^ n : ℤ))) *
      (modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n)) := by
  rw [modSternLaurent_succ]; simp only [map_mul, map_add, map_one, LaurentPolynomial.invert_T]
  set M := modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n); set p := (2 ^ n : ℤ)
  rw [show (2 ^ (n + 1) : ℤ) = 2 * p by dsimp [p]; rw [pow_succ']]
  rw [show modSternLaurent n * (1 + LaurentPolynomial.T (p + 1) + LaurentPolynomial.T (2 * p + 1)) *
      (LaurentPolynomial.invert (modSternLaurent n) *
        (1 + LaurentPolynomial.T (-(p + 1)) + LaurentPolynomial.T (-(2 * p + 1)))) =
      (1 + LaurentPolynomial.T (p + 1) + LaurentPolynomial.T (2 * p + 1)) *
        (1 + LaurentPolynomial.T (-(p + 1)) + LaurentPolynomial.T (-(2 * p + 1))) * M by
    dsimp [M]; ring]
  congr 1; have h3 : (3 : LaurentPolynomial ℤ) = 1 + 1 + 1 := by norm_num
  simp only [h3, mul_add, add_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_zero]
  ext d; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply]; omega
private noncomputable def psiStepRem (n : ℕ) : Fin 5 → LaurentPolynomial ℤ :=
  let p := (2 ^ n : ℤ); let M := modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n)
  ![(LaurentPolynomial.T (-1 - 6 * p) + LaurentPolynomial.T (-1 - 5 * p) +
      LaurentPolynomial.T (-5 * p) + 3 * LaurentPolynomial.T (-4 * p) +
      LaurentPolynomial.T (-3 * p) + LaurentPolynomial.T (1 - 3 * p)) * M,
    (LaurentPolynomial.T (-1 - 4 * p) + LaurentPolynomial.T (-1 - 3 * p) +
      LaurentPolynomial.T (-3 * p)) * M, 0,
    (LaurentPolynomial.T (3 * p) + LaurentPolynomial.T (1 + 3 * p) +
      LaurentPolynomial.T (1 + 4 * p)) * M,
    (LaurentPolynomial.T (-1 + 3 * p) + LaurentPolynomial.T (3 * p) +
      3 * LaurentPolynomial.T (4 * p) + LaurentPolynomial.T (5 * p) +
      LaurentPolynomial.T (1 + 5 * p) + LaurentPolynomial.T (1 + 6 * p)) * M]
private theorem T_mul_seven_norm (a p : ℤ) :
    LaurentPolynomial.T a * (LaurentPolynomial.T (-1 - 2 * p) + LaurentPolynomial.T (-1 - p) +
      LaurentPolynomial.T (-p) + (3 : LaurentPolynomial ℤ) + LaurentPolynomial.T p +
      LaurentPolynomial.T (1 + p) + LaurentPolynomial.T (1 + 2 * p)) =
    LaurentPolynomial.T (a - 1 - 2 * p) + LaurentPolynomial.T (a - 1 - p) +
      LaurentPolynomial.T (a - p) + 3 * LaurentPolynomial.T a + LaurentPolynomial.T (a + p) +
      LaurentPolynomial.T (a + 1 + p) + LaurentPolynomial.T (a + 1 + 2 * p) := by
  simp only [mul_add, ← LaurentPolynomial.T_add, mul_comm (LaurentPolynomial.T a) 3]
  rw [show a + (-1 - 2 * p) = a - 1 - 2 * p by ring, show a + (-1 - p) = a - 1 - p by ring,
    show a + -p = a - p by ring, show a + (1 + p) = a + 1 + p by ring,
    show a + (1 + 2 * p) = a + 1 + 2 * p by ring]
private theorem psiState_succ_eq_mulVec_add_rem (n : ℕ) (j : Fin 5) :
    psiState (n + 1) j = (transferMatrixB *ᵥ psiState n) j + psiStepRem n j := by
  set p := (2 ^ n : ℤ); set M := modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n)
  have hpsi : ∀ k : Fin 5, psiState n k = LaurentPolynomial.T (psiIdx k * p) * M := fun k ↦ by
    rw [psiState_apply]
  have hM : modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n) = M := rfl
  have hp : (2 ^ n : ℤ) = p := rfl
  rw [psiState_apply, modSternLaurent_succ_mul_invert,
    show (2 ^ (n + 1) : ℤ) = 2 * p by dsimp [p]; rw [pow_succ'], hM, hp, ← mul_assoc,
    T_mul_seven_norm]
  fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
      psiStepRem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      psiIdx_zero, psiIdx_one, psiIdx_two, psiIdx_three, psiIdx_four] <;>
    simp only [Fin.sum_univ_five, transferMatrixB_zero, transferMatrixB_one, transferMatrixB_two,
      transferMatrixB_three, transferMatrixB_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hpsi, psiIdx_zero, psiIdx_one, psiIdx_two, psiIdx_three, psiIdx_four,
      zero_mul, add_zero, zero_add, hM, hp, LaurentPolynomial.T_zero, one_mul, mul_one]
  · rw [show (-2 : ℤ) * (2 * p) = -4 * p by ring, show (-4 * p) - 1 - 2 * p = -1 - 6 * p by ring,
      show (-4 * p) - 1 - p = -1 - 5 * p by ring, show (-4 * p) - p = -5 * p by ring,
      show (-4 * p) + p = -3 * p by ring, show (-4 * p) + 1 + p = 1 - 3 * p by ring,
      show (-4 * p) + 1 + 2 * p = 1 + -2 * p by ring, ← mul_assoc (LaurentPolynomial.T 1),
      ← LaurentPolynomial.T_add]; ring
  · simp only [add_mul, ← mul_assoc, ← LaurentPolynomial.T_add]
    rw [one_mul, show (-1 : ℤ) * 2 * p = -2 * p by ring,
      show (-2 * p) - 1 - 2 * p = -1 - 4 * p by ring, show (-2 * p) - 1 - p = -1 - 3 * p by ring,
      show (-2 * p) - p = -3 * p by ring, show (-2 * p) + p = -1 * p by ring,
      show (-2 * p) + 1 + p = 1 + -1 * p by ring, show (-2 * p) + 1 + 2 * p = 1 by ring]; ring
  · simp only [add_mul, ← mul_assoc, ← LaurentPolynomial.T_add]
    rw [show (0 : ℤ) - 1 - 2 * p = -1 - 2 * p by ring, show (0 : ℤ) - 1 - p = -1 - p by ring,
      show (0 : ℤ) - p = -p by ring, show (-1 : ℤ) + -2 * p = -1 - 2 * p by ring,
      show (-1 : ℤ) + -1 * p = -1 - p by ring, show (-1 : ℤ) * p = -p by ring]; ring
  · simp only [add_mul, ← mul_assoc, ← LaurentPolynomial.T_add]
    rw [show 2 * p - 1 - 2 * p = -1 by ring, show 2 * p - 1 - p = -1 + p by ring,
      show 2 * p - p = p by ring, show 2 * p + p = 3 * p by ring,
      show 2 * p + 1 + p = 1 + 3 * p by ring, show 2 * p + 1 + 2 * p = 1 + 4 * p by ring]; ring
  · rw [show (2 : ℤ) * (2 * p) = 4 * p by ring, show 4 * p - 1 - 2 * p = -1 + 2 * p by ring,
      show 4 * p - 1 - p = -1 + 3 * p by ring, show 4 * p - p = 3 * p by ring,
      show 4 * p + p = 5 * p by ring, show 4 * p + 1 + p = 1 + 5 * p by ring,
      show 4 * p + 1 + 2 * p = 1 + 6 * p by ring,
      ← mul_assoc (LaurentPolynomial.T (-1)) (LaurentPolynomial.T (2 * p)) M,
      ← LaurentPolynomial.T_add]; ring
private theorem coeff_transferMatrixB_eq_zero_of_abs_gt (i j : Fin 5) (d : ℤ)
    (hd : d < -1 ∨ 1 < d) : (transferMatrixB i j).coeff d = 0 := by
  have h3 : (3 : LaurentPolynomial ℤ) = LaurentPolynomial.C 3 * 1 := by simp
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      transferMatrixB_zero, transferMatrixB_one, transferMatrixB_two,
      transferMatrixB_three, transferMatrixB_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h3, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.T_apply, LaurentPolynomial.coeff_one]
  all_goals rcases hd with hlt | hgt <;>
    simp [show (1 : ℤ) ≠ d by omega, show (-1 : ℤ) ≠ d by omega, show d ≠ 0 by omega]
private theorem laurent_eq_sum_supp (L : LaurentPolynomial ℤ) :
    L = ∑ i ∈ L.coeff.support, LaurentPolynomial.C (L.coeff i) * LaurentPolynomial.T i := by
  ext a; simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_apply', Finset.sum_eq_single a (fun b _ hb ↦ Finsupp.single_eq_of_ne' hb)]
  · simp
  · intro ha; rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp ha]
private theorem coeff_mul_eq_zero_of_outside {P Q : LaurentPolynomial ℤ} {a₁ b₁ a₂ b₂ d : ℤ}
    (hP : ∀ x : ℤ, x < a₁ ∨ b₁ < x → P.coeff x = 0)
    (hQ : ∀ y : ℤ, y < a₂ ∨ b₂ < y → Q.coeff y = 0)
    (hd : d < a₁ + a₂ ∨ b₁ + b₂ < d) : (P * Q).coeff d = 0 := by
  conv_lhs => rw [laurent_eq_sum_supp P, laurent_eq_sum_supp Q]
  rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [show LaurentPolynomial.C (P.coeff x) * LaurentPolynomial.T x *
      (LaurentPolynomial.C (Q.coeff y) * LaurentPolynomial.T y) =
      LaurentPolynomial.C (P.coeff x * Q.coeff y) * LaurentPolynomial.T (x + y) by
    rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add],
    LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
  by_cases hxy : x + y = d
  · by_cases hx : x < a₁ ∨ b₁ < x
    · rw [hP x hx, zero_mul, zero_mul]
    · push Not at hx
      rw [hQ y (by rcases hd with hlt | hgt <;> [left; right] <;> omega), mul_zero, zero_mul]
  · rw [ite_eq_right hxy, mul_zero]
private theorem coeff_transferMatrixB_pow_eq_zero_of_outside (k : ℕ) (i j : Fin 5) (d : ℤ)
    (hd : d < -(k : ℤ) ∨ (k : ℤ) < d) : ((transferMatrixB ^ k) i j).coeff d = 0 := by
  induction k generalizing i j d with
  | zero =>
    rw [pow_zero]; by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, LaurentPolynomial.coeff_one]
      exact ite_eq_right (by omega)
    · rw [Matrix.one_apply_ne hij, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    exact Finset.sum_eq_zero fun r _ ↦ coeff_mul_eq_zero_of_outside (ih i r)
      (coeff_transferMatrixB_eq_zero_of_abs_gt r j) (by push_cast at hd; omega)
private theorem coeff_modSternNorm_eq_zero_of_outside (n : ℕ) (d : ℤ)
    (hd : d < -((2 : ℤ) ^ (n + 1) - 2 + (n : ℤ)) ∨ (2 : ℤ) ^ (n + 1) - 2 + (n : ℤ) < d) :
    (modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n)).coeff d = 0 := by
  have hpow_nat : 2 ≤ 2 ^ (n + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
  have hD_eq : ((2 ^ (n + 1) - 2 + n : ℕ) : ℤ) = (2 : ℤ) ^ (n + 1) - 2 + (n : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sub hpow_nat]; push_cast; rfl
  have hG : ∀ x : ℤ, x < 0 ∨ (2 : ℤ) ^ (n + 1) - 2 + (n : ℤ) < x →
      (modSternLaurent n).coeff x = 0 := fun x hx ↦
    hx.elim coeff_modSternLaurent_eq_zero_of_lt_zero
      (fun h ↦ coeff_modSternLaurent_eq_zero_of_gt (by omega))
  have hGinv : ∀ y : ℤ, y < -((2 : ℤ) ^ (n + 1) - 2 + (n : ℤ)) ∨ 0 < y →
      (LaurentPolynomial.invert (modSternLaurent n)).coeff y = 0 := fun y hy ↦ by
    rw [LaurentPolynomial.invert_apply]
    exact hy.elim (fun h ↦ coeff_modSternLaurent_eq_zero_of_gt (by omega))
      (fun h ↦ coeff_modSternLaurent_eq_zero_of_lt_zero (by omega))
  exact coeff_mul_eq_zero_of_outside hG hGinv (by omega)
private theorem constTerm_B_pow_mul_shift_norm_eq_zero {k n : ℕ}
    (hkn : (k : ℤ) + 1 < (2 : ℤ) ^ n + 2 - (n : ℤ)) (i j : Fin 5) {s : ℤ}
    (hs : s ≤ 1 - 3 * (2 ^ n : ℤ) ∨ 3 * (2 ^ n : ℤ) - 1 ≤ s) :
    constTerm ℤ (((transferMatrixB ^ k) i j) * (LaurentPolynomial.T s *
      (modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n)))) = 0 := by
  rw [constTerm_apply]; set D := (2 : ℤ) ^ (n + 1) - 2 + (n : ℤ)
  have h2 : (2 : ℤ) ^ (n + 1) = 2 * (2 ^ n : ℤ) := by rw [pow_succ']
  have hshift : ∀ y : ℤ, y < s - D ∨ s + D < y →
      (LaurentPolynomial.T s *
        (modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n))).coeff y = 0 :=
    fun y hy ↦ by
      rw [LaurentPolynomial.coeff_T_mul]
      exact coeff_modSternNorm_eq_zero_of_outside n (y - s) (by omega)
  refine coeff_mul_eq_zero_of_outside (coeff_transferMatrixB_pow_eq_zero_of_outside k i j) hshift ?_
  dsimp [D]; rw [h2]; rcases hs with hle | hge <;> [right; left] <;> omega
private theorem constTerm_B_pow_mul_psiStepRem_eq_zero {k n : ℕ}
    (hkn : (k : ℤ) + 1 < (2 : ℤ) ^ n + 2 - (n : ℤ)) (i j : Fin 5) :
    constTerm ℤ (((transferMatrixB ^ k) i j) * psiStepRem n j) = 0 := by
  have hp : (1 : ℤ) ≤ (2 ^ n : ℤ) := by exact_mod_cast Nat.one_le_pow n 2 (by omega)
  have h3_eq : ∀ X : LaurentPolynomial ℤ, (3 : LaurentPolynomial ℤ) * X = X + X + X :=
    fun X ↦ by ring
  fin_cases j
  · dsimp only [Fin.zero_eta, psiStepRem, Matrix.cons_val_zero]
    simp only [h3_eq, add_mul, mul_add, map_add]
    repeat rw [constTerm_B_pow_mul_shift_norm_eq_zero hkn i 0 (by left; omega)]
    simp
  · dsimp only [Fin.mk_one, psiStepRem, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp only [add_mul, mul_add, map_add]
    repeat rw [constTerm_B_pow_mul_shift_norm_eq_zero hkn i 1 (by left; omega)]
    simp
  · simp [Fin.reduceFinMk, psiStepRem]
  · dsimp only [Fin.reduceFinMk, psiStepRem, Matrix.cons_val]
    simp only [add_mul, mul_add, map_add]
    repeat rw [constTerm_B_pow_mul_shift_norm_eq_zero hkn i 3 (by right; omega)]
    simp
  · dsimp only [Fin.reduceFinMk, psiStepRem, Matrix.cons_val]
    simp only [h3_eq, add_mul, mul_add, map_add]
    repeat rw [constTerm_B_pow_mul_shift_norm_eq_zero hkn i 4 (by right; omega)]
    simp
private theorem constTerm_psiState_step {k n : ℕ}
    (hkn : (k : ℤ) + 1 < (2 : ℤ) ^ n + 2 - (n : ℤ)) (i : Fin 5) :
    constTerm ℤ (((transferMatrixB ^ k) *ᵥ psiState (n + 1)) i) =
      constTerm ℤ (((transferMatrixB ^ (k + 1)) *ᵥ psiState n) i) := by
  have hpsi : psiState (n + 1) = transferMatrixB *ᵥ psiState n + psiStepRem n :=
    funext (psiState_succ_eq_mulVec_add_rem n)
  rw [hpsi, Matrix.mulVec_add, Pi.add_apply, map_add, Matrix.mulVec_mulVec, ← pow_succ]
  have hrem : constTerm ℤ (((transferMatrixB ^ k) *ᵥ psiStepRem n) i) = 0 := by
    rw [Matrix.mulVec, dotProduct, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ constTerm_B_pow_mul_psiStepRem_eq_zero hkn i j
  rw [hrem, add_zero]
private theorem ctUVX_phiState_step {K : Type*} [Field K] {k n : ℕ}
    (hkn : (k : ℤ) + 1 < (2 : ℤ) ^ n + 2 - (n : ℤ)) (i : Fin 5) :
    ctUVX K (((transferMatrixA K ^ k) *ᵥ phiState K (n + 1)) i) =
      ctUVX K (((transferMatrixA K ^ (k + 1)) *ᵥ phiState K n) i) := by
  rw [ctUVX_eq_ctU1_ctUV, ctUVX_eq_ctU1_ctUV, ctUV_transferMatrixA_pow_mulVec_phiState,
    ctUV_transferMatrixA_pow_mulVec_phiState, ctU1_laurentPolyToSeries, ctU1_laurentPolyToSeries,
    constTerm_psiState_step hkn i]
/-- Conditional recurrence $\mathrm{CT}_{u, v, x} \Phi_{m+n} = \mathrm{CT}_{u, v, x} (A^m \Phi_n)$
over any field $K$ whenever $m < 2^n + 2 - n$. -/
theorem ctUVX_phiState_add {K : Type*} [Field K] {m n : ℕ}
    (hmn : (m : ℤ) < (2 : ℤ) ^ n + 2 - (n : ℤ)) :
    (fun i ↦ ctUVX K (phiState K (m + n) i)) =
      (fun i ↦ ctUVX K (((transferMatrixA K ^ m) *ᵥ phiState K n) i)) := by
  induction m generalizing n with
  | zero => ext i; simp
  | succ m ih =>
    have hpow_pos : (1 : ℤ) ≤ (2 : ℤ) ^ n := one_le_pow₀ (by omega)
    have hpow_succ : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by rw [pow_succ']
    have hm_bound : (m : ℤ) < (2 : ℤ) ^ (n + 1) + 2 - ((n + 1 : ℕ) : ℤ) := by
      push_cast at hmn ⊢; omega
    have hstep_bound : (m : ℤ) + 1 < (2 : ℤ) ^ n + 2 - (n : ℤ) := by push_cast at hmn; exact hmn
    ext i; rw [show m + 1 + n = m + (n + 1) by omega, congr_fun (ih hm_bound) i,
      ctUVX_phiState_step hstep_bound i]
/-- Specialization of `ctUVX_phiState_add` to $\mathbb{R}(\!(u)\!)(\!(x)\!)(\!(v)\!)$. -/
theorem ctUVX_phiState_add_real {m n : ℕ} (hmn : (m : ℤ) < (2 : ℤ) ^ n + 2 - (n : ℤ)) :
    (fun i ↦ ctUVX ℝ (phiState ℝ (m + n) i)) =
      (fun i ↦ ctUVX ℝ (((transferMatrixA ℝ ^ m) *ᵥ phiState ℝ n) i)) := ctUVX_phiState_add hmn
/-- Conditional transfer matrix identity $\mathrm{CT}_x \Psi_{m+n} = \mathrm{CT}_x (B^m \Psi_n)$
over $\mathbb{Z}[x, x^{-1}]$ whenever $m < 2^n + 2 - n$, deduced via $\mathrm{CT}_{u, v}$. -/
theorem constTerm_psiState_add {m n : ℕ} (hmn : (m : ℤ) < (2 : ℤ) ^ n + 2 - (n : ℤ)) :
    (fun i ↦ constTerm ℤ (psiState (m + n) i)) =
      (fun i ↦ constTerm ℤ (((transferMatrixB ^ m) *ᵥ psiState n) i)) := by
  ext i; have hQ := congr_fun (ctUVX_phiState_add (K := ℚ) hmn) i
  rw [ctUVX_eq_ctU1_ctUV, ctUVX_eq_ctU1_ctUV, ctUV_phiState,
    ctUV_transferMatrixA_pow_mulVec_phiState, ctU1_laurentPolyToSeries,
    ctU1_laurentPolyToSeries] at hQ
  exact_mod_cast hQ
/-- Constant-term representation $\omega(10000) = \mathrm{CT}_x (\Psi_{10000})_2$. -/
theorem omegaSeq_10000_eq_constTerm_psiState :
    (omegaSeq 10000 : ℤ) = constTerm ℤ (psiState 10000 2) := (constTerm_psiState_two 10000).symm
/-- Conditional transfer matrix reduction $\omega(10000) = \mathrm{CT}_x (B^{9986} \Psi_{14})_2$. -/
theorem omegaSeq_10000_eq_constTerm_transferMatrixB :
    (omegaSeq 10000 : ℤ) = constTerm ℤ (((transferMatrixB ^ 9986) *ᵥ psiState 14) 2) := by
  have hbound : (9986 : ℤ) < (2 : ℤ) ^ 14 + 2 - (14 : ℤ) := by norm_num
  rw [omegaSeq_10000_eq_constTerm_psiState, show (10000 : ℕ) = 9986 + 14 from rfl,
    congr_fun (constTerm_psiState_add hbound) 2]

/-! ### Computable coefficient mirrors, boundary sharpness, and $\omega(0), \dots, \omega(20)$ -/

private def gCoeffs : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => let xs := gCoeffs n; let s1 := 2 ^ n + 1; let s2 := 2 ^ (n + 1) + 1
    (List.range (xs.length + s2)).map fun k ↦ xs.getD k 0 +
      (if s1 ≤ k then xs.getD (k - s1) 0 else 0) + (if s2 ≤ k then xs.getD (k - s2) 0 else 0)
private theorem length_gCoeffs (n : ℕ) : (gCoeffs n).length = 2 ^ (n + 1) - 1 + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gCoeffs, List.length_map, List.length_range, ih]
    have hpow : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by omega)
    have hpow2 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ']; ring
    omega
private theorem getD_map_range {α : Type*} (L : ℕ) (f : ℕ → α) (d : α) (k : ℕ) :
    ((List.range L).map f).getD k d = if k < L then f k else d := by
  rw [List.getD_eq_getElem?_getD]; by_cases hk : k < L
  · rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem_map, List.getElem_range,
      Option.getD_some, ite_eq_left hk]
  · rw [List.getElem?_eq_none (by simpa using not_lt.mp hk), Option.getD_none, ite_eq_right hk]
private theorem getD_gCoeffs_eq_coeff (n k : ℕ) :
    ((gCoeffs n).getD k 0 : ℤ) = (modSternPoly n).coeff k := by
  induction n generalizing k with
  | zero => rw [modSternPoly_zero, gCoeffs]; cases k with
    | zero => simp
    | succ k => rw [show [1].getD (k + 1) 0 = 0 from rfl, Nat.cast_zero, Polynomial.coeff_one,
        ite_eq_right (Nat.succ_ne_zero k)]
  | succ n ih =>
    simp only [gCoeffs, getD_map_range]; set s1 := 2 ^ n + 1; set s2 := 2 ^ (n + 1) + 1
    by_cases hk : k < (gCoeffs n).length + s2
    · rw [ite_eq_left hk, modSternPoly_succ,
        show modSternPoly n * (1 + Polynomial.X ^ s1 + Polynomial.X ^ s2) = modSternPoly n +
          modSternPoly n * Polynomial.X ^ s1 + modSternPoly n * Polynomial.X ^ s2 by ring,
        Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
        Polynomial.coeff_mul_X_pow']
      push_cast; rw [ih k]; congr 1
      · congr 1; split_ifs with h1 <;> [exact ih (k - s1); rfl]
      · split_ifs with h2 <;> [exact ih (k - s2); rfl]
    · rw [ite_eq_right hk, Nat.cast_zero]; symm; apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [natDegree_modSternPoly]; rw [length_gCoeffs] at hk
      have hpow : 2 ≤ 2 ^ (n + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
      have hpow2 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ']; ring
      dsimp [s2] at hk; omega
private def mAutoCorr (xs : List ℕ) (d : ℕ) : ℤ :=
  ((List.range xs.length).map fun k ↦ (xs.getD (k + d) 0 : ℤ) * (xs.getD k 0 : ℤ)).sum
private theorem sum_range_eq_list_sum (L : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range L, f k = ((List.range L).map f).sum := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp
private theorem coeff_modSternNorm_eq_mAutoCorr (n : ℕ) (d : ℤ) :
    (modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n)).coeff d =
      mAutoCorr (gCoeffs n) d.natAbs := by
  have hsymm : ∀ z : ℤ,
      (modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n)).coeff (-z) =
        (modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n)).coeff z := fun z ↦ by
    rw [← LaurentPolynomial.invert_apply, map_mul,
      LaurentPolynomial.involutive_invert (modSternLaurent n), mul_comm]
  suffices hnat : ∀ m : ℕ,
      (modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n)).coeff (m : ℤ) =
        mAutoCorr (gCoeffs n) m by
    rcases Int.natAbs_eq d with hd | hd
    · conv_lhs => rw [hd]; exact hnat d.natAbs
    · conv_lhs => rw [hd]; rw [hsymm, hnat]
  intro m; set L := (gCoeffs n).length
  have hL_bound : 2 ^ (n + 1) - 2 + n < L := by
    dsimp [L]; rw [length_gCoeffs]
    have hpow : 2 ≤ 2 ^ (n + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
    omega
  have hG_sum : modSternLaurent n = ∑ k ∈ Finset.range L,
      LaurentPolynomial.C ((modSternPoly n).coeff k) * LaurentPolynomial.T (k : ℤ) := by
    ext x; rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp_rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, mul_ite, mul_one, mul_zero]
    by_cases hx0 : x < 0
    · rw [coeff_modSternLaurent_eq_zero_of_lt_zero hx0]
      symm; exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
    · lift x to ℕ using (not_lt.mp hx0); rw [coeff_natCast_modSternLaurent]
      by_cases hxL : x < L
      · symm; rw [Finset.sum_eq_single x (fun k _ _ ↦ ite_eq_right (by omega))]
        · exact ite_eq_left rfl
        · intro hx_mem; exact absurd (Finset.mem_range.mpr hxL) hx_mem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_modSternPoly]; omega)]
        symm; refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right ?_
        rw [Finset.mem_range] at hk; omega
  have hinv_sum : LaurentPolynomial.invert (modSternLaurent n) = ∑ j ∈ Finset.range L,
      LaurentPolynomial.C ((modSternPoly n).coeff j) * LaurentPolynomial.T (-(j : ℤ)) := by
    conv_lhs => rw [hG_sum]
    simp [map_sum]
  have hterm : ∀ k j : ℕ,
      (LaurentPolynomial.C ((modSternPoly n).coeff k) * LaurentPolynomial.T (k : ℤ) *
        (LaurentPolynomial.C ((modSternPoly n).coeff j) * LaurentPolynomial.T (-(j : ℤ)))).coeff
          (m : ℤ) = if (k : ℤ) - (j : ℤ) = (m : ℤ) then
          (modSternPoly n).coeff k * (modSternPoly n).coeff j else 0 := fun k j ↦ by
    rw [show LaurentPolynomial.C ((modSternPoly n).coeff k) * LaurentPolynomial.T (k : ℤ) *
        (LaurentPolynomial.C ((modSternPoly n).coeff j) * LaurentPolynomial.T (-(j : ℤ))) =
        LaurentPolynomial.C ((modSternPoly n).coeff k * (modSternPoly n).coeff j) *
          LaurentPolynomial.T ((k : ℤ) - (j : ℤ)) by
      rw [mul_mul_mul_comm, ← map_mul LaurentPolynomial.C, ← LaurentPolynomial.T_sub],
      LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, mul_ite, mul_one, mul_zero]
  rw [hinv_sum]; conv_lhs => rw [hG_sum]
  rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', hterm]
  have hinner : ∀ j ∈ Finset.range L, (∑ k ∈ Finset.range L, if (k : ℤ) - (j : ℤ) = (m : ℤ) then
        (modSternPoly n).coeff k * (modSternPoly n).coeff j else 0) =
        (modSternPoly n).coeff (j + m) * (modSternPoly n).coeff j := fun j _ ↦ by
    by_cases hjm : j + m < L
    · rw [Finset.sum_eq_single (j + m) (fun k _ _ ↦ ite_eq_right (by omega))]
      · exact ite_eq_left (by omega)
      · intro hmem; exact absurd (Finset.mem_range.mpr hjm) hmem
    · have hc0 : (modSternPoly n).coeff (j + m) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_modSternPoly]; omega)
      rw [hc0, zero_mul]; refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right ?_
      rw [Finset.mem_range] at hk; omega
  rw [Finset.sum_comm, Finset.sum_congr rfl hinner, sum_range_eq_list_sum]
  dsimp [L, mAutoCorr]; simp only [getD_gCoeffs_eq_coeff]
/-- Sharpness of the degree bound $m < 2^n + 2 - n$: at $n = 1$ and $m = 3 = 2^1 + 2 - 1$,
$\mathrm{CT}_x \Psi_{3+1} \ne \mathrm{CT}_x (B^3 \Psi_1)$ (component `0` equals $2$ vs $1$). -/
theorem constTerm_psiState_ne_at_boundary :
    (fun i ↦ constTerm ℤ (psiState (3 + 1) i)) ≠
      (fun i ↦ constTerm ℤ (((transferMatrixB ^ 3) *ᵥ psiState 1) i)) := by
  intro h; have h0 := congr_fun h 0
  have hlhs : constTerm ℤ (psiState (3 + 1) 0) = 2 := by
    rw [constTerm_apply, psiState_apply, psiIdx_zero, LaurentPolynomial.coeff_T_mul,
      coeff_modSternNorm_eq_mAutoCorr]; rfl
  have hmul0 : ∀ v : Fin 5 → LaurentPolynomial ℤ,
      (transferMatrixB *ᵥ v) 0 = LaurentPolynomial.T 1 * v 0 := fun v ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  have hrhs : constTerm ℤ (((transferMatrixB ^ 3) *ᵥ psiState 1) 0) = 1 := by
    have hpow3 : transferMatrixB ^ 3 *ᵥ psiState 1 =
        transferMatrixB *ᵥ (transferMatrixB *ᵥ (transferMatrixB *ᵥ psiState 1)) := by
      rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hpow3, hmul0, hmul0, hmul0, constTerm_apply, psiState_apply, psiIdx_zero, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add, LaurentPolynomial.coeff_T_mul, coeff_modSternNorm_eq_mAutoCorr]
    rfl
  rw [hlhs, hrhs] at h0; omega
private structure Vec5 (α : Type*) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
private def Vec5.get {α : Type*} (w : Vec5 α) : Fin 5 → α
  | ⟨0, _⟩ => w.v0 | ⟨1, _⟩ => w.v1 | ⟨2, _⟩ => w.v2 | ⟨3, _⟩ => w.v3 | ⟨4, _⟩ => w.v4
private def psi5Comp (xs : List ℕ) (s : ℤ) : List ℤ :=
  (List.range 31).map fun idx ↦ mAutoCorr xs (Int.ofNat idx - 15 - s * 32).natAbs
private def psi5FromG (xs : List ℕ) : Vec5 (List ℤ) :=
  ⟨psi5Comp xs (-2), psi5Comp xs (-1), psi5Comp xs 0, psi5Comp xs 1, psi5Comp xs 2⟩
private def bShrinkStep (w : Vec5 (List ℤ)) : Vec5 (List ℤ) :=
  let L := w.v0.length - 2
  let a0 := w.v0; let a1 := w.v1; let a2 := w.v2; let a3 := w.v3; let a4 := w.v4
  ⟨(List.range L).map fun idx ↦ a0.getD idx 0,
   (List.range L).map fun idx ↦
     3 * a0.getD (idx + 1) 0 + a1.getD idx 0 + a1.getD (idx + 1) 0 + a2.getD idx 0,
   (List.range L).map fun idx ↦ a0.getD (idx + 2) 0 + a1.getD (idx + 2) 0 + a1.getD (idx + 1) 0 +
     3 * a2.getD (idx + 1) 0 + a3.getD idx 0 + a3.getD (idx + 1) 0 + a4.getD idx 0,
   (List.range L).map fun idx ↦
     a2.getD (idx + 2) 0 + a3.getD (idx + 2) 0 + a3.getD (idx + 1) 0 + 3 * a4.getD (idx + 1) 0,
   (List.range L).map fun idx ↦ a4.getD (idx + 2) 0⟩
private theorem length_bShrinkStep_v0 (m : ℕ) (hm : m ≤ 15) :
    (bShrinkStep^[m] (psi5FromG (gCoeffs 5))).v0.length = 31 - 2 * m := by
  induction m with
  | zero => simp [psi5FromG, psi5Comp]
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp_apply, bShrinkStep]
    simp only [List.length_map, List.length_range, ih (by omega)]; omega
private theorem coeff_B_pow_psiState5_eq_shrink (m : ℕ) (hm : m ≤ 15) (i : Fin 5) {d : ℤ}
    (hd1 : -(15 - (m : ℤ)) ≤ d) (hd2 : d ≤ 15 - (m : ℤ)) :
    (((transferMatrixB ^ m) *ᵥ psiState 5) i).coeff d =
      ((bShrinkStep^[m] (psi5FromG (gCoeffs 5))).get i).getD (d + (15 - (m : ℤ))).toNat 0 := by
  induction m generalizing i d with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, Function.iterate_zero, id_eq, psiState_apply,
      LaurentPolynomial.coeff_T_mul, coeff_modSternNorm_eq_mAutoCorr, Nat.cast_zero, sub_zero]
    have hidx_lt : (d + 15).toNat < 31 := by omega
    have hidx_cast : Int.ofNat (d + 15).toNat - 15 = d := by
      change ((d + 15).toNat : ℤ) - 15 = d; omega
    have h25 : (2 ^ 5 : ℤ) = 32 := by norm_num
    fin_cases i <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, psi5FromG, Vec5.get] <;>
      rw [psi5Comp, getD_map_range, ite_eq_left hidx_lt, hidx_cast, h25] <;> simp
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp_apply, pow_succ', ← Matrix.mulVec_mulVec]
    set v := (transferMatrixB ^ m) *ᵥ psiState 5; set w := bShrinkStep^[m] (psi5FromG (gCoeffs 5))
    set idx := (d + (15 - ((m + 1 : ℕ) : ℤ))).toNat; have hm_le : m ≤ 15 := by omega
    have hL : w.v0.length - 2 = 31 - 2 * (m + 1) := by
      dsimp [w]; rw [length_bShrinkStep_v0 m hm_le]; omega
    have hidx_lt : idx < w.v0.length - 2 := by rw [hL]; dsimp [idx]; push_cast at hd1 hd2 ⊢; omega
    have hd_s : ∀ s : ℤ, -1 ≤ s → s ≤ 1 → ∀ j : Fin 5,
        (v j).coeff (d + s) = (w.get j).getD (idx + (s + 1).toNat) 0 := fun s hs1 hs2 j ↦ by
      rw [show idx + (s + 1).toNat = (d + s + (15 - (m : ℤ))).toNat by
        dsimp [idx]; push_cast at hd1 ⊢; omega]
      exact ih hm_le j (by push_cast at hd1; omega) (by push_cast at hd2; omega)
    have hd_m1 : ∀ j, (v j).coeff (d - 1) = (w.get j).getD idx 0 := fun j ↦ by
      rw [sub_eq_add_neg]; exact hd_s (-1) (by omega) (by omega) j
    have hd_0 : ∀ j, (v j).coeff d = (w.get j).getD (idx + 1) 0 := fun j ↦ by
      simpa using hd_s 0 (by omega) (by omega) j
    have hd_p1 : ∀ j, (v j).coeff (d + 1) = (w.get j).getD (idx + 2) 0 := fun j ↦ by
      simpa using hd_s 1 (by omega) (by omega) j
    have h3 : (3 : LaurentPolynomial ℤ) = LaurentPolynomial.C 3 := by simp
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec,
        dotProduct, Fin.sum_univ_five, transferMatrixB_zero, transferMatrixB_one,
        transferMatrixB_two, transferMatrixB_three, transferMatrixB_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, zero_add, h3, add_mul, one_mul,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_C_mul,
        LaurentPolynomial.coeff_T_mul, sub_neg_eq_add, hd_m1, hd_0, hd_p1, bShrinkStep, Vec5.get,
        getD_map_range, ite_eq_left hidx_lt] <;> ring
private theorem omegaSeq_eq_mAutoCorr_zero (n : ℕ) :
    (omegaSeq n : ℤ) = mAutoCorr (gCoeffs n) 0 := by
  rw [omegaSeq_eq_constTerm, constTerm_apply, coeff_modSternNorm_eq_mAutoCorr]; rfl
private theorem omegaSeq_add_five_eq_shrink (m : ℕ) (hm : m ≤ 15) :
    (omegaSeq (m + 5) : ℤ) =
      ((bShrinkStep^[m] (psi5FromG (gCoeffs 5))).get 2).getD (15 - m) 0 := by
  have hbound : (m : ℤ) < (2 : ℤ) ^ 5 + 2 - (5 : ℤ) := by omega
  rw [← constTerm_psiState_two, congr_fun (constTerm_psiState_add hbound) 2, constTerm_apply]
  have hidx : ((0 : ℤ) + (15 - (m : ℤ))).toNat = 15 - m := by omega
  simpa [hidx] using coeff_B_pow_psiState5_eq_shrink m hm 2 (d := 0) (by omega) (by omega)
/-- Table of the first $21$ values $\omega(0), \dots, \omega(20)$ of the sum of squared
coefficients of $G_n(x)$. -/
def omegaInitialTable : Fin 21 → ℕ :=
  ![1, 3, 13, 55, 249, 1121, 5025, 22607, 101931, 460877, 2088687, 9482763, 43109307, 196163983,
    893222041, 4069162197, 18543631161, 84525140297, 385343891847, 1756959373157,
    8011450183181]
/-- Definitional unfolding of `omegaInitialTable`. -/
theorem omegaInitialTable_def : omegaInitialTable =
    ![1, 3, 13, 55, 249, 1121, 5025, 22607, 101931, 460877, 2088687, 9482763, 43109307,
      196163983, 893222041, 4069162197, 18543631161, 84525140297, 385343891847,
      1756959373157, 8011450183181] := by rfl
private def g5Literal : List ℕ :=
  [1, 0, 1, 2, 0, 3, 1, 2, 3, 2, 2, 3, 5, 1, 5, 2, 3, 6, 1, 4, 6, 3, 7, 4, 5, 7, 4, 4, 5, 8, 2,
   7, 3, 5, 6, 2, 5, 4, 6, 5, 5, 6, 6, 4, 5, 7, 4, 6, 4, 4, 6, 2, 3, 4, 3, 4, 3, 3, 4, 2, 2, 2,
   3, 1, 2, 1, 1, 1]
private theorem gCoeffs_five_eq : gCoeffs 5 = g5Literal := by rfl
private def psi5Shrink0 : Vec5 (List ℤ) :=
  ⟨[90, 101, 72, 68, 63, 48, 46, 35, 30, 22, 22, 13, 11, 10, 4, 5, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0],
   [828, 725, 756, 714, 684, 679, 618, 619, 592, 567, 521, 529, 481, 468, 455, 391, 438, 366, 352,
    348, 302, 300, 269, 243, 227, 220, 182, 171, 164, 131, 131],
   [799, 873, 836, 895, 905, 877, 955, 950, 944, 952, 1013, 954, 1025, 1010, 944, 1121, 944, 1010,
    1025, 954, 1013, 952, 944, 950, 955, 877, 905, 895, 836, 873, 799],
   [131, 131, 164, 171, 182, 220, 227, 243, 269, 300, 302, 348, 352, 366, 438, 391, 455, 468, 481,
    529, 521, 567, 592, 619, 618, 679, 684, 714, 756, 725, 828],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 5, 4, 10, 11, 13, 22, 22, 30, 35, 46, 48, 63, 68,
    72, 101, 90]⟩
private def psi5Shrink5 : Vec5 (List ℤ) :=
  ⟨[90, 101, 72, 68, 63, 48, 46, 35, 30, 22, 22, 13, 11, 10, 4, 5, 2, 1, 1, 0, 0],
   [794727, 789088, 795498, 796873, 794222, 793424, 800235, 796119, 802259, 801677, 794411, 813927,
    798378, 796845, 798966, 790600, 792797, 785776, 781320, 781427, 781717],
   [1997159, 2020278, 2021119, 2016869, 2021461, 2040987, 2030581, 2051425, 2046969, 2037269,
    2088687, 2037269, 2046969, 2051425, 2030581, 2040987, 2021461, 2016869, 2021119, 2020278,
    1997159],
   [781717, 781427, 781320, 785776, 792797, 790600, 798966, 796845, 798378, 813927, 794411, 801677,
    802259, 796119, 800235, 793424, 794222, 796873, 795498, 789088, 794727],
   [0, 0, 1, 1, 2, 5, 4, 10, 11, 13, 22, 22, 30, 35, 46, 48, 63, 68, 72, 101, 90]⟩
private def psi5Shrink10 : Vec5 (List ℤ) :=
  ⟨[90, 101, 72, 68, 63, 48, 46, 35, 30, 22, 22],
   [1561154418, 1567004448, 1570144681, 1575508335, 1578411853, 1580102091, 1587970148,
    1583451481, 1580344907, 1578284650, 1573165122],
   [4018389895, 4025627959, 4039623632, 4045611653, 4051374697, 4069162197, 4051374697,
    4045611653, 4039623632, 4025627959, 4018389895],
   [1573165122, 1578284650, 1580344907, 1583451481, 1587970148, 1580102091, 1578411853,
    1575508335, 1570144681, 1567004448, 1561154418],
   [22, 22, 30, 35, 46, 48, 63, 68, 72, 101, 90]⟩
private theorem psi5Shrink0_eq : psi5FromG (gCoeffs 5) = psi5Shrink0 := by rw [gCoeffs_five_eq]; rfl
private theorem bShrinkStep5_0 : bShrinkStep^[5] psi5Shrink0 = psi5Shrink5 := by rfl
private theorem bShrinkStep5_5 : bShrinkStep^[5] psi5Shrink5 = psi5Shrink10 := by rfl
private theorem bShrinkStep10_0 : bShrinkStep^[10] psi5Shrink0 = psi5Shrink10 := by
  rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, bShrinkStep5_0, bShrinkStep5_5]
private theorem omega_shrink5 (r : ℕ) (hr : r < 5) :
    (omegaSeq (r + 10) : ℤ) = ((bShrinkStep^[r] psi5Shrink5).get 2).getD (10 - r) 0 := by
  rw [show r + 10 = (r + 5) + 5 by omega, omegaSeq_add_five_eq_shrink (r + 5) (by omega),
    psi5Shrink0_eq, Function.iterate_add_apply, bShrinkStep5_0, show 15 - (r + 5) = 10 - r by omega]
private theorem omega_shrink10 (r : ℕ) (hr : r ≤ 5) :
    (omegaSeq (r + 15) : ℤ) = ((bShrinkStep^[r] psi5Shrink10).get 2).getD (5 - r) 0 := by
  rw [show r + 15 = (r + 10) + 5 by omega, omegaSeq_add_five_eq_shrink (r + 10) (by omega),
    psi5Shrink0_eq, Function.iterate_add_apply, bShrinkStep10_0,
    show 15 - (r + 10) = 5 - r by omega]
private theorem omega_table_0_4 (k : ℕ) (hk : k < 5) :
    (omegaSeq k : ℤ) = (omegaInitialTable ⟨k, by omega⟩ : ℤ) := by
  rw [omegaSeq_eq_mAutoCorr_zero]; interval_cases k <;> rfl
private theorem omega_table_5_9 (r : ℕ) (hr : r < 5) :
    (omegaSeq (r + 5) : ℤ) = (omegaInitialTable ⟨r + 5, by omega⟩ : ℤ) := by
  rw [omegaSeq_add_five_eq_shrink r (by omega), psi5Shrink0_eq]; interval_cases r <;> rfl
private theorem omega_table_10_14 (r : ℕ) (hr : r < 5) :
    (omegaSeq (r + 10) : ℤ) = (omegaInitialTable ⟨r + 10, by omega⟩ : ℤ) := by
  rw [omega_shrink5 r hr]; interval_cases r <;> rfl
private theorem omega_table_15_20 (r : ℕ) (hr : r ≤ 5) :
    (omegaSeq (r + 15) : ℤ) = (omegaInitialTable ⟨r + 15, by omega⟩ : ℤ) := by
  rw [omega_shrink10 r hr]; interval_cases r <;> rfl
/-- Verification of all $21$ initial values $\omega(0), \dots, \omega(20)$. -/
theorem omegaSeq_eq_omegaInitialTable (k : Fin 21) : omegaSeq k.1 = omegaInitialTable k := by
  suffices h : (omegaSeq k.1 : ℤ) = (omegaInitialTable k : ℤ) from Int.ofNat.inj h
  rcases k with ⟨k, hk⟩; by_cases h04 : k < 5
  · exact omega_table_0_4 k h04
  · by_cases h59 : k < 10
    · simpa [show k - 5 + 5 = k by omega] using omega_table_5_9 (k - 5) (by omega)
    · by_cases h1014 : k < 15
      · simpa [show k - 10 + 10 = k by omega] using omega_table_10_14 (k - 10) (by omega)
      · simpa [show k - 15 + 15 = k by omega] using omega_table_15_20 (k - 15) (by omega)

end Papers.arxiv_2506_13375

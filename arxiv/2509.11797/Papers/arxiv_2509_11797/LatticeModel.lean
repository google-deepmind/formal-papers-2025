module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Multilinear

/-!
# Modified Rational Six-Vertex Model on a Rectangular Lattice

This module formalizes the foundational notation, quantum-integrable algebraic structure, and
partition function of the inhomogeneous modified rational six-vertex (MR6V) model on an `n × m`
rectangular lattice in Lean with standard axioms.

## Main declarations

- `ratG`, `ratF`, `ratH`, `phiBeta`, `phiOne`, `psiPoly`, `prodRight`, `prodLeft`, `prodPair`,
  `prodOmitRight`, `prodOmitLeft`, `vdmDelta`, `vdmDeltaPrime`: auxiliary rational functions,
  tuple product shorthands, and scaled Vandermonde products.
- `SpinSpace`, `ketUp`, `ketDown`, `spinPair`, `spinDual`, `rankOneTwist`, `twistBeta`:
  two-dimensional spin space `ℂ²`, canonical basis states, algebraic bilinear pairing, rank-one
  boundary twist matrices, and boundary parameter `β`.
- `weightA`, `weightB`, `weightC`, `permMatrix2`, `rMatrix2`, `rTensorOp`: rational six-vertex
  Boltzmann weights and local `R`-matrix in both `(Fin 2 × Fin 2)` matrix form and
  `SpinSpace ⊗[ℂ] SpinSpace` tensor operator form, together with the Yang–Baxter equation
  (`rTensorOp_yang_baxter`) and `GL₂` twist invariance (`rTensorOp_comm_map`).
- `LatticeTensor`, `slotSwapOp`, `vertexROp`, `rowTransferOp`, `bulkTransferOp`, `rowTwistOp`,
  `colTwistOp`, `allRowTwists`, `allColTwists`, `partitionFn`: multi-slot tensor Hilbert space
  `⨂[ℂ] _ : Fin n ⊕ Fin m, SpinSpace`, local vertex `R`-operators, ordered bulk transfer operator,
  and general twisted partition function.
- `boundaryKet`, `boundaryBra`, `partitionFn_rankOneTwist`, `partitionFn_eq_basis_sum`: pure
  boundary vectors and rank-one matrix-element representation, plus state-sum expansion.
- `partitionFn_perm_rows`: row spectral-parameter permutation symmetry (column symmetry, zero-size
  base cases, transposition duality, pinching, and asymptotic reductions follow in
  `LatticeReductions`).

## Source correspondence

- Notation: `ratG`, `ratF`, `ratH`,
  `phiBeta`, `phiOne`, `psiPoly`, `prodRight`, `prodLeft`, `prodPair`, `prodOmitRight`,
  `prodOmitLeft`, `vdmDelta`, `vdmDeltaPrime`, `ratF_eq_ratG_add_one`, `ratF_eq_ratG_mul_ratH`,
  `vdmDeltaPrime_eq_vdmDelta_neg`.
- Section 1.1:
  `SpinSpace`, `rMatrix2`, `rTensorOp`, `rTensorOp_yang_baxter`, `rTensorOp_comm_map`,
  `LatticeTensor`, `partitionFn`, `partitionFn_rankOneTwist`, `partitionFn_perm_rows`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2509_11797

/-! ### Auxiliary rational functions, tuple products, and scaled Vandermonde products -/

/-- Rational function `g(u, v) = c / (u - v)`. -/
noncomputable def ratG (c u v : ℂ) : ℂ :=
  c / (u - v)

/-- Unfolding identity for `ratG`. -/
theorem ratG_def (c u v : ℂ) : ratG c u v = c / (u - v) :=
  rfl

/-- Rational function `f(u, v) = (u - v + c) / (u - v)`. -/
noncomputable def ratF (c u v : ℂ) : ℂ :=
  (u - v + c) / (u - v)

/-- Unfolding identity for `ratF`. -/
theorem ratF_def (c u v : ℂ) : ratF c u v = (u - v + c) / (u - v) :=
  rfl

/-- Rational function `h(u, v) = (u - v + c) / c`. -/
noncomputable def ratH (c u v : ℂ) : ℂ :=
  (u - v + c) / c

/-- Unfolding identity for `ratH`. -/
theorem ratH_def (c u v : ℂ) : ratH c u v = (u - v + c) / c :=
  rfl

/-- Modified Cauchy kernel `φ_β(x) = c / x - β * (c / (x + c))`. -/
noncomputable def phiBeta (c β x : ℂ) : ℂ :=
  c / x - β * (c / (x + c))

/-- Unfolding identity for `phiBeta`. -/
theorem phiBeta_def (c β x : ℂ) : phiBeta c β x = c / x - β * (c / (x + c)) :=
  rfl

/-- Domain-wall kernel `φ₁(x) = φ_{β=1}(x)`. -/
noncomputable def phiOne (c x : ℂ) : ℂ :=
  phiBeta c 1 x

/-- Unfolding identity for `phiOne`. -/
theorem phiOne_def (c x : ℂ) : phiOne c x = phiBeta c 1 x :=
  rfl

/-- Scaled monomial function `ψ_k(x) = (-x / c)^k`. -/
noncomputable def psiPoly (c : ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  (-x / c) ^ k

/-- Unfolding identity for `psiPoly`. -/
theorem psiPoly_def (c : ℂ) (k : ℕ) (x : ℂ) : psiPoly c k x = (-x / c) ^ k :=
  rfl

/-- Identity `f(u, v) = g(u, v) + 1` whenever `u ≠ v`. -/
theorem ratF_eq_ratG_add_one {c u v : ℂ} (huv : u ≠ v) :
    ratF c u v = ratG c u v + 1 := by
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
  rw [ratF, ratG, add_comm (u - v) c, add_div, div_self hsub]

/-- Identity `f(u, v) = g(u, v) * h(u, v)` whenever `c ≠ 0`. -/
theorem ratF_eq_ratG_mul_ratH {c u v : ℂ} (hc : c ≠ 0) :
    ratF c u v = ratG c u v * ratH c u v := by
  rw [ratF, ratG, ratH]
  field_simp [hc]

/-- Diagonal value `h(u, u) = 1` whenever `c ≠ 0`. -/
@[simp, grind =]
theorem ratH_self {c : ℂ} (hc : c ≠ 0) (u : ℂ) : ratH c u u = 1 := by
  simp [ratH, hc]

/-- Shift identity `h(u, v) = g(u + c, v)⁻¹`. -/
theorem ratH_eq_inv_ratG_add (c u v : ℂ) :
    ratH c u v = (ratG c (u + c) v)⁻¹ := by
  rw [ratH, ratG, inv_div]
  ring_nf

/-- Shift identity `h(u, v) = g(u, v - c)⁻¹`. -/
theorem ratH_eq_inv_ratG_sub (c u v : ℂ) :
    ratH c u v = (ratG c u (v - c))⁻¹ := by
  rw [ratH, ratG, inv_div]
  ring_nf

/-- Representation `φ_β(u - v) = g(u, v) - β / h(u, v)`. -/
theorem phiBeta_eq_ratG_sub_beta_div_ratH (c β u v : ℂ) :
    phiBeta c β (u - v) = ratG c u v - β / ratH c u v := by
  rw [phiBeta, ratG, ratH, div_div_eq_mul_div, mul_div_assoc]

/-- Closed form `φ₁(x) = c² / (x * (x + c))` away from the poles `x = 0` and `x + c = 0`. -/
theorem phiOne_eq_sq_div {c x : ℂ} (hx : x ≠ 0) (hxc : x + c ≠ 0) :
    phiOne c x = c ^ 2 / (x * (x + c)) := by
  rw [phiOne, phiBeta, one_mul]
  field_simp [hx, hxc]
  ring

/-- Product shorthand `φ(z, ū) = ∏ i, φ(z, u_i)`. -/
def prodRight (φ : ℂ → ℂ → ℂ) (z : ℂ) {n : ℕ} (u : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, φ z (u i)

/-- Unfolding identity for `prodRight`. -/
@[simp, grind =]
theorem prodRight_apply (φ : ℂ → ℂ → ℂ) (z : ℂ) {n : ℕ} (u : Fin n → ℂ) :
    prodRight φ z u = ∏ i : Fin n, φ z (u i) :=
  rfl

/-- Product shorthand `φ(ū, z) = ∏ i, φ(u_i, z)`. -/
def prodLeft (φ : ℂ → ℂ → ℂ) {n : ℕ} (u : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∏ i : Fin n, φ (u i) z

/-- Unfolding identity for `prodLeft`. -/
@[simp, grind =]
theorem prodLeft_apply (φ : ℂ → ℂ → ℂ) {n : ℕ} (u : Fin n → ℂ) (z : ℂ) :
    prodLeft φ u z = ∏ i : Fin n, φ (u i) z :=
  rfl

/-- Double product shorthand `φ(ū, v̄) = ∏ i, ∏ j, φ(u_i, v_j)`. -/
def prodPair (φ : ℂ → ℂ → ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, φ (u i) (v j)

/-- Unfolding identity for `prodPair`. -/
@[simp, grind =]
theorem prodPair_apply (φ : ℂ → ℂ → ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    prodPair φ u v = ∏ i : Fin n, ∏ j : Fin m, φ (u i) (v j) :=
  rfl

/-- Omitted-index right product `φ(z, ū_i) = ∏ j ∈ univ.erase i, φ(z, u_j)`. -/
def prodOmitRight (φ : ℂ → ℂ → ℂ) (z : ℂ) {n : ℕ} (u : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, φ z (u j)

/-- Unfolding identity for `prodOmitRight`. -/
@[simp, grind =]
theorem prodOmitRight_apply (φ : ℂ → ℂ → ℂ) (z : ℂ) {n : ℕ} (u : Fin n → ℂ) (i : Fin n) :
    prodOmitRight φ z u i = ∏ j ∈ Finset.univ.erase i, φ z (u j) :=
  rfl

/-- Omitted-index left product `φ(ū_i, z) = ∏ j ∈ univ.erase i, φ(u_j, z)`. -/
def prodOmitLeft (φ : ℂ → ℂ → ℂ) {n : ℕ} (u : Fin n → ℂ) (i : Fin n) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, φ (u j) z

/-- Unfolding identity for `prodOmitLeft`. -/
@[simp, grind =]
theorem prodOmitLeft_apply (φ : ℂ → ℂ → ℂ) {n : ℕ} (u : Fin n → ℂ) (i : Fin n) (z : ℂ) :
    prodOmitLeft φ u i z = ∏ j ∈ Finset.univ.erase i, φ (u j) z :=
  rfl

/-- Equivalence of `prodOmitRight` with the `Fin.succAbove` product. -/
theorem prodOmitRight_eq_prod_succAbove (φ : ℂ → ℂ → ℂ) (z : ℂ) {n : ℕ}
    (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    prodOmitRight φ z u i = ∏ j : Fin n, φ z (u (i.succAbove j)) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))).erase i =
      Finset.univ.map (Fin.succAboveEmb i) := by
    conv_lhs => rw [Fin.univ_succAbove n i]
    simp
  rw [prodOmitRight, huniv, Finset.prod_map]
  rfl

/-- Equivalence of `prodOmitLeft` with the `Fin.succAbove` product. -/
theorem prodOmitLeft_eq_prod_succAbove (φ : ℂ → ℂ → ℂ) {n : ℕ}
    (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) (z : ℂ) :
    prodOmitLeft φ u i z = ∏ j : Fin n, φ (u (i.succAbove j)) z := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))).erase i =
      Finset.univ.map (Fin.succAboveEmb i) := by
    conv_lhs => rw [Fin.univ_succAbove n i]
    simp
  rw [prodOmitLeft, huniv, Finset.prod_map]
  rfl

/-- Scaled Vandermonde product `Δ(ū) = ∏_{i < j} g(u_j, u_i)⁻¹`. -/
noncomputable def vdmDelta (c : ℂ) {n : ℕ} (u : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (ratG c (u j) (u i))⁻¹

/-- Unfolding identity for `vdmDelta`. -/
theorem vdmDelta_def (c : ℂ) {n : ℕ} (u : Fin n → ℂ) :
    vdmDelta c u = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (ratG c (u j) (u i))⁻¹ :=
  rfl

/-- Opposite scaled Vandermonde product `Δ'(v̄) = ∏_{i < j} g(v_i, v_j)⁻¹`. -/
noncomputable def vdmDeltaPrime (c : ℂ) {m : ℕ} (v : Fin m → ℂ) : ℂ :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (ratG c (v i) (v j))⁻¹

/-- Unfolding identity for `vdmDeltaPrime`. -/
theorem vdmDeltaPrime_def (c : ℂ) {m : ℕ} (v : Fin m → ℂ) :
    vdmDeltaPrime c v = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (ratG c (v i) (v j))⁻¹ :=
  rfl

/-- Symmetry `Δ'(v̄) = Δ(-v̄)`. -/
theorem vdmDeltaPrime_eq_vdmDelta_neg (c : ℂ) {m : ℕ} (v : Fin m → ℂ) :
    vdmDeltaPrime c v = vdmDelta c (-v) := by
  rw [vdmDeltaPrime, vdmDelta]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [ratG, Pi.neg_apply, sub_neg_eq_add]
  ring_nf

/-- Explicit difference product formula for `vdmDelta`. -/
theorem vdmDelta_eq_prod_sub_div (c : ℂ) {n : ℕ} (u : Fin n → ℂ) :
    vdmDelta c u = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u j - u i) / c := by
  rw [vdmDelta]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [ratG, inv_div]

/-- Explicit difference product formula for `vdmDeltaPrime`. -/
theorem vdmDeltaPrime_eq_prod_sub_div (c : ℂ) {m : ℕ} (v : Fin m → ℂ) :
    vdmDeltaPrime c v = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (v i - v j) / c := by
  rw [vdmDeltaPrime]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [ratG, inv_div]

/-! ### Spin space, Boltzmann weights, local R-matrix, Yang–Baxter, and GL₂ invariance -/

/-- Two-dimensional complex spin space `ℂ²` attached to each lattice row and column. -/
abbrev SpinSpace : Type := Fin 2 → ℂ

/-- Canonical spin-up basis state `|1⟩ = (1, 0)ᵀ`. -/
noncomputable def ketUp : SpinSpace :=
  Pi.single 0 1

/-- Canonical spin-down basis state `|2⟩ = (0, 1)ᵀ`. -/
noncomputable def ketDown : SpinSpace :=
  Pi.single 1 1

/-- Algebraic bilinear pairing `⟨w|e⟩ = w₁ e₁ + w₂ e₂` on `SpinSpace` (without complex
conjugation). -/
def spinPair (w e : SpinSpace) : ℂ :=
  ∑ s : Fin 2, w s * e s

/-- Unfolding identity for `spinPair`. -/
@[simp, grind =]
theorem spinPair_apply (w e : SpinSpace) :
    spinPair w e = w 0 * e 0 + w 1 * e 1 := by
  rw [spinPair, Fin.sum_univ_two]

/-- Symmetry of the algebraic pairing `spinPair`. -/
theorem spinPair_comm (w e : SpinSpace) : spinPair w e = spinPair e w := by
  simp [mul_comm]

/-- Linear functional `⟨w| : Module.Dual ℂ SpinSpace` associated to `w : SpinSpace`. -/
def spinDual (w : SpinSpace) : Module.Dual ℂ SpinSpace where
  toFun e := by exact spinPair w e
  map_add' x y := by simp [mul_add, add_add_add_comm]
  map_smul' r x := by simp [mul_left_comm, mul_add]

/-- Evaluation of `spinDual`. -/
@[simp, grind =]
theorem spinDual_apply (w e : SpinSpace) : spinDual w e = spinPair w e :=
  rfl

@[simp]
theorem ketUp_zero : ketUp 0 = 1 := by simp [ketUp]

@[simp]
theorem ketUp_one : ketUp 1 = 0 := by simp [ketUp]

@[simp]
theorem ketDown_zero : ketDown 0 = 0 := by simp [ketDown]

@[simp]
theorem ketDown_one : ketDown 1 = 1 := by simp [ketDown]

/-- Pairing `⟨1|1⟩ = 1` on `SpinSpace`. -/
theorem spinPair_ketUp_ketUp : spinPair ketUp ketUp = 1 := by
  simp

/-- Pairing `⟨2|2⟩ = 1` on `SpinSpace`. -/
theorem spinPair_ketDown_ketDown : spinPair ketDown ketDown = 1 := by
  simp

/-- Orthogonality `⟨1|2⟩ = 0` on `SpinSpace`. -/
theorem spinPair_ketUp_ketDown : spinPair ketUp ketDown = 0 := by
  simp

/-- Orthogonality `⟨2|1⟩ = 0` on `SpinSpace`. -/
theorem spinPair_ketDown_ketUp : spinPair ketDown ketUp = 0 := by
  simp

/-- Rank-one boundary twist matrix `|ket⟩⟨bra|` on `SpinSpace`. -/
def rankOneTwist (ket bra : SpinSpace) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun s t ↦ ket s * bra t

/-- Entrywise evaluation of `rankOneTwist`. -/
@[simp, grind =]
theorem rankOneTwist_apply (ket bra : SpinSpace) (s t : Fin 2) :
    rankOneTwist ket bra s t = ket s * bra t :=
  rfl

/-- Matrix-vector action of `rankOneTwist ket bra` on a spin vector `v`. -/
@[simp]
theorem rankOneTwist_mulVec (ket bra v : SpinSpace) :
    (rankOneTwist ket bra).mulVec v = spinPair bra v • ket := by
  ext s
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Action of `(rankOneTwist ket bra).toLin'` on a spin vector `v`. -/
theorem rankOneTwist_toLin'_apply (ket bra v : SpinSpace) :
    (rankOneTwist ket bra).toLin' v = spinPair bra v • ket := by
  simp

/-- Trace formula `tr(|e⟩⟨w|) = ⟨w|e⟩`. -/
@[simp, grind =]
theorem trace_rankOneTwist (e w : SpinSpace) :
    (rankOneTwist e w).trace = spinPair w e := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, mul_comm]

/-- Product of two rank-one twist matrices. -/
theorem rankOneTwist_mul_rankOneTwist (e w s nVec : SpinSpace) :
    rankOneTwist e w * rankOneTwist s nVec = spinPair w s • rankOneTwist e nVec := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Trace formula `tr(|e⟩⟨w| |s⟩⟨n|) = ⟨n|e⟩ ⟨w|s⟩`. -/
@[simp, grind =]
theorem trace_rankOneTwist_mul (e w s nVec : SpinSpace) :
    (rankOneTwist e w * rankOneTwist s nVec).trace = spinPair nVec e * spinPair w s := by
  rw [rankOneTwist_mul_rankOneTwist, Matrix.trace_smul, trace_rankOneTwist, smul_eq_mul, mul_comm]

/-- Boundary twist parameter `β = 1 - tr(B) tr(Ĉ) / tr(B Ĉ)`. -/
noncomputable def twistBeta (B Chat : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  1 - B.trace * Chat.trace / (B * Chat).trace

/-- Unfolding identity for `twistBeta`. -/
theorem twistBeta_def (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    twistBeta B Chat = 1 - B.trace * Chat.trace / (B * Chat).trace :=
  rfl

/-- Identity `(1 - β) * tr(B Ĉ) = tr(B) * tr(Ĉ)` whenever `tr(B Ĉ) ≠ 0`. -/
theorem one_sub_twistBeta_mul_trace {B Chat : Matrix (Fin 2) (Fin 2) ℂ}
    (hBC : (B * Chat).trace ≠ 0) :
    (1 - twistBeta B Chat) * (B * Chat).trace = B.trace * Chat.trace := by
  rw [twistBeta, sub_sub_cancel, div_mul_cancel₀ _ hBC]

/-- Rational six-vertex Boltzmann weight `a(u, v) = (u - v + c) / c`. -/
noncomputable def weightA (c u v : ℂ) : ℂ :=
  (u - v + c) / c

/-- Rational six-vertex Boltzmann weight `b(u, v) = (u - v) / c`. -/
noncomputable def weightB (c u v : ℂ) : ℂ :=
  (u - v) / c

/-- Rational six-vertex Boltzmann weight `c(u, v) = 1`. -/
def weightC : ℂ :=
  1

/-- Unfolding identities for the Boltzmann weights. -/
theorem weightA_eq_ratH (c u v : ℂ) : weightA c u v = ratH c u v :=
  rfl

theorem weightB_def (c u v : ℂ) : weightB c u v = (u - v) / c :=
  rfl

theorem weightC_def : weightC = 1 :=
  rfl

/-- Two-site permutation matrix `P` on `Fin 2 × Fin 2`. -/
def permMatrix2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Entrywise evaluation of `permMatrix2`. -/
@[simp, grind =]
theorem permMatrix2_apply (p q : Fin 2 × Fin 2) :
    permMatrix2 p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 :=
  rfl

/-- Local rational `R`-matrix `R(x) = (x / c) I + P` indexed by `Fin 2 × Fin 2`. -/
noncomputable def rMatrix2 (c x : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (x / c) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + permMatrix2

/-- Unfolding identity for `rMatrix2`. -/
theorem rMatrix2_def (c x : ℂ) :
    rMatrix2 c x = (x / c) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + permMatrix2 :=
  rfl

/-- Explicit `4 × 4` Boltzmann-weight entries of `rMatrix2 c (u - v)` when `c ≠ 0`. -/
theorem rMatrix2_entries {c : ℂ} (hc : c ≠ 0) (u v : ℂ) :
    rMatrix2 c (u - v) (0, 0) (0, 0) = weightA c u v ∧
    rMatrix2 c (u - v) (0, 1) (0, 1) = weightB c u v ∧
    rMatrix2 c (u - v) (0, 1) (1, 0) = weightC ∧
    rMatrix2 c (u - v) (1, 0) (0, 1) = weightC ∧
    rMatrix2 c (u - v) (1, 0) (1, 0) = weightB c u v ∧
    rMatrix2 c (u - v) (1, 1) (1, 1) = weightA c u v ∧
    rMatrix2 c (u - v) (0, 0) (0, 1) = 0 ∧
    rMatrix2 c (u - v) (0, 0) (1, 0) = 0 ∧
    rMatrix2 c (u - v) (0, 0) (1, 1) = 0 ∧
    rMatrix2 c (u - v) (0, 1) (0, 0) = 0 ∧
    rMatrix2 c (u - v) (0, 1) (1, 1) = 0 ∧
    rMatrix2 c (u - v) (1, 0) (0, 0) = 0 ∧
    rMatrix2 c (u - v) (1, 0) (1, 1) = 0 ∧
    rMatrix2 c (u - v) (1, 1) (0, 0) = 0 ∧
    rMatrix2 c (u - v) (1, 1) (0, 1) = 0 ∧
    rMatrix2 c (u - v) (1, 1) (1, 0) = 0 := by
  have hA : (u - v) / c + 1 = weightA c u v := by
    rw [weightA, add_div, div_self hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [rMatrix2, permMatrix2, weightB, weightC, hA]

/-- Local rational `R`-operator `R_{ab}(u, v) = ((u - v) / c) id + P_{ab}` on
`SpinSpace ⊗[ℂ] SpinSpace`. -/
noncomputable def rTensorOp (c u v : ℂ) :
    (SpinSpace ⊗[ℂ] SpinSpace) →ₗ[ℂ] (SpinSpace ⊗[ℂ] SpinSpace) :=
  ((u - v) / c) • LinearMap.id + (TensorProduct.comm ℂ SpinSpace SpinSpace).toLinearMap

/-- Unfolding identity for `rTensorOp`. -/
theorem rTensorOp_def (c u v : ℂ) :
    rTensorOp c u v =
      ((u - v) / c) • LinearMap.id + (TensorProduct.comm ℂ SpinSpace SpinSpace).toLinearMap :=
  rfl

/-- Action of `rTensorOp` on an elementary tensor `x ⊗ₜ y`. -/
@[simp, grind =]
theorem rTensorOp_tmul (c u v : ℂ) (x y : SpinSpace) :
    rTensorOp c u v (x ⊗ₜ[ℂ] y) = ((u - v) / c) • (x ⊗ₜ[ℂ] y) + y ⊗ₜ[ℂ] x := by
  simp [rTensorOp]

/-- Canonical basis of `SpinSpace ⊗[ℂ] SpinSpace` indexed by `Fin 2 × Fin 2`. -/
noncomputable def spinTensorBasis2 : Module.Basis (Fin 2 × Fin 2) ℂ (SpinSpace ⊗[ℂ] SpinSpace) :=
  (Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))

/-- Matrix representation of `rTensorOp c u v` in `spinTensorBasis2` equals `rMatrix2 c (u - v)`. -/
theorem toMatrix_rTensorOp (c u v : ℂ) :
    LinearMap.toMatrix spinTensorBasis2 spinTensorBasis2 (rTensorOp c u v) =
      rMatrix2 c (u - v) := by
  rw [rTensorOp, map_add, map_smul, LinearMap.toMatrix_id, spinTensorBasis2,
    TensorProduct.toMatrix_comm, rMatrix2]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [permMatrix2, Matrix.one_apply, eq_comm, and_comm]

/-- Embedding `R₁₂(u, v)` on `(SpinSpace ⊗[ℂ] SpinSpace) ⊗[ℂ] SpinSpace`. -/
noncomputable def rTensorOp12 (c u v : ℂ) :
    Module.End ℂ ((SpinSpace ⊗[ℂ] SpinSpace) ⊗[ℂ] SpinSpace) :=
  TensorProduct.map (rTensorOp c u v) LinearMap.id

/-- Embedding `R₂₃(v, w)` on `(SpinSpace ⊗[ℂ] SpinSpace) ⊗[ℂ] SpinSpace`. -/
noncomputable def rTensorOp23 (c v w : ℂ) :
    Module.End ℂ ((SpinSpace ⊗[ℂ] SpinSpace) ⊗[ℂ] SpinSpace) :=
  (TensorProduct.assoc ℂ SpinSpace SpinSpace SpinSpace).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (rTensorOp c v w) ∘ₗ
    (TensorProduct.assoc ℂ SpinSpace SpinSpace SpinSpace).toLinearMap

/-- Embedding `R₁₃(u, w)` on `(SpinSpace ⊗[ℂ] SpinSpace) ⊗[ℂ] SpinSpace`. -/
noncomputable def rTensorOp13 (c u w : ℂ) :
    Module.End ℂ ((SpinSpace ⊗[ℂ] SpinSpace) ⊗[ℂ] SpinSpace) :=
  TensorProduct.map (TensorProduct.comm ℂ SpinSpace SpinSpace).toLinearMap LinearMap.id ∘ₗ
    rTensorOp23 c u w ∘ₗ
    TensorProduct.map (TensorProduct.comm ℂ SpinSpace SpinSpace).toLinearMap LinearMap.id

/-- Yang–Baxter equation `R₁₂(u, v) R₁₃(u, w) R₂₃(v, w) = R₂₃(v, w) R₁₃(u, w) R₁₂(u, v)` on
`(SpinSpace ⊗[ℂ] SpinSpace) ⊗[ℂ] SpinSpace`. -/
theorem rTensorOp_yang_baxter (c u v w : ℂ) :
    rTensorOp12 c u v ∘ₗ rTensorOp13 c u w ∘ₗ rTensorOp23 c v w =
      rTensorOp23 c v w ∘ₗ rTensorOp13 c u w ∘ₗ rTensorOp12 c u v := by
  refine TensorProduct.ext_threefold fun x y z ↦ ?_
  simp only [LinearMap.comp_apply, rTensorOp12, rTensorOp13, rTensorOp23,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul,
    rTensorOp_tmul, map_add, map_smul, TensorProduct.tmul_add, TensorProduct.add_tmul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul]
  module

/-- `GL₂(ℂ)` / `M₂(ℂ)` twist invariance `[R_{ab}(u, v), M_a ⊗ M_b] = 0` for any `2 × 2` complex
matrix `M`. -/
theorem rTensorOp_comm_map (c u v : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    rTensorOp c u v ∘ₗ TensorProduct.map M.toLin' M.toLin' =
      TensorProduct.map M.toLin' M.toLin' ∘ₗ rTensorOp c u v := by
  refine TensorProduct.ext' fun x y ↦ ?_
  simp [rTensorOp]

/-! ### Multi-slot lattice tensor space, bulk transfer operator, and partition function -/

/-- Multi-slot tensor product Hilbert space `⨂[ℂ] _ : Fin n ⊕ Fin m, SpinSpace` of an `n × m`
rectangular lattice (`Sum.inl i` indexes row `i`, `Sum.inr j` indexes column `j`). -/
abbrev LatticeTensor (n m : ℕ) : Type :=
  ⨂[ℂ] _ : Fin n ⊕ Fin m, SpinSpace

/-- Canonical basis of `LatticeTensor n m` indexed by spin configurations
`(Fin n ⊕ Fin m) → Fin 2`. -/
noncomputable def latticeBasis (n m : ℕ) :
    Module.Basis ((Fin n ⊕ Fin m) → Fin 2) ℂ (LatticeTensor n m) :=
  Basis.piTensorProduct fun _ ↦ Pi.basisFun ℂ (Fin 2)

/-- Two-slot permutation operator `P_{p, q}` on any finite-slot spin tensor product. -/
noncomputable def slotPermOp {ι : Type*} [DecidableEq ι] (p q : ι) :
    Module.End ℂ (⨂[ℂ] _ : ι, SpinSpace) :=
  (PiTensorProduct.reindex ℂ (fun _ : ι ↦ SpinSpace) (Equiv.swap p q)).toLinearMap

/-- Action of `slotPermOp` on a pure tensor. -/
@[simp, grind =]
theorem slotPermOp_tprod {ι : Type*} [DecidableEq ι] (p q : ι) (f : ι → SpinSpace) :
    slotPermOp p q (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ (fun k ↦ f (Equiv.swap p q k)) := by
  simp [slotPermOp]

/-- Involution `P_{p, q} ∘ P_{p, q} = id`. -/
@[simp]
theorem slotPermOp_comp_self {ι : Type*} [DecidableEq ι] (p q : ι) :
    slotPermOp p q ∘ₗ slotPermOp p q = LinearMap.id := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, slotPermOp_tprod,
    LinearMap.id_apply]
  congr 1
  funext k
  rw [Equiv.swap_apply_self]

/-- Two-slot `R`-operator `R_{p, q}(x) = (x / c) id + P_{p, q}` on any finite-slot spin tensor
product. -/
noncomputable def slotROp {ι : Type*} [DecidableEq ι] (c : ℂ) (p q : ι) (x : ℂ) :
    Module.End ℂ (⨂[ℂ] _ : ι, SpinSpace) :=
  (x / c) • LinearMap.id + slotPermOp p q

/-- Action of `slotROp` on a pure tensor. -/
@[simp, grind =]
theorem slotROp_tprod {ι : Type*} [DecidableEq ι] (c : ℂ) (p q : ι) (x : ℂ) (f : ι → SpinSpace) :
    slotROp c p q x (PiTensorProduct.tprod ℂ f) =
      (x / c) • PiTensorProduct.tprod ℂ f +
        PiTensorProduct.tprod ℂ (fun k ↦ f (Equiv.swap p q k)) := by
  simp [slotROp]

/-- On `Fin 2`-indexed two-slot tensors, `slotROp` corresponds under `PiTensorProduct.finTwoEquiv`
to `rTensorOp`. -/
theorem finTwoEquiv_slotROp (c u v : ℂ) (z : ⨂[ℂ] _ : Fin 2, SpinSpace) :
    PiTensorProduct.finTwoEquiv ℂ (fun _ : Fin 2 ↦ SpinSpace)
        (slotROp c 0 1 (u - v) z) =
      rTensorOp c u v
        (PiTensorProduct.finTwoEquiv ℂ (fun _ : Fin 2 ↦ SpinSpace) z) := by
  have H : (PiTensorProduct.finTwoEquiv ℂ (fun _ : Fin 2 ↦ SpinSpace)).toLinearMap ∘ₗ
        slotROp c 0 1 (u - v) =
      rTensorOp c u v ∘ₗ
        (PiTensorProduct.finTwoEquiv ℂ (fun _ : Fin 2 ↦ SpinSpace)).toLinearMap := by
    refine PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ ?_
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      slotROp_tprod, map_add, map_smul, PiTensorProduct.finTwoEquiv_tprod, rTensorOp_tmul]
    have h0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
    have h1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
    rw [h0, h1]
  exact LinearMap.congr_fun H z

/-- Row-column swap operator `P_{a_i, b_j}` on `LatticeTensor n m`. -/
noncomputable def slotSwapOp {n m : ℕ} (i : Fin n) (j : Fin m) :
    Module.End ℂ (LatticeTensor n m) :=
  slotPermOp (Sum.inl i) (Sum.inr j)

/-- Local vertex `R`-operator `R_{a_i, b_j}(x) = (x / c) id + P_{a_i, b_j}` on
`LatticeTensor n m`. -/
noncomputable def vertexROp {n m : ℕ} (c : ℂ) (i : Fin n) (j : Fin m) (x : ℂ) :
    Module.End ℂ (LatticeTensor n m) :=
  slotROp c (Sum.inl i) (Sum.inr j) x

/-- Unfolding identity for `vertexROp`. -/
theorem vertexROp_def {n m : ℕ} (c : ℂ) (i : Fin n) (j : Fin m) (x : ℂ) :
    vertexROp c i j x = (x / c) • LinearMap.id + slotSwapOp i j :=
  rfl

/-- Ordered row transfer operator `R_{a_i, b_0}(u_i - v_0) ∘ ... ∘ R_{a_i, b_{m-1}}(u_i - v_{m-1})`
for row `i`. -/
noncomputable def rowTransferOp {n m : ℕ} (c : ℂ) (i : Fin n) (ui : ℂ) (v : Fin m → ℂ) :
    Module.End ℂ (LatticeTensor n m) :=
  (List.finRange m).foldr (fun j acc ↦ vertexROp c i j (ui - v j) ∘ₗ acc) LinearMap.id

/-- Ordered bulk transfer operator `∏_{i=1}^n ∏_{j=1}^m R_{a_i, b_j}(u_i - v_j)` in left-to-right
operator composition order. -/
noncomputable def bulkTransferOp {n m : ℕ} (c : ℂ) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    Module.End ℂ (LatticeTensor n m) :=
  (List.finRange n).foldr (fun i acc ↦ rowTransferOp c i (u i) v ∘ₗ acc) LinearMap.id

/-- Unfolding identity expressing `bulkTransferOp` as the nested `foldr` over `List.finRange n` and
`List.finRange m`. -/
theorem bulkTransferOp_def {n m : ℕ} (c : ℂ) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    bulkTransferOp c u v =
      (List.finRange n).foldr
        (fun i acc ↦
          ((List.finRange m).foldr (fun j acc' ↦ vertexROp c i j (u i - v j) ∘ₗ acc')
            LinearMap.id) ∘ₗ acc)
        LinearMap.id :=
  rfl

/-- Local boundary twist operator `B_{a_i}` acting as `B.toLin'` on row slot `Sum.inl i` and the
identity elsewhere. -/
noncomputable def rowTwistOp {n m : ℕ} (i : Fin n) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ (LatticeTensor n m) :=
  PiTensorProduct.map (Function.update (fun _ : Fin n ⊕ Fin m ↦ LinearMap.id) (Sum.inl i) B.toLin')

/-- Local boundary twist operator `Ĉ_{b_j}` acting as `Chat.toLin'` on column slot `Sum.inr j` and
the identity elsewhere. -/
noncomputable def colTwistOp {n m : ℕ} (j : Fin m) (Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ (LatticeTensor n m) :=
  PiTensorProduct.map
    (Function.update (fun _ : Fin n ⊕ Fin m ↦ LinearMap.id) (Sum.inr j) Chat.toLin')

/-- Ordered product `∏_{i=1}^n B_{a_i}` of all row twist operators. -/
noncomputable def allRowTwists {n m : ℕ} (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ (LatticeTensor n m) :=
  (List.finRange n).foldr (fun i acc ↦ rowTwistOp i B ∘ₗ acc) LinearMap.id

/-- Ordered product `∏_{j=1}^m Ĉ_{b_j}` of all column twist operators. -/
noncomputable def allColTwists {n m : ℕ} (Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ (LatticeTensor n m) :=
  (List.finRange m).foldr (fun j acc ↦ colTwistOp j Chat ∘ₗ acc) LinearMap.id

/-- Full factorwise boundary twist operator `B^{⊗ n} ⊗ Ĉ^{⊗ m}` on `LatticeTensor n m`. -/
noncomputable def fullTwistOp {n m : ℕ} (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ (LatticeTensor n m) :=
  PiTensorProduct.map (Sum.elim (fun _ ↦ B.toLin') (fun _ ↦ Chat.toLin'))

private theorem foldr_const_update_map {ι α : Type*} [DecidableEq ι] (l : List α) (hnd : l.Nodup)
    (emb : α → ι) (hemb : Function.Injective emb)
    (T : Module.End ℂ SpinSpace) (base : ι → Module.End ℂ SpinSpace) :
    (l.foldr
      (fun a acc ↦
        PiTensorProduct.map (Function.update (fun _ : ι ↦ LinearMap.id) (emb a) T) ∘ₗ acc)
      LinearMap.id) ∘ₗ PiTensorProduct.map base =
    PiTensorProduct.map (fun k ↦ if ∃ a ∈ l, emb a = k then T ∘ₗ base k else base k) := by
  induction l with
  | nil =>
    refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
    simp
  | cons a tl ih =>
    obtain ⟨hatl, hnd_tl⟩ := List.nodup_cons.mp hnd
    rw [List.foldr_cons, LinearMap.comp_assoc, ih hnd_tl]
    refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod]
    congr 1
    ext k
    by_cases hak : emb a = k
    · subst hak
      have hnot : ¬∃ b ∈ tl, emb b = emb a := by
        rintro ⟨b, hb, hba⟩
        exact hatl (hemb hba ▸ hb)
      have hex : ∃ b ∈ a :: tl, emb b = emb a := ⟨a, List.mem_cons_self, rfl⟩
      rw [Function.update_self, ite_eq_right hnot, ite_eq_left hex, LinearMap.comp_apply]
    · have hne : k ≠ emb a := Ne.symm hak
      rw [Function.update_of_ne hne, LinearMap.id_apply]
      have heq : (∃ b ∈ a :: tl, emb b = k) ↔ (∃ b ∈ tl, emb b = k) := by
        simp [hak]
      simp only [heq]

/-- The composition `allRowTwists B ∘ₗ allColTwists Chat` equals the factorwise operator
`fullTwistOp B Chat`. -/
theorem allRowTwists_comp_allColTwists {n m : ℕ} (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    allRowTwists (n := n) (m := m) B ∘ₗ allColTwists Chat = fullTwistOp B Chat := by
  have hid : PiTensorProduct.map (fun _ : Fin n ⊕ Fin m ↦ (LinearMap.id : Module.End ℂ SpinSpace)) =
      LinearMap.id := by
    refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
    simp
  have hcol : allColTwists (n := n) (m := m) Chat =
      PiTensorProduct.map (Sum.elim (fun _ ↦ LinearMap.id) (fun _ ↦ Chat.toLin')) := by
    have h1 := foldr_const_update_map (List.finRange m) (List.nodup_finRange m)
      (Sum.inr : Fin m → Fin n ⊕ Fin m) Sum.inr_injective Chat.toLin' (fun _ ↦ LinearMap.id)
    rw [hid, LinearMap.comp_id] at h1
    refine h1.trans ?_
    refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod]
    congr 1
    ext (i | j) <;> simp [List.mem_finRange]
  rw [hcol, allRowTwists]
  have hrow := foldr_const_update_map (List.finRange n) (List.nodup_finRange n)
    (Sum.inl : Fin n → Fin n ⊕ Fin m) Sum.inl_injective B.toLin'
    (Sum.elim (fun _ ↦ LinearMap.id) (fun _ ↦ Chat.toLin'))
  refine hrow.trans ?_
  rw [fullTwistOp]
  refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod]
  congr 1
  ext (i | j) <;> simp [List.mem_finRange]

/-- Partition function `Z_{nm}(ū | v̄ | B | Ĉ)` of the inhomogeneous rational six-vertex model on
the `n × m` rectangular lattice with general boundary twist matrices `B` and `Ĉ`. -/
noncomputable def partitionFn (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  LinearMap.trace ℂ (LatticeTensor n m)
    (allRowTwists B ∘ₗ allColTwists Chat ∘ₗ bulkTransferOp c u v)

/-- Unfolding identity for `partitionFn`. -/
theorem partitionFn_def (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c u v B Chat =
      LinearMap.trace ℂ (LatticeTensor n m)
        (allRowTwists B ∘ₗ allColTwists Chat ∘ₗ bulkTransferOp c u v) :=
  rfl

/-- Rewriting `partitionFn` using `fullTwistOp B Chat`. -/
theorem partitionFn_eq_trace_fullTwistOp (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c u v B Chat =
      LinearMap.trace ℂ (LatticeTensor n m) (fullTwistOp B Chat ∘ₗ bulkTransferOp c u v) := by
  rw [partitionFn, ← LinearMap.comp_assoc, allRowTwists_comp_allColTwists]

/-- Pure boundary ket `|E⟩ ⊗ |S⟩ = (⨂_i |e⟩_{a_i}) ⊗ (⨂_j |s⟩_{b_j})` in `LatticeTensor n m`. -/
noncomputable def boundaryKet {n m : ℕ} (e s : SpinSpace) : LatticeTensor n m :=
  PiTensorProduct.tprod ℂ (Sum.elim (fun _ : Fin n ↦ e) (fun _ : Fin m ↦ s))

/-- Unfolding identity for `boundaryKet`. -/
theorem boundaryKet_def {n m : ℕ} (e s : SpinSpace) :
    boundaryKet (n := n) (m := m) e s =
      PiTensorProduct.tprod ℂ (Sum.elim (fun _ : Fin n ↦ e) (fun _ : Fin m ↦ s)) :=
  rfl

/-- Dual boundary bra `⟨W| ⊗ ⟨N| : Module.Dual ℂ (LatticeTensor n m)` pairing each row slot with
`⟨w|` and each column slot with `⟨n|`. -/
noncomputable def boundaryBra {n m : ℕ} (w nVec : SpinSpace) :
    Module.Dual ℂ (LatticeTensor n m) :=
  PiTensorProduct.dualDistrib
    (PiTensorProduct.tprod ℂ
      (Sum.elim (fun _ : Fin n ↦ spinDual w) (fun _ : Fin m ↦ spinDual nVec)))

/-- Action of `boundaryBra w nVec` on a pure tensor `⨂ₜ k, f k`. -/
@[simp, grind =]
theorem boundaryBra_tprod {n m : ℕ} (w nVec : SpinSpace) (f : Fin n ⊕ Fin m → SpinSpace) :
    boundaryBra w nVec (PiTensorProduct.tprod ℂ f) =
      (∏ i : Fin n, spinPair w (f (Sum.inl i))) *
        (∏ j : Fin m, spinPair nVec (f (Sum.inr j))) := by
  rw [boundaryBra, PiTensorProduct.dualDistrib_apply, Fintype.prod_sum_type]
  simp

/-- Action of `fullTwistOp` for rank-one twists `B = |e⟩⟨w|` and `Ĉ = |s⟩⟨n|` equals the rank-one
operator `(boundaryBra w nVec).smulRight (boundaryKet e s)`. -/
theorem fullTwistOp_rankOneTwist {n m : ℕ} (e w s nVec : SpinSpace) :
    fullTwistOp (n := n) (m := m) (rankOneTwist e w) (rankOneTwist s nVec) =
      (boundaryBra (n := n) (m := m) w nVec).smulRight (boundaryKet (n := n) (m := m) e s) := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, fullTwistOp, PiTensorProduct.map_tprod,
    LinearMap.smulRight_apply, boundaryBra_tprod, boundaryKet]
  have hfun : (fun k : Fin n ⊕ Fin m ↦
      Sum.elim (fun _ ↦ (rankOneTwist e w).toLin') (fun _ ↦ (rankOneTwist s nVec).toLin') k (f k)) =
      fun k ↦ (Sum.elim (fun i ↦ spinPair w (f (Sum.inl i)))
        (fun j ↦ spinPair nVec (f (Sum.inr j))) k) •
        Sum.elim (fun _ ↦ e) (fun _ ↦ s) k := by
    ext (i | j) s' <;> simp only [Sum.elim_inl, Sum.elim_inr, rankOneTwist_toLin'_apply]
  rw [hfun, MultilinearMap.map_smul_univ, Fintype.prod_sum_type]
  simp

/-- Rank-one matrix-element representation of the partition function: when `B = |e⟩⟨w|` and
`Ĉ = |s⟩⟨n|`, `Z_{nm}(ū | v̄ | B | Ĉ) = (⟨W| ⊗ ⟨N|) (bulkTransferOp c u v (|E⟩ ⊗ |S⟩))`. -/
theorem partitionFn_rankOneTwist (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (e w s nVec : SpinSpace) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      boundaryBra w nVec (bulkTransferOp c u v (boundaryKet e s)) := by
  have : Module.Free ℂ (LatticeTensor n m) :=
    Module.Free.of_basis (latticeBasis n m)
  rw [partitionFn_eq_trace_fullTwistOp, fullTwistOp_rankOneTwist]
  have hsmul : (boundaryBra (n := n) (m := m) w nVec).smulRight
      (boundaryKet (n := n) (m := m) e s) ∘ₗ bulkTransferOp c u v =
      (boundaryBra w nVec ∘ₗ bulkTransferOp c u v).smulRight
        (boundaryKet (n := n) (m := m) e s) := by
    ext x
    simp
  rw [hsmul, LinearMap.trace_smulRight, LinearMap.comp_apply]

/-- Explicit state-sum expansion of `partitionFn` in the coordinate function-space representation
`PiTensorProduct.piFunEquiv` over all boundary spin configurations `σ : Fin n ⊕ Fin m → Fin 2`. -/
theorem partitionFn_eq_basis_sum (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c u v B Chat =
      ∑ σ : Fin n ⊕ Fin m → Fin 2,
        PiTensorProduct.piFunEquiv (fun _ : Fin n ⊕ Fin m ↦ Fin 2)
          ((fullTwistOp B Chat ∘ₗ bulkTransferOp c u v)
            ((PiTensorProduct.piFunEquiv (fun _ : Fin n ⊕ Fin m ↦ Fin 2)).symm (Pi.single σ 1)))
          σ := by
  rw [partitionFn_eq_trace_fullTwistOp,
    LinearMap.trace_eq_matrix_trace ℂ (latticeBasis n m), Matrix.trace]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hsymm : (PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin n ⊕ Fin m ↦ Fin 2)).symm
      (Pi.single σ 1) = latticeBasis n m σ := by
    rw [PiTensorProduct.piFunEquiv_symm_single, latticeBasis, Basis.piTensorProduct_apply]
    simp [Pi.basisFun_apply]
  rw [hsymm]
  rfl

/-! ### Row/column permutation symmetries and zero-size base cases -/

private theorem slotROp_yang_baxter {ι : Type*} [DecidableEq ι] (c : ℂ) {p q r : ι}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (u v w : ℂ) :
    slotROp c p q (u - v) ∘ₗ slotROp c p r (u - w) ∘ₗ slotROp c q r (v - w) =
      slotROp c q r (v - w) ∘ₗ slotROp c p r (u - w) ∘ₗ slotROp c p q (u - v) := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, slotROp_tprod,
    map_add, map_smul]
  let c_pqr := fun k ↦ f (Equiv.swap p q (Equiv.swap q r k))
  let c_prq := fun k ↦ f (Equiv.swap q r (Equiv.swap p q k))
  have hpq_pr : (fun k ↦ f (Equiv.swap q r (Equiv.swap p r (Equiv.swap p q k)))) =
      fun k ↦ f (Equiv.swap p r k) := by
    funext k; congr 1
    grind
  have hqr_pr : (fun k ↦ f (Equiv.swap p q (Equiv.swap p r (Equiv.swap q r k)))) =
      fun k ↦ f (Equiv.swap p r k) := by
    funext k; congr 1
    grind
  have h_pr_pq : (fun k ↦ f (Equiv.swap p r (Equiv.swap p q k))) = c_pqr := by
    funext k; dsimp only [c_pqr]; congr 1
    grind
  have h_qr_pr : (fun k ↦ f (Equiv.swap q r (Equiv.swap p r k))) = c_pqr := by
    funext k; dsimp only [c_pqr]; congr 1
    grind
  have h_pq_pr : (fun k ↦ f (Equiv.swap p q (Equiv.swap p r k))) = c_prq := by
    funext k; dsimp only [c_prq]; congr 1
    grind
  have h_pr_qr : (fun k ↦ f (Equiv.swap p r (Equiv.swap q r k))) = c_prq := by
    funext k; dsimp only [c_prq]; congr 1
    grind
  rw [hpq_pr, hqr_pr, h_pr_pq, h_qr_pr, h_pq_pr, h_pr_qr]
  change ((v - w) / c) • (((u - w) / c) • (((u - v) / c) • PiTensorProduct.tprod ℂ f +
      PiTensorProduct.tprod ℂ fun k ↦ f (Equiv.swap p q k)) +
      (((u - v) / c) • PiTensorProduct.tprod ℂ (fun k ↦ f (Equiv.swap p r k)) +
        PiTensorProduct.tprod ℂ c_pqr)) +
      (((u - w) / c) • (((u - v) / c) • PiTensorProduct.tprod ℂ (fun k ↦ f (Equiv.swap q r k)) +
        PiTensorProduct.tprod ℂ c_prq) +
      (((u - v) / c) • PiTensorProduct.tprod ℂ c_pqr +
        PiTensorProduct.tprod ℂ fun k ↦ f (Equiv.swap p r k))) = _
  module

private theorem slotPermOp_comm_disjoint {ι : Type*} [DecidableEq ι] {p q r s : ι}
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    slotPermOp p q ∘ₗ slotPermOp r s = slotPermOp r s ∘ₗ slotPermOp p q := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, slotPermOp_tprod]
  congr 1; funext k; congr 1
  grind

private theorem slotROp_comm_disjoint {ι : Type*} [DecidableEq ι] (c : ℂ) {p q r s : ι}
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (x y : ℂ) :
    slotROp c p q x ∘ₗ slotROp c r s y = slotROp c r s y ∘ₗ slotROp c p q x := by
  simp only [slotROp, LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id,
    slotPermOp_comm_disjoint hpr hps hqr hqs]
  module

private theorem equiv_conj_swap_apply {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (a b : ι) (k : κ) :
    e (Equiv.swap a b (e.symm k)) = Equiv.swap (e a) (e b) k := by
  by_cases hka : k = e a
  · rw [hka, e.symm_apply_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]
  by_cases hkb : k = e b
  · rw [hkb, e.symm_apply_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
  have ha' : e.symm k ≠ a := fun h ↦ hka (by rw [← h, e.apply_symm_apply])
  have hb' : e.symm k ≠ b := fun h ↦ hkb (by rw [← h, e.apply_symm_apply])
  rw [Equiv.swap_apply_of_ne_of_ne ha' hb', e.apply_symm_apply,
    Equiv.swap_apply_of_ne_of_ne hka hkb]

private theorem slotPermOp_conj_slotROp {ι : Type*} [DecidableEq ι] (c : ℂ) (p q r s : ι)
    (x : ℂ) :
    slotPermOp p q ∘ₗ slotROp c r s x ∘ₗ slotPermOp p q =
      slotROp c (Equiv.swap p q r) (Equiv.swap p q s) x := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, slotROp_tprod,
    slotPermOp_tprod, map_add, map_smul]
  have h1 : (fun k ↦ f (Equiv.swap p q (Equiv.swap p q k))) = f :=
    funext fun k ↦ by rw [Equiv.swap_apply_self]
  have h2 : (fun k ↦ f (Equiv.swap p q (Equiv.swap r s (Equiv.swap p q k)))) =
      fun k ↦ f (Equiv.swap (Equiv.swap p q r) (Equiv.swap p q s) k) := by
    funext k; congr 1
    simpa using equiv_conj_swap_apply (Equiv.swap p q) r s k
  rw [h1, h2]

private theorem slotPermOp_comm_map {ι : Type*} [DecidableEq ι] (p q : ι)
    (g : ι → Module.End ℂ SpinSpace) (hpq : g p = g q) :
    slotPermOp p q ∘ₗ PiTensorProduct.map g = PiTensorProduct.map g ∘ₗ slotPermOp p q := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, slotPermOp_tprod,
    PiTensorProduct.map_tprod]
  congr 1; funext k
  by_cases hkp : k = p
  · rw [hkp, Equiv.swap_apply_left, hpq]
  by_cases hkq : k = q
  · rw [hkq, Equiv.swap_apply_right, hpq]
  rw [Equiv.swap_apply_of_ne_of_ne hkp hkq]

private theorem end_mul_eq_comp {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f g : Module.End ℂ M) : f * g = f ∘ₗ g :=
  rfl

private theorem foldr_comp_eq_mul_list_prod {M α : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : α → Module.End ℂ M) (l : List α) :
    l.foldr (fun a acc ↦ f a ∘ₗ acc) LinearMap.id = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons a tl ih => rw [List.foldr_cons, List.map_cons, List.prod_cons, ih]; rfl

private theorem list_prod_vertexROp_comm_of_not_mem {n m : ℕ} (c : ℂ) {p q : Fin n} (hpq : p ≠ q)
    (up : ℂ) (v : Fin m → ℂ) {j : Fin m} {l : List (Fin m)} (hnot : j ∉ l) (x : ℂ) :
    (l.map fun j' ↦ vertexROp c p j' (up - v j')).prod * vertexROp c q j x =
      vertexROp c q j x * (l.map fun j' ↦ vertexROp c p j' (up - v j')).prod := by
  induction l with
  | nil => simp
  | cons j' tl ih =>
    have hjj' : j ≠ j' := fun h ↦ hnot (h ▸ List.mem_cons_self)
    have htl : j ∉ tl := fun h ↦ hnot (List.mem_cons_of_mem j' h)
    have hc1 : vertexROp c p j' (up - v j') * vertexROp c q j x =
        vertexROp c q j x * vertexROp c p j' (up - v j') :=
      slotROp_comm_disjoint c (Sum.inl_injective.ne hpq) (by simp) (by simp)
        (Sum.inr_injective.ne hjj'.symm) _ _
    rw [List.map_cons, List.prod_cons, mul_assoc, ih htl, ← mul_assoc, hc1, mul_assoc]

private theorem rowTransferOp_intertwine {n m : ℕ} (c : ℂ) {p q : Fin n} (hpq : p ≠ q)
    (up uq : ℂ) (v : Fin m → ℂ) :
    slotROp c (Sum.inl p) (Sum.inl q) (up - uq) * rowTransferOp c p up v *
        rowTransferOp c q uq v =
      rowTransferOp c q uq v * rowTransferOp c p up v *
        slotROp c (Sum.inl p) (Sum.inl q) (up - uq) := by
  rw [rowTransferOp, rowTransferOp, foldr_comp_eq_mul_list_prod, foldr_comp_eq_mul_list_prod]
  have hgen : ∀ (l : List (Fin m)), l.Nodup →
      slotROp c (Sum.inl p) (Sum.inl q) (up - uq) *
        (l.map fun j ↦ vertexROp c p j (up - v j)).prod *
        (l.map fun j ↦ vertexROp c q j (uq - v j)).prod =
      (l.map fun j ↦ vertexROp c q j (uq - v j)).prod *
        (l.map fun j ↦ vertexROp c p j (up - v j)).prod *
        slotROp c (Sum.inl p) (Sum.inl q) (up - uq) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons j tl ih =>
      obtain ⟨hj_tl, hnd_tl⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      let Tp := (tl.map fun j' ↦ vertexROp c p j' (up - v j')).prod
      let Tq := (tl.map fun j' ↦ vertexROp c q j' (uq - v j')).prod
      let R0 : Module.End ℂ (LatticeTensor n m) :=
        slotROp c (Sum.inl p : Fin n ⊕ Fin m) (Sum.inl q) (up - uq)
      let Rp := vertexROp c p j (up - v j)
      let Rq := vertexROp c q j (uq - v j)
      have hcomm : Tp * Rq = Rq * Tp :=
        list_prod_vertexROp_comm_of_not_mem c hpq up v hj_tl (uq - v j)
      have hcomm' : Tq * Rp = Rp * Tq :=
        list_prod_vertexROp_comm_of_not_mem c hpq.symm uq v hj_tl (up - v j)
      have hyb : R0 * Rp * Rq = Rq * Rp * R0 := by
        have h := slotROp_yang_baxter c (p := (Sum.inl p : Fin n ⊕ Fin m))
          (q := Sum.inl q) (r := Sum.inr j)
          (Sum.inl_injective.ne hpq) (by simp) (by simp) up uq (v j)
        simpa only [R0, Rp, Rq, vertexROp, ← end_mul_eq_comp, mul_assoc] using h
      have ih' : R0 * Tp * Tq = Tq * Tp * R0 := ih hnd_tl
      calc
        R0 * (Rp * Tp) * (Rq * Tq)
          = R0 * Rp * (Tp * Rq) * Tq := by simp only [mul_assoc]
        _ = (R0 * Rp * Rq) * Tp * Tq := by rw [hcomm]; simp only [mul_assoc]
        _ = Rq * Rp * (R0 * Tp * Tq) := by rw [hyb]; simp only [mul_assoc]
        _ = Rq * (Rp * Tq) * Tp * R0 := by rw [ih', ← mul_assoc]; simp only [mul_assoc]
        _ = (Rq * Tq) * (Rp * Tp) * R0 := by rw [← hcomm']; simp only [mul_assoc]
  exact hgen (List.finRange m) (List.nodup_finRange m)

private theorem slotPermOp_conj_rowTransferOp {n m : ℕ} (c : ℂ) (p q i : Fin n) (x : ℂ)
    (v : Fin m → ℂ) :
    slotPermOp (Sum.inl p) (Sum.inl q) * rowTransferOp c i x v *
        slotPermOp (Sum.inl p) (Sum.inl q) =
      rowTransferOp c (Equiv.swap p q i) x v := by
  let Ppq : Module.End ℂ (LatticeTensor n m) := slotPermOp (Sum.inl p) (Sum.inl q)
  have hPpq_sq : Ppq * Ppq = 1 := slotPermOp_comp_self _ _
  rw [rowTransferOp, rowTransferOp, foldr_comp_eq_mul_list_prod, foldr_comp_eq_mul_list_prod]
  have hgen : ∀ l : List (Fin m),
      Ppq * (l.map fun j ↦ vertexROp c i j (x - v j)).prod * Ppq =
        (l.map fun j ↦ vertexROp c (Equiv.swap p q i) j (x - v j)).prod := by
    intro l
    induction l with
    | nil => simp [hPpq_sq]
    | cons j tl ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      let T := (tl.map fun j' ↦ vertexROp c i j' (x - v j')).prod
      have hsplit : Ppq * (vertexROp c i j (x - v j) * T) * Ppq =
          (Ppq * vertexROp c i j (x - v j) * Ppq) * (Ppq * T * Ppq) := by
        calc
          Ppq * (vertexROp c i j (x - v j) * T) * Ppq
            = Ppq * vertexROp c i j (x - v j) * 1 * T * Ppq := by simp only [mul_one, mul_assoc]
          _ = (Ppq * vertexROp c i j (x - v j) * Ppq) * (Ppq * T * Ppq) := by
              rw [← hPpq_sq]; simp only [mul_assoc]
      rw [hsplit, ih]
      congr 1
      have hconj : Ppq * vertexROp c i j (x - v j) * Ppq =
          slotROp c (Equiv.swap (Sum.inl p) (Sum.inl q) (Sum.inl i))
            (Equiv.swap (Sum.inl p) (Sum.inl q) (Sum.inr j)) (x - v j) := by
        have h := slotPermOp_conj_slotROp c (Sum.inl p : Fin n ⊕ Fin m) (Sum.inl q)
          (Sum.inl i) (Sum.inr j) (x - v j)
        simpa only [Ppq, vertexROp, ← end_mul_eq_comp, mul_assoc] using h
      rw [hconj]
      have h1 : Equiv.swap (Sum.inl p : Fin n ⊕ Fin m) (Sum.inl q) (Sum.inl i) =
          Sum.inl (Equiv.swap p q i) := by
        by_cases hip : i = p
        · rw [hip, Equiv.swap_apply_left, Equiv.swap_apply_left]
        by_cases hiq : i = q
        · rw [hiq, Equiv.swap_apply_right, Equiv.swap_apply_right]
        rw [Equiv.swap_apply_of_ne_of_ne hip hiq,
          Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hip) (Sum.inl_injective.ne hiq)]
      have h2 : Equiv.swap (Sum.inl p : Fin n ⊕ Fin m) (Sum.inl q) (Sum.inr j) = Sum.inr j :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
      rw [h1, h2, vertexROp]
  exact hgen (List.finRange m)

private theorem adjacent_rowTransferOp_intertwine {n m : ℕ} (c : ℂ) {p q : Fin n} (hpq : p ≠ q)
    (up uq : ℂ) (v : Fin m → ℂ) :
    (slotPermOp (Sum.inl p) (Sum.inl q) * slotROp c (Sum.inl p) (Sum.inl q) (up - uq)) *
        rowTransferOp c p up v * rowTransferOp c q uq v =
      rowTransferOp c p uq v * rowTransferOp c q up v *
        (slotPermOp (Sum.inl p) (Sum.inl q) * slotROp c (Sum.inl p) (Sum.inl q) (up - uq)) := by
  let Ppq : Module.End ℂ (LatticeTensor n m) := slotPermOp (Sum.inl p) (Sum.inl q)
  let R0 : Module.End ℂ (LatticeTensor n m) := slotROp c (Sum.inl p) (Sum.inl q) (up - uq)
  have hPpq_sq : Ppq * Ppq = 1 := slotPermOp_comp_self _ _
  have hint : R0 * rowTransferOp c p up v * rowTransferOp c q uq v =
      rowTransferOp c q uq v * rowTransferOp c p up v * R0 :=
    rowTransferOp_intertwine c hpq up uq v
  have hp_conj : Ppq * rowTransferOp c q uq v * Ppq = rowTransferOp c p uq v := by
    simpa [Ppq] using slotPermOp_conj_rowTransferOp c p q q uq v
  have hq_conj : Ppq * rowTransferOp c p up v * Ppq = rowTransferOp c q up v := by
    simpa [Ppq] using slotPermOp_conj_rowTransferOp c p q p up v
  calc
    (Ppq * R0) * rowTransferOp c p up v * rowTransferOp c q uq v
      = Ppq * (R0 * rowTransferOp c p up v * rowTransferOp c q uq v) := by simp only [mul_assoc]
    _ = Ppq * rowTransferOp c q uq v * 1 * rowTransferOp c p up v * 1 * R0 := by
        rw [hint]; simp only [mul_one, mul_assoc]
    _ = (Ppq * rowTransferOp c q uq v * Ppq) * (Ppq * rowTransferOp c p up v * Ppq) *
          (Ppq * R0) := by
        rw [← hPpq_sq]; simp only [mul_assoc]
    _ = rowTransferOp c p uq v * rowTransferOp c q up v * (Ppq * R0) := by
        rw [hp_conj, hq_conj]

private theorem list_finRange_split_adj {n : ℕ} (k : Fin n) :
    ∃ l₁ l₂ : List (Fin (n + 1)),
      List.finRange (n + 1) = l₁ ++ k.castSucc :: k.succ :: l₂ ∧
      k.castSucc ∉ l₁ ∧ k.succ ∉ l₁ ∧ k.castSucc ∉ l₂ ∧ k.succ ∉ l₂ := by
  let l := List.finRange (n + 1)
  have hl_len : l.length = n + 1 := List.length_finRange
  have hk0 : k.1 < l.length := by omega
  have hk1 : k.1 + 1 < l.length := by omega
  have hget0 : l[k.1] = k.castSucc := by
    simp only [l, List.getElem_finRange]
    ext; simp [Fin.val_castSucc]
  have hget1 : l[k.1 + 1] = k.succ := by
    simp only [l, List.getElem_finRange]
    ext; simp [Fin.val_succ]
  let l₁ := l.take k.1
  let l₂ := l.drop (k.1 + 2)
  have hsplit1 : l = l₁ ++ l.drop k.1 := (List.take_append_drop k.1 l).symm
  have hdrop0 : l.drop k.1 = l[k.1] :: l.drop (k.1 + 1) := List.drop_eq_getElem_cons hk0
  have hdrop1 : l.drop (k.1 + 1) = l[k.1 + 1] :: l₂ := List.drop_eq_getElem_cons hk1
  have hrange : l = l₁ ++ k.castSucc :: k.succ :: l₂ := by
    rw [hsplit1, hdrop0, hdrop1, hget0, hget1]
  have hnd : (l₁ ++ k.castSucc :: k.succ :: l₂).Nodup := hrange ▸ List.nodup_finRange (n + 1)
  obtain ⟨_, hnd_rest, hdisj⟩ := List.nodup_append.mp hnd
  obtain ⟨hks_not, hnd_s⟩ := List.nodup_cons.mp hnd_rest
  obtain ⟨hsucc_l₂, _⟩ := List.nodup_cons.mp hnd_s
  refine ⟨l₁, l₂, hrange, ?_, ?_, ?_, hsucc_l₂⟩
  · intro hm; exact hdisj _ hm _ List.mem_cons_self rfl
  · intro hm; exact hdisj _ hm _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  · intro hm; exact hks_not (List.mem_cons_of_mem _ hm)

private theorem slotPermOp_comm_rowTransferOp_of_ne {n m : ℕ} (c : ℂ) {p q r : Fin n}
    (hrp : r ≠ p) (hrq : r ≠ q) (ur : ℂ) (v : Fin m → ℂ) :
    slotPermOp (Sum.inl p) (Sum.inl q) * rowTransferOp c r ur v =
      rowTransferOp c r ur v * slotPermOp (Sum.inl p) (Sum.inl q) := by
  have h := slotPermOp_conj_rowTransferOp c p q r ur v
  rw [Equiv.swap_apply_of_ne_of_ne hrp hrq] at h
  have hsq : (slotPermOp (Sum.inl p : Fin n ⊕ Fin m) (Sum.inl q) :
      Module.End ℂ (LatticeTensor n m)) * slotPermOp (Sum.inl p) (Sum.inl q) = 1 :=
    slotPermOp_comp_self _ _
  calc
    slotPermOp (Sum.inl p) (Sum.inl q) * rowTransferOp c r ur v
      = (slotPermOp (Sum.inl p) (Sum.inl q) * rowTransferOp c r ur v *
          slotPermOp (Sum.inl p) (Sum.inl q)) * slotPermOp (Sum.inl p) (Sum.inl q) := by
        rw [mul_assoc, mul_assoc, hsq, mul_one]
    _ = rowTransferOp c r ur v * slotPermOp (Sum.inl p) (Sum.inl q) := by rw [h]

private theorem list_prod_rowTransferOp_comm_of_not_mem {n m : ℕ} (c : ℂ) {p q : Fin n}
    (u : Fin n → ℂ) (v : Fin m → ℂ) {l : List (Fin n)} (hp : p ∉ l) (hq : q ∉ l)
    (W : Module.End ℂ (LatticeTensor n m))
    (hW : ∀ r : Fin n, r ≠ p → r ≠ q → ∀ ur : ℂ,
      W * rowTransferOp c r ur v = rowTransferOp c r ur v * W) :
    W * (l.map fun i ↦ rowTransferOp c i (u i) v).prod =
      (l.map fun i ↦ rowTransferOp c i (u i) v).prod * W := by
  induction l with
  | nil => simp
  | cons i tl ih =>
    have hip : i ≠ p := fun h ↦ hp (h ▸ List.mem_cons_self)
    have hpl : p ∉ tl := fun h ↦ hp (List.mem_cons_of_mem i h)
    have hiq : i ≠ q := fun h ↦ hq (h ▸ List.mem_cons_self)
    have hql : q ∉ tl := fun h ↦ hq (List.mem_cons_of_mem i h)
    rw [List.map_cons, List.prod_cons, ← mul_assoc, hW i hip hiq (u i), mul_assoc, ih hpl hql,
      ← mul_assoc]

private def sandwichEndLinear {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L R : Module.End ℂ M) : Module.End ℂ M →ₗ[ℂ] Module.End ℂ M where
  toFun X := L * X * R
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' r X := by
    ext x; simp

private theorem exists_polynomial_rowTransferOp_entry (c : ℂ) {n m : ℕ} (i : Fin n)
    (v : Fin m → ℂ) (φ : Module.Dual ℂ (Module.End ℂ (LatticeTensor n m))) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, P.eval z = φ (rowTransferOp c i z v) := by
  have hgen : ∀ (l : List (Fin m))
      (ψ : Module.Dual ℂ (Module.End ℂ (LatticeTensor n m))),
      ∃ P : Polynomial ℂ, ∀ z : ℂ,
        P.eval z = ψ ((l.map fun j ↦ vertexROp c i j (z - v j)).prod) := by
    intro l
    induction l with
    | nil =>
      intro ψ
      exact ⟨Polynomial.C (ψ 1), fun _ ↦ by simp⟩
    | cons j tl ih =>
      intro ψ
      let ψ₁ : Module.Dual ℂ (Module.End ℂ (LatticeTensor n m)) :=
        ψ.comp (sandwichEndLinear 1 1)
      let ψ₂ : Module.Dual ℂ (Module.End ℂ (LatticeTensor n m)) :=
        ψ.comp (sandwichEndLinear (slotSwapOp i j) 1)
      obtain ⟨P₁, hP₁⟩ := ih ψ₁
      obtain ⟨P₂, hP₂⟩ := ih ψ₂
      refine ⟨(Polynomial.C c⁻¹ * (Polynomial.X - Polynomial.C (v j))) * P₁ + P₂, fun z ↦ ?_⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, hP₁ z, hP₂ z]
      rw [List.map_cons, List.prod_cons, vertexROp_def, add_mul, smul_mul_assoc,
        Module.End.one_eq_id.symm, one_mul, map_add, map_smul, smul_eq_mul]
      simp only [ψ₁, ψ₂, sandwichEndLinear, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        one_mul, mul_one]
      ring
  obtain ⟨P, hP⟩ := hgen (List.finRange m) φ
  exact ⟨P, fun z ↦ (hP z).trans (by rw [← foldr_comp_eq_mul_list_prod, rowTransferOp])⟩

private theorem partitionFn_swap_adj_rows (c : ℂ) {n m : ℕ} (k : Fin n)
    (u : Fin (n + 1) → ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c (u ∘ Equiv.swap k.castSucc k.succ) v B Chat =
      partitionFn c u v B Chat := by
  have hpq : k.castSucc ≠ k.succ := by
    intro h
    have := congrArg Fin.val h
    simp [Fin.val_castSucc, Fin.val_succ] at this
  obtain ⟨l₁, l₂, hrange, hpl₁, hql₁, hpl₂, hql₂⟩ := list_finRange_split_adj k
  have hbulk_mul : ∀ u' : Fin (n + 1) → ℂ,
      bulkTransferOp c u' v =
        (l₁.map fun i ↦ rowTransferOp c i (u' i) v).prod *
          rowTransferOp c k.castSucc (u' k.castSucc) v *
          rowTransferOp c k.succ (u' k.succ) v *
          (l₂.map fun i ↦ rowTransferOp c i (u' i) v).prod := by
    intro u'
    rw [bulkTransferOp, foldr_comp_eq_mul_list_prod, hrange, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    simp only [mul_assoc]
  have h_generic : ∀ up' : ℂ, ((up' - u k.succ) / c) ^ 2 ≠ 1 →
      partitionFn c ((Function.update u k.castSucc up') ∘ Equiv.swap k.castSucc k.succ) v B Chat =
        partitionFn c (Function.update u k.castSucc up') v B Chat := by
    intro up' hsq
    let u₁ := Function.update u k.castSucc up'
    have hu₁_p : u₁ k.castSucc = up' := Function.update_self k.castSucc up' u
    have hu₁_q : u₁ k.succ = u k.succ := Function.update_of_ne hpq.symm up' u
    let α := (up' - u k.succ) / c
    let Ppq : Module.End ℂ (LatticeTensor (n + 1) m) :=
      slotPermOp (Sum.inl k.castSucc) (Sum.inl k.succ)
    have hPpq_sq : Ppq * Ppq = 1 := slotPermOp_comp_self _ _
    let W : Module.End ℂ (LatticeTensor (n + 1) m) :=
      Ppq * slotROp c (Sum.inl k.castSucc) (Sum.inl k.succ) (up' - u k.succ)
    have hW_eq : W = α • Ppq + 1 := by
      change Ppq * (α • (1 : Module.End ℂ (LatticeTensor (n + 1) m)) + Ppq) = α • Ppq + 1
      rw [mul_add, mul_smul_comm, mul_one, hPpq_sq]
    have h1_sub : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.symm
    let Winv : Module.End ℂ (LatticeTensor (n + 1) m) := (1 - α ^ 2)⁻¹ • (1 - α • Ppq)
    have hW_mul : W * Winv = 1 := by
      rw [hW_eq]
      change (α • Ppq + 1) * ((1 - α ^ 2)⁻¹ • (1 - α • Ppq)) = 1
      rw [mul_smul_comm, add_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, mul_smul_comm,
        hPpq_sq]
      have hlin : (1 - α ^ 2)⁻¹ • (α • (Ppq - α • 1) + (1 - α • Ppq)) =
          ((1 - α ^ 2)⁻¹ * (1 - α ^ 2)) • (1 : Module.End ℂ (LatticeTensor (n + 1) m)) := by
        module
      rw [hlin, inv_mul_cancel₀ h1_sub, one_smul]
    have hWinv_mul : Winv * W = 1 := by
      rw [hW_eq]
      change ((1 - α ^ 2)⁻¹ • (1 - α • Ppq)) * (α • Ppq + 1) = 1
      rw [smul_mul_assoc, sub_mul, one_mul, smul_mul_assoc, mul_add, mul_one, mul_smul_comm,
        hPpq_sq]
      have hlin : (1 - α ^ 2)⁻¹ • (α • Ppq + 1 - α • (α • 1 + Ppq)) =
          ((1 - α ^ 2)⁻¹ * (1 - α ^ 2)) • (1 : Module.End ℂ (LatticeTensor (n + 1) m)) := by
        module
      rw [hlin, inv_mul_cancel₀ h1_sub, one_smul]
    let uW : (Module.End ℂ (LatticeTensor (n + 1) m))ˣ := ⟨W, Winv, hW_mul, hWinv_mul⟩
    have hW_twist : W * fullTwistOp B Chat = fullTwistOp B Chat * W := by
      have hP_twist : Ppq * fullTwistOp B Chat = fullTwistOp B Chat * Ppq :=
        slotPermOp_comm_map (Sum.inl k.castSucc) (Sum.inl k.succ) _ rfl
      rw [hW_eq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hP_twist]
    have hW_other : ∀ r : Fin (n + 1), r ≠ k.castSucc → r ≠ k.succ → ∀ ur : ℂ,
        W * rowTransferOp c r ur v = rowTransferOp c r ur v * W := by
      intro r hrp hrq ur
      rw [hW_eq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        slotPermOp_comm_rowTransferOp_of_ne c hrp hrq ur v]
    have h_bulk :
        W * bulkTransferOp c u₁ v =
          bulkTransferOp c (u₁ ∘ Equiv.swap k.castSucc k.succ) v * W := by
      rw [hbulk_mul u₁, hbulk_mul (u₁ ∘ Equiv.swap k.castSucc k.succ)]
      let T₁ := (l₁.map fun i ↦ rowTransferOp c i (u₁ i) v).prod
      let T₂ := (l₂.map fun i ↦ rowTransferOp c i (u₁ i) v).prod
      have hl₁_eq :
          (l₁.map fun i ↦ rowTransferOp c i ((u₁ ∘ Equiv.swap k.castSucc k.succ) i) v).prod =
            T₁ := by
        congr 1; apply List.map_congr_left; intro i hi
        have hip : i ≠ k.castSucc := fun h ↦ hpl₁ (h ▸ hi)
        have hiq : i ≠ k.succ := fun h ↦ hql₁ (h ▸ hi)
        simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hip hiq]
      have hl₂_eq :
          (l₂.map fun i ↦ rowTransferOp c i ((u₁ ∘ Equiv.swap k.castSucc k.succ) i) v).prod =
            T₂ := by
        congr 1; apply List.map_congr_left; intro i hi
        have hip : i ≠ k.castSucc := fun h ↦ hpl₂ (h ▸ hi)
        have hiq : i ≠ k.succ := fun h ↦ hql₂ (h ▸ hi)
        simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hip hiq]
      rw [hl₁_eq, hl₂_eq]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hu₁_p, hu₁_q]
      have hcomm₁ : W * T₁ = T₁ * W :=
        list_prod_rowTransferOp_comm_of_not_mem c u₁ v hpl₁ hql₁ W hW_other
      have hcomm₂ : W * T₂ = T₂ * W :=
        list_prod_rowTransferOp_comm_of_not_mem c u₁ v hpl₂ hql₂ W hW_other
      have hadj : W * rowTransferOp c k.castSucc up' v * rowTransferOp c k.succ (u k.succ) v =
          rowTransferOp c k.castSucc (u k.succ) v * rowTransferOp c k.succ up' v * W :=
        adjacent_rowTransferOp_intertwine c hpq up' (u k.succ) v
      calc
        W * (T₁ * rowTransferOp c k.castSucc up' v * rowTransferOp c k.succ (u k.succ) v * T₂)
          = (W * T₁) * rowTransferOp c k.castSucc up' v *
              rowTransferOp c k.succ (u k.succ) v * T₂ := by simp only [mul_assoc]
        _ = T₁ * (W * rowTransferOp c k.castSucc up' v *
              rowTransferOp c k.succ (u k.succ) v) * T₂ := by rw [hcomm₁]; simp only [mul_assoc]
        _ = T₁ * rowTransferOp c k.castSucc (u k.succ) v * rowTransferOp c k.succ up' v *
              (W * T₂) := by rw [hadj]; simp only [mul_assoc]
        _ = (T₁ * rowTransferOp c k.castSucc (u k.succ) v *
              rowTransferOp c k.succ up' v * T₂) * W := by rw [hcomm₂]; simp only [mul_assoc]
    rw [partitionFn_eq_trace_fullTwistOp, partitionFn_eq_trace_fullTwistOp,
      ← end_mul_eq_comp, ← end_mul_eq_comp]
    have hconj : (uW : Module.End ℂ (LatticeTensor (n + 1) m)) *
        (fullTwistOp B Chat * bulkTransferOp c u₁ v) * (↑uW⁻¹ : Module.End ℂ _) =
        fullTwistOp B Chat * bulkTransferOp c (u₁ ∘ Equiv.swap k.castSucc k.succ) v := by
      change W * (fullTwistOp B Chat * bulkTransferOp c u₁ v) * Winv = _
      calc
        W * (fullTwistOp B Chat * bulkTransferOp c u₁ v) * Winv
          = (W * fullTwistOp B Chat) * bulkTransferOp c u₁ v * Winv := by simp only [mul_assoc]
        _ = fullTwistOp B Chat * (W * bulkTransferOp c u₁ v) * Winv := by
            rw [hW_twist]; simp only [mul_assoc]
        _ = fullTwistOp B Chat * bulkTransferOp c (u₁ ∘ Equiv.swap k.castSucc k.succ) v *
              (W * Winv) := by rw [h_bulk]; simp only [mul_assoc]
        _ = fullTwistOp B Chat * bulkTransferOp c (u₁ ∘ Equiv.swap k.castSucc k.succ) v := by
            rw [hW_mul, mul_one]
    rw [← hconj, LinearMap.trace_conj]
  by_cases hc : c = 0
  · subst hc
    have hspec : ((u k.castSucc - u k.succ) / 0) ^ 2 ≠ 1 := by norm_num
    simpa [Function.update_eq_self] using h_generic (u k.castSucc) hspec
  · let T₁ := (l₁.map fun i ↦ rowTransferOp c i (u i) v).prod
    let T₂ := (l₂.map fun i ↦ rowTransferOp c i (u i) v).prod
    have h_rhs_poly : ∃ P : Polynomial ℂ, ∀ z : ℂ,
        P.eval z = partitionFn c (Function.update u k.castSucc z) v B Chat := by
      let φ : Module.Dual ℂ (Module.End ℂ (LatticeTensor (n + 1) m)) :=
        (LinearMap.trace ℂ (LatticeTensor (n + 1) m)).comp
          (sandwichEndLinear (fullTwistOp B Chat * T₁) (rowTransferOp c k.succ (u k.succ) v * T₂))
      obtain ⟨P, hP⟩ := exists_polynomial_rowTransferOp_entry c k.castSucc v φ
      refine ⟨P, fun z ↦ (hP z).trans ?_⟩
      rw [partitionFn_eq_trace_fullTwistOp, ← end_mul_eq_comp, hbulk_mul]
      have hl₁ : (l₁.map fun i ↦ rowTransferOp c i (Function.update u k.castSucc z i) v).prod =
          T₁ := by
        congr 1; apply List.map_congr_left; intro i hi
        have hip : i ≠ k.castSucc := fun h ↦ hpl₁ (h ▸ hi)
        rw [Function.update_of_ne hip]
      have hl₂ : (l₂.map fun i ↦ rowTransferOp c i (Function.update u k.castSucc z i) v).prod =
          T₂ := by
        congr 1; apply List.map_congr_left; intro i hi
        have hip : i ≠ k.castSucc := fun h ↦ hpl₂ (h ▸ hi)
        rw [Function.update_of_ne hip]
      rw [hl₁, hl₂, Function.update_self, Function.update_of_ne hpq.symm]
      simp [φ, sandwichEndLinear, mul_assoc]
    have h_lhs_poly : ∃ Q : Polynomial ℂ, ∀ z : ℂ,
        Q.eval z =
          partitionFn c ((Function.update u k.castSucc z) ∘ Equiv.swap k.castSucc k.succ)
            v B Chat := by
      let φ : Module.Dual ℂ (Module.End ℂ (LatticeTensor (n + 1) m)) :=
        (LinearMap.trace ℂ (LatticeTensor (n + 1) m)).comp
          (sandwichEndLinear (fullTwistOp B Chat * T₁ * rowTransferOp c k.castSucc (u k.succ) v)
            T₂)
      obtain ⟨Q, hQ⟩ := exists_polynomial_rowTransferOp_entry c k.succ v φ
      refine ⟨Q, fun z ↦ (hQ z).trans ?_⟩
      rw [partitionFn_eq_trace_fullTwistOp, ← end_mul_eq_comp, hbulk_mul]
      have hl₁ : (l₁.map fun i ↦ rowTransferOp c i
          (((Function.update u k.castSucc z) ∘ Equiv.swap k.castSucc k.succ) i) v).prod = T₁ := by
        congr 1; apply List.map_congr_left; intro i hi
        have hip : i ≠ k.castSucc := fun h ↦ hpl₁ (h ▸ hi)
        have hiq : i ≠ k.succ := fun h ↦ hql₁ (h ▸ hi)
        simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hip hiq, Function.update_of_ne hip]
      have hl₂ : (l₂.map fun i ↦ rowTransferOp c i
          (((Function.update u k.castSucc z) ∘ Equiv.swap k.castSucc k.succ) i) v).prod = T₂ := by
        congr 1; apply List.map_congr_left; intro i hi
        have hip : i ≠ k.castSucc := fun h ↦ hpl₂ (h ▸ hi)
        have hiq : i ≠ k.succ := fun h ↦ hql₂ (h ▸ hi)
        simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hip hiq, Function.update_of_ne hip]
      rw [hl₁, hl₂]
      simp [φ, sandwichEndLinear, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Function.update_self, Function.update_of_ne hpq.symm, mul_assoc]
    obtain ⟨P, hP⟩ := h_rhs_poly
    obtain ⟨Q, hQ⟩ := h_lhs_poly
    have hPQ : Q = P := by
      by_contra hne
      have hsub_ne : Q - P ≠ 0 := sub_ne_zero.mpr hne
      let f : ℕ → ℂ := fun m' ↦ u k.succ + ((m' + 1 : ℕ) : ℂ) * (2 * c)
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hmul : (((a + 1 : ℕ) : ℂ) - ((b + 1 : ℕ) : ℂ)) * (2 * c) = 0 := by
          dsimp [f] at hab; linear_combination hab
        have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
        have hcast := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h2c)
        exact Nat.succ_injective (Nat.cast_injective hcast)
      have hf_eval : ∀ m' : ℕ, Polynomial.IsRoot (Q - P) (f m') := by
        intro m'
        rw [Polynomial.IsRoot, Polynomial.eval_sub, hQ, hP, sub_eq_zero]
        apply h_generic
        have hcalc : (f m' - u k.succ) / c = ((2 * (m' + 1) : ℕ) : ℂ) := by
          dsimp [f]
          push_cast
          field_simp [hc]
          ring
        rw [hcalc, ← Nat.cast_pow, ne_eq, Nat.cast_eq_one]
        intro h1
        have hge : 2 * 2 ≤ (2 * (m' + 1)) ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul (by omega) (by omega)
        omega
      exact hsub_ne (Polynomial.eq_zero_of_infinite_isRoot (Q - P)
        ((Set.infinite_range_of_injective hf_inj).mono (by rintro _ ⟨m', rfl⟩; exact hf_eval m')))
    have heval := congrArg (Polynomial.eval (u k.castSucc)) hPQ
    rw [hQ (u k.castSucc), hP (u k.castSucc), Function.update_eq_self] at heval
    exact heval

/-- Row-inhomogeneity permutation symmetry:
`Z_{nm}(ū ∘ σ | v̄ | B | Ĉ) = Z_{nm}(ū | v̄ | B | Ĉ)` for every permutation
`σ : Equiv.Perm (Fin n)` and arbitrary boundary twist matrices `B, Chat`. -/
theorem partitionFn_perm_rows (c : ℂ) {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Fin n → ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c (u ∘ σ) v B Chat = partitionFn c u v B Chat := by
  cases n with
  | zero =>
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ; rfl
  | succ n' =>
    let S : Submonoid (Equiv.Perm (Fin (n' + 1))) :=
      { carrier := { π | ∀ u' : Fin (n' + 1) → ℂ,
          partitionFn c (u' ∘ π) v B Chat = partitionFn c u' v B Chat }
        one_mem' := fun u' ↦ rfl
        mul_mem' := fun {π₁ π₂} h₁ h₂ u' ↦ by
          change partitionFn c ((u' ∘ π₁) ∘ π₂) v B Chat = partitionFn c u' v B Chat
          rw [h₂ (u' ∘ π₁), h₁ u'] }
    have htop : Submonoid.closure
        (Set.range fun k : Fin n' ↦ Equiv.swap k.castSucc k.succ) ≤ S := by
      rw [Submonoid.closure_le]
      rintro _ ⟨k, rfl⟩ u'
      exact partitionFn_swap_adj_rows c k u' v B Chat
    rw [Equiv.Perm.mclosure_swap_castSucc_succ] at htop
    exact htop trivial u

end Papers.arxiv_2509_11797

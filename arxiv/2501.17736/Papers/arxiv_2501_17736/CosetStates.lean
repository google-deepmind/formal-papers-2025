module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schleppy, Emina Soljanin, "Winning
   Rates of $(n,k)$ Quantum Coset Monogamy Games", arXiv:2501.17736 (v2),
   https://arxiv.org/abs/2501.17736v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17736.SubspacePermutations
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.FieldTheory.Finiteness

/-!
# Multi-Qubit Coset States, Hadamard Duality, and Projector Overlap Bounds

This module formalizes the multi-qubit Hilbert space preliminaries, subspace and coset states,
Hadamard duality, and coset projector norm estimates of Section 2 of Schleppy and Soljanin
(`arXiv:2501.17736v2`):

1. **Multi-qubit Hilbert space and Pauli operators**: `QubitVec n` as
   `EuclideanSpace ℂ (Fin n → ZMod 2)`, computational basis kets `compKet` and orthonormal basis
   `compBasis`, binary phase characters `bitPhase`, character orthogonality sums over binary
   subspaces (`sum_submodule_bitPhase_dotProduct`) and dual coset representatives
   (`sum_cosetReps_dual_bitPhase_dotProduct`), and multi-qubit Pauli operators `pauliX` and
   `pauliZ`.
2. **Subspace and coset states**: `subspaceState`, `cosetState`, Pauli representation
   `cosetState_eq_pauliX_pauliZ`, global phase invariance under `W` and `W^\perp` translations
   (`cosetState_add_mem`, `rankOne_cosetState_add_mem`), the exact inner product norm formula
   `norm_inner_cosetState`, unit normalization `norm_cosetState`, orthogonality
   `orthonormal_cosetState`, and the orthonormal coset basis `cosetBasis`.
3. **Hadamard dual relation**: $n$-qubit Hadamard operator `hadamardOp`, self-adjointness
   `hadamardOp_adjoint`, involution `hadamardOp_hadamardOp`, and coset state duality
   `hadamardOp_cosetState` and `hadamardOp_conj_rankOne_cosetState`.
4. **Coset projector product norm bound**: dual-coset completeness
   `sum_rankOne_cosetState_dual_eq_cosetProj` and the operator norm inequality
   `norm_sum_rankOne_cosetState_mul_le`.

## Main declarations

- `Papers.arxiv_2501_17736.QubitVec`, `Papers.arxiv_2501_17736.compKet`,
  `Papers.arxiv_2501_17736.compBasis`, `Papers.arxiv_2501_17736.bitPhase`,
  `Papers.arxiv_2501_17736.pauliX`, `Papers.arxiv_2501_17736.pauliZ`
- `Papers.arxiv_2501_17736.subspaceState`, `Papers.arxiv_2501_17736.cosetState`,
  `Papers.arxiv_2501_17736.cosetState_add_mem`,
  `Papers.arxiv_2501_17736.norm_inner_cosetState`, `Papers.arxiv_2501_17736.cosetBasis`
- `Papers.arxiv_2501_17736.hadamardOp`, `Papers.arxiv_2501_17736.hadamardOp_cosetState`,
  `Papers.arxiv_2501_17736.hadamardOp_conj_rankOne_cosetState`
- `Papers.arxiv_2501_17736.sum_rankOne_cosetState_dual_eq_cosetProj`,
  `Papers.arxiv_2501_17736.norm_sum_rankOne_cosetState_mul_le`

## Source correspondence

- `Allerton2025.tex`:
  - `\label{eq:SubspaceState}`: `subspaceState`
  - `\label{eq:CosetState}`: `cosetState`, `cosetState_eq_pauliX_pauliZ`
  - `\label{eq:innerProd}`: `norm_inner_cosetState`
  - `\label{lem:prodOfSumOfCosetStates}`: `norm_sum_rankOne_cosetState_mul_le`
  - Section 2 Hadamard dual relation: `hadamardOp_cosetState`, `hadamardOp_conj_rankOne_cosetState`,
    `hadamardOp_cosetState_counterexample`

## Formalization Notes

- `Allerton2025.tex:159` (`arXiv:2501.17736v2`): writes
  $H^{\otimes n}\ket{W_{x,z}} = \ket{W^\perp_{z,x}}$ without noting the global phase
  $(-1)^{x \cdot z}$ (which equals $-1$ when $x \cdot z = 1$; see
  `hadamardOp_cosetState_counterexample`). Formalized with the exact phase $(-1)^{x \cdot z}$ in
  `hadamardOp_cosetState`; rank-one projector conjugation (`hadamardOp_conj_rankOne_cosetState`)
  and all main theorems are unaffected. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17736

open scoped InnerProductSpace ComplexConjugate Papers.arxiv_2501_17736

section QubitHilbertSpace

/-- The $n$-qubit complex Hilbert space $(\mathbb{C}^2)^{\otimes n}$ modeled on
$\mathbb{F}_2^n \to \mathbb{C}$. -/
abbrev QubitVec (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → ZMod 2)

/-- The computational basis state $\ket{y} \in (\mathbb{C}^2)^{\otimes n}$ indexed by
$y \in \mathbb{F}_2^n$. -/
noncomputable def compKet {n : ℕ} (y : Fin n → ZMod 2) : QubitVec n :=
  EuclideanSpace.single y (1 : ℂ)

/-- The computational orthonormal basis $\{\ket{y}\}_{y \in \mathbb{F}_2^n}$ of
$(\mathbb{C}^2)^{\otimes n}$. -/
noncomputable def compBasis (n : ℕ) : OrthonormalBasis (Fin n → ZMod 2) ℂ (QubitVec n) :=
  EuclideanSpace.basisFun (Fin n → ZMod 2) ℂ

@[simp]
theorem compBasis_apply {n : ℕ} (y : Fin n → ZMod 2) :
    compBasis n y = compKet y :=
  EuclideanSpace.basisFun_apply (Fin n → ZMod 2) ℂ y

/-- The computational basis kets $\{\ket{y}\}_{y \in \mathbb{F}_2^n}$ form an orthonormal family. -/
theorem orthonormal_compKet {n : ℕ} :
    Orthonormal ℂ (compKet : (Fin n → ZMod 2) → QubitVec n) := by
  have hfun : (compKet : (Fin n → ZMod 2) → QubitVec n) = ⇑(compBasis n) :=
    funext fun y ↦ (compBasis_apply y).symm
  rw [hfun]
  exact (compBasis n).orthonormal

/-- Inner product of two computational basis kets: $\langle y \mid y' \rangle = \delta_{y, y'}$. -/
theorem inner_compKet {n : ℕ} (y y' : Fin n → ZMod 2) :
    ⟪compKet y, compKet y'⟫_ℂ = if y = y' then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal_compKet y y'

/-- Every computational basis ket has unit norm. -/
@[simp]
theorem norm_compKet {n : ℕ} (y : Fin n → ZMod 2) :
    ‖compKet y‖ = 1 :=
  orthonormal_compKet.norm_eq_one y

@[simp]
theorem inner_compKet_left {n : ℕ} (y : Fin n → ZMod 2) (ψ : QubitVec n) :
    ⟪compKet y, ψ⟫_ℂ = ψ y := by
  rw [← compBasis_apply]
  exact EuclideanSpace.basisFun_inner (Fin n → ZMod 2) ℂ ψ y

theorem sum_compKet_smul {n : ℕ} (ψ : QubitVec n) :
    ∑ y : Fin n → ZMod 2, ψ y • compKet y = ψ := by
  have h := (compBasis n).sum_repr' ψ
  simp_rw [compBasis_apply, inner_compKet_left] at h
  exact h

/-- The binary sign character $(-1)^a \in \mathbb{C}$ for $a \in \mathbb{F}_2$. -/
def bitPhase (a : ZMod 2) : ℂ :=
  (-1 : ℂ) ^ a.val

private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp]
theorem bitPhase_zero : bitPhase 0 = 1 := by
  rw [bitPhase, zmod2_val_zero, pow_zero]

@[simp]
theorem bitPhase_one : bitPhase 1 = -1 := by
  rw [bitPhase, zmod2_val_one, pow_one]

@[simp]
theorem bitPhase_add (a b : ZMod 2) :
    bitPhase (a + b) = bitPhase a * bitPhase b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, bitPhase_zero, bitPhase_one, neg_mul_neg, one_mul]

@[simp]
theorem bitPhase_mul_self (a : ZMod 2) :
    bitPhase a * bitPhase a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

@[simp]
theorem star_bitPhase (a : ZMod 2) :
    star (bitPhase a) = bitPhase a := by
  rcases zmod2_cases a with rfl | rfl <;> simp

@[simp]
theorem norm_bitPhase (a : ZMod 2) :
    ‖bitPhase a‖ = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> rfl

private lemma vec_zmod2_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i
  exact zmod2_add_self (x i)

private lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> rfl

private lemma vec_zmod2_sub_eq_add {n : ℕ} (x y : Fin n → ZMod 2) : x - y = x + y := by
  ext i
  exact zmod2_sub_eq_add (x i) (y i)

private lemma zmod2_ne_zero_eq_one {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · exact False.elim (ha rfl)
  · rfl

private lemma finrank_zmod2_top (n : ℕ) :
    Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = n := by
  rw [finrank_top, Module.finrank_fin_fun]

private lemma card_submodule_zmod2 {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
  have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
  rwa [ZMod.card] at hcard

private lemma mem_dualSubmodule_top_iff {n : ℕ} (z : Fin n → ZMod 2) :
    z ∈ dualSubmodule (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ↔ z = 0 := by
  rw [mem_dualSubmodule_iff]
  refine ⟨fun hz ↦ ?_, fun hz x _ ↦ by simp [hz]⟩
  ext i
  simpa using hz (Pi.single i 1) Submodule.mem_top

/-- Character orthogonality over a binary subspace $W \le \mathbb{F}_2^n$:
$\sum_{u \in W} (-1)^{z \cdot u} = 2^{\dim W}$ if $z \in W^\perp$, and $0$ otherwise. -/
theorem sum_submodule_bitPhase_dotProduct {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (z : Fin n → ZMod 2) :
    ∑ u : W, bitPhase (z ⬝ᵥ u.1) =
      by classical exact
        if z ∈ dualSubmodule W then (2 ^ Module.finrank (ZMod 2) W : ℂ) else 0 := by
  classical
  split_ifs with hz
  · have hterm : ∀ u : W, bitPhase (z ⬝ᵥ u.1) = 1 := fun u ↦ by
      have hdot : z ⬝ᵥ u.1 = 0 := by
        rw [dotProduct_comm]
        exact (mem_dualSubmodule_iff.mp hz) u.1 u.2
      rw [hdot, bitPhase_zero]
    simp [hterm, card_submodule_zmod2]
  · rw [mem_dualSubmodule_iff] at hz
    push Not at hz
    obtain ⟨u₀, hu₀, hne⟩ := hz
    have hdot1 : z ⬝ᵥ u₀ = 1 :=
      zmod2_ne_zero_eq_one (by simpa [dotProduct_comm] using hne)
    let w₀ : W := ⟨u₀, hu₀⟩
    have hshift :
        (∑ u : W, bitPhase (z ⬝ᵥ u.1)) =
          ∑ u : W, bitPhase (z ⬝ᵥ (u + w₀).1) :=
      (Fintype.sum_equiv (Equiv.addRight w₀) _ _ (fun _ ↦ rfl)).symm
    have hneg :
        (∑ u : W, bitPhase (z ⬝ᵥ (u + w₀).1)) =
          - ∑ u : W, bitPhase (z ⬝ᵥ u.1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change bitPhase (z ⬝ᵥ (u.1 + u₀)) = - bitPhase (z ⬝ᵥ u.1)
      rw [dotProduct_add, bitPhase_add, hdot1, bitPhase_one, mul_neg_one]
    have hdouble : (∑ u : W, bitPhase (z ⬝ᵥ u.1)) + ∑ u : W, bitPhase (z ⬝ᵥ u.1) = 0 := by
      calc
        (∑ u : W, bitPhase (z ⬝ᵥ u.1)) + ∑ u : W, bitPhase (z ⬝ᵥ u.1)
            = (∑ u : W, bitPhase (z ⬝ᵥ u.1)) + - ∑ u : W, bitPhase (z ⬝ᵥ u.1) := by
                nth_rw 2 [hshift]
                rw [hneg]
        _ = 0 := add_neg_cancel _
    linear_combination (1 / 2 : ℂ) * hdouble

private lemma sum_univ_bitPhase_dotProduct {n : ℕ} (u : Fin n → ZMod 2) :
    ∑ y : Fin n → ZMod 2, bitPhase (y ⬝ᵥ u) = if u = 0 then (2 ^ n : ℂ) else 0 := by
  have heq :
      (∑ y : Fin n → ZMod 2, bitPhase (y ⬝ᵥ u)) =
        ∑ y : (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)), bitPhase (u ⬝ᵥ y.1) := by
    refine (Fintype.sum_equiv Submodule.topEquiv.toEquiv _ _ fun y ↦ ?_).symm
    simp [dotProduct_comm]
  simp_rw [heq, sum_submodule_bitPhase_dotProduct, mem_dualSubmodule_top_iff, finrank_zmod2_top]

/-- Character orthogonality over dual coset representatives $\mathrm{CS}(W^\perp)$: for $u \in W$,
$\sum_{z \in \mathrm{CS}(W^\perp)} (-1)^{z \cdot u} = 2^k$ if $u = 0$, and $0$ otherwise. -/
theorem sum_cosetReps_dual_bitPhase_dotProduct {n k : ℕ} (hkn : k ≤ n) (W : BinSubspace n k)
    {u : Fin n → ZMod 2} (hu : u ∈ W.submodule) :
    ∑ z ∈ cosetReps (dualSubmodule W.submodule), bitPhase (z ⬝ᵥ u) =
      if u = 0 then (2 ^ k : ℂ) else 0 := by
  have hdecomp := sum_univ_eq_sum_cosetRepSet_sum_submodule
    (isCosetRepSet_cosetReps (dualSubmodule W.submodule)) (fun y ↦ bitPhase (y ⬝ᵥ u))
  have hinner :
      (∑ z ∈ cosetReps (dualSubmodule W.submodule),
        ∑ v : dualSubmodule W.submodule, bitPhase ((z + v.1) ⬝ᵥ u)) =
        (2 ^ (n - k) : ℂ) * ∑ z ∈ cosetReps (dualSubmodule W.submodule), bitPhase (z ⬝ᵥ u) := by
    rw [Finset.mul_sum (R := ℂ)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hterm : ∀ v : dualSubmodule W.submodule, bitPhase ((z + v.1) ⬝ᵥ u) = bitPhase (z ⬝ᵥ u) :=
      fun v ↦ by
        have hv : v.1 ⬝ᵥ u = 0 := by
          rw [dotProduct_comm]
          exact (mem_dualSubmodule_iff.mp v.2) u hu
        rw [add_dotProduct, hv, add_zero]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_submodule_zmod2, finrank_dualSubmodule, W.finrank_submodule]
    push_cast
    rfl
  rw [sum_univ_bitPhase_dotProduct, hinner] at hdecomp
  have hpow : (2 ^ n : ℂ) = (2 ^ (n - k) : ℂ) * (2 ^ k : ℂ) := by
    have hnat : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    exact_mod_cast hnat
  have hne : (2 ^ (n - k) : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hne
  rw [← hdecomp]
  split_ifs
  · exact hpow
  · simp

/-- Multi-qubit Pauli-$X$ operator $X^x = \bigotimes_{i=1}^n X^{x_i}$ sending $\ket{y}$ to
$\ket{x + y}$. -/
noncomputable def pauliX {n : ℕ} (x : Fin n → ZMod 2) : QubitVec n →ₗᵢ[ℂ] QubitVec n :=
  ((compBasis n).equiv (compBasis n) (Equiv.addLeft x)).toLinearIsometry

/-- Action of $X^x$ on computational basis kets: $X^x \ket{y} = \ket{x + y}$. -/
@[simp]
theorem pauliX_compKet {n : ℕ} (x y : Fin n → ZMod 2) :
    pauliX x (compKet y) = compKet (x + y) := by
  rw [← compBasis_apply y, ← compBasis_apply (x + y)]
  exact (compBasis n).equiv_apply_basis (compBasis n) (Equiv.addLeft x) y

private lemma pauliZLM_compKet {n : ℕ} (z y : Fin n → ZMod 2) :
    ((compBasis n).toBasis.constr ℂ fun w ↦ bitPhase (z ⬝ᵥ w) • compKet w) (compKet y) =
      bitPhase (z ⬝ᵥ y) • compKet y := by
  have h := (compBasis n).toBasis.constr_basis ℂ (fun w ↦ bitPhase (z ⬝ᵥ w) • compKet w) y
  simpa [OrthonormalBasis.coe_toBasis, compBasis_apply] using h

private lemma pauliZLM_inner {n : ℕ} (z : Fin n → ZMod 2) (ψ φ : QubitVec n) :
    ⟪((compBasis n).toBasis.constr ℂ fun w ↦ bitPhase (z ⬝ᵥ w) • compKet w) ψ,
      ((compBasis n).toBasis.constr ℂ fun w ↦ bitPhase (z ⬝ᵥ w) • compKet w) φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [← sum_compKet_smul ψ, ← sum_compKet_smul φ]
  simp only [map_sum, map_smul, pauliZLM_compKet, smul_smul]
  simp_rw [sum_inner (𝕜 := ℂ), inner_sum (𝕜 := ℂ), inner_smul_left, inner_smul_right,
    inner_compKet]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single y, Finset.sum_eq_single y]
  · simp only [↓reduceIte, mul_one, starRingEnd_apply, star_mul', star_bitPhase]
    calc
      (star (ψ y) * bitPhase (z ⬝ᵥ y)) * (φ y * bitPhase (z ⬝ᵥ y))
          = star (ψ y) * (bitPhase (z ⬝ᵥ y) * bitPhase (z ⬝ᵥ y)) * φ y := by ring
      _ = star (ψ y) * φ y := by rw [bitPhase_mul_self, mul_one]
  · intro y' _ hne
    simp [hne.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ y))
  · intro y' _ hne
    simp [hne.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ y))

/-- Multi-qubit Pauli-$Z$ operator $Z^z = \bigotimes_{i=1}^n Z^{z_i}$ sending $\ket{y}$ to
$(-1)^{z \cdot y} \ket{y}$. -/
noncomputable def pauliZ {n : ℕ} (z : Fin n → ZMod 2) : QubitVec n →ₗᵢ[ℂ] QubitVec n :=
  LinearMap.isometryOfInner
    ((compBasis n).toBasis.constr ℂ fun y ↦ bitPhase (z ⬝ᵥ y) • compKet y)
    (by exact pauliZLM_inner z)

/-- Action of $Z^z$ on computational basis kets: $Z^z \ket{y} = (-1)^{z \cdot y} \ket{y}$. -/
@[simp]
theorem pauliZ_compKet {n : ℕ} (z y : Fin n → ZMod 2) :
    pauliZ z (compKet y) = bitPhase (z ⬝ᵥ y) • compKet y :=
  pauliZLM_compKet z y

/-- Pauli commutation relation on computational basis kets:
$Z^z X^x \ket{y} = (-1)^{z \cdot x} X^x Z^z \ket{y}$. -/
theorem pauliZ_pauliX_compKet {n : ℕ} (z x y : Fin n → ZMod 2) :
    pauliZ z (pauliX x (compKet y)) = bitPhase (z ⬝ᵥ x) • pauliX x (pauliZ z (compKet y)) := by
  rw [pauliX_compKet, pauliZ_compKet, pauliZ_compKet, map_smul, pauliX_compKet,
    dotProduct_add, bitPhase_add, smul_smul]

end QubitHilbertSpace

section SubspaceAndCosetStates

/-- The subspace state $\ket{W} = 2^{-k/2} \sum_{u \in W} \ket{u}$ associated with
$W \in \mathrm{Gr}_2(n, k)$. -/
noncomputable def subspaceState {n k : ℕ} (W : BinSubspace n k) : QubitVec n :=
  (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ • ∑ u : W.submodule, compKet u.1

theorem subspaceState_def {n k : ℕ} (W : BinSubspace n k) :
    subspaceState W = (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ • ∑ u : W.submodule, compKet u.1 :=
  rfl

/-- The coset state $\ket{W_{x, z}} = 2^{-k/2} \sum_{u \in W} (-1)^{z \cdot u} \ket{x + u}$
associated with $W \in \mathrm{Gr}_2(n, k)$ and $x, z \in \mathbb{F}_2^n$. -/
noncomputable def cosetState {n k : ℕ} (W : BinSubspace n k) (x z : Fin n → ZMod 2) : QubitVec n :=
  (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ • ∑ u : W.submodule, bitPhase (z ⬝ᵥ u.1) • compKet (x + u.1)

theorem cosetState_def {n k : ℕ} (W : BinSubspace n k) (x z : Fin n → ZMod 2) :
    cosetState W x z =
      (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ • ∑ u : W.submodule, bitPhase (z ⬝ᵥ u.1) • compKet (x + u.1) :=
  rfl

/-- At $x = 0$ and $z = 0$, the coset state $\ket{W_{0, 0}}$ equals the subspace state $\ket{W}$. -/
@[simp]
theorem cosetState_zero_zero {n k : ℕ} (W : BinSubspace n k) :
    cosetState W 0 0 = subspaceState W := by
  simp [cosetState, subspaceState]

/-- Pauli representation of coset states: $\ket{W_{x, z}} = X^x Z^z \ket{W}$. -/
theorem cosetState_eq_pauliX_pauliZ {n k : ℕ} (W : BinSubspace n k) (x z : Fin n → ZMod 2) :
    cosetState W x z = pauliX x (pauliZ z (subspaceState W)) := by
  simp only [subspaceState, map_smul, map_sum, pauliZ_compKet, pauliX_compKet, cosetState]

/-- Translating $x$ by $u \in W$ and $z$ by $v \in W^\perp$ multiplies $\ket{W_{x, z}}$ by the
global phase $(-1)^{z \cdot u}$: $\ket{W_{x + u, z + v}} = (-1)^{z \cdot u} \ket{W_{x, z}}$. -/
theorem cosetState_add_mem {n k : ℕ} (W : BinSubspace n k) (x z : Fin n → ZMod 2)
    {u v : Fin n → ZMod 2} (hu : u ∈ W.submodule) (hv : v ∈ dualSubmodule W.submodule) :
    cosetState W (x + u) (z + v) = bitPhase (z ⬝ᵥ u) • cosetState W x z := by
  let uSub : W.submodule := ⟨u, hu⟩
  have hsum :
      (∑ w : W.submodule, bitPhase ((z + v) ⬝ᵥ w.1) • compKet ((x + u) + w.1)) =
        bitPhase (z ⬝ᵥ u) • ∑ w : W.submodule, bitPhase (z ⬝ᵥ w.1) • compKet (x + w.1) := by
    rw [← Fintype.sum_equiv (Equiv.addLeft uSub) _ _ (fun _ ↦ rfl), Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hadd_ket : (x + u) + (u + w.1) = x + w.1 := by
      rw [← add_assoc, add_assoc x u u, vec_zmod2_add_self, add_zero]
    have hv_zero : v ⬝ᵥ (u + w.1) = 0 := by
      rw [dotProduct_comm]
      exact (mem_dualSubmodule_iff.mp hv) (u + w.1) (W.submodule.add_mem hu w.2)
    change bitPhase ((z + v) ⬝ᵥ (u + w.1)) • compKet ((x + u) + (u + w.1)) =
      bitPhase (z ⬝ᵥ u) • (bitPhase (z ⬝ᵥ w.1) • compKet (x + w.1))
    rw [hadd_ket, add_dotProduct, hv_zero, add_zero, dotProduct_add, bitPhase_add, smul_smul]
  rw [cosetState, cosetState, hsum, smul_comm]

/-- Rank-one density operators $\ket{W_{x, z}}\bra{W_{x, z}}$ are invariant under coset
translations $x \mapsto x + u$ ($u \in W$) and $z \mapsto z + v$ ($v \in W^\perp$). -/
theorem rankOne_cosetState_add_mem {n k : ℕ} (W : BinSubspace n k) (x z : Fin n → ZMod 2)
    {u v : Fin n → ZMod 2} (hu : u ∈ W.submodule) (hv : v ∈ dualSubmodule W.submodule) :
    InnerProductSpace.rankOne ℂ (cosetState W (x + u) (z + v)) (cosetState W (x + u) (z + v)) =
      InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z) := by
  rw [cosetState_add_mem W x z hu hv]
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, starRingEnd_apply, star_bitPhase,
    smul_smul]
  calc
    (bitPhase (z ⬝ᵥ u) * ⟪cosetState W x z, ψ⟫_ℂ * bitPhase (z ⬝ᵥ u)) • cosetState W x z
        = ((bitPhase (z ⬝ᵥ u) * bitPhase (z ⬝ᵥ u)) * ⟪cosetState W x z, ψ⟫_ℂ) •
            cosetState W x z := by ring_nf
    _ = ⟪cosetState W x z, ψ⟫_ℂ • cosetState W x z := by rw [bitPhase_mul_self, one_mul]

private lemma norm_inv_sqrt_two_pow_sq (k : ℕ) :
    ‖(Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹‖ * ‖(Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹‖ = ((2 : ℝ) ^ k)⁻¹ := by
  have hpos : (0 : ℝ) ≤ 2 ^ k := by positivity
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_inv,
    Real.mul_self_sqrt hpos]

private lemma inv_sqrt_two_pow_mul_self (k : ℕ) :
    (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ = (2 ^ k : ℂ)⁻¹ := by
  have hpos : (0 : ℝ) ≤ 2 ^ k := by positivity
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
  push_cast
  rfl

private lemma inner_cosetState_eq {n k : ℕ} (V W : BinSubspace n k)
    (x z x' z' : Fin n → ZMod 2) :
    ⟪cosetState V x z, cosetState W x' z'⟫_ℂ =
      ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) *
        ∑ u : V.submodule, ∑ w : W.submodule,
          bitPhase (z ⬝ᵥ u.1 + z' ⬝ᵥ w.1) * (if x + u.1 = x' + w.1 then 1 else 0) := by
  rw [cosetState, cosetState, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    sum_inner (𝕜 := ℂ)]
  simp_rw [inner_sum (𝕜 := ℂ), inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_bitPhase, inner_compKet]
  simp_rw [Finset.mul_sum (R := ℂ), ← mul_assoc]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [bitPhase_add]
  ring

/-- Exact inner product norm between two coset states:
$|\langle V_{x, z} \mid W_{x', z'} \rangle| = 2^{\dim(V \cap W) - k}$ when $x - x' \in V + W$ and
$z - z' \in V^\perp + W^\perp$, and $0$ otherwise. -/
theorem norm_inner_cosetState {n k : ℕ} (V W : BinSubspace n k) (x z x' z' : Fin n → ZMod 2) :
    ‖⟪cosetState V x z, cosetState W x' z'⟫_ℂ‖ =
      by classical exact
        if x - x' ∈ V.submodule ⊔ W.submodule ∧
            z - z' ∈ dualSubmodule V.submodule ⊔ dualSubmodule W.submodule
        then (2 : ℝ) ^ ((Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) : ℤ) - (k : ℤ))
        else 0 := by
  classical
  rw [inner_cosetState_eq]
  by_cases hx : x - x' ∈ V.submodule ⊔ W.submodule
  · obtain ⟨u₀, hu₀, w₀, hw₀, hxw⟩ := Submodule.mem_sup.mp hx
    let u₀Sub : V.submodule := ⟨u₀, hu₀⟩
    have hshift :
        (∑ u : V.submodule, ∑ w : W.submodule,
          bitPhase (z ⬝ᵥ u.1 + z' ⬝ᵥ w.1) * (if x + u.1 = x' + w.1 then (1 : ℂ) else 0)) =
          ∑ s : V.submodule, ∑ w : W.submodule,
            bitPhase (z ⬝ᵥ (u₀ + s.1) + z' ⬝ᵥ w.1) *
              (if x + (u₀ + s.1) = x' + w.1 then 1 else 0) :=
      (Fintype.sum_equiv (Equiv.addLeft u₀Sub) _ _ (fun _ ↦ rfl)).symm
    have hx_eq : x = x' + (u₀ + w₀) := eq_add_of_sub_eq' hxw.symm
    have heq_iff : ∀ (s w : Fin n → ZMod 2), (x + (u₀ + s) = x' + w) ↔ w = w₀ + s := fun s w ↦ by
      rw [hx_eq]
      constructor
      · intro h
        have h1 : x' + (u₀ + w₀ + (u₀ + s)) = x' + w := by
          simpa [add_assoc] using h
        have h2 : u₀ + w₀ + (u₀ + s) = w := add_left_cancel h1
        have h3 : (u₀ + u₀) + (w₀ + s) = w := by
          rw [← h2]
          abel
        rw [vec_zmod2_add_self, zero_add] at h3
        exact h3.symm
      · rintro rfl
        have h3 : (u₀ + u₀) + (w₀ + s) = w₀ + s := by
          rw [vec_zmod2_add_self, zero_add]
        calc
          x' + (u₀ + w₀) + (u₀ + s) = x' + ((u₀ + u₀) + (w₀ + s)) := by abel
          _ = x' + (w₀ + s) := by rw [h3]
    have hcollapse :
        (∑ s : V.submodule, ∑ w : W.submodule,
          bitPhase (z ⬝ᵥ (u₀ + s.1) + z' ⬝ᵥ w.1) *
            (if x + (u₀ + s.1) = x' + w.1 then (1 : ℂ) else 0)) =
          bitPhase (z ⬝ᵥ u₀ + z' ⬝ᵥ w₀) *
            ∑ t : ↥(V.submodule ⊓ W.submodule), bitPhase ((z + z') ⬝ᵥ t.1) := by
      have hinner_w : ∀ s : V.submodule,
          (∑ w : W.submodule,
            bitPhase (z ⬝ᵥ (u₀ + s.1) + z' ⬝ᵥ w.1) *
              (if x + (u₀ + s.1) = x' + w.1 then (1 : ℂ) else 0)) =
            if s.1 ∈ W.submodule then
              bitPhase (z ⬝ᵥ (u₀ + s.1) + z' ⬝ᵥ (w₀ + s.1))
            else 0 := fun s ↦ by
        simp only [mul_boole]
        split_ifs with hs
        · let wTarget : W.submodule := ⟨w₀ + s.1, W.submodule.add_mem hw₀ hs⟩
          rw [Finset.sum_eq_single wTarget]
          · exact ite_eq_left ((heq_iff s.1 wTarget.1).mpr rfl)
          · intro w _ hne
            have hneq : x + (u₀ + s.1) ≠ x' + w.1 := by
              rw [ne_eq, heq_iff]
              intro heq
              exact hne (Subtype.ext heq)
            exact ite_eq_right hneq
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ wTarget))
        · refine Finset.sum_eq_zero fun w _ ↦ ?_
          have hneq : x + (u₀ + s.1) ≠ x' + w.1 := by
            rw [ne_eq, heq_iff]
            intro heq
            apply hs
            have hsub : w.1 - w₀ = s.1 := by rw [heq, add_sub_cancel_left]
            rw [← hsub]
            exact W.submodule.sub_mem w.2 hw₀
          exact ite_eq_right hneq
      simp_rw [hinner_w]
      have hfilt :
          (∑ s : V.submodule,
            if s.1 ∈ W.submodule then bitPhase (z ⬝ᵥ (u₀ + s.1) + z' ⬝ᵥ (w₀ + s.1)) else 0) =
            ∑ s ∈ Finset.univ.filter (fun s : V.submodule ↦ s.1 ∈ W.submodule),
              bitPhase (z ⬝ᵥ (u₀ + s.1) + z' ⬝ᵥ (w₀ + s.1)) := by
        rw [Finset.sum_filter]
      rw [hfilt, ← Finset.sum_coe_sort]
      let eFilt :
          ↥(V.submodule ⊓ W.submodule) ≃
            ↥(Finset.univ.filter (fun s : V.submodule ↦ s.1 ∈ W.submodule)) :=
        { toFun := fun t ↦ ⟨⟨t.1, t.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2.2⟩⟩
          invFun := fun s ↦ ⟨s.1.1, ⟨s.1.2, (Finset.mem_filter.mp s.2).2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsub_eq :
          (∑ s : ↥(Finset.univ.filter (fun s : V.submodule ↦ s.1 ∈ W.submodule)),
            bitPhase (z ⬝ᵥ (u₀ + s.1.1) + z' ⬝ᵥ (w₀ + s.1.1))) =
            ∑ t : ↥(V.submodule ⊓ W.submodule),
              bitPhase (z ⬝ᵥ u₀ + z' ⬝ᵥ w₀) * bitPhase ((z + z') ⬝ᵥ t.1) := by
        refine (Fintype.sum_equiv eFilt _ _ fun t ↦ ?_).symm
        have hdot_eq :
            z ⬝ᵥ (u₀ + t.1) + z' ⬝ᵥ (w₀ + t.1) = (z ⬝ᵥ u₀ + z' ⬝ᵥ w₀) + (z + z') ⬝ᵥ t.1 := by
          rw [dotProduct_add, dotProduct_add, add_dotProduct]
          ring
        exact (bitPhase_add _ _).symm.trans (congrArg bitPhase hdot_eq.symm)
      rw [hsub_eq, ← Finset.mul_sum (R := ℂ)]
    rw [hshift, hcollapse, sum_submodule_bitPhase_dotProduct,
      dualSubmodule_inf_eq_sup_dualSubmodule, ← vec_zmod2_sub_eq_add z z']
    by_cases hz : z - z' ∈ dualSubmodule V.submodule ⊔ dualSubmodule W.submodule
    · simp only [hx, hz, and_self, ↓reduceIte, norm_mul, norm_bitPhase]
      rw [norm_inv_sqrt_two_pow_sq, one_mul, norm_pow, Complex.norm_ofNat,
        zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, div_eq_inv_mul]
    · simp only [hx, hz, and_false, ↓reduceIte, mul_zero, norm_zero]
  · have hzero :
        (∑ u : V.submodule, ∑ w : W.submodule,
          bitPhase (z ⬝ᵥ u.1 + z' ⬝ᵥ w.1) * (if x + u.1 = x' + w.1 then (1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      have hneq : x + u.1 ≠ x' + w.1 := by
        intro heq
        apply hx
        have hsub : x - x' = w.1 - u.1 := by
          rw [← sub_eq_zero]
          calc
            (x - x') - (w.1 - u.1) = (x + u.1) - (x' + w.1) := by abel
            _ = 0 := sub_eq_zero.mpr heq
        rw [hsub]
        exact Submodule.sub_mem _
          (Submodule.mem_sup_right w.2) (Submodule.mem_sup_left u.2)
      simp [hneq]
    rw [hzero, mul_zero, norm_zero]
    split_ifs with hcond
    · exact False.elim (hx hcond.1)
    · rfl

/-- Every coset state $\ket{W_{x, z}}$ has unit norm. -/
@[simp]
theorem norm_cosetState {n k : ℕ} (W : BinSubspace n k) (x z : Fin n → ZMod 2) :
    ‖cosetState W x z‖ = 1 := by
  classical
  have h := norm_inner_cosetState W W x z x z
  have hmem1 : x - x ∈ W.submodule ⊔ W.submodule := by
    rw [sub_self]
    exact Submodule.zero_mem _
  have hmem2 : z - z ∈ dualSubmodule W.submodule ⊔ dualSubmodule W.submodule := by
    rw [sub_self]
    exact Submodule.zero_mem _
  rw [ite_eq_left ⟨hmem1, hmem2⟩, inf_idem, W.finrank_submodule, sub_self, zpow_zero,
    inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h
  nlinarith [norm_nonneg (cosetState W x z)]

/-- Two coset states over the same subspace $W$ are orthogonal whenever $x - x' \notin W$ or
$z - z' \notin W^\perp$. -/
theorem inner_cosetState_same_eq_zero {n k : ℕ} (W : BinSubspace n k)
    {x z x' z' : Fin n → ZMod 2}
    (h : x - x' ∉ W.submodule ∨ z - z' ∉ dualSubmodule W.submodule) :
    ⟪cosetState W x z, cosetState W x' z'⟫_ℂ = 0 := by
  classical
  have hnorm := norm_inner_cosetState W W x z x' z'
  rw [sup_idem, sup_idem] at hnorm
  have hnot : ¬ (x - x' ∈ W.submodule ∧ z - z' ∈ dualSubmodule W.submodule) := by
    rcases h with hx | hz
    · exact fun ⟨hx', _⟩ ↦ hx hx'
    · exact fun ⟨_, hz'⟩ ↦ hz hz'
  simp only [hnot, ↓reduceIte, norm_eq_zero] at hnorm
  exact hnorm

/-- For any $W \in \mathrm{Gr}_2(n, k)$, the coset states $\{\ket{W_{x, z}}\}$ indexed by
$x \in \mathrm{CS}(W)$ and $z \in \mathrm{CS}(W^\perp)$ form an orthonormal family. -/
theorem orthonormal_cosetState {n k : ℕ} (W : BinSubspace n k) :
    Orthonormal ℂ fun p : cosetReps W.submodule × cosetReps (dualSubmodule W.submodule) ↦
      cosetState W p.1.1 p.2.1 := by
  refine ⟨fun p ↦ norm_cosetState W p.1.1 p.2.1, fun p q hpq ↦ ?_⟩
  apply inner_cosetState_same_eq_zero
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hx, hz⟩
  have hx_eq : p.1.1 = q.1.1 := by
    have hq : (QuotientAddGroup.mk p.1.1 : (Fin n → ZMod 2) ⧸ W.submodule) =
        QuotientAddGroup.mk q.1.1 := (QuotientAddGroup.eq_iff_sub_mem).mpr hx
    exact (isCosetRepSet_cosetReps W.submodule (QuotientAddGroup.mk q.1.1)).unique
      ⟨p.1.2, hq⟩ ⟨q.1.2, rfl⟩
  have hz_eq : p.2.1 = q.2.1 := by
    have hq : (QuotientAddGroup.mk p.2.1 : (Fin n → ZMod 2) ⧸ dualSubmodule W.submodule) =
        QuotientAddGroup.mk q.2.1 := (QuotientAddGroup.eq_iff_sub_mem).mpr hz
    exact (isCosetRepSet_cosetReps (dualSubmodule W.submodule)
      (QuotientAddGroup.mk q.2.1)).unique ⟨p.2.2, hq⟩ ⟨q.2.2, rfl⟩
  exact hpq (Prod.ext (Subtype.ext hx_eq) (Subtype.ext hz_eq))

/-- The orthonormal coset basis
$\{\ket{W_{x, z}}\}_{x \in \mathrm{CS}(W),\, z \in \mathrm{CS}(W^\perp)}$ of
$(\mathbb{C}^2)^{\otimes n}$ associated with $W \in \mathrm{Gr}_2(n, k)$ for $k \le n$. -/
noncomputable def cosetBasis {n k : ℕ} (hkn : k ≤ n) (W : BinSubspace n k) :
    OrthonormalBasis (cosetReps W.submodule × cosetReps (dualSubmodule W.submodule)) ℂ
      (QubitVec n) := by
  let hx0 := (isCosetRepSet_cosetReps W.submodule).nonempty
  let hz0 := (isCosetRepSet_cosetReps (dualSubmodule W.submodule)).nonempty
  have : Nonempty (cosetReps W.submodule × cosetReps (dualSubmodule W.submodule)) :=
    ⟨(⟨Classical.choose hx0, Classical.choose_spec hx0⟩,
      ⟨Classical.choose hz0, Classical.choose_spec hz0⟩)⟩
  have hcard :
      Fintype.card (cosetReps W.submodule × cosetReps (dualSubmodule W.submodule)) =
        Module.finrank ℂ (QubitVec n) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_cosetReps,
      W.finrank_submodule, card_cosetReps_dual hkn W, ← pow_add, Nat.sub_add_cancel hkn,
      Module.finrank_eq_card_basis (compBasis n).toBasis, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  exact (basisOfLinearIndependentOfCardEqFinrank
    (orthonormal_cosetState W).linearIndependent hcard).toOrthonormalBasis (by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      exact orthonormal_cosetState W)

@[simp]
theorem cosetBasis_apply {n k : ℕ} (hkn : k ≤ n) (W : BinSubspace n k)
    (p : cosetReps W.submodule × cosetReps (dualSubmodule W.submodule)) :
    cosetBasis hkn W p = cosetState W p.1.1 p.2.1 := by
  rw [cosetBasis]
  simp only [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

end SubspaceAndCosetStates

section HadamardDuality

private lemma hadamardLM_compKet {n : ℕ} (y : Fin n → ZMod 2) :
    ((compBasis n).toBasis.constr ℂ fun y' ↦
      (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ • ∑ w : Fin n → ZMod 2, bitPhase (y' ⬝ᵥ w) • compKet w)
        (compKet y) =
      (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ • ∑ w : Fin n → ZMod 2, bitPhase (y ⬝ᵥ w) • compKet w := by
  have h := (compBasis n).toBasis.constr_basis ℂ
    (fun y' ↦ (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ • ∑ w : Fin n → ZMod 2, bitPhase (y' ⬝ᵥ w) • compKet w)
    y
  simpa [OrthonormalBasis.coe_toBasis, compBasis_apply] using h

private lemma hadamardLM_inner_compKet {n : ℕ} (y y' : Fin n → ZMod 2) :
    ⟪((compBasis n).toBasis.constr ℂ fun u ↦
        (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ • ∑ w : Fin n → ZMod 2, bitPhase (u ⬝ᵥ w) • compKet w)
        (compKet y),
      ((compBasis n).toBasis.constr ℂ fun u ↦
        (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ • ∑ w : Fin n → ZMod 2, bitPhase (u ⬝ᵥ w) • compKet w)
        (compKet y')⟫_ℂ =
      ⟪compKet y, compKet y'⟫_ℂ := by
  rw [hadamardLM_compKet, hadamardLM_compKet, inner_smul_left, inner_smul_right,
    map_inv₀, Complex.conj_ofReal, sum_inner (𝕜 := ℂ)]
  simp_rw [inner_sum (𝕜 := ℂ), inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_bitPhase, inner_compKet]
  have hsum :
      (∑ w : Fin n → ZMod 2, ∑ w' : Fin n → ZMod 2,
        bitPhase (y ⬝ᵥ w) * (bitPhase (y' ⬝ᵥ w') * (if w = w' then (1 : ℂ) else 0))) =
        ∑ w : Fin n → ZMod 2, bitPhase (w ⬝ᵥ (y + y')) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single w]
    · simp only [↓reduceIte, mul_one, ← bitPhase_add]
      congr 1
      rw [dotProduct_add, dotProduct_comm y w, dotProduct_comm y' w]
    · intro w' _ hne
      simp [hne.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ w))
  rw [hsum, sum_univ_bitPhase_dotProduct]
  have hy_iff : y + y' = 0 ↔ y = y' := by
    constructor
    · intro h
      have h1 : (y + y') + y' = 0 + y' := congrArg (· + y') h
      rwa [add_assoc, vec_zmod2_add_self, add_zero, zero_add] at h1
    · rintro rfl
      exact vec_zmod2_add_self y
  simp_rw [hy_iff]
  split_ifs
  · rw [← mul_assoc, inv_sqrt_two_pow_mul_self, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
  · simp

private lemma hadamardLM_inner {n : ℕ} (ψ φ : QubitVec n) :
    ⟪((compBasis n).toBasis.constr ℂ fun u ↦
        (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ • ∑ w : Fin n → ZMod 2, bitPhase (u ⬝ᵥ w) • compKet w) ψ,
      ((compBasis n).toBasis.constr ℂ fun u ↦
        (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ • ∑ w : Fin n → ZMod 2, bitPhase (u ⬝ᵥ w) • compKet w) φ⟫_ℂ =
      ⟪ψ, φ⟫_ℂ := by
  rw [← sum_compKet_smul ψ, ← sum_compKet_smul φ]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    hadamardLM_inner_compKet]

/-- The $n$-qubit Hadamard operator $H^{\otimes n}$ sending $\ket{y}$ to
$2^{-n/2} \sum_{w \in \mathbb{F}_2^n} (-1)^{y \cdot w} \ket{w}$. -/
noncomputable def hadamardOp (n : ℕ) : QubitVec n →ₗᵢ[ℂ] QubitVec n :=
  LinearMap.isometryOfInner
    ((compBasis n).toBasis.constr ℂ fun y ↦
      (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ • ∑ w : Fin n → ZMod 2, bitPhase (y ⬝ᵥ w) • compKet w)
    (by exact hadamardLM_inner)

/-- Action of $H^{\otimes n}$ on computational basis kets. -/
@[simp]
theorem hadamardOp_compKet {n : ℕ} (y : Fin n → ZMod 2) :
    hadamardOp n (compKet y) =
      (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ • ∑ w : Fin n → ZMod 2, bitPhase (y ⬝ᵥ w) • compKet w :=
  hadamardLM_compKet y

private lemma hadamardOp_isSymmetric (n : ℕ) (ψ φ : QubitVec n) :
    ⟪hadamardOp n ψ, φ⟫_ℂ = ⟪ψ, hadamardOp n φ⟫_ℂ := by
  rw [← sum_compKet_smul ψ, ← sum_compKet_smul φ]
  simp only [map_sum, map_smul]
  simp_rw [sum_inner (𝕜 := ℂ), inner_sum (𝕜 := ℂ), inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
  congr 2
  rw [hadamardOp_compKet, hadamardOp_compKet, inner_smul_left, inner_smul_right,
    map_inv₀, Complex.conj_ofReal]
  simp_rw [sum_inner (𝕜 := ℂ), inner_sum (𝕜 := ℂ), inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_bitPhase, inner_compKet]
  rw [Finset.sum_eq_single y', Finset.sum_eq_single y]
  · simp [dotProduct_comm]
  · intro w _ hne
    simp [hne.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ y))
  · intro w _ hne
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ y'))

/-- The $n$-qubit Hadamard operator $H^{\otimes n}$ is self-adjoint:
$(H^{\otimes n})^\dagger = H^{\otimes n}$. -/
@[simp]
theorem hadamardOp_adjoint (n : ℕ) :
    (hadamardOp n).toContinuousLinearMap.adjoint = (hadamardOp n).toContinuousLinearMap :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr (hadamardOp_isSymmetric n)).symm

/-- The $n$-qubit Hadamard operator $H^{\otimes n}$ is involutive:
$H^{\otimes n} H^{\otimes n} \ket{\psi} = \ket{\psi}$. -/
@[simp]
theorem hadamardOp_hadamardOp {n : ℕ} (ψ : QubitVec n) :
    hadamardOp n (hadamardOp n ψ) = ψ := by
  have hcomp := LinearIsometry.adjoint_comp_self (hadamardOp n)
  rw [hadamardOp_adjoint] at hcomp
  exact DFunLike.congr_fun hcomp ψ

/-- Hadamard dual relation for coset states:
$H^{\otimes n} \ket{W_{x, z}} = (-1)^{x \cdot z} \ket{(W^\perp)_{z, x}}$. -/
theorem hadamardOp_cosetState {n k : ℕ} (hkn : k ≤ n) (W : BinSubspace n k)
    (x z : Fin n → ZMod 2) :
    hadamardOp n (cosetState W x z) = bitPhase (x ⬝ᵥ z) • cosetState (dualSubspace W) z x := by
  classical
  simp only [cosetState, map_smul, map_sum, hadamardOp_compKet, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hterm : ∀ w : Fin n → ZMod 2,
      (∑ u : W.submodule,
        (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ •
          (bitPhase (z ⬝ᵥ u.1) •
            ((Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ • (bitPhase ((x + u.1) ⬝ᵥ w) • compKet w)))) =
        if z + w ∈ dualSubmodule W.submodule then
          ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ * (2 ^ k : ℂ)) •
            (bitPhase (x ⬝ᵥ w) • compKet w)
        else 0 := fun w ↦ by
    have hfactor :
        (∑ u : W.submodule,
          (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ •
            (bitPhase (z ⬝ᵥ u.1) •
              ((Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ • (bitPhase ((x + u.1) ⬝ᵥ w) • compKet w)))) =
          ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ *
            ∑ u : W.submodule, bitPhase ((z + w) ⬝ᵥ u.1)) •
              (bitPhase (x ⬝ᵥ w) • compKet w) := by
      rw [Finset.mul_sum (R := ℂ), Finset.sum_smul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [smul_smul]
      congr 1
      have hbp :
          bitPhase (z ⬝ᵥ u.1) * bitPhase ((x + u.1) ⬝ᵥ w) =
            bitPhase ((z + w) ⬝ᵥ u.1) * bitPhase (x ⬝ᵥ w) := by
        rw [add_dotProduct, add_dotProduct, bitPhase_add, bitPhase_add, dotProduct_comm u.1 w]
        ring
      linear_combination (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ * hbp
    rw [hfactor, sum_submodule_bitPhase_dotProduct, W.finrank_submodule]
    split_ifs
    · rfl
    · rw [mul_zero, zero_smul]
  simp only [hterm]
  have hfilt_w :
      (∑ w : Fin n → ZMod 2,
        if z + w ∈ dualSubmodule W.submodule then
          ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ * (2 ^ k : ℂ)) •
            (bitPhase (x ⬝ᵥ w) • compKet w)
        else 0) =
        ∑ w ∈ Finset.univ.filter (fun w ↦ z + w ∈ dualSubmodule W.submodule),
          ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ * (2 ^ k : ℂ)) •
            (bitPhase (x ⬝ᵥ w) • compKet w) :=
    (Finset.sum_filter _ _).symm
  have hsum_w :
      (∑ w ∈ Finset.univ.filter (fun w ↦ z + w ∈ dualSubmodule W.submodule),
        ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ * (2 ^ k : ℂ)) •
          (bitPhase (x ⬝ᵥ w) • compKet w)) =
        ∑ v : dualSubmodule W.submodule,
          ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ * (2 ^ k : ℂ)) •
            (bitPhase (x ⬝ᵥ (z + v.1)) • compKet (z + v.1)) := by
    refine (Finset.sum_bij'
      (fun w hw ↦ ⟨z + w, (Finset.mem_filter.mp hw).2⟩)
      (fun v _ ↦ z + v.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [← add_assoc, vec_zmod2_add_self]⟩)
      (fun w _ ↦ by simp [← add_assoc, vec_zmod2_add_self])
      (fun v _ ↦ Subtype.ext (by simp [← add_assoc, vec_zmod2_add_self]))
      (fun w _ ↦ by simp [← add_assoc, vec_zmod2_add_self]))
  rw [hfilt_w, hsum_w]
  have hscalar :
      ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ * (2 ^ k : ℂ)) =
        (Real.sqrt (2 ^ (n - k) : ℝ) : ℂ)⁻¹ := by
    have hsqrt_n :
        Real.sqrt (2 ^ n : ℝ) = Real.sqrt (2 ^ k : ℝ) * Real.sqrt (2 ^ (n - k) : ℝ) := by
      have hpow : (2 ^ n : ℝ) = (2 ^ k : ℝ) * (2 ^ (n - k) : ℝ) := by
        have hnat : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hkn]
        exact_mod_cast hnat
      rw [hpow, Real.sqrt_mul (by positivity)]
    have hsqrt_k_sq :
        (Real.sqrt (2 ^ k : ℝ) : ℂ) * (Real.sqrt (2 ^ k : ℝ) : ℂ) = (2 ^ k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      rfl
    have hne_k : (Real.sqrt (2 ^ k : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact Real.sqrt_ne_zero'.mpr (by positivity)
    have hne_nk : (Real.sqrt (2 ^ (n - k) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact Real.sqrt_ne_zero'.mpr (by positivity)
    rw [hsqrt_n, Complex.ofReal_mul, ← hsqrt_k_sq]
    field_simp
  simp_rw [hscalar, dualSubspace_submodule]
  rw [← Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [dotProduct_add, bitPhase_add]
  module

/-- Hadamard conjugation of a coset state projector swaps $W$ with $W^\perp$ and $x$ with $z$:
$H^{\otimes n} \ket{W_{x, z}}\bra{W_{x, z}} H^{\otimes n} =
\ket{(W^\perp)_{z, x}}\bra{(W^\perp)_{z, x}}$. -/
theorem hadamardOp_conj_rankOne_cosetState {n k : ℕ} (hkn : k ≤ n) (W : BinSubspace n k)
    (x z : Fin n → ZMod 2) :
    (hadamardOp n).toContinuousLinearMap ∘L
        InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z) ∘L
        (hadamardOp n).toContinuousLinearMap =
      InnerProductSpace.rankOne ℂ (cosetState (dualSubspace W) z x)
        (cosetState (dualSubspace W) z x) := by
  rw [← ContinuousLinearMap.comp_assoc, InnerProductSpace.comp_rankOne,
    InnerProductSpace.rankOne_comp, hadamardOp_adjoint,
    LinearIsometry.coe_toContinuousLinearMap, hadamardOp_cosetState hkn W x z]
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, starRingEnd_apply, star_bitPhase,
    smul_smul]
  calc
    (bitPhase (x ⬝ᵥ z) * ⟪cosetState (dualSubspace W) z x, ψ⟫_ℂ * bitPhase (x ⬝ᵥ z)) •
        cosetState (dualSubspace W) z x
        = ((bitPhase (x ⬝ᵥ z) * bitPhase (x ⬝ᵥ z)) *
            ⟪cosetState (dualSubspace W) z x, ψ⟫_ℂ) •
            cosetState (dualSubspace W) z x := by ring_nf
    _ = ⟪cosetState (dualSubspace W) z x, ψ⟫_ℂ • cosetState (dualSubspace W) z x := by
        rw [bitPhase_mul_self, one_mul]

/-- Counterexample to the literal phase-free ket equality
$H^{\otimes n} \ket{W_{x,z}} = \ket{(W^\perp)_{z,x}}$ (`Allerton2025.tex:159`): for $n = 1, k = 0$,
$W = \{0\}$, and $x = z = (1)$, $x \cdot z = 1$ gives
$H \ket{W_{(1),(1)}} = -\ket{(W^\perp)_{(1),(1)}} \neq \ket{(W^\perp)_{(1),(1)}}$. -/
theorem hadamardOp_cosetState_counterexample :
    let W : BinSubspace 1 0 := ⟨⊥, inferInstance, finrank_bot (ZMod 2) (Fin 1 → ZMod 2)⟩
    let x : Fin 1 → ZMod 2 := fun _ ↦ 1
    hadamardOp 1 (cosetState W x x) ≠ cosetState (dualSubspace W) x x := by
  intro W x h_eq
  have h1 := hadamardOp_cosetState (Nat.zero_le 1) W x x
  have hdot : x ⬝ᵥ x = 1 := by decide
  rw [hdot, bitPhase_one, neg_one_smul] at h1
  have hneg :
      -cosetState (dualSubspace W) x x = cosetState (dualSubspace W) x x := h1.symm.trans h_eq
  have hzero : cosetState (dualSubspace W) x x = 0 := by
    have h2 : (2 : ℂ) • cosetState (dualSubspace W) x x = 0 := by
      calc
        (2 : ℂ) • cosetState (dualSubspace W) x x
            = cosetState (dualSubspace W) x x + cosetState (dualSubspace W) x x := two_smul ℂ _
        _ = cosetState (dualSubspace W) x x + (-cosetState (dualSubspace W) x x) := by
              nth_rw 2 [← hneg]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm := norm_cosetState (dualSubspace W) x x
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

end HadamardDuality

section CosetProjectorProductBound

/-- Summing $\ket{W_{x', z'}}\bra{W_{x', z'}}$ over $z' \in \mathrm{CS}(W^\perp)$ yields the
computational-basis projector onto the coset $x' + W$. -/
theorem sum_rankOne_cosetState_dual_eq_cosetProj {n k : ℕ} (hkn : k ≤ n) (W : BinSubspace n k)
    (x' : Fin n → ZMod 2) :
    ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
        InnerProductSpace.rankOne ℂ (cosetState W x' z') (cosetState W x' z') =
      ∑ u : W.submodule,
        InnerProductSpace.rankOne ℂ (compKet (x' + u.1)) (compKet (x' + u.1)) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.rankOne_apply,
    cosetState, inner_smul_left, map_inv₀, sum_inner,
    starRingEnd_apply, star_bitPhase, Finset.smul_sum]
  rw [Finset.sum_comm (s := cosetReps (dualSubmodule W.submodule)) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm (s := cosetReps (dualSubmodule W.submodule)) (t := Finset.univ)]
  have hinner_v : ∀ v : W.submodule,
      (∑ z' ∈ cosetReps (dualSubmodule W.submodule),
        ((star (Real.sqrt (2 ^ k : ℝ) : ℂ))⁻¹ *
          (bitPhase (z' ⬝ᵥ v.1) * ⟪compKet (x' + v.1), ψ⟫_ℂ)) •
          ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ •
            (bitPhase (z' ⬝ᵥ u.1) • compKet (x' + u.1)))) =
        if v = u then ⟪compKet (x' + u.1), ψ⟫_ℂ • compKet (x' + u.1) else 0 := fun v ↦ by
    have hconj_k : star (Real.sqrt (2 ^ k : ℝ) : ℂ) = (Real.sqrt (2 ^ k : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [hconj_k]
    have hfactor :
        (∑ z' ∈ cosetReps (dualSubmodule W.submodule),
          ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ *
            (bitPhase (z' ⬝ᵥ v.1) * ⟪compKet (x' + v.1), ψ⟫_ℂ)) •
            ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ •
              (bitPhase (z' ⬝ᵥ u.1) • compKet (x' + u.1)))) =
          (((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ *
            ∑ z' ∈ cosetReps (dualSubmodule W.submodule), bitPhase (z' ⬝ᵥ (u.1 + v.1))) *
              ⟪compKet (x' + v.1), ψ⟫_ℂ) • compKet (x' + u.1) := by
      rw [Finset.mul_sum (R := ℂ), Finset.sum_mul (R := ℂ), Finset.sum_smul]
      refine Finset.sum_congr rfl fun z' _ ↦ ?_
      simp only [smul_smul]
      congr 1
      rw [dotProduct_add, bitPhase_add]
      ring
    rw [hfactor, sum_cosetReps_dual_bitPhase_dotProduct hkn W (W.submodule.add_mem u.2 v.2)]
    have huv_iff : u.1 + v.1 = 0 ↔ v = u := by
      constructor
      · intro h
        have h1 : u.1 + (u.1 + v.1) = u.1 + 0 := congrArg (u.1 + ·) h
        rw [← add_assoc, vec_zmod2_add_self, zero_add, add_zero] at h1
        exact Subtype.ext h1
      · intro h
        rw [h]
        exact vec_zmod2_add_self u.1
    simp_rw [huv_iff]
    split_ifs with hvu
    · rw [hvu, inv_sqrt_two_pow_mul_self, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
    · simp
  simp_rw [hinner_v]
  simp

private lemma weighted_bessel_le {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Finset α) (φ : α → E)
    (horth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪φ x, φ y⟫_ℂ = 0)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ S, ‖φ x‖ ^ 2 ≤ M) (ψ : E) :
    ∑ x ∈ S, ‖⟪φ x, ψ⟫_ℂ‖ ^ 2 ≤ M * ‖ψ‖ ^ 2 := by
  classical
  let c : α → ℂ := fun x ↦ if φ x = 0 then 0 else ((‖φ x‖ : ℂ) ^ 2)⁻¹ * ⟪φ x, ψ⟫_ℂ
  let w : E := ψ - ∑ x ∈ S, c x • φ x
  have h1 : ⟪ψ, ∑ x ∈ S, c x • φ x⟫_ℂ =
      ∑ x ∈ S,
        if φ x = 0 then (0 : ℂ) else ((‖φ x‖ : ℂ) ^ 2)⁻¹ * ((‖⟪φ x, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sum (𝕜 := ℂ)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [inner_smul_right]
    by_cases hx : φ x = 0
    · simp [c, hx]
    · simp only [c, hx, ↓reduceIte]
      have hconj : ⟪φ x, ψ⟫_ℂ * ⟪ψ, φ x⟫_ℂ = ((‖⟪φ x, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_conj_symm ψ (φ x), RCLike.mul_conj]
        norm_cast
      rw [mul_assoc, hconj]
  have h2 : ⟪∑ x ∈ S, c x • φ x, ψ⟫_ℂ =
      ∑ x ∈ S,
        if φ x = 0 then (0 : ℂ) else ((‖φ x‖ : ℂ) ^ 2)⁻¹ * ((‖⟪φ x, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hconj_sum : ⟪∑ x ∈ S, c x • φ x, ψ⟫_ℂ = starRingEnd ℂ ⟪ψ, ∑ x ∈ S, c x • φ x⟫_ℂ :=
      (inner_conj_symm _ _).symm
    rw [hconj_sum, h1, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : φ x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte, map_mul, map_inv₀, map_pow, Complex.conj_ofReal]
  have h3 : ⟪∑ x ∈ S, c x • φ x, ∑ y ∈ S, c y • φ y⟫_ℂ =
      ∑ x ∈ S,
        if φ x = 0 then (0 : ℂ) else ((‖φ x‖ : ℂ) ^ 2)⁻¹ * ((‖⟪φ x, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner (𝕜 := ℂ)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp_rw [inner_sum (𝕜 := ℂ)]
    rw [Finset.sum_eq_single x]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
      by_cases hx0 : φ x = 0
      · simp [c, hx0]
      · simp only [c, hx0, ↓reduceIte, starRingEnd_apply, star_mul', star_inv₀, star_pow]
        have hnorm_ne : (‖φ x‖ : ℂ) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0))
        have hconj : star ⟪φ x, ψ⟫_ℂ * ⟪φ x, ψ⟫_ℂ = ((‖⟪φ x, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, ← starRingEnd_apply, RCLike.mul_conj]
          norm_cast
        have hstar_norm : star (‖φ x‖ : ℂ) = (‖φ x‖ : ℂ) := Complex.conj_ofReal _
        rw [hstar_norm]
        calc
          ((‖φ x‖ : ℂ) ^ 2)⁻¹ * star ⟪φ x, ψ⟫_ℂ *
              (((‖φ x‖ : ℂ) ^ 2)⁻¹ * ⟪φ x, ψ⟫_ℂ * (‖φ x‖ : ℂ) ^ 2)
              = ((‖φ x‖ : ℂ) ^ 2)⁻¹ * (star ⟪φ x, ψ⟫_ℂ * ⟪φ x, ψ⟫_ℂ) *
                  (((‖φ x‖ : ℂ) ^ 2)⁻¹ * (‖φ x‖ : ℂ) ^ 2) := by ring
          _ = ((‖φ x‖ : ℂ) ^ 2)⁻¹ * ((‖⟪φ x, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * 1 := by
              rw [hconj, inv_mul_cancel₀ hnorm_ne]
          _ = ((‖φ x‖ : ℂ) ^ 2)⁻¹ * ((‖⟪φ x, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := mul_one _
    · intro y hy hne
      simp [inner_smul_left, inner_smul_right, horth x hx y hy hne.symm]
    · intro hmem
      exact False.elim (hmem hx)
  have hw_nonneg : 0 ≤ RCLike.re ⟪w, w⟫_ℂ := inner_self_nonneg
  have hw_eq : ⟪w, w⟫_ℂ = ⟪ψ, ψ⟫_ℂ -
      ∑ x ∈ S,
        if φ x = 0 then (0 : ℂ) else ((‖φ x‖ : ℂ) ^ 2)⁻¹ * ((‖⟪φ x, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [w, inner_sub_left, inner_sub_right, h1, h2, h3]
    ring
  rw [hw_eq, map_sub, inner_self_eq_norm_sq, map_sum] at hw_nonneg
  have hsum_le :
      ∑ x ∈ S, (if φ x = 0 then (0 : ℝ) else (‖φ x‖ ^ 2)⁻¹ * ‖⟪φ x, ψ⟫_ℂ‖ ^ 2) ≤ ‖ψ‖ ^ 2 := by
    have hre :
        (∑ x ∈ S, RCLike.re
          (if φ x = 0 then (0 : ℂ) else ((‖φ x‖ : ℂ) ^ 2)⁻¹ * ((‖⟪φ x, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ))) =
          ∑ x ∈ S, (if φ x = 0 then (0 : ℝ) else (‖φ x‖ ^ 2)⁻¹ * ‖⟪φ x, ψ⟫_ℂ‖ ^ 2) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs
      · simp
      · rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
        exact RCLike.ofReal_re _
    linarith
  calc
    ∑ x ∈ S, ‖⟪φ x, ψ⟫_ℂ‖ ^ 2
        ≤ ∑ x ∈ S, M * (if φ x = 0 then (0 : ℝ) else (‖φ x‖ ^ 2)⁻¹ * ‖⟪φ x, ψ⟫_ℂ‖ ^ 2) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          by_cases hx0 : φ x = 0
          · simp [hx0]
          · simp only [hx0, ↓reduceIte]
            have hpos : 0 < ‖φ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
            have hterm_nonneg : 0 ≤ (‖φ x‖ ^ 2)⁻¹ * ‖⟪φ x, ψ⟫_ℂ‖ ^ 2 := by positivity
            calc
              ‖⟪φ x, ψ⟫_ℂ‖ ^ 2 = ‖φ x‖ ^ 2 * ((‖φ x‖ ^ 2)⁻¹ * ‖⟪φ x, ψ⟫_ℂ‖ ^ 2) := by
                rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
              _ ≤ M * ((‖φ x‖ ^ 2)⁻¹ * ‖⟪φ x, ψ⟫_ℂ‖ ^ 2) :=
                mul_le_mul_of_nonneg_right (hM x hx) hterm_nonneg
    _ = M * ∑ x ∈ S, (if φ x = 0 then (0 : ℝ) else (‖φ x‖ ^ 2)⁻¹ * ‖⟪φ x, ψ⟫_ℂ‖ ^ 2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ M * ‖ψ‖ ^ 2 := mul_le_mul_of_nonneg_left hsum_le hM0

private lemma inner_compKet_cosetState {n k : ℕ} (V : BinSubspace n k) (x z y : Fin n → ZMod 2) :
    ⟪compKet y, cosetState V x z⟫_ℂ =
      by classical exact
        if y - x ∈ V.submodule then (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * bitPhase (z ⬝ᵥ (y - x))
        else 0 := by
  classical
  simp only [cosetState, inner_smul_right, inner_sum, inner_compKet, mul_boole]
  split_ifs with hyx
  · let vTarget : V.submodule := ⟨y - x, hyx⟩
    have hsum :
        (∑ u : V.submodule, if y = x + u.1 then bitPhase (z ⬝ᵥ u.1) else 0) =
          bitPhase (z ⬝ᵥ (y - x)) := by
      rw [Finset.sum_eq_single vTarget]
      · exact ite_eq_left (add_sub_cancel x y).symm
      · intro u _ hne
        have hneq : y ≠ x + u.1 := by
          intro heq
          exact hne (Subtype.ext (eq_sub_of_add_eq' heq.symm))
        exact ite_eq_right hneq
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ vTarget))
    rw [hsum]
  · have hsum :
        (∑ u : V.submodule, if y = x + u.1 then bitPhase (z ⬝ᵥ u.1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hneq : y ≠ x + u.1 := by
        intro heq
        apply hyx
        have hsub : y - x = u.1 := (eq_sub_of_add_eq' heq.symm).symm
        rw [hsub]
        exact u.2
      exact ite_eq_right hneq
    rw [hsum, mul_zero]

/-- Operator norm bound for the product of a $V$-coset state projector and a $W$-coset state
projector:
$\left\| \sum_{x \in \mathrm{CS}(V)} \ket{V_{x, z}}\bra{V_{x, z}}
\sum_{z' \in \mathrm{CS}(W^\perp)} \ket{W_{x', z'}}\bra{W_{x', z'}} \right\| \le
\sqrt{2^{\dim(V \cap W) - k}}$. -/
theorem norm_sum_rankOne_cosetState_mul_le {n k : ℕ} (hkn : k ≤ n) (V W : BinSubspace n k)
    (z x' : Fin n → ZMod 2) :
    ‖(∑ x ∈ cosetReps V.submodule,
        InnerProductSpace.rankOne ℂ (cosetState V x z) (cosetState V x z)) ∘L
      (∑ z' ∈ cosetReps (dualSubmodule W.submodule),
        InnerProductSpace.rankOne ℂ (cosetState W x' z') (cosetState W x' z'))‖ ≤
      Real.sqrt ((2 : ℝ) ^
        ((Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) : ℤ) - (k : ℤ))) := by
  classical
  let M : ℝ :=
    (2 : ℝ) ^ ((Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) : ℤ) - (k : ℤ))
  have hM0 : 0 ≤ M := by positivity
  rw [sum_rankOne_cosetState_dual_eq_cosetProj hkn W x']
  let projW : QubitVec n →L[ℂ] QubitVec n :=
    ∑ u : W.submodule, InnerProductSpace.rankOne ℂ (compKet (x' + u.1)) (compKet (x' + u.1))
  let φ : (Fin n → ZMod 2) → QubitVec n := fun x ↦ projW (cosetState V x z)
  have hprojW_apply : ∀ ψ : QubitVec n,
      projW ψ = ∑ u : W.submodule, ⟪compKet (x' + u.1), ψ⟫_ℂ • compKet (x' + u.1) := fun ψ ↦ by
    simp [projW]
  have hprojW_inner : ∀ x : Fin n → ZMod 2, ∀ ψ : QubitVec n,
      ⟪cosetState V x z, projW ψ⟫_ℂ = ⟪φ x, ψ⟫_ℂ := fun x ψ ↦ by
    simp only [φ, hprojW_apply, inner_sum, sum_inner, inner_smul_right, inner_smul_left]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [inner_conj_symm, mul_comm]
  have hV_orth : Orthonormal ℂ (fun x : cosetReps V.submodule ↦ cosetState V x.1 z) := by
    refine ⟨fun x ↦ norm_cosetState V x.1 z, fun x₁ x₂ hne ↦ ?_⟩
    apply inner_cosetState_same_eq_zero
    left
    intro hmem
    have hq : (QuotientAddGroup.mk x₁.1 : (Fin n → ZMod 2) ⧸ V.submodule) =
        QuotientAddGroup.mk x₂.1 := (QuotientAddGroup.eq_iff_sub_mem).mpr hmem
    have heq := (isCosetRepSet_cosetReps V.submodule (QuotientAddGroup.mk x₂.1)).unique
      ⟨x₁.2, hq⟩ ⟨x₂.2, rfl⟩
    exact hne (Subtype.ext heq)
  have hW_orth : Orthonormal ℂ (fun u : W.submodule ↦ compKet (x' + u.1)) := by
    refine ⟨fun u ↦ norm_compKet (x' + u.1), fun u₁ u₂ hne ↦ ?_⟩
    dsimp only
    rw [inner_compKet, ite_eq_right]
    exact fun heq ↦ hne (Subtype.ext (add_left_cancel heq))
  have hφ_orth : ∀ x₁ ∈ cosetReps V.submodule, ∀ x₂ ∈ cosetReps V.submodule,
      x₁ ≠ x₂ → ⟪φ x₁, φ x₂⟫_ℂ = 0 := fun x₁ hx₁ x₂ hx₂ hne ↦ by
    dsimp only [φ]
    rw [hprojW_apply (cosetState V x₁ z), sum_inner (𝕜 := ℂ)]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [inner_smul_left]
    have hinner_proj : ⟪compKet (x' + u.1), projW (cosetState V x₂ z)⟫_ℂ =
        ⟪compKet (x' + u.1), cosetState V x₂ z⟫_ℂ := by
      rw [hprojW_apply, inner_sum (𝕜 := ℂ)]
      rw [Finset.sum_eq_single u]
      · rw [inner_smul_right, inner_compKet, ite_eq_left rfl, mul_one]
      · intro v _ hne_v
        have horth := hW_orth.2 hne_v.symm
        dsimp only at horth
        rw [inner_smul_right, horth, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ u))
    rw [hinner_proj]
    by_cases h1 : (x' + u.1) - x₁ ∈ V.submodule
    · have h2 : (x' + u.1) - x₂ ∉ V.submodule := by
        intro h2
        apply hne
        have hsub : x₁ - x₂ = ((x' + u.1) - x₂) - ((x' + u.1) - x₁) := by abel
        have hmem : x₁ - x₂ ∈ V.submodule := hsub ▸ V.submodule.sub_mem h2 h1
        have hq : (QuotientAddGroup.mk x₁ : (Fin n → ZMod 2) ⧸ V.submodule) =
            QuotientAddGroup.mk x₂ := (QuotientAddGroup.eq_iff_sub_mem).mpr hmem
        exact (isCosetRepSet_cosetReps V.submodule (QuotientAddGroup.mk x₂)).unique
          ⟨hx₁, hq⟩ ⟨hx₂, rfl⟩
      rw [inner_compKet_cosetState V x₂ z (x' + u.1), ite_eq_right h2, mul_zero]
    · have h1' : ⟪compKet (x' + u.1), cosetState V x₁ z⟫_ℂ = 0 := by
        rw [inner_compKet_cosetState V x₁ z (x' + u.1), ite_eq_right h1]
      rw [h1', map_zero, zero_mul]
  have hφ_norm : ∀ x ∈ cosetReps V.submodule, ‖φ x‖ ^ 2 ≤ M := fun x _ ↦ by
    have hnorm_sq : ‖φ x‖ ^ 2 =
        ∑ u : W.submodule, ‖⟪compKet (x' + u.1), cosetState V x z⟫_ℂ‖ ^ 2 := by
      rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
      simp only [φ, hprojW_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      rw [RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single u]
      · rw [inner_compKet, ite_eq_left rfl, mul_one, RCLike.mul_conj,
          ← RCLike.ofReal_pow (K := ℂ)]
      · intro v _ hne
        have horth := hW_orth.2 hne
        dsimp only at horth
        rw [horth, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ u))
    rw [hnorm_sq]
    have hterm_le : ∀ u : W.submodule,
        ‖⟪compKet (x' + u.1), cosetState V x z⟫_ℂ‖ ^ 2 =
          if (x' + u.1) - x ∈ V.submodule then ((2 : ℝ) ^ k)⁻¹ else 0 := fun u ↦ by
      rw [inner_compKet_cosetState]
      split_ifs
      · rw [norm_mul, norm_bitPhase, mul_one, sq, norm_inv_sqrt_two_pow_sq]
      · simp
    simp_rw [hterm_le]
    by_cases hex : ∃ u₀ : W.submodule, (x' + u₀.1) - x ∈ V.submodule
    · obtain ⟨u₀, hu₀⟩ := hex
      have hshift_w :
          (∑ u : W.submodule, if (x' + u.1) - x ∈ V.submodule then ((2 : ℝ) ^ k)⁻¹ else 0) =
            ∑ t : W.submodule,
              if (x' + (u₀.1 + t.1)) - x ∈ V.submodule then ((2 : ℝ) ^ k)⁻¹ else 0 :=
        (Fintype.sum_equiv (Equiv.addLeft u₀) _ _ (fun _ ↦ rfl)).symm
      rw [hshift_w]
      have hmem_iff : ∀ t : W.submodule,
          ((x' + (u₀.1 + t.1)) - x ∈ V.submodule) ↔ t.1 ∈ V.submodule := fun t ↦ by
        have hdiff : (x' + (u₀.1 + t.1)) - x = ((x' + u₀.1) - x) + t.1 := by abel
        rw [hdiff]
        exact V.submodule.add_mem_iff_right hu₀
      have hsum_t :
          (∑ t : W.submodule,
            if (x' + (u₀.1 + t.1)) - x ∈ V.submodule then ((2 : ℝ) ^ k)⁻¹ else 0) =
            ∑ t : W.submodule, if t.1 ∈ V.submodule then ((2 : ℝ) ^ k)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hmem_iff t]
      rw [hsum_t]
      let eInf : ↥(V.submodule ⊓ W.submodule) ≃ {t : W.submodule // t.1 ∈ V.submodule} :=
        { toFun := fun s ↦ ⟨⟨s.1, s.2.2⟩, s.2.1⟩
          invFun := fun t ↦ ⟨t.1.1, ⟨t.2, t.1.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let eFilt :
          ↥(Finset.univ.filter fun t : W.submodule ↦ t.1 ∈ V.submodule) ≃
            {t : W.submodule // t.1 ∈ V.submodule} :=
        { toFun := fun t ↦ ⟨t.1, (Finset.mem_filter.mp t.2).2⟩
          invFun := fun t ↦ ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hfilt_t :
          (∑ t : W.submodule, if t.1 ∈ V.submodule then ((2 : ℝ) ^ k)⁻¹ else 0) =
            (Fintype.card ↥(V.submodule ⊓ W.submodule) : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          ← Fintype.card_coe (Finset.univ.filter fun t : W.submodule ↦ t.1 ∈ V.submodule)]
        congr 2
        exact Fintype.card_congr (eFilt.trans eInf.symm)
      rw [hfilt_t, card_submodule_zmod2]
      push_cast
      have hpow_eq :
          (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) * ((2 : ℝ) ^ k)⁻¹ = M := by
        simp only [M, ← div_eq_mul_inv, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      exact hpow_eq.le
    · push Not at hex
      have hzero :
          (∑ u : W.submodule, if (x' + u.1) - x ∈ V.submodule then ((2 : ℝ) ^ k)⁻¹ else 0) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ ite_eq_right (hex u)
      rw [hzero]
      exact hM0
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M) fun ψ ↦ ?_
  have happly_norm_sq :
      ‖((∑ x ∈ cosetReps V.submodule,
          InnerProductSpace.rankOne ℂ (cosetState V x z) (cosetState V x z)) ∘L projW) ψ‖ ^ 2 =
        ∑ x ∈ cosetReps V.submodule, ‖⟪φ x, ψ⟫_ℂ‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [InnerProductSpace.rankOne_apply, hprojW_inner]
    rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
      sum_inner (𝕜 := ℂ), RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [inner_sum (𝕜 := ℂ)]
    rw [Finset.sum_eq_single x]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_cosetState,
        RCLike.ofReal_one, one_pow, mul_one, mul_comm, RCLike.mul_conj,
        ← RCLike.ofReal_pow (K := ℂ)]
    · intro y hy hne
      have horth := hV_orth.2 (fun h : (⟨x, hx⟩ : cosetReps V.submodule) = ⟨y, hy⟩ ↦
        hne (congrArg Subtype.val h).symm)
      dsimp only at horth
      rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
    · intro hmem
      exact False.elim (hmem hx)
  have hle_sq :
      ‖((∑ x ∈ cosetReps V.submodule,
          InnerProductSpace.rankOne ℂ (cosetState V x z) (cosetState V x z)) ∘L projW) ψ‖ ^ 2 ≤
        (Real.sqrt M * ‖ψ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM0, happly_norm_sq]
    exact weighted_bessel_le (cosetReps V.submodule) φ hφ_orth hM0 hφ_norm ψ
  exact le_of_sq_le_sq hle_sq (by positivity)

end CosetProjectorProductBound

end Papers.arxiv_2501_17736

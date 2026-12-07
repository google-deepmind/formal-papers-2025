module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Tang, Pradip Kattel, J. H. Pixley,
   Natan Andrei, "Two Channel Kondo behavior in the quantum XX chain with a boundary defect",
   arXiv:2501.16415 (v2), https://arxiv.org/abs/2501.16415v2, DOI:
   https://doi.org/10.1103/t78z-pyfr. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.JordanWignerExt
public import Mathlib.Data.Matrix.Mul

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Jordan–Wigner Transformation and Majorana Decoupling for the XX Chain with Boundary Defect

This module formalizes the Jordan–Wigner transformation and Majorana fermion decomposition of the
spin-$\frac{1}{2}$ quantum $XX$ chain with a boundary defect $\sigma_0^x \sigma_1^x$
(Eqs. (1)–(3) of Tang–Kattel–Pixley–Andrei, `arXiv:2501.16415v2`), reusing the Jordan–Wigner
string operator `QuantumInformation.jordanWignerStringOp` and Majorana operators
`QuantumInformation.majoranaAOp`, `QuantumInformation.majoranaBOp` from
`PaperLib.LinearAlgebra.QuantumInformation.JordanWignerExt`.

## Main definitions and results

- `Papers.arxiv_2501_16415.spinHamiltonian`: the spin Hamiltonian $H_s$ on
  `QubitSpace (N + 1)` with boundary defect coupling $J$ on site $0$–$1$ and bulk $XX$
  interactions on sites $1$–$N$ (Eq. (1)), together with `isSymmetric_spinHamiltonian`.
- `Papers.arxiv_2501_16415.majoranaX`, `Papers.arxiv_2501_16415.majoranaY`,
  `Papers.arxiv_2501_16415.majoranaOp`: the Jordan–Wigner Majorana operators $\gamma_{2l-1},
  \gamma_{2l}$ (Eq. (2)) defined via `QuantumInformation.jordanWignerStringOp`, with
  self-adjointness, involution, and canonical anticommutation relations
  (`anticommutatorOp_majoranaOp`).
- `Papers.arxiv_2501_16415.majoranaHamiltonian`: the Majorana Hamiltonian $H_m$ (Eq. (3)),
  together with `majoranaHamiltonian_eq_neg_spinHamiltonian` ($H_m = -H_s$), the sublattice flip
  unitary `sublatticeFlipUnitary` ($U H_s U = H_m$), and decoupling of $\gamma_{-1}$
  (`commutatorOp_majoranaHamiltonian_majoranaX_zero`,
  `commutatorOp_spinHamiltonian_majoranaX_zero`).
- `Papers.arxiv_2501_16415.chain1Majorana`, `Papers.arxiv_2501_16415.chain2Majorana`,
  `Papers.arxiv_2501_16415.uncoupledChainHamiltonian`,
  `Papers.arxiv_2501_16415.coupledChainHamiltonian`: decomposition of $H_m$ into two mutually
  anticommuting Majorana chains (`majoranaHamiltonian_eq_add`) whose Hamiltonians commute
  (`commutatorOp_uncoupledChain_coupledChain`).
- `Papers.arxiv_2501_16415.majoranaCombo`, `Papers.arxiv_2501_16415.pathAdjacencyMatrix`,
  `Papers.arxiv_2501_16415.boundaryDefectMatrix`: single-particle commutator bridge turning real
  eigenvectors of the tridiagonal matrices into eigenoperators of $H_1$, $H_2$, $H_m$, and $H_s$.

## Axioms

All definitions and theorems use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_16415

open QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### Private algebraic helpers -/

private lemma isSymmetric_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {A B : V →ₗ[ℂ] V} (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (A + B).IsSymmetric := fun ψ φ ↦ by
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hA ψ φ, hB ψ φ]

private lemma isSymmetric_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) : (-A).IsSymmetric := fun ψ φ ↦ by
  simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hA ψ φ]

private lemma isSymmetric_real_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (r : ℝ) {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) :
    ((r : ℂ) • A).IsSymmetric := fun ψ φ ↦ by
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hA ψ φ]

private lemma isSymmetric_I_smul_skew {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {A B : V →ₗ[ℂ] V} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hanti : anticommutatorOp A B = 0) :
    (Complex.I • (A ∘ₗ B)).IsSymmetric := by
  intro ψ φ
  have hBA : B ∘ₗ A = -(A ∘ₗ B) := by
    rw [anticommutatorOp_def] at hanti
    exact eq_neg_of_add_eq_zero_right hanti
  calc ⟪Complex.I • (A ∘ₗ B) ψ, φ⟫_ℂ
    _ = -Complex.I * ⟪(A ∘ₗ B) ψ, φ⟫_ℂ := by rw [inner_smul_left, Complex.conj_I]
    _ = -Complex.I * ⟪B ψ, A φ⟫_ℂ := by rw [LinearMap.comp_apply, hA]
    _ = -Complex.I * ⟪ψ, (B ∘ₗ A) φ⟫_ℂ := by rw [hB, LinearMap.comp_apply]
    _ = -Complex.I * ⟪ψ, -((A ∘ₗ B) φ)⟫_ℂ := by
      have hφ := DFunLike.congr_fun hBA φ
      simp only [LinearMap.neg_apply] at hφ
      rw [hφ]
    _ = Complex.I * ⟪ψ, (A ∘ₗ B) φ⟫_ℂ := by rw [inner_neg_right]; ring
    _ = ⟪ψ, Complex.I • (A ∘ₗ B) φ⟫_ℂ := by rw [inner_smul_right]

private lemma isSymmetric_comp_of_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {A B : V →ₗ[ℂ] V} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hcomm : commutatorOp A B = 0) :
    (A ∘ₗ B).IsSymmetric := by
  intro ψ φ
  have hAB : A ∘ₗ B = B ∘ₗ A := (commutatorOp_eq_zero_iff A B).mp hcomm
  calc ⟪(A ∘ₗ B) ψ, φ⟫_ℂ
    _ = ⟪B ψ, A φ⟫_ℂ := by rw [LinearMap.comp_apply, hA]
    _ = ⟪ψ, (B ∘ₗ A) φ⟫_ℂ := by rw [hB, LinearMap.comp_apply]
    _ = ⟪ψ, (A ∘ₗ B) φ⟫_ℂ := by rw [hAB]

private lemma isSymmetric_sum {ι : Type*} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (s : Finset ι) (f : ι → (V →ₗ[ℂ] V))
    (hf : ∀ i ∈ s, (f i).IsSymmetric) :
    (∑ i ∈ s, f i).IsSymmetric := by
  classical
  induction s using Finset.induction_on with
  | empty => intro ψ φ; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSymmetric_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_comp_lm {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset ι) (f : ι → (V →ₗ[ℂ] V)) (B : V →ₗ[ℂ] V) :
    (∑ i ∈ s, f i) ∘ₗ B = ∑ i ∈ s, (f i ∘ₗ B) := by ext v; simp [Finset.sum_apply]

private lemma comp_sum_lm {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : V →ₗ[ℂ] V) (s : Finset ι) (f : ι → (V →ₗ[ℂ] V)) :
    A ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, (A ∘ₗ f i) := by ext v; simp [map_sum]

private lemma commutatorOp_sum_left {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset ι) (f : ι → (V →ₗ[ℂ] V)) (B : V →ₗ[ℂ] V) :
    commutatorOp (∑ i ∈ s, f i) B = ∑ i ∈ s, commutatorOp (f i) B := by
  simp only [commutatorOp_def, sum_comp_lm, comp_sum_lm, Finset.sum_sub_distrib]

private lemma commutatorOp_sum_right {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : V →ₗ[ℂ] V) (s : Finset ι) (f : ι → (V →ₗ[ℂ] V)) :
    commutatorOp A (∑ i ∈ s, f i) = ∑ i ∈ s, commutatorOp A (f i) := by
  simp only [commutatorOp_def, comp_sum_lm, sum_comp_lm, Finset.sum_sub_distrib]

private lemma list_map_pauliZOp_prod_eq_diagBasisOp {N : ℕ} (L : List (Fin (N + 1))) :
    (L.map pauliZOp).prod =
      diagBasisOp (fun x ↦ (L.map fun m ↦ bitSpin (x m)).prod) := by
  induction L with
  | nil => exact diagBasisOp_one.symm
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    change pauliZOp a ∘ₗ diagBasisOp (fun x ↦ (L.map fun m ↦ bitSpin (x m)).prod) = _
    rw [pauliZOp_eq_diagBasisOp, diagBasisOp_comp]; rfl

private lemma comp_of_anticomm {V : Type*} [AddCommGroup V] [Module ℂ V] {A B : V →ₗ[ℂ] V}
    (h : anticommutatorOp A B = 0) : A ∘ₗ B = -(B ∘ₗ A) := by
  rw [anticommutatorOp_def] at h; exact eq_neg_of_add_eq_zero_left h

private lemma commutatorOp_comp_of_anticomm {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} (hAC : anticommutatorOp A C = 0) (hBC : anticommutatorOp B C = 0) :
    commutatorOp (A ∘ₗ B) C = 0 := by
  rw [commutatorOp_def, LinearMap.comp_assoc, comp_of_anticomm hBC, LinearMap.comp_neg,
    ← LinearMap.comp_assoc, comp_of_anticomm hAC, LinearMap.neg_comp, neg_neg,
    LinearMap.comp_assoc, sub_self]

private lemma isSymmetric_neg_one_pow_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (m : ℕ) {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) :
    (((-1 : ℂ) ^ m) • A).IsSymmetric := fun ψ φ ↦ by
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    map_pow, map_neg, map_one, hA ψ φ]

private lemma neg_one_pow_mul_self (m : ℕ) : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-! ### 1. Spin Hamiltonian (Eq. 1) -/

/-- The spin-$\frac{1}{2}$ quantum $XX$ chain on $N$ bulk sites (`1..N`) coupled to a boundary
impurity spin at site `0` via $J \sigma_0^x \sigma_1^x$ (Eq. (1)):
$$H_s = J \sigma_0^x \sigma_1^x + \sum_{i=1}^{N-1} (\sigma_i^x \sigma_{i+1}^x +
\sigma_i^y \sigma_{i+1}^y).$$ -/
noncomputable def spinHamiltonian (N : ℕ) (J : ℝ) :
    QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1) :=
  ∑ l : Fin N,
    if (l : ℕ) = 0 then (J : ℂ) • (pauliXOp l.castSucc ∘ₗ pauliXOp l.succ)
    else pauliXOp l.castSucc ∘ₗ pauliXOp l.succ + pauliYOp l.castSucc ∘ₗ pauliYOp l.succ

/-- Definitional expansion of `spinHamiltonian`. -/
lemma spinHamiltonian_def (N : ℕ) (J : ℝ) :
    spinHamiltonian N J =
      ∑ l : Fin N,
        if (l : ℕ) = 0 then (J : ℂ) • (pauliXOp l.castSucc ∘ₗ pauliXOp l.succ)
        else pauliXOp l.castSucc ∘ₗ pauliXOp l.succ + pauliYOp l.castSucc ∘ₗ pauliYOp l.succ :=
  by rfl

/-- For zero bulk sites, `spinHamiltonian 0 J` vanishes. -/
@[simp]
lemma spinHamiltonian_zero (J : ℝ) : spinHamiltonian 0 J = 0 := by simp [spinHamiltonian_def]

/-- For a single bulk site, `spinHamiltonian 1 J` reduces to $J \sigma_0^x \sigma_1^x$. -/
lemma spinHamiltonian_one (J : ℝ) :
    spinHamiltonian 1 J = (J : ℂ) • (pauliXOp (0 : Fin 2) ∘ₗ pauliXOp (1 : Fin 2)) := by
  rw [spinHamiltonian_def, Fin.sum_univ_one]
  simp [Fin.castSucc_zero, Fin.succ_zero_eq_one]

/-- Decomposition of `spinHamiltonian (N + 1) J` into the impurity bond $J \sigma_0^x \sigma_1^x$
and the bulk $XX$ sum over $i = 1, \dots, N$. -/
lemma spinHamiltonian_succ (N : ℕ) (J : ℝ) :
    spinHamiltonian (N + 1) J =
      (J : ℂ) • (pauliXOp (0 : Fin (N + 2)) ∘ₗ pauliXOp (1 : Fin (N + 2))) +
        ∑ i : Fin N,
          (pauliXOp i.succ.castSucc ∘ₗ pauliXOp i.succ.succ +
            pauliYOp i.succ.castSucc ∘ₗ pauliYOp i.succ.succ) := by
  rw [spinHamiltonian_def, Fin.sum_univ_succ]; simp [Fin.castSucc_zero, Fin.succ_zero_eq_one]

/-- The spin Hamiltonian `spinHamiltonian N J` is Hermitian (`IsSymmetric`). -/
lemma isSymmetric_spinHamiltonian (N : ℕ) (J : ℝ) : (spinHamiltonian N J).IsSymmetric := by
  rw [spinHamiltonian_def]
  refine isSymmetric_sum _ _ fun l _ ↦ ?_
  have hX : (pauliXOp l.castSucc ∘ₗ pauliXOp l.succ).IsSymmetric :=
    isSymmetric_comp_of_comm (isSymmetric_pauliXOp _) (isSymmetric_pauliXOp _)
      (commutatorOp_pauliXOp _ _)
  have hY : (pauliYOp l.castSucc ∘ₗ pauliYOp l.succ).IsSymmetric :=
    isSymmetric_comp_of_comm (isSymmetric_pauliYOp _) (isSymmetric_pauliYOp _)
      (commutatorOp_pauliYOp _ _)
  split_ifs
  · exact isSymmetric_real_smul J hX
  · exact isSymmetric_add hX hY

/-! ### 2. Jordan–Wigner Majorana Operators (Eq. 2) -/

/-- The Jordan–Wigner Majorana operator $\gamma_{2l-1} = \left(\prod_{m<l} \sigma_m^z\right)
\sigma_l^x$ on `QubitSpace (N + 1)` (Eq. (2)), defined via
`QuantumInformation.jordanWignerStringOp`. -/
def majoranaX {N : ℕ} (l : Fin (N + 1)) : QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1) :=
  jordanWignerStringOp l.1 ∘ₗ pauliXOp l

/-- Definitional expansion of `majoranaX`. -/
lemma majoranaX_def {N : ℕ} (l : Fin (N + 1)) :
    majoranaX l = jordanWignerStringOp l.1 ∘ₗ pauliXOp l := by rfl

/-- The Jordan–Wigner Majorana operator $\gamma_{2l} = \left(\prod_{m<l} \sigma_m^z\right)
\sigma_l^y$ on `QubitSpace (N + 1)` (Eq. (2)), defined via
`QuantumInformation.jordanWignerStringOp`. -/
noncomputable def majoranaY {N : ℕ} (l : Fin (N + 1)) :
    QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1) :=
  jordanWignerStringOp l.1 ∘ₗ pauliYOp l

/-- Definitional expansion of `majoranaY`. -/
lemma majoranaY_def {N : ℕ} (l : Fin (N + 1)) :
    majoranaY l = jordanWignerStringOp l.1 ∘ₗ pauliYOp l := by rfl

private lemma majoranaX_eq_smul_majoranaAOp {N : ℕ} (l : Fin (N + 1)) :
    majoranaX l = ((-1 : ℂ) ^ l.1) • majoranaAOp l := by
  rw [majoranaX_def, majoranaAOp_def, smul_smul, neg_one_pow_mul_self, one_smul]

private lemma majoranaY_eq_smul_majoranaBOp {N : ℕ} (l : Fin (N + 1)) :
    majoranaY l = ((-1 : ℂ) ^ l.1) • majoranaBOp l := by
  rw [majoranaY_def, majoranaBOp_def, smul_smul, neg_one_pow_mul_self, one_smul]

/-- Unified indexing of the $2N + 2$ Majorana operators `majoranaOp a`: even index `2*l` gives
`majoranaX l` ($\gamma_{2l-1}$), and odd index `2*l + 1` gives `majoranaY l` ($\gamma_{2l}$). -/
noncomputable def majoranaOp {N : ℕ} (a : Fin (2 * N + 2)) :
    QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1) :=
  if a.1 % 2 = 0 then majoranaX ⟨a.1 / 2, by omega⟩ else majoranaY ⟨a.1 / 2, by omega⟩

/-- Definitional expansion of `majoranaOp`. -/
lemma majoranaOp_def {N : ℕ} (a : Fin (2 * N + 2)) :
    majoranaOp a =
      if a.1 % 2 = 0 then majoranaX ⟨a.1 / 2, by omega⟩ else majoranaY ⟨a.1 / 2, by omega⟩ := by
  rfl

/-- Even-indexed `majoranaOp` evaluates to `majoranaX l`. -/
@[simp]
lemma majoranaOp_two_mul {N : ℕ} (l : Fin (N + 1)) :
    majoranaOp ⟨2 * l.1, by omega⟩ = majoranaX l := by
  rw [majoranaOp_def]
  simp [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]

/-- Odd-indexed `majoranaOp` evaluates to `majoranaY l`. -/
@[simp]
lemma majoranaOp_two_mul_add_one {N : ℕ} (l : Fin (N + 1)) :
    majoranaOp ⟨2 * l.1 + 1, by omega⟩ = majoranaY l := by
  rw [majoranaOp_def]
  have hmod : (2 * l.1 + 1) % 2 = 1 := by omega
  have hdiv : (2 * l.1 + 1) / 2 = l.1 := by omega
  simp [hmod, hdiv]

/-- Every `majoranaX l` is Hermitian (`IsSymmetric`). -/
lemma isSymmetric_majoranaX {N : ℕ} (l : Fin (N + 1)) : (majoranaX l).IsSymmetric := by
  rw [majoranaX_eq_smul_majoranaAOp]
  exact isSymmetric_neg_one_pow_smul _ (isSymmetric_majoranaAOp l)

/-- Every `majoranaY l` is Hermitian (`IsSymmetric`). -/
lemma isSymmetric_majoranaY {N : ℕ} (l : Fin (N + 1)) : (majoranaY l).IsSymmetric := by
  rw [majoranaY_eq_smul_majoranaBOp]
  exact isSymmetric_neg_one_pow_smul _ (isSymmetric_majoranaBOp l)

/-- Every `majoranaOp a` is Hermitian (`IsSymmetric`). -/
lemma isSymmetric_majoranaOp {N : ℕ} (a : Fin (2 * N + 2)) : (majoranaOp a).IsSymmetric := by
  rw [majoranaOp_def]; split_ifs
  · exact isSymmetric_majoranaX _
  · exact isSymmetric_majoranaY _

/-- Every `majoranaX l` squares to the identity: `majoranaX l ∘ₗ majoranaX l = LinearMap.id`. -/
@[simp]
lemma majoranaX_comp_self {N : ℕ} (l : Fin (N + 1)) :
    majoranaX l ∘ₗ majoranaX l = LinearMap.id := by
  rw [majoranaX_eq_smul_majoranaAOp, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    neg_one_pow_mul_self, one_smul, majoranaAOp_comp_self]

/-- Every `majoranaY l` squares to the identity: `majoranaY l ∘ₗ majoranaY l = LinearMap.id`. -/
@[simp]
lemma majoranaY_comp_self {N : ℕ} (l : Fin (N + 1)) :
    majoranaY l ∘ₗ majoranaY l = LinearMap.id := by
  rw [majoranaY_eq_smul_majoranaBOp, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    neg_one_pow_mul_self, one_smul, majoranaBOp_comp_self]

/-- Every Majorana operator squares to the identity: $\gamma_a^2 = 1$. -/
@[simp]
lemma majoranaOp_comp_self {N : ℕ} (a : Fin (2 * N + 2)) :
    majoranaOp a ∘ₗ majoranaOp a = LinearMap.id := by
  rw [majoranaOp_def]; split_ifs
  · exact majoranaX_comp_self _
  · exact majoranaY_comp_self _

/-- Canonical anticommutation relations among `majoranaX` operators. -/
lemma anticommutatorOp_majoranaX_majoranaX {N : ℕ} (l m : Fin (N + 1)) :
    anticommutatorOp (majoranaX l) (majoranaX m) =
      if l = m then (2 : ℂ) • LinearMap.id else 0 := by
  rw [majoranaX_eq_smul_majoranaAOp, majoranaX_eq_smul_majoranaAOp,
    anticommutatorOp_smul_left, anticommutatorOp_smul_right, anticommutatorOp_majoranaAOp]
  split_ifs with hlm
  · subst hlm
    rw [smul_smul, smul_smul, neg_one_pow_mul_self, one_mul]
  · simp

/-- Canonical anticommutation relations among `majoranaY` operators. -/
lemma anticommutatorOp_majoranaY_majoranaY {N : ℕ} (l m : Fin (N + 1)) :
    anticommutatorOp (majoranaY l) (majoranaY m) =
      if l = m then (2 : ℂ) • LinearMap.id else 0 := by
  rw [majoranaY_eq_smul_majoranaBOp, majoranaY_eq_smul_majoranaBOp,
    anticommutatorOp_smul_left, anticommutatorOp_smul_right, anticommutatorOp_majoranaBOp]
  split_ifs with hlm
  · subst hlm
    rw [smul_smul, smul_smul, neg_one_pow_mul_self, one_mul]
  · simp

/-- Every `majoranaX l` anticommutes with every `majoranaY m`: $\{\gamma_{2l-1}, \gamma_{2m}\} =
0$. -/
@[simp]
lemma anticommutatorOp_majoranaX_majoranaY {N : ℕ} (l m : Fin (N + 1)) :
    anticommutatorOp (majoranaX l) (majoranaY m) = 0 := by
  rw [majoranaX_eq_smul_majoranaAOp, majoranaY_eq_smul_majoranaBOp,
    anticommutatorOp_smul_left, anticommutatorOp_smul_right,
    anticommutatorOp_majoranaAOp_majoranaBOp, smul_zero, smul_zero]

/-- Every `majoranaY m` anticommutes with every `majoranaX l`: $\{\gamma_{2m}, \gamma_{2l-1}\} =
0$. -/
@[simp]
lemma anticommutatorOp_majoranaY_majoranaX {N : ℕ} (m l : Fin (N + 1)) :
    anticommutatorOp (majoranaY m) (majoranaX l) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_majoranaX_majoranaY]

/-- Canonical Clifford / Majorana anticommutation relations:
$\{\gamma_a, \gamma_b\} = 2 \delta_{ab} \mathrm{id}$. -/
lemma anticommutatorOp_majoranaOp {N : ℕ} (a b : Fin (2 * N + 2)) :
    anticommutatorOp (majoranaOp a) (majoranaOp b) =
      if a = b then (2 : ℂ) • LinearMap.id else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, anticommutatorOp_self,
      majoranaOp_comp_self, two_smul, ← two_smul ℂ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab, majoranaOp_def, majoranaOp_def]
    split_ifs with ha hb
    · have hne : (⟨a.1 / 2, by omega⟩ : Fin (N + 1)) ≠ ⟨b.1 / 2, by omega⟩ := fun h ↦
        hab (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      simp [anticommutatorOp_majoranaX_majoranaX, hne]
    · simp
    · simp
    · have hne : (⟨a.1 / 2, by omega⟩ : Fin (N + 1)) ≠ ⟨b.1 / 2, by omega⟩ := fun h ↦
        hab (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      simp [anticommutatorOp_majoranaY_majoranaY, hne]

/-! ### 3. Majorana Hamiltonian, Unitary Equivalence, and Decoupling (Eq. 3) -/

/-- The Majorana fermion Hamiltonian $H_m$ from Eq. (3) of `arXiv:2501.16415v2`:
$$H_m = i J \gamma_0 \gamma_1 + \sum_{l=1}^{N-1} i (\gamma_{2l} \gamma_{2l+1} -
\gamma_{2l-1} \gamma_{2l+2}).$$ -/
noncomputable def majoranaHamiltonian (N : ℕ) (J : ℝ) :
    QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1) :=
  ∑ l : Fin N,
    if (l : ℕ) = 0 then (Complex.I * (J : ℂ)) • (majoranaY l.castSucc ∘ₗ majoranaX l.succ)
    else
      Complex.I •
        (majoranaY l.castSucc ∘ₗ majoranaX l.succ - majoranaX l.castSucc ∘ₗ majoranaY l.succ)

/-- Definitional expansion of `majoranaHamiltonian`. -/
lemma majoranaHamiltonian_def (N : ℕ) (J : ℝ) :
    majoranaHamiltonian N J =
      ∑ l : Fin N,
        if (l : ℕ) = 0 then (Complex.I * (J : ℂ)) • (majoranaY l.castSucc ∘ₗ majoranaX l.succ)
        else
          Complex.I •
            (majoranaY l.castSucc ∘ₗ majoranaX l.succ -
              majoranaX l.castSucc ∘ₗ majoranaY l.succ) := by
  rfl

private lemma majoranaY_comp_majoranaX_succ {N : ℕ} (l : Fin N) :
    majoranaY l.castSucc ∘ₗ majoranaX l.succ =
      Complex.I • (pauliXOp l.castSucc ∘ₗ pauliXOp l.succ) := by
  have hsucc : l.succ.1 = l.castSucc.1 + 1 := by simp
  rw [majoranaY_eq_smul_majoranaBOp, majoranaX_eq_smul_majoranaAOp,
    pauliXOp_comp_pauliXOp_of_succ hsucc, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, smul_smul, Fin.val_castSucc, Fin.val_succ, pow_succ, ← mul_assoc,
    neg_one_pow_mul_self, one_mul, Complex.I_mul_I]

private lemma majoranaX_comp_majoranaY_succ {N : ℕ} (l : Fin N) :
    majoranaX l.castSucc ∘ₗ majoranaY l.succ =
      (-Complex.I) • (pauliYOp l.castSucc ∘ₗ pauliYOp l.succ) := by
  have hsucc : l.succ.1 = l.castSucc.1 + 1 := by simp
  rw [majoranaX_eq_smul_majoranaAOp, majoranaY_eq_smul_majoranaBOp,
    pauliYOp_comp_pauliYOp_of_succ hsucc, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, smul_smul, Fin.val_castSucc, Fin.val_succ, pow_succ, ← mul_assoc,
    neg_one_pow_mul_self, one_mul, mul_neg, neg_mul, neg_neg, Complex.I_mul_I]

/-- Exact operator identity relating Eq. (1) and Eq. (3) under the Jordan–Wigner mapping Eq. (2):
`majoranaHamiltonian N J = -spinHamiltonian N J`. -/
theorem majoranaHamiltonian_eq_neg_spinHamiltonian (N : ℕ) (J : ℝ) :
    majoranaHamiltonian N J = -spinHamiltonian N J := by
  rw [majoranaHamiltonian_def, spinHamiltonian_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs
  · rw [majoranaY_comp_majoranaX_succ, smul_smul, mul_right_comm, Complex.I_mul_I,
      neg_one_mul, neg_smul]
  · rw [majoranaY_comp_majoranaX_succ, majoranaX_comp_majoranaY_succ, smul_sub, smul_smul,
      smul_smul, Complex.I_mul_I, mul_neg, Complex.I_mul_I, neg_neg, neg_one_smul, one_smul,
      sub_eq_add_neg, neg_add]

/-- The Majorana Hamiltonian `majoranaHamiltonian N J` is Hermitian (`IsSymmetric`). -/
lemma isSymmetric_majoranaHamiltonian (N : ℕ) (J : ℝ) :
    (majoranaHamiltonian N J).IsSymmetric := by
  rw [majoranaHamiltonian_eq_neg_spinHamiltonian]
  exact isSymmetric_neg (isSymmetric_spinHamiltonian N J)

/-- The unitary sublattice spin-flip operator $U = \prod_{m \text{ odd}} \sigma_m^z$ on
`QubitSpace (N + 1)` implementing the gauge rotation $X_m \mapsto (-1)^m X_m$,
$Y_m \mapsto (-1)^m Y_m$ and establishing $U H_s U = -H_s = H_m$. -/
def sublatticeFlipUnitary (N : ℕ) : QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1) :=
  (((List.finRange (N + 1)).filter fun m ↦ decide (m.1 % 2 = 1)).map pauliZOp).prod

/-- Definitional expansion of `sublatticeFlipUnitary`. -/
lemma sublatticeFlipUnitary_def (N : ℕ) :
    sublatticeFlipUnitary N =
      (((List.finRange (N + 1)).filter fun m ↦ decide (m.1 % 2 = 1)).map pauliZOp).prod :=
  by rfl

private def oddSitesList (N : ℕ) : List (Fin (N + 1)) :=
  (List.finRange (N + 1)).filter fun m ↦ decide (m.1 % 2 = 1)

private lemma sublatticeFlipUnitary_eq_diagBasisOp (N : ℕ) :
    sublatticeFlipUnitary N =
      diagBasisOp (fun x ↦ ((oddSitesList N).map fun m ↦ bitSpin (x m)).prod) := by
  rw [sublatticeFlipUnitary_def]; exact list_map_pauliZOp_prod_eq_diagBasisOp _

/-- The sublattice flip unitary `sublatticeFlipUnitary N` is Hermitian (`IsSymmetric`). -/
lemma isSymmetric_sublatticeFlipUnitary (N : ℕ) : (sublatticeFlipUnitary N).IsSymmetric := by
  rw [sublatticeFlipUnitary_eq_diagBasisOp]; exact isSymmetric_diagBasisOp _

private lemma list_prod_bitSpin_sq {N : ℕ} (L : List (Fin (N + 1))) (x : Fin (N + 1) → Bool) :
    (L.map fun m ↦ bitSpin (x m)).prod * (L.map fun m ↦ bitSpin (x m)).prod = 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    calc (bitSpin (x a) * (L.map fun m ↦ bitSpin (x m)).prod) *
          (bitSpin (x a) * (L.map fun m ↦ bitSpin (x m)).prod)
      _ = (bitSpin (x a) * bitSpin (x a)) *
            ((L.map fun m ↦ bitSpin (x m)).prod * (L.map fun m ↦ bitSpin (x m)).prod) := by ring
      _ = 1 := by rw [bitSpin_mul_self, ih, mul_one]

/-- The sublattice flip unitary is an involution ($U^2 = \mathrm{id}$), hence unitary. -/
@[simp]
lemma sublatticeFlipUnitary_comp_self (N : ℕ) :
    sublatticeFlipUnitary N ∘ₗ sublatticeFlipUnitary N = LinearMap.id := by
  rw [sublatticeFlipUnitary_eq_diagBasisOp, diagBasisOp_comp, ← diagBasisOp_one]
  congr 1; funext x; exact list_prod_bitSpin_sq _ x

private lemma list_prod_bitSpin_bitFlip {N : ℕ} (L : List (Fin (N + 1))) (hL : L.Nodup)
    (k : Fin (N + 1)) (x : Fin (N + 1) → Bool) :
    (L.map fun m ↦ bitSpin (bitFlip k x m)).prod =
      (if k ∈ L then -1 else 1) * (L.map fun m ↦ bitSpin (x m)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.prod_cons, List.mem_cons]
    rw [ih hL.2]
    by_cases hka : k = a
    · subst hka
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hL.1, bitFlip_same, bitSpin_not, one_mul]
      ring
    · have hmem : (k = a ∨ k ∈ L) ↔ k ∈ L := by simp [hka]
      rw [bitFlip_ne x (Ne.symm hka)]
      simp only [hmem]; ring

private lemma oddSitesList_sign_mul {N : ℕ} (k : Fin (N + 1)) (x : Fin (N + 1) → Bool) :
    (((oddSitesList N).map fun m ↦ bitSpin (x m)).prod : ℂ) *
      (((oddSitesList N).map fun m ↦ bitSpin (bitFlip k x m)).prod : ℂ) =
      if k.1 % 2 = 1 then -1 else 1 := by
  have hL : (oddSitesList N).Nodup := (List.nodup_finRange (N + 1)).filter _
  have hk_mem : k ∈ oddSitesList N ↔ k.1 % 2 = 1 := by
    simp [oddSitesList, List.mem_filter, List.mem_finRange]
  rw [list_prod_bitSpin_bitFlip (oddSitesList N) hL k x]
  simp only [hk_mem]
  have hsq : ((oddSitesList N).map fun m ↦ bitSpin (x m)).prod *
      ((oddSitesList N).map fun m ↦ bitSpin (x m)).prod = 1 := list_prod_bitSpin_sq _ x
  rw [Complex.ofReal_mul, mul_left_comm, ← Complex.ofReal_mul, hsq, Complex.ofReal_one, mul_one]
  split_ifs <;> simp

private lemma sublatticeFlipUnitary_conj_pauliXOp {N : ℕ} (k : Fin (N + 1)) :
    sublatticeFlipUnitary N ∘ₗ pauliXOp k ∘ₗ sublatticeFlipUnitary N =
      (if k.1 % 2 = 1 then (-1 : ℂ) else 1) • pauliXOp k := by
  rw [sublatticeFlipUnitary_eq_diagBasisOp]
  ext ψ x
  have hsign := oddSitesList_sign_mul k x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    diagBasisOp_apply, pauliXOp_apply]
  rw [← mul_assoc, hsign]

private lemma sublatticeFlipUnitary_conj_pauliYOp {N : ℕ} (k : Fin (N + 1)) :
    sublatticeFlipUnitary N ∘ₗ pauliYOp k ∘ₗ sublatticeFlipUnitary N =
      (if k.1 % 2 = 1 then (-1 : ℂ) else 1) • pauliYOp k := by
  rw [sublatticeFlipUnitary_eq_diagBasisOp]
  ext ψ x
  have hsign := oddSitesList_sign_mul k x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    diagBasisOp_apply, pauliYOp_apply]
  calc (((oddSitesList N).map fun m ↦ bitSpin (x m)).prod : ℂ) *
        (-Complex.I * (bitSpin (x k) : ℂ) *
          ((((oddSitesList N).map fun m ↦ bitSpin (bitFlip k x m)).prod : ℂ) *
            ψ.ofLp (bitFlip k x)))
    _ = ((((oddSitesList N).map fun m ↦ bitSpin (x m)).prod : ℂ) *
          (((oddSitesList N).map fun m ↦ bitSpin (bitFlip k x m)).prod : ℂ)) *
          (-Complex.I * (bitSpin (x k) : ℂ) * ψ.ofLp (bitFlip k x)) := by ring
    _ = _ := by rw [hsign]

/-- The spin Hamiltonian $H_s$ and Majorana Hamiltonian $H_m$ are unitarily equivalent via the
sublattice spin flip `sublatticeFlipUnitary N`: $U H_s U = H_m$. -/
theorem sublatticeFlipUnitary_conj_spinHamiltonian (N : ℕ) (J : ℝ) :
    sublatticeFlipUnitary N ∘ₗ spinHamiltonian N J ∘ₗ sublatticeFlipUnitary N =
      majoranaHamiltonian N J := by
  rw [majoranaHamiltonian_eq_neg_spinHamiltonian, spinHamiltonian_def, sum_comp_lm, comp_sum_lm,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hparity : (if l.castSucc.1 % 2 = 1 then (-1 : ℂ) else 1) *
      (if l.succ.1 % 2 = 1 then (-1 : ℂ) else 1) = -1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    rcases Nat.mod_two_eq_zero_or_one l.1 with h0 | h1
    · have hsucc : (l.1 + 1) % 2 = 1 := by omega
      simp [h0, hsucc]
    · have hsucc : (l.1 + 1) % 2 = 0 := by omega
      simp [h1, hsucc]
  have hid : ∀ A : QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1),
      sublatticeFlipUnitary N ∘ₗ sublatticeFlipUnitary N ∘ₗ A = A := fun A ↦ by
    rw [← LinearMap.comp_assoc, sublatticeFlipUnitary_comp_self, LinearMap.id_comp]
  have conj_pair : ∀ (P : Fin (N + 1) → (QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1))),
      (∀ k, sublatticeFlipUnitary N ∘ₗ P k ∘ₗ sublatticeFlipUnitary N =
        (if k.1 % 2 = 1 then (-1 : ℂ) else 1) • P k) →
      sublatticeFlipUnitary N ∘ₗ (P l.castSucc ∘ₗ P l.succ) ∘ₗ sublatticeFlipUnitary N =
        -(P l.castSucc ∘ₗ P l.succ) := fun P hP ↦ by
    calc sublatticeFlipUnitary N ∘ₗ (P l.castSucc ∘ₗ P l.succ) ∘ₗ sublatticeFlipUnitary N
      _ = (sublatticeFlipUnitary N ∘ₗ P l.castSucc ∘ₗ sublatticeFlipUnitary N) ∘ₗ
            (sublatticeFlipUnitary N ∘ₗ P l.succ ∘ₗ sublatticeFlipUnitary N) := by
        simp only [LinearMap.comp_assoc, hid]
      _ = -(P l.castSucc ∘ₗ P l.succ) := by
        rw [hP, hP, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hparity, neg_one_smul]
  have hX := conj_pair pauliXOp sublatticeFlipUnitary_conj_pauliXOp
  have hY := conj_pair pauliYOp sublatticeFlipUnitary_conj_pauliYOp
  split_ifs
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, hX, smul_neg]
  · rw [LinearMap.add_comp, LinearMap.comp_add, hX, hY, neg_add]


/-! ### 4. Two Decoupled Majorana Chains and Decoupling of $\gamma_{-1}$ -/

/-- Sign gauge factor $(-1)^{\lfloor r/2 \rfloor}$ grouping the Majorana pairs into two chains. -/
def gaugeSign (r : ℕ) : ℂ :=
  if (r / 2) % 2 = 0 then 1 else -1

/-- Definitional expansion of `gaugeSign`. -/
lemma gaugeSign_def (r : ℕ) : gaugeSign r = if (r / 2) % 2 = 0 then 1 else -1 := by rfl

private lemma gaugeSign_mul_self (r : ℕ) : gaugeSign r * gaugeSign r = 1 := by
  rw [gaugeSign_def]; split_ifs <;> norm_num

private lemma gaugeSign_mul_succ (r : ℕ) :
    gaugeSign r * gaugeSign (r + 1) = if r % 2 = 0 then 1 else -1 := by
  rw [gaugeSign_def, gaugeSign_def]
  rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
  · have hdiv : (r + 1) / 2 = r / 2 := by omega
    simp [h0, hdiv]; split_ifs <;> norm_num
  · have hdiv : (r + 1) / 2 = r / 2 + 1 := by omega
    simp only [h1, Nat.succ_ne_zero, ↓reduceIte, hdiv]
    rcases Nat.mod_two_eq_zero_or_one (r / 2) with d0 | d1
    · have d1' : (r / 2 + 1) % 2 = 1 := by omega
      simp [d0, d1']
    · have d0' : (r / 2 + 1) % 2 = 0 := by omega
      simp [d1, d0']

private lemma isSymmetric_gaugeSign_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (r : ℕ) {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) :
    (gaugeSign r • A).IsSymmetric := by
  rw [gaugeSign_def]; split_ifs
  · simpa using isSymmetric_real_smul 1 hA
  · simpa using isSymmetric_real_smul (-1) hA

/-- The uncoupled bulk Majorana chain operators (`a = 1`, `N` sites `r : Fin N`), starting at
$\gamma_2 = \mathrm{majoranaY}\,1$. -/
noncomputable def chain1Majorana {N : ℕ} (r : Fin N) :
    QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1) :=
  gaugeSign r.1 • (if r.1 % 2 = 0 then majoranaY r.succ else majoranaX r.succ)

/-- Definitional expansion of `chain1Majorana`. -/
lemma chain1Majorana_def {N : ℕ} (r : Fin N) :
    chain1Majorana r =
      gaugeSign r.1 • (if r.1 % 2 = 0 then majoranaY r.succ else majoranaX r.succ) := by rfl

/-- The impurity-coupled Majorana chain operators (`a = 2`, `N + 1` sites `r : Fin (N + 1)`),
starting at the impurity Majorana $\gamma_0 = \mathrm{majoranaY}\,0$. -/
noncomputable def chain2Majorana {N : ℕ} (r : Fin (N + 1)) :
    QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1) :=
  gaugeSign r.1 • (if r.1 % 2 = 0 then majoranaY r else majoranaX r)

/-- Definitional expansion of `chain2Majorana`. -/
lemma chain2Majorana_def {N : ℕ} (r : Fin (N + 1)) :
    chain2Majorana r =
      gaugeSign r.1 • (if r.1 % 2 = 0 then majoranaY r else majoranaX r) := by rfl

/-- Every `chain1Majorana r` is Hermitian (`IsSymmetric`). -/
lemma isSymmetric_chain1Majorana {N : ℕ} (r : Fin N) : (chain1Majorana r).IsSymmetric := by
  rw [chain1Majorana_def]
  refine isSymmetric_gaugeSign_smul r.1 (by
    split_ifs
    · exact isSymmetric_majoranaY _
    · exact isSymmetric_majoranaX _)

/-- Every `chain2Majorana r` is Hermitian (`IsSymmetric`). -/
lemma isSymmetric_chain2Majorana {N : ℕ} (r : Fin (N + 1)) : (chain2Majorana r).IsSymmetric := by
  rw [chain2Majorana_def]
  refine isSymmetric_gaugeSign_smul r.1 (by
    split_ifs
    · exact isSymmetric_majoranaY _
    · exact isSymmetric_majoranaX _)

/-- `chain1Majorana` squares to the identity. -/
@[simp]
lemma chain1Majorana_comp_self {N : ℕ} (r : Fin N) :
    chain1Majorana r ∘ₗ chain1Majorana r = LinearMap.id := by
  rw [chain1Majorana_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, gaugeSign_mul_self,
    one_smul]
  split_ifs <;> simp

/-- `chain2Majorana` squares to the identity. -/
@[simp]
lemma chain2Majorana_comp_self {N : ℕ} (r : Fin (N + 1)) :
    chain2Majorana r ∘ₗ chain2Majorana r = LinearMap.id := by
  rw [chain2Majorana_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, gaugeSign_mul_self,
    one_smul]
  split_ifs <;> simp

/-- Canonical anticommutation relations for the uncoupled Majorana chain `chain1Majorana`. -/
lemma anticommutatorOp_chain1Majorana {N : ℕ} (r s : Fin N) :
    anticommutatorOp (chain1Majorana r) (chain1Majorana s) =
      if r = s then (2 : ℂ) • LinearMap.id else 0 := by
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, anticommutatorOp_self,
      chain1Majorana_comp_self, two_smul, ← two_smul ℂ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrs, chain1Majorana_def, chain1Majorana_def,
      anticommutatorOp_smul_left, anticommutatorOp_smul_right]
    have hne : r.succ ≠ s.succ := fun h ↦ hrs (Fin.succ_injective _ h)
    split_ifs <;> simp [anticommutatorOp_majoranaY_majoranaY,
      anticommutatorOp_majoranaX_majoranaX, hne]

/-- Canonical anticommutation relations for the coupled Majorana chain `chain2Majorana`. -/
lemma anticommutatorOp_chain2Majorana {N : ℕ} (r s : Fin (N + 1)) :
    anticommutatorOp (chain2Majorana r) (chain2Majorana s) =
      if r = s then (2 : ℂ) • LinearMap.id else 0 := by
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, anticommutatorOp_self,
      chain2Majorana_comp_self, two_smul, ← two_smul ℂ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrs, chain2Majorana_def, chain2Majorana_def,
      anticommutatorOp_smul_left, anticommutatorOp_smul_right]
    split_ifs <;> simp [anticommutatorOp_majoranaY_majoranaY,
      anticommutatorOp_majoranaX_majoranaX, hrs]

/-- The two Majorana chains mutually anticommute: `{chain1Majorana r, chain2Majorana s} = 0`. -/
@[simp]
lemma anticommutatorOp_chain1Majorana_chain2Majorana {N : ℕ} (r : Fin N) (s : Fin (N + 1)) :
    anticommutatorOp (chain1Majorana r) (chain2Majorana s) = 0 := by
  rw [chain1Majorana_def, chain2Majorana_def, anticommutatorOp_smul_left,
    anticommutatorOp_smul_right]
  split_ifs
  · have hne : r.succ ≠ s := fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
    simp [anticommutatorOp_majoranaY_majoranaY, hne]
  · simp [anticommutatorOp_majoranaY_majoranaX]
  · simp [anticommutatorOp_majoranaX_majoranaY]
  · have hne : r.succ ≠ s := fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
    simp [anticommutatorOp_majoranaX_majoranaX, hne]

private lemma anticommutatorOp_chain2Majorana_chain1Majorana {N : ℕ} (s : Fin (N + 1))
    (r : Fin N) : anticommutatorOp (chain2Majorana s) (chain1Majorana r) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_chain1Majorana_chain2Majorana]

/-- Every `chain1Majorana r` anticommutes with the decoupled boundary Majorana $\gamma_{-1} =
\mathrm{majoranaX}\,0$. -/
@[simp]
lemma anticommutatorOp_chain1Majorana_majoranaX_zero {N : ℕ} (r : Fin N) :
    anticommutatorOp (chain1Majorana r) (majoranaX (0 : Fin (N + 1))) = 0 := by
  rw [chain1Majorana_def, anticommutatorOp_smul_left]
  have hne : r.succ ≠ (0 : Fin (N + 1)) := Fin.succ_ne_zero r
  split_ifs <;> simp [anticommutatorOp_majoranaX_majoranaX, hne]

/-- Every `chain2Majorana r` anticommutes with the decoupled boundary Majorana $\gamma_{-1} =
\mathrm{majoranaX}\,0$. -/
@[simp]
lemma anticommutatorOp_chain2Majorana_majoranaX_zero {N : ℕ} (r : Fin (N + 1)) :
    anticommutatorOp (chain2Majorana r) (majoranaX (0 : Fin (N + 1))) = 0 := by
  rw [chain2Majorana_def, anticommutatorOp_smul_left]
  split_ifs with hr
  · simp
  · have hne : r ≠ (0 : Fin (N + 1)) := fun h ↦ by subst h; simp at hr
    simp [anticommutatorOp_majoranaX_majoranaX, hne]

/-- The uncoupled bulk Majorana chain Hamiltonian $H_1$ (cyan chain in Fig. 1). -/
noncomputable def uncoupledChainHamiltonian (N : ℕ) :
    QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1) :=
  ∑ r : Fin (N - 1),
    Complex.I • (chain1Majorana ⟨r.1, by omega⟩ ∘ₗ chain1Majorana ⟨r.1 + 1, by omega⟩)

/-- Definitional expansion of `uncoupledChainHamiltonian`. -/
lemma uncoupledChainHamiltonian_def (N : ℕ) :
    uncoupledChainHamiltonian N =
      ∑ r : Fin (N - 1),
        Complex.I • (chain1Majorana ⟨r.1, by omega⟩ ∘ₗ chain1Majorana ⟨r.1 + 1, by omega⟩) :=
  by rfl

private lemma uncoupledChainHamiltonian_succ (m : ℕ) :
    uncoupledChainHamiltonian (m + 1) =
      ∑ r : Fin m, Complex.I • (chain1Majorana r.castSucc ∘ₗ chain1Majorana r.succ) := by
  rw [uncoupledChainHamiltonian_def]
  exact Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_cancel m 1)).toEquiv _ _ fun _ ↦ rfl

/-- The impurity-coupled Majorana chain Hamiltonian $H_2$ (purple chain in Fig. 1). -/
noncomputable def coupledChainHamiltonian (N : ℕ) (J : ℝ) :
    QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1) :=
  ∑ r : Fin N,
    (if (r : ℕ) = 0 then Complex.I * (J : ℂ) else Complex.I) •
      (chain2Majorana r.castSucc ∘ₗ chain2Majorana r.succ)

/-- Definitional expansion of `coupledChainHamiltonian`. -/
lemma coupledChainHamiltonian_def (N : ℕ) (J : ℝ) :
    coupledChainHamiltonian N J =
      ∑ r : Fin N,
        (if (r : ℕ) = 0 then Complex.I * (J : ℂ) else Complex.I) •
          (chain2Majorana r.castSucc ∘ₗ chain2Majorana r.succ) := by rfl

/-- `uncoupledChainHamiltonian N` is Hermitian (`IsSymmetric`). -/
lemma isSymmetric_uncoupledChainHamiltonian (N : ℕ) :
    (uncoupledChainHamiltonian N).IsSymmetric := by
  rw [uncoupledChainHamiltonian_def]
  refine isSymmetric_sum _ _ fun r _ ↦ isSymmetric_I_smul_skew
    (isSymmetric_chain1Majorana _) (isSymmetric_chain1Majorana _) ?_
  rw [anticommutatorOp_chain1Majorana]
  have hr := r.isLt
  have hne : (⟨r.1, by omega⟩ : Fin N) ≠ ⟨r.1 + 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  simp [hne]

/-- `coupledChainHamiltonian N J` is Hermitian (`IsSymmetric`). -/
lemma isSymmetric_coupledChainHamiltonian (N : ℕ) (J : ℝ) :
    (coupledChainHamiltonian N J).IsSymmetric := by
  rw [coupledChainHamiltonian_def]
  refine isSymmetric_sum _ _ fun r _ ↦ ?_
  have hskew : anticommutatorOp (chain2Majorana r.castSucc) (chain2Majorana r.succ) = 0 := by
    rw [anticommutatorOp_chain2Majorana]
    have hne : r.castSucc ≠ r.succ := fun h ↦ by have hv := congrArg Fin.val h; simp at hv
    simp [hne]
  have hsym := isSymmetric_I_smul_skew (isSymmetric_chain2Majorana r.castSucc)
    (isSymmetric_chain2Majorana r.succ) hskew
  split_ifs
  · simpa [mul_comm Complex.I (J : ℂ), mul_smul] using isSymmetric_real_smul J hsym
  · exact hsym

private lemma chain1_bond_eq {m : ℕ} (r : Fin m) :
    Complex.I • (chain1Majorana r.castSucc ∘ₗ chain1Majorana r.succ) =
      if r.1 % 2 = 0 then Complex.I • (majoranaY r.succ.castSucc ∘ₗ majoranaX r.succ.succ)
      else -(Complex.I • (majoranaX r.succ.castSucc ∘ₗ majoranaY r.succ.succ)) := by
  rw [chain1Majorana_def, chain1Majorana_def, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, smul_smul, Fin.val_castSucc, Fin.val_succ, mul_assoc, gaugeSign_mul_succ]
  have h1 : (r.castSucc.succ : Fin (m + 2)) = r.succ.castSucc := by ext; simp
  rcases Nat.mod_two_eq_zero_or_one r.1 with h0 | h1m
  · have hsucc : (r.1 + 1) % 2 = 1 := by omega
    simp only [h0, ↓reduceIte, hsucc, Nat.succ_ne_zero, mul_one, h1]
  · have hsucc : (r.1 + 1) % 2 = 0 := by omega
    simp only [h1m, Nat.succ_ne_zero, ↓reduceIte, hsucc, mul_neg_one, neg_smul, h1]

private lemma chain2_bond_eq {N : ℕ} (r : Fin N) :
    Complex.I • (chain2Majorana r.castSucc ∘ₗ chain2Majorana r.succ) =
      if r.1 % 2 = 0 then Complex.I • (majoranaY r.castSucc ∘ₗ majoranaX r.succ)
      else -(Complex.I • (majoranaX r.castSucc ∘ₗ majoranaY r.succ)) := by
  rw [chain2Majorana_def, chain2Majorana_def, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, smul_smul, Fin.val_castSucc, Fin.val_succ, mul_assoc, gaugeSign_mul_succ]
  rcases Nat.mod_two_eq_zero_or_one r.1 with h0 | h1
  · have hsucc : (r.1 + 1) % 2 = 1 := by omega
    simp only [h0, ↓reduceIte, hsucc, Nat.succ_ne_zero, mul_one]
  · have hsucc : (r.1 + 1) % 2 = 0 := by omega
    simp only [h1, Nat.succ_ne_zero, ↓reduceIte, hsucc, mul_neg_one, neg_smul]

/-- Splitting of the Majorana Hamiltonian into two independent Majorana chains:
$H_m = H_1 + H_2$. -/
theorem majoranaHamiltonian_eq_add (N : ℕ) (J : ℝ) :
    majoranaHamiltonian N J = uncoupledChainHamiltonian N + coupledChainHamiltonian N J := by
  cases N with
  | zero =>
    simp [majoranaHamiltonian_def, uncoupledChainHamiltonian_def, coupledChainHamiltonian_def]
  | succ m =>
    rw [majoranaHamiltonian_def, uncoupledChainHamiltonian_succ, coupledChainHamiltonian_def,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
    have h0 : (Complex.I * (J : ℂ)) •
          (majoranaY (0 : Fin (m + 1)).castSucc ∘ₗ majoranaX (0 : Fin (m + 1)).succ) =
        (Complex.I * (J : ℂ)) •
          (chain2Majorana (0 : Fin (m + 1)).castSucc ∘ₗ
            chain2Majorana (0 : Fin (m + 1)).succ) := by
      have hc := chain2_bond_eq (0 : Fin (m + 1))
      simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte] at hc
      rw [show Complex.I * (J : ℂ) = (J : ℂ) * Complex.I by ring, ← smul_smul, ← smul_smul, hc]
    have hbulk : ∑ i : Fin m, Complex.I •
          (majoranaY i.succ.castSucc ∘ₗ majoranaX i.succ.succ -
            majoranaX i.succ.castSucc ∘ₗ majoranaY i.succ.succ) =
        (∑ r : Fin m, Complex.I • (chain1Majorana r.castSucc ∘ₗ chain1Majorana r.succ)) +
        ∑ i : Fin m,
          Complex.I • (chain2Majorana i.succ.castSucc ∘ₗ chain2Majorana i.succ.succ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [chain1_bond_eq i, chain2_bond_eq i.succ, smul_sub, sub_eq_add_neg]
      rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
      · have hs : (i.succ : ℕ) % 2 = 1 := by simp only [Fin.val_succ]; omega
        simp only [h0, ↓reduceIte, hs, Nat.succ_ne_zero]
      · have hs : (i.succ : ℕ) % 2 = 0 := by simp only [Fin.val_succ]; omega
        simp only [h1, Nat.succ_ne_zero, ↓reduceIte, hs]
        exact add_comm _ _
    rw [h0, hbulk]; abel

/-- The two Majorana chain Hamiltonians commute: $[H_1, H_2] = 0$. -/
theorem commutatorOp_uncoupledChain_coupledChain (N : ℕ) (J : ℝ) :
    commutatorOp (uncoupledChainHamiltonian N) (coupledChainHamiltonian N J) = 0 := by
  rw [uncoupledChainHamiltonian_def, coupledChainHamiltonian_def, commutatorOp_sum_left]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [commutatorOp_sum_right]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [commutatorOp_smul_left, commutatorOp_smul_right, commutatorOp_skew, commutatorOp_comp_left,
    commutatorOp_skew (chain2Majorana s.succ), commutatorOp_skew (chain2Majorana s.castSucc),
    commutatorOp_comp_of_anticomm (anticommutatorOp_chain1Majorana_chain2Majorana _ _)
      (anticommutatorOp_chain1Majorana_chain2Majorana _ _),
    commutatorOp_comp_of_anticomm (anticommutatorOp_chain1Majorana_chain2Majorana _ _)
      (anticommutatorOp_chain1Majorana_chain2Majorana _ _)]
  simp

/-- Decoupling of the edge Majorana $\gamma_{-1} = \mathrm{majoranaX}\,0$ from the Majorana
Hamiltonian $H_m$: $[H_m, \gamma_{-1}] = 0$. -/
theorem commutatorOp_majoranaHamiltonian_majoranaX_zero (N : ℕ) (J : ℝ) :
    commutatorOp (majoranaHamiltonian N J) (majoranaX (0 : Fin (N + 1))) = 0 := by
  rw [majoranaHamiltonian_eq_add, commutatorOp_add_left, uncoupledChainHamiltonian_def,
    coupledChainHamiltonian_def, commutatorOp_sum_left, commutatorOp_sum_left]
  have h1 : ∀ r : Fin (N - 1),
      commutatorOp
        (Complex.I • (chain1Majorana ⟨r.1, by omega⟩ ∘ₗ chain1Majorana ⟨r.1 + 1, by omega⟩))
        (majoranaX (0 : Fin (N + 1))) = 0 := fun r ↦ by
    rw [commutatorOp_smul_left,
      commutatorOp_comp_of_anticomm (anticommutatorOp_chain1Majorana_majoranaX_zero _)
        (anticommutatorOp_chain1Majorana_majoranaX_zero _), smul_zero]
  have h2 : ∀ r : Fin N,
      commutatorOp
        ((if (r : ℕ) = 0 then Complex.I * (J : ℂ) else Complex.I) •
          (chain2Majorana r.castSucc ∘ₗ chain2Majorana r.succ))
        (majoranaX (0 : Fin (N + 1))) = 0 := fun r ↦ by
    rw [commutatorOp_smul_left,
      commutatorOp_comp_of_anticomm (anticommutatorOp_chain2Majorana_majoranaX_zero _)
        (anticommutatorOp_chain2Majorana_majoranaX_zero _), smul_zero]
  rw [Finset.sum_eq_zero (fun r _ ↦ h1 r), Finset.sum_eq_zero (fun r _ ↦ h2 r), add_zero]

/-- Decoupling of the edge Majorana $\gamma_{-1} = \mathrm{majoranaX}\,0$ from the spin
Hamiltonian $H_s$: $[H_s, \gamma_{-1}] = 0$. -/
theorem commutatorOp_spinHamiltonian_majoranaX_zero (N : ℕ) (J : ℝ) :
    commutatorOp (spinHamiltonian N J) (majoranaX (0 : Fin (N + 1))) = 0 := by
  have h := commutatorOp_majoranaHamiltonian_majoranaX_zero N J
  rw [majoranaHamiltonian_eq_neg_spinHamiltonian, commutatorOp_neg_left, neg_eq_zero] at h
  exact h

/-! ### 5. Single-Particle Commutator Bridge -/

/-- Linear combination $\sum_{r} v_r \gamma_r$ of a Majorana family $\gamma$. -/
def majoranaCombo {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (γ : Fin n → (V →ₗ[ℂ] V)) (v : Fin n → ℂ) : V →ₗ[ℂ] V :=
  ∑ r : Fin n, v r • γ r

/-- Definitional expansion of `majoranaCombo`. -/
lemma majoranaCombo_def {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (γ : Fin n → (V →ₗ[ℂ] V)) (v : Fin n → ℂ) :
    majoranaCombo γ v = ∑ r : Fin n, v r • γ r := by rfl

/-- Evaluation of `majoranaCombo γ v` on a vector $\psi$. -/
@[simp]
lemma majoranaCombo_apply {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (γ : Fin n → (V →ₗ[ℂ] V)) (v : Fin n → ℂ) (ψ : V) :
    majoranaCombo γ v ψ = ∑ r : Fin n, v r • γ r ψ := by simp [majoranaCombo_def]

/-- Adjacency matrix of the $n$-vertex path graph with open boundary conditions. -/
def pathAdjacencyMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

/-- Definitional expansion of `pathAdjacencyMatrix`. -/
lemma pathAdjacencyMatrix_def (n : ℕ) :
    pathAdjacencyMatrix n =
      Matrix.of fun i j : Fin n ↦ if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0 := by rfl

/-- Entrywise evaluation of `pathAdjacencyMatrix`. -/
@[simp]
lemma pathAdjacencyMatrix_apply (n : ℕ) (i j : Fin n) :
    pathAdjacencyMatrix n i j = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0 := by rfl

/-- Tridiagonal single-particle matrix for the impurity-coupled Majorana chain, with boundary
coupling $J$ on $(0, 1)$ and $(1, 0)$ and unit bulk hopping $1$ elsewhere. -/
def boundaryDefectMatrix (n : ℕ) (J : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) then J
    else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

/-- Definitional expansion of `boundaryDefectMatrix`. -/
lemma boundaryDefectMatrix_def (n : ℕ) (J : ℝ) :
    boundaryDefectMatrix n J =
      Matrix.of fun i j : Fin n ↦
        if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) then J
        else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0 := by rfl

/-- Entrywise evaluation of `boundaryDefectMatrix`. -/
@[simp]
lemma boundaryDefectMatrix_apply (n : ℕ) (J : ℝ) (i j : Fin n) :
    boundaryDefectMatrix n J i j =
      if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) then J
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0 := by rfl

/-- Single-bond commutator identity for any Clifford Majorana family satisfying
$\{\gamma_a, \gamma_b\} = 2 \delta_{ab} \mathrm{id}$:
$$[i \gamma_{r_0} \gamma_{r_1}, \gamma_s] = 2i (\delta_{r_1, s} \gamma_{r_0} - \delta_{r_0, s}
\gamma_{r_1}).$$ -/
lemma commutatorOp_I_comp_majorana {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (γ : Fin n → (V →ₗ[ℂ] V))
    (hcar : ∀ a b : Fin n,
      anticommutatorOp (γ a) (γ b) = if a = b then (2 : ℂ) • LinearMap.id else 0)
    (r₀ r₁ s : Fin n) :
    commutatorOp (Complex.I • (γ r₀ ∘ₗ γ r₁)) (γ s) =
      ((2 : ℂ) * Complex.I) •
        ((if r₁ = s then γ r₀ else 0) - (if r₀ = s then γ r₁ else 0)) := by
  have h1s : γ r₁ ∘ₗ γ s = (if r₁ = s then (2 : ℂ) • LinearMap.id else 0) - γ s ∘ₗ γ r₁ := by
    rw [← hcar r₁ s, anticommutatorOp_def, add_sub_cancel_right]
  have h0s : γ r₀ ∘ₗ γ s = (if r₀ = s then (2 : ℂ) • LinearMap.id else 0) - γ s ∘ₗ γ r₀ := by
    rw [← hcar r₀ s, anticommutatorOp_def, add_sub_cancel_right]
  have hl1 : γ r₀ ∘ₗ (if r₁ = s then (2 : ℂ) • LinearMap.id else 0) =
      (2 : ℂ) • (if r₁ = s then γ r₀ else 0) := by
    split_ifs <;> simp [LinearMap.comp_smul]
  have hl2 : (if r₀ = s then (2 : ℂ) • LinearMap.id else 0) ∘ₗ γ r₁ =
      (2 : ℂ) • (if r₀ = s then γ r₁ else 0) := by
    split_ifs <;> simp [LinearMap.smul_comp]
  have hcomm :
      commutatorOp (γ r₀ ∘ₗ γ r₁) (γ s) =
        (2 : ℂ) • ((if r₁ = s then γ r₀ else 0) - (if r₀ = s then γ r₁ else 0)) := by
    rw [commutatorOp_def]
    have hprod : (γ r₀ ∘ₗ γ r₁) ∘ₗ γ s = (2 : ℂ) • (if r₁ = s then γ r₀ else 0) -
        (2 : ℂ) • (if r₀ = s then γ r₁ else 0) + γ s ∘ₗ (γ r₀ ∘ₗ γ r₁) := by
      calc (γ r₀ ∘ₗ γ r₁) ∘ₗ γ s
        _ = γ r₀ ∘ₗ (γ r₁ ∘ₗ γ s) := by simp only [LinearMap.comp_assoc]
        _ = γ r₀ ∘ₗ ((if r₁ = s then (2 : ℂ) • LinearMap.id else 0) - γ s ∘ₗ γ r₁) := by
          rw [h1s]
        _ = (2 : ℂ) • (if r₁ = s then γ r₀ else 0) - (γ r₀ ∘ₗ γ s) ∘ₗ γ r₁ := by
          rw [LinearMap.comp_sub, LinearMap.comp_assoc, hl1]
        _ = (2 : ℂ) • (if r₁ = s then γ r₀ else 0) -
              ((if r₀ = s then (2 : ℂ) • LinearMap.id else 0) - γ s ∘ₗ γ r₀) ∘ₗ γ r₁ := by
          rw [h0s]
        _ = (2 : ℂ) • (if r₁ = s then γ r₀ else 0) -
              ((2 : ℂ) • (if r₀ = s then γ r₁ else 0) - γ s ∘ₗ (γ r₀ ∘ₗ γ r₁)) := by
          rw [LinearMap.sub_comp, LinearMap.comp_assoc, hl2]
        _ = _ := by split_ifs <;> abel
    rw [hprod, add_sub_cancel_right, smul_sub]
  rw [commutatorOp_smul_left, hcomm, smul_smul, mul_comm Complex.I 2]

private lemma commutatorOp_weightedChain_succ {V : Type*} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (γ : Fin (m + 1) → (V →ₗ[ℂ] V))
    (hcar : ∀ a b : Fin (m + 1),
      anticommutatorOp (γ a) (γ b) = if a = b then (2 : ℂ) • LinearMap.id else 0)
    (c : Fin m → ℝ) (w : Fin (m + 1) → ℝ)
    (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hT : T = Matrix.of fun i j : Fin (m + 1) ↦
      if h1 : (i : ℕ) + 1 = j then c ⟨i.1, by have := j.isLt; omega⟩
      else if h2 : (j : ℕ) + 1 = i then c ⟨j.1, by have := i.isLt; omega⟩
      else 0) :
    commutatorOp
      (∑ r : Fin m, (Complex.I * (c r : ℂ)) • (γ r.castSucc ∘ₗ γ r.succ))
      (majoranaCombo γ (fun s ↦ (-Complex.I) ^ s.1 * (w s : ℂ))) =
      (2 : ℂ) • majoranaCombo γ (fun s ↦ (-Complex.I) ^ s.1 * ((T *ᵥ w) s : ℂ)) := by
  have hLHS :
      commutatorOp (∑ r : Fin m, (Complex.I * (c r : ℂ)) • (γ r.castSucc ∘ₗ γ r.succ))
        (majoranaCombo γ (fun s ↦ (-Complex.I) ^ s.1 * (w s : ℂ))) =
        ∑ r : Fin m,
          ((2 : ℂ) * (-Complex.I) ^ r.1 * (c r : ℂ) * (w r.succ : ℂ)) • γ r.castSucc +
        ∑ r : Fin m,
          ((2 : ℂ) * (-Complex.I) ^ (r.1 + 1) * (c r : ℂ) * (w r.castSucc : ℂ)) • γ r.succ := by
    rw [majoranaCombo_def, commutatorOp_sum_left, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [commutatorOp_sum_right]
    have hterm : ∀ s : Fin (m + 1),
        commutatorOp ((Complex.I * (c r : ℂ)) • (γ r.castSucc ∘ₗ γ r.succ))
          (((-Complex.I) ^ s.1 * (w s : ℂ)) • γ s) =
          ((c r : ℂ) * ((-Complex.I) ^ s.1 * (w s : ℂ))) •
            commutatorOp (Complex.I • (γ r.castSucc ∘ₗ γ r.succ)) (γ s) := fun s ↦ by
      rw [commutatorOp_smul_right, commutatorOp_smul_left, commutatorOp_smul_left,
        smul_smul, smul_smul]; congr 1; ring
    simp_rw [hterm, commutatorOp_I_comp_majorana γ hcar r.castSucc r.succ, smul_sub,
      Finset.sum_sub_distrib]
    have hA : ∑ s : Fin (m + 1), ((c r : ℂ) * ((-Complex.I) ^ s.1 * (w s : ℂ))) •
          (((2 : ℂ) * Complex.I) • (if r.succ = s then γ r.castSucc else 0)) =
        ((2 : ℂ) * (-Complex.I) ^ r.1 * (c r : ℂ) * (w r.succ : ℂ)) • γ r.castSucc := by
      rw [Finset.sum_eq_single r.succ]
      · simp only [↓reduceIte, smul_smul, Fin.val_succ, pow_succ]
        congr 1; ring_nf; rw [Complex.I_sq]; ring
      · intro s _ hs; simp [hs.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB : ∑ s : Fin (m + 1), ((c r : ℂ) * ((-Complex.I) ^ s.1 * (w s : ℂ))) •
          (((2 : ℂ) * Complex.I) • (if r.castSucc = s then γ r.succ else 0)) =
        -(((2 : ℂ) * (-Complex.I) ^ (r.1 + 1) * (c r : ℂ) * (w r.castSucc : ℂ)) •
          γ r.succ) := by
      rw [Finset.sum_eq_single r.castSucc]
      · simp only [↓reduceIte, smul_smul, Fin.val_castSucc, pow_succ, ← neg_smul]; congr 1; ring
      · intro s _ hs; simp [hs.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA, hB, sub_neg_eq_add]
  have hRHS : (2 : ℂ) • majoranaCombo γ (fun s ↦ (-Complex.I) ^ s.1 * ((T *ᵥ w) s : ℂ)) =
      ∑ r : Fin m,
        ((2 : ℂ) * (-Complex.I) ^ r.1 * (c r : ℂ) * (w r.succ : ℂ)) • γ r.castSucc +
      ∑ r : Fin m,
        ((2 : ℂ) * (-Complex.I) ^ (r.1 + 1) * (c r : ℂ) * (w r.castSucc : ℂ)) • γ r.succ := by
    rw [majoranaCombo_def, Finset.smul_sum]
    have hsplit : ∀ s : Fin (m + 1),
        (2 : ℂ) • ((-Complex.I) ^ s.1 * ((T *ᵥ w) s : ℂ)) • γ s =
          (∑ j : Fin (m + 1), if h1 : (s : ℕ) + 1 = j then
            ((2 : ℂ) * (-Complex.I) ^ s.1 *
              (c ⟨s.1, by have := j.isLt; omega⟩ : ℂ) * (w j : ℂ)) • γ s else 0) +
          (∑ j : Fin (m + 1), if h2 : (j : ℕ) + 1 = s then
            ((2 : ℂ) * (-Complex.I) ^ s.1 *
              (c ⟨j.1, by have := s.isLt; omega⟩ : ℂ) * (w j : ℂ)) • γ s else 0) := by
      intro s
      rw [Matrix.mulVec_apply_eq_sum]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_smul,
        Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hT]; simp only [Matrix.of_apply]
      split_ifs with h1 h2
      · exfalso; omega
      · rw [add_zero]; congr 1; ring
      · rw [zero_add]; congr 1; ring
      · simp
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Fin.sum_univ_castSucc]
      have hlast : ∑ j : Fin (m + 1), (if h1 : ((Fin.last m : Fin (m + 1)) : ℕ) + 1 = j then
            ((2 : ℂ) * (-Complex.I) ^ (Fin.last m : Fin (m + 1)).1 *
              (c ⟨(Fin.last m : Fin (m + 1)).1, by have := j.isLt; omega⟩ : ℂ) * (w j : ℂ)) •
              γ (Fin.last m) else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hj : ((Fin.last m : Fin (m + 1)) : ℕ) + 1 ≠ j := by
          have := j.isLt; simp only [Fin.val_last]; omega
        exact dite_eq_right_iff.mpr fun h ↦ absurd h hj
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single r.succ]
      · simp only [Fin.val_castSucc]
        split_ifs with h
        · simp only [Fin.eta]
        · exact absurd (Fin.val_succ r).symm h
      · intro j _ hj
        have hne : (r.castSucc : ℕ) + 1 ≠ j := fun heq ↦ hj (Fin.ext (by simpa using heq.symm))
        exact dite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fin.sum_univ_succ]
      have hfirst : ∑ j : Fin (m + 1), (if h2 : (j : ℕ) + 1 = ((0 : Fin (m + 1)) : ℕ) then
            ((2 : ℂ) * (-Complex.I) ^ ((0 : Fin (m + 1)) : ℕ) *
              (c ⟨j.1, by have := (0 : Fin (m + 1)).isLt; omega⟩ : ℂ) * (w j : ℂ)) •
              γ 0 else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hj : (j : ℕ) + 1 ≠ ((0 : Fin (m + 1)) : ℕ) := by simp
        exact dite_eq_right_iff.mpr fun h ↦ absurd h hj
      rw [hfirst, zero_add]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single r.castSucc]
      · simp only [Fin.val_castSucc]
        split_ifs with h
        · simp only [Fin.eta, Fin.val_succ]
        · exact absurd (Fin.val_succ r).symm h
      · intro j _ hj
        have hne : (j : ℕ) + 1 ≠ r.succ := fun heq ↦
          hj (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at heq ⊢; omega))
        exact dite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hLHS, hRHS]

/-- Single-particle commutator bridge for `uncoupledChainHamiltonian N`: any eigenvector $w$ of
`pathAdjacencyMatrix N` with eigenvalue $\lambda$ yields an eigenoperator
`majoranaCombo chain1Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ))` with commutator
eigenvalue $2\lambda$. -/
theorem commutatorOp_uncoupledChain_majoranaCombo (N : ℕ) {w : Fin N → ℝ} {lam : ℝ}
    (hw : pathAdjacencyMatrix N *ᵥ w = lam • w) :
    commutatorOp (uncoupledChainHamiltonian N)
      (majoranaCombo chain1Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ))) =
      (2 * lam : ℂ) •
        majoranaCombo chain1Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ)) := by
  cases N with
  | zero => simp [majoranaCombo_def]
  | succ m =>
    have hchain : uncoupledChainHamiltonian (m + 1) =
        ∑ r : Fin m, (Complex.I * ((1 : ℝ) : ℂ)) •
          (chain1Majorana r.castSucc ∘ₗ chain1Majorana r.succ) := by
      rw [uncoupledChainHamiltonian_succ]
      exact Finset.sum_congr rfl fun r _ ↦ by simp
    have hmat : pathAdjacencyMatrix (m + 1) = Matrix.of fun i j : Fin (m + 1) ↦
        if h1 : (i : ℕ) + 1 = j then (1 : ℝ)
        else if h2 : (j : ℕ) + 1 = i then (1 : ℝ) else 0 := by
      ext i j; simp only [Matrix.of_apply, pathAdjacencyMatrix_apply]; split_ifs <;> simp_all
    have h := commutatorOp_weightedChain_succ chain1Majorana anticommutatorOp_chain1Majorana
      (fun _ ↦ 1) w (pathAdjacencyMatrix (m + 1)) hmat
    rw [← hchain, hw] at h
    rw [h, majoranaCombo_def, majoranaCombo_def, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul]; ring_nf

/-- Single-particle commutator bridge for the impurity-coupled Majorana chain
`coupledChainHamiltonian N J`: any eigenvector $w$ of `boundaryDefectMatrix (N + 1) J` with
eigenvalue $\lambda$ yields an eigenoperator
`majoranaCombo chain2Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ))` with commutator
eigenvalue $2\lambda$. -/
theorem commutatorOp_coupledChain_majoranaCombo (N : ℕ) (J : ℝ) {w : Fin (N + 1) → ℝ} {lam : ℝ}
    (hw : boundaryDefectMatrix (N + 1) J *ᵥ w = lam • w) :
    commutatorOp (coupledChainHamiltonian N J)
      (majoranaCombo chain2Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ))) =
      (2 * lam : ℂ) •
        majoranaCombo chain2Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ)) := by
  let c : Fin N → ℝ := fun r ↦ if r.1 = 0 then J else 1
  have hchain : coupledChainHamiltonian N J = ∑ r : Fin N,
      (Complex.I * (c r : ℂ)) • (chain2Majorana r.castSucc ∘ₗ chain2Majorana r.succ) := by
    rw [coupledChainHamiltonian_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [c]; split_ifs <;> simp
  have hmat : boundaryDefectMatrix (N + 1) J = Matrix.of fun i j : Fin (N + 1) ↦
      if h1 : (i : ℕ) + 1 = j then c ⟨i.1, by have := j.isLt; omega⟩
      else if h2 : (j : ℕ) + 1 = i then c ⟨j.1, by have := i.isLt; omega⟩ else 0 := by
    ext i j; simp only [Matrix.of_apply, boundaryDefectMatrix_apply, c]
    have hi := i.isLt; have hj := j.isLt
    split_ifs <;> first | rfl | omega
  have h := commutatorOp_weightedChain_succ chain2Majorana anticommutatorOp_chain2Majorana
    c w (boundaryDefectMatrix (N + 1) J) hmat
  rw [← hchain, hw] at h
  rw [h, majoranaCombo_def, majoranaCombo_def, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul]; ring_nf

/-- The uncoupled chain Hamiltonian commutes with any linear combination of `chain2Majorana`. -/
lemma commutatorOp_uncoupledChain_majoranaCombo_chain2 (N : ℕ) (v : Fin (N + 1) → ℂ) :
    commutatorOp (uncoupledChainHamiltonian N) (majoranaCombo chain2Majorana v) = 0 := by
  rw [uncoupledChainHamiltonian_def, majoranaCombo_def, commutatorOp_sum_left]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [commutatorOp_sum_right]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [commutatorOp_smul_left, commutatorOp_smul_right,
    commutatorOp_comp_of_anticomm (anticommutatorOp_chain1Majorana_chain2Majorana _ _)
      (anticommutatorOp_chain1Majorana_chain2Majorana _ _)]
  simp

/-- The coupled chain Hamiltonian commutes with any linear combination of `chain1Majorana`. -/
lemma commutatorOp_coupledChain_majoranaCombo_chain1 (N : ℕ) (J : ℝ) (v : Fin N → ℂ) :
    commutatorOp (coupledChainHamiltonian N J) (majoranaCombo chain1Majorana v) = 0 := by
  rw [coupledChainHamiltonian_def, majoranaCombo_def, commutatorOp_sum_left]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [commutatorOp_sum_right]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [commutatorOp_smul_left, commutatorOp_smul_right,
    commutatorOp_comp_of_anticomm (anticommutatorOp_chain2Majorana_chain1Majorana _ _)
      (anticommutatorOp_chain2Majorana_chain1Majorana _ _)]
  simp

/-- Full Majorana-Hamiltonian commutator for an uncoupled-chain single-particle eigenvector:
$[H_m, \sum_r (-i)^r w_r \gamma_r^{(1)}] = 2\lambda \sum_r (-i)^r w_r \gamma_r^{(1)}$. -/
theorem commutatorOp_majoranaHamiltonian_majoranaCombo_chain1 (N : ℕ) (J : ℝ) {w : Fin N → ℝ}
    {lam : ℝ} (hw : pathAdjacencyMatrix N *ᵥ w = lam • w) :
    commutatorOp (majoranaHamiltonian N J)
      (majoranaCombo chain1Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ))) =
      (2 * lam : ℂ) •
        majoranaCombo chain1Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ)) := by
  rw [majoranaHamiltonian_eq_add, commutatorOp_add_left,
    commutatorOp_uncoupledChain_majoranaCombo N hw,
    commutatorOp_coupledChain_majoranaCombo_chain1, add_zero]

/-- Full Majorana-Hamiltonian commutator for a coupled-chain single-particle eigenvector:
$[H_m, \sum_r (-i)^r w_r \gamma_r^{(2)}] = 2\lambda \sum_r (-i)^r w_r \gamma_r^{(2)}$. -/
theorem commutatorOp_majoranaHamiltonian_majoranaCombo_chain2 (N : ℕ) (J : ℝ)
    {w : Fin (N + 1) → ℝ} {lam : ℝ} (hw : boundaryDefectMatrix (N + 1) J *ᵥ w = lam • w) :
    commutatorOp (majoranaHamiltonian N J)
      (majoranaCombo chain2Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ))) =
      (2 * lam : ℂ) •
        majoranaCombo chain2Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ)) := by
  rw [majoranaHamiltonian_eq_add, commutatorOp_add_left,
    commutatorOp_uncoupledChain_majoranaCombo_chain2,
    commutatorOp_coupledChain_majoranaCombo N J hw, zero_add]

/-- Full spin-Hamiltonian commutator for an uncoupled-chain single-particle eigenvector:
$[H_s, \sum_r (-i)^r w_r \gamma_r^{(1)}] = -2\lambda \sum_r (-i)^r w_r \gamma_r^{(1)}$. -/
theorem commutatorOp_spinHamiltonian_majoranaCombo_chain1 (N : ℕ) (J : ℝ) {w : Fin N → ℝ}
    {lam : ℝ} (hw : pathAdjacencyMatrix N *ᵥ w = lam • w) :
    commutatorOp (spinHamiltonian N J)
      (majoranaCombo chain1Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ))) =
      (-(2 * lam : ℂ)) •
        majoranaCombo chain1Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ)) := by
  have h := commutatorOp_majoranaHamiltonian_majoranaCombo_chain1 N J hw
  rw [majoranaHamiltonian_eq_neg_spinHamiltonian, commutatorOp_neg_left] at h
  rw [← neg_neg (commutatorOp (spinHamiltonian N J) _), h, neg_smul]

/-- Full spin-Hamiltonian commutator for a coupled-chain single-particle eigenvector:
$[H_s, \sum_r (-i)^r w_r \gamma_r^{(2)}] = -2\lambda \sum_r (-i)^r w_r \gamma_r^{(2)}$. -/
theorem commutatorOp_spinHamiltonian_majoranaCombo_chain2 (N : ℕ) (J : ℝ)
    {w : Fin (N + 1) → ℝ} {lam : ℝ} (hw : boundaryDefectMatrix (N + 1) J *ᵥ w = lam • w) :
    commutatorOp (spinHamiltonian N J)
      (majoranaCombo chain2Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ))) =
      (-(2 * lam : ℂ)) •
        majoranaCombo chain2Majorana (fun r ↦ (-Complex.I) ^ r.1 * (w r : ℂ)) := by
  have h := commutatorOp_majoranaHamiltonian_majoranaCombo_chain2 N J hw
  rw [majoranaHamiltonian_eq_neg_spinHamiltonian, commutatorOp_neg_left] at h
  rw [← neg_neg (commutatorOp (spinHamiltonian N J) _), h, neg_smul]

end Papers.arxiv_2501_16415

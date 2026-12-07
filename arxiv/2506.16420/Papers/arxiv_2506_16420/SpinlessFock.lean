module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Papers.arxiv_2506_16420.ElectronicIntegrals
public import Papers.arxiv_2506_16420.FockSpinSector
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-! # Spinless Fermionic Fock Space, CAR Operators, and N-Electron FCI Matrix
Spinless Fock space `\bigwedge(\mathbb{C}^{N_b})`, CAR, Slater determinants, spinless
Hamiltonians, orbital intertwining, Slater-Condon diagonal rule, and `N`-electron FCI matrix
(`arXiv:2506.16420v2`, Sec. 4.2, `LR_Kahler_v2.tex` L810) under standard Lean axioms. -/
public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix
open scoped Matrix.Norms.Frobenius Topology

private theorem sum4_swap_pairs {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (f : ι → ι → ι → ι → α) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
private theorem sum4_congr {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    {f g : ι → ι → ι → ι → α} (h : ∀ a b c d, f a b c d = g a b c d) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ b, ∑ c, ∑ d, g a b c d := by simp only [h]

/-! ### 1. Spinless Fock Space and CAR Operators -/
/-- Spinless fermionic Fock space `\bigwedge(\mathbb{C}^{N_b})` over `Nb` orbitals. -/
abbrev SpinlessFockSpace (Nb : ℕ) : Type := ExteriorAlgebra ℂ (Fin Nb → ℂ)
/-- Canonical orbital basis of `\mathbb{C}^{N_b}`. -/
def spinlessBasis (Nb : ℕ) : Module.Basis (Fin Nb) ℂ (Fin Nb → ℂ) := Pi.basisFun ℂ (Fin Nb)
theorem spinlessBasis_def (Nb : ℕ) : spinlessBasis Nb = Pi.basisFun ℂ (Fin Nb) := by rfl
@[simp] theorem spinlessBasis_apply (Nb : ℕ) (p q : Fin Nb) :
    spinlessBasis Nb p q = if p = q then 1 else 0 := by
  simp [spinlessBasis_def, Pi.basisFun_apply, Pi.single_apply, eq_comm]
/-- Spinless fermionic creation operator `a_p^\dagger = e_p \wedge (\cdot)`. -/
def spinlessCreate {Nb : ℕ} (p : Fin Nb) : SpinlessFockSpace Nb →ₗ[ℂ] SpinlessFockSpace Nb :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (spinlessBasis Nb p))
theorem spinlessCreate_def {Nb : ℕ} (p : Fin Nb) :
    spinlessCreate p = LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (spinlessBasis Nb p)) := by rfl
@[simp] theorem spinlessCreate_apply {Nb : ℕ} (p : Fin Nb) (x : SpinlessFockSpace Nb) :
    spinlessCreate p x = ExteriorAlgebra.ι ℂ (spinlessBasis Nb p) * x := by rfl
/-- Spinless fermionic annihilation operator `a_p = e_p^* \lrcorner (\cdot)`. -/
def spinlessAnnihilate {Nb : ℕ} (p : Fin Nb) : SpinlessFockSpace Nb →ₗ[ℂ] SpinlessFockSpace Nb :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin Nb → ℂ)))
    ((spinlessBasis Nb).coord p)
theorem spinlessAnnihilate_def {Nb : ℕ} (p : Fin Nb) : spinlessAnnihilate p =
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin Nb → ℂ)))
      ((spinlessBasis Nb).coord p) := by rfl
/-- CAR creation-creation anticommutator `\{a_p^\dagger, a_q^\dagger\} = 0`. -/
theorem spinlessCreate_anticomm {Nb : ℕ} (p q : Fin Nb) (x : SpinlessFockSpace Nb) :
    spinlessCreate p (spinlessCreate q x) + spinlessCreate q (spinlessCreate p x) = 0 := by
  have hsq := ExteriorAlgebra.ι_sq_zero (R := ℂ) (spinlessBasis Nb p + spinlessBasis Nb q)
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at hsq
  simp only [spinlessCreate_apply, ← mul_assoc, ← add_mul]
  rw [add_comm (ExteriorAlgebra.ι ℂ (spinlessBasis Nb p) * _), hsq, zero_mul]
/-- CAR annihilation-annihilation anticommutator `\{a_p, a_q\} = 0`. -/
theorem spinlessAnnihilate_anticomm {Nb : ℕ} (p q : Fin Nb) (x : SpinlessFockSpace Nb) :
    spinlessAnnihilate p (spinlessAnnihilate q x) +
      spinlessAnnihilate q (spinlessAnnihilate p x) = 0 := by
  simp only [spinlessAnnihilate_def]
  exact add_eq_zero_iff_eq_neg.mpr (CliffordAlgebra.contractLeft_comm _ _ x)
/-- CAR creation-annihilation anticommutator `\{a_p^\dagger, a_q\} = \delta_{pq} I`. -/
theorem spinlessCreate_spinlessAnnihilate_anticomm {Nb : ℕ} (p q : Fin Nb)
    (x : SpinlessFockSpace Nb) : spinlessCreate p (spinlessAnnihilate q x) +
      spinlessAnnihilate q (spinlessCreate p x) = if p = q then x else 0 := by
  simp only [spinlessCreate_apply, spinlessAnnihilate_def, CliffordAlgebra.contractLeft_ι_mul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, add_sub_cancel]
  split_ifs <;> simp
/-- Operator form of `\{a_p^\dagger, a_q\} = \delta_{pq} I`. -/
theorem spinlessCreate_comp_spinlessAnnihilate_add {Nb : ℕ} (p q : Fin Nb) :
    spinlessCreate p ∘ₗ spinlessAnnihilate q + spinlessAnnihilate q ∘ₗ spinlessCreate p =
      if p = q then LinearMap.id else 0 := by
  refine LinearMap.ext fun x ↦ ?_; simp only [LinearMap.add_apply, LinearMap.comp_apply,
    spinlessCreate_spinlessAnnihilate_anticomm]; split_ifs <;> simp

/-! ### 2. Slater Determinants, Orthonormal Inner Product, and Adjointness -/
/-- Spinless Slater determinant indexed by an orbital subset `s : Finset (Fin Nb)`. -/
def spinlessDet {Nb : ℕ} (s : Finset (Fin Nb)) : SpinlessFockSpace Nb :=
  (spinlessBasis Nb).ExteriorAlgebra s
theorem spinlessDet_def {Nb : ℕ} (s : Finset (Fin Nb)) :
    spinlessDet s = (spinlessBasis Nb).ExteriorAlgebra s := by rfl
private def spinlessWedgeProd {Nb : ℕ} (l : List (Fin Nb)) : SpinlessFockSpace Nb :=
  (l.map fun p ↦ ExteriorAlgebra.ι ℂ (spinlessBasis Nb p)).prod
private theorem spinlessWedgeProd_cons {Nb : ℕ} (p : Fin Nb) (l : List (Fin Nb)) :
    spinlessWedgeProd (p :: l) = spinlessCreate p (spinlessWedgeProd l) := by
  simp [spinlessWedgeProd]
private theorem spinlessDet_eq_wedgeProd_sort {Nb : ℕ} (s : Finset (Fin Nb)) :
    spinlessDet s = spinlessWedgeProd s.sort := by
  rw [spinlessDet_def, (spinlessBasis Nb).exteriorAlgebra_eq_prod_map_sort, spinlessWedgeProd,
    List.map_map]; rfl
/-- Hermitian inner product on `SpinlessFockSpace Nb` making `spinlessDet` orthonormal. -/
def spinlessInner {Nb : ℕ} (x y : SpinlessFockSpace Nb) : ℂ :=
  ∑ s : Finset (Fin Nb), starRingEnd ℂ (((spinlessBasis Nb).ExteriorAlgebra).repr x s) *
    ((spinlessBasis Nb).ExteriorAlgebra).repr y s
theorem spinlessInner_def {Nb : ℕ} (x y : SpinlessFockSpace Nb) : spinlessInner x y =
    ∑ s : Finset (Fin Nb), starRingEnd ℂ (((spinlessBasis Nb).ExteriorAlgebra).repr x s) *
      ((spinlessBasis Nb).ExteriorAlgebra).repr y s := by rfl
@[simp] theorem spinlessInner_zero_left {Nb : ℕ} (y : SpinlessFockSpace Nb) :
    spinlessInner 0 y = 0 := by simp [spinlessInner_def]
@[simp] theorem spinlessInner_zero_right {Nb : ℕ} (x : SpinlessFockSpace Nb) :
    spinlessInner x 0 = 0 := by simp [spinlessInner_def]
theorem spinlessInner_add_left {Nb : ℕ} (x₁ x₂ y : SpinlessFockSpace Nb) :
    spinlessInner (x₁ + x₂) y = spinlessInner x₁ y + spinlessInner x₂ y := by
  simp [spinlessInner_def, add_mul, Finset.sum_add_distrib]
theorem spinlessInner_add_right {Nb : ℕ} (x y₁ y₂ : SpinlessFockSpace Nb) :
    spinlessInner x (y₁ + y₂) = spinlessInner x y₁ + spinlessInner x y₂ := by
  simp [spinlessInner_def, mul_add, Finset.sum_add_distrib]
theorem spinlessInner_smul_left {Nb : ℕ} (c : ℂ) (x y : SpinlessFockSpace Nb) :
    spinlessInner (c • x) y = starRingEnd ℂ c * spinlessInner x y := by
  simp [spinlessInner_def, Finset.mul_sum, mul_assoc]
theorem spinlessInner_smul_right {Nb : ℕ} (c : ℂ) (x y : SpinlessFockSpace Nb) :
    spinlessInner x (c • y) = c * spinlessInner x y := by
  simp [spinlessInner_def, Finset.mul_sum, mul_left_comm]
theorem spinlessInner_sub_left {Nb : ℕ} (x₁ x₂ y : SpinlessFockSpace Nb) :
    spinlessInner (x₁ - x₂) y = spinlessInner x₁ y - spinlessInner x₂ y := by
  simp [spinlessInner_def, sub_mul, Finset.sum_sub_distrib]
theorem spinlessInner_sub_right {Nb : ℕ} (x y₁ y₂ : SpinlessFockSpace Nb) :
    spinlessInner x (y₁ - y₂) = spinlessInner x y₁ - spinlessInner x y₂ := by
  simp [spinlessInner_def, mul_sub, Finset.sum_sub_distrib]
theorem spinlessInner_sum_right {Nb : ℕ} {ι : Type*} (s : Finset ι) (x : SpinlessFockSpace Nb)
    (f : ι → SpinlessFockSpace Nb) :
    spinlessInner x (∑ i ∈ s, f i) = ∑ i ∈ s, spinlessInner x (f i) := by
  simp [spinlessInner_def, Finset.mul_sum, Finset.sum_comm (s := s)]
theorem spinlessInner_sum_left {Nb : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SpinlessFockSpace Nb)
    (y : SpinlessFockSpace Nb) :
    spinlessInner (∑ i ∈ s, f i) y = ∑ i ∈ s, spinlessInner (f i) y := by
  simp [spinlessInner_def, Finset.sum_mul, Finset.sum_comm (s := s)]
theorem spinlessInner_conj_symm {Nb : ℕ} (x y : SpinlessFockSpace Nb) :
    starRingEnd ℂ (spinlessInner x y) = spinlessInner y x := by
  simp [spinlessInner_def, mul_comm]
@[simp] theorem spinlessInner_spinlessDet {Nb : ℕ} (s t : Finset (Fin Nb)) :
    spinlessInner (spinlessDet s) (spinlessDet t) = if s = t then 1 else 0 := by
  simp [spinlessInner_def, spinlessDet_def, Finsupp.single_apply]
private theorem neg_one_units_smul_complex {Nb : ℕ} (n : ℕ) (x : SpinlessFockSpace Nb) :
    ((-1 : ℤˣ) ^ n) • x = ((-1 : ℂ) ^ n) • x := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]; push_cast; rfl
theorem spinlessCreate_spinlessDet {Nb : ℕ} (p : Fin Nb) (s : Finset (Fin Nb)) :
    spinlessCreate p (spinlessDet s) = if p ∈ s then 0 else
      ((-1 : ℂ) ^ (s.filter (· < p)).card) • spinlessDet (insert p s) := by
  rw [spinlessCreate_apply, spinlessDet_def, TauCeti.ExteriorAlgebra.ι_mul_basis]
  split_ifs <;> [rfl; rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
    neg_one_units_smul_complex, ← spinlessDet_def, Finset.filter_insert,
    ite_eq_right (lt_irrefl p)]]
theorem spinlessAnnihilate_spinlessDet {Nb : ℕ} (p : Fin Nb) (s : Finset (Fin Nb)) :
    spinlessAnnihilate p (spinlessDet s) = if p ∈ s then
      ((-1 : ℂ) ^ (s.filter (· < p)).card) • spinlessDet (s.erase p) else 0 := by
  rw [spinlessAnnihilate_def, spinlessDet_def, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  split_ifs <;> [rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
    neg_one_units_smul_complex, ← spinlessDet_def]; rfl]
theorem spinlessCreate_spinlessAnnihilate_spinlessDet {Nb : ℕ} (p : Fin Nb)
    (s : Finset (Fin Nb)) : spinlessCreate p (spinlessAnnihilate p (spinlessDet s)) =
      if p ∈ s then spinlessDet s else 0 := by
  rw [spinlessCreate_apply, spinlessAnnihilate_def, spinlessDet_def]
  exact TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis (spinlessBasis Nb) p s
/-- Adjointness of creation and annihilation operators. -/
theorem spinlessInner_spinlessCreate_left {Nb : ℕ} (p : Fin Nb) (x y : SpinlessFockSpace Nb) :
    spinlessInner (spinlessCreate p x) y = spinlessInner x (spinlessAnnihilate p y) := by
  let B := (spinlessBasis Nb).ExteriorAlgebra
  have hbasis (s t : Finset (Fin Nb)) : spinlessInner (spinlessCreate p (spinlessDet s))
      (spinlessDet t) = spinlessInner (spinlessDet s)
        (spinlessAnnihilate p (spinlessDet t)) := by
    rw [spinlessCreate_spinlessDet, spinlessAnnihilate_spinlessDet]
    split_ifs with hps hpt hpt <;> simp only [spinlessInner_zero_left, spinlessInner_zero_right,
      spinlessInner_smul_left, spinlessInner_smul_right, spinlessInner_spinlessDet, map_pow,
      map_neg, map_one]
    · simp [show s ≠ t.erase p from fun h ↦ absurd (h ▸ hps) (Finset.notMem_erase p t)]
    · by_cases heq : insert p s = t
      · subst heq; simp [Finset.erase_insert hps, Finset.filter_insert]
      · simp [heq, show s ≠ t.erase p from fun h ↦ heq (by rw [h, Finset.insert_erase hpt])]
    · simp [show insert p s ≠ t from fun h ↦ hpt (h ▸ Finset.mem_insert_self p s)]
  rw [← B.sum_repr x, ← B.sum_repr y]; simp only [map_sum, map_smul, spinlessInner_sum_left,
    spinlessInner_sum_right, spinlessInner_smul_left, spinlessInner_smul_right, B,
    ← spinlessDet_def, hbasis]
theorem spinlessInner_spinlessCreate_right {Nb : ℕ} (p : Fin Nb) (x y : SpinlessFockSpace Nb) :
    spinlessInner x (spinlessCreate p y) = spinlessInner (spinlessAnnihilate p x) y := by
  rw [← spinlessInner_conj_symm, spinlessInner_spinlessCreate_left, spinlessInner_conj_symm]

/-! ### 3. Second-Quantized Spinless Hamiltonian, Slater-Condon Rule, and Intertwining -/
/-- Spinless one-body Hamiltonian `\sum_p \varepsilon_p^0 a_p^\dagger a_p`. -/
def spinlessOneBody {Nb : ℕ} (ε₀ : Fin Nb → ℝ) :
    SpinlessFockSpace Nb →ₗ[ℂ] SpinlessFockSpace Nb :=
  ∑ p, (ε₀ p : ℂ) • (spinlessCreate p ∘ₗ spinlessAnnihilate p)
theorem spinlessOneBody_def {Nb : ℕ} (ε₀ : Fin Nb → ℝ) :
    spinlessOneBody ε₀ = ∑ p, (ε₀ p : ℂ) • (spinlessCreate p ∘ₗ spinlessAnnihilate p) := by rfl
/-- Spinless one-body Hamiltonian `\sum_{p,q} h_{pq} a_p^\dagger a_q` in a general basis. -/
def spinlessOneBodyMatrix {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) :
    SpinlessFockSpace Nb →ₗ[ℂ] SpinlessFockSpace Nb :=
  ∑ p, ∑ q, h p q • (spinlessCreate p ∘ₗ spinlessAnnihilate q)
theorem spinlessOneBodyMatrix_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) :
    spinlessOneBodyMatrix h =
      ∑ p, ∑ q, h p q • (spinlessCreate p ∘ₗ spinlessAnnihilate q) := by rfl
/-- Spinless two-body repulsion `\frac{1}{2} \sum_{\kappa,l,\mu,\nu} (\kappa\mu|l\nu)
a_\kappa^\dagger a_l^\dagger a_\nu a_\mu`. -/
def spinlessTwoBody {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    SpinlessFockSpace Nb →ₗ[ℂ] SpinlessFockSpace Nb :=
  ((1 / 2 : ℝ) : ℂ) • ∑ κ, ∑ l, ∑ μ, ∑ ν, (V κ μ l ν : ℂ) •
    (spinlessCreate κ ∘ₗ spinlessCreate l ∘ₗ spinlessAnnihilate ν ∘ₗ spinlessAnnihilate μ)
theorem spinlessTwoBody_def {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    spinlessTwoBody V = ((1 / 2 : ℝ) : ℂ) • ∑ κ, ∑ l, ∑ μ, ∑ ν, (V κ μ l ν : ℂ) •
      (spinlessCreate κ ∘ₗ spinlessCreate l ∘ₗ
        spinlessAnnihilate ν ∘ₗ spinlessAnnihilate μ) := by rfl
/-- Spinless electronic Hamiltonian `\widehat{H}_\eta = \widehat{h} + \eta \widehat{V}`. -/
def spinlessHamiltonian {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) (η : ℝ) :
    SpinlessFockSpace Nb →ₗ[ℂ] SpinlessFockSpace Nb :=
  spinlessOneBody ε₀ + (η : ℂ) • spinlessTwoBody V
theorem spinlessHamiltonian_def {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) :
    spinlessHamiltonian ε₀ V η = spinlessOneBody ε₀ + (η : ℂ) • spinlessTwoBody V := by rfl
/-- Spinless electronic Hamiltonian `\widehat{H}_\eta` in a general orbital basis. -/
def spinlessGeneralHamiltonian {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) : SpinlessFockSpace Nb →ₗ[ℂ] SpinlessFockSpace Nb :=
  spinlessOneBodyMatrix h + (η : ℂ) • spinlessTwoBody V
theorem spinlessGeneralHamiltonian_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) : spinlessGeneralHamiltonian h V η =
      spinlessOneBodyMatrix h + (η : ℂ) • spinlessTwoBody V := by rfl
@[simp] theorem spinlessOneBodyMatrix_diagonal {Nb : ℕ} (ε₀ : Fin Nb → ℝ) :
    spinlessOneBodyMatrix (Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) = spinlessOneBody ε₀ := by
  simp [spinlessOneBodyMatrix_def, spinlessOneBody_def, Matrix.diagonal_apply]
@[simp] theorem spinlessGeneralHamiltonian_diagonal {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) : spinlessGeneralHamiltonian
      (Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) V η = spinlessHamiltonian ε₀ V η := by
  simp [spinlessGeneralHamiltonian_def, spinlessHamiltonian_def]
theorem spinlessOneBody_spinlessDet {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (s : Finset (Fin Nb)) :
    spinlessOneBody ε₀ (spinlessDet s) = (∑ p ∈ s, (ε₀ p : ℂ)) • spinlessDet s := by
  simp only [spinlessOneBody_def, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, spinlessCreate_spinlessAnnihilate_spinlessDet, smul_ite, smul_zero,
    ← Finset.sum_smul, Finset.sum_ite_mem, Finset.univ_inter]
theorem spinlessInner_spinlessOneBody_left {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (x y : SpinlessFockSpace Nb) :
    spinlessInner (spinlessOneBody ε₀ x) y = spinlessInner x (spinlessOneBody ε₀ y) := by
  simp only [spinlessOneBody_def, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, spinlessInner_sum_left, spinlessInner_sum_right,
    spinlessInner_smul_left, spinlessInner_smul_right, Complex.conj_ofReal,
    spinlessInner_spinlessCreate_left, spinlessInner_spinlessCreate_right]
theorem spinlessInner_spinlessTwoBody_left {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (x y : SpinlessFockSpace Nb) :
    spinlessInner (spinlessTwoBody V x) y = spinlessInner x (spinlessTwoBody V y) := by
  simp only [spinlessTwoBody_def, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, spinlessInner_smul_left, spinlessInner_smul_right,
    spinlessInner_sum_left, spinlessInner_sum_right, Complex.conj_ofReal,
    spinlessInner_spinlessCreate_left, spinlessInner_spinlessCreate_right]
  refine congrArg (((1 / 2 : ℝ) : ℂ) * ·) ?_
  rw [sum4_swap_pairs]
  exact sum4_congr fun μ ν κ l ↦ by rw [V.symm_left μ κ ν l, V.symm_right κ μ ν l]
theorem spinlessInner_spinlessHamiltonian_self {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (x y : SpinlessFockSpace Nb) :
    spinlessInner (spinlessHamiltonian ε₀ V η x) y =
      spinlessInner x (spinlessHamiltonian ε₀ V η y) := by
  simp only [spinlessHamiltonian_def, LinearMap.add_apply, LinearMap.smul_apply,
    spinlessInner_add_left, spinlessInner_add_right, spinlessInner_smul_left,
    spinlessInner_smul_right, Complex.conj_ofReal, spinlessInner_spinlessOneBody_left,
    spinlessInner_spinlessTwoBody_left]
private theorem spinlessAnnihilate_two_det {Nb : ℕ} (a b : Fin Nb) (s : Finset (Fin Nb)) :
    spinlessAnnihilate b (spinlessAnnihilate a (spinlessDet s)) = if a ∈ s ∧ b ∈ s ∧ a ≠ b then
      ((-1 : ℂ) ^ ((s.filter (· < a)).card + ((s.erase a).filter (· < b)).card)) •
        spinlessDet ((s.erase a).erase b) else 0 := by
  rw [spinlessAnnihilate_spinlessDet]; by_cases ha : a ∈ s
  · rw [ite_eq_left ha, map_smul, spinlessAnnihilate_spinlessDet]; by_cases hb : b ∈ s.erase a
    · have hba := Finset.mem_erase.mp hb
      rw [ite_eq_left hb, ite_eq_left ⟨ha, hba.2, hba.1.symm⟩, smul_smul, ← pow_add, add_comm]
    · rw [ite_eq_right hb, smul_zero,
        ite_eq_right fun ⟨_, h2, h3⟩ ↦ hb (Finset.mem_erase.mpr ⟨h3.symm, h2⟩)]
  · rw [ite_eq_right ha, map_zero, ite_eq_right fun ⟨h1, _⟩ ↦ ha h1]
private theorem spinlessTwoBody_diag_term {Nb : ℕ} (s : Finset (Fin Nb)) (κ l μ ν : Fin Nb) :
    spinlessInner (spinlessDet s) (spinlessCreate κ (spinlessCreate l
        (spinlessAnnihilate ν (spinlessAnnihilate μ (spinlessDet s))))) =
      if κ ∈ s ∧ l ∈ s ∧ κ ≠ l then
        (if κ = μ ∧ l = ν then (1 : ℂ) else 0) - (if κ = ν ∧ l = μ then 1 else 0) else 0 := by
  rw [spinlessInner_spinlessCreate_right, spinlessInner_spinlessCreate_right]
  by_cases hkl : κ ∈ s ∧ l ∈ s ∧ κ ≠ l
  · have hself (a b : Fin Nb) (hab : a ∈ s ∧ b ∈ s ∧ a ≠ b) : spinlessInner
        (spinlessAnnihilate b (spinlessAnnihilate a (spinlessDet s)))
        (spinlessAnnihilate b (spinlessAnnihilate a (spinlessDet s))) = 1 := by
      simp [spinlessAnnihilate_two_det, hab, spinlessInner_smul_left,
        spinlessInner_smul_right, ← pow_add, ← two_mul, pow_mul]
    rw [ite_eq_left hkl]; by_cases h1 : κ = μ ∧ l = ν
    · rcases h1 with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun ⟨h, _⟩ ↦ hkl.2.2 h), sub_zero]
      exact hself κ l hkl
    · rw [ite_eq_right h1]; by_cases h2 : κ = ν ∧ l = μ
      · rcases h2 with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩, zero_sub, eq_neg_of_add_eq_zero_left
          (spinlessAnnihilate_anticomm l κ (spinlessDet s)), ← neg_one_smul ℂ,
          spinlessInner_smul_left, hself l κ ⟨hkl.2.1, hkl.1, hkl.2.2.symm⟩]; simp
      · rw [ite_eq_right h2, sub_zero, spinlessAnnihilate_two_det, ite_eq_left hkl,
          spinlessAnnihilate_two_det]; split_ifs with hμν
        · have hne : (s.erase κ).erase l ≠ (s.erase μ).erase ν := fun heq ↦ by
            have hk : κ ∉ (s.erase μ).erase ν := heq ▸ by simp
            have hl : l ∉ (s.erase μ).erase ν := heq ▸ by simp
            simp only [Finset.mem_erase, hkl.1, hkl.2.1, not_and] at hk hl
            by_cases hκν : κ = ν <;> by_cases hlμ : l = μ <;> simp_all
          simp [spinlessInner_smul_left, spinlessInner_smul_right, hne]
        · simp
  · simp [ite_eq_right hkl, spinlessAnnihilate_two_det]
/-- Spinless Slater-Condon diagonal matrix element of `\widehat{V}`. -/
theorem spinlessInner_spinlessDet_twoBody_self {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (s : Finset (Fin Nb)) : spinlessInner (spinlessDet s) (spinlessTwoBody V (spinlessDet s)) =
      ((1 / 2 : ℝ) : ℂ) * ∑ μ ∈ s, ∑ ν ∈ s, (V.antisym μ μ ν ν : ℂ) := by
  rw [spinlessTwoBody_def, LinearMap.smul_apply, spinlessInner_smul_right]; congr 1
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    spinlessInner_sum_right, spinlessInner_smul_right, spinlessTwoBody_diag_term]
  have hsum (κ l a b : Fin Nb) : (∑ μ, ∑ ν, (V κ μ l ν : ℂ) *
      if a = μ ∧ b = ν then 1 else 0) = (V κ a l b : ℂ) := by
    rw [Finset.sum_eq_single a (fun μ _ hμ ↦ Finset.sum_eq_zero fun ν _ ↦ by simp [hμ.symm])
      (by simp), Finset.sum_eq_single b (fun ν _ hν ↦ by simp [hν.symm]) (by simp)]; simp
  have hA (κ l : Fin Nb) : (∑ μ : Fin Nb, ∑ ν : Fin Nb, (V κ μ l ν : ℂ) *
      if κ ∈ s ∧ l ∈ s ∧ κ ≠ l then (if κ = μ ∧ l = ν then (1 : ℂ) else 0) -
        (if κ = ν ∧ l = μ then 1 else 0) else 0) =
      if κ ∈ s ∧ l ∈ s then (V.antisym κ κ l l : ℂ) else 0 := by
    by_cases hkl : κ ∈ s ∧ l ∈ s
    · rw [ite_eq_left hkl]; by_cases hne : κ ≠ l
      · have hmem : κ ∈ s ∧ l ∈ s ∧ κ ≠ l := ⟨hkl.1, hkl.2, hne⟩
        simp_rw [ite_eq_left hmem, mul_sub, Finset.sum_sub_distrib, hsum]
        rw [show (∑ μ, ∑ ν, (V κ μ l ν : ℂ) * if κ = ν ∧ l = μ then 1 else 0) = (V κ l l κ : ℂ)
          by simpa [and_comm] using hsum κ l l κ]; simp [TwoElectronIntegrals.antisym_apply]
      · obtain rfl := not_not.mp hne; simp
    · rw [ite_eq_right hkl]; have hno : ¬(κ ∈ s ∧ l ∈ s ∧ κ ≠ l) := fun h ↦ hkl ⟨h.1, h.2.1⟩
      simp_rw [ite_eq_right hno, mul_zero, Finset.sum_const_zero]
  simp_rw [hA]; simp [ite_and, Finset.sum_ite_mem]
/-- Lift of a real orbital transformation matrix `\Phi` to `SpinlessFockSpace Nb`. -/
def spinlessOrbitalTransform {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) :
    SpinlessFockSpace Nb →ₗ[ℂ] SpinlessFockSpace Nb := ExteriorAlgebra.map
  ((spinlessBasis Nb).constr ℂ fun p ↦ ∑ κ, (Φ κ p : ℂ) • spinlessBasis Nb κ)
theorem spinlessOrbitalTransform_def {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) :
    spinlessOrbitalTransform Φ = ExteriorAlgebra.map ((spinlessBasis Nb).constr ℂ fun p ↦
      ∑ κ, (Φ κ p : ℂ) • spinlessBasis Nb κ) := by rfl
private def orbitalLin {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) :
    (Fin Nb → ℂ) →ₗ[ℂ] (Fin Nb → ℂ) :=
  (spinlessBasis Nb).constr ℂ fun p ↦ ∑ κ, (Φ κ p : ℂ) • spinlessBasis Nb κ
private theorem orbitalLin_basis {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) (p : Fin Nb) :
    orbitalLin Φ (spinlessBasis Nb p) = ∑ κ, (Φ κ p : ℂ) • spinlessBasis Nb κ := by
  simp [orbitalLin]
private theorem spinlessOrbitalTransform_one_vec {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) :
    spinlessOrbitalTransform Φ 1 = 1 := map_one (ExteriorAlgebra.map (orbitalLin Φ))
theorem spinlessOrbitalTransform_comp {Nb : ℕ} (Φ₁ Φ₂ : Matrix (Fin Nb) (Fin Nb) ℝ) :
    spinlessOrbitalTransform Φ₁ ∘ₗ spinlessOrbitalTransform Φ₂ =
      spinlessOrbitalTransform (Φ₁ * Φ₂) := by
  have hf : (orbitalLin Φ₁).comp (orbitalLin Φ₂) = orbitalLin (Φ₁ * Φ₂) := by
    refine (spinlessBasis Nb).ext fun p ↦ ?_
    simp only [LinearMap.comp_apply, orbitalLin_basis, map_sum, map_smul, Finset.smul_sum,
      smul_smul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [← Finset.sum_smul, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine LinearMap.ext fun x ↦ ?_
  change (ExteriorAlgebra.map (orbitalLin Φ₁)) ((ExteriorAlgebra.map (orbitalLin Φ₂)) x) = _
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hf]; rfl
theorem spinlessOrbitalTransform_one {Nb : ℕ} :
    spinlessOrbitalTransform (1 : Matrix (Fin Nb) (Fin Nb) ℝ) = LinearMap.id := by
  have hf : orbitalLin (1 : Matrix (Fin Nb) (Fin Nb) ℝ) = LinearMap.id :=
    (spinlessBasis Nb).ext fun p ↦ by simp [orbitalLin_basis, Matrix.one_apply]
  refine LinearMap.ext fun x ↦ ?_; change ExteriorAlgebra.map (orbitalLin 1) x = x
  rw [hf, ExteriorAlgebra.map_id, AlgHom.id_apply]
private theorem spinlessOrbitalTransform_create {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ)
    (p : Fin Nb) (x : SpinlessFockSpace Nb) :
    spinlessOrbitalTransform Φ (spinlessCreate p x) =
      ∑ κ : Fin Nb, (Φ κ p : ℂ) • spinlessCreate κ (spinlessOrbitalTransform Φ x) := by
  change ExteriorAlgebra.map (orbitalLin Φ) (ExteriorAlgebra.ι ℂ (spinlessBasis Nb p) * x) = _
  rw [map_mul, ExteriorAlgebra.map_apply_ι, orbitalLin_basis, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun κ _ ↦ by rw [map_smul, smul_mul_assoc]; rfl
private theorem spinlessAnnihilate_orbitalTransform {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ)
    (μ : Fin Nb) (x : SpinlessFockSpace Nb) :
    spinlessAnnihilate μ (spinlessOrbitalTransform Φ x) =
      ∑ q : Fin Nb, (Φ μ q : ℂ) • spinlessOrbitalTransform Φ (spinlessAnnihilate q x) := by
  have hd : ((spinlessBasis Nb).coord μ).comp (orbitalLin Φ) =
      ∑ q : Fin Nb, (Φ μ q : ℂ) • (spinlessBasis Nb).coord q :=
    (spinlessBasis Nb).ext fun r ↦ by simp [orbitalLin_basis, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, mul_one, Finset.sum_ite_eq, eq_comm]
  change CliffordAlgebra.contractLeft ((spinlessBasis Nb).coord μ)
      (ExteriorAlgebra.map (orbitalLin Φ) x) =
    ∑ q, (Φ μ q : ℂ) • ExteriorAlgebra.map (orbitalLin Φ) (spinlessAnnihilate q x)
  rw [ExteriorAlgebra.contractLeft_map (orbitalLin Φ) ((spinlessBasis Nb).coord μ) x, hd, map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, spinlessAnnihilate_def]
private theorem spinlessInner_orbitalTransform_left {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ)
    (x y : SpinlessFockSpace Nb) : spinlessInner (spinlessOrbitalTransform Φ x) y =
      spinlessInner x (spinlessOrbitalTransform Φᵀ y) := by
  let B := (spinlessBasis Nb).ExteriorAlgebra
  have hc0 (r : Fin Nb) (w : SpinlessFockSpace Nb) :
      spinlessInner (1 : SpinlessFockSpace Nb) (spinlessCreate r w) = 0 := by
    rw [show (1 : SpinlessFockSpace Nb) = spinlessDet ∅ by
      rw [spinlessDet_eq_wedgeProd_sort]; simp [spinlessWedgeProd],
      spinlessInner_spinlessCreate_right, spinlessAnnihilate_spinlessDet]; simp
  have hempty (z : SpinlessFockSpace Nb) :
      spinlessInner (1 : SpinlessFockSpace Nb) (spinlessOrbitalTransform Φᵀ z) =
        spinlessInner 1 z := by
    rw [← B.sum_repr z]; simp only [map_sum, map_smul, spinlessInner_sum_right,
      spinlessInner_smul_right, B, ← spinlessDet_def]
    refine Finset.sum_congr rfl fun t _ ↦ congrArg _ ?_
    rw [spinlessDet_eq_wedgeProd_sort]; cases t.sort with
    | nil => simp [spinlessWedgeProd, spinlessOrbitalTransform_one_vec]
    | cons p l =>
      rw [spinlessWedgeProd_cons, spinlessOrbitalTransform_create, spinlessInner_sum_right, hc0]
      simp only [spinlessInner_smul_right, hc0, mul_zero, Finset.sum_const_zero]
  have hlist : ∀ l : List (Fin Nb), ∀ w : SpinlessFockSpace Nb,
      spinlessInner (spinlessOrbitalTransform Φ (spinlessWedgeProd l)) w =
        spinlessInner (spinlessWedgeProd l) (spinlessOrbitalTransform Φᵀ w) := fun l ↦ by
    induction l with
    | nil => intro w; simp [spinlessWedgeProd, spinlessOrbitalTransform_one_vec, hempty]
    | cons p l ih =>
      intro w; rw [spinlessWedgeProd_cons, spinlessOrbitalTransform_create,
        spinlessInner_sum_left, spinlessInner_spinlessCreate_left,
        spinlessAnnihilate_orbitalTransform, spinlessInner_sum_right]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [spinlessInner_smul_left, Complex.conj_ofReal, spinlessInner_spinlessCreate_left,
          ih, Matrix.transpose_apply, spinlessInner_smul_right]
  rw [← B.sum_repr x]; simp only [map_sum, map_smul, spinlessInner_sum_left,
    spinlessInner_smul_left, B, ← spinlessDet_def]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
  rw [spinlessDet_eq_wedgeProd_sort]; exact hlist _ y
theorem spinlessInner_spinlessOrbitalTransform {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ)
    (hOrth : Φ * Φᵀ = 1) (x y : SpinlessFockSpace Nb) :
    spinlessInner (spinlessOrbitalTransform Φ x) (spinlessOrbitalTransform Φ y) =
      spinlessInner x y := by
  rw [spinlessInner_orbitalTransform_left, ← LinearMap.comp_apply,
    spinlessOrbitalTransform_comp, mul_eq_one_comm.mp hOrth, spinlessOrbitalTransform_one,
    LinearMap.id_apply]
private theorem spinlessCreate_orbitalTransform {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ)
    (hOrth : Φ * Φᵀ = 1) (κ : Fin Nb) (x : SpinlessFockSpace Nb) :
    spinlessCreate κ (spinlessOrbitalTransform Φ x) =
      ∑ p : Fin Nb, (Φ κ p : ℂ) • spinlessOrbitalTransform Φ (spinlessCreate p x) := by
  have hdot (μ : Fin Nb) : (∑ p, (Φ κ p : ℂ) * (Φ μ p : ℂ)) = if κ = μ then 1 else 0 := by
    have hab := congrArg (Complex.ofReal : ℝ → ℂ) (congrFun (congrFun hOrth κ) μ)
    rw [Matrix.mul_apply, Complex.ofReal_sum] at hab
    by_cases h : κ = μ <;> simp_all [Matrix.one_apply, Matrix.transpose_apply]
  simp_rw [spinlessOrbitalTransform_create, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul, hdot]; simp
private theorem spinlessFourOp_orbitalTransform {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ)
    (hOrth : Φ * Φᵀ = 1) (κ l μ ν : Fin Nb) (x : SpinlessFockSpace Nb) :
    spinlessCreate κ (spinlessCreate l (spinlessAnnihilate ν (spinlessAnnihilate μ
        (spinlessOrbitalTransform Φ x)))) = ∑ p, ∑ r, ∑ q, ∑ s,
      ((Φ κ p * Φ μ q * Φ l r * Φ ν s : ℝ) : ℂ) • spinlessOrbitalTransform Φ
        (spinlessCreate p (spinlessCreate r
          (spinlessAnnihilate s (spinlessAnnihilate q x)))) := by
  simp only [spinlessAnnihilate_orbitalTransform, map_sum, map_smul,
    spinlessCreate_orbitalTransform Φ hOrth, Finset.smul_sum, smul_smul]
  rw [sum4_swap_pairs, Finset.sum_comm]
  exact sum4_congr fun p r q s ↦ by congr 1; simp only [Complex.ofReal_mul]; ring
private theorem sum8_transform_spinless {Nb : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (V : TwoElectronIntegrals Nb) (Φ : Matrix (Fin Nb) (Fin Nb) ℝ)
    (G : Fin Nb → Fin Nb → Fin Nb → Fin Nb → M) :
    (∑ κ, ∑ l, ∑ μ, ∑ ν, ∑ p, ∑ r, ∑ q, ∑ s,
      ((V κ μ l ν * Φ κ p * Φ μ q * Φ l r * Φ ν s : ℝ) : ℂ) • G p q r s) =
      ∑ p, ∑ r, ∑ q, ∑ s, (V.transform Φ p q r s : ℂ) • G p q r s := by
  let T (κ l μ ν p r q s) : M :=
    ((V κ μ l ν * Φ κ p * Φ μ q * Φ l r * Φ ν s : ℝ) : ℂ) • G p q r s
  have h1 : (∑ κ, ∑ l, ∑ μ, ∑ ν, ∑ p, ∑ r, ∑ q, ∑ s, T κ l μ ν p r q s) =
      ∑ p, ∑ r, ∑ κ, ∑ l, ∑ μ, ∑ ν, ∑ q, ∑ s, T κ l μ ν p r q s :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum4_swap_pairs _).trans
      (sum4_swap_pairs _)
  rw [h1, sum4_congr fun _ _ _ _ ↦ sum4_swap_pairs _,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum4_swap_pairs _]
  refine sum4_congr fun _ _ _ _ ↦ ?_; dsimp [T]; simp_rw [← Finset.sum_smul]; congr 1
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  simp only [TwoElectronIntegrals.transform_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  exact sum4_congr fun _ _ _ _ ↦ by ring
/-- Intertwining of `spinlessGeneralHamiltonian h V η` and
`spinlessHamiltonian ε₀ (V.transform Φ) η` under an orthogonal eigenbasis `\Phi`. -/
theorem spinlessGeneralHamiltonian_comp_orbitalTransform {Nb : ℕ}
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) (ε₀ : Fin Nb → ℝ) (η : ℝ) (hOrth : Φ * Φᵀ = 1)
    (hDiag : (Φᵀ.map Complex.ofReal) * h * (Φ.map Complex.ofReal) =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    spinlessGeneralHamiltonian h V η ∘ₗ spinlessOrbitalTransform Φ =
      spinlessOrbitalTransform Φ ∘ₗ spinlessHamiltonian ε₀ (V.transform Φ) η := by
  have hOne : spinlessOneBodyMatrix h ∘ₗ spinlessOrbitalTransform Φ =
      spinlessOrbitalTransform Φ ∘ₗ spinlessOneBody ε₀ := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, spinlessOneBodyMatrix_def, LinearMap.sum_apply,
      LinearMap.smul_apply, spinlessAnnihilate_orbitalTransform, map_sum, map_smul,
      spinlessCreate_orbitalTransform Φ hOrth, Finset.smul_sum, smul_smul, spinlessOneBody_def]
    have hEntry (p q : Fin Nb) : (∑ κ, ∑ l, h κ l * ((Φ l q : ℂ) * (Φ κ p : ℂ))) =
        if p = q then (ε₀ p : ℂ) else 0 := by
      have hd := congrFun (congrFun hDiag p) q
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Finset.sum_mul,
        Matrix.diagonal_apply] at hd
      rw [← hd, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [sum4_swap_pairs, Finset.sum_comm]; simp_rw [← Finset.sum_smul, hEntry]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p (fun _ _ hq ↦ by simp [hq.symm]) (by simp)]; simp
  have hTwo : spinlessTwoBody V ∘ₗ spinlessOrbitalTransform Φ =
      spinlessOrbitalTransform Φ ∘ₗ spinlessTwoBody (V.transform Φ) := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, spinlessTwoBody_def, spinlessTwoBody_def,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul]; congr 1
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
    simp_rw [spinlessFourOp_orbitalTransform Φ hOrth, Finset.smul_sum, smul_smul,
      ← Complex.ofReal_mul, ← mul_assoc]
    exact sum8_transform_spinless V Φ fun p q r s ↦ spinlessOrbitalTransform Φ
      (spinlessCreate p (spinlessCreate r (spinlessAnnihilate s (spinlessAnnihilate q x))))
  rw [spinlessGeneralHamiltonian_def, spinlessHamiltonian_def, LinearMap.add_comp,
    LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul, hOne, hTwo]

/-! ### 4. `N`-Electron Spinless FCI Subspace, Matrix Carrier, and Eigenvector Bridge -/
/-- `N`-electron spinless Slater configuration in `Nb` orbitals. -/
abbrev SpinlessConfig (N Nb : ℕ) : Type := { s : Finset (Fin Nb) // s.card = N }
theorem card_spinlessConfig (N Nb : ℕ) : Fintype.card (SpinlessConfig N Nb) = Nb.choose N := by
  let e : SpinlessConfig N Nb ≃ (Finset.univ : Finset (Fin Nb)).powersetCard N :=
    Equiv.subtypeEquivRight fun S ↦ by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
/-- Canonical equivalence indexing `N`-electron spinless configurations. -/
def spinlessConfigEquiv (N Nb : ℕ) :
    SpinlessConfig N Nb ≃ Fin (Fintype.card (SpinlessConfig N Nb)) :=
  Fintype.equivFin (SpinlessConfig N Nb)
theorem spinlessConfigEquiv_def (N Nb : ℕ) :
    spinlessConfigEquiv N Nb = Fintype.equivFin (SpinlessConfig N Nb) := by rfl
/-- Non-interacting `N`-electron ground configuration `{0, ..., N - 1}`. -/
def spinlessGroundConfig {N Nb : ℕ} (hNb : N ≤ Nb) : SpinlessConfig N Nb :=
  ⟨occBelow N Nb, card_occBelow hNb⟩
theorem spinlessGroundConfig_def {N Nb : ℕ} (hNb : N ≤ Nb) :
    spinlessGroundConfig hNb = ⟨occBelow N Nb, card_occBelow hNb⟩ := by rfl
/-- Orthonormal Slater-determinant basis of the `N`-electron spinless FCI sector. -/
def spinlessFciBasis (N Nb : ℕ) (i : Fin (Fintype.card (SpinlessConfig N Nb))) :
    SpinlessFockSpace Nb := spinlessDet ((spinlessConfigEquiv N Nb).symm i).1
theorem spinlessFciBasis_def (N Nb : ℕ) (i : Fin (Fintype.card (SpinlessConfig N Nb))) :
    spinlessFciBasis N Nb i = spinlessDet ((spinlessConfigEquiv N Nb).symm i).1 := by rfl
@[simp] theorem spinlessFciBasis_apply (N Nb : ℕ) (c : SpinlessConfig N Nb) :
    spinlessFciBasis N Nb (spinlessConfigEquiv N Nb c) = spinlessDet c.1 := by
  simp [spinlessFciBasis_def]
@[simp] theorem spinlessInner_spinlessFciBasis {N Nb : ℕ}
    (i j : Fin (Fintype.card (SpinlessConfig N Nb))) :
    spinlessInner (spinlessFciBasis N Nb i) (spinlessFciBasis N Nb j) =
      if i = j then 1 else 0 := by simp [spinlessFciBasis_def, Subtype.coe_inj]
/-- `N`-electron spinless FCI subspace spanned by `spinlessFciBasis N Nb`. -/
def spinlessSubspace (N Nb : ℕ) : Submodule ℂ (SpinlessFockSpace Nb) :=
  Submodule.span ℂ (Set.range (spinlessFciBasis N Nb))
theorem spinlessSubspace_def (N Nb : ℕ) :
    spinlessSubspace N Nb = Submodule.span ℂ (Set.range (spinlessFciBasis N Nb)) := by rfl
private theorem map_mem_spinlessSubspace {N Nb : ℕ}
    (T : SpinlessFockSpace Nb →ₗ[ℂ] SpinlessFockSpace Nb)
    (hT : ∀ i, T (spinlessFciBasis N Nb i) ∈ spinlessSubspace N Nb)
    {x : SpinlessFockSpace Nb} (hx : x ∈ spinlessSubspace N Nb) : T x ∈ spinlessSubspace N Nb :=
  (Submodule.span_le (p := (spinlessSubspace N Nb).comap T)).mpr (Set.range_subset_iff.mpr hT) hx
private theorem spinlessDet_mem_spinlessSubspace {N Nb : ℕ} {s : Finset (Fin Nb)}
    (hs : s.card = N) : spinlessDet s ∈ spinlessSubspace N Nb := by
  rw [spinlessSubspace_def]
  exact Submodule.subset_span ⟨spinlessConfigEquiv N Nb ⟨s, hs⟩, spinlessFciBasis_apply N Nb _⟩
private theorem fourOp_spinlessDet_mem_span {N Nb : ℕ} (κ l μ ν : Fin Nb)
    {s : Finset (Fin Nb)} (hs : s.card = N) : spinlessCreate κ (spinlessCreate l
      (spinlessAnnihilate ν (spinlessAnnihilate μ (spinlessDet s)))) ∈
        spinlessSubspace N Nb := by
  rw [spinlessAnnihilate_two_det]
  split_ifs with h12
  · rw [map_smul, map_smul, spinlessCreate_spinlessDet]
    split_ifs with h3
    · simp
    · rw [map_smul, spinlessCreate_spinlessDet]
      split_ifs with h4
      · simp
      · have h2 : ν ∈ s.erase μ := Finset.mem_erase.mpr ⟨h12.2.2.symm, h12.2.1⟩
        have hc4 : (insert κ (insert l ((s.erase μ).erase ν))).card = N := by
          rw [Finset.card_insert_of_notMem h4, Finset.card_insert_of_notMem h3]
          have := Finset.card_erase_add_one h12.1; have := Finset.card_erase_add_one h2; omega
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (spinlessDet_mem_spinlessSubspace hc4)))
  · simp
/-- `\widehat{V}` preserves `spinlessSubspace N Nb`. -/
theorem spinlessTwoBody_mem_spinlessSubspace {N Nb : ℕ} (V : TwoElectronIntegrals Nb)
    {x : SpinlessFockSpace Nb} (hx : x ∈ spinlessSubspace N Nb) :
    spinlessTwoBody V x ∈ spinlessSubspace N Nb := by
  refine map_mem_spinlessSubspace _ (fun i ↦ ?_) hx
  simp only [spinlessTwoBody_def, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, spinlessFciBasis_def]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun κ _ ↦ Submodule.sum_mem _ fun l _ ↦
    Submodule.sum_mem _ fun μ _ ↦ Submodule.sum_mem _ fun ν _ ↦ Submodule.smul_mem _ _
      (fourOp_spinlessDet_mem_span κ l μ ν ((spinlessConfigEquiv N Nb).symm i).2))
/-- `\widehat{H}_\eta` preserves `spinlessSubspace N Nb`. -/
theorem spinlessHamiltonian_mem_spinlessSubspace {N Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) {x : SpinlessFockSpace Nb}
    (hx : x ∈ spinlessSubspace N Nb) :
    spinlessHamiltonian ε₀ V η x ∈ spinlessSubspace N Nb := by
  rw [spinlessHamiltonian_def, LinearMap.add_apply, LinearMap.smul_apply]
  refine Submodule.add_mem _ (map_mem_spinlessSubspace _ (fun i ↦ ?_) hx)
    (Submodule.smul_mem _ _ (spinlessTwoBody_mem_spinlessSubspace V hx))
  rw [spinlessFciBasis_def, spinlessOneBody_spinlessDet, spinlessSubspace_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
/-- Lift a coefficient vector in `EuclideanSpace ℂ (Fin (Fintype.card (SpinlessConfig N Nb)))` to
`SpinlessFockSpace Nb`. -/
def spinlessFciLift (N Nb : ℕ)
    (v : EuclideanSpace ℂ (Fin (Fintype.card (SpinlessConfig N Nb)))) : SpinlessFockSpace Nb :=
  ∑ i, v.ofLp i • spinlessFciBasis N Nb i
theorem spinlessFciLift_def (N Nb : ℕ)
    (v : EuclideanSpace ℂ (Fin (Fintype.card (SpinlessConfig N Nb)))) :
    spinlessFciLift N Nb v = ∑ i, v.ofLp i • spinlessFciBasis N Nb i := by rfl
@[simp] theorem spinlessFciLift_single (N Nb : ℕ) (i : Fin (Fintype.card (SpinlessConfig N Nb))) :
    spinlessFciLift N Nb (EuclideanSpace.single i 1) = spinlessFciBasis N Nb i := by
  rw [spinlessFciLift_def, Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj]) (by simp)]; simp
theorem spinlessInner_spinlessFciLift (N Nb : ℕ)
    (v : EuclideanSpace ℂ (Fin (Fintype.card (SpinlessConfig N Nb)))) :
    spinlessInner (spinlessFciLift N Nb v) (spinlessFciLift N Nb v) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [spinlessFciLift_def, spinlessInner_sum_left]
  simp_rw [spinlessInner_sum_right, spinlessInner_smul_left, spinlessInner_smul_right,
    spinlessInner_spinlessFciBasis]
  have hrow (i : Fin (Fintype.card (SpinlessConfig N Nb))) :
      (∑ j, starRingEnd ℂ (v.ofLp i) * (v.ofLp j * if i = j then 1 else 0)) =
        ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj.symm]) (by simp)]
    simp only [ite_true, mul_one]; rw [← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
  simp_rw [hrow, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq]
/-- `N`-electron spinless FCI Hamiltonian matrix in the `spinlessFciBasis` basis. -/
def spinlessFciMatrix (N : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) (η : ℝ) :
    Matrix (Fin (Fintype.card (SpinlessConfig N Nb)))
      (Fin (Fintype.card (SpinlessConfig N Nb))) ℂ :=
  Matrix.of fun i j ↦
    spinlessInner (spinlessFciBasis N Nb i) (spinlessHamiltonian ε₀ V η (spinlessFciBasis N Nb j))
theorem spinlessFciMatrix_def (N : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) : spinlessFciMatrix N ε₀ V η = Matrix.of fun i j ↦
      spinlessInner (spinlessFciBasis N Nb i)
        (spinlessHamiltonian ε₀ V η (spinlessFciBasis N Nb j)) := by rfl
@[simp] theorem spinlessFciMatrix_apply (N : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (i j : Fin (Fintype.card (SpinlessConfig N Nb))) :
    spinlessFciMatrix N ε₀ V η i j = spinlessInner (spinlessFciBasis N Nb i)
      (spinlessHamiltonian ε₀ V η (spinlessFciBasis N Nb j)) := by rfl
theorem spinlessFciMatrix_isHermitian (N : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) : (spinlessFciMatrix N ε₀ V η).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, spinlessFciMatrix_apply, RCLike.star_def]
  rw [spinlessInner_conj_symm, spinlessInner_spinlessHamiltonian_self]
private theorem spinlessFciMatrix_eq_affine (N : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) : spinlessFciMatrix N ε₀ V = fun η : ℝ ↦
      (Matrix.of fun i j ↦ spinlessInner (spinlessFciBasis N Nb i)
        (spinlessOneBody ε₀ (spinlessFciBasis N Nb j))) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.of fun i j ↦ spinlessInner
        (spinlessFciBasis N Nb i) (spinlessTwoBody V (spinlessFciBasis N Nb j)))) η := by
  ext η i j
  rw [Matrix.add_apply, spinlessFciMatrix_apply, Matrix.of_apply, spinlessHamiltonian_def,
    LinearMap.add_apply, LinearMap.smul_apply, spinlessInner_add_right, spinlessInner_smul_right]
  simp [Complex.real_smul]
theorem analyticAt_spinlessFciMatrix (N : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) : AnalyticAt ℝ (spinlessFciMatrix N ε₀ V) 0 := by
  rw [spinlessFciMatrix_eq_affine]
  exact analyticAt_const.add (((ContinuousLinearMap.id ℝ ℝ).smulRight _).analyticAt (0 : ℝ))
theorem hasDerivAt_spinlessFciMatrix (N : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) : HasDerivAt (spinlessFciMatrix N ε₀ V)
      (Matrix.of fun i j ↦ spinlessInner (spinlessFciBasis N Nb i)
        (spinlessTwoBody V (spinlessFciBasis N Nb j))) 0 := by
  let M₁ := Matrix.of fun i j ↦
    spinlessInner (spinlessFciBasis N Nb i) (spinlessTwoBody V (spinlessFciBasis N Nb j))
  have h1 : ((ContinuousLinearMap.id ℝ ℝ).smulRight M₁) 1 = M₁ := by simp
  have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight M₁).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (hasDerivAt_id (0 : ℝ))
  change HasDerivAt ((ContinuousLinearMap.id ℝ ℝ).smulRight M₁)
    (((ContinuousLinearMap.id ℝ ℝ).smulRight M₁) 1) (0 : ℝ) at h
  rw [h1] at h; rw [spinlessFciMatrix_eq_affine]; exact h.const_add _
theorem spinlessFciMatrix_zero (N : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) : spinlessFciMatrix N ε₀ V 0 = Matrix.diagonal fun i ↦
      ((∑ p ∈ ((spinlessConfigEquiv N Nb).symm i).1, ε₀ p : ℝ) : ℂ) := by
  ext i j; simp only [spinlessFciMatrix_apply, spinlessHamiltonian_def, Complex.ofReal_zero,
    zero_smul, add_zero, spinlessFciBasis_def, spinlessOneBody_spinlessDet,
    spinlessInner_smul_right, Complex.ofReal_sum, Matrix.diagonal_apply]
  rw [← spinlessFciBasis_def, ← spinlessFciBasis_def, spinlessInner_spinlessFciBasis]
  by_cases hij : i = j <;> simp [hij]
private theorem eq_sum_spinlessInner_smul_of_mem_span {N Nb : ℕ} {x : SpinlessFockSpace Nb}
    (hx : x ∈ spinlessSubspace N Nb) : x = ∑ i : Fin (Fintype.card (SpinlessConfig N Nb)),
      spinlessInner (spinlessFciBasis N Nb i) x • spinlessFciBasis N Nb i := by
  rw [spinlessSubspace_def] at hx; induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; symm; simp
  | zero => simp
  | add _ _ _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    simp [← Finset.sum_add_distrib, spinlessInner_add_right, add_smul]
  | smul c x _ hx =>
    conv_lhs => rw [hx]
    simp only [Finset.smul_sum, spinlessInner_smul_right, smul_smul]
/-- Any eigenvector `v` of `spinlessFciMatrix N ε₀ V η` lifts to an exact eigenvector
`spinlessFciLift N Nb v` of `\widehat{H}_\eta` on `SpinlessFockSpace Nb`. -/
theorem spinlessHamiltonian_spinlessFciLift_of_eigenvector {N Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (E : ℂ)
    (v : EuclideanSpace ℂ (Fin (Fintype.card (SpinlessConfig N Nb))))
    (heig : Matrix.toEuclideanLin (spinlessFciMatrix N ε₀ V η) v = E • v) :
    spinlessHamiltonian ε₀ V η (spinlessFciLift N Nb v) = E • spinlessFciLift N Nb v := by
  have hT (j : Fin (Fintype.card (SpinlessConfig N Nb))) :
      spinlessHamiltonian ε₀ V η (spinlessFciBasis N Nb j) =
        ∑ i, spinlessFciMatrix N ε₀ V η i j • spinlessFciBasis N Nb i :=
    eq_sum_spinlessInner_smul_of_mem_span (spinlessHamiltonian_mem_spinlessSubspace ε₀ V η
      (by rw [spinlessSubspace_def]; exact Submodule.subset_span ⟨j, rfl⟩))
  rw [spinlessFciLift_def, map_sum, Finset.smul_sum]
  simp_rw [map_smul, hT, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [← Finset.sum_smul]
  have hi : (∑ j, v.ofLp j * spinlessFciMatrix N ε₀ V η i j) = E * v.ofLp i := by
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrArg
      (fun x : EuclideanSpace ℂ (Fin (Fintype.card (SpinlessConfig N Nb))) ↦ x.ofLp i) heig
  rw [hi]

end Papers.arxiv_2506_16420

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2506_16420.ElectronicIntegrals
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Fermionic Fock Space, CAR Operators, and Orbital Transformations

Second-quantized fermionic Fock space, canonical anticommutation relations (CAR), orthonormal
Slater determinants, second-quantized electronic Hamiltonians, and orthogonal orbital-basis
intertwining (`arXiv:2506.16420v2`, Section 4 intro, lines 679–695) under standard Lean axioms.
The `S_z = 0` FCI eigenspaces, spin operators, and real-analytic FCI excitation branches reside in
`Papers/arxiv_2506_16420/FockExcitation.lean`.

## Main declarations

* `SpinOrbital`, `FermionFockSpace`, `spinOrbitalBasis`, `fermionCreate`, `fermionAnnihilate`:
  genuine exterior-algebra fermionic Fock space `\bigwedge(\mathbb{C}^{2 N_b})` with CAR
  anticommutators `fermionCreate_anticomm`, `fermionAnnihilate_anticomm`, and
  `fermionCreate_fermionAnnihilate_anticomm`.
* `slaterDet`, `fockWedgeProd`, `fockInner`: orthonormal Slater determinants and creation /
  annihilation adjointness `fockInner_fermionCreate_left`.
* `spinSummedExcite`, `fockOneBody`, `fockOneBodyMatrix`, `fockTwoBody`, `fockHamiltonian`,
  `fockGeneralHamiltonian`: second-quantized electronic Hamiltonians and unitary-group
  decomposition `sum_spin_create_create_annihilate_annihilate`.
* `fockOrbitalTransform`, `fockGeneralHamiltonian_comp_orbitalTransform`: lifting orthogonal
  molecular-orbital eigenbases `\Phi` to `FermionFockSpace Nb` and intertwining
  `fockGeneralHamiltonian h V η` with `fockHamiltonian ε₀ (V.transform Φ) η`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4 intro
  (lines 679–695).

## Formalization Notes

None (the Section 4.1 / Appendix A.1 errata counterexamples reside in `FockSlaterCondon.lean`).
-/
public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix

private theorem sum4_swap_pairs {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (f : ι → ι → ι → ι → α) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  have h2 : (∑ a, ∑ c, ∑ b, ∑ d, f a b c d) = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d :=
    Finset.sum_comm
  have h3 : (∑ c, ∑ a, ∑ b, ∑ d, f a b c d) = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  have h4 : (∑ c, ∑ a, ∑ d, ∑ b, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  exact ((h1.trans h2).trans h3).trans h4

/-! ### 1. Fermionic Fock Space, CAR Anticommutators, and Second-Quantized Hamiltonian -/

/-- Spin-orbital index `(p, \sigma)` (`false` = spin `\alpha`, `true` = spin `\beta`) with
lexicographic order `(0, \alpha) < (0, \beta) < (1, \alpha) < \cdots`. -/
abbrev SpinOrbital (Nb : ℕ) : Type := Lex (Fin Nb × Bool)

/-- Genuine fermionic Fock space `\bigwedge(\mathbb{C}^{2 N_b})` over `2 Nb` spin-orbitals. -/
abbrev FermionFockSpace (Nb : ℕ) : Type := ExteriorAlgebra ℂ (SpinOrbital Nb → ℂ)

/-- Canonical spin-orbital basis of `\mathbb{C}^{2 N_b}`. -/
def spinOrbitalBasis (Nb : ℕ) : Module.Basis (SpinOrbital Nb) ℂ (SpinOrbital Nb → ℂ) :=
  Pi.basisFun ℂ (SpinOrbital Nb)

theorem spinOrbitalBasis_def (Nb : ℕ) :
    spinOrbitalBasis Nb = Pi.basisFun ℂ (SpinOrbital Nb) := by rfl

@[simp]
theorem spinOrbitalBasis_apply (Nb : ℕ) (p q : SpinOrbital Nb) :
    spinOrbitalBasis Nb p q = if p = q then 1 else 0 := by
  simp [spinOrbitalBasis_def, Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-- Fermionic creation operator `\widehat{a}_p^\dagger = e_p \wedge (\cdot)`. -/
def fermionCreate {Nb : ℕ} (p : SpinOrbital Nb) :
    FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (spinOrbitalBasis Nb p))

theorem fermionCreate_def {Nb : ℕ} (p : SpinOrbital Nb) :
    fermionCreate p = LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (spinOrbitalBasis Nb p)) := by rfl

@[simp]
theorem fermionCreate_apply {Nb : ℕ} (p : SpinOrbital Nb) (x : FermionFockSpace Nb) :
    fermionCreate p x = ExteriorAlgebra.ι ℂ (spinOrbitalBasis Nb p) * x := by rfl

/-- Fermionic annihilation operator `\widehat{a}_p = e_p^* \lrcorner (\cdot)` via interior
contraction on the exterior algebra (`CliffordAlgebra` of `Q = 0`). -/
def fermionAnnihilate {Nb : ℕ} (p : SpinOrbital Nb) :
    FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (SpinOrbital Nb → ℂ)))
    ((spinOrbitalBasis Nb).coord p)

theorem fermionAnnihilate_def {Nb : ℕ} (p : SpinOrbital Nb) :
    fermionAnnihilate p =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (SpinOrbital Nb → ℂ)))
        ((spinOrbitalBasis Nb).coord p) := by rfl

/-- CAR creation-creation anticommutator `\{\widehat{a}_p^\dagger, \widehat{a}_q^\dagger\} = 0`. -/
theorem fermionCreate_anticomm {Nb : ℕ} (p q : SpinOrbital Nb) (x : FermionFockSpace Nb) :
    fermionCreate p (fermionCreate q x) + fermionCreate q (fermionCreate p x) = 0 := by
  have hsq : ExteriorAlgebra.ι ℂ (spinOrbitalBasis Nb p + spinOrbitalBasis Nb q) *
      ExteriorAlgebra.ι ℂ (spinOrbitalBasis Nb p + spinOrbitalBasis Nb q) = 0 :=
    ExteriorAlgebra.ι_sq_zero _
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero,
    ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
  simp only [fermionCreate_apply, ← mul_assoc, ← add_mul]
  rw [add_comm (ExteriorAlgebra.ι ℂ (spinOrbitalBasis Nb p) *
    ExteriorAlgebra.ι ℂ (spinOrbitalBasis Nb q)), hsq, zero_mul]

/-- CAR annihilation-annihilation anticommutator `\{\widehat{a}_p, \widehat{a}_q\} = 0`. -/
theorem fermionAnnihilate_anticomm {Nb : ℕ} (p q : SpinOrbital Nb) (x : FermionFockSpace Nb) :
    fermionAnnihilate p (fermionAnnihilate q x) + fermionAnnihilate q (fermionAnnihilate p x) =
      0 := by
  simp only [fermionAnnihilate_def]
  exact add_eq_zero_iff_eq_neg.mpr (CliffordAlgebra.contractLeft_comm _ _ x)

/-- CAR creation-annihilation anticommutator
`\{\widehat{a}_p^\dagger, \widehat{a}_q\} = \delta_{pq} I`. -/
theorem fermionCreate_fermionAnnihilate_anticomm {Nb : ℕ} (p q : SpinOrbital Nb)
    (x : FermionFockSpace Nb) :
    fermionCreate p (fermionAnnihilate q x) + fermionAnnihilate q (fermionCreate p x) =
      if p = q then x else 0 := by
  simp only [fermionCreate_apply, fermionAnnihilate_def]
  rw [CliffordAlgebra.contractLeft_ι_mul]
  have hcoord : (spinOrbitalBasis Nb).coord q (spinOrbitalBasis Nb p) = if p = q then 1 else 0 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [hcoord, add_sub_cancel]
  split_ifs <;> simp

/-- Operator form of `\{\widehat{a}_p^\dagger, \widehat{a}_q\} = \delta_{pq} I`. -/
theorem fermionCreate_comp_fermionAnnihilate_add {Nb : ℕ} (p q : SpinOrbital Nb) :
    fermionCreate p ∘ₗ fermionAnnihilate q + fermionAnnihilate q ∘ₗ fermionCreate p =
      if p = q then LinearMap.id else 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, fermionCreate_fermionAnnihilate_anticomm]
  split_ifs <;> simp

/-- Normalized Slater determinant indexed by an ordered spin-orbital subset `s`, accounting for the
`1/\sqrt{N!}` antisymmetrized tensor normalization in Eq. (`eqn:FCI ground state`). -/
def slaterDet {Nb : ℕ} (s : Finset (SpinOrbital Nb)) : FermionFockSpace Nb :=
  (spinOrbitalBasis Nb).ExteriorAlgebra s

theorem slaterDet_def {Nb : ℕ} (s : Finset (SpinOrbital Nb)) :
    slaterDet s = (spinOrbitalBasis Nb).ExteriorAlgebra s := by rfl

/-- Ordered wedge product `e_{p_1} \wedge \cdots \wedge e_{p_k}` of a list of spin-orbitals. -/
def fockWedgeProd {Nb : ℕ} (l : List (SpinOrbital Nb)) : FermionFockSpace Nb :=
  (l.map fun p ↦ ExteriorAlgebra.ι ℂ (spinOrbitalBasis Nb p)).prod

theorem fockWedgeProd_def {Nb : ℕ} (l : List (SpinOrbital Nb)) :
    fockWedgeProd l = (l.map fun p ↦ ExteriorAlgebra.ι ℂ (spinOrbitalBasis Nb p)).prod := by rfl

theorem slaterDet_eq_fockWedgeProd_sort {Nb : ℕ} (s : Finset (SpinOrbital Nb)) :
    slaterDet s = fockWedgeProd s.sort := by
  rw [slaterDet_def, (spinOrbitalBasis Nb).exteriorAlgebra_eq_prod_map_sort, fockWedgeProd_def,
    List.map_map]
  rfl

/-- Hermitian inner product on `FermionFockSpace Nb` making Slater determinants orthonormal. -/
def fockInner {Nb : ℕ} (x y : FermionFockSpace Nb) : ℂ :=
  ∑ s : Finset (SpinOrbital Nb),
    starRingEnd ℂ (((spinOrbitalBasis Nb).ExteriorAlgebra).repr x s) *
      ((spinOrbitalBasis Nb).ExteriorAlgebra).repr y s

theorem fockInner_def {Nb : ℕ} (x y : FermionFockSpace Nb) :
    fockInner x y =
      ∑ s : Finset (SpinOrbital Nb),
        starRingEnd ℂ (((spinOrbitalBasis Nb).ExteriorAlgebra).repr x s) *
          ((spinOrbitalBasis Nb).ExteriorAlgebra).repr y s := by rfl

@[simp]
theorem fockInner_zero_left {Nb : ℕ} (y : FermionFockSpace Nb) : fockInner 0 y = 0 := by
  simp [fockInner_def]

@[simp]
theorem fockInner_zero_right {Nb : ℕ} (x : FermionFockSpace Nb) : fockInner x 0 = 0 := by
  simp [fockInner_def]

theorem fockInner_add_left {Nb : ℕ} (x₁ x₂ y : FermionFockSpace Nb) :
    fockInner (x₁ + x₂) y = fockInner x₁ y + fockInner x₂ y := by
  simp [fockInner_def, add_mul, Finset.sum_add_distrib]

theorem fockInner_add_right {Nb : ℕ} (x y₁ y₂ : FermionFockSpace Nb) :
    fockInner x (y₁ + y₂) = fockInner x y₁ + fockInner x y₂ := by
  simp [fockInner_def, mul_add, Finset.sum_add_distrib]

theorem fockInner_smul_left {Nb : ℕ} (c : ℂ) (x y : FermionFockSpace Nb) :
    fockInner (c • x) y = starRingEnd ℂ c * fockInner x y := by
  simp only [fockInner_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
    Finset.mul_sum, mul_assoc]

theorem fockInner_smul_right {Nb : ℕ} (c : ℂ) (x y : FermionFockSpace Nb) :
    fockInner x (c • y) = c * fockInner x y := by
  simp only [fockInner_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem fockInner_sub_left {Nb : ℕ} (x₁ x₂ y : FermionFockSpace Nb) :
    fockInner (x₁ - x₂) y = fockInner x₁ y - fockInner x₂ y := by
  rw [sub_eq_add_neg, fockInner_add_left, ← neg_one_smul ℂ x₂, fockInner_smul_left]
  simp [sub_eq_add_neg]

theorem fockInner_sub_right {Nb : ℕ} (x y₁ y₂ : FermionFockSpace Nb) :
    fockInner x (y₁ - y₂) = fockInner x y₁ - fockInner x y₂ := by
  rw [sub_eq_add_neg, fockInner_add_right, ← neg_one_smul ℂ y₂, fockInner_smul_right]
  simp [sub_eq_add_neg]

theorem fockInner_sum_right {Nb : ℕ} {ι : Type*} (s : Finset ι) (x : FermionFockSpace Nb)
    (f : ι → FermionFockSpace Nb) :
    fockInner x (∑ i ∈ s, f i) = ∑ i ∈ s, fockInner x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, fockInner_add_right, ih, Finset.sum_insert ha]

theorem fockInner_sum_left {Nb : ℕ} {ι : Type*} (s : Finset ι) (f : ι → FermionFockSpace Nb)
    (y : FermionFockSpace Nb) :
    fockInner (∑ i ∈ s, f i) y = ∑ i ∈ s, fockInner (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, fockInner_add_left, ih, Finset.sum_insert ha]

theorem fockInner_conj_symm {Nb : ℕ} (x y : FermionFockSpace Nb) :
    starRingEnd ℂ (fockInner x y) = fockInner y x := by
  simp only [fockInner_def, map_sum, map_mul, starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp]
theorem fockInner_slaterDet {Nb : ℕ} (s t : Finset (SpinOrbital Nb)) :
    fockInner (slaterDet s) (slaterDet t) = if s = t then 1 else 0 := by
  rw [fockInner_def, slaterDet_def, slaterDet_def, Module.Basis.repr_self, Module.Basis.repr_self]
  rw [Finset.sum_eq_single s]
  · simp [Finsupp.single_apply, eq_comm]
  · intro u _ hu
    simp [Finsupp.single_apply, hu.symm]
  · exact fun h ↦ False.elim (h (Finset.mem_univ s))

private theorem zunits_smul_eq_complex_smul {Nb : ℕ} (u : ℤˣ) (x : FermionFockSpace Nb) :
    u • x = (((u : ℤ) : ℂ)) • x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem zunits_cast_conj_self (u : ℤˣ) :
    starRingEnd ℂ ((u : ℤ) : ℂ) = ((u : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem zunits_cast_mul_self (u : ℤˣ) :
    (((u : ℤ) : ℂ)) * (((u : ℤ) : ℂ)) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- Adjointness of creation and annihilation operators:
`\langle \widehat{a}_p^\dagger x, y \rangle = \langle x, \widehat{a}_p y \rangle`. -/
theorem fockInner_fermionCreate_left {Nb : ℕ} (p : SpinOrbital Nb) (x y : FermionFockSpace Nb) :
    fockInner (fermionCreate p x) y = fockInner x (fermionAnnihilate p y) := by
  let B := (spinOrbitalBasis Nb).ExteriorAlgebra
  have hinnerB : ∀ s t : Finset (SpinOrbital Nb),
      fockInner (B s) (B t) = if s = t then 1 else 0 :=
    fun s t ↦ fockInner_slaterDet s t
  have hbasis : ∀ s t : Finset (SpinOrbital Nb),
      fockInner (fermionCreate p (B s)) (B t) =
        fockInner (B s) (fermionAnnihilate p (B t)) := by
    intro s t
    rw [fermionCreate_apply, fermionAnnihilate_def]
    dsimp [B]
    rw [TauCeti.ExteriorAlgebra.ι_mul_basis, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
    split_ifs with hps hpt hpt
    · by_cases heq : s = t.erase p
      · exact False.elim ((Finset.mem_erase.mp (heq ▸ hps)).1 rfl)
      · rw [zunits_smul_eq_complex_smul, fockInner_zero_left, fockInner_smul_right, hinnerB]
        simp [heq]
    · simp
    · by_cases heq : insert p s = t
      · have hst : s = t.erase p := by rw [← heq, Finset.erase_insert hps]
        rw [zunits_smul_eq_complex_smul, zunits_smul_eq_complex_smul, fockInner_smul_left,
          fockInner_smul_right, hinnerB, hinnerB, heq, zunits_cast_conj_self]
        simp [hst]
      · have hst : s ≠ t.erase p := fun h ↦ heq (by rw [h, Finset.insert_erase hpt])
        rw [zunits_smul_eq_complex_smul, zunits_smul_eq_complex_smul, fockInner_smul_left,
          fockInner_smul_right, hinnerB, hinnerB]
        simp [heq, hst]
    · by_cases heq : insert p s = t
      · exact False.elim (hpt (heq ▸ Finset.mem_insert_self p s))
      · rw [zunits_smul_eq_complex_smul, fockInner_smul_left, hinnerB, fockInner_zero_right]
        simp [heq]
  conv_lhs => rw [← B.sum_repr x]
  conv_rhs => rw [← B.sum_repr x]
  simp only [map_sum, map_smul, fockInner_sum_left, fockInner_smul_left]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  conv_lhs => rw [← B.sum_repr y]
  conv_rhs => rw [← B.sum_repr y]
  simp only [map_sum, map_smul, fockInner_sum_right, fockInner_smul_right]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  exact hbasis s t

theorem fockInner_fermionCreate_right {Nb : ℕ} (p : SpinOrbital Nb) (x y : FermionFockSpace Nb) :
    fockInner x (fermionCreate p y) = fockInner (fermionAnnihilate p x) y := by
  rw [← fockInner_conj_symm, fockInner_fermionCreate_left, fockInner_conj_symm]

/-- Spin-summed singlet excitation operator `\widehat{E}_{\kappa\mu} = \sum_\sigma
\widehat{a}_{\kappa\sigma}^\dagger \widehat{a}_{\mu\sigma}`. -/
def spinSummedExcite {Nb : ℕ} (κ μ : Fin Nb) :
    FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  ∑ σ : Bool, fermionCreate (toLex (κ, σ)) ∘ₗ fermionAnnihilate (toLex (μ, σ))

theorem spinSummedExcite_def {Nb : ℕ} (κ μ : Fin Nb) :
    spinSummedExcite κ μ =
      ∑ σ : Bool, fermionCreate (toLex (κ, σ)) ∘ₗ fermionAnnihilate (toLex (μ, σ)) := by rfl

/-- One-body Hamiltonian `\widehat{h} = \sum_{\kappa,\sigma} \varepsilon_\kappa^0
\widehat{a}_{\kappa\sigma}^\dagger \widehat{a}_{\kappa\sigma}` in the molecular-orbital
eigenbasis. -/
def fockOneBody {Nb : ℕ} (ε₀ : Fin Nb → ℝ) :
    FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  ∑ κ : Fin Nb, ∑ b : Bool,
    (ε₀ κ : ℂ) • (fermionCreate (toLex (κ, b)) ∘ₗ fermionAnnihilate (toLex (κ, b)))

theorem fockOneBody_def {Nb : ℕ} (ε₀ : Fin Nb → ℝ) :
    fockOneBody ε₀ =
      ∑ κ : Fin Nb, ∑ b : Bool,
        (ε₀ κ : ℂ) • (fermionCreate (toLex (κ, b)) ∘ₗ fermionAnnihilate (toLex (κ, b))) := by rfl

/-- One-body Hamiltonian `\sum_{\kappa,\lambda,\sigma} h_{\kappa\lambda}
\widehat{a}_{\kappa\sigma}^\dagger \widehat{a}_{\lambda\sigma}` in a general orbital basis. -/
def fockOneBodyMatrix {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) :
    FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ σ : Bool,
    h κ l • (fermionCreate (toLex (κ, σ)) ∘ₗ fermionAnnihilate (toLex (l, σ)))

theorem fockOneBodyMatrix_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) :
    fockOneBodyMatrix h =
      ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ σ : Bool,
        h κ l • (fermionCreate (toLex (κ, σ)) ∘ₗ fermionAnnihilate (toLex (l, σ))) := by rfl

/-- Two-body electronic repulsion operator `\widehat{V}` (`LR_Kahler_v2.tex` line 681) using
consistent real Mulliken integrals `(\kappa\mu|\lambda\nu)`. -/
def fockTwoBody {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  ((1 / 2 : ℝ) : ℂ) •
    ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb, ∑ σ : Bool, ∑ σ' : Bool,
      (V κ μ l ν : ℂ) •
        (fermionCreate (toLex (κ, σ)) ∘ₗ fermionCreate (toLex (l, σ')) ∘ₗ
          fermionAnnihilate (toLex (ν, σ')) ∘ₗ fermionAnnihilate (toLex (μ, σ)))

theorem fockTwoBody_def {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    fockTwoBody V =
      ((1 / 2 : ℝ) : ℂ) •
        ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb, ∑ σ : Bool, ∑ σ' : Bool,
          (V κ μ l ν : ℂ) •
            (fermionCreate (toLex (κ, σ)) ∘ₗ fermionCreate (toLex (l, σ')) ∘ₗ
              fermionAnnihilate (toLex (ν, σ')) ∘ₗ fermionAnnihilate (toLex (μ, σ))) := by rfl

/-- Second-quantized electronic Hamiltonian `\widehat{H}_\eta = \widehat{h} + \eta \widehat{V}` in
the molecular orbital eigenbasis (`LR_Kahler_v2.tex` line 681). -/
def fockHamiltonian {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) (η : ℝ) :
    FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  fockOneBody ε₀ + (η : ℂ) • fockTwoBody V

theorem fockHamiltonian_def {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) (η : ℝ) :
    fockHamiltonian ε₀ V η = fockOneBody ε₀ + (η : ℂ) • fockTwoBody V := by rfl

/-- Second-quantized electronic Hamiltonian `\widehat{H}_\eta` in a general orbital basis. -/
def fockGeneralHamiltonian {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  fockOneBodyMatrix h + (η : ℂ) • fockTwoBody V

theorem fockGeneralHamiltonian_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    fockGeneralHamiltonian h V η = fockOneBodyMatrix h + (η : ℂ) • fockTwoBody V := by rfl

@[simp]
theorem fockOneBodyMatrix_diagonal {Nb : ℕ} (ε₀ : Fin Nb → ℝ) :
    fockOneBodyMatrix (Matrix.diagonal fun κ ↦ (ε₀ κ : ℂ)) = fockOneBody ε₀ := by
  rw [fockOneBodyMatrix_def, fockOneBody_def]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [Finset.sum_eq_single κ]
  · simp
  · intro l _ hl; simp [Matrix.diagonal_apply_ne _ hl.symm]
  · exact fun h ↦ False.elim (h (Finset.mem_univ κ))

@[simp]
theorem fockGeneralHamiltonian_diagonal {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) :
    fockGeneralHamiltonian (Matrix.diagonal fun κ ↦ (ε₀ κ : ℂ)) V η =
      fockHamiltonian ε₀ V η := by
  rw [fockGeneralHamiltonian_def, fockHamiltonian_def, fockOneBodyMatrix_diagonal]

/-- Spin-free unitary-group decomposition of two-body normal-ordered products:
`\sum_{\sigma,\sigma'} \widehat{a}_{\kappa\sigma}^\dagger \widehat{a}_{l\sigma'}^\dagger
\widehat{a}_{\nu\sigma'} \widehat{a}_{\mu\sigma} = \widehat{E}_{\kappa\mu}\widehat{E}_{l\nu} -
\delta_{\mu l}\widehat{E}_{\kappa\nu}`. -/
theorem sum_spin_create_create_annihilate_annihilate {Nb : ℕ} (κ l μ ν : Fin Nb) :
    (∑ σ : Bool, ∑ σ' : Bool,
        fermionCreate (toLex (κ, σ)) ∘ₗ fermionCreate (toLex (l, σ')) ∘ₗ
          fermionAnnihilate (toLex (ν, σ')) ∘ₗ fermionAnnihilate (toLex (μ, σ))) =
      spinSummedExcite κ μ ∘ₗ spinSummedExcite l ν -
        if μ = l then spinSummedExcite κ ν else 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [spinSummedExcite_def, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  have hstep : ∀ σ σ' : Bool,
      fermionCreate (toLex (κ, σ)) (fermionCreate (toLex (l, σ'))
          (fermionAnnihilate (toLex (ν, σ')) (fermionAnnihilate (toLex (μ, σ)) x))) =
        fermionCreate (toLex (κ, σ)) (fermionAnnihilate (toLex (μ, σ))
          (fermionCreate (toLex (l, σ')) (fermionAnnihilate (toLex (ν, σ')) x))) -
          if μ = l ∧ σ = σ' then
            fermionCreate (toLex (κ, σ)) (fermionAnnihilate (toLex (ν, σ')) x)
          else 0 := by
    intro σ σ'
    have h1 := fermionAnnihilate_anticomm (toLex (ν, σ')) (toLex (μ, σ)) x
    rw [eq_neg_of_add_eq_zero_left h1, map_neg, map_neg]
    have h2 := fermionCreate_fermionAnnihilate_anticomm (toLex (l, σ')) (toLex (μ, σ))
      (fermionAnnihilate (toLex (ν, σ')) x)
    have h3 : fermionCreate (toLex (l, σ'))
        (fermionAnnihilate (toLex (μ, σ)) (fermionAnnihilate (toLex (ν, σ')) x)) =
        (if toLex (l, σ') = toLex (μ, σ) then fermionAnnihilate (toLex (ν, σ')) x else 0) -
          fermionAnnihilate (toLex (μ, σ))
            (fermionCreate (toLex (l, σ')) (fermionAnnihilate (toLex (ν, σ')) x)) :=
      eq_sub_of_add_eq h2
    rw [h3, map_sub, neg_sub]
    congr 1
    by_cases hμl : μ = l
    · subst hμl
      by_cases hσσ : σ = σ'
      · simp [hσσ]
      · simp [hσσ, Ne.symm hσσ]
    · simp [hμl, Ne.symm hμl]
  simp only [hstep, Finset.sum_sub_distrib]
  congr 1
  · simp [mul_add]
  · split_ifs with hμl
    · subst hμl
      simp only [true_and, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_eq_single σ]
      · simp
      · intro σ' _ hσ'; simp [hσ'.symm]
      · exact fun h ↦ False.elim (h (Finset.mem_univ σ))
    · simp [hμl]

theorem fockTwoBody_eq_spinSummedExcite {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    fockTwoBody V =
      ((1 / 2 : ℝ) : ℂ) •
        ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
          (V κ μ l ν : ℂ) •
            (spinSummedExcite κ μ ∘ₗ spinSummedExcite l ν -
              if μ = l then spinSummedExcite κ ν else 0) := by
  rw [fockTwoBody_def]
  congr 1
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [← Finset.smul_sum]
  congr 1
  exact sum_spin_create_create_annihilate_annihilate κ l μ ν

/-- Lift of a real spatial-orbital transformation matrix `\Phi` to `FermionFockSpace Nb`. -/
def fockOrbitalTransform {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) :
    FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  ExteriorAlgebra.map
    ((spinOrbitalBasis Nb).constr ℂ fun p ↦
      ∑ κ : Fin Nb, (Φ κ (ofLex p).1 : ℂ) • spinOrbitalBasis Nb (toLex (κ, (ofLex p).2)))

theorem fockOrbitalTransform_def {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) :
    fockOrbitalTransform Φ =
      ExteriorAlgebra.map
        ((spinOrbitalBasis Nb).constr ℂ fun p ↦
          ∑ κ : Fin Nb, (Φ κ (ofLex p).1 : ℂ) • spinOrbitalBasis Nb (toLex (κ, (ofLex p).2))) :=
  by rfl

private theorem sum8_transform_module {Nb : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (V : TwoElectronIntegrals Nb) (Φ : Matrix (Fin Nb) (Fin Nb) ℝ)
    (G : Fin Nb → Fin Nb → Fin Nb → Fin Nb → M) :
    (∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
      ∑ p : Fin Nb, ∑ q : Fin Nb, ∑ r : Fin Nb, ∑ s : Fin Nb,
        ((V κ μ l ν * Φ κ p * Φ μ q * Φ l r * Φ ν s : ℝ) : ℂ) • G p q r s) =
      ∑ p : Fin Nb, ∑ r : Fin Nb, ∑ q : Fin Nb, ∑ s : Fin Nb,
        (V.transform Φ p q r s : ℂ) • G p q r s := by
  have hpull : (∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
        ∑ p : Fin Nb, ∑ q : Fin Nb, ∑ r : Fin Nb, ∑ s : Fin Nb,
          ((V κ μ l ν * Φ κ p * Φ μ q * Φ l r * Φ ν s : ℝ) : ℂ) • G p q r s) =
      ∑ p : Fin Nb, ∑ r : Fin Nb, ∑ q : Fin Nb, ∑ s : Fin Nb,
        ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
          ((V κ μ l ν * Φ κ p * Φ μ q * Φ l r * Φ ν s : ℝ) : ℂ) • G p q r s := by
    calc _ = ∑ κ, ∑ l, ∑ p, ∑ q, ∑ μ, ∑ ν, ∑ r, ∑ s,
            ((V κ μ l ν * Φ κ p * Φ μ q * Φ l r * Φ ν s : ℝ) : ℂ) • G p q r s :=
            Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦ sum4_swap_pairs _
      _ = ∑ p, ∑ q, ∑ κ, ∑ l, ∑ μ, ∑ ν, ∑ r, ∑ s,
            ((V κ μ l ν * Φ κ p * Φ μ q * Φ l r * Φ ν s : ℝ) : ℂ) • G p q r s :=
            sum4_swap_pairs _
      _ = ∑ p, ∑ q, ∑ κ, ∑ l, ∑ r, ∑ s, ∑ μ, ∑ ν,
            ((V κ μ l ν * Φ κ p * Φ μ q * Φ l r * Φ ν s : ℝ) : ℂ) • G p q r s :=
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
              Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦ sum4_swap_pairs _
      _ = ∑ p, ∑ q, ∑ r, ∑ s, ∑ κ, ∑ l, ∑ μ, ∑ ν,
            ((V κ μ l ν * Φ κ p * Φ μ q * Φ l r * Φ ν s : ℝ) : ℂ) • G p q r s :=
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ sum4_swap_pairs _
      _ = _ := Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
  rw [hpull]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_congr rfl fun κ _ ↦ Finset.sum_comm]
  simp only [TwoElectronIntegrals.transform_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  ring

private theorem sum4_delta_transform_module {Nb : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (V : TwoElectronIntegrals Nb) (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) (hOrth : Φ * Φᵀ = 1)
    (H : Fin Nb → Fin Nb → M) :
    (∑ κ : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
      ∑ p : Fin Nb, ∑ s : Fin Nb, ((V κ μ μ ν * Φ κ p * Φ ν s : ℝ) : ℂ) • H p s) =
      ∑ p : Fin Nb, ∑ r : Fin Nb, ∑ q : Fin Nb, ∑ s : Fin Nb,
        (V.transform Φ p q r s : ℂ) • (if q = r then H p s else 0) := by
  have hkr : ∀ a b : Fin Nb,
      (∑ q : Fin Nb, (Φ a q : ℂ) * (Φ b q : ℂ)) = if a = b then 1 else 0 := fun a b ↦ by
    have hab := congrArg (Complex.ofReal : ℝ → ℂ) (congrFun (congrFun hOrth a) b)
    rw [Matrix.mul_apply, Complex.ofReal_sum] at hab
    by_cases h : a = b
    · subst h; simpa [Matrix.transpose_apply] using hab
    · rw [Matrix.one_apply_ne h, Complex.ofReal_zero] at hab
      simpa [Matrix.transpose_apply, h] using hab
  have hLHS : (∑ κ : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
        ∑ p : Fin Nb, ∑ s : Fin Nb, ((V κ μ μ ν * Φ κ p * Φ ν s : ℝ) : ℂ) • H p s) =
      ∑ p : Fin Nb, ∑ s : Fin Nb,
        (∑ κ : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
          (V κ μ μ ν : ℂ) * (Φ κ p : ℂ) * (Φ ν s : ℂ)) • H p s := by
    calc (∑ κ, ∑ μ, ∑ ν, ∑ p, ∑ s, ((V κ μ μ ν * Φ κ p * Φ ν s : ℝ) : ℂ) • H p s)
        = ∑ κ, ∑ μ, ∑ p, ∑ s, ∑ ν, ((V κ μ μ ν * Φ κ p * Φ ν s : ℝ) : ℂ) • H p s := by
            refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      _ = ∑ κ, ∑ p, ∑ s, ∑ μ, ∑ ν, ((V κ μ μ ν * Φ κ p * Φ ν s : ℝ) : ℂ) • H p s := by
            refine Finset.sum_congr rfl fun κ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm]
      _ = ∑ p, ∑ s, ∑ κ, ∑ μ, ∑ ν, ((V κ μ μ ν * Φ κ p * Φ ν s : ℝ) : ℂ) • H p s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            simp_rw [← Finset.sum_smul]
            congr 1
            refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun μ _ ↦
              Finset.sum_congr rfl fun ν _ ↦ ?_
            simp only [Complex.ofReal_mul]
  have hRHS : (∑ p : Fin Nb, ∑ r : Fin Nb, ∑ q : Fin Nb, ∑ s : Fin Nb,
        (V.transform Φ p q r s : ℂ) • (if q = r then H p s else 0)) =
      ∑ p : Fin Nb, ∑ s : Fin Nb,
        (∑ κ : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
          (V κ μ μ ν : ℂ) * (Φ κ p : ℂ) * (Φ ν s : ℂ)) • H p s := by
    have hcol1 : ∀ p r : Fin Nb,
        (∑ q : Fin Nb, ∑ s : Fin Nb,
          (V.transform Φ p q r s : ℂ) • (if q = r then H p s else 0)) =
          ∑ s : Fin Nb, (V.transform Φ p r r s : ℂ) • H p s := by
      intro p r
      rw [Finset.sum_eq_single r]
      · simp
      · intro q _ hq; simp [hq]
      · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ r))
    simp_rw [hcol1]
    rw [Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [TwoElectronIntegrals.transform_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    calc (∑ q : Fin Nb, ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
            (Φ κ p : ℂ) * (Φ l q : ℂ) * (Φ μ q : ℂ) * (Φ ν s : ℂ) * (V κ l μ ν : ℂ))
        = ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb, ∑ q : Fin Nb,
            (Φ κ p : ℂ) * (Φ l q : ℂ) * (Φ μ q : ℂ) * (Φ ν s : ℂ) * (V κ l μ ν : ℂ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun κ _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
      _ = ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
            (V κ l μ ν : ℂ) * (Φ κ p : ℂ) * (Φ ν s : ℂ) *
              (∑ q : Fin Nb, (Φ l q : ℂ) * (Φ μ q : ℂ)) := by
            refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
            (if μ = l then (V κ μ μ ν : ℂ) * (Φ κ p : ℂ) * (Φ ν s : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
            rw [hkr l μ]
            by_cases hμl : μ = l
            · subst hμl; simp
            · simp [hμl, Ne.symm hμl]
      _ = ∑ κ : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
            (V κ μ μ ν : ℂ) * (Φ κ p : ℂ) * (Φ ν s : ℂ) := by
            refine Finset.sum_congr rfl fun κ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            rw [Finset.sum_eq_single μ]
            · simp
            · intro l _ hl; simp [hl.symm]
            · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ μ))
  exact hLHS.trans hRHS.symm

/-- Intertwining of `fockGeneralHamiltonian h V η` and `fockHamiltonian ε₀ (V.transform Φ) η` under
an orthogonal molecular-orbital eigenbasis `\Phi` diagonalizing `h` (`LR_Kahler_v2.tex`
lines 688–691). -/
theorem fockGeneralHamiltonian_comp_orbitalTransform {Nb : ℕ}
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) (ε₀ : Fin Nb → ℝ) (η : ℝ)
    (hOrth : Φ * Φᵀ = 1)
    (hDiag : (Φᵀ.map Complex.ofReal) * h * (Φ.map Complex.ofReal) =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    fockGeneralHamiltonian h V η ∘ₗ fockOrbitalTransform Φ =
      fockOrbitalTransform Φ ∘ₗ fockHamiltonian ε₀ (V.transform Φ) η := by
  let f : (SpinOrbital Nb → ℂ) →ₗ[ℂ] (SpinOrbital Nb → ℂ) :=
    (spinOrbitalBasis Nb).constr ℂ fun p ↦
      ∑ κ : Fin Nb, (Φ κ (ofLex p).1 : ℂ) • spinOrbitalBasis Nb (toLex (κ, (ofLex p).2))
  have hf_basis : ∀ p : Fin Nb, ∀ σ : Bool,
      f (spinOrbitalBasis Nb (toLex (p, σ))) =
        ∑ κ : Fin Nb, (Φ κ p : ℂ) • spinOrbitalBasis Nb (toLex (κ, σ)) := by
    intro p σ
    simp [f]
  have hf_inv : ∀ κ : Fin Nb, ∀ σ : Bool,
      ∑ p : Fin Nb, (Φ κ p : ℂ) • f (spinOrbitalBasis Nb (toLex (p, σ))) =
        spinOrbitalBasis Nb (toLex (κ, σ)) := by
    intro κ σ
    simp only [hf_basis, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    rw [Finset.sum_eq_single κ]
    · have h11 : ∑ p : Fin Nb, (Φ κ p : ℂ) * (Φ κ p : ℂ) = 1 := by
        have hab := congrArg (Complex.ofReal : ℝ → ℂ) (congrFun (congrFun hOrth κ) κ)
        rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.ofReal_one, Complex.ofReal_sum] at hab
        simpa [Matrix.transpose_apply] using hab
      rw [h11, one_smul]
    · intro μ _ hμ
      have h0 : ∑ p : Fin Nb, (Φ κ p : ℂ) * (Φ μ p : ℂ) = 0 := by
        have hab := congrArg (Complex.ofReal : ℝ → ℂ) (congrFun (congrFun hOrth κ) μ)
        rw [Matrix.mul_apply, Matrix.one_apply_ne hμ.symm, Complex.ofReal_zero, Complex.ofReal_sum]
          at hab
        simpa [Matrix.transpose_apply] using hab
      rw [h0, zero_smul]
    · exact fun h ↦ False.elim (h (Finset.mem_univ κ))
  have hCreate : ∀ κ : Fin Nb, ∀ σ : Bool, ∀ x : FermionFockSpace Nb,
      fermionCreate (toLex (κ, σ)) (ExteriorAlgebra.map f x) =
        ∑ p : Fin Nb, (Φ κ p : ℂ) • ExteriorAlgebra.map f (fermionCreate (toLex (p, σ)) x) := by
    intro κ σ x
    rw [fermionCreate_apply, ← hf_inv κ σ, map_sum]
    simp only [map_smul, Finset.sum_mul, smul_mul_assoc]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    change ExteriorAlgebra.ι ℂ (f _) * (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (ExteriorAlgebra.ι ℂ _ * x)
    rw [← ExteriorAlgebra.map_apply_ι, ← map_mul]
  have hAnnihilate : ∀ μ : Fin Nb, ∀ σ : Bool, ∀ x : FermionFockSpace Nb,
      fermionAnnihilate (toLex (μ, σ)) (ExteriorAlgebra.map f x) =
        ∑ q : Fin Nb, (Φ μ q : ℂ) •
          ExteriorAlgebra.map f (fermionAnnihilate (toLex (q, σ)) x) := by
    intro μ σ x
    rw [fermionAnnihilate_def, ExteriorAlgebra.contractLeft_map]
    have hd : ((spinOrbitalBasis Nb).coord (toLex (μ, σ))).comp f =
        ∑ q : Fin Nb, (Φ μ q : ℂ) • (spinOrbitalBasis Nb).coord (toLex (q, σ)) := by
      apply (spinOrbitalBasis Nb).ext
      intro r
      obtain ⟨⟨q₀, τ⟩, hr⟩ : ∃ pair : Fin Nb × Bool, r = toLex pair := ⟨ofLex r, rfl⟩
      rw [hr]
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, hf_basis,
        map_sum, map_smul, smul_eq_mul]
      have hcoord_eval : ∀ (a b : Fin Nb) (σ₁ σ₂ : Bool),
          ((spinOrbitalBasis Nb).coord (toLex (a, σ₁)))
            (spinOrbitalBasis Nb (toLex (b, σ₂))) =
            if b = a ∧ σ₂ = σ₁ then 1 else 0 := by
        intro a b σ₁ σ₂
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        simp [Prod.ext_iff]
      simp only [hcoord_eval]
      by_cases hτ : τ = σ
      · subst hτ
        have lhs_eq : (∑ x_1 : Fin Nb, (Φ x_1 q₀ : ℂ) *
            if x_1 = μ ∧ τ = τ then (1 : ℂ) else 0) = (Φ μ q₀ : ℂ) := by
          rw [Finset.sum_eq_single μ]
          · simp
          · intro x_1 _ hx; simp [hx]
          · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ μ))
        have rhs_eq : (∑ x_1 : Fin Nb, (Φ μ x_1 : ℂ) *
            if q₀ = x_1 ∧ τ = τ then (1 : ℂ) else 0) = (Φ μ q₀ : ℂ) := by
          rw [Finset.sum_eq_single q₀]
          · simp
          · intro x_1 _ hx; simp [hx.symm]
          · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ q₀))
        exact lhs_eq.trans rhs_eq.symm
      · simp [hτ]
    rw [hd, map_sum]
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, fermionAnnihilate_def]
  have hExcite : ∀ κ μ : Fin Nb, ∀ x : FermionFockSpace Nb,
      spinSummedExcite κ μ (ExteriorAlgebra.map f x) =
        ∑ p : Fin Nb, ∑ q : Fin Nb, ((Φ κ p * Φ μ q : ℝ) : ℂ) •
          ExteriorAlgebra.map f (spinSummedExcite p q x) := by
    intro κ μ x
    simp only [spinSummedExcite_def, LinearMap.sum_apply, LinearMap.comp_apply, hAnnihilate,
      map_sum, map_smul, hCreate, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Complex.ofReal_mul, mul_comm (Φ μ q : ℂ) (Φ κ p : ℂ), ← Finset.smul_sum, ← map_sum]
  have hOne : fockOneBodyMatrix h ∘ₗ fockOrbitalTransform Φ =
      fockOrbitalTransform Φ ∘ₗ fockOneBody ε₀ := by
    refine LinearMap.ext fun x ↦ ?_
    change fockOneBodyMatrix h (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (fockOneBody ε₀ x)
    have hOneMat : fockOneBodyMatrix h (ExteriorAlgebra.map f x) =
        ∑ κ : Fin Nb, ∑ l : Fin Nb, h κ l • spinSummedExcite κ l (ExteriorAlgebra.map f x) := by
      simp [fockOneBodyMatrix_def, spinSummedExcite_def]
    rw [hOneMat]
    simp only [hExcite, Finset.smul_sum, smul_smul]
    have hswap : (∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ p : Fin Nb, ∑ q : Fin Nb,
          (h κ l * ((Φ κ p : ℂ) * (Φ l q : ℂ))) •
            ExteriorAlgebra.map f (spinSummedExcite p q x)) =
        ∑ p : Fin Nb, ∑ q : Fin Nb,
          (∑ κ : Fin Nb, ∑ l : Fin Nb, (Φ κ p : ℂ) * h κ l * (Φ l q : ℂ)) •
            ExteriorAlgebra.map f (spinSummedExcite p q x) := by
      rw [sum4_swap_pairs]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp_rw [← Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp only [Complex.ofReal_mul]
    rw [hswap]
    have hEntry : ∀ p q : Fin Nb,
        (∑ κ : Fin Nb, ∑ l : Fin Nb, (Φ κ p : ℂ) * h κ l * (Φ l q : ℂ)) =
          Matrix.diagonal (fun r ↦ (ε₀ r : ℂ)) p q := by
      intro p q
      rw [← hDiag]
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hEntry]
    rw [fockOneBody_def]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p]
    · simp [spinSummedExcite_def]
    · intro q _ hq; simp [Matrix.diagonal_apply_ne _ hq.symm]
    · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ p))
  have hTwo : fockTwoBody V ∘ₗ fockOrbitalTransform Φ =
      fockOrbitalTransform Φ ∘ₗ fockTwoBody (V.transform Φ) := by
    refine LinearMap.ext fun x ↦ ?_
    change fockTwoBody V (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (fockTwoBody (V.transform Φ) x)
    rw [fockTwoBody_eq_spinSummedExcite, fockTwoBody_eq_spinSummedExcite]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      map_smul, map_sum, map_sub]
    refine congrArg (((1 / 2 : ℝ) : ℂ) • ·) ?_
    simp only [smul_sub, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ ?_
    · let G : Fin Nb → Fin Nb → Fin Nb → Fin Nb → FermionFockSpace Nb := fun p q r s ↦
        ExteriorAlgebra.map f (spinSummedExcite p q (spinSummedExcite r s x))
      have hL : (∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
            (V κ μ l ν : ℂ) •
              spinSummedExcite κ μ (spinSummedExcite l ν (ExteriorAlgebra.map f x))) =
          ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
            ∑ p : Fin Nb, ∑ q : Fin Nb, ∑ r : Fin Nb, ∑ s : Fin Nb,
              ((V κ μ l ν * Φ κ p * Φ μ q * Φ l r * Φ ν s : ℝ) : ℂ) • G p q r s := by
        refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦
          Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [hExcite l ν x]
        simp only [map_sum, map_smul, hExcite, Finset.smul_sum, smul_smul]
        rw [sum4_swap_pairs]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        simp only [Complex.ofReal_mul]; ring
      exact hL.trans (sum8_transform_module V Φ G)
    · let H : Fin Nb → Fin Nb → FermionFockSpace Nb := fun p s ↦
        ExteriorAlgebra.map f (spinSummedExcite p s x)
      have hL : (∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
            (V κ μ l ν : ℂ) •
              ((if μ = l then spinSummedExcite κ ν else 0) (ExteriorAlgebra.map f x))) =
          ∑ κ : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
            ∑ p : Fin Nb, ∑ s : Fin Nb,
              ((V κ μ μ ν * Φ κ p * Φ ν s : ℝ) : ℂ) • H p s := by
        have hcol : ∀ κ : Fin Nb,
            (∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb,
              (V κ μ l ν : ℂ) •
                ((if μ = l then spinSummedExcite κ ν else 0) (ExteriorAlgebra.map f x))) =
              ∑ μ : Fin Nb, ∑ ν : Fin Nb,
                (V κ μ μ ν : ℂ) • spinSummedExcite κ ν (ExteriorAlgebra.map f x) := by
          intro κ
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [Finset.sum_eq_single μ]
          · simp
          · intro l _ hl; simp [hl.symm]
          · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ μ))
        simp_rw [hcol, hExcite, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun μ _ ↦
          Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun p _ ↦
            Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        simp only [Complex.ofReal_mul]; ring
      have hR : (∑ p : Fin Nb, ∑ r : Fin Nb, ∑ q : Fin Nb, ∑ s : Fin Nb,
            (V.transform Φ p q r s : ℂ) •
              ExteriorAlgebra.map f ((if q = r then spinSummedExcite p s else 0) x)) =
          ∑ p : Fin Nb, ∑ r : Fin Nb, ∑ q : Fin Nb, ∑ s : Fin Nb,
            (V.transform Φ p q r s : ℂ) • (if q = r then H p s else 0) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hqr : q = r
        · subst hqr; simp [H]
        · simp [hqr]
      exact (hL.trans (sum4_delta_transform_module V Φ hOrth H)).trans hR.symm
  rw [fockGeneralHamiltonian_def, fockHamiltonian_def, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul, hOne, hTwo]

end Papers.arxiv_2506_16420

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable
   multicomponent spinless fermions", arXiv:2502.05455 (v2), https://arxiv.org/abs/2502.05455v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Spinless Fermion CAR Algebra, Finite and Infinite Fock Spaces, and Mode Diagonalization

Defines the abstract canonical anticommutation relation predicate `IsCarFamily`, finite-lattice
mode operators `modeAnnihilate` / `modeCreate`, and bilinear Hamiltonian diagonalization
(`(2.15)`–`(2.20)`, `(3.15)`–`(3.20)`, `(4.19)`), plus concrete realizations on both the finite
Fock Hilbert space `FiniteFockSpace I` (bridging `TauCeti`'s exterior algebra
creation/contraction operators) and the infinite-lattice Hilbert space
`FockSpace I := lp (fun _ : Finset I ↦ ℝ) 2` (with bounded smeared operators for the Meixner
semi-infinite lattice in §3.2).

## Formalization Notes

All lattice Hamiltonians and orthogonal eigenfunctions in `arXiv:2502.05455v2` are real-valued.
The abstract CAR algebra definitions and diagonalization theorems (`IsCarFamily`,
`fermionHamiltonian_diag`, `fermionHamiltonian_comm_create`, `fermionHamiltonian_comm_annihilate`)
hold over any `ℝ`-algebra `[Ring A] [Algebra ℝ A]` (including complex operator algebras), while
the concrete Fock Hilbert spaces `FiniteFockSpace` and `FockSpace` are instantiated over `ℝ`.
-/

namespace Papers.arxiv_2502_05455

open scoped InnerProductSpace Matrix

public section

noncomputable section

/-- Canonical anticommutation relations `{c_x, c_y†} = δ_{xy}`, `{c_x, c_y} = 0`,
`{c_x†, c_y†} = 0` (`(2.15)`). -/
structure IsCarFamily {I A : Type*} [DecidableEq I] [Ring A] (c cDag : I → A) : Prop where
  /-- Creation-annihilation anticommutator `{c_x, c_y†} = δ_{xy}`. -/
  anticomm_create_annihilate : ∀ x y, c x * cDag y + cDag y * c x = if x = y then 1 else 0
  /-- Annihilator anticommutator `{c_x, c_y} = 0`. -/
  anticomm_annihilate : ∀ x y, c x * c y + c y * c x = 0
  /-- Creator anticommutator `{c_x†, c_y†} = 0`. -/
  anticomm_create : ∀ x y, cDag x * cDag y + cDag y * cDag x = 0

/-- Bilinear spinless fermion Hamiltonian `H_f = ∑_{x, y} c_x† H(x, y) c_y`
(`(2.16)`, `(3.15)`, `(4.19)`). -/
def fermionHamiltonian {I A : Type*} [Fintype I] [Ring A] [Algebra ℝ A]
    (H : I → I → ℝ) (c cDag : I → A) : A :=
  ∑ x, ∑ y, H x y • (cDag x * c y)

theorem fermionHamiltonian_def {I A : Type*} [Fintype I] [Ring A] [Algebra ℝ A]
    (H : I → I → ℝ) (c cDag : I → A) :
    fermionHamiltonian H c cDag = ∑ x, ∑ y, H x y • (cDag x * c y) := (rfl)

/-- Momentum-space annihilator `ĉ_m = ∑_x Φ_m(x) c_x` (`(2.17)`, `(3.16)`). -/
def modeAnnihilate {I A : Type*} [Fintype I] [AddCommMonoid A] [Module ℝ A]
    (Φ : I → I → ℝ) (c : I → A) (m : I) : A :=
  ∑ x, Φ m x • c x

theorem modeAnnihilate_def {I A : Type*} [Fintype I] [AddCommMonoid A] [Module ℝ A]
    (Φ : I → I → ℝ) (c : I → A) (m : I) :
    modeAnnihilate Φ c m = ∑ x, Φ m x • c x := (rfl)

/-- Momentum-space creator `ĉ_m† = ∑_x Φ_m(x) c_x†` (`(2.17)`, `(3.16)`). -/
def modeCreate {I A : Type*} [Fintype I] [AddCommMonoid A] [Module ℝ A]
    (Φ : I → I → ℝ) (cDag : I → A) (m : I) : A :=
  ∑ x, Φ m x • cDag x

theorem modeCreate_def {I A : Type*} [Fintype I] [AddCommMonoid A] [Module ℝ A]
    (Φ : I → I → ℝ) (cDag : I → A) (m : I) :
    modeCreate Φ cDag m = ∑ x, Φ m x • cDag x := (rfl)

theorem modeAnnihilate_inversion {I A : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup A] [Module ℝ A] {Φ : I → I → ℝ}
    (hComp : ∀ x y, ∑ m, Φ m x * Φ m y = if x = y then 1 else 0)
    (c : I → A) (x : I) :
    ∑ m, Φ m x • modeAnnihilate Φ c m = c x := by
  simp_rw [modeAnnihilate_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hComp x, ite_smul, one_smul, zero_smul]
  simp

theorem modeCreate_inversion {I A : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup A] [Module ℝ A] {Φ : I → I → ℝ}
    (hComp : ∀ x y, ∑ m, Φ m x * Φ m y = if x = y then 1 else 0)
    (cDag : I → A) (x : I) :
    ∑ m, Φ m x • modeCreate Φ cDag m = cDag x :=
  modeAnnihilate_inversion hComp cDag x

theorem isCarFamily_mode {I A : Type*} [Fintype I] [DecidableEq I] [Ring A] [Algebra ℝ A]
    {Φ : I → I → ℝ} {c cDag : I → A} (hcar : IsCarFamily c cDag)
    (hOrth : ∀ m m', ∑ x, Φ m x * Φ m' x = if m = m' then 1 else 0) :
    IsCarFamily (modeAnnihilate Φ c) (modeCreate Φ cDag) := by
  refine ⟨fun m m' ↦ ?_, fun m m' ↦ ?_, fun m m' ↦ ?_⟩
  · simp only [modeAnnihilate_def, modeCreate_def, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
    nth_rw 1 [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib, mul_comm (Φ m' _) (Φ m _), ← smul_add,
      hcar.anticomm_create_annihilate]
    have hdiag : ∀ y : I,
        (∑ x : I, (Φ m y * Φ m' x) • (if y = x then (1 : A) else 0)) =
          (Φ m y * Φ m' y) • (1 : A) := by
      intro y
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hyx; simp [hyx.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    simp_rw [hdiag, ← Finset.sum_smul, hOrth m m', ite_smul, one_smul, zero_smul]
  · simp only [modeAnnihilate_def, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
    nth_rw 1 [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib, mul_comm (Φ m' _) (Φ m _), ← smul_add,
      hcar.anticomm_annihilate, smul_zero, Finset.sum_const_zero]
  · simp only [modeCreate_def, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
    nth_rw 1 [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib, mul_comm (Φ m' _) (Φ m _), ← smul_add,
      hcar.anticomm_create, smul_zero, Finset.sum_const_zero]

private lemma orth_of_comp {I : Type*} [Fintype I] [DecidableEq I] {Φ : I → I → ℝ}
    (hComp : ∀ x y, ∑ m, Φ m x * Φ m y = if x = y then 1 else 0) :
    ∀ m m', ∑ x, Φ m x * Φ m' x = if m = m' then 1 else 0 := by
  let M : Matrix I I ℝ := Matrix.of fun m x ↦ Φ m x
  have hMTM : Mᵀ * M = 1 := by
    ext x y
    simpa [M, Matrix.mul_apply, Matrix.one_apply] using hComp x y
  have hMMT : M * Mᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hMTM
  intro m m'
  simpa [M, Matrix.mul_apply, Matrix.one_apply] using
    congrArg (fun A : Matrix I I ℝ ↦ A m m') hMMT

theorem fermionHamiltonian_diag {I A : Type*} [Fintype I] [DecidableEq I] [Ring A] [Algebra ℝ A]
    {Φ : I → I → ℝ} {H : I → I → ℝ} {E : I → ℝ}
    (hComp : ∀ x y, ∑ m, Φ m x * Φ m y = if x = y then 1 else 0)
    (hEig : ∀ x m, ∑ y, H x y * Φ m y = E m * Φ m x)
    (c cDag : I → A) :
    fermionHamiltonian H c cDag =
      ∑ m, E m • (modeCreate Φ cDag m * modeAnnihilate Φ c m) := by
  have hOrth := orth_of_comp hComp
  rw [fermionHamiltonian_def]
  have hexpand : ∀ x y : I,
      H x y • (cDag x * c y) =
        ∑ m, ∑ m', (Φ m x * H x y * Φ m' y) •
          (modeCreate Φ cDag m * modeAnnihilate Φ c m') := by
    intro x y
    nth_rw 1 [← modeCreate_inversion hComp cDag x, ← modeAnnihilate_inversion hComp c y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
    ring_nf
  simp_rw [hexpand]
  have h1 : ∀ x : I,
      (∑ y : I, ∑ m : I, ∑ m' : I, (Φ m x * H x y * Φ m' y) •
          (modeCreate Φ cDag m * modeAnnihilate Φ c m')) =
        ∑ m : I, ∑ y : I, ∑ m' : I, (Φ m x * H x y * Φ m' y) •
          (modeCreate Φ cDag m * modeAnnihilate Φ c m') := fun _ ↦ Finset.sum_comm
  have h2 : ∀ x m : I,
      (∑ y : I, ∑ m' : I, (Φ m x * H x y * Φ m' y) •
          (modeCreate Φ cDag m * modeAnnihilate Φ c m')) =
        ∑ m' : I, ∑ y : I, (Φ m x * H x y * Φ m' y) •
          (modeCreate Φ cDag m * modeAnnihilate Φ c m') := fun _ _ ↦ Finset.sum_comm
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  have h3 : ∀ m : I,
      (∑ x : I, ∑ m' : I, ∑ y : I, (Φ m x * H x y * Φ m' y) •
          (modeCreate Φ cDag m * modeAnnihilate Φ c m')) =
        ∑ m' : I, ∑ x : I, ∑ y : I, (Φ m x * H x y * Φ m' y) •
          (modeCreate Φ cDag m * modeAnnihilate Φ c m') := fun _ ↦ Finset.sum_comm
  simp_rw [h3]
  have hcollapse : ∀ m m' : I,
      (∑ x, ∑ y, (Φ m x * H x y * Φ m' y) • (modeCreate Φ cDag m * modeAnnihilate Φ c m')) =
        if m = m' then E m' • (modeCreate Φ cDag m * modeAnnihilate Φ c m') else 0 := by
    intro m m'
    simp_rw [← Finset.sum_smul, mul_assoc, ← Finset.mul_sum, hEig _ m']
    have hs : (∑ x, Φ m x * (E m' * Φ m' x)) = E m' * (if m = m' then 1 else 0) := by
      calc
        ∑ x, Φ m x * (E m' * Φ m' x) = E m' * ∑ x, Φ m x * Φ m' x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
        _ = E m' * (if m = m' then 1 else 0) := by rw [hOrth m m']
    rw [hs]
    split_ifs <;> simp
  simp_rw [hcollapse]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' _ hmm'; simp [hmm'.symm]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private lemma comm_mul_car {A : Type*} [Ring A] (a b c : A) :
    (a * b) * c - c * (a * b) = a * (b * c + c * b) - (a * c + c * a) * b := by
  noncomm_ring

theorem fermionHamiltonian_comm_create {I A : Type*} [Fintype I] [DecidableEq I]
    [Ring A] [Algebra ℝ A] {Φ : I → I → ℝ} {H : I → I → ℝ} {E : I → ℝ}
    {c cDag : I → A} (hcar : IsCarFamily c cDag)
    (hComp : ∀ x y, ∑ m, Φ m x * Φ m y = if x = y then 1 else 0)
    (hEig : ∀ x m, ∑ y, H x y * Φ m y = E m * Φ m x) (m : I) :
    fermionHamiltonian H c cDag * modeCreate Φ cDag m -
        modeCreate Φ cDag m * fermionHamiltonian H c cDag =
      E m • modeCreate Φ cDag m := by
  have hOrth := orth_of_comp hComp
  have hmode := isCarFamily_mode hcar hOrth
  rw [fermionHamiltonian_diag hComp hEig, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ m',
      (E m' • (modeCreate Φ cDag m' * modeAnnihilate Φ c m')) * modeCreate Φ cDag m -
        modeCreate Φ cDag m * (E m' • (modeCreate Φ cDag m' * modeAnnihilate Φ c m')) =
      if m' = m then E m • modeCreate Φ cDag m else 0 := by
    intro m'
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, comm_mul_car,
      hmode.anticomm_create_annihilate m' m, hmode.anticomm_create m' m, zero_mul, sub_zero]
    split_ifs with hmm'
    · subst hmm'; simp
    · simp
  simp_rw [hterm]
  simp

theorem fermionHamiltonian_comm_annihilate {I A : Type*} [Fintype I] [DecidableEq I]
    [Ring A] [Algebra ℝ A] {Φ : I → I → ℝ} {H : I → I → ℝ} {E : I → ℝ}
    {c cDag : I → A} (hcar : IsCarFamily c cDag)
    (hComp : ∀ x y, ∑ m, Φ m x * Φ m y = if x = y then 1 else 0)
    (hEig : ∀ x m, ∑ y, H x y * Φ m y = E m * Φ m x) (m : I) :
    fermionHamiltonian H c cDag * modeAnnihilate Φ c m -
        modeAnnihilate Φ c m * fermionHamiltonian H c cDag =
      -(E m) • modeAnnihilate Φ c m := by
  have hOrth := orth_of_comp hComp
  have hmode := isCarFamily_mode hcar hOrth
  rw [fermionHamiltonian_diag hComp hEig, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ m',
      (E m' • (modeCreate Φ cDag m' * modeAnnihilate Φ c m')) * modeAnnihilate Φ c m -
        modeAnnihilate Φ c m * (E m' • (modeCreate Φ cDag m' * modeAnnihilate Φ c m')) =
      if m' = m then -(E m) • modeAnnihilate Φ c m else 0 := by
    intro m'
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, comm_mul_car,
      hmode.anticomm_annihilate m' m, mul_zero, zero_sub]
    have hcar' : modeCreate Φ cDag m' * modeAnnihilate Φ c m +
        modeAnnihilate Φ c m * modeCreate Φ cDag m' = if m = m' then 1 else 0 := by
      rw [add_comm]
      exact hmode.anticomm_create_annihilate m m'
    rw [hcar']
    by_cases hmm' : m' = m
    · subst hmm'; simp [neg_smul]
    · simp [hmm', Ne.symm hmm']
  simp_rw [hterm]
  simp

/-! ## Finite-Lattice Concrete Fock Space (`EuclideanSpace ℝ (Finset I)`) -/

/-- Finite-lattice spinless fermion Fock Hilbert space `EuclideanSpace ℝ (Finset I)`. -/
abbrev FiniteFockSpace (I : Type*) : Type _ :=
  EuclideanSpace ℝ (Finset I)

/-- Creation operator on `FiniteFockSpace I` induced by `Module.Basis.exteriorCreation`. -/
def finiteFockCreate {I : Type*} [Fintype I] [LinearOrder I] (i : I) :
    FiniteFockSpace I →L[ℝ] FiniteFockSpace I :=
  let e : FiniteFockSpace I ≃ₗ[ℝ] (Finset I → ℝ) :=
    (EuclideanSpace.equiv (Finset I) ℝ).toLinearEquiv
  LinearMap.toContinuousLinearMap (e.symm.conj ((Pi.basisFun ℝ I).exteriorCreation i))

/-- Annihilation operator on `FiniteFockSpace I` induced by `Module.Basis.exteriorContraction`. -/
def finiteFockAnnihilate {I : Type*} [Fintype I] [LinearOrder I] (i : I) :
    FiniteFockSpace I →L[ℝ] FiniteFockSpace I :=
  let e : FiniteFockSpace I ≃ₗ[ℝ] (Finset I → ℝ) :=
    (EuclideanSpace.equiv (Finset I) ℝ).toLinearEquiv
  LinearMap.toContinuousLinearMap (e.symm.conj ((Pi.basisFun ℝ I).exteriorContraction i))

theorem finiteFockCreate_apply {I : Type*} [Fintype I] [LinearOrder I]
    (i : I) (φ : FiniteFockSpace I) (s : Finset I) :
    finiteFockCreate i φ s =
      if i ∈ s then TauCeti.ExteriorAlgebra.basisEraseSign i s • φ (s.erase i) else 0 := by
  simp [finiteFockCreate, LinearEquiv.conj_apply]

theorem finiteFockAnnihilate_apply {I : Type*} [Fintype I] [LinearOrder I]
    (i : I) (φ : FiniteFockSpace I) (s : Finset I) :
    finiteFockAnnihilate i φ s =
      if i ∈ s then 0
      else TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) • φ (insert i s) := by
  simp [finiteFockAnnihilate, LinearEquiv.conj_apply]

theorem isCarFamily_finiteFock {I : Type*} [Fintype I] [LinearOrder I] :
    IsCarFamily (finiteFockAnnihilate (I := I)) finiteFockCreate := by
  let e := (EuclideanSpace.equiv (Finset I) ℝ).toLinearEquiv
  let b := Pi.basisFun ℝ I
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext φ s
    have hcar := b.exteriorCreation_mul_exteriorContraction_add_swap y x
    have hval := LinearMap.congr_fun (congrArg (fun T ↦ e.symm.conj T) hcar) φ
    have hconj : e.symm.conj (b.exteriorCreation y * b.exteriorContraction x +
        b.exteriorContraction x * b.exteriorCreation y) φ =
        (finiteFockCreate y * finiteFockAnnihilate x +
          finiteFockAnnihilate x * finiteFockCreate y) φ := rfl
    rw [hconj] at hval
    have heq := congrArg (fun f : FiniteFockSpace I ↦ f s) hval
    rw [add_comm (finiteFockAnnihilate x * finiteFockCreate y) _]
    by_cases hxy : x = y
    · subst hxy; simpa using heq
    · simpa [Ne.symm hxy, hxy] using heq
  · ext φ s
    have hcar := b.exteriorContraction_mul_exteriorContraction_add_swap x y
    have hval := LinearMap.congr_fun (congrArg (fun T ↦ e.symm.conj T) hcar) φ
    have hconj : e.symm.conj (b.exteriorContraction x * b.exteriorContraction y +
        b.exteriorContraction y * b.exteriorContraction x) φ =
        (finiteFockAnnihilate x * finiteFockAnnihilate y +
          finiteFockAnnihilate y * finiteFockAnnihilate x) φ := rfl
    rw [hconj] at hval
    simpa using congrArg (fun f : FiniteFockSpace I ↦ f s) hval
  · ext φ s
    have hcar := b.exteriorCreation_mul_exteriorCreation_add_swap x y
    have hval := LinearMap.congr_fun (congrArg (fun T ↦ e.symm.conj T) hcar) φ
    have hconj : e.symm.conj (b.exteriorCreation x * b.exteriorCreation y +
        b.exteriorCreation y * b.exteriorCreation x) φ =
        (finiteFockCreate x * finiteFockCreate y +
          finiteFockCreate y * finiteFockCreate x) φ := rfl
    rw [hconj] at hval
    simpa using congrArg (fun f : FiniteFockSpace I ↦ f s) hval

theorem finiteFockCreate_adjoint {I : Type*} [Fintype I] [LinearOrder I] (i : I) :
    ContinuousLinearMap.adjoint (finiteFockCreate i) = finiteFockAnnihilate i := by
  have hadj : finiteFockAnnihilate i = ContinuousLinearMap.adjoint (finiteFockCreate i) := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro φ ψ
    simp only [PiLp.inner_apply, real_inner_eq_re_inner, RCLike.re_to_real]
    have hsum := (Pi.basisFun ℝ I).sum_exteriorCreation_apply_mul i
      (EuclideanSpace.equiv (Finset I) ℝ ψ) (EuclideanSpace.equiv (Finset I) ℝ φ)
    simpa [finiteFockCreate_apply, finiteFockAnnihilate_apply,
      (Pi.basisFun ℝ I).exteriorCreation_apply, (Pi.basisFun ℝ I).exteriorContraction_apply,
      mul_comm] using hsum.symm
  exact hadj.symm

theorem finiteFockAnnihilate_adjoint {I : Type*} [Fintype I] [LinearOrder I] (i : I) :
    ContinuousLinearMap.adjoint (finiteFockAnnihilate i) = finiteFockCreate i := by
  rw [← finiteFockCreate_adjoint, ContinuousLinearMap.adjoint_adjoint]

theorem isSelfAdjoint_finiteFockHamiltonian {I : Type*} [Fintype I] [LinearOrder I]
    {H : I → I → ℝ} (hH : ∀ x y, H x y = H y x) :
    IsSelfAdjoint (fermionHamiltonian H (finiteFockAnnihilate (I := I)) finiteFockCreate) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', fermionHamiltonian_def, map_sum]
  simp_rw [map_sum, map_smul, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    finiteFockCreate_adjoint, finiteFockAnnihilate_adjoint, ← ContinuousLinearMap.mul_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hH y x]

/-! ## Infinite-Lattice $\ell^2$ Fock Space (`lp (fun _ : Finset I ↦ ℝ) 2`) -/

/-- Infinite-lattice spinless fermion Fock Hilbert space `ℓ²(Finset I, ℝ)`. -/
abbrev FockSpace (I : Type*) : Type _ :=
  lp (fun _ : Finset I ↦ ℝ) 2

private def eraseSignReal {I : Type*} [LinearOrder I] (i : I) (s : Finset I) : ℝ :=
  ((TauCeti.ExteriorAlgebra.basisEraseSign i s : ℤ) : ℝ)

private lemma eraseSignReal_sq {I : Type*} [LinearOrder I] (i : I) (s : Finset I) :
    eraseSignReal i s * eraseSignReal i s = 1 := by
  unfold eraseSignReal
  rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign i s) with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

private lemma abs_eraseSignReal {I : Type*} [LinearOrder I] (i : I) (s : Finset I) :
    |eraseSignReal i s| = 1 := by
  unfold eraseSignReal
  rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign i s) with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

private lemma eraseSignReal_insert_self {I : Type*} [LinearOrder I] (i : I) (s : Finset I) :
    eraseSignReal i (insert i s) = eraseSignReal i s := by
  simp only [eraseSignReal, TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hfilt : (insert i s).filter (fun k ↦ k < i) = s.filter (fun k ↦ k < i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hk, hki⟩
      · exact absurd hki (lt_irrefl k)
      · exact ⟨hk, hki⟩
    · rintro ⟨hk, hki⟩
      exact ⟨Or.inr hk, hki⟩
  rw [hfilt]

private lemma eraseSignReal_erase_self {I : Type*} [LinearOrder I] (i : I) (s : Finset I) :
    eraseSignReal i (s.erase i) = eraseSignReal i s := by
  by_cases hi : i ∈ s
  · rw [← eraseSignReal_insert_self i (s.erase i), Finset.insert_erase hi]
  · rw [Finset.erase_eq_of_notMem hi]

private lemma eraseSignReal_insert_of_lt {I : Type*} [LinearOrder I] {i j : I} (hij : i < j)
    (s : Finset I) : eraseSignReal i (insert j s) = eraseSignReal i s := by
  simp only [eraseSignReal, TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hfilt : (insert j s).filter (fun k ↦ k < i) = s.filter (fun k ↦ k < i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hk, hki⟩
      · exact absurd (hij.trans hki) (lt_irrefl i)
      · exact ⟨hk, hki⟩
    · rintro ⟨hk, hki⟩
      exact ⟨Or.inr hk, hki⟩
  rw [hfilt]

private lemma eraseSignReal_insert_of_gt {I : Type*} [LinearOrder I] {i j : I} (hji : j < i)
    (s : Finset I) (hj : j ∉ s) : eraseSignReal i (insert j s) = -eraseSignReal i s := by
  simp only [eraseSignReal, TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hfilt : (insert j s).filter (fun k ↦ k < i) = insert j (s.filter (fun k ↦ k < i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert]
    aesop
  rw [hfilt, Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
  push_cast
  ring

private lemma eraseSignReal_pair_anticomm {I : Type*} [LinearOrder I] {i j : I} (hij : i ≠ j)
    (t : Finset I) (hi : i ∉ t) (hj : j ∉ t) :
    eraseSignReal i t * eraseSignReal j (insert i t) +
        eraseSignReal j t * eraseSignReal i (insert j t) = 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [eraseSignReal_insert_of_gt h t hi, eraseSignReal_insert_of_lt h]
    ring
  · exact absurd rfl hij
  · rw [eraseSignReal_insert_of_lt h, eraseSignReal_insert_of_gt h t hj]
    ring

private def fockCreateFun {I : Type*} [LinearOrder I] (i : I) (φ : Finset I → ℝ)
    (s : Finset I) : ℝ :=
  if i ∈ s then eraseSignReal i s * φ (s.erase i) else 0

private def fockAnnihilateFun {I : Type*} [LinearOrder I] (i : I) (φ : Finset I → ℝ)
    (s : Finset I) : ℝ :=
  if i ∈ s then 0 else eraseSignReal i (insert i s) * φ (insert i s)

private lemma sum_rpow_two_fockCreateFun_le {I : Type*} [LinearOrder I] (i : I) (φ : FockSpace I)
    (S : Finset (Finset I)) :
    ∑ s ∈ S, ‖fockCreateFun i φ s‖ ^ (2 : ℝ) ≤ ‖φ‖ ^ (2 : ℝ) := by
  have hsum_eq :
      (∑ s ∈ S, ‖fockCreateFun i φ s‖ ^ (2 : ℝ)) =
        ∑ s ∈ S.filter (fun s ↦ i ∈ s), ‖φ (s.erase i)‖ ^ (2 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hi : i ∈ s
    · simp [fockCreateFun, hi, Real.norm_eq_abs, abs_eraseSignReal]
    · simp [fockCreateFun, hi]
  have hinj : Set.InjOn (fun s : Finset I ↦ s.erase i) (S.filter fun s ↦ i ∈ s) := by
    intro s₁ hs₁ s₂ hs₂ h
    dsimp only at h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hs₁ hs₂
    rw [← Finset.insert_erase hs₁.2, h, Finset.insert_erase hs₂.2]
  have himg :
      (∑ s ∈ S.filter (fun s ↦ i ∈ s), ‖φ (s.erase i)‖ ^ (2 : ℝ)) =
        ∑ t ∈ (S.filter fun s ↦ i ∈ s).image (fun s ↦ s.erase i), ‖φ t‖ ^ (2 : ℝ) :=
    (Finset.sum_image (f := fun t ↦ ‖φ t‖ ^ (2 : ℝ))
      fun s₁ hs₁ s₂ hs₂ h ↦ hinj hs₁ hs₂ h).symm
  have hbound := lp.sum_rpow_le_norm_rpow (by norm_num) φ
    ((S.filter fun s ↦ i ∈ s).image fun s ↦ s.erase i)
  simp only [ENNReal.toReal_ofNat] at hbound
  exact (hsum_eq.trans himg).le.trans hbound

private lemma sum_rpow_two_fockAnnihilateFun_le {I : Type*} [LinearOrder I] (i : I)
    (φ : FockSpace I) (S : Finset (Finset I)) :
    ∑ s ∈ S, ‖fockAnnihilateFun i φ s‖ ^ (2 : ℝ) ≤ ‖φ‖ ^ (2 : ℝ) := by
  have hsum_eq :
      (∑ s ∈ S, ‖fockAnnihilateFun i φ s‖ ^ (2 : ℝ)) =
        ∑ s ∈ S.filter (fun s ↦ i ∉ s), ‖φ (insert i s)‖ ^ (2 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hi : i ∈ s
    · simp [fockAnnihilateFun, hi]
    · simp [fockAnnihilateFun, hi, Real.norm_eq_abs, abs_eraseSignReal]
  have hinj : Set.InjOn (fun s : Finset I ↦ insert i s) (S.filter fun s ↦ i ∉ s) := by
    intro s₁ hs₁ s₂ hs₂ h
    dsimp only at h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hs₁ hs₂
    rw [← Finset.erase_insert hs₁.2, h, Finset.erase_insert hs₂.2]
  have himg :
      (∑ s ∈ S.filter (fun s ↦ i ∉ s), ‖φ (insert i s)‖ ^ (2 : ℝ)) =
        ∑ t ∈ (S.filter fun s ↦ i ∉ s).image (fun s ↦ insert i s), ‖φ t‖ ^ (2 : ℝ) :=
    (Finset.sum_image (f := fun t ↦ ‖φ t‖ ^ (2 : ℝ))
      fun s₁ hs₁ s₂ hs₂ h ↦ hinj hs₁ hs₂ h).symm
  have hbound := lp.sum_rpow_le_norm_rpow (by norm_num) φ
    ((S.filter fun s ↦ i ∉ s).image fun s ↦ insert i s)
  simp only [ENNReal.toReal_ofNat] at hbound
  exact (hsum_eq.trans himg).le.trans hbound

private lemma memℓp_fockCreateFun {I : Type*} [LinearOrder I] (i : I) (φ : FockSpace I) :
    Memℓp (fockCreateFun i φ) 2 := by
  refine memℓp_gen' (C := ‖φ‖ ^ (2 : ℝ)) fun S ↦ ?_
  simp only [ENNReal.toReal_ofNat]
  simpa [Real.rpow_two] using sum_rpow_two_fockCreateFun_le i φ S

private lemma memℓp_fockAnnihilateFun {I : Type*} [LinearOrder I] (i : I) (φ : FockSpace I) :
    Memℓp (fockAnnihilateFun i φ) 2 := by
  refine memℓp_gen' (C := ‖φ‖ ^ (2 : ℝ)) fun S ↦ ?_
  simp only [ENNReal.toReal_ofNat]
  simpa [Real.rpow_two] using sum_rpow_two_fockAnnihilateFun_le i φ S

private lemma norm_le_of_sum_rpow_two_le {α : Type*} (ψ : lp (fun _ : α ↦ ℝ) 2)
    {C : ℝ} (hC : 0 ≤ C) (hsum : ∀ S : Finset α, ∑ a ∈ S, ‖ψ a‖ ^ (2 : ℝ) ≤ C ^ 2) :
    ‖ψ‖ ≤ C := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by simp
  have hnorm_sq : ‖ψ‖ ^ (2 : ℝ) = ∑' a, ‖ψ a‖ ^ (2 : ℝ) := by
    simpa [ENNReal.toReal_ofNat] using lp.norm_rpow_eq_tsum hp ψ
  have hsumm : Summable fun a ↦ ‖ψ a‖ ^ (2 : ℝ) := by
    simpa [ENNReal.toReal_ofNat] using (lp.memℓp ψ).summable hp
  have htsum : ∑' a, ‖ψ a‖ ^ (2 : ℝ) ≤ C ^ 2 :=
    Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun S ↦ by simpa using hsum S
  have hsq : ‖ψ‖ ^ 2 ≤ C ^ 2 := by
    simpa [Real.rpow_two] using hnorm_sq.le.trans htsum
  by_contra hlt
  have hlt' : C < ‖ψ‖ := lt_of_not_ge hlt
  have hpos : 0 < (‖ψ‖ - C) * (‖ψ‖ + C) :=
    mul_pos (sub_pos.2 hlt') (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hC hlt') hC)
  have hexp : (‖ψ‖ - C) * (‖ψ‖ + C) = ‖ψ‖ ^ 2 - C ^ 2 := by ring
  have hpos' : 0 < ‖ψ‖ ^ 2 - C ^ 2 := hexp ▸ hpos
  exact absurd hsq (not_le.2 (sub_pos.1 hpos'))

/-- Creation operator on infinite-lattice Fock space `FockSpace I`. -/
def fockCreateCLM {I : Type*} [LinearOrder I] (i : I) :
    FockSpace I →L[ℝ] FockSpace I :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨fockCreateFun i φ, memℓp_fockCreateFun i φ⟩
      map_add' := fun φ ψ ↦ by
        ext s
        simp only [lp.coeFn_add, Pi.add_apply]
        by_cases hi : i ∈ s <;> simp [fockCreateFun, hi, mul_add]
      map_smul' := fun r φ ↦ by
        ext s
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ s <;> simp [fockCreateFun, hi]; ring }
    1
    (fun φ ↦ by
      rw [one_mul]
      refine norm_le_of_sum_rpow_two_le _ (norm_nonneg φ) fun S ↦ ?_
      simpa [Real.rpow_two] using sum_rpow_two_fockCreateFun_le i φ S)

/-- Annihilation operator on infinite-lattice Fock space `FockSpace I`. -/
def fockAnnihilateCLM {I : Type*} [LinearOrder I] (i : I) :
    FockSpace I →L[ℝ] FockSpace I :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨fockAnnihilateFun i φ, memℓp_fockAnnihilateFun i φ⟩
      map_add' := fun φ ψ ↦ by
        ext s
        simp only [lp.coeFn_add, Pi.add_apply]
        by_cases hi : i ∈ s <;> simp [fockAnnihilateFun, hi, mul_add]
      map_smul' := fun r φ ↦ by
        ext s
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ s <;> simp [fockAnnihilateFun, hi]; ring }
    1
    (fun φ ↦ by
      rw [one_mul]
      refine norm_le_of_sum_rpow_two_le _ (norm_nonneg φ) fun S ↦ ?_
      simpa [Real.rpow_two] using sum_rpow_two_fockAnnihilateFun_le i φ S)

@[simp]
theorem fockCreateCLM_apply {I : Type*} [LinearOrder I] (i : I) (φ : FockSpace I)
    (s : Finset I) :
    fockCreateCLM i φ s =
      if i ∈ s then
        ((TauCeti.ExteriorAlgebra.basisEraseSign i s : ℤ) : ℝ) * φ (s.erase i)
      else 0 := (rfl)

@[simp]
theorem fockAnnihilateCLM_apply {I : Type*} [LinearOrder I] (i : I) (φ : FockSpace I)
    (s : Finset I) :
    fockAnnihilateCLM i φ s =
      if i ∈ s then 0
      else ((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤ) : ℝ) *
        φ (insert i s) := (rfl)

theorem norm_fockCreateCLM_le {I : Type*} [LinearOrder I] (i : I) :
    ‖fockCreateCLM i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_fockAnnihilateCLM_le {I : Type*} [LinearOrder I] (i : I) :
    ‖fockAnnihilateCLM i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem inner_fockCreateCLM {I : Type*} [LinearOrder I] (i : I) (φ ψ : FockSpace I) :
    ⟪fockCreateCLM i φ, ψ⟫_ℝ = ⟪φ, fockAnnihilateCLM i ψ⟫_ℝ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  let he : {s : Finset I // i ∈ s} ≃ {t : Finset I // i ∉ t} :=
    { toFun := fun s ↦ ⟨s.1.erase i, Finset.notMem_erase i s.1⟩
      invFun := fun t ↦ ⟨insert i t.1, Finset.mem_insert_self i t.1⟩
      left_inv := fun s ↦ Subtype.ext (Finset.insert_erase s.2)
      right_inv := fun t ↦ Subtype.ext (Finset.erase_insert t.2) }
  have h1 :
      (∑' s : Finset I, ⟪fockCreateCLM i φ s, ψ s⟫_ℝ) =
        ∑' s : {s : Finset I // i ∈ s},
          eraseSignReal i s.1 * φ (s.1.erase i) * ψ s.1 := by
    rw [← Summable.tsum_subtype_add_tsum_subtype_compl (f := fun s ↦ ⟪fockCreateCLM i φ s, ψ s⟫_ℝ)
      (lp.summable_inner (fockCreateCLM i φ) ψ) {s : Finset I | i ∈ s}]
    have hzero : (∑' s : ({s : Finset I | i ∈ s}ᶜ : Set (Finset I)),
        ⟪fockCreateCLM i φ s.1, ψ s.1⟫_ℝ) = 0 := by
      rw [tsum_congr fun s ↦ ?_, tsum_zero]
      have hs : i ∉ s.1 := s.2
      simp [fockCreateCLM_apply, hs]
    rw [hzero, add_zero]
    refine tsum_congr fun s ↦ ?_
    have hs : i ∈ s.1 := s.2
    simp [fockCreateCLM_apply, eraseSignReal, hs, mul_comm]
  have h2 :
      (∑' t : Finset I, ⟪φ t, fockAnnihilateCLM i ψ t⟫_ℝ) =
        ∑' t : {t : Finset I // i ∉ t},
          eraseSignReal i (insert i t.1) * φ t.1 * ψ (insert i t.1) := by
    rw [← Summable.tsum_subtype_add_tsum_subtype_compl
      (f := fun t ↦ ⟪φ t, fockAnnihilateCLM i ψ t⟫_ℝ)
      (lp.summable_inner φ (fockAnnihilateCLM i ψ)) {t : Finset I | i ∉ t}]
    have hzero : (∑' t : ({t : Finset I | i ∉ t}ᶜ : Set (Finset I)),
        ⟪φ t.1, fockAnnihilateCLM i ψ t.1⟫_ℝ) = 0 := by
      rw [tsum_congr fun t ↦ ?_, tsum_zero]
      have ht : i ∈ t.1 := not_not.mp t.2
      simp [fockAnnihilateCLM_apply, ht]
    rw [hzero, add_zero]
    refine tsum_congr fun t ↦ ?_
    have ht : i ∉ t.1 := t.2
    simp only [Set.mem_ofPred_eq] at ht
    simp [fockAnnihilateCLM_apply, eraseSignReal, ht]
    ring
  rw [h1, h2]
  have heq : (∑' s : {s : Finset I // i ∈ s}, eraseSignReal i s.1 * φ (s.1.erase i) * ψ s.1) =
      ∑' t : {t : Finset I // i ∉ t},
        eraseSignReal i (insert i t.1) * φ t.1 * ψ (insert i t.1) := by
    rw [← (Equiv.tsum_eq he fun t : {t : Finset I // i ∉ t} ↦
      eraseSignReal i (insert i t.1) * φ t.1 * ψ (insert i t.1))]
    refine tsum_congr fun s ↦ ?_
    dsimp [he]
    rw [Finset.insert_erase s.2]
  exact heq

theorem fockCreateCLM_adjoint {I : Type*} [LinearOrder I] (i : I) :
    ContinuousLinearMap.adjoint (fockCreateCLM i) = fockAnnihilateCLM i := by
  have hadj : fockAnnihilateCLM i = ContinuousLinearMap.adjoint (fockCreateCLM i) :=
    (ContinuousLinearMap.eq_adjoint_iff (fockAnnihilateCLM i) (fockCreateCLM i)).2
      fun φ ψ ↦ (real_inner_comm _ _).trans
        ((inner_fockCreateCLM i ψ φ).symm.trans (real_inner_comm _ _))
  exact hadj.symm

theorem fockAnnihilateCLM_adjoint {I : Type*} [LinearOrder I] (i : I) :
    ContinuousLinearMap.adjoint (fockAnnihilateCLM i) = fockCreateCLM i := by
  rw [← fockCreateCLM_adjoint, ContinuousLinearMap.adjoint_adjoint]

theorem isCarFamily_fockCLM {I : Type*} [LinearOrder I] :
    IsCarFamily (fockAnnihilateCLM (I := I)) fockCreateCLM := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · ext φ s
    simp only [add_apply, mul_apply_eq_comp]
    change (if i ∈ s then 0 else eraseSignReal i (insert i s) *
          if j ∈ insert i s then eraseSignReal j (insert i s) * φ ((insert i s).erase j) else 0) +
        (if j ∈ s then eraseSignReal j s *
          if i ∈ s.erase j then 0 else eraseSignReal i (insert i (s.erase j)) *
            φ (insert i (s.erase j)) else 0) =
      (if i = j then (1 : FockSpace I →L[ℝ] FockSpace I) else 0) φ s
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, one_apply_eq_self]
      by_cases hi : i ∈ s
      · simp [hi, Finset.insert_erase hi, ← mul_assoc, eraseSignReal_sq]
      · simp [hi, Finset.erase_insert hi, ← mul_assoc, eraseSignReal_sq]
    · simp only [hij, ↓reduceIte, zero_apply, lp.coeFn_zero, Pi.zero_apply]
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
      · simp [hi, hj, Finset.mem_erase.2 ⟨hij, hi⟩]
      · simp [hi, hj]
      · simp only [hi, ↓reduceIte, hj]
        have hmem : j ∈ insert i s := Finset.mem_insert_of_mem hj
        have hne_mem : i ∉ s.erase j := fun h ↦ hi (Finset.erase_subset j s h)
        simp only [hmem, ↓reduceIte, hne_mem]
        have hset : (insert i s).erase j = insert i (s.erase j) := by
          ext k; simp only [Finset.mem_erase, Finset.mem_insert]; aesop
        rw [hset]
        let t := s.erase j
        have hit : i ∉ t := fun h ↦ hi (Finset.erase_subset j s h)
        have hjt : j ∉ t := Finset.notMem_erase j s
        have hs : s = insert j t := (Finset.insert_erase hj).symm
        rw [hs, Finset.erase_insert hjt]
        have hpair :
            eraseSignReal i (insert i (insert j t)) * eraseSignReal j (insert i (insert j t)) +
              eraseSignReal j (insert j t) * eraseSignReal i (insert i t) = 0 := by
          have hcomm : eraseSignReal j (insert i (insert j t)) = eraseSignReal j (insert i t) := by
            rw [Finset.insert_comm, eraseSignReal_insert_self]
          rw [hcomm, eraseSignReal_insert_self i (insert j t), eraseSignReal_insert_self j t,
            eraseSignReal_insert_self i t]
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · rw [eraseSignReal_insert_of_lt hlt, eraseSignReal_insert_of_gt hlt t hit]; ring
          · exact absurd rfl hij
          · rw [eraseSignReal_insert_of_gt hgt t hjt, eraseSignReal_insert_of_lt hgt]; ring
        linear_combination φ (insert i t) * hpair
      · simp [hi, hj, Ne.symm hij]
  · ext φ s
    simp only [add_apply, mul_apply_eq_comp, zero_apply]
    change (if i ∈ s then 0 else eraseSignReal i (insert i s) *
          if j ∈ insert i s then 0 else eraseSignReal j (insert j (insert i s)) *
            φ (insert j (insert i s))) +
        (if j ∈ s then 0 else eraseSignReal j (insert j s) *
          if i ∈ insert j s then 0 else eraseSignReal i (insert i (insert j s)) *
            φ (insert i (insert j s))) = 0
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ s <;> simp [hi]
    · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
      · have hcomm : insert j (insert i s) = insert i (insert j s) := Finset.insert_comm j i s
        simp only [hi, ↓reduceIte, hj, Finset.mem_insert, hij, false_or, Ne.symm hij]
        rw [eraseSignReal_insert_self i s, eraseSignReal_insert_self j (insert i s),
          eraseSignReal_insert_self j s, eraseSignReal_insert_self i (insert j s), hcomm]
        have hpair := eraseSignReal_pair_anticomm hij s hi hj
        linear_combination φ (insert i (insert j s)) * hpair
  · ext φ s
    simp only [add_apply, mul_apply_eq_comp, zero_apply]
    change (if i ∈ s then eraseSignReal i s *
          if j ∈ s.erase i then eraseSignReal j (s.erase i) * φ ((s.erase i).erase j) else 0
        else 0) +
        (if j ∈ s then eraseSignReal j s *
          if i ∈ s.erase j then eraseSignReal i (s.erase j) * φ ((s.erase j).erase i) else 0
        else 0) = 0
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ s <;> simp [hi]
    · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
      · have hij' : i ∈ s.erase j := Finset.mem_erase.2 ⟨hij, hi⟩
        have hji' : j ∈ s.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
        have hcomm : (s.erase i).erase j = (s.erase j).erase i := Finset.erase_right_comm
        simp only [hi, ↓reduceIte, hj, hji', hij', hcomm]
        let t := (s.erase i).erase j
        have hit : i ∉ t := fun h ↦ Finset.notMem_erase i s (Finset.erase_subset j (s.erase i) h)
        have hjt : j ∉ t := Finset.notMem_erase j (s.erase i)
        have hsi : s.erase i = insert j t := (Finset.insert_erase hji').symm
        have hsj : s.erase j = insert i t := by
          dsimp only [t]
          rw [hcomm]
          exact (Finset.insert_erase hij').symm
        have hpair : eraseSignReal i s * eraseSignReal j (s.erase i) +
            eraseSignReal j s * eraseSignReal i (s.erase j) = 0 := by
          rw [← eraseSignReal_erase_self i s, ← eraseSignReal_erase_self j s, hsj, hsi,
            eraseSignReal_insert_self j t, eraseSignReal_insert_self i t]
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · rw [eraseSignReal_insert_of_gt hlt t hit, eraseSignReal_insert_of_lt hlt]; ring
          · exact absurd rfl hij
          · rw [eraseSignReal_insert_of_lt hgt, eraseSignReal_insert_of_gt hgt t hjt]; ring
        linear_combination φ ((s.erase j).erase i) * hpair
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]

theorem fockCreateCLM_single {I : Type*} [LinearOrder I] (i : I) (s : Finset I) (c : ℝ) :
    fockCreateCLM i (lp.single 2 s c) =
      if i ∈ s then 0
      else ((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤ) : ℝ) •
        lp.single 2 (insert i s) c := by
  ext t
  rw [fockCreateCLM_apply]
  by_cases his : i ∈ s
  · simp only [his, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply]
    by_cases hit : i ∈ t
    · simp only [hit, ↓reduceIte, lp.single_apply, Pi.single_apply]
      by_cases heq : t.erase i = s
      · exact absurd (heq ▸ his) (Finset.notMem_erase i t)
      · simp [heq]
    · simp [hit]
  · simp only [his, ↓reduceIte]
    by_cases hit : i ∈ t
    · have hiff : t.erase i = s ↔ t = insert i s := by
        constructor
        · intro h; rw [← h, Finset.insert_erase hit]
        · intro h; rw [h, Finset.erase_insert his]
      simp only [hit, ↓reduceIte, lp.single_apply, lp.coeFn_smul, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul]
      by_cases h1 : t.erase i = s
      · have h2 : t = insert i s := hiff.1 h1
        simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
      · have h2 : t ≠ insert i s := fun h ↦ h1 (hiff.2 h)
        simp [h1, h2]
    · simp only [hit, ↓reduceIte, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
        Pi.single_apply, smul_eq_mul]
      have hne : t ≠ insert i s := fun h ↦ hit (h ▸ Finset.mem_insert_self i s)
      simp [hne]

theorem fockAnnihilateCLM_single {I : Type*} [LinearOrder I] (i : I) (s : Finset I) (c : ℝ) :
    fockAnnihilateCLM i (lp.single 2 s c) =
      if i ∈ s then
        ((TauCeti.ExteriorAlgebra.basisEraseSign i s : ℤ) : ℝ) •
          lp.single 2 (s.erase i) c
      else 0 := by
  ext t
  rw [fockAnnihilateCLM_apply]
  by_cases his : i ∈ s
  · simp only [his, ↓reduceIte]
    by_cases hit : i ∈ t
    · simp only [hit, ↓reduceIte, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
        Pi.single_apply, smul_eq_mul]
      have hne : t ≠ s.erase i := fun h ↦ absurd hit (h ▸ Finset.notMem_erase i s)
      simp [hne]
    · have hiff : insert i t = s ↔ t = s.erase i := by
        constructor
        · intro h; rw [← h, Finset.erase_insert hit]
        · intro h; rw [h, Finset.insert_erase his]
      simp only [hit, ↓reduceIte, lp.single_apply, lp.coeFn_smul, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul]
      by_cases h1 : insert i t = s
      · have h2 : t = s.erase i := hiff.1 h1
        simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
      · have h2 : t ≠ s.erase i := fun h ↦ h1 (hiff.2 h)
        simp [h1, h2]
  · simp only [his, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply]
    by_cases hit : i ∈ t
    · simp [hit]
    · simp only [hit, ↓reduceIte, lp.single_apply, Pi.single_apply]
      by_cases heq : insert i t = s
      · exact absurd (heq ▸ Finset.mem_insert_self i t) his
      · simp [heq]

/-- Dense algebraic Fock core spanned by finite occupation basis vectors `lp.single 2 s 1`. -/
def fockCore (I : Type*) : Submodule ℝ (FockSpace I) :=
  @Submodule.span ℝ (FockSpace I) _ _ _
    (Set.range fun s : Finset I ↦
      @lp.single (Finset I) (fun _ ↦ ℝ) _ (Classical.decEq _) 2 s (1 : ℝ))

theorem fockCore_dense (I : Type*) :
    (fockCore I).topologicalClosure = ⊤ := by
  classical
  have hon : Orthonormal ℝ (fun s : Finset I ↦ lp.single 2 s (1 : ℝ)) := by
    rw [orthonormal_iff_ite]
    intro s t
    rw [lp.inner_single_left, lp.single_apply]
    by_cases hst : s = t <;> simp [hst]
  have horth : (Submodule.span ℝ
      (Set.range fun s : Finset I ↦ lp.single 2 s (1 : ℝ)))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    ext s
    have hs := hf (lp.single 2 s (1 : ℝ)) (Submodule.subset_span ⟨s, rfl⟩)
    simpa [lp.inner_single_left, RCLike.inner_apply] using hs
  have hd := (HilbertBasis.mkOfOrthogonalEqBot hon horth).dense_span
  have hfc : fockCore I =
      Submodule.span ℝ (Set.range fun s : Finset I ↦ lp.single 2 s (1 : ℝ)) := by
    unfold fockCore
    congr 1
    ext x
    simp only [Set.mem_range]
    refine exists_congr fun s ↦ ?_
    have hsingle : @lp.single (Finset I) (fun _ ↦ ℝ) _ (Classical.decEq _) 2 s (1 : ℝ) =
        lp.single 2 s (1 : ℝ) := by
      ext t
      simp only [lp.single_apply, Pi.single_apply]
      split_ifs <;> rfl
    rw [hsingle]
  rw [hfc]
  rwa [HilbertBasis.coe_mkOfOrthogonalEqBot hon horth] at hd

theorem mem_fockCore_single {I : Type*} [DecidableEq I] (s : Finset I) (c : ℝ) :
    lp.single 2 s c ∈ fockCore I := by
  have hsmul : lp.single 2 s c =
      c • @lp.single (Finset I) (fun _ ↦ ℝ) _ (Classical.decEq _) 2 s (1 : ℝ) := by
    ext t
    simp only [lp.single_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> ring
  rw [hsmul]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨s, rfl⟩)

theorem fockCore_induction {I : Type*} [DecidableEq I] {motive : FockSpace I → Prop}
    (mem : ∀ s : Finset I, motive (lp.single 2 s (1 : ℝ)))
    (zero : motive 0)
    (add : ∀ φ ψ, φ ∈ fockCore I → ψ ∈ fockCore I → motive φ → motive ψ → motive (φ + ψ))
    (smul : ∀ (r : ℝ) φ, φ ∈ fockCore I → motive φ → motive (r • φ))
    {φ : FockSpace I} (hφ : φ ∈ fockCore I) : motive φ := by
  refine Submodule.span_induction (fun ξ hξ ↦ ?_) zero add smul hφ
  rcases hξ with ⟨s, rfl⟩
  have hdec : @lp.single (Finset I) (fun _ ↦ ℝ) _ (Classical.decEq _) 2 s (1 : ℝ) =
      lp.single 2 s (1 : ℝ) := by
    congr 1
    exact Subsingleton.elim _ _
  dsimp only
  rw [hdec]
  exact mem s

/-- Position-space creators preserve the algebraic core `fockCore I`. -/
theorem fockCreateCLM_mem_fockCore {I : Type*} [LinearOrder I] (x : I) {ψ : FockSpace I}
    (hψ : ψ ∈ fockCore I) : fockCreateCLM x ψ ∈ fockCore I := by
  refine fockCore_induction (motive := fun ξ ↦ fockCreateCLM x ξ ∈ fockCore I)
    (fun s ↦ ?_) (by simp)
    (fun φ₁ φ₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r φ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h) hψ
  rw [fockCreateCLM_single]
  split_ifs
  · exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (mem_fockCore_single (insert x s) 1)

/-- Position-space annihilators preserve the algebraic core `fockCore I`. -/
theorem fockAnnihilateCLM_mem_fockCore {I : Type*} [LinearOrder I] (y : I) {ψ : FockSpace I}
    (hψ : ψ ∈ fockCore I) : fockAnnihilateCLM y ψ ∈ fockCore I := by
  refine fockCore_induction (motive := fun ξ ↦ fockAnnihilateCLM y ξ ∈ fockCore I)
    (fun s ↦ ?_) (by simp)
    (fun φ₁ φ₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r φ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h) hψ
  rw [fockAnnihilateCLM_single]
  split_ifs
  · exact Submodule.smul_mem _ _ (mem_fockCore_single (s.erase y) 1)
  · exact Submodule.zero_mem _

/-- Every vector in `fockCore I` is annihilated outside a finite set of sites. -/
theorem exists_finset_fockAnnihilate_eq_zero {I : Type*} [LinearOrder I] {ψ : FockSpace I}
    (hψ : ψ ∈ fockCore I) : ∃ S : Finset I, ∀ y ∉ S, fockAnnihilateCLM y ψ = 0 := by
  refine fockCore_induction
    (motive := fun ξ ↦ ∃ S : Finset I, ∀ y ∉ S, fockAnnihilateCLM y ξ = 0)
    (fun s ↦ ?_) ⟨∅, fun y _ ↦ by simp⟩
    (fun φ₁ φ₂ _ _ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ ↦ ⟨S₁ ∪ S₂, fun y hy ↦ by
      rw [Finset.mem_union, not_or] at hy
      rw [map_add, h₁ y hy.1, h₂ y hy.2, add_zero]⟩)
    (fun r φ _ ⟨S, h⟩ ↦ ⟨S, fun y hy ↦ by rw [map_smul, h y hy, smul_zero]⟩) hψ
  refine ⟨s, fun y hy ↦ ?_⟩
  rw [fockAnnihilateCLM_single, ite_eq_right hy]

private lemma summable_norm_smul_fock {I : Type*} {w : I → ℝ}
    (hw : Summable fun x ↦ |w x|) (op : I → FockSpace I →L[ℝ] FockSpace I)
    (hop : ∀ x, ‖op x‖ ≤ 1) :
    Summable fun x ↦ w x • op x := by
  refine Summable.of_norm_bounded hw fun x ↦ ?_
  calc
    ‖w x • op x‖ = |w x| * ‖op x‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |w x| * 1 := mul_le_mul_of_nonneg_left (hop x) (abs_nonneg _)
    _ = |w x| := mul_one _

private lemma summable_norm_op_smul_fock {I : Type*} {w : I → ℝ}
    (hw : Summable fun x ↦ |w x|) (op : I → FockSpace I →L[ℝ] FockSpace I)
    (hop : ∀ x, ‖op x‖ ≤ 1) :
    Summable fun x ↦ ‖w x • op x‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hw
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hop x)

/-- Norm-convergent smeared annihilator `∑' x, w x • fockAnnihilateCLM x`
for `w ∈ ℓ¹(I)` (`(3.16)`). -/
def smearedAnnihilate {I : Type*} [LinearOrder I] (w : I → ℝ) :
    FockSpace I →L[ℝ] FockSpace I :=
  ∑' x, w x • fockAnnihilateCLM x

/-- Norm-convergent smeared creator `∑' x, w x • fockCreateCLM x`
for `w ∈ ℓ¹(I)` (`(3.16)`). -/
def smearedCreate {I : Type*} [LinearOrder I] (w : I → ℝ) :
    FockSpace I →L[ℝ] FockSpace I :=
  ∑' x, w x • fockCreateCLM x

theorem hasSum_smearedAnnihilate {I : Type*} [LinearOrder I] {w : I → ℝ}
    (hw : Summable fun x ↦ |w x|) :
    HasSum (fun x ↦ w x • fockAnnihilateCLM x) (smearedAnnihilate w) :=
  (summable_norm_smul_fock hw fockAnnihilateCLM norm_fockAnnihilateCLM_le).hasSum

theorem hasSum_smearedCreate {I : Type*} [LinearOrder I] {w : I → ℝ}
    (hw : Summable fun x ↦ |w x|) :
    HasSum (fun x ↦ w x • fockCreateCLM x) (smearedCreate w) :=
  (summable_norm_smul_fock hw fockCreateCLM norm_fockCreateCLM_le).hasSum

theorem norm_smearedAnnihilate_le {I : Type*} [LinearOrder I] {w : I → ℝ}
    (hw : Summable fun x ↦ |w x|) :
    ‖smearedAnnihilate w‖ ≤ ∑' x, |w x| := by
  have hsn : Summable fun x ↦ ‖w x • fockAnnihilateCLM x‖ :=
    summable_norm_op_smul_fock hw fockAnnihilateCLM norm_fockAnnihilateCLM_le
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  refine Summable.tsum_le_tsum (fun x ↦ ?_) hsn hw
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_fockAnnihilateCLM_le x)

theorem norm_smearedCreate_le {I : Type*} [LinearOrder I] {w : I → ℝ}
    (hw : Summable fun x ↦ |w x|) :
    ‖smearedCreate w‖ ≤ ∑' x, |w x| := by
  have hsn : Summable fun x ↦ ‖w x • fockCreateCLM x‖ :=
    summable_norm_op_smul_fock hw fockCreateCLM norm_fockCreateCLM_le
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  refine Summable.tsum_le_tsum (fun x ↦ ?_) hsn hw
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_fockCreateCLM_le x)

theorem smearedCreate_adjoint {I : Type*} [LinearOrder I] {w : I → ℝ}
    (hw : Summable fun x ↦ |w x|) :
    ContinuousLinearMap.adjoint (smearedCreate w) = smearedAnnihilate w := by
  have hadj : smearedAnnihilate w = ContinuousLinearMap.adjoint (smearedCreate w) := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro φ ψ
    have ha : HasSum (fun x ↦ ⟪(w x • fockAnnihilateCLM x) φ, ψ⟫_ℝ)
        ⟪smearedAnnihilate w φ, ψ⟫_ℝ := by
      have ha1 : HasSum (fun x ↦ (w x • fockAnnihilateCLM x) φ) (smearedAnnihilate w φ) :=
        (hasSum_smearedAnnihilate hw).map (ContinuousLinearMap.apply ℝ (FockSpace I) φ)
          (ContinuousLinearMap.apply ℝ (FockSpace I) φ).continuous
      have ha2 : HasSum (fun x ↦ ⟪ψ, (w x • fockAnnihilateCLM x) φ⟫_ℝ)
          ⟪ψ, smearedAnnihilate w φ⟫_ℝ :=
        ha1.map (InnerProductSpace.toDual ℝ (FockSpace I) ψ)
          (InnerProductSpace.toDual ℝ (FockSpace I) ψ).continuous
      simpa only [real_inner_comm] using ha2
    have hc : HasSum (fun x ↦ ⟪φ, (w x • fockCreateCLM x) ψ⟫_ℝ)
        ⟪φ, smearedCreate w ψ⟫_ℝ := by
      have hc1 : HasSum (fun x ↦ (w x • fockCreateCLM x) ψ) (smearedCreate w ψ) :=
        (hasSum_smearedCreate hw).map (ContinuousLinearMap.apply ℝ (FockSpace I) ψ)
          (ContinuousLinearMap.apply ℝ (FockSpace I) ψ).continuous
      exact hc1.map (InnerProductSpace.toDual ℝ (FockSpace I) φ)
        (InnerProductSpace.toDual ℝ (FockSpace I) φ).continuous
    have hc' : HasSum (fun x ↦ ⟪(w x • fockAnnihilateCLM x) φ, ψ⟫_ℝ)
        ⟪φ, smearedCreate w ψ⟫_ℝ := by
      refine hc.congr_fun fun x ↦ ?_
      simp only [smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        ← fockCreateCLM_adjoint, ContinuousLinearMap.adjoint_inner_left]
    exact ha.unique hc'
  exact hadj.symm

theorem smearedAnnihilate_adjoint {I : Type*} [LinearOrder I] {w : I → ℝ}
    (hw : Summable fun x ↦ |w x|) :
    ContinuousLinearMap.adjoint (smearedAnnihilate w) = smearedCreate w := by
  rw [← smearedCreate_adjoint hw, ContinuousLinearMap.adjoint_adjoint]

private lemma summable_mul_of_abs {I : Type*} {u v : I → ℝ}
    (hu : Summable fun x ↦ |u x|) (hv : Summable fun x ↦ |v x|) :
    Summable fun x ↦ u x * v x := by
  refine Summable.of_norm_bounded (hu.mul_left (∑' y, |v y|)) fun x ↦ ?_
  have hle : |v x| ≤ ∑' y, |v y| :=
    le_hasSum hv.hasSum x fun y _ ↦ abs_nonneg (v y)
  calc
    ‖u x * v x‖ = |u x| * |v x| := by rw [Real.norm_eq_abs, abs_mul]
    _ ≤ |u x| * ∑' y, |v y| := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = (∑' y, |v y|) * |u x| := mul_comm _ _

private lemma hasSum_prod_smul_fock {I : Type*} {A B : I → FockSpace I →L[ℝ] FockSpace I}
    {u v : I → ℝ} (hu : Summable fun x ↦ |u x|) (hv : Summable fun y ↦ |v y|)
    (hA : ∀ x, ‖A x‖ ≤ 1) (hB : ∀ y, ‖B y‖ ≤ 1) :
    HasSum (fun p : I × I ↦ (u p.1 * v p.2) • (A p.1 * B p.2))
      ((∑' x, u x • A x) * (∑' y, v y • B y)) := by
  have hsu : Summable fun x ↦ u x • A x :=
    Summable.of_norm_bounded hu fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hA x)
  have hsv : Summable fun y ↦ v y • B y :=
    Summable.of_norm_bounded hv fun y ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hB y)
  have hprod : Summable fun p : I × I ↦ ‖(u p.1 • A p.1) * (v p.2 • B p.2)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (Summable.mul_of_nonneg hu hv (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _))
    calc ‖(u p.1 • A p.1) * (v p.2 • B p.2)‖
        ≤ ‖u p.1 • A p.1‖ * ‖v p.2 • B p.2‖ := norm_mul_le _ _
      _ = (|u p.1| * ‖A p.1‖) * (|v p.2| * ‖B p.2‖) := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (|u p.1| * 1) * (|v p.2| * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hA p.1) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hB p.2) (abs_nonneg _))
            (by positivity) (by positivity)
      _ = |u p.1| * |v p.2| := by ring
  have hhas := hsu.hasSum.mul hsv.hasSum (Summable.of_norm hprod)
  refine hhas.congr_fun fun p ↦ ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (u p.1) (v p.2)]

theorem smearedAnnihilate_mul_smearedCreate_add_swap {I : Type*} [LinearOrder I]
    {u v : I → ℝ} (hu : Summable fun x ↦ |u x|) (hv : Summable fun y ↦ |v y|) :
    smearedAnnihilate u * smearedCreate v + smearedCreate v * smearedAnnihilate u =
      (∑' x, u x * v x) • (1 : FockSpace I →L[ℝ] FockSpace I) := by
  have h1 : HasSum (fun p : I × I ↦ (u p.1 * v p.2) • (fockAnnihilateCLM p.1 * fockCreateCLM p.2))
      (smearedAnnihilate u * smearedCreate v) :=
    hasSum_prod_smul_fock hu hv norm_fockAnnihilateCLM_le norm_fockCreateCLM_le
  have h2_raw : HasSum
      (fun p : I × I ↦ (v p.1 * u p.2) • (fockCreateCLM p.1 * fockAnnihilateCLM p.2))
      (smearedCreate v * smearedAnnihilate u) :=
    hasSum_prod_smul_fock hv hu norm_fockCreateCLM_le norm_fockAnnihilateCLM_le
  have h2 : HasSum
      (fun p : I × I ↦ (u p.1 * v p.2) • (fockCreateCLM p.2 * fockAnnihilateCLM p.1))
      (smearedCreate v * smearedAnnihilate u) := by
    have hsw := (Equiv.hasSum_iff (Equiv.prodComm I I)).2 h2_raw
    refine hsw.congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm]
  have hsum : HasSum
      (fun p : I × I ↦ (u p.1 * v p.2) •
        if p.1 = p.2 then (1 : FockSpace I →L[ℝ] FockSpace I) else 0)
      (smearedAnnihilate u * smearedCreate v + smearedCreate v * smearedAnnihilate u) := by
    refine (h1.add h2).congr_fun fun p ↦ ?_
    rw [← isCarFamily_fockCLM.anticomm_create_annihilate p.1 p.2, smul_add]
  have hdiag : HasSum
      (fun p : I × I ↦ (u p.1 * v p.2) •
        if p.1 = p.2 then (1 : FockSpace I →L[ℝ] FockSpace I) else 0)
      ((∑' x, u x * v x) • (1 : FockSpace I →L[ℝ] FockSpace I)) := by
    have hmul : HasSum (fun x : I ↦ (u x * v x) • (1 : FockSpace I →L[ℝ] FockSpace I))
        ((∑' x, u x * v x) • (1 : FockSpace I →L[ℝ] FockSpace I)) :=
      (summable_mul_of_abs hu hv).hasSum.smul_const 1
    have hinj : Function.Injective (fun x : I ↦ (x, x)) := fun _ _ h ↦ (Prod.ext_iff.1 h).1
    rw [← hinj.hasSum_iff (f := fun p : I × I ↦
      (u p.1 * v p.2) • if p.1 = p.2 then (1 : FockSpace I →L[ℝ] FockSpace I) else 0)]
    · exact hmul.congr_fun fun x ↦ by simp
    · intro p hp
      have hne : p.1 ≠ p.2 := fun h ↦ hp ⟨p.1, Prod.ext rfl h⟩
      simp only [hne, ↓reduceIte, smul_zero]
  exact hsum.unique hdiag

theorem smearedAnnihilate_mul_smearedAnnihilate_add_swap {I : Type*} [LinearOrder I]
    {u v : I → ℝ} (hu : Summable fun x ↦ |u x|) (hv : Summable fun y ↦ |v y|) :
    smearedAnnihilate u * smearedAnnihilate v + smearedAnnihilate v * smearedAnnihilate u = 0 := by
  have h1 : HasSum
      (fun p : I × I ↦ (u p.1 * v p.2) • (fockAnnihilateCLM p.1 * fockAnnihilateCLM p.2))
      (smearedAnnihilate u * smearedAnnihilate v) :=
    hasSum_prod_smul_fock hu hv norm_fockAnnihilateCLM_le norm_fockAnnihilateCLM_le
  have h2_raw : HasSum
      (fun p : I × I ↦ (v p.1 * u p.2) • (fockAnnihilateCLM p.1 * fockAnnihilateCLM p.2))
      (smearedAnnihilate v * smearedAnnihilate u) :=
    hasSum_prod_smul_fock hv hu norm_fockAnnihilateCLM_le norm_fockAnnihilateCLM_le
  have h2 : HasSum
      (fun p : I × I ↦ (u p.1 * v p.2) • (fockAnnihilateCLM p.2 * fockAnnihilateCLM p.1))
      (smearedAnnihilate v * smearedAnnihilate u) := by
    have hsw := (Equiv.hasSum_iff (Equiv.prodComm I I)).2 h2_raw
    refine hsw.congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm]
  have hsum : HasSum (fun _ : I × I ↦ (0 : FockSpace I →L[ℝ] FockSpace I))
      (smearedAnnihilate u * smearedAnnihilate v + smearedAnnihilate v * smearedAnnihilate u) := by
    refine (h1.add h2).congr_fun fun p ↦ ?_
    rw [← smul_add (u p.1 * v p.2), isCarFamily_fockCLM.anticomm_annihilate, smul_zero]
  exact hsum.unique hasSum_zero

theorem smearedCreate_mul_smearedCreate_add_swap {I : Type*} [LinearOrder I]
    {u v : I → ℝ} (hu : Summable fun x ↦ |u x|) (hv : Summable fun y ↦ |v y|) :
    smearedCreate u * smearedCreate v + smearedCreate v * smearedCreate u = 0 := by
  have h1 : HasSum (fun p : I × I ↦ (u p.1 * v p.2) • (fockCreateCLM p.1 * fockCreateCLM p.2))
      (smearedCreate u * smearedCreate v) :=
    hasSum_prod_smul_fock hu hv norm_fockCreateCLM_le norm_fockCreateCLM_le
  have h2_raw : HasSum (fun p : I × I ↦ (v p.1 * u p.2) • (fockCreateCLM p.1 * fockCreateCLM p.2))
      (smearedCreate v * smearedCreate u) :=
    hasSum_prod_smul_fock hv hu norm_fockCreateCLM_le norm_fockCreateCLM_le
  have h2 : HasSum (fun p : I × I ↦ (u p.1 * v p.2) • (fockCreateCLM p.2 * fockCreateCLM p.1))
      (smearedCreate v * smearedCreate u) := by
    have hsw := (Equiv.hasSum_iff (Equiv.prodComm I I)).2 h2_raw
    refine hsw.congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm]
  have hsum : HasSum (fun _ : I × I ↦ (0 : FockSpace I →L[ℝ] FockSpace I))
      (smearedCreate u * smearedCreate v + smearedCreate v * smearedCreate u) := by
    refine (h1.add h2).congr_fun fun p ↦ ?_
    rw [← smul_add (u p.1 * v p.2), isCarFamily_fockCLM.anticomm_create, smul_zero]
  exact hsum.unique hasSum_zero

end

end

end Papers.arxiv_2502_05455

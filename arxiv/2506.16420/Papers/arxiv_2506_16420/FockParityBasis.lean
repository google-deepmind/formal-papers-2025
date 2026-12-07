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
public import Papers.arxiv_2506_16420.FockSlaterCondon
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Parity-Adapted Orthonormal Basis for the `S_z = 0` FCI Sector (Section 4.1)

Formalizes operator adjointness on `FermionFockSpace Nb` (including `ExteriorAlgebra.map`
adjoints for spin-swap and `O(N_b)` orbital frames), the spin-swap parity (`\Pi = \pm 1`)
orthonormal bases `fciPlusBasis` / `fciMinusBasis` for the `S_z = 0, N = 2 N_p` sector, and
exact alignment with the non-interacting ground, singlet, and triplet states (`arXiv:2506.16420v2`,
Section 4.1 lines 697–736, Appendix A.1 lines 1016–1035) under standard Lean axioms.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.1
  (lines 697–736) and Appendix A.1 (lines 1016–1035).

## Formalization Notes

None (see `FockSlaterCondon` for the Section 4.1 / Appendix A.1 errata counterexamples).
-/
public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix

private theorem inv_sqrt_two_mul_self :
    starRingEnd ℂ (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = (1 / 2 : ℂ) := by
  have hc : (1 / Real.sqrt 2 : ℂ) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [hc, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
    Real.mul_self_sqrt (by norm_num)]; push_cast; ring

/-! ### 1. Operator Adjoints on Fermionic Fock Space -/

/-- Hermiticity of the diagonal one-body operator `\widehat{h}` with respect to `fockInner`. -/
theorem fockInner_fockOneBody_left {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (x y : FermionFockSpace Nb) :
    fockInner (fockOneBody ε₀ x) y = fockInner x (fockOneBody ε₀ y) := by
  rw [fockOneBody_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    fockInner_sum_left, fockInner_sum_right, fockInner_smul_left, fockInner_smul_right,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [fockInner_fermionCreate_left, fockInner_fermionCreate_right]

/-- Hermiticity of `\widehat{H}_\eta = \widehat{h} + \eta \widehat{V}` with respect to
`fockInner`. -/
theorem fockInner_fockHamiltonian_left {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (x y : FermionFockSpace Nb) :
    fockInner (fockHamiltonian ε₀ V η x) y = fockInner x (fockHamiltonian ε₀ V η y) := by
  rw [fockHamiltonian_def, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, fockInner_add_left, fockInner_add_right, fockInner_smul_left,
    fockInner_smul_right, Complex.conj_ofReal, fockInner_fockOneBody_left,
    fockInner_fockTwoBody_left]

/-- Adjointness for exterior-algebra maps induced by single-particle maps whose matrices are
conjugate-transposes of each other in `spinOrbitalBasis`. -/
theorem fockInner_exteriorAlgebra_map_adjoint {Nb : ℕ}
    (Ulin Vlin : (SpinOrbital Nb → ℂ) →ₗ[ℂ] (SpinOrbital Nb → ℂ))
    (A : SpinOrbital Nb → SpinOrbital Nb → ℂ)
    (hU : ∀ p, Ulin (spinOrbitalBasis Nb p) = ∑ q, A q p • spinOrbitalBasis Nb q)
    (hV : ∀ q, Vlin (spinOrbitalBasis Nb q) =
      ∑ p, starRingEnd ℂ (A q p) • spinOrbitalBasis Nb p)
    (x y : FermionFockSpace Nb) :
    fockInner (ExteriorAlgebra.map Ulin x) y = fockInner x (ExteriorAlgebra.map Vlin y) := by
  let U := ExteriorAlgebra.map Ulin; let V := ExteriorAlgebra.map Vlin
  have hMapC : ∀ (Wlin : (SpinOrbital Nb → ℂ) →ₗ[ℂ] (SpinOrbital Nb → ℂ))
      (M : SpinOrbital Nb → SpinOrbital Nb → ℂ),
      (∀ p, Wlin (spinOrbitalBasis Nb p) = ∑ q, M q p • spinOrbitalBasis Nb q) →
      ∀ p z, ExteriorAlgebra.map Wlin (fermionCreate p z) =
        ∑ q, M q p • fermionCreate q (ExteriorAlgebra.map Wlin z) := fun Wlin M hM p z ↦ by
    rw [fermionCreate_apply, map_mul, ExteriorAlgebra.map_apply_ι, hM p, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, smul_mul_assoc, fermionCreate_apply]
  have hUC : ∀ p z, U (fermionCreate p z) = ∑ q, A q p • fermionCreate q (U z) := hMapC Ulin A hU
  have hVc : ∀ p z, V (fermionCreate p z) =
      ∑ q, starRingEnd ℂ (A p q) • fermionCreate q (V z) := hMapC Vlin _ hV
  have hVA : ∀ p z, fermionAnnihilate p (V z) =
      ∑ q, starRingEnd ℂ (A q p) • V (fermionAnnihilate q z) := fun p z ↦ by
    rw [fermionAnnihilate_def]
    change CliffordAlgebra.contractLeft _ (ExteriorAlgebra.map Vlin z) = _
    rw [ExteriorAlgebra.contractLeft_map]
    have hd : ((spinOrbitalBasis Nb).coord p).comp Vlin =
        ∑ q, starRingEnd ℂ (A q p) • (spinOrbitalBasis Nb).coord q := by
      apply (spinOrbitalBasis Nb).ext; intro r
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, hV r, map_sum,
        map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single p (fun _ _ hb ↦ ite_eq_right (fun h ↦ hb h))
          (fun h ↦ absurd (Finset.mem_univ p) h),
        Finset.sum_eq_single r (fun _ _ hb ↦ ite_eq_right (fun h ↦ hb h.symm))
          (fun h ↦ absurd (Finset.mem_univ r) h)]; simp
    rw [hd, map_sum]; simp [fermionAnnihilate_def, V]
  have hs0 : (1 : FermionFockSpace Nb) = slaterDet ∅ := by
    rw [slaterDet_eq_fockWedgeProd_sort]; simp [fockWedgeProd_def]
  have hbase_empty : ∀ z, fockInner (1 : FermionFockSpace Nb) (V z) = fockInner 1 z := by
    intro z; let B := (spinOrbitalBasis Nb).ExteriorAlgebra
    have hz : ∀ t : Finset (SpinOrbital Nb),
        fockInner (1 : FermionFockSpace Nb) (V (B t)) = fockInner 1 (B t) := by
      intro t; rw [← slaterDet_def]
      by_cases ht : t = ∅
      · subst ht; rw [← hs0, map_one]
      · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr ht
        have hst : slaterDet t = ((-1 : ℂ) ^ ((t.erase p).filter (· < p)).card) •
            fermionCreate p (slaterDet (t.erase p)) := by
          rw [fermionCreate_slaterDet,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.notMem_erase p t)),
            Finset.insert_erase hp, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num
        rw [hs0, fockInner_slaterDet, ite_eq_right (fun h ↦ ht h.symm), ← hs0, hst, map_smul,
          hVc, fockInner_smul_right, fockInner_sum_right, mul_eq_zero]; right
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [fockInner_smul_right, hs0, fockInner_fermionCreate_right, fermionAnnihilate_slaterDet,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.notMem_empty r)), fockInner_zero_left,
          mul_zero]
    conv_lhs => rw [← B.sum_repr z]
    conv_rhs => rw [← B.sum_repr z]
    simp only [map_sum, map_smul, fockInner_sum_right, fockInner_smul_right]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hz t]
  have hlist : ∀ l : List (SpinOrbital Nb), ∀ w : FermionFockSpace Nb,
      fockInner (U (fockWedgeProd l)) w = fockInner (fockWedgeProd l) (V w) := by
    intro l; induction l with
    | nil =>
      intro w
      rw [show fockWedgeProd ([] : List (SpinOrbital Nb)) = 1 by simp [fockWedgeProd_def],
        map_one]
      exact (hbase_empty w).symm
    | cons p l ih =>
      intro w
      rw [show fockWedgeProd (p :: l) = fermionCreate p (fockWedgeProd l) by
        simp [fockWedgeProd_def, fermionCreate_apply]]
      rw [hUC, fockInner_sum_left]; simp_rw [fockInner_smul_left, fockInner_fermionCreate_left, ih]
      calc ∑ q, starRingEnd ℂ (A q p) * fockInner (fockWedgeProd l) (V (fermionAnnihilate q w))
          = fockInner (fockWedgeProd l)
              (∑ q, starRingEnd ℂ (A q p) • V (fermionAnnihilate q w)) := by
            rw [fockInner_sum_right]
            exact Finset.sum_congr rfl fun q _ ↦ (fockInner_smul_right _ _ _).symm
        _ = fockInner (fockWedgeProd l) (fermionAnnihilate p (V w)) := by rw [← hVA p w]
  let B := (spinOrbitalBasis Nb).ExteriorAlgebra
  conv_lhs => rw [← B.sum_repr x]
  conv_rhs => rw [← B.sum_repr x]
  simp only [map_sum, map_smul, fockInner_sum_left, fockInner_smul_left]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1; change fockInner (U (B s)) y = fockInner (B s) (V y)
  rw [← slaterDet_def, slaterDet_eq_fockWedgeProd_sort]; exact hlist s.sort y

/-- `fockSpinSwap` is self-adjoint with respect to `fockInner`. -/
theorem fockInner_fockSpinSwap_left {Nb : ℕ} (x y : FermionFockSpace Nb) :
    fockInner (fockSpinSwap x) y = fockInner x (fockSpinSwap y) := by
  let swapLin : (SpinOrbital Nb → ℂ) →ₗ[ℂ] (SpinOrbital Nb → ℂ) :=
    (spinOrbitalBasis Nb).constr ℂ fun p ↦
      spinOrbitalBasis Nb (toLex ((ofLex p).1, !(ofLex p).2))
  let A : SpinOrbital Nb → SpinOrbital Nb → ℂ :=
    fun q p ↦ if q = toLex ((ofLex p).1, !(ofLex p).2) then 1 else 0
  have hU : ∀ p, swapLin (spinOrbitalBasis Nb p) = ∑ q, A q p • spinOrbitalBasis Nb q := fun p ↦ by
    simp only [swapLin, Module.Basis.constr_basis, A, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have hV : ∀ q, swapLin (spinOrbitalBasis Nb q) =
      ∑ p, starRingEnd ℂ (A q p) • spinOrbitalBasis Nb p := fun q ↦ by
    simp only [swapLin, Module.Basis.constr_basis, A]
    have hsw : ∀ p, starRingEnd ℂ (if q = toLex ((ofLex p).1, !(ofLex p).2) then (1 : ℂ) else 0) =
        if p = toLex ((ofLex q).1, !(ofLex q).2) then 1 else 0 := fun p ↦ by
      obtain ⟨⟨kp, σp⟩, rfl⟩ := toLex.surjective p; obtain ⟨⟨kq, σq⟩, rfl⟩ := toLex.surjective q
      cases σp <;> cases σq <;> simp [toLex.injective.eq_iff, eq_comm]
    simp_rw [hsw, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [fockSpinSwap_def]
  exact fockInner_exteriorAlgebra_map_adjoint swapLin swapLin A hU hV x y

/-- Spin-swap parity `\Pi` is Hermitian with respect to `fockInner`. -/
theorem fockInner_fockParity_left (Np : ℕ) {Nb : ℕ} (x y : FermionFockSpace Nb) :
    fockInner (fockParity Np x) y = fockInner x (fockParity Np y) := by
  rw [fockParity_def, LinearMap.smul_apply, LinearMap.smul_apply, fockInner_smul_left,
    fockInner_smul_right, show starRingEnd ℂ ((-1 : ℂ) ^ Np) = (-1 : ℂ) ^ Np by simp,
    fockInner_fockSpinSwap_left]

/-! ### 2. Spin-Adapted Parity Indexing and Orthonormal Bases -/

/-- `N_p`-element spatial orbital subsets of `Fin Nb`. -/
abbrev SubsetNp (Np Nb : ℕ) : Type := { S : Finset (Fin Nb) // S.card = Np }

theorem card_subsetNp (Np Nb : ℕ) : Fintype.card (SubsetNp Np Nb) = Nb.choose Np := by
  let e : SubsetNp Np Nb ≃ (Finset.univ : Finset (Fin Nb)).powersetCard Np :=
    Equiv.subtypeEquivRight fun S ↦ by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Canonical bijection between `N_p`-element spatial subsets and `Fin (Nb.choose Np)`. -/
def subsetNpEquiv (Np Nb : ℕ) : SubsetNp Np Nb ≃ Fin (Nb.choose Np) :=
  Fintype.equivFinOfCardEq (card_subsetNp Np Nb)

theorem subsetNpEquiv_def (Np Nb : ℕ) :
    subsetNpEquiv Np Nb = Fintype.equivFinOfCardEq (card_subsetNp Np Nb) := by rfl

/-- Index type for the `\Pi = +1` parity sector (`M` diagonal states + `M(M-1)/2` `+`-pairs). -/
abbrev PlusParityIdx (M : ℕ) : Type := Fin M ⊕ { p : Fin M × Fin M // p.1 < p.2 }

/-- Index type for the `\Pi = -1` parity sector (`M(M-1)/2` `-`-pairs). -/
abbrev MinusParityIdx (M : ℕ) : Type := { p : Fin M × Fin M // p.1 < p.2 }

/-- Dimension of the `\Pi = +1` parity sector in `S_z = 0, N = 2 N_p`. -/
def fciPlusDim (Np Nb : ℕ) : ℕ := Fintype.card (PlusParityIdx (Nb.choose Np))

/-- Dimension of the `\Pi = -1` parity sector in `S_z = 0, N = 2 N_p`. -/
def fciMinusDim (Np Nb : ℕ) : ℕ := Fintype.card (MinusParityIdx (Nb.choose Np))

theorem fciPlusDim_def (Np Nb : ℕ) :
    fciPlusDim Np Nb = Fintype.card (PlusParityIdx (Nb.choose Np)) := by rfl

theorem fciMinusDim_def (Np Nb : ℕ) :
    fciMinusDim Np Nb = Fintype.card (MinusParityIdx (Nb.choose Np)) := by rfl

theorem card_fciPlusDim_add_fciMinusDim (Np Nb : ℕ) :
    fciPlusDim Np Nb + fciMinusDim Np Nb = (Nb.choose Np) ^ 2 := by
  let M := Nb.choose Np
  let e : Fin M × Fin M ≃ PlusParityIdx M ⊕ MinusParityIdx M :=
    { toFun := fun p ↦
        if h : p.1 = p.2 then Sum.inl (Sum.inl p.1)
        else if hlt : p.1 < p.2 then Sum.inl (Sum.inr ⟨p, hlt⟩)
        else Sum.inr ⟨(p.2, p.1), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩
      invFun := fun s ↦ match s with
        | Sum.inl (Sum.inl i) => (i, i)
        | Sum.inl (Sum.inr p) => p.1
        | Sum.inr p => (p.1.2, p.1.1)
      left_inv := fun ⟨i, j⟩ ↦ by
        by_cases h : i = j
        · subst h; simp
        · by_cases hlt : i < j <;> simp [h, hlt]
      right_inv := by
        rintro ((i | ⟨⟨i, j⟩, hlt⟩) | ⟨⟨i, j⟩, hlt⟩)
        · simp
        · simp [hlt.ne, hlt]
        · simp [hlt.ne.symm, hlt.asymm] }
  rw [fciPlusDim_def, fciMinusDim_def, ← Fintype.card_sum, ← Fintype.card_congr e,
    Fintype.card_prod, Fintype.card_fin, sq]

/-- Canonical equivalence indexing the `\Pi = +1` parity sector by `Fin (fciPlusDim Np Nb)`. -/
def fciPlusEquiv (Np Nb : ℕ) : PlusParityIdx (Nb.choose Np) ≃ Fin (fciPlusDim Np Nb) :=
  Fintype.equivFinOfCardEq (fciPlusDim_def Np Nb).symm

/-- Canonical equivalence indexing the `\Pi = -1` parity sector by `Fin (fciMinusDim Np Nb)`. -/
def fciMinusEquiv (Np Nb : ℕ) : MinusParityIdx (Nb.choose Np) ≃ Fin (fciMinusDim Np Nb) :=
  Fintype.equivFinOfCardEq (fciMinusDim_def Np Nb).symm

theorem fciPlusEquiv_def (Np Nb : ℕ) :
    fciPlusEquiv Np Nb = Fintype.equivFinOfCardEq (fciPlusDim_def Np Nb).symm := by rfl

theorem fciMinusEquiv_def (Np Nb : ℕ) :
    fciMinusEquiv Np Nb = Fintype.equivFinOfCardEq (fciMinusDim_def Np Nb).symm := by rfl

/-- Relative spin-swap parity sign `(-1)^{N_p - |S_1 \cap S_2|}` for a configuration pair. -/
def pairParitySign {Np Nb : ℕ} (S₁ S₂ : SubsetNp Np Nb) : ℂ :=
  ((-1 : ℂ) ^ (Np - (S₁.1 ∩ S₂.1).card))

theorem pairParitySign_def {Np Nb : ℕ} (S₁ S₂ : SubsetNp Np Nb) :
    pairParitySign S₁ S₂ = ((-1 : ℂ) ^ (Np - (S₁.1 ∩ S₂.1).card)) := by rfl

theorem pairParitySign_mul_self {Np Nb : ℕ} (S₁ S₂ : SubsetNp Np Nb) :
    pairParitySign S₁ S₂ * pairParitySign S₁ S₂ = 1 := by
  simp only [pairParitySign_def, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- Phase factor aligning the `+` HOMO-LUMO pair basis vector with `fciSinglet0`. -/
def hlPlusSign {Np Nb : ℕ} (S₁ S₂ : SubsetNp Np Nb) : ℂ :=
  if h : 1 ≤ Np ∧ Np + 1 ≤ Nb then
    if S₁ = (alphaHLConfig h.1 h.2).1 ∧ S₂ = (gsConfig (Nat.le_of_succ_le h.2)).1 then -1 else 1
  else 1

/-- Phase factor aligning the `-` HOMO-LUMO pair basis vector with `fciTriplet0`. -/
def hlMinusSign {Np Nb : ℕ} (S₁ S₂ : SubsetNp Np Nb) : ℂ :=
  if h : 1 ≤ Np ∧ Np + 1 ≤ Nb then
    if (S₁ = (alphaHLConfig h.1 h.2).1 ∧ S₂ = (gsConfig (Nat.le_of_succ_le h.2)).1) ∨
       (S₁ = (gsConfig (Nat.le_of_succ_le h.2)).1 ∧ S₂ = (alphaHLConfig h.1 h.2).1) then -1 else 1
  else 1

theorem hlPlusSign_def {Np Nb : ℕ} (S₁ S₂ : SubsetNp Np Nb) :
    hlPlusSign S₁ S₂ = if h : 1 ≤ Np ∧ Np + 1 ≤ Nb then
      if S₁ = (alphaHLConfig h.1 h.2).1 ∧ S₂ = (gsConfig (Nat.le_of_succ_le h.2)).1 then -1 else 1
    else 1 := by rfl

theorem hlMinusSign_def {Np Nb : ℕ} (S₁ S₂ : SubsetNp Np Nb) :
    hlMinusSign S₁ S₂ = if h : 1 ≤ Np ∧ Np + 1 ≤ Nb then
      if (S₁ = (alphaHLConfig h.1 h.2).1 ∧ S₂ = (gsConfig (Nat.le_of_succ_le h.2)).1) ∨
         (S₁ = (gsConfig (Nat.le_of_succ_le h.2)).1 ∧ S₂ = (alphaHLConfig h.1 h.2).1)
      then -1 else 1
    else 1 := by rfl

theorem hlPlusSign_sq {Np Nb : ℕ} (S₁ S₂ : SubsetNp Np Nb) :
    hlPlusSign S₁ S₂ * hlPlusSign S₁ S₂ = 1 := by rw [hlPlusSign_def]; split_ifs <;> norm_num

theorem hlMinusSign_sq {Np Nb : ℕ} (S₁ S₂ : SubsetNp Np Nb) :
    hlMinusSign S₁ S₂ * hlMinusSign S₁ S₂ = 1 := by rw [hlMinusSign_def]; split_ifs <;> norm_num

/-- Orthonormal basis of the `\Pi = +1` subspace of `szZeroSubspace Np Nb`. -/
def fciPlusBasis (Np Nb : ℕ) (i : Fin (fciPlusDim Np Nb)) : FermionFockSpace Nb :=
  match (fciPlusEquiv Np Nb).symm i with
  | Sum.inl a => configDet ((subsetNpEquiv Np Nb).symm a, (subsetNpEquiv Np Nb).symm a)
  | Sum.inr p =>
    let S₁ := (subsetNpEquiv Np Nb).symm p.1.1; let S₂ := (subsetNpEquiv Np Nb).symm p.1.2
    (hlPlusSign S₁ S₂ * (1 / Real.sqrt 2 : ℂ)) •
      (configDet (S₁, S₂) + pairParitySign S₁ S₂ • configDet (S₂, S₁))

/-- Orthonormal basis of the `\Pi = -1` subspace of `szZeroSubspace Np Nb`. -/
def fciMinusBasis (Np Nb : ℕ) (i : Fin (fciMinusDim Np Nb)) : FermionFockSpace Nb :=
  let p := (fciMinusEquiv Np Nb).symm i
  let S₁ := (subsetNpEquiv Np Nb).symm p.1.1; let S₂ := (subsetNpEquiv Np Nb).symm p.1.2
  (hlMinusSign S₁ S₂ * (1 / Real.sqrt 2 : ℂ)) •
    (configDet (S₁, S₂) - pairParitySign S₁ S₂ • configDet (S₂, S₁))

theorem fciPlusBasis_def (Np Nb : ℕ) (i : Fin (fciPlusDim Np Nb)) :
    fciPlusBasis Np Nb i = match (fciPlusEquiv Np Nb).symm i with
      | Sum.inl a => configDet ((subsetNpEquiv Np Nb).symm a, (subsetNpEquiv Np Nb).symm a)
      | Sum.inr p =>
        let S₁ := (subsetNpEquiv Np Nb).symm p.1.1; let S₂ := (subsetNpEquiv Np Nb).symm p.1.2
        (hlPlusSign S₁ S₂ * (1 / Real.sqrt 2 : ℂ)) •
          (configDet (S₁, S₂) + pairParitySign S₁ S₂ • configDet (S₂, S₁)) := by rfl

theorem fciMinusBasis_def (Np Nb : ℕ) (i : Fin (fciMinusDim Np Nb)) :
    fciMinusBasis Np Nb i =
      let p := (fciMinusEquiv Np Nb).symm i
      let S₁ := (subsetNpEquiv Np Nb).symm p.1.1; let S₂ := (subsetNpEquiv Np Nb).symm p.1.2
      (hlMinusSign S₁ S₂ * (1 / Real.sqrt 2 : ℂ)) •
        (configDet (S₁, S₂) - pairParitySign S₁ S₂ • configDet (S₂, S₁)) := by rfl

@[simp]
theorem fciPlusBasis_inl (Np Nb : ℕ) (i : Fin (Nb.choose Np)) :
    fciPlusBasis Np Nb (fciPlusEquiv Np Nb (Sum.inl i)) =
      configDet ((subsetNpEquiv Np Nb).symm i, (subsetNpEquiv Np Nb).symm i) := by
  simp [fciPlusBasis]

@[simp]
theorem fciPlusBasis_inr (Np Nb : ℕ) (p : MinusParityIdx (Nb.choose Np)) :
    fciPlusBasis Np Nb (fciPlusEquiv Np Nb (Sum.inr p)) =
      let S₁ := (subsetNpEquiv Np Nb).symm p.1.1; let S₂ := (subsetNpEquiv Np Nb).symm p.1.2
      (hlPlusSign S₁ S₂ * (1 / Real.sqrt 2 : ℂ)) •
        (configDet (S₁, S₂) + pairParitySign S₁ S₂ • configDet (S₂, S₁)) := by
  simp [fciPlusBasis]

@[simp]
theorem fciMinusBasis_apply (Np Nb : ℕ) (p : MinusParityIdx (Nb.choose Np)) :
    fciMinusBasis Np Nb (fciMinusEquiv Np Nb p) =
      let S₁ := (subsetNpEquiv Np Nb).symm p.1.1; let S₂ := (subsetNpEquiv Np Nb).symm p.1.2
      (hlMinusSign S₁ S₂ * (1 / Real.sqrt 2 : ℂ)) •
        (configDet (S₁, S₂) - pairParitySign S₁ S₂ • configDet (S₂, S₁)) := by
  simp [fciMinusBasis]

theorem alphaHLConfig_fst_ne_gsConfig {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    (alphaHLConfig hNp hNb).1 ≠ (gsConfig (Nat.le_of_succ_le hNb)).1 := fun heq ↦ by
  have hm : (⟨Np, hNb⟩ : Fin Nb) ∈ (gsConfig (Nat.le_of_succ_le hNb)).1.1 := by
    rw [← heq]; simp [alphaHLConfig_def]
  simp [gsConfig_def] at hm

/-- Ordered pair index corresponding to `{gs, hl}` in `MinusParityIdx`. -/
def hlPairIdx {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    MinusParityIdx (Nb.choose Np) :=
  let ig := subsetNpEquiv Np Nb (gsConfig (Nat.le_of_succ_le hNb)).1
  let ih := subsetNpEquiv Np Nb (alphaHLConfig hNp hNb).1
  if h : ig < ih then ⟨(ig, ih), h⟩
  else ⟨(ih, ig), lt_of_le_of_ne (not_lt.mp h) fun heq ↦
    alphaHLConfig_fst_ne_gsConfig hNp hNb ((subsetNpEquiv Np Nb).injective heq)⟩

theorem hlPairIdx_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    hlPairIdx hNp hNb =
      let ig := subsetNpEquiv Np Nb (gsConfig (Nat.le_of_succ_le hNb)).1
      let ih := subsetNpEquiv Np Nb (alphaHLConfig hNp hNb).1
      if h : ig < ih then ⟨(ig, ih), h⟩
      else ⟨(ih, ig), lt_of_le_of_ne (not_lt.mp h) fun heq ↦
        alphaHLConfig_fst_ne_gsConfig hNp hNb ((subsetNpEquiv Np Nb).injective heq)⟩ := by rfl

/-- Basis index of the non-interacting ground state `\Phi_0^{(0)}` in `fciPlusBasis`. -/
def fciPlusGroundIdx {Np Nb : ℕ} (hNb : Np ≤ Nb) : Fin (fciPlusDim Np Nb) :=
  fciPlusEquiv Np Nb (Sum.inl (subsetNpEquiv Np Nb (gsConfig hNb).1))

/-- Basis index of the non-interacting first-excited singlet `\Psi_S^{(0)}` in `fciPlusBasis`. -/
def fciPlusHLIdx {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) : Fin (fciPlusDim Np Nb) :=
  fciPlusEquiv Np Nb (Sum.inr (hlPairIdx hNp hNb))

/-- Basis index of the non-interacting first-excited triplet `\Psi_T^{(0)}` in `fciMinusBasis`. -/
def fciMinusHLIdx {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) : Fin (fciMinusDim Np Nb) :=
  fciMinusEquiv Np Nb (hlPairIdx hNp hNb)

theorem fciPlusGroundIdx_def {Np Nb : ℕ} (hNb : Np ≤ Nb) :
    fciPlusGroundIdx hNb =
      fciPlusEquiv Np Nb (Sum.inl (subsetNpEquiv Np Nb (gsConfig hNb).1)) := by rfl

theorem fciPlusHLIdx_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciPlusHLIdx hNp hNb = fciPlusEquiv Np Nb (Sum.inr (hlPairIdx hNp hNb)) := by rfl

theorem fciMinusHLIdx_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciMinusHLIdx hNp hNb = fciMinusEquiv Np Nb (hlPairIdx hNp hNb) := by rfl

theorem fciPlusGroundIdx_ne_fciPlusHLIdx {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciPlusGroundIdx (Nat.le_of_succ_le hNb) ≠ fciPlusHLIdx hNp hNb := fun h ↦ by
  cases (fciPlusEquiv Np Nb).injective h

theorem gsConfig_snd_eq_fst {Np Nb : ℕ} (hNb : Np ≤ Nb) :
    (gsConfig hNb).2 = (gsConfig hNb).1 := by ext; rw [gsConfig_def]

private theorem pairParitySign_gs_hl {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    pairParitySign (gsConfig (Nat.le_of_succ_le hNb)).1 (alphaHLConfig hNp hNb).1 = -1 := by
  have hi : (gsConfig (Nat.le_of_succ_le hNb)).1.1 ∩ (alphaHLConfig hNp hNb).1.1 =
      (occBelow Np Nb).erase ⟨Np - 1, by omega⟩ := by
    ext k; simp only [gsConfig_def, alphaHLConfig_def, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_erase, mem_occBelow]
    exact ⟨fun ⟨_, h2⟩ ↦ h2.elim (fun he ↦ False.elim (by
      have hv : k.1 = Np := congrArg Fin.val he; omega)) id, fun h ↦ ⟨h.2, Or.inr h⟩⟩
  have hm : (⟨Np - 1, by omega⟩ : Fin Nb) ∈ occBelow Np Nb := by rw [mem_occBelow]; dsimp; omega
  rw [pairParitySign_def, hi, Finset.card_erase_of_mem hm, card_occBelow (Nat.le_of_succ_le hNb),
    Nat.sub_sub_self hNp, pow_one]

theorem fciPlusBasis_groundState0 {Np Nb : ℕ} (hNb : Np ≤ Nb) :
    fciPlusBasis Np Nb (fciPlusGroundIdx hNb) = fciGroundState0 hNb := by
  rw [fciPlusGroundIdx_def, fciPlusBasis_inl, Equiv.symm_apply_apply, fciGroundState0_def]
  congr 1; exact Prod.ext rfl (gsConfig_snd_eq_fst hNb).symm

private theorem hl_configDet_eq {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciExcitedAlpha0 hNp hNb =
      -configDet ((alphaHLConfig hNp hNb).1, (gsConfig (Nat.le_of_succ_le hNb)).1) ∧
    fciExcitedBeta0 hNp hNb =
      configDet ((gsConfig (Nat.le_of_succ_le hNb)).1, (alphaHLConfig hNp hNb).1) := by
  have hsnd : (alphaHLConfig hNp hNb).2 = (gsConfig (Nat.le_of_succ_le hNb)).1 := by
    ext; rw [alphaHLConfig_def, gsConfig_def]
  exact ⟨by rw [fciExcitedAlpha0_eq_neg_configDet]; congr 2; exact Prod.ext rfl hsnd,
    by rw [fciExcitedBeta0_eq_configDet, betaHLConfig_def, swapConfig_def]; congr 1
       exact Prod.ext hsnd rfl⟩

theorem fciPlusBasis_singlet0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciPlusBasis Np Nb (fciPlusHLIdx hNp hNb) = fciSinglet0 hNp hNb := by
  rw [fciPlusHLIdx_def, fciPlusBasis_inr, hlPairIdx_def, fciSinglet0_def,
    (hl_configDet_eq hNp hNb).1, (hl_configDet_eq hNp hNb).2]
  have hsign := pairParitySign_gs_hl hNp hNb
  have hsign' : pairParitySign (alphaHLConfig hNp hNb).1 (gsConfig (Nat.le_of_succ_le hNb)).1 =
      -1 := by simpa [pairParitySign_def, Finset.inter_comm] using hsign
  have hne := alphaHLConfig_fst_ne_gsConfig hNp hNb
  dsimp only; split_ifs
  · simp only [Equiv.symm_apply_apply, hlPlusSign_def, hNp, hNb, and_self, ↓reduceDIte,
      hne.symm, false_and, ↓reduceIte, one_mul, hsign, neg_one_smul]; congr 1; abel
  · simp only [Equiv.symm_apply_apply, hlPlusSign_def, hNp, hNb, and_self, ↓reduceDIte,
      ↓reduceIte, hsign', neg_one_smul, neg_one_mul]; rw [neg_smul, ← smul_neg]; congr 1; abel

theorem fciMinusBasis_triplet0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciMinusBasis Np Nb (fciMinusHLIdx hNp hNb) = fciTriplet0 hNp hNb := by
  rw [fciMinusHLIdx_def, fciMinusBasis_apply, hlPairIdx_def, fciTriplet0_def,
    (hl_configDet_eq hNp hNb).1, (hl_configDet_eq hNp hNb).2]
  have hsign := pairParitySign_gs_hl hNp hNb
  have hsign' : pairParitySign (alphaHLConfig hNp hNb).1 (gsConfig (Nat.le_of_succ_le hNb)).1 =
      -1 := by simpa [pairParitySign_def, Finset.inter_comm] using hsign
  dsimp only; split_ifs
  · simp only [Equiv.symm_apply_apply, hlMinusSign_def, hNp, hNb, and_self, ↓reduceDIte,
      or_true, ↓reduceIte, hsign, neg_one_smul, sub_neg_eq_add, neg_one_mul]
    rw [neg_smul, ← smul_neg]; congr 1; abel
  · simp only [Equiv.symm_apply_apply, hlMinusSign_def, hNp, hNb, and_self, ↓reduceDIte,
      true_or, ↓reduceIte, hsign', neg_one_smul, sub_neg_eq_add, neg_one_mul]
    rw [neg_smul, ← smul_neg]; congr 1; abel

private theorem fockInner_pair_comb {Np Nb : ℕ} {p₁ p₂ : MinusParityIdx (Nb.choose Np)}
    (c₁ c₂ s₁ s₂ : ℂ) :
    let e := subsetNpEquiv Np Nb
    let A₁ := e.symm p₁.1.1; let B₁ := e.symm p₁.1.2
    let A₂ := e.symm p₂.1.1; let B₂ := e.symm p₂.1.2
    fockInner ((c₁ * (1 / Real.sqrt 2 : ℂ)) •
        (configDet (A₁, B₁) + s₁ • pairParitySign A₁ B₁ • configDet (B₁, A₁)))
      ((c₂ * (1 / Real.sqrt 2 : ℂ)) •
        (configDet (A₂, B₂) + s₂ • pairParitySign A₂ B₂ • configDet (B₂, A₂))) =
      if p₁ = p₂ then
        (starRingEnd ℂ c₁ * c₂) * (1 / 2 : ℂ) * (1 + starRingEnd ℂ s₁ * s₂)
      else 0 := by
  intro e A₁ B₁ A₂ B₂; rw [fockInner_smul_left, fockInner_smul_right]
  by_cases hp : p₁ = p₂
  · subst hp
    have hAB : (A₁, B₁) ≠ (B₁, A₁) := fun h ↦ p₁.2.ne (e.symm.injective (Prod.ext_iff.mp h).1)
    rw [ite_eq_left rfl]; simp_rw [fockInner_add_left, fockInner_add_right, fockInner_smul_left,
      fockInner_smul_right, fockInner_configDet]
    have hstar : starRingEnd ℂ (pairParitySign A₁ B₁) = pairParitySign A₁ B₁ := by
      simp [pairParitySign_def]
    simp only [show A₂ = A₁ from rfl, show B₂ = B₁ from rfl, hAB, hAB.symm, ↓reduceIte,
      hstar, map_mul]
    calc (starRingEnd ℂ c₁ * starRingEnd ℂ (1 / Real.sqrt 2 : ℂ)) *
          (c₂ * (1 / Real.sqrt 2 : ℂ) * (1 + s₂ * (pairParitySign A₁ B₁ * 0) +
            (starRingEnd ℂ s₁ * (pairParitySign A₁ B₁ * 0) + starRingEnd ℂ s₁ *
              (pairParitySign A₁ B₁ * (s₂ * (pairParitySign A₁ B₁ * 1))))))
        = (starRingEnd ℂ c₁ * c₂) *
            (starRingEnd ℂ (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ)) *
            (1 + starRingEnd ℂ s₁ * s₂ * (pairParitySign A₁ B₁ * pairParitySign A₁ B₁)) := by
          ring
      _ = _ := by rw [inv_sqrt_two_mul_self, pairParitySign_mul_self, mul_one]
  · rw [ite_eq_right hp]
    have hp' : (p₁.1.1, p₁.1.2) ≠ (p₂.1.1, p₂.1.2) := fun h ↦
      hp (Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
    have h₁ := p₁.2; have h₂ := p₂.2
    have hn1 : (A₁, B₁) ≠ (A₂, B₂) := fun h ↦ hp' (Prod.ext
      (e.symm.injective (Prod.ext_iff.mp h).1) (e.symm.injective (Prod.ext_iff.mp h).2))
    have hn2 : (A₁, B₁) ≠ (B₂, A₂) := fun h ↦ by
      have := e.symm.injective (Prod.ext_iff.mp h).1
      have := e.symm.injective (Prod.ext_iff.mp h).2; omega
    have hn3 : (B₁, A₁) ≠ (A₂, B₂) := fun h ↦ by
      have := e.symm.injective (Prod.ext_iff.mp h).1
      have := e.symm.injective (Prod.ext_iff.mp h).2; omega
    have hn4 : (B₁, A₁) ≠ (B₂, A₂) := fun h ↦ hp' (Prod.ext
      (e.symm.injective (Prod.ext_iff.mp h).2) (e.symm.injective (Prod.ext_iff.mp h).1))
    simp [fockInner_add_left, fockInner_add_right, fockInner_smul_left, fockInner_smul_right,
      fockInner_configDet, hn1, hn2, hn3, hn4]

private theorem diag_ne_pair {Np Nb : ℕ} (a : Fin (Nb.choose Np))
    (p : MinusParityIdx (Nb.choose Np)) :
    let e := subsetNpEquiv Np Nb
    (e.symm a, e.symm a) ≠ (e.symm p.1.1, e.symm p.1.2) ∧
      (e.symm a, e.symm a) ≠ (e.symm p.1.2, e.symm p.1.1) :=
  ⟨fun h ↦ by
      have := (subsetNpEquiv Np Nb).symm.injective (Prod.ext_iff.mp h).1
      have := (subsetNpEquiv Np Nb).symm.injective (Prod.ext_iff.mp h).2; exact p.2.ne (by omega),
   fun h ↦ by
      have := (subsetNpEquiv Np Nb).symm.injective (Prod.ext_iff.mp h).1
      have := (subsetNpEquiv Np Nb).symm.injective (Prod.ext_iff.mp h).2; exact p.2.ne (by omega)⟩

@[simp]
theorem fockInner_fciPlusBasis {Np Nb : ℕ} (i j : Fin (fciPlusDim Np Nb)) :
    fockInner (fciPlusBasis Np Nb i) (fciPlusBasis Np Nb j) = if i = j then 1 else 0 := by
  rw [← (fciPlusEquiv Np Nb).apply_symm_apply i, ← (fciPlusEquiv Np Nb).apply_symm_apply j]
  rcases (fciPlusEquiv Np Nb).symm i with a | p₁ <;>
    rcases (fciPlusEquiv Np Nb).symm j with b | p₂
  · rw [fciPlusBasis_inl, fciPlusBasis_inl, fockInner_configDet]
    simp only [(fciPlusEquiv Np Nb).injective.eq_iff, Sum.inl.injEq, Prod.ext_iff, and_self,
      (subsetNpEquiv Np Nb).symm.injective.eq_iff]
  · rw [fciPlusBasis_inl, fciPlusBasis_inr, ite_eq_right (by simp)]
    simp only [fockInner_smul_right, fockInner_add_right, fockInner_configDet,
      (diag_ne_pair a p₂).1, (diag_ne_pair a p₂).2, ite_false, mul_zero, add_zero]
  · rw [fciPlusBasis_inr, fciPlusBasis_inl, ite_eq_right (by simp)]
    simp only [fockInner_smul_left, fockInner_add_left, fockInner_configDet,
      (diag_ne_pair b p₁).1.symm, (diag_ne_pair b p₁).2.symm, ite_false, mul_zero, add_zero]
  · rw [fciPlusBasis_inr, fciPlusBasis_inr]; dsimp only; let e := subsetNpEquiv Np Nb
    have hcomb := fockInner_pair_comb (p₁ := p₁) (p₂ := p₂)
      (hlPlusSign (e.symm p₁.1.1) (e.symm p₁.1.2)) (hlPlusSign (e.symm p₂.1.1) (e.symm p₂.1.2)) 1 1
    simp only [one_smul, map_one, mul_one] at hcomb
    rw [hcomb]; simp only [(fciPlusEquiv Np Nb).injective.eq_iff, Sum.inr.injEq]
    split_ifs with hp
    · subst hp
      have hst : ∀ a b : SubsetNp Np Nb, starRingEnd ℂ (hlPlusSign a b) = hlPlusSign a b :=
        fun a b ↦ by rw [hlPlusSign_def]; split_ifs <;> simp
      rw [hst, hlPlusSign_sq]; norm_num
    · rfl

@[simp]
theorem fockInner_fciMinusBasis {Np Nb : ℕ} (i j : Fin (fciMinusDim Np Nb)) :
    fockInner (fciMinusBasis Np Nb i) (fciMinusBasis Np Nb j) = if i = j then 1 else 0 := by
  rw [← (fciMinusEquiv Np Nb).apply_symm_apply i, ← (fciMinusEquiv Np Nb).apply_symm_apply j]
  rcases (fciMinusEquiv Np Nb).symm i with p₁; rcases (fciMinusEquiv Np Nb).symm j with p₂
  rw [fciMinusBasis_apply, fciMinusBasis_apply]; dsimp only
  let e := subsetNpEquiv Np Nb
  have hcomb := fockInner_pair_comb (p₁ := p₁) (p₂ := p₂)
    (hlMinusSign (e.symm p₁.1.1) (e.symm p₁.1.2))
    (hlMinusSign (e.symm p₂.1.1) (e.symm p₂.1.2)) (-1) (-1)
  simp only [neg_one_smul, map_neg, map_one, neg_mul, one_mul, neg_neg, ← sub_eq_add_neg] at hcomb
  rw [hcomb]; simp only [(fciMinusEquiv Np Nb).injective.eq_iff]
  split_ifs with hp
  · subst hp
    have hst : ∀ a b : SubsetNp Np Nb, starRingEnd ℂ (hlMinusSign a b) = hlMinusSign a b :=
      fun a b ↦ by rw [hlMinusSign_def]; split_ifs <;> simp
    rw [hst, hlMinusSign_sq]; norm_num
  · rfl

@[simp]
theorem fockInner_fciPlusBasis_fciMinusBasis {Np Nb : ℕ}
    (i : Fin (fciPlusDim Np Nb)) (j : Fin (fciMinusDim Np Nb)) :
    fockInner (fciPlusBasis Np Nb i) (fciMinusBasis Np Nb j) = 0 := by
  rw [← (fciPlusEquiv Np Nb).apply_symm_apply i, ← (fciMinusEquiv Np Nb).apply_symm_apply j]
  rcases (fciMinusEquiv Np Nb).symm j with p₂
  rcases (fciPlusEquiv Np Nb).symm i with a | p₁
  · rw [fciPlusBasis_inl, fciMinusBasis_apply]
    simp only [fockInner_smul_right, fockInner_sub_right, fockInner_configDet,
      (diag_ne_pair a p₂).1, (diag_ne_pair a p₂).2, ite_false, sub_self, mul_zero]
  · rw [fciPlusBasis_inr, fciMinusBasis_apply]; dsimp only
    let e := subsetNpEquiv Np Nb
    have hcomb := fockInner_pair_comb (p₁ := p₁) (p₂ := p₂)
      (hlPlusSign (e.symm p₁.1.1) (e.symm p₁.1.2))
      (hlMinusSign (e.symm p₂.1.1) (e.symm p₂.1.2)) 1 (-1)
    simp only [one_smul, neg_one_smul, map_one, ← sub_eq_add_neg] at hcomb
    rw [hcomb]; split_ifs <;> norm_num

private theorem fockParity_pair {Np Nb : ℕ} (c s : ℂ) (hs : s * s = 1)
    (p : MinusParityIdx (Nb.choose Np)) :
    let S₁ := (subsetNpEquiv Np Nb).symm p.1.1; let S₂ := (subsetNpEquiv Np Nb).symm p.1.2
    fockParity Np ((c * (1 / Real.sqrt 2 : ℂ)) •
        (configDet (S₁, S₂) + s • pairParitySign S₁ S₂ • configDet (S₂, S₁))) =
      s • ((c * (1 / Real.sqrt 2 : ℂ)) •
        (configDet (S₁, S₂) + s • pairParitySign S₁ S₂ • configDet (S₂, S₁))) := by
  intro S₁ S₂
  rw [map_smul, map_add, map_smul, map_smul, fockParity_configDet, fockParity_configDet,
    swapConfig_def, swapConfig_def]
  have h2 : ((-1 : ℂ) ^ (Np - (S₂.1 ∩ S₁.1).card)) = pairParitySign S₁ S₂ := by
    simp [pairParitySign_def, Finset.inter_comm]
  change (c * (1 / Real.sqrt 2 : ℂ)) •
      (pairParitySign S₁ S₂ • configDet (S₂, S₁) +
        s • pairParitySign S₁ S₂ • pairParitySign S₂ S₁ • configDet (S₁, S₂)) = _
  rw [show pairParitySign S₂ S₁ = pairParitySign S₁ S₂ by
      simp [pairParitySign_def, Finset.inter_comm],
    smul_smul, smul_smul, mul_assoc s, pairParitySign_mul_self, mul_one,
    smul_comm s (c * (1 / Real.sqrt 2 : ℂ))]
  congr 1; rw [smul_add, smul_smul, hs, one_smul, add_comm]

@[simp]
theorem fockParity_fciPlusBasis {Np Nb : ℕ} (i : Fin (fciPlusDim Np Nb)) :
    fockParity Np (fciPlusBasis Np Nb i) = fciPlusBasis Np Nb i := by
  rw [← (fciPlusEquiv Np Nb).apply_symm_apply i]
  rcases (fciPlusEquiv Np Nb).symm i with a | p
  · rw [fciPlusBasis_inl, fockParity_configDet]
    have hc : (((subsetNpEquiv Np Nb).symm a).1 ∩ ((subsetNpEquiv Np Nb).symm a).1).card = Np := by
      rw [Finset.inter_self, ((subsetNpEquiv Np Nb).symm a).2]
    have hs : swapConfig ((subsetNpEquiv Np Nb).symm a, (subsetNpEquiv Np Nb).symm a) =
        ((subsetNpEquiv Np Nb).symm a, (subsetNpEquiv Np Nb).symm a) := by rw [swapConfig_def]
    rw [hc, Nat.sub_self, pow_zero, one_smul, hs]
  · rw [fciPlusBasis_inr]; let e := subsetNpEquiv Np Nb
    simpa using fockParity_pair (hlPlusSign (e.symm p.1.1) (e.symm p.1.2)) 1 (mul_one 1) p

@[simp]
theorem fockParity_fciMinusBasis {Np Nb : ℕ} (i : Fin (fciMinusDim Np Nb)) :
    fockParity Np (fciMinusBasis Np Nb i) = -fciMinusBasis Np Nb i := by
  rw [← (fciMinusEquiv Np Nb).apply_symm_apply i, fciMinusBasis_apply]
  let e := subsetNpEquiv Np Nb; let p := (fciMinusEquiv Np Nb).symm i
  have hp := fockParity_pair (hlMinusSign (e.symm p.1.1) (e.symm p.1.2)) (-1) (by norm_num) p
  simpa [neg_one_smul, ← sub_eq_add_neg] using hp

end Papers.arxiv_2506_16420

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
public import Papers.arxiv_2506_16420.FockPerturbation
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Sz = 0 Fock Spin Sector, Spin Operators, Parity, and Slater-Condon Rules

Formalizes the `S_z = 0` Slater-determinant basis, spin operators (`\widehat{S}_+`,
`\widehat{S}_-`, `\widehat{S}_z`, `\widehat{S}^2`), spin-swap parity `\Pi`, commutation of
`\widehat{H}_\eta` with `\Pi` and `\widehat{S}^2`, and exact ground and first-excited
singlet/triplet states for `arXiv:2506.16420v2` (Section 4.1) under standard Lean axioms.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.1
  (lines 697-736) and Appendix A.1 (lines 1016-1035).
-/
public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex

private theorem fockInner_neg_left {Nb : ℕ} (x y : FermionFockSpace Nb) :
    fockInner (-x) y = -fockInner x y := by
  rw [← neg_one_smul ℂ x, fockInner_smul_left]; simp

private theorem fockInner_neg_right {Nb : ℕ} (x y : FermionFockSpace Nb) :
    fockInner x (-y) = -fockInner x y := by
  rw [← neg_one_smul ℂ y, fockInner_smul_right]; simp

private theorem mem_toLex_ext {Nb : ℕ} {s t : Finset (SpinOrbital Nb)}
    (h : ∀ (k : Fin Nb) (τ : Bool), toLex (k, τ) ∈ s ↔ toLex (k, τ) ∈ t) : s = t :=
  Finset.ext fun p ↦ let ⟨⟨k, τ⟩, e⟩ := toLex.surjective p; e ▸ h k τ

private theorem toLex_lt_toLex_iff {Nb : ℕ} (k p : Fin Nb) (τ σ : Bool) :
    toLex (k, τ) < toLex (p, σ) ↔ k < p ∨ (k = p ∧ τ < σ) := by simp [Prod.Lex.lt_iff]

private theorem bool_lt_false (τ : Bool) : ¬(τ < false) := by cases τ <;> decide

private theorem bool_lt_true_iff (τ : Bool) : τ < true ↔ τ = false := by cases τ <;> decide

private theorem disjoint_spin_images {Nb : ℕ} (Sα Sβ : Finset (Fin Nb)) :
    Disjoint (Sα.image (fun i ↦ toLex (i, false))) (Sβ.image (fun i ↦ toLex (i, true))) := by
  rw [Finset.disjoint_left]; intro p h₁ h₂
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h₂
  exact Bool.false_ne_true (congrArg Prod.snd (toLex.injective h)).symm

/-! ### 1. Sz = 0 Configurations and Orthonormal Slater Determinants -/

/-- Occupation configuration in the `S_z = 0` sector with `Np` `\alpha` and `Np` `\beta`
orbitals. -/
abbrev SzZeroConfig (Np Nb : ℕ) : Type :=
  { Sα : Finset (Fin Nb) // Sα.card = Np } × { Sβ : Finset (Fin Nb) // Sβ.card = Np }

theorem card_szZeroConfig (Np Nb : ℕ) :
    Fintype.card (SzZeroConfig Np Nb) = (Nb.choose Np) ^ 2 := by
  let e : { S : Finset (Fin Nb) // S.card = Np } ≃
      (Finset.univ : Finset (Fin Nb)).powersetCard Np :=
    Equiv.subtypeEquivRight fun S ↦ by simp [Finset.mem_powersetCard]
  have hc : Fintype.card { S : Finset (Fin Nb) // S.card = Np } = Nb.choose Np := by
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [Fintype.card_prod, hc, sq]

theorem card_szZeroConfig_eq_mul (Np Nb : ℕ) :
    Fintype.card (SzZeroConfig Np Nb) = Nb.choose Np * Nb.choose Np := by rw [card_szZeroConfig, sq]

/-- Spin-orbital set `configSpinSet c \subseteq SpinOrbital Nb` associated to `c = (Sα, Sβ)`. -/
def configSpinSet {Np Nb : ℕ} (c : SzZeroConfig Np Nb) : Finset (SpinOrbital Nb) :=
  c.1.1.image (fun i ↦ toLex (i, false)) ∪ c.2.1.image (fun i ↦ toLex (i, true))

theorem configSpinSet_def {Np Nb : ℕ} (c : SzZeroConfig Np Nb) :
    configSpinSet c =
      c.1.1.image (fun i ↦ toLex (i, false)) ∪ c.2.1.image (fun i ↦ toLex (i, true)) := by rfl

@[simp]
theorem mem_configSpinSet {Np Nb : ℕ} (c : SzZeroConfig Np Nb) (i : Fin Nb) (σ : Bool) :
    toLex (i, σ) ∈ configSpinSet c ↔ Bool.rec (i ∈ c.1.1) (i ∈ c.2.1) σ := by
  cases σ <;> simp [configSpinSet_def, toLex.injective.eq_iff, Prod.ext_iff]

theorem configSpinSet_injective {Np Nb : ℕ} : Function.Injective (@configSpinSet Np Nb) := by
  intro c₁ c₂ h; ext i
  · simpa using congrArg (toLex (i, false) ∈ ·) h
  · simpa using congrArg (toLex (i, true) ∈ ·) h

theorem card_configSpinSet {Np Nb : ℕ} (c : SzZeroConfig Np Nb) :
    (configSpinSet c).card = 2 * Np := by
  rw [configSpinSet_def, Finset.card_union_of_disjoint (disjoint_spin_images c.1.1 c.2.1),
    Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst (toLex.injective h)),
    Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst (toLex.injective h)),
    c.1.2, c.2.2, two_mul]

/-- Slater determinant `configDet c` indexed by an `S_z = 0` configuration `c`. -/
def configDet {Np Nb : ℕ} (c : SzZeroConfig Np Nb) : FermionFockSpace Nb :=
  slaterDet (configSpinSet c)

theorem configDet_def {Np Nb : ℕ} (c : SzZeroConfig Np Nb) :
    configDet c = slaterDet (configSpinSet c) := by rfl

@[simp]
theorem fockInner_configDet {Np Nb : ℕ} (c₁ c₂ : SzZeroConfig Np Nb) :
    fockInner (configDet c₁) (configDet c₂) = if c₁ = c₂ then 1 else 0 := by
  rw [configDet_def, configDet_def, fockInner_slaterDet]
  exact if_congr configSpinSet_injective.eq_iff rfl rfl

/-- Spin-swap involution `(S_\alpha, S_\beta) \mapsto (S_\beta, S_\alpha)` on `SzZeroConfig`. -/
def swapConfig {Np Nb : ℕ} (c : SzZeroConfig Np Nb) : SzZeroConfig Np Nb := (c.2, c.1)

theorem swapConfig_def {Np Nb : ℕ} (c : SzZeroConfig Np Nb) : swapConfig c = (c.2, c.1) := by rfl

@[simp]
theorem swapConfig_swapConfig {Np Nb : ℕ} (c : SzZeroConfig Np Nb) :
    swapConfig (swapConfig c) = c := by cases c; rfl

/-! ### 2. CAR Single-Particle Actions, One-Body Eigenvalues, and Sec 4.1 States -/

private theorem neg_one_units_smul_eq {Nb : ℕ} (n : ℕ) (x : FermionFockSpace Nb) :
    ((-1 : ℤˣ) ^ n) • x = ((-1 : ℂ) ^ n) • x := by
  have h : ((((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ n := by push_cast; rfl
  rw [← h]; rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ n) with hu | hu <;> rw [hu] <;> simp

theorem fermionCreate_slaterDet {Nb : ℕ} (p : SpinOrbital Nb) (s : Finset (SpinOrbital Nb)) :
    fermionCreate p (slaterDet s) =
      if p ∈ s then 0 else ((-1 : ℂ) ^ (s.filter (· < p)).card) • slaterDet (insert p s) := by
  rw [fermionCreate_apply, slaterDet_def, TauCeti.ExteriorAlgebra.ι_mul_basis]
  split_ifs with hp
  · rfl
  · rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
      neg_one_units_smul_eq, ← slaterDet_def]
    congr 3; ext q; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hq, hqp⟩ ↦ ⟨hq.elim (fun he ↦ False.elim (hqp.ne he)) id, hqp⟩,
      fun ⟨hq, hqp⟩ ↦ ⟨Or.inr hq, hqp⟩⟩

theorem fermionAnnihilate_slaterDet {Nb : ℕ} (p : SpinOrbital Nb) (s : Finset (SpinOrbital Nb)) :
    fermionAnnihilate p (slaterDet s) =
      if p ∈ s then ((-1 : ℂ) ^ (s.filter (· < p)).card) • slaterDet (s.erase p) else 0 := by
  rw [fermionAnnihilate_def, slaterDet_def, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  split_ifs with hp
  · rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
      neg_one_units_smul_eq, ← slaterDet_def]
  · rfl

theorem fermionCreate_fermionAnnihilate_slaterDet {Nb : ℕ} (p : SpinOrbital Nb)
    (s : Finset (SpinOrbital Nb)) :
    fermionCreate p (fermionAnnihilate p (slaterDet s)) = if p ∈ s then slaterDet s else 0 := by
  rw [fermionCreate_apply, fermionAnnihilate_def, slaterDet_def]
  exact TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis (spinOrbitalBasis Nb) p s

theorem fermionCreate_fermionAnnihilate_slaterDet_of_not_mem_of_mem {Nb : ℕ}
    {i j : SpinOrbital Nb} {s : Finset (SpinOrbital Nb)} (hi : i ∉ s) (hj : j ∈ s) :
    fermionCreate i (fermionAnnihilate j (slaterDet s)) =
      ((-1 : ℂ) ^ ((s.filter (· < j)).card + ((s.erase j).filter (· < i)).card)) •
        slaterDet (insert i (s.erase j)) := by
  have hi' : i ∉ s.erase j := fun h ↦ hi (Finset.mem_of_mem_erase h)
  rw [fermionAnnihilate_slaterDet, ite_eq_left_iff.mpr (fun h ↦ absurd hj h), map_smul,
    fermionCreate_slaterDet, ite_eq_right_iff.mpr (fun h ↦ absurd h hi'), smul_smul,
    ← pow_add, add_comm]

theorem fockOneBody_slaterDet {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (s : Finset (SpinOrbital Nb)) :
    fockOneBody ε₀ (slaterDet s) = (∑ p ∈ s, (ε₀ (ofLex p).1 : ℂ)) • slaterDet s := by
  rw [fockOneBody_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    fermionCreate_fermionAnnihilate_slaterDet]
  have ht : ∀ κ b, (ε₀ κ : ℂ) • (if toLex (κ, b) ∈ s then slaterDet s else 0) =
      (if toLex (κ, b) ∈ s then (ε₀ κ : ℂ) else 0) • slaterDet s := fun κ b ↦ by split_ifs <;> simp
  simp_rw [ht, ← Finset.sum_smul]; congr 1
  have hp : (∑ κ : Fin Nb, ∑ b : Bool, if toLex (κ, b) ∈ s then (ε₀ κ : ℂ) else 0) =
      ∑ p : SpinOrbital Nb, if p ∈ s then (ε₀ (ofLex p).1 : ℂ) else 0 := by
    rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv toLex _ _ fun x ↦ by simp
  rw [hp, Finset.sum_ite_mem, Finset.univ_inter]

theorem fockOneBody_configDet {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ) (c : SzZeroConfig Np Nb) :
    fockOneBody ε₀ (configDet c) =
      ((∑ p ∈ c.1.1, ε₀ p + ∑ p ∈ c.2.1, ε₀ p : ℝ) : ℂ) • configDet c := by
  rw [configDet_def, fockOneBody_slaterDet]; congr 1
  rw [configSpinSet_def, Finset.sum_union (disjoint_spin_images c.1.1 c.2.1),
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst (toLex.injective h)),
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst (toLex.injective h))]
  push_cast; rfl

/-- Lower `Np` spatial orbitals `{0, ..., Np - 1}` inside `Fin Nb`. -/
def occBelow (Np Nb : ℕ) : Finset (Fin Nb) := Finset.univ.filter fun k : Fin Nb ↦ k.1 < Np

theorem occBelow_def (Np Nb : ℕ) :
    occBelow Np Nb = Finset.univ.filter fun k : Fin Nb ↦ k.1 < Np := by rfl

@[simp]
theorem mem_occBelow {Np Nb : ℕ} {k : Fin Nb} : k ∈ occBelow Np Nb ↔ k.1 < Np := by
  simp [occBelow_def]

theorem card_occBelow {Np Nb : ℕ} (hNp : Np ≤ Nb) : (occBelow Np Nb).card = Np := by
  have heq : occBelow Np Nb = Finset.map ⟨fun k : Fin Np ↦ ⟨k.1, lt_of_lt_of_le k.2 hNp⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ Finset.univ := by
    ext k; simp only [mem_occBelow, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Ground-state configuration `(occBelow Np Nb, occBelow Np Nb)`. -/
def gsConfig {Np Nb : ℕ} (hNb : Np ≤ Nb) : SzZeroConfig Np Nb :=
  (⟨occBelow Np Nb, card_occBelow hNb⟩, ⟨occBelow Np Nb, card_occBelow hNb⟩)

theorem gsConfig_def {Np Nb : ℕ} (hNb : Np ≤ Nb) :
    gsConfig hNb = (⟨occBelow Np Nb, card_occBelow hNb⟩, ⟨occBelow Np Nb, card_occBelow hNb⟩) :=
  by rfl

theorem card_hl_occ_exc {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    (insert ⟨Np, hNb⟩ ((occBelow Np Nb).erase ⟨Np - 1, by omega⟩)).card = Np := by
  have hm : (⟨Np - 1, by omega⟩ : Fin Nb) ∈ occBelow Np Nb := by rw [mem_occBelow]; dsimp; omega
  have hn : (⟨Np, hNb⟩ : Fin Nb) ∉ (occBelow Np Nb).erase ⟨Np - 1, by omega⟩ := fun h ↦ by
    have hlt := mem_occBelow.mp (Finset.mem_of_mem_erase h); dsimp at hlt; omega
  rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem hm,
    card_occBelow (by omega), Nat.sub_add_cancel hNp]

/-- `\alpha`-HOMO-to-LUMO single excitation configuration. -/
def alphaHLConfig {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) : SzZeroConfig Np Nb :=
  (⟨insert ⟨Np, hNb⟩ ((occBelow Np Nb).erase ⟨Np - 1, by omega⟩), card_hl_occ_exc hNp hNb⟩,
   ⟨occBelow Np Nb, card_occBelow (Nat.le_of_succ_le hNb)⟩)

/-- `\beta`-HOMO-to-LUMO single excitation configuration. -/
def betaHLConfig {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) : SzZeroConfig Np Nb :=
  swapConfig (alphaHLConfig hNp hNb)

theorem alphaHLConfig_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    alphaHLConfig hNp hNb =
      (⟨insert ⟨Np, hNb⟩ ((occBelow Np Nb).erase ⟨Np - 1, by omega⟩), card_hl_occ_exc hNp hNb⟩,
       ⟨occBelow Np Nb, card_occBelow (Nat.le_of_succ_le hNb)⟩) := by rfl

theorem betaHLConfig_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    betaHLConfig hNp hNb = swapConfig (alphaHLConfig hNp hNb) := by rfl

/-- Non-interacting FCI ground state `\Phi_0^{(0)}`
(`LR_Kahler_v2.tex`, Eq. `eqn:FCI ground state`). -/
def fciGroundState0 {Np Nb : ℕ} (hNb : Np ≤ Nb) : FermionFockSpace Nb := configDet (gsConfig hNb)

theorem fciGroundState0_def {Np Nb : ℕ} (hNb : Np ≤ Nb) :
    fciGroundState0 hNb = configDet (gsConfig hNb) := by rfl

/-- First-excited `\alpha` determinant `\Phi_\alpha^{(0)}`. -/
def fciExcitedAlpha0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) : FermionFockSpace Nb :=
  fermionCreate (toLex (⟨Np, hNb⟩, false))
    (fermionAnnihilate (toLex (⟨Np - 1, by omega⟩, false))
      (fciGroundState0 (Nat.le_of_succ_le hNb)))

/-- First-excited `\beta` determinant `\Phi_\beta^{(0)}`. -/
def fciExcitedBeta0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) : FermionFockSpace Nb :=
  fermionCreate (toLex (⟨Np, hNb⟩, true))
    (fermionAnnihilate (toLex (⟨Np - 1, by omega⟩, true))
      (fciGroundState0 (Nat.le_of_succ_le hNb)))

/-- Corrected first-excited singlet
`\Psi_S^{(0)} = (\Phi_\alpha^{(0)} + \Phi_\beta^{(0)})/\sqrt{2}`. -/
def fciSinglet0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) : FermionFockSpace Nb :=
  (1 / Real.sqrt 2 : ℂ) • (fciExcitedAlpha0 hNp hNb + fciExcitedBeta0 hNp hNb)

/-- Corrected first-excited triplet
`\Psi_T^{(0)} = (\Phi_\alpha^{(0)} - \Phi_\beta^{(0)})/\sqrt{2}`. -/
def fciTriplet0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) : FermionFockSpace Nb :=
  (1 / Real.sqrt 2 : ℂ) • (fciExcitedAlpha0 hNp hNb - fciExcitedBeta0 hNp hNb)

theorem fciExcitedAlpha0_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciExcitedAlpha0 hNp hNb = fermionCreate (toLex (⟨Np, hNb⟩, false))
      (fermionAnnihilate (toLex (⟨Np - 1, by omega⟩, false))
        (fciGroundState0 (Nat.le_of_succ_le hNb))) := by rfl

theorem fciExcitedBeta0_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciExcitedBeta0 hNp hNb = fermionCreate (toLex (⟨Np, hNb⟩, true))
      (fermionAnnihilate (toLex (⟨Np - 1, by omega⟩, true))
        (fciGroundState0 (Nat.le_of_succ_le hNb))) := by rfl

theorem fciSinglet0_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciSinglet0 hNp hNb =
      (1 / Real.sqrt 2 : ℂ) • (fciExcitedAlpha0 hNp hNb + fciExcitedBeta0 hNp hNb) := by rfl

theorem fciTriplet0_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciTriplet0 hNp hNb =
      (1 / Real.sqrt 2 : ℂ) • (fciExcitedAlpha0 hNp hNb - fciExcitedBeta0 hNp hNb) := by rfl

private theorem card_gs_lt_homo_lumo {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) (σ : Bool) :
    ((configSpinSet (gsConfig (Nat.le_of_succ_le hNb))).filter
        (· < toLex (⟨Np - 1, by omega⟩, σ))).card +
      (((configSpinSet (gsConfig (Nat.le_of_succ_le hNb))).erase
        (toLex (⟨Np - 1, by omega⟩, σ))).filter (· < toLex (⟨Np, hNb⟩, σ))).card =
      if σ then 4 * Np - 2 else 4 * Np - 3 := by
  let gs := gsConfig (Nat.le_of_succ_le hNb)
  let c₀ : SzZeroConfig (Np - 1) Nb := gsConfig (by omega : Np - 1 ≤ Nb)
  let i : Fin Nb := ⟨Np - 1, by omega⟩
  have hi : i.1 = Np - 1 := rfl
  have hm0 : toLex (i, σ) ∈ configSpinSet gs := by
    cases σ <;> simp [gs, gsConfig_def, i] <;> omega
  have hlt2 : ((configSpinSet gs).erase (toLex (i, σ))).filter (· < toLex (⟨Np, hNb⟩, σ)) =
      (configSpinSet gs).erase (toLex (i, σ)) := by
    rw [Finset.filter_eq_self]; intro p hp; obtain ⟨⟨k, ρ⟩, rfl⟩ := toLex.surjective p
    have hk : k.1 < Np := by cases ρ <;> simpa [gs, gsConfig_def] using Finset.mem_of_mem_erase hp
    rw [toLex_lt_toLex_iff]; left; exact Fin.mk_lt_mk.mpr hk
  have h2 : (((configSpinSet gs).erase (toLex (i, σ))).filter (· < toLex (⟨Np, hNb⟩, σ))).card =
      2 * Np - 1 := by rw [hlt2, Finset.card_erase_of_mem hm0, card_configSpinSet gs]
  have h1 : ((configSpinSet gs).filter (· < toLex (i, σ))).card =
      if σ then 2 * Np - 1 else 2 * (Np - 1) := by
    cases σ
    · have heq : (configSpinSet gs).filter (· < toLex (i, false)) = configSpinSet c₀ :=
        mem_toLex_ext fun k τ ↦ by
          simp only [Finset.mem_filter, mem_configSpinSet, gs, c₀, gsConfig_def, mem_occBelow,
            toLex_lt_toLex_iff, Fin.lt_def, Fin.ext_iff, hi, bool_lt_false]
          cases τ <;> simp <;> omega
      rw [heq, card_configSpinSet c₀]; simp
    · have hn : toLex (i, false) ∉ configSpinSet c₀ := by simp [c₀, gsConfig_def, hi]
      have heq : (configSpinSet gs).filter (· < toLex (i, true)) =
          insert (toLex (i, false)) (configSpinSet c₀) := mem_toLex_ext fun k τ ↦ by
        simp only [Finset.mem_filter, Finset.mem_insert, mem_configSpinSet, gs, c₀, gsConfig_def,
          mem_occBelow, toLex_lt_toLex_iff, Fin.lt_def, toLex.injective.eq_iff, Prod.ext_iff,
          Fin.ext_iff, hi, bool_lt_true_iff]
        cases τ <;> simp <;> omega
      rw [heq, Finset.card_insert_of_notMem hn, card_configSpinSet c₀]; simp; omega
  rw [h1, h2]; cases σ <;> simp <;> omega

/-- In `Lex` ordering, `\Phi_\alpha^{(0)} = -\mathrm{configDet}(\alpha\text{-HL})`. -/
theorem fciExcitedAlpha0_eq_neg_configDet {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciExcitedAlpha0 hNp hNb = -configDet (alphaHLConfig hNp hNb) := by
  rw [fciExcitedAlpha0_def, fciGroundState0_def, configDet_def,
    fermionCreate_fermionAnnihilate_slaterDet_of_not_mem_of_mem
      (by simp [gsConfig_def]) (by simp [gsConfig_def]; omega),
    card_gs_lt_homo_lumo hNp hNb false, ite_eq_right Bool.false_ne_true,
    show 4 * Np - 3 = 2 * (2 * Np - 2) + 1 by omega, pow_add, pow_mul]
  have hpow : ((-1 : ℂ) ^ 2) ^ (2 * Np - 2) * (-1 : ℂ) ^ 1 = -1 := by norm_num
  rw [hpow, neg_one_smul, configDet_def]; congr 2; refine mem_toLex_ext fun k τ ↦ ?_
  cases τ <;> simp [gsConfig_def, alphaHLConfig_def, Finset.mem_erase, Prod.ext_iff, Fin.ext_iff]

/-- In `Lex` ordering, `\Phi_\beta^{(0)} = +\mathrm{configDet}(\beta\text{-HL})`. -/
theorem fciExcitedBeta0_eq_configDet {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciExcitedBeta0 hNp hNb = configDet (betaHLConfig hNp hNb) := by
  rw [fciExcitedBeta0_def, fciGroundState0_def, configDet_def,
    fermionCreate_fermionAnnihilate_slaterDet_of_not_mem_of_mem
      (by simp [gsConfig_def]) (by simp [gsConfig_def]; omega),
    card_gs_lt_homo_lumo hNp hNb true, ite_eq_left rfl,
    show 4 * Np - 2 = 2 * (2 * Np - 1) by omega, pow_mul]
  have hpow : ((-1 : ℂ) ^ 2) ^ (2 * Np - 1) = 1 := by norm_num
  rw [hpow, one_smul, configDet_def]; congr 1; refine mem_toLex_ext fun k τ ↦ ?_
  cases τ <;> simp [gsConfig_def, betaHLConfig_def, swapConfig_def, alphaHLConfig_def,
    Finset.mem_erase, Prod.ext_iff, Fin.ext_iff]

theorem alphaHLConfig_ne_betaHLConfig {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    alphaHLConfig hNp hNb ≠ betaHLConfig hNp hNb := by
  intro h
  have hm : (⟨Np, hNb⟩ : Fin Nb) ∈ (betaHLConfig hNp hNb).1.1 := by
    rw [← h]; simp [alphaHLConfig_def]
  simp only [betaHLConfig_def, swapConfig_def, alphaHLConfig_def, mem_occBelow] at hm
  exact Nat.lt_irrefl Np hm

private theorem inv_sqrt_two_mul_self :
    starRingEnd ℂ (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = (1 / 2 : ℂ) := by
  have hc : (1 / Real.sqrt 2 : ℂ) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [hc, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
    Real.mul_self_sqrt (by norm_num)]; push_cast; ring

private theorem fockInner_hl_comb {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) (s₁ s₂ : ℂ) :
    fockInner ((1 / Real.sqrt 2 : ℂ) • (-configDet (alphaHLConfig hNp hNb) +
        s₁ • configDet (betaHLConfig hNp hNb)))
      ((1 / Real.sqrt 2 : ℂ) • (-configDet (alphaHLConfig hNp hNb) +
        s₂ • configDet (betaHLConfig hNp hNb))) =
      (1 / 2 : ℂ) * (1 + starRingEnd ℂ s₁ * s₂) := by
  have hne := alphaHLConfig_ne_betaHLConfig hNp hNb
  rw [fockInner_smul_left, fockInner_smul_right, ← mul_assoc, inv_sqrt_two_mul_self,
    fockInner_add_left, fockInner_add_right, fockInner_add_right, fockInner_smul_left,
    fockInner_smul_left, fockInner_smul_right, fockInner_smul_right, fockInner_neg_left,
    fockInner_neg_left, fockInner_neg_right, fockInner_neg_right]
  simp only [fockInner_configDet, hne, hne.symm, ite_true, ite_false]; ring

@[simp]
theorem fockInner_fciSinglet0_self {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockInner (fciSinglet0 hNp hNb) (fciSinglet0 hNp hNb) = 1 := by
  rw [fciSinglet0_def, fciExcitedAlpha0_eq_neg_configDet, fciExcitedBeta0_eq_configDet]
  have h := fockInner_hl_comb hNp hNb 1 1; simp only [one_smul, map_one] at h; rw [h]; norm_num

@[simp]
theorem fockInner_fciTriplet0_self {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockInner (fciTriplet0 hNp hNb) (fciTriplet0 hNp hNb) = 1 := by
  rw [fciTriplet0_def, fciExcitedAlpha0_eq_neg_configDet, fciExcitedBeta0_eq_configDet,
    sub_eq_add_neg, ← neg_one_smul ℂ (configDet (betaHLConfig hNp hNb))]
  have h := fockInner_hl_comb hNp hNb (-1) (-1); rw [h]; norm_num

@[simp]
theorem fockInner_fciSinglet0_fciTriplet0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockInner (fciSinglet0 hNp hNb) (fciTriplet0 hNp hNb) = 0 := by
  rw [fciSinglet0_def, fciTriplet0_def, fciExcitedAlpha0_eq_neg_configDet,
    fciExcitedBeta0_eq_configDet, sub_eq_add_neg,
    ← neg_one_smul ℂ (configDet (betaHLConfig hNp hNb))]
  have h := fockInner_hl_comb hNp hNb 1 (-1); simp only [one_smul] at h; rw [h]; norm_num

theorem fockOneBody_fciGroundState0 {Np Nb : ℕ} (hNb : Np ≤ Nb) (ε₀ : Fin Nb → ℝ) :
    fockOneBody ε₀ (fciGroundState0 hNb) =
      (((2 : ℝ) * ∑ i ∈ occBelow Np Nb, ε₀ i : ℝ) : ℂ) • fciGroundState0 hNb := by
  rw [fciGroundState0_def, fockOneBody_configDet, gsConfig_def]; congr 2; ring

private theorem sum_alphaHL_occ {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) (ε₀ : Fin Nb → ℝ) :
    ∑ p ∈ (alphaHLConfig hNp hNb).1.1, ε₀ p =
      ∑ i ∈ occBelow Np Nb, ε₀ i + (ε₀ ⟨Np, hNb⟩ - ε₀ ⟨Np - 1, by omega⟩) := by
  have hm : (⟨Np - 1, by omega⟩ : Fin Nb) ∈ occBelow Np Nb := by rw [mem_occBelow]; dsimp; omega
  have hn : (⟨Np, hNb⟩ : Fin Nb) ∉ (occBelow Np Nb).erase ⟨Np - 1, by omega⟩ := fun h ↦ by
    have hlt := mem_occBelow.mp (Finset.mem_of_mem_erase h); dsimp at hlt; omega
  simp only [alphaHLConfig_def]
  rw [Finset.sum_insert hn, ← Finset.add_sum_erase (occBelow Np Nb) ε₀ hm]; ring

theorem fockOneBody_fciExcitedAlpha0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (ε₀ : Fin Nb → ℝ) :
    fockOneBody ε₀ (fciExcitedAlpha0 hNp hNb) =
      (((2 : ℝ) * ∑ i ∈ occBelow Np Nb, ε₀ i +
        (ε₀ ⟨Np, hNb⟩ - ε₀ ⟨Np - 1, by omega⟩) : ℝ) : ℂ) • fciExcitedAlpha0 hNp hNb := by
  rw [fciExcitedAlpha0_eq_neg_configDet, map_neg, fockOneBody_configDet, smul_neg,
    sum_alphaHL_occ hNp hNb ε₀]; congr 2; simp [alphaHLConfig_def]; ring

theorem fockOneBody_fciExcitedBeta0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (ε₀ : Fin Nb → ℝ) :
    fockOneBody ε₀ (fciExcitedBeta0 hNp hNb) =
      (((2 : ℝ) * ∑ i ∈ occBelow Np Nb, ε₀ i +
        (ε₀ ⟨Np, hNb⟩ - ε₀ ⟨Np - 1, by omega⟩) : ℝ) : ℂ) • fciExcitedBeta0 hNp hNb := by
  rw [fciExcitedBeta0_eq_configDet, fockOneBody_configDet]
  have h1 : (betaHLConfig hNp hNb).1.1 = occBelow Np Nb := rfl
  have h2 : (betaHLConfig hNp hNb).2.1 = (alphaHLConfig hNp hNb).1.1 := rfl
  rw [h1, h2, sum_alphaHL_occ hNp hNb ε₀]; congr 2; ring

/-! ### 3. Spin Operators, Spin-Swap Parity, and Commutation with H_η -/

/-- Spin-raising operator `\widehat{S}_+ = \sum_p \widehat{a}_{p\alpha}^\dagger
\widehat{a}_{p\beta}`. -/
def fockSpinPlus {Nb : ℕ} : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  ∑ p : Fin Nb, fermionCreate (toLex (p, false)) ∘ₗ fermionAnnihilate (toLex (p, true))

/-- Spin-lowering operator `\widehat{S}_- = \sum_p \widehat{a}_{p\beta}^\dagger
\widehat{a}_{p\alpha}`. -/
def fockSpinMinus {Nb : ℕ} : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  ∑ p : Fin Nb, fermionCreate (toLex (p, true)) ∘ₗ fermionAnnihilate (toLex (p, false))

/-- Spin projection `\widehat{S}_z = \frac{1}{2} \sum_p (\widehat{n}_{p\alpha} -
\widehat{n}_{p\beta})`. -/
def fockSpinZ {Nb : ℕ} : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  ((1 / 2 : ℝ) : ℂ) • ∑ p : Fin Nb,
    (fermionCreate (toLex (p, false)) ∘ₗ fermionAnnihilate (toLex (p, false)) -
      fermionCreate (toLex (p, true)) ∘ₗ fermionAnnihilate (toLex (p, true)))

/-- Total spin squared `\widehat{S}^2 = \widehat{S}_- \widehat{S}_+ + \widehat{S}_z
(\widehat{S}_z + I)`. -/
def fockSpinSq {Nb : ℕ} : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  fockSpinMinus ∘ₗ fockSpinPlus + fockSpinZ ∘ₗ (fockSpinZ + LinearMap.id)

/-- Spatial-orbital-preserving spin-swap map `\sigma \mapsto \neg\sigma`. -/
def fockSpinSwap {Nb : ℕ} : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  ExteriorAlgebra.map ((spinOrbitalBasis Nb).constr ℂ fun p ↦
    spinOrbitalBasis Nb (toLex ((ofLex p).1, !(ofLex p).2)))

/-- Spin-swap parity `\Pi = (-1)^{N_p} \widehat{U}_{\alpha\leftrightarrow\beta}` on `N_p` pairs. -/
def fockParity (Np : ℕ) {Nb : ℕ} : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  ((-1 : ℂ) ^ Np) • fockSpinSwap

theorem fockSpinPlus_def {Nb : ℕ} :
    (fockSpinPlus : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb) =
      ∑ p : Fin Nb, fermionCreate (toLex (p, false)) ∘ₗ fermionAnnihilate (toLex (p, true)) :=
  by rfl

theorem fockSpinMinus_def {Nb : ℕ} :
    (fockSpinMinus : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb) =
      ∑ p : Fin Nb, fermionCreate (toLex (p, true)) ∘ₗ fermionAnnihilate (toLex (p, false)) :=
  by rfl

theorem fockSpinZ_def {Nb : ℕ} :
    (fockSpinZ : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb) =
      ((1 / 2 : ℝ) : ℂ) • ∑ p : Fin Nb,
        (fermionCreate (toLex (p, false)) ∘ₗ fermionAnnihilate (toLex (p, false)) -
          fermionCreate (toLex (p, true)) ∘ₗ fermionAnnihilate (toLex (p, true))) := by rfl

theorem fockSpinSq_def {Nb : ℕ} :
    (fockSpinSq : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb) =
      fockSpinMinus ∘ₗ fockSpinPlus + fockSpinZ ∘ₗ (fockSpinZ + LinearMap.id) := by rfl

theorem fockSpinSwap_def {Nb : ℕ} :
    (fockSpinSwap : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb) =
      ExteriorAlgebra.map ((spinOrbitalBasis Nb).constr ℂ fun p ↦
        spinOrbitalBasis Nb (toLex ((ofLex p).1, !(ofLex p).2))) := by rfl

theorem fockParity_def (Np : ℕ) {Nb : ℕ} :
    (fockParity Np : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb) =
      ((-1 : ℂ) ^ Np) • fockSpinSwap := by rfl

theorem fockSpinZ_configDet {Np Nb : ℕ} (c : SzZeroConfig Np Nb) : fockSpinZ (configDet c) = 0 := by
  rw [fockSpinZ_def, configDet_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    fermionCreate_fermionAnnihilate_slaterDet, mem_configSpinSet, Finset.sum_sub_distrib]
  have hs₁ : (∑ p : Fin Nb, if p ∈ c.1.1 then slaterDet (configSpinSet c) else 0) =
      (Np : ℕ) • slaterDet (configSpinSet c) := by simp [Finset.sum_ite_mem, c.1.2]
  have hs₂ : (∑ p : Fin Nb, if p ∈ c.2.1 then slaterDet (configSpinSet c) else 0) =
      (Np : ℕ) • slaterDet (configSpinSet c) := by simp [Finset.sum_ite_mem, c.2.2]
  rw [hs₁, hs₂, sub_self, smul_zero]

private def spinBlockList {Nb : ℕ} (Sα Sβ : Finset (Fin Nb)) (k : Fin Nb) :
    List (SpinOrbital Nb) :=
  (if k ∈ Sα then [toLex (k, false)] else []) ++ (if k ∈ Sβ then [toLex (k, true)] else [])

private theorem sort_configSpinSet_eq_flatMap {Np Nb : ℕ} (c : SzZeroConfig Np Nb) :
    (configSpinSet c).sort = (List.finRange Nb).flatMap (spinBlockList c.1.1 c.2.1) := by
  let L := (List.finRange Nb).flatMap (spinBlockList c.1.1 c.2.1)
  have hm : ∀ p : SpinOrbital Nb, p ∈ L ↔ p ∈ configSpinSet c := by
    intro p; obtain ⟨⟨k, σ⟩, rfl⟩ := toLex.surjective p
    simp only [L, List.mem_flatMap, List.mem_finRange, true_and, spinBlockList, List.mem_append,
      mem_configSpinSet]
    refine ⟨?_, fun h ↦ ⟨k, by cases σ <;> [left; right] <;> simp [h]⟩⟩
    rintro ⟨j, h | h⟩ <;> split_ifs at h <;> simp_all [toLex.injective.eq_iff, Prod.ext_iff]
  have hL : L.Pairwise (· < ·) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun k _ ↦ by dsimp [spinBlockList]; split_ifs <;> simp [Prod.Lex.lt_iff], ?_⟩
    refine (List.pairwise_lt_finRange Nb).imp fun {k₁ k₂} hk p hp q hq ↦ ?_
    have hk₁ : (ofLex p).1 = k₁ := by
      dsimp [spinBlockList] at hp
      rcases List.mem_append.mp hp with h | h <;> split_ifs at h <;> simp_all
    have hk₂ : (ofLex q).1 = k₂ := by
      dsimp [spinBlockList] at hq
      rcases List.mem_append.mp hq with h | h <;> split_ifs at h <;> simp_all
    rw [Prod.Lex.lt_iff]; left; rw [hk₁, hk₂]; exact hk
  refine List.Perm.eq_of_pairwise' ((configSpinSet c).pairwise_sort (· ≤ ·)) (hL.imp le_of_lt) ?_
  exact (List.perm_ext_iff_of_nodup ((configSpinSet c).sort_nodup (· ≤ ·)) hL.nodup).mpr
    fun p ↦ by rw [Finset.mem_sort, hm]

private theorem fockSpinSwap_prod_block {Nb : ℕ} (Sα Sβ : Finset (Fin Nb)) (k : Fin Nb) :
    fockSpinSwap (fockWedgeProd (spinBlockList Sα Sβ k)) =
      (if k ∈ Sα ∩ Sβ then (-1 : ℂ) else 1) • fockWedgeProd (spinBlockList Sβ Sα k) := by
  let swapLin : (SpinOrbital Nb → ℂ) →ₗ[ℂ] (SpinOrbital Nb → ℂ) :=
    (spinOrbitalBasis Nb).constr ℂ fun p ↦ spinOrbitalBasis Nb (toLex ((ofLex p).1, !(ofLex p).2))
  let Φ : FermionFockSpace Nb →ₐ[ℂ] FermionFockSpace Nb := ExteriorAlgebra.map swapLin
  have hswap : ∀ j σ, Φ (ExteriorAlgebra.ι ℂ (spinOrbitalBasis Nb (toLex (j, σ)))) =
      ExteriorAlgebra.ι ℂ (spinOrbitalBasis Nb (toLex (j, !σ))) := fun j σ ↦ by
    simp [Φ, swapLin, ExteriorAlgebra.map_apply_ι]
  change Φ (fockWedgeProd (spinBlockList Sα Sβ k)) = _
  rw [fockWedgeProd_def, fockWedgeProd_def]; dsimp [spinBlockList]
  by_cases hα : k ∈ Sα <;> by_cases hβ : k ∈ Sβ
  · simp only [hα, hβ, ↓reduceIte, Finset.mem_inter, and_self, List.singleton_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul, hswap,
      Bool.not_false, Bool.not_true, neg_smul, one_smul]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ)
      (spinOrbitalBasis Nb (toLex (k, true))) (spinOrbitalBasis Nb (toLex (k, false))))
  · simp only [hα, hβ, ↓reduceIte, Finset.mem_inter, and_false, List.append_nil, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_smul, hswap,
      Bool.not_false]
  · simp only [hα, hβ, ↓reduceIte, Finset.mem_inter, false_and, List.append_nil, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_smul, hswap,
      Bool.not_true]
  · simp only [hα, hβ, ↓reduceIte, Finset.mem_inter, false_and, List.append_nil, List.map_nil,
      List.prod_nil, map_one, one_smul]

theorem fockSpinSwap_configDet {Np Nb : ℕ} (c : SzZeroConfig Np Nb) :
    fockSpinSwap (configDet c) =
      ((-1 : ℂ) ^ (c.1.1 ∩ c.2.1).card) • configDet (swapConfig c) := by
  let swapLin : (SpinOrbital Nb → ℂ) →ₗ[ℂ] (SpinOrbital Nb → ℂ) :=
    (spinOrbitalBasis Nb).constr ℂ fun p ↦ spinOrbitalBasis Nb (toLex ((ofLex p).1, !(ofLex p).2))
  let Φ : FermionFockSpace Nb →ₐ[ℂ] FermionFockSpace Nb := ExteriorAlgebra.map swapLin
  have hΦ : ∀ x, fockSpinSwap x = Φ x := fun _ ↦ rfl
  have hprod : ∀ l : List (Fin Nb),
      Φ (fockWedgeProd (l.flatMap (spinBlockList c.1.1 c.2.1))) =
        ((l.map fun k ↦ if k ∈ c.1.1 ∩ c.2.1 then (-1 : ℂ) else 1).prod) •
          fockWedgeProd (l.flatMap (spinBlockList c.2.1 c.1.1)) := by
    intro l; induction l with
    | nil => simp [fockWedgeProd_def]
    | cons k ks ih =>
      simp only [List.flatMap_cons, fockWedgeProd_def, List.map_append, List.prod_append]
      rw [map_mul, ← fockWedgeProd_def, ← fockWedgeProd_def, ih, ← hΦ, fockSpinSwap_prod_block,
        fockWedgeProd_def, fockWedgeProd_def, List.map_cons, List.prod_cons, smul_mul_smul_comm]
  rw [configDet_def, configDet_def, slaterDet_eq_fockWedgeProd_sort,
    slaterDet_eq_fockWedgeProd_sort, sort_configSpinSet_eq_flatMap c,
    sort_configSpinSet_eq_flatMap (swapConfig c), hΦ, hprod]
  congr 1; rw [← Fin.prod_univ_def, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem fockParity_configDet {Np Nb : ℕ} (c : SzZeroConfig Np Nb) :
    fockParity Np (configDet c) =
      ((-1 : ℂ) ^ (Np - (c.1.1 ∩ c.2.1).card)) • configDet (swapConfig c) := by
  rw [fockParity_def, LinearMap.smul_apply, fockSpinSwap_configDet, smul_smul, ← pow_add]
  have hle : (c.1.1 ∩ c.2.1).card ≤ Np :=
    (Finset.card_le_card Finset.inter_subset_left).trans c.1.2.le
  rw [show Np + (c.1.1 ∩ c.2.1).card = (Np - (c.1.1 ∩ c.2.1).card) + 2 * (c.1.1 ∩ c.2.1).card
    by omega, pow_add, pow_mul]; norm_num

theorem fockSpinSwap_comp_fockSpinSwap {Nb : ℕ} :
    fockSpinSwap (Nb := Nb) ∘ₗ fockSpinSwap = LinearMap.id := by
  let swapLin : (SpinOrbital Nb → ℂ) →ₗ[ℂ] (SpinOrbital Nb → ℂ) :=
    (spinOrbitalBasis Nb).constr ℂ fun p ↦ spinOrbitalBasis Nb (toLex ((ofLex p).1, !(ofLex p).2))
  have hc : swapLin.comp swapLin = LinearMap.id :=
    (spinOrbitalBasis Nb).ext fun p ↦ by simp [swapLin]
  refine LinearMap.ext fun x ↦ ?_
  change (ExteriorAlgebra.map swapLin) ((ExteriorAlgebra.map swapLin) x) = x
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hc, ExteriorAlgebra.map_id,
    AlgHom.id_apply]

theorem fockParity_comp_fockParity (Np : ℕ) {Nb : ℕ} :
    fockParity Np (Nb := Nb) ∘ₗ fockParity Np = LinearMap.id := by
  rw [fockParity_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    fockSpinSwap_comp_fockSpinSwap, ← pow_add, ← two_mul, pow_mul]; norm_num

theorem fockParity_comp_fockParity_configDet {Np Nb : ℕ} (c : SzZeroConfig Np Nb) :
    fockParity Np (fockParity Np (configDet c)) = configDet c := by
  simpa using LinearMap.congr_fun (fockParity_comp_fockParity Np (Nb := Nb)) (configDet c)

theorem fockParity_fciGroundState0 {Np Nb : ℕ} (hNb : Np ≤ Nb) :
    fockParity Np (fciGroundState0 hNb) = fciGroundState0 hNb := by
  rw [fciGroundState0_def, fockParity_configDet]
  have hi : ((gsConfig hNb).1.1 ∩ (gsConfig hNb).2.1).card = Np := by
    simp [gsConfig_def, card_occBelow hNb]
  have hs : swapConfig (gsConfig hNb) = gsConfig hNb := by ext i <;> rfl
  rw [hi, Nat.sub_self, pow_zero, one_smul, hs]

theorem fockParity_fciExcitedAlpha0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockParity Np (fciExcitedAlpha0 hNp hNb) = fciExcitedBeta0 hNp hNb := by
  rw [fciExcitedAlpha0_eq_neg_configDet, map_neg, fockParity_configDet]
  have hi : (alphaHLConfig hNp hNb).1.1 ∩ (alphaHLConfig hNp hNb).2.1 =
      (occBelow Np Nb).erase ⟨Np - 1, by omega⟩ := by
    ext k; simp only [alphaHLConfig_def, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase,
      mem_occBelow]
    exact ⟨fun ⟨h, _⟩ ↦
      h.elim (fun he ↦ False.elim (by have hv : k.1 = Np := congrArg Fin.val he; omega)) id,
      fun h ↦ ⟨Or.inr h, h.2⟩⟩
  have hm : (⟨Np - 1, by omega⟩ : Fin Nb) ∈ occBelow Np Nb := by rw [mem_occBelow]; dsimp; omega
  rw [hi, Finset.card_erase_of_mem hm, card_occBelow (Nat.le_of_succ_le hNb),
    Nat.sub_sub_self hNp, pow_one, neg_one_smul, neg_neg, ← betaHLConfig_def,
    ← fciExcitedBeta0_eq_configDet]

theorem fockParity_fciExcitedBeta0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockParity Np (fciExcitedBeta0 hNp hNb) = fciExcitedAlpha0 hNp hNb := by
  rw [← fockParity_fciExcitedAlpha0 hNp hNb]
  exact LinearMap.congr_fun (fockParity_comp_fockParity Np) _

theorem fockParity_fciSinglet0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockParity Np (fciSinglet0 hNp hNb) = fciSinglet0 hNp hNb := by
  rw [fciSinglet0_def, map_smul, map_add, fockParity_fciExcitedAlpha0, fockParity_fciExcitedBeta0,
    add_comm]

theorem fockParity_fciTriplet0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockParity Np (fciTriplet0 hNp hNb) = -fciTriplet0 hNp hNb := by
  rw [fciTriplet0_def, map_smul, map_sub, fockParity_fciExcitedAlpha0, fockParity_fciExcitedBeta0,
    ← neg_sub, smul_neg]

private theorem fockSpinSwap_comm_spinSummedExcite {Nb : ℕ} (κ μ : Fin Nb) :
    spinSummedExcite κ μ ∘ₗ fockSpinSwap = fockSpinSwap ∘ₗ spinSummedExcite κ μ := by
  let swapLin : (SpinOrbital Nb → ℂ) →ₗ[ℂ] (SpinOrbital Nb → ℂ) :=
    (spinOrbitalBasis Nb).constr ℂ fun p ↦ spinOrbitalBasis Nb (toLex ((ofLex p).1, !(ofLex p).2))
  let Φ : FermionFockSpace Nb →ₐ[ℂ] FermionFockSpace Nb := ExteriorAlgebra.map swapLin
  have hΦ : ∀ x, fockSpinSwap x = Φ x := fun _ ↦ rfl
  have hCreate : ∀ j σ x, fermionCreate (toLex (j, σ)) (Φ x) =
      Φ (fermionCreate (toLex (j, !σ)) x) := fun j σ x ↦ by
    rw [fermionCreate_apply, fermionCreate_apply, map_mul, ExteriorAlgebra.map_apply_ι]
    simp [Φ, swapLin]
  have hAnn : ∀ j σ x, fermionAnnihilate (toLex (j, σ)) (Φ x) =
      Φ (fermionAnnihilate (toLex (j, !σ)) x) := by
    intro j σ x; rw [fermionAnnihilate_def, fermionAnnihilate_def]; dsimp [Φ]
    rw [ExteriorAlgebra.contractLeft_map]
    have hd : ((spinOrbitalBasis Nb).coord (toLex (j, σ))).comp swapLin =
        (spinOrbitalBasis Nb).coord (toLex (j, !σ)) := by
      apply (spinOrbitalBasis Nb).ext; intro r; obtain ⟨⟨k, τ⟩, rfl⟩ := toLex.surjective r
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, ofLex_toLex, swapLin,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        toLex.injective.eq_iff, Prod.ext_iff]
      cases σ <;> cases τ <;> simp [eq_comm]
    rw [hd]
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, spinSummedExcite_def, hΦ, hΦ, Fintype.sum_bool,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, map_add, hAnn, hCreate, hAnn, hCreate,
    Bool.not_false, Bool.not_true, add_comm]

private theorem excite_comm {Nb : ℕ} (a b c d : SpinOrbital Nb) :
    (fermionCreate a ∘ₗ fermionAnnihilate b) ∘ₗ (fermionCreate c ∘ₗ fermionAnnihilate d) -
        (fermionCreate c ∘ₗ fermionAnnihilate d) ∘ₗ (fermionCreate a ∘ₗ fermionAnnihilate b) =
      (if b = c then fermionCreate a ∘ₗ fermionAnnihilate d else 0) -
        (if a = d then fermionCreate c ∘ₗ fermionAnnihilate b else 0) := by
  refine LinearMap.ext fun x ↦ ?_; simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  have hbc := eq_sub_of_add_eq'
    (fermionCreate_fermionAnnihilate_anticomm c b (fermionAnnihilate d x))
  have had := eq_sub_of_add_eq
    (fermionCreate_fermionAnnihilate_anticomm a d (fermionAnnihilate b x))
  have h2 := eq_neg_of_add_eq_zero_left
    (fermionCreate_anticomm a c (fermionAnnihilate b (fermionAnnihilate d x)))
  have h3 := eq_neg_of_add_eq_zero_left (fermionAnnihilate_anticomm b d x)
  rw [hbc, map_sub, h2, h3, map_neg, map_neg, neg_neg, had, map_sub]
  by_cases hbc' : b = c <;> by_cases had' : a = d <;> simp [hbc', had', eq_comm]; abel

private theorem spinGenerator_comm_spinSummedExcite {Nb : ℕ} (σ₁ σ₂ : Bool) (κ μ : Fin Nb) :
    (∑ p : Fin Nb, fermionCreate (toLex (p, σ₁)) ∘ₗ fermionAnnihilate (toLex (p, σ₂))) ∘ₗ
        spinSummedExcite κ μ =
      spinSummedExcite κ μ ∘ₗ
        (∑ p : Fin Nb, fermionCreate (toLex (p, σ₁)) ∘ₗ fermionAnnihilate (toLex (p, σ₂))) := by
  refine LinearMap.ext fun x ↦ ?_; rw [← sub_eq_zero]
  have hsub : ((∑ p : Fin Nb, fermionCreate (toLex (p, σ₁)) ∘ₗ fermionAnnihilate (toLex (p, σ₂))) ∘ₗ
      spinSummedExcite κ μ) x - (spinSummedExcite κ μ ∘ₗ ∑ p : Fin Nb,
        fermionCreate (toLex (p, σ₁)) ∘ₗ fermionAnnihilate (toLex (p, σ₂))) x =
      ∑ p : Fin Nb, ∑ σ : Bool,
        ((if toLex (p, σ₂) = toLex (κ, σ) then
          (fermionCreate (toLex (p, σ₁)) ∘ₗ fermionAnnihilate (toLex (μ, σ))) x else 0) -
        (if toLex (p, σ₁) = toLex (μ, σ) then
          (fermionCreate (toLex (κ, σ)) ∘ₗ fermionAnnihilate (toLex (p, σ₂))) x else 0)) := by
    simp only [spinSummedExcite_def, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hc := LinearMap.congr_fun
      (excite_comm (toLex (p, σ₁)) (toLex (p, σ₂)) (toLex (κ, σ)) (toLex (μ, σ))) x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply,
      apply_ite (fun f : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb ↦ f x),
      LinearMap.zero_apply] at hc
    exact hc
  rw [hsub]
  simp_rw [Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  have hL : (∑ p : Fin Nb, ∑ σ : Bool, if toLex (p, σ₂) = toLex (κ, σ) then
        (fermionCreate (toLex (p, σ₁)) ∘ₗ fermionAnnihilate (toLex (μ, σ))) x else 0) =
      (fermionCreate (toLex (κ, σ₁)) ∘ₗ fermionAnnihilate (toLex (μ, σ₂))) x := by
    rw [Fintype.sum_eq_single κ fun p hp ↦ Fintype.sum_eq_zero _ fun σ ↦ by
        simp [show toLex (p, σ₂) ≠ toLex (κ, σ)
          from fun h ↦ hp (congrArg Prod.fst (toLex.injective h))],
      Fintype.sum_eq_single σ₂ fun σ hσ ↦ by simp [hσ.symm], ite_eq_left rfl]
  have hR : (∑ p : Fin Nb, ∑ σ : Bool, if toLex (p, σ₁) = toLex (μ, σ) then
        (fermionCreate (toLex (κ, σ)) ∘ₗ fermionAnnihilate (toLex (p, σ₂))) x else 0) =
      (fermionCreate (toLex (κ, σ₁)) ∘ₗ fermionAnnihilate (toLex (μ, σ₂))) x := by
    rw [Fintype.sum_eq_single μ fun p hp ↦ Fintype.sum_eq_zero _ fun σ ↦ by
        simp [show toLex (p, σ₁) ≠ toLex (μ, σ)
          from fun h ↦ hp (congrArg Prod.fst (toLex.injective h))],
      Fintype.sum_eq_single σ₁ fun σ hσ ↦ by simp [hσ.symm], ite_eq_left rfl]
  rw [hL, hR]

private theorem comm_fockHamiltonian_of_comm_spinSummedExcite {Nb : ℕ}
    (T : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb)
    (hc : ∀ κ μ : Fin Nb, spinSummedExcite κ μ ∘ₗ T = T ∘ₗ spinSummedExcite κ μ)
    (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) (η : ℝ) :
    fockHamiltonian ε₀ V η ∘ₗ T = T ∘ₗ fockHamiltonian ε₀ V η := by
  have hE : ∀ κ μ x, spinSummedExcite κ μ (T x) = T (spinSummedExcite κ μ x) :=
    fun κ μ x ↦ LinearMap.congr_fun (hc κ μ) x
  refine LinearMap.ext fun x ↦ ?_
  have hOne : fockOneBody ε₀ (T x) = T (fockOneBody ε₀ x) := by
    have hf : fockOneBody ε₀ = ∑ κ : Fin Nb, (ε₀ κ : ℂ) • spinSummedExcite κ κ := by
      simp only [fockOneBody_def, spinSummedExcite_def, Finset.smul_sum]
    simp only [hf, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hE]
  have hTwo : fockTwoBody V (T x) = T (fockTwoBody V x) := by
    rw [fockTwoBody_eq_spinSummedExcite]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      map_smul, map_sum, map_sub]
    congr 1; refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    congr 1; refine congrArg₂ (· - ·) (by rw [hE l ν, hE κ μ]) ?_
    split_ifs <;> simp [hE]
  simp only [fockHamiltonian_def, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, hOne, hTwo]

theorem fockHamiltonian_comm_fockSpinSwap {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) :
    fockHamiltonian ε₀ V η ∘ₗ fockSpinSwap = fockSpinSwap ∘ₗ fockHamiltonian ε₀ V η :=
  comm_fockHamiltonian_of_comm_spinSummedExcite fockSpinSwap fockSpinSwap_comm_spinSummedExcite
    ε₀ V η

theorem fockHamiltonian_comm_fockParity (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    fockHamiltonian ε₀ V η ∘ₗ fockParity Np = fockParity Np ∘ₗ fockHamiltonian ε₀ V η := by
  rw [fockParity_def, LinearMap.comp_smul, LinearMap.smul_comp, fockHamiltonian_comm_fockSpinSwap]

theorem fockHamiltonian_comm_fockSpinPlus {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) :
    fockHamiltonian ε₀ V η ∘ₗ fockSpinPlus = fockSpinPlus ∘ₗ fockHamiltonian ε₀ V η :=
  comm_fockHamiltonian_of_comm_spinSummedExcite fockSpinPlus
    (fun κ μ ↦ (spinGenerator_comm_spinSummedExcite false true κ μ).symm) ε₀ V η

theorem fockHamiltonian_comm_fockSpinMinus {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) :
    fockHamiltonian ε₀ V η ∘ₗ fockSpinMinus = fockSpinMinus ∘ₗ fockHamiltonian ε₀ V η :=
  comm_fockHamiltonian_of_comm_spinSummedExcite fockSpinMinus
    (fun κ μ ↦ (spinGenerator_comm_spinSummedExcite true false κ μ).symm) ε₀ V η

theorem fockHamiltonian_comm_fockSpinZ {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) :
    fockHamiltonian ε₀ V η ∘ₗ fockSpinZ = fockSpinZ ∘ₗ fockHamiltonian ε₀ V η := by
  refine comm_fockHamiltonian_of_comm_spinSummedExcite fockSpinZ (fun κ μ ↦ ?_) ε₀ V η
  have h1 := spinGenerator_comm_spinSummedExcite false false κ μ
  have h2 := spinGenerator_comm_spinSummedExcite true true κ μ
  rw [fockSpinZ_def, Finset.sum_sub_distrib, LinearMap.comp_smul, LinearMap.smul_comp,
    LinearMap.comp_sub, LinearMap.sub_comp, h1, h2]

theorem fockHamiltonian_comm_fockSpinSq {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) :
    fockHamiltonian ε₀ V η ∘ₗ fockSpinSq = fockSpinSq ∘ₗ fockHamiltonian ε₀ V η := by
  have hp := fun x ↦ LinearMap.congr_fun (fockHamiltonian_comm_fockSpinPlus ε₀ V η) x
  have hm := fun x ↦ LinearMap.congr_fun (fockHamiltonian_comm_fockSpinMinus ε₀ V η) x
  have hz := fun x ↦ LinearMap.congr_fun (fockHamiltonian_comm_fockSpinZ ε₀ V η) x
  refine LinearMap.ext fun x ↦ ?_
  simp only [fockSpinSq_def, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    map_add] at *; rw [hm, hp, hz, hz]

private theorem spinFlip_at_slaterDet {Nb : ℕ} (p : Fin Nb) (σ σ' : Bool) (hσ : σ' = !σ)
    (s : Finset (SpinOrbital Nb)) :
    fermionCreate (toLex (p, σ)) (fermionAnnihilate (toLex (p, σ')) (slaterDet s)) =
      if toLex (p, σ') ∈ s ∧ toLex (p, σ) ∉ s then
        slaterDet (insert (toLex (p, σ)) (s.erase (toLex (p, σ')))) else 0 := by
  subst hσ
  by_cases hm : toLex (p, !σ) ∈ s
  · by_cases hnm : toLex (p, σ) ∉ s
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm, hnm⟩ h),
        fermionCreate_fermionAnnihilate_slaterDet_of_not_mem_of_mem hnm hm]
      have h1 : s.filter (· < toLex (p, !σ)) = s.filter fun q ↦ (ofLex q).1 < p :=
        mem_toLex_ext fun k τ ↦ by
          simp only [Finset.mem_filter, toLex_lt_toLex_iff, ofLex_toLex]
          refine ⟨fun ⟨hk, hlt⟩ ↦ ⟨hk, hlt.elim id fun ⟨rfl, hτ⟩ ↦ ?_⟩,
            fun ⟨hk, hlt⟩ ↦ ⟨hk, Or.inl hlt⟩⟩
          cases σ <;> cases τ <;> simp_all
      have h2 : (s.erase (toLex (p, !σ))).filter (· < toLex (p, σ)) =
          s.filter fun q ↦ (ofLex q).1 < p :=
        mem_toLex_ext fun k τ ↦ by
          simp only [Finset.mem_filter, Finset.mem_erase, toLex_lt_toLex_iff, ofLex_toLex]
          refine ⟨fun ⟨⟨_, hk⟩, hlt⟩ ↦ ⟨hk, hlt.elim id fun ⟨rfl, hτ⟩ ↦ ?_⟩,
            fun ⟨hk, hlt⟩ ↦ ⟨⟨fun h ↦ hlt.ne (congrArg Prod.fst (toLex.injective h)), hk⟩,
              Or.inl hlt⟩⟩
          cases σ <;> cases τ <;> simp_all
      rw [h1, h2, ← two_mul, pow_mul]; norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnm), fermionAnnihilate_slaterDet,
        ite_eq_left_iff.mpr (fun h ↦ absurd hm h), map_smul, fermionCreate_slaterDet]
      have hp' : toLex (p, σ) ∈ s.erase (toLex (p, !σ)) := Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Prod.snd (toLex.injective h); cases σ <;> simp at this,
          not_not.mp hnm⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp' h), smul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hm), fermionAnnihilate_slaterDet,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm), map_zero]

theorem fockSpinPlus_fciGroundState0 {Np Nb : ℕ} (hNb : Np ≤ Nb) :
    fockSpinPlus (fciGroundState0 hNb) = 0 := by
  rw [fockSpinPlus_def, fciGroundState0_def, configDet_def, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [LinearMap.comp_apply, spinFlip_at_slaterDet p false true rfl,
    ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (by simpa [gsConfig_def] using h1) h2]

theorem fockSpinSq_fciGroundState0 {Np Nb : ℕ} (hNb : Np ≤ Nb) :
    fockSpinSq (fciGroundState0 hNb) = 0 := by
  simp only [fockSpinSq_def, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rw [fockSpinPlus_fciGroundState0 hNb, map_zero, zero_add, fciGroundState0_def,
    fockSpinZ_configDet, zero_add, fockSpinZ_configDet]

private def tripletSpinSet {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    Finset (SpinOrbital Nb) :=
  insert (toLex (⟨Np, hNb⟩, false))
    ((configSpinSet (gsConfig (Nat.le_of_succ_le hNb))).erase (toLex (⟨Np - 1, by omega⟩, true)))

private theorem fockSpinPlus_fciExcitedAlpha0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockSpinPlus (fciExcitedAlpha0 hNp hNb) = -slaterDet (tripletSpinSet hNp hNb) := by
  rw [fciExcitedAlpha0_eq_neg_configDet, map_neg, configDet_def, fockSpinPlus_def,
    LinearMap.sum_apply]; congr 1
  rw [Fintype.sum_eq_single ⟨Np - 1, by omega⟩ fun p hp ↦ by
    rw [LinearMap.comp_apply, spinFlip_at_slaterDet p false true rfl]
    refine ite_eq_right fun ⟨h1, h2⟩ ↦ ?_
    simp only [mem_configSpinSet, alphaHLConfig_def, Finset.mem_insert,
      Finset.mem_erase, mem_occBelow] at h1 h2
    exact h2 (Or.inr ⟨hp, h1⟩)]
  rw [LinearMap.comp_apply, spinFlip_at_slaterDet _ false true rfl,
    ite_eq_left (by simp [alphaHLConfig_def, Fin.ext_iff]; omega)]
  congr 1; refine mem_toLex_ext fun k τ ↦ ?_
  simp only [tripletSpinSet, Finset.mem_insert, Finset.mem_erase, mem_configSpinSet,
    alphaHLConfig_def, gsConfig_def, mem_occBelow, toLex.injective.eq_iff, Prod.ext_iff,
    Fin.ext_iff]
  cases τ <;> simp [Fin.ext_iff]; omega

private theorem fockSpinPlus_fciExcitedBeta0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockSpinPlus (fciExcitedBeta0 hNp hNb) = slaterDet (tripletSpinSet hNp hNb) := by
  rw [fciExcitedBeta0_eq_configDet, configDet_def, fockSpinPlus_def, LinearMap.sum_apply]
  rw [Fintype.sum_eq_single ⟨Np, hNb⟩ fun p hp ↦ by
    rw [LinearMap.comp_apply, spinFlip_at_slaterDet p false true rfl]
    refine ite_eq_right fun ⟨h1, h2⟩ ↦ ?_
    simp only [mem_configSpinSet, betaHLConfig_def, swapConfig_def,
      alphaHLConfig_def, Finset.mem_insert, Finset.mem_erase, mem_occBelow] at h1 h2
    exact h1.elim (fun hr ↦ hp hr) (fun ⟨_, h'⟩ ↦ h2 h')]
  rw [LinearMap.comp_apply, spinFlip_at_slaterDet _ false true rfl,
    ite_eq_left (by simp [betaHLConfig_def, swapConfig_def, alphaHLConfig_def])]
  congr 1; refine mem_toLex_ext fun k τ ↦ ?_
  simp only [tripletSpinSet, Finset.mem_insert, Finset.mem_erase, mem_configSpinSet,
    betaHLConfig_def, swapConfig_def, alphaHLConfig_def, gsConfig_def, mem_occBelow,
    toLex.injective.eq_iff, Prod.ext_iff, Fin.ext_iff]
  cases τ <;> simp [Fin.ext_iff]; omega

theorem fockSpinPlus_fciSinglet0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockSpinPlus (fciSinglet0 hNp hNb) = 0 := by
  rw [fciSinglet0_def, map_smul, map_add, fockSpinPlus_fciExcitedAlpha0,
    fockSpinPlus_fciExcitedBeta0, neg_add_cancel, smul_zero]

theorem fockSpinSq_fciSinglet0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockSpinSq (fciSinglet0 hNp hNb) = 0 := by
  have hz : fockSpinZ (fciSinglet0 hNp hNb) = 0 := by
    rw [fciSinglet0_def, fciExcitedAlpha0_eq_neg_configDet, fciExcitedBeta0_eq_configDet,
      map_smul, map_add, map_neg, fockSpinZ_configDet, fockSpinZ_configDet, neg_zero, add_zero,
      smul_zero]
  simp only [fockSpinSq_def, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rw [fockSpinPlus_fciSinglet0 hNp hNb, map_zero, zero_add, hz, zero_add, hz]

theorem fockSpinPlus_fciTriplet0_ne_zero {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockSpinPlus (fciTriplet0 hNp hNb) ≠ 0 := by
  intro h0
  have h1 : fockInner (slaterDet (tripletSpinSet hNp hNb)) (fockSpinPlus (fciTriplet0 hNp hNb)) =
      0 := by rw [h0, fockInner_zero_right]
  rw [fciTriplet0_def, map_smul, map_sub, fockSpinPlus_fciExcitedAlpha0,
    fockSpinPlus_fciExcitedBeta0, fockInner_smul_right, fockInner_sub_right, fockInner_neg_right,
    fockInner_slaterDet, ite_eq_left rfl] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) h
  · norm_num at h

theorem fockSpinSq_fciTriplet0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockSpinSq (fciTriplet0 hNp hNb) = (2 : ℂ) • fciTriplet0 hNp hNb := by
  have hz : fockSpinZ (fciTriplet0 hNp hNb) = 0 := by
    rw [fciTriplet0_def, fciExcitedAlpha0_eq_neg_configDet, fciExcitedBeta0_eq_configDet,
      map_smul, map_sub, map_neg, fockSpinZ_configDet, fockSpinZ_configDet, neg_zero, sub_zero,
      smul_zero]
  have hm_term : ∀ p : Fin Nb,
      (fermionCreate (toLex (p, true)) ∘ₗ fermionAnnihilate (toLex (p, false)))
        (slaterDet (tripletSpinSet hNp hNb)) =
      (if p = ⟨Np - 1, by omega⟩ then configDet (alphaHLConfig hNp hNb) else 0) +
      (if p = ⟨Np, hNb⟩ then configDet (betaHLConfig hNp hNb) else 0) := by
    intro p; rw [LinearMap.comp_apply, spinFlip_at_slaterDet p true false rfl]
    by_cases h1 : p = ⟨Np - 1, by omega⟩
    · subst h1; have hne : (⟨Np - 1, by omega⟩ : Fin Nb) ≠ ⟨Np, hNb⟩ := by simp [Fin.ext_iff]; omega
      rw [ite_eq_left (by simp [tripletSpinSet, gsConfig_def]; omega), ite_eq_left rfl,
        ite_eq_right hne, add_zero, configDet_def]
      congr 1; refine mem_toLex_ext fun k τ ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_erase, tripletSpinSet, mem_configSpinSet,
        alphaHLConfig_def, gsConfig_def, mem_occBelow, toLex.injective.eq_iff, Prod.ext_iff,
        Fin.ext_iff]
      cases τ <;> simp [Fin.ext_iff] <;> omega
    · by_cases h2 : p = ⟨Np, hNb⟩
      · subst h2
        rw [ite_eq_left (by simp [tripletSpinSet, gsConfig_def]), ite_eq_right h1, ite_eq_left rfl,
          zero_add, configDet_def]
        congr 1; refine mem_toLex_ext fun k τ ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_erase, tripletSpinSet, mem_configSpinSet,
          betaHLConfig_def, swapConfig_def, alphaHLConfig_def, gsConfig_def, mem_occBelow,
          toLex.injective.eq_iff, Prod.ext_iff, Fin.ext_iff]
        cases τ <;> simp [Fin.ext_iff]; omega
      · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
        refine ite_eq_right fun ⟨ha, hb⟩ ↦ ?_
        simp only [tripletSpinSet, Finset.mem_insert, Finset.mem_erase,
          mem_configSpinSet, gsConfig_def, mem_occBelow, toLex.injective.eq_iff, Prod.ext_iff]
          at ha hb
        rcases ha with h | ⟨_, h⟩
        · exact h2 h.1
        · exact hb (Or.inr ⟨fun h' ↦ h1 (congrArg Prod.fst (toLex.injective h')), h⟩)
  have hm : fockSpinMinus (slaterDet (tripletSpinSet hNp hNb)) =
      configDet (alphaHLConfig hNp hNb) + configDet (betaHLConfig hNp hNb) := by
    rw [fockSpinMinus_def, LinearMap.sum_apply]; simp_rw [hm_term]
    simp [Finset.sum_add_distrib]
  have hp : fockSpinPlus (fciTriplet0 hNp hNb) =
      (-2 : ℂ) • ((1 / Real.sqrt 2 : ℂ) • slaterDet (tripletSpinSet hNp hNb)) := by
    rw [fciTriplet0_def, map_smul, map_sub, fockSpinPlus_fciExcitedAlpha0,
      fockSpinPlus_fciExcitedBeta0, smul_comm]; congr 1
    rw [← neg_add', ← two_smul ℂ, neg_smul]
  simp only [fockSpinSq_def, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hz,
    zero_add, add_zero, hp, map_smul, hm, ← fciExcitedBeta0_eq_configDet]
  rw [← neg_neg (configDet (alphaHLConfig hNp hNb)), ← fciExcitedAlpha0_eq_neg_configDet,
    smul_comm (-2 : ℂ), show -fciExcitedAlpha0 hNp hNb + fciExcitedBeta0 hNp hNb =
      -(fciExcitedAlpha0 hNp hNb - fciExcitedBeta0 hNp hNb) by abel,
    smul_neg, neg_smul, neg_neg, smul_comm (1 / Real.sqrt 2 : ℂ) (2 : ℂ), ← fciTriplet0_def]

end Papers.arxiv_2506_16420


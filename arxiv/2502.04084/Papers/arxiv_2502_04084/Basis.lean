module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvira Lupoian, "Modular Units on $X_{1}(
   p)$ and Quotients of the Cuspidal Group", arXiv:2502.04084 (v1),
   https://arxiv.org/abs/2502.04084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ModularCurve.CuspidalClassNumber
public import Papers.arxiv_2502_04084.DivisorMatrix
public import Papers.arxiv_2502_04084.SiegelUnits

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Explicit Basis of Modular Units on $X_1(p)$ (Section 5)

Formalization of Section 5 of Lupoian (`arXiv:2502.04084v1`) and the main global results announced
in Section 2 (`Theorem \ref{basisx1p2}` and the presentation of $\mathcal{C}_1(p)$):

* Free $\mathbb{Z}$-rank $p - 2$ of $\mathrm{Div}_c(p)$, injectivity of $\mathrm{div}$ on
  $\mathcal{F}(p) / \mathbb{C}^\times$, injection of $\mathcal{C}_1(p)$ into
  $\mathrm{Pic}^0(X_1(p))$, finiteness of $\mathcal{C}_1(p)$, and **Theorem
  `\ref{cuspidalclassnumberX1p}`** (`cuspidalClassNumber_X1p`, `cuspidalClassNumber_X1p_expanded`).
* Realization of $G_0, \ldots, G_{n-1}$ and $H_0, \ldots, H_{n-1}$ in $\mathcal{F}(p)$, cusp-order
  formulas, agreement with `PrimeData.matDiv`, **Theorem `\ref{basisx1p2}`**
  (`basisUnitsModConstBasis`, `basisx1p2`, `basisx1p2_fn`), and `exists_ef_eq_of_mem_F_p`.
* Constancy of $f(\tau) = \prod_{i=0}^{n-1} E_i(\tau) F_i(\tau) = C_1 \in \mathbb{C}^\times$,
  integrality of $C_2$ and repaired $C_3$, the relation $\prod_{i=0}^{n-2} G_i H_i = C_1
  G_{n-1}^{C_2} H_{n-1}^{C_3}$, and **Corollary `\ref{altbasis}`** (`altbasis`).
-/

public section

open Complex Matrix Subgroup.CompactifiedQuotient
open UpperHalfPlane hiding I
open TauCeti.AlgebraicGeometry TauCeti.ModularForm TauCeti.RiemannSurface
open scoped BigOperators MatrixGroups

namespace Papers.arxiv_2502_04084

namespace PrimeData

/-- Coordinate evaluation of `PrimeData.singleZ`. -/
@[simp]
theorem singleZ_apply (d : PrimeData) (i : Fin d.n) (c : ℤ) (j : Fin d.n) :
    d.singleZ i c j = if j = i then c else 0 := by
  have h1 := d.sum_singleZ_mul_int i c (fun k ↦ if k = j then 1 else 0)
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
    (fun hm ↦ absurd (Finset.mem_univ j) hm)] at h1
  by_cases hji : j = i
  · subst hji; simpa using h1
  · have hij : i ≠ j := Ne.symm hji; simpa [hji, hij] using h1

/-! ### 1. Free Rank of `Div_c(p)`, Quotient `F(p) / ℂˣ`, and Takagi Formula (§5.1) -/

/-- Reference cusp `Q_{n-1}` used as the base point of the `Div_c(p)` basis (`main.tex:854`). -/
noncomputable def cuspBase (d : PrimeData) : X1Cusp d.p := d.cuspOrbitQ d.lastIdx

/-- The remaining `p - 2` cusps `(P_0, ..., P_{n-1}, Q_0, ..., Q_{n-2})` indexing the rows of
`d.matDiv` (`main.tex:854`). -/
noncomputable def cuspRest (d : PrimeData) (r : Fin (d.p - 2)) : X1Cusp d.p :=
  if hr : r.1 < d.n then d.cuspOrbitP ⟨r.1, hr⟩
  else d.cuspOrbitQ ⟨r.1 - d.n, by have := r.isLt; have := d.two_mul_n; have := d.hp5; omega⟩

theorem cuspBase_cuspRest_injective (d : PrimeData) :
    Function.Injective (Sum.elim (fun _ : Unit ↦ d.cuspBase) d.cuspRest) := by
  rintro (⟨⟩ | r₁) (⟨⟩ | r₂) h
  · rfl
  · dsimp [cuspBase, cuspRest] at h; split_ifs at h with hr
    · exact absurd h.symm (d.cuspOrbitP_ne_cuspOrbitQ _ _)
    · have hv := congrArg Fin.val (d.cuspOrbitQ_injective h).symm
      rw [val_lastIdx] at hv; dsimp at hv
      have := r₂.isLt; have := d.n_pos; have := d.two_mul_n; have := d.hp5; omega
  · dsimp [cuspBase, cuspRest] at h; split_ifs at h with hr
    · exact absurd h (d.cuspOrbitP_ne_cuspOrbitQ _ _)
    · have hv := congrArg Fin.val (d.cuspOrbitQ_injective h)
      rw [val_lastIdx] at hv; dsimp at hv
      have := r₁.isLt; have := d.n_pos; have := d.two_mul_n; have := d.hp5; omega
  · dsimp [cuspRest] at h; split_ifs at h with h1 h2
    · exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val (d.cuspOrbitP_injective h)))
    · exact absurd h (d.cuspOrbitP_ne_cuspOrbitQ _ _)
    · exact absurd h.symm (d.cuspOrbitP_ne_cuspOrbitQ _ _)
    · exact congrArg Sum.inr (Fin.ext (by
        have := congrArg Fin.val (d.cuspOrbitQ_injective h); dsimp at this; omega))

theorem cuspBase_cuspRest_surjective (d : PrimeData) :
    Function.Surjective (Sum.elim (fun _ : Unit ↦ d.cuspBase) d.cuspRest) := by
  intro C; rcases d.cuspOrbit_Gamma1_eq_P_or_Q C with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨Sum.inr ⟨i.1, by have := d.two_mul_n; omega⟩, by simp [cuspRest, i.isLt]⟩
  · by_cases hj : j.1 = d.n - 1
    · exact ⟨Sum.inl (), by simp [cuspBase, show j = d.lastIdx from Fin.ext (by simpa using hj)]⟩
    · exact ⟨Sum.inr ⟨d.n + j.1, by have := d.two_mul_n; omega⟩, by
        simp [cuspRest, show ¬ d.n + j.1 < d.n from by omega]⟩

/-- Canonical `ℤ`-basis `(P_0 - Q_{n-1}, ..., P_{n-1} - Q_{n-1}, Q_0 - Q_{n-1}, ...,
Q_{n-2} - Q_{n-1})` of `Div_c d` (`main.tex:753, 854`). -/
noncomputable def divCBasis (d : PrimeData) : Module.Basis (Fin (d.p - 2)) ℤ (Div_c d) :=
  CongruenceSubgroup.cuspidalDivisorsBasis d.cuspBase_cuspRest_injective
    d.cuspBase_cuspRest_surjective

/-- `Div_c d` is a free `ℤ`-module (`main.tex:753`). -/
theorem free_Div_c (d : PrimeData) : Module.Free ℤ (Div_c d) := Module.Free.of_basis d.divCBasis

/-- `Div_c d` has `ℤ`-rank `p - 2` (`main.tex:753`). -/
theorem finrank_Div_c (d : PrimeData) : Module.finrank ℤ (Div_c d) = d.p - 2 := by
  rw [Module.finrank_eq_card_basis d.divCBasis, Fintype.card_fin]

/-- Additive group wrapper for `F(p) / ℂˣ` (`main.tex:757`). -/
structure F_p_mod_const (d : PrimeData) : Type where
  ofQuot ::
  /-- Underlying quotient element in `Additive (F_p d) ⧸ ℂˣ`. -/
  toQuot : Additive (F_p d) ⧸
    (ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p)).toAddSubgroup

noncomputable instance instAddCommGroupFPModConst (d : PrimeData) :
    AddCommGroup (F_p_mod_const d) :=
  let _ : Zero (F_p_mod_const d) := ⟨⟨0⟩⟩
  let _ : Add (F_p_mod_const d) := ⟨fun a b ↦ ⟨a.1 + b.1⟩⟩
  let _ : Neg (F_p_mod_const d) := ⟨fun a ↦ ⟨-a.1⟩⟩
  let _ : Sub (F_p_mod_const d) := ⟨fun a b ↦ ⟨a.1 - b.1⟩⟩
  let _ : SMul ℕ (F_p_mod_const d) := ⟨fun n a ↦ ⟨n • a.1⟩⟩
  let _ : SMul ℤ (F_p_mod_const d) := ⟨fun z a ↦ ⟨z • a.1⟩⟩
  Function.Injective.addCommGroup F_p_mod_const.toQuot (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Quotient projection `F_p d → F_p_mod_const d`. -/
noncomputable def mkModConst (d : PrimeData) (u : F_p d) : F_p_mod_const d :=
  ⟨QuotientAddGroup.mk
    (s := (ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p)).toAddSubgroup)
    (Additive.ofMul u)⟩

theorem mkModConst_surjective (d : PrimeData) : Function.Surjective d.mkModConst := fun ⟨q⟩ ↦
  QuotientAddGroup.induction_on q fun u ↦ ⟨Additive.toMul u, rfl⟩

theorem mkModConst_eq_zero_iff (d : PrimeData) (u : F_p d) :
    d.mkModConst u = 0 ↔ u ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p) := by
  refine Iff.trans ⟨congrArg F_p_mod_const.toQuot, fun h ↦ ?_⟩
    (QuotientAddGroup.eq_zero_iff (Additive.ofMul u))
  exact congrArg F_p_mod_const.ofQuot h

theorem mkModConst_mul (d : PrimeData) (u v : F_p d) :
    d.mkModConst (u * v) = d.mkModConst u + d.mkModConst v := by rfl

theorem mkModConst_zpow (d : PrimeData) (u : F_p d) (k : ℤ) :
    d.mkModConst (u ^ k) = k • d.mkModConst u := by rfl

/-- Induced divisor homomorphism `div : F(p) / ℂˣ →+ Div_c(p)` (`main.tex:755-757`). -/
noncomputable def divModConstHom (d : PrimeData) : F_p_mod_const d →+ Div_c d where
  toFun x := QuotientAddGroup.lift
    (ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p)).toAddSubgroup
    (ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p))
    (fun _ hu ↦ (ModularForm.ker_modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)).symm ▸ hu)
    x.toQuot
  map_zero' := map_zero _
  map_add' a b := map_add _ a.toQuot b.toQuot

@[simp] theorem divModConstHom_mk (d : PrimeData) (u : F_p d) :
    d.divModConstHom (d.mkModConst u) =
      ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul u) := by
  rfl

/-- The divisor homomorphism `F(p) / ℂˣ →+ Div_c(p)` is injective (`main.tex:757`). -/
theorem divModConstHom_injective (d : PrimeData) : Function.Injective d.divModConstHom := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨u, rfl⟩ := d.mkModConst_surjective x
  have hker : Additive.ofMul u ∈
      (ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)).ker :=
    AddMonoidHom.mem_ker.mpr hx
  rw [ModularForm.ker_modularUnitDivisorHom] at hker
  exact (d.mkModConst_eq_zero_iff u).mpr hker

/-- `ℤ`-linear version of `divModConstHom`. -/
noncomputable def divModConstLinear (d : PrimeData) : F_p_mod_const d →ₗ[ℤ] Div_c d :=
  d.divModConstHom.toIntLinearMap

/-- Canonical identification `C_1 d ≃+ CongruenceSubgroup.cuspidalGroup (Gamma1 d.p)`. -/
noncomputable def C_1_equiv_cuspidalGroup (d : PrimeData) :
    C_1 d ≃+ CongruenceSubgroup.cuspidalGroup (CongruenceSubgroup.Gamma1 d.p) where
  toFun := QuotientAddGroup.lift (principalDiv_c d)
    (QuotientAddGroup.mk'
      (CongruenceSubgroup.principalCuspidalDivisors (CongruenceSubgroup.Gamma1 d.p)))
    fun D hD ↦ (QuotientAddGroup.eq_zero_iff D).mpr
      (by rw [CongruenceSubgroup.principalCuspidalDivisors_def, ← principalDiv_c_def d]; exact hD)
  invFun := QuotientAddGroup.lift
    (CongruenceSubgroup.principalCuspidalDivisors (CongruenceSubgroup.Gamma1 d.p))
    (QuotientAddGroup.mk' (principalDiv_c d))
    fun D hD ↦ (QuotientAddGroup.eq_zero_iff D).mpr
      (by rw [principalDiv_c_def d, ← CongruenceSubgroup.principalCuspidalDivisors_def]; exact hD)
  left_inv x := QuotientAddGroup.induction_on x fun _ ↦ rfl
  right_inv x := QuotientAddGroup.induction_on x fun _ ↦ rfl
  map_add' := map_add _

/-- Canonical homomorphism from `C_1 d` into `Pic⁰(X₁(p))` (`main.tex:763`). -/
noncomputable def C_1_toPicZero (d : PrimeData) :
    C_1 d →+
      (MeromorphicFunction.orderSystem (X1 d.p)).picZero
        (fun _ ↦ 1) MeromorphicFunction.orderSystem_isUnweightedDegreeZero :=
  (CongruenceSubgroup.cuspidalGroupToPicZero (CongruenceSubgroup.Gamma1 d.p)).comp
    d.C_1_equiv_cuspidalGroup.toAddMonoidHom

/-- Injectivity of `C_1 d →+ Pic⁰(X₁(p))` (`main.tex:763`). -/
theorem C_1_toPicZero_injective (d : PrimeData) : Function.Injective d.C_1_toPicZero :=
  (CongruenceSubgroup.cuspidalGroupToPicZero_injective
    (CongruenceSubgroup.Gamma1 d.p)).comp d.C_1_equiv_cuspidalGroup.injective

/-- Finiteness of the cuspidal group `C_1 d` (`main.tex:763`). -/
theorem finite_C_1 (d : PrimeData) : Finite (C_1 d) :=
  have := CongruenceSubgroup.finite_cuspidalGroup_Gamma1_prime d.hp d.hp5
  Finite.of_equiv _ d.C_1_equiv_cuspidalGroup.symm.toEquiv

/-- **Theorem `\ref{cuspidalclassnumberX1p}`** (`main.tex:765-771`): the order `h₁(p)` of `C_1 d`
equals `takagiCuspidalFormula p` (via `takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem cuspidalClassNumber_X1p (d : PrimeData) :
    (Nat.card (C_1 d) : ℂ) = CongruenceSubgroup.takagiCuspidalFormula d.p := by
  rw [Nat.card_congr d.C_1_equiv_cuspidalGroup.toEquiv]
  exact CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime d.hp d.hp5

/-- Expanded Bernoulli-product form of **Theorem `\ref{cuspidalclassnumberX1p}`** (`main.tex:768`).
-/
theorem cuspidalClassNumber_X1p_expanded (d : PrimeData) :
    (Nat.card (C_1 d) : ℂ) = ((d.p : ℂ) * ∏ᶠ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
      (1 / 4 : ℂ) * χ.1.generalizedBernoulli 2) ^ 2 := by
  rw [Nat.card_congr d.C_1_equiv_cuspidalGroup.toEquiv]
  exact CongruenceSubgroup.natCard_cuspidalGroup_Gamma1_prime_eq d.hp d.hp5

/-! ### 2. Modular Units `G_i` and `H_i` and Divisor Matrix (§5.2) -/

/-- `E`-exponent vector of `G_i` (`main.tex:783, 788`). -/
def unitGe (d : PrimeData) (i : Fin d.n) : Fin d.n → ℤ :=
  if (i : ℕ) < d.n - 1 then d.singleZ i 1 + d.singleZ d.lastIdx (-(d.α ^ (2 * (i : ℕ) + 2)))
  else d.singleZ d.lastIdx (d.p : ℤ)

/-- `F`-exponent vector of `G_i` (`main.tex:783, 788`). -/
def unitGf (d : PrimeData) (i : Fin d.n) : Fin d.n → ℤ :=
  if (i : ℕ) < d.n - 1 then d.singleZ d.lastIdx ((d.p : ℤ) * (d.α ^ (2 * (i : ℕ) + 2) - 1))
  else d.singleZ d.lastIdx (-d.β * (d.p : ℤ))

theorem unitG_eq_prod (d : PrimeData) (i : Fin d.n) (τ : ℍ) :
    d.unitG i τ = ∏ j : Fin d.n, d.siegelE j τ ^ d.unitGe i j * d.siegelF j τ ^ d.unitGf i j := by
  rw [Finset.prod_mul_distrib]
  by_cases hi : (i : ℕ) < d.n - 1
  · rw [d.unitG_of_lt hi]; simp only [unitGe, unitGf, hi, ↓reduceIte, Pi.add_apply,
      prod_siegelE_add, prod_siegelE_singleZ, prod_siegelF_singleZ, zpow_one]
  · rw [show i = d.lastIdx from Fin.ext (by rw [val_lastIdx]; have := i.isLt; omega),
      d.unitG_lastIdx]
    simp only [unitGe, unitGf, show ¬ (d.lastIdx : ℕ) < d.n - 1 by rw [val_lastIdx]; omega,
      ↓reduceIte, prod_siegelE_singleZ, prod_siegelF_singleZ]

theorem unitG_X1Congruences (d : PrimeData) (i : Fin d.n) :
    d.X1Congruences (d.unitGe i) (d.unitGf i) := by
  rw [d.X1Congruences_def]; by_cases hi : (i : ℕ) < d.n - 1
  · refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_, ?_, ?_⟩
    · simp [unitGe, hi, add_mul, Finset.sum_add_distrib, neg_mul,
        d.alpha_pow_two_mul_add_two_mul_n_sub_one]
    · simp only [unitGf, hi, ↓reduceIte, sum_singleZ_mul_int]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · simp only [unitGe, unitGf, hi, ↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_singleZ]; ring_nf; exact dvd_zero 12
  · refine ⟨?_, ?_, ?_⟩
    · simp only [unitGe, hi, ↓reduceIte, sum_singleZ_mul_int]; exact dvd_mul_right _ _
    · simp only [unitGf, hi, ↓reduceIte, sum_singleZ_mul_int]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · simp only [unitGe, unitGf, hi, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_singleZ]
      rw [show (d.p : ℤ) * (d.p : ℤ) + -d.β * (d.p : ℤ) = (d.p : ℤ) * ((d.p : ℤ) - d.β) by ring]
      exact d.twelve_dvd_p_sub_beta.mul_left (d.p : ℤ)

/-- Every `G_i` (`0 ≤ i ≤ n - 1`) is a modular unit for `Γ₁(p)` (`main.tex:792`). -/
theorem isModularUnit_unitG (d : PrimeData) (i : Fin d.n) :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) (d.unitG i) :=
  d.isModularUnit_of_eq_ef (d.unitG_X1Congruences i) (d.unitG_eq_prod i)

/-- `G_i` packaged as an element of the modular unit group `F_p d`. -/
noncomputable def unitG_mem (d : PrimeData) (i : Fin d.n) : F_p d :=
  d.modularUnitOfEq (d.isModularUnit_unitG i)

theorem unitG_mem_apply (d : PrimeData) (i : Fin d.n) (τ : ℍ) :
    (((d.unitG_mem i : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (ofQuotient (Quotient.mk _ τ))) = (d.unitG i τ : OnePoint ℂ) :=
  d.modularUnitOfEq_apply (d.isModularUnit_unitG i) τ

theorem coeff_div_unitG_P (d : PrimeData) (i r : Fin d.n) :
    (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.unitG_mem i)) : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointP r) : ℚ) =
      if (i : ℕ) < d.n - 1 then
        d.bernA (r + i) - (d.α : ℚ) ^ (2 * (i : ℕ) + 2) * d.bernA (r + d.lastIdx) +
          (d.p : ℚ) * ((d.α : ℚ) ^ (2 * (i : ℕ) + 2) - 1) / 12
      else (d.p : ℚ) * d.bernA (r + d.lastIdx) - (d.β : ℚ) * d.p / 12 := by
  rw [(d.ordsvansX1 (d.unitGe i) (d.unitGf i) (d.unitG_mem i) fun τ ↦ by
    rw [d.unitG_mem_apply, d.unitG_eq_prod]).1 r]
  by_cases hi : (i : ℕ) < d.n - 1 <;>
    simp [unitGe, unitGf, hi, Finset.sum_add_distrib, add_mul, ← Finset.sum_div] <;> ring

theorem coeff_div_unitG_Q (d : PrimeData) (i r : Fin d.n) :
    (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.unitG_mem i)) : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointQ r) : ℚ) =
      if (i : ℕ) < d.n - 1 then
        (d.p : ℚ) * ((d.α : ℚ) ^ (2 * (i : ℕ) + 2) - 1) * d.bernA (r + d.lastIdx) +
          (1 - (d.α : ℚ) ^ (2 * (i : ℕ) + 2)) / 12
      else (-(d.β : ℚ) * d.p) * d.bernA (r + d.lastIdx) + (d.p : ℚ) / 12 := by
  rw [(d.ordsvansX1 (d.unitGe i) (d.unitGf i) (d.unitG_mem i) fun τ ↦ by
    rw [d.unitG_mem_apply, d.unitG_eq_prod]).2 r]
  by_cases hi : (i : ℕ) < d.n - 1 <;>
    simp [unitGe, unitGf, hi, Finset.sum_add_distrib, ← Finset.sum_div]; ring

/-- `F`-exponent vector of `H_i` (`main.tex:784, 789`). -/
def unitHf (d : PrimeData) (i : Fin d.n) : Fin d.n → ℤ :=
  if (i : ℕ) < d.n - 1 then
    d.singleZ i 1 + d.singleZ d.lastIdx
      (-(d.α ^ (2 * (i : ℕ) + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * (i : ℕ) + 2) - 1))
  else d.singleZ d.lastIdx (12 * (d.p : ℤ))

theorem unitH_eq_prod (d : PrimeData) (i : Fin d.n) (τ : ℍ) :
    d.unitH i τ = ∏ j : Fin d.n, d.siegelE j τ ^ (0 : Fin d.n → ℤ) j *
      d.siegelF j τ ^ d.unitHf i j := by
  rw [Finset.prod_mul_distrib]
  by_cases hi : (i : ℕ) < d.n - 1
  · rw [d.unitH_of_lt hi]; simp only [unitHf, hi, ↓reduceIte, Pi.zero_apply, zpow_zero,
      Finset.prod_const_one, one_mul, Pi.add_apply, prod_siegelF_add, prod_siegelF_singleZ,
      zpow_one]
  · rw [show i = d.lastIdx from Fin.ext (by rw [val_lastIdx]; have := i.isLt; omega),
      d.unitH_lastIdx]
    simp only [unitHf, show ¬ (d.lastIdx : ℕ) < d.n - 1 by rw [val_lastIdx]; omega, ↓reduceIte,
      Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul, prod_siegelF_singleZ]

theorem unitH_X1Congruences (d : PrimeData) (i : Fin d.n) :
    d.X1Congruences 0 (d.unitHf i) := by
  rw [d.X1Congruences_def]; by_cases hi : (i : ℕ) < d.n - 1
  · refine ⟨by simp, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_, ?_⟩
    · simp [unitHf, hi, add_mul, Finset.sum_add_distrib, neg_mul,
        d.alpha_pow_two_mul_add_two_mul_n_sub_one]
    · simp only [unitHf, hi, ↓reduceIte, Pi.zero_apply, mul_zero, zero_add, Pi.add_apply,
        Finset.sum_add_distrib, sum_singleZ]
      rw [show (1 : ℤ) + (-(d.α ^ (2 * (i : ℕ) + 2)) +
          (d.p : ℤ) * d.β * (d.α ^ (2 * (i : ℕ) + 2) - 1)) =
        ((d.p : ℤ) * d.β - 1) * (d.α ^ (2 * (i : ℕ) + 2) - 1) by ring]
      exact d.twelve_dvd_p_mul_beta_sub_one.mul_right _
  · refine ⟨by simp, ?_, ?_⟩
    · simp only [unitHf, hi, ↓reduceIte, sum_singleZ_mul_int]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · simp only [unitHf, hi, ↓reduceIte, Pi.zero_apply, mul_zero, zero_add, sum_singleZ]
      exact dvd_mul_right _ _

/-- Every `H_i` (`0 ≤ i ≤ n - 1`) is a modular unit for `Γ₁(p)` (`main.tex:792`). -/
theorem isModularUnit_unitH (d : PrimeData) (i : Fin d.n) :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) (d.unitH i) :=
  d.isModularUnit_of_eq_ef (d.unitH_X1Congruences i) (d.unitH_eq_prod i)

/-- `H_i` packaged as an element of the modular unit group `F_p d`. -/
noncomputable def unitH_mem (d : PrimeData) (i : Fin d.n) : F_p d :=
  d.modularUnitOfEq (d.isModularUnit_unitH i)

theorem unitH_mem_apply (d : PrimeData) (i : Fin d.n) (τ : ℍ) :
    (((d.unitH_mem i : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (ofQuotient (Quotient.mk _ τ))) = (d.unitH i τ : OnePoint ℂ) :=
  d.modularUnitOfEq_apply (d.isModularUnit_unitH i) τ

theorem coeff_div_unitH_P (d : PrimeData) (i r : Fin d.n) :
    (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.unitH_mem i)) : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointP r) : ℚ) =
      if (i : ℕ) < d.n - 1 then
        (1 - (d.α : ℚ) ^ (2 * (i : ℕ) + 2) +
          (d.p : ℚ) * d.β * ((d.α : ℚ) ^ (2 * (i : ℕ) + 2) - 1)) / 12
      else (d.p : ℚ) := by
  rw [(d.ordsvansX1 0 (d.unitHf i) (d.unitH_mem i) fun τ ↦ by
    rw [d.unitH_mem_apply, d.unitH_eq_prod]).1 r]
  by_cases hi : (i : ℕ) < d.n - 1
  · simp [unitHf, hi, Finset.sum_add_distrib, ← Finset.sum_div]; ring
  · simp [unitHf, hi, ← Finset.sum_div]

theorem coeff_div_unitH_Q (d : PrimeData) (i r : Fin d.n) :
    (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.unitH_mem i)) : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointQ r) : ℚ) =
      if (i : ℕ) < d.n - 1 then
        d.bernA (r + i) + (-(d.α : ℚ) ^ (2 * (i : ℕ) + 2) +
          (d.p : ℚ) * d.β * ((d.α : ℚ) ^ (2 * (i : ℕ) + 2) - 1)) * d.bernA (r + d.lastIdx)
      else (12 * d.p : ℚ) * d.bernA (r + d.lastIdx) := by
  rw [(d.ordsvansX1 0 (d.unitHf i) (d.unitH_mem i) fun τ ↦ by
    rw [d.unitH_mem_apply, d.unitH_eq_prod]).2 r]
  by_cases hi : (i : ℕ) < d.n - 1
  · simp [unitHf, hi, Finset.sum_add_distrib, add_mul]
  · simp [unitHf, hi]

/-- The `(p - 2)`-element basis family `(G_0, ..., G_{n-1}, H_1, ..., H_{n-1})` in `F_p d`. -/
noncomputable def basisUnits (d : PrimeData) (c : Fin (d.p - 2)) : F_p d :=
  if hc : c.1 < d.n then d.unitG_mem ⟨c.1, hc⟩
  else d.unitH_mem ⟨c.1 - d.n + 1, by have := d.two_mul_n; omega⟩

/-- Pointwise function family `(G_0, ..., G_{n-1}, H_1, ..., H_{n-1})` on `ℍ`. -/
noncomputable def basisUnitFn (d : PrimeData) (c : Fin (d.p - 2)) (τ : ℍ) : ℂ :=
  if hc : c.1 < d.n then d.unitG ⟨c.1, hc⟩ τ
  else d.unitH ⟨c.1 - d.n + 1, by have := d.two_mul_n; omega⟩ τ

@[simp] theorem basisUnits_lt (d : PrimeData) {c : Fin (d.p - 2)} (hc : c.1 < d.n) :
    d.basisUnits c = d.unitG_mem ⟨c.1, hc⟩ := by simp [basisUnits, hc]

@[simp] theorem basisUnits_ge (d : PrimeData) {c : Fin (d.p - 2)} (hc : ¬ c.1 < d.n) :
    d.basisUnits c = d.unitH_mem ⟨c.1 - d.n + 1, by have := d.two_mul_n; omega⟩ := by
  simp [basisUnits, hc]

theorem basisUnits_apply (d : PrimeData) (c : Fin (d.p - 2)) (τ : ℍ) :
    (((d.basisUnits c : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (ofQuotient (Quotient.mk _ τ))) = (d.basisUnitFn c τ : OnePoint ℂ) := by
  by_cases hc : c.1 < d.n <;>
    simp [basisUnits, basisUnitFn, hc, d.unitG_mem_apply, d.unitH_mem_apply]

private lemma matB_lt_lt' (d : PrimeData) {k r : Fin (d.p - 2)} (hk : k.1 < d.n) (hr : r.1 < d.n) :
    d.matB k r = d.bernA (⟨k.1, hk⟩ + ⟨r.1, hr⟩) := by
  simp only [matB_def, Matrix.of_apply, hk, hr, ↓reduceDIte]
private lemma matB_lt_ge' (d : PrimeData) {k r : Fin (d.p - 2)} (hk : k.1 < d.n)
    (hr : ¬ r.1 < d.n) : d.matB k r = 1 / 12 := by
  simp only [matB_def, Matrix.of_apply, hk, hr, ↓reduceDIte]
private lemma matB_ge_lt' (d : PrimeData) {k r : Fin (d.p - 2)} (hk : ¬ k.1 < d.n)
    (hr : r.1 < d.n) : d.matB k r = 1 / 12 := by
  simp only [matB_def, Matrix.of_apply, hk, hr, ↓reduceDIte, ↓reduceIte]
private lemma matB_ge_ge' (d : PrimeData) {k r : Fin (d.p - 2)} (hk : ¬ k.1 < d.n)
    (hr : ¬ r.1 < d.n) : d.matB k r = d.bernA (⟨k.1 - d.n + 1, by have := d.two_mul_n; omega⟩ +
      ⟨r.1 - d.n, by have := d.two_mul_n; omega⟩) := by
  simp only [matB_def, Matrix.of_apply, hk, hr, ↓reduceDIte, ↓reduceIte]

private lemma sum_matA_mul_matB (d : PrimeData) (r c : Fin (d.p - 2)) :
    ∑ k : Fin (d.p - 2), (d.matA c k : ℚ) * d.matB k r =
      if c.1 < d.n - 1 then
        d.matB c r - (d.α : ℚ) ^ (2 * c.1 + 2) * d.matB ⟨d.n - 1,
          by have := d.two_mul_n; have := d.two_le_n; omega⟩ r +
          (d.p : ℚ) * ((d.α : ℚ) ^ (2 * c.1 + 2) - 1) *
            d.matB ⟨d.p - 3, by have := d.hp5; omega⟩ r
      else if c.1 = d.n - 1 then
        (d.p : ℚ) * d.matB ⟨d.n - 1, by have := d.two_mul_n; have := d.two_le_n; omega⟩ r -
          (d.β : ℚ) * d.p * d.matB ⟨d.p - 3, by have := d.hp5; omega⟩ r
      else if c.1 < d.p - 3 then
        d.matB c r + (-((d.α : ℚ) ^ (2 * (c.1 - d.n + 1) + 2)) +
          (d.p : ℚ) * d.β * ((d.α : ℚ) ^ (2 * (c.1 - d.n + 1) + 2) - 1)) *
            d.matB ⟨d.p - 3, by have := d.hp5; omega⟩ r
      else 12 * (d.p : ℚ) * d.matB ⟨d.p - 3, by have := d.hp5; omega⟩ r := by
  have h2n := d.two_mul_n; have hn2 := d.two_le_n
  let idxLast : Fin (d.p - 2) := ⟨d.n - 1, by omega⟩
  let idxTop : Fin (d.p - 2) := ⟨d.p - 3, by omega⟩
  split_ifs with hc1 hc2 hc3
  · have hrow (k : Fin (d.p - 2)) : (d.matA c k : ℚ) =
        (if k = c then 1 else 0) + (if k = idxLast then -((d.α : ℚ) ^ (2 * c.1 + 2)) else 0) +
          (if k = idxTop then (d.p : ℚ) * ((d.α : ℚ) ^ (2 * c.1 + 2) - 1) else 0) := by
      simp only [matA_def, Matrix.of_apply, hc1, ↓reduceIte, Fin.ext_iff, idxLast, idxTop]
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
    simp only [hrow, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  · have hrow (k : Fin (d.p - 2)) : (d.matA c k : ℚ) =
        (if k = idxLast then (d.p : ℚ) else 0) + (if k = idxTop then -(d.β : ℚ) * d.p else 0) := by
      simp only [matA_def, Matrix.of_apply, hc2, lt_self_iff_false, ↓reduceIte, Fin.ext_iff,
        idxLast, idxTop]
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
    simp only [hrow, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  · have hrow (k : Fin (d.p - 2)) : (d.matA c k : ℚ) =
        (if k = c then 1 else 0) + (if k = idxTop then -((d.α : ℚ) ^ (2 * (c.1 - d.n + 1) + 2)) +
          (d.p : ℚ) * d.β * ((d.α : ℚ) ^ (2 * (c.1 - d.n + 1) + 2) - 1) else 0) := by
      simp only [matA_def, Matrix.of_apply, hc1, hc2, hc3, ↓reduceIte, Fin.ext_iff, idxTop]
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
    simp only [hrow, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  · have hrow (k : Fin (d.p - 2)) : (d.matA c k : ℚ) =
        if k = ⟨d.p - 3, by omega⟩ then 12 * (d.p : ℚ) else 0 := by
      simp only [matA_def, Matrix.of_apply, hc1, hc2, hc3, ↓reduceIte, Fin.ext_iff]
      split_ifs <;> push_cast <;> ring
    simp only [hrow, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Entrywise agreement between the cuspidal divisor matrix of `d.basisUnits` at `d.cuspRest` and
`d.matDiv` (`main.tex:854-882`). -/
theorem coeff_div_basisUnits_eq_matDiv (d : PrimeData) (r c : Fin (d.p - 2)) :
    WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.basisUnits c)) : Div_c d) : WeilDivisor (X1 d.p))
        (ofCusp (d.cuspRest r)) = d.matDiv r c := by
  apply Rat.intCast_injective
  have h2n := d.two_mul_n; have hn2 := d.two_le_n
  have hmat : (d.matDiv r c : ℚ) = ∑ k : Fin (d.p - 2), (d.matA c k : ℚ) * d.matB k r := by
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin (d.p - 2)) (Fin (d.p - 2)) ℚ ↦
      M r c) d.matDiv_map_ratCast
  rw [hmat, d.sum_matA_mul_matB r c]
  let idxLast : Fin (d.p - 2) := ⟨d.n - 1, by omega⟩
  let idxTop : Fin (d.p - 2) := ⟨d.p - 3, by omega⟩
  have hidL : idxLast.1 < d.n := by dsimp [idxLast]; omega
  have hidT : ¬ idxTop.1 < d.n := by dsimp [idxTop]; omega
  have hidTeq : (⟨idxTop.1 - d.n + 1, by omega⟩ : Fin d.n) = d.lastIdx :=
    Fin.ext (by dsimp [idxTop]; rw [val_lastIdx]; omega)
  have hidLeq : (⟨idxLast.1, hidL⟩ : Fin d.n) = d.lastIdx :=
    Fin.ext (by simp [idxLast, val_lastIdx])
  by_cases hr : r.1 < d.n <;>
    simp only [cuspRest, hr, ↓reduceDIte, ← d.pointP_def, ← d.pointQ_def]
  · by_cases hc : c.1 < d.n
    · rw [d.basisUnits_lt hc, d.coeff_div_unitG_P]
      by_cases hc1 : c.1 < d.n - 1
      · simp only [hc1, ↓reduceIte]
        rw [d.matB_lt_lt' hc hr, d.matB_lt_lt' hidL hr, d.matB_ge_lt' hidT hr, hidLeq,
          add_comm (⟨c.1, hc⟩ : Fin d.n), add_comm d.lastIdx]; ring
      · have hc2 : c.1 = d.n - 1 := by omega
        simp only [hc2, lt_self_iff_false, ↓reduceIte]
        rw [d.matB_lt_lt' hidL hr, d.matB_ge_lt' hidT hr, hidLeq, add_comm d.lastIdx]; ring
    · rw [d.basisUnits_ge hc, d.coeff_div_unitH_P]
      have h1 : ¬ c.1 < d.n - 1 := by omega
      have h2 : c.1 ≠ d.n - 1 := by omega
      by_cases hc3 : c.1 < d.p - 3
      · have hlt : (⟨c.1 - d.n + 1, by omega⟩ : Fin d.n).1 < d.n - 1 := by simp; omega
        simp only [h1, h2, hc3, hlt, ↓reduceIte]
        rw [d.matB_ge_lt' hc hr, d.matB_ge_lt' hidT hr]; ring
      · have hge : ¬ (⟨c.1 - d.n + 1, by omega⟩ : Fin d.n).1 < d.n - 1 := by simp; omega
        simp only [h1, h2, hc3, hge, ↓reduceIte]
        rw [d.matB_ge_lt' hidT hr]; ring
  · by_cases hc : c.1 < d.n
    · rw [d.basisUnits_lt hc, d.coeff_div_unitG_Q]
      by_cases hc1 : c.1 < d.n - 1
      · simp only [hc1, ↓reduceIte]
        rw [d.matB_lt_ge' hc hr, d.matB_lt_ge' hidL hr, d.matB_ge_ge' hidT hr, hidTeq,
          add_comm d.lastIdx]; ring
      · have hc2 : c.1 = d.n - 1 := by omega
        simp only [hc2, lt_self_iff_false, ↓reduceIte]
        rw [d.matB_lt_ge' hidL hr, d.matB_ge_ge' hidT hr, hidTeq, add_comm d.lastIdx]; ring
    · rw [d.basisUnits_ge hc, d.coeff_div_unitH_Q]
      have h1 : ¬ c.1 < d.n - 1 := by omega
      have h2 : c.1 ≠ d.n - 1 := by omega
      by_cases hc3 : c.1 < d.p - 3
      · have hlt : (⟨c.1 - d.n + 1, by omega⟩ : Fin d.n).1 < d.n - 1 := by simp; omega
        simp only [h1, h2, hc3, hlt, ↓reduceIte]
        rw [d.matB_ge_ge' hc hr, d.matB_ge_ge' hidT hr, hidTeq, add_comm d.lastIdx,
          add_comm (⟨c.1 - d.n + 1, by omega⟩ : Fin d.n)]
      · have hge : ¬ (⟨c.1 - d.n + 1, by omega⟩ : Fin d.n).1 < d.n - 1 := by simp; omega
        simp only [h1, h2, hc3, hge, ↓reduceIte]
        rw [d.matB_ge_ge' hidT hr, hidTeq, add_comm d.lastIdx]

/-- Expansion of `div (d.basisUnits c)` in the `P_i - Q_{n-1}, Q_j - Q_{n-1}` basis of `Div_c(p)`
with coefficients given by column `c` of `d.matDiv` (`main.tex:854-856`). -/
theorem div_basisUnits_eq_sum_matDiv (d : PrimeData) (c : Fin (d.p - 2)) :
    ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.basisUnits c)) : Div_c d) : WeilDivisor (X1 d.p)) =
      ∑ r : Fin (d.p - 2), d.matDiv r c •
        (WeilDivisor.ofPoint (ofCusp (d.cuspRest r)) -
          WeilDivisor.ofPoint (ofCusp d.cuspBase)) := by
  let e := CongruenceSubgroup.cuspidalDivisorsEquivFun
    (H := CongruenceSubgroup.Gamma1 d.p) d.cuspBase_cuspRest_injective
    d.cuspBase_cuspRest_surjective
  let D : Div_c d := ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
    (Additive.ofMul (d.basisUnits c))
  have heD : e D = fun r ↦ d.matDiv r c := funext fun r ↦ by
    rw [CongruenceSubgroup.cuspidalDivisorsEquivFun_apply]
    exact d.coeff_div_basisUnits_eq_matDiv r c
  have hsymm : D = e.symm (fun r ↦ d.matDiv r c) := by rw [← heD, e.symm_apply_apply]
  rw [congrArg Subtype.val hsymm]
  exact CongruenceSubgroup.cuspidalDivisorsEquivFun_symm_apply _ _ _

/-! ### 3. Proof of Theorem `\ref{basisx1p2}` (`main.tex:853-929`) -/

private theorem basisUnits_matrix_eq_matDiv (d : PrimeData) :
    (Matrix.of fun r c : Fin (d.p - 2) ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.basisUnits c)) : Div_c d) : WeilDivisor (X1 d.p))
      (ofCusp (d.cuspRest r))) = d.matDiv := by
  ext r c
  exact d.coeff_div_basisUnits_eq_matDiv r c

/-- The divisors of `(G_0, ..., G_{n-1}, H_1, ..., H_{n-1})` generate the entire subgroup of
principal cuspidal divisors `principalDiv_c d` (`main.tex:411, 926-928`, using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem principalDiv_c_eq_range_basisUnits (d : PrimeData) :
    (LinearMap.range (CongruenceSubgroup.cuspidalDivisorsMap d.basisUnits)).toAddSubgroup =
      principalDiv_c d := by
  rw [principalDiv_c_def d, ← CongruenceSubgroup.principalCuspidalDivisors_def]
  refine CongruenceSubgroup.principalCuspidalDivisors_Gamma1_eq_range_of_det d.hp d.hp5
    d.cuspBase_cuspRest_injective d.cuspBase_cuspRest_surjective d.basisUnits ?_
  rw [d.basisUnits_matrix_eq_matDiv]
  exact d.det_matDiv_natAbs

/-- Explicit presentation of `C_1 d` as the quotient of `Div_c d` by the `ℤ`-span of
`div(G_0), ..., div(G_{n-1}), div(H_1), ..., div(H_{n-1})` (`main.tex:411`). -/
noncomputable def C_1_equiv_quotient_basisUnits (d : PrimeData) :
    C_1 d ≃+
      (Div_c d ⧸
        (LinearMap.range (CongruenceSubgroup.cuspidalDivisorsMap d.basisUnits)).toAddSubgroup) where
  toFun := QuotientAddGroup.lift (principalDiv_c d) (QuotientAddGroup.mk' _) fun _ hD ↦
    (QuotientAddGroup.eq_zero_iff _).mpr (d.principalDiv_c_eq_range_basisUnits.symm ▸ hD)
  invFun := QuotientAddGroup.lift _ (QuotientAddGroup.mk' (principalDiv_c d)) fun _ hD ↦
    (QuotientAddGroup.eq_zero_iff _).mpr (d.principalDiv_c_eq_range_basisUnits ▸ hD)
  left_inv x := QuotientAddGroup.induction_on x fun _ ↦ rfl
  right_inv x := QuotientAddGroup.induction_on x fun _ ↦ rfl
  map_add' := map_add _

/-- `ℤ`-linear combination map `(Fin (d.p - 2) → ℤ) →ₗ[ℤ] F_p_mod_const d` sending `v` to
`∑ j, v j • [basisUnits j]`. -/
noncomputable def basisUnitsModConstMap (d : PrimeData) :
    (Fin (d.p - 2) → ℤ) →ₗ[ℤ] F_p_mod_const d where
  toFun v := ∑ j : Fin (d.p - 2), v j • d.mkModConst (d.basisUnits j)
  map_add' v w := by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
  map_smul' r v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zsmul,
    Finset.smul_sum]

theorem divModConstLinear_comp_basisUnitsModConstMap (d : PrimeData) :
    d.divModConstLinear.comp d.basisUnitsModConstMap =
      CongruenceSubgroup.cuspidalDivisorsMap d.basisUnits :=
  LinearMap.ext fun v ↦ by
    change d.divModConstHom (∑ j : Fin (d.p - 2), v j • d.mkModConst (d.basisUnits j)) =
      CongruenceSubgroup.cuspidalDivisorsMap d.basisUnits v
    rw [CongruenceSubgroup.cuspidalDivisorsMap_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, d.divModConstHom_mk]

theorem bijective_basisUnitsModConstMap (d : PrimeData) :
    Function.Bijective d.basisUnitsModConstMap := by
  refine ⟨?_, ?_⟩
  · have hinj_div : Function.Injective (CongruenceSubgroup.cuspidalDivisorsMap d.basisUnits) := by
      refine CongruenceSubgroup.cuspidalDivisorsMap_injective_of_det_ne_zero d.cuspRest
        d.basisUnits ?_
      rw [d.basisUnits_matrix_eq_matDiv]
      exact d.det_matDiv_ne_zero
    intro v w hvw; apply hinj_div
    have hcomp := congrArg (fun f ↦ f v) d.divModConstLinear_comp_basisUnitsModConstMap
    have hcomp' := congrArg (fun f ↦ f w) d.divModConstLinear_comp_basisUnitsModConstMap
    dsimp at hcomp hcomp'; rw [← hcomp, ← hcomp', hvw]
  · intro x
    obtain ⟨u, rfl⟩ := d.mkModConst_surjective x
    have hmem : d.divModConstHom (d.mkModConst u) ∈
        (LinearMap.range
          (CongruenceSubgroup.cuspidalDivisorsMap d.basisUnits)).toAddSubgroup := by
      rw [d.principalDiv_c_eq_range_basisUnits]
      exact ⟨Additive.ofMul u, (d.divModConstHom_mk u).symm⟩
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, d.divModConstHom_injective ?_⟩
    have hcomp := congrArg (fun f ↦ f v) d.divModConstLinear_comp_basisUnitsModConstMap
    dsimp [divModConstLinear] at hcomp; exact hcomp.trans hv

/-- `ℤ`-linear equivalence `(Fin (d.p - 2) → ℤ) ≃ₗ[ℤ] F_p_mod_const d` (`Theorem \ref{basisx1p2}`,
using `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
noncomputable def basisUnitsModConstEquiv (d : PrimeData) :
    (Fin (d.p - 2) → ℤ) ≃ₗ[ℤ] F_p_mod_const d :=
  LinearEquiv.ofBijective d.basisUnitsModConstMap d.bijective_basisUnitsModConstMap

/-- **Theorem `\ref{basisx1p2}`** (`main.tex:396-410, 853-929`): the `(p - 2)`-element family
`(G_0, ..., G_{n-1}, H_1, ..., H_{n-1})` forms a `ℤ`-basis of `F(p) / ℂˣ` (proved using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
noncomputable def basisUnitsModConstBasis (d : PrimeData) :
    Module.Basis (Fin (d.p - 2)) ℤ (F_p_mod_const d) :=
  (Pi.basisFun ℤ (Fin (d.p - 2))).map d.basisUnitsModConstEquiv

@[simp]
theorem basisUnitsModConstBasis_apply (d : PrimeData) (c : Fin (d.p - 2)) :
    d.basisUnitsModConstBasis c = d.mkModConst (d.basisUnits c) := by
  classical
  rw [basisUnitsModConstBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change ∑ j : Fin (d.p - 2), (Pi.single (M := fun _ ↦ ℤ) c 1) j •
    d.mkModConst (d.basisUnits j) = _
  simp [Pi.single_apply]

/-- `F(p) / ℂˣ` is a free `ℤ`-module of rank `p - 2` (`main.tex:757`). -/
theorem free_F_p_mod_const (d : PrimeData) : Module.Free ℤ (F_p_mod_const d) :=
  Module.Free.of_basis d.basisUnitsModConstBasis

theorem finrank_F_p_mod_const (d : PrimeData) : Module.finrank ℤ (F_p_mod_const d) = d.p - 2 := by
  rw [Module.finrank_eq_card_basis d.basisUnitsModConstBasis, Fintype.card_fin]

private lemma mkModConst_prod {ι : Type*} (d : PrimeData) (s : Finset ι) (u : ι → F_p d)
    (v : ι → ℤ) : d.mkModConst (∏ j ∈ s, u j ^ v j) = ∑ j ∈ s, v j • d.mkModConst (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (d.mkModConst_eq_zero_iff 1).mpr (Subgroup.one_mem _)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, d.mkModConst_mul, d.mkModConst_zpow, ih]

private lemma mkModConst_constantUnit (d : PrimeData) (c : ℂˣ) :
    d.mkModConst (d.constantUnit c) = 0 :=
  (d.mkModConst_eq_zero_iff _).mpr (d.constantUnit_mem_constantUnits c)

/-- **Theorem `\ref{basisx1p2}` (unique multiplicative decomposition in `F_p d`)**: every modular
unit `u : F_p d` decomposes uniquely as `constantUnit c * ∏ k, basisUnits k ^ v k` for
`c : ℂˣ` and `v : Fin (d.p - 2) → ℤ` (using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem basisx1p2 (d : PrimeData) (u : F_p d) :
    ∃! p : ℂˣ × (Fin (d.p - 2) → ℤ),
      u = d.constantUnit p.1 * ∏ k : Fin (d.p - 2), d.basisUnits k ^ p.2 k := by
  let v₀ : Fin (d.p - 2) → ℤ := d.basisUnitsModConstEquiv.symm (d.mkModConst u)
  let P₀ : F_p d := ∏ k : Fin (d.p - 2), d.basisUnits k ^ v₀ k
  have hmk : d.mkModConst P₀ = d.mkModConst u := by
    rw [d.mkModConst_prod]
    exact d.basisUnitsModConstEquiv.apply_symm_apply (d.mkModConst u)
  have hmem : u * P₀⁻¹ ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p) := by
    refine (d.mkModConst_eq_zero_iff (u * P₀⁻¹)).mp ?_
    have hinv : d.mkModConst P₀⁻¹ = -d.mkModConst P₀ := by
      simpa using d.mkModConst_zpow P₀ (-1)
    rw [d.mkModConst_mul, hinv, hmk, add_neg_cancel]
  obtain ⟨c₀, hc₀⟩ := d.mem_constantUnits_iff.mp hmem
  have hu₀ : u = d.constantUnit c₀ * P₀ := by rw [← hc₀, inv_mul_cancel_right]
  refine ⟨(c₀, v₀), hu₀, ?_⟩
  rintro ⟨c, v⟩ hcv
  have hv_mk : d.basisUnitsModConstEquiv v = d.mkModConst u := by
    change ∑ k : Fin (d.p - 2), v k • d.mkModConst (d.basisUnits k) = d.mkModConst u
    rw [← d.mkModConst_prod, hcv, d.mkModConst_mul, d.mkModConst_constantUnit, zero_add]
  have hv_eq : v = v₀ := by dsimp [v₀]; rw [← hv_mk, d.basisUnitsModConstEquiv.symm_apply_apply]
  subst hv_eq
  exact Prod.ext (d.constantUnit_injective (mul_right_cancel (hcv.symm.trans hu₀))) rfl

/-- **Theorem `\ref{basisx1p2}` (pointwise form on `ℍ`)**: every modular unit `g : ℍ → ℂ` for
`Γ₁(p)` decomposes uniquely as `g τ = c * ∏ k, basisUnitFn k τ ^ v k` (`main.tex:396-410`, using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem basisx1p2_fn (d : PrimeData) {g : ℍ → ℂ}
    (hg : ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) g) :
    ∃! p : ℂˣ × (Fin (d.p - 2) → ℤ),
      ∀ τ : ℍ, g τ = (p.1 : ℂ) * ∏ k : Fin (d.p - 2), d.basisUnitFn k τ ^ p.2 k := by
  let u : F_p d := d.modularUnitOfEq hg
  obtain ⟨⟨c₀, v₀⟩, hu₀, hunique⟩ := d.basisx1p2 u
  have heval : ∀ (c : ℂˣ) (v : Fin (d.p - 2) → ℤ) (τ : ℍ),
      (((d.constantUnit c * ∏ k : Fin (d.p - 2), d.basisUnits k ^ v k : F_p d) :
          (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (ofQuotient (Quotient.mk _ τ)) =
        (((c : ℂ) * ∏ k : Fin (d.p - 2), d.basisUnitFn k τ ^ v k : ℂ) : OnePoint ℂ) := by
    intro c v τ
    exact d.F_p_mul_apply (d.constantUnit_apply c τ)
      (d.F_p_prod_apply Finset.univ (fun k ↦ d.basisUnits k ^ v k)
        (fun k ↦ d.basisUnitFn k τ ^ v k)
        fun k _ ↦ d.F_p_zpow_apply (v k) (d.basisUnits_apply k τ))
  refine ⟨(c₀, v₀), fun τ ↦ OnePoint.coe_injective ?_, ?_⟩
  · rw [← d.modularUnitOfEq_apply hg τ, ← heval c₀ v₀ τ]
    exact congrArg (fun w : F_p d ↦
      (((w : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (ofQuotient (Quotient.mk _ τ)))) hu₀
  · rintro ⟨c, v⟩ hcv
    refine hunique (c, v) (d.F_p_ext_of_forall_tau fun τ ↦ ?_)
    rw [d.modularUnitOfEq_apply hg τ, heval c v τ, hcv τ]

private def basisUnitEfE (d : PrimeData) (c : Fin (d.p - 2)) : Fin d.n → ℤ :=
  if hc : c.1 < d.n then d.unitGe ⟨c.1, hc⟩ else 0

private def basisUnitEfF (d : PrimeData) (c : Fin (d.p - 2)) : Fin d.n → ℤ :=
  if hc : c.1 < d.n then d.unitGf ⟨c.1, hc⟩
  else d.unitHf ⟨c.1 - d.n + 1, by have := d.two_mul_n; omega⟩

private lemma basisUnitEfF_zero (d : PrimeData) (c : Fin (d.p - 2)) :
    d.basisUnitEfF c 0 = 0 := by
  have hlast_ne : (0 : Fin d.n) ≠ d.lastIdx := fun h ↦ by
    have hv : (0 : Fin d.n).1 = d.lastIdx.1 := congrArg Fin.val h
    rw [Fin.val_zero, d.val_lastIdx] at hv
    have := d.two_le_n; omega
  by_cases hc : c.1 < d.n
  · simp only [basisUnitEfF, hc, ↓reduceDIte, unitGf]
    split_ifs <;> simp [hlast_ne]
  · simp only [basisUnitEfF, hc, ↓reduceDIte, unitHf]
    have hi_ne : (0 : Fin d.n) ≠ ⟨c.1 - d.n + 1, by have := d.two_mul_n; omega⟩ := fun h ↦ by
      have hv : (0 : Fin d.n).1 = c.1 - d.n + 1 := congrArg Fin.val h
      rw [Fin.val_zero] at hv; omega
    split_ifs <;> simp [hi_ne, hlast_ne]

private lemma X1Congruences_add (d : PrimeData) {e₁ f₁ e₂ f₂ : Fin d.n → ℤ}
    (h₁ : d.X1Congruences e₁ f₁) (h₂ : d.X1Congruences e₂ f₂) :
    d.X1Congruences (e₁ + e₂) (f₁ + f₂) := by
  obtain ⟨h₁a, h₁b, h₁c⟩ := (d.X1Congruences_def _ _).mp h₁
  obtain ⟨h₂a, h₂b, h₂c⟩ := (d.X1Congruences_def _ _).mp h₂
  rw [d.X1Congruences_def]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; exact dvd_add h₁a h₂a
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; exact dvd_add h₁b h₂b
  · have hsum : (∑ i : Fin d.n, ((d.p : ℤ) * (e₁ + e₂) i + (f₁ + f₂) i)) =
        (∑ i : Fin d.n, ((d.p : ℤ) * e₁ i + f₁ i)) +
          ∑ i : Fin d.n, ((d.p : ℤ) * e₂ i + f₂ i) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by simp; ring
    rw [hsum]; exact dvd_add h₁c h₂c

private lemma X1Congruences_zsmul (d : PrimeData) (k : ℤ) {e f : Fin d.n → ℤ}
    (h : d.X1Congruences e f) : d.X1Congruences (k • e) (k • f) := by
  obtain ⟨ha, hb, hc⟩ := (d.X1Congruences_def _ _).mp h
  rw [d.X1Congruences_def]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; exact ha.mul_left k
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; exact hb.mul_left k
  · have hsum : (∑ i : Fin d.n, ((d.p : ℤ) * (k * e i) + k * f i)) =
        k * ∑ i : Fin d.n, ((d.p : ℤ) * e i + f i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hsum]; exact hc.mul_left k

/-- Converse of `main.tex:603-605`: every modular unit `u : F_p d` is a nonzero constant multiple
of `∏ i, E_i^{e_i} F_i^{f_i}` with integer exponents `(e, f)` satisfying `d.X1Congruences e f` and
`f 0 = 0` (using `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem exists_ef_eq_of_mem_F_p (d : PrimeData) (u : F_p d) :
    ∃ (c : ℂˣ) (e f : Fin d.n → ℤ) (h : d.X1Congruences e f),
      f 0 = 0 ∧ u = d.constantUnit c * d.modularUnitOfX1Congruences h := by
  obtain ⟨⟨c, v⟩, hu, -⟩ := d.basisx1p2 u
  let e : Fin d.n → ℤ := ∑ k : Fin (d.p - 2), v k • d.basisUnitEfE k
  let f : Fin d.n → ℤ := ∑ k : Fin (d.p - 2), v k • d.basisUnitEfF k
  have hcong_each (k : Fin (d.p - 2)) :
      d.X1Congruences (d.basisUnitEfE k) (d.basisUnitEfF k) := by
    by_cases hk : k.1 < d.n
    · simpa [basisUnitEfE, basisUnitEfF, hk] using d.unitG_X1Congruences ⟨k.1, hk⟩
    · simpa [basisUnitEfE, basisUnitEfF, hk] using
        d.unitH_X1Congruences ⟨k.1 - d.n + 1, by have := d.two_mul_n; omega⟩
  have hcong : d.X1Congruences e f := by
    have hind : ∀ s : Finset (Fin (d.p - 2)),
        d.X1Congruences (∑ k ∈ s, v k • d.basisUnitEfE k) (∑ k ∈ s, v k • d.basisUnitEfF k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [d.X1Congruences_def]; exact ⟨by simp, by simp, by simp⟩
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        exact d.X1Congruences_add (d.X1Congruences_zsmul (v k) (hcong_each k)) ih
    exact hind Finset.univ
  have hf0 : f 0 = 0 := by
    simp [f, Finset.sum_apply, d.basisUnitEfF_zero]
  refine ⟨c, e, f, hcong, hf0, ?_⟩
  rw [hu]; congr 1
  refine d.F_p_ext_of_forall_tau fun τ ↦ ?_
  rw [d.F_p_prod_apply Finset.univ (fun k ↦ d.basisUnits k ^ v k)
      (fun k ↦ d.basisUnitFn k τ ^ v k)
      (fun k _ ↦ d.F_p_zpow_apply (v k) (d.basisUnits_apply k τ)),
    d.modularUnitOfX1Congruences_apply hcong τ]
  congr 1
  have heq_each (k : Fin (d.p - 2)) :
      d.basisUnitFn k τ ^ v k =
        ∏ i : Fin d.n,
          d.siegelE i τ ^ (v k * d.basisUnitEfE k i) *
            d.siegelF i τ ^ (v k * d.basisUnitEfF k i) := by
    have hbase : d.basisUnitFn k τ =
        ∏ i : Fin d.n, d.siegelE i τ ^ d.basisUnitEfE k i *
          d.siegelF i τ ^ d.basisUnitEfF k i := by
      by_cases hk : k.1 < d.n
      · simpa [basisUnitFn, basisUnitEfE, basisUnitEfF, hk] using d.unitG_eq_prod ⟨k.1, hk⟩ τ
      · simpa [basisUnitFn, basisUnitEfE, basisUnitEfF, hk] using
          d.unitH_eq_prod ⟨k.1 - d.n + 1, by have := d.two_mul_n; omega⟩ τ
    rw [hbase]
    have hpow : ∀ (s : Finset (Fin d.n)),
        (∏ i ∈ s, d.siegelE i τ ^ d.basisUnitEfE k i * d.siegelF i τ ^ d.basisUnitEfF k i) ^ v k =
          ∏ i ∈ s, d.siegelE i τ ^ (v k * d.basisUnitEfE k i) *
            d.siegelF i τ ^ (v k * d.basisUnitEfF k i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_zpow, ih, mul_zpow,
          ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm _ (v k), mul_comm _ (v k)]
    exact hpow Finset.univ
  simp_rw [heq_each]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (d.siegelE_ne_zero i τ).isUnit]
    simp [e, Finset.sum_apply]
  · rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (d.siegelF_ne_zero i τ).isUnit]
    simp [f, Finset.sum_apply]

/-! ### 4. Explicit Presentation of `H_0` and Corollary `\ref{altbasis}` (`main.tex:931-954`) -/

/-- The symmetric product `f(τ) = ∏_{i=0}^{n-1} E_i(τ) F_i(τ)` (`main.tex:937`). -/
noncomputable def prodEF (d : PrimeData) (τ : ℍ) : ℂ := ∏ i : Fin d.n, d.siegelE i τ * d.siegelF i τ

theorem prodEF_X1Congruences (d : PrimeData) : d.X1Congruences (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hdvd_p : (d.p : ℤ) ∣ ∑ i : Fin d.n, 1 * d.α ^ (2 * (i : ℕ)) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
    have hmul : (1 - (d.α : ZMod d.p) ^ 2) *
        (∑ i : Fin d.n, (d.α : ZMod d.p) ^ (2 * (i : ℕ))) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ (d.α : ZMod d.p) ^ (2 * i)) d.n]
      have hgeom (m : ℕ) : (1 - (d.α : ZMod d.p) ^ 2) *
          (∑ i ∈ Finset.range m, ((d.α : ZMod d.p) ^ 2) ^ i) = 1 - ((d.α : ZMod d.p) ^ 2) ^ m := by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
      simp_rw [pow_mul]; rw [hgeom d.n, ← pow_mul, d.two_mul_n, d.hα.pow_eq_one, sub_self]
    have hne : 1 - (d.α : ZMod d.p) ^ 2 ≠ 0 := fun h0 ↦ by
      have heq : (d.α : ZMod d.p) ^ 2 = (d.α : ZMod d.p) ^ 0 := by
        rw [pow_zero]; exact (sub_eq_zero.mp h0).symm
      have := d.hα.injOn_pow (Finset.mem_range.mpr (by have := d.hp5; omega))
        (Finset.mem_range.mpr (by have := d.hp5; omega)) heq; omega
    simpa using (mul_eq_zero.mp hmul).resolve_left hne
  rw [d.X1Congruences_def]; refine ⟨hdvd_p, hdvd_p, ?_⟩
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2n : 2 * (d.n : ℤ) = (d.p : ℤ) - 1 := by have := d.two_mul_n; have := d.hp5; omega
  rcases d.p_odd with ⟨r, hr⟩
  have h8 : (8 : ℤ) ∣ (d.p : ℤ) ^ 2 - 1 := by
    rcases Int.even_mul_succ_self r with ⟨u, hu⟩
    exact ⟨u, by rw [show (d.p : ℤ) = 2 * r + 1 by exact_mod_cast hr]; linarith⟩
  have h3 : (3 : ℤ) ∣ (d.p : ℤ) ^ 2 - 1 :=
    dvd_trans (by decide : (3 : ℤ) ∣ 12) d.twelve_dvd_p_sq_sub_one
  rcases (show IsCoprime (8 : ℤ) 3 by decide).mul_dvd h8 h3 with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hmul2 : 2 * ((d.n : ℤ) * ((d.p : ℤ) + 1)) = (d.p : ℤ) ^ 2 - 1 := by
    linear_combination ((d.p : ℤ) + 1) * h2n
  linarith

/-- `prodEF` is a modular unit for `Γ₁(p)` (`main.tex:942`). -/
theorem isModularUnit_prodEF (d : PrimeData) :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) d.prodEF :=
  d.isModularUnit_of_eq_ef d.prodEF_X1Congruences fun τ ↦ by simp [prodEF]

/-- `∏_{i=0}^{n-1} E_i F_i` packaged as an element of `F_p d`. -/
noncomputable def prodEF_mem (d : PrimeData) : F_p d := d.modularUnitOfEq d.isModularUnit_prodEF

/-- `prodEF_mem` has vanishing order `0` at every cusp of `X₁(p)`, hence is constant. -/
theorem prodEF_mem_constantUnits (d : PrimeData) :
    d.prodEF_mem ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p) := by
  change Additive.ofMul d.prodEF_mem ∈
    (ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p)).toAddSubgroup
  rw [← ModularForm.ker_modularUnitDivisorHom, AddMonoidHom.mem_ker]
  obtain ⟨hP, hQ⟩ := d.ordsvansX1 (fun _ ↦ 1) (fun _ ↦ 1) d.prodEF_mem fun τ ↦ by
    rw [prodEF_mem, d.modularUnitOfEq_apply]; simp [prodEF]
  have hP0 (i : Fin d.n) :
      WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul d.prodEF_mem) : Div_c d) : WeilDivisor (X1 d.p)) (d.pointP i) = 0 := by
    apply Rat.intCast_injective; rw [hP i]
    simp only [Int.cast_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Int.cast_zero]
    rw [Fintype.sum_equiv (Equiv.addLeft i) (fun j ↦ d.bernA (i + j)) d.bernA fun _ ↦ rfl,
      d.sum_bernA]; ring
  have hQ0 (i : Fin d.n) :
      WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul d.prodEF_mem) : Div_c d) : WeilDivisor (X1 d.p)) (d.pointQ i) = 0 := by
    apply Rat.intCast_injective; rw [hQ i]
    simp only [Int.cast_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Int.cast_zero]
    rw [Fintype.sum_equiv (Equiv.addLeft i) (fun j ↦ d.bernA (i + j)) d.bernA fun _ ↦ rfl,
      d.sum_bernA]; ring
  apply Subtype.ext; rw [d.div_eq_sum_P_add_sum_Q d.prodEF_mem]; simp [hP0, hQ0]

/-- Existence and uniqueness of the nonzero constant `C₁ = ∏_{i=0}^{n-1} E_i(τ) F_i(τ)`
(`main.tex:942`). -/
theorem existsUnique_prodEF_const (d : PrimeData) :
    ∃! C₁ : ℂˣ, ∀ τ : ℍ, d.prodEF τ = (C₁ : ℂ) := by
  obtain ⟨C₁, hC₁⟩ := d.mem_constantUnits_iff.mp d.prodEF_mem_constantUnits
  refine ⟨C₁, fun τ ↦ OnePoint.coe_injective ?_, fun C' hC' ↦ ?_⟩
  · have h1 := d.modularUnitOfEq_apply d.isModularUnit_prodEF τ
    change (((d.prodEF_mem : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
      (ofQuotient (Quotient.mk _ τ))) = (d.prodEF τ : OnePoint ℂ) at h1
    rw [← h1, hC₁, d.constantUnit_apply]
  · apply Units.ext
    have h1 := d.modularUnitOfEq_apply d.isModularUnit_prodEF UpperHalfPlane.I
    change (((d.prodEF_mem : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
      (ofQuotient (Quotient.mk _ UpperHalfPlane.I))) =
      (d.prodEF UpperHalfPlane.I : OnePoint ℂ) at h1
    rw [hC₁, d.constantUnit_apply] at h1
    exact (hC' UpperHalfPlane.I).symm.trans (OnePoint.coe_injective h1.symm)

/-- The integer constant `C = ∑_{i=0}^{n-2} -α^{2i+2}` (`main.tex:939`). -/
def constC (d : PrimeData) : ℤ := ∑ i ∈ Finset.range (d.n - 1), -(d.α ^ (2 * i + 2))

/-- Closed-form geometric-series identity `(1 - α²) * C = α^{2n} - α²` (`main.tex:939`). -/
theorem constC_geom (d : PrimeData) : (1 - d.α ^ 2) * d.constC = d.α ^ (2 * d.n) - d.α ^ 2 := by
  have hgeom (m : ℕ) : (1 - d.α ^ 2) * (∑ i ∈ Finset.range m, -(d.α ^ (2 * i + 2))) =
      d.α ^ (2 * m + 2) - d.α ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega,
        pow_add]; ring
  have h := hgeom (d.n - 1)
  rwa [show 2 * (d.n - 1) + 2 = 2 * d.n by have := d.n_pos; omega] at h

/-- `p` divides `C - 1` (`main.tex:942`). -/
theorem p_dvd_constC_sub_one (d : PrimeData) : (d.p : ℤ) ∣ d.constC - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmul : ((1 - d.α ^ 2 : ℤ) : ZMod d.p) * ((d.constC - 1 : ℤ) : ZMod d.p) = 0 := by
    have h1 : (((1 - d.α ^ 2) * (d.constC - 1) : ℤ) : ZMod d.p) =
        ((d.α ^ (2 * d.n) - 1 : ℤ) : ZMod d.p) := by
      rw [show (1 - d.α ^ 2) * (d.constC - 1) = (1 - d.α ^ 2) * d.constC - (1 - d.α ^ 2) by ring,
        d.constC_geom]; push_cast; ring
    rw [← Int.cast_mul, h1]; push_cast; rw [d.two_mul_n, d.hα.pow_eq_one, sub_self]
  have hne : ((1 - d.α ^ 2 : ℤ) : ZMod d.p) ≠ 0 := by
    push_cast; intro h0
    have heq : (d.α : ZMod d.p) ^ 2 = (d.α : ZMod d.p) ^ 0 := by
      rw [pow_zero]; exact (sub_eq_zero.mp h0).symm
    have := d.hα.injOn_pow (Finset.mem_range.mpr (by have := d.hp5; omega))
      (Finset.mem_range.mpr (by have := d.hp5; omega)) heq; omega
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- The integer exponent `C₂ = (C - 1) / p` (`main.tex:942`). -/
def constC2 (d : PrimeData) : ℤ := (d.constC - 1) / (d.p : ℤ)

theorem mul_constC2 (d : PrimeData) : (d.p : ℤ) * d.constC2 = d.constC - 1 :=
  Int.mul_ediv_cancel' d.p_dvd_constC_sub_one

/-- The repaired integer constant `D = ∑_{i=0}^{n-2} (p(α^{2i+2} - 1) - α^{2i+2} +
p β (α^{2i+2} - 1))` (`main.tex:940`, omitting the duplicated `- p β (n - 1)` term). -/
def constD (d : PrimeData) : ℤ :=
  ∑ i ∈ Finset.range (d.n - 1),
    ((d.p : ℤ) * (d.α ^ (2 * i + 2) - 1) - d.α ^ (2 * i + 2) +
      (d.p : ℤ) * d.β * (d.α ^ (2 * i + 2) - 1))

theorem constD_eq (d : PrimeData) :
    d.constD = (d.p : ℤ) * (1 + d.β) * (-d.constC - ((d.n - 1 : ℕ) : ℤ)) + d.constC := by
  have h1 : ∑ i ∈ Finset.range (d.n - 1), d.α ^ (2 * i + 2) = -d.constC := by
    simp [constC, Finset.sum_neg_distrib]
  have hterm : ∀ i : ℕ,
      (d.p : ℤ) * (d.α ^ (2 * i + 2) - 1) - d.α ^ (2 * i + 2) +
          (d.p : ℤ) * d.β * (d.α ^ (2 * i + 2) - 1) =
        (d.p : ℤ) * (1 + d.β) * d.α ^ (2 * i + 2) - (d.p : ℤ) * (1 + d.β) +
          (-(d.α ^ (2 * i + 2))) := fun _ ↦ by ring
  simp_rw [constD, hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  change (d.p : ℤ) * (1 + d.β) * (-d.constC) - ((d.n - 1 : ℕ) : ℤ) * ((d.p : ℤ) * (1 + d.β)) +
    d.constC = _
  ring

/-- `12 * p` divides `β * (C - 1) + D - 1` (`main.tex:946`). -/
theorem twelve_mul_p_dvd_constD_rel (d : PrimeData) :
    12 * (d.p : ℤ) ∣ d.β * (d.constC - 1) + d.constD - 1 := by
  have hc : d.constC = 1 + (d.p : ℤ) * d.constC2 := by linarith [d.mul_constC2]
  have hn1 : ((d.n - 1 : ℕ) : ℤ) = (d.n : ℤ) - 1 := by have := d.n_pos; omega
  have hexpr : d.β * (d.constC - 1) + d.constD - 1 =
      (d.p : ℤ) * (d.constC2 * ((1 + d.β) * (1 - (d.p : ℤ))) - (d.n : ℤ) * (1 + d.β)) := by
    rw [d.constD_eq, hn1, hc]; ring
  rw [hexpr, mul_comm 12 (d.p : ℤ)]
  refine mul_dvd_mul_left (d.p : ℤ) ?_
  have hdvd : (12 : ℤ) ∣ (1 + d.β) * (1 - (d.p : ℤ)) ∧ (12 : ℤ) ∣ (d.n : ℤ) * (1 + d.β) := by
    have h2n := d.two_mul_n; have hp5 := d.hp5
    rcases d.p_mod_twelve_cases with hm | hm | hm | hm
    · rw [show d.β = 1 by rw [d.beta_def]; simp [hm]]
      exact ⟨⟨-(((d.p / 12 : ℕ) : ℤ) * 2), by omega⟩, ⟨((d.p / 12 : ℕ) : ℤ), by omega⟩⟩
    · rw [show d.β = 5 by rw [d.beta_def]; simp [hm]]
      exact ⟨⟨-(((d.p / 12 : ℕ) : ℤ) * 6 + 2), by omega⟩,
        ⟨((d.p / 12 : ℕ) : ℤ) * 3 + 1, by omega⟩⟩
    · rw [show d.β = -5 by rw [d.beta_def]; simp [hm]]
      exact ⟨⟨((d.p / 12 : ℕ) : ℤ) * 4 + 2, by omega⟩,
        ⟨-(((d.p / 12 : ℕ) : ℤ) * 2 + 1), by omega⟩⟩
    · rw [show d.β = -1 by rw [d.beta_def]; simp [hm]]; simp
  exact dvd_sub (hdvd.1.mul_left d.constC2) hdvd.2

/-- The integer exponent `C₃ = (β * (C - 1) + D - 1) / (12 * p)` (`main.tex:950`). -/
def constC3 (d : PrimeData) : ℤ :=
  (d.β * (d.constC - 1) + d.constD - 1) / (12 * (d.p : ℤ))

theorem mul_constC3 (d : PrimeData) :
    12 * (d.p : ℤ) * d.constC3 = d.β * (d.constC - 1) + d.constD - 1 :=
  Int.mul_ediv_cancel' d.twelve_mul_p_dvd_constD_rel

private lemma prod_erase_lastIdx {M : Type*} [CommMonoid M] (d : PrimeData) (g : Fin d.n → M) :
    (∏ x ∈ Finset.univ.erase d.lastIdx, g x) =
      ∏ i : Fin (d.n - 1), g ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ := by
  symm; refine Finset.prod_bij (fun i _ ↦ ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
      have hv := congrArg Fin.val h; rw [val_lastIdx] at hv
      exact absurd hv (ne_of_lt i.isLt), Finset.mem_univ _⟩)
    (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun b hb ↦ ⟨⟨b.1, by
      have hne : b ≠ d.lastIdx := (Finset.mem_erase.mp hb).1
      have hval : b.1 ≠ d.n - 1 := fun h ↦ hne (Fin.ext (by rw [val_lastIdx]; exact h))
      have := b.isLt; omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Explicit relation `∏_{i=0}^{n-2} G_i H_i = prodEF * E_{n-1}^{C-1} F_{n-1}^{D-1} =
C₁ G_{n-1}^{C₂} H_{n-1}^{C₃}` (`main.tex:935, 948`). -/
theorem prod_unitG_mul_unitH_eq (d : PrimeData) :
    ∃ C₁ : ℂˣ, (∀ τ : ℍ, d.prodEF τ = (C₁ : ℂ)) ∧
      (∀ τ : ℍ, (∏ i : Fin (d.n - 1),
          d.unitG ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ *
            d.unitH ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ) =
          (C₁ : ℂ) * d.unitG d.lastIdx τ ^ d.constC2 * d.unitH d.lastIdx τ ^ d.constC3) ∧
      (∏ i : Fin (d.n - 1),
        d.unitG_mem ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ *
          d.unitH_mem ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩) =
        d.constantUnit C₁ * d.unitG_mem d.lastIdx ^ d.constC2 *
          d.unitH_mem d.lastIdx ^ d.constC3 := by
  obtain ⟨C₁, hC₁, -⟩ := d.existsUnique_prodEF_const
  have hexp1 (i : Fin (d.n - 1)) :
      (d.p : ℤ) * (d.α ^ (2 * i.1 + 2) - 1) +
        (-(d.α ^ (2 * i.1 + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * i.1 + 2) - 1)) =
      (d.p : ℤ) * (d.α ^ (2 * i.1 + 2) - 1) - d.α ^ (2 * i.1 + 2) +
        (d.p : ℤ) * d.β * (d.α ^ (2 * i.1 + 2) - 1) := by ring
  have hexpE : (d.p : ℤ) * d.constC2 = d.constC - 1 := d.mul_constC2
  have hexpF : -d.β * (d.p : ℤ) * d.constC2 + 12 * (d.p : ℤ) * d.constC3 = d.constD - 1 := by
    linear_combination -d.β * d.mul_constC2 + d.mul_constC3
  have hmul5 (a b c x y : ℂ) : (a * b * c) * (x * y) = ((a * x) * b) * (c * y) := by ring
  have hrearr1 (a b c x y : ℂ) : a * (b * c) * (x * y) = (a * (b * x)) * c * y := by ring
  have hrearr2 (a b c x : ℂ) : a * (b * c) * x = a * b * (c * x) := by ring
  have hfn : ∀ τ : ℍ, (∏ i : Fin (d.n - 1),
      d.unitG ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ *
        d.unitH ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ) =
        (C₁ : ℂ) * d.unitG d.lastIdx τ ^ d.constC2 * d.unitH d.lastIdx τ ^ d.constC3 := by
    intro τ
    have hF0 := d.siegelF_ne_zero d.lastIdx τ
    have hE0 := d.siegelE_ne_zero d.lastIdx τ
    have hterm (i : Fin (d.n - 1)) :
        d.unitG ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ *
          d.unitH ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ =
          ((d.siegelE ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ *
              d.siegelF ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ) *
            d.siegelE d.lastIdx τ ^ (-(d.α ^ (2 * i.1 + 2)))) *
            d.siegelF d.lastIdx τ ^ ((d.p : ℤ) * (d.α ^ (2 * i.1 + 2) - 1) - d.α ^ (2 * i.1 + 2) +
              (d.p : ℤ) * d.β * (d.α ^ (2 * i.1 + 2) - 1)) := by
      rw [d.unitG_of_lt i.isLt, d.unitH_of_lt i.isLt, hmul5, ← zpow_add₀ hF0]; dsimp; rw [hexp1 i]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hE0.isUnit,
      Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hF0.isUnit,
      Fin.sum_univ_eq_sum_range (fun k ↦ -(d.α ^ (2 * k + 2))) (d.n - 1),
      Fin.sum_univ_eq_sum_range (fun k ↦ (d.p : ℤ) * (d.α ^ (2 * k + 2) - 1) -
        d.α ^ (2 * k + 2) + (d.p : ℤ) * d.β * (d.α ^ (2 * k + 2) - 1)) (d.n - 1)]
    have hCdef : (∑ k ∈ Finset.range (d.n - 1), -(d.α ^ (2 * k + 2))) = d.constC := rfl
    have hDdef : (∑ k ∈ Finset.range (d.n - 1), ((d.p : ℤ) * (d.α ^ (2 * k + 2) - 1) -
        d.α ^ (2 * k + 2) + (d.p : ℤ) * d.β * (d.α ^ (2 * k + 2) - 1))) = d.constD := rfl
    rw [hCdef, hDdef]
    let P_init : ℂ := ∏ i : Fin (d.n - 1),
      d.siegelE ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ *
        d.siegelF ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ
    have hprodEF : d.prodEF τ = P_init * (d.siegelE d.lastIdx τ * d.siegelF d.lastIdx τ) := by
      rw [prodEF, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d.lastIdx), mul_comm,
        d.prod_erase_lastIdx]
    have hCsplit : d.siegelE d.lastIdx τ * d.siegelE d.lastIdx τ ^ (d.constC - 1) =
        d.siegelE d.lastIdx τ ^ d.constC := by
      calc d.siegelE d.lastIdx τ * d.siegelE d.lastIdx τ ^ (d.constC - 1)
          = d.siegelE d.lastIdx τ ^ (1 : ℤ) * d.siegelE d.lastIdx τ ^ (d.constC - 1) := by
            rw [zpow_one]
        _ = d.siegelE d.lastIdx τ ^ d.constC := by rw [← zpow_add₀ hE0, add_sub_cancel]
    have hDsplit : d.siegelF d.lastIdx τ * d.siegelF d.lastIdx τ ^ (d.constD - 1) =
        d.siegelF d.lastIdx τ ^ d.constD := by
      calc d.siegelF d.lastIdx τ * d.siegelF d.lastIdx τ ^ (d.constD - 1)
          = d.siegelF d.lastIdx τ ^ (1 : ℤ) * d.siegelF d.lastIdx τ ^ (d.constD - 1) := by
            rw [zpow_one]
        _ = d.siegelF d.lastIdx τ ^ d.constD := by rw [← zpow_add₀ hF0, add_sub_cancel]
    change P_init * d.siegelE d.lastIdx τ ^ d.constC * d.siegelF d.lastIdx τ ^ d.constD = _
    calc P_init * d.siegelE d.lastIdx τ ^ d.constC * d.siegelF d.lastIdx τ ^ d.constD
        = (P_init * (d.siegelE d.lastIdx τ * d.siegelF d.lastIdx τ)) *
            d.siegelE d.lastIdx τ ^ (d.constC - 1) *
            d.siegelF d.lastIdx τ ^ (d.constD - 1) := by rw [← hCsplit, ← hDsplit]; exact hrearr1 ..
      _ = (C₁ : ℂ) * d.siegelE d.lastIdx τ ^ ((d.p : ℤ) * d.constC2) *
            d.siegelF d.lastIdx τ ^
              (-d.β * (d.p : ℤ) * d.constC2 + 12 * (d.p : ℤ) * d.constC3) := by
          rw [← hprodEF, hC₁ τ, hexpE, hexpF]
      _ = (C₁ : ℂ) * d.unitG d.lastIdx τ ^ d.constC2 * d.unitH d.lastIdx τ ^ d.constC3 := by
          symm
          rw [d.unitG_lastIdx, d.unitH_lastIdx, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul,
            ← _root_.zpow_mul, hrearr2, ← zpow_add₀ hF0]
  refine ⟨C₁, hC₁, hfn, d.F_p_ext_of_forall_tau fun τ ↦ ?_⟩
  rw [d.F_p_prod_apply Finset.univ
      (fun i : Fin (d.n - 1) ↦
        d.unitG_mem ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ *
          d.unitH_mem ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩)
      (fun i : Fin (d.n - 1) ↦
        d.unitG ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ *
          d.unitH ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ)
      (fun i _ ↦ d.F_p_mul_apply (d.unitG_mem_apply _ τ) (d.unitH_mem_apply _ τ)),
    d.F_p_mul_apply
      (d.F_p_mul_apply (d.constantUnit_apply C₁ τ)
        (d.F_p_zpow_apply d.constC2 (d.unitG_mem_apply d.lastIdx τ)))
      (d.F_p_zpow_apply d.constC3 (d.unitH_mem_apply d.lastIdx τ)),
    hfn τ]

/-- Additive relation in `F_p_mod_const d` between `[G_0], ..., [G_{n-1}], [H_0], ..., [H_{n-1}]`
(`main.tex:948`). -/
theorem sum_mkModConst_unitG_add_unitH (d : PrimeData) :
    (∑ i : Fin (d.n - 1),
      (d.mkModConst (d.unitG_mem ⟨i.1, by omega⟩) + d.mkModConst (d.unitH_mem ⟨i.1, by omega⟩))) =
      d.constC2 • d.mkModConst (d.unitG_mem d.lastIdx) +
        d.constC3 • d.mkModConst (d.unitH_mem d.lastIdx) := by
  obtain ⟨C₁, -, -, hmem⟩ := d.prod_unitG_mul_unitH_eq
  have hmk := congrArg d.mkModConst hmem
  have hprod : ∀ s : Finset (Fin (d.n - 1)),
      d.mkModConst (∏ i ∈ s, (d.unitG_mem ⟨i.1, by omega⟩ * d.unitH_mem ⟨i.1, by omega⟩)) =
        ∑ i ∈ s, (d.mkModConst (d.unitG_mem ⟨i.1, by omega⟩) +
          d.mkModConst (d.unitH_mem ⟨i.1, by omega⟩)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, d.mkModConst_mul, d.mkModConst_mul, ih]
  rw [hprod Finset.univ, d.mkModConst_mul, d.mkModConst_mul, d.mkModConst_constantUnit,
    zero_add, d.mkModConst_zpow, d.mkModConst_zpow] at hmk
  exact hmk

/-- Full `2n`-element candidate family `(G_0, ..., G_{n-1}, H_0, ..., H_{n-1})` in `F_p d`
(`main.tex:951-953`). -/
noncomputable def allGHUnits (d : PrimeData) : Fin d.n ⊕ Fin d.n → F_p d
  | Sum.inl i => d.unitG_mem i
  | Sum.inr j => d.unitH_mem j

private lemma idxToBasis_inr_ne_zero (d : PrimeData) {c : Fin (d.p - 2)} (hc : ¬ c.1 < d.n) :
    (Sum.inr (⟨c.1 - d.n + 1, by have := c.isLt; have := d.two_mul_n; omega⟩ : Fin d.n) :
      Fin d.n ⊕ Fin d.n) ≠ Sum.inr 0 := fun h ↦ by
  have hv : c.1 - d.n + 1 = 0 := congrArg Fin.val (Sum.inr.inj h); omega

private def idxToBasisFun (d : PrimeData)
    (s : {s : Fin d.n ⊕ Fin d.n // s ≠ Sum.inr 0}) : Fin (d.p - 2) :=
  match s.1, s.2 with
  | Sum.inl i, _ => ⟨i.1, by have := d.two_mul_n; omega⟩
  | Sum.inr j, hj => ⟨d.n + j.1 - 1, by
      have : j.1 ≠ 0 := fun h ↦ hj (congrArg Sum.inr (Fin.ext h))
      have := j.isLt; have := d.two_mul_n; omega⟩

private def idxToBasisInv (d : PrimeData) (c : Fin (d.p - 2)) :
    {s : Fin d.n ⊕ Fin d.n // s ≠ Sum.inr 0} :=
  if hc : c.1 < d.n then ⟨Sum.inl ⟨c.1, hc⟩, Sum.inl_ne_inr⟩
  else ⟨Sum.inr ⟨c.1 - d.n + 1, by have := c.isLt; have := d.two_mul_n; omega⟩,
    d.idxToBasis_inr_ne_zero hc⟩

private def idxToBasis (d : PrimeData) :
    {s : Fin d.n ⊕ Fin d.n // s ≠ Sum.inr 0} ≃ Fin (d.p - 2) where
  toFun := d.idxToBasisFun
  invFun := d.idxToBasisInv
  left_inv := by
    rintro ⟨i | j, hs⟩
    · apply Subtype.ext; simp [idxToBasisFun, idxToBasisInv, i.isLt]
    · apply Subtype.ext
      have hj0 : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hs (congrArg Sum.inr (Fin.ext h))
      simp only [idxToBasisFun, idxToBasisInv, show ¬ d.n + j.1 - 1 < d.n by omega, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv c := by
    dsimp only [idxToBasisInv]
    split_ifs with hc
    · rfl
    · apply Fin.ext; dsimp [idxToBasisFun]; omega

private lemma allGHUnits_eq_basisUnits (d : PrimeData)
    (s : {s : Fin d.n ⊕ Fin d.n // s ≠ Sum.inr 0}) :
    d.allGHUnits s.1 = d.basisUnits (d.idxToBasis s) := by
  rcases s with ⟨i | j, hs⟩
  · dsimp [idxToBasis, idxToBasisFun, allGHUnits]; rw [d.basisUnits_lt i.isLt]
  · have hj0 : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hs (congrArg Sum.inr (Fin.ext h))
    have hge : ¬ (d.idxToBasis ⟨Sum.inr j, hs⟩).1 < d.n := by
      dsimp [idxToBasis, idxToBasisFun]; omega
    rw [d.basisUnits_ge hge]
    exact congrArg d.unitH_mem (Fin.ext (by dsimp [idxToBasis, idxToBasisFun]; omega))

private lemma mkModConst_unitH_zero (d : PrimeData) :
    d.mkModConst (d.unitH_mem 0) =
      -(∑ i : Fin (d.n - 1), d.mkModConst (d.unitG_mem ⟨i.1, by omega⟩)) -
        (∑ i ∈ (Finset.univ : Finset (Fin (d.n - 1))).erase ⟨0, by have := d.two_le_n; omega⟩,
          d.mkModConst (d.unitH_mem ⟨i.1, by omega⟩)) +
        d.constC2 • d.mkModConst (d.unitG_mem d.lastIdx) +
        d.constC3 • d.mkModConst (d.unitH_mem d.lastIdx) := by
  have hrel := d.sum_mkModConst_unitG_add_unitH
  rw [Finset.sum_add_distrib] at hrel
  let z0 : Fin (d.n - 1) := ⟨0, by have := d.two_le_n; omega⟩
  rw [← Finset.add_sum_erase Finset.univ
    (fun i : Fin (d.n - 1) ↦ d.mkModConst (d.unitH_mem ⟨i.1, by omega⟩))
    (Finset.mem_univ z0)] at hrel
  have hz0 : (⟨z0.1, by omega⟩ : Fin d.n) = 0 := rfl
  rw [hz0] at hrel; apply eq_of_sub_eq_zero
  have hrel0 : (d.constC2 • d.mkModConst (d.unitG_mem d.lastIdx) +
      d.constC3 • d.mkModConst (d.unitH_mem d.lastIdx)) -
      ((∑ i : Fin (d.n - 1), d.mkModConst (d.unitG_mem ⟨i.1, by omega⟩)) +
        (d.mkModConst (d.unitH_mem 0) +
          ∑ i ∈ (Finset.univ : Finset (Fin (d.n - 1))).erase z0,
            d.mkModConst (d.unitH_mem ⟨i.1, by omega⟩))) = 0 := sub_eq_zero.mpr hrel.symm
  dsimp only [z0] at hrel0
  calc d.mkModConst (d.unitH_mem 0) -
        (-(∑ i : Fin (d.n - 1), d.mkModConst (d.unitG_mem ⟨i.1, by omega⟩)) -
          (∑ i ∈ (Finset.univ : Finset (Fin (d.n - 1))).erase ⟨0, by have := d.two_le_n; omega⟩,
            d.mkModConst (d.unitH_mem ⟨i.1, by omega⟩)) +
          d.constC2 • d.mkModConst (d.unitG_mem d.lastIdx) +
          d.constC3 • d.mkModConst (d.unitH_mem d.lastIdx))
      = -((d.constC2 • d.mkModConst (d.unitG_mem d.lastIdx) +
          d.constC3 • d.mkModConst (d.unitH_mem d.lastIdx)) -
          ((∑ i : Fin (d.n - 1), d.mkModConst (d.unitG_mem ⟨i.1, by omega⟩)) +
            (d.mkModConst (d.unitH_mem 0) +
              ∑ i ∈ (Finset.univ : Finset (Fin (d.n - 1))).erase ⟨0, by have := d.two_le_n; omega⟩,
                d.mkModConst (d.unitH_mem ⟨i.1, by omega⟩)))) := by abel
    _ = -0 := by rw [hrel0]
    _ = 0 := neg_zero

/-- All `2n = p - 1` modular units `G_0, ..., G_{n-1}, H_0, ..., H_{n-1}` are pairwise distinct
modulo constants (`main.tex:951-953`, using `takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem allGHModConst_injective (d : PrimeData) :
    Function.Injective (fun s : Fin d.n ⊕ Fin d.n ↦ d.mkModConst (d.allGHUnits s)) := by
  let coord : F_p_mod_const d →ₗ[ℤ] (Fin (d.p - 2) → ℤ) :=
    d.basisUnitsModConstEquiv.symm.toLinearMap
  have hcoord_basis (c : Fin (d.p - 2)) :
      coord (d.mkModConst (d.basisUnits c)) = Pi.single (M := fun _ ↦ ℤ) c 1 := by
    have h1 : d.basisUnitsModConstEquiv (Pi.single (M := fun _ ↦ ℤ) c 1) =
        d.mkModConst (d.basisUnits c) := by
      change ∑ j : Fin (d.p - 2), (Pi.single (M := fun _ ↦ ℤ) c 1) j •
        d.mkModConst (d.basisUnits j) = _; simp [Pi.single_apply]
    change d.basisUnitsModConstEquiv.symm (d.mkModConst (d.basisUnits c)) = _
    rw [← h1, d.basisUnitsModConstEquiv.symm_apply_apply]
  have hrepr_basis (s : {s : Fin d.n ⊕ Fin d.n // s ≠ Sum.inr 0}) :
      coord (d.mkModConst (d.allGHUnits s.1)) =
        Pi.single (M := fun _ ↦ ℤ) (d.idxToBasis s) 1 := by
    rw [d.allGHUnits_eq_basisUnits s, hcoord_basis]
  let c0 : Fin (d.p - 2) := ⟨0, by have := d.hp5; omega⟩
  have hcoord0_H0 : coord (d.mkModConst (d.unitH_mem 0)) c0 = -1 := by
    have hc0_eq : d.idxToBasis ⟨Sum.inl 0, Sum.inl_ne_inr⟩ = c0 := rfl
    rw [d.mkModConst_unitH_zero, map_add, map_add, map_sub, map_neg, map_sum, map_sum,
      map_zsmul, map_zsmul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    have hg_sum : (∑ i : Fin (d.n - 1),
        coord (d.mkModConst (d.unitG_mem ⟨i.1, by omega⟩)) c0) = 1 := by
      let z0 : Fin (d.n - 1) := ⟨0, by have := d.two_le_n; omega⟩
      rw [Finset.sum_eq_single z0]
      · change coord (d.mkModConst (d.allGHUnits (Sum.inl 0))) c0 = 1
        rw [hrepr_basis ⟨Sum.inl 0, Sum.inl_ne_inr⟩, hc0_eq, Pi.single_eq_same]
      · intro i _ hi; change coord (d.mkModConst (d.allGHUnits (Sum.inl ⟨i.1, by omega⟩))) c0 = 0
        rw [hrepr_basis ⟨Sum.inl ⟨i.1, by omega⟩, Sum.inl_ne_inr⟩, Pi.single_eq_of_ne]
        exact fun heq ↦ hi (Fin.ext (congrArg Fin.val heq).symm)
      · intro hm; exact absurd (Finset.mem_univ z0) hm
    have hh_sum : (∑ i ∈ (Finset.univ : Finset (Fin (d.n - 1))).erase
          ⟨0, by have := d.two_le_n; omega⟩,
        coord (d.mkModConst (d.unitH_mem ⟨i.1, by omega⟩)) c0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi0 : (⟨i.1, by omega⟩ : Fin d.n) ≠ 0 := fun h ↦
        (Finset.mem_erase.mp hi).1 (Fin.ext (by simpa using congrArg Fin.val h))
      change coord (d.mkModConst (d.allGHUnits (Sum.inr ⟨i.1, by omega⟩))) c0 = 0
      rw [hrepr_basis ⟨Sum.inr ⟨i.1, by omega⟩, fun h ↦ hi0 (Sum.inr.inj h)⟩, Pi.single_eq_of_ne]
      intro heq; have hv := congrArg Fin.val heq; dsimp [idxToBasis, idxToBasisFun, c0] at hv
      have : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h); omega
    have hg_last : coord (d.mkModConst (d.unitG_mem d.lastIdx)) c0 = 0 := by
      change coord (d.mkModConst (d.allGHUnits (Sum.inl d.lastIdx))) c0 = 0
      rw [hrepr_basis ⟨Sum.inl d.lastIdx, Sum.inl_ne_inr⟩, Pi.single_eq_of_ne]
      intro heq; have hv := congrArg Fin.val heq; dsimp [idxToBasis, idxToBasisFun, c0] at hv
      rw [val_lastIdx] at hv; have := d.two_le_n; omega
    have hh_last : coord (d.mkModConst (d.unitH_mem d.lastIdx)) c0 = 0 := by
      have hne0 : d.lastIdx ≠ 0 := fun h ↦ by
        have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; dsimp at hv
        have := d.two_le_n; omega
      change coord (d.mkModConst (d.allGHUnits (Sum.inr d.lastIdx))) c0 = 0
      rw [hrepr_basis ⟨Sum.inr d.lastIdx, fun h ↦ hne0 (Sum.inr.inj h)⟩, Pi.single_eq_of_ne]
      intro heq; have hv := congrArg Fin.val heq; dsimp [idxToBasis, idxToBasisFun, c0] at hv
      rw [val_lastIdx] at hv; have := d.two_le_n; omega
    rw [hg_sum, hh_sum, hg_last, hh_last]; ring
  intro s₁ s₂ heq
  by_cases hs₁ : s₁ = Sum.inr 0 <;> by_cases hs₂ : s₂ = Sum.inr 0
  · exact hs₁.trans hs₂.symm
  · exfalso; subst hs₁
    have hc : coord (d.mkModConst (d.unitH_mem 0)) c0 =
        coord (d.mkModConst (d.allGHUnits s₂)) c0 := congrArg (fun x ↦ coord x c0) heq
    rw [hcoord0_H0, hrepr_basis ⟨s₂, hs₂⟩] at hc
    by_cases h0 : d.idxToBasis ⟨s₂, hs₂⟩ = c0
    · rw [h0, Pi.single_eq_same] at hc; omega
    · rw [Pi.single_eq_of_ne (Ne.symm h0)] at hc; omega
  · exfalso; subst hs₂
    have hc : coord (d.mkModConst (d.allGHUnits s₁)) c0 =
        coord (d.mkModConst (d.unitH_mem 0)) c0 := congrArg (fun x ↦ coord x c0) heq
    rw [hcoord0_H0, hrepr_basis ⟨s₁, hs₁⟩] at hc
    by_cases h0 : d.idxToBasis ⟨s₁, hs₁⟩ = c0
    · rw [h0, Pi.single_eq_same] at hc; omega
    · rw [Pi.single_eq_of_ne (Ne.symm h0)] at hc; omega
  · have hr := congrArg coord heq; rw [hrepr_basis ⟨s₁, hs₁⟩, hrepr_basis ⟨s₂, hs₂⟩] at hr
    have hidx : d.idxToBasis ⟨s₁, hs₁⟩ = d.idxToBasis ⟨s₂, hs₂⟩ := by
      by_contra hne; have h1 := congrArg (fun f ↦ f (d.idxToBasis ⟨s₁, hs₁⟩)) hr
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1; omega
    exact congrArg Subtype.val (d.idxToBasis.injective hidx)

/-- Combination map `(S → ℤ) →ₗ[ℤ] F_p_mod_const d` for a subset `S ⊆ Fin d.n ⊕ Fin d.n`. -/
noncomputable def subsetGHModConstMap (d : PrimeData) (S : Finset (Fin d.n ⊕ Fin d.n)) :
    (S → ℤ) →ₗ[ℤ] F_p_mod_const d where
  toFun w := ∑ s : S, w s • d.mkModConst (d.allGHUnits s.1)
  map_add' v w := by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
  map_smul' r v := by simp [mul_zsmul, Finset.smul_sum]

theorem bijective_subsetGHModConstMap (d : PrimeData) (S : Finset (Fin d.n ⊕ Fin d.n))
    (hcard : S.card = d.p - 2) (hG : Sum.inl d.lastIdx ∈ S) (hH : Sum.inr d.lastIdx ∈ S) :
    Function.Bijective (d.subsetGHModConstMap S) := by
  classical
  have hcompl_card : Sᶜ.card = 1 := by
    have htot := Finset.card_add_card_compl S
    rw [hcard, Fintype.card_sum, Fintype.card_fin] at htot
    have := d.two_mul_n; have := d.hp5; omega
  obtain ⟨s₀, hs₀_compl⟩ := Finset.card_eq_one.mp hcompl_card
  have hs₀_not : s₀ ∉ S := Finset.mem_compl.mp (hs₀_compl ▸ Finset.mem_singleton_self s₀)
  have hmem_S (s : Fin d.n ⊕ Fin d.n) : s ∈ S ↔ s ≠ s₀ := by
    rw [← Finset.notMem_compl, hs₀_compl, Finset.mem_singleton]
  have hs₀_ne_G : s₀ ≠ Sum.inl d.lastIdx := fun h ↦ hs₀_not (h ▸ hG)
  have hs₀_ne_H : s₀ ≠ Sum.inr d.lastIdx := fun h ↦ hs₀_not (h ▸ hH)
  let T := ((Finset.univ : Finset (Fin d.n ⊕ Fin d.n)).erase (Sum.inl d.lastIdx)).erase
    (Sum.inr d.lastIdx)
  have hsum_all : (∑ s ∈ T, d.mkModConst (d.allGHUnits s)) =
      d.constC2 • d.mkModConst (d.allGHUnits (Sum.inl d.lastIdx)) +
        d.constC3 • d.mkModConst (d.allGHUnits (Sum.inr d.lastIdx)) := by
    let e : Fin (d.n - 1) ⊕ Fin (d.n - 1) ≃ T :=
      { toFun := fun x ↦ match x with
          | Sum.inl i => ⟨Sum.inl ⟨i.1, by omega⟩, Finset.mem_erase.mpr ⟨Sum.inl_ne_inr,
              Finset.mem_erase.mpr ⟨fun h ↦ by
                have hv := congrArg Fin.val (Sum.inl.inj h)
                rw [val_lastIdx] at hv; dsimp at hv; omega, Finset.mem_univ _⟩⟩⟩
          | Sum.inr j => ⟨Sum.inr ⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
              have hv := congrArg Fin.val (Sum.inr.inj h)
              rw [val_lastIdx] at hv; dsimp at hv; omega,
              Finset.mem_erase.mpr ⟨Sum.inl_ne_inr.symm, Finset.mem_univ _⟩⟩⟩
        invFun := fun s ↦ match s.1, s.2 with
          | Sum.inl i, hs => Sum.inl ⟨i.1, by
              have hne : i ≠ d.lastIdx := fun h ↦
                (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1 (congrArg Sum.inl h)
              have : i.1 ≠ d.n - 1 := fun h ↦ hne (Fin.ext (by rw [val_lastIdx]; exact h))
              have := i.isLt; omega⟩
          | Sum.inr j, hs => Sum.inr ⟨j.1, by
              have hne : j ≠ d.lastIdx := fun h ↦
                (Finset.mem_erase.mp hs).1 (congrArg Sum.inr h)
              have : j.1 ≠ d.n - 1 := fun h ↦ hne (Fin.ext (by rw [val_lastIdx]; exact h))
              have := j.isLt; omega⟩
        left_inv := by rintro (i | j) <;> rfl
        right_inv := by rintro ⟨i | j, _⟩ <;> rfl }
    rw [show ∑ s ∈ T, d.mkModConst (d.allGHUnits s) =
        ∑ x : Fin (d.n - 1) ⊕ Fin (d.n - 1), d.mkModConst (d.allGHUnits (e x).1) by
      rw [← Finset.sum_coe_sort T]
      exact (Fintype.sum_equiv e _ (fun s : T ↦ d.mkModConst (d.allGHUnits s.1))
        fun _ ↦ rfl).symm, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact d.sum_mkModConst_unitG_add_unitH
  have hs₀_mem_T : s₀ ∈ T := Finset.mem_erase.mpr
    ⟨hs₀_ne_H, Finset.mem_erase.mpr ⟨hs₀_ne_G, Finset.mem_univ s₀⟩⟩
  let φ := d.subsetGHModConstMap S
  have hs₀_in_range : d.mkModConst (d.allGHUnits s₀) ∈ LinearMap.range φ := by
    have hsub_S : T.erase s₀ ⊆ S := fun s hs ↦ (hmem_S s).mpr (Finset.mem_erase.mp hs).1
    let w : S → ℤ := fun s ↦
      (if s.1 = Sum.inl d.lastIdx then d.constC2 else 0) +
      (if s.1 = Sum.inr d.lastIdx then d.constC3 else 0) -
      (if s.1 ∈ T.erase s₀ then 1 else 0)
    refine ⟨w, ?_⟩
    have hsplit := Finset.add_sum_erase T (fun s ↦ d.mkModConst (d.allGHUnits s)) hs₀_mem_T
    change ∑ s : S, w s • d.mkModConst (d.allGHUnits s.1) = d.mkModConst (d.allGHUnits s₀)
    have hw (s : S) : w s • d.mkModConst (d.allGHUnits s.1) =
        (if s.1 = Sum.inl d.lastIdx then d.constC2 • d.mkModConst (d.allGHUnits s.1) else 0) +
        (if s.1 = Sum.inr d.lastIdx then d.constC3 • d.mkModConst (d.allGHUnits s.1) else 0) -
        (if s.1 ∈ T.erase s₀ then d.mkModConst (d.allGHUnits s.1) else 0) := by
      dsimp [w]; split_ifs <;> simp [sub_zsmul, add_zsmul] <;> abel
    simp_rw [hw, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hG_sum : (∑ s : S, if s.1 = Sum.inl d.lastIdx then
        d.constC2 • d.mkModConst (d.allGHUnits s.1) else 0) =
        d.constC2 • d.mkModConst (d.allGHUnits (Sum.inl d.lastIdx)) := by
      rw [Finset.sum_eq_single ⟨Sum.inl d.lastIdx, hG⟩
        (fun s _ hne ↦ by simp [show s.1 ≠ Sum.inl d.lastIdx from fun h ↦ hne (Subtype.ext h)])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
    have hH_sum : (∑ s : S, if s.1 = Sum.inr d.lastIdx then
        d.constC3 • d.mkModConst (d.allGHUnits s.1) else 0) =
        d.constC3 • d.mkModConst (d.allGHUnits (Sum.inr d.lastIdx)) := by
      rw [Finset.sum_eq_single ⟨Sum.inr d.lastIdx, hH⟩
        (fun s _ hne ↦ by simp [show s.1 ≠ Sum.inr d.lastIdx from fun h ↦ hne (Subtype.ext h)])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
    have hT_sum : (∑ s : S, if s.1 ∈ T.erase s₀ then d.mkModConst (d.allGHUnits s.1) else 0) =
        ∑ s ∈ T.erase s₀, d.mkModConst (d.allGHUnits s) := by
      rw [Finset.sum_coe_sort S
        (fun x ↦ if x ∈ T.erase s₀ then d.mkModConst (d.allGHUnits x) else 0),
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub_S]
    rw [hG_sum, hH_sum, hT_sum, ← hsum_all, ← hsplit, add_sub_cancel_right]
  have hsurj : Function.Surjective φ := by
    have hall (s : Fin d.n ⊕ Fin d.n) : d.mkModConst (d.allGHUnits s) ∈ LinearMap.range φ := by
      by_cases hs : s = s₀
      · exact hs ▸ hs₀_in_range
      · refine ⟨Pi.single (M := fun _ ↦ ℤ) ⟨s, (hmem_S s).mpr hs⟩ 1, ?_⟩
        change ∑ t : S, (Pi.single (M := fun _ ↦ ℤ) ⟨s, (hmem_S s).mpr hs⟩ 1) t •
          d.mkModConst (d.allGHUnits t.1) = _; simp [Pi.single_apply]
    intro x
    let v := d.basisUnitsModConstEquiv.symm x
    have hx : x = ∑ k : Fin (d.p - 2),
        v k • d.mkModConst (d.allGHUnits (d.idxToBasis.symm k).1) := by
      have h1 := d.basisUnitsModConstEquiv.apply_symm_apply x
      change (∑ k : Fin (d.p - 2), v k • d.mkModConst (d.basisUnits k)) = x at h1
      rw [← h1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [d.allGHUnits_eq_basisUnits (d.idxToBasis.symm k), d.idxToBasis.apply_symm_apply]
    rw [hx]; exact Submodule.sum_mem (LinearMap.range φ) fun k _ ↦
      Submodule.smul_mem (LinearMap.range φ) (v k) (hall _)
  let eCard : S ≃ Fin (d.p - 2) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])
  let ψ : (Fin (d.p - 2) → ℤ) →ₗ[ℤ] (Fin (d.p - 2) → ℤ) :=
    d.basisUnitsModConstEquiv.symm.toLinearMap.comp
      (φ.comp (LinearEquiv.funCongrLeft ℤ ℤ eCard).toLinearMap)
  have hψ_inj : Function.Injective ψ :=
    OrzechProperty.injective_of_surjective_endomorphism ψ
      (d.basisUnitsModConstEquiv.symm.surjective.comp
        (hsurj.comp (LinearEquiv.funCongrLeft ℤ ℤ eCard).surjective))
  refine ⟨fun u v huv ↦ (LinearEquiv.funCongrLeft ℤ ℤ eCard).symm.injective (hψ_inj ?_), hsurj⟩
  change d.basisUnitsModConstEquiv.symm (φ (fun s ↦ u (eCard.symm (eCard s)))) =
    d.basisUnitsModConstEquiv.symm (φ (fun s ↦ v (eCard.symm (eCard s))))
  simp only [Equiv.symm_apply_apply]; exact congrArg d.basisUnitsModConstEquiv.symm huv

/-- **Corollary `\ref{altbasis}`** (`main.tex:951-953`): any `S` of size `p - 2` with `G_{n-1}` and
`H_{n-1}` gives a `ℤ`-basis of `F(p) / ℂˣ` (`takagi_cuspidalClassNumber_Gamma1_prime`). -/
noncomputable def altbasis (d : PrimeData) (S : Finset (Fin d.n ⊕ Fin d.n))
    (hcard : S.card = d.p - 2) (hG : Sum.inl d.lastIdx ∈ S) (hH : Sum.inr d.lastIdx ∈ S) :
    Module.Basis S ℤ (F_p_mod_const d) :=
  (Pi.basisFun ℤ S).map
    (LinearEquiv.ofBijective (d.subsetGHModConstMap S)
      (d.bijective_subsetGHModConstMap S hcard hG hH))

@[simp]
theorem altbasis_apply (d : PrimeData) (S : Finset (Fin d.n ⊕ Fin d.n))
    (hcard : S.card = d.p - 2) (hG : Sum.inl d.lastIdx ∈ S) (hH : Sum.inr d.lastIdx ∈ S)
    (s : S) :
    d.altbasis S hcard hG hH s = d.mkModConst (d.allGHUnits s.1) := by
  classical
  rw [altbasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change ∑ t : S, (Pi.single (M := fun _ ↦ ℤ) s 1) t • d.mkModConst (d.allGHUnits t.1) = _
  simp [Pi.single_apply]

end PrimeData

end Papers.arxiv_2502_04084

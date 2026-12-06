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

public import Papers.arxiv_2502_04084.Basis

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Modular Units Supported on the Infinity Cusps (Sections 6.0--6.1)

Formalization of Sections 6.0 and 6.1 of Lupoian (`arXiv:2502.04084v1`), together with
`Theorem \ref{basis2}` and the Takagi--Yu square relation $h_1(p) = (h_1^\infty(p))^2$:

* Galois-invariant cuspidal divisors `Div_c_Q d`, rational-divisor modular units `F_Q d`, quotients
  `F_infty_mod_const d`, `F_Q_mod_const d`, `C_1_infty d`, `C_1_Q d`, and canonical injections
  `C_1_infty d →+ C_1_Q d →+ C_1 d` (`main.tex:956-967`).
* **Theorem `\ref{basis2}`** (`unitIModConstBasis`, `basis2`, `basis2_fn`): $\{I_1, \ldots,
  I_{n-1}\}$ is a $\mathbb{Z}$-basis of $\mathcal{F}^\infty(p) / \mathbb{C}^\times$ (proved
  natively via upper-echelon reduction on the `E`-exponent lattice and `isUnit_matM`, with zero
  reliance on unpublished preprints).
* Infinity divisor matrix `matDivInfty`, exact determinant `det_matDivInfty`, cokernel presentation
  `C_1_infty_equiv_coker`, cardinality `Nat.card (C_1_infty d) = d.matDivInfty.det.natAbs`, and
  square relation `Nat.card (C_1 d) = (Nat.card (C_1_infty d)) ^ 2` (`main.tex:776-778`).
-/

public section

open Complex Matrix Subgroup.CompactifiedQuotient
open UpperHalfPlane hiding I
open TauCeti.AlgebraicGeometry TauCeti.ModularForm TauCeti.RiemannSurface
open scoped BigOperators MatrixGroups

namespace Papers.arxiv_2502_04084

namespace PrimeData

/-! ### 1. Subgroup Definitions `Div_c^ℚ(p)`, `F^ℚ(p)`, `C_1^∞(p)`, `C_1^ℚ(p)` (§6.0) -/

/-- Two cuspidal divisors in `Div_c d` are equal iff their coefficients at all `P_i` and `Q_j`
agree. -/
theorem Div_c_ext_P_Q (d : PrimeData) {D E : Div_c d}
    (hP : ∀ i : Fin d.n, WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointP i) =
      WeilDivisor.coeff (E : WeilDivisor (X1 d.p)) (d.pointP i))
    (hQ : ∀ j : Fin d.n, WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointQ j) =
      WeilDivisor.coeff (E : WeilDivisor (X1 d.p)) (d.pointQ j)) : D = E := by
  apply Subtype.ext; apply WeilDivisor.ext; intro x
  cases x with
  | ofQuotient q =>
    have h0 (F : Div_c d) : WeilDivisor.coeff (F : WeilDivisor (X1 d.p)) (ofQuotient q) = 0 :=
      Finsupp.notMem_support_iff.mp fun hm ↦ by
        obtain ⟨C, hC⟩ := ((mem_Div_c d).mp F.2).2 hm; cases hC
    exact (h0 D).trans (h0 E).symm
  | ofCusp C =>
    rcases d.cuspOrbit_Gamma1_eq_P_or_Q C with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [← d.pointP_def]; exact hP i
    · rw [← d.pointQ_def]; exact hQ j

/-- Characterization of `Div_c_infty d` by vanishing at all `Q_j`. -/
theorem mem_Div_c_infty_iff_coeff_Q_eq_zero (d : PrimeData) {D : Div_c d} :
    D ∈ Div_c_infty d ↔
      ∀ j : Fin d.n, WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointQ j) = 0 := by
  rw [mem_Div_c_infty]
  constructor
  · intro hsub j
    by_contra hne
    obtain ⟨i, hi⟩ := hsub (Finset.mem_coe.mpr (WeilDivisor.mem_support_iff.mpr hne))
    exact d.pointP_ne_pointQ i j hi
  · intro hQ x hx
    obtain ⟨C, rfl⟩ := ((mem_Div_c d).mp D.2).2 hx
    rcases d.cuspOrbit_Gamma1_eq_P_or_Q C with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨i, d.pointP_def i⟩
    · rw [← d.pointQ_def] at hx
      exact absurd (hQ j) (WeilDivisor.mem_support_iff.mp hx)

/-- The subgroup `Div_c^ℚ(p)` of Galois-fixed degree-zero cuspidal divisors (`main.tex:957`). -/
noncomputable def Div_c_Q (d : PrimeData) : AddSubgroup (Div_c d) where
  carrier := {D : Div_c d |
    ∀ σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ, d.galActDiv σ D = D}
  zero_mem' σ := map_zero (d.galActDiv σ)
  add_mem' {D E} hD hE σ := by rw [map_add, hD σ, hE σ]
  neg_mem' {D} hD σ := by rw [map_neg, hD σ]

@[simp]
theorem mem_Div_c_Q (d : PrimeData) {D : Div_c d} :
    D ∈ Div_c_Q d ↔
      ∀ σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ, d.galActDiv σ D = D := by
  rfl

theorem Div_c_infty_le_Div_c_Q (d : PrimeData) : Div_c_infty d ≤ Div_c_Q d := by
  intro D hD
  rw [mem_Div_c_Q, d.div_fixed_iff_Q_const]
  exact ⟨0, d.mem_Div_c_infty_iff_coeff_Q_eq_zero.mp hD⟩

/-- The subgroup `F^ℚ(p)` of modular units whose divisor lies in `Div_c^ℚ(p)` (`main.tex:957`). -/
noncomputable def F_Q (d : PrimeData) : Subgroup (F_p d) where
  carrier := {u : F_p d |
    ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul u) ∈
      Div_c_Q d}
  one_mem' := by
    change ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) 0 ∈ Div_c_Q d
    rw [map_zero]; exact (Div_c_Q d).zero_mem
  mul_mem' {u v} hu hv := by
    change ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
      (Additive.ofMul u + Additive.ofMul v) ∈ Div_c_Q d
    rw [map_add]; exact (Div_c_Q d).add_mem hu hv
  inv_mem' {u} hu := by
    change ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
      (-Additive.ofMul u) ∈ Div_c_Q d
    rw [map_neg]; exact (Div_c_Q d).neg_mem hu

@[simp]
theorem mem_F_Q (d : PrimeData) {u : F_p d} :
    u ∈ F_Q d ↔
      ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul u) ∈
        Div_c_Q d := by
  rfl

theorem F_infty_le_F_Q (d : PrimeData) : F_infty d ≤ F_Q d :=
  fun _ hu ↦ d.mem_F_Q.mpr (d.Div_c_infty_le_Div_c_Q ((mem_F_infty d).mp hu))

theorem div_mul_F_p (d : PrimeData) (u v : F_p d) :
    ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul (u * v)) =
      ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul u) +
        ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul v) :=
  map_add (ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p))
    (Additive.ofMul u) (Additive.ofMul v)

theorem div_zpow_F_p (d : PrimeData) (u : F_p d) (k : ℤ) :
    ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul (u ^ k)) =
      k • ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul u) :=
  map_zsmul (ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p))
    k (Additive.ofMul u)

/-- Constant modular units inside `F_infty d` and `F_Q d`. -/
noncomputable def constantUnits_infty (d : PrimeData) : Subgroup (F_infty d) :=
  (ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p)).comap (F_infty d).subtype

@[simp]
theorem mem_constantUnits_infty (d : PrimeData) {u : F_infty d} :
    u ∈ d.constantUnits_infty ↔
      u.1 ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p) := by rfl

/-- Constant modular units inside `F_Q d`. -/
noncomputable def constantUnits_Q (d : PrimeData) : Subgroup (F_Q d) :=
  (ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p)).comap (F_Q d).subtype

@[simp]
theorem mem_constantUnits_Q (d : PrimeData) {u : F_Q d} :
    u ∈ d.constantUnits_Q ↔
      u.1 ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p) := by rfl

/-- Additive group wrapper for `F^∞(p) / ℂˣ` (`main.tex:969`). -/
structure F_infty_mod_const (d : PrimeData) : Type where
  ofQuot ::
  /-- Underlying quotient element in `Additive (F_infty d) ⧸ ℂˣ`. -/
  toQuot : Additive (F_infty d) ⧸ (d.constantUnits_infty).toAddSubgroup

noncomputable instance instAddCommGroupFInftyModConst (d : PrimeData) :
    AddCommGroup (F_infty_mod_const d) :=
  let _ : Zero (F_infty_mod_const d) := ⟨⟨0⟩⟩
  let _ : Add (F_infty_mod_const d) := ⟨fun a b ↦ ⟨a.1 + b.1⟩⟩
  let _ : Neg (F_infty_mod_const d) := ⟨fun a ↦ ⟨-a.1⟩⟩
  let _ : Sub (F_infty_mod_const d) := ⟨fun a b ↦ ⟨a.1 - b.1⟩⟩
  let _ : SMul ℕ (F_infty_mod_const d) := ⟨fun n a ↦ ⟨n • a.1⟩⟩
  let _ : SMul ℤ (F_infty_mod_const d) := ⟨fun z a ↦ ⟨z • a.1⟩⟩
  Function.Injective.addCommGroup F_infty_mod_const.toQuot (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group wrapper for `F^ℚ(p) / ℂˣ` (`main.tex:969`). -/
structure F_Q_mod_const (d : PrimeData) : Type where
  ofQuot ::
  /-- Underlying quotient element in `Additive (F_Q d) ⧸ ℂˣ`. -/
  toQuot : Additive (F_Q d) ⧸ (d.constantUnits_Q).toAddSubgroup

noncomputable instance instAddCommGroupFQModConst (d : PrimeData) :
    AddCommGroup (F_Q_mod_const d) :=
  let _ : Zero (F_Q_mod_const d) := ⟨⟨0⟩⟩
  let _ : Add (F_Q_mod_const d) := ⟨fun a b ↦ ⟨a.1 + b.1⟩⟩
  let _ : Neg (F_Q_mod_const d) := ⟨fun a ↦ ⟨-a.1⟩⟩
  let _ : Sub (F_Q_mod_const d) := ⟨fun a b ↦ ⟨a.1 - b.1⟩⟩
  let _ : SMul ℕ (F_Q_mod_const d) := ⟨fun n a ↦ ⟨n • a.1⟩⟩
  let _ : SMul ℤ (F_Q_mod_const d) := ⟨fun z a ↦ ⟨z • a.1⟩⟩
  Function.Injective.addCommGroup F_Q_mod_const.toQuot (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Quotient projection `F^∞(p) → F^∞(p) / ℂˣ`. -/
noncomputable def mkInftyModConst (d : PrimeData) (u : F_infty d) : F_infty_mod_const d :=
  ⟨QuotientAddGroup.mk (s := (d.constantUnits_infty).toAddSubgroup) (Additive.ofMul u)⟩

theorem mkInftyModConst_surjective (d : PrimeData) : Function.Surjective d.mkInftyModConst :=
  fun ⟨q⟩ ↦ QuotientAddGroup.induction_on q fun u ↦ ⟨Additive.toMul u, rfl⟩

theorem mkInftyModConst_eq_zero_iff (d : PrimeData) (u : F_infty d) :
    d.mkInftyModConst u = 0 ↔ u ∈ d.constantUnits_infty := by
  refine Iff.trans ⟨congrArg F_infty_mod_const.toQuot, fun h ↦ ?_⟩
    (QuotientAddGroup.eq_zero_iff (Additive.ofMul u))
  exact congrArg F_infty_mod_const.ofQuot h

theorem mkInftyModConst_mul (d : PrimeData) (u v : F_infty d) :
    d.mkInftyModConst (u * v) = d.mkInftyModConst u + d.mkInftyModConst v := by rfl

theorem mkInftyModConst_zpow (d : PrimeData) (u : F_infty d) (k : ℤ) :
    d.mkInftyModConst (u ^ k) = k • d.mkInftyModConst u := by rfl

/-- Quotient projection `F^ℚ(p) → F^ℚ(p) / ℂˣ`. -/
noncomputable def mkQModConst (d : PrimeData) (u : F_Q d) : F_Q_mod_const d :=
  ⟨QuotientAddGroup.mk (s := (d.constantUnits_Q).toAddSubgroup) (Additive.ofMul u)⟩

theorem mkQModConst_surjective (d : PrimeData) : Function.Surjective d.mkQModConst :=
  fun ⟨q⟩ ↦ QuotientAddGroup.induction_on q fun u ↦ ⟨Additive.toMul u, rfl⟩

theorem mkQModConst_eq_zero_iff (d : PrimeData) (u : F_Q d) :
    d.mkQModConst u = 0 ↔ u ∈ d.constantUnits_Q := by
  refine Iff.trans ⟨congrArg F_Q_mod_const.toQuot, fun h ↦ ?_⟩
    (QuotientAddGroup.eq_zero_iff (Additive.ofMul u))
  exact congrArg F_Q_mod_const.ofQuot h

theorem mkQModConst_mul (d : PrimeData) (u v : F_Q d) :
    d.mkQModConst (u * v) = d.mkQModConst u + d.mkQModConst v := by rfl

theorem mkQModConst_zpow (d : PrimeData) (u : F_Q d) (k : ℤ) :
    d.mkQModConst (u ^ k) = k • d.mkQModConst u := by rfl

theorem mkInftyModConst_prod {ι : Type*} (d : PrimeData) (s : Finset ι) (u : ι → F_infty d)
    (v : ι → ℤ) :
    d.mkInftyModConst (∏ j ∈ s, u j ^ v j) = ∑ j ∈ s, v j • d.mkInftyModConst (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (d.mkInftyModConst_eq_zero_iff 1).mpr (Subgroup.one_mem _)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, d.mkInftyModConst_mul,
      d.mkInftyModConst_zpow, ih]

theorem mkQModConst_prod {ι : Type*} (d : PrimeData) (s : Finset ι) (u : ι → F_Q d)
    (v : ι → ℤ) :
    d.mkQModConst (∏ j ∈ s, u j ^ v j) = ∑ j ∈ s, v j • d.mkQModConst (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (d.mkQModConst_eq_zero_iff 1).mpr (Subgroup.one_mem _)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, d.mkQModConst_mul, d.mkQModConst_zpow, ih]

/-- Principal cuspidal divisors supported on `P_0, ..., P_{n-1}`, equal to
`(principalDiv_c d).comap (Div_c_infty d).subtype` (`main.tex:960`). -/
noncomputable def principalDiv_c_infty (d : PrimeData) : AddSubgroup (Div_c_infty d) :=
  (principalDiv_c d).comap (Div_c_infty d).subtype

theorem mem_principalDiv_c_infty_iff (d : PrimeData) {D : Div_c_infty d} :
    D ∈ d.principalDiv_c_infty ↔
      ∃ u : F_infty d,
        ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul u.1) = D.1 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨x.toMul, by rw [mem_F_infty, show Additive.ofMul x.toMul = x from rfl, hx]; exact D.2⟩,
      hx⟩
  · rintro ⟨u, hu⟩
    exact ⟨Additive.ofMul u.1, hu⟩

/-- Principal Galois-fixed cuspidal divisors, equal to
`(principalDiv_c d).comap (Div_c_Q d).subtype` (`main.tex:962`). -/
noncomputable def principalDiv_c_Q (d : PrimeData) : AddSubgroup (Div_c_Q d) :=
  (principalDiv_c d).comap (Div_c_Q d).subtype

theorem mem_principalDiv_c_Q_iff (d : PrimeData) {D : Div_c_Q d} :
    D ∈ d.principalDiv_c_Q ↔
      ∃ u : F_Q d,
        ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul u.1) = D.1 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨x.toMul, by rw [mem_F_Q, show Additive.ofMul x.toMul = x from rfl, hx]; exact D.2⟩,
      hx⟩
  · rintro ⟨u, hu⟩
    exact ⟨Additive.ofMul u.1, hu⟩

/-- The infinity-cuspidal quotient `C_1^∞(p)` (`main.tex:960`). -/
abbrev C_1_infty (d : PrimeData) : Type := Div_c_infty d ⧸ d.principalDiv_c_infty

/-- The `ℚ`-rational cuspidal divisor quotient `C_1^ℚ(p)` (`main.tex:962`). -/
abbrev C_1_Q (d : PrimeData) : Type := Div_c_Q d ⧸ d.principalDiv_c_Q

/-- Canonical injective homomorphism `C_1^∞(p) →+ C_1^ℚ(p)` (`main.tex:966`). -/
noncomputable def C_1_infty_to_C_1_Q (d : PrimeData) : C_1_infty d →+ C_1_Q d :=
  QuotientAddGroup.lift d.principalDiv_c_infty
    ((QuotientAddGroup.mk' d.principalDiv_c_Q).comp
      (AddSubgroup.inclusion d.Div_c_infty_le_Div_c_Q))
    fun _ hD ↦ (QuotientAddGroup.eq_zero_iff _).mpr hD

@[simp]
theorem C_1_infty_to_C_1_Q_mk (d : PrimeData) (D : Div_c_infty d) :
    d.C_1_infty_to_C_1_Q (QuotientAddGroup.mk D) =
      QuotientAddGroup.mk ⟨D.1, d.Div_c_infty_le_Div_c_Q D.2⟩ := by rfl

theorem C_1_infty_to_C_1_Q_injective (d : PrimeData) :
    Function.Injective d.C_1_infty_to_C_1_Q := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    exact (QuotientAddGroup.eq_zero_iff (N := d.principalDiv_c_infty) D).mpr
      ((QuotientAddGroup.eq_zero_iff (N := d.principalDiv_c_Q) _).mp hx)

/-- Canonical injective homomorphism `C_1^ℚ(p) →+ C_1(p)` (`main.tex:966`). -/
noncomputable def C_1_Q_to_C_1 (d : PrimeData) : C_1_Q d →+ C_1 d :=
  QuotientAddGroup.lift d.principalDiv_c_Q
    ((QuotientAddGroup.mk' (principalDiv_c d)).comp (Div_c_Q d).subtype)
    fun _ hD ↦ (QuotientAddGroup.eq_zero_iff _).mpr hD

@[simp]
theorem C_1_Q_to_C_1_mk (d : PrimeData) (D : Div_c_Q d) :
    d.C_1_Q_to_C_1 (QuotientAddGroup.mk D) = QuotientAddGroup.mk D.1 := by rfl

theorem C_1_Q_to_C_1_injective (d : PrimeData) : Function.Injective d.C_1_Q_to_C_1 := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    exact (QuotientAddGroup.eq_zero_iff (N := d.principalDiv_c_Q) D).mpr
      ((QuotientAddGroup.eq_zero_iff (N := principalDiv_c d) _).mp hx)

/-! ### 2. Proof of Theorem `\ref{basis2}` (`main.tex:973-1002`) -/

/-- `E`-exponent vector of `I_k` (`1 ≤ k ≤ n - 1`, indexed by `Fin (d.n - 1)`, `main.tex:976-978`).
-/
def unitIe (d : PrimeData) (k : Fin (d.n - 1)) : Fin d.n → ℤ :=
  if hk : (k : ℕ) < d.n - 2 then
    d.singleZ ⟨k.1, by omega⟩ 1 + d.singleZ ⟨k.1 + 1, by omega⟩ (-d.γ ^ 2 - 1) +
      d.singleZ ⟨k.1 + 2, by omega⟩ (d.γ ^ 2)
  else
    d.singleZ ⟨d.n - 2, by have := d.two_le_n; omega⟩ d.p + d.singleZ d.lastIdx (-d.p)

theorem unitI_eq_prod (d : PrimeData) (k : Fin (d.n - 1)) (τ : ℍ) :
    d.unitI k τ =
      ∏ j : Fin d.n, d.siegelE j τ ^ d.unitIe k j * d.siegelF j τ ^ (0 : Fin d.n → ℤ) j := by
  simp only [Pi.zero_apply, zpow_zero, mul_one]
  by_cases hk : (k : ℕ) < d.n - 2
  · rw [d.unitI_of_lt hk]
    simp only [unitIe, hk, ↓reduceDIte, Pi.add_apply, prod_siegelE_add, prod_siegelE_singleZ,
      zpow_one]
  · have hkeq : k = ⟨d.n - 2, by have := d.two_le_n; omega⟩ :=
      Fin.ext (by dsimp; have := k.isLt; have := d.two_le_n; omega)
    have hnot : ¬ (⟨d.n - 2, by have := d.two_le_n; omega⟩ : Fin (d.n - 1)).1 < d.n - 2 := by simp
    rw [hkeq, d.unitI_last, mul_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg]
    simp only [unitIe, hnot, ↓reduceDIte, Pi.add_apply, prod_siegelE_add, prod_siegelE_singleZ]

theorem sum_unitIe (d : PrimeData) (k : Fin (d.n - 1)) :
    ∑ j : Fin d.n, d.unitIe k j = 0 := by
  by_cases hk : (k : ℕ) < d.n - 2 <;> simp [unitIe, hk, Finset.sum_add_distrib]

theorem unitI_X1Congruences (d : PrimeData) (k : Fin (d.n - 1)) :
    d.X1Congruences (d.unitIe k) 0 := by
  rw [d.X1Congruences_def]
  by_cases hk : (k : ℕ) < d.n - 2
  · have hαγ : (d.α : ZMod d.p) * (d.γ : ZMod d.p) = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr d.alpha_mul_gamma_modEq
    refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_, by simp, ?_⟩
    · simp only [unitIe, hk, ↓reduceDIte, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        sum_singleZ_mul_int, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_neg,
        Int.cast_pow, one_mul]
      calc (d.α : ZMod d.p) ^ (2 * k.1) +
            (-((d.γ : ZMod d.p) ^ 2) - 1) * (d.α : ZMod d.p) ^ (2 * (k.1 + 1)) +
            (d.γ : ZMod d.p) ^ 2 * (d.α : ZMod d.p) ^ (2 * (k.1 + 2))
          = (d.α : ZMod d.p) ^ (2 * k.1) *
              (1 - ((d.α : ZMod d.p) * d.γ) ^ 2 - (d.α : ZMod d.p) ^ 2 +
                ((d.α : ZMod d.p) * d.γ) ^ 2 * (d.α : ZMod d.p) ^ 2) := by
            simp only [mul_add, pow_add]; ring
        _ = 0 := by rw [hαγ]; ring
    · simp [unitIe, hk, ← Finset.mul_sum, Finset.sum_add_distrib]
  · refine ⟨?_, by simp, ?_⟩
    · simp only [unitIe, hk, ↓reduceDIte, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        sum_singleZ_mul_int]
      exact dvd_add (dvd_mul_of_dvd_left dvd_rfl _) (dvd_mul_of_dvd_left (dvd_neg.mpr dvd_rfl) _)
    · simp [unitIe, hk, ← Finset.mul_sum, Finset.sum_add_distrib]

/-- Every `I_k` (`1 ≤ k ≤ n - 1`) is a modular unit for `Γ₁(p)`. -/
theorem isModularUnit_unitI (d : PrimeData) (k : Fin (d.n - 1)) :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) (d.unitI k) :=
  d.isModularUnit_of_eq_ef (d.unitI_X1Congruences k) (d.unitI_eq_prod k)

/-- The modular unit `I_k` viewed in `F_p d` and in `F_infty d`. -/
noncomputable def unitI_mem (d : PrimeData) (k : Fin (d.n - 1)) : F_p d :=
  d.modularUnitOfEq (d.isModularUnit_unitI k)

theorem unitI_mem_apply (d : PrimeData) (k : Fin (d.n - 1)) (τ : ℍ) :
    (((d.unitI_mem k : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (ofQuotient (Quotient.mk _ τ))) = (d.unitI k τ : OnePoint ℂ) :=
  d.modularUnitOfEq_apply (d.isModularUnit_unitI k) τ

theorem coeff_div_unitI_Q (d : PrimeData) (k : Fin (d.n - 1)) (r : Fin d.n) :
    WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.unitI_mem k)) : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointQ r) = 0 := by
  apply Rat.intCast_injective
  rw [(d.ordsvansX1 (d.unitIe k) 0 (d.unitI_mem k) fun τ ↦ by
    rw [d.unitI_mem_apply, d.unitI_eq_prod]).2 r]
  by_cases hk : (k : ℕ) < d.n - 2 <;>
    simp [unitIe, hk, Finset.sum_add_distrib, ← Finset.sum_div]

theorem unitI_mem_F_infty (d : PrimeData) (k : Fin (d.n - 1)) : d.unitI_mem k ∈ F_infty d :=
  (mem_F_infty d).mpr (d.mem_Div_c_infty_iff_coeff_Q_eq_zero.mpr (d.coeff_div_unitI_Q k))

/-- `I_{k+1}` packaged as an element of `F_infty d` (`main.tex:995`). -/
noncomputable def unitI_infty (d : PrimeData) (k : Fin (d.n - 1)) : F_infty d :=
  ⟨d.unitI_mem k, d.unitI_mem_F_infty k⟩

theorem coe_prod_unitI_infty (d : PrimeData) (v : Fin (d.n - 1) → ℤ) :
    ((∏ k : Fin (d.n - 1), d.unitI_infty k ^ v k : F_infty d) : F_p d) =
      ∏ k : Fin (d.n - 1), d.unitI_mem k ^ v k := by
  simp [unitI_infty]

theorem coeff_div_unitI_P (d : PrimeData) (k : Fin (d.n - 1)) (r : Fin d.n) :
    (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.unitI_mem k)) : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointP r) : ℚ) =
      if hk : (k : ℕ) < d.n - 2 then
        d.bernA (r + ⟨k.1, by omega⟩) + (-(d.γ : ℚ) ^ 2 - 1) * d.bernA (r + ⟨k.1 + 1, by omega⟩) +
          (d.γ : ℚ) ^ 2 * d.bernA (r + ⟨k.1 + 2, by omega⟩)
      else
        (d.p : ℚ) * (d.bernA (r + ⟨d.n - 2, by have := d.two_le_n; omega⟩) -
          d.bernA (r + d.lastIdx)) := by
  rw [(d.ordsvansX1 (d.unitIe k) 0 (d.unitI_mem k) fun τ ↦ by
    rw [d.unitI_mem_apply, d.unitI_eq_prod]).1 r]
  by_cases hk : (k : ℕ) < d.n - 2
  · simp [unitIe, hk, Finset.sum_add_distrib, add_mul]
  · simp [unitIe, hk, Finset.sum_add_distrib, add_mul]; ring

private lemma unitIe_of_lt_idx (d : PrimeData) (k : Fin (d.n - 1)) (j : Fin d.n)
    (hj : j.1 < k.1) : d.unitIe k j = 0 := by
  by_cases hk : (k : ℕ) < d.n - 2
  · have h1 : j ≠ ⟨k.1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have h2 : j ≠ ⟨k.1 + 1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have h3 : j ≠ ⟨k.1 + 2, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    simp [unitIe, hk, h1, h2, h3]
  · have hk_eq : k.1 = d.n - 2 := by have := k.isLt; omega
    have h1 : j ≠ ⟨d.n - 2, by have := d.two_le_n; omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2 : j ≠ d.lastIdx := fun h ↦ by
      have := congrArg Fin.val h; rw [val_lastIdx] at this; omega
    simp [unitIe, hk, h1, h2]

private lemma unitIe_diag_lt (d : PrimeData) {k : Fin (d.n - 1)} (hk : k.1 < d.n - 2) :
    d.unitIe k ⟨k.1, by omega⟩ = 1 := by
  have h2 : (⟨k.1, by omega⟩ : Fin d.n) ≠ ⟨k.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have h3 : (⟨k.1, by omega⟩ : Fin d.n) ≠ ⟨k.1 + 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [unitIe, hk, h2, h3]

private lemma unitIe_diag_last (d : PrimeData) :
    d.unitIe ⟨d.n - 2, by have := d.two_le_n; omega⟩
      ⟨d.n - 2, by have := d.two_le_n; omega⟩ = (d.p : ℤ) := by
  have hne : (⟨d.n - 2, by have := d.two_le_n; omega⟩ : Fin d.n) ≠ d.lastIdx := fun h ↦ by
    have := congrArg Fin.val h; rw [val_lastIdx] at this; dsimp at this
    have := d.two_le_n; omega
  simp [unitIe, hne]

/-- Every `e : Fin d.n → ℤ` satisfying `p ∣ ∑ e_i α^{2i}` and `∑ e_i = 0` is a unique `ℤ`-linear
combination of `unitIe` (`main.tex:973-1002`, proved natively without external preprints). -/
theorem existsUnique_unitIe_comb (d : PrimeData) {e : Fin d.n → ℤ}
    (hp_dvd : (d.p : ℤ) ∣ ∑ i : Fin d.n, e i * d.α ^ (2 * (i : ℕ)))
    (hsum : ∑ i : Fin d.n, e i = 0) :
    ∃! v : Fin (d.n - 1) → ℤ, e = ∑ k : Fin (d.n - 1), v k • d.unitIe k := by
  have hinj : ∀ v w : Fin (d.n - 1) → ℤ,
      (∑ k : Fin (d.n - 1), v k • d.unitIe k) = (∑ k : Fin (d.n - 1), w k • d.unitIe k) →
      v = w := by
    intro v w hvw
    let u := v - w
    have hu0 : ∑ k : Fin (d.n - 1), u k • d.unitIe k = 0 := by
      dsimp only [u]; simp_rw [Pi.sub_apply, sub_zsmul]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hvw, add_neg_cancel]
    have hall : ∀ m : ℕ, (hm : m < d.n - 1) → u ⟨m, hm⟩ = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        have heval := congrFun hu0 ⟨m, by omega⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
        rw [Finset.sum_eq_single ⟨m, hm⟩] at heval
        · by_cases hlt : m < d.n - 2
          · rw [d.unitIe_diag_lt hlt, mul_one] at heval; exact heval
          · have hmeq : (⟨m, hm⟩ : Fin (d.n - 1)) = ⟨d.n - 2, by have := d.two_le_n; omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hmeq' : (⟨m, by omega⟩ : Fin d.n) = ⟨d.n - 2, by have := d.two_le_n; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hmeq, hmeq', d.unitIe_diag_last] at heval
            exact hmeq ▸ (mul_eq_zero.mp heval).resolve_right (by exact_mod_cast d.hp.ne_zero)
        · intro k _ hk_ne
          rcases lt_trichotomy k.1 m with hlt | heq | hgt
          · rw [ih k.1 hlt k.isLt, zero_mul]
          · exact absurd (Fin.ext heq) hk_ne
          · rw [d.unitIe_of_lt_idx k ⟨m, by omega⟩ hgt, mul_zero]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
    ext k; exact sub_eq_zero.mp (hall k.1 k.isLt)
  have helim : ∀ m ≤ d.n - 2, ∃ v : Fin (d.n - 1) → ℤ,
      ∀ j : Fin d.n, j.1 < m → (e - ∑ k : Fin (d.n - 1), v k • d.unitIe k) j = 0 := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm_le
      obtain ⟨v, hv⟩ := ih (by omega)
      let r := e - ∑ k : Fin (d.n - 1), v k • d.unitIe k
      let km : Fin (d.n - 1) := ⟨m, by omega⟩
      let c : ℤ := r ⟨m, by omega⟩
      refine ⟨v + Pi.single (M := fun _ ↦ ℤ) km c, fun j hj ↦ ?_⟩
      have hsub : e - ∑ k : Fin (d.n - 1), (v + Pi.single (M := fun _ ↦ ℤ) km c) k • d.unitIe k =
          r - c • d.unitIe km := by
        simp only [r, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
        have hsingle : (∑ k : Fin (d.n - 1), (Pi.single (M := fun _ ↦ ℤ) km c) k • d.unitIe k) =
            c • d.unitIe km := by
          rw [Finset.sum_eq_single km (fun k _ hne ↦ by simp [Pi.single_eq_of_ne hne])
            (fun hm' ↦ absurd (Finset.mem_univ km) hm')]
          simp
        rw [hsingle, sub_sub]
      rw [hsub]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · change (e - ∑ k : Fin (d.n - 1), v k • d.unitIe k) j - c * d.unitIe km j = 0
        rw [hv j hlt, d.unitIe_of_lt_idx km j hlt, mul_zero, sub_zero]
      · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext heq
        rw [hj_eq]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [d.unitIe_diag_lt (show km.1 < d.n - 2 by dsimp [km]; omega), mul_one]
        exact sub_self c
  obtain ⟨v₀, hv₀⟩ := helim (d.n - 2) le_rfl
  let r := e - ∑ k : Fin (d.n - 1), v₀ k • d.unitIe k
  have hr_sum : ∑ i : Fin d.n, r i = 0 := by
    simp only [r, Pi.sub_apply, Finset.sum_sub_distrib, hsum, zero_sub, neg_eq_zero]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, d.sum_unitIe, mul_zero, Finset.sum_const_zero]
  have hr_dvd : (d.p : ℤ) ∣ ∑ i : Fin d.n, r i * d.α ^ (2 * (i : ℕ)) := by
    have hcomb_dvd : (d.p : ℤ) ∣ ∑ i : Fin d.n,
        (∑ k : Fin (d.n - 1), v₀ k • d.unitIe k) i * d.α ^ (2 * (i : ℕ)) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.dvd_sum fun k _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact ((d.X1Congruences_def _ _).mp (d.unitI_X1Congruences k)).1.mul_left (v₀ k)
    have hdiff : (∑ i : Fin d.n, r i * d.α ^ (2 * (i : ℕ))) =
        (∑ i : Fin d.n, e i * d.α ^ (2 * (i : ℕ))) -
          ∑ i : Fin d.n, (∑ k : Fin (d.n - 1), v₀ k • d.unitIe k) i * d.α ^ (2 * (i : ℕ)) := by
      simp only [r, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hdiff]
    exact dvd_sub hp_dvd hcomb_dvd
  let idxPrev : Fin d.n := ⟨d.n - 2, by have := d.two_le_n; omega⟩
  have hprev_ne_last : idxPrev ≠ d.lastIdx := fun h ↦ by
    have := congrArg Fin.val h; rw [val_lastIdx] at this; dsimp [idxPrev] at this
    have := d.two_le_n; omega
  have hsupp : ∀ i : Fin d.n, i ≠ idxPrev → i ≠ d.lastIdx → r i = 0 := by
    intro i hi1 hi2
    have hlt : i.1 < d.n - 2 := by
      have : i.1 ≠ d.n - 2 := fun h ↦ hi1 (Fin.ext h)
      have : i.1 ≠ d.n - 1 := fun h ↦ hi2 (Fin.ext (by rw [val_lastIdx]; exact h))
      have := i.isLt; omega
    exact hv₀ i hlt
  have hr_last : r d.lastIdx = -r idxPrev := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxPrev),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hprev_ne_last.symm, Finset.mem_univ _⟩),
      Finset.sum_eq_zero fun i hi ↦ hsupp i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        (Finset.mem_erase.mp hi).1] at hr_sum
    linarith
  have hp_rprev : (d.p : ℤ) ∣ r idxPrev := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxPrev),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hprev_ne_last.symm, Finset.mem_univ _⟩),
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hsupp i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1,
          zero_mul]] at hr_dvd
    rw [add_zero, hr_last, val_lastIdx] at hr_dvd
    have hz : ((r idxPrev : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * (d.n - 2)) *
        (1 - (d.α : ZMod d.p) ^ 2)) = 0 := by
      have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d.p).mpr hr_dvd
      have hexp : 2 * (d.n - 1) = 2 * (d.n - 2) + 2 := by have := d.two_le_n; omega
      dsimp [idxPrev] at hz0 ⊢
      push_cast at hz0
      rw [hexp, pow_add] at hz0
      linear_combination hz0
    have hpow_ne : (d.α : ZMod d.p) ^ (2 * (d.n - 2)) ≠ 0 :=
      pow_ne_zero _ d.alpha_zmod_ne_zero
    have h1_ne : 1 - (d.α : ZMod d.p) ^ 2 ≠ 0 := fun h0 ↦ by
      have heq : (d.α : ZMod d.p) ^ 2 = (d.α : ZMod d.p) ^ 0 := by
        rw [pow_zero]; exact (sub_eq_zero.mp h0).symm
      have := d.hα.injOn_pow (Finset.mem_range.mpr (by have := d.hp5; omega))
        (Finset.mem_range.mpr (by have := d.hp5; omega)) heq
      omega
    have hr0 : (r idxPrev : ZMod d.p) = 0 := by
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right h1_ne) with h | h
      · exact h
      · exact absurd h hpow_ne
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr0
  obtain ⟨q, hq⟩ := hp_rprev
  let kLast : Fin (d.n - 1) := ⟨d.n - 2, by have := d.two_le_n; omega⟩
  have hr_eq : r = q • d.unitIe kLast := by
    ext i
    by_cases hi1 : i = idxPrev
    · subst hi1
      simp [kLast, unitIe, idxPrev, hprev_ne_last, hq, mul_comm]
    · by_cases hi2 : i = d.lastIdx
      · subst hi2
        simp [kLast, unitIe, idxPrev, Ne.symm hprev_ne_last, hr_last, hq, mul_comm]
      · rw [hsupp i hi1 hi2]
        simp [kLast, unitIe, idxPrev, hi1, hi2]
  let v := v₀ + Pi.single (M := fun _ ↦ ℤ) kLast q
  have hv_eq : e = ∑ k : Fin (d.n - 1), v k • d.unitIe k := by
    simp only [v, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
    have hsingle : (∑ k : Fin (d.n - 1), (Pi.single (M := fun _ ↦ ℤ) kLast q) k • d.unitIe k) =
        q • d.unitIe kLast := by
      rw [Finset.sum_eq_single kLast (fun k _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun hm' ↦ absurd (Finset.mem_univ kLast) hm')]
      simp
    rw [hsingle, ← hr_eq]
    dsimp [r]; abel
  exact ⟨v, hv_eq, fun w hw ↦ hinj w v (hw.symm.trans hv_eq)⟩

/-- Every modular unit `u : F_infty d` is a constant times `∏ i, E_i^{e_i}` with integer exponents
`e` satisfying `p ∣ ∑ e_i α^{2i}` and `∑ e_i = 0` (`main.tex:1370-1379`, integer case). -/
theorem exists_e_eq_of_mem_F_infty (d : PrimeData) (u : F_infty d) :
    ∃ (c : ℂˣ) (e : Fin d.n → ℤ) (h : d.X1Congruences e 0),
      (∑ i : Fin d.n, e i = 0) ∧ u.1 = d.constantUnit c * d.modularUnitOfX1Congruences h := by
  obtain ⟨c, e, f, hcong, hf0, hu_eq⟩ := d.exists_ef_eq_of_mem_F_p u.1
  have hQ0 (i : Fin d.n) :
      WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul (d.modularUnitOfX1Congruences hcong)) : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointQ i) = 0 := by
    have huQ := d.mem_Div_c_infty_iff_coeff_Q_eq_zero.mp ((mem_F_infty d).mp u.2) i
    have hdiv_u : ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul u.1) =
        ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul (d.modularUnitOfX1Congruences hcong)) := by
      rw [hu_eq, d.div_mul_F_p]
      have hc0 : ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul (d.constantUnit c)) = 0 :=
        AddMonoidHom.mem_ker.mp
          ((ModularForm.ker_modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)).symm ▸
            d.constantUnit_mem_constantUnits c)
      rw [hc0, zero_add]
    rwa [← hdiv_u]
  obtain ⟨_, hordQ⟩ := d.ordsvansX1 e f (d.modularUnitOfX1Congruences hcong)
    (d.modularUnitOfX1Congruences_apply hcong)
  have hMf : d.matM *ᵥ (fun j ↦ (f j : ℚ)) =
      d.matM *ᵥ (fun _ ↦ (∑ j : Fin d.n, (e j : ℚ)) / (d.n : ℚ)) := by
    ext i
    have hi := hordQ i
    rw [hQ0 i, Int.cast_zero] at hi
    simp only [mulVec, dotProduct, matM_apply]
    have h1 : ∑ j : Fin d.n, d.bernA (i + j) * (f j : ℚ) = -(∑ j : Fin d.n, (e j : ℚ) / 12) := by
      have : ∑ j : Fin d.n, d.bernA (i + j) * (f j : ℚ) =
          ∑ j : Fin d.n, (f j : ℚ) * d.bernA (i + j) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith [hi]
    have h2 : ∑ j : Fin d.n, d.bernA (i + j) * ((∑ k : Fin d.n, (e k : ℚ)) / (d.n : ℚ)) =
        -(∑ k : Fin d.n, (e k : ℚ) / 12) := by
      rw [← Finset.sum_mul,
        Fintype.sum_equiv (Equiv.addLeft i) (fun j ↦ d.bernA (i + j)) d.bernA fun _ ↦ rfl,
        d.sum_bernA, ← Finset.sum_div]
      have hn0 : (d.n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.n_pos.ne'
      field_simp [hn0]
    exact h1.trans h2.symm
  have hinv := congrArg (d.matM⁻¹ *ᵥ ·) hMf
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul d.matM d.det_matM_ne_zero.isUnit,
    one_mulVec, one_mulVec] at hinv
  have hf0_rat : ((f 0 : ℤ) : ℚ) = (∑ j : Fin d.n, (e j : ℚ)) / (d.n : ℚ) := congrFun hinv 0
  rw [hf0, Int.cast_zero] at hf0_rat
  have hn0 : (d.n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.n_pos.ne'
  have hsum_q : ∑ j : Fin d.n, (e j : ℚ) = 0 :=
    (div_eq_zero_iff.mp hf0_rat.symm).resolve_right hn0
  have hsum_e : ∑ j : Fin d.n, e j = 0 := by exact_mod_cast hsum_q
  have hf_eq0 : f = 0 := by
    ext j; have hj := congrFun hinv j; rw [hsum_q, zero_div] at hj; exact_mod_cast hj
  subst hf_eq0
  exact ⟨c, e, hcong, hsum_e, hu_eq⟩

/-- `ℤ`-linear combination map `(Fin (d.n - 1) → ℤ) →ₗ[ℤ] F_infty_mod_const d`. -/
noncomputable def unitIModConstMap (d : PrimeData) :
    (Fin (d.n - 1) → ℤ) →ₗ[ℤ] F_infty_mod_const d where
  toFun v := ∑ k : Fin (d.n - 1), v k • d.mkInftyModConst (d.unitI_infty k)
  map_add' v w := by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zsmul, Finset.smul_sum]

private lemma unitI_prod_apply_ef (d : PrimeData) (v : Fin (d.n - 1) → ℤ) (τ : ℍ) :
    ((((∏ k : Fin (d.n - 1), d.unitI_mem k ^ v k : F_p d) :
        (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (ofQuotient (Quotient.mk _ τ))) =
      ((∏ i : Fin d.n,
        d.siegelE i τ ^ (∑ k : Fin (d.n - 1), v k * d.unitIe k i) *
          d.siegelF i τ ^ (0 : Fin d.n → ℤ) i : ℂ) : OnePoint ℂ) := by
  rw [d.F_p_prod_apply Finset.univ (fun k ↦ d.unitI_mem k ^ v k) (fun k ↦ d.unitI k τ ^ v k)
      fun k _ ↦ d.F_p_zpow_apply (v k) (d.unitI_mem_apply k τ)]
  congr 1
  have hterm (k : Fin (d.n - 1)) : d.unitI k τ ^ v k =
      ∏ i : Fin d.n, d.siegelE i τ ^ (v k * d.unitIe k i) := by
    rw [d.unitI_eq_prod k τ]
    simp only [Pi.zero_apply, zpow_zero, mul_one]
    have hpow : ∀ s : Finset (Fin d.n),
        (∏ i ∈ s, d.siegelE i τ ^ d.unitIe k i) ^ v k =
          ∏ i ∈ s, d.siegelE i τ ^ (v k * d.unitIe k i) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_zpow, ih, ← _root_.zpow_mul,
          mul_comm _ (v k)]
    exact hpow Finset.univ
  simp_rw [hterm, Pi.zero_apply, zpow_zero, mul_one]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (d.siegelE_ne_zero i τ).isUnit]

theorem bijective_unitIModConstMap (d : PrimeData) :
    Function.Bijective d.unitIModConstMap := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    let P : F_infty d := ∏ k : Fin (d.n - 1), d.unitI_infty k ^ v k
    have hmk : d.mkInftyModConst P = d.unitIModConstMap v :=
      d.mkInftyModConst_prod Finset.univ d.unitI_infty v
    have hconst : P.1 ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p) :=
      (d.mkInftyModConst_eq_zero_iff P).mp (hmk.trans hv)
    have hdiv0 : ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul P.1) = 0 :=
      AddMonoidHom.mem_ker.mp
        ((ModularForm.ker_modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)).symm ▸ hconst)
    have hP_val : P.1 = ∏ k : Fin (d.n - 1), d.unitI_mem k ^ v k := d.coe_prod_unitI_infty v
    let e : Fin d.n → ℤ := fun i ↦ ∑ k : Fin (d.n - 1), v k * d.unitIe k i
    obtain ⟨hordP, _⟩ := d.ordsvansX1 e 0 P.1 fun τ ↦ by
      rw [hP_val]; exact d.unitI_prod_apply_ef v τ
    have hMe : d.matM *ᵥ (fun j ↦ (e j : ℚ)) = 0 := by
      ext i
      have hi := hordP i
      rw [hdiv0] at hi
      simp only [AddSubgroup.coe_zero, WeilDivisor.coeff_zero, Int.cast_zero, Pi.zero_apply,
        zero_div, Finset.sum_const_zero, add_zero] at hi
      simp only [mulVec, dotProduct, matM_apply, Pi.zero_apply]
      have hcomm : ∑ j : Fin d.n, d.bernA (i + j) * (e j : ℚ) =
          ∑ j : Fin d.n, (e j : ℚ) * d.bernA (i + j) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      exact hcomm.trans hi.symm
    have he0_q : (fun j ↦ (e j : ℚ)) = 0 := by
      have := congrArg (d.matM⁻¹ *ᵥ ·) hMe
      rwa [mulVec_mulVec, Matrix.nonsing_inv_mul d.matM d.det_matM_ne_zero.isUnit, one_mulVec,
        mulVec_zero] at this
    have he0 : e = 0 := funext fun j ↦ by simpa using congrFun he0_q j
    have he_eq : (0 : Fin d.n → ℤ) = ∑ k : Fin (d.n - 1), v k • d.unitIe k := by
      ext i; simpa [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun he0 i).symm
    obtain ⟨_, _, hunique⟩ := d.existsUnique_unitIe_comb (e := 0) (by simp) (by simp)
    exact (hunique v he_eq).trans (hunique 0 (by simp)).symm
  · intro x
    obtain ⟨u, rfl⟩ := d.mkInftyModConst_surjective x
    obtain ⟨c, e, hcong, hsum, hu_eq⟩ := d.exists_e_eq_of_mem_F_infty u
    obtain ⟨v, hv, -⟩ := d.existsUnique_unitIe_comb ((d.X1Congruences_def _ _).mp hcong).1 hsum
    refine ⟨v, ?_⟩
    let P : F_infty d := ∏ k : Fin (d.n - 1), d.unitI_infty k ^ v k
    have hmk : d.unitIModConstMap v = d.mkInftyModConst P :=
      (d.mkInftyModConst_prod Finset.univ d.unitI_infty v).symm
    rw [hmk]
    have hP_eq : d.modularUnitOfX1Congruences hcong = P.1 := by
      refine d.F_p_ext_of_forall_tau fun τ ↦ ?_
      have hP_val : P.1 = ∏ k : Fin (d.n - 1), d.unitI_mem k ^ v k := d.coe_prod_unitI_infty v
      rw [d.modularUnitOfX1Congruences_apply hcong τ, hP_val, d.unitI_prod_apply_ef v τ]
      congr 2; ext i; simp [hv, Finset.sum_apply]
    have hdiff : u * P⁻¹ ∈ d.constantUnits_infty := by
      change (u * P⁻¹).1 ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p)
      rw [Subgroup.coe_mul, Subgroup.coe_inv, hu_eq, hP_eq, mul_inv_cancel_right]
      exact d.constantUnit_mem_constantUnits c
    have h0 : d.mkInftyModConst u - d.mkInftyModConst P = 0 := by
      have hinv : d.mkInftyModConst P⁻¹ = -d.mkInftyModConst P := by
        simpa using d.mkInftyModConst_zpow P (-1)
      rw [sub_eq_add_neg, ← hinv, ← d.mkInftyModConst_mul]
      exact (d.mkInftyModConst_eq_zero_iff _).mpr hdiff
    exact (sub_eq_zero.mp h0).symm

/-- `ℤ`-linear equivalence `(Fin (d.n - 1) → ℤ) ≃ₗ[ℤ] F_infty_mod_const d` (`Theorem \ref{basis2}`,
using `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
noncomputable def unitIModConstEquiv (d : PrimeData) :
    (Fin (d.n - 1) → ℤ) ≃ₗ[ℤ] F_infty_mod_const d :=
  LinearEquiv.ofBijective d.unitIModConstMap d.bijective_unitIModConstMap

/-- **Theorem `\ref{basis2}`** (`main.tex:416-430, 973-1002`): `(I_1, ..., I_{n-1})` forms a
`ℤ`-basis of `F^∞(p) / ℂˣ` (using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
noncomputable def unitIModConstBasis (d : PrimeData) :
    Module.Basis (Fin (d.n - 1)) ℤ (F_infty_mod_const d) :=
  (Pi.basisFun ℤ (Fin (d.n - 1))).map d.unitIModConstEquiv

@[simp]
theorem unitIModConstBasis_apply (d : PrimeData) (k : Fin (d.n - 1)) :
    d.unitIModConstBasis k = d.mkInftyModConst (d.unitI_infty k) := by
  classical
  rw [unitIModConstBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change ∑ j : Fin (d.n - 1), (Pi.single (M := fun _ ↦ ℤ) k 1) j •
    d.mkInftyModConst (d.unitI_infty j) = _
  simp [Pi.single_apply]

/-- **Theorem `\ref{basis2}` (unique multiplicative decomposition in `F_infty d`)**: every
`u : F_infty d` decomposes uniquely as `constantUnit c * ∏ k, unitI_mem k ^ v k` (using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem basis2 (d : PrimeData) (u : F_infty d) :
    ∃! p : ℂˣ × (Fin (d.n - 1) → ℤ),
      u.1 = d.constantUnit p.1 * ∏ k : Fin (d.n - 1), d.unitI_mem k ^ p.2 k := by
  let v₀ := d.unitIModConstEquiv.symm (d.mkInftyModConst u)
  let P₀ : F_infty d := ∏ k : Fin (d.n - 1), d.unitI_infty k ^ v₀ k
  have hmk_prod : ∀ v : Fin (d.n - 1) → ℤ,
      d.mkInftyModConst (∏ k : Fin (d.n - 1), d.unitI_infty k ^ v k) =
        d.unitIModConstEquiv v := fun v ↦
    d.mkInftyModConst_prod Finset.univ d.unitI_infty v
  have hmem : (u * P₀⁻¹).1 ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p) := by
    refine (d.mkInftyModConst_eq_zero_iff (u * P₀⁻¹)).mp ?_
    have hinv : d.mkInftyModConst P₀⁻¹ = -d.mkInftyModConst P₀ := by
      simpa using d.mkInftyModConst_zpow P₀ (-1)
    rw [d.mkInftyModConst_mul, hinv, hmk_prod v₀, d.unitIModConstEquiv.apply_symm_apply,
      add_neg_cancel]
  obtain ⟨c₀, hc₀⟩ := d.mem_constantUnits_iff.mp hmem
  have hP₀_val : P₀.1 = ∏ k : Fin (d.n - 1), d.unitI_mem k ^ v₀ k := d.coe_prod_unitI_infty v₀
  have hu₀_eq : u.1 = d.constantUnit c₀ * ∏ k : Fin (d.n - 1), d.unitI_mem k ^ v₀ k := by
    rw [← hP₀_val, ← hc₀, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right]
  refine ⟨(c₀, v₀), hu₀_eq, ?_⟩
  rintro ⟨c, v⟩ hcv
  dsimp only at hcv
  let P : F_infty d := ∏ k : Fin (d.n - 1), d.unitI_infty k ^ v k
  have hP_val : P.1 = ∏ k : Fin (d.n - 1), d.unitI_mem k ^ v k := d.coe_prod_unitI_infty v
  have hdiff : (u * P⁻¹) ∈ d.constantUnits_infty := by
    change u.1 * P.1⁻¹ ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p)
    rw [hcv, hP_val, mul_inv_cancel_right]
    exact d.constantUnit_mem_constantUnits c
  have hv_mk : d.unitIModConstEquiv v = d.mkInftyModConst u := by
    rw [← hmk_prod v]; symm
    have hinv : d.mkInftyModConst P⁻¹ = -d.mkInftyModConst P := by
      simpa using d.mkInftyModConst_zpow P (-1)
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg, ← hinv, ← d.mkInftyModConst_mul]
    exact (d.mkInftyModConst_eq_zero_iff _).mpr hdiff
  have hv_eq : v = v₀ := by dsimp [v₀]; rw [← hv_mk, d.unitIModConstEquiv.symm_apply_apply]
  subst hv_eq
  exact Prod.ext (d.constantUnit_injective (mul_right_cancel (hcv.symm.trans hu₀_eq))) rfl

/-- **Theorem `\ref{basis2}` (pointwise form on `ℍ`)** (`main.tex:416-430`, using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem basis2_fn (d : PrimeData) {g : ℍ → ℂ}
    (hg : ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) g)
    (hinf : d.modularUnitOfEq hg ∈ F_infty d) :
    ∃! p : ℂˣ × (Fin (d.n - 1) → ℤ),
      ∀ τ : ℍ, g τ = (p.1 : ℂ) * ∏ k : Fin (d.n - 1), d.unitI k τ ^ p.2 k := by
  let u : F_infty d := ⟨d.modularUnitOfEq hg, hinf⟩
  obtain ⟨⟨c₀, v₀⟩, hu₀, hunique⟩ := d.basis2 u
  have heval : ∀ (c : ℂˣ) (v : Fin (d.n - 1) → ℤ) (τ : ℍ),
      (((d.constantUnit c * ∏ k : Fin (d.n - 1), d.unitI_mem k ^ v k : F_p d) :
          (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (ofQuotient (Quotient.mk _ τ)) =
        (((c : ℂ) * ∏ k : Fin (d.n - 1), d.unitI k τ ^ v k : ℂ) : OnePoint ℂ) := fun c v τ ↦
    d.F_p_mul_apply (d.constantUnit_apply c τ)
      (d.F_p_prod_apply Finset.univ (fun k ↦ d.unitI_mem k ^ v k) (fun k ↦ d.unitI k τ ^ v k)
        fun k _ ↦ d.F_p_zpow_apply (v k) (d.unitI_mem_apply k τ))
  refine ⟨(c₀, v₀), fun τ ↦ OnePoint.coe_injective ?_, ?_⟩
  · rw [← d.modularUnitOfEq_apply hg τ, ← heval c₀ v₀ τ]
    exact congrArg (fun w : F_p d ↦
      (((w : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (ofQuotient (Quotient.mk _ τ)))) hu₀
  · rintro ⟨c, v⟩ hcv
    refine hunique (c, v) (d.F_p_ext_of_forall_tau fun τ ↦ ?_)
    rw [d.modularUnitOfEq_apply hg τ, heval c v τ, hcv τ]

/-! ### 3. Infinity Divisor Matrix `matDivInfty` and Square Relation $h_1(p) = (h_1^\infty(p))^2$ -/

/-- The `(n - 1) × (n - 1)` integer divisor matrix of `I_1, ..., I_{n-1}` at `P_0, ..., P_{n-2}`
(`main.tex:1091`). -/
noncomputable def matDivInfty (d : PrimeData) : Matrix (Fin (d.n - 1)) (Fin (d.n - 1)) ℤ :=
  Matrix.of fun r k ↦
    WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
      (Additive.ofMul (d.unitI_mem k)) : Div_c d) : WeilDivisor (X1 d.p))
      (d.pointP ⟨r.1, by omega⟩)

private lemma ofPoint_P_sub_P_mem_Div_c (d : PrimeData) (i j : Fin d.n) :
    WeilDivisor.ofPoint (d.pointP i) - WeilDivisor.ofPoint (d.pointP j) ∈ Div_c d := by
  rw [mem_Div_c]
  refine ⟨by simp [WeilDivisor.degree_sub, WeilDivisor.degree_ofPoint], fun x hx ↦ ?_⟩
  classical
  have hx' : x ∈ (WeilDivisor.ofPoint (d.pointP i) + -WeilDivisor.ofPoint (d.pointP j)).support :=
    by simpa [sub_eq_add_neg] using Finset.mem_coe.mp hx
  rcases Finset.mem_union.mp (Finsupp.support_add hx') with h1 | h2
  · rw [WeilDivisor.support_ofPoint, Finset.mem_singleton] at h1
    rw [h1, d.pointP_def]; exact ⟨_, rfl⟩
  · rw [Finsupp.support_neg, WeilDivisor.support_ofPoint, Finset.mem_singleton] at h2
    rw [h2, d.pointP_def]; exact ⟨_, rfl⟩

private noncomputable def divCInftyInvFun (d : PrimeData) (v : Fin (d.n - 1) → ℤ) :
    Div_c_infty d :=
  ⟨⟨∑ r : Fin (d.n - 1), v r •
      (WeilDivisor.ofPoint (d.pointP ⟨r.1, by omega⟩) -
        WeilDivisor.ofPoint (d.pointP d.lastIdx)),
    AddSubgroup.sum_mem _ fun r _ ↦
      AddSubgroup.zsmul_mem _ (d.ofPoint_P_sub_P_mem_Div_c ⟨r.1, by omega⟩ d.lastIdx) _⟩,
    d.mem_Div_c_infty_iff_coeff_Q_eq_zero.mpr fun j ↦ by
      have hcoeff : ∀ s : Finset (Fin (d.n - 1)),
          WeilDivisor.coeff (∑ r ∈ s, v r •
            (WeilDivisor.ofPoint (d.pointP ⟨r.1, by omega⟩) -
              WeilDivisor.ofPoint (d.pointP d.lastIdx))) (d.pointQ j) = 0 := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert r s hr ih =>
          rw [Finset.sum_insert hr, WeilDivisor.coeff_add, ih, add_zero, WeilDivisor.coeff_zsmul,
            WeilDivisor.coeff_sub,
            WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ _ j).symm,
            WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ _ j).symm, sub_self, mul_zero]
      exact hcoeff Finset.univ⟩

private lemma coeff_divCInftyInvFun_P (d : PrimeData) (v : Fin (d.n - 1) → ℤ)
    (i : Fin (d.n - 1)) :
    WeilDivisor.coeff ((d.divCInftyInvFun v).1 : WeilDivisor (X1 d.p))
      (d.pointP ⟨i.1, by omega⟩) = v i := by
  classical
  dsimp only [divCInftyInvFun]
  have hlast : WeilDivisor.coeff (WeilDivisor.ofPoint (d.pointP d.lastIdx))
      (d.pointP ⟨i.1, by omega⟩) = 0 :=
    WeilDivisor.coeff_ofPoint_of_ne fun h ↦ by
      have hv := congrArg Fin.val (d.pointP_injective h)
      rw [val_lastIdx] at hv; dsimp at hv; omega
  have hsum : ∀ s : Finset (Fin (d.n - 1)),
      WeilDivisor.coeff (∑ r ∈ s, v r •
        (WeilDivisor.ofPoint (d.pointP ⟨r.1, by omega⟩) -
          WeilDivisor.ofPoint (d.pointP d.lastIdx))) (d.pointP ⟨i.1, by omega⟩) =
        ∑ r ∈ s, if r = i then v i else 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert r s hr ih =>
      rw [Finset.sum_insert hr, Finset.sum_insert hr, WeilDivisor.coeff_add, ih,
        WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub, hlast, sub_zero]
      congr 1
      by_cases hri : r = i
      · subst hri; simp [WeilDivisor.coeff_ofPoint_self]
      · have hne : d.pointP ⟨i.1, by omega⟩ ≠ d.pointP ⟨r.1, by omega⟩ := fun h ↦
          hri (Fin.ext (congrArg Fin.val (d.pointP_injective h)).symm)
        simp [hri, WeilDivisor.coeff_ofPoint_of_ne hne]
  rw [hsum Finset.univ]; simp

/-- Canonical `ℤ`-linear equivalence `Div_c_infty d ≃ₗ[ℤ] (Fin (d.n - 1) → ℤ)` in the basis
`(P_0 - P_{n-1}, ..., P_{n-2} - P_{n-1})`. -/
noncomputable def divCInftyEquivFun (d : PrimeData) :
    Div_c_infty d ≃ₗ[ℤ] (Fin (d.n - 1) → ℤ) where
  toFun D r := WeilDivisor.coeff (D.1 : WeilDivisor (X1 d.p)) (d.pointP ⟨r.1, by omega⟩)
  map_add' D E := by ext r; simp [WeilDivisor.coeff_add]
  map_smul' c D := by ext r; simp [WeilDivisor.coeff_zsmul]
  invFun := d.divCInftyInvFun
  left_inv D := by
    classical
    apply Subtype.ext
    let E := d.divCInftyInvFun (fun r ↦
      WeilDivisor.coeff (D.1 : WeilDivisor (X1 d.p)) (d.pointP ⟨r.1, by omega⟩))
    refine d.Div_c_ext_P_Q (fun i ↦ ?_) (fun j ↦ ?_)
    · by_cases hi : i.1 < d.n - 1
      · exact d.coeff_divCInftyInvFun_P _ ⟨i.1, hi⟩
      · have hieq : i = d.lastIdx := Fin.ext (by rw [val_lastIdx]; have := i.isLt; omega)
        subst hieq
        have hdeg_P : ∀ F : Div_c_infty d,
            (∑ k : Fin d.n, WeilDivisor.coeff (F.1 : WeilDivisor (X1 d.p)) (d.pointP k)) = 0 := by
          intro F
          have hdeg := ((mem_Div_c d).mp F.1.2).1
          have hsub : (F.1.1 : WeilDivisor (X1 d.p)).support ⊆
              Finset.image d.pointP Finset.univ := fun x hx ↦ by
            obtain ⟨k, rfl⟩ := ((mem_Div_c_infty d).mp F.2) hx
            exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
          rw [WeilDivisor.degree_apply, Finset.sum_subset hsub (fun _ _ hx ↦
            Finsupp.notMem_support_iff.mp hx),
            Finset.sum_image (fun a _ b _ h ↦ d.pointP_injective h)] at hdeg
          exact hdeg
        have hE := hdeg_P E
        have hD := hdeg_P D
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d.lastIdx)] at hE hD
        have hrest : (∑ k ∈ Finset.univ.erase d.lastIdx,
              WeilDivisor.coeff (E.1 : WeilDivisor (X1 d.p)) (d.pointP k)) =
            ∑ k ∈ Finset.univ.erase d.lastIdx,
              WeilDivisor.coeff (D.1 : WeilDivisor (X1 d.p)) (d.pointP k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hlt : k.1 < d.n - 1 := by
            have hne : k ≠ d.lastIdx := (Finset.mem_erase.mp hk).1
            have : k.1 ≠ d.n - 1 := fun h ↦ hne (Fin.ext (by rw [val_lastIdx]; exact h))
            have := k.isLt; omega
          exact d.coeff_divCInftyInvFun_P _ ⟨k.1, hlt⟩
        linarith
    · exact (d.mem_Div_c_infty_iff_coeff_Q_eq_zero.mp E.2 j).trans
        (d.mem_Div_c_infty_iff_coeff_Q_eq_zero.mp D.2 j).symm
  right_inv v := funext fun i ↦ d.coeff_divCInftyInvFun_P v i

@[simp]
theorem divCInftyEquivFun_apply (d : PrimeData) (D : Div_c_infty d) (r : Fin (d.n - 1)) :
    d.divCInftyEquivFun D r =
      WeilDivisor.coeff (D.1 : WeilDivisor (X1 d.p))
        (d.pointP ⟨r.1, r.isLt.trans_le (Nat.sub_le d.n 1)⟩) := by rfl

/-- `(n - 1) × (n - 1)` exponent matrix of `I_1, ..., I_{n-1}` (`main.tex:1005`). -/
def matAInfty (d : PrimeData) : Matrix (Fin (d.n - 1)) (Fin (d.n - 1)) ℤ :=
  Matrix.of fun j k ↦ d.unitIe k ⟨j.1, by omega⟩

theorem matAInfty_apply (d : PrimeData) (j k : Fin (d.n - 1)) :
    d.matAInfty j k = d.unitIe k ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ := by rfl

/-- `(n - 1) × (n - 1)` shifted Bernoulli matrix on infinity cusps (`main.tex:1005`). -/
noncomputable def matBInfty (d : PrimeData) : Matrix (Fin (d.n - 1)) (Fin (d.n - 1)) ℚ :=
  Matrix.of fun r j ↦ d.bernA (⟨r.1, by omega⟩ + ⟨j.1, by omega⟩) -
    d.bernA (⟨r.1, by omega⟩ + d.lastIdx)

theorem matBInfty_apply (d : PrimeData) (r j : Fin (d.n - 1)) :
    d.matBInfty r j = d.bernA (⟨r.1, by omega⟩ + ⟨j.1, by omega⟩) -
      d.bernA (⟨r.1, by omega⟩ + d.lastIdx) := by rfl

theorem matDivInfty_map_ratCast (d : PrimeData) :
    d.matDivInfty.map (Int.cast : ℤ → ℚ) =
      d.matBInfty * d.matAInfty.map (Int.cast : ℤ → ℚ) := by
  ext r k
  simp only [Matrix.map_apply, matDivInfty, Matrix.of_apply, Matrix.mul_apply, matBInfty,
    matAInfty]
  rw [(d.ordsvansX1 (d.unitIe k) 0 (d.unitI_mem k) fun τ ↦ by
    rw [d.unitI_mem_apply, d.unitI_eq_prod]).1 ⟨r.1, by omega⟩]
  simp only [Pi.zero_apply, Int.cast_zero, zero_div, Finset.sum_const_zero, add_zero]
  have hsum0 : (d.unitIe k d.lastIdx : ℚ) =
      -∑ j : Fin (d.n - 1), (d.unitIe k ⟨j.1, by omega⟩ : ℚ) := by
    have hs := congrArg (Int.cast : ℤ → ℚ) (d.sum_unitIe k)
    push_cast at hs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d.lastIdx)] at hs
    have herase : (∑ j ∈ Finset.univ.erase d.lastIdx, (d.unitIe k j : ℚ)) =
        ∑ j : Fin (d.n - 1), (d.unitIe k ⟨j.1, by omega⟩ : ℚ) := by
      symm
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
          have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; dsimp at hv; omega,
          Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b hb ↦ ⟨⟨b.1, by
          have hne : b ≠ d.lastIdx := (Finset.mem_erase.mp hb).1
          have : b.1 ≠ d.n - 1 := fun h ↦ hne (Fin.ext (by rw [val_lastIdx]; exact h))
          have := b.isLt; omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [herase] at hs; linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d.lastIdx)]
  have herase2 : (∑ j ∈ Finset.univ.erase d.lastIdx,
        (d.unitIe k j : ℚ) * d.bernA (⟨r.1, by omega⟩ + j)) =
      ∑ j : Fin (d.n - 1),
        (d.unitIe k ⟨j.1, by omega⟩ : ℚ) * d.bernA (⟨r.1, by omega⟩ + ⟨j.1, by omega⟩) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
        have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; dsimp at hv; omega,
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b hb ↦ ⟨⟨b.1, by
        have hne : b ≠ d.lastIdx := (Finset.mem_erase.mp hb).1
        have : b.1 ≠ d.n - 1 := fun h ↦ hne (Fin.ext (by rw [val_lastIdx]; exact h))
        have := b.isLt; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [herase2, hsum0, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem det_matAInfty (d : PrimeData) : d.matAInfty.det = (d.p : ℤ) := by
  have hup : d.matAInftyᵀ.IsUpperTriangular := fun r c hcr ↦
    d.unitIe_of_lt_idx r ⟨c.1, by omega⟩ hcr
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hup]
  let kLast : Fin (d.n - 1) := ⟨d.n - 2, by have := d.two_le_n; omega⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ kLast)]
  have hlast : d.matAInftyᵀ kLast kLast = (d.p : ℤ) := d.unitIe_diag_last
  have hrest : (∏ k ∈ Finset.univ.erase kLast, d.matAInftyᵀ k k) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hlt : k.1 < d.n - 2 := by
      have hne : k ≠ kLast := (Finset.mem_erase.mp hk).1
      have : k.1 ≠ d.n - 2 := fun h ↦ hne (Fin.ext h)
      have := k.isLt; omega
    exact d.unitIe_diag_lt hlt
  rw [hlast, hrest, mul_one]

private theorem det_matN_eq_mul_det_matBInfty (d : PrimeData) :
    d.matN.det = (-(d.n : ℚ) / 6) * d.matBInfty.det := by
  let N₁ : Matrix (Fin d.n) (Fin d.n) ℚ :=
    Matrix.of fun r c ↦ if c = d.lastIdx then d.matN r c else d.matN r c - d.matN r d.lastIdx
  have hN₁_det : N₁.det = d.matN.det := by
    rw [← Matrix.det_transpose N₁, ← Matrix.det_transpose d.matN]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun c ↦ if c = d.lastIdx then 0 else -1) d.lastIdx (by simp) fun c r ↦ ?_
    by_cases hc : c = d.lastIdx <;> simp [N₁, hc, sub_eq_add_neg]
  let N₂ : Matrix (Fin d.n) (Fin d.n) ℚ :=
    N₁.updateRow d.lastIdx (∑ i : Fin d.n, N₁ i)
  have hN₂_det : N₂.det = N₁.det := by
    simpa [N₂] using Matrix.det_updateRow_sum N₁ d.lastIdx (fun _ ↦ (1 : ℚ))
  let e : Fin (d.n - 1) ⊕ Unit ≃ Fin d.n :=
    { toFun := fun x ↦ match x with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr () => d.lastIdx
      invFun := fun i ↦ if hi : i.1 < d.n - 1 then Sum.inl ⟨i.1, hi⟩ else Sum.inr ()
      left_inv := by
        rintro (i | ⟨⟩)
        · simp [i.isLt]
        · have : ¬ d.lastIdx.1 < d.n - 1 := by rw [val_lastIdx]; omega
          simp only [this, ↓reduceDIte]
      right_inv := fun i ↦ by
        by_cases hi : i.1 < d.n - 1
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          exact Fin.ext (by rw [val_lastIdx]; have := i.isLt; omega) }
  have hblocks : N₂.reindex e.symm e.symm =
      Matrix.fromBlocks d.matBInfty
        (Matrix.of fun r _ ↦ d.matN ⟨r.1, by omega⟩ d.lastIdx)
        0
        (Matrix.of fun _ _ ↦ -(d.n : ℚ) / 6) := by
    ext r c
    rcases r with r | ⟨⟩ <;> rcases c with c | ⟨⟩
    · have hr : (⟨r.1, by omega⟩ : Fin d.n) ≠ d.lastIdx := fun h ↦ by
        have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; dsimp at hv; omega
      have hc : (⟨c.1, by omega⟩ : Fin d.n) ≠ d.lastIdx := fun h ↦ by
        have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; dsimp at hv; omega
      change N₂ ⟨r.1, _⟩ ⟨c.1, _⟩ = d.matBInfty r c
      dsimp only [N₂, N₁, matBInfty]
      rw [Matrix.updateRow_ne hr, Matrix.of_apply, Matrix.of_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc, matN_apply, matN_apply]
      ring
    · have hr : (⟨r.1, by omega⟩ : Fin d.n) ≠ d.lastIdx := fun h ↦ by
        have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; dsimp at hv; omega
      change N₂ ⟨r.1, _⟩ d.lastIdx = d.matN ⟨r.1, _⟩ d.lastIdx
      dsimp only [N₂, N₁]
      rw [Matrix.updateRow_ne hr, Matrix.of_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hc : (⟨c.1, by omega⟩ : Fin d.n) ≠ d.lastIdx := fun h ↦ by
        have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; dsimp at hv; omega
      have hrow_sum : N₂ d.lastIdx ⟨c.1, by omega⟩ = ∑ i : Fin d.n, N₁ i ⟨c.1, by omega⟩ := by
        dsimp only [N₂]; rw [Matrix.updateRow_self]
        exact Finset.sum_apply ⟨c.1, by omega⟩ Finset.univ fun i ↦ N₁ i
      change N₂ d.lastIdx ⟨c.1, by omega⟩ = 0
      rw [hrow_sum]
      have hterm : ∀ i : Fin d.n, N₁ i ⟨c.1, by omega⟩ =
          d.bernA (i + ⟨c.1, by omega⟩) - d.bernA (i + d.lastIdx) := fun i ↦ by
        dsimp only [N₁]
        rw [Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hc, matN_apply, matN_apply]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib,
        Fintype.sum_equiv (Equiv.addRight ⟨c.1, by omega⟩) (fun i ↦ d.bernA (i + ⟨c.1, by omega⟩))
          d.bernA fun _ ↦ rfl,
        Fintype.sum_equiv (Equiv.addRight d.lastIdx) (fun i ↦ d.bernA (i + d.lastIdx))
          d.bernA fun _ ↦ rfl, sub_self]
    · have hrow_sum : N₂ d.lastIdx d.lastIdx = ∑ i : Fin d.n, N₁ i d.lastIdx := by
        dsimp only [N₂]; rw [Matrix.updateRow_self]
        exact Finset.sum_apply d.lastIdx Finset.univ fun i ↦ N₁ i
      change N₂ d.lastIdx d.lastIdx = -(d.n : ℚ) / 6
      rw [hrow_sum]
      have hterm : ∀ i : Fin d.n, N₁ i d.lastIdx = d.bernA (i + d.lastIdx) - 1 / 12 := fun i ↦ by
        dsimp only [N₁]
        rw [Matrix.of_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, matN_apply]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [Fintype.sum_equiv (Equiv.addRight d.lastIdx) (fun i ↦ d.bernA (i + d.lastIdx))
        d.bernA fun _ ↦ rfl, d.sum_bernA]
      ring
  have hre : (N₂.reindex e.symm e.symm).det = N₂.det := Matrix.det_reindex_self e.symm N₂
  rw [← hN₁_det, ← hN₂_det, ← hre, hblocks, Matrix.det_fromBlocks_zero₂₁]
  simp [mul_comm]

/-- Exact complex determinant of `matDivInfty` (`main.tex:778`). -/
theorem det_matDivInfty (d : PrimeData) :
    (d.matDivInfty.det : ℂ) =
      (-1 : ℂ) ^ ((d.n - 1) / 2) * (d.p : ℂ) *
        ∏ᶠ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
          ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2) := by
  have h1 : (d.matDivInfty.det : ℚ) = d.matBInfty.det * (d.p : ℚ) := by
    have hd := congrArg Matrix.det d.matDivInfty_map_ratCast
    change ((Int.castRingHom ℚ).mapMatrix d.matDivInfty).det =
      (d.matBInfty * (Int.castRingHom ℚ).mapMatrix d.matAInfty).det at hd
    rw [← RingHom.map_det, Matrix.det_mul, ← RingHom.map_det, d.det_matAInfty] at hd
    simpa using hd
  have hN := congrArg (algebraMap ℚ ℂ) d.det_matN_eq_mul_det_matBInfty
  have hdetN : (d.matN.det : ℂ) = (d.matN.map (algebraMap ℚ ℂ)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  simp only [map_mul, map_div₀, map_neg, map_natCast, map_ofNat, eq_ratCast] at hN
  rw [hdetN, d.det_matN] at hN
  have hn0 : (-(d.n : ℂ) / 6) ≠ 0 := by
    have : (d.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.n_pos.ne'
    simp [this]
  have hB : (d.matBInfty.det : ℂ) =
      (-1 : ℂ) ^ ((d.n - 1) / 2) *
        ∏ᶠ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
          ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2) := by
    apply mul_left_cancel₀ hn0
    rw [← hN]; ring
  have h1C := congrArg (algebraMap ℚ ℂ) h1
  simp only [map_mul, map_natCast, eq_ratCast, Rat.cast_intCast] at h1C
  rw [h1C, hB]; ring

theorem det_matDivInfty_sq (d : PrimeData) :
    (d.matDivInfty.det.natAbs : ℂ) ^ 2 = CongruenceSubgroup.takagiCuspidalFormula d.p := by
  have hsq : ((d.matDivInfty.det : ℂ)) ^ 2 = CongruenceSubgroup.takagiCuspidalFormula d.p := by
    rw [d.det_matDivInfty, CongruenceSubgroup.takagiCuspidalFormula_def]
    have hsign : ((-1 : ℂ) ^ ((d.n - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc ((-1 : ℂ) ^ ((d.n - 1) / 2) * (d.p : ℂ) *
            ∏ᶠ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
              ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2)) ^ 2
        = ((-1 : ℂ) ^ ((d.n - 1) / 2)) ^ 2 *
            ((d.p : ℂ) * ∏ᶠ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
              ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2)) ^ 2 := by ring
      _ = _ := by rw [hsign, one_mul]
  have habs : ((d.matDivInfty.det.natAbs : ℤ) ^ 2 : ℤ) = d.matDivInfty.det ^ 2 :=
    Int.natAbs_pow_two d.matDivInfty.det
  have habsC : ((d.matDivInfty.det.natAbs : ℂ)) ^ 2 = ((d.matDivInfty.det : ℂ)) ^ 2 := by
    have hC := congrArg (Int.cast : ℤ → ℂ) habs
    simpa only [Int.cast_pow, Int.cast_natCast] using hC
  exact habsC.trans hsq

theorem det_matDivInfty_ne_zero (d : PrimeData) : d.matDivInfty.det ≠ 0 := by
  intro h0
  have := d.det_matDivInfty_sq
  rw [h0, Int.natAbs_zero, Nat.cast_zero, zero_pow (by decide)] at this
  exact CongruenceSubgroup.takagiCuspidalFormula_ne_zero_of_prime d.hp this.symm

private lemma div_prod_unitI_mem (d : PrimeData) (v : Fin (d.n - 1) → ℤ) :
    ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
      (Additive.ofMul (∏ k : Fin (d.n - 1), d.unitI_mem k ^ v k)) =
      ∑ k : Fin (d.n - 1), v k •
        ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul (d.unitI_mem k)) := by
  have hind : ∀ s : Finset (Fin (d.n - 1)),
      ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (∏ k ∈ s, d.unitI_mem k ^ v k)) =
        ∑ k ∈ s, v k • ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul (d.unitI_mem k)) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      change ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) 0 = 0
      exact map_zero _
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, d.div_mul_F_p, d.div_zpow_F_p, ih]
  exact hind Finset.univ

private lemma coeff_sum_div_unitI_mem (d : PrimeData) (v : Fin (d.n - 1) → ℤ) (r : Fin (d.n - 1)) :
    WeilDivisor.coeff ((∑ k : Fin (d.n - 1), v k •
      ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.unitI_mem k)) : Div_c d) : WeilDivisor (X1 d.p))
      (d.pointP ⟨r.1, by omega⟩) = (d.matDivInfty *ᵥ v) r := by
  have hsum_c : ∀ s : Finset (Fin (d.n - 1)),
      WeilDivisor.coeff ((∑ k ∈ s, v k •
        ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul (d.unitI_mem k)) : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointP ⟨r.1, by omega⟩) =
        ∑ k ∈ s, d.matDivInfty r k * v k := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, AddSubgroup.coe_add,
        WeilDivisor.coeff_add, ih, AddSubgroup.coe_zsmul, WeilDivisor.coeff_zsmul,
        mul_comm (v k)]
      rfl
  exact hsum_c Finset.univ

private theorem principalDiv_c_infty_map_eq (d : PrimeData) :
    d.principalDiv_c_infty.map d.divCInftyEquivFun.toAddMonoidHom =
      (LinearMap.range d.matDivInfty.mulVecLin).toAddSubgroup := by
  ext w
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨u, hu⟩ := d.mem_principalDiv_c_infty_iff.mp hD
    obtain ⟨⟨c, v⟩, huv, -⟩ := d.basis2 u
    dsimp only at huv
    refine ⟨v, funext fun r ↦ ?_⟩
    have hc0 : ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.constantUnit c)) = 0 :=
      AddMonoidHom.mem_ker.mp
        ((ModularForm.ker_modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)).symm ▸
          d.constantUnit_mem_constantUnits c)
    have hdiv_u : ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul u.1) =
        ∑ k : Fin (d.n - 1), v k •
          ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
            (Additive.ofMul (d.unitI_mem k)) := by
      rw [huv, d.div_mul_F_p, hc0, zero_add, d.div_prod_unitI_mem]
    change (d.matDivInfty *ᵥ v) r =
      WeilDivisor.coeff (D.1 : WeilDivisor (X1 d.p)) (d.pointP ⟨r.1, by omega⟩)
    rw [← hu, hdiv_u, d.coeff_sum_div_unitI_mem]
  · rintro ⟨v, rfl⟩
    let u : F_infty d := ∏ k : Fin (d.n - 1), d.unitI_infty k ^ v k
    let D : Div_c_infty d := ⟨ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
      (Additive.ofMul u.1), (mem_F_infty d).mp u.2⟩
    refine ⟨D, d.mem_principalDiv_c_infty_iff.mpr ⟨u, rfl⟩, funext fun r ↦ ?_⟩
    change WeilDivisor.coeff (D.1 : WeilDivisor (X1 d.p)) (d.pointP ⟨r.1, by omega⟩) =
      (d.matDivInfty *ᵥ v) r
    dsimp only [D]
    rw [d.coe_prod_unitI_infty v, d.div_prod_unitI_mem, d.coeff_sum_div_unitI_mem]

private noncomputable def C_1_infty_to_coker (d : PrimeData) :
    C_1_infty d →+
      ((Fin (d.n - 1) → ℤ) ⧸
        (LinearMap.range d.matDivInfty.mulVecLin).toAddSubgroup) :=
  QuotientAddGroup.lift d.principalDiv_c_infty
    ((QuotientAddGroup.mk' (LinearMap.range d.matDivInfty.mulVecLin).toAddSubgroup).comp
      d.divCInftyEquivFun.toAddMonoidHom)
    fun D hD ↦ (QuotientAddGroup.eq_zero_iff _).mpr (d.principalDiv_c_infty_map_eq ▸ ⟨D, hD, rfl⟩)

private theorem bijective_C_1_infty_to_coker (d : PrimeData) :
    Function.Bijective d.C_1_infty_to_coker := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H D =>
      have hw : d.divCInftyEquivFun D ∈
          (LinearMap.range d.matDivInfty.mulVecLin).toAddSubgroup :=
        (QuotientAddGroup.eq_zero_iff _).mp hx
      obtain ⟨D', hD', hEq⟩ := d.principalDiv_c_infty_map_eq.symm ▸ hw
      have hDD' : D' = D := d.divCInftyEquivFun.injective hEq
      subst hDD'
      exact (QuotientAddGroup.eq_zero_iff D').mpr hD'
  · intro y
    induction y using QuotientAddGroup.induction_on with
    | H w =>
      refine ⟨QuotientAddGroup.mk (d.divCInftyEquivFun.symm w), ?_⟩
      change QuotientAddGroup.mk (d.divCInftyEquivFun (d.divCInftyEquivFun.symm w)) =
        QuotientAddGroup.mk w
      rw [d.divCInftyEquivFun.apply_symm_apply]

/-- Cokernel presentation `C_1_infty d ≃+ ((Fin (d.n - 1) → ℤ) ⧸ range matDivInfty.mulVecLin)`. -/
noncomputable def C_1_infty_equiv_coker (d : PrimeData) :
    C_1_infty d ≃+
      ((Fin (d.n - 1) → ℤ) ⧸
        (LinearMap.range d.matDivInfty.mulVecLin).toAddSubgroup) :=
  AddEquiv.ofBijective d.C_1_infty_to_coker d.bijective_C_1_infty_to_coker

@[simp]
theorem C_1_infty_equiv_coker_mk (d : PrimeData) (D : Div_c_infty d) :
    d.C_1_infty_equiv_coker (QuotientAddGroup.mk D) =
      QuotientAddGroup.mk (d.divCInftyEquivFun D) := by rfl

/-- Exact cardinality `h_1^∞(p) = |det matDivInfty|` and Takagi square relation
`h_1(p) = (h_1^∞(p))^2` (`main.tex:776-778`, using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem natCard_C_1_infty_eq_det (d : PrimeData) :
    Nat.card (C_1_infty d) = d.matDivInfty.det.natAbs ∧
      Nat.card (C_1 d) = (Nat.card (C_1_infty d)) ^ 2 := by
  have hcard_coker :
      Nat.card ((Fin (d.n - 1) → ℤ) ⧸
        (LinearMap.range d.matDivInfty.mulVecLin).toAddSubgroup) =
        d.matDivInfty.det.natAbs := by
    rw [← AddSubgroup.index_eq_card,
      LinearMap.index_range_eq_natAbs_det_toMatrix (Pi.basisFun ℤ (Fin (d.n - 1)))
        (Pi.basisFun ℤ (Fin (d.n - 1))) d.matDivInfty.mulVecLin]
    congr 2
    ext i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hcard1 : Nat.card (C_1_infty d) = d.matDivInfty.det.natAbs :=
    (Nat.card_congr d.C_1_infty_equiv_coker.toEquiv).trans hcard_coker
  refine ⟨hcard1, ?_⟩
  apply Nat.cast_injective (R := ℂ)
  rw [d.cuspidalClassNumber_X1p, hcard1, Nat.cast_pow, d.det_matDivInfty_sq]

end PrimeData

end Papers.arxiv_2502_04084

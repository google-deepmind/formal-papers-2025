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

public import Papers.arxiv_2502_04084.InftyUnits

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Galois-Invariant Modular Units and Rational Cuspidal Subgroup (Sections 6.2--6.3)

Formalization of Sections 6.2 and 6.3 of Lupoian (`arXiv:2502.04084v1`):

* **Theorem `\ref{basis3}`** (`unitIQModConstBasis`, `basis3`, `basis3_fn`): $\{I_1, \ldots, I_n\}$
  is a $\mathbb{Z}$-basis of $\mathcal{F}^\mathbb{Q}(p) / \mathbb{C}^\times$.
* **Corollary (`main.tex:1050-1061`)** (`C_1_infty_equiv_C_1_Q`): the canonical inclusion
  $\mathcal{C}_1^\infty(p) \hookrightarrow \mathcal{C}_1^\mathbb{Q}(p)$ is an isomorphism.
* Galois action `galActC1` on `C_1 d`, the rational cuspidal subgroup `C_1_rat d`, explicit
  Hilbert-90 / cyclic norm-kernel identity `norm_ker_eq_sub_sigma_principalDiv_c`, and
  **Proposition `\ref{c1inf}`** (`C_1_Q_equiv_C_1_rat`, `C_1_infty_equiv_C_1_rat`,
  `c1inf_subgroups_eq`, `main.tex:1063-1083`).
-/

public section

open Complex Matrix Subgroup.CompactifiedQuotient
open UpperHalfPlane hiding I
open TauCeti.AlgebraicGeometry TauCeti.ModularForm TauCeti.RiemannSurface
open scoped BigOperators MatrixGroups

namespace Papers.arxiv_2502_04084

namespace PrimeData

/-! ### 1. Proof of Theorem `\ref{basis3}` and `C_1^∞(p) ≃+ C_1^ℚ(p)` (§6.2, §6.3) -/

private lemma unitIn_repr (d : PrimeData) :
    ∃ e : Fin d.n → ℤ, d.X1Congruences e 0 ∧ (∑ j : Fin d.n, e j = 12) ∧
      ∀ τ : ℍ, d.unitIn τ =
        ∏ j : Fin d.n, d.siegelE j τ ^ e j * d.siegelF j τ ^ (0 : Fin d.n → ℤ) j := by
  rcases d.p_odd with ⟨t, ht⟩
  have hcases : d.p % 4 = 1 ∨ d.p % 8 = 3 ∨ d.p % 8 = 7 := by omega
  rcases hcases with h1 | h3 | h7
  · let mid : Fin d.n := ⟨d.n / 2, Nat.div_lt_self d.n_pos (by norm_num)⟩
    refine ⟨d.singleZ 0 6 + d.singleZ mid 6, (d.X1Congruences_def _ _).mpr
      ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_, by simp, ?_⟩,
      by simp [Finset.sum_add_distrib], fun τ ↦ ?_⟩
    · have h2n : 2 * mid.1 = d.n := by have := d.two_mul_n; dsimp [mid]; omega
      simp [add_mul, Finset.sum_add_distrib, h2n, d.alpha_pow_n_eq_neg_one]
    · simp [← Finset.mul_sum, Finset.sum_add_distrib]
    · simp only [Pi.zero_apply, zpow_zero, mul_one, Pi.add_apply]
      rw [d.unitIn_of_mod_four_eq_one h1, prod_siegelE_add, prod_siegelE_singleZ,
        prod_siegelE_singleZ, mul_pow, ← zpow_natCast, ← zpow_natCast]; norm_cast
  · obtain ⟨m, hm, hunit⟩ := d.unitIn_of_mod_eight_eq_three h3
    refine ⟨d.singleZ 0 8 + d.singleZ m 4, (d.X1Congruences_def _ _).mpr
      ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_, by simp, ?_⟩,
      by simp [Finset.sum_add_distrib], fun τ ↦ ?_⟩
    · simp [add_mul, Finset.sum_add_distrib, hm]; norm_num
    · simp [← Finset.mul_sum, Finset.sum_add_distrib]
    · simp only [Pi.zero_apply, zpow_zero, mul_one, Pi.add_apply]
      rw [hunit, prod_siegelE_add, prod_siegelE_singleZ, prod_siegelE_singleZ]; norm_cast
  · obtain ⟨m, hm, hunit⟩ := d.unitIn_of_mod_eight_eq_seven h7
    refine ⟨d.singleZ 0 24 + d.singleZ m (-12), (d.X1Congruences_def _ _).mpr
      ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_, by simp, ?_⟩,
      by simp [Finset.sum_add_distrib], fun τ ↦ ?_⟩
    · simp [add_mul, Finset.sum_add_distrib, hm]; norm_num
    · simp [← Finset.mul_sum, Finset.sum_add_distrib]
    · simp only [Pi.zero_apply, zpow_zero, mul_one, Pi.add_apply]
      rw [hunit, prod_siegelE_add, prod_siegelE_singleZ, prod_siegelE_singleZ]; norm_cast

/-- `I_n` is a modular unit for `Γ₁(p)` across all congruence classes of `p` (`main.tex:1031`). -/
theorem isModularUnit_unitIn (d : PrimeData) :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) d.unitIn :=
  let ⟨_, hcong, _, hrep⟩ := d.unitIn_repr
  d.isModularUnit_of_eq_ef hcong hrep

/-- `I_n` packaged as an element of `F_p d` (`main.tex:1030`). -/
noncomputable def unitIn_mem (d : PrimeData) : F_p d :=
  d.modularUnitOfEq d.isModularUnit_unitIn

theorem unitIn_mem_apply (d : PrimeData) (τ : ℍ) :
    (((d.unitIn_mem : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (ofQuotient (Quotient.mk _ τ))) = (d.unitIn τ : OnePoint ℂ) :=
  d.modularUnitOfEq_apply d.isModularUnit_unitIn τ

/-- `ord_{Q_r}(I_n) = 1` for every `0 ≤ r ≤ n - 1` (`main.tex:1031`). -/
theorem coeff_div_unitIn_Q (d : PrimeData) (r : Fin d.n) :
    WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul d.unitIn_mem) : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointQ r) = 1 := by
  apply Rat.intCast_injective
  obtain ⟨e, -, hsum, hrep⟩ := d.unitIn_repr
  rw [(d.ordsvansX1 e 0 d.unitIn_mem fun τ ↦ by rw [d.unitIn_mem_apply, hrep]).2 r]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add,
    ← Finset.sum_div, ← Int.cast_sum, hsum]
  norm_num

theorem unitIn_mem_F_Q (d : PrimeData) : d.unitIn_mem ∈ F_Q d :=
  d.mem_F_Q.mpr (d.mem_Div_c_Q.mpr ((d.div_fixed_iff_Q_const _).mpr ⟨1, d.coeff_div_unitIn_Q⟩))

/-- `I_n` packaged as an element of `F_Q d` (`main.tex:1031`). -/
noncomputable def unitIn_Q (d : PrimeData) : F_Q d := ⟨d.unitIn_mem, d.unitIn_mem_F_Q⟩

/-- Indexed family `(I_1, ..., I_{n-1}, I_n)` in `F_Q d` (`main.tex:1031`). -/
noncomputable def unitIQ (d : PrimeData) : Fin (d.n - 1) ⊕ Unit → F_Q d
  | Sum.inl k => ⟨d.unitI_mem k, d.F_infty_le_F_Q (d.unitI_mem_F_infty k)⟩
  | Sum.inr () => d.unitIn_Q

/-- `ℤ`-linear combination map `(Fin (d.n - 1) ⊕ Unit → ℤ) →ₗ[ℤ] F^ℚ(p) / ℂˣ`. -/
noncomputable def unitIQModConstMap (d : PrimeData) :
    (Fin (d.n - 1) ⊕ Unit → ℤ) →ₗ[ℤ] F_Q_mod_const d where
  toFun w := ∑ s : Fin (d.n - 1) ⊕ Unit, w s • d.mkQModConst (d.unitIQ s)
  map_add' v w := by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zsmul, Finset.smul_sum]

private lemma coe_prod_unitIQ_inl (d : PrimeData) (v : Fin (d.n - 1) → ℤ) :
    ((∏ k : Fin (d.n - 1), d.unitIQ (Sum.inl k) ^ v k : F_Q d) : F_p d) =
      ∏ k : Fin (d.n - 1), d.unitI_mem k ^ v k := by
  simp [unitIQ]

private lemma coe_prod_unitIQ (d : PrimeData) (w : Fin (d.n - 1) ⊕ Unit → ℤ) :
    ((∏ s : Fin (d.n - 1) ⊕ Unit, d.unitIQ s ^ w s : F_Q d) : F_p d) =
      (∏ k : Fin (d.n - 1), d.unitI_mem k ^ w (Sum.inl k)) *
        d.unitIn_mem ^ w (Sum.inr ()) := by
  rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), Subgroup.coe_mul,
    Subgroup.coe_zpow, d.coe_prod_unitIQ_inl]
  rfl

theorem bijective_unitIQModConstMap (d : PrimeData) :
    Function.Bijective d.unitIQModConstMap := by
  have hprod_mk : ∀ w : Fin (d.n - 1) ⊕ Unit → ℤ,
      d.mkQModConst (∏ s : Fin (d.n - 1) ⊕ Unit, d.unitIQ s ^ w s) = d.unitIQModConstMap w :=
    fun w ↦ d.mkQModConst_prod Finset.univ d.unitIQ w
  have hQ_coeff : ∀ w : Fin (d.n - 1) ⊕ Unit → ℤ,
      WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (∏ s : Fin (d.n - 1) ⊕ Unit, d.unitIQ s ^ w s).1) : Div_c d) :
        WeilDivisor (X1 d.p)) (d.pointQ 0) = w (Sum.inr ()) := by
    intro w
    rw [d.coe_prod_unitIQ w, d.div_mul_F_p, AddSubgroup.coe_add, WeilDivisor.coeff_add,
      d.div_zpow_F_p, AddSubgroup.coe_zsmul, WeilDivisor.coeff_zsmul, d.coeff_div_unitIn_Q 0,
      mul_one]
    have hI0 : WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom
        (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (∏ k : Fin (d.n - 1), d.unitI_mem k ^ w (Sum.inl k))) :
        Div_c d) : WeilDivisor (X1 d.p)) (d.pointQ 0) = 0 := by
      have hmem : (∏ k : Fin (d.n - 1), d.unitI_mem k ^ w (Sum.inl k)) ∈ F_infty d :=
        Subgroup.prod_mem _ fun k _ ↦ Subgroup.zpow_mem _ (d.unitI_mem_F_infty k) _
      exact d.mem_Div_c_infty_iff_coeff_Q_eq_zero.mp ((mem_F_infty d).mp hmem) 0
    rw [hI0, zero_add]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro w hw
    let P := ∏ s : Fin (d.n - 1) ⊕ Unit, d.unitIQ s ^ w s
    have hconst : P.1 ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p) :=
      d.mem_constantUnits_Q.mp ((d.mkQModConst_eq_zero_iff P).mp ((hprod_mk w).trans hw))
    have hdiv0 : ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul P.1) = 0 :=
      AddMonoidHom.mem_ker.mp
        ((ModularForm.ker_modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)).symm ▸ hconst)
    have hwn : w (Sum.inr ()) = 0 := by
      have hq := hQ_coeff w; rw [hdiv0] at hq; exact hq.symm
    let v : Fin (d.n - 1) → ℤ := fun k ↦ w (Sum.inl k)
    let P_inf : F_infty d := ∏ k : Fin (d.n - 1), d.unitI_infty k ^ v k
    have hP_eq : P_inf.1 = P.1 := by
      change (∏ k : Fin (d.n - 1), d.unitI_infty k ^ v k).1 =
        (∏ s : Fin (d.n - 1) ⊕ Unit, d.unitIQ s ^ w s).1
      rw [d.coe_prod_unitI_infty v, d.coe_prod_unitIQ w, hwn, zpow_zero, mul_one]
    have hv_sum : ∑ k : Fin (d.n - 1), v k • d.unitIModConstBasis k = 0 := by
      simp_rw [d.unitIModConstBasis_apply]
      rw [← d.mkInftyModConst_prod Finset.univ d.unitI_infty v]
      exact (d.mkInftyModConst_eq_zero_iff P_inf).mpr
        (d.mem_constantUnits_infty.mpr (hP_eq ▸ hconst))
    have hv_zero : v = 0 := funext fun k ↦
      Fintype.linearIndependent_iff.mp d.unitIModConstBasis.linearIndependent v hv_sum k
    ext (k | ⟨⟩)
    · exact congrFun hv_zero k
    · exact hwn
  · intro x
    obtain ⟨u, rfl⟩ := d.mkQModConst_surjective x
    obtain ⟨q, hq⟩ := (d.div_fixed_iff_Q_const _).mp (d.mem_Div_c_Q.mp (d.mem_F_Q.mp u.2))
    have h_inf : u.1 * d.unitIn_mem ^ (-q) ∈ F_infty d := by
      rw [mem_F_infty, d.mem_Div_c_infty_iff_coeff_Q_eq_zero]
      intro j
      rw [d.div_mul_F_p, AddSubgroup.coe_add, WeilDivisor.coeff_add, d.div_zpow_F_p,
        AddSubgroup.coe_zsmul, WeilDivisor.coeff_zsmul, hq j, d.coeff_div_unitIn_Q j,
        mul_one, add_neg_cancel]
    obtain ⟨⟨c, v⟩, huv, -⟩ := d.basis2 ⟨u.1 * d.unitIn_mem ^ (-q), h_inf⟩
    dsimp only at huv
    let w : Fin (d.n - 1) ⊕ Unit → ℤ := Sum.elim v (fun _ ↦ q)
    refine ⟨w, ?_⟩
    rw [← hprod_mk w]
    let P := ∏ s : Fin (d.n - 1) ⊕ Unit, d.unitIQ s ^ w s
    have hP_val : P.1 = (∏ k : Fin (d.n - 1), d.unitI_mem k ^ v k) * d.unitIn_mem ^ q :=
      d.coe_prod_unitIQ w
    have hu_val : u.1 = d.constantUnit c * P.1 := by
      rw [hP_val, ← mul_assoc, ← huv, mul_assoc, ← _root_.zpow_add, neg_add_cancel, zpow_zero,
        mul_one]
    have hdiff : P * u⁻¹ ∈ d.constantUnits_Q := by
      rw [d.mem_constantUnits_Q, Subgroup.coe_mul, Subgroup.coe_inv, hu_val, _root_.mul_inv_rev,
        ← mul_assoc, mul_inv_cancel, one_mul]
      exact Subgroup.inv_mem _ (d.constantUnit_mem_constantUnits c)
    have hinv : d.mkQModConst u⁻¹ = -d.mkQModConst u := by
      simpa using d.mkQModConst_zpow u (-1)
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg, ← hinv, ← d.mkQModConst_mul]
    exact (d.mkQModConst_eq_zero_iff _).mpr hdiff

/-- `ℤ`-linear equivalence `(Fin (d.n - 1) ⊕ Unit → ℤ) ≃ₗ[ℤ] F_Q_mod_const d`
(`Theorem \ref{basis3}`, using `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
noncomputable def unitIQModConstEquiv (d : PrimeData) :
    (Fin (d.n - 1) ⊕ Unit → ℤ) ≃ₗ[ℤ] F_Q_mod_const d :=
  LinearEquiv.ofBijective d.unitIQModConstMap d.bijective_unitIQModConstMap

/-- **Theorem `\ref{basis3}`** (`main.tex:431-446, 1004-1038`): `(I_1, ..., I_{n-1}, I_n)` forms a
`ℤ`-basis of `F^ℚ(p) / ℂˣ` (using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
noncomputable def unitIQModConstBasis (d : PrimeData) :
    Module.Basis (Fin (d.n - 1) ⊕ Unit) ℤ (F_Q_mod_const d) :=
  (Pi.basisFun ℤ (Fin (d.n - 1) ⊕ Unit)).map d.unitIQModConstEquiv

/-- **Theorem `\ref{basis3}` (unique multiplicative decomposition in `F_Q d`)** (`main.tex:1031`,
using `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem basis3 (d : PrimeData) (u : F_Q d) :
    ∃! p : ℂˣ × (Fin (d.n - 1) → ℤ) × ℤ,
      u.1 = d.constantUnit p.1 *
        (∏ k : Fin (d.n - 1), d.unitI_mem k ^ p.2.1 k) * d.unitIn_mem ^ p.2.2 := by
  let w₀ := d.unitIQModConstEquiv.symm (d.mkQModConst u)
  let v₀ : Fin (d.n - 1) → ℤ := fun k ↦ w₀ (Sum.inl k)
  let q₀ : ℤ := w₀ (Sum.inr ())
  have hprod_mk : ∀ w : Fin (d.n - 1) ⊕ Unit → ℤ,
      d.mkQModConst (∏ s : Fin (d.n - 1) ⊕ Unit, d.unitIQ s ^ w s) =
        d.unitIQModConstEquiv w := fun w ↦
    d.mkQModConst_prod Finset.univ d.unitIQ w
  let P₀ : F_Q d := ∏ s : Fin (d.n - 1) ⊕ Unit, d.unitIQ s ^ w₀ s
  have hmem : (u * P₀⁻¹).1 ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p) := by
    refine d.mem_constantUnits_Q.mp ((d.mkQModConst_eq_zero_iff (u * P₀⁻¹)).mp ?_)
    have hinv : d.mkQModConst P₀⁻¹ = -d.mkQModConst P₀ := by
      simpa using d.mkQModConst_zpow P₀ (-1)
    rw [d.mkQModConst_mul, hinv, hprod_mk w₀, d.unitIQModConstEquiv.apply_symm_apply,
      add_neg_cancel]
  obtain ⟨c₀, hc₀⟩ := d.mem_constantUnits_iff.mp hmem
  have hP₀_val : P₀.1 = (∏ k : Fin (d.n - 1), d.unitI_mem k ^ v₀ k) * d.unitIn_mem ^ q₀ :=
    d.coe_prod_unitIQ w₀
  have hu₀_eq : u.1 = d.constantUnit c₀ *
      (∏ k : Fin (d.n - 1), d.unitI_mem k ^ v₀ k) * d.unitIn_mem ^ q₀ := by
    rw [mul_assoc, ← hP₀_val, ← hc₀, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right]
  refine ⟨(c₀, v₀, q₀), hu₀_eq, ?_⟩
  rintro ⟨c, v, q⟩ hcvq
  dsimp only at hcvq
  let w : Fin (d.n - 1) ⊕ Unit → ℤ := Sum.elim v (fun _ ↦ q)
  let P : F_Q d := ∏ s : Fin (d.n - 1) ⊕ Unit, d.unitIQ s ^ w s
  have hP_val : P.1 = (∏ k : Fin (d.n - 1), d.unitI_mem k ^ v k) * d.unitIn_mem ^ q :=
    d.coe_prod_unitIQ w
  have hdiff : u * P⁻¹ ∈ d.constantUnits_Q := by
    rw [d.mem_constantUnits_Q, Subgroup.coe_mul, Subgroup.coe_inv, hcvq,
      mul_assoc (d.constantUnit c), ← hP_val, mul_inv_cancel_right]
    exact d.constantUnit_mem_constantUnits c
  have hw_mk : d.unitIQModConstEquiv w = d.mkQModConst u := by
    rw [← hprod_mk w]; symm
    have hinv : d.mkQModConst P⁻¹ = -d.mkQModConst P := by
      simpa using d.mkQModConst_zpow P (-1)
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg, ← hinv, ← d.mkQModConst_mul]
    exact (d.mkQModConst_eq_zero_iff _).mpr hdiff
  have hw_eq : w = w₀ := by dsimp [w₀]; rw [← hw_mk, d.unitIQModConstEquiv.symm_apply_apply]
  have hv_eq : v = v₀ := funext fun k ↦ congrFun hw_eq (Sum.inl k)
  have hq_eq : q = q₀ := congrFun hw_eq (Sum.inr ())
  subst hv_eq; subst hq_eq
  have hc_eq : d.constantUnit c = d.constantUnit c₀ := by
    have hcvq' : d.constantUnit c * P₀.1 = d.constantUnit c₀ * P₀.1 := by
      rw [hP₀_val, ← mul_assoc, ← mul_assoc]
      exact hcvq.symm.trans hu₀_eq
    exact mul_right_cancel hcvq'
  exact Prod.ext (d.constantUnit_injective hc_eq) rfl

/-- **Theorem `\ref{basis3}` (pointwise form on `ℍ`)** (`main.tex:431-446`, using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem basis3_fn (d : PrimeData) {g : ℍ → ℂ}
    (hg : ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) g)
    (hQ : d.modularUnitOfEq hg ∈ F_Q d) :
    ∃! p : ℂˣ × (Fin (d.n - 1) → ℤ) × ℤ,
      ∀ τ : ℍ, g τ = (p.1 : ℂ) *
        (∏ k : Fin (d.n - 1), d.unitI k τ ^ p.2.1 k) * d.unitIn τ ^ p.2.2 := by
  let u : F_Q d := ⟨d.modularUnitOfEq hg, hQ⟩
  obtain ⟨⟨c₀, v₀, q₀⟩, hu₀, hunique⟩ := d.basis3 u
  have heval : ∀ (c : ℂˣ) (v : Fin (d.n - 1) → ℤ) (q : ℤ) (τ : ℍ),
      (((d.constantUnit c * (∏ k : Fin (d.n - 1), d.unitI_mem k ^ v k) *
          d.unitIn_mem ^ q : F_p d) :
          (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (ofQuotient (Quotient.mk _ τ)) =
        ((((c : ℂ) * (∏ k : Fin (d.n - 1), d.unitI k τ ^ v k) *
          d.unitIn τ ^ q : ℂ)) : OnePoint ℂ) := fun c v q τ ↦
    d.F_p_mul_apply
      (d.F_p_mul_apply (d.constantUnit_apply c τ)
        (d.F_p_prod_apply Finset.univ (fun k ↦ d.unitI_mem k ^ v k) (fun k ↦ d.unitI k τ ^ v k)
          fun k _ ↦ d.F_p_zpow_apply (v k) (d.unitI_mem_apply k τ)))
      (d.F_p_zpow_apply q (d.unitIn_mem_apply τ))
  refine ⟨(c₀, v₀, q₀), fun τ ↦ OnePoint.coe_injective ?_, ?_⟩
  · rw [← d.modularUnitOfEq_apply hg τ, ← heval c₀ v₀ q₀ τ]
    exact congrArg (fun w : F_p d ↦
      (((w : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (ofQuotient (Quotient.mk _ τ)))) hu₀
  · rintro ⟨c, v, q⟩ hcvq
    refine hunique (c, v, q) (d.F_p_ext_of_forall_tau fun τ ↦ ?_)
    rw [d.modularUnitOfEq_apply hg τ, heval c v q τ, hcvq τ]

theorem bijective_C_1_infty_to_C_1_Q (d : PrimeData) :
    Function.Bijective d.C_1_infty_to_C_1_Q := by
  refine ⟨d.C_1_infty_to_C_1_Q_injective, ?_⟩
  intro y
  induction y using QuotientAddGroup.induction_on with
  | H D =>
    obtain ⟨q, hq⟩ := (d.div_fixed_iff_Q_const D.1).mp (d.mem_Div_c_Q.mp D.2)
    let divIn : Div_c_Q d :=
      ⟨ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul d.unitIn_mem), d.mem_F_Q.mp d.unitIn_mem_F_Q⟩
    have hD' : (D - q • divIn).1 ∈ Div_c_infty d := by
      rw [d.mem_Div_c_infty_iff_coeff_Q_eq_zero]
      intro j
      change WeilDivisor.coeff ((D.1 - q • divIn.1 : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointQ j) = 0
      rw [AddSubgroup.coe_sub, WeilDivisor.coeff_sub, AddSubgroup.coe_zsmul,
        WeilDivisor.coeff_zsmul, hq j, d.coeff_div_unitIn_Q j, mul_one, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨(D - q • divIn).1, hD'⟩, ?_⟩
    rw [d.C_1_infty_to_C_1_Q_mk,
      show (⟨(D - q • divIn).1, d.Div_c_infty_le_Div_c_Q hD'⟩ : Div_c_Q d) = D - q • divIn from rfl,
      QuotientAddGroup.eq, neg_sub, sub_add_cancel]
    exact AddSubgroup.zsmul_mem d.principalDiv_c_Q
      (d.mem_principalDiv_c_Q_iff.mpr ⟨d.unitIn_Q, rfl⟩) q

/-- **Corollary (`main.tex:1050-1061`)**: the canonical inclusion `C_1_infty_to_C_1_Q` is an
isomorphism `C_1^∞(p) ≃+ C_1^ℚ(p)`. -/
noncomputable def C_1_infty_equiv_C_1_Q (d : PrimeData) : C_1_infty d ≃+ C_1_Q d :=
  AddEquiv.ofBijective d.C_1_infty_to_C_1_Q d.bijective_C_1_infty_to_C_1_Q

/-! ### 2. Galois Action on `C_1(p)` and Proposition `\ref{c1inf}` (`main.tex:1063-1083`) -/

/-- Canonical generator `σ_α = galToZMod.symm d.uα` of `Gal(ℚ(ζ_p) / ℚ)` (`main.tex:1077`). -/
noncomputable def galGen (d : PrimeData) : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ :=
  d.galToZMod.symm d.uα

theorem coeff_galActDiv_galGen_Q (d : PrimeData) (D : Div_c d) (j : Fin d.n) :
    WeilDivisor.coeff ((d.galActDiv d.galGen D : Div_c d) : WeilDivisor (X1 d.p)) (d.pointQ j) =
      WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointQ (j - 1)) := by
  rw [d.coeff_galActDiv_pointQ]
  have hshift := d.galActCusp_Q_shift (j - 1)
  rw [sub_add_cancel] at hshift
  have hinv : d.galActCusp d.galGen⁻¹ (d.cuspOrbitQ j) = d.cuspOrbitQ (j - 1) := by
    change d.galActCusp d.galGen (d.cuspOrbitQ (j - 1)) = d.cuspOrbitQ j at hshift
    rw [← hshift, ← d.galActCusp_mul, inv_mul_cancel, d.galActCusp_one]
  rw [hinv, ← d.pointQ_def]

theorem exists_galGen_pow_eq (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) :
    ∃ m : ℕ, d.galGen ^ m = σ := by
  have hu : d.galToZMod σ ∈ Subgroup.zpowers d.uα :=
    d.zpowers_uα_eq_top ▸ Subgroup.mem_top (d.galToZMod σ)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
  let p1 : ℤ := ((d.p - 1 : ℕ) : ℤ)
  have hp1 : (0 : ℤ) < p1 := by dsimp [p1]; have := d.hp5; omega
  have hord : d.uα ^ p1 = 1 := by
    dsimp [p1]; rw [zpow_natCast]; ext; simp [d.hα.pow_eq_one]
  refine ⟨(k % p1).toNat, ?_⟩
  have hm : d.uα ^ (k % p1).toNat = d.galToZMod σ := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hp1.ne')]
    conv_rhs => rw [← hk, ← Int.mul_ediv_add_emod k p1, _root_.zpow_add, _root_.zpow_mul, hord,
      _root_.one_zpow, one_mul]
  apply d.galToZMod.injective
  rw [map_pow, galGen, d.galToZMod.apply_symm_apply, hm]

theorem galActDiv_galGen_pow_Q (d : PrimeData) (t : ℕ) (D : Div_c d) (j : Fin d.n) :
    WeilDivisor.coeff ((d.galActDiv (d.galGen ^ t) D : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointQ j) =
      WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointQ (j - Fin.ofNat d.n t)) := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    let _ : NeZero d.n := ⟨d.n_pos.ne'⟩
    rw [pow_succ', d.galActDiv_mul, d.coeff_galActDiv_galGen_Q, ih]
    congr 2
    have hofNat : Fin.ofNat d.n (t + 1) = Fin.ofNat d.n t + 1 := Fin.ext (by
      rw [Fin.val_ofNat, Fin.val_add, Fin.val_ofNat, Fin.val_one' d.n, ← Nat.add_mod])
    rw [hofNat]
    abel

/-- `σ_α ^ n` acts trivially on `Div_c(p)` since the Galois action factors through
`Gal(ℚ(ζ_p)⁺ / ℚ)` (`main.tex:1077`). -/
theorem galActDiv_galGen_pow_n (d : PrimeData) (D : Div_c d) :
    d.galActDiv (d.galGen ^ d.n) D = D := by
  refine d.Div_c_ext_P_Q (fun i ↦ d.coeff_galActDiv_pointP _ D i) fun j ↦ ?_
  rw [d.galActDiv_galGen_pow_Q]
  have h0 : Fin.ofNat d.n d.n = 0 := Fin.ext (by simp)
  rw [h0, sub_zero]

private lemma X1Congruences_shift_f (d : PrimeData) {e f : Fin d.n → ℤ}
    (h : d.X1Congruences e f) : d.X1Congruences e (fun k ↦ f (k + 1)) := by
  obtain ⟨h1, h2, h3⟩ := (d.X1Congruences_def _ _).mp h
  rw [d.X1Congruences_def]
  refine ⟨h1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_, ?_⟩
  · have hf0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
    push_cast at hf0 ⊢
    have hmul : (d.α : ZMod d.p) ^ 2 *
        (∑ k : Fin d.n, (f (k + 1) : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * (k : ℕ))) =
        ∑ m : Fin d.n, (f m : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * (m : ℕ)) := by
      rw [Finset.mul_sum, ← Fintype.sum_equiv (Equiv.addRight (1 : Fin d.n))
        (fun k ↦ (d.α : ZMod d.p) ^ 2 * ((f (k + 1) : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * (k : ℕ))))
        (fun m ↦ (f m : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * (m : ℕ))) fun k ↦ ?_]
      dsimp
      have hpow : (d.α : ZMod d.p) ^ 2 * (d.α : ZMod d.p) ^ (2 * (k : ℕ)) =
          (d.α : ZMod d.p) ^ (2 * ((k + 1 : Fin d.n) : ℕ)) := by
        by_cases hk : k.1 < d.n - 1
        · have hv : ((k + 1 : Fin d.n) : ℕ) = k.1 + 1 := by
            rw [Fin.val_add, Fin.val_one' d.n, Nat.mod_eq_of_lt d.two_le_n,
              Nat.mod_eq_of_lt (by omega)]
          rw [hv, show 2 * (k.1 + 1) = 2 + 2 * k.1 by omega, pow_add]
        · have hk_eq : k.1 = d.n - 1 := by have := k.isLt; omega
          have hv : ((k + 1 : Fin d.n) : ℕ) = 0 := by
            rw [Fin.val_add, Fin.val_one' d.n, Nat.mod_eq_of_lt d.two_le_n, hk_eq,
              Nat.sub_add_cancel d.n_pos, Nat.mod_self]
          rw [hv, mul_zero, pow_zero, hk_eq, ← pow_add,
            show 2 + 2 * (d.n - 1) = d.p - 1 by have := d.two_mul_n; have := d.n_pos; omega,
            d.hα.pow_eq_one]
      rw [← hpow]; ring
    rw [hf0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 d.alpha_zmod_ne_zero)
  · have hsum_f : ∑ k : Fin d.n, f (k + 1) = ∑ k : Fin d.n, f k :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin d.n)) (fun k ↦ f (k + 1)) f fun _ ↦ rfl
    simp_rw [Finset.sum_add_distrib, hsum_f]
    simpa [Finset.sum_add_distrib] using h3

private lemma galActDiv_galGen_ef (d : PrimeData) {e f : Fin d.n → ℤ}
    (h : d.X1Congruences e f) :
    d.galActDiv d.galGen
        (ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul (d.modularUnitOfX1Congruences h))) =
      ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.modularUnitOfX1Congruences (d.X1Congruences_shift_f h))) := by
  obtain ⟨hP, hQ⟩ := d.ordsvansX1 e f (d.modularUnitOfX1Congruences h)
    (d.modularUnitOfX1Congruences_apply h)
  obtain ⟨hP', hQ'⟩ := d.ordsvansX1 e (fun k ↦ f (k + 1))
    (d.modularUnitOfX1Congruences (d.X1Congruences_shift_f h))
    (d.modularUnitOfX1Congruences_apply (d.X1Congruences_shift_f h))
  refine d.Div_c_ext_P_Q (fun i ↦ Rat.intCast_injective ?_) (fun j ↦ Rat.intCast_injective ?_)
  · rw [d.coeff_galActDiv_pointP, hP i, hP' i]
    congr 1
    exact (Fintype.sum_equiv (Equiv.addRight (1 : Fin d.n))
      (fun k ↦ (f (k + 1) : ℚ) / 12) (fun k ↦ (f k : ℚ) / 12) fun _ ↦ rfl).symm
  · rw [d.coeff_galActDiv_galGen_Q, hQ (j - 1), hQ' j]
    congr 1
    exact (Fintype.sum_equiv (Equiv.addRight (1 : Fin d.n))
      (fun k ↦ (f (k + 1) : ℚ) * d.bernA (j + k))
      (fun m ↦ (f m : ℚ) * d.bernA (j - 1 + m)) fun k ↦ by
        dsimp; congr 2; abel).symm

/-- `principalDiv_c(p)` is preserved by `Gal(ℚ(ζ_p) / ℚ)` (`main.tex:1072`, using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem galActDiv_mem_principalDiv_c (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) {D : Div_c d}
    (hD : D ∈ principalDiv_c d) : d.galActDiv σ D ∈ principalDiv_c d := by
  have hstep : ∀ {E : Div_c d}, E ∈ principalDiv_c d →
      d.galActDiv d.galGen E ∈ principalDiv_c d := by
    rintro E ⟨x, rfl⟩
    obtain ⟨c, e, f, hcong, -, hu_eq⟩ := d.exists_ef_eq_of_mem_F_p x.toMul
    have hdiv : ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) x =
        ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul (d.modularUnitOfX1Congruences hcong)) := by
      change ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul x.toMul) = _
      rw [hu_eq, d.div_mul_F_p]
      have hc0 : ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul (d.constantUnit c)) = 0 :=
        AddMonoidHom.mem_ker.mp
          ((ModularForm.ker_modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)).symm ▸
            d.constantUnit_mem_constantUnits c)
      rw [hc0, zero_add]
    rw [hdiv, d.galActDiv_galGen_ef hcong]
    exact ⟨Additive.ofMul _, rfl⟩
  obtain ⟨m, rfl⟩ := d.exists_galGen_pow_eq σ
  induction m generalizing D with
  | zero => simpa using hD
  | succ m ih =>
    rw [pow_succ', d.galActDiv_mul]
    exact hstep (ih hD)

/-- Induced Galois action on `C_1 d` (`main.tex:1070-1072`). -/
noncomputable def galActC1 (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) : C_1 d →+ C_1 d :=
  QuotientAddGroup.lift (principalDiv_c d)
    ((QuotientAddGroup.mk' (principalDiv_c d)).comp (d.galActDiv σ))
    fun _ hD ↦ (QuotientAddGroup.eq_zero_iff _).mpr (d.galActDiv_mem_principalDiv_c σ hD)

@[simp]
theorem galActC1_mk (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (D : Div_c d) :
    d.galActC1 σ (QuotientAddGroup.mk D) = QuotientAddGroup.mk (d.galActDiv σ D) := by
  rfl

@[simp]
theorem galActC1_one (d : PrimeData) (x : C_1 d) : d.galActC1 1 x = x :=
  QuotientAddGroup.induction_on x fun D ↦ by simp

@[simp]
theorem galActC1_mul (d : PrimeData)
    (σ τ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (x : C_1 d) :
    d.galActC1 (σ * τ) x = d.galActC1 σ (d.galActC1 τ x) :=
  QuotientAddGroup.induction_on x fun D ↦ by simp

/-- The rational cuspidal subgroup `C_1(p)(ℚ) ≤ C_1(p)` (`main.tex:964`). -/
noncomputable def C_1_rat (d : PrimeData) : AddSubgroup (C_1 d) where
  carrier := {x : C_1 d |
    ∀ σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ, d.galActC1 σ x = x}
  zero_mem' σ := map_zero (d.galActC1 σ)
  add_mem' {x y} hx hy σ := by rw [map_add, hx σ, hy σ]
  neg_mem' {x} hx σ := by rw [map_neg, hx σ]

@[simp]
theorem mem_C_1_rat (d : PrimeData) {x : C_1 d} :
    x ∈ d.C_1_rat ↔
      ∀ σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ, d.galActC1 σ x = x := by
  rfl

/-- Explicit Hilbert-90 / cyclic norm-kernel identity on `principalDiv_c d` (`main.tex:1080`,
using `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`):
`{W ∈ div(F(p)) | ∑_{t=0}^{n-1} σ_α^t(W) = 0} = (1 - σ_α) div(F(p))`. -/
theorem norm_ker_eq_sub_sigma_principalDiv_c (d : PrimeData) (W : principalDiv_c d) :
    (∑ t ∈ Finset.range d.n, d.galActDiv (d.galGen ^ t) W.1 = 0) ↔
      ∃ V : principalDiv_c d, W.1 = V.1 - d.galActDiv d.galGen V.1 := by
  constructor
  · intro hnorm
    have hWP0 (i : Fin d.n) :
        WeilDivisor.coeff (W.1 : WeilDivisor (X1 d.p)) (d.pointP i) = 0 := by
      have hc := congrArg (fun E : Div_c d ↦
        WeilDivisor.coeff (E : WeilDivisor (X1 d.p)) (d.pointP i)) hnorm
      have hsum_c : ∀ m : ℕ,
          WeilDivisor.coeff ((∑ t ∈ Finset.range m, d.galActDiv (d.galGen ^ t) W.1 : Div_c d) :
            WeilDivisor (X1 d.p)) (d.pointP i) =
            (m : ℤ) * WeilDivisor.coeff (W.1 : WeilDivisor (X1 d.p)) (d.pointP i) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, AddSubgroup.coe_add, WeilDivisor.coeff_add, ih,
            d.coeff_galActDiv_pointP]
          push_cast; ring
      rw [hsum_c d.n] at hc
      exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast d.n_pos.ne')
    obtain ⟨x, hx⟩ := W.2
    obtain ⟨c, e, f, hcong, -, hu_eq⟩ := d.exists_ef_eq_of_mem_F_p x.toMul
    have hdivW : W.1 = ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.modularUnitOfX1Congruences hcong)) := by
      rw [← hx]
      change ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul x.toMul) = _
      rw [hu_eq, d.div_mul_F_p]
      have hc0 : ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul (d.constantUnit c)) = 0 :=
        AddMonoidHom.mem_ker.mp
          ((ModularForm.ker_modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)).symm ▸
            d.constantUnit_mem_constantUnits c)
      rw [hc0, zero_add]
    obtain ⟨hordP, hordQ⟩ := d.ordsvansX1 e f (d.modularUnitOfX1Congruences hcong)
      (d.modularUnitOfX1Congruences_apply hcong)
    have hMe : d.matM *ᵥ (fun j ↦ (e j : ℚ)) =
        d.matM *ᵥ (fun _ ↦ (∑ j : Fin d.n, (f j : ℚ)) / (d.n : ℚ)) := by
      ext i
      have hi := hordP i
      rw [← hdivW, hWP0 i, Int.cast_zero] at hi
      simp only [mulVec, dotProduct, matM_apply]
      have h1 : ∑ j : Fin d.n, d.bernA (i + j) * (e j : ℚ) = -(∑ j : Fin d.n, (f j : ℚ) / 12) := by
        have : ∑ j : Fin d.n, d.bernA (i + j) * (e j : ℚ) =
            ∑ j : Fin d.n, (e j : ℚ) * d.bernA (i + j) :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        linarith [hi]
      have h2 : ∑ j : Fin d.n, d.bernA (i + j) * ((∑ k : Fin d.n, (f k : ℚ)) / (d.n : ℚ)) =
          -(∑ k : Fin d.n, (f k : ℚ) / 12) := by
        rw [← Finset.sum_mul,
          Fintype.sum_equiv (Equiv.addLeft i) (fun j ↦ d.bernA (i + j)) d.bernA fun _ ↦ rfl,
          d.sum_bernA, ← Finset.sum_div]
        have hn0 : (d.n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.n_pos.ne'
        field_simp [hn0]
      exact h1.trans h2.symm
    have hinv := congrArg (d.matM⁻¹ *ᵥ ·) hMe
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul d.matM d.det_matM_ne_zero.isUnit,
      one_mulVec, one_mulVec] at hinv
    let e0 : ℤ := e 0
    have he_const : ∀ j : Fin d.n, e j = e0 := fun j ↦ by
      have hj := (congrFun hinv j).trans (congrFun hinv 0).symm
      exact_mod_cast hj
    have hsum_f : ∑ j : Fin d.n, f j = (d.n : ℤ) * e0 := by
      have h0 := congrFun hinv 0
      have hn0 : (d.n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.n_pos.ne'
      have hq : ∑ j : Fin d.n, (f j : ℚ) = (d.n : ℚ) * (e0 : ℚ) := by
        dsimp [e0]; field_simp [hn0] at h0; linarith
      exact_mod_cast hq
    let f' : Fin d.n → ℤ := fun j ↦ f j - e0
    have hf'_sum : ∑ j : Fin d.n, f' j = 0 := by
      simp [f', Finset.sum_sub_distrib, hsum_f]
    have hf'_dvd : (d.p : ℤ) ∣ ∑ j : Fin d.n, f' j * d.α ^ (2 * (j : ℕ)) := by
      have hsub : (∑ j : Fin d.n, f' j * d.α ^ (2 * (j : ℕ))) =
          (∑ j : Fin d.n, f j * d.α ^ (2 * (j : ℕ))) -
            e0 * ∑ j : Fin d.n, 1 * d.α ^ (2 * (j : ℕ)) := by
        simp only [f', sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hsub]
      exact dvd_sub ((d.X1Congruences_def _ _).mp hcong).2.1
        (((d.X1Congruences_def _ _).mp d.prodEF_X1Congruences).1.mul_left e0)
    let g : Fin d.n → ℤ := fun k ↦ -∑ j : Fin d.n, if j.1 < k.1 then f' j else 0
    have hg_diff : ∀ k : Fin d.n, g k - g (k + 1) = f' k := by
      intro k
      by_cases hk : k.1 < d.n - 1
      · have hv : (k + 1 : Fin d.n).1 = k.1 + 1 := by
          rw [Fin.val_add, Fin.val_one' d.n, Nat.mod_eq_of_lt d.two_le_n,
            Nat.mod_eq_of_lt (by omega)]
        dsimp only [g]
        rw [neg_sub_neg, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · simp [hv]
        · intro j _ hjk
          have hne_val : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
          have hiff : j.1 < k.1 + 1 ↔ j.1 < k.1 := by omega
          simp [hv, hiff]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      · have hk_val : k.1 = d.n - 1 := by have := k.isLt; omega
        have hv : (k + 1 : Fin d.n).1 = 0 := by
          rw [Fin.val_add, Fin.val_one' d.n, Nat.mod_eq_of_lt d.two_le_n, hk_val,
            Nat.sub_add_cancel d.n_pos, Nat.mod_self]
        have hg_next : g (k + 1) = 0 := by
          dsimp only [g]
          simp_rw [hv]
          simp
        rw [hg_next, sub_zero]
        have hpart : (∑ j : Fin d.n, if j.1 < k.1 then f' j else 0) + f' k =
            ∑ j : Fin d.n, f' j := by
          have hsingle : f' k = ∑ j : Fin d.n, if j = k then f' j else 0 := by simp
          rw [hsingle, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjk : j = k
          · subst hjk; simp
          · have hlt : j.1 < k.1 := by
              have hne_val : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
              have := j.isLt; omega
            simp [hjk, hlt]
        dsimp only [g]
        linarith [hpart, hf'_sum]
    have hg_dvd : (d.p : ℤ) ∣ ∑ k : Fin d.n, g k * d.α ^ (2 * (k : ℕ)) := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
      have hf'0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hf'_dvd
      simp_rw [← hg_diff] at hf'0
      push_cast at hf'0 ⊢
      have hmul : ((d.α : ZMod d.p) ^ 2 - 1) *
          (∑ k : Fin d.n, (g k : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * (k : ℕ))) = 0 := by
        have hshift : (d.α : ZMod d.p) ^ 2 *
            (∑ k : Fin d.n, (g (k + 1) : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * (k : ℕ))) =
            ∑ m : Fin d.n, (g m : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * (m : ℕ)) := by
          rw [Finset.mul_sum, ← Fintype.sum_equiv (Equiv.addRight (1 : Fin d.n))
            (fun k ↦ (d.α : ZMod d.p) ^ 2 *
              ((g (k + 1) : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * (k : ℕ))))
            (fun m ↦ (g m : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * (m : ℕ))) fun k ↦ ?_]
          dsimp
          have hpow : (d.α : ZMod d.p) ^ 2 * (d.α : ZMod d.p) ^ (2 * (k : ℕ)) =
              (d.α : ZMod d.p) ^ (2 * ((k + 1 : Fin d.n) : ℕ)) := by
            by_cases hk : k.1 < d.n - 1
            · have hv : ((k + 1 : Fin d.n) : ℕ) = k.1 + 1 := by
                rw [Fin.val_add, Fin.val_one' d.n, Nat.mod_eq_of_lt d.two_le_n,
                  Nat.mod_eq_of_lt (by omega)]
              rw [hv, show 2 * (k.1 + 1) = 2 + 2 * k.1 by omega, pow_add]
            · have hk_eq : k.1 = d.n - 1 := by have := k.isLt; omega
              have hv : ((k + 1 : Fin d.n) : ℕ) = 0 := by
                rw [Fin.val_add, Fin.val_one' d.n, Nat.mod_eq_of_lt d.two_le_n, hk_eq,
                  Nat.sub_add_cancel d.n_pos, Nat.mod_self]
              rw [hv, mul_zero, pow_zero, hk_eq, ← pow_add,
                show 2 + 2 * (d.n - 1) = d.p - 1 by have := d.two_mul_n; have := d.n_pos; omega,
                d.hα.pow_eq_one]
          rw [← hpow]; ring
        have hdiff_z : (d.α : ZMod d.p) ^ 2 *
            (∑ k : Fin d.n, ((g k : ZMod d.p) - g (k + 1)) * (d.α : ZMod d.p) ^ (2 * (k : ℕ))) =
            0 := by
          rw [hf'0, mul_zero]
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub] at hdiff_z
        rw [hshift] at hdiff_z
        linear_combination hdiff_z
      have hne : (d.α : ZMod d.p) ^ 2 - 1 ≠ 0 := fun h0 ↦ by
        have heq : (d.α : ZMod d.p) ^ 2 = (d.α : ZMod d.p) ^ 0 := by
          rw [pow_zero]; exact sub_eq_zero.mp h0
        have := d.hα.injOn_pow (Finset.mem_range.mpr (by have := d.hp5; omega))
          (Finset.mem_range.mpr (by have := d.hp5; omega)) heq
        omega
      exact (mul_eq_zero.mp hmul).resolve_left hne
    let eg : Fin d.n → ℤ := d.singleZ 0 (-(d.p : ℤ) * ∑ k : Fin d.n, g k)
    have hcong_g : d.X1Congruences eg g := by
      rw [d.X1Congruences_def]
      refine ⟨?_, hg_dvd, ?_⟩
      · simp only [eg, sum_singleZ_mul_int, Fin.val_zero, mul_zero, pow_zero, mul_one, neg_mul]
        exact dvd_neg.mpr (dvd_mul_right _ _)
      · simp only [eg, Finset.sum_add_distrib, ← Finset.mul_sum, sum_singleZ]
        rw [show (d.p : ℤ) * (-(d.p : ℤ) * ∑ k : Fin d.n, g k) + ∑ k : Fin d.n, g k =
            -(∑ k : Fin d.n, g k) * ((d.p : ℤ) ^ 2 - 1) by ring]
        exact d.twelve_dvd_p_sq_sub_one.mul_left _
    let V0 : Div_c d := ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
      (Additive.ofMul (d.modularUnitOfX1Congruences hcong_g))
    refine ⟨⟨V0, Additive.ofMul _, rfl⟩, ?_⟩
    rw [d.galActDiv_galGen_ef hcong_g]
    obtain ⟨hVP, hVQ⟩ := d.ordsvansX1 eg g (d.modularUnitOfX1Congruences hcong_g)
      (d.modularUnitOfX1Congruences_apply hcong_g)
    obtain ⟨hVP', hVQ'⟩ := d.ordsvansX1 eg (fun k ↦ g (k + 1))
      (d.modularUnitOfX1Congruences (d.X1Congruences_shift_f hcong_g))
      (d.modularUnitOfX1Congruences_apply (d.X1Congruences_shift_f hcong_g))
    refine d.Div_c_ext_P_Q (fun i ↦ Rat.intCast_injective ?_) (fun j ↦ Rat.intCast_injective ?_)
    · rw [hWP0 i, Int.cast_zero, AddSubgroup.coe_sub, WeilDivisor.coeff_sub, Int.cast_sub,
        hVP i, hVP' i]
      have hsg : ∑ k : Fin d.n, (g (k + 1) : ℚ) / 12 = ∑ k : Fin d.n, (g k : ℚ) / 12 :=
        Fintype.sum_equiv (Equiv.addRight (1 : Fin d.n))
          (fun k ↦ (g (k + 1) : ℚ) / 12) (fun k ↦ (g k : ℚ) / 12) fun _ ↦ rfl
      rw [hsg, sub_self]
    · rw [hdivW, hordQ j, AddSubgroup.coe_sub, WeilDivisor.coeff_sub, Int.cast_sub,
        hVQ j, hVQ' j]
      have hdiff_q : (∑ k : Fin d.n, (g k : ℚ) * d.bernA (j + k) +
            ∑ k : Fin d.n, (eg k : ℚ) / 12) -
          (∑ k : Fin d.n, (g (k + 1) : ℚ) * d.bernA (j + k) +
            ∑ k : Fin d.n, (eg k : ℚ) / 12) =
          ∑ k : Fin d.n, (f' k : ℚ) * d.bernA (j + k) := by
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← sub_mul, ← Int.cast_sub, hg_diff k]
      rw [hdiff_q]
      have he_sum : ∑ k : Fin d.n, (e k : ℚ) / 12 = -(d.n : ℚ) * (e0 : ℚ) / 12 * (-1) := by
        simp_rw [he_const]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hf'_exp : ∑ k : Fin d.n, (f' k : ℚ) * d.bernA (j + k) =
          ∑ k : Fin d.n, (f k : ℚ) * d.bernA (j + k) -
            (e0 : ℚ) * ∑ k : Fin d.n, d.bernA (j + k) := by
        simp only [f', Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hf'_exp,
        Fintype.sum_equiv (Equiv.addLeft j) (fun k ↦ d.bernA (j + k)) d.bernA fun _ ↦ rfl,
        d.sum_bernA, he_sum]
      ring
  · rintro ⟨V, hV⟩
    rw [hV]
    have htel : ∀ m : ℕ,
        (∑ t ∈ Finset.range m, d.galActDiv (d.galGen ^ t) (V.1 - d.galActDiv d.galGen V.1)) =
          V.1 - d.galActDiv (d.galGen ^ m) V.1 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, map_sub, ← d.galActDiv_mul, ← pow_succ]
        abel
    rw [htel d.n, d.galActDiv_galGen_pow_n V.1, sub_self]

/-- Canonical injective homomorphism `C_1^ℚ(p) →+ C_1(p)(ℚ)` (`main.tex:966`). -/
noncomputable def C_1_Q_to_C_1_rat (d : PrimeData) : C_1_Q d →+ d.C_1_rat where
  toFun y := ⟨d.C_1_Q_to_C_1 y, QuotientAddGroup.induction_on y fun D ↦
    d.mem_C_1_rat.mpr fun σ ↦ by
      rw [d.C_1_Q_to_C_1_mk, d.galActC1_mk, d.mem_Div_c_Q.mp D.2 σ]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

theorem bijective_C_1_Q_to_C_1_rat (d : PrimeData) :
    Function.Bijective d.C_1_Q_to_C_1_rat := by
  refine ⟨fun a b hab ↦ d.C_1_Q_to_C_1_injective (congrArg Subtype.val hab), ?_⟩
  rintro ⟨x, hx⟩
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    have hfix := d.mem_C_1_rat.mp hx d.galGen
    rw [galActC1_mk, QuotientAddGroup.eq] at hfix
    let W : principalDiv_c d := ⟨-(d.galActDiv d.galGen D) + D, hfix⟩
    have hnorm : ∑ t ∈ Finset.range d.n, d.galActDiv (d.galGen ^ t) W.1 = 0 := by
      have htel : ∀ m : ℕ,
          (∑ t ∈ Finset.range m, d.galActDiv (d.galGen ^ t) (-(d.galActDiv d.galGen D) + D)) =
            D - d.galActDiv (d.galGen ^ m) D := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, map_add, map_neg, ← d.galActDiv_mul, ← pow_succ]
          abel
      rw [htel d.n, d.galActDiv_galGen_pow_n D, sub_self]
    obtain ⟨V, hV⟩ := (d.norm_ker_eq_sub_sigma_principalDiv_c W).mp hnorm
    have hDV_gal : D - V.1 ∈ Div_c_Q d := d.mem_Div_c_Q.mpr fun σ ↦ by
      obtain ⟨m, rfl⟩ := d.exists_galGen_pow_eq σ
      have hstep : d.galActDiv d.galGen (D - V.1) = D - V.1 := by
        have hV' : -(d.galActDiv d.galGen D) + D = V.1 - d.galActDiv d.galGen V.1 := hV
        rw [map_sub]
        exact sub_eq_zero.mp (by
          calc d.galActDiv d.galGen D - d.galActDiv d.galGen V.1 - (D - V.1)
              = -(-(d.galActDiv d.galGen D) + D) + (V.1 - d.galActDiv d.galGen V.1) := by abel
            _ = -(V.1 - d.galActDiv d.galGen V.1) + (V.1 - d.galActDiv d.galGen V.1) := by rw [hV']
            _ = 0 := neg_add_cancel _)
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', d.galActDiv_mul, ih, hstep]
    refine ⟨QuotientAddGroup.mk ⟨D - V.1, hDV_gal⟩, Subtype.ext ?_⟩
    dsimp [C_1_Q_to_C_1_rat]
    rw [d.C_1_Q_to_C_1_mk, QuotientAddGroup.eq]
    simp [sub_eq_add_neg, add_assoc]

/-- **Proposition `\ref{c1inf}` (`main.tex:1063-1083`)**: the canonical inclusion
`C_1^ℚ(p) →+ C_1(p)(ℚ)` is an isomorphism (using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
noncomputable def C_1_Q_equiv_C_1_rat (d : PrimeData) : C_1_Q d ≃+ d.C_1_rat :=
  AddEquiv.ofBijective d.C_1_Q_to_C_1_rat d.bijective_C_1_Q_to_C_1_rat

/-- Combined isomorphism `C_1^∞(p) ≃+ C_1(p)(ℚ)` (`main.tex:1045-1085`, using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
noncomputable def C_1_infty_equiv_C_1_rat (d : PrimeData) : C_1_infty d ≃+ d.C_1_rat :=
  d.C_1_infty_equiv_C_1_Q.trans d.C_1_Q_equiv_C_1_rat

@[simp]
theorem C_1_infty_equiv_C_1_rat_mk_val (d : PrimeData) (D : Div_c_infty d) :
    (d.C_1_infty_equiv_C_1_rat (QuotientAddGroup.mk D)).1 = QuotientAddGroup.mk D.1 := by
  change d.C_1_Q_to_C_1 (d.C_1_infty_to_C_1_Q (QuotientAddGroup.mk D)) = QuotientAddGroup.mk D.1
  rw [d.C_1_infty_to_C_1_Q_mk, d.C_1_Q_to_C_1_mk]

/-- Subgroup-level formulation of `main.tex:1045, 1051, 1064`: as subgroups of `C_1 d`, the images
of `Div_c^∞(p)` and `Div_c^ℚ(p)` both equal `C_1(p)(ℚ)` (using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem c1inf_subgroups_eq (d : PrimeData) :
    (Div_c_infty d).map (QuotientAddGroup.mk' (principalDiv_c d)) = d.C_1_rat ∧
      (Div_c_Q d).map (QuotientAddGroup.mk' (principalDiv_c d)) = d.C_1_rat := by
  have hQ : (Div_c_Q d).map (QuotientAddGroup.mk' (principalDiv_c d)) = d.C_1_rat := by
    ext x
    constructor
    · rintro ⟨D, hD, rfl⟩
      exact d.mem_C_1_rat.mpr fun σ ↦ by
        change QuotientAddGroup.mk (d.galActDiv σ D) = QuotientAddGroup.mk D
        rw [d.mem_Div_c_Q.mp hD σ]
    · intro hx
      obtain ⟨y, hy⟩ := d.C_1_Q_equiv_C_1_rat.surjective ⟨x, hx⟩
      induction y using QuotientAddGroup.induction_on with
      | H D =>
        refine ⟨D.1, D.2, ?_⟩
        have hy' : (d.C_1_Q_to_C_1_rat (QuotientAddGroup.mk D)).1 = x :=
          congrArg Subtype.val hy
        simpa [C_1_Q_to_C_1_rat] using hy'
  refine ⟨?_, hQ⟩
  ext x
  rw [← hQ]
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact ⟨D, d.Div_c_infty_le_Div_c_Q hD, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨z, hz⟩ := d.C_1_infty_equiv_C_1_Q.surjective (QuotientAddGroup.mk ⟨D, hD⟩)
    induction z using QuotientAddGroup.induction_on with
    | H E =>
      refine ⟨E.1, E.2, ?_⟩
      have hz' := congrArg d.C_1_Q_to_C_1 hz
      change d.C_1_Q_to_C_1 (d.C_1_infty_to_C_1_Q (QuotientAddGroup.mk E)) =
        d.C_1_Q_to_C_1 (QuotientAddGroup.mk ⟨D, hD⟩) at hz'
      simpa using hz'

end PrimeData

end Papers.arxiv_2502_04084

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

public import Papers.arxiv_2502_04084.SubgroupsGalois

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Orders of Cuspidal Divisors on $X_1(p)$ (Section 8)

Formalization of Section 8 of Lupoian (`arXiv:2502.04084v1`):

* **Section 8.1 (`main.tex:1252-1310`)**: anti-circulant vs row-circulant duality
  `Circ(c) = J * Circa(c)` (`circ_eq_permJ_mul_circa`), **Proposition `\ref{evals}`**
  (`prop_evals`), two-block constant-coupled matrices `Bl(M, a)`, and **Proposition `\ref{diagbl}`**
  (`diagBlEigenvec`, `prop_diagbl_mulVec`, `prop_diagbl_basis`).
* **Section 8.2 (`main.tex:1312-1410`)**: zero-sum rational subspace `zeroSumSpace`, linear
  isomorphism `phiZeroSumEquiv` induced by `d.matM`, **Proposition (`main.tex:1340-1345`)**
  (`prop_matM_inv`), **Proposition `\ref{X1pcongs2}`** (`X1pcongs2`, proved natively via `basis2`
  and `isUnit_matM` without external preprints), **Proposition (`main.tex:1390-1396`)**
  (`isLeast_addOrderOf_C_1_infty`, `addOrderOf_C_1_infty_eq_picZero`), and **Proposition
  (`main.tex:1399-1407`)** (`addOrderOf_divisorDPrime_eq` giving $N = \frac{p}{\gcd(p, |T|)} L$ for
  $[P_0 - P_{n-1}]$).
* **Section 8.3 (`main.tex:1412-1496`)**: **Lemma (`main.tex:1415-1425`)** (`efCoordC1`,
  `efCoordC2`, `prod_siegelEF_eq_prod_GH`), **Corollary (`main.tex:1430-1437`)**
  (`existsUnique_matBl_sol_f0_zero`, `isLeast_addOrderOf_C_1`), and the repaired final
  **Proposition (`main.tex:1491-1496`)** (`expEP0Q0`, `expFP0Q0`, `addOrderOf_divisorD_eq` giving
  $N = \frac{p}{\gcd(n_1, n_2)} \cdot \frac{12}{\gcd(n_3, 12)} \cdot L$ for $[P_0 - Q_0]$).
-/

public section

open Complex Matrix Subgroup.CompactifiedQuotient
open UpperHalfPlane hiding I
open TauCeti.AlgebraicGeometry TauCeti.ModularForm TauCeti.RiemannSurface
open scoped BigOperators MatrixGroups

namespace Papers.arxiv_2502_04084

/-! ### 1. Circulant Matrices and Two-Block Eigensystems (§8.1, `main.tex:1252-1310`) -/

/-- Duality `Circ(c) = J * Circa(c)` (`main.tex:1273`). -/
theorem circ_eq_permJ_mul_circa {k : ℕ} (c : Fin k → ℂ) :
    Matrix.antiCirculant c = Matrix.negPerm k * Matrix.rowCirculant c :=
  Matrix.antiCirculant_eq_negPerm_mul_rowCirculant c

/-- **Proposition `\ref{evals}` (`main.tex:1285-1287`)**: for a primitive `k`-th root of unity `ω`
and `i : Fin k`, `Matrix.eigenvec k ω i` is an eigenvector of `Matrix.rowCirculant c` with
eigenvalue `Matrix.eigenval c ω i = ∑ j, c j * (ω ^ i) ^ j`. -/
theorem prop_evals {k : ℕ} (c : Fin k → ℂ) {ω : ℂ} (hω : IsPrimitiveRoot ω k)
    (i : Fin k) :
    Matrix.rowCirculant c *ᵥ Matrix.eigenvec k ω i =
      Matrix.eigenval c ω i • Matrix.eigenvec k ω i :=
  Matrix.rowCirculant_mulVec_eigenvec c hω.pow_eq_one i

/-- Exact `2k`-element eigenvector family from **Proposition `\ref{diagbl}`**
(`main.tex:1306-1309`): `(1, 1)` at `Sum.inl 0`, `(1, -1)` at `Sum.inr 0`, `(e_i, e_i)` at
`Sum.inl i` (`i ≠ 0`), and `(e_i, 0)` at `Sum.inr i` (`i ≠ 0`). -/
def diagBlEigenvec (k : ℕ) (ω : ℂ) : Fin k ⊕ Fin k → (Fin k ⊕ Fin k → ℂ)
  | Sum.inl i =>
    if (i : ℕ) = 0 then Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
    else Sum.elim (Matrix.eigenvec k ω i) (Matrix.eigenvec k ω i)
  | Sum.inr i =>
    if (i : ℕ) = 0 then Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    else Sum.elim (Matrix.eigenvec k ω i) 0

/-- **Proposition `\ref{diagbl}` (eigenpair equation, `main.tex:1302-1310`)**: every vector in
`diagBlEigenvec k ω` is an eigenvector of `Bl(Circa(c), a)` with eigenvalue
`Matrix.twoBlockEigenval c a ω q`. -/
theorem prop_diagbl_mulVec {k : ℕ} [NeZero k] (c : Fin k → ℂ) (a : ℂ) {ω : ℂ}
    (hω : IsPrimitiveRoot ω k) (q : Fin k ⊕ Fin k) :
    Matrix.twoBlockConst (Matrix.rowCirculant c) a *ᵥ diagBlEigenvec k ω q =
      Matrix.twoBlockEigenval c a ω q • diagBlEigenvec k ω q := by
  rcases q with i | i
  · by_cases hi : i = 0
    · subst hi
      simpa [diagBlEigenvec, Matrix.twoBlockEigenval_apply_inl_zero] using
        Matrix.twoBlockConst_rowCirculant_mulVec_ones c a
    · have hi' : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      rw [diagBlEigenvec, ite_eq_right_iff.mpr fun h ↦ absurd h hi',
        Matrix.twoBlockEigenval_apply_inl_of_ne_zero _ _ _ hi]
      exact Matrix.twoBlockConst_rowCirculant_mulVec_eigenvec_diag c a hω hi
  · by_cases hi : i = 0
    · subst hi
      simpa [diagBlEigenvec, Matrix.twoBlockEigenval_apply_inr_zero] using
        Matrix.twoBlockConst_rowCirculant_mulVec_ones_neg_ones c a
    · have hi' : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      rw [diagBlEigenvec, ite_eq_right_iff.mpr fun h ↦ absurd h hi',
        Matrix.twoBlockEigenval_apply_inr_of_ne_zero _ _ _ hi]
      exact Matrix.twoBlockConst_rowCirculant_mulVec_eigenvec_inl c a hω hi

/-- Linear independence of the `2k`-element TeX eigenvector family `diagBlEigenvec k ω`
(`Proposition \ref{diagbl}`, `main.tex:1304`). -/
theorem linearIndependent_diagBlEigenvec {k : ℕ} [NeZero k] {ω : ℂ} (hω : IsPrimitiveRoot ω k) :
    LinearIndependent ℂ (diagBlEigenvec k ω) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hlin := Matrix.linearIndependent_twoBlockEigenvec hω (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [Fintype.linearIndependent_iff] at hlin
  let g' : Fin k ⊕ Fin k → ℂ := fun q ↦ match q with
    | Sum.inl i => if i = 0 then g (Sum.inl 0) else g (Sum.inl i) + g (Sum.inr i)
    | Sum.inr i => if i = 0 then g (Sum.inr 0) else g (Sum.inl i)
  have hg' : ∑ q : Fin k ⊕ Fin k, g' q • Matrix.twoBlockEigenvec k ω q = 0 := by
    rw [← hg, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hpair (i : Fin k) :
        g' (Sum.inl i) • Matrix.twoBlockEigenvec k ω (Sum.inl i) +
          g' (Sum.inr i) • Matrix.twoBlockEigenvec k ω (Sum.inr i) =
        g (Sum.inl i) • diagBlEigenvec k ω (Sum.inl i) +
          g (Sum.inr i) • diagBlEigenvec k ω (Sum.inr i) := by
      by_cases hi : i = 0
      · subst hi
        simp [g', diagBlEigenvec, Matrix.twoBlockEigenvec_apply_inl_zero,
          Matrix.twoBlockEigenvec_apply_inr_zero]
      · have hi' : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        ext (r | r) <;>
          simp [g', hi, hi', diagBlEigenvec, add_mul,
            Matrix.twoBlockEigenvec_apply_inl_of_ne_zero ω hi,
            Matrix.twoBlockEigenvec_apply_inr_of_ne_zero ω hi]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hpair i
  have hall := hlin g' hg'
  intro q
  rcases q with i | i <;> by_cases hi : i = 0
  · subst hi; simpa [g'] using hall (Sum.inl 0)
  · simpa [g', hi] using hall (Sum.inr i)
  · subst hi; simpa [g'] using hall (Sum.inr 0)
  · have h1 : g (Sum.inl i) + g (Sum.inr i) = 0 := by simpa [g', hi] using hall (Sum.inl i)
    have h2 : g (Sum.inl i) = 0 := by simpa [g', hi] using hall (Sum.inr i)
    linear_combination h1 - h2

/-- **Proposition `\ref{diagbl}` (complete eigenbasis, `main.tex:1302-1310`)**: `diagBlEigenvec k ω`
is a `ℂ`-basis of `Fin k ⊕ Fin k → ℂ` consisting of eigenvectors of `Bl(Circa(c), a)`. -/
noncomputable def prop_diagbl_basis {k : ℕ} [NeZero k] {ω : ℂ} (hω : IsPrimitiveRoot ω k) :
    Module.Basis (Fin k ⊕ Fin k) ℂ (Fin k ⊕ Fin k → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_diagBlEigenvec hω)
    (by rw [Module.finrank_fintype_fun_eq_card])

@[simp]
theorem prop_diagbl_basis_apply {k : ℕ} [NeZero k] {ω : ℂ} (hω : IsPrimitiveRoot ω k)
    (q : Fin k ⊕ Fin k) :
    prop_diagbl_basis hω q = diagBlEigenvec k ω q :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (linearIndependent_diagBlEigenvec hω)
    (by rw [Module.finrank_fintype_fun_eq_card])) q

namespace PrimeData

/-! ### 2. Elementary Rational-Denominator and Divisibility Helpers -/

private lemma rat_mul_eq_intCast_iff_den_dvd {r : ℚ} {N : ℕ} :
    (∃ z : ℤ, (N : ℚ) * r = (z : ℚ)) ↔ r.den ∣ N := by
  constructor
  · rintro ⟨z, hz⟩
    have hmul : (N : ℤ) * r.num = z * (r.den : ℤ) := by
      have hd0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have h1 : (N : ℚ) * (r * r.den) = (z : ℚ) * r.den := by rw [← mul_assoc, hz]
      rw [Rat.mul_den_eq_num] at h1
      exact_mod_cast h1
    have habs : r.num.natAbs * N = r.den * z.natAbs := by
      have h1 := congrArg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
      linarith
    exact r.reduced.symm.dvd_of_dvd_mul_left ⟨z.natAbs, habs⟩
  · rintro ⟨q, rfl⟩
    refine ⟨r.num * (q : ℤ), ?_⟩
    have hd0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    push_cast
    calc ((r.den : ℚ) * q) * r = (q : ℚ) * (r * r.den) := by ring
      _ = (q : ℚ) * r.num := by rw [Rat.mul_den_eq_num]
      _ = (r.num : ℚ) * q := mul_comm _ _

private lemma forall_rat_mul_eq_intCast_iff_lcm_dvd {ι : Type*} [Fintype ι] (v : ι → ℚ) (N : ℕ) :
    (∀ i : ι, ∃ z : ℤ, (N : ℚ) * v i = (z : ℚ)) ↔
      (Finset.univ.lcm fun i : ι ↦ (v i).den) ∣ N := by
  simp_rw [rat_mul_eq_intCast_iff_den_dvd]
  exact ⟨fun h ↦ Finset.lcm_dvd fun i _ ↦ h i,
    fun h i ↦ dvd_trans (Finset.dvd_lcm (f := fun j : ι ↦ (v j).den) (Finset.mem_univ i)) h⟩

private lemma lcm_den_pos {ι : Type*} [Fintype ι] (v : ι → ℚ) :
    0 < Finset.univ.lcm (fun i : ι ↦ (v i).den) := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  obtain ⟨i, -, hi0⟩ := Finset.lcm_eq_zero_iff.mp h0
  exact (v i).den_nz hi0

private lemma int_dvd_mul_iff_div_gcd_dvd {m : ℕ} (hm : 0 < m) (A : ℤ) (k : ℕ) :
    (m : ℤ) ∣ (k : ℤ) * A ↔ (m / Nat.gcd m A.natAbs) ∣ k := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
  let g := Nat.gcd m A.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left A.natAbs hm
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_left m A.natAbs
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_right m A.natAbs
  have hm'_eq : m / g = m' := by rw [hm']; exact Nat.mul_div_cancel_left m' hg_pos
  have ha'_eq : A.natAbs / g = a' := by rw [ha']; exact Nat.mul_div_cancel_left a' hg_pos
  have hcop : Nat.Coprime m' a' := by
    rw [← hm'_eq, ← ha'_eq]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  rw [hm'_eq]
  constructor
  · intro hdvd
    have hdvd' : g * m' ∣ g * (k * a') := by
      rwa [← hm', show g * (k * a') = k * (g * a') by ring, ← ha']
    exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd')
  · intro hdvd
    have hlhs : m = g * m' := hm'
    have hrhs : k * A.natAbs = g * (k * a') := by rw [ha']; ring
    rw [hlhs, hrhs]
    exact Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_left hdvd a')

private lemma div_constantUnit_eq_zero (d : PrimeData) (c : ℂˣ) :
    ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
      (Additive.ofMul (d.constantUnit c)) = 0 :=
  AddMonoidHom.mem_ker.mp
    ((ModularForm.ker_modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)).symm ▸
      d.constantUnit_mem_constantUnits c)

/-! ### 3. Orders of Rational Cuspidal Divisors (§8.2, `main.tex:1312-1410`) -/

/-- The zero-sum rational subspace `S = {k ∈ ℚ^n | ∑ i, k i = 0}` (`main.tex:1331`). -/
def zeroSumSpace (d : PrimeData) : Submodule ℚ (Fin d.n → ℚ) where
  carrier := {v : Fin d.n → ℚ | ∑ i : Fin d.n, v i = 0}
  add_mem' {u v} hu hv := by
    change ∑ i, (u i + v i) = 0; rw [Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by change ∑ i, c * v i = 0; rw [← Finset.mul_sum, hv, mul_zero]

/-- Linear bijection `φ : S ≃ₗ[ℚ] S` given by multiplication by `M = Circ(a_0, ..., a_{n-1})` with
explicit inverse `M⁻¹` (`main.tex:1320-1333`). -/
noncomputable def phiZeroSumEquiv (d : PrimeData) : d.zeroSumSpace ≃ₗ[ℚ] d.zeroSumSpace where
  toFun v := ⟨d.matM *ᵥ v.1, d.sum_matM_mulVec_eq_zero v.2⟩
  map_add' u v := Subtype.ext (Matrix.mulVec_add d.matM u.1 v.1)
  map_smul' c v := Subtype.ext (Matrix.mulVec_smul d.matM c v.1)
  invFun w := ⟨d.matM⁻¹ *ᵥ w.1, d.sum_inv_matM_mulVec_eq_zero w.2⟩
  left_inv v := Subtype.ext (by
    dsimp only
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul d.matM d.det_matM_ne_zero.isUnit, one_mulVec])
  right_inv w := Subtype.ext (by
    dsimp only
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv d.matM d.det_matM_ne_zero.isUnit, one_mulVec])

/-- **Proposition (`main.tex:1340-1345`)**: `d.matM` is invertible over `ℚ` with inverse
`Circ(b_0, b_{n-1}, ..., b_1)` where `(d.bernB j : ℂ) = d.bernBComplex j`. -/
theorem prop_matM_inv (d : PrimeData) :
    IsUnit d.matM ∧
      d.matM⁻¹ = Matrix.antiCirculant (fun j ↦ d.bernB (-j)) ∧
      ∀ j : Fin d.n, (d.bernB j : ℂ) = d.bernBComplex j :=
  ⟨d.isUnit_matM, d.inv_matM, d.bernB_cast_complex⟩

/-- Rational exponent congruence predicate from **Proposition `\ref{X1pcongs2}`**
(`main.tex:1374-1378`): `(i) e_i ∈ ℤ`, `(ii) p ∣ ∑ e_i α^{2i}`, `(iii) ∑ e_i = 0`. -/
def SatisfiesX1pCongs2 (d : PrimeData) (e : Fin d.n → ℚ) : Prop :=
  ∃ z : Fin d.n → ℤ,
    (∀ i : Fin d.n, e i = (z i : ℚ)) ∧
    (d.p : ℤ) ∣ (∑ i : Fin d.n, z i * d.α ^ (2 * (i : ℕ))) ∧
    ∑ i : Fin d.n, z i = 0

/-- **Proposition `\ref{X1pcongs2}` (`main.tex:1370-1379`)**: for `e : Fin d.n → ℚ`,
`f(τ) = ∏_{i=0}^{n-1} E_i(τ)^{e_i}` belongs to `F^∞(p)` iff `e` has integer entries satisfying
`p ∣ ∑ e_i α^{2i}` and `∑ e_i = 0` (proved natively via `exists_e_eq_of_mem_F_infty` and
`isUnit_matM`, using `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem X1pcongs2 (d : PrimeData) (e : Fin d.n → ℚ) :
    (∃ hg : ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p)
        (fun τ : ℍ ↦ ∏ i : Fin d.n, d.siegelE i τ ^ (e i : ℂ)),
      d.modularUnitOfEq hg ∈ F_infty d) ↔
      d.SatisfiesX1pCongs2 e := by
  constructor
  · rintro ⟨hg, hinf⟩
    let u : F_infty d := ⟨d.modularUnitOfEq hg, hinf⟩
    obtain ⟨c, e₀, hcong₀, hsum₀, hu_eq⟩ := d.exists_e_eq_of_mem_F_infty u
    let m : ℕ := ∏ i : Fin d.n, (e i).den
    have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ (e i).den_pos
    have hm_dvd (i : Fin d.n) : (e i).den ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    let z : Fin d.n → ℤ := fun i ↦ (e i).num * ((m / (e i).den : ℕ) : ℤ)
    have hz_eq (i : Fin d.n) : (z i : ℚ) = (m : ℚ) * e i := by
      obtain ⟨q, hq⟩ := hm_dvd i
      have hdiv : m / (e i).den = q := by rw [hq]; exact Nat.mul_div_cancel_left q (e i).den_pos
      have hz_i : z i = (e i).num * (q : ℤ) := by
        change (e i).num * ↑(m / (e i).den) = _; rw [hdiv]
      rw [hz_i, hq]; push_cast
      calc ((e i).num : ℚ) * q = (e i * (e i).den) * q := by rw [Rat.mul_den_eq_num]
        _ = ((e i).den * q : ℚ) * e i := by ring
    have hpow_tau (τ : ℍ) :
        (∏ i : Fin d.n, d.siegelE i τ ^ (e i : ℂ)) ^ (m : ℤ) =
          ∏ i : Fin d.n, d.siegelE i τ ^ z i * d.siegelF i τ ^ (0 : Fin d.n → ℤ) i := by
      rw [zpow_natCast, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hE0 := d.siegelE_ne_zero i τ
      simp only [Pi.zero_apply, zpow_zero, mul_one]
      rw [Complex.cpow_def_of_ne_zero hE0, ← Complex.exp_nat_mul]
      have hexp : (m : ℂ) * (Complex.log (d.siegelE i τ) * (e i : ℂ)) =
          Complex.log (d.siegelE i τ) * (z i : ℂ) := by
        have hzC : (z i : ℂ) = (m : ℂ) * (e i : ℂ) := by exact_mod_cast hz_eq i
        rw [hzC]; ring
      rw [hexp, ← Complex.cpow_def_of_ne_zero hE0, Complex.cpow_intCast]
    obtain ⟨hord_um, _⟩ := d.ordsvansX1 z 0 (u.1 ^ (m : ℤ)) fun τ ↦ by
      rw [d.F_p_zpow_apply (m : ℤ) (d.modularUnitOfEq_apply hg τ), hpow_tau τ]
    obtain ⟨hord_u0, _⟩ := d.ordsvansX1 e₀ 0 (d.modularUnitOfX1Congruences hcong₀)
      (d.modularUnitOfX1Congruences_apply hcong₀)
    have hdiv_u : ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul u.1) =
        ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul (d.modularUnitOfX1Congruences hcong₀)) := by
      rw [hu_eq, d.div_mul_F_p, d.div_constantUnit_eq_zero c, zero_add]
    have hMz : d.matM *ᵥ (fun j ↦ (z j : ℚ)) =
        d.matM *ᵥ (fun j ↦ (m : ℚ) * (e₀ j : ℚ)) := by
      ext r
      have h1 := hord_um r
      rw [d.div_zpow_F_p, AddSubgroup.coe_zsmul, WeilDivisor.coeff_zsmul,
        Int.cast_mul, Int.cast_natCast, hdiv_u, hord_u0 r] at h1
      simp only [Pi.zero_apply, Int.cast_zero, zero_div, Finset.sum_const_zero, add_zero] at h1
      simp only [mulVec, dotProduct, matM_apply]
      calc ∑ j : Fin d.n, d.bernA (r + j) * (z j : ℚ)
          = ∑ j : Fin d.n, (z j : ℚ) * d.bernA (r + j) :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = (m : ℚ) * ∑ j : Fin d.n, (e₀ j : ℚ) * d.bernA (r + j) := h1.symm
        _ = ∑ j : Fin d.n, d.bernA (r + j) * ((m : ℚ) * (e₀ j : ℚ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hinv := congrArg (d.matM⁻¹ *ᵥ ·) hMz
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul d.matM d.det_matM_ne_zero.isUnit,
      one_mulVec, one_mulVec] at hinv
    refine ⟨e₀, fun j ↦ ?_, ((d.X1Congruences_def _ _).mp hcong₀).1, hsum₀⟩
    have hj := congrFun hinv j
    rw [hz_eq j] at hj
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne') hj
  · rintro ⟨z, hez, hdvd, hsum⟩
    have hcong : d.X1Congruences z 0 := by
      rw [d.X1Congruences_def]
      refine ⟨hdvd, by simp, ?_⟩
      simp only [Pi.zero_apply, add_zero, ← Finset.mul_sum, hsum, mul_zero]
      exact dvd_zero 12
    have hfn : ∀ τ : ℍ, (∏ i : Fin d.n, d.siegelE i τ ^ (e i : ℂ)) =
        ∏ i : Fin d.n, d.siegelE i τ ^ z i * d.siegelF i τ ^ (0 : Fin d.n → ℤ) i := fun τ ↦ by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hez i, Rat.cast_intCast, Complex.cpow_intCast, Pi.zero_apply, zpow_zero, mul_one]
    have hg : ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p)
        (fun τ : ℍ ↦ ∏ i : Fin d.n, d.siegelE i τ ^ (e i : ℂ)) :=
      d.isModularUnit_of_eq_ef hcong hfn
    refine ⟨hg, (mem_F_infty d).mpr (d.mem_Div_c_infty_iff_coeff_Q_eq_zero.mpr fun r ↦ ?_)⟩
    apply Rat.intCast_injective
    rw [(d.ordsvansX1 z 0 (d.modularUnitOfEq hg) fun τ ↦ by
      rw [d.modularUnitOfEq_apply, hfn]).2 r]
    simp [← Finset.sum_div, ← Int.cast_sum, hsum]

/-- Divisibility criterion in `Div_c^∞(p)` via `M⁻¹` and `SatisfiesX1pCongs2`
(`main.tex:1385-1396`, using `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem nsmul_mem_principalDiv_c_infty_iff (d : PrimeData) (D : Div_c_infty d) (N : ℕ) :
    N • D ∈ d.principalDiv_c_infty ↔
      d.SatisfiesX1pCongs2
        (d.matM⁻¹ *ᵥ fun i ↦ (N : ℚ) *
          (WeilDivisor.coeff (D.1 : WeilDivisor (X1 d.p)) (d.pointP i) : ℚ)) := by
  constructor
  · intro hmem
    obtain ⟨u, hu⟩ := d.mem_principalDiv_c_infty_iff.mp hmem
    obtain ⟨c, z, hcong, hsum, hu_eq⟩ := d.exists_e_eq_of_mem_F_infty u
    obtain ⟨hordP, _⟩ := d.ordsvansX1 z 0 (d.modularUnitOfX1Congruences hcong)
      (d.modularUnitOfX1Congruences_apply hcong)
    have hdiv_u : ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.modularUnitOfX1Congruences hcong)) = (N • D).1 := by
      rw [← hu, hu_eq, d.div_mul_F_p, d.div_constantUnit_eq_zero c, zero_add]
    have hMz : d.matM *ᵥ (fun j ↦ (z j : ℚ)) =
        fun i ↦ (N : ℚ) * (WeilDivisor.coeff (D.1 : WeilDivisor (X1 d.p)) (d.pointP i) : ℚ) := by
      ext i
      have hi := hordP i
      rw [hdiv_u] at hi
      change (WeilDivisor.coeff ((N • D.1 : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointP i) : ℚ) = _ at hi
      rw [AddSubgroup.coe_nsmul, WeilDivisor.coeff_nsmul, Int.cast_mul,
        Int.cast_natCast] at hi
      simp only [Pi.zero_apply, Int.cast_zero, zero_div, Finset.sum_const_zero, add_zero] at hi
      simp only [mulVec, dotProduct, matM_apply]
      exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans hi.symm
    have hinv := congrArg (d.matM⁻¹ *ᵥ ·) hMz
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul d.matM d.det_matM_ne_zero.isUnit,
      one_mulVec] at hinv
    exact ⟨z, fun i ↦ (congrFun hinv i).symm, ((d.X1Congruences_def _ _).mp hcong).1, hsum⟩
  · rintro ⟨z, hz, hdvd, hsum⟩
    have hcong : d.X1Congruences z 0 := by
      rw [d.X1Congruences_def]
      refine ⟨hdvd, by simp, ?_⟩
      simp only [Pi.zero_apply, add_zero, ← Finset.mul_sum, hsum, mul_zero]
      exact dvd_zero 12
    let u0 : F_p d := d.modularUnitOfX1Congruences hcong
    obtain ⟨hordP, hordQ⟩ := d.ordsvansX1 z 0 u0 (d.modularUnitOfX1Congruences_apply hcong)
    have hQ0 (j : Fin d.n) :
        WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul u0) : Div_c d) : WeilDivisor (X1 d.p)) (d.pointQ j) = 0 := by
      apply Rat.intCast_injective
      rw [hordQ j]
      simp [← Finset.sum_div, ← Int.cast_sum, hsum]
    have hu_inf : u0 ∈ F_infty d :=
      (mem_F_infty d).mpr (d.mem_Div_c_infty_iff_coeff_Q_eq_zero.mpr hQ0)
    refine d.mem_principalDiv_c_infty_iff.mpr ⟨⟨u0, hu_inf⟩, ?_⟩
    have hMz : d.matM *ᵥ (fun j ↦ (z j : ℚ)) =
        fun i ↦ (N : ℚ) * (WeilDivisor.coeff (D.1 : WeilDivisor (X1 d.p)) (d.pointP i) : ℚ) := by
      have hz_vec : (fun j ↦ (z j : ℚ)) =
          d.matM⁻¹ *ᵥ fun i ↦ (N : ℚ) *
            (WeilDivisor.coeff (D.1 : WeilDivisor (X1 d.p)) (d.pointP i) : ℚ) :=
        funext fun j ↦ (hz j).symm
      rw [hz_vec, mulVec_mulVec, Matrix.mul_nonsing_inv d.matM d.det_matM_ne_zero.isUnit,
        one_mulVec]
    refine d.Div_c_ext_P_Q (fun i ↦ Rat.intCast_injective ?_) (fun j ↦ ?_)
    · rw [hordP i]
      simp only [Pi.zero_apply, Int.cast_zero, zero_div, Finset.sum_const_zero, add_zero]
      change _ = (WeilDivisor.coeff ((N • D.1 : Div_c d) : WeilDivisor (X1 d.p))
        (d.pointP i) : ℚ)
      rw [AddSubgroup.coe_nsmul, WeilDivisor.coeff_nsmul, Int.cast_mul,
        Int.cast_natCast, ← congrFun hMz i]
      simp only [mulVec, dotProduct, matM_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · rw [hQ0 j]
      change 0 = WeilDivisor.coeff ((N • D.1 : Div_c d) : WeilDivisor (X1 d.p)) (d.pointQ j)
      rw [AddSubgroup.coe_nsmul, WeilDivisor.coeff_nsmul,
        d.mem_Div_c_infty_iff_coeff_Q_eq_zero.mp D.2 j, mul_zero]

/-- Finiteness of `C_1_infty d`. -/
theorem finite_C_1_infty (d : PrimeData) : Finite (C_1_infty d) := by
  have := d.finite_C_1
  exact Finite.of_injective (d.C_1_Q_to_C_1.comp d.C_1_infty_to_C_1_Q)
    (d.C_1_Q_to_C_1_injective.comp d.C_1_infty_to_C_1_Q_injective)

/-- Equality of additive orders of `[D]` across `C_1^∞(p)`, `C_1(p)(ℚ)`, `C_1(p)`, and
`Pic⁰(X₁(p))` (`main.tex:1391`). -/
theorem addOrderOf_C_1_infty_eq_picZero (d : PrimeData) (x : C_1_infty d) :
    addOrderOf (d.C_1_infty_equiv_C_1_rat x) = addOrderOf x ∧
      addOrderOf ((d.C_1_Q_to_C_1.comp d.C_1_infty_to_C_1_Q) x) = addOrderOf x ∧
      addOrderOf (d.C_1_toPicZero ((d.C_1_Q_to_C_1.comp d.C_1_infty_to_C_1_Q) x)) = addOrderOf x :=
  ⟨addOrderOf_injective d.C_1_infty_equiv_C_1_rat.toAddMonoidHom
      d.C_1_infty_equiv_C_1_rat.injective x,
    addOrderOf_injective (d.C_1_Q_to_C_1.comp d.C_1_infty_to_C_1_Q)
      (d.C_1_Q_to_C_1_injective.comp d.C_1_infty_to_C_1_Q_injective) x,
    addOrderOf_injective (d.C_1_toPicZero.comp (d.C_1_Q_to_C_1.comp d.C_1_infty_to_C_1_Q))
      (d.C_1_toPicZero_injective.comp
        (d.C_1_Q_to_C_1_injective.comp d.C_1_infty_to_C_1_Q_injective)) x⟩

/-- **Proposition (`main.tex:1390-1396`)**: for `D ∈ Div_c^∞(p)`, the order of `[D]` in
`C_1^∞(p) ≃+ C_1(p)(ℚ) ↪ Pic⁰(X₁(p))` is the least positive integer `N` such that
`M⁻¹ *ᵥ (N • dVec)` satisfies `SatisfiesX1pCongs2` (using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem isLeast_addOrderOf_C_1_infty (d : PrimeData) (D : Div_c_infty d) :
    IsLeast
      {N : ℕ | 0 < N ∧
        d.SatisfiesX1pCongs2
          (d.matM⁻¹ *ᵥ fun i ↦ (N : ℚ) *
            (WeilDivisor.coeff (D.1 : WeilDivisor (X1 d.p)) (d.pointP i) : ℚ))}
      (addOrderOf (QuotientAddGroup.mk D : C_1_infty d)) := by
  let x : C_1_infty d := QuotientAddGroup.mk D
  have hfin : Finite (C_1_infty d) := d.finite_C_1_infty
  have : Fintype (C_1_infty d) := Fintype.ofFinite (C_1_infty d)
  have hpos : 0 < addOrderOf x := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x)
  have hiff (N : ℕ) : d.SatisfiesX1pCongs2
      (d.matM⁻¹ *ᵥ fun i ↦ (N : ℚ) *
        (WeilDivisor.coeff (D.1 : WeilDivisor (X1 d.p)) (d.pointP i) : ℚ)) ↔
      N • x = 0 := by
    rw [← d.nsmul_mem_principalDiv_c_infty_iff D N]
    exact (QuotientAddGroup.eq_zero_iff (N • D)).symm
  refine ⟨⟨hpos, (hiff _).mpr (addOrderOf_nsmul_eq_zero x)⟩, ?_⟩
  rintro N ⟨hNpos, hN⟩
  exact Nat.le_of_dvd hNpos (addOrderOf_dvd_of_nsmul_eq_zero ((hiff N).mp hN))

/-- The rational cuspidal divisor `D' = P_0 - P_{n-1} ∈ Div_c^∞(p)` (`main.tex:1398`). -/
noncomputable def divisorDPrime (d : PrimeData) : Div_c_infty d :=
  ⟨⟨WeilDivisor.ofPoint (d.pointP 0) - WeilDivisor.ofPoint (d.pointP d.lastIdx), by
    rw [mem_Div_c]
    refine ⟨by simp [WeilDivisor.degree_sub, WeilDivisor.degree_ofPoint], fun x hx ↦ ?_⟩
    classical
    rw [Finset.mem_coe, sub_eq_add_neg] at hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
    · rw [WeilDivisor.support_ofPoint, Finset.mem_singleton] at h1
      rw [h1, d.pointP_def]; exact ⟨_, rfl⟩
    · rw [Finsupp.support_neg, WeilDivisor.support_ofPoint, Finset.mem_singleton] at h2
      rw [h2, d.pointP_def]; exact ⟨_, rfl⟩⟩, by
    rw [d.mem_Div_c_infty_iff_coeff_Q_eq_zero]
    intro j
    rw [WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ 0 j).symm,
      WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ d.lastIdx j).symm, sub_self]⟩

@[simp]
theorem divisorDPrime_coe (d : PrimeData) :
    ((d.divisorDPrime : Div_c_infty d).1 : WeilDivisor (X1 d.p)) =
      WeilDivisor.ofPoint (d.pointP 0) - WeilDivisor.ofPoint (d.pointP d.lastIdx) := by rfl

/-- Rational inverse difference vector `c_i = b_{-i} - b_{1-i}` (`main.tex:1401-1405`). -/
noncomputable def coeffC (d : PrimeData) (i : Fin d.n) : ℚ :=
  d.bernB (-i) - d.bernB (1 - i)

theorem coeffC_cases (d : PrimeData) :
    d.coeffC 0 = d.bernB 0 - d.bernB 1 ∧
      d.coeffC 1 = d.bernB d.lastIdx - d.bernB 0 ∧
      ∀ i : Fin d.n, 2 ≤ (i : ℕ) →
        d.coeffC i = d.bernB (-i) - d.bernB (1 - i) := by
  refine ⟨by simp [coeffC], ?_, fun _ _ ↦ rfl⟩
  have hneg1 : (-1 : Fin d.n) = d.lastIdx := by
    apply Fin.ext
    rw [Fin.val_neg', Fin.val_one' d.n, Nat.mod_eq_of_lt d.two_le_n,
      Nat.mod_eq_of_lt (Nat.sub_lt d.n_pos Nat.one_pos), val_lastIdx]
  simp [coeffC, hneg1]

private lemma inv_matM_mulVec_divisorDPrime (d : PrimeData) (N : ℕ) :
    (d.matM⁻¹ *ᵥ fun j ↦ (N : ℚ) *
      (WeilDivisor.coeff (d.divisorDPrime.1 : WeilDivisor (X1 d.p)) (d.pointP j) : ℚ)) =
      fun i ↦ (N : ℚ) * d.coeffC i := by
  have hlast_ne : d.lastIdx ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; dsimp at hv
    have := d.two_le_n; omega
  have hneg1 : d.lastIdx = -1 := by
    apply Fin.ext
    rw [val_lastIdx, Fin.val_neg', Fin.val_one' d.n, Nat.mod_eq_of_lt d.two_le_n,
      Nat.mod_eq_of_lt (Nat.sub_lt d.n_pos Nat.one_pos)]
  ext i
  rw [d.inv_matM_mulVec_apply]
  have hcoeff (j : Fin d.n) :
      (WeilDivisor.coeff (d.divisorDPrime.1 : WeilDivisor (X1 d.p)) (d.pointP j) : ℚ) =
        (if j = 0 then 1 else 0) - (if j = d.lastIdx then 1 else 0) := by
    change (WeilDivisor.coeff
      (WeilDivisor.ofPoint (d.pointP 0) - WeilDivisor.ofPoint (d.pointP d.lastIdx))
      (d.pointP j) : ℚ) = _
    rw [WeilDivisor.coeff_sub, Int.cast_sub]
    congr 1
    · by_cases hj : j = 0
      · subst hj; simp [WeilDivisor.coeff_ofPoint_self]
      · simp [hj, WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hj (d.pointP_injective h))]
    · by_cases hj : j = d.lastIdx
      · subst hj; simp [WeilDivisor.coeff_ofPoint_self]
      · simp [hj, WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hj (d.pointP_injective h))]
  simp only [hcoeff, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [coeffC, hneg1, show -(i + 0) = -i by abel, show -(i + -1) = 1 - i by abel]
  ring

/-- Least common multiple `L` of the denominators of `c_0, ..., c_{n-1}` (`main.tex:1406`). -/
noncomputable def lcmDenC (d : PrimeData) : ℕ :=
  Finset.univ.lcm (fun j : Fin d.n ↦ (d.coeffC j).den)

/-- Integer numerator `L * c_i ∈ ℤ` (`main.tex:1406`). -/
noncomputable def lcInt (d : PrimeData) (i : Fin d.n) : ℤ :=
  (d.coeffC i).num * ((d.lcmDenC / (d.coeffC i).den : ℕ) : ℤ)

theorem lcInt_cast_rat (d : PrimeData) (i : Fin d.n) :
    (d.lcInt i : ℚ) = (d.lcmDenC : ℚ) * d.coeffC i := by
  obtain ⟨q, hq⟩ := Finset.dvd_lcm (f := fun j : Fin d.n ↦ (d.coeffC j).den) (Finset.mem_univ i)
  have hdiv : d.lcmDenC / (d.coeffC i).den = q := by
    rw [lcmDenC, hq]; exact Nat.mul_div_cancel_left q (d.coeffC i).den_pos
  have hlc : d.lcInt i = (d.coeffC i).num * (q : ℤ) := by
    change (d.coeffC i).num * ↑(d.lcmDenC / (d.coeffC i).den) = _; rw [hdiv]
  rw [hlc, lcmDenC, hq]; push_cast
  calc ((d.coeffC i).num : ℚ) * q = (d.coeffC i * (d.coeffC i).den) * q := by
        rw [Rat.mul_den_eq_num]
    _ = ((d.coeffC i).den * q : ℚ) * d.coeffC i := by ring

/-- The integer `T = ∑_{i=0}^{n-1} (L c_i) α^{2i}` (`main.tex:1406`). -/
noncomputable def sumTCoeffC (d : PrimeData) : ℤ :=
  ∑ i : Fin d.n, d.lcInt i * d.α ^ (2 * (i : ℕ))

/-- **Proposition (`main.tex:1399-1407`)**: the order of `[P_0 - P_{n-1}]` in `C_1^∞(p) ≃+
C_1(p)(ℚ)` (and in `Pic⁰(X₁(p))`) is `(p / gcd(p, |T|)) * L` (using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem addOrderOf_divisorDPrime_eq (d : PrimeData) :
    addOrderOf (QuotientAddGroup.mk d.divisorDPrime : C_1_infty d) =
      (d.p / Nat.gcd d.p d.sumTCoeffC.natAbs) * d.lcmDenC ∧
    addOrderOf (d.C_1_infty_equiv_C_1_rat (QuotientAddGroup.mk d.divisorDPrime)) =
      (d.p / Nat.gcd d.p d.sumTCoeffC.natAbs) * d.lcmDenC := by
  let M_ord : ℕ := (d.p / Nat.gcd d.p d.sumTCoeffC.natAbs) * d.lcmDenC
  have hL_pos : 0 < d.lcmDenC := lcm_den_pos d.coeffC
  have hg_dvd : Nat.gcd d.p d.sumTCoeffC.natAbs ∣ d.p := Nat.gcd_dvd_left _ _
  have hg_pos : 0 < Nat.gcd d.p d.sumTCoeffC.natAbs :=
    Nat.gcd_pos_of_pos_left _ d.hp.pos
  have hp_div_pos : 0 < d.p / Nat.gcd d.p d.sumTCoeffC.natAbs :=
    Nat.div_pos (Nat.le_of_dvd d.hp.pos hg_dvd) hg_pos
  have hM_pos : 0 < M_ord := Nat.mul_pos hp_div_pos hL_pos
  have hsumC : ∑ i : Fin d.n, d.coeffC i = 0 := by
    simp only [coeffC, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin d.n, d.bernB (-i)) = ∑ j : Fin d.n, d.bernB j :=
      Fintype.sum_equiv (Equiv.neg (Fin d.n)) (fun i ↦ d.bernB (-i)) d.bernB fun _ ↦ rfl
    have h2 : (∑ i : Fin d.n, d.bernB (1 - i)) = ∑ j : Fin d.n, d.bernB j :=
      Fintype.sum_equiv ((Equiv.neg (Fin d.n)).trans (Equiv.addLeft 1))
        (fun i ↦ d.bernB (1 - i)) d.bernB fun i ↦ by
          change d.bernB (1 - i) = d.bernB (1 + -i)
          rw [sub_eq_add_neg]
    rw [h1, h2, sub_self]
  have hsum_lc : ∑ i : Fin d.n, d.lcInt i = 0 := by
    apply Rat.intCast_injective
    push_cast
    simp_rw [d.lcInt_cast_rat, ← Finset.mul_sum, hsumC, mul_zero]
  have hiff_M (N : ℕ) :
      d.SatisfiesX1pCongs2 (fun i ↦ (N : ℚ) * d.coeffC i) ↔ M_ord ∣ N := by
    constructor
    · rintro ⟨z, hz, hdvd, -⟩
      have hL_dvd : d.lcmDenC ∣ N :=
        (forall_rat_mul_eq_intCast_iff_lcm_dvd d.coeffC N).mp fun i ↦ ⟨z i, hz i⟩
      obtain ⟨k, rfl⟩ := hL_dvd
      have hzk (i : Fin d.n) : z i = (k : ℤ) * d.lcInt i := by
        apply Rat.intCast_injective
        rw [← hz i, Int.cast_mul, Int.cast_natCast, d.lcInt_cast_rat]
        push_cast; ring
      have hdvdT : (d.p : ℤ) ∣ (k : ℤ) * d.sumTCoeffC := by
        simpa [sumTCoeffC, hzk, mul_assoc, ← Finset.mul_sum] using hdvd
      have hk_dvd := (int_dvd_mul_iff_div_gcd_dvd d.hp.pos d.sumTCoeffC k).mp hdvdT
      rw [mul_comm d.lcmDenC k]
      exact Nat.mul_dvd_mul_right hk_dvd d.lcmDenC
    · rintro ⟨q, rfl⟩
      let k : ℕ := (d.p / Nat.gcd d.p d.sumTCoeffC.natAbs) * q
      have hN_eq : M_ord * q = k * d.lcmDenC := by dsimp [M_ord, k]; ring
      refine ⟨fun i ↦ (k : ℤ) * d.lcInt i, fun i ↦ ?_, ?_, ?_⟩
      · rw [hN_eq, Int.cast_mul, Int.cast_natCast, d.lcInt_cast_rat]; push_cast; ring
      · have hk_dvd : (d.p / Nat.gcd d.p d.sumTCoeffC.natAbs) ∣ k := dvd_mul_right _ q
        have hdvdT := (int_dvd_mul_iff_div_gcd_dvd d.hp.pos d.sumTCoeffC k).mpr hk_dvd
        simpa [sumTCoeffC, mul_assoc, ← Finset.mul_sum] using hdvdT
      · simp_rw [← Finset.mul_sum, hsum_lc, mul_zero]
  have hleast := d.isLeast_addOrderOf_C_1_infty d.divisorDPrime
  have hleast' : IsLeast {N : ℕ | 0 < N ∧ M_ord ∣ N} M_ord :=
    ⟨⟨hM_pos, dvd_rfl⟩, fun N ⟨hNpos, hdvd⟩ ↦ Nat.le_of_dvd hNpos hdvd⟩
  have hset_eq :
      {N : ℕ | 0 < N ∧
        d.SatisfiesX1pCongs2
          (d.matM⁻¹ *ᵥ fun i ↦ (N : ℚ) *
            (WeilDivisor.coeff (d.divisorDPrime.1 : WeilDivisor (X1 d.p)) (d.pointP i) : ℚ))} =
      {N : ℕ | 0 < N ∧ M_ord ∣ N} := by
    ext N
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, d.inv_matM_mulVec_divisorDPrime N, hiff_M N]
  rw [hset_eq] at hleast
  have hord := hleast.unique hleast'
  exact ⟨hord, (d.addOrderOf_C_1_infty_eq_picZero _).1.trans hord⟩

/-! ### 4. Basis Coordinates and Order of $D = P_0 - Q_0$ (§8.3, `main.tex:1412-1496`) -/

/-- Basis coordinate `C_1 = (e_{n-1} + ∑_{i=0}^{n-2} α^{2i+2} e_i) / p` from **Lemma
(`main.tex:1422`)**. -/
def efCoordC1 (d : PrimeData) (e : Fin d.n → ℤ) : ℤ :=
  (e d.lastIdx + ∑ i : Fin (d.n - 1), d.α ^ (2 * i.1 + 2) * e ⟨i.1, by omega⟩) / (d.p : ℤ)

theorem p_dvd_efCoordC1_num (d : PrimeData) {e f : Fin d.n → ℤ} (hcong : d.X1Congruences e f) :
    (d.p : ℤ) ∣ (e d.lastIdx + ∑ i : Fin (d.n - 1), d.α ^ (2 * i.1 + 2) * e ⟨i.1, by omega⟩) := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
  have he0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d.p).mpr
    ((d.X1Congruences_def _ _).mp hcong).1
  have hmul : ((e d.lastIdx + ∑ i : Fin (d.n - 1),
        d.α ^ (2 * i.1 + 2) * e ⟨i.1, by omega⟩ : ℤ) : ZMod d.p) *
      (d.α : ZMod d.p) ^ (2 * (d.n - 1)) = 0 := by
    push_cast at he0 ⊢
    rw [add_mul, Finset.sum_mul]
    have hsum_eq : (∑ x : Fin (d.n - 1),
          (d.α : ZMod d.p) ^ (2 * x.1 + 2) * (e ⟨x.1, by omega⟩ : ZMod d.p) *
            (d.α : ZMod d.p) ^ (2 * (d.n - 1))) =
        ∑ j ∈ Finset.univ.erase d.lastIdx,
          (e j : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * j.1) := by
      refine Finset.sum_bij (fun x _ ↦ ⟨x.1, by omega⟩)
        (fun x _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
          have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; dsimp at hv; omega,
          Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b hb ↦ ⟨⟨b.1, by
          have hne : b ≠ d.lastIdx := (Finset.mem_erase.mp hb).1
          have : b.1 ≠ d.n - 1 := fun h ↦ hne (Fin.ext (by rw [val_lastIdx]; exact h))
          have := b.isLt; omega⟩, Finset.mem_univ _, rfl⟩)
        fun x _ ↦ by
          dsimp
          rw [show (d.α : ZMod d.p) ^ (2 * x.1 + 2) * (e ⟨x.1, by omega⟩ : ZMod d.p) *
              (d.α : ZMod d.p) ^ (2 * (d.n - 1)) =
            (e ⟨x.1, by omega⟩ : ZMod d.p) *
              ((d.α : ZMod d.p) ^ (2 * x.1 + 2) * (d.α : ZMod d.p) ^ (2 * (d.n - 1))) by ring,
            d.alpha_pow_two_mul_add_two_mul_n_sub_one]
    have hlast_pow : (e d.lastIdx : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * (d.n - 1)) =
        (e d.lastIdx : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * d.lastIdx.1) := by
      rw [val_lastIdx]
    rw [hlast_pow, hsum_eq,
      Finset.add_sum_erase Finset.univ
        (fun j : Fin d.n ↦ (e j : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * j.1))
        (Finset.mem_univ d.lastIdx)]
    exact he0
  exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ d.alpha_zmod_ne_zero)

theorem mul_efCoordC1 (d : PrimeData) {e f : Fin d.n → ℤ} (hcong : d.X1Congruences e f) :
    (d.p : ℤ) * d.efCoordC1 e =
      e d.lastIdx + ∑ i : Fin (d.n - 1), d.α ^ (2 * i.1 + 2) * e ⟨i.1, by omega⟩ :=
  Int.mul_ediv_cancel' (d.p_dvd_efCoordC1_num hcong)

/-- Basis coordinate `C_2` from **Lemma (`main.tex:1423`)**. -/
def efCoordC2Num (d : PrimeData) (e f : Fin d.n → ℤ) : ℤ :=
  f d.lastIdx + d.efCoordC1 e * d.β * (d.p : ℤ) -
    (∑ i ∈ (Finset.univ : Finset (Fin (d.n - 1))).erase ⟨0, by have := d.two_le_n; omega⟩,
      f ⟨i.1, by omega⟩ *
        (-(d.α ^ (2 * i.1 + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * i.1 + 2) - 1))) -
    ∑ i : Fin (d.n - 1), (d.p : ℤ) * e ⟨i.1, by omega⟩ * (d.α ^ (2 * i.1 + 2) - 1)

/-- Exponent `c₂` of `H_{n-1}` in the `G_i, H_j` expansion of `∏ E_i^{e_i} F_j^{f_j}`. -/
def efCoordC2 (d : PrimeData) (e f : Fin d.n → ℤ) : ℤ :=
  d.efCoordC2Num e f / (12 * (d.p : ℤ))

theorem twelve_mul_p_dvd_efCoordC2Num (d : PrimeData) {e f : Fin d.n → ℤ}
    (hf0 : f 0 = 0) (hcong : d.X1Congruences e f) :
    12 * (d.p : ℤ) ∣ d.efCoordC2Num e f := by
  obtain ⟨he_dvd, hf_dvd, h12_dvd⟩ := (d.X1Congruences_def _ _).mp hcong
  let z0 : Fin (d.n - 1) := ⟨0, by have := d.two_le_n; omega⟩
  have hsum_f_erase :
      (∑ i ∈ (Finset.univ : Finset (Fin (d.n - 1))).erase z0,
        f ⟨i.1, by omega⟩ *
          (-(d.α ^ (2 * i.1 + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * i.1 + 2) - 1))) =
      ∑ i : Fin (d.n - 1),
        f ⟨i.1, by omega⟩ *
          (-(d.α ^ (2 * i.1 + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * i.1 + 2) - 1)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
    have hz0 : f ⟨z0.1, by omega⟩ = 0 := hf0
    rw [hz0, zero_mul, zero_add]
  have hp_dvd : (d.p : ℤ) ∣ d.efCoordC2Num e f := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
    have hf_z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d.p).mpr hf_dvd
    have hmul : ((d.efCoordC2Num e f : ℤ) : ZMod d.p) *
        (d.α : ZMod d.p) ^ (2 * (d.n - 1)) = 0 := by
      rw [efCoordC2Num, hsum_f_erase]
      push_cast at hf_z ⊢
      simp only [CharP.cast_eq_zero, mul_zero, zero_mul, add_zero, sub_zero, Finset.sum_const_zero,
        mul_neg, Finset.sum_neg_distrib]
      rw [sub_neg_eq_add, add_mul, Finset.sum_mul]
      have hsum_eq : (∑ x : Fin (d.n - 1),
            (f ⟨x.1, by omega⟩ : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * x.1 + 2) *
              (d.α : ZMod d.p) ^ (2 * (d.n - 1))) =
          ∑ j ∈ Finset.univ.erase d.lastIdx,
            (f j : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * j.1) := by
        refine Finset.sum_bij (fun x _ ↦ ⟨x.1, by omega⟩)
          (fun x _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
            have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; dsimp at hv; omega,
            Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b hb ↦ ⟨⟨b.1, by
            have hne : b ≠ d.lastIdx := (Finset.mem_erase.mp hb).1
            have : b.1 ≠ d.n - 1 := fun h ↦ hne (Fin.ext (by rw [val_lastIdx]; exact h))
            have := b.isLt; omega⟩, Finset.mem_univ _, rfl⟩)
          fun x _ ↦ by
            dsimp
            rw [mul_assoc, d.alpha_pow_two_mul_add_two_mul_n_sub_one]
      have hlast_pow : (f d.lastIdx : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * (d.n - 1)) =
          (f d.lastIdx : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * d.lastIdx.1) := by
        rw [val_lastIdx]
      rw [hlast_pow, hsum_eq,
        Finset.add_sum_erase Finset.univ
          (fun j : Fin d.n ↦ (f j : ZMod d.p) * (d.α : ZMod d.p) ^ (2 * j.1))
          (Finset.mem_univ d.lastIdx)]
      exact hf_z
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ d.alpha_zmod_ne_zero)
  have h12 : (12 : ℤ) ∣ d.efCoordC2Num e f := by
    have hsplit_ef : (∑ j : Fin d.n, ((d.p : ℤ) * e j + f j)) =
        ((d.p : ℤ) * e d.lastIdx + f d.lastIdx) +
          ∑ i : Fin (d.n - 1), ((d.p : ℤ) * e ⟨i.1, by omega⟩ + f ⟨i.1, by omega⟩) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d.lastIdx)]
      congr 1
      symm
      refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩)
        (fun i _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
          have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; dsimp at hv; omega,
          Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b hb ↦ ⟨⟨b.1, by
          have hne : b ≠ d.lastIdx := (Finset.mem_erase.mp hb).1
          have : b.1 ≠ d.n - 1 := fun h ↦ hne (Fin.ext (by rw [val_lastIdx]; exact h))
          have := b.isLt; omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hdiff : d.efCoordC2Num e f - ∑ j : Fin d.n, ((d.p : ℤ) * e j + f j) =
        -((d.p : ℤ) - d.β) * e d.lastIdx +
          ∑ i : Fin (d.n - 1),
            (-((d.p : ℤ) - d.β) * d.α ^ (2 * i.1 + 2) * e ⟨i.1, by omega⟩ -
              ((d.p : ℤ) * d.β - 1) * (d.α ^ (2 * i.1 + 2) - 1) * f ⟨i.1, by omega⟩) := by
      rw [efCoordC2Num, hsum_f_erase,
        show d.efCoordC1 e * d.β * (d.p : ℤ) = d.β * ((d.p : ℤ) * d.efCoordC1 e) by ring,
        d.mul_efCoordC1 hcong, hsplit_ef, mul_add, Finset.mul_sum]
      have hsums :
          (∑ i : Fin (d.n - 1), d.β * (d.α ^ (2 * i.1 + 2) * e ⟨i.1, by omega⟩)) -
            (∑ i : Fin (d.n - 1), f ⟨i.1, by omega⟩ *
              (-(d.α ^ (2 * i.1 + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * i.1 + 2) - 1))) -
            (∑ i : Fin (d.n - 1), (d.p : ℤ) * e ⟨i.1, by omega⟩ * (d.α ^ (2 * i.1 + 2) - 1)) -
            (∑ i : Fin (d.n - 1), ((d.p : ℤ) * e ⟨i.1, by omega⟩ + f ⟨i.1, by omega⟩)) =
          ∑ i : Fin (d.n - 1),
            (-((d.p : ℤ) - d.β) * d.α ^ (2 * i.1 + 2) * e ⟨i.1, by omega⟩ -
              ((d.p : ℤ) * d.β - 1) * (d.α ^ (2 * i.1 + 2) - 1) * f ⟨i.1, by omega⟩) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linear_combination hsums
    have hrhs_dvd : (12 : ℤ) ∣ d.efCoordC2Num e f - ∑ j : Fin d.n, ((d.p : ℤ) * e j + f j) := by
      rw [hdiff]
      refine dvd_add ?_ (Finset.dvd_sum fun i _ ↦ dvd_sub ?_ ?_)
      · exact (dvd_neg.mpr d.twelve_dvd_p_sub_beta).mul_right _
      · exact ((dvd_neg.mpr d.twelve_dvd_p_sub_beta).mul_right _).mul_right _
      · exact (d.twelve_dvd_p_mul_beta_sub_one.mul_right _).mul_right _
    have := dvd_add hrhs_dvd h12_dvd
    rwa [sub_add_cancel] at this
  have hc12 : Nat.Coprime 12 d.p := by
    have hp2 : ¬ 2 ∣ d.p := fun h ↦ by
      rcases d.hp.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> [omega; (have := d.hp5; omega)]
    have hp3 : ¬ 3 ∣ d.p := fun h ↦ by
      rcases d.hp.eq_one_or_self_of_dvd 3 h with h1 | h3 <;> [omega; (have := d.hp5; omega)]
    have hc2 : Nat.Coprime 2 d.p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hp2
    have hc3 : Nat.Coprime 3 d.p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hp3
    simpa using (hc2.pow_left 2).mul_left hc3
  have h12_abs : 12 ∣ (d.efCoordC2Num e f).natAbs :=
    Int.ofNat_dvd_left.mp (by simpa using h12)
  have hp_abs : d.p ∣ (d.efCoordC2Num e f).natAbs :=
    Int.ofNat_dvd_left.mp hp_dvd
  have hmul_abs : 12 * d.p ∣ (d.efCoordC2Num e f).natAbs :=
    hc12.mul_dvd_of_dvd_of_dvd h12_abs hp_abs
  simpa using Int.ofNat_dvd_left.mpr hmul_abs

theorem mul_efCoordC2 (d : PrimeData) {e f : Fin d.n → ℤ}
    (hf0 : f 0 = 0) (hcong : d.X1Congruences e f) :
    12 * (d.p : ℤ) * d.efCoordC2 e f = d.efCoordC2Num e f :=
  Int.mul_ediv_cancel' (d.twelve_mul_p_dvd_efCoordC2Num hf0 hcong)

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

/-- **Lemma (`main.tex:1415-1425`)**: for integer exponents `(e, f)` with `f 0 = 0` satisfying
`d.X1Congruences e f`, `∏_{i=0}^{n-1} E_i^{e_i} F_i^{f_i}` equals
`(∏_{i=0}^{n-2} G_i^{e_i}) * (∏_{j=1}^{n-2} H_j^{f_j}) * G_{n-1}^{C_1} * H_{n-1}^{C_2}` with
`C_1 = d.efCoordC1 e` and `C_2 = d.efCoordC2 e f`. -/
theorem prod_siegelEF_eq_prod_GH (d : PrimeData) {e f : Fin d.n → ℤ}
    (hf0 : f 0 = 0) (hcong : d.X1Congruences e f) (τ : ℍ) :
    (∏ i : Fin d.n, d.siegelE i τ ^ e i * d.siegelF i τ ^ f i) =
      (∏ i : Fin (d.n - 1),
          d.unitG ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ ^
            e ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩) *
        (∏ j ∈ (Finset.univ : Finset (Fin (d.n - 1))).erase ⟨0, Nat.sub_pos_of_lt d.two_le_n⟩,
          d.unitH ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ ^
            f ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩) *
        d.unitG d.lastIdx τ ^ d.efCoordC1 e *
        d.unitH d.lastIdx τ ^ d.efCoordC2 e f := by
  let z0 : Fin (d.n - 1) := ⟨0, Nat.sub_pos_of_lt d.two_le_n⟩
  have hG_exp (i : Fin (d.n - 1)) :
      (d.p : ℤ) * (d.α ^ (2 * i.1 + 2) - 1) * e ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ =
      (d.p : ℤ) * e ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ *
        (d.α ^ (2 * i.1 + 2) - 1) := by ring
  have hexpE :
      (∑ i : Fin (d.n - 1), -(d.α ^ (2 * i.1 + 2)) *
          e ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩) +
        (d.p : ℤ) * d.efCoordC1 e = e d.lastIdx := by
    rw [d.mul_efCoordC1 hcong]; simp only [neg_mul, Finset.sum_neg_distrib]; ring
  have hexpF :
      (∑ i : Fin (d.n - 1), (d.p : ℤ) * e ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ *
          (d.α ^ (2 * i.1 + 2) - 1)) +
      (∑ j : Fin (d.n - 1), f ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ *
        (-(d.α ^ (2 * j.1 + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * j.1 + 2) - 1))) +
      ((-d.β * (d.p : ℤ)) * d.efCoordC1 e) +
      (12 * (d.p : ℤ) * d.efCoordC2 e f) = f d.lastIdx := by
    rw [d.mul_efCoordC2 hf0 hcong, efCoordC2Num]
    have herase_f :
        (∑ i ∈ (Finset.univ : Finset (Fin (d.n - 1))).erase z0,
          f ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ *
            (-(d.α ^ (2 * i.1 + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * i.1 + 2) - 1))) =
        ∑ j : Fin (d.n - 1), f ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ *
          (-(d.α ^ (2 * j.1 + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * j.1 + 2) - 1)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
      have hz0 : f ⟨z0.1, z0.isLt.trans_le (Nat.sub_le d.n 1)⟩ = 0 := hf0
      rw [hz0, zero_mul, zero_add]
    rw [herase_f]; ring
  have hr4 (a b c x : ℂ) : (a * b) * (c * x) = c * x * a * b := by ring
  have hr8 (a b c x y u v w : ℂ) :
      (a * b * c) * (x * y) * (u * v) * w = a * x * (b * u) * (c * y * v * w) := by ring
  have hE0 := d.siegelE_ne_zero d.lastIdx τ
  have hF0 := d.siegelF_ne_zero d.lastIdx τ
  have hH_full :
      (∏ j ∈ (Finset.univ : Finset (Fin (d.n - 1))).erase z0,
        d.unitH ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ ^
          f ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩) =
      ∏ j : Fin (d.n - 1),
        d.unitH ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ ^
          f ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0)]
    have hz0 : f ⟨z0.1, z0.isLt.trans_le (Nat.sub_le d.n 1)⟩ = 0 := hf0
    rw [hz0, zpow_zero, one_mul]
  rw [hH_full]
  have hG_term (i : Fin (d.n - 1)) :
      d.unitG ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ ^
        e ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ =
        d.siegelE ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ ^
            e ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ *
          d.siegelE d.lastIdx τ ^
            (-(d.α ^ (2 * i.1 + 2)) * e ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩) *
          d.siegelF d.lastIdx τ ^
            ((d.p : ℤ) * e ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ *
              (d.α ^ (2 * i.1 + 2) - 1)) := by
    rw [d.unitG_of_lt i.isLt, mul_zpow, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul]
    dsimp; rw [hG_exp i]
  have hH_term (j : Fin (d.n - 1)) :
      d.unitH ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ ^
        f ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ =
        d.siegelF ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ ^
            f ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ *
          d.siegelF d.lastIdx τ ^
            (f ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ *
              (-(d.α ^ (2 * j.1 + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * j.1 + 2) - 1))) := by
    rw [d.unitH_of_lt j.isLt, mul_zpow, ← _root_.zpow_mul]; dsimp
    rw [mul_comm _ (f ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩)]
  simp_rw [hG_term, hH_term]
  have hsplit_prod : (∏ i : Fin d.n, d.siegelE i τ ^ e i * d.siegelF i τ ^ f i) =
      (∏ i : Fin (d.n - 1), d.siegelE ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ ^
          e ⟨i.1, i.isLt.trans_le (Nat.sub_le d.n 1)⟩) *
        (∏ j : Fin (d.n - 1), d.siegelF ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ τ ^
          f ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩) *
        d.siegelE d.lastIdx τ ^ e d.lastIdx * d.siegelF d.lastIdx τ ^ f d.lastIdx := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d.lastIdx), d.prod_erase_lastIdx,
      Finset.prod_mul_distrib]
    exact hr4 _ _ _ _
  rw [hsplit_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hE0.isUnit,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hF0.isUnit,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hF0.isUnit,
    d.unitG_lastIdx, d.unitH_lastIdx, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul,
    ← _root_.zpow_mul]
  symm
  rw [hr8, ← zpow_add₀ hE0, ← zpow_add₀ hF0, ← zpow_add₀ hF0, ← zpow_add₀ hF0, hexpE, hexpF]

private lemma inv_matM_mulVec_const (d : PrimeData) (c : ℚ) :
    d.matM⁻¹ *ᵥ (fun _ : Fin d.n ↦ c) = fun _ ↦ (-12 / (d.n : ℚ)) * c := by
  ext i
  rw [d.inv_matM_mulVec_apply, ← Finset.sum_mul,
    Fintype.sum_equiv ((Equiv.addLeft i).trans (Equiv.neg (Fin d.n)))
      (fun j ↦ d.bernB (-(i + j))) d.bernB fun _ ↦ rfl,
    d.sum_bernB]

/-- Existence and uniqueness of the `f 0 = 0` rational solution `(e, f)` to
`Bl(M, 1/12) *ᵥ Sum.elim e f = Sum.elim xP yQ` whenever `∑ xP + ∑ yQ = 0`
(`main.tex:1430-1437`). -/
theorem existsUnique_matBl_sol_f0_zero (d : PrimeData) {xP yQ : Fin d.n → ℚ}
    (hdeg : ∑ i : Fin d.n, xP i + ∑ j : Fin d.n, yQ j = 0) :
    ∃! ef : (Fin d.n → ℚ) × (Fin d.n → ℚ),
      ef.2 0 = 0 ∧ d.matBl *ᵥ Sum.elim ef.1 ef.2 = Sum.elim xP yQ := by
  have hn0 : (d.n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.n_pos.ne'
  let f₀ : Fin d.n → ℚ := fun j ↦ (d.matM⁻¹ *ᵥ yQ) j - (d.matM⁻¹ *ᵥ yQ) 0
  let e₀ : Fin d.n → ℚ := fun i ↦ (d.matM⁻¹ *ᵥ xP) i + (∑ j : Fin d.n, f₀ j) / (d.n : ℚ)
  have hsum_e₀ : ∑ i : Fin d.n, e₀ i = -(d.n : ℚ) * (d.matM⁻¹ *ᵥ yQ) 0 := by
    have hsum_Mx : ∑ i : Fin d.n, (d.matM⁻¹ *ᵥ xP) i = (-12 / (d.n : ℚ)) * ∑ i : Fin d.n, xP i := by
      simp_rw [d.inv_matM_mulVec_apply]
      rw [Finset.sum_comm]
      have ht (j : Fin d.n) :
          (∑ i : Fin d.n, d.bernB (-(i + j)) * xP j) = (-12 / (d.n : ℚ)) * xP j := by
        rw [← Finset.sum_mul,
          Fintype.sum_equiv ((Equiv.addRight j).trans (Equiv.neg (Fin d.n)))
            (fun i ↦ d.bernB (-(i + j))) d.bernB fun _ ↦ rfl, d.sum_bernB]
      simp_rw [ht, ← Finset.mul_sum]
    have hsum_My : ∑ j : Fin d.n, (d.matM⁻¹ *ᵥ yQ) j = (-12 / (d.n : ℚ)) * ∑ j : Fin d.n, yQ j := by
      simp_rw [d.inv_matM_mulVec_apply]
      rw [Finset.sum_comm]
      have ht (j : Fin d.n) :
          (∑ i : Fin d.n, d.bernB (-(i + j)) * yQ j) = (-12 / (d.n : ℚ)) * yQ j := by
        rw [← Finset.sum_mul,
          Fintype.sum_equiv ((Equiv.addRight j).trans (Equiv.neg (Fin d.n)))
            (fun i ↦ d.bernB (-(i + j))) d.bernB fun _ ↦ rfl, d.sum_bernB]
      simp_rw [ht, ← Finset.mul_sum]
    have hsum_f₀ : ∑ j : Fin d.n, f₀ j =
        (-12 / (d.n : ℚ)) * (∑ j : Fin d.n, yQ j) - (d.n : ℚ) * (d.matM⁻¹ *ᵥ yQ) 0 := by
      simp [f₀, Finset.sum_sub_distrib, hsum_My, nsmul_eq_mul]
    simp only [e₀, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_Mx, hsum_f₀]
    field_simp [hn0]; linear_combination -12 * hdeg
  have hM_const (c : ℚ) : d.matM *ᵥ (fun _ : Fin d.n ↦ c) = fun _ ↦ (-(d.n : ℚ) / 12) * c := by
    ext i; simp only [mulVec, dotProduct, matM_apply]
    rw [← Finset.sum_mul,
      Fintype.sum_equiv (Equiv.addLeft i) (fun j ↦ d.bernA (i + j)) d.bernA fun _ ↦ rfl,
      d.sum_bernA]
  have hsol : d.matBl *ᵥ Sum.elim e₀ f₀ = Sum.elim xP yQ := by
    rw [d.matBl_def, Matrix.twoBlockConst_mulVec]
    ext (r | r) <;> dsimp
    · have hMe₀ : (d.matM *ᵥ e₀) r = xP r - (∑ j : Fin d.n, f₀ j) / 12 := by
        have hv : e₀ = d.matM⁻¹ *ᵥ xP + fun _ ↦ (∑ j : Fin d.n, f₀ j) / (d.n : ℚ) := rfl
        rw [hv, Matrix.mulVec_add, mulVec_mulVec,
          Matrix.mul_nonsing_inv d.matM d.det_matM_ne_zero.isUnit, one_mulVec, hM_const]
        simp only [Pi.add_apply]; field_simp [hn0]; ring
      rw [hMe₀]; ring
    · have hMf₀ : (d.matM *ᵥ f₀) r = yQ r + ((d.n : ℚ) / 12) * (d.matM⁻¹ *ᵥ yQ) 0 := by
        have hv : f₀ = d.matM⁻¹ *ᵥ yQ - fun _ ↦ (d.matM⁻¹ *ᵥ yQ) 0 := rfl
        rw [hv, Matrix.mulVec_sub, mulVec_mulVec,
          Matrix.mul_nonsing_inv d.matM d.det_matM_ne_zero.isUnit, one_mulVec, hM_const]
        simp only [Pi.sub_apply]; ring
      rw [hMf₀, hsum_e₀]; field_simp [hn0]; ring
  refine ⟨(e₀, f₀), ⟨sub_self _, hsol⟩, ?_⟩
  rintro ⟨e, f⟩ ⟨hf0, hef⟩
  dsimp only at hf0 hef
  rw [d.matBl_def, Matrix.twoBlockConst_mulVec] at hef
  have htop : d.matM *ᵥ e + (fun _ ↦ (1 / 12 : ℚ) * ∑ j : Fin d.n, f j) = xP :=
    funext fun r ↦ by simpa [Pi.add_apply] using congrFun hef (Sum.inl r)
  have hbot : d.matM *ᵥ f + (fun _ ↦ (1 / 12 : ℚ) * ∑ i : Fin d.n, e i) = yQ :=
    funext fun r ↦ by
      have hr := congrFun hef (Sum.inr r)
      simp only [Sum.elim_inr, Pi.add_apply] at hr ⊢
      linarith
  have hbot_inv := congrArg (d.matM⁻¹ *ᵥ ·) hbot
  rw [Matrix.mulVec_add, mulVec_mulVec, Matrix.nonsing_inv_mul d.matM d.det_matM_ne_zero.isUnit,
    one_mulVec, d.inv_matM_mulVec_const] at hbot_inv
  have hbot0 := congrFun hbot_inv 0
  dsimp only [Pi.add_apply] at hbot0
  rw [hf0, zero_add] at hbot0
  have hf_eq : f = f₀ := by
    ext j
    have hj := congrFun hbot_inv j
    simp only [Pi.add_apply] at hj
    dsimp [f₀]; linarith
  subst hf_eq
  have htop_inv := congrArg (d.matM⁻¹ *ᵥ ·) htop
  rw [Matrix.mulVec_add, mulVec_mulVec, Matrix.nonsing_inv_mul d.matM d.det_matM_ne_zero.isUnit,
    one_mulVec, d.inv_matM_mulVec_const] at htop_inv
  have he_eq : e = e₀ := by
    ext i
    have hi := congrFun htop_inv i
    simp only [Pi.add_apply] at hi
    dsimp [e₀]
    field_simp [hn0] at hi ⊢
    linarith
  exact Prod.ext he_eq rfl

private lemma deg_P_add_Q_eq_zero (d : PrimeData) (D : Div_c d) :
    (∑ i : Fin d.n, (WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointP i) : ℚ)) +
      ∑ j : Fin d.n, (WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointQ j) : ℚ) = 0 := by
  classical
  have hdeg := ((mem_Div_c d).mp D.2).1
  let SP : Finset (X1 d.p) := Finset.image d.pointP Finset.univ
  let SQ : Finset (X1 d.p) := Finset.image d.pointQ Finset.univ
  have hdisj : Disjoint SP SQ := Finset.disjoint_left.mpr fun x hxP hxQ ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxP
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hxQ
    exact d.pointP_ne_pointQ i j hj.symm
  have hsub : (D : WeilDivisor (X1 d.p)).support ⊆ SP ∪ SQ := fun x hx ↦ by
    obtain ⟨C, rfl⟩ := ((mem_Div_c d).mp D.2).2 hx
    rcases d.cuspOrbit_Gamma1_eq_P_or_Q C with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, d.pointP_def i⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, d.pointQ_def j⟩)
  rw [WeilDivisor.degree_apply,
    Finset.sum_subset hsub (fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx),
    Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ d.pointP_injective h),
    Finset.sum_image (fun a _ b _ h ↦ d.pointQ_injective h)] at hdeg
  exact_mod_cast hdeg

/-- **Corollary (`main.tex:1430-1437`)**: for any `D ∈ Div_c(p)` and its unique `f 0 = 0` rational
solution `(e, f)` to `Bl(M, 1/12) *ᵥ Sum.elim e f = Sum.elim xP yQ`, the order of `[D]` in `C_1 d`
(and in `Pic⁰(X₁(p))`) is the least positive integer `N` such that `(N • e, N • f)` is integral and
satisfies `d.X1Congruences` (using `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`).
-/
theorem isLeast_addOrderOf_C_1 (d : PrimeData) (D : Div_c d) {e f : Fin d.n → ℚ}
    (hf0 : f 0 = 0)
    (hsol : d.matBl *ᵥ Sum.elim e f =
      Sum.elim
        (fun i ↦ (WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointP i) : ℚ))
        (fun j ↦ (WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointQ j) : ℚ))) :
    IsLeast
      {N : ℕ | 0 < N ∧ ∃ ez fz : Fin d.n → ℤ,
        (∀ i : Fin d.n, (N : ℚ) * e i = (ez i : ℚ)) ∧
        (∀ j : Fin d.n, (N : ℚ) * f j = (fz j : ℚ)) ∧
        d.X1Congruences ez fz}
      (addOrderOf (QuotientAddGroup.mk D : C_1 d)) := by
  let x : C_1 d := QuotientAddGroup.mk D
  have hfin : Finite (C_1 d) := d.finite_C_1
  have : Fintype (C_1 d) := Fintype.ofFinite (C_1 d)
  have hpos : 0 < addOrderOf x := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x)
  have hiff (N : ℕ) (hN : 0 < N) :
      (∃ ez fz : Fin d.n → ℤ,
        (∀ i : Fin d.n, (N : ℚ) * e i = (ez i : ℚ)) ∧
        (∀ j : Fin d.n, (N : ℚ) * f j = (fz j : ℚ)) ∧
        d.X1Congruences ez fz) ↔ N • x = 0 := by
    rw [show (N • x = 0) ↔ N • D ∈ principalDiv_c d from
      QuotientAddGroup.eq_zero_iff (N • D)]
    constructor
    · rintro ⟨ez, fz, hez, hfz, hcong⟩
      let u := d.modularUnitOfX1Congruences hcong
      obtain ⟨hordP, hordQ⟩ := d.ordsvansX1 ez fz u (d.modularUnitOfX1Congruences_apply hcong)
      refine ⟨Additive.ofMul u, d.Div_c_ext_P_Q (fun i ↦ Rat.intCast_injective ?_)
        (fun j ↦ Rat.intCast_injective ?_)⟩
      · have hP := congrFun hsol (Sum.inl i)
        rw [d.matBl_def, Matrix.twoBlockConst_mulVec] at hP
        simp only [Sum.elim_inl, mulVec, dotProduct, matM_apply] at hP
        rw [hordP i, AddSubgroup.coe_nsmul, WeilDivisor.coeff_nsmul, Int.cast_mul,
          Int.cast_natCast, ← hP]
        simp_rw [← hez, ← hfz]
        rw [mul_add, Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · ring
      · have hQ := congrFun hsol (Sum.inr j)
        rw [d.matBl_def, Matrix.twoBlockConst_mulVec] at hQ
        simp only [Sum.elim_inr, mulVec, dotProduct, matM_apply] at hQ
        rw [add_comm] at hQ
        rw [hordQ j, AddSubgroup.coe_nsmul, WeilDivisor.coeff_nsmul, Int.cast_mul,
          Int.cast_natCast, ← hQ]
        simp_rw [← hez, ← hfz]
        rw [mul_add, Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · ring
    · rintro ⟨u_add, hu⟩
      obtain ⟨c, ez, fz, hcong, hfz0, hu_eq⟩ := d.exists_ef_eq_of_mem_F_p u_add.toMul
      have hdiv : ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul (d.modularUnitOfX1Congruences hcong)) = N • D := by
        rw [← hu]
        change _ = ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul u_add.toMul)
        rw [hu_eq, d.div_mul_F_p, d.div_constantUnit_eq_zero c, zero_add]
      obtain ⟨hordP, hordQ⟩ := d.ordsvansX1 ez fz (d.modularUnitOfX1Congruences hcong)
        (d.modularUnitOfX1Congruences_apply hcong)
      have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      let e' : Fin d.n → ℚ := fun i ↦ (ez i : ℚ) / (N : ℚ)
      let f' : Fin d.n → ℚ := fun j ↦ (fz j : ℚ) / (N : ℚ)
      have hf'0 : f' 0 = 0 := by simp [f', hfz0]
      have hsol' : d.matBl *ᵥ Sum.elim e' f' =
          Sum.elim
            (fun i ↦ (WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointP i) : ℚ))
            (fun j ↦ (WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointQ j) : ℚ)) := by
        rw [d.matBl_def, Matrix.twoBlockConst_mulVec]
        ext (i | j)
        · have hi := hordP i
          rw [hdiv, AddSubgroup.coe_nsmul, WeilDivisor.coeff_nsmul, Int.cast_mul,
            Int.cast_natCast] at hi
          simp only [Sum.elim_inl, mulVec, dotProduct, matM_apply, e', f']
          apply mul_left_cancel₀ hN0
          rw [mul_add, Finset.mul_sum]
          have h1 : (∑ k : Fin d.n, (N : ℚ) * (d.bernA (i + k) * ((ez k : ℚ) / (N : ℚ)))) =
              ∑ k : Fin d.n, (ez k : ℚ) * d.bernA (i + k) :=
            Finset.sum_congr rfl fun _ _ ↦ by field_simp [hN0]
          have h2 : (N : ℚ) * ((1 / 12 : ℚ) * ∑ k : Fin d.n, (fz k : ℚ) / (N : ℚ)) =
              ∑ k : Fin d.n, (fz k : ℚ) / 12 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hN0]
          rw [h1, h2, ← hi]
        · have hj := hordQ j
          rw [hdiv, AddSubgroup.coe_nsmul, WeilDivisor.coeff_nsmul, Int.cast_mul,
            Int.cast_natCast] at hj
          simp only [Sum.elim_inr, mulVec, dotProduct, matM_apply, e', f']
          apply mul_left_cancel₀ hN0
          rw [mul_add, add_comm, Finset.mul_sum]
          have h1 : (∑ k : Fin d.n, (N : ℚ) * (d.bernA (j + k) * ((fz k : ℚ) / (N : ℚ)))) =
              ∑ k : Fin d.n, (fz k : ℚ) * d.bernA (j + k) :=
            Finset.sum_congr rfl fun _ _ ↦ by field_simp [hN0]
          have h2 : (N : ℚ) * ((1 / 12 : ℚ) * ∑ k : Fin d.n, (ez k : ℚ) / (N : ℚ)) =
              ∑ k : Fin d.n, (ez k : ℚ) / 12 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hN0]
          rw [h1, h2, ← hj]
      obtain ⟨_, _, hunique⟩ := d.existsUnique_matBl_sol_f0_zero (d.deg_P_add_Q_eq_zero D)
      have hef_eq : (e', f') = (e, f) :=
        (hunique (e', f') ⟨hf'0, hsol'⟩).trans (hunique (e, f) ⟨hf0, hsol⟩).symm
      have he_eq : e = e' := (congrArg Prod.fst hef_eq).symm
      have hf_eq : f = f' := (congrArg Prod.snd hef_eq).symm
      refine ⟨ez, fz, fun i ↦ ?_, fun j ↦ ?_, hcong⟩
      · rw [he_eq]; dsimp [e']; exact mul_div_cancel₀ _ hN0
      · rw [hf_eq]; dsimp [f']; exact mul_div_cancel₀ _ hN0
  refine ⟨⟨hpos, (hiff _ hpos).mpr (addOrderOf_nsmul_eq_zero x)⟩, ?_⟩
  rintro N ⟨hNpos, hN⟩
  exact Nat.le_of_dvd hNpos (addOrderOf_dvd_of_nsmul_eq_zero ((hiff N hNpos).mp hN))

/-- The cuspidal divisor `D = P_0 - Q_0 ∈ Div_c(p)` (`main.tex:1250, 1450`). -/
noncomputable def divisorD (d : PrimeData) : Div_c d :=
  ⟨WeilDivisor.ofPoint (d.pointP 0) - WeilDivisor.ofPoint (d.pointQ 0), by
    rw [mem_Div_c]
    refine ⟨by simp [WeilDivisor.degree_sub, WeilDivisor.degree_ofPoint], fun x hx ↦ ?_⟩
    classical
    rw [Finset.mem_coe, sub_eq_add_neg] at hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
    · rw [WeilDivisor.support_ofPoint, Finset.mem_singleton] at h1
      rw [h1, d.pointP_def]; exact ⟨_, rfl⟩
    · rw [Finsupp.support_neg, WeilDivisor.support_ofPoint, Finset.mem_singleton] at h2
      rw [h2, d.pointQ_def]; exact ⟨_, rfl⟩⟩

@[simp]
theorem divisorD_coe (d : PrimeData) :
    (d.divisorD : WeilDivisor (X1 d.p)) =
      WeilDivisor.ofPoint (d.pointP 0) - WeilDivisor.ofPoint (d.pointQ 0) := by rfl

/-- Repaired rational `E`-exponent solution `e_i = 12 / n^2 + b_0 + b_{-i}` for `P_0 - Q_0`
(repairing `main.tex:1480`). -/
noncomputable def expEP0Q0 (d : PrimeData) (i : Fin d.n) : ℚ :=
  12 / (d.n : ℚ) ^ 2 + d.bernB 0 + d.bernB (-i)

/-- Repaired rational `F`-exponent solution `f_i = b_0 - b_{-i}` for `P_0 - Q_0`
(repairing `main.tex:1481`). -/
noncomputable def expFP0Q0 (d : PrimeData) (i : Fin d.n) : ℚ :=
  d.bernB 0 - d.bernB (-i)

theorem expFP0Q0_zero (d : PrimeData) : d.expFP0Q0 0 = 0 := by simp [expFP0Q0]

theorem matBl_mulVec_expP0Q0 (d : PrimeData) :
    d.matBl *ᵥ Sum.elim d.expEP0Q0 d.expFP0Q0 =
      Sum.elim
        (fun i ↦ (WeilDivisor.coeff (d.divisorD : WeilDivisor (X1 d.p)) (d.pointP i) : ℚ))
        (fun j ↦ (WeilDivisor.coeff (d.divisorD : WeilDivisor (X1 d.p)) (d.pointQ j) : ℚ)) := by
  have hn0 : (d.n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.n_pos.ne'
  have hM_b (r : Fin d.n) :
      (d.matM *ᵥ (fun i ↦ d.bernB (-i))) r = if r = 0 then 1 else 0 := by
    have hcol : (fun i ↦ d.bernB (-i)) = fun i ↦ d.matM⁻¹ i 0 := funext fun i ↦ by
      rw [d.inv_matM_apply, add_zero]
    rw [hcol]
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv d.matM d.det_matM_ne_zero.isUnit) r) 0
    simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply] using hmul
  have hM_const (c : ℚ) (r : Fin d.n) :
      (d.matM *ᵥ (fun _ : Fin d.n ↦ c)) r = (-(d.n : ℚ) / 12) * c := by
    simp only [mulVec, dotProduct, matM_apply]
    rw [← Finset.sum_mul,
      Fintype.sum_equiv (Equiv.addLeft r) (fun j ↦ d.bernA (r + j)) d.bernA fun _ ↦ rfl,
      d.sum_bernA]
  have hsum_neg_b : ∑ i : Fin d.n, d.bernB (-i) = -12 / (d.n : ℚ) := by
    rw [Fintype.sum_equiv (Equiv.neg (Fin d.n)) (fun i ↦ d.bernB (-i)) d.bernB fun _ ↦ rfl,
      d.sum_bernB]
  have hsum_f : ∑ j : Fin d.n, d.expFP0Q0 j = (d.n : ℚ) * d.bernB 0 + 12 / (d.n : ℚ) := by
    simp only [expFP0Q0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_neg_b]
    ring
  have hsum_e : ∑ i : Fin d.n, d.expEP0Q0 i = (d.n : ℚ) * d.bernB 0 := by
    simp only [expEP0Q0, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_neg_b]
    field_simp [hn0]; ring
  rw [d.matBl_def, Matrix.twoBlockConst_mulVec]
  ext (i | j)
  · simp only [Sum.elim_inl, divisorD, WeilDivisor.coeff_sub, Int.cast_sub,
      WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ i 0), Int.cast_zero, sub_zero]
    have hexp : d.expEP0Q0 = (fun _ ↦ 12 / (d.n : ℚ) ^ 2 + d.bernB 0) + fun k ↦ d.bernB (-k) :=
      rfl
    rw [hexp, Matrix.mulVec_add, Pi.add_apply, hM_const _ i, hM_b i, hsum_f]
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, WeilDivisor.coeff_ofPoint_self, Int.cast_one]
      field_simp [hn0]; ring
    · simp only [hi, ↓reduceIte,
        WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hi (d.pointP_injective h)), Int.cast_zero]
      field_simp [hn0]; ring
  · simp only [Sum.elim_inr, divisorD, WeilDivisor.coeff_sub, Int.cast_sub,
      WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ 0 j).symm, Int.cast_zero, zero_sub]
    have hexp : d.expFP0Q0 = (fun _ ↦ d.bernB 0) - fun k ↦ d.bernB (-k) := rfl
    rw [hexp, Matrix.mulVec_sub, Pi.sub_apply, hM_const _ j, hM_b j, hsum_e]
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte, WeilDivisor.coeff_ofPoint_self, Int.cast_one]
      field_simp [hn0]; ring
    · simp only [hj, ↓reduceIte,
        WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hj (d.pointQ_injective h)), Int.cast_zero,
        neg_zero]
      field_simp [hn0]; ring

/-- Least common multiple `L` of the denominators of `expEP0Q0` and `expFP0Q0` (`main.tex:1484`). -/
noncomputable def lcmDenP0Q0 (d : PrimeData) : ℕ :=
  Finset.univ.lcm (fun s : Fin d.n ⊕ Fin d.n ↦ (Sum.elim d.expEP0Q0 d.expFP0Q0 s).den)

/-- Integer-cleared `E`-exponents `L * e_i` for `P_0 - Q_0` (`main.tex:1485`). -/
noncomputable def leP0Q0Int (d : PrimeData) (i : Fin d.n) : ℤ :=
  (d.expEP0Q0 i).num * ((d.lcmDenP0Q0 / (d.expEP0Q0 i).den : ℕ) : ℤ)

/-- Integer-cleared `F`-exponents `L * f_j` for `P_0 - Q_0` (`main.tex:1485`). -/
noncomputable def lfP0Q0Int (d : PrimeData) (j : Fin d.n) : ℤ :=
  (d.expFP0Q0 j).num * ((d.lcmDenP0Q0 / (d.expFP0Q0 j).den : ℕ) : ℤ)

theorem leP0Q0Int_cast_rat (d : PrimeData) (i : Fin d.n) :
    (d.leP0Q0Int i : ℚ) = (d.lcmDenP0Q0 : ℚ) * d.expEP0Q0 i := by
  obtain ⟨q, hq⟩ := Finset.dvd_lcm
    (f := fun s : Fin d.n ⊕ Fin d.n ↦ (Sum.elim d.expEP0Q0 d.expFP0Q0 s).den)
    (Finset.mem_univ (Sum.inl i))
  dsimp at hq
  have hdiv : d.lcmDenP0Q0 / (d.expEP0Q0 i).den = q := by
    rw [lcmDenP0Q0, hq]; exact Nat.mul_div_cancel_left q (d.expEP0Q0 i).den_pos
  have hle : d.leP0Q0Int i = (d.expEP0Q0 i).num * (q : ℤ) := by
    change (d.expEP0Q0 i).num * ↑(d.lcmDenP0Q0 / (d.expEP0Q0 i).den) = _; rw [hdiv]
  rw [hle, lcmDenP0Q0, hq]; push_cast
  calc ((d.expEP0Q0 i).num : ℚ) * q = (d.expEP0Q0 i * (d.expEP0Q0 i).den) * q := by
        rw [Rat.mul_den_eq_num]
    _ = ((d.expEP0Q0 i).den * q : ℚ) * d.expEP0Q0 i := by ring

theorem lfP0Q0Int_cast_rat (d : PrimeData) (j : Fin d.n) :
    (d.lfP0Q0Int j : ℚ) = (d.lcmDenP0Q0 : ℚ) * d.expFP0Q0 j := by
  obtain ⟨q, hq⟩ := Finset.dvd_lcm
    (f := fun s : Fin d.n ⊕ Fin d.n ↦ (Sum.elim d.expEP0Q0 d.expFP0Q0 s).den)
    (Finset.mem_univ (Sum.inr j))
  dsimp at hq
  have hdiv : d.lcmDenP0Q0 / (d.expFP0Q0 j).den = q := by
    rw [lcmDenP0Q0, hq]; exact Nat.mul_div_cancel_left q (d.expFP0Q0 j).den_pos
  have hlf : d.lfP0Q0Int j = (d.expFP0Q0 j).num * (q : ℤ) := by
    change (d.expFP0Q0 j).num * ↑(d.lcmDenP0Q0 / (d.expFP0Q0 j).den) = _; rw [hdiv]
  rw [hlf, lcmDenP0Q0, hq]; push_cast
  calc ((d.expFP0Q0 j).num : ℚ) * q = (d.expFP0Q0 j * (d.expFP0Q0 j).den) * q := by
        rw [Rat.mul_den_eq_num]
    _ = ((d.expFP0Q0 j).den * q : ℚ) * d.expFP0Q0 j := by ring

/-- Weighted sum `D₁ = ∑_i (L e_i) α^{2i}` (`main.tex:1486`). -/
noncomputable def constD1P0Q0 (d : PrimeData) : ℤ :=
  ∑ i : Fin d.n, d.leP0Q0Int i * d.α ^ (2 * (i : ℕ))

/-- Weighted sum `D₂ = ∑_j (L f_j) α^{2j}` (`main.tex:1486`). -/
noncomputable def constD2P0Q0 (d : PrimeData) : ℤ :=
  ∑ j : Fin d.n, d.lfP0Q0Int j * d.α ^ (2 * (j : ℕ))

/-- Total congruence sum `D₃ = ∑_i (p L e_i + L f_i)` (`main.tex:1487`). -/
noncomputable def constD3P0Q0 (d : PrimeData) : ℤ :=
  ∑ i : Fin d.n, ((d.p : ℤ) * d.leP0Q0Int i + d.lfP0Q0Int i)

/-- Gcd invariant `n₁ = gcd(|D₁|, p)` (`main.tex:1488`). -/
noncomputable def gcdN1P0Q0 (d : PrimeData) : ℕ := Nat.gcd d.constD1P0Q0.natAbs d.p
/-- Gcd invariant `n₂ = gcd(|D₂|, p)` (`main.tex:1488`). -/
noncomputable def gcdN2P0Q0 (d : PrimeData) : ℕ := Nat.gcd d.constD2P0Q0.natAbs d.p
/-- Gcd invariant `n₃ = gcd(|D₃|, 12)` (`main.tex:1488`). -/
noncomputable def gcdN3P0Q0 (d : PrimeData) : ℕ := Nat.gcd d.constD3P0Q0.natAbs 12

/-- **Repaired Final Proposition (`main.tex:1491-1496`)**: with the repaired exponents
`expEP0Q0` and `expFP0Q0`, the order of `[P_0 - Q_0]` in `C_1(p)` and in `Pic⁰(X₁(p))` equals
`(p / gcd(n₁, n₂)) * (12 / gcd(n₃, 12)) * L` (using
`CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
theorem addOrderOf_divisorD_eq (d : PrimeData) :
    addOrderOf (QuotientAddGroup.mk d.divisorD : C_1 d) =
      (d.p / Nat.gcd d.gcdN1P0Q0 d.gcdN2P0Q0) *
        (12 / Nat.gcd d.gcdN3P0Q0 12) * d.lcmDenP0Q0 ∧
    addOrderOf (d.C_1_toPicZero (QuotientAddGroup.mk d.divisorD)) =
      (d.p / Nat.gcd d.gcdN1P0Q0 d.gcdN2P0Q0) *
        (12 / Nat.gcd d.gcdN3P0Q0 12) * d.lcmDenP0Q0 := by
  let a_p : ℕ := d.p / Nat.gcd d.gcdN1P0Q0 d.gcdN2P0Q0
  let a_12 : ℕ := 12 / Nat.gcd d.gcdN3P0Q0 12
  let M_ord : ℕ := a_p * a_12 * d.lcmDenP0Q0
  have hn1_cases : d.gcdN1P0Q0 = 1 ∨ d.gcdN1P0Q0 = d.p :=
    d.hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right _ _)
  have hn2_cases : d.gcdN2P0Q0 = 1 ∨ d.gcdN2P0Q0 = d.p :=
    d.hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right _ _)
  have hg12_eq : Nat.gcd d.gcdN3P0Q0 12 = d.gcdN3P0Q0 :=
    Nat.gcd_eq_left (Nat.gcd_dvd_right _ 12)
  have hap_cases : a_p = 1 ∨ a_p = d.p := by
    rcases hn1_cases with h1 | h1 <;> rcases hn2_cases with h2 | h2 <;>
      dsimp [a_p] <;> rw [h1, h2]
    · right; simp
    · right; simp
    · right; simp
    · left; rw [Nat.gcd_self, Nat.div_self d.hp.pos]
  have hap_pos : 0 < a_p := by rcases hap_cases with h | h <;> rw [h] <;> [norm_num; exact d.hp.pos]
  have hn3_pos : 0 < d.gcdN3P0Q0 := Nat.gcd_pos_of_pos_right _ (by decide)
  have ha12_pos : 0 < a_12 := by
    dsimp [a_12]; rw [hg12_eq]
    exact Nat.div_pos (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ 12)) hn3_pos
  have hL_pos : 0 < d.lcmDenP0Q0 := lcm_den_pos (Sum.elim d.expEP0Q0 d.expFP0Q0)
  have hM_pos : 0 < M_ord := Nat.mul_pos (Nat.mul_pos hap_pos ha12_pos) hL_pos
  have hp_dvd_pair (k : ℕ) :
      ((d.p / d.gcdN1P0Q0) ∣ k ∧ (d.p / d.gcdN2P0Q0) ∣ k) ↔ a_p ∣ k := by
    rcases hn1_cases with h1 | h1 <;> rcases hn2_cases with h2 | h2 <;>
      dsimp [a_p] <;> rw [h1, h2]
    · simp
    · simp [Nat.div_self d.hp.pos]
    · simp [Nat.div_self d.hp.pos]
    · simp [Nat.div_self d.hp.pos]
  have hcop_p_12 : Nat.Coprime a_p a_12 := by
    rcases hap_cases with h1 | hp_eq
    · rw [h1]; exact Nat.coprime_one_left _
    · rw [hp_eq]
      have ha12_dvd : a_12 ∣ 12 := by
        dsimp [a_12]; rw [hg12_eq]
        exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ 12)
      have hp12 : Nat.Coprime d.p 12 := by
        have hp2 : ¬ 2 ∣ d.p := fun h ↦ by
          rcases d.hp.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> [omega; (have := d.hp5; omega)]
        have hp3 : ¬ 3 ∣ d.p := fun h ↦ by
          rcases d.hp.eq_one_or_self_of_dvd 3 h with h1 | h3 <;> [omega; (have := d.hp5; omega)]
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hp2).symm.pow_right 2 |>.mul_right
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hp3).symm
      exact hp12.coprime_dvd_right ha12_dvd
  have hiff_M (N : ℕ) :
      (∃ ez fz : Fin d.n → ℤ,
        (∀ i : Fin d.n, (N : ℚ) * d.expEP0Q0 i = (ez i : ℚ)) ∧
        (∀ j : Fin d.n, (N : ℚ) * d.expFP0Q0 j = (fz j : ℚ)) ∧
        d.X1Congruences ez fz) ↔ M_ord ∣ N := by
    constructor
    · rintro ⟨ez, fz, hez, hfz, hcong⟩
      have hL_dvd : d.lcmDenP0Q0 ∣ N :=
        (forall_rat_mul_eq_intCast_iff_lcm_dvd (Sum.elim d.expEP0Q0 d.expFP0Q0) N).mp
          fun s ↦ match s with
            | Sum.inl i => ⟨ez i, hez i⟩
            | Sum.inr j => ⟨fz j, hfz j⟩
      obtain ⟨k, rfl⟩ := hL_dvd
      have hez_k (i : Fin d.n) : ez i = (k : ℤ) * d.leP0Q0Int i := by
        apply Rat.intCast_injective
        rw [← hez i, Int.cast_mul, Int.cast_natCast, d.leP0Q0Int_cast_rat]; push_cast; ring
      have hfz_k (j : Fin d.n) : fz j = (k : ℤ) * d.lfP0Q0Int j := by
        apply Rat.intCast_injective
        rw [← hfz j, Int.cast_mul, Int.cast_natCast, d.lfP0Q0Int_cast_rat]; push_cast; ring
      obtain ⟨hd1, hd2, hd3⟩ := (d.X1Congruences_def _ _).mp hcong
      have hk1 : (d.p / d.gcdN1P0Q0) ∣ k := by
        rw [gcdN1P0Q0, Nat.gcd_comm]
        refine (int_dvd_mul_iff_div_gcd_dvd d.hp.pos d.constD1P0Q0 k).mp ?_
        simpa [constD1P0Q0, hez_k, mul_assoc, ← Finset.mul_sum] using hd1
      have hk2 : (d.p / d.gcdN2P0Q0) ∣ k := by
        rw [gcdN2P0Q0, Nat.gcd_comm]
        refine (int_dvd_mul_iff_div_gcd_dvd d.hp.pos d.constD2P0Q0 k).mp ?_
        simpa [constD2P0Q0, hfz_k, mul_assoc, ← Finset.mul_sum] using hd2
      have hk3 : a_12 ∣ k := by
        dsimp [a_12]; rw [hg12_eq, gcdN3P0Q0, Nat.gcd_comm]
        refine (int_dvd_mul_iff_div_gcd_dvd (by decide : 0 < 12) d.constD3P0Q0 k).mp ?_
        have hsum3 : (∑ i : Fin d.n, ((d.p : ℤ) * ez i + fz i)) = (k : ℤ) * d.constD3P0Q0 := by
          simp_rw [hez_k, hfz_k, constD3P0Q0, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rwa [← hsum3]
      have hk_ap : a_p ∣ k := (hp_dvd_pair k).mp ⟨hk1, hk2⟩
      have hk_prod : (a_p * a_12) ∣ k := hcop_p_12.mul_dvd_of_dvd_of_dvd hk_ap hk3
      rw [mul_comm d.lcmDenP0Q0 k]
      exact Nat.mul_dvd_mul_right hk_prod d.lcmDenP0Q0
    · rintro ⟨q, rfl⟩
      let k : ℕ := a_p * a_12 * q
      have hN_eq : M_ord * q = k * d.lcmDenP0Q0 := by dsimp [M_ord, k]; ring
      let ez : Fin d.n → ℤ := fun i ↦ (k : ℤ) * d.leP0Q0Int i
      let fz : Fin d.n → ℤ := fun j ↦ (k : ℤ) * d.lfP0Q0Int j
      refine ⟨ez, fz, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
      · rw [hN_eq, Int.cast_mul, Int.cast_natCast, d.leP0Q0Int_cast_rat]; push_cast; ring
      · rw [hN_eq, Int.cast_mul, Int.cast_natCast, d.lfP0Q0Int_cast_rat]; push_cast; ring
      · rw [d.X1Congruences_def]
        have hk_ap : a_p ∣ k := ⟨a_12 * q, by dsimp [k]; ring⟩
        have hk_a12 : a_12 ∣ k := ⟨a_p * q, by dsimp [k]; ring⟩
        obtain ⟨hk1, hk2⟩ := (hp_dvd_pair k).mpr hk_ap
        refine ⟨?_, ?_, ?_⟩
        · rw [gcdN1P0Q0, Nat.gcd_comm] at hk1
          have := (int_dvd_mul_iff_div_gcd_dvd d.hp.pos d.constD1P0Q0 k).mpr hk1
          simpa [ez, constD1P0Q0, mul_assoc, ← Finset.mul_sum] using this
        · rw [gcdN2P0Q0, Nat.gcd_comm] at hk2
          have := (int_dvd_mul_iff_div_gcd_dvd d.hp.pos d.constD2P0Q0 k).mpr hk2
          simpa [fz, constD2P0Q0, mul_assoc, ← Finset.mul_sum] using this
        · dsimp [a_12] at hk_a12
          rw [hg12_eq, gcdN3P0Q0, Nat.gcd_comm] at hk_a12
          have := (int_dvd_mul_iff_div_gcd_dvd (by decide : 0 < 12) d.constD3P0Q0 k).mpr hk_a12
          have hsum3 : (∑ i : Fin d.n, ((d.p : ℤ) * ez i + fz i)) = (k : ℤ) * d.constD3P0Q0 := by
            simp_rw [ez, fz, constD3P0Q0, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rwa [hsum3]
  have hleast := d.isLeast_addOrderOf_C_1 d.divisorD d.expFP0Q0_zero d.matBl_mulVec_expP0Q0
  have hleast' : IsLeast {N : ℕ | 0 < N ∧ M_ord ∣ N} M_ord :=
    ⟨⟨hM_pos, dvd_rfl⟩, fun N ⟨hNpos, hdvd⟩ ↦ Nat.le_of_dvd hNpos hdvd⟩
  have hset_eq :
      {N : ℕ | 0 < N ∧ ∃ ez fz : Fin d.n → ℤ,
        (∀ i : Fin d.n, (N : ℚ) * d.expEP0Q0 i = (ez i : ℚ)) ∧
        (∀ j : Fin d.n, (N : ℚ) * d.expFP0Q0 j = (fz j : ℚ)) ∧
        d.X1Congruences ez fz} =
      {N : ℕ | 0 < N ∧ M_ord ∣ N} := by
    ext N
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hiff_M N]
  rw [hset_eq] at hleast
  have hord := hleast.unique hleast'
  exact ⟨hord, (addOrderOf_injective d.C_1_toPicZero d.C_1_toPicZero_injective _).trans hord⟩

end PrimeData

end Papers.arxiv_2502_04084

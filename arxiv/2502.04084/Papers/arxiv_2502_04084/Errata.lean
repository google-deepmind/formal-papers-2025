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

public import Papers.arxiv_2502_04084.Cusps
public import Papers.arxiv_2502_04084.DivisorMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_04084.KubertLangCosets35
import Papers.arxiv_2502_04084.KubertLangCounterexample35
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Formalization Notes Counterexamples and Non-Vacuity Witnesses (`arXiv:2502.04084v1`)

Machine-checked disproofs on genuine carriers (using only standard Lean axioms, with zero
megatheorem dependencies) for the five formalization discrepancies identified in Elvira Lupoian,
*"Modular Units on $X_1(p)$ and Quotients of the Cuspidal Group"* (`arXiv:2502.04084v1`), paired
with the sharp repaired theorems proved in `Cusps.lean`, `SiegelUnits.lean`, `DivisorMatrix.lean`,
`Basis.lean`, and `CuspidalOrders.lean`:

1. **Erratum 1 (`Proposition \ref{cuspsX1p}`, `main.tex:524-528`)**: The statement that cusps of
   $X_1(N)$ with a fixed value of $\pm y \bmod N$ form a single Galois orbit fails whenever
   $\gcd(y, N) > 1$. For every prime $p \ge 5$, the distinct infinity cusps $P_0 \ne P_1$ on
   $X_1(p)$ share bottom-row coordinate $y = p \equiv 0 \pmod{p}$, yet every
   $\sigma \in \mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$ fixes $P_0$ (`galActCusp_P`).
2. **Erratum 2 (`Lemma \ref{dets}`, `main.tex:804-814`)**: The literal determinant formula
   $\det(N) = \frac{-n}{24}\prod_{\chi \ne \chi_0} B_{2,\chi}$ omits the anti-circulant sign
   $(-1)^{\lfloor(n-1)/2\rfloor}$, uses $-n/24$ instead of $-n/6$ for the principal eigenvalue,
   and omits $(1/4)^{n-1}$ on the non-principal eigenvalues. It fails for every prime $p \ge 7$;
   at $p = 7, \alpha = 3$, $\det(N) = 1/14$ whereas the literal formula gives $-2/7$.
3. **Erratum 3 (`Section 5`, `main.tex:940`)**: The literal formula for the exponent sum $D$
   subtracts $p\beta(n - 1)$ a second time outside the sum, breaking the required divisibility
   $12p \mid \beta(C - 1) + D - 1$ (`C_3 \in \mathbb{Z}`); at $p = 5, \alpha = 2$, the literal
   expression equals $35 \not\equiv 0 \pmod{60}$, whereas the repaired sum equals $60$.
4. **Erratum 4 (`Proposition 28`, `main.tex:1478-1496`)**: The literal rational exponent
   formulas $e_i = -6/n^2 + b_i$ and $f_i = b_{n-1} - b_{i-1}$ ($i \ge 1, f_0 = 0$) for
   $D = P_0 - Q_0$ fail the divisor linear system $\mathrm{Bl}(M, 1/12)(e, f)^T =
   (\delta_{P_0}, -\delta_{Q_0})^T$; at $p = 5, \alpha = 2$, row $P_0$ evaluates to $5/6 \ne 1$
   and the congruence criterion predicts order $6 \ne 1$, whereas the repaired formula
   (`PrimeData.expEP0Q0`, `PrimeData.expFP0Q0` in `CuspidalOrders.lean`) solves the system and
   yields the true order $1$.
5. **Erratum 5 (`Theorem \ref{KLthm}`, `main.tex:579-593`)**: The literal Kubert--Lang converse
   claim that every modular unit on $X(N)$ for $\gcd(N, 6) = 1$ is (up to scaling) a product of
   level-$N$ Siegel functions fails when $N$ is neither $1$ nor a prime power (Kubert--Lang 1981,
   Ch. 4, Thm. 1.3, p. 83; cf. Ch. 4, Ex., pp. 86--87). At $N = 35$, an explicit holomorphic
   square-root unit (`erratum5_not_KLthm_thirtyfive`) is $\Gamma(35)$-invariant yet admits no
   level-$35$ Siegel-product representation, disproving the unguarded statement
   (`erratum5_not_KLthm_literal`) under standard Lean axioms; the repaired statements
   (`KLthm_iff`, `KLthm_iff_Xp`, `exists_siegelProd_eq_of_isModularUnit_X1` in `SiegelUnits.lean`)
   include the hypothesis `N = 1 ∨ IsPrimePow N`.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2502_04084

private lemma isPrimitiveRoot_of_decide {p k : ℕ} (hk : 0 < k) {a : ZMod p}
    (hpow : a ^ k = 1) (hlt : ∀ r : Fin k, 0 < (r : ℕ) → a ^ (r : ℕ) ≠ 1) :
    IsPrimitiveRoot a k := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hpow, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hrem_pos : 0 < l % k := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hrem_eq : a ^ (l % k) = 1 := by
    rw [← Nat.div_add_mod l k, pow_add, pow_mul, hpow, one_pow, one_mul] at hl
    exact hl
  exact hlt ⟨l % k, Nat.mod_lt l hk⟩ hrem_pos hrem_eq

/-- Concrete `PrimeData` witness at `p = 5, α = 2` (`n = 2, β = 5`). -/
def errataFive : PrimeData where
  p := 5
  hp := by decide
  hp5 := by decide
  α := 2
  hα := isPrimitiveRoot_of_decide (by decide) (by decide) fun r hr ↦ by
    fin_cases r <;> simp at hr <;> decide

@[simp] theorem errataFive_p : errataFive.p = 5 := by rfl
@[simp] theorem errataFive_alpha : errataFive.α = 2 := by rfl

/-- Concrete `PrimeData` witness at `p = 7, α = 3` (`n = 3, β = -5`). -/
def errataSeven : PrimeData where
  p := 7
  hp := by decide
  hp5 := by decide
  α := 3
  hα := isPrimitiveRoot_of_decide (by decide) (by decide) fun r hr ↦ by
    fin_cases r <;> simp at hr <;> decide

@[simp] theorem errataSeven_p : errataSeven.p = 7 := by rfl
@[simp] theorem errataSeven_alpha : errataSeven.α = 3 := by rfl

/-- Concrete `PrimeData` witness at `p = 11, α = 2` (`n = 5, β = -1`). -/
def errataEleven : PrimeData where
  p := 11
  hp := by decide
  hp5 := by decide
  α := 2
  hα := isPrimitiveRoot_of_decide (by decide) (by decide) fun r hr ↦ by
    fin_cases r <;> simp at hr <;> decide

@[simp] theorem errataEleven_p : errataEleven.p = 11 := by rfl
@[simp] theorem errataEleven_alpha : errataEleven.α = 2 := by rfl

/-! ### 1. Erratum 1: `Proposition \ref{cuspsX1p}` (`main.tex:524-528`) -/

/-- **Erratum 1 (general prime level `p ≥ 5`)**: the distinct cusps `P_0` and `P_1` on `X₁(p)` have
identical bottom-row residue `y ≡ 0 (mod p)` (hence identical `±y mod p`), yet are not conjugate
under `Gal(ℚ(ζ_p) / ℚ)` (`main.tex:524-528`). -/
theorem erratum1_not_cuspsX1p_fixed_pm_y_conjugate (d : PrimeData) :
    let i₀ : Fin d.n := 0
    let i₁ : Fin d.n := ⟨1, d.two_le_n⟩
    d.cuspOrbitP i₀ ≠ d.cuspOrbitP i₁ ∧
      ((d.gammaP i₀ 1 0 : ℤ) : ZMod d.p) = 0 ∧
      ((d.gammaP i₁ 1 0 : ℤ) : ZMod d.p) = 0 ∧
      ¬ ∃ σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ,
          d.galActCusp σ (d.cuspOrbitP i₀) = d.cuspOrbitP i₁ := by
  intro i₀ i₁
  have hne : d.cuspOrbitP i₀ ≠ d.cuspOrbitP i₁ := fun h ↦ by
    have hv := congrArg Fin.val (d.cuspOrbitP_injective h)
    dsimp [i₀, i₁] at hv; omega
  refine ⟨hne, ?_, ?_, ?_⟩
  · rw [d.gammaP_apply_one_zero, Int.cast_natCast, ZMod.natCast_self]
  · rw [d.gammaP_apply_one_zero, Int.cast_natCast, ZMod.natCast_self]
  · rintro ⟨σ, hσ⟩
    rw [d.galActCusp_P] at hσ
    exact hne hσ

/-- Concrete instantiation of Erratum 1 at `p = 11` (`errataEleven`). -/
theorem erratum1_eleven_witness :
    ∃ C₀ C₁ : X1Cusp errataEleven.p, C₀ ≠ C₁ ∧
      (∃ i₀ i₁ : Fin errataEleven.n,
        C₀ = errataEleven.cuspOrbitP i₀ ∧ C₁ = errataEleven.cuspOrbitP i₁ ∧
        ((errataEleven.gammaP i₀ 1 0 : ℤ) : ZMod errataEleven.p) =
          ((errataEleven.gammaP i₁ 1 0 : ℤ) : ZMod errataEleven.p)) ∧
      ¬ ∃ σ : CyclotomicField errataEleven.p ℚ ≃ₐ[ℚ] CyclotomicField errataEleven.p ℚ,
          errataEleven.galActCusp σ C₀ = C₁ := by
  obtain ⟨hne, hy0, hy1, hnot⟩ := erratum1_not_cuspsX1p_fixed_pm_y_conjugate errataEleven
  exact ⟨_, _, hne, ⟨0, ⟨1, errataEleven.two_le_n⟩, rfl, rfl, hy0.trans hy1.symm⟩, hnot⟩

/-! ### 2. Erratum 2: `Lemma \ref{dets}` (`main.tex:804-814`) -/

/-- Literal right-hand side `(-n / 24) * ∏_{χ ≠ 1 even} B_{2, χ}` stated in `Lemma \ref{dets}`
(`main.tex:808`). -/
noncomputable def detsLiteralFormula (d : PrimeData) : ℂ :=
  (-(d.n : ℂ) / 24) *
    ∏ᶠ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1}, χ.1.generalizedBernoulli 2

private lemma eval_bernoulli_two_rat (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two]
  ring

private lemma bernA_eval_rat {d : PrimeData} (i : Fin d.n) {q : ℚ}
    (hq : q = (d.p : ℚ) / 2 * ((Int.fract ((d.α : ℚ) ^ (i : ℕ) / d.p)) ^ 2 -
      Int.fract ((d.α : ℚ) ^ (i : ℕ) / d.p) + 1 / 6)) : d.bernA i = q := by
  rw [d.bernA_def, eval_bernoulli_two_rat, hq]

private lemma int_fract_of_zero_le_lt_one {x : ℚ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Int.fract x = x :=
  Int.fract_eq_self.mpr ⟨h0, h1⟩

private lemma int_fract_sub_one {x : ℚ} (h0 : 1 ≤ x) (h1 : x < 2) :
    Int.fract x = x - 1 := by
  have heq : x = (x - 1) + ((1 : ℤ) : ℚ) := by push_cast; ring
  conv_lhs => rw [heq]
  rw [Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

/-- Exact rational determinant `det(matN) = 1 / 14` at `p = 7, α = 3` (`errataSeven`), contrasted
with `detsLiteralFormula errataSeven = -2 / 7`. -/
theorem erratum2_seven_det_matN_and_literal :
    errataSeven.matN.det = (1 / 14 : ℚ) ∧
      detsLiteralFormula errataSeven = (-2 / 7 : ℂ) ∧
      (errataSeven.matN.map (algebraMap ℚ ℂ)).det ≠ detsLiteralFormula errataSeven := by
  have ha0 : errataSeven.bernA 0 = 13 / 84 :=
    bernA_eval_rat 0 (by
      change (13 / 84 : ℚ) = (7 : ℚ) / 2 *
        ((Int.fract ((1 : ℚ) / 7)) ^ 2 - Int.fract ((1 : ℚ) / 7) + 1 / 6)
      rw [int_fract_of_zero_le_lt_one (by norm_num) (by norm_num)]; norm_num)
  have ha1 : errataSeven.bernA 1 = -23 / 84 :=
    bernA_eval_rat 1 (by
      change (-23 / 84 : ℚ) = (7 : ℚ) / 2 *
        ((Int.fract ((3 : ℚ) / 7)) ^ 2 - Int.fract ((3 : ℚ) / 7) + 1 / 6)
      rw [int_fract_of_zero_le_lt_one (by norm_num) (by norm_num)]; norm_num)
  have ha2 : errataSeven.bernA 2 = -11 / 84 :=
    bernA_eval_rat 2 (by
      change (-11 / 84 : ℚ) = (7 : ℚ) / 2 *
        ((Int.fract ((9 : ℚ) / 7)) ^ 2 - Int.fract ((9 : ℚ) / 7) + 1 / 6)
      rw [int_fract_sub_one (by norm_num) (by norm_num)]; norm_num)
  let M3 : Matrix (Fin 3) (Fin 3) ℚ :=
    !![(1 / 14 : ℚ), -5 / 14, -3 / 14;
       -5 / 14, -3 / 14, 1 / 14;
       -3 / 14, 1 / 14, -5 / 14]
  have hn3nat : errataSeven.n = 3 := rfl
  let e3 : Fin errataSeven.n ≃ Fin 3 := finCongr rfl
  have hN_eq : errataSeven.matN.reindex e3 e3 = M3 := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, PrimeData.matN_apply]
    fin_cases i <;> fin_cases j <;> dsimp
    · have hij : e3.symm 0 + e3.symm 0 = 0 := by decide
      rw [hij, ha0]; norm_num [M3]
    · have hij : e3.symm 0 + e3.symm 1 = 1 := by decide
      rw [hij, ha1]; norm_num [M3]
    · have hij : e3.symm 0 + e3.symm 2 = 2 := by decide
      rw [hij, ha2]; norm_num [M3]
    · have hij : e3.symm 1 + e3.symm 0 = 1 := by decide
      rw [hij, ha1]; norm_num [M3]
    · have hij : e3.symm 1 + e3.symm 1 = 2 := by decide
      rw [hij, ha2]; norm_num [M3]
    · have hij : e3.symm 1 + e3.symm 2 = 0 := by decide
      rw [hij, ha0]; norm_num [M3]
    · have hij : e3.symm 2 + e3.symm 0 = 2 := by decide
      rw [hij, ha2]; norm_num [M3]
    · have hij : e3.symm 2 + e3.symm 1 = 0 := by decide
      rw [hij, ha0]; norm_num [M3]
    · have hij : e3.symm 2 + e3.symm 2 = 1 := by decide
      rw [hij, ha1]; norm_num [M3]
  have hdet_q : errataSeven.matN.det = 1 / 14 := by
    rw [← Matrix.det_reindex_self e3 errataSeven.matN, hN_eq, Matrix.det_fin_three]
    norm_num [M3]
  have hdet_c : (errataSeven.matN.map (algebraMap ℚ ℂ)).det = (1 / 14 : ℂ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet_q]; norm_num
  let _ : Fintype {χ : DirichletCharacter ℂ errataSeven.p // χ.Even ∧ χ ≠ 1} :=
    Fintype.ofEquiv _ errataSeven.evenNeOneCharEquiv
  have hcard : Fintype.card {χ : DirichletCharacter ℂ errataSeven.p // χ.Even ∧ χ ≠ 1} = 2 := by
    rw [Fintype.card_congr errataSeven.evenNeOneCharEquiv.symm]
    decide
  have hrepaired := errataSeven.det_matN
  rw [hdet_c, finprod_eq_prod_of_fintype, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, hcard] at hrepaired
  have hn3 : (errataSeven.n : ℂ) = 3 := by rw [hn3nat]; norm_num
  have hexp : ((errataSeven.n - 1) / 2 : ℕ) = 1 := rfl
  rw [hexp, hn3] at hrepaired
  let P := ∏ χ : {χ : DirichletCharacter ℂ errataSeven.p // χ.Even ∧ χ ≠ 1},
    χ.1.generalizedBernoulli 2
  have hP : P = (16 / 7 : ℂ) := by
    change (1 / 14 : ℂ) = (-1 : ℂ) ^ 1 * (-(3 : ℂ) / 6) * ((1 / 4 : ℂ) ^ 2 * P) at hrepaired
    linear_combination 32 * hrepaired.symm
  have hlit : detsLiteralFormula errataSeven = (-2 / 7 : ℂ) := by
    rw [detsLiteralFormula, finprod_eq_prod_of_fintype, hn3]
    change (-(3 : ℂ) / 24) * P = -2 / 7
    rw [hP]; norm_num
  refine ⟨hdet_q, hlit, ?_⟩
  rw [hdet_c, hlit]; norm_num

/-- **Erratum 2 (all primes `p ≥ 7`)**: `Lemma \ref{dets}` fails for every `d : PrimeData` with
`7 ≤ d.p`. -/
theorem erratum2_not_dets_literal_of_seven_le (d : PrimeData) (hp7 : 7 ≤ d.p) :
    (d.matN.map (algebraMap ℚ ℂ)).det ≠ detsLiteralFormula d := by
  intro heq
  let _ : Fintype {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1} :=
    Fintype.ofEquiv _ d.evenNeOneCharEquiv
  let k := Fintype.card {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1}
  have hk2 : 2 ≤ k := by
    have hn3 : 3 ≤ d.n := by have := d.two_mul_n; omega
    rw [show k = Fintype.card {j : Fin d.n // j ≠ 0} from
      Fintype.card_congr d.evenNeOneCharEquiv.symm]
    let j₁ : {j : Fin d.n // j ≠ 0} := ⟨⟨1, by omega⟩, fun h ↦ by cases h⟩
    let j₂ : {j : Fin d.n // j ≠ 0} := ⟨⟨2, by omega⟩, fun h ↦ by cases h⟩
    have hj12 : j₁ ≠ j₂ := fun h ↦ by
      have := congrArg (fun x : {j : Fin d.n // j ≠ 0} ↦ x.1.1) h; dsimp [j₁, j₂] at this; omega
    exact Finset.card_le_card (s := {j₁, j₂}) (t := Finset.univ)
      (Finset.subset_univ _) |>.trans_eq' (Finset.card_pair hj12).symm
  let P := ∏ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1}, χ.1.generalizedBernoulli 2
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun χ _ ↦
    DirichletCharacter.generalizedBernoulli_two_ne_zero_of_prime d.hp χ.2.2 χ.2.1
  rw [d.det_matN, detsLiteralFormula, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at heq
  change (-1 : ℂ) ^ ((d.n - 1) / 2) * (-(d.n : ℂ) / 6) * ((1 / 4 : ℂ) ^ k * P) =
    (-(d.n : ℂ) / 24) * P at heq
  have hcancelP : (-1 : ℂ) ^ ((d.n - 1) / 2) * (-(d.n : ℂ) / 6) * (1 / 4 : ℂ) ^ k =
      -(d.n : ℂ) / 24 := mul_right_cancel₀ hP0 (by linear_combination heq)
  have hnorm := congrArg norm hcancelP
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div,
    Complex.norm_natCast] at hnorm
  norm_num at hnorm
  have hn_pos : (0 : ℝ) < d.n := Nat.cast_pos.mpr d.n_pos
  have hpow_eq : ((1 : ℝ) / 4) ^ k = 1 / 4 := by
    have : (d.n : ℝ) * (((1 : ℝ) / 4) ^ k / 6) = (d.n : ℝ) * (1 / 24) := by linarith
    have h1 := mul_left_cancel₀ hn_pos.ne' this
    linarith
  have hpow_le : ((1 : ℝ) / 4) ^ k ≤ ((1 : ℝ) / 4) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
  linarith

/-! ### 3. Erratum 3: Section 5 Constant `D` (`main.tex:940`) -/

/-- Sum `C = ∑_{i=0}^{n-2} (-α^{2i+2})` from `main.tex:939`. -/
def constCLiteral (d : PrimeData) : ℤ :=
  ∑ i ∈ Finset.range (d.n - 1), -(d.α ^ (2 * i + 2))

/-- Literal formula `D_TeX` on `main.tex:940`, which subtracts `p * β * (n - 1)` a second time. -/
def constDLiteral (d : PrimeData) : ℤ :=
  (∑ i ∈ Finset.range (d.n - 1),
    ((d.p : ℤ) * (d.α ^ (2 * i + 2) - 1) - d.α ^ (2 * i + 2) +
      (d.p : ℤ) * d.β * (d.α ^ (2 * i + 2) - 1))) -
    (d.p : ℤ) * d.β * ((d.n : ℤ) - 1)

/-- Repaired formula `D` (`PrimeData.constD` in `Basis.lean`), omitting the duplicate
`- p * β * (n - 1)` term. -/
def constDRepaired (d : PrimeData) : ℤ :=
  ∑ i ∈ Finset.range (d.n - 1),
    ((d.p : ℤ) * (d.α ^ (2 * i + 2) - 1) - d.α ^ (2 * i + 2) +
      (d.p : ℤ) * d.β * (d.α ^ (2 * i + 2) - 1))

/-- **Erratum 3 (`p = 5, α = 2`)**: the literal `D_TeX` on `main.tex:940` fails the integrality
condition `12p ∣ β(C - 1) + D_TeX - 1` required for `C₃ ∈ ℤ` (`35` is not divisible by `60`),
whereas the repaired `constDRepaired` satisfies it (`60` is divisible by `60`). -/
theorem erratum3_not_constDLiteral_divisible :
    constCLiteral errataFive = -4 ∧
      constDLiteral errataFive = 61 ∧
      constDRepaired errataFive = 86 ∧
      ¬ (12 * (errataFive.p : ℤ)) ∣
          (errataFive.β * (constCLiteral errataFive - 1) + constDLiteral errataFive - 1) ∧
      (12 * (errataFive.p : ℤ)) ∣
        (errataFive.β * (constCLiteral errataFive - 1) + constDRepaired errataFive - 1) := by
  dsimp [constCLiteral, constDLiteral, constDRepaired]
  rw [errataFive.beta_def, errataFive.n_def]
  norm_num [errataFive]

/-! ### 4. Erratum 4: Proposition 28 (`main.tex:1478-1496`) -/

/-- Literal `E`-exponent formula `e_i = -6/n^2 + b_i` from `main.tex:1480`. -/
noncomputable def expEP0Q0Literal (d : PrimeData) (i : Fin d.n) : ℚ :=
  -(6 : ℚ) / (d.n : ℚ) ^ 2 + d.bernB i

/-- Literal `F`-exponent formula `f_0 = 0`, `f_i = b_{n-1} - b_{i-1}` (`i ≥ 1`) from
`main.tex:1478, 1481`. -/
noncomputable def expFP0Q0Literal (d : PrimeData) (i : Fin d.n) : ℚ :=
  if i = 0 then 0 else d.bernB d.lastIdx - d.bernB (i - 1)

/-- **Erratum 4 (`p = 5, α = 2`)**: the literal exponents `(expEP0Q0Literal, expFP0Q0Literal)` equal
`((-2, -7), (0, -5))`, fail the divisor equation `Bl(M, 1/12) *ᵥ (e, f) = (δ_{P_0}, -δ_{Q_0})` at
row `P_0` (`5/6 ≠ 1`), and fail the `12`-divisibility congruence `12 ∣ ∑ (p * e_i + f_i)` (`-50` is
not divisible by `12`, requiring multiplier `N = 6` instead of `N = 1`). -/
theorem erratum4_not_order_P0_sub_Q0_literal_exponents :
    expEP0Q0Literal errataFive 0 = -2 ∧
      expEP0Q0Literal errataFive 1 = -7 ∧
      expFP0Q0Literal errataFive 0 = 0 ∧
      expFP0Q0Literal errataFive 1 = -5 ∧
      (errataFive.matBl *ᵥ Sum.elim (expEP0Q0Literal errataFive) (expFP0Q0Literal errataFive))
        (Sum.inl 0) = (5 / 6 : ℚ) ∧
      errataFive.matBl *ᵥ Sum.elim (expEP0Q0Literal errataFive) (expFP0Q0Literal errataFive) ≠
        Sum.elim (Pi.single 0 (1 : ℚ)) (-Pi.single 0 (1 : ℚ)) ∧
      ¬ (12 : ℤ) ∣ ∑ i : Fin errataFive.n,
          ((errataFive.p : ℤ) * (if (i : ℕ) = 0 then -2 else -7) +
            (if (i : ℕ) = 0 then 0 else -5)) ∧
      (12 : ℤ) ∣ ∑ i : Fin errataFive.n,
          ((errataFive.p : ℤ) * (if (i : ℕ) = 0 then -12 else -42) +
            (if (i : ℕ) = 0 then 0 else -30)) := by
  have ha0 : errataFive.bernA 0 = 1 / 60 :=
    bernA_eval_rat 0 (by
      change (1 / 60 : ℚ) = (5 : ℚ) / 2 *
        ((Int.fract ((1 : ℚ) / 5)) ^ 2 - Int.fract ((1 : ℚ) / 5) + 1 / 6)
      rw [int_fract_of_zero_le_lt_one (by norm_num) (by norm_num)]; norm_num)
  have ha1 : errataFive.bernA 1 = -11 / 60 :=
    bernA_eval_rat 1 (by
      change (-11 / 60 : ℚ) = (5 : ℚ) / 2 *
        ((Int.fract ((2 : ℚ) / 5)) ^ 2 - Int.fract ((2 : ℚ) / 5) + 1 / 6)
      rw [int_fract_of_zero_le_lt_one (by norm_num) (by norm_num)]; norm_num)
  have hn5 : errataFive.n = 2 := rfl
  let e2 : Fin errataFive.n ≃ Fin 2 := finCongr rfl
  let M2 : Matrix (Fin 2) (Fin 2) ℚ := !![(1 / 60 : ℚ), -11 / 60; -11 / 60, 1 / 60]
  have hM : errataFive.matM.reindex e2 e2 = M2 := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, PrimeData.matM_apply]
    fin_cases i <;> fin_cases j <;> dsimp
    · have hij : e2.symm 0 + e2.symm 0 = 0 := by decide
      rw [hij, ha0]; norm_num [M2]
    · have hij : e2.symm 0 + e2.symm 1 = 1 := by decide
      rw [hij, ha1]; norm_num [M2]
    · have hij : e2.symm 1 + e2.symm 0 = 1 := by decide
      rw [hij, ha1]; norm_num [M2]
    · have hij : e2.symm 1 + e2.symm 1 = 0 := by decide
      rw [hij, ha0]; norm_num [M2]
  let inv5 : Matrix (Fin 2) (Fin 2) ℚ := !![(-1 / 2 : ℚ), -11 / 2; -11 / 2, -1 / 2]
  have hmul : errataFive.matM * (inv5.reindex e2.symm e2.symm) = 1 := by
    apply (Matrix.reindexLinearEquiv ℚ ℚ e2 e2).injective
    have hm1 : Matrix.reindex e2 e2 (errataFive.matM * inv5.reindex e2.symm e2.symm) =
        M2 * inv5 := by
      ext i j
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
        ← e2.symm.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : errataFive.matM (e2.symm i) (e2.symm k) = M2 i k :=
        congrFun (congrFun hM i) k
      have h2 : (inv5.reindex e2.symm e2.symm) (e2.symm k) (e2.symm j) = inv5 k j := by
        simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [h1, h2]
    change Matrix.reindex e2 e2 (errataFive.matM * inv5.reindex e2.symm e2.symm) =
      Matrix.reindex e2 e2 1
    rw [hm1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M2, inv5, Matrix.mul_apply, Fin.sum_univ_two, Matrix.reindex_apply,
        Matrix.submatrix_apply] <;>
      norm_num
  have hinv : errataFive.matM⁻¹ = inv5.reindex e2.symm e2.symm := Matrix.inv_eq_right_inv hmul
  have hb0 : errataFive.bernB 0 = -1 / 2 := by
    rw [errataFive.bernB_def, neg_zero, hinv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]
    have h0 : e2 0 = 0 := by decide
    rw [h0]; norm_num [inv5]
  have hb1 : errataFive.bernB 1 = -11 / 2 := by
    have hneg1 : (-1 : Fin errataFive.n) = 1 := by decide
    rw [errataFive.bernB_def, hneg1, hinv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]
    have h0 : e2 0 = 0 := by decide
    have h1 : e2 1 = 1 := by decide
    rw [h0, h1]; norm_num [inv5]
  have hn2 : (errataFive.n : ℚ) = 2 := by rw [hn5]; norm_num
  have hlast : errataFive.lastIdx = 1 := by rw [errataFive.lastIdx_def]; decide
  have he0 : expEP0Q0Literal errataFive 0 = -2 := by
    rw [expEP0Q0Literal, hn2, hb0]; norm_num
  have he1 : expEP0Q0Literal errataFive 1 = -7 := by
    rw [expEP0Q0Literal, hn2, hb1]; norm_num
  have hf0 : expFP0Q0Literal errataFive 0 = 0 := by simp [expFP0Q0Literal]
  have hf1 : expFP0Q0Literal errataFive 1 = -5 := by
    have h10 : (1 : Fin errataFive.n) ≠ 0 := by decide
    have hsub : (1 : Fin errataFive.n) - 1 = 0 := by decide
    rw [expFP0Q0Literal, ite_eq_right_iff.mpr fun h ↦ absurd h h10, hlast, hsub, hb1, hb0]
    norm_num
  have hrow0 :
      (errataFive.matBl *ᵥ Sum.elim (expEP0Q0Literal errataFive) (expFP0Q0Literal errataFive))
        (Sum.inl 0) = (5 / 6 : ℚ) := by
    rw [errataFive.matBl_def, Matrix.twoBlockConst_mulVec]
    simp only [Sum.elim_inl, mulVec, dotProduct, PrimeData.matM_apply]
    rw [← e2.symm.sum_comp, ← e2.symm.sum_comp, Fin.sum_univ_two, Fin.sum_univ_two]
    have hs0 : e2.symm 0 = 0 := by decide
    have hs1 : e2.symm 1 = 1 := by decide
    rw [hs0, hs1, add_zero, zero_add, ha0, ha1, he0, he1, hf0, hf1]
    norm_num
  have hne_vec :
      errataFive.matBl *ᵥ Sum.elim (expEP0Q0Literal errataFive) (expFP0Q0Literal errataFive) ≠
        Sum.elim (Pi.single 0 (1 : ℚ)) (-Pi.single 0 (1 : ℚ)) := fun h ↦ by
    have h0 := congrFun h (Sum.inl 0)
    rw [hrow0] at h0
    simp only [Sum.elim_inl, Pi.single_eq_same] at h0
    norm_num at h0
  refine ⟨he0, he1, hf0, hf1, hrow0, hne_vec, ?_, ?_⟩
  · rw [← e2.symm.sum_comp, Fin.sum_univ_two, errataFive_p]
    decide
  · rw [← e2.symm.sum_comp, Fin.sum_univ_two, errataFive_p]
    decide

/-! ### 5. Erratum 5: `Theorem \ref{KLthm}` (`main.tex:579-593`) -/

section Erratum5

open Complex Filter Matrix.ProjectiveSpecialLinearGroup MulAction
open UpperHalfPlane hiding I
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped MatrixGroups Real Topology

private lemma Gamma35_cuspDatum_width
    (D : ((CongruenceSubgroup.Gamma 35).map sl2zToPSL2R).CuspDatum) (γ : SL(2, ℤ))
    (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹) : D.width = 35 := by
  have hconj_mem (j : ℤ) :
      γ * ModularGroup.T ^ j * γ⁻¹ ∈ CongruenceSubgroup.Gamma 35 ↔ (35 : ℤ) ∣ j := by
    rw [show γ * ModularGroup.T ^ j * γ⁻¹ ∈ CongruenceSubgroup.Gamma 35 ↔
        ModularGroup.T ^ j ∈ CongruenceSubgroup.Gamma 35 from
      ⟨fun h ↦ by simpa [mul_assoc] using (CongruenceSubgroup.Gamma_normal 35).conj_mem _ h γ⁻¹,
       fun h ↦ (CongruenceSubgroup.Gamma_normal 35).conj_mem _ h γ⟩,
      CongruenceSubgroup.Gamma_mem]
    simp [ModularGroup.coe_T_zpow, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hg_mem : sl2zToPSL2R (γ * ModularGroup.T ^ (35 : ℤ) * γ⁻¹) ∈
      (CongruenceSubgroup.Gamma 35).map sl2zToPSL2R :=
    Subgroup.mem_map_of_mem _ ((hconj_mem 35).mpr dvd_rfl)
  let g₀ : ((CongruenceSubgroup.Gamma 35).map sl2zToPSL2R) := ⟨_, hg_mem⟩
  have hg₀_conj : D.scaling * (g₀ : PSL(2, ℝ)) * D.scaling⁻¹ = upperRightHom (35 : ℝ) := by
    simp only [g₀, hσ, map_mul, map_inv, TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow,
      Int.cast_ofNat]
    group
  have hc : D.cusp = D.scaling⁻¹ • (OnePoint.infty : OnePoint ℝ) := by
    rw [← D.scaling_smul_cusp, inv_smul_smul]
  have hg₀_stab : g₀ ∈ stabilizer ((CongruenceSubgroup.Gamma 35).map sl2zToPSL2R) D.cusp := by
    rw [mem_stabilizer_iff, Subgroup.smul_def, hc]
    calc (g₀ : PSL(2, ℝ)) • D.scaling⁻¹ • (OnePoint.infty : OnePoint ℝ)
        = (D.scaling⁻¹ * (D.scaling * (g₀ : PSL(2, ℝ)) * D.scaling⁻¹)) •
            (OnePoint.infty : OnePoint ℝ) := by
          simp only [← mul_smul]; congr 1; group
      _ = D.scaling⁻¹ • upperRightHom (35 : ℝ) • (OnePoint.infty : OnePoint ℝ) := by
          rw [hg₀_conj, mul_smul]
      _ = D.scaling⁻¹ • (OnePoint.infty : OnePoint ℝ) := by rw [upperRightHom_smul_infty]
  obtain ⟨k, hk⟩ := D.mem_stabilizer_iff_conj.mp hg₀_stab
  rw [hg₀_conj] at hk
  have hk_real : (35 : ℝ) = (k : ℝ) * D.width := upperRightHom_injective hk
  obtain ⟨h, hh, hgen⟩ := Subgroup.mem_map.mp D.generator.2
  let m : SL(2, ℤ) := γ⁻¹ * h * γ
  have hγσ : sl2zToPSL2R γ = D.scaling⁻¹ := by rw [hσ, inv_inv]
  have hm_psl : sl2zToPSL2R m = upperRightHom D.width := by
    simp only [m, map_mul, map_inv, hgen]
    rw [← hσ, hγσ, D.scaling_mul_generator_mul_inv]
  have hm10 : m 1 0 = 0 := by
    refine (TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff m).mp ?_
    rw [hm_psl, upperRightHom_smul_infty]
  rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hm10 with hm_eq | hm_eq
  · let j : ℤ := m 0 1
    have hj_eq : γ * ModularGroup.T ^ j * γ⁻¹ = h := by simp only [j, ← hm_eq, m]; group
    obtain ⟨t, ht⟩ := (hconj_mem j).mp (hj_eq.symm ▸ hh)
    have hwidth_j : D.width = (j : ℝ) :=
      upperRightHom_injective (by rw [← hm_psl, hm_eq, TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow])
    have hkt : k * t = 1 := by
      have hwt : (35 : ℝ) * ((k : ℝ) * (t : ℝ)) = (35 : ℝ) * 1 := by
        calc (35 : ℝ) * ((k : ℝ) * (t : ℝ)) = (k : ℝ) * ((35 : ℝ) * (t : ℝ)) := by ring
          _ = (k : ℝ) * (j : ℝ) := by rw [← Int.cast_ofNat 35, ← Int.cast_mul, ← ht]
          _ = (35 : ℝ) * 1 := by rw [← hwidth_j, ← hk_real, mul_one]
      exact_mod_cast mul_left_cancel₀ (by norm_num : (35 : ℝ) ≠ 0) hwt
    have ht_pos : 0 < t := by
      have hj_pos : 0 < j := by exact_mod_cast (hwidth_j ▸ D.width_pos)
      rw [ht] at hj_pos
      nlinarith
    have hk_pos : 0 < k := by by_contra hk0; nlinarith [ht_pos, hkt]
    have ht1 : t = 1 := by nlinarith [hk_pos, ht_pos, hkt]
    rw [hwidth_j, ht, ht1, mul_one]; norm_num
  · exfalso
    have htrace : (h : Matrix (Fin 2) (Fin 2) ℤ).trace = (m : Matrix (Fin 2) (Fin 2) ℤ).trace := by
      have hm_eq' : h = γ * m * γ⁻¹ := by simp only [m]; group
      have hhm : (h : Matrix (Fin 2) (Fin 2) ℤ) = (γ : Matrix (Fin 2) (Fin 2) ℤ) *
          (m : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [hm_eq']; rfl
      rw [hhm, Matrix.trace_mul_cycle]
      have hinv : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
          1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [hinv, one_mul]
    have hm_trace : (m : Matrix (Fin 2) (Fin 2) ℤ).trace = -2 := by
      rw [hm_eq]; simp [Matrix.trace, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
    have hh_trace : (((h : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ZMod 35) = 2 := by
      have hh' := (CongruenceSubgroup.Gamma_mem).mp hh
      rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, Int.cast_add,
        hh'.1, hh'.2.2.2]
      norm_num
    have h4 : (4 : ZMod 35) = 0 := by
      have h2eq : (2 : ZMod 35) = -2 := by
        calc (2 : ZMod 35) = (((h : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ZMod 35) :=
              hh_trace.symm
          _ = (((m : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ZMod 35) := by rw [htrace]
          _ = ((-2 : ℤ) : ZMod 35) := by rw [hm_trace]
          _ = -2 := by decide
      linear_combination h2eq
    exact absurd h4 (by decide)

private def csMatTuples35 : List (ℕ × ℤ × ℤ × ℤ × ℤ) :=
  [(1, 0, -1, 1, 0), (2, 35, -18, 2, -1), (3, 35, -12, 3, -1), (4, 35, -9, 4, -1),
   (6, 35, -6, 6, -1), (8, 35, 13, 8, 3), (9, 35, -4, 9, -1), (11, 35, 19, 11, 6),
   (12, 35, -3, 12, -1), (13, 35, 8, 13, 3), (16, 35, 24, 16, 11), (17, 35, 2, 17, 1)]

private lemma csMatTuples35_valid :
    csMatTuples35.all (fun (c, a, b, c', d) ↦
      a * d - b * c' == 1 && (35 : ℤ) ∣ a && c' == (c : ℤ)) = true := by decide

private lemma csMatTuples35_fst : csMatTuples35.map Prod.fst = KL35.csList35 := by
  rw [KL35.csList35_eq]; decide

private lemma csMatTuples35_len : csMatTuples35.length = 12 := by decide

private lemma wb2Val35_eq (k : ℕ) : KL35.wb2Val35 k = 1 + 12 * KL35.qPoly35 k :=
  KL35.wb2Val35_eq_one_add_twelve_qPoly35 k

private lemma bernoulli_two_fract_div35 (k : ℕ) :
    (35 / 2 : ℝ) * bernoulliFun 2 (((k % 35 : ℕ) : ℝ) / 35) =
      (KL35.wb2Val35 (k % 35) : ℝ) / 420 := by
  rw [bernoulliFun_two, KL35.wb2Val35_cast]
  ring

private lemma nonIntegral_zmod35_filter (a : Fin 2 → ZMod 35)
    (ha : a ∈ (Finset.univ : Finset (Fin 2 → ZMod 35)).filter (· ≠ 0)) :
    ∀ t : Fin 2 → ℤ, (fun j ↦ ((a j).val : ℝ) / 35) ≠ fun j ↦ (t j : ℝ) := by
  intro t ht
  apply (Finset.mem_filter.mp ha).2
  ext j
  have hj := congrFun ht j
  have htj : ((a j).val : ℤ) = 35 * t j := by exact_mod_cast (by linarith [hj] :
    ((a j).val : ℝ) = 35 * (t j : ℝ))
  have hlt := (a j).val_lt
  have h0 : (a j).val = 0 := by omega
  exact (ZMod.val_eq_zero _).mp h0

/-- **Erratum 5 (counterexample at `N = 35`)**: `KL35.klCounterexample` is a modular unit on
`Γ(35)` (where `Nat.Coprime 35 6` and `¬ (35 = 1 ∨ IsPrimePow 35)`) that cannot be written as a
constant multiple of a product of level-`35` Siegel functions (`main.tex:579-593`). Proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem erratum5_not_KLthm_thirtyfive :
    Nat.Coprime 35 6 ∧ ¬ (35 = 1 ∨ IsPrimePow 35) ∧
      ∃ f : ℍ → ℂ, ModularForm.IsModularUnit (CongruenceSubgroup.Gamma 35) f ∧
        ¬ ∃ (c : ℂˣ) (m : (Fin 2 → ZMod 35) → ℤ),
          ∀ τ : ℍ, f τ = (c : ℂ) *
            ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod 35)).filter (· ≠ 0),
              TauCeti.ModularForm.siegelFunction (fun j ↦ ((a j).val : ℝ) / 35) τ ^ m a := by
  have hnot35 : ¬ (35 = 1 ∨ IsPrimePow 35) := by
    rintro (h1 | ⟨p, k, hp, _, hpk⟩)
    · omega
    · have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
      have h5_35 : 5 ∣ p ^ k := hpk.symm ▸ (by norm_num : 5 ∣ 35)
      have h7_35 : 7 ∣ p ^ k := hpk.symm ▸ (by norm_num : 7 ∣ 35)
      have hp5 : 5 = p := (hp_nat.eq_one_or_self_of_dvd 5
        ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5_35)).resolve_left (by decide)
      have hp7 : 7 = p := (hp_nat.eq_one_or_self_of_dvd 7
        ((by decide : Nat.Prime 7).dvd_of_dvd_pow h7_35)).resolve_left (by decide)
      omega
  refine ⟨by decide, hnot35, KL35.klCounterexample, KL35.klCounterexample_isModularUnit, ?_⟩
  rintro ⟨c, m, hrep⟩
  obtain ⟨u_kl, hu_kl, hu_kl_eq⟩ :=
    (ModularForm.isModularUnit_def (CongruenceSubgroup.Gamma 35) KL35.klCounterexample).mp
      KL35.klCounterexample_isModularUnit
  let cuUnit : (MeromorphicFunction
      ((CongruenceSubgroup.Gamma 35).map sl2zToPSL2R).CompactifiedQuotient)ˣ :=
    Units.map (algebraMap ℂ (MeromorphicFunction
      ((CongruenceSubgroup.Gamma 35).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom c⁻¹
  have hcu_val (τ : ℍ) :
      (cuUnit.1 : MeromorphicFunction
          ((CongruenceSubgroup.Gamma 35).map sl2zToPSL2R).CompactifiedQuotient)
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
      (((c⁻¹ : ℂˣ) : ℂ) : OnePoint ℂ) := by
    change algebraMap ℂ (MeromorphicFunction
        ((CongruenceSubgroup.Gamma 35).map sl2zToPSL2R).CompactifiedQuotient)
      ((c⁻¹ : ℂˣ) : ℂ) _ = _
    rw [TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap]
  let cu : ModularForm.modularUnitSubgroup (CongruenceSubgroup.Gamma 35) :=
    ⟨cuUnit, ModularForm.mem_modularUnitSubgroup.mpr fun z ↦ by
      rw [hcu_val z]
      exact ⟨by simp [c.ne_zero], OnePoint.coe_ne_infty _⟩⟩
  let u_kl_sub : ModularForm.modularUnitSubgroup (CongruenceSubgroup.Gamma 35) := ⟨u_kl, hu_kl⟩
  let u_siegel : ModularForm.modularUnitSubgroup (CongruenceSubgroup.Gamma 35) := cu * u_kl_sub
  have hu_siegel_eq (τ : ℍ) :
      (u_siegel.1 : MeromorphicFunction
          ((CongruenceSubgroup.Gamma 35).map sl2zToPSL2R).CompactifiedQuotient)
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
      ((∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod 35)).filter (· ≠ 0),
          TauCeti.ModularForm.siegelFunction (fun j ↦ ((a j).val : ℝ) / 35) τ ^ m a : ℂ) :
          OnePoint ℂ) := by
    have hu_mul : (u_siegel.1 : MeromorphicFunction
          ((CongruenceSubgroup.Gamma 35).map sl2zToPSL2R).CompactifiedQuotient) =
        (cu.1 : MeromorphicFunction _) * (u_kl : MeromorphicFunction _) := rfl
    rw [hu_mul, MeromorphicFunction.mul_apply (by rw [hcu_val τ]; exact OnePoint.coe_ne_infty _)
        (ModularForm.mem_modularUnitSubgroup.mp hu_kl τ).2,
      MeromorphicFunction.finitePart_of_eq_coe (hcu_val τ),
      MeromorphicFunction.finitePart_of_eq_coe (hu_kl_eq τ), hrep τ]
    simp [c.ne_zero]
  have hdiv_eq :
      ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma 35) (Additive.ofMul u_siegel) =
        ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma 35)
          (Additive.ofMul u_kl_sub) := by
    have hker : Additive.ofMul cu ∈
        (ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma 35)).ker := by
      rw [ModularForm.ker_modularUnitDivisorHom, Additive.mem_toAddSubgroup,
        ModularForm.mem_constantUnits]
      exact ⟨c⁻¹, rfl⟩
    change ModularForm.modularUnitDivisorHom _ (Additive.ofMul cu + Additive.ofMul u_kl_sub) = _
    rw [map_add, AddMonoidHom.mem_ker.mp hker, zero_add]
  let s35 : Finset (Fin 2 → ZMod 35) :=
    (Finset.univ : Finset (Fin 2 → ZMod 35)).filter (· ≠ 0)
  let M_sum : ℤ := ∑ a ∈ s35, m a
  have hcusp : ∀ t ∈ csMatTuples35, ∃ k : ℤ,
      840 * k = KL35.cuspOrder840_35 t.1 ∧
      420 * k = M_sum + 12 * ∑ a ∈ s35, m a * KL35.qPoly35 (((a 1).val * t.1) % 35) := by
    rintro ⟨c_val, a_c, b_c, c_c, d_c⟩ ht
    have hval := List.all_eq_true.mp csMatTuples35_valid _ ht
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    rcases hval with ⟨⟨hdet, ha35⟩, hcc⟩
    subst hcc
    let γ_c : SL(2, ℤ) := ⟨!![a_c, b_c; (c_val : ℤ), d_c], by simpa [Matrix.det_fin_two] using hdet⟩
    obtain ⟨D, _, hDσ⟩ :=
      ((CongruenceSubgroup.Gamma 35).isCuspPoint_map_sl2zToPSL2R_smul_infty γ_c).exists_cuspDatum
        (σ := (sl2zToPSL2R γ_c)⁻¹) (inv_smul_smul (sl2zToPSL2R γ_c) (OnePoint.infty : OnePoint ℝ))
    have hwidth := Gamma35_cuspDatum_width D γ_c hDσ
    obtain ⟨L, hL, htend⟩ := KL35.tendsto_norm_klCounterexample_div_rpow γ_c
    have hsmul (τ : ℍ) : D.scaling⁻¹ • τ = γ_c • τ := by
      rw [hDσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    obtain ⟨k_kl, hk_ord, hk_real⟩ :=
      Subgroup.CompactifiedQuotient.order_ofCusp_eq_of_tendsto_norm_div_rpow D
        (Units.ne_zero u_kl) (.of_forall fun τ ↦ by rw [hsmul]; exact hu_kl_eq (γ_c • τ))
        hL (by simpa only [hsmul] using htend)
    obtain ⟨k_sp, hsp_ord, hsp_real⟩ := ModularForm.order_ofCusp_siegelProd
      (u := u_siegel.1) s35
      (fun a j ↦ ((a j).val : ℝ) / 35) m nonIntegral_zmod35_filter hu_siegel_eq γ_c D hDσ
    have hord_eq : (k_kl : WithTop ℤ) = (k_sp : WithTop ℤ) := by
      have hc1 := ModularForm.coeff_modularUnitDivisorHom (CongruenceSubgroup.Gamma 35)
        (Additive.ofMul u_kl_sub) (Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit)
      have hc2 := ModularForm.coeff_modularUnitDivisorHom (CongruenceSubgroup.Gamma 35)
        (Additive.ofMul u_siegel) (Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit)
      dsimp at hc1 hc2
      rw [← hk_ord, ← hsp_ord, ← hc1, ← hc2, hdiv_eq]
    have hkeq : k_kl = k_sp := WithTop.coe_injective hord_eq
    subst hkeq
    rcases ha35 with ⟨q, hq⟩
    refine ⟨k_kl, ?_, ?_⟩
    · have hfr_kl : ∀ p ∈ KL35.suppChunks35.flatten,
          Int.fract ((KL35.siegelVec35 (KL35.klCoord35 p) ᵥ*
            (γ_c : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0) =
            ((((35 - p.1) * c_val) % 35 : ℕ) : ℝ) / 35 := by
        intro p hp
        obtain ⟨hp1, hp2, _⟩ := KL35.mem_suppChunks35_spec hp
        let k := ((35 - p.1) * c_val) % 35
        have hk_lt : k < 35 := Nat.mod_lt _ (by decide)
        have hdvd : (35 : ℤ) ∣ (p.1 : ℤ) * (c_val : ℤ) + (k : ℤ) := by
          have hdm : 35 * ((35 - p.1) * c_val / 35) + k = (35 - p.1) * c_val :=
            Nat.div_add_mod _ _
          have hdm' : (35 : ℤ) * (((35 - p.1) * c_val / 35 : ℕ) : ℤ) + (k : ℤ) =
              (35 - (p.1 : ℤ)) * (c_val : ℤ) := by
            have h' : (35 : ℤ) * (((35 - p.1) * c_val / 35 : ℕ) : ℤ) + (k : ℤ) =
                ((35 - p.1 : ℕ) : ℤ) * (c_val : ℤ) := by
              exact_mod_cast hdm
            rw [Nat.cast_sub hp1.le] at h'
            push_cast at h'
            exact h'
          refine ⟨(c_val : ℤ) - (((35 - p.1) * c_val / 35 : ℕ) : ℤ), ?_⟩
          linarith
        obtain ⟨s, hs⟩ := hdvd
        have hvec : (KL35.siegelVec35 (KL35.klCoord35 p) ᵥ*
              (γ_c : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 =
            ((k : ℝ) / 35) + (((p.2.1 : ℤ) * q - s : ℤ) : ℝ) := by
          simp only [KL35.siegelVec35_zero, KL35.siegelVec35_one, KL35.klCoord35_zero,
            KL35.klCoord35_one, Matrix.vecMul, dotProduct,
            Fin.sum_univ_two, Matrix.map_apply, Int.coe_castRingHom, ZMod.val_natCast,
            Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2, γ_c, hq]
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
          have hs' : (p.1 : ℝ) * (c_val : ℝ) + (k : ℝ) = 35 * (s : ℝ) := by exact_mod_cast hs
          push_cast; field_simp; linarith
        rw [hvec, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by positivity,
          (div_lt_one (by norm_num)).mpr (by exact_mod_cast hk_lt)⟩]
      have hsum_univ :
          (∑ x ∈ KL35.suppFinset35, (KL35.klWeight x : ℝ) * bernoulliFun 2 (Int.fract
            ((KL35.siegelVec35 x ᵥ*
              (γ_c : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0))) =
          ∑ x : Fin 2 → ZMod 35, (KL35.klWeight x : ℝ) * bernoulliFun 2 (Int.fract
            ((KL35.siegelVec35 x ᵥ*
              (γ_c : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnx ↦ ?_
        rw [KL35.mem_suppFinset35, not_not] at hnx
        simp [hnx]
      have hmul_real : ((840 * k_kl : ℤ) : ℝ) =
          ((KL35.suppChunks35.map fun ch ↦
            (ch.map fun p ↦ (if p.2.2 then (1 : ℤ) else -1) *
              KL35.wb2Val35 (((35 - p.1) * c_val) % 35)).sum).sum : ℤ) := by
        have hk840 : ((840 * k_kl : ℤ) : ℝ) = 840 * (k_kl : ℝ) := by push_cast; rfl
        have hsum_eq := KL35.sum_klWeight_mul (M := ℝ) (fun x ↦
          (7350 : ℝ) * bernoulliFun 2 (Int.fract ((KL35.siegelVec35 x ᵥ*
            (γ_c : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)))
        simp only [zsmul_eq_mul, Int.cast_ite, Int.cast_one, Int.cast_neg] at hsum_eq
        have hmul_7350 : (7350 : ℝ) * ∑ x : Fin 2 → ZMod 35, (KL35.klWeight x : ℝ) *
              bernoulliFun 2 (Int.fract ((KL35.siegelVec35 x ᵥ*
                (γ_c : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) =
            ∑ x : Fin 2 → ZMod 35, (KL35.klWeight x : ℝ) * ((7350 : ℝ) *
              bernoulliFun 2 (Int.fract ((KL35.siegelVec35 x ᵥ*
                (γ_c : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hk840, hk_real, hwidth, hsum_univ, ← mul_assoc (35 : ℝ) (1 / 4 : ℝ),
          ← mul_assoc (840 : ℝ), show (840 : ℝ) * (35 * (1 / 4 : ℝ)) = 7350 by norm_num,
          hmul_7350, hsum_eq]
        simp only [Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_mul,
          Int.cast_ite, Int.cast_one, Int.cast_neg]
        refine congrArg List.sum (List.map_congr_left fun ch hch ↦ ?_)
        refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
        have hp_flat : p ∈ KL35.suppChunks35.flatten := List.mem_flatten.mpr ⟨ch, hch, hp⟩
        rw [hfr_kl p hp_flat]
        have hwb : (7350 : ℝ) * bernoulliFun 2 ((((35 - p.1) * c_val % 35 : ℕ) : ℝ) / 35) =
            (KL35.wb2Val35 (((35 - p.1) * c_val) % 35) : ℝ) := by
          rw [show (7350 : ℝ) = 420 * (35 / 2 : ℝ) by norm_num, mul_assoc,
            bernoulli_two_fract_div35]
          exact mul_div_cancel₀ _ (by norm_num)
        rw [hwb]
      have hord_eq' := KL35.cuspOrder840_35_eq_sum c_val
      exact Int.cast_injective (α := ℝ) (hmul_real.trans (congrArg Int.cast hord_eq'.symm))
    · have hfr_sp (a : Fin 2 → ZMod 35) :
          Int.fract (((fun j ↦ ((a j).val : ℝ) / 35) ᵥ*
            (γ_c : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0) =
            ((((a 1).val * c_val) % 35 : ℕ) : ℝ) / 35 := by
        have hdiv_mod := Nat.div_add_mod ((a 1).val * c_val) 35
        have hvec : ((fun j ↦ ((a j).val : ℝ) / 35) ᵥ*
              (γ_c : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 =
            (((((a 1).val * c_val) % 35 : ℕ) : ℝ) / 35) +
              (((a 0).val : ℤ) * q + ((((a 1).val * c_val) / 35 : ℕ) : ℤ) : ℤ) := by
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
            Int.coe_castRingHom, γ_c, hq, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
            Matrix.cons_val_fin_one]
          have hdm : (35 : ℝ) * (((a 1).val * c_val / 35 : ℕ) : ℝ) +
              (((a 1).val * c_val % 35 : ℕ) : ℝ) = ((a 1).val : ℝ) * (c_val : ℝ) := by
            exact_mod_cast hdiv_mod
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
          field_simp; linarith
        rw [hvec, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by positivity,
          (div_lt_one (by norm_num)).mpr (by exact_mod_cast Nat.mod_lt _ (by decide))⟩]
      have h420 : ((420 * k_kl : ℤ) : ℝ) =
          ((∑ a ∈ s35, m a * KL35.wb2Val35 (((a 1).val * c_val) % 35) : ℤ) : ℝ) := by
        have hk420 : ((420 * k_kl : ℤ) : ℝ) = 420 * (k_kl : ℝ) := by push_cast; rfl
        rw [hk420, hsp_real, hwidth, show (420 : ℝ) * ((35 / 2 : ℝ) * _) =
            ∑ a ∈ s35, (m a : ℝ) * ((35 / 2 : ℝ) * bernoulliFun 2 (Int.fract
              (((fun j ↦ ((a j).val : ℝ) / 35) ᵥ*
                (γ_c : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) * 420) from by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring]
        push_cast
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hfr_sp a, bernoulli_two_fract_div35, div_mul_cancel₀ _ (by norm_num)]
      have h420_z := Int.cast_injective (α := ℝ) h420
      have hsum_split : (∑ a ∈ s35, m a * KL35.wb2Val35 (((a 1).val * c_val) % 35)) =
          M_sum + 12 * ∑ a ∈ s35, m a * KL35.qPoly35 (((a 1).val * c_val) % 35) := by
        simp only [wb2Val35_eq, mul_add, mul_one, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      exact h420_z.trans hsum_split
  let kOf : ℕ × ℤ × ℤ × ℤ × ℤ → ℤ := fun t ↦
    if h : t ∈ csMatTuples35 then Classical.choose (hcusp t h) else 0
  have hkOf_spec : ∀ t ∈ csMatTuples35,
      840 * kOf t = KL35.cuspOrder840_35 t.1 ∧
      420 * kOf t = M_sum + 12 * ∑ a ∈ s35, m a * KL35.qPoly35 (((a 1).val * t.1) % 35) := by
    intro t ht
    simp only [kOf]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact Classical.choose_spec (hcusp t ht)
  have hm_even : (2 : ℤ) ∣ M_sum := by
    have ht0 : ((1, 0, -1, 1, 0) : ℕ × ℤ × ℤ × ℤ × ℤ) ∈ csMatTuples35 := by decide
    have h1 := (hkOf_spec _ ht0).2
    have h12 : (12 : ℤ) ∣ M_sum :=
      ⟨35 * kOf (1, 0, -1, 1, 0) - ∑ a ∈ s35, m a * KL35.qPoly35 (((a 1).val * 1) % 35),
        by linarith⟩
    exact dvd_trans (by decide : (2 : ℤ) ∣ 12) h12
  let K_sum : ℤ := (csMatTuples35.map kOf).sum
  have hK3 : K_sum = 3 := by
    have hmul_list : ∀ (c : ℤ) (l : List (ℕ × ℤ × ℤ × ℤ × ℤ)) (f : _ → ℤ),
        c * (l.map f).sum = (l.map fun t ↦ c * f t).sum := fun c l f ↦ by
      induction l with
      | nil => simp
      | cons a l ih => simp [mul_add, ih]
    have h840 : 840 * K_sum = 2520 := by
      calc 840 * K_sum = (csMatTuples35.map fun t ↦ 840 * kOf t).sum := hmul_list 840 _ _
        _ = (csMatTuples35.map fun t ↦ KL35.cuspOrder840_35 t.1).sum := by
            congr 1; exact List.map_congr_left fun t ht ↦ (hkOf_spec t ht).1
        _ = (KL35.csList35.map KL35.cuspOrder840_35).sum := by
            rw [← csMatTuples35_fst, List.map_map]; rfl
        _ = 2520 := KL35.sum_cs_wb2_kl35
    omega
  have hK_even : (2 : ℤ) ∣ 35 * K_sum := by
    have hmul_list : ∀ (c : ℤ) (l : List (ℕ × ℤ × ℤ × ℤ × ℤ)) (f : _ → ℤ),
        c * (l.map f).sum = (l.map fun t ↦ c * f t).sum := fun c l f ↦ by
      induction l with
      | nil => simp
      | cons a l ih => simp [mul_add, ih]
    have h420 : 420 * K_sum = 12 * M_sum +
        12 * ∑ a ∈ s35, m a * (KL35.csList35.map fun c ↦
          KL35.qPoly35 (((a 1).val * c) % 35)).sum := by
      have h1 : 420 * K_sum = (csMatTuples35.map fun t ↦ 420 * kOf t).sum := hmul_list 420 _ _
      have h2 : (csMatTuples35.map fun t ↦ 420 * kOf t).sum =
          (csMatTuples35.map fun t ↦
            M_sum + 12 * ∑ a ∈ s35, m a * KL35.qPoly35 (((a 1).val * t.1) % 35)).sum := by
        congr 1; exact List.map_congr_left fun t ht ↦ (hkOf_spec t ht).2
      have h3 : ∀ (L : List (ℕ × ℤ × ℤ × ℤ × ℤ)),
          (L.map fun t ↦
            M_sum + 12 * ∑ a ∈ s35, m a * KL35.qPoly35 (((a 1).val * t.1) % 35)).sum =
          (L.length : ℤ) * M_sum +
            12 * ∑ a ∈ s35, m a * ((L.map Prod.fst).map fun c ↦
              KL35.qPoly35 (((a 1).val * c) % 35)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons t L ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [ih]
          simp only [mul_add, Finset.sum_add_distrib]
          ring
      rw [h1, h2, h3 csMatTuples35, csMatTuples35_len, csMatTuples35_fst]
      norm_num
    have h35 : 35 * K_sum = M_sum +
        ∑ a ∈ s35, m a * (KL35.csList35.map fun c ↦
          KL35.qPoly35 (((a 1).val * c) % 35)).sum := by linarith
    rw [h35]
    exact dvd_add hm_even (Finset.dvd_sum fun a _ ↦
      dvd_mul_of_dvd_right (KL35.sum_cs_Q_even35 (a 1).val (a 1).val_lt) _)
  rw [hK3] at hK_even
  omega

/-- **Erratum 5 (`Theorem \ref{KLthm}`, `main.tex:579-593`)**: the literal converse claim
for all `N` coprime to `6` (omitting `N = 1 ∨ IsPrimePow N`) is false, refuted by
`erratum5_not_KLthm_thirtyfive` under standard Lean axioms. -/
theorem erratum5_not_KLthm_literal :
    ¬ ∀ (N : ℕ) [NeZero N], Nat.Coprime N 6 → ∀ (f : ℍ → ℂ),
      ModularForm.IsModularUnit (CongruenceSubgroup.Gamma N) f →
        ∃ (c : ℂˣ) (m : (Fin 2 → ZMod N) → ℤ),
          ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
            m a * ((a 0).val : ℤ) ^ 2) ∧
          ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
            m a * ((a 1).val : ℤ) ^ 2) ∧
          ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
            m a * (((a 0).val : ℤ) * ((a 1).val : ℤ))) ∧
          ((12 : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0), m a) ∧
          ∀ τ : ℍ, f τ = (c : ℂ) *
            ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
              TauCeti.ModularForm.siegelFunction (fun j ↦ ((a j).val : ℝ) / N) τ ^ m a := by
  intro hKL
  obtain ⟨hcop, _, f, hf, hnot⟩ := erratum5_not_KLthm_thirtyfive
  obtain ⟨c, m, _, _, _, _, hrep⟩ := hKL 35 hcop f hf
  exact hnot ⟨c, m, hrep⟩

end Erratum5

end Papers.arxiv_2502_04084

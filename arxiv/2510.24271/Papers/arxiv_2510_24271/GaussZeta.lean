module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, J. M. Luck, "Regularized
   products of Gauss and Eisenstein integers and primes", arXiv:2510.24271v2,
   https://arxiv.org/abs/2510.24271v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import PaperLib.NumberTheory.LSeries.ChowlaMilnor
public import PaperLib.NumberTheory.LSeries.HurwitzZetaDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import PaperLib.NumberTheory.Zsqrtd.GaussianCounting
import PaperLib.NumberTheory.Zsqrtd.GaussianValuation
import PaperLib.NumberTheory.Zsqrtd.TwoSquareCounting

/-!
# Regularized Product of Nonzero Gaussian Integers

This module formalizes Section 1 eq. (4) and Section 3.1 of P. L. Krapivsky and J. M. Luck,
"Regularized products of Gauss and Eisenstein integers and primes" (`arXiv:2510.24271v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Results

- **Gaussian units and $4$-element orbits**: `mulByI`, `mulByI_iterate_four`,
  `injective_mulByI_orbit`, `card_unit_mul_orbit`.
- **Gaussian Dedekind zeta function**: `dirichletBeta`, `zeta4Sum`, `zeta4Sum_eq_coord`, `zeta4`,
  `summable_zeta4Sum`, and `zeta4Sum_eq_zeta4` ($\zeta_4(s) = 4\zeta(s)L_4(s)$).
- **Alternating and Hurwitz zeta formulas for $L_4(s)$**: `hasSum_dirichletBeta_pair` and
  `dirichletBeta_eq_sub_hurwitzZeta`.
- **Euler product and partial prime zeta functions**: `zeta41`, `zeta43`, `zeta41_mul_zeta43`,
  `dirichletBeta_eulerProduct_ne_two`, and `dirichletBeta_eq_partial`.
- **Special values at $s = 0$ and regularized product $|P_4|$**: `dirichletBeta_zero_eq`,
  `deriv_dirichletBeta_zero`, `zeta4_zero_eq`, `deriv_zeta4_zero`, `gaussIntRegProdSq_eq`,
  and `gaussIntRegProdAbs_eq` ($|P_4| = \Gamma(1/4)^2 / (2\sqrt{\pi})$).
-/

public section

namespace Papers.arxiv_2510_24271

open Complex Filter Topology

/-! ### 1. Gaussian units and 4-element orbit -/

/-- Multiplication by the imaginary unit $i = \langle 0, 1 \rangle$ on `GaussianInt`. -/
def mulByI (z : GaussianInt) : GaussianInt := ⟨0, 1⟩ * z

/-- Definitional formula for `mulByI`. -/
theorem mulByI_def (z : GaussianInt) : mulByI z = ⟨0, 1⟩ * z := by rfl

/-- Real part of `mulByI z`: $\mathrm{Re}(i z) = -\mathrm{Im}(z)$. -/
@[simp]
theorem mulByI_re (z : GaussianInt) : (mulByI z).re = -z.im := by
  simp [mulByI_def]

/-- Imaginary part of `mulByI z`: $\mathrm{Im}(i z) = \mathrm{Re}(z)$. -/
@[simp]
theorem mulByI_im (z : GaussianInt) : (mulByI z).im = z.re := by
  simp [mulByI_def]

/-- Coordinate form of multiplication by $i$: $(a, b) \mapsto (-b, a)$. -/
theorem mulByI_mk (a b : ℤ) : mulByI ⟨a, b⟩ = ⟨-b, a⟩ := by
  ext <;> simp

/-- Multiplication by $i$ preserves the Gaussian norm. -/
theorem norm_mulByI (z : GaussianInt) : (mulByI z).norm = z.norm := by
  simp [GaussianInt.norm_eq_sq_add_sq]; ring

/-- Fourfold iteration of multiplication by $i$ is the identity on `GaussianInt`. -/
theorem mulByI_iterate_four (z : GaussianInt) : mulByI^[4] z = z := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  ext <;> simp

/-- Explicit values of the four iterates of `mulByI` as products with the four units
$1, i, -1, -i$. -/
theorem mulByI_iterate_eq_unit_mul (z : GaussianInt) :
    mulByI^[0] z = (1 : GaussianInt) * z ∧
    mulByI^[1] z = (⟨0, 1⟩ : GaussianInt) * z ∧
    mulByI^[2] z = (-1 : GaussianInt) * z ∧
    mulByI^[3] z = (⟨0, -1⟩ : GaussianInt) * z := by
  refine ⟨by simp, by simp [mulByI_def], ?_, ?_⟩
  · ext <;> simp
  · ext <;> simp

/-- Every nonzero Gaussian integer has a $4$-element orbit under multiplication by $i$. -/
theorem injective_mulByI_orbit {z : GaussianInt} (hz : z ≠ 0) :
    Function.Injective (fun k : Fin 4 ↦ mulByI^[k.1] z) := by
  have hpow (k : ℕ) : mulByI^[k] z = (⟨0, 1⟩ : GaussianInt) ^ k * z := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, mulByI_def, pow_succ', mul_assoc]
  have hinj : ∀ j k : Fin 4,
      (⟨0, 1⟩ : GaussianInt) ^ j.1 = (⟨0, 1⟩ : GaussianInt) ^ k.1 → j = k := by decide
  intro j k hjk
  exact hinj j k (mul_right_cancel₀ hz (by simpa only [hpow] using hjk))

/-- The $4$ unit multiples $z, i z, -z, -i z$ of any nonzero Gaussian integer are pairwise
distinct. -/
theorem card_unit_mul_orbit {z : GaussianInt} (hz : z ≠ 0) :
    ({(1 : GaussianInt) * z, (⟨0, 1⟩ : GaussianInt) * z,
      (-1 : GaussianInt) * z, (⟨0, -1⟩ : GaussianInt) * z} : Finset GaussianInt).card = 4 := by
  have heq : ({(1 : GaussianInt) * z, (⟨0, 1⟩ : GaussianInt) * z,
      (-1 : GaussianInt) * z, (⟨0, -1⟩ : GaussianInt) * z} : Finset GaussianInt) =
      Finset.image (· * z) GaussianInt.unitFinset := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      GaussianInt.mem_unitFinset_iff_isUnit, GaussianInt.isUnit_iff_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, rfl⟩
      · exact ⟨⟨0, 1⟩, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨-1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨⟨0, -1⟩, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · rintro ⟨u, (rfl | rfl | rfl | rfl), rfl⟩ <;> simp
  rw [heq, Finset.card_image_of_injective _ (mul_left_injective₀ hz), GaussianInt.card_unitFinset]

/-- Every unit of $\mathbb{Z}[i]$ is a power $i^k$ for a unique $k \in \{0, 1, 2, 3\}$. -/
theorem isUnit_iff_exists_pow_i {u : GaussianInt} :
    IsUnit u ↔ ∃ k : Fin 4, u = (⟨0, 1⟩ : GaussianInt) ^ k.1 := by
  rw [GaussianInt.isUnit_iff_eq]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
  · rintro ⟨k, rfl⟩
    fin_cases k <;> decide

/-! ### 2. Gaussian Dedekind zeta sum, continuation, and factorization -/

/-- The Dirichlet series defining the Dedekind zeta function of $\mathbb{Z}[i]$ for
$\mathrm{Re}(s) > 1$: $\zeta_4(s) = \sum_{z \in \mathbb{Z}[i] \setminus \{0\}}
\mathrm{Nm}(z)^{-s}$. -/
noncomputable def zeta4Sum (s : ℂ) : ℂ :=
  ∑' z : {z : GaussianInt // z ≠ 0}, (z.1.norm : ℂ) ^ (-s)

/-- Definitional formula for `zeta4Sum`. -/
theorem zeta4Sum_def (s : ℂ) :
    zeta4Sum s = ∑' z : {z : GaussianInt // z ≠ 0}, (z.1.norm : ℂ) ^ (-s) := by rfl

/-- Coordinate form of `zeta4Sum`:
$\sum_{(a, b) \neq (0, 0)} (a^2 + b^2)^{-s}$. -/
theorem zeta4Sum_eq_coord (s : ℂ) :
    zeta4Sum s = ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, ((p.1.1 ^ 2 + p.1.2 ^ 2 : ℤ) : ℂ) ^ (-s) := by
  let e : {z : GaussianInt // z ≠ 0} ≃ {p : ℤ × ℤ // p ≠ (0, 0)} :=
    { toFun := fun z ↦ ⟨(z.1.re, z.1.im), fun h ↦ z.2 (by
        ext
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h)⟩
      invFun := fun p ↦ ⟨⟨p.1.1, p.1.2⟩, fun h ↦ p.2 (by
        ext
        · exact congrArg Zsqrtd.re h
        · exact congrArg Zsqrtd.im h)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [zeta4Sum_def, ← e.tsum_eq]
  refine tsum_congr fun z ↦ ?_
  dsimp [e]
  rw [GaussianInt.norm_eq_sq_add_sq]

/-- The Dirichlet beta function $L_4(s) = L(s, \chi_4)$, defined via the odd primitive
Dirichlet character modulo $4$. -/
noncomputable def dirichletBeta (s : ℂ) : ℂ :=
  DirichletCharacter.oddCharModFour.LFunction s

/-- Definitional formula for `dirichletBeta`. -/
theorem dirichletBeta_def (s : ℂ) :
    dirichletBeta s = DirichletCharacter.oddCharModFour.LFunction s := by rfl

/-- The meromorphically continued Dedekind zeta function of $\mathbb{Z}[i]$:
$\zeta_4(s) = 4\,\zeta(s)\,L_4(s)$. -/
noncomputable def zeta4 (s : ℂ) : ℂ :=
  4 * riemannZeta s * dirichletBeta s

/-- Definitional formula for `zeta4`. -/
theorem zeta4_def (s : ℂ) :
    zeta4 s = 4 * riemannZeta s * dirichletBeta s := by rfl

/-- `zeta4` is complex differentiable away from $s = 1$. -/
theorem differentiableAt_zeta4 {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ zeta4 s := by
  rw [show zeta4 = fun z ↦ 4 * riemannZeta z * DirichletCharacter.oddCharModFour.LFunction z from
    funext fun z ↦ by rw [zeta4_def, dirichletBeta_def]]
  exact ((differentiableAt_riemannZeta hs).const_mul 4).mul
    (DirichletCharacter.differentiableAt_LFunction _ s
      (Or.inr DirichletCharacter.oddCharModFour_ne_one))

private lemma oddCharModFour_natCast_eq_chiFour (d : ℕ) :
    DirichletCharacter.oddCharModFour (d : ZMod 4) = (GaussianInt.chiFour d : ℂ) := by
  rw [← ZMod.natCast_mod d 4, ← GaussianInt.chiFour_mod_four d]
  have hlt : d % 4 < 4 := Nat.mod_lt d (by decide)
  interval_cases h : d % 4 <;> simp

private lemma zetaMul_oddCharModFour_eq_chiFourDivisorSum (n : ℕ) :
    DirichletCharacter.oddCharModFour.zetaMul n = (GaussianInt.chiFourDivisorSum n : ℂ) := by
  rw [DirichletCharacter.zetaMul, GaussianInt.chiFourDivisorSum_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.coe_zeta_mul_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [toArithmeticFunction, hd0, oddCharModFour_natCast_eq_chiFour]

private lemma norm_zetaMul_oddCharModFour_eq (n : ℕ) :
    ‖DirichletCharacter.oddCharModFour.zetaMul n‖ = (GaussianInt.chiFourDivisorSum n : ℝ) := by
  rw [zetaMul_oddCharModFour_eq_chiFourDivisorSum, Complex.norm_intCast, ← Int.cast_abs,
    abs_of_nonneg (GaussianInt.chiFourDivisorSum_nonneg n)]

private def gaussianNormFiberEquiv {n : ℕ} (hn : n ≠ 0) :
    ((fun z : {z : GaussianInt // z ≠ 0} ↦ z.1.norm.natAbs) ⁻¹' {n}) ≃
      GaussianInt.normShellFinset n where
  toFun z := ⟨z.1.1, GaussianInt.mem_normShellFinset.mpr
    ((GaussianInt.abs_natCast_norm z.1.1).symm.trans (congrArg Int.ofNat z.2))⟩
  invFun z := ⟨⟨z.1, fun h0 ↦ by
    have hzn := GaussianInt.mem_normShellFinset.mp z.2
    simp [h0] at hzn
    exact hn (Int.ofNat.inj hzn.symm)⟩, by
    have hzn := GaussianInt.mem_normShellFinset.mp z.2
    change z.1.norm.natAbs = n
    exact Int.ofNat.inj ((GaussianInt.abs_natCast_norm z.1).trans hzn)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma isEmpty_gaussianNormFiber_zero :
    IsEmpty ((fun z : {z : GaussianInt // z ≠ 0} ↦ z.1.norm.natAbs) ⁻¹' {0}) :=
  ⟨fun ⟨⟨_z, hz⟩, hzn⟩ ↦
    hz (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp hzn))⟩

/-- Absolute convergence of `zeta4Sum s` on the half-plane $\mathrm{Re}(s) > 1$. -/
theorem summable_zeta4Sum {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z : {z : GaussianInt // z ≠ 0} ↦ (z.1.norm : ℂ) ^ (-s)) := by
  refine Summable.of_norm ?_
  let g : {z : GaussianInt // z ≠ 0} → ℕ := fun z ↦ z.1.norm.natAbs
  let f : {z : GaussianInt // z ≠ 0} → ℝ := fun z ↦ ‖(z.1.norm : ℂ) ^ (-s)‖
  change Summable f
  rw [summable_partition (f := f) (s := fun n : ℕ ↦ g ⁻¹' {n})
    (fun _ ↦ norm_nonneg _) (fun z ↦ ⟨g z, rfl, fun _ hj ↦ hj.symm⟩)]
  refine ⟨fun n ↦ ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · have := isEmpty_gaussianNormFiber_zero
      exact Summable.of_finite
    · have : Finite (g ⁻¹' {n}) :=
        (gaussianNormFiberEquiv hn).finite_iff.mpr inferInstance
      exact Summable.of_finite
  · have hls := (DirichletCharacter.oddCharModFour.LSeriesSummable_zetaMul hs).norm.mul_left 4
    refine hls.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · have := isEmpty_gaussianNormFiber_zero
      simp
    · have hcard : ((GaussianInt.normShellFinset n).card : ℝ) =
          4 * (GaussianInt.chiFourDivisorSum n : ℝ) := by
        exact_mod_cast GaussianInt.card_normShellFinset_eq_four_mul hn
      have hterm : (∑' i : g ⁻¹' {n}, f i) =
          ((GaussianInt.normShellFinset n).card : ℝ) * (n : ℝ) ^ (-s.re) := by
        have hconst : ∀ i : g ⁻¹' {n}, f i = (n : ℝ) ^ (-s.re) := by
          rintro ⟨⟨z, _⟩, hzn⟩
          have hzn' : z.norm.natAbs = n := hzn
          have hz_eq : (z.norm : ℂ) = (n : ℂ) := by
            rw [← GaussianInt.abs_natCast_norm z, hzn']
            simp
          dsimp [f]
          rw [hz_eq, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),
            neg_re]
        simp_rw [hconst]
        rw [(gaussianNormFiberEquiv hn).tsum_eq (fun _ ↦ (n : ℝ) ^ (-s.re)),
          tsum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [hterm, hcard, LSeries.term_of_ne_zero hn, div_eq_mul_inv, norm_mul, norm_inv,
        ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),
        Real.rpow_neg (Nat.cast_nonneg n), norm_zetaMul_oddCharModFour_eq]
      ring

/-- Factorization of the Gaussian Dedekind zeta series on $\mathrm{Re}(s) > 1$:
$\zeta_4(s) = 4\,\zeta(s)\,L_4(s)$. -/
theorem zeta4Sum_eq_zeta4 {s : ℂ} (hs : 1 < s.re) : zeta4Sum s = zeta4 s := by
  let g : {z : GaussianInt // z ≠ 0} → ℕ := fun z ↦ z.1.norm.natAbs
  have hfib := (summable_zeta4Sum hs).hasSum.tsum_fiberwise g
  have hterm (n : ℕ) : (∑' z : g ⁻¹' {n}, (z.1.1.norm : ℂ) ^ (-s)) =
      4 * LSeries.term DirichletCharacter.oddCharModFour.zetaMul s n := by
    rcases eq_or_ne n 0 with rfl | hn
    · have := isEmpty_gaussianNormFiber_zero
      simp
    · have hcard : ((GaussianInt.normShellFinset n).card : ℂ) =
          4 * (GaussianInt.chiFourDivisorSum n : ℂ) := by
        exact_mod_cast GaussianInt.card_normShellFinset_eq_four_mul hn
      have hconst : ∀ z : g ⁻¹' {n}, (z.1.1.norm : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
        rintro ⟨⟨z, _⟩, hzn⟩
        have hzn' : z.norm.natAbs = n := hzn
        rw [← GaussianInt.abs_natCast_norm z, hzn']
        simp
      simp_rw [hconst]
      rw [(gaussianNormFiberEquiv hn).tsum_eq (fun _ ↦ (n : ℂ) ^ (-s)),
        tsum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_coe, hcard,
        ← zetaMul_oddCharModFour_eq_chiFourDivisorSum, LSeries.term_of_ne_zero hn,
        div_eq_mul_inv, Complex.cpow_neg]
      ring
  have hsum : zeta4Sum s = 4 * LSeries DirichletCharacter.oddCharModFour.zetaMul s := by
    rw [zeta4Sum_def, ← hfib.tsum_eq]
    simp_rw [hterm, tsum_mul_left, LSeries]
  rw [hsum, DirichletCharacter.zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution']
  · have hzeta_l : LSeries (⇑(ArithmeticFunction.zeta : ArithmeticFunction ℂ)) s =
        riemannZeta s := by
      rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
      congr 1
    have hchi_l : LSeries (⇑(toArithmeticFunction (DirichletCharacter.oddCharModFour ·))) s =
        dirichletBeta s := by
      rw [dirichletBeta_def, DirichletCharacter.oddCharModFour.LFunction_eq_LSeries hs]
      exact (LSeries_congr
        DirichletCharacter.oddCharModFour.apply_eq_toArithmeticFunction_apply s).symm
    rw [hzeta_l, hchi_l, zeta4_def, mul_assoc]
  · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  · exact (LSeriesSummable_congr s fun h ↦
      (DirichletCharacter.oddCharModFour.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
        ZMod.LSeriesSummable_of_one_lt_re DirichletCharacter.oddCharModFour hs

/-! ### 3. Alternating form and Hurwitz zeta formula for $L_4(s)$ -/

/-- Global Hurwitz zeta representation of $L_4(s)$:
$L_4(s) = 4^{-s} \bigl(\zeta(s, 1/4) - \zeta(s, 3/4)\bigr)$ for all $s \in \mathbb{C}$. -/
theorem dirichletBeta_eq_sub_hurwitzZeta (s : ℂ) :
    dirichletBeta s =
      (4 : ℂ) ^ (-s) *
        (HurwitzZeta.hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s -
          HurwitzZeta.hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s) := by
  rw [dirichletBeta_def, HurwitzZeta.hurwitzZeta_one_fourth_sub_three_fourths_eq s, ← mul_assoc,
    ← Complex.cpow_add _ _ (by norm_num), neg_add_cancel, Complex.cpow_zero, one_mul]

/-- Paired alternating series representation of $L_4(s)$ for $\mathrm{Re}(s) > 1$:
$L_4(s) = \sum_{m=0}^{\infty} \bigl((4m + 1)^{-s} - (4m + 3)^{-s}\bigr)$. -/
theorem hasSum_dirichletBeta_pair {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ ↦ (4 * m + 1 : ℂ) ^ (-s) - (4 * m + 3 : ℂ) ^ (-s))
      (dirichletBeta s) := by
  have h1 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (a := 1 / 4) ⟨by norm_num, by norm_num⟩ hs
  have h3 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (a := 3 / 4) ⟨by norm_num, by norm_num⟩ hs
  have hsub := (h1.sub h3).mul_left ((4 : ℂ) ^ (-s))
  rw [← dirichletBeta_eq_sub_hurwitzZeta s] at hsub
  refine hsub.congr_fun fun m ↦ ?_
  have hcpow (c : ℝ) (hc : 0 ≤ c) :
      (4 : ℂ) ^ (-s) * (1 / ((m : ℂ) + (c : ℂ)) ^ s) =
        (((4 * (m : ℝ) + 4 * c : ℝ) : ℂ)) ^ (-s) := by
    have hmc : 0 ≤ (m : ℝ) + c := by positivity
    rw [one_div, ← Complex.cpow_neg,
      show (m : ℂ) + (c : ℂ) = (((m : ℝ) + c : ℝ) : ℂ) by push_cast; rfl,
      show (4 : ℂ) = (((4 : ℝ) : ℂ)) by norm_cast,
      ← Complex.mul_cpow_ofReal_nonneg (by norm_num) hmc]
    congr 1
    push_cast
    ring
  rw [mul_sub, hcpow (1 / 4) (by norm_num), hcpow (3 / 4) (by norm_num)]
  congr 2 <;> push_cast <;> ring

/-! ### 4. Euler product and partial prime zeta functions $\zeta_{4,1}$ and $\zeta_{4,3}$ -/

/-- Partial Euler product over primes $p \equiv 1 \pmod 4$:
$\zeta_{4,1}(s) = \prod_{p \equiv 1 \pmod 4} (1 - p^{-s})^{-1}$. -/
noncomputable def zeta41 (s : ℂ) : ℂ :=
  ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - ((p.1 : ℕ) : ℂ) ^ (-s))⁻¹

/-- Definitional formula for `zeta41`. -/
theorem zeta41_def (s : ℂ) :
    zeta41 s = ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - ((p.1 : ℕ) : ℂ) ^ (-s))⁻¹ := by
  rfl

/-- Partial Euler product over primes $p \equiv 3 \pmod 4$:
$\zeta_{4,3}(s) = \prod_{p \equiv 3 \pmod 4} (1 - p^{-s})^{-1}$. -/
noncomputable def zeta43 (s : ℂ) : ℂ :=
  ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, (1 - ((p.1 : ℕ) : ℂ) ^ (-s))⁻¹

/-- Definitional formula for `zeta43`. -/
theorem zeta43_def (s : ℂ) :
    zeta43 s = ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, (1 - ((p.1 : ℕ) : ℂ) ^ (-s))⁻¹ := by
  rfl

private noncomputable def riemannEulerFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹

private lemma one_sub_prime_cpow_ne_zero {p : Nat.Primes} {s : ℂ} (hs : 1 < s.re) :
    1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have hnorm : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr p.prop.one_lt) (by linarith)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma one_sub_two_cpow_ne_zero {s : ℂ} (hs : 1 < s.re) :
    1 - (2 : ℂ) ^ (-s) ≠ 0 := by
  simpa using one_sub_prime_cpow_ne_zero (p := ⟨2, Nat.prime_two⟩) hs

private lemma multipliable_riemannEulerFactor_subtype {s : ℂ} (hs : 1 < s.re)
    (P : Nat.Primes → Prop) :
    Multipliable (fun p : Subtype P ↦ riemannEulerFactor s p.1) := by
  have hnorm : Summable (fun p : Nat.Primes ↦ ‖((p : ℕ) : ℂ) ^ (-s)‖) := by
    have hs_sum := (summable_riemannZetaSummand hs).comp_injective
      (Subtype.coe_injective : Function.Injective (fun p : Nat.Primes ↦ (p : ℕ)))
    refine hs_sum.congr fun p ↦ ?_
    simp [riemannZetaSummandHom]
  have hlog : Summable (fun p : Nat.Primes ↦ -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))) :=
    (Summable.of_norm hnorm).clog_one_sub.neg
  have hexp := (hlog.subtype P).hasSum.cexp
  refine (hexp.congr_fun fun p ↦ ?_).multipliable
  dsimp only [Function.comp_apply, riemannEulerFactor]
  rw [Complex.exp_neg, Complex.exp_log (one_sub_prime_cpow_ne_zero hs)]

/-- Multipliability of the partial prime product `zeta41 s` for $\mathrm{Re}(s) > 1$. -/
theorem multipliable_zeta41 {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 1} ↦
      (1 - ((p.1 : ℕ) : ℂ) ^ (-s))⁻¹) :=
  multipliable_riemannEulerFactor_subtype hs fun p : Nat.Primes ↦ (p : ℕ) % 4 = 1

/-- Convergence (`HasProd`) of the partial prime product `zeta41 s` for $\mathrm{Re}(s) > 1$. -/
theorem hasProd_zeta41 {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 1} ↦ (1 - ((p.1 : ℕ) : ℂ) ^ (-s))⁻¹)
      (zeta41 s) :=
  (multipliable_zeta41 hs).hasProd

/-- Multipliability of the partial prime product `zeta43 s` for $\mathrm{Re}(s) > 1$. -/
theorem multipliable_zeta43 {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 3} ↦
      (1 - ((p.1 : ℕ) : ℂ) ^ (-s))⁻¹) :=
  multipliable_riemannEulerFactor_subtype hs fun p : Nat.Primes ↦ (p : ℕ) % 4 = 3

/-- Convergence (`HasProd`) of the partial prime product `zeta43 s` for $\mathrm{Re}(s) > 1$. -/
theorem hasProd_zeta43 {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 3} ↦ (1 - ((p.1 : ℕ) : ℂ) ^ (-s))⁻¹)
      (zeta43 s) :=
  (multipliable_zeta43 hs).hasProd

private lemma primes_ne_two_partition :
    Disjoint {p : Nat.Primes | (p : ℕ) % 4 = 1} {p : Nat.Primes | (p : ℕ) % 4 = 3} ∧
    {p : Nat.Primes | (p : ℕ) % 4 = 1} ∪ {p : Nat.Primes | (p : ℕ) % 4 = 3} =
      {p : Nat.Primes | (p : ℕ) ≠ 2} := by
  refine ⟨Set.disjoint_left.mpr fun p h1 h3 ↦ by
    change (p : ℕ) % 4 = 1 at h1
    change (p : ℕ) % 4 = 3 at h3
    omega, ?_⟩
  ext p
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h1 | h3) <;> omega
  · intro hp2
    rcases p.prop.eq_two_or_odd with h2 | hodd
    · exact False.elim (hp2 h2)
    · omega

private def setEqEquiv {α : Type*} {s t : Set α} (h : s = t) : s ≃ t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Factorization of the Euler product over odd primes:
$\zeta_{4,1}(s)\,\zeta_{4,3}(s) = (1 - 2^{-s})\,\zeta(s)$ for $\mathrm{Re}(s) > 1$. -/
theorem zeta41_mul_zeta43 {s : ℂ} (hs : 1 < s.re) :
    zeta41 s * zeta43 s = (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
  let Sne2 : Set Nat.Primes := {p : Nat.Primes | (p : ℕ) ≠ 2}
  have hne2 := (multipliable_riemannEulerFactor_subtype hs fun p ↦ (p : ℕ) ≠ 2).hasProd
  have h2 : HasProd (riemannEulerFactor s ∘ Subtype.val : ↑(Sne2ᶜ) → ℂ)
      (1 - (2 : ℂ) ^ (-s))⁻¹ := by
    let huniq : Unique ↑(Sne2ᶜ) :=
      ⟨⟨⟨⟨2, Nat.prime_two⟩, by intro h; exact h rfl⟩⟩,
        fun p ↦ Subtype.ext (Subtype.ext (by
          have hp := p.2
          simp only [Sne2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hp
          exact hp))⟩
    have hdef : (riemannEulerFactor s ∘ Subtype.val : ↑(Sne2ᶜ) → ℂ) default =
        (1 - (2 : ℂ) ^ (-s))⁻¹ := by
      dsimp only [Function.comp_apply, riemannEulerFactor]
      norm_num [default, huniq]
    rw [← hdef]
    exact hasProd_unique (riemannEulerFactor s ∘ Subtype.val : ↑(Sne2ᶜ) → ℂ)
  have hfull := hne2.mul_compl h2
  have hzeta : (∏' p : Sne2, riemannEulerFactor s p.1) * (1 - (2 : ℂ) ^ (-s))⁻¹ =
      riemannZeta s := by
    refine hfull.unique ((riemannZeta_eulerProduct_hasProd hs).congr_fun fun p ↦ ?_)
    rfl
  have hcompl : (∏' p : Sne2, riemannEulerFactor s p.1) =
      (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
    have hmul := congrArg (· * (1 - (2 : ℂ) ^ (-s))) hzeta
    rw [mul_assoc, inv_mul_cancel₀ (one_sub_two_cpow_ne_zero hs), mul_one, mul_comm] at hmul
    exact hmul
  obtain ⟨hdisj, hunion⟩ := primes_ne_two_partition
  have h1 : HasProd (riemannEulerFactor s ∘ Subtype.val :
      {p : Nat.Primes // (p : ℕ) % 4 = 1} → ℂ) (zeta41 s) := hasProd_zeta41 hs
  have h3 : HasProd (riemannEulerFactor s ∘ Subtype.val :
      {p : Nat.Primes // (p : ℕ) % 4 = 3} → ℂ) (zeta43 s) := hasProd_zeta43 hs
  have hdisj_prod := h1.mul_disjoint hdisj h3
  have hdisj_ne2 : HasProd (riemannEulerFactor s ∘ Subtype.val : Sne2 → ℂ)
      (zeta41 s * zeta43 s) :=
    ((setEqEquiv hunion).hasProd_iff).mp hdisj_prod
  exact hdisj_ne2.tprod_eq.symm.trans hcompl

/-- Nonvanishing of $\zeta_{4,1}(s)$ on $\mathrm{Re}(s) > 1$. -/
theorem zeta41_ne_zero {s : ℂ} (hs : 1 < s.re) : zeta41 s ≠ 0 := by
  intro h0
  have h := zeta41_mul_zeta43 hs
  rw [h0, zero_mul] at h
  exact (mul_ne_zero (one_sub_two_cpow_ne_zero hs) (riemannZeta_ne_zero_of_one_lt_re hs)) h.symm

/-- Nonvanishing of $\zeta_{4,3}(s)$ on $\mathrm{Re}(s) > 1$. -/
theorem zeta43_ne_zero {s : ℂ} (hs : 1 < s.re) : zeta43 s ≠ 0 := by
  intro h0
  have h := zeta41_mul_zeta43 hs
  rw [h0, mul_zero] at h
  exact (mul_ne_zero (one_sub_two_cpow_ne_zero hs) (riemannZeta_ne_zero_of_one_lt_re hs)) h.symm

/-- Euler product of $L_4(s)$ over odd primes $p \ne 2$ for $\mathrm{Re}(s) > 1$. -/
theorem dirichletBeta_eulerProduct_ne_two {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} ↦
        (1 - DirichletCharacter.oddCharModFour (p.1 : ℕ) * ((p.1 : ℕ) : ℂ) ^ (-s))⁻¹)
      (dirichletBeta s) := by
  have hL := DirichletCharacter.oddCharModFour.LSeries_eulerProduct_hasProd hs
  rw [← DirichletCharacter.oddCharModFour.LFunction_eq_LSeries hs, ← dirichletBeta_def] at hL
  refine (hasProd_subtype_iff_of_mulSupport_subset (s := {p : Nat.Primes | (p : ℕ) ≠ 2})
    ?_).mpr hL
  intro p hp
  rw [Function.mem_mulSupport] at hp
  intro h2
  apply hp
  change (p : ℕ) = 2 at h2
  simp [h2]

/-- Partial prime zeta representation of $L_4(s)$ for $\mathrm{Re}(s) > 1$:
$L_4(s) = \zeta_{4,1}(s)\,\zeta_{4,3}(2s) / \zeta_{4,3}(s)$. -/
theorem dirichletBeta_eq_partial {s : ℂ} (hs : 1 < s.re) :
    dirichletBeta s = zeta41 s * zeta43 (2 * s) / zeta43 s := by
  have hs2 : 1 < (2 * s).re := by
    rw [show (2 : ℂ) * s = ((2 : ℝ) : ℂ) * s by norm_num, Complex.re_ofReal_mul]
    linarith
  let g : Nat.Primes → ℂ :=
    fun p ↦ (1 - DirichletCharacter.oddCharModFour (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹
  have hdiv : HasProd
      (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 3} ↦
        (1 - ((p.1 : ℕ) : ℂ) ^ (-(2 * s)))⁻¹ / (1 - ((p.1 : ℕ) : ℂ) ^ (-s))⁻¹)
      (zeta43 (2 * s) / zeta43 s) :=
    (hasProd_zeta43 hs2).div₀ (hasProd_zeta43 hs) (zeta43_ne_zero hs)
  have hdiv' : HasProd (g ∘ Subtype.val : {p : Nat.Primes // (p : ℕ) % 4 = 3} → ℂ)
      (zeta43 (2 * s) / zeta43 s) := by
    refine hdiv.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_apply, g]
    have hchi : DirichletCharacter.oddCharModFour (p.1 : ℕ) = -1 := by
      rw [← ZMod.natCast_mod (p.1 : ℕ) 4, p.2]
      exact DirichletCharacter.oddCharModFour_three
    have hp0 : ((p.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.prop.ne_zero
    have hsq : ((p.1 : ℕ) : ℂ) ^ (-(2 * s)) = (((p.1 : ℕ) : ℂ) ^ (-s)) ^ 2 := by
      rw [show -(2 * s) = (-s) + (-s) by ring, Complex.cpow_add _ _ hp0, sq]
    have hne1 : 1 - ((p.1 : ℕ) : ℂ) ^ (-s) ≠ 0 := one_sub_prime_cpow_ne_zero hs
    have hne2 : 1 - ((p.1 : ℕ) : ℂ) ^ (-(2 * s)) ≠ 0 := one_sub_prime_cpow_ne_zero hs2
    have hfactor : 1 - ((p.1 : ℕ) : ℂ) ^ (-(2 * s)) =
        (1 - ((p.1 : ℕ) : ℂ) ^ (-s)) * (1 + ((p.1 : ℕ) : ℂ) ^ (-s)) := by
      rw [hsq]; ring
    have hne_add : 1 + ((p.1 : ℕ) : ℂ) ^ (-s) ≠ 0 :=
      right_ne_zero_of_mul (hfactor ▸ hne2)
    rw [hchi, neg_one_mul, sub_neg_eq_add, inv_div_inv, hfactor]
    field_simp [hne1, hne_add]
  have h1' : HasProd (g ∘ Subtype.val : {p : Nat.Primes // (p : ℕ) % 4 = 1} → ℂ)
      (zeta41 s) := by
    refine (hasProd_zeta41 hs).congr_fun fun p ↦ ?_
    dsimp only [Function.comp_apply, g]
    have hchi : DirichletCharacter.oddCharModFour (p.1 : ℕ) = 1 := by
      rw [← ZMod.natCast_mod (p.1 : ℕ) 4, p.2]
      exact DirichletCharacter.oddCharModFour_one
    rw [hchi, one_mul]
  obtain ⟨hdisj, hunion⟩ := primes_ne_two_partition
  have hmul : HasProd (g ∘ Subtype.val : {p : Nat.Primes // (p : ℕ) ≠ 2} → ℂ)
      (zeta41 s * (zeta43 (2 * s) / zeta43 s)) :=
    ((setEqEquiv hunion).hasProd_iff).mp (h1'.mul_disjoint hdisj hdiv')
  have hL : HasProd (g ∘ Subtype.val : {p : Nat.Primes // (p : ℕ) ≠ 2} → ℂ)
      (dirichletBeta s) := dirichletBeta_eulerProduct_ne_two hs
  have hprod : zeta41 s * (zeta43 (2 * s) / zeta43 s) = dirichletBeta s :=
    hmul.unique hL
  rw [← hprod, mul_div_assoc]

/-! ### 5. Special values at $s = 0$ and the regularized product $|P_4|$ -/

/-- Value of $L_4(s)$ at $s = 0$: $L_4(0) = 1/2$. -/
theorem dirichletBeta_zero_eq : dirichletBeta 0 = 1 / 2 := by
  rw [dirichletBeta_eq_sub_hurwitzZeta, neg_zero, Complex.cpow_zero, one_mul,
    HurwitzZeta.hurwitzZeta_zero_one_fourth, HurwitzZeta.hurwitzZeta_zero_three_fourths]
  norm_num

/-- Complex derivative of $L_4$ at $s = 0$ via Lerch's formula:
$L_4'(0) = \ln\frac{\Gamma(1/4)}{2\,\Gamma(3/4)}$. -/
theorem hasDerivAt_dirichletBeta_zero :
    HasDerivAt dirichletBeta
      (Real.log (Real.Gamma (1 / 4) / (2 * Real.Gamma (3 / 4))) : ℂ) 0 := by
  have hfun : dirichletBeta = fun s : ℂ ↦
      (4 : ℂ) ^ (-s) *
        (HurwitzZeta.hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s -
          HurwitzZeta.hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s) :=
    funext dirichletBeta_eq_sub_hurwitzZeta
  rw [hfun]
  have hd4 : HasDerivAt (fun s : ℂ ↦ (4 : ℂ) ^ (-s)) (-(Real.log 4 : ℂ)) 0 := by
    have hc := (hasDerivAt_id (0 : ℂ)).neg.const_cpow (c := (4 : ℂ)) (Or.inl (by norm_num))
    simpa [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4)] using hc
  have hd14 := HurwitzZeta.hasDerivAt_hurwitzZeta_zero
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1)
  have hd34 := HurwitzZeta.hasDerivAt_hurwitzZeta_zero
    (by norm_num : (3 / 4 : ℝ) ∈ Set.Ioo 0 1)
  have hdiff := hd14.sub hd34
  have hprod := hd4.mul hdiff
  dsimp only [Pi.sub_apply] at hprod
  rw [HurwitzZeta.hurwitzZeta_zero_one_fourth, HurwitzZeta.hurwitzZeta_zero_three_fourths,
    neg_zero, Complex.cpow_zero] at hprod
  have hg14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hg34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hlog : Real.log (Real.Gamma (1 / 4) / (2 * Real.Gamma (3 / 4))) =
      -(Real.log 4) * (1 / 2) +
        ((Real.log (Real.Gamma (1 / 4)) - Real.log (2 * Real.pi) / 2) -
          (Real.log (Real.Gamma (3 / 4)) - Real.log (2 * Real.pi) / 2)) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [Real.log_div hg14.ne' (mul_pos two_pos hg34).ne',
      Real.log_mul two_ne_zero hg34.ne', hlog4]
    ring
  convert hprod using 1
  rw [hlog]
  push_cast
  ring

/-- Derivative of $L_4$ at $s = 0$: $L_4'(0) = \ln\frac{\Gamma(1/4)}{2\,\Gamma(3/4)}$. -/
theorem deriv_dirichletBeta_zero :
    deriv dirichletBeta 0 =
      (Real.log (Real.Gamma (1 / 4) / (2 * Real.Gamma (3 / 4))) : ℂ) :=
  hasDerivAt_dirichletBeta_zero.deriv

/-- Value of the Gaussian Dedekind zeta function at $s = 0$: $\zeta_4(0) = -1$. -/
theorem zeta4_zero_eq : zeta4 0 = -1 := by
  rw [zeta4_def, riemannZeta_zero, dirichletBeta_zero_eq]
  norm_num

/-- Complex derivative of $\zeta_4$ at $s = 0$:
$\zeta_4'(0) = \ln\frac{2\,\Gamma(3/4)^2}{\pi\,\Gamma(1/4)^2}$. -/
theorem hasDerivAt_zeta4_zero :
    HasDerivAt zeta4
      (Real.log (2 * Real.Gamma (3 / 4) ^ 2 / (Real.pi * Real.Gamma (1 / 4) ^ 2)) : ℂ) 0 := by
  have hfun : zeta4 = fun s : ℂ ↦ 4 * riemannZeta s * dirichletBeta s :=
    funext zeta4_def
  rw [hfun]
  have hdz : HasDerivAt riemannZeta ((-Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) 0 := by
    have hd := (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
    rw [deriv_riemannZeta_zero,
      show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity : 0 ≤ 2 * Real.pi)] at hd
    convert hd using 1
    push_cast
    ring
  have hprod := (hdz.const_mul 4).mul hasDerivAt_dirichletBeta_zero
  rw [riemannZeta_zero, dirichletBeta_zero_eq] at hprod
  have hg14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hg34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hlog : Real.log (2 * Real.Gamma (3 / 4) ^ 2 / (Real.pi * Real.Gamma (1 / 4) ^ 2)) =
      4 * (-Real.log (2 * Real.pi) / 2) * (1 / 2) +
        4 * (-1 / 2) * Real.log (Real.Gamma (1 / 4) / (2 * Real.Gamma (3 / 4))) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul two_ne_zero (pow_ne_zero 2 hg34.ne'),
      Real.log_mul Real.pi_ne_zero (pow_ne_zero 2 hg14.ne'),
      Real.log_pow, Real.log_pow,
      Real.log_div hg14.ne' (mul_pos two_pos hg34).ne',
      Real.log_mul two_ne_zero hg34.ne',
      Real.log_mul two_ne_zero Real.pi_ne_zero]
    ring
  convert hprod using 1
  rw [hlog]
  push_cast
  ring

/-- Derivative of $\zeta_4$ at $s = 0$:
$\zeta_4'(0) = \ln\frac{2\,\Gamma(3/4)^2}{\pi\,\Gamma(1/4)^2}$. -/
theorem deriv_zeta4_zero :
    deriv zeta4 0 =
      (Real.log (2 * Real.Gamma (3 / 4) ^ 2 / (Real.pi * Real.Gamma (1 / 4) ^ 2)) : ℂ) :=
  hasDerivAt_zeta4_zero.deriv

/-- Zeta-regularized squared modulus of the product of all nonzero Gaussian integers:
$|P_4|^2 = \exp(-\zeta_4'(0))$. -/
noncomputable def gaussIntRegProdSq : ℝ :=
  Real.exp (-(deriv zeta4 0).re)

/-- Definitional formula for `gaussIntRegProdSq`. -/
theorem gaussIntRegProdSq_def : gaussIntRegProdSq = Real.exp (-(deriv zeta4 0).re) := by rfl

/-- Zeta-regularized modulus of the product of all nonzero Gaussian integers:
$|P_4| = \sqrt{|P_4|^2}$. -/
noncomputable def gaussIntRegProdAbs : ℝ :=
  Real.sqrt gaussIntRegProdSq

/-- Definitional formula for `gaussIntRegProdAbs`. -/
theorem gaussIntRegProdAbs_def : gaussIntRegProdAbs = Real.sqrt gaussIntRegProdSq := by rfl

/-- First explicit formula for $|P_4|^2$:
$|P_4|^2 = \frac{\pi\,\Gamma(1/4)^2}{2\,\Gamma(3/4)^2}$. -/
theorem gaussIntRegProdSq_eq_div :
    gaussIntRegProdSq = Real.pi * Real.Gamma (1 / 4) ^ 2 / (2 * Real.Gamma (3 / 4) ^ 2) := by
  have hg14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hg34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  rw [gaussIntRegProdSq_def, deriv_zeta4_zero, Complex.ofReal_re, Real.exp_neg,
    Real.exp_log (by positivity), inv_div]

/-- Explicit formula for $|P_4|^2$:
$|P_4|^2 = \frac{\Gamma(1/4)^4}{4\pi}$. -/
theorem gaussIntRegProdSq_eq :
    gaussIntRegProdSq = Real.Gamma (1 / 4) ^ 4 / (4 * Real.pi) := by
  have hg14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hg34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at hrefl
  have hprod_sq : Real.Gamma (1 / 4) ^ 2 * Real.Gamma (3 / 4) ^ 2 = 2 * Real.pi ^ 2 := by
    have hsq := congrArg (· ^ 2) hrefl
    calc
      Real.Gamma (1 / 4) ^ 2 * Real.Gamma (3 / 4) ^ 2
          = (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) ^ 2 := by ring
      _ = (Real.pi / (Real.sqrt 2 / 2)) ^ 2 := hsq
      _ = Real.pi ^ 2 * 4 / (Real.sqrt 2) ^ 2 := by ring
      _ = Real.pi ^ 2 * 4 / 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 2 * Real.pi ^ 2 := by ring
  rw [gaussIntRegProdSq_eq_div]
  field_simp [hg14.ne', hg34.ne', Real.pi_ne_zero]
  nlinarith [hprod_sq]

/-- Positivity of $|P_4|$. -/
theorem gaussIntRegProdAbs_pos : 0 < gaussIntRegProdAbs := by
  rw [gaussIntRegProdAbs_def, gaussIntRegProdSq_def]
  exact Real.sqrt_pos.mpr (Real.exp_pos _)

/-- Squared modulus relation $|P_4|^2$ for `gaussIntRegProdAbs`. -/
theorem gaussIntRegProdAbs_sq : gaussIntRegProdAbs ^ 2 = gaussIntRegProdSq := by
  rw [gaussIntRegProdAbs_def, gaussIntRegProdSq_def]
  exact Real.sq_sqrt (Real.exp_pos _).le

/-- Exact value of the regularized modulus of the product of all nonzero Gaussian integers:
$|P_4| = \frac{\Gamma(1/4)^2}{2\sqrt{\pi}}$. -/
theorem gaussIntRegProdAbs_eq :
    gaussIntRegProdAbs = Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt Real.pi) := by
  have hg14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hsq : (Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt Real.pi)) ^ 2 =
      Real.Gamma (1 / 4) ^ 4 / (4 * Real.pi) := by
    rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [gaussIntRegProdAbs_def, gaussIntRegProdSq_eq, ← hsq]
  exact Real.sqrt_sq (by positivity)

end Papers.arxiv_2510_24271

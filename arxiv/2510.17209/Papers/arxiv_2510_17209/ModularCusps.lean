module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Chen, Tianjian Xu, "On Bilateral
   Multiple Sums and Rogers-Ramanujan Type Identities", arXiv:2510.17209 (v5),
   https://arxiv.org/abs/2510.17209v5, SIGMA 22 (2026), 038, DOI:
   https://doi.org/10.3842/SIGMA.2026.038 (10.3842/SIGMA.2026.038). Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1

import TauCeti.Analysis.Complex.Fuchsian.Cusp.WidthRatio
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Cusp
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Data.Int.GCD
import TauCeti.NumberTheory.Modular.ConjugateTranslation

/-!
# Congruence Subgroup $\Gamma_1(N)$, Cusp Equivalence, Fan Widths, and Valence Bound

This module formalizes the modular-group action, cusp classification on $\Gamma_1(N)$
(Cho--Koo--Park), cusp fan widths, and the Frye--Garvan zero-recognition criterion from
Section 2.2 of Chen and Xu (*On Bilateral Multiple Sums and Rogers--Ramanujan Type Identities*,
`arXiv:2510.17209v5`, SIGMA 22 (2026), 038):

1. **Positive-determinant integer matrices $M_2^+(\mathbb{Z})$, weight-$0$ slash operator, and
   $\Gamma_1(N)$**: `Mat2PosZ`, Möbius action `mat2PosZAct`, $M_2^+(\mathbb{Z})$ slash operator
   `slashWeightZeroMat` with composition law `slashWeightZeroMat_mul` (while
   $\mathrm{SL}_2(\mathbb{Z})$ weight-$0$ slash uses Mathlib's `ModularForm.SLAction`
   `∣[(0 : ℤ)]`), and congruence characterization `mem_gamma1_iff`.
2. **Cusp equivalence modulo $\Gamma_1(N)$ (Theorem 2.2(i))**:
   `cuspEquivGamma1` and `cuspOrbitOfSL2Z_Gamma1_eq_iff_cuspEquivGamma1`, proving that for any
   $\gamma, \gamma' \in \mathrm{SL}_2(\mathbb{Z})$ with cusps $a / c = \gamma \cdot \infty$ and
   $a' / c' = \gamma' \cdot \infty$, cusp-orbit equality in
   `((Gamma1 N).map sl2zToPSL2R).CuspOrbit` holds iff
   $\binom{a'}{c'} \equiv \pm \binom{a + n c}{c} \pmod N$ for some $n \in \mathbb{Z}$.
3. **Complete set of inequivalent cusps of $\Gamma_1(N)$ (Theorem 2.2(ii))**:
   both a concrete counterexample at $N = 12$ (`choKooPark_literal_counterexample_twelve` and
   `card_cuspOrbit_Gamma1_twelve`) showing that the literal `\pm` printed in the `otherwise`
   branch of Theorem 2.2(ii) identifies inequivalent cusps $1/3$ and $5/3$, and the repaired
   Cho--Koo--Park parameterization `ChoKooParkCuspIndex N` proved in bijection with
   `((Gamma1 N).map sl2zToPSL2R).CuspOrbit` (`choKooParkCuspMap_bijective`) together with explicit
   coprime fraction representatives (`choKooParkCuspMap_exists_rep`).
4. **Cusp fan widths of $\Gamma_1(N)$ (Theorem 2.2(iii))**: `cuspFanWidth` and
   `cuspDatum_width_eq_cuspFanWidth`, proving that the normalized cusp datum of
   `((Gamma1 N).map sl2zToPSL2R)` at $\gamma \cdot \infty$ in scaling
   $\mathrm{sl2zToPSL2R}(\gamma^{-1})$ has width equal to $\kappa(a / c, \Gamma_1(N))$.
5. **Frye--Garvan valence / zero-recognition theorem (Theorem 2.4)**:
   `fryeGarvanBound` (equation (2.6)) and `frye_garvan_zero_iff`, proved on the
   compactified modular curve `((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient` via the
   degree-zero theorem for principal divisors.

## Main declarations

* `Papers.arxiv_2510_17209.Mat2PosZ`, `Papers.arxiv_2510_17209.mat2PosZAct`,
  `Papers.arxiv_2510_17209.slashWeightZeroMat`,
  `Papers.arxiv_2510_17209.slashWeightZeroMat_mul`, `Papers.arxiv_2510_17209.mem_gamma1_iff`.
* `Papers.arxiv_2510_17209.cuspEquivGamma1`,
  `Papers.arxiv_2510_17209.cuspOrbitOfSL2Z_Gamma1_eq_iff_cuspEquivGamma1`.
* `Papers.arxiv_2510_17209.choKooPark_literal_counterexample_twelve`,
  `Papers.arxiv_2510_17209.card_cuspOrbit_Gamma1_twelve`,
  `Papers.arxiv_2510_17209.ChoKooParkCuspIndex`,
  `Papers.arxiv_2510_17209.choKooParkCuspMap`,
  `Papers.arxiv_2510_17209.choKooParkCuspMap_bijective`,
  `Papers.arxiv_2510_17209.choKooParkCuspMap_exists_rep`.
* `Papers.arxiv_2510_17209.cuspFanWidth`, `Papers.arxiv_2510_17209.cuspFanWidth_pos`,
  `Papers.arxiv_2510_17209.cuspDatum_width_eq_cuspFanWidth`.
* `Papers.arxiv_2510_17209.fryeGarvanBound`, `Papers.arxiv_2510_17209.frye_garvan_zero_iff`.

## Source correspondence

Corresponds to `sigma26-038.tex` (`arXiv:2510.17209v5`, SIGMA 22
(2026), 038):

* Section 2.2 (`\subsection{Modular functions}`):
  - $M_2^+(\mathbb{Z})$, Möbius transformation, slash operator $f \mid M$, composition law
    $f \mid (M S) = (f \mid M) \mid S$, $\Gamma(1)$, and $\Gamma_1(N)$: `Mat2PosZ`,
    `mat2PosZAct`, `coe_mat2PosZAct`, `slashWeightZeroMat`, `slashWeightZeroMat_mul`,
    `mem_gamma1_iff` ($\mathrm{SL}_2(\mathbb{Z})$ weight-$0$ slash uses Mathlib's
    `ModularForm.SLAction` `∣[(0 : ℤ)]`).
  - Theorem 2.2(i) (`\label{Thm-2.2}`, Cho--Koo--Park 2009 Corollary 4): `cuspEquivGamma1`,
    `cuspOrbitOfSL2Z_Gamma1_eq_iff_cuspEquivGamma1`.
  - Theorem 2.2(ii): `choKooPark_literal_counterexample_twelve`,
    `card_cuspOrbit_Gamma1_twelve`, `ChoKooParkCuspIndex`, `choKooParkCuspMap`,
    `choKooParkCuspMap_bijective`, `choKooParkCuspMap_exists_rep`.
  - Theorem 2.2(iii): `cuspFanWidth`, `cuspFanWidth_pos`,
    `cuspDatum_width_eq_cuspFanWidth`.
  - Theorem 2.4 and equation (2.6) (`\label{Thm-2.4}`, Frye--Garvan 2019
    Corollary 2.5): `fryeGarvanBound`, `frye_garvan_zero_iff`.

## Formalization notes

In Theorem 2.2(ii), the `otherwise` branch of the equivalence relation on
$a_{c, j}$ prints $a_{c, j} \equiv \pm a_{c, j'} \pmod c$ instead of $a_{c, j} \equiv a_{c, j'}
\pmod c$ when $c \ne N / 2$ and $c \ne N$ (cf. Cho--Koo--Park, *J. Number Theory* 129 (2009),
922--947, Corollary 4). At $N = 12, c = 3$, the cusps $1/3$ and $5/3$ satisfy $5 \equiv -1 \pmod 3$
yet are inequivalent modulo $\Gamma_1(12)$ (`choKooPark_literal_counterexample_twelve`). Both this
counterexample and the repaired bijection (`choKooParkCuspMap_bijective`) are formalized here; see
`Papers/arxiv_2510_17209/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2510_17209

open Complex Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup MulAction OnePoint
  Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open _root_.UpperHalfPlane hiding I
open scoped BigOperators MatrixGroups

/-! ### 1. Positive-Determinant Matrices $M_2^+(\mathbb{Z})$, Slash Action, and $\Gamma_1(N)$ -/

section ModularGroupAction

/-- The monoid $M_2^+(\mathbb{Z})$ of $2 \times 2$ integer matrices with positive determinant. -/
@[expose] def Mat2PosZ : Type :=
  {M : Matrix (Fin 2) (Fin 2) ℤ // 0 < M.det}

/-- Identity matrix in $M_2^+(\mathbb{Z})$. -/
scoped instance instOneMat2PosZ : One Mat2PosZ where
  one := ⟨1, by simp⟩

/-- Matrix multiplication on $M_2^+(\mathbb{Z})$. -/
scoped instance instMulMat2PosZ : Mul Mat2PosZ where
  mul M S := ⟨M.1 * S.1, by rw [Matrix.det_mul]; exact mul_pos M.2 S.2⟩

/-- Monoid structure on $M_2^+(\mathbb{Z})$. -/
scoped instance instMonoidMat2PosZ : Monoid Mat2PosZ where
  mul_assoc A B C := Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1)
  one_mul A := Subtype.ext (Matrix.one_mul A.1)
  mul_one A := Subtype.ext (Matrix.mul_one A.1)

/-- Embedding of $M_2^+(\mathbb{Z})$ into $\mathrm{GL}_2(\mathbb{R})$. -/
@[expose] noncomputable def mat2PosZToGL2R (M : Mat2PosZ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (M.1.map (Int.castRingHom ℝ)) <| by
    have hdet : (M.1.map (Int.castRingHom ℝ)).det = (M.1.det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) M.1).symm
    rw [hdet]
    exact (Int.cast_pos.mpr M.2).ne'

private lemma mat2PosZToGL2R_mul (M S : Mat2PosZ) :
    mat2PosZToGL2R (M * S) = mat2PosZToGL2R M * mat2PosZToGL2R S := by
  ext i j
  change (((M.1 * S.1) i j : ℤ) : ℝ) = _
  simp [mat2PosZToGL2R, Matrix.mul_apply, Fin.sum_univ_two]

/-- Fractional linear transformation $M(\tau) = \frac{a\tau + b}{c\tau + d}$ on $\mathbb{H}$ for
$M \in M_2^+(\mathbb{Z})$. -/
@[expose] noncomputable def mat2PosZAct (M : Mat2PosZ) (τ : ℍ) : ℍ :=
  mat2PosZToGL2R M • τ

/-- Explicit fractional-linear formula for `mat2PosZAct` on $\mathbb{C}$. -/
theorem coe_mat2PosZAct (M : Mat2PosZ) (τ : ℍ) :
    ((mat2PosZAct M τ : ℍ) : ℂ) =
      ((M.1 0 0 : ℂ) * (τ : ℂ) + (M.1 0 1 : ℂ)) /
        ((M.1 1 0 : ℂ) * (τ : ℂ) + (M.1 1 1 : ℂ)) := by
  have hdet_pos : 0 < ((mat2PosZToGL2R M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    change 0 < (M.1.map (Int.castRingHom ℝ)).det
    have hdet : (M.1.map (Int.castRingHom ℝ)).det = (M.1.det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) M.1).symm
    rw [hdet]
    exact Int.cast_pos.mpr M.2
  rw [mat2PosZAct, _root_.UpperHalfPlane.coe_smul_of_det_pos hdet_pos]
  simp [mat2PosZToGL2R, _root_.UpperHalfPlane.num, _root_.UpperHalfPlane.denom]

/-- Weight-$0$ slash operator $(f \mid M)(\tau) = f(M \tau)$ on $M_2^+(\mathbb{Z})$. -/
@[expose] noncomputable def slashWeightZeroMat (f : ℍ → ℂ) (M : Mat2PosZ) (τ : ℍ) : ℂ :=
  f (mat2PosZAct M τ)

/-- Composition law $f \mid (M S) = (f \mid M) \mid S$ for `slashWeightZeroMat` on
$M_2^+(\mathbb{Z})$. -/
theorem slashWeightZeroMat_mul (f : ℍ → ℂ) (M S : Mat2PosZ) :
    slashWeightZeroMat f (M * S) = slashWeightZeroMat (slashWeightZeroMat f M) S := by
  ext τ
  dsimp only [slashWeightZeroMat, mat2PosZAct]
  rw [mat2PosZToGL2R_mul, mul_smul]

/-- Congruence characterization of $\Gamma_1(N)$: $M \in \Gamma_1(N)$ iff
$M_{0,0} \equiv 1 \pmod N$, $M_{1,1} \equiv 1 \pmod N$, and $M_{1,0} \equiv 0 \pmod N$. -/
theorem mem_gamma1_iff (N : ℕ) (M : SL(2, ℤ)) :
    M ∈ CongruenceSubgroup.Gamma1 N ↔
      ((M 0 0 : ℤ) : ZMod N) = 1 ∧ ((M 1 1 : ℤ) : ZMod N) = 1 ∧
        ((M 1 0 : ℤ) : ZMod N) = 0 :=
  CongruenceSubgroup.Gamma1_mem N M

end ModularGroupAction

/-! ### 2. Cusp Equivalence Modulo $\Gamma_1(N)$ and Complete Cusp Sets -/

section CuspsGamma1

/-- Congruence relation characterizing $\Gamma_1(N)$-equivalence of cusps $a / c$ and $a' / c'$:
there exists $n \in \mathbb{Z}$ with $(a', c') \equiv \pm (a + n c, c) \pmod N$. -/
@[expose] def cuspEquivGamma1 (N : ℕ) (a c a' c' : ℤ) : Prop :=
  ∃ n : ℤ,
    (((a' : ZMod N) = ((a + n * c : ℤ) : ZMod N)) ∧ ((c' : ZMod N) = (c : ZMod N))) ∨
    (((a' : ZMod N) = (-(a + n * c : ℤ) : ZMod N)) ∧ ((c' : ZMod N) = (-c : ZMod N)))

private lemma first_col_congr_imp_cuspOrbit_eq {N : ℕ} [NeZero N] {δ γ' : SL(2, ℤ)}
    (ha : ((γ' 0 0 : ℤ) : ZMod N) = δ 0 0) (hc : ((γ' 1 0 : ℤ) : ZMod N) = δ 1 0) :
    (Gamma1 N).cuspOrbitOfSL2Z δ = (Gamma1 N).cuspOrbitOfSL2Z γ' := by
  set g : ℕ := Int.gcd (δ 1 0) N
  have hg_c : (g : ℤ) ∣ δ 1 0 := Int.gcd_dvd_left _ _
  have hg_N : (g : ℤ) ∣ N := Int.gcd_dvd_right _ _
  have hc_sub : (N : ℤ) ∣ γ' 1 0 - δ 1 0 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc.symm
  have ha_sub : (N : ℤ) ∣ γ' 0 0 - δ 0 0 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ha.symm
  have hg_c' : (g : ℤ) ∣ γ' 1 0 := by
    have := dvd_add hg_c (hg_N.trans hc_sub)
    rwa [add_sub_cancel] at this
  have hdet_δ : δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using δ.det_coe
  have hdet_γ' : γ' 0 0 * γ' 1 1 - γ' 0 1 * γ' 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ'.det_coe
  have hcop_a : IsCoprime (δ 0 0) (g : ℤ) := by
    refine ⟨δ 1 1, -(δ 0 1 * (δ 1 0 / g)), ?_⟩
    have hmul : (g : ℤ) * (δ 1 0 / g) = δ 1 0 := Int.mul_ediv_cancel' hg_c
    linear_combination hdet_δ - δ 0 1 * hmul
  have hg_dvd_ad : (g : ℤ) ∣ δ 0 0 * (γ' 1 1 - δ 1 1) := by
    have hrel : δ 0 0 * (γ' 1 1 - δ 1 1) =
        -((γ' 0 0 - δ 0 0) * γ' 1 1) + γ' 0 1 * γ' 1 0 - δ 0 1 * δ 1 0 := by
      linear_combination hdet_γ' - hdet_δ
    rw [hrel]
    exact dvd_sub (dvd_add (((hg_N.trans ha_sub).mul_right _).neg_right) (hg_c'.mul_left _))
      (hg_c.mul_left _)
  obtain ⟨u, hu⟩ : (g : ℤ) ∣ γ' 1 1 - δ 1 1 := hcop_a.symm.dvd_of_dvd_mul_left hg_dvd_ad
  have hbez := Int.gcd_eq_gcd_ab (δ 1 0) N
  set j : ℤ := u * Int.gcdA (δ 1 0) N
  refine (cuspOrbitOfSL2Z_Gamma1_eq_iff δ γ').mpr ⟨j, Or.inl ⟨hc, ?_⟩⟩
  rw [eq_comm, ← sub_eq_zero]
  have hd_diff : (N : ℤ) ∣ (δ 1 1 + j * δ 1 0) - γ' 1 1 := by
    refine ⟨-(u * Int.gcdB (δ 1 0) N), ?_⟩
    dsimp only [j, g] at hu hbez ⊢
    linear_combination -hu - u * hbez
  have hd_mod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hd_diff
  push_cast at hd_mod
  exact hd_mod

/-- First-column congruence characterization of cusp equivalence modulo $\Gamma_1(N)$: for
$N \ge 1$ and $\gamma, \gamma' \in \mathrm{SL}_2(\mathbb{Z})$ representing the cusps
$a / c = \gamma \cdot \infty$ and $a' / c' = \gamma' \cdot \infty$, their $\Gamma_1(N)$-cusp
orbits coincide iff `cuspEquivGamma1 N (γ 0 0) (γ 1 0) (γ' 0 0) (γ' 1 0)`. -/
theorem cuspOrbitOfSL2Z_Gamma1_eq_iff_cuspEquivGamma1 {N : ℕ} [NeZero N] (γ γ' : SL(2, ℤ)) :
    (Gamma1 N).cuspOrbitOfSL2Z γ = (Gamma1 N).cuspOrbitOfSL2Z γ' ↔
      cuspEquivGamma1 N (γ 0 0) (γ 1 0) (γ' 0 0) (γ' 1 0) := by
  constructor
  · intro horb
    rw [eq_comm, Subgroup.cuspOrbitOfSL2Z_eq_iff] at horb
    obtain ⟨h, hh, hM0⟩ := horb
    set M : SL(2, ℤ) := γ'⁻¹ * h * γ
    have hhM : h * γ = γ' * M := by dsimp only [M]; group
    have hM10 : M 1 0 = 0 := hM0
    have hdetM : M 0 0 * M 1 1 = 1 := by
      have hd := M.det_coe
      rw [Matrix.det_fin_two, hM10, mul_zero, sub_zero] at hd
      exact hd
    obtain ⟨hh00, hh11, hh10⟩ := (Gamma1_mem N h).mp hh
    have e00 : ((h 0 0 : ℤ) : ZMod N) * (γ 0 0 : ZMod N) +
        ((h 0 1 : ℤ) : ZMod N) * (γ 1 0 : ZMod N) =
        (γ' 0 0 : ZMod N) * (M 0 0 : ZMod N) + (γ' 0 1 : ZMod N) * (M 1 0 : ZMod N) := by
      have := congrArg (fun A : SL(2, ℤ) ↦ (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod N)) hhM
      simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Int.cast_add, Int.cast_mul] using this
    have e10 : ((h 1 0 : ℤ) : ZMod N) * (γ 0 0 : ZMod N) +
        ((h 1 1 : ℤ) : ZMod N) * (γ 1 0 : ZMod N) =
        (γ' 1 0 : ZMod N) * (M 0 0 : ZMod N) + (γ' 1 1 : ZMod N) * (M 1 0 : ZMod N) := by
      have := congrArg (fun A : SL(2, ℤ) ↦ (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod N)) hhM
      simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Int.cast_add, Int.cast_mul] using this
    rw [hh00, hM10, Int.cast_zero, mul_zero, add_zero, one_mul] at e00
    rw [hh10, hh11, hM10, Int.cast_zero, zero_mul, zero_add, one_mul, mul_zero, add_zero] at e10
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdetM with ⟨hm0, _⟩ | ⟨hm0, _⟩
    · refine ⟨h 0 1, Or.inl ⟨?_, ?_⟩⟩
      · rw [hm0, Int.cast_one, mul_one] at e00
        push_cast; linear_combination -e00
      · rw [hm0, Int.cast_one, mul_one] at e10
        exact e10.symm
    · refine ⟨h 0 1, Or.inr ⟨?_, ?_⟩⟩
      · rw [hm0, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at e00
        push_cast; linear_combination e00
      · rw [hm0, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at e10
        linear_combination e10
  · have hT_entries : ∀ n : ℤ, (T ^ n * γ) 0 0 = γ 0 0 + n * γ 1 0 ∧
        (T ^ n * γ) 1 0 = γ 1 0 := fun n ↦ by
      constructor
      · simp only [Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply,
          Fin.sum_univ_two]
        simp
      · simp only [Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply,
          Fin.sum_univ_two]
        simp
    rintro ⟨n, ⟨ha, hc⟩ | ⟨ha, hc⟩⟩
    · set δ : SL(2, ℤ) := T ^ n * γ
      have hT_mem : T ^ (-n) ∈ Gamma1 N := by rw [Gamma1_mem]; simp [coe_T_zpow]
      have horb_δ : (Gamma1 N).cuspOrbitOfSL2Z γ = (Gamma1 N).cuspOrbitOfSL2Z δ := by
        refine ((Gamma1 N).cuspOrbitOfSL2Z_eq_iff γ δ).mpr ⟨T ^ (-n), hT_mem, ?_⟩
        have hid : γ⁻¹ * T ^ (-n) * δ = 1 := by dsimp only [δ]; group
        rw [hid]; rfl
      rw [horb_δ]
      exact first_col_congr_imp_cuspOrbit_eq
        (by rw [(hT_entries n).1]; exact ha) (by rw [(hT_entries n).2]; exact hc)
    · set δ : SL(2, ℤ) := -(T ^ n * γ)
      have hT_mem : T ^ (-n) ∈ Gamma1 N := by rw [Gamma1_mem]; simp [coe_T_zpow]
      have horb_pos : (Gamma1 N).cuspOrbitOfSL2Z γ = (Gamma1 N).cuspOrbitOfSL2Z (T ^ n * γ) := by
        refine ((Gamma1 N).cuspOrbitOfSL2Z_eq_iff γ (T ^ n * γ)).mpr ⟨T ^ (-n), hT_mem, ?_⟩
        have hid : γ⁻¹ * T ^ (-n) * (T ^ n * γ) = 1 := by group
        rw [hid]; rfl
      have horb_δ : (Gamma1 N).cuspOrbitOfSL2Z γ = (Gamma1 N).cuspOrbitOfSL2Z δ :=
        horb_pos.trans ((Gamma1 N).cuspOrbitOfSL2Z_neg (T ^ n * γ)).symm
      have hδ00 : δ 0 0 = -(γ 0 0 + n * γ 1 0) := by
        change -((T ^ n * γ) 0 0) = _; rw [(hT_entries n).1]
      have hδ10 : δ 1 0 = -γ 1 0 := by
        change -((T ^ n * γ) 1 0) = _; rw [(hT_entries n).2]
      rw [horb_δ]
      exact first_col_congr_imp_cuspOrbit_eq
        (by rw [hδ00, Int.cast_neg]; exact ha) (by rw [hδ10, Int.cast_neg]; exact hc)

/-- Counterexample at $N = 12, c = 3 \notin \{6, 12\}$ to the literal `\pm` printed in the
`otherwise` branch of the Cho--Koo--Park cusp-set display: the matrices $\gamma_1, \gamma_2 \in
\mathrm{SL}_2(\mathbb{Z})$ representing $1 / 3$ and $5 / 3$ have $\gcd(1, 12) = \gcd(5, 12) = 1$
and $5 \equiv -1 \pmod 3$, yet define distinct cusp orbits of $\Gamma_1(12)$. -/
theorem choKooPark_literal_counterexample_twelve :
    ∃ γ₁ γ₂ : SL(2, ℤ),
      γ₁ 0 0 = 1 ∧ γ₁ 1 0 = 3 ∧
      γ₂ 0 0 = 5 ∧ γ₂ 1 0 = 3 ∧
      Nat.Coprime (γ₁ 0 0).natAbs 12 ∧ Nat.Coprime (γ₂ 0 0).natAbs 12 ∧
      ((γ₂ 0 0 : ℤ) : ZMod 3) = -((γ₁ 0 0 : ℤ) : ZMod 3) ∧
      (Gamma1 12).cuspOrbitOfSL2Z γ₁ ≠ (Gamma1 12).cuspOrbitOfSL2Z γ₂ := by
  let M₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 3 | 1, 1 => 1
  let M₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 5 | 0, 1 => 3
    | 1, 0 => 3 | 1, 1 => 2
  let γ₁ : SL(2, ℤ) := ⟨M₁, by decide⟩
  let γ₂ : SL(2, ℤ) := ⟨M₂, by decide⟩
  refine ⟨γ₁, γ₂, rfl, rfl, rfl, rfl, by decide, by decide, by decide, ?_⟩
  rw [ne_eq, cuspOrbitOfSL2Z_Gamma1_eq_iff_cuspEquivGamma1]
  rintro ⟨n, ⟨ha, _⟩ | ⟨_, hc⟩⟩
  · have hdiv : (12 : ℤ) ∣ 5 - (1 + n * 3) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ha.symm
    obtain ⟨k, hk⟩ := hdiv
    omega
  · exact absurd hc (by decide)

/-- The congruence subgroup $\Gamma_1(12)$ has exactly $10$ inequivalent cusps. -/
theorem card_cuspOrbit_Gamma1_twelve :
    Nat.card ((Gamma1 12).map sl2zToPSL2R).CuspOrbit = 10 := by
  have h := TauCeti.card_cuspOrbit_Gamma1 12 (by decide) (by decide)
  have hsum : (∑ g ∈ (12 : ℕ).divisors, Nat.totient g * Nat.totient (12 / g)) = 20 := by decide
  omega

/-- Sign equivalence relation $u' = \pm u$ on the unit group
$(\mathbb{Z} / m \mathbb{Z})^\times$. -/
@[expose] def unitSignSetoid (m : ℕ) : Setoid (ZMod m)ˣ where
  r u u' := u' = u ∨ u' = -u
  iseqv := {
    refl u := Or.inl rfl
    symm := by
      rintro u u' (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (neg_neg u).symm
    trans := by
      rintro u₁ u₂ u₃ (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg u₁)
  }

/-- Equivalence relation on $a_{c, j} \in (\mathbb{Z} / c \mathbb{Z})^\times$ in the repaired
Cho--Koo--Park cusp classification: $a' = \pm a$ when $2 c = N$ or $c = N$, and $a' = a$
otherwise. -/
@[expose] def choKooParkASetoid (N c : ℕ) : Setoid (ZMod c)ˣ where
  r a a' := if 2 * c = N ∨ c = N then (a' = a ∨ a' = -a) else a' = a
  iseqv := {
    refl a := by split_ifs <;> simp
    symm := by
      intro a a' h
      split_ifs at h ⊢
      · rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (neg_neg a).symm
      · exact h.symm
    trans := by
      intro a₁ a₂ a₃ h₁₂ h₂₃
      split_ifs at h₁₂ h₂₃ ⊢
      · rcases h₁₂ with rfl | rfl <;> rcases h₂₃ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg a₁)
      · exact h₂₃.trans h₁₂
  }

/-- Index type for the repaired Cho--Koo--Park complete set of inequivalent cusps of
$\Gamma_1(N)$: triples $(c, \bar{s}, \bar{a})$ with $c \mid N$,
$\bar{s} \in (\mathbb{Z} / (N / c)\mathbb{Z})^\times / \{\pm 1\}$, and
$\bar{a} \in (\mathbb{Z} / c \mathbb{Z})^\times / \sim_{N, c}$. -/
@[expose] def ChoKooParkCuspIndex (N : ℕ) : Type :=
  Σ c : N.divisors, Quotient (unitSignSetoid (N / c)) × Quotient (choKooParkASetoid N c)

private lemma unit_neg_eq_self_of_two_mul_or_eq {N c : ℕ} (hc : 2 * c = N ∨ c = N)
    (hc_pos : 0 < c) (u : (ZMod (N / c))ˣ) : -u = u := by
  rcases hc with h2 | h1
  · have hdiv : N / c = 2 := by rw [← h2, Nat.mul_div_cancel _ hc_pos]
    generalize N / c = m at hdiv u
    subst hdiv
    exact Units.ext (by decide +revert)
  · have hdiv : N / c = 1 := by rw [← h1]; exact Nat.div_self hc_pos
    generalize N / c = m at hdiv u
    subst hdiv
    exact Subsingleton.elim _ _

private lemma unit_neg_ne_self_of_not_two_mul_or_eq {N c : ℕ} (hc_dvd : c ∣ N)
    (hc_pos : 0 < c) (hN : 0 < N) (hc : ¬ (2 * c = N ∨ c = N)) (u : (ZMod (N / c))ˣ) :
    -u ≠ u := by
  intro heq
  have hm_mul : c * (N / c) = N := Nat.mul_div_cancel' hc_dvd
  have hm_gt2 : 2 < N / c := by
    by_contra hle
    push Not at hle
    have hm_pos : 0 < N / c := Nat.div_pos (Nat.le_of_dvd hN hc_dvd) hc_pos
    interval_cases hq : N / c
    · exact hc (Or.inr (by omega))
    · exact hc (Or.inl (by omega))
  have hval : ((-u : (ZMod (N / c))ˣ) : ZMod (N / c)) = (u : ZMod (N / c)) :=
    congrArg Units.val heq
  rw [Units.val_neg] at hval
  have h2u : ((2 : ℕ) : ZMod (N / c)) * (u : ZMod (N / c)) = 0 := by linear_combination -hval
  have h2 : ((2 : ℕ) : ZMod (N / c)) = 0 := by
    have := congrArg (· * (↑u⁻¹ : ZMod (N / c))) h2u
    simpa [mul_assoc] using this
  have hdvd : (N / c) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (N / c)).mp h2
  have := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Map sending each repaired Cho--Koo--Park index $(c, \bar{s}, \bar{a})$ to its corresponding
cusp orbit in `((Gamma1 N).map sl2zToPSL2R).CuspOrbit`. -/
@[expose] noncomputable def choKooParkCuspMap (N : ℕ) [NeZero N] (idx : ChoKooParkCuspIndex N) :
    ((Gamma1 N).map sl2zToPSL2R).CuspOrbit :=
  let c := idx.1
  let u₀ : (ZMod (N / c))ˣ := idx.2.1.out
  Quotient.liftOn idx.2.2
    (fun a : (ZMod c)ˣ ↦
      (Gamma1 N).cuspOrbitOfSL2Z
        (Function.surjInv (TauCeti.gamma1CuspLabel_surjective (N := N)) ⟨c, u₀, a⁻¹⟩))
    (fun a₁ a₂ hrel ↦ by
      change (if 2 * (c : ℕ) = N ∨ (c : ℕ) = N then a₂ = a₁ ∨ a₂ = -a₁ else a₂ = a₁) at hrel
      split_ifs at hrel with hc
      · rcases hrel with rfl | rfl
        · rfl
        · have hc_pos : 0 < (c : ℕ) := Nat.pos_of_mem_divisors c.2
          have hu_neg : -u₀ = u₀ := unit_neg_eq_self_of_two_mul_or_eq hc hc_pos u₀
          rw [TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel]
          refine Or.inr ?_
          rw [TauCeti.gamma1CuspLabel_neg,
            Function.surjInv_eq (TauCeti.gamma1CuspLabel_surjective (N := N)) ⟨c, u₀, a₁⁻¹⟩,
            Function.surjInv_eq (TauCeti.gamma1CuspLabel_surjective (N := N)) ⟨c, u₀, (-a₁)⁻¹⟩]
          have hinv_neg : -(a₁⁻¹) = (-a₁)⁻¹ := Units.ext (by simp)
          rw [hu_neg, hinv_neg]
      · subst hrel; rfl)

/-- The repaired Cho--Koo--Park cusp map is a bijection onto the cusp orbits of $\Gamma_1(N)$ for
every $N \ge 1$. -/
theorem choKooParkCuspMap_bijective (N : ℕ) [NeZero N] :
    Function.Bijective (choKooParkCuspMap N) := by
  have hN_pos : 0 < N := NeZero.pos N
  constructor
  · rintro ⟨c₁, s₁, q₁⟩ ⟨c₂, s₂, q₂⟩
    refine Quotient.inductionOn₂ q₁ q₂ fun a₁ a₂ heq ↦ ?_
    change (Gamma1 N).cuspOrbitOfSL2Z _ = (Gamma1 N).cuspOrbitOfSL2Z _ at heq
    rw [TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel] at heq
    have hlab₁ := Function.surjInv_eq (TauCeti.gamma1CuspLabel_surjective (N := N))
      ⟨c₁, s₁.out, a₁⁻¹⟩
    have hlab₂ := Function.surjInv_eq (TauCeti.gamma1CuspLabel_surjective (N := N))
      ⟨c₂, s₂.out, a₂⁻¹⟩
    rcases heq with hpos | hneg
    · rw [hlab₁, hlab₂] at hpos
      have hc_eq : c₁ = c₂ := congrArg Sigma.fst hpos
      subst hc_eq
      rw [Sigma.mk.inj_iff, heq_iff_eq, Prod.ext_iff] at hpos
      obtain ⟨_, hs_out, ha_inv⟩ := hpos
      dsimp only at hs_out ha_inv
      have hs_eq : s₁ = s₂ := by
        rw [← Quotient.out_eq s₁, ← Quotient.out_eq s₂, hs_out]
      have ha_eq : a₁ = a₂ := inv_injective ha_inv
      subst hs_eq ha_eq
      rfl
    · rw [TauCeti.gamma1CuspLabel_neg, hlab₁, hlab₂] at hneg
      have hc_eq : c₁ = c₂ := congrArg Sigma.fst hneg
      subst hc_eq
      rw [Sigma.mk.inj_iff, heq_iff_eq, Prod.ext_iff] at hneg
      obtain ⟨_, hs_neg, ha_neg⟩ := hneg
      dsimp only at hs_neg ha_neg
      have hs_eq : s₁ = s₂ := by
        rw [← Quotient.out_eq s₁, ← Quotient.out_eq s₂, ← hs_neg]
        exact Quotient.sound (Or.inr rfl)
      subst hs_eq
      have hc_dvd : (c₁ : ℕ) ∣ N := Nat.dvd_of_mem_divisors c₁.2
      have hc_pos : 0 < (c₁ : ℕ) := Nat.pos_of_mem_divisors c₁.2
      by_cases hc : 2 * (c₁ : ℕ) = N ∨ (c₁ : ℕ) = N
      · refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Quotient.sound ?_)))
        change (if 2 * (c₁ : ℕ) = N ∨ (c₁ : ℕ) = N then a₂ = a₁ ∨ a₂ = -a₁ else a₂ = a₁)
        rw [ite_eq_left hc]
        refine Or.inr ?_
        have hinv_neg : (-a₁)⁻¹ = -(a₁⁻¹) := Units.ext (by simp)
        exact inv_injective (ha_neg.symm.trans hinv_neg.symm)
      · exact absurd hs_neg (unit_neg_ne_self_of_not_two_mul_or_eq hc_dvd hc_pos hN_pos hc s₁.out)
  · intro C
    obtain ⟨γ, rfl⟩ := (Gamma1 N).cuspOrbitOfSL2Z_surjective C
    set lab := TauCeti.gamma1CuspLabel N γ with hlab_def
    set c := lab.1
    set u := lab.2.1
    set v := lab.2.2
    set s : Quotient (unitSignSetoid (N / c)) := ⟦u⟧
    have hs_rel : u = s.out ∨ u = -s.out := Quotient.exact (Quotient.out_eq s)
    rcases hs_rel with hu_eq | hu_neg
    · refine ⟨⟨c, s, ⟦v⁻¹⟧⟩, ?_⟩
      change (Gamma1 N).cuspOrbitOfSL2Z _ = (Gamma1 N).cuspOrbitOfSL2Z γ
      rw [TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel]
      refine Or.inl ?_
      rw [Function.surjInv_eq (TauCeti.gamma1CuspLabel_surjective (N := N)), inv_inv, ← hu_eq,
        ← hlab_def]
    · refine ⟨⟨c, s, ⟦(-v)⁻¹⟧⟩, ?_⟩
      change (Gamma1 N).cuspOrbitOfSL2Z _ = (Gamma1 N).cuspOrbitOfSL2Z γ
      rw [TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel]
      refine Or.inr ?_
      rw [TauCeti.gamma1CuspLabel_neg,
        Function.surjInv_eq (TauCeti.gamma1CuspLabel_surjective (N := N)), inv_inv, ← hlab_def]
      change (⟨c, -s.out, -(-v)⟩ : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) = ⟨c, u, v⟩
      exact Sigma.ext rfl (heq_of_eq (Prod.ext hu_neg.symm (neg_neg v)))

private lemma gamma1CuspLabel_eq_entries {N : ℕ} [NeZero N] {γ₀ : SL(2, ℤ)}
    {x : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ}
    (h : TauCeti.gamma1CuspLabel N γ₀ = x) :
    Int.gcd (γ₀ 1 0) N = (x.1 : ℕ) ∧
      ((γ₀ 1 0 / (x.1 : ℕ) : ℤ) : ZMod (N / x.1)) = (x.2.1 : ZMod (N / x.1)) ∧
      ((γ₀ 1 1 : ℤ) : ZMod x.1) = (x.2.2 : ZMod x.1) := by
  subst h
  refine ⟨(TauCeti.coe_gamma1CuspLabel_fst (N := N) γ₀).symm, ?_,
    (TauCeti.coe_gamma1CuspLabel_snd_snd (N := N) γ₀).symm⟩
  have h1 := (TauCeti.coe_gamma1CuspLabel_snd_fst (N := N) γ₀).symm
  rwa [← TauCeti.coe_gamma1CuspLabel_fst (N := N) γ₀] at h1

/-- Every repaired Cho--Koo--Park cusp index $(c, \bar{s}, \bar{a})$ admits coprime integers
$x, y \in \mathbb{Z}$ and unit representatives $s_0 \in \{1, \dots, N\}$, $a_0 \in \{1, \dots, N\}$
with $\gcd(s_0, N) = \gcd(a_0, N) = 1$, $x \equiv c s_0 \pmod N$, $y \equiv a_0 \pmod N$, and a
matrix $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ with $\gamma_{0,0} = y$, $\gamma_{1,0} = x$ whose
cusp orbit is `choKooParkCuspMap N idx`. -/
theorem choKooParkCuspMap_exists_rep (N : ℕ) [NeZero N] (idx : ChoKooParkCuspIndex N) :
    ∃ (s₀ a₀ : ℕ) (γ : SL(2, ℤ)),
      0 < s₀ ∧ s₀ ≤ N ∧ Nat.Coprime s₀ N ∧
      0 < a₀ ∧ a₀ ≤ N ∧ Nat.Coprime a₀ N ∧
      ((γ 1 0 : ℤ) : ZMod N) = ((idx.1 : ℕ) * s₀ : ℕ) ∧
      ((γ 0 0 : ℤ) : ZMod N) = (a₀ : ℕ) ∧
      (Gamma1 N).cuspOrbitOfSL2Z γ = choKooParkCuspMap N idx := by
  rcases idx with ⟨c, s, qa⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep qa
  set u₀ : (ZMod (N / c))ˣ := s.out
  set γ₀ := Function.surjInv (TauCeti.gamma1CuspLabel_surjective (N := N)) ⟨c, u₀, a⁻¹⟩
  have hlab := Function.surjInv_eq (TauCeti.gamma1CuspLabel_surjective (N := N)) ⟨c, u₀, a⁻¹⟩
  obtain ⟨hgcd_c, h_u0, h_a_inv⟩ := gamma1CuspLabel_eq_entries hlab
  have hc_dvd : (c : ℕ) ∣ N := Nat.dvd_of_mem_divisors c.2
  have hdet₀ : γ₀ 0 0 * γ₀ 1 1 - γ₀ 0 1 * γ₀ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ₀.det_coe
  have hc_div_γ10 : ((c : ℕ) : ℤ) ∣ γ₀ 1 0 := by
    rw [← hgcd_c]; exact Int.gcd_dvd_left _ _
  have h_a0_mod_c : ((γ₀ 0 0 : ℤ) : ZMod c) = (a : ZMod c) := by
    have hmul : ((γ₀ 0 0 : ℤ) : ZMod c) * ((γ₀ 1 1 : ℤ) : ZMod c) = 1 := by
      obtain ⟨k, hk⟩ := hc_div_γ10
      have hmod := congrArg (Int.cast : ℤ → ZMod c) hdet₀
      push_cast [hk] at hmod
      rw [ZMod.natCast_self, zero_mul, mul_zero, sub_zero] at hmod
      exact hmod
    rw [h_a_inv] at hmul
    have := congrArg (· * (a : ZMod c)) hmul
    simpa [mul_assoc] using this
  obtain ⟨uN, huN⟩ := ZMod.unitsMap_surjective (Nat.div_dvd_of_dvd hc_dvd) u₀
  obtain ⟨aN, haN⟩ := ZMod.unitsMap_surjective hc_dvd a
  have hc_γ10 : ((γ₀ 1 0 : ℤ) : ZMod N) = ((c : ℕ) : ZMod N) * (uN : ZMod N) := by
    have hdiv_sub : ((N / c : ℕ) : ℤ) ∣ (γ₀ 1 0 / (c : ℕ)) - ((uN : ZMod N).val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, h_u0, ← huN]
      simp [ZMod.unitsMap]
    obtain ⟨t, ht⟩ := hdiv_sub
    have hN_eq : (N : ℤ) = (c : ℕ) * (N / c : ℕ) := by
      exact_mod_cast (Nat.mul_div_cancel' hc_dvd).symm
    have hγ10_eq : γ₀ 1 0 = (c : ℕ) * (γ₀ 1 0 / (c : ℕ)) :=
      (Int.mul_ediv_cancel' hc_div_γ10).symm
    have hdvdN : (N : ℤ) ∣ (c : ℕ) * ((uN : ZMod N).val : ℤ) - γ₀ 1 0 :=
      ⟨-t, by linear_combination -hγ10_eq - (c : ℕ) * ht + t * hN_eq⟩
    have hmod := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdvdN
    push_cast at hmod
    rw [ZMod.natCast_zmod_val] at hmod
    exact hmod
  have ha_diff : ((c : ℕ) : ℤ) ∣ ((aN : ZMod N).val : ℤ) - γ₀ 0 0 := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, h_a0_mod_c, ← haN]
    simp [ZMod.unitsMap]
  obtain ⟨r, hr⟩ := ha_diff
  set n : ℤ := (((r : ZMod N) * (↑uN⁻¹ : ZMod N)).val : ℤ)
  set γ : SL(2, ℤ) := T ^ n * γ₀
  have hγ10 : γ 1 0 = γ₀ 1 0 := by
    simp only [γ, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
    simp
  have hγ00 : ((γ 0 0 : ℤ) : ZMod N) = (aN : ZMod N) := by
    have h00 : γ 0 0 = γ₀ 0 0 + n * γ₀ 1 0 := by
      simp only [γ, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply,
        Fin.sum_univ_two]
      simp
    rw [h00, Int.cast_add, Int.cast_mul, hc_γ10]
    have hn_cast : (n : ZMod N) = (r : ZMod N) * (↑uN⁻¹ : ZMod N) := by
      dsimp only [n]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hn_cast]
    have hcancel : (r : ZMod N) * (↑uN⁻¹ : ZMod N) * (((c : ℕ) : ZMod N) * (uN : ZMod N)) =
        ((c : ℕ) : ZMod N) * (r : ZMod N) := by
      calc (r : ZMod N) * (↑uN⁻¹ : ZMod N) * (((c : ℕ) : ZMod N) * (uN : ZMod N))
          = ((c : ℕ) : ZMod N) * (r : ZMod N) * ((↑uN⁻¹ : ZMod N) * (uN : ZMod N)) := by ring
        _ = ((c : ℕ) : ZMod N) * (r : ZMod N) := by simp
    rw [hcancel]
    have hr_mod := congrArg (Int.cast : ℤ → ZMod N) hr
    push_cast at hr_mod
    rw [ZMod.natCast_zmod_val] at hr_mod
    linear_combination -hr_mod
  let liftUnit (w : (ZMod N)ˣ) : ℕ := if (w : ZMod N).val = 0 then N else (w : ZMod N).val
  have hlift_props : ∀ w : (ZMod N)ˣ,
      0 < liftUnit w ∧ liftUnit w ≤ N ∧ Nat.Coprime (liftUnit w) N ∧
        ((liftUnit w : ℕ) : ZMod N) = (w : ZMod N) := fun w ↦ by
    dsimp only [liftUnit]
    split_ifs with hz
    · have hN1 : N = 1 := by
        have hcop : Nat.Coprime (w : ZMod N).val N := ZMod.val_coe_unit_coprime w
        rw [hz, Nat.coprime_zero_left] at hcop
        exact hcop
      subst hN1
      exact ⟨Nat.one_pos, le_rfl, Nat.coprime_one_left 1, Subsingleton.elim _ _⟩
    · refine ⟨Nat.pos_of_ne_zero hz, Nat.le_of_lt (ZMod.val_lt (w : ZMod N)),
        ZMod.val_coe_unit_coprime w, ZMod.natCast_zmod_val (w : ZMod N)⟩
  obtain ⟨hs_pos, hs_le, hs_cop, hs_cast⟩ := hlift_props uN
  obtain ⟨ha_pos, ha_le, ha_cop, ha_cast⟩ := hlift_props aN
  refine ⟨liftUnit uN, liftUnit aN, γ, hs_pos, hs_le, hs_cop, ha_pos, ha_le, ha_cop, ?_, ?_, ?_⟩
  · rw [hγ10, hc_γ10, Nat.cast_mul, hs_cast]
  · rw [hγ00, ha_cast]
  · dsimp only [choKooParkCuspMap, Quotient.liftOn_mk]
    refine ((Gamma1 N).cuspOrbitOfSL2Z_eq_iff γ γ₀).mpr ⟨T ^ n, ?_, ?_⟩
    · rw [Gamma1_mem]; simp [coe_T_zpow]
    · have hid : γ⁻¹ * T ^ n * γ₀ = 1 := by dsimp only [γ]; group
      rw [hid]; rfl

end CuspsGamma1

/-! ### 3. Fan Width of a Cusp Modulo $\Gamma_1(N)$ -/

section CuspFanWidth

/-- Fan width $\kappa(a / c, \Gamma_1(N))$ of a cusp $a / c$ ($\gcd(a, c) = 1$) for $\Gamma_1(N)$:
equal to $1$ when $N = 4$ and $\gcd(c, 4) = 2$, and $N / \gcd(c, N)$ otherwise. -/
@[expose] def cuspFanWidth (N : ℕ) (c : ℤ) : ℕ :=
  if N = 4 ∧ Int.gcd c 4 = 2 then 1 else N / Int.gcd c N

/-- Positivity of the fan width $\kappa(a / c, \Gamma_1(N))$ for $N \ge 1$. -/
theorem cuspFanWidth_pos {N : ℕ} (hN : 0 < N) (c : ℤ) : 0 < cuspFanWidth N c := by
  dsimp only [cuspFanWidth]
  split_ifs
  · exact one_pos
  · exact Nat.div_pos (Nat.gcd_le_right _ hN) (Nat.gcd_pos_of_pos_right _ hN)

private lemma sl2zToPSL2R_T_zpow (k : ℤ) :
    sl2zToPSL2R (T ^ k) = Matrix.ProjectiveSpecialLinearGroup.upperRightHom (k : ℝ) := by
  apply eq_of_smul_eq_smul (α := ℍ)
  intro z
  rw [_root_.UpperHalfPlane.sl2zToPSL2R_smul,
    TauCeti.UpperHalfPlane.upperRightHom_smul]
  apply _root_.UpperHalfPlane.ext
  simpa [coe_vadd, add_comm] using (ModularGroup.coe_T_zpow_smul_eq z (n := k))

private lemma sl2zToPSL2R_mem_map_Gamma1_iff {N : ℕ} (M : SL(2, ℤ)) :
    sl2zToPSL2R M ∈ (Gamma1 N).map sl2zToPSL2R ↔ M ∈ Gamma1 N ∨ -M ∈ Gamma1 N := by
  constructor
  · rintro ⟨H, hH, hHM⟩
    have hker : H⁻¹ * M ∈ sl2zToPSL2R.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hHM, inv_mul_cancel]
    rw [sl2zToPSL2R_ker, Matrix.SpecialLinearGroup.mem_center_iff] at hker
    obtain ⟨r, hr2, hr_mat⟩ := hker
    have hr_cases : r = 1 ∨ r = -1 := by
      have : r ^ 2 = 1 := by simpa [Fintype.card_fin] using hr2
      exact sq_eq_one_iff.mp this
    rcases hr_cases with rfl | rfl
    · have hHM_eq : M = H := by
        have h1 : H⁻¹ * M = 1 := Subtype.ext (by simpa using hr_mat.symm)
        exact (inv_mul_eq_one.mp h1).symm
      exact Or.inl (hHM_eq ▸ hH)
    · have hHM_eq : -M = H := by
        have h1 : H⁻¹ * M = -1 := Subtype.ext (by
          ext i j
          have hij := (congr_fun (congr_fun hr_mat i) j).symm
          simpa [Matrix.scalar_apply, Matrix.diagonal_apply] using hij)
        have h2 : M = H * (-1) := inv_mul_eq_iff_eq_mul.mp h1
        rw [h2]; ext i j; simp
      exact Or.inr (hHM_eq ▸ hH)
  · rintro (h | h)
    · exact ⟨M, h, rfl⟩
    · rw [← sl2zToPSL2R_neg M]
      exact ⟨-M, h, rfl⟩

private lemma conj_T_zpow_mem_Gamma1_iff {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) (k : ℤ) :
    γ * T ^ k * γ⁻¹ ∈ Gamma1 N ↔ ((N / Int.gcd (γ 1 0) N : ℕ) : ℤ) ∣ k := by
  rw [mem_Gamma1_iff_dvd_lowerRow, γ.coe_conj_T_zpow k]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    add_sub_cancel_left]
  have hneg_dvd : (N : ℤ) ∣ -k * γ 1 0 ^ 2 ↔ (N : ℤ) ∣ k * γ 1 0 ^ 2 := by
    rw [neg_mul, dvd_neg]
  rw [hneg_dvd]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have hcop : IsCoprime (γ 0 0) (γ 1 0) :=
    ⟨γ 1 1, -γ 0 1, by linear_combination hdet⟩
  have hkc : ((N : ℤ) ∣ k * γ 1 0 ^ 2 ∧ (N : ℤ) ∣ k * γ 0 0 * γ 1 0) ↔
      (N : ℤ) ∣ k * γ 1 0 := by
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨by rw [sq, ← mul_assoc]; exact h.mul_right _,
      by rw [mul_right_comm]; exact h.mul_right _⟩⟩
    obtain ⟨u, v, huv⟩ := hcop
    have hlin : k * γ 1 0 = u * (k * γ 0 0 * γ 1 0) + v * (k * γ 1 0 ^ 2) := by
      linear_combination (k * γ 1 0) * huv.symm
    rw [hlin]
    exact dvd_add (h2.mul_left u) (h1.mul_left v)
  rw [hkc]
  set g : ℕ := Int.gcd (γ 1 0) N
  have hg_pos : 0 < (g : ℤ) :=
    Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_right _ (NeZero.pos N))
  have hg_c : (g : ℤ) ∣ γ 1 0 := Int.gcd_dvd_left _ _
  have hg_N : g ∣ N := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have hN_eq : (N : ℤ) = (g : ℤ) * ((N / g : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg_N).symm
  have hc_eq : γ 1 0 = (g : ℤ) * (γ 1 0 / (g : ℤ)) := (Int.mul_ediv_cancel' hg_c).symm
  have hcop_div : IsCoprime (γ 1 0 / (g : ℤ)) ((N / g : ℕ) : ℤ) :=
    Int.isCoprime_div_gcd_div_gcd (NeZero.ne N) (γ 1 0)
  constructor
  · intro hdvd
    have hdvd' : (g : ℤ) * ((N / g : ℕ) : ℤ) ∣ (g : ℤ) * (k * (γ 1 0 / (g : ℤ))) := by
      convert hdvd using 1
      · exact hN_eq.symm
      · linear_combination k * hc_eq.symm
    exact hcop_div.symm.dvd_of_dvd_mul_right (Int.dvd_of_mul_dvd_mul_left hg_pos.ne' hdvd')
  · rintro ⟨m, rfl⟩
    refine ⟨m * (γ 1 0 / (g : ℤ)), ?_⟩
    linear_combination ((N / g : ℕ) : ℤ) * m * hc_eq - m * (γ 1 0 / (g : ℤ)) * hN_eq

private lemma neg_conj_T_zpow_mem_Gamma1_imp_fanWidth_dvd {N : ℕ} [NeZero N] (γ : SL(2, ℤ))
    (k : ℤ) (hmem : -(γ * T ^ k * γ⁻¹) ∈ Gamma1 N) :
    (cuspFanWidth N (γ 1 0) : ℤ) ∣ k := by
  by_cases h4 : N = 4 ∧ Int.gcd (γ 1 0) 4 = 2
  · simp [cuspFanWidth, h4]
  have hwidth : cuspFanWidth N (γ 1 0) = N / Int.gcd (γ 1 0) N := by
    simp [cuspFanWidth, h4]
  rw [hwidth]
  rw [mem_Gamma1_iff_dvd_lowerRow, coe_neg, γ.coe_conj_T_zpow k] at hmem
  simp only [Matrix.neg_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one] at hmem
  obtain ⟨hc2_raw, hac⟩ := hmem
  have hc2 : (N : ℤ) ∣ k * γ 1 0 ^ 2 := by
    have : -(-k * γ 1 0 ^ 2) = k * γ 1 0 ^ 2 := by ring
    rwa [this] at hc2_raw
  set g : ℕ := Int.gcd (γ 1 0) N with hg_def
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hg_c : (g : ℤ) ∣ γ 1 0 := Int.gcd_dvd_left _ _
  have hg_N : (g : ℤ) ∣ N := Int.gcd_dvd_right _ _
  have hg_dvd2 : (g : ℤ) ∣ 2 := by
    have h1 : (g : ℤ) ∣ -(1 + k * γ 0 0 * γ 1 0) - 1 := hg_N.trans hac
    have h2 : -(1 + k * γ 0 0 * γ 1 0) - 1 = -2 - (k * γ 0 0) * γ 1 0 := by ring
    rw [h2] at h1
    have h3 := dvd_add h1 (hg_c.mul_left (k * γ 0 0))
    simpa using h3
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hg_dvd2)
  have hcop_div : IsCoprime (γ 1 0 / (g : ℤ)) ((N / g : ℕ) : ℤ) :=
    Int.isCoprime_div_gcd_div_gcd (NeZero.ne N) (γ 1 0)
  have hg_N_nat : g ∣ N := Int.natCast_dvd_natCast.mp hg_N
  have hN_eq : (N : ℤ) = (g : ℤ) * ((N / g : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg_N_nat).symm
  have hc_eq : γ 1 0 = (g : ℤ) * (γ 1 0 / (g : ℤ)) := (Int.mul_ediv_cancel' hg_c).symm
  interval_cases g
  · simp only [Nat.div_one, Nat.cast_one, EuclideanDomain.div_one] at hcop_div ⊢
    exact hcop_div.pow_left.symm.dvd_of_dvd_mul_right hc2
  · have hdiv_2k : ((N / 2 : ℕ) : ℤ) ∣ 2 * k := by
      have hdvd' : (2 : ℤ) * ((N / 2 : ℕ) : ℤ) ∣
          (2 : ℤ) * ((2 * k) * (γ 1 0 / 2) ^ 2) := by
        convert hc2 using 1
        · exact hN_eq.symm
        · linear_combination k * (γ 1 0 + (2 : ℤ) * (γ 1 0 / 2)) * hc_eq.symm
      exact hcop_div.pow_left.symm.dvd_of_dvd_mul_right
        (Int.dvd_of_mul_dvd_mul_left two_ne_zero hdvd')
    have hdiv_1 : ((N / 2 : ℕ) : ℤ) ∣ 1 + k * γ 0 0 * (γ 1 0 / 2) := by
      have hdvd' : (2 : ℤ) * ((N / 2 : ℕ) : ℤ) ∣
          -(2 : ℤ) * (1 + k * γ 0 0 * (γ 1 0 / 2)) := by
        convert hac using 1
        · exact hN_eq.symm
        · linear_combination -k * γ 0 0 * hc_eq.symm
      rw [neg_mul, dvd_neg] at hdvd'
      exact Int.dvd_of_mul_dvd_mul_left two_ne_zero hdvd'
    have hdiv_two : ((N / 2 : ℕ) : ℤ) ∣ 2 := by
      have hsub := dvd_sub (hdiv_1.mul_left 2) (hdiv_2k.mul_right (γ 0 0 * (γ 1 0 / 2)))
      have hlin : 2 * (1 + k * γ 0 0 * (γ 1 0 / 2)) -
          2 * k * (γ 0 0 * (γ 1 0 / 2)) = 2 := by ring
      rwa [hlin] at hsub
    have hN2_le : N / 2 ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hdiv_two)
    have hN2_pos : 0 < N / 2 := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hg_N_nat) two_pos
    interval_cases hq : N / 2
    · simp
    · exfalso
      have hN4 : N = 4 := by linarith [Nat.mul_div_cancel' hg_N_nat]
      subst hN4
      exact h4 ⟨rfl, hg_def.symm⟩

private lemma sl2zToPSL2R_conj_T_zpow_mem_iff {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) (k : ℤ) :
    sl2zToPSL2R (γ * T ^ k * γ⁻¹) ∈ (Gamma1 N).map sl2zToPSL2R ↔
      (cuspFanWidth N (γ 1 0) : ℤ) ∣ k := by
  rw [sl2zToPSL2R_mem_map_Gamma1_iff]
  constructor
  · rintro (hpos | hneg)
    · have hdvd := (conj_T_zpow_mem_Gamma1_iff γ k).mp hpos
      dsimp only [cuspFanWidth]
      split_ifs
      · simp
      · exact hdvd
    · exact neg_conj_T_zpow_mem_Gamma1_imp_fanWidth_dvd γ k hneg
  · intro hdvd
    by_cases h4 : N = 4 ∧ Int.gcd (γ 1 0) 4 = 2
    · obtain ⟨hN4, hgcd2⟩ := h4
      subst hN4
      have hc_mod4 : ((γ 1 0 : ℤ) : ZMod 4) = 2 := by
        have h2_dvd : (2 : ℤ) ∣ γ 1 0 := by
          have h2_eq : (2 : ℤ) = (Int.gcd (γ 1 0) 4 : ℤ) := by exact_mod_cast hgcd2.symm
          rw [h2_eq]; exact Int.gcd_dvd_left _ _
        have hnot4 : ¬ ((4 : ℤ) ∣ γ 1 0) := by
          intro h4_dvd
          have h4_gcd : (4 : ℤ) ∣ (Int.gcd (γ 1 0) 4 : ℤ) := Int.dvd_coe_gcd h4_dvd dvd_rfl
          rw [hgcd2] at h4_gcd
          omega
        obtain ⟨m, hm⟩ := h2_dvd
        have hm_odd : m % 2 = 1 := by
          by_contra hm_ev
          exact hnot4 ⟨m / 2, by omega⟩
        have hrem : γ 1 0 % 4 = 2 := by omega
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub (γ 1 0) 2 4).mpr ⟨-(γ 1 0 / 4), by omega⟩
      have hgen4 : γ * (-T) * γ⁻¹ ∈ Gamma1 4 := TauCeti.mul_neg_T_mul_inv_mem_Gamma1_four hc_mod4
      have hpow_mem : (γ * (-T) * γ⁻¹) ^ k ∈ Gamma1 4 := Subgroup.zpow_mem _ hgen4 k
      have hpow_eq : (γ * (-T) * γ⁻¹) ^ k = (-1 : SL(2, ℤ)) ^ k * (γ * T ^ k * γ⁻¹) := by
        have h1 : γ * (-T) * γ⁻¹ = (-1 : SL(2, ℤ)) * (γ * T * γ⁻¹) := by
          ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hcomm : Commute (-1 : SL(2, ℤ)) (γ * T * γ⁻¹) := by
          change (-1 : SL(2, ℤ)) * (γ * T * γ⁻¹) = (γ * T * γ⁻¹) * (-1 : SL(2, ℤ))
          ext i j; simp
        rw [h1, hcomm.mul_zpow]
        congr 1
        exact (map_zpow (MulAut.conj γ) T k).symm
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        have h1 : (2 : ℤ) ∣ m + m := ⟨m, by ring⟩
        exact (conj_T_zpow_mem_Gamma1_iff γ (m + m)).mpr (by simpa [hgcd2] using h1)
      · right
        have hneg1 : (-1 : SL(2, ℤ)) ^ (2 * m + 1) = -1 := by
          rw [_root_.zpow_add, zpow_one, _root_.zpow_mul]
          have hsq : (-1 : SL(2, ℤ)) ^ (2 : ℤ) = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> decide
          rw [hsq, _root_.one_zpow, one_mul]
        rw [hpow_eq, hneg1, neg_one_mul] at hpow_mem
        exact hpow_mem
    · left
      have hwidth : cuspFanWidth N (γ 1 0) = N / Int.gcd (γ 1 0) N := by
        simp [cuspFanWidth, h4]
      rw [hwidth] at hdvd
      exact (conj_T_zpow_mem_Gamma1_iff γ k).mpr hdvd

private noncomputable def levelOneCuspDatumAt (γ : SL(2, ℤ)) :
    psl2zToPSL2R.range.CuspDatum := by
  let gT : psl2zToPSL2R.range :=
    ⟨sl2zToPSL2R (γ * T * γ⁻¹),
      TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R ▸ ⟨γ * T * γ⁻¹, rfl⟩⟩
  have hconj : sl2zToPSL2R γ⁻¹ * (gT : PSL(2, ℝ)) * (sl2zToPSL2R γ⁻¹)⁻¹ =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 := by
    change sl2zToPSL2R γ⁻¹ * sl2zToPSL2R (γ * T * γ⁻¹) * (sl2zToPSL2R γ⁻¹)⁻¹ = _
    rw [← map_inv, inv_inv, ← map_mul, ← map_mul]
    have hid : γ⁻¹ * (γ * T * γ⁻¹) * γ = T ^ (1 : ℤ) := by group
    rw [hid, sl2zToPSL2R_T_zpow, Int.cast_one]
  refine ⟨sl2zToPSL2R γ • (∞ : OnePoint ℝ), sl2zToPSL2R γ⁻¹, gT, 1, zero_lt_one,
    le_antisymm ?_ ?_, hconj⟩
  · apply Subgroup.zpowers_le.mpr
    rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def]
    change sl2zToPSL2R (γ * T * γ⁻¹) • (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) = _
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul,
      show sl2zToPSL2R T = sl2zToPSL2R (T ^ (1 : ℤ)) by simp, sl2zToPSL2R_T_zpow,
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty]
  · intro h hh
    let gγ : psl2zToPSL2R.range :=
      ⟨sl2zToPSL2R γ, TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R ▸ ⟨γ, rfl⟩⟩
    have hfix_inf : gγ⁻¹ * h * gγ ∈
        stabilizer psl2zToPSL2R.range TauCeti.ModularGroup.cuspDatumInfty.cusp := by
      rw [TauCeti.ModularGroup.cuspDatumInfty_cusp]
      rw [MulAction.mem_stabilizer_iff] at hh ⊢
      simp only [Subgroup.smul_def, Subgroup.coe_mul, Subgroup.coe_inv, gγ] at hh ⊢
      rw [mul_smul, mul_smul, hh, ← mul_smul, ← map_inv, ← map_mul, inv_mul_cancel,
        map_one, one_smul]
    obtain ⟨n, hn⟩ := TauCeti.ModularGroup.cuspDatumInfty.mem_stabilizer_iff.mp hfix_inf
    refine Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext ?_⟩
    have hn_val := congrArg Subtype.val hn
    simp only [Subgroup.coe_zpow, Subgroup.coe_mul, Subgroup.coe_inv,
      TauCeti.ModularGroup.cuspDatumInfty_generator, psl2zToPSL2R_mk, gγ, gT] at hn_val ⊢
    rw [← map_zpow]
    have hpow_conj : (γ * T * γ⁻¹) ^ n = γ * T ^ n * γ⁻¹ := (map_zpow (MulAut.conj γ) T n).symm
    rw [hpow_conj, map_mul, map_mul, map_inv, map_zpow, hn_val]
    group

/-- Normalized cusp-width theorem for $\Gamma_1(N)$: for $N \ge 1$,
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$, and any normalized cusp datum `D` of
`(Gamma1 N).map sl2zToPSL2R` with scaling `D.scaling = sl2zToPSL2R γ⁻¹` (representing the cusp
$a / c = \gamma \cdot \infty$), the width `D.width` equals
$\kappa(a / c, \Gamma_1(N)) = \mathrm{cuspFanWidth}(N, \gamma_{1,0})$. -/
theorem cuspDatum_width_eq_cuspFanWidth {N : ℕ} [NeZero N] (γ : SL(2, ℤ))
    (D : ((Gamma1 N).map sl2zToPSL2R).CuspDatum)
    (hσ : D.scaling = sl2zToPSL2R γ⁻¹) :
    D.width = (cuspFanWidth N (γ 1 0) : ℝ) := by
  let E := levelOneCuspDatumAt γ
  have hEσ : E.scaling = sl2zToPSL2R γ⁻¹ := rfl
  have hEcusp : E.cusp = sl2zToPSL2R γ • (∞ : OnePoint ℝ) := rfl
  have hEc : D.cusp = E.cusp := D.cusp_eq_of_scaling_eq E (hσ.trans hEσ.symm)
  obtain ⟨m, _, hm_width⟩ := TauCeti.Subgroup.CuspDatum.exists_width_eq_nat_mul
    (Gamma1 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R D E (hσ.trans hEσ.symm)
  have hEw : E.width = 1 := rfl
  rw [hEw, mul_one] at hm_width
  suffices hm_eq : m = cuspFanWidth N (γ 1 0) by rw [hm_width, hm_eq]
  apply Nat.dvd_antisymm
  · set κ : ℕ := cuspFanWidth N (γ 1 0)
    have hκ_mem : sl2zToPSL2R (γ * T ^ (κ : ℤ) * γ⁻¹) ∈ (Gamma1 N).map sl2zToPSL2R :=
      (sl2zToPSL2R_conj_T_zpow_mem_iff γ (κ : ℤ)).mpr dvd_rfl
    let gκ : (Gamma1 N).map sl2zToPSL2R := ⟨sl2zToPSL2R (γ * T ^ (κ : ℤ) * γ⁻¹), hκ_mem⟩
    have hgκ_stab : gκ ∈ stabilizer ((Gamma1 N).map sl2zToPSL2R) D.cusp := by
      rw [hEc, hEcusp, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
      change sl2zToPSL2R (γ * T ^ (κ : ℤ) * γ⁻¹) • (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) = _
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul,
        sl2zToPSL2R_T_zpow, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty]
    obtain ⟨n, hn⟩ := D.mem_stabilizer_iff_conj.mp hgκ_stab
    have hconj_κ : D.scaling * (gκ : PSL(2, ℝ)) * D.scaling⁻¹ =
        Matrix.ProjectiveSpecialLinearGroup.upperRightHom (κ : ℝ) := by
      rw [hσ]
      change sl2zToPSL2R γ⁻¹ * sl2zToPSL2R (γ * T ^ (κ : ℤ) * γ⁻¹) * (sl2zToPSL2R γ⁻¹)⁻¹ = _
      rw [← map_inv, inv_inv, ← map_mul, ← map_mul]
      have hid : γ⁻¹ * (γ * T ^ (κ : ℤ) * γ⁻¹) * γ = T ^ (κ : ℤ) := by group
      rw [hid, sl2zToPSL2R_T_zpow, Int.cast_natCast]
    rw [hconj_κ, hm_width] at hn
    have hκ_eq : (κ : ℝ) = (n : ℝ) * (m : ℝ) :=
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective hn
    have hκ_int : (κ : ℤ) = n * (m : ℤ) := by exact_mod_cast hκ_eq
    exact Int.natCast_dvd_natCast.mp ⟨n, by linarith⟩
  · have hgen_conj := D.scaling_mul_generator_mul_inv
    rw [hσ, hm_width, ← Int.cast_natCast m, ← sl2zToPSL2R_T_zpow] at hgen_conj
    have hgen_eq : (D.generator : PSL(2, ℝ)) = sl2zToPSL2R (γ * T ^ (m : ℤ) * γ⁻¹) := by
      have h1 : (sl2zToPSL2R γ⁻¹)⁻¹ *
          (sl2zToPSL2R γ⁻¹ * (D.generator : PSL(2, ℝ)) * (sl2zToPSL2R γ⁻¹)⁻¹) *
          sl2zToPSL2R γ⁻¹ = (D.generator : PSL(2, ℝ)) := by group
      rw [← h1, hgen_conj, ← map_inv, inv_inv, ← map_mul, ← map_mul]
    have hmem : sl2zToPSL2R (γ * T ^ (m : ℤ) * γ⁻¹) ∈ (Gamma1 N).map sl2zToPSL2R :=
      hgen_eq ▸ D.generator.2
    exact Int.natCast_dvd_natCast.mp ((sl2zToPSL2R_conj_T_zpow_mem_iff γ (m : ℤ)).mp hmem)

end CuspFanWidth

/-! ### 4. Frye--Garvan Valence / Zero-Recognition Criterion -/

section FryeGarvanValence

/-- Discrete topology on the image of $\Gamma_1(N)$ in $\mathrm{PSL}_2(\mathbb{R})$ for $N \ge 1$,
inherited from cofiniteness. -/
scoped instance instDiscreteTopologyMapGamma1 (N : ℕ) [NeZero N] :
    DiscreteTopology ((Gamma1 N).map sl2zToPSL2R) :=
  (Gamma1 N).isCofinite_map_sl2zToPSL2R.discreteTopology

/-- Canonical integer lower cusp-order bound $B$ on the cusp set of $\Gamma_1(N)$ away from
$\infty$: for nonzero meromorphic modular functions
`F : Fin n → MeromorphicFunction (((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient)`,
$B = \sum_{s \in \mathcal{S}_N \setminus \{\infty\}}
\min(\{\mathrm{Ord}(F_j, s, \Gamma_1(N)) \mid j \in \mathrm{Fin}\ n\} \cup \{0\})$. -/
@[expose] noncomputable def fryeGarvanBound (N : ℕ) [NeZero N] {n : ℕ}
    (F : Fin n → MeromorphicFunction (((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient))
    (hF_ne : ∀ j, F j ≠ 0) : ℤ := by
  classical
  have : Fintype ((Gamma1 N).map sl2zToPSL2R).CuspOrbit := Fintype.ofFinite _
  let C_inf : ((Gamma1 N).map sl2zToPSL2R).CuspOrbit := (Gamma1 N).cuspOrbitOfSL2Z 1
  let ordAt (j : Fin n) (s : ((Gamma1 N).map sl2zToPSL2R).CuspOrbit) : ℤ :=
    (MeromorphicFunction.order (ofCusp s) (F j)).untop
      ((MeromorphicFunction.order (ofCusp s)).ne_top_iff.mpr (hF_ne j))
  exact ∑ s ∈ Finset.univ.erase C_inf, Finset.univ.fold min 0 (fun j ↦ ordAt j s)

private lemma addValuation_finset_sum_ge {R Γ₀ : Type*} [Ring R]
    [LinearOrderedAddCommMonoidWithTop Γ₀] (v : AddValuation R Γ₀) {ι : Type*} (s : Finset ι)
    (f : ι → R) (b : Γ₀) (hb : ∀ i ∈ s, b ≤ v (f i)) :
    b ≤ v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, v.map_zero]
    exact le_top
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact le_trans (le_min (hb i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))) (v.map_add _ _)

private lemma finset_fold_min_le {ι : Type*} (s : Finset ι) (g : ι → ℤ) (z : ℤ)
    {i : ι} (hi : i ∈ s) :
    s.fold min z g ≤ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hit)

private lemma finset_fold_min_le_init {ι : Type*} (s : Finset ι) (g : ι → ℤ) (z : ℤ) :
    s.fold min z g ≤ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact (min_le_right _ _).trans ih

/-- Frye--Garvan zero-recognition criterion on the compactified modular curve of $\Gamma_1(N)$:
let $F_1, \dots, F_n$ be nonzero meromorphic modular functions on
`((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient` having no poles on the upper half-plane, let
$B = \mathrm{fryeGarvanBound}(N, F, hF_{\ne 0})$, and let
$G = \sum_{j=1}^n \alpha_j F_j + 1$ for $\alpha_1, \dots, \alpha_n \in \mathbb{C}$. Then $G = 0$
if and only if $\mathrm{Ord}(G, \infty, \Gamma_1(N)) > -B$. -/
theorem frye_garvan_zero_iff (N : ℕ) [NeZero N] {n : ℕ}
    (F : Fin n → MeromorphicFunction (((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient))
    (hF_ne : ∀ j, F j ≠ 0)
    (hF_hol : ∀ j (p : orbitRel.Quotient ((Gamma1 N).map sl2zToPSL2R) ℍ),
      0 ≤ MeromorphicFunction.order (ofQuotient p) (F j))
    (α : Fin n → ℂ) :
    let G : MeromorphicFunction (((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient) :=
      (∑ j : Fin n, algebraMap ℂ _ (α j) * F j) + 1
    G = 0 ↔
      ((-fryeGarvanBound N F hF_ne : ℤ) : WithTop ℤ) <
        MeromorphicFunction.order (ofCusp ((Gamma1 N).cuspOrbitOfSL2Z 1)) G := by
  classical
  let Γ := (Gamma1 N).map sl2zToPSL2R
  have hCof : Γ.IsCofinite := (Gamma1 N).isCofinite_map_sl2zToPSL2R
  have : DiscreteTopology Γ := hCof.discreteTopology
  have : CompactSpace Γ.CompactifiedQuotient := hCof.compactSpace_compactifiedQuotient
  have : Fintype Γ.CuspOrbit := Fintype.ofFinite _
  let X := Γ.CompactifiedQuotient
  let C_inf : Γ.CuspOrbit := (Gamma1 N).cuspOrbitOfSL2Z 1
  let G : MeromorphicFunction X := (∑ j : Fin n, algebraMap ℂ _ (α j) * F j) + 1
  change G = 0 ↔ ((-fryeGarvanBound N F hF_ne : ℤ) : WithTop ℤ) <
    MeromorphicFunction.order (ofCusp C_inf) G
  constructor
  · intro hG0
    rw [hG0, (MeromorphicFunction.order (ofCusp C_inf)).map_zero]
    exact WithTop.coe_lt_top _
  · intro hord_gt
    by_contra hG_ne
    let ordAt (j : Fin n) (s : Γ.CuspOrbit) : ℤ :=
      (MeromorphicFunction.order (ofCusp s) (F j)).untop
        ((MeromorphicFunction.order (ofCusp s)).ne_top_iff.mpr (hF_ne j))
    let m (s : Γ.CuspOrbit) : ℤ := Finset.univ.fold min 0 (fun j ↦ ordAt j s)
    have hB_eq : fryeGarvanBound N F hF_ne = ∑ s ∈ Finset.univ.erase C_inf, m s := by
      dsimp only [fryeGarvanBound, C_inf, ordAt, m, Γ]
      convert rfl
    have hterm_order : ∀ (x : X) (j : Fin n),
        MeromorphicFunction.order x (F j) ≤
          MeromorphicFunction.order x (algebraMap ℂ _ (α j) * F j) := fun x j ↦ by
      by_cases hα : α j = 0
      · simp [hα]
      · rw [(MeromorphicFunction.order x).map_mul, MeromorphicFunction.order_algebraMap hα,
          zero_add]
    have hint_nonneg : ∀ p : orbitRel.Quotient Γ ℍ,
        (0 : WithTop ℤ) ≤ MeromorphicFunction.order (ofQuotient p) G := fun p ↦ by
      have hsum : (0 : WithTop ℤ) ≤
          MeromorphicFunction.order (ofQuotient p)
            (∑ j : Fin n, algebraMap ℂ _ (α j) * F j) :=
        addValuation_finset_sum_ge (MeromorphicFunction.order (ofQuotient p)) Finset.univ _ 0
          fun j _ ↦ (hF_hol j p).trans (hterm_order (ofQuotient p) j)
      have h1 : (0 : WithTop ℤ) ≤
          MeromorphicFunction.order (ofQuotient p) (1 : MeromorphicFunction X) := by
        rw [(MeromorphicFunction.order (ofQuotient p)).map_one]
      exact (le_min hsum h1).trans ((MeromorphicFunction.order (ofQuotient p)).map_add _ _)
    have hcusp_ge : ∀ s : Γ.CuspOrbit,
        ((m s : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order (ofCusp s) G := fun s ↦ by
      have hsum : ((m s : ℤ) : WithTop ℤ) ≤
          MeromorphicFunction.order (ofCusp s)
            (∑ j : Fin n, algebraMap ℂ _ (α j) * F j) :=
        addValuation_finset_sum_ge (MeromorphicFunction.order (ofCusp s)) Finset.univ _
          (m s : WithTop ℤ) fun j _ ↦ by
            have hle : ((m s : ℤ) : WithTop ℤ) ≤ ((ordAt j s : ℤ) : WithTop ℤ) :=
              WithTop.coe_le_coe.mpr (finset_fold_min_le Finset.univ _ 0 (Finset.mem_univ j))
            have hco : ((ordAt j s : ℤ) : WithTop ℤ) =
                MeromorphicFunction.order (ofCusp s) (F j) := WithTop.coe_untop _ _
            exact (hle.trans_eq hco).trans (hterm_order (ofCusp s) j)
      have h1 : ((m s : ℤ) : WithTop ℤ) ≤
          MeromorphicFunction.order (ofCusp s) (1 : MeromorphicFunction X) := by
        rw [(MeromorphicFunction.order (ofCusp s)).map_one]
        exact WithTop.coe_le_coe.mpr (finset_fold_min_le_init Finset.univ _ 0)
      exact (le_min hsum h1).trans ((MeromorphicFunction.order (ofCusp s)).map_add _ _)
    let u : Additive (MeromorphicFunction X)ˣ := Additive.ofMul (Units.mk0 G hG_ne)
    let DG := (MeromorphicFunction.orderSystem X).principalDivisor u
    have hdeg0 : WeilDivisor.degree DG = 0 := MeromorphicFunction.degree_principalDivisor u
    have hcoeff_eq : ∀ x : X, (WeilDivisor.coeff DG x : WithTop ℤ) =
        MeromorphicFunction.order x G := fun x ↦
      MeromorphicFunction.coe_coeff_principalDivisor_orderSystem u x
    let S_cusps : Finset X := Finset.univ.image (ofCusp (Γ := Γ))
    let S : Finset X := DG.support ∪ S_cusps
    have hdeg_eq_S : WeilDivisor.degree DG = ∑ x ∈ S, WeilDivisor.coeff DG x := by
      change DG.sum (fun _ c ↦ c) = _
      rw [Finsupp.sum, Finset.sum_subset Finset.subset_union_left]
      · rfl
      · intro x _ hx_not
        rwa [Finsupp.notMem_support_iff] at hx_not
    have hsplit : (∑ x ∈ S, WeilDivisor.coeff DG x) =
        (∑ x ∈ S_cusps, WeilDivisor.coeff DG x) +
          ∑ x ∈ S \ S_cusps, WeilDivisor.coeff DG x := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      exact (Finset.union_sdiff_of_subset Finset.subset_union_right).symm
    have hinj_cusp : Function.Injective (ofCusp (Γ := Γ)) := fun _ _ h ↦ ofCusp.inj h
    have hcusp_sum : (∑ x ∈ S_cusps, WeilDivisor.coeff DG x) =
        WeilDivisor.coeff DG (ofCusp C_inf) +
          ∑ s ∈ Finset.univ.erase C_inf, WeilDivisor.coeff DG (ofCusp s) := by
      dsimp only [S_cusps]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj_cusp h),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ C_inf)]
    have hinf_strict : -fryeGarvanBound N F hF_ne < WeilDivisor.coeff DG (ofCusp C_inf) :=
      WithTop.coe_lt_coe.mp (by rwa [hcoeff_eq])
    have herase_ge : fryeGarvanBound N F hF_ne ≤
        ∑ s ∈ Finset.univ.erase C_inf, WeilDivisor.coeff DG (ofCusp s) := by
      rw [hB_eq]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      exact WithTop.coe_le_coe.mp (by rw [hcoeff_eq]; exact hcusp_ge s)
    have hrest_nonneg : 0 ≤ ∑ x ∈ S \ S_cusps, WeilDivisor.coeff DG x := by
      refine Finset.sum_nonneg fun x hx ↦ ?_
      rw [Finset.mem_sdiff] at hx
      cases x with
      | ofCusp s =>
        exact absurd (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩) hx.2
      | ofQuotient p =>
        exact WithTop.coe_le_coe.mp (by rw [hcoeff_eq]; exact hint_nonneg p)
    linarith [hdeg0, hdeg_eq_S, hsplit, hcusp_sum]

end FryeGarvanValence

end Papers.arxiv_2510_17209

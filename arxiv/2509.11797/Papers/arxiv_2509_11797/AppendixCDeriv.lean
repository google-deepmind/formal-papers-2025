module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2509_11797.LatticeModel
public import Papers.arxiv_2509_11797.PascalMinors

import PaperLib.Analysis.SpecialFunctions.ArctanDeriv
import PaperLib.LinearAlgebra.Determinant.Condensation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fintype.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Order.Field

/-!
# Homogeneous Partition Derivatives and the Hirota–Toda Equation

This module formalizes the iterated derivatives of the modified Cauchy kernel `φ_β`, the Hankel
determinant `τ_{n,m}(x)` and its Hirota–Toda differential-difference equation, and the exact
first- and second-order Taylor coefficients of the normalized homogeneous partition factor at
`x = 0` across all three aspect-ratio regimes (`|n - m| > 1`, `|n - m| = 1`, and `n = m`) in Lean
under standard Lean axioms.

## Main declarations

- `phiBetaReal`, `ofReal_phiBetaReal`, `iteratedDeriv_phiBeta`, `iteratedDeriv_phiBeta_factored`,
  `iteratedDeriv_phiBetaReal`: real counterpart and `k`-th derivatives of `φ_β`.
- `hankelDet`, `hankelDet_toda`, `tauHankel`, `tauHankelReal`, `tauHankel_toda`,
  `tauHankelReal_toda`: general Hankel–Wronskian Darboux identity and Hirota–Toda equation for
  `τ_{n,m}(x)`.
- `homogNormZ`, `homogColMatrix`, `pow_mul_det_homogColMatrix`, `homogNormZ_zero`: normalized
  homogeneous partition determinant, column-factored representation, and evaluation `1` at `x = 0`.
- `deriv_homogNormZ_of_one_lt_dist`, `deriv_deriv_homogNormZ_of_one_lt_dist`,
  `cumulant_homogNormZ_of_one_lt_dist`, `deriv_homogNormZ_of_dist_eq_one`,
  `deriv_deriv_homogNormZ_of_dist_eq_one`, `cumulant_homogNormZ_of_dist_eq_one`,
  `deriv_homogNormZ_diag`, `deriv_deriv_homogNormZ_diag`, `cumulant_homogNormZ_diag`: exact first
  derivatives, second derivatives, and second cumulants at `x = 0`.
- `tendsto_deriv_homogNormZ_diag_div`, `tendsto_neg_deriv_homogNormZ_diag_div`,
  `deriv_homogNormZ_diag_slope_counterexample`: normalized `n → ∞` diagonal slope limit `-1 / c`
  and concrete counterexample to the `-1 / c ^ 2` exponent slip.

## Source correspondence

- Section 2.1 (`arXiv:2509.11797v3`, lines 550–558): `iteratedDeriv_phiBeta`,
  `iteratedDeriv_phiBeta_factored`, `homogNormZ`.
- Section 2.3.2 (`arXiv:2509.11797v3`, lines 653–659):
  `tauHankel`, `tauHankelReal`, `hankelDet_toda`, `tauHankel_toda`, `tauHankelReal_toda`.
- Appendix C.2 (`arXiv:2509.11797v3`, lines 1940–2080): `homogColMatrix`,
  `pow_mul_det_homogColMatrix`, `homogNormZ_zero`, `deriv_homogNormZ_of_one_lt_dist`,
  `deriv_deriv_homogNormZ_of_one_lt_dist`, `cumulant_homogNormZ_of_one_lt_dist`,
  `deriv_homogNormZ_of_dist_eq_one`, `deriv_deriv_homogNormZ_of_dist_eq_one`,
  `cumulant_homogNormZ_of_dist_eq_one`, `deriv_homogNormZ_diag`, `deriv_deriv_homogNormZ_diag`,
  `cumulant_homogNormZ_diag`, `tendsto_deriv_homogNormZ_diag_div`.

## Formalization Notes

- Appendix C.2, line 2073 (`arXiv:2509.11797v3`, case `d = 0`, `n = m`): after establishing
  `Z'_{nn}(0 | B | Ĉ) / Z_{nn}(0 | B | Ĉ) = (n^2 - β n) / c` on line 2065, line 2073 writes
  `F'(0) / (k_B T) = -1 / c^2` instead of `-1 / c` (which appears in Section 2.3.2 line 694 and
  Appendix C.2 lines 1994 and 2004). Dividing line 2065 by `-n^2` converges as `n → ∞` to `-1 / c`
  (`tendsto_neg_deriv_homogNormZ_diag_div`), and `deriv_homogNormZ_diag_slope_counterexample`
  exhibits the discrepancy at `c = 2`, `β = 1` (`-1 / 2 ≠ -1 / 4`).
-/

public section

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2509_11797

/-! ### 1. Iterated derivatives of `phiBeta` and `phiBetaReal` -/

/-- Real-valued modified Cauchy kernel `φ_β(x) = c / x - β * (c / (x + c))`. -/
noncomputable def phiBetaReal (c β x : ℝ) : ℝ :=
  c / x - β * (c / (x + c))

/-- Unapplied unfolding identity for `phiBetaReal`. -/
theorem phiBetaReal_def (c β : ℝ) :
    phiBetaReal c β = fun x ↦ c / x - β * (c / (x + c)) := by
  rfl

/-- Pointwise evaluation of `phiBetaReal`. -/
@[simp, grind =]
theorem phiBetaReal_apply (c β x : ℝ) :
    phiBetaReal c β x = c / x - β * (c / (x + c)) := by
  rfl

/-- Compatibility between `phiBetaReal` and `phiBeta` under coercion `ℝ → ℂ`. -/
theorem ofReal_phiBetaReal (c β x : ℝ) :
    ((phiBetaReal c β x : ℝ) : ℂ) = phiBeta c β x := by
  simp [phiBeta_def]

private lemma iteratedDeriv_cauchyKernel_field {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (c β : 𝕜) (k : ℕ) {x : 𝕜} (hx : x ≠ 0) (hxc : x + c ≠ 0) :
    iteratedDeriv k (fun w : 𝕜 ↦ c / w - β * (c / (w + c))) x =
      (-1 : 𝕜) ^ k * (k.factorial : 𝕜) * (c / x ^ (k + 1) - β * (c / (x + c) ^ (k + 1))) := by
  have hfun : (fun w : 𝕜 ↦ c / w - β * (c / (w + c))) =
      (fun w : 𝕜 ↦ c * w⁻¹) - (fun w : 𝕜 ↦ (β * c) * (w + c)⁻¹) := by
    ext w; simp [div_eq_mul_inv, mul_assoc]
  have hc1 : ContDiffAt 𝕜 k (fun w : 𝕜 ↦ c * w⁻¹) x :=
    contDiffAt_const.mul (contDiffAt_id.inv hx)
  have hc2 : ContDiffAt 𝕜 k (fun w : 𝕜 ↦ (β * c) * (w + c)⁻¹) x :=
    contDiffAt_const.mul ((contDiffAt_id.add contDiffAt_const).inv hxc)
  rw [hfun, iteratedDeriv_sub hc1 hc2, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_inv hx k, iteratedDeriv_inv_add c hxc k]
  simp only [inv_pow, div_eq_mul_inv]
  ring

/-- `k`-th complex derivative of `φ_β` away from the poles `0` and `-c`. -/
theorem iteratedDeriv_phiBeta (c β : ℂ) (k : ℕ) {x : ℂ} (hx : x ≠ 0) (hxc : x + c ≠ 0) :
    iteratedDeriv k (phiBeta c β) x =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * (c / x ^ (k + 1) - β * (c / (x + c) ^ (k + 1))) :=
  iteratedDeriv_cauchyKernel_field c β k hx hxc

/-- Factored `φ₁`-power form of the `k`-th complex derivative of `φ_β` when `c ≠ 0`, `x ≠ 0`, and
`x + c ≠ 0`. -/
theorem iteratedDeriv_phiBeta_factored {c : ℂ} (β : ℂ) (k : ℕ) {x : ℂ} (hc : c ≠ 0)
    (hx : x ≠ 0) (hxc : x + c ≠ 0) :
    iteratedDeriv k (phiBeta c β) x =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * (phiOne c x ^ (k + 1) / c ^ k) *
        ((1 + x / c) ^ (k + 1) - β * (x / c) ^ (k + 1)) := by
  rw [iteratedDeriv_phiBeta c β k hx hxc, phiOne_eq_sq_div hx hxc, one_add_div hc,
    div_pow, div_pow, div_pow, mul_pow]
  field_simp [hc, hx, hxc]
  ring

/-- `k`-th real derivative of `phiBetaReal` away from the poles `0` and `-c`. -/
theorem iteratedDeriv_phiBetaReal (c β : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) (hxc : x + c ≠ 0) :
    iteratedDeriv k (phiBetaReal c β) x =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * (c / x ^ (k + 1) - β * (c / (x + c) ^ (k + 1))) :=
  iteratedDeriv_cauchyKernel_field c β k hx hxc

/-! ### 2. Hankel determinants and the Hirota–Toda equation -/

/-- General `r × r` Hankel determinant with derivative offset `d` attached to `f : 𝕜 → 𝕜`, having
`(i, j)`-entry `iteratedDeriv (d + i + j) f x`. -/
noncomputable def hankelDet {𝕜 : Type*} [NontriviallyNormedField 𝕜] (d r : ℕ)
    (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  (Matrix.of fun i j : Fin r ↦ iteratedDeriv (d + i.1 + j.1) f x).det

/-- Unapplied unfolding identity for `hankelDet`. -/
theorem hankelDet_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] (d r : ℕ) (f : 𝕜 → 𝕜) :
    hankelDet d r f =
      fun x ↦ (Matrix.of fun i j : Fin r ↦ iteratedDeriv (d + i.1 + j.1) f x).det := by
  rfl

/-- Pointwise evaluation of `hankelDet`. -/
@[simp, grind =]
theorem hankelDet_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] (d r : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    hankelDet d r f x =
      (Matrix.of fun i j : Fin r ↦ iteratedDeriv (d + i.1 + j.1) f x).det := by
  rfl

private lemma hasDerivAt_finset_prod {𝕜 α : Type*} [NontriviallyNormedField 𝕜] [DecidableEq α]
    (s : Finset α) {g : α → 𝕜 → 𝕜} {g' : α → 𝕜} {x : 𝕜}
    (hg : ∀ a ∈ s, HasDerivAt (g a) (g' a) x) :
    HasDerivAt (fun y ↦ ∏ a ∈ s, g a y)
      (∑ a ∈ s, (∏ b ∈ s.erase a, g b x) * g' a) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : 𝕜)
  | @insert c s hc ih =>
    have hc_d := hg c (Finset.mem_insert_self c s)
    have hs_d := ih fun a ha ↦ hg a (Finset.mem_insert_of_mem ha)
    have hmul := hc_d.mul hs_d
    have hfun : (g c * fun y ↦ ∏ a ∈ s, g a y) = fun y ↦ ∏ a ∈ insert c s, g a y := by
      ext y; simp [Finset.prod_insert hc]
    rw [hfun] at hmul
    convert hmul using 1
    rw [Finset.sum_insert hc, Finset.erase_insert hc, mul_comm (g' c), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hac : c ≠ a := fun h ↦ hc (h ▸ ha)
    rw [Finset.erase_insert_of_ne hac,
      Finset.prod_insert (fun h ↦ hc (Finset.mem_of_mem_erase h))]
    ring

private lemma hasDerivAt_det_col {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
    [DecidableEq ι] {A : 𝕜 → Matrix ι ι 𝕜} {A' : Matrix ι ι 𝕜} {x : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun y ↦ A y i j) (A' i j) x) :
    HasDerivAt (fun y ↦ (A y).det)
      (∑ j : ι, ((A x).updateCol j (fun i ↦ A' i j)).det) x := by
  have hterm : ∀ σ : Equiv.Perm ι,
      HasDerivAt (fun y ↦ ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ j : ι, A y (σ j) j)
        (((Equiv.Perm.sign σ : ℤ) : 𝕜) *
          ∑ j : ι, (∏ k ∈ Finset.univ.erase j, A x (σ k) k) * A' (σ j) j) x :=
    fun σ ↦ (hasDerivAt_finset_prod Finset.univ fun j _ ↦ hA (σ j) j).const_mul _
  have hsum := HasDerivAt.sum fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm ι))) ↦ hterm σ
  have hfun : (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      fun y ↦ ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ j : ι, A y (σ j) j) =
      fun y ↦ (A y).det := by
    ext y; simp [Matrix.det_apply']
  rw [hfun] at hsum
  convert hsum using 1
  trans ∑ j : ι, ∑ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
        ∏ k : ι, (A x).updateCol j (fun i ↦ A' i j) (σ k) k
  · exact Finset.sum_congr rfl fun j _ ↦ Matrix.det_apply' _
  · symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k ↦ (A x).updateCol j (fun i ↦ A' i j) (σ k) k) (Finset.mem_univ j),
      Matrix.updateCol_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦
      (Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)).symm

private lemma hasDerivAt_det_row {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
    [DecidableEq ι] {A : 𝕜 → Matrix ι ι 𝕜} {A' : Matrix ι ι 𝕜} {x : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun y ↦ A y i j) (A' i j) x) :
    HasDerivAt (fun y ↦ (A y).det) (∑ i : ι, ((A x).updateRow i (A' i)).det) x := by
  have htr := hasDerivAt_det_col (A := fun y ↦ (A y)ᵀ) (A' := A'ᵀ) fun j i ↦ hA i j
  have heq : (fun y ↦ (A y)ᵀ.det) = fun y ↦ (A y).det := by
    ext y; exact Matrix.det_transpose (A y)
  have hsum : (∑ i : ι, (((A x)ᵀ).updateCol i (fun j ↦ A'ᵀ j i)).det) =
      ∑ i : ι, ((A x).updateRow i (A' i)).det := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmat : ((A x)ᵀ).updateCol i (fun j ↦ A'ᵀ j i) = ((A x).updateRow i (A' i))ᵀ := by
      ext a b; by_cases hb : b = i <;> simp [Matrix.updateRow_apply, hb]
    rw [hmat, Matrix.det_transpose]
  rwa [heq, hsum] at htr

private def initFinset (m : ℕ) : Finset (Fin (m + 2)) :=
  Finset.univ.image fun i : Fin m ↦ i.castSucc.castSucc

private lemma card_initFinset (m : ℕ) : (initFinset m).card = m := by
  rw [initFinset, Finset.card_image_of_injective _
    (fun _ _ h ↦ Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h)), Finset.card_fin]

private lemma orderEmbOfFin_initFinset (m : ℕ) (i : Fin m) :
    (initFinset m).orderEmbOfFin (card_initFinset m) i = i.castSucc.castSucc := by
  have hm : StrictMono (fun k : Fin m ↦ k.castSucc.castSucc) :=
    fun a b hab ↦ Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hab)
  have hmem : ∀ k : Fin m, k.castSucc.castSucc ∈ initFinset m :=
    fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  exact (congrFun (Finset.orderEmbOfFin_unique (card_initFinset m) hmem hm) i).symm

private def tailIdx (m : ℕ) (b : Fin 2) : Fin (m + 2) :=
  if b.1 = 0 then (Fin.last m).castSucc else Fin.last (m + 1)

private def otherIdx (m : ℕ) (b : Fin 2) : Fin (m + 2) :=
  if b.1 = 0 then Fin.last (m + 1) else (Fin.last m).castSucc

private lemma orderEmbOfFin_compl_initFinset (m : ℕ)
    (hSc : (initFinset m)ᶜ.card = m + 2 - m) (x : Fin (m + 2 - m)) :
    (initFinset m)ᶜ.orderEmbOfFin hSc x = tailIdx m ⟨x.1, by omega⟩ := by
  let f : Fin (m + 2 - m) → Fin (m + 2) := fun y ↦ tailIdx m ⟨y.1, by omega⟩
  have hf_mono : StrictMono f := by
    intro a b hab
    have ha0 : a.1 = 0 := by omega
    have hb1 : b.1 = 1 := by omega
    simp [f, tailIdx, ha0, hb1, Fin.lt_def]
  have hf_mem : ∀ y, f y ∈ (initFinset m)ᶜ := by
    intro y
    rw [Finset.mem_compl, initFinset, Finset.mem_image]
    rintro ⟨i, -, hi⟩
    have hi_lt : i.1 < m := i.2
    by_cases hy : y.1 = 0 <;> simp only [f, tailIdx, hy, ↓reduceIte, Fin.ext_iff] at hi <;>
      simp only [Fin.val_castSucc, Fin.val_last] at hi <;> omega
  exact (congrFun (Finset.orderEmbOfFin_unique hSc hf_mem hf_mono) x).symm

private lemma otherIdx_succAbove_castSucc (m : ℕ) (b : Fin 2) (i : Fin m) :
    (otherIdx m b).succAbove i.castSucc = i.castSucc.castSucc := by
  ext
  by_cases hb : b.1 = 0
  · simp [otherIdx, hb]
  · have hlt : i.castSucc.castSucc < (Fin.last m).castSucc :=
      Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last i)
    simp [otherIdx, hb, Fin.succAbove_of_castSucc_lt _ _ hlt]

private lemma otherIdx_succAbove_last (m : ℕ) (b : Fin 2) :
    (otherIdx m b).succAbove (Fin.last m) = tailIdx m b := by
  ext
  by_cases hb : b.1 = 0
  · simp [otherIdx, tailIdx, hb]
  · have hle : (Fin.last m).castSucc ≤ (Fin.last m).castSucc := le_rfl
    simp [otherIdx, tailIdx, hb, Fin.succAbove_of_le_castSucc _ _ hle]

/-- Two-last-indices Desnanot–Jacobi identity pivoting on `{0, ..., m - 1}`. -/
private lemma det_leading_mul_det_eq {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    (A.submatrix (fun i : Fin m ↦ i.castSucc.castSucc)
        (fun i : Fin m ↦ i.castSucc.castSucc)).det * A.det =
      (A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det *
        (A.submatrix (Fin.last m).castSucc.succAbove (Fin.last m).castSucc.succAbove).det -
      (A.submatrix (Fin.last (m + 1)).succAbove (Fin.last m).castSucc.succAbove).det *
        (A.submatrix (Fin.last m).castSucc.succAbove (Fin.last (m + 1)).succAbove).det := by
  have hsyl := Matrix.det_sylvesterBordered A (initFinset m) (card_initFinset m) (by omega)
  have hlead : A.submatrix
      ((initFinset m).orderEmbOfFin (card_initFinset m))
      ((initFinset m).orderEmbOfFin (card_initFinset m)) =
      A.submatrix (fun i : Fin m ↦ i.castSucc.castSucc)
        (fun i : Fin m ↦ i.castSucc.castSucc) := by
    ext i j; simp [orderEmbOfFin_initFinset]
  rw [hlead, show m + 2 - m - 1 = 1 by omega, pow_one] at hsyl
  let e2 : Fin 2 ≃ Fin (m + 2 - m) := finCongr (by omega)
  have hdet2 : (Matrix.sylvesterBordered A (initFinset m) (card_initFinset m)).det =
      ((Matrix.sylvesterBordered A (initFinset m) (card_initFinset m)).submatrix e2 e2).det := by
    rw [Matrix.det_submatrix_equiv_self]
  rw [hdet2, Matrix.det_fin_two] at hsyl
  have hSc : (initFinset m)ᶜ.card = m + 2 - m := by
    rw [Finset.card_compl, Fintype.card_fin, card_initFinset]
  have hcast1 : ∀ r : Fin m, Fin.castAdd 1 r = r.castSucc := fun _ ↦ rfl
  have hnat0 : Fin.natAdd m (0 : Fin 1) = Fin.last m := by ext; simp
  have hentry : ∀ u v : Fin 2,
      ((Matrix.sylvesterBordered A (initFinset m) (card_initFinset m)).submatrix e2 e2) u v =
        (A.submatrix (otherIdx m u).succAbove (otherIdx m v).succAbove).det := by
    intro u v
    rw [Matrix.submatrix_apply, Matrix.sylvesterBordered_apply]
    have hu : (initFinset m)ᶜ.orderEmbOfFin hSc (e2 u) = tailIdx m u := by
      simpa [e2] using orderEmbOfFin_compl_initFinset m hSc (e2 u)
    have hv : (initFinset m)ᶜ.orderEmbOfFin hSc (e2 v) = tailIdx m v := by
      simpa [e2] using orderEmbOfFin_compl_initFinset m hSc (e2 v)
    simp only [hlead, orderEmbOfFin_initFinset, hu, hv]
    have hblk :
        Matrix.fromBlocks
          (A.submatrix (fun i : Fin m ↦ i.castSucc.castSucc)
            (fun i : Fin m ↦ i.castSucc.castSucc))
          (Matrix.of fun r (_ : Fin 1) ↦ A r.castSucc.castSucc (tailIdx m v))
          (Matrix.of fun (_ : Fin 1) s ↦ A (tailIdx m u) s.castSucc.castSucc)
          (Matrix.of fun (_ _ : Fin 1) ↦ A (tailIdx m u) (tailIdx m v)) =
        (A.submatrix (otherIdx m u).succAbove (otherIdx m v).succAbove).submatrix
          finSumFinEquiv finSumFinEquiv := by
      ext (r | r0) (s | s0)
      · simp [hcast1, otherIdx_succAbove_castSucc]
      · rw [Subsingleton.elim s0 0]
        simp [hcast1, hnat0, otherIdx_succAbove_castSucc, otherIdx_succAbove_last]
      · rw [Subsingleton.elim r0 0]
        simp [hcast1, hnat0, otherIdx_succAbove_castSucc, otherIdx_succAbove_last]
      · rw [Subsingleton.elim r0 0, Subsingleton.elim s0 0]
        simp [hnat0, otherIdx_succAbove_last]
    rw [hblk, Matrix.det_submatrix_equiv_self]
  rw [hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0] at hsyl
  simpa [otherIdx] using hsyl.symm

private lemma deriv_hankelDet_succ_at {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (d m : ℕ) {f : 𝕜 → 𝕜} {y : 𝕜}
    (hdiff : ∀ k ≤ d + 2 * m + 2, DifferentiableAt 𝕜 (iteratedDeriv k f) y) :
    HasDerivAt (hankelDet d (m + 1) f)
      (((Matrix.of fun i j : Fin (m + 2) ↦ iteratedDeriv (d + i.1 + j.1) f y).submatrix
        (Fin.last m).castSucc.succAbove (Fin.last (m + 1)).succAbove).det) y := by
  let H : 𝕜 → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
    fun z ↦ Matrix.of fun i j ↦ iteratedDeriv (d + i.1 + j.1) f z
  let H' : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
    Matrix.of fun i j ↦ iteratedDeriv (d + i.1 + j.1 + 1) f y
  have hH : ∀ i j : Fin (m + 1), HasDerivAt (fun z ↦ H z i j) (H' i j) y := by
    intro i j
    have hd := (hdiff (d + i.1 + j.1) (by omega)).hasDerivAt
    rwa [← congrFun iteratedDeriv_succ y] at hd
  have hdet := hasDerivAt_det_row hH
  have hsum : (∑ i : Fin (m + 1), ((H y).updateRow i (H' i)).det) =
      (((Matrix.of fun i j : Fin (m + 2) ↦ iteratedDeriv (d + i.1 + j.1) f y).submatrix
        (Fin.last m).castSucc.succAbove (Fin.last (m + 1)).succAbove).det) := by
    rw [Fintype.sum_eq_single (Fin.last m)]
    · congr 1; ext a b
      by_cases ha : a = Fin.last m
      · subst ha
        have hle : (Fin.last m).castSucc ≤ (Fin.last m).castSucc := le_rfl
        simp only [Matrix.updateRow_self, Matrix.submatrix_apply, Matrix.of_apply, H',
          Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_last, Fin.val_succ, Fin.val_last,
          Fin.val_castSucc]
        congr 1; omega
      · have hlt : a.castSucc < (Fin.last m).castSucc :=
          Fin.castSucc_lt_castSucc_iff.mpr (lt_of_le_of_ne (Fin.le_last a) ha)
        simp [Matrix.updateRow_ne ha, H, Fin.succAbove_of_castSucc_lt _ _ hlt]
    · intro i hi
      have hilt : i.1 < m := lt_of_le_of_ne (Fin.le_last i) (by simpa [Fin.ext_iff] using hi)
      let i' : Fin (m + 1) := ⟨i.1 + 1, by omega⟩
      have hne : i ≠ i' := by simp [Fin.ext_iff, i']
      refine Matrix.det_zero_of_row_eq hne ?_
      ext j
      simp only [Matrix.updateRow_self, Matrix.updateRow_ne hne.symm, H, H', Matrix.of_apply, i']
      congr 1; omega
  rwa [hsum] at hdet

private lemma eventually_forall_le {α : Type*} {l : Filter α} {P : ℕ → α → Prop} :
    ∀ K : ℕ, (∀ k ≤ K, ∀ᶠ y in l, P k y) → ∀ᶠ y in l, ∀ k ≤ K, P k y
  | 0, h => by
    filter_upwards [h 0 le_rfl] with y hy k hk
    rcases Nat.eq_zero_of_le_zero hk with rfl
    exact hy
  | K + 1, h => by
    filter_upwards [eventually_forall_le K (fun k hk ↦ h k (by omega)), h (K + 1) le_rfl] with
      y hy1 hy2 k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hy2
    · exact hy1 k (by omega)

private lemma hankelDet_toda_of_eventually_differentiableAt {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] (d : ℕ) {r : ℕ} (hr : 1 ≤ r) {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ∀ k ≤ d + 2 * r + 1, ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (iteratedDeriv k f) y) :
    hankelDet d (r + 1) f x * hankelDet d (r - 1) f x =
      hankelDet d r f x * deriv (deriv (hankelDet d r f)) x -
        (deriv (hankelDet d r f) x) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hev_all : ∀ᶠ y in 𝓝 x, ∀ k ≤ d + 2 * m + 3,
      DifferentiableAt 𝕜 (iteratedDeriv k f) y :=
    eventually_forall_le (d + 2 * m + 3) fun k hk ↦ hf k (by omega)
  let M : 𝕜 → Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜 :=
    fun y ↦ Matrix.of fun i j ↦ iteratedDeriv (d + i.1 + j.1) f y
  let N : 𝕜 → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
    fun y ↦ (M y).submatrix (Fin.last m).castSucc.succAbove (Fin.last (m + 1)).succAbove
  have hx_diff : ∀ k ≤ d + 2 * m + 3, DifferentiableAt 𝕜 (iteratedDeriv k f) x :=
    hev_all.self_of_nhds
  have hderiv1_x : deriv (hankelDet d (m + 1) f) x = (N x).det :=
    (deriv_hankelDet_succ_at d m fun k hk ↦ hx_diff k (by omega)).deriv
  have hderiv1_ev : deriv (hankelDet d (m + 1) f) =ᶠ[𝓝 x] fun y ↦ (N y).det := by
    filter_upwards [hev_all] with y hy
    exact (deriv_hankelDet_succ_at d m fun k hk ↦ hy k (by omega)).deriv
  let N' : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
    Matrix.of fun i j ↦
      iteratedDeriv (d + ((Fin.last m).castSucc.succAbove i).1 + j.1 + 1) f x
  have hN : ∀ i j : Fin (m + 1), HasDerivAt (fun y ↦ N y i j) (N' i j) x := by
    intro i j
    have hi_le : ((Fin.last m).castSucc.succAbove i).1 ≤ m + 1 :=
      Nat.lt_succ_iff.mp ((Fin.last m).castSucc.succAbove i).2
    have hj_le : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
    have hd := (hx_diff (d + ((Fin.last m).castSucc.succAbove i).1 + j.1) (by omega)).hasDerivAt
    rw [← congrFun iteratedDeriv_succ x] at hd
    simpa [N, M, N', Fin.succAbove_last] using hd
  have hdetN := hasDerivAt_det_col hN
  have hsumN : (∑ j : Fin (m + 1), ((N x).updateCol j (fun i ↦ N' i j)).det) =
      ((M x).submatrix (Fin.last m).castSucc.succAbove
        (Fin.last m).castSucc.succAbove).det := by
    rw [Fintype.sum_eq_single (Fin.last m)]
    · congr 1; ext a b
      by_cases hb : b = Fin.last m
      · subst hb
        have hle : (Fin.last m).castSucc ≤ (Fin.last m).castSucc := le_rfl
        simp only [Matrix.updateCol_self, Matrix.submatrix_apply, Matrix.of_apply, N', M,
          Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ, Fin.val_last]
        congr 1
      · have hlt : b.castSucc < (Fin.last m).castSucc :=
          Fin.castSucc_lt_castSucc_iff.mpr (lt_of_le_of_ne (Fin.le_last b) hb)
        simp [Matrix.updateCol_ne hb, N, M, Fin.succAbove_of_castSucc_lt _ _ hlt]
    · intro j hj
      have hjlt : j.1 < m := lt_of_le_of_ne (Fin.le_last j) (Fin.ext_iff.not.mp hj)
      let j' : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
      have hne : j ≠ j' := Fin.ne_of_val_ne (by simp [j'])
      refine Matrix.det_zero_of_column_eq hne ?_
      intro i
      simp only [Matrix.updateCol_self, Matrix.updateCol_ne hne.symm, N, N', M,
        Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc, j']
      congr 1
  have hderiv2_x : deriv (deriv (hankelDet d (m + 1) f)) x =
      ((M x).submatrix (Fin.last m).castSucc.succAbove
        (Fin.last m).castSucc.succAbove).det := by
    rw [hderiv1_ev.deriv_eq, hdetN.deriv, hsumN]
  have hdj := det_leading_mul_det_eq (M x)
  have hlead : ((M x).submatrix (fun i : Fin m ↦ i.castSucc.castSucc)
      (fun i : Fin m ↦ i.castSucc.castSucc)).det = hankelDet d m f x := by
    congr 1
  have htop : ((M x).submatrix (Fin.last (m + 1)).succAbove
      (Fin.last (m + 1)).succAbove).det = hankelDet d (m + 1) f x := by
    congr 1; ext i j; simp [M]
  have hsymm : ((M x).submatrix (Fin.last (m + 1)).succAbove
      (Fin.last m).castSucc.succAbove).det = (N x).det := by
    rw [← Matrix.det_transpose]
    congr 1; ext i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, M, N, Matrix.of_apply]
    congr 1; omega
  rw [Nat.add_sub_cancel, hderiv1_x, hderiv2_x]
  change (M x).det * hankelDet d m f x = _
  rw [mul_comm (M x).det, ← hlead, hdj, htop, hsymm]
  ring

private lemma contDiffOn_iteratedDeriv_nat {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {s : Set 𝕜} (hs : IsOpen s) :
    ∀ (k m : ℕ), ContDiffOn 𝕜 ((k + m : ℕ) : ℕ∞ω) f s →
      ContDiffOn 𝕜 (m : ℕ∞ω) (iteratedDeriv k f) s
  | 0, m, h => by simpa using h
  | k + 1, m, h => by
    rw [iteratedDeriv_succ]
    have ih := contDiffOn_iteratedDeriv_nat hs k (m + 1)
      (by rwa [show k + (m + 1) = k + 1 + m by omega])
    exact ih.deriv_of_isOpen hs (by norm_cast)

/-- **Hankel–Wronskian Darboux / Hirota–Toda identity.** For any `C^∞` function `f : 𝕜 → 𝕜` at `x`
and any offset `d : ℕ` and order `r ≥ 1`, the Hankel determinants `H_s(x) = hankelDet d s f x`
satisfy `H_{r + 1}(x) * H_{r - 1}(x) = H_r(x) * H_r''(x) - (H_r'(x)) ^ 2`. -/
theorem hankelDet_toda {𝕜 : Type*} [NontriviallyNormedField 𝕜] (d : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {f : 𝕜 → 𝕜} {x : 𝕜} (hf : ContDiffAt 𝕜 ∞ f x) :
    hankelDet d (r + 1) f x * hankelDet d (r - 1) f x =
      hankelDet d r f x * deriv (deriv (hankelDet d r f)) x -
        (deriv (hankelDet d r f) x) ^ 2 := by
  refine hankelDet_toda_of_eventually_differentiableAt d hr fun k _ ↦ ?_
  obtain ⟨u, hu_nhds, hu_cd⟩ := hf.contDiffOn (m := ((k + 1 : ℕ) : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨v, hv_sub, hv_open, hxv⟩ := mem_nhds_iff.mp hu_nhds
  have hv_iter : ContDiffOn 𝕜 (1 : ℕ∞ω) (iteratedDeriv k f) v := by
    simpa using contDiffOn_iteratedDeriv_nat hv_open k 1 (hu_cd.mono hv_sub)
  filter_upwards [hv_open.mem_nhds hxv] with y hy
  exact ((hv_iter y hy).contDiffAt (hv_open.mem_nhds hy)).differentiableAt one_ne_zero

/-- Complex Hankel determinant `τ_{n,m}(x) = det_{0 ≤ i, j < min(n, m)} φ_β^{(|n - m| + i + j)}(x)`.
-/
noncomputable def tauHankel (c β : ℂ) (n m : ℕ) (x : ℂ) : ℂ :=
  (Matrix.of fun i j : Fin (min n m) ↦
    iteratedDeriv (Nat.dist n m + i.1 + j.1) (phiBeta c β) x).det

/-- Unapplied unfolding identity for `tauHankel`. -/
theorem tauHankel_def (c β : ℂ) (n m : ℕ) :
    tauHankel c β n m = fun x ↦
      (Matrix.of fun i j : Fin (min n m) ↦
        iteratedDeriv (Nat.dist n m + i.1 + j.1) (phiBeta c β) x).det := by
  rfl

/-- Pointwise evaluation of `tauHankel`. -/
@[simp, grind =]
theorem tauHankel_apply (c β : ℂ) (n m : ℕ) (x : ℂ) :
    tauHankel c β n m x =
      (Matrix.of fun i j : Fin (min n m) ↦
        iteratedDeriv (Nat.dist n m + i.1 + j.1) (phiBeta c β) x).det := by
  rfl

/-- Identification of `tauHankel` with `hankelDet` applied to `phiBeta c β`. -/
theorem tauHankel_eq_hankelDet (c β : ℂ) (n m : ℕ) :
    tauHankel c β n m = hankelDet (Nat.dist n m) (min n m) (phiBeta c β) := by
  rfl

/-- Real Hankel determinant `τ_{n,m}(x)` built from iterated derivatives of `phiBetaReal c β`. -/
noncomputable def tauHankelReal (c β : ℝ) (n m : ℕ) (x : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin (min n m) ↦
    iteratedDeriv (Nat.dist n m + i.1 + j.1) (phiBetaReal c β) x).det

/-- Unapplied unfolding identity for `tauHankelReal`. -/
theorem tauHankelReal_def (c β : ℝ) (n m : ℕ) :
    tauHankelReal c β n m = fun x ↦
      (Matrix.of fun i j : Fin (min n m) ↦
        iteratedDeriv (Nat.dist n m + i.1 + j.1) (phiBetaReal c β) x).det := by
  rfl

/-- Pointwise evaluation of `tauHankelReal`. -/
@[simp, grind =]
theorem tauHankelReal_apply (c β : ℝ) (n m : ℕ) (x : ℝ) :
    tauHankelReal c β n m x =
      (Matrix.of fun i j : Fin (min n m) ↦
        iteratedDeriv (Nat.dist n m + i.1 + j.1) (phiBetaReal c β) x).det := by
  rfl

/-- Identification of `tauHankelReal` with `hankelDet` applied to `phiBetaReal c β`. -/
theorem tauHankelReal_eq_hankelDet (c β : ℝ) (n m : ℕ) :
    tauHankelReal c β n m = hankelDet (Nat.dist n m) (min n m) (phiBetaReal c β) := by
  rfl

/-- **Hirota–Toda equation for `tauHankel`.** Whenever `1 ≤ min n m`, `x ≠ 0`, and `x + c ≠ 0`,
`τ_{n+1,m+1}(x) τ_{n-1,m-1}(x) = τ_{n,m}(x) τ_{n,m}''(x) - (τ_{n,m}'(x))^2`. -/
theorem tauHankel_toda (c β : ℂ) {n m : ℕ} (hnm : 1 ≤ min n m) {x : ℂ}
    (hx : x ≠ 0) (hxc : x + c ≠ 0) :
    tauHankel c β (n + 1) (m + 1) x * tauHankel c β (n - 1) (m - 1) x =
      tauHankel c β n m x * deriv (deriv (tauHankel c β n m)) x -
        (deriv (tauHankel c β n m) x) ^ 2 := by
  have hd1 : Nat.dist (n + 1) (m + 1) = Nat.dist n m := Nat.dist_add_add_right n 1 m
  have hd2 : Nat.dist (n - 1) (m - 1) = Nat.dist n m := by
    have h := (Nat.dist_add_add_right (n - 1) 1 (m - 1)).symm
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
  have hm1 : min (n + 1) (m + 1) = min n m + 1 := by omega
  have hm2 : min (n - 1) (m - 1) = min n m - 1 := by omega
  have hsmooth : ContDiffAt ℂ ∞ (phiBeta c β) x := by
    rw [show phiBeta c β = fun w : ℂ ↦ c / w - β * (c / (w + c)) from rfl]
    exact (contDiffAt_const.div contDiffAt_id hx).sub
      (contDiffAt_const.mul (contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) hxc))
  simp only [tauHankel_eq_hankelDet, hd1, hd2, hm1, hm2]
  exact hankelDet_toda (Nat.dist n m) hnm hsmooth

/-- **Hirota–Toda equation for `tauHankelReal`.** Whenever `1 ≤ min n m`, `x ≠ 0`, and
`x + c ≠ 0`, the real Hankel determinant `tauHankelReal` satisfies the Hirota–Toda identity. -/
theorem tauHankelReal_toda (c β : ℝ) {n m : ℕ} (hnm : 1 ≤ min n m) {x : ℝ}
    (hx : x ≠ 0) (hxc : x + c ≠ 0) :
    tauHankelReal c β (n + 1) (m + 1) x * tauHankelReal c β (n - 1) (m - 1) x =
      tauHankelReal c β n m x * deriv (deriv (tauHankelReal c β n m)) x -
        (deriv (tauHankelReal c β n m) x) ^ 2 := by
  have hd1 : Nat.dist (n + 1) (m + 1) = Nat.dist n m := Nat.dist_add_add_right n 1 m
  have hd2 : Nat.dist (n - 1) (m - 1) = Nat.dist n m := by
    have h := (Nat.dist_add_add_right (n - 1) 1 (m - 1)).symm
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
  have hm1 : min (n + 1) (m + 1) = min n m + 1 := by omega
  have hm2 : min (n - 1) (m - 1) = min n m - 1 := by omega
  have hsmooth : ContDiffAt ℝ ∞ (phiBetaReal c β) x := by
    rw [phiBetaReal_def]
    exact (contDiffAt_const.div contDiffAt_id hx).sub
      (contDiffAt_const.mul (contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) hxc))
  simp only [tauHankelReal_eq_hankelDet, hd1, hd2, hm1, hm2]
  exact hankelDet_toda (Nat.dist n m) hnm hsmooth

/-! ### 3. Normalized homogeneous partition factor and column factorization -/

/-- Normalized homogeneous partition factor `Z_{nm}(x | B | Ĉ) / Z_{nm}^0(B | Ĉ)` over a field `K`,
defined as the `min(n, m) × min(n, m)` shifted-Pascal determinant weighted by
`(1 + x / c)^(d + i + j + 1) - β (x / c)^(d + i + j + 1)` where `d = |n - m|`. -/
def homogNormZ (K : Type*) [Field K] (c β : K) (n m : ℕ) (x : K) : K :=
  (Matrix.of fun i j : Fin (min n m) ↦
    ((Nat.dist n m + i.1 + j.1).choose i.1 : K) *
      ((1 + x / c) ^ (Nat.dist n m + i.1 + j.1 + 1) -
        β * (x / c) ^ (Nat.dist n m + i.1 + j.1 + 1))).det

/-- Unapplied unfolding identity for `homogNormZ`. -/
theorem homogNormZ_def (K : Type*) [Field K] (c β : K) (n m : ℕ) :
    homogNormZ K c β n m = fun x ↦
      (Matrix.of fun i j : Fin (min n m) ↦
        ((Nat.dist n m + i.1 + j.1).choose i.1 : K) *
          ((1 + x / c) ^ (Nat.dist n m + i.1 + j.1 + 1) -
            β * (x / c) ^ (Nat.dist n m + i.1 + j.1 + 1))).det := by
  rfl

/-- Pointwise evaluation of `homogNormZ`. -/
@[simp, grind =]
theorem homogNormZ_apply (K : Type*) [Field K] (c β : K) (n m : ℕ) (x : K) :
    homogNormZ K c β n m x =
      (Matrix.of fun i j : Fin (min n m) ↦
        ((Nat.dist n m + i.1 + j.1).choose i.1 : K) *
          ((1 + x / c) ^ (Nat.dist n m + i.1 + j.1 + 1) -
            β * (x / c) ^ (Nat.dist n m + i.1 + j.1 + 1))).det := by
  rfl

/-- Column-factored homogeneous matrix `(C_j(x))_{i, j}` over `K` with `(i, j)`-entry
`choose(d + i + j, i) * (1 - β * (x / (x + c)) ^ (d + i + j + 1))` where `d = |n - m|`. -/
def homogColMatrix (K : Type*) [Field K] (c β : K) (n m : ℕ) (x : K) :
    Matrix (Fin (min n m)) (Fin (min n m)) K :=
  Matrix.of fun i j : Fin (min n m) ↦
    ((Nat.dist n m + i.1 + j.1).choose i.1 : K) *
      (1 - β * (x / (x + c)) ^ (Nat.dist n m + i.1 + j.1 + 1))

/-- Unapplied unfolding identity for `homogColMatrix`. -/
theorem homogColMatrix_def (K : Type*) [Field K] (c β : K) (n m : ℕ) :
    homogColMatrix K c β n m = fun x ↦
      Matrix.of fun i j : Fin (min n m) ↦
        ((Nat.dist n m + i.1 + j.1).choose i.1 : K) *
          (1 - β * (x / (x + c)) ^ (Nat.dist n m + i.1 + j.1 + 1)) := by
  rfl

/-- Entrywise evaluation of `homogColMatrix`. -/
@[simp, grind =]
theorem homogColMatrix_apply (K : Type*) [Field K] (c β : K) (n m : ℕ) (x : K)
    (i j : Fin (min n m)) :
    homogColMatrix K c β n m x i j =
      ((Nat.dist n m + i.1 + j.1).choose i.1 : K) *
        (1 - β * (x / (x + c)) ^ (Nat.dist n m + i.1 + j.1 + 1)) := by
  rfl

private lemma sum_fin_row_col_exp (r d : ℕ) :
    (∑ i : Fin r, (d + i.1 + 1)) + (∑ j : Fin r, j.1) = r * (d + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

private lemma min_mul_dist_add_min (n m : ℕ) :
    min n m * (Nat.dist n m + min n m) = n * m := by
  rcases le_total n m with h | h
  · rw [min_eq_left h, Nat.dist_eq_sub_of_le h, Nat.sub_add_cancel h]
  · rw [min_eq_right h, Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.sub_add_cancel h, mul_comm]

/-- Column factorization `(1 + x / c) ^ (n * m) * det(homogColMatrix K c β n m x) = homogNormZ`
whenever `c ≠ 0` and `x + c ≠ 0`. -/
theorem pow_mul_det_homogColMatrix (K : Type*) [Field K] {c : K} (β : K) (n m : ℕ) {x : K}
    (hc : c ≠ 0) (hxc : x + c ≠ 0) :
    (1 + x / c) ^ (n * m) * (homogColMatrix K c β n m x).det =
      homogNormZ K c β n m x := by
  set u : K := 1 + x / c
  have hu_eq : u = (x + c) / c := by dsimp [u]; rw [one_add_div hc, add_comm]
  have hquot : (x / c) / u = x / (x + c) := by rw [hu_eq, div_div_div_cancel_right₀ hc]
  have hu_ne : u ≠ 0 := by rw [hu_eq]; exact div_ne_zero hxc hc
  let D₁ : Matrix (Fin (min n m)) (Fin (min n m)) K :=
    Matrix.diagonal fun i ↦ u ^ (Nat.dist n m + i.1 + 1)
  let D₂ : Matrix (Fin (min n m)) (Fin (min n m)) K :=
    Matrix.diagonal fun j ↦ u ^ j.1
  have hmat :
      (Matrix.of fun i j : Fin (min n m) ↦
        ((Nat.dist n m + i.1 + j.1).choose i.1 : K) *
          (u ^ (Nat.dist n m + i.1 + j.1 + 1) -
            β * (x / c) ^ (Nat.dist n m + i.1 + j.1 + 1))) =
      D₁ * homogColMatrix K c β n m x * D₂ := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, homogColMatrix_apply, ← hquot]
    set p := Nat.dist n m + i.1 + j.1 + 1
    have hp : u ^ (Nat.dist n m + i.1 + 1) * u ^ j.1 = u ^ p := by
      rw [← pow_add]; congr 1; omega
    have hup : u ^ p ≠ 0 := pow_ne_zero p hu_ne
    rw [div_pow (x / c) u p]
    have hsub : u ^ p - β * (x / c) ^ p = u ^ p * (1 - β * ((x / c) ^ p / u ^ p)) := by
      field_simp [hup]
    rw [hsub, ← hp]; ring
  rw [homogNormZ_apply, hmat, Matrix.det_mul, Matrix.det_mul]
  simp only [D₁, D₂, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  rw [mul_right_comm, ← pow_add, sum_fin_row_col_exp, min_mul_dist_add_min]

/-- At `x = 0`, `homogColMatrix` reduces to the shifted Pascal matrix `binomMatrixR`. -/
@[simp]
theorem homogColMatrix_zero (K : Type*) [Field K] (c β : K) (n m : ℕ) :
    homogColMatrix K c β n m 0 = binomMatrixR K (min n m) (Nat.dist n m) := by
  ext i j; simp [zero_pow (Nat.succ_ne_zero _)]

/-- At `x = 0`, the normalized homogeneous partition factor `homogNormZ` equals `1`. -/
theorem homogNormZ_zero (K : Type*) [Field K] (c β : K) (n m : ℕ) :
    homogNormZ K c β n m 0 = 1 := by
  have hmat :
      (Matrix.of fun i j : Fin (min n m) ↦
        ((Nat.dist n m + i.1 + j.1).choose i.1 : K) *
          ((1 + (0 : K) / c) ^ (Nat.dist n m + i.1 + j.1 + 1) -
            β * ((0 : K) / c) ^ (Nat.dist n m + i.1 + j.1 + 1))) =
      binomMatrixR K (min n m) (Nat.dist n m) := by
    ext i j; simp [zero_pow (Nat.succ_ne_zero _)]
  rw [homogNormZ_apply, hmat, det_binomMatrixR]

/-! ### 4. First and second derivatives of `homogNormZ` at `x = 0` (Appendix C.2) -/

private def colEntry {𝕜 : Type*} [NontriviallyNormedField 𝕜] (c β : 𝕜) (p : ℕ) (x : 𝕜) : 𝕜 :=
  1 - β * (x / (x + c)) ^ (p + 1)

private def colD1 {𝕜 : Type*} [Field 𝕜] (c β : 𝕜) (p : ℕ) : 𝕜 :=
  if p = 0 then -β / c else 0

private def colD2 {𝕜 : Type*} [Field 𝕜] (c β : 𝕜) (p : ℕ) : 𝕜 :=
  if p = 0 then 2 * β / c ^ 2 else if p = 1 then -2 * β / c ^ 2 else 0

private lemma colD1_of_ne_zero {𝕜 : Type*} [Field 𝕜] {c β : 𝕜} {p : ℕ} (hp : p ≠ 0) :
    colD1 c β p = 0 := by
  simp [colD1, hp]

private lemma colD2_of_gt_one {𝕜 : Type*} [Field 𝕜] {c β : 𝕜} {p : ℕ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    colD2 c β p = 0 := by
  simp [colD2, hp0, hp1]

private lemma hasDerivAt_div_add_const {𝕜 : Type*} [NontriviallyNormedField 𝕜] {c x : 𝕜}
    (hxc : x + c ≠ 0) :
    HasDerivAt (fun y : 𝕜 ↦ y / (y + c)) (c / (x + c) ^ 2) x := by
  have h := (hasDerivAt_id' x).div ((hasDerivAt_id' x).add_const c) hxc
  have hfun : ((fun y : 𝕜 ↦ y) / fun y : 𝕜 ↦ y + c) = fun y : 𝕜 ↦ y / (y + c) := rfl
  rw [hfun] at h
  convert h using 1
  ring

private lemma hasDerivAt_colEntry_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {c : 𝕜} (β : 𝕜) (p : ℕ) (hc : c ≠ 0) :
    HasDerivAt (colEntry c β p) (colD1 c β p) 0 := by
  have hquot : HasDerivAt (fun x : 𝕜 ↦ x / (x + c)) (1 / c) 0 := by
    convert hasDerivAt_div_add_const (x := (0 : 𝕜)) (by simpa using hc) using 1
    rw [zero_add]; field_simp [hc]
  have hce := ((hquot.pow (p + 1)).const_mul β).const_sub (1 : 𝕜)
  have heq : (fun x : 𝕜 ↦ 1 - β * ((fun y : 𝕜 ↦ y / (y + c)) ^ (p + 1)) x) = colEntry c β p := rfl
  rw [heq] at hce
  convert hce using 1
  rcases p with _ | p <;> simp [colD1, div_eq_mul_inv]

private lemma hasDerivAt_deriv_colEntry_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {c : 𝕜} (β : 𝕜) (p : ℕ) (hc : c ≠ 0) :
    HasDerivAt (deriv (colEntry c β p)) (colD2 c β p) 0 := by
  have hnhds : ∀ᶠ x in 𝓝 (0 : 𝕜), x + c ≠ 0 :=
    (continuousAt_id.add continuousAt_const).eventually_ne (by simpa using hc)
  have hderiv_ev : deriv (colEntry c β p) =ᶠ[𝓝 0]
      fun x : 𝕜 ↦ -β * ((p + 1 : ℕ) : 𝕜) * c * x ^ p / (x + c) ^ (p + 2) := by
    filter_upwards [hnhds] with x hxc
    have hp := ((((hasDerivAt_div_add_const hxc).pow (p + 1)).const_mul β).const_sub (1 : 𝕜)).deriv
    change deriv (colEntry c β p) x = _ at hp
    rw [hp, Nat.add_sub_cancel, div_pow]
    field_simp [hxc]; ring
  rw [hderiv_ev.hasDerivAt_iff]
  have hnum : HasDerivAt (fun x : 𝕜 ↦ -β * ((p + 1 : ℕ) : 𝕜) * c * x ^ p)
      (if p = 0 then 0 else if p = 1 then -2 * β * c else 0) 0 := by
    rcases p with _ | _ | p
    · simpa using hasDerivAt_const (0 : 𝕜) (-β * ((0 + 1 : ℕ) : 𝕜) * c)
    · convert (hasDerivAt_id' (0 : 𝕜)).const_mul (-β * ((1 + 1 : ℕ) : 𝕜) * c) using 1
      · ext x; simp
      · push_cast; ring
    · convert (hasDerivAt_pow (p + 2) (0 : 𝕜)).const_mul
        (-β * ((p + 2 + 1 : ℕ) : 𝕜) * c) using 1
      simp [zero_pow (Nat.succ_ne_zero p)]
  have hden : HasDerivAt (fun x : 𝕜 ↦ (x + c) ^ (p + 2))
      (((p + 2 : ℕ) : 𝕜) * c ^ (p + 1)) 0 := by
    have h := ((hasDerivAt_id' (0 : 𝕜)).add_const c).pow (p + 2)
    have hfun : ((fun x : 𝕜 ↦ x + c) ^ (p + 2)) = fun x : 𝕜 ↦ (x + c) ^ (p + 2) := rfl
    rw [hfun] at h
    convert h using 1; simp
  have hden0 : ((0 : 𝕜) + c) ^ (p + 2) ≠ 0 := by simpa using pow_ne_zero (p + 2) hc
  have hdiv := hnum.div hden hden0
  have hdiv_fun : ((fun x : 𝕜 ↦ -β * ((p + 1 : ℕ) : 𝕜) * c * x ^ p) /
      fun x : 𝕜 ↦ (x + c) ^ (p + 2)) =
      fun x : 𝕜 ↦ -β * ((p + 1 : ℕ) : 𝕜) * c * x ^ p / (x + c) ^ (p + 2) := rfl
  rw [hdiv_fun] at hdiv
  convert hdiv using 1
  rcases p with _ | _ | p
  · simp only [colD2, ↓reduceIte, zero_add]
    push_cast; field_simp [hc]; ring
  · simp only [colD2, Nat.one_ne_zero, ↓reduceIte, zero_add]
    push_cast; field_simp [hc]; ring
  · simp [colD2, zero_pow (Nat.succ_ne_zero (p + 1))]

private lemma hasDerivAt_det_homogColMatrix_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {c : 𝕜} (β : 𝕜) (n m : ℕ) (hc : c ≠ 0) :
    HasDerivAt (fun x ↦ (homogColMatrix 𝕜 c β n m x).det)
      (if Nat.dist n m = 0 then -β * ((min n m : ℕ) : 𝕜) / c else 0) 0 := by
  rcases eq_or_ne (min n m) 0 with hr0 | hr
  · have hconst : (fun x : 𝕜 ↦ (homogColMatrix 𝕜 c β n m x).det) = fun _ ↦ 1 := by
      ext x
      let e : Fin 0 ≃ Fin (min n m) := (finCongr hr0).symm
      rw [← Matrix.det_submatrix_equiv_self e (homogColMatrix 𝕜 c β n m x)]
      simp
    rw [hconst, hr0]
    simpa using hasDerivAt_const (0 : 𝕜) (1 : 𝕜)
  · obtain ⟨m', hm'⟩ : ∃ m', min n m = m' + 1 := ⟨min n m - 1, by omega⟩
    let d := Nat.dist n m
    let A : 𝕜 → Matrix (Fin (m' + 1)) (Fin (m' + 1)) 𝕜 := fun x ↦
      Matrix.of fun i j ↦ ((d + i.1 + j.1).choose i.1 : 𝕜) * colEntry c β (d + i.1 + j.1) x
    have hA_eq : (fun x ↦ (homogColMatrix 𝕜 c β n m x).det) = fun x ↦ (A x).det := by
      ext x
      let e : Fin (min n m) ≃ Fin (m' + 1) := finCongr hm'
      rw [← Matrix.det_submatrix_equiv_self e (A x)]
      congr 1
    rw [hA_eq, hm']
    let A' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) 𝕜 :=
      Matrix.of fun i j ↦ ((d + i.1 + j.1).choose i.1 : 𝕜) * colD1 c β (d + i.1 + j.1)
    have hA : ∀ i j : Fin (m' + 1), HasDerivAt (fun x ↦ A x i j) (A' i j) 0 :=
      fun i j ↦ (hasDerivAt_colEntry_zero β (d + i.1 + j.1) hc).const_mul _
    have hA0 : A 0 = binomMatrixR 𝕜 (m' + 1) d := by
      ext i j; simp [A, colEntry, zero_pow (Nat.succ_ne_zero _)]
    convert hasDerivAt_det_col hA using 1
    rw [hA0]
    change (if d = 0 then -β * ((m' + 1 : ℕ) : 𝕜) / c else 0) = _
    split_ifs with hd0
    · rw [Fintype.sum_eq_single (0 : Fin (m' + 1))]
      · rw [hd0, det_updateCol_binomMatrixR, Fintype.sum_eq_single (0 : Fin (m' + 1))]
        · have h11 := binomMinorExt_zero_one_one (n := m' + 1) (by omega)
          simp only [Fin.val_zero, zero_add, pow_zero, one_mul, Nat.cast_zero, h11, A', hd0,
            Matrix.of_apply, Nat.choose_zero_right, Nat.cast_one, colD1, ↓reduceIte]
          push_cast; ring
        · intro k hk
          have hk0 : k.1 ≠ 0 := Fin.ext_iff.not.mp hk
          rw [show A' k 0 = ((d + k.1 + 0).choose k.1 : 𝕜) * colD1 c β (d + k.1 + 0) from rfl,
            colD1_of_ne_zero (by omega), mul_zero, mul_zero]
      · intro j hj
        have hj0 : j.1 ≠ 0 := Fin.ext_iff.not.mp hj
        refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
        rw [Matrix.updateCol_self,
          show A' i j = ((d + i.1 + j.1).choose i.1 : 𝕜) * colD1 c β (d + i.1 + j.1) from rfl,
          colD1_of_ne_zero (by omega), mul_zero]
    · symm
      refine Finset.sum_eq_zero fun j _ ↦ Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
      rw [Matrix.updateCol_self,
        show A' i j = ((d + i.1 + j.1).choose i.1 : 𝕜) * colD1 c β (d + i.1 + j.1) from rfl,
        colD1_of_ne_zero (by omega), mul_zero]

private lemma hasDerivAt_deriv_det_homogColMatrix_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {c : 𝕜} (β : 𝕜) (n m : ℕ) (hc : c ≠ 0) :
    HasDerivAt (deriv fun x ↦ (homogColMatrix 𝕜 c β n m x).det)
      (if Nat.dist n m = 0 then 2 * β * ((min n m : ℕ) : 𝕜) ^ 2 / c ^ 2
       else if Nat.dist n m = 1 then -β * (n * m : 𝕜) / c ^ 2
       else 0) 0 := by
  rcases eq_or_ne (min n m) 0 with hr0 | hr
  · have hconst : (fun x : 𝕜 ↦ (homogColMatrix 𝕜 c β n m x).det) = fun _ ↦ 1 := by
      ext x
      let e : Fin 0 ≃ Fin (min n m) := (finCongr hr0).symm
      rw [← Matrix.det_submatrix_equiv_self e (homogColMatrix 𝕜 c β n m x)]; simp
    have hnm0 : n * m = 0 := by rw [← min_mul_dist_add_min n m, hr0, zero_mul]
    have hnm_cast : (n * m : 𝕜) = 0 := by exact_mod_cast hnm0
    rw [hconst, deriv_const', hr0, hnm_cast]
    split_ifs <;> simpa using hasDerivAt_const (0 : 𝕜) (0 : 𝕜)
  · rcases eq_or_ne (min n m) 1 with hr1 | hr2
    · let d := Nat.dist n m
      have h1 : (fun x : 𝕜 ↦ (homogColMatrix 𝕜 c β n m x).det) = colEntry c β d := by
        ext x
        let e : Fin 1 ≃ Fin (min n m) := (finCongr hr1).symm
        rw [← Matrix.det_submatrix_equiv_self e (homogColMatrix 𝕜 c β n m x), Matrix.det_fin_one]
        have he0 : (e 0).1 = 0 := by simp [e]
        simp [colEntry, d, he0]
      rw [h1, hr1]
      convert hasDerivAt_deriv_colEntry_zero β d hc using 1
      change (if d = 0 then 2 * β * ((1 : ℕ) : 𝕜) ^ 2 / c ^ 2
        else if d = 1 then -β * (n * m : 𝕜) / c ^ 2 else 0) = colD2 c β d
      by_cases hd0 : d = 0
      · simp [colD2, hd0]
      · by_cases hd1 : d = 1
        · have hnm2 : n * m = 2 := by
            rw [← min_mul_dist_add_min n m, hr1]; change 1 * (d + 1) = 2; rw [hd1]
          have hnm_cast : (n * m : 𝕜) = 2 := by exact_mod_cast hnm2
          simp [colD2, hd1, hnm_cast]; ring
        · simp [colD2, hd0, hd1]
    · obtain ⟨m', hm'⟩ : ∃ m', min n m = m' + 2 := ⟨min n m - 2, by omega⟩
      let d := Nat.dist n m
      let A : 𝕜 → Matrix (Fin (m' + 2)) (Fin (m' + 2)) 𝕜 := fun x ↦
        Matrix.of fun i j ↦ ((d + i.1 + j.1).choose i.1 : 𝕜) * colEntry c β (d + i.1 + j.1) x
      have hA_eq : (fun x ↦ (homogColMatrix 𝕜 c β n m x).det) = fun x ↦ (A x).det := by
        ext x
        let e : Fin (min n m) ≃ Fin (m' + 2) := finCongr hm'
        rw [← Matrix.det_submatrix_equiv_self e (A x)]
        congr 1
      have hnhds : ∀ᶠ x in 𝓝 (0 : 𝕜), x + c ≠ 0 :=
        (continuousAt_id.add continuousAt_const).eventually_ne (by simpa using hc)
      have hderiv_ev : (deriv fun x ↦ (A x).det) =ᶠ[𝓝 0]
          fun x ↦ ∑ j : Fin (m' + 2),
            ((A x).updateCol j (fun i ↦ deriv (fun y ↦ A y i j) x)).det := by
        filter_upwards [hnhds] with x hxc
        have hdiff : ∀ i j : Fin (m' + 2),
            HasDerivAt (fun y ↦ A y i j) (deriv (fun y ↦ A y i j) x) x := fun i j ↦
          (((((hasDerivAt_div_add_const hxc).pow (d + i.1 + j.1 + 1)).const_mul β).const_sub
            (1 : 𝕜)).const_mul _).differentiableAt.hasDerivAt
        exact (hasDerivAt_det_col hdiff).deriv
      rw [hA_eq, hderiv_ev.hasDerivAt_iff]
      let A' : Matrix (Fin (m' + 2)) (Fin (m' + 2)) 𝕜 :=
        Matrix.of fun i j ↦ ((d + i.1 + j.1).choose i.1 : 𝕜) * colD1 c β (d + i.1 + j.1)
      let A'' : Matrix (Fin (m' + 2)) (Fin (m' + 2)) 𝕜 :=
        Matrix.of fun i j ↦ ((d + i.1 + j.1).choose i.1 : 𝕜) * colD2 c β (d + i.1 + j.1)
      have hA_d1 : ∀ i j : Fin (m' + 2), HasDerivAt (fun y ↦ A y i j) (A' i j) 0 :=
        fun i j ↦ (hasDerivAt_colEntry_zero β (d + i.1 + j.1) hc).const_mul _
      have hA_d2 : ∀ i j : Fin (m' + 2),
          HasDerivAt (fun x ↦ deriv (fun y ↦ A y i j) x) (A'' i j) 0 := by
        intro i j
        have hconst : (fun x ↦ deriv (fun y ↦ A y i j) x) =
            fun x ↦ ((d + i.1 + j.1).choose i.1 : 𝕜) * deriv (colEntry c β (d + i.1 + j.1)) x :=
          deriv_const_mul_field' _
        rw [hconst]
        exact (hasDerivAt_deriv_colEntry_zero β (d + i.1 + j.1) hc).const_mul _
      have hcol_sum : ∀ j : Fin (m' + 2),
          HasDerivAt (fun x ↦ ((A x).updateCol j (fun i ↦ deriv (fun y ↦ A y i j) x)).det)
            (((binomMatrixR 𝕜 (m' + 2) d).updateCol j (fun i ↦ A'' i j)).det) 0 := by
        intro j
        let B : 𝕜 → Matrix (Fin (m' + 2)) (Fin (m' + 2)) 𝕜 :=
          fun x ↦ (A x).updateCol j (fun i ↦ deriv (fun y ↦ A y i j) x)
        let B' : Matrix (Fin (m' + 2)) (Fin (m' + 2)) 𝕜 :=
          A'.updateCol j (fun i ↦ A'' i j)
        have hB : ∀ i k : Fin (m' + 2), HasDerivAt (fun x ↦ B x i k) (B' i k) 0 := by
          intro i k
          by_cases hkj : k = j
          · subst hkj; simpa [B, B'] using hA_d2 i k
          · simpa [B, B', hkj] using hA_d1 i k
        have hB0 : B 0 = (binomMatrixR 𝕜 (m' + 2) d).updateCol j (fun i ↦ A' i j) := by
          ext i k
          by_cases hkj : k = j
          · subst hkj; simp [B, (hA_d1 i k).deriv]
          · simp [B, hkj, A, colEntry, zero_pow (Nat.succ_ne_zero _)]
        convert hasDerivAt_det_col hB using 1
        rw [hB0, Fintype.sum_eq_single j]
        · simp [B']
        · intro k hkj
          by_cases hk0 : d = 0 ∧ k = 0
          · rcases hk0 with ⟨hd0, rfl⟩
            have hj0 : j.1 ≠ 0 := Fin.ext_iff.not.mp hkj.symm
            refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
            rw [Matrix.updateCol_ne hkj.symm, Matrix.updateCol_self,
              show A' i j = ((d + i.1 + j.1).choose i.1 : 𝕜) * colD1 c β (d + i.1 + j.1) from rfl,
              colD1_of_ne_zero (by omega), mul_zero]
          · refine Matrix.det_eq_zero_of_column_eq_zero k fun i ↦ ?_
            have hne0 : d + i.1 + k.1 ≠ 0 := by
              intro h0
              have hk_val : k.1 = 0 := by omega
              exact hk0 ⟨by omega, Fin.ext hk_val⟩
            rw [Matrix.updateCol_self,
              show B' i k = A'.updateCol j (fun r ↦ A'' r j) i k from rfl,
              Matrix.updateCol_ne hkj,
              show A' i k = ((d + i.1 + k.1).choose i.1 : 𝕜) * colD1 c β (d + i.1 + k.1) from rfl,
              colD1_of_ne_zero hne0, mul_zero]
      have htot := HasDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (m' + 2)))) ↦
        hcol_sum j
      have htot_eq :
          (fun x ↦ ∑ j ∈ (Finset.univ : Finset (Fin (m' + 2))),
            ((A x).updateCol j (fun i ↦ deriv (fun y ↦ A y i j) x)).det) =
          (∑ j ∈ (Finset.univ : Finset (Fin (m' + 2))),
            fun x ↦ ((A x).updateCol j (fun i ↦ deriv (fun y ↦ A y i j) x)).det) := by
        ext x; simp
      rw [htot_eq]
      convert htot using 1
      rw [hm']
      change (if d = 0 then 2 * β * ((m' + 2 : ℕ) : 𝕜) ^ 2 / c ^ 2
        else if d = 1 then -β * (n * m : 𝕜) / c ^ 2 else 0) =
          ∑ j : Fin (m' + 2), ((binomMatrixR 𝕜 (m' + 2) d).updateCol j (fun i ↦ A'' i j)).det
      have h01_ne : (0 : Fin (m' + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
      by_cases hd0 : d = 0
      · simp only [hd0, ↓reduceIte]
        have hsplit : (∑ j : Fin (m' + 2),
            ((binomMatrixR 𝕜 (m' + 2) 0).updateCol j (fun i ↦ A'' i j)).det) =
            ((binomMatrixR 𝕜 (m' + 2) 0).updateCol 0 (fun i ↦ A'' i 0)).det +
              ((binomMatrixR 𝕜 (m' + 2) 0).updateCol 1 (fun i ↦ A'' i 1)).det := by
          have hpair : ({0, 1} : Finset (Fin (m' + 2))) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hpair, Finset.sum_pair h01_ne]
          intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hj0 : j.1 ≠ 0 := Fin.ext_iff.not.mp hj.1
          have hj1 : j.1 ≠ 1 := Fin.ext_iff.not.mp hj.2
          refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
          rw [Matrix.updateCol_self,
            show A'' i j = ((d + i.1 + j.1).choose i.1 : 𝕜) * colD2 c β (d + i.1 + j.1) from rfl,
            colD2_of_gt_one (by omega) (by omega), mul_zero]
        have hc0 : ((binomMatrixR 𝕜 (m' + 2) 0).updateCol 0 (fun i ↦ A'' i 0)).det =
            (2 * β / c ^ 2) * (((m' + 2 : ℕ) : 𝕜) +
              ((m' + 2 : ℕ) : 𝕜) * (((m' + 2 : ℕ) : 𝕜) - 1) / 2) := by
          rw [det_updateCol_binomMatrixR]
          have hpair : ({0, 1} : Finset (Fin (m' + 2))) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hpair, Finset.sum_pair h01_ne]
          · have h11 := binomMinorExt_zero_one_one (n := m' + 2) (by omega)
            have h21 := congr_arg (Rat.cast (K := 𝕜))
              (binomMinorExt_zero_two_one_rat (n := m' + 2) (by omega))
            simp only [Rat.cast_intCast, Rat.cast_div, Rat.cast_mul, Rat.cast_sub,
              Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] at h21
            simp only [Fin.val_zero, Fin.val_one, add_zero, zero_add, pow_zero, pow_one,
              Nat.cast_zero, h11, Int.cast_natCast, h21, A'', hd0, Matrix.of_apply,
              Nat.choose_self, Nat.cast_one, colD2, ↓reduceIte, Nat.one_ne_zero]
            ring
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have hk0 : k.1 ≠ 0 := Fin.ext_iff.not.mp hk.1
            have hk1 : k.1 ≠ 1 := Fin.ext_iff.not.mp hk.2
            have ha : A'' k 0 = 0 := by
              rw [show A'' k 0 =
                ((d + k.1 + (0 : Fin (m' + 2)).1).choose k.1 : 𝕜) *
                  colD2 c β (d + k.1 + (0 : Fin (m' + 2)).1) from rfl]
              simp only [Fin.val_zero, add_zero]
              rw [colD2_of_gt_one (by omega) (by omega), mul_zero]
            rw [ha, mul_zero]
        have hc1 : ((binomMatrixR 𝕜 (m' + 2) 0).updateCol 1 (fun i ↦ A'' i 1)).det =
            (2 * β / c ^ 2) * (((m' + 2 : ℕ) : 𝕜) * (((m' + 2 : ℕ) : 𝕜) - 1) / 2) := by
          rw [det_updateCol_binomMatrixR, Fintype.sum_eq_single (0 : Fin (m' + 2))]
          · have h12 : (binomMinorExt (m' + 2) 0 1 2 : 𝕜) =
                ((m' + 2 : ℕ) : 𝕜) * (((m' + 2 : ℕ) : 𝕜) - 1) / 2 := by
              rw [binomMinorExt_zero_one_two (by omega), ← binomMinorExt_zero_two_one (by omega)]
              have h := congr_arg (Rat.cast (K := 𝕜))
                (binomMinorExt_zero_two_one_rat (n := m' + 2) (by omega))
              simpa using h
            simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, Nat.cast_one,
              show (1 + 1 : ℤ) = 2 by norm_num, h12, A'', hd0, Matrix.of_apply,
              Nat.choose_zero_right, colD2, ↓reduceIte, Nat.one_ne_zero]
            ring
          · intro k hk
            have hk0 : k.1 ≠ 0 := Fin.ext_iff.not.mp hk
            have ha : A'' k 1 = 0 := by
              rw [show A'' k 1 =
                ((d + k.1 + (1 : Fin (m' + 2)).1).choose k.1 : 𝕜) *
                  colD2 c β (d + k.1 + (1 : Fin (m' + 2)).1) from rfl]
              simp only [Fin.val_one]
              rw [colD2_of_gt_one (by omega) (by omega), mul_zero]
            rw [ha, mul_zero]
        rw [hsplit, hc0, hc1]
        push_cast; ring
      · by_cases hd1 : d = 1
        · simp only [hd1, Nat.one_ne_zero, ↓reduceIte]
          rw [Fintype.sum_eq_single (0 : Fin (m' + 2))]
          · rw [det_updateCol_binomMatrixR, Fintype.sum_eq_single (0 : Fin (m' + 2))]
            · have h111 : (binomMinorExt (m' + 2) 1 1 1 : 𝕜) =
                  ((m' + 2 : ℕ) : 𝕜) * (((m' + 2 : ℕ) : 𝕜) + 1) / 2 := by
                have h := congr_arg (Rat.cast (K := 𝕜))
                  (binomMinorExt_one_one_one_rat (n := m' + 2) (by omega))
                simpa using h
              have hnat : n * m = (m' + 2) * (m' + 3) := by
                rw [← min_mul_dist_add_min n m, hm']
                change (m' + 2) * (d + (m' + 2)) = _
                rw [hd1, Nat.add_comm 1 (m' + 2)]
              have hnm_eq : (n * m : 𝕜) = ((m' + 2 : ℕ) : 𝕜) * (((m' + 2 : ℕ) : 𝕜) + 1) := by
                have hc_nat : ((n * m : ℕ) : 𝕜) = (((m' + 2) * (m' + 3) : ℕ) : 𝕜) :=
                  congrArg Nat.cast hnat
                push_cast at hc_nat ⊢
                rw [hc_nat]; ring
              rw [hnm_eq]
              simp only [Fin.val_zero, add_zero, zero_add, pow_zero, one_mul, Nat.cast_zero,
                h111, A'', hd1, Matrix.of_apply, Nat.choose_zero_right, Nat.cast_one, colD2,
                ↓reduceIte, Nat.one_ne_zero]
              ring
            · intro k hk
              have hk0 : k.1 ≠ 0 := Fin.ext_iff.not.mp hk
              have ha : A'' k 0 = 0 := by
                rw [show A'' k 0 =
                  ((d + k.1 + (0 : Fin (m' + 2)).1).choose k.1 : 𝕜) *
                    colD2 c β (d + k.1 + (0 : Fin (m' + 2)).1) from rfl]
                simp only [Fin.val_zero, add_zero]
                rw [colD2_of_gt_one (by omega) (by omega), mul_zero]
              rw [ha, mul_zero]
          · intro j hj
            have hj0 : j.1 ≠ 0 := Fin.ext_iff.not.mp hj
            refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
            rw [Matrix.updateCol_self,
              show A'' i j = ((d + i.1 + j.1).choose i.1 : 𝕜) * colD2 c β (d + i.1 + j.1) from rfl,
              colD2_of_gt_one (by omega) (by omega), mul_zero]
        · simp only [hd0, hd1, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
          rw [Matrix.updateCol_self,
            show A'' i j = ((d + i.1 + j.1).choose i.1 : 𝕜) * colD2 c β (d + i.1 + j.1) from rfl,
            colD2_of_gt_one (by omega) (by omega), mul_zero]

private lemma deriv_homogNormZ_zero_field {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {c : 𝕜} (β : 𝕜) (n m : ℕ) (hc : c ≠ 0) :
    deriv (homogNormZ 𝕜 c β n m) 0 =
      (n * m : 𝕜) / c + (if Nat.dist n m = 0 then -β * ((min n m : ℕ) : 𝕜) / c else 0) := by
  have hnhds : ∀ᶠ x in 𝓝 (0 : 𝕜), x + c ≠ 0 :=
    (continuousAt_id.add continuousAt_const).eventually_ne (by simpa using hc)
  have hev : homogNormZ 𝕜 c β n m =ᶠ[𝓝 0]
      fun x ↦ (1 + x / c) ^ (n * m) * (homogColMatrix 𝕜 c β n m x).det := by
    filter_upwards [hnhds] with x hxc
    exact (pow_mul_det_homogColMatrix 𝕜 β n m hc hxc).symm
  have hp : HasDerivAt (fun x : 𝕜 ↦ (1 + x / c) ^ (n * m)) ((n * m : 𝕜) / c) 0 := by
    have hlin : HasDerivAt (fun x : 𝕜 ↦ 1 + x / c) (1 / c) 0 := by
      simpa using ((hasDerivAt_id' (0 : 𝕜)).div_const c).const_add (1 : 𝕜)
    convert hlin.pow (n * m) using 1
    simp [div_eq_mul_inv]
  have hd := hasDerivAt_det_homogColMatrix_zero β n m hc
  have hdet0 : (homogColMatrix 𝕜 c β n m 0).det = 1 := by simp
  have hmul := hp.mul hd
  have hmul_eq : ((fun x : 𝕜 ↦ (1 + x / c) ^ (n * m)) *
      fun x : 𝕜 ↦ (homogColMatrix 𝕜 c β n m x).det) =
      fun x : 𝕜 ↦ (1 + x / c) ^ (n * m) * (homogColMatrix 𝕜 c β n m x).det := rfl
  rw [hmul_eq] at hmul
  rw [hev.deriv_eq, hmul.deriv, hdet0]
  simp

private lemma deriv_deriv_homogNormZ_zero_field {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {c : 𝕜} (β : 𝕜) (n m : ℕ) (hc : c ≠ 0) :
    deriv (deriv (homogNormZ 𝕜 c β n m)) 0 =
      (n * m : 𝕜) * ((n * m : 𝕜) - 1) / c ^ 2 +
        2 * ((n * m : 𝕜) / c) *
          (if Nat.dist n m = 0 then -β * ((min n m : ℕ) : 𝕜) / c else 0) +
        (if Nat.dist n m = 0 then 2 * β * ((min n m : ℕ) : 𝕜) ^ 2 / c ^ 2
         else if Nat.dist n m = 1 then -β * (n * m : 𝕜) / c ^ 2
         else 0) := by
  have hnhds : ∀ᶠ x in 𝓝 (0 : 𝕜), x + c ≠ 0 :=
    (continuousAt_id.add continuousAt_const).eventually_ne (by simpa using hc)
  let P : 𝕜 → 𝕜 := fun x ↦ (1 + x / c) ^ (n * m)
  let Q : 𝕜 → 𝕜 := fun x ↦ (homogColMatrix 𝕜 c β n m x).det
  have hev : homogNormZ 𝕜 c β n m =ᶠ[𝓝 0] P * Q := by
    filter_upwards [hnhds] with x hxc
    exact (pow_mul_det_homogColMatrix 𝕜 β n m hc hxc).symm
  have hderiv_ev : deriv (homogNormZ 𝕜 c β n m) =ᶠ[𝓝 0] deriv P * Q + P * deriv Q := by
    filter_upwards [hev.deriv, hnhds] with x hx hxc
    have hP : DifferentiableAt 𝕜 P x :=
      (differentiableAt_const (1 : 𝕜) |>.add (differentiableAt_id.div_const c)).pow (n * m)
    have hQ : DifferentiableAt 𝕜 Q x := by
      have hentry : ∀ i j : Fin (min n m),
          HasDerivAt (fun y ↦ homogColMatrix 𝕜 c β n m y i j)
            (deriv (fun y ↦ homogColMatrix 𝕜 c β n m y i j) x) x := fun i j ↦
        (((((hasDerivAt_div_add_const hxc).pow (Nat.dist n m + i.1 + j.1 + 1)).const_mul
          β).const_sub (1 : 𝕜)).const_mul _).differentiableAt.hasDerivAt
      exact (hasDerivAt_det_col hentry).differentiableAt
    rw [hx]
    exact (hP.hasDerivAt.mul hQ.hasDerivAt).deriv
  have hP1 : HasDerivAt P ((n * m : 𝕜) / c) 0 := by
    have hlin : HasDerivAt (fun x : 𝕜 ↦ 1 + x / c) (1 / c) 0 := by
      simpa using ((hasDerivAt_id' (0 : 𝕜)).div_const c).const_add (1 : 𝕜)
    convert hlin.pow (n * m) using 1
    simp [div_eq_mul_inv]
  have hP2 : HasDerivAt (deriv P) ((n * m : 𝕜) * ((n * m : 𝕜) - 1) / c ^ 2) 0 := by
    rcases eq_or_ne (n * m) 0 with h0 | hne
    · have hP_const : P = fun _ ↦ 1 := by ext x; simp [P, h0]
      have hnm_cast : (n * m : 𝕜) = 0 := by exact_mod_cast h0
      rw [hP_const, deriv_const', hnm_cast]
      simpa using hasDerivAt_const (0 : 𝕜) (0 : 𝕜)
    · obtain ⟨k, hk⟩ : ∃ k, n * m = k + 1 := ⟨n * m - 1, by omega⟩
      have hP' : deriv P = fun x ↦ (((k + 1 : ℕ) : 𝕜) / c) * (1 + x / c) ^ k := by
        ext x
        have hlin : HasDerivAt (fun y : 𝕜 ↦ 1 + y / c) (1 / c) x := by
          simpa using ((hasDerivAt_id' x).div_const c).const_add (1 : 𝕜)
        have hp := (hlin.pow (k + 1)).deriv
        change deriv (fun y : 𝕜 ↦ (1 + y / c) ^ (k + 1)) x = _ at hp
        simp only [P, hk, hp, Nat.add_sub_cancel]
        ring
      have hnm_cast : (n * m : 𝕜) = ((k + 1 : ℕ) : 𝕜) := by exact_mod_cast hk
      rw [hP', hnm_cast]
      have hlin0 : HasDerivAt (fun x : 𝕜 ↦ 1 + x / c) (1 / c) 0 := by
        simpa using ((hasDerivAt_id' (0 : 𝕜)).div_const c).const_add (1 : 𝕜)
      convert (hlin0.pow k).const_mul (((k + 1 : ℕ) : 𝕜) / c) using 1
      rcases k with _ | k
      · simp
      · simp only [zero_div, add_zero, one_pow, Nat.add_sub_cancel]
        push_cast; field_simp [hc]; ring
  have hQ0 : Q 0 = 1 := by simp [Q]
  have hP0 : P 0 = 1 := by simp [P]
  have hQ1 : HasDerivAt Q
      (if Nat.dist n m = 0 then -β * ((min n m : ℕ) : 𝕜) / c else 0) 0 :=
    hasDerivAt_det_homogColMatrix_zero β n m hc
  have hQ2 : HasDerivAt (deriv Q)
      (if Nat.dist n m = 0 then 2 * β * ((min n m : ℕ) : 𝕜) ^ 2 / c ^ 2
       else if Nat.dist n m = 1 then -β * (n * m : 𝕜) / c ^ 2
       else 0) 0 :=
    hasDerivAt_deriv_det_homogColMatrix_zero β n m hc
  have hcomb := (hP2.mul hQ1).add (hP1.mul hQ2)
  rw [hderiv_ev.deriv_eq, hcomb.deriv, hQ0, hP0, hP1.deriv, hQ1.deriv]
  ring

/-- First derivative at `x = 0` of `homogNormZ ℝ c β n m` when `1 < |n - m|` and `c ≠ 0`. -/
theorem deriv_homogNormZ_of_one_lt_dist {c : ℝ} (β : ℝ) {n m : ℕ} (hc : c ≠ 0)
    (hd : 1 < Nat.dist n m) :
    deriv (homogNormZ ℝ c β n m) 0 = (n * m : ℝ) / c := by
  have hd0 : Nat.dist n m ≠ 0 := by omega
  simp [deriv_homogNormZ_zero_field β n m hc, hd0]

/-- Second derivative at `x = 0` of `homogNormZ ℝ c β n m` when `1 < |n - m|` and `c ≠ 0`. -/
theorem deriv_deriv_homogNormZ_of_one_lt_dist {c : ℝ} (β : ℝ) {n m : ℕ} (hc : c ≠ 0)
    (hd : 1 < Nat.dist n m) :
    deriv (deriv (homogNormZ ℝ c β n m)) 0 =
      (n * m : ℝ) * ((n * m : ℝ) - 1) / c ^ 2 := by
  have hd0 : Nat.dist n m ≠ 0 := by omega
  have hd1 : Nat.dist n m ≠ 1 := by omega
  simp [deriv_deriv_homogNormZ_zero_field β n m hc, hd0, hd1]

/-- Second cumulant `Z''(0) - Z'(0)^2` of `homogNormZ ℝ c β n m` when `1 < |n - m|` and `c ≠ 0`. -/
theorem cumulant_homogNormZ_of_one_lt_dist {c : ℝ} (β : ℝ) {n m : ℕ} (hc : c ≠ 0)
    (hd : 1 < Nat.dist n m) :
    deriv (deriv (homogNormZ ℝ c β n m)) 0 - (deriv (homogNormZ ℝ c β n m) 0) ^ 2 =
      -(n * m : ℝ) / c ^ 2 := by
  rw [deriv_deriv_homogNormZ_of_one_lt_dist β hc hd, deriv_homogNormZ_of_one_lt_dist β hc hd]
  field_simp [hc]; ring

/-- First derivative at `x = 0` of `homogNormZ ℝ c β n m` when `|n - m| = 1` and `c ≠ 0`. -/
theorem deriv_homogNormZ_of_dist_eq_one {c : ℝ} (β : ℝ) {n m : ℕ} (hc : c ≠ 0)
    (hd : Nat.dist n m = 1) :
    deriv (homogNormZ ℝ c β n m) 0 = (n * m : ℝ) / c := by
  simp [deriv_homogNormZ_zero_field β n m hc, hd]

/-- Second derivative at `x = 0` of `homogNormZ ℝ c β n m` when `|n - m| = 1` and `c ≠ 0`. -/
theorem deriv_deriv_homogNormZ_of_dist_eq_one {c : ℝ} (β : ℝ) {n m : ℕ} (hc : c ≠ 0)
    (hd : Nat.dist n m = 1) :
    deriv (deriv (homogNormZ ℝ c β n m)) 0 =
      (n * m : ℝ) * ((n * m : ℝ) - 1) / c ^ 2 - β * (n * m : ℝ) / c ^ 2 := by
  simp only [deriv_deriv_homogNormZ_zero_field β n m hc, hd, Nat.one_ne_zero, ↓reduceIte]
  ring

/-- Second cumulant `Z''(0) - Z'(0)^2` of `homogNormZ ℝ c β n m` when `|n - m| = 1` and `c ≠ 0`. -/
theorem cumulant_homogNormZ_of_dist_eq_one {c : ℝ} (β : ℝ) {n m : ℕ} (hc : c ≠ 0)
    (hd : Nat.dist n m = 1) :
    deriv (deriv (homogNormZ ℝ c β n m)) 0 - (deriv (homogNormZ ℝ c β n m) 0) ^ 2 =
      -(n * m : ℝ) * (1 + β) / c ^ 2 := by
  rw [deriv_deriv_homogNormZ_of_dist_eq_one β hc hd, deriv_homogNormZ_of_dist_eq_one β hc hd]
  field_simp [hc]; ring

/-- First derivative at `x = 0` of the square-lattice factor `homogNormZ ℝ c β n n` (`d = 0`). -/
theorem deriv_homogNormZ_diag {c : ℝ} (β : ℝ) (n : ℕ) (hc : c ≠ 0) :
    deriv (homogNormZ ℝ c β n n) 0 = ((n : ℝ) ^ 2 - β * (n : ℝ)) / c := by
  simp only [deriv_homogNormZ_zero_field β n n hc, Nat.dist_self, min_self, ↓reduceIte]
  field_simp [hc]; ring

/-- Second derivative at `x = 0` of the square-lattice factor `homogNormZ ℝ c β n n` (`d = 0`). -/
theorem deriv_deriv_homogNormZ_diag {c : ℝ} (β : ℝ) (n : ℕ) (hc : c ≠ 0) :
    deriv (deriv (homogNormZ ℝ c β n n)) 0 =
      (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / c ^ 2 -
        2 * β * (n : ℝ) ^ 2 * ((n : ℝ) - 1) / c ^ 2 := by
  simp only [deriv_deriv_homogNormZ_zero_field β n n hc, Nat.dist_self, min_self, ↓reduceIte]
  field_simp [hc]; ring

/-- Second cumulant `Z''(0) - Z'(0)^2` of the square-lattice factor `homogNormZ ℝ c β n n`
(`d = 0`). -/
theorem cumulant_homogNormZ_diag {c : ℝ} (β : ℝ) (n : ℕ) (hc : c ≠ 0) :
    deriv (deriv (homogNormZ ℝ c β n n)) 0 - (deriv (homogNormZ ℝ c β n n) 0) ^ 2 =
      -(n : ℝ) ^ 2 * (β - 1) ^ 2 / c ^ 2 := by
  rw [deriv_deriv_homogNormZ_diag β n hc, deriv_homogNormZ_diag β n hc]
  field_simp [hc]; ring

/-! ### 5. Normalized diagonal `n → ∞` limit and Appendix C.2 slope counterexample -/

/-- Normalized square-lattice first derivative `Z'_{nn}(0) / n^2` converges to `1 / c` as `n → ∞`
for every `β : ℝ` and `c ≠ 0`. -/
theorem tendsto_deriv_homogNormZ_diag_div {c : ℝ} (β : ℝ) (hc : c ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ deriv (homogNormZ ℝ c β n n) 0 / (n : ℝ) ^ 2)
      Filter.atTop (𝓝 (1 / c)) := by
  have hev : (fun n : ℕ ↦ deriv (homogNormZ ℝ c β n n) 0 / (n : ℝ) ^ 2) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ 1 / c - (β / c) * (1 / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [deriv_homogNormZ_diag β n hc]
    field_simp [hc, hn0]
  rw [Filter.tendsto_congr' hev]
  simpa using tendsto_const_nhds.sub
    ((tendsto_const_div_atTop_nhds_zero_nat 1).const_mul (β / c))

/-- Normalized bulk free-energy slope `-Z'_{nn}(0) / n^2` converges to `-1 / c` as `n → ∞`. -/
theorem tendsto_neg_deriv_homogNormZ_diag_div {c : ℝ} (β : ℝ) (hc : c ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ deriv (homogNormZ ℝ c β n n) 0 / -((n : ℝ) ^ 2))
      Filter.atTop (𝓝 (-1 / c)) := by
  have h := (tendsto_deriv_homogNormZ_diag_div β hc).neg
  convert h using 1
  · ext n; rw [div_neg]
  · ring

/-- Concrete counterexample at physical weight `c = 2 > 0` and domain-wall twist `β = 1` showing
that `deriv (homogNormZ ℝ 2 1 n n) 0 / -(n ^ 2)` converges to `-1 / 2` and not to `-1 / 2 ^ 2`. -/
theorem deriv_homogNormZ_diag_slope_counterexample :
    (0 : ℝ) < 2 ∧
      Filter.Tendsto (fun n : ℕ ↦ deriv (homogNormZ ℝ 2 1 n n) 0 / -((n : ℝ) ^ 2))
        Filter.atTop (𝓝 (-1 / (2 : ℝ))) ∧
      (-1 / (2 : ℝ) ≠ -1 / (2 : ℝ) ^ 2) ∧
      ¬ Filter.Tendsto (fun n : ℕ ↦ deriv (homogNormZ ℝ 2 1 n n) 0 / -((n : ℝ) ^ 2))
        Filter.atTop (𝓝 (-1 / (2 : ℝ) ^ 2)) := by
  have hlim := tendsto_neg_deriv_homogNormZ_diag_div (c := 2) 1 (by norm_num)
  have hne : (-1 / (2 : ℝ)) ≠ -1 / (2 : ℝ) ^ 2 := by norm_num
  refine ⟨by norm_num, hlim, hne, fun hbad ↦ hne (tendsto_nhds_unique hlim hbad)⟩

end Papers.arxiv_2509_11797

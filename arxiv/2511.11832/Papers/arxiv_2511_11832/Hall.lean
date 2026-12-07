module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, Erez Nesharim, "Sums of
   Laurent series with bounded partial quotients", arXiv:2511.11832,
   https://arxiv.org/abs/2511.11832, DOI: https://doi.org/10.2140/cnt.2026.15.9. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11832.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hankel Polynomial Inspection and the Laurent-Series Hall Theorem

This module formalizes Section 3 of Gayfulin–Nesharim (`arXiv:2511.11832v2`):

1. **Multivariate Hankel polynomial inspection (`\ref{lem:inspection}`)**: `hankelMvPoly`,
   `hankelMinorRemainderMvPoly`, `hankelCharTwoRemainderMvPoly`, homogeneity of degree $h + 1$,
   the corner decomposition $D_{h+1} = x_{2h+1} D_h + P_h$, and the characteristic-$2$ off-corner
   decomposition $P_h = x_{2h}^2 D_{h-1} + Q_h$.
2. **Laurent-series Hall theorem (`\ref{hall_thm}`)**:
   - When $\mathbb{K} \not\cong \mathbb{F}_2$ (`IsEmpty (K ≃+* ZMod 2)`),
     $\mathcal{F}(1) + \mathcal{F}(1) = \mathbb{K}((t^{-1}))$.
   - When $\mathbb{K} \cong \mathbb{F}_2$ (`Nonempty (K ≃+* ZMod 2)`),
     $\mathcal{F}(1) + \mathcal{F}(1) \ne \mathbb{K}((t^{-1}))$ (witnessed by $t^{-1}$), whereas
     $\mathcal{F}(2) + \mathcal{F}(1) = \mathbb{K}((t^{-1}))$.

## Main declarations

- `Papers.arxiv_2511_11832.hankelMvPoly`,
  `Papers.arxiv_2511_11832.hankelMinorRemainderMvPoly`,
  `Papers.arxiv_2511_11832.hankelCharTwoRemainderMvPoly`
- `Papers.arxiv_2511_11832.hankel_inspection`,
  `Papers.arxiv_2511_11832.hankel_inspection_charTwo`
- `Papers.arxiv_2511_11832.hall_laurent_of_not_iso_zmodTwo`,
  `Papers.arxiv_2511_11832.tInv_not_mem_laurentFSet_one_add_self`,
  `Papers.arxiv_2511_11832.not_hall_laurent_one_zmodTwo`,
  `Papers.arxiv_2511_11832.hall_laurent_two_one_zmodTwo`,
  `Papers.arxiv_2511_11832.hall_laurent_of_not_iso_zmodTwo_witness`,
  `Papers.arxiv_2511_11832.hall_laurent_zmodTwo_witness`

## Source correspondence

In `shulga_analogue.tex` (`arXiv:2511.11832v2`, Section 3):

* `\label{lem:inspection}`: `hankelMvPoly`,
  `hankelMinorRemainderMvPoly`, `hankelCharTwoRemainderMvPoly`, `hankel_inspection`,
  `hankel_inspection_charTwo`.
* `\label{hall_thm}`:
  `hall_laurent_of_not_iso_zmodTwo`, `tInv_not_mem_laurentFSet_one_add_self`,
  `not_hall_laurent_one_zmodTwo`, `hall_laurent_two_one_zmodTwo`,
  `hall_laurent_of_not_iso_zmodTwo_witness`, `hall_laurent_zmodTwo_witness`.
-/

@[expose] public section

open HahnSeries LaurentSeries
open scoped LaurentSeries Pointwise Polynomial

namespace Papers.arxiv_2511_11832

section HankelInspection

variable (R : Type*) [CommRing R]

/-- The $h \times h$ Hankel determinant $D_h(x_1, \dots, x_{2h-1})$ as a multivariate polynomial
in $2h - 1$ variables (`D_0 = 1`). -/
noncomputable def hankelMvPoly (h : ℕ) : MvPolynomial (Fin (2 * h - 1)) R :=
  hankelDet
    (fun k ↦ if hk : 1 ≤ k ∧ k ≤ 2 * h - 1 then MvPolynomial.X ⟨k - 1, by omega⟩ else 0) h

/-- The remainder polynomial $P_h(x_1, \dots, x_{2h})$ obtained by setting $x_{2h+1} = 0$ in
$D_{h+1}(x_1, \dots, x_{2h+1})$. -/
noncomputable def hankelMinorRemainderMvPoly (h : ℕ) : MvPolynomial (Fin (2 * h)) R :=
  hankelMinorRemainder
    (fun k ↦ if hk : 1 ≤ k ∧ k ≤ 2 * h then MvPolynomial.X ⟨k - 1, by omega⟩ else 0) h

/-- The characteristic-$2$ remainder polynomial $Q_h(x_1, \dots, x_{2h-1})$ obtained by setting
$x_{2h} = x_{2h+1} = 0$ in $D_{h+1}(x_1, \dots, x_{2h+1})$. -/
noncomputable def hankelCharTwoRemainderMvPoly (h : ℕ) : MvPolynomial (Fin (2 * h - 1)) R :=
  hankelCharTwoRemainder
    (fun k ↦ if hk : 1 ≤ k ∧ k ≤ 2 * h - 1 then MvPolynomial.X ⟨k - 1, by omega⟩ else 0) h

private lemma isHomogeneous_hankelDet_of_degOne {σ : Type*} {n : ℕ}
    {x : ℕ → MvPolynomial σ R} (hx : ∀ k : ℕ, (x k).IsHomogeneous 1) :
    (hankelDet x n).IsHomogeneous n := by
  rw [hankelDet_def, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun τ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  change (MvPolynomial.C ((Equiv.Perm.sign τ : ℤ) : R) * _).IsHomogeneous n
  have hprod : (∏ i : Fin n, hankelMatrix x n (τ i) i).IsHomogeneous (∑ _ : Fin n, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ hx _
  have hmul := MvPolynomial.IsHomogeneous.mul
    (MvPolynomial.isHomogeneous_C (R := R) (σ := σ) ((Equiv.Perm.sign τ : ℤ) : R)) hprod
  simpa using hmul

private lemma rename_hankelDet {σ τ : Type*} (f : σ → τ) (x : ℕ → MvPolynomial σ R) (n : ℕ) :
    MvPolynomial.rename f (hankelDet x n) = hankelDet (fun k ↦ MvPolynomial.rename f (x k)) n := by
  simp only [hankelDet_def, Matrix.det_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
  rfl

/-- **Hankel determinant inspection (`\ref{lem:inspection}`, first part)**: for every $h \ge 1$,
$P_h(x_1, \dots, x_{2h})$ is homogeneous of degree $h + 1$ and satisfies
$D_{h+1}(x_1, \dots, x_{2h+1}) = x_{2h+1} D_h(x_1, \dots, x_{2h-1}) + P_h(x_1, \dots, x_{2h})$. -/
theorem hankel_inspection {h : ℕ} (hh : 1 ≤ h) :
    (hankelMinorRemainderMvPoly R h).IsHomogeneous (h + 1) ∧
      MvPolynomial.rename (finCongr (by omega : 2 * (h + 1) - 1 = 2 * h + 1))
          (hankelMvPoly R (h + 1)) =
        MvPolynomial.X (R := R) (Fin.last (2 * h)) *
            MvPolynomial.rename (Fin.castLE (by omega : 2 * h - 1 ≤ 2 * h + 1))
              (hankelMvPoly R h) +
          MvPolynomial.rename Fin.castSucc (hankelMinorRemainderMvPoly R h) := by
  constructor
  · refine isHomogeneous_hankelDet_of_degOne (R := R) (σ := Fin (2 * h)) fun k ↦ ?_
    simp only [Function.update_apply]
    split_ifs with h1 h2
    · exact MvPolynomial.isHomogeneous_zero _ R 1
    · exact MvPolynomial.isHomogeneous_X R _
    · exact MvPolynomial.isHomogeneous_zero _ R 1
  · let y : ℕ → MvPolynomial (Fin (2 * h + 1)) R := fun k ↦
      if hk : 1 ≤ k ∧ k ≤ 2 * h + 1 then MvPolynomial.X ⟨k - 1, by omega⟩ else 0
    have hLHS :
        MvPolynomial.rename (finCongr (by omega : 2 * (h + 1) - 1 = 2 * h + 1))
          (hankelMvPoly R (h + 1)) = hankelDet y (h + 1) := by
      rw [hankelMvPoly, rename_hankelDet]
      refine hankelDet_congr fun k hk1 hk2 ↦ ?_
      simp only [y]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · rfl
    have hD_h :
        MvPolynomial.rename (Fin.castLE (by omega : 2 * h - 1 ≤ 2 * h + 1))
          (hankelMvPoly R h) = hankelDet y h := by
      rw [hankelMvPoly, rename_hankelDet]
      refine hankelDet_congr fun k hk1 hk2 ↦ ?_
      simp only [y]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · rfl
    have hP_h :
        MvPolynomial.rename Fin.castSucc (hankelMinorRemainderMvPoly R h) =
          hankelMinorRemainder y h := by
      rw [hankelMinorRemainderMvPoly, hankelMinorRemainder_def, rename_hankelDet,
        hankelMinorRemainder_def]
      refine hankelDet_congr fun k hk1 hk2 ↦ ?_
      simp only [Function.update_apply, y]
      split_ifs with h0 h1 h2
      · rfl
      · simp
      · omega
      · omega
      · rfl
    have hy_last : y (2 * h + 1) = MvPolynomial.X (Fin.last (2 * h)) := by
      simp only [y, show 1 ≤ 2 * h + 1 ∧ 2 * h + 1 ≤ 2 * h + 1 by omega]
      rfl
    rw [hLHS, hD_h, hP_h, ← hy_last]
    exact hankelDet_succ_eq_add y h

/-- **Hankel determinant inspection in characteristic $2$ (`\ref{lem:inspection}`, second part)**:
when `CharP R 2` and $h \ge 1$, $Q_h(x_1, \dots, x_{2h-1})$ is homogeneous of degree $h + 1$ and
satisfies $P_h(x_1, \dots, x_{2h}) = x_{2h}^2 D_{h-1}(x_1, \dots, x_{2h-3}) +
Q_h(x_1, \dots, x_{2h-1})$. -/
theorem hankel_inspection_charTwo [CharP R 2] {h : ℕ} (hh : 1 ≤ h) :
    (hankelCharTwoRemainderMvPoly R h).IsHomogeneous (h + 1) ∧
      MvPolynomial.rename (finCongr (by omega : 2 * h = 2 * h - 1 + 1))
          (hankelMinorRemainderMvPoly R h) =
        MvPolynomial.X (R := R) (Fin.last (2 * h - 1)) ^ 2 *
            MvPolynomial.rename (Fin.castLE (by omega : 2 * (h - 1) - 1 ≤ 2 * h - 1 + 1))
              (hankelMvPoly R (h - 1)) +
          MvPolynomial.rename Fin.castSucc (hankelCharTwoRemainderMvPoly R h) := by
  constructor
  · refine isHomogeneous_hankelDet_of_degOne (R := R) (σ := Fin (2 * h - 1)) fun k ↦ ?_
    simp only [Function.update_apply]
    split_ifs with h1 h2 h3
    · exact MvPolynomial.isHomogeneous_zero _ R 1
    · exact MvPolynomial.isHomogeneous_zero _ R 1
    · exact MvPolynomial.isHomogeneous_X R _
    · exact MvPolynomial.isHomogeneous_zero _ R 1
  · let y : ℕ → MvPolynomial (Fin (2 * h - 1 + 1)) R := fun k ↦
      if hk : 1 ≤ k ∧ k ≤ 2 * h then MvPolynomial.X ⟨k - 1, by omega⟩ else 0
    have hP_h :
        MvPolynomial.rename (finCongr (by omega : 2 * h = 2 * h - 1 + 1))
          (hankelMinorRemainderMvPoly R h) = hankelMinorRemainder y h := by
      rw [hankelMinorRemainderMvPoly, hankelMinorRemainder_def, rename_hankelDet,
        hankelMinorRemainder_def]
      refine hankelDet_congr fun k hk1 hk2 ↦ ?_
      simp only [Function.update_apply, y]
      split_ifs with h0 h1
      · rfl
      · simp
      · omega
    have hD_hm1 :
        MvPolynomial.rename (Fin.castLE (by omega : 2 * (h - 1) - 1 ≤ 2 * h - 1 + 1))
          (hankelMvPoly R (h - 1)) = hankelDet y (h - 1) := by
      rw [hankelMvPoly, rename_hankelDet]
      refine hankelDet_congr fun k hk1 hk2 ↦ ?_
      simp only [y]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · rfl
    have hQ_h :
        MvPolynomial.rename Fin.castSucc (hankelCharTwoRemainderMvPoly R h) =
          hankelCharTwoRemainder y h := by
      rw [hankelCharTwoRemainderMvPoly, hankelCharTwoRemainder_def, rename_hankelDet,
        hankelCharTwoRemainder_def]
      refine hankelDet_congr fun k hk1 hk2 ↦ ?_
      simp only [Function.update_apply, y]
      split_ifs with h0 h1 h2 h3
      · rfl
      · rfl
      · simp
      · omega
      · omega
      · rfl
    have hy_2h : y (2 * h) = MvPolynomial.X (Fin.last (2 * h - 1)) := by
      simp only [y, show 1 ≤ 2 * h ∧ 2 * h ≤ 2 * h by omega]
      rfl
    rw [hP_h, hD_hm1, hQ_h, ← hy_2h]
    exact hankelMinorRemainder_eq_add_of_charTwo y hh

end HankelInspection

section HallLaurentTheorem

variable {K : Type*} [Field K]

private noncomputable def laurentOfCoeff (c : ℕ → K) : LaurentSeries K :=
  HahnSeries.ofSuppBddBelow (fun n : ℤ ↦ if 1 ≤ n then c n.toNat else 0)
    ⟨1, fun n hn ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
      exact hn.1⟩

private lemma coeff_laurentOfCoeff (c : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (laurentOfCoeff c).coeff (n : ℤ) = c n := by
  change (if 1 ≤ (n : ℤ) then c (n : ℤ).toNat else 0) = c n
  rw [ite_eq_left (by omega)]
  simp

private lemma laurentOfCoeff_add_eq_tailCutoffProj {α : LaurentSeries K} {b c : ℕ → K}
    (hbc : ∀ n : ℕ, 1 ≤ n → b n + c n = α.coeff (n : ℤ)) :
    laurentOfCoeff b + laurentOfCoeff c = tailCutoffProj K 1 α := by
  ext n
  rw [HahnSeries.coeff_add, coeff_tailCutoffProj]
  by_cases hn : 1 ≤ n
  · rw [ite_eq_left hn]
    have hpos : 1 ≤ n.toNat := by omega
    have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hb := coeff_laurentOfCoeff b hpos
    have hc := coeff_laurentOfCoeff c hpos
    rw [hcast] at hb hc
    rw [hb, hc, hbc n.toNat hpos, hcast]
  · rw [ite_eq_right hn]
    change (if 1 ≤ n then b n.toNat else 0) + (if 1 ≤ n then c n.toNat else 0) = 0
    simp [hn]

private lemma mem_laurentFSet_add_polyPartAtInf {β : LaurentSeries K} {k : ℕ}
    (hβ : β ∈ laurentFSet K k) (P : Polynomial K) :
    polyAtInf P + β ∈ laurentFSet K k := by
  have htail : tailCutoffProj K 1 (polyAtInf P + β) = tailCutoffProj K 1 β := by
    rw [map_add, tailCutoffProj_polyAtInf, zero_add]
  have hrem : ∀ n : ℕ, cfRem (polyAtInf P + β) n = cfRem β n :=
    cfRem_eq_of_eq_tailCutoffProj htail
  rw [mem_laurentFSet_iff] at hβ ⊢
  intro n hn1
  obtain ⟨hidx, hdeg⟩ := hβ n hn1
  refine ⟨?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [isCfIndex_succ_iff, hrem]
    exact hidx
  · rw [laurentPartialQuotDeg_eq_of_eq_tailCutoffProj htail hn1]
    exact hdeg

private lemma exists_third_ne_of_not_iso_zmodTwo (hK : IsEmpty (K ≃+* ZMod 2)) :
    ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
  classical
  by_contra hall
  push Not at hall
  have hchar : (1 : K) + 1 = 0 := by
    rcases eq_or_ne ((1 : K) + 1) 0 with h0 | hne
    · exact h0
    · exfalso
      have h1 : (1 : K) + 1 = 1 := hall ((1 : K) + 1) hne
      exact one_ne_zero (by linear_combination h1)
  have hK2 : ∀ x : K, x = 0 ∨ x = 1 := fun x ↦ by
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (hall x hx)
  let toK : ZMod 2 → K := fun z ↦ if z = 0 then 0 else 1
  let ofK : K → ZMod 2 := fun x ↦ if x = 0 then 0 else 1
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    match z with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  have htoK_add : ∀ a b : ZMod 2, toK (a + b) = toK a + toK b := by
    intro a b
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
    · simp [toK]
    · simp [toK]
    · simp [toK]
    · have h2 : (1 : ZMod 2) + 1 = 0 := rfl
      simp [toK, h2, hchar]
  have htoK_mul : ∀ a b : ZMod 2, toK (a * b) = toK a * toK b := by
    intro a b
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> simp [toK]
  refine hK.false
    { toFun := ofK
      invFun := toK
      left_inv := fun x ↦ by
        rcases hK2 x with rfl | rfl <;> simp [ofK, toK]
      right_inv := fun z ↦ by
        rcases hz2 z with rfl | rfl <;> simp [ofK, toK]
      map_mul' := fun x y ↦ by
        rcases hK2 x with rfl | rfl <;> rcases hK2 y with rfl | rfl <;> simp [ofK]
      map_add' := fun x y ↦ by
        rcases hK2 x with rfl | rfl <;> rcases hK2 y with rfl | rfl
        · simp [ofK]
        · simp [ofK]
        · simp [ofK]
        · have h2 : (1 : ZMod 2) + 1 = 0 := rfl
          simp [ofK, hchar, h2] }

private lemma exists_avoiding_two_of_not_iso_zmodTwo (hK : IsEmpty (K ≃+* ZMod 2)) (u v : K) :
    ∃ x : K, x ≠ u ∧ x ≠ v := by
  obtain ⟨c, hc0, hc1⟩ := exists_third_ne_of_not_iso_zmodTwo hK
  by_cases hu0 : u = 0
  · subst hu0
    by_cases hv1 : v = 1
    · subst hv1; exact ⟨c, hc0, hc1⟩
    · exact ⟨1, one_ne_zero, Ne.symm hv1⟩
  · by_cases hv0 : v = 0
    · subst hv0
      by_cases hu1 : u = 1
      · subst hu1; exact ⟨c, hc1, hc0⟩
      · exact ⟨1, Ne.symm hu1, one_ne_zero⟩
    · exact ⟨0, Ne.symm hu0, Ne.symm hv0⟩

/-- **Laurent-series Hall theorem (`\ref{hall_thm}`, first part)**: if $\mathbb{K} \not\cong
\mathbb{F}_2$, then $\mathcal{F}(1) + \mathcal{F}(1) = \mathbb{K}((t^{-1}))$. -/
theorem hall_laurent_of_not_iso_zmodTwo (hK : IsEmpty (K ≃+* ZMod 2)) :
    laurentFSet K 1 + laurentFSet K 1 = Set.univ := by
  ext α
  simp only [Set.mem_univ, iff_true, Set.mem_add]
  let a1 : K := α.coeff 1
  obtain ⟨β1, hβ1_ne0, hβ1_nea⟩ := exists_avoiding_two_of_not_iso_zmodTwo hK 0 a1
  let state0 : (ℕ → K) × (ℕ → K) := (Function.update 0 1 β1, Function.update 0 1 (a1 - β1))
  let seqAt : ℕ → (ℕ → K) × (ℕ → K) :=
    Nat.rec state0 fun n prev ↦
      let b2n : K := 0
      let c2n : K := α.coeff (2 * (n + 1) : ℤ) - b2n
      let u' : ℕ → K := Function.update prev.1 (2 * (n + 1)) b2n
      let v' : ℕ → K := Function.update prev.2 (2 * (n + 1)) c2n
      let forb1 : K := -hankelMinorRemainder u' (n + 1) / hankelDet u' (n + 1)
      let forb2 : K :=
        α.coeff (2 * (n + 1) + 1 : ℤ) +
          hankelMinorRemainder v' (n + 1) / hankelDet v' (n + 1)
      let b2n1 : K := Classical.choose (exists_avoiding_two_of_not_iso_zmodTwo hK forb1 forb2)
      let c2n1 : K := α.coeff (2 * (n + 1) + 1 : ℤ) - b2n1
      (Function.update u' (2 * (n + 1) + 1) b2n1, Function.update v' (2 * (n + 1) + 1) c2n1)
  have hprefix : ∀ (m n k : ℕ), 1 ≤ k → k ≤ 2 * m + 1 → m ≤ n →
      (seqAt n).1 k = (seqAt m).1 k ∧ (seqAt n).2 k = (seqAt m).2 k := by
    intro m n k hk1 hk2 hmn
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ r hmr ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hne1 : k ≠ 2 * (r + 1) + 1 := by omega
      have hne2 : k ≠ 2 * (r + 1) := by omega
      refine ⟨?_, ?_⟩
      · change Function.update (Function.update (seqAt r).1 _ _) _ _ k = _
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact ih1
      · change Function.update (Function.update (seqAt r).2 _ _) _ _ k = _
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact ih2
  have hinv : ∀ n : ℕ,
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * n + 1 → (seqAt n).1 k + (seqAt n).2 k = α.coeff (k : ℤ)) ∧
      (∀ h : ℕ, 1 ≤ h → h ≤ n + 1 → hankelDet (seqAt n).1 h ≠ 0 ∧ hankelDet (seqAt n).2 h ≠ 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k hk1 hk2 ↦ ?_, fun h hh1 hh2 ↦ ?_⟩
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        simp [seqAt, state0, a1]
      · have hh_eq : h = 1 := by omega
        subst hh_eq
        simp [seqAt, state0, hβ1_ne0, sub_ne_zero.mpr hβ1_nea.symm]
    | succ r ih =>
      obtain ⟨ih_sum, ih_det⟩ := ih
      let b2r : K := 0
      let c2r : K := α.coeff (2 * (r + 1) : ℤ) - b2r
      let u' : ℕ → K := Function.update (seqAt r).1 (2 * (r + 1)) b2r
      let v' : ℕ → K := Function.update (seqAt r).2 (2 * (r + 1)) c2r
      let forb1 : K := -hankelMinorRemainder u' (r + 1) / hankelDet u' (r + 1)
      let forb2 : K :=
        α.coeff (2 * (r + 1) + 1 : ℤ) +
          hankelMinorRemainder v' (r + 1) / hankelDet v' (r + 1)
      let b2r1 : K := Classical.choose (exists_avoiding_two_of_not_iso_zmodTwo hK forb1 forb2)
      let c2r1 : K := α.coeff (2 * (r + 1) + 1 : ℤ) - b2r1
      have hb2r1_spec : b2r1 ≠ forb1 ∧ b2r1 ≠ forb2 :=
        Classical.choose_spec (exists_avoiding_two_of_not_iso_zmodTwo hK forb1 forb2)
      have hu'_congr : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * (r + 1) - 1 → u' i = (seqAt r).1 i :=
        fun i _ hi2 ↦ Function.update_of_ne (by omega) b2r (seqAt r).1
      have hv'_congr : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * (r + 1) - 1 → v' i = (seqAt r).2 i :=
        fun i _ hi2 ↦ Function.update_of_ne (by omega) c2r (seqAt r).2
      have hdet_u' : hankelDet u' (r + 1) ≠ 0 := by
        rw [hankelDet_congr hu'_congr]
        exact (ih_det (r + 1) (by omega) le_rfl).1
      have hdet_v' : hankelDet v' (r + 1) ≠ 0 := by
        rw [hankelDet_congr hv'_congr]
        exact (ih_det (r + 1) (by omega) le_rfl).2
      have h1_eq : (seqAt (r + 1)).1 = Function.update u' (2 * (r + 1) + 1) b2r1 := rfl
      have h2_eq : (seqAt (r + 1)).2 = Function.update v' (2 * (r + 1) + 1) c2r1 := rfl
      refine ⟨fun k hk1 hk2 ↦ ?_, fun h hh1 hh2 ↦ ?_⟩
      · by_cases hk_old : k ≤ 2 * r + 1
        · obtain ⟨h1, h2⟩ := hprefix r (r + 1) k hk1 hk_old (Nat.le_succ r)
          rw [h1, h2]
          exact ih_sum k hk1 hk_old
        · by_cases hk_mid : k = 2 * (r + 1)
          · subst hk_mid
            rw [h1_eq, h2_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            simp only [u', v', Function.update_self]
            dsimp only [c2r]
            push_cast
            ring
          · have hk_top : k = 2 * (r + 1) + 1 := by omega
            subst hk_top
            rw [h1_eq, h2_eq, Function.update_self, Function.update_self]
            dsimp only [c2r1]
            push_cast
            ring
      · by_cases hh_old : h ≤ r + 1
        · have hu_eq : hankelDet (seqAt (r + 1)).1 h = hankelDet (seqAt r).1 h :=
            hankelDet_congr fun i hi1 hi2 ↦ (hprefix r (r + 1) i hi1 (by omega) (Nat.le_succ r)).1
          have hv_eq : hankelDet (seqAt (r + 1)).2 h = hankelDet (seqAt r).2 h :=
            hankelDet_congr fun i hi1 hi2 ↦ (hprefix r (r + 1) i hi1 (by omega) (Nat.le_succ r)).2
          rw [hu_eq, hv_eq]
          exact ih_det h hh1 hh_old
        · have hh_top : h = r + 2 := by omega
          subst hh_top
          rw [h1_eq, h2_eq,
            hankelDet_succ_eq_add _ (r + 1), hankelDet_succ_eq_add _ (r + 1),
            Function.update_self, Function.update_self,
            hankelDet_congr (fun i _ hi2 ↦ Function.update_of_ne (by omega) b2r1 u'),
            hankelMinorRemainder_congr (fun i _ hi2 ↦ Function.update_of_ne (by omega) b2r1 u'),
            hankelDet_congr (fun i _ hi2 ↦ Function.update_of_ne (by omega) c2r1 v'),
            hankelMinorRemainder_congr (fun i _ hi2 ↦ Function.update_of_ne (by omega) c2r1 v')]
          refine ⟨?_, ?_⟩
          · intro h0
            apply hb2r1_spec.1
            rw [eq_div_iff hdet_u', eq_neg_iff_add_eq_zero]
            exact h0
          · intro h0
            apply hb2r1_spec.2
            have hc_eq : c2r1 * hankelDet v' (r + 1) = -hankelMinorRemainder v' (r + 1) :=
              eq_neg_of_add_eq_zero_left h0
            have hb_eq : b2r1 * hankelDet v' (r + 1) =
                (α.coeff (2 * (r + 1) + 1 : ℤ) +
                  hankelMinorRemainder v' (r + 1) / hankelDet v' (r + 1)) *
                  hankelDet v' (r + 1) := by
              dsimp only [c2r1] at hc_eq
              rw [add_mul, div_mul_cancel₀ _ hdet_v']
              linear_combination -hc_eq
            exact mul_right_cancel₀ hdet_v' hb_eq
  let βSeq : ℕ → K := fun n ↦ (seqAt n).1 n
  let γSeq : ℕ → K := fun n ↦ (seqAt n).2 n
  let β₀ : LaurentSeries K := laurentOfCoeff βSeq
  let γ₀ : LaurentSeries K := laurentOfCoeff γSeq
  refine ⟨polyAtInf (polyPartAtInf α) + β₀,
    mem_laurentFSet_add_polyPartAtInf ((mem_laurentFSet_one_iff_hankelDet β₀).mpr fun h hh ↦ ?_) _,
    γ₀, (mem_laurentFSet_one_iff_hankelDet γ₀).mpr fun h hh ↦ ?_, ?_⟩
  · have hcongr : hankelDet (fun n ↦ β₀.coeff (n : ℤ)) h = hankelDet (seqAt h).1 h := by
      refine hankelDet_congr fun i hi1 hi2 ↦ ?_
      rw [coeff_laurentOfCoeff _ hi1]
      exact (hprefix i (max i h) i hi1 (by omega) (le_max_left i h)).1.symm.trans
        (hprefix h (max i h) i hi1 (by omega) (le_max_right i h)).1
    rw [hcongr]
    exact ((hinv h).2 h hh (by omega)).1
  · have hcongr : hankelDet (fun n ↦ γ₀.coeff (n : ℤ)) h = hankelDet (seqAt h).2 h := by
      refine hankelDet_congr fun i hi1 hi2 ↦ ?_
      rw [coeff_laurentOfCoeff _ hi1]
      exact (hprefix i (max i h) i hi1 (by omega) (le_max_left i h)).2.symm.trans
        (hprefix h (max i h) i hi1 (by omega) (le_max_right i h)).2
    rw [hcongr]
    exact ((hinv h).2 h hh (by omega)).2
  · have hsum_coeff : ∀ n : ℕ, 1 ≤ n → βSeq n + γSeq n = α.coeff (n : ℤ) := fun n hn1 ↦
      (hinv n).1 n hn1 (by omega)
    rw [add_assoc, laurentOfCoeff_add_eq_tailCutoffProj hsum_coeff, polyAtInf_polyPartAtInf]
    exact polarCutoffProj_add_tailCutoffProj_apply K 1 α

/-- Explicit counterexample in characteristic $2$: when $\mathbb{K} \cong \mathbb{F}_2$,
$t^{-1} \notin \mathcal{F}(1) + \mathcal{F}(1)$. -/
theorem tInv_not_mem_laurentFSet_one_add_self (hK : Nonempty (K ≃+* ZMod 2)) :
    (HahnSeries.single (1 : ℤ) (1 : K) : LaurentSeries K) ∉
      laurentFSet K 1 + laurentFSet K 1 := by
  obtain ⟨e⟩ := hK
  intro hmem
  obtain ⟨β, hβ, γ, hγ, hsum⟩ := Set.mem_add.mp hmem
  have hβ1 : β.coeff 1 ≠ 0 := by
    have h1 := ((mem_laurentFSet_one_iff_hankelDet β).mp hβ) 1 le_rfl
    simpa [hankelDet_one] using h1
  have hγ1 : γ.coeff 1 ≠ 0 := by
    have h1 := ((mem_laurentFSet_one_iff_hankelDet γ).mp hγ) 1 le_rfl
    simpa [hankelDet_one] using h1
  have hc1 : β.coeff 1 + γ.coeff 1 = 1 := by
    have h := congrArg (fun f : LaurentSeries K ↦ f.coeff 1) hsum
    simpa using h
  have he1 : e (β.coeff 1) = 1 := by
    have hne : e (β.coeff 1) ≠ 0 := fun h0 ↦ hβ1 (e.injective (h0.trans (map_zero e).symm))
    generalize e (β.coeff 1) = z at hne ⊢
    fin_cases z
    · exact absurd rfl hne
    · rfl
  have he2 : e (γ.coeff 1) = 1 := by
    have hne : e (γ.coeff 1) ≠ 0 := fun h0 ↦ hγ1 (e.injective (h0.trans (map_zero e).symm))
    generalize e (γ.coeff 1) = z at hne ⊢
    fin_cases z
    · exact absurd rfl hne
    · rfl
  have hcontra := congrArg e hc1
  rw [map_add, map_one, he1, he2] at hcontra
  exact absurd hcontra (by decide)

/-- **Laurent-series Hall theorem (`\ref{hall_thm}`, negative case over $\mathbb{F}_2$)**: if
$\mathbb{K} \cong \mathbb{F}_2$, then $t^{-1} \notin \mathcal{F}(1) + \mathcal{F}(1)$, so
$\mathcal{F}(1) + \mathcal{F}(1) \ne \mathbb{K}((t^{-1}))$. -/
theorem not_hall_laurent_one_zmodTwo (hK : Nonempty (K ≃+* ZMod 2)) :
    laurentFSet K 1 + laurentFSet K 1 ≠ Set.univ := by
  intro heq
  apply tInv_not_mem_laurentFSet_one_add_self hK
  rw [heq]
  exact Set.mem_univ _

/-- **Laurent-series Hall theorem (`\ref{hall_thm}`, second part)**: if $\mathbb{K} \cong
\mathbb{F}_2$, then $\mathcal{F}(2) + \mathcal{F}(1) = \mathbb{K}((t^{-1}))$. -/
theorem hall_laurent_two_one_zmodTwo (hK : Nonempty (K ≃+* ZMod 2)) :
    laurentFSet K 2 + laurentFSet K 1 = Set.univ := by
  classical
  obtain ⟨e⟩ := hK
  have hchar : CharP K 2 :=
    ⟨fun n ↦ by
      rw [← e.injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff (ZMod 2) 2]⟩
  have hsq_eq : ∀ x : K, x ^ 2 = x := fun x ↦ by
    apply e.injective
    rw [map_pow]
    match e x with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hex_ne : ∀ u : K, ∃ x : K, x ≠ u := fun u ↦ by
    by_cases hu : u = 0
    · exact ⟨1, by simp [hu]⟩
    · exact ⟨0, Ne.symm hu⟩
  ext α
  simp only [Set.mem_univ, iff_true, Set.mem_add]
  let a1 : K := α.coeff 1
  let state0 : (ℕ → K) × (ℕ → K) := (Function.update 0 1 (a1 + 1), Function.update 0 1 1)
  let seqAt : ℕ → (ℕ → K) × (ℕ → K) :=
    Nat.rec state0 fun n prev ↦
      let b2n : K :=
        if hankelDet prev.1 (n + 1) = 0 then
          Classical.choose (hex_ne (hankelCharTwoRemainder prev.1 (n + 1) / hankelDet prev.1 n))
        else 0
      let c2n : K := α.coeff (2 * (n + 1) : ℤ) + b2n
      let u' : ℕ → K := Function.update prev.1 (2 * (n + 1)) b2n
      let v' : ℕ → K := Function.update prev.2 (2 * (n + 1)) c2n
      let c2n1 : K :=
        Classical.choose (hex_ne (hankelMinorRemainder v' (n + 1) / hankelDet v' (n + 1)))
      let b2n1 : K := α.coeff (2 * (n + 1) + 1 : ℤ) + c2n1
      (Function.update u' (2 * (n + 1) + 1) b2n1, Function.update v' (2 * (n + 1) + 1) c2n1)
  have hprefix : ∀ (m n k : ℕ), 1 ≤ k → k ≤ 2 * m + 1 → m ≤ n →
      (seqAt n).1 k = (seqAt m).1 k ∧ (seqAt n).2 k = (seqAt m).2 k := by
    intro m n k hk1 hk2 hmn
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ r hmr ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hne1 : k ≠ 2 * (r + 1) + 1 := by omega
      have hne2 : k ≠ 2 * (r + 1) := by omega
      refine ⟨?_, ?_⟩
      · change Function.update (Function.update (seqAt r).1 _ _) _ _ k = _
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact ih1
      · change Function.update (Function.update (seqAt r).2 _ _) _ _ k = _
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact ih2
  have hinv : ∀ n : ℕ,
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * n + 1 → (seqAt n).1 k + (seqAt n).2 k = α.coeff (k : ℤ)) ∧
      (∀ h : ℕ, 1 ≤ h → h ≤ n + 1 →
        (hankelDet (seqAt n).1 (h - 1) = 0 → hankelDet (seqAt n).1 h ≠ 0) ∧
        hankelDet (seqAt n).2 h ≠ 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k hk1 hk2 ↦ ?_, fun h hh1 hh2 ↦ ?_⟩
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        simp [seqAt, state0, a1, add_assoc, CharTwo.add_self_eq_zero]
      · have hh_eq : h = 1 := by omega
        subst hh_eq
        simp [seqAt, state0]
    | succ r ih =>
      obtain ⟨ih_sum, ih_det⟩ := ih
      let b2r : K :=
        if hankelDet (seqAt r).1 (r + 1) = 0 then
          Classical.choose
            (hex_ne (hankelCharTwoRemainder (seqAt r).1 (r + 1) / hankelDet (seqAt r).1 r))
        else 0
      let c2r : K := α.coeff (2 * (r + 1) : ℤ) + b2r
      let u' : ℕ → K := Function.update (seqAt r).1 (2 * (r + 1)) b2r
      let v' : ℕ → K := Function.update (seqAt r).2 (2 * (r + 1)) c2r
      let c2r1 : K :=
        Classical.choose (hex_ne (hankelMinorRemainder v' (r + 1) / hankelDet v' (r + 1)))
      let b2r1 : K := α.coeff (2 * (r + 1) + 1 : ℤ) + c2r1
      have hc2r1_ne : c2r1 ≠ hankelMinorRemainder v' (r + 1) / hankelDet v' (r + 1) :=
        Classical.choose_spec (hex_ne (hankelMinorRemainder v' (r + 1) / hankelDet v' (r + 1)))
      have hu'_congr : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * (r + 1) - 1 → u' i = (seqAt r).1 i :=
        fun i _ hi2 ↦ Function.update_of_ne (by omega) b2r (seqAt r).1
      have hv'_congr : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * (r + 1) - 1 → v' i = (seqAt r).2 i :=
        fun i _ hi2 ↦ Function.update_of_ne (by omega) c2r (seqAt r).2
      have hdet_v' : hankelDet v' (r + 1) ≠ 0 := by
        rw [hankelDet_congr hv'_congr]
        exact (ih_det (r + 1) (by omega) le_rfl).2
      have h1_eq : (seqAt (r + 1)).1 = Function.update u' (2 * (r + 1) + 1) b2r1 := rfl
      have h2_eq : (seqAt (r + 1)).2 = Function.update v' (2 * (r + 1) + 1) c2r1 := rfl
      refine ⟨fun k hk1 hk2 ↦ ?_, fun h hh1 hh2 ↦ ?_⟩
      · by_cases hk_old : k ≤ 2 * r + 1
        · obtain ⟨h1, h2⟩ := hprefix r (r + 1) k hk1 hk_old (Nat.le_succ r)
          rw [h1, h2]
          exact ih_sum k hk1 hk_old
        · by_cases hk_mid : k = 2 * (r + 1)
          · subst hk_mid
            rw [h1_eq, h2_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            simp only [u', v', Function.update_self]
            dsimp only [c2r]
            push_cast
            rw [add_comm b2r, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          · have hk_top : k = 2 * (r + 1) + 1 := by omega
            subst hk_top
            rw [h1_eq, h2_eq, Function.update_self, Function.update_self]
            dsimp only [b2r1]
            push_cast
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · by_cases hh_old : h ≤ r + 1
        · have hu_eq : hankelDet (seqAt (r + 1)).1 h = hankelDet (seqAt r).1 h :=
            hankelDet_congr fun i hi1 hi2 ↦ (hprefix r (r + 1) i hi1 (by omega) (Nat.le_succ r)).1
          have hu_prev : hankelDet (seqAt (r + 1)).1 (h - 1) = hankelDet (seqAt r).1 (h - 1) :=
            hankelDet_congr fun i hi1 hi2 ↦ (hprefix r (r + 1) i hi1 (by omega) (Nat.le_succ r)).1
          have hv_eq : hankelDet (seqAt (r + 1)).2 h = hankelDet (seqAt r).2 h :=
            hankelDet_congr fun i hi1 hi2 ↦ (hprefix r (r + 1) i hi1 (by omega) (Nat.le_succ r)).2
          rw [hu_eq, hu_prev, hv_eq]
          exact ih_det h hh1 hh_old
        · have hh_top : h = r + 2 := by omega
          subst hh_top
          have hu_r1 : hankelDet (seqAt (r + 1)).1 (r + 1) = hankelDet (seqAt r).1 (r + 1) :=
            hankelDet_congr fun i hi1 hi2 ↦ (hprefix r (r + 1) i hi1 (by omega) (Nat.le_succ r)).1
          rw [show r + 2 - 1 = r + 1 by omega, hu_r1, h1_eq, h2_eq,
            hankelDet_succ_eq_add _ (r + 1), hankelDet_succ_eq_add _ (r + 1),
            Function.update_self, Function.update_self,
            hankelDet_congr (fun i _ hi2 ↦ Function.update_of_ne (by omega) b2r1 u'),
            hankelMinorRemainder_congr (fun i _ hi2 ↦ Function.update_of_ne (by omega) b2r1 u'),
            hankelDet_congr (fun i _ hi2 ↦ Function.update_of_ne (by omega) c2r1 v'),
            hankelMinorRemainder_congr (fun i _ hi2 ↦ Function.update_of_ne (by omega) c2r1 v')]
          refine ⟨fun hu0 ↦ ?_, fun hv0 ↦ ?_⟩
          · have hu_prev_ne : hankelDet (seqAt r).1 r ≠ 0 := by
              by_contra h0'
              exact (ih_det (r + 1) (by omega) le_rfl).1 h0' hu0
            have hb2r_ne : b2r ≠
                hankelCharTwoRemainder (seqAt r).1 (r + 1) / hankelDet (seqAt r).1 r := by
              dsimp only [b2r]
              rw [ite_eq_left hu0]
              exact Classical.choose_spec
                (hex_ne (hankelCharTwoRemainder (seqAt r).1 (r + 1) / hankelDet (seqAt r).1 r))
            rw [hankelDet_congr hu'_congr, hu0, mul_zero, zero_add,
              hankelMinorRemainder_eq_add_of_charTwo u' (by omega)]
            have hu'_2h : u' (2 * (r + 1)) = b2r := by simp [u']
            have hu'_det : hankelDet u' r = hankelDet (seqAt r).1 r :=
              hankelDet_congr fun i hi1 hi2 ↦ hu'_congr i hi1 (by omega)
            have hu'_rem : hankelCharTwoRemainder u' (r + 1) =
                hankelCharTwoRemainder (seqAt r).1 (r + 1) :=
              hankelCharTwoRemainder_congr fun i hi1 hi2 ↦ hu'_congr i hi1 hi2
            rw [hu'_2h, hsq_eq, Nat.add_sub_cancel, hu'_det, hu'_rem]
            intro hsum0
            apply hb2r_ne
            rw [eq_div_iff hu_prev_ne]
            exact CharTwo.add_eq_zero.mp hsum0
          · apply hc2r1_ne
            rw [eq_div_iff hdet_v']
            exact CharTwo.add_eq_zero.mp hv0
  let βSeq : ℕ → K := fun n ↦ (seqAt n).1 n
  let γSeq : ℕ → K := fun n ↦ (seqAt n).2 n
  let β₀ : LaurentSeries K := laurentOfCoeff βSeq
  let γ₀ : LaurentSeries K := laurentOfCoeff γSeq
  refine ⟨polyAtInf (polyPartAtInf α) + β₀,
    mem_laurentFSet_add_polyPartAtInf
      ((mem_laurentFSet_iff_hankelDet β₀ (by omega)).mpr fun h hh hprev0 ↦ ?_) _,
    γ₀, (mem_laurentFSet_one_iff_hankelDet γ₀).mpr fun h hh ↦ ?_, ?_⟩
  · have hcongr : ∀ m : ℕ, m ≤ h → hankelDet (fun n ↦ β₀.coeff (n : ℤ)) m =
        hankelDet (seqAt h).1 m := by
      intro m hm
      refine hankelDet_congr fun i hi1 hi2 ↦ ?_
      rw [coeff_laurentOfCoeff _ hi1]
      exact (hprefix i (max i h) i hi1 (by omega) (le_max_left i h)).1.symm.trans
        (hprefix h (max i h) i hi1 (by omega) (le_max_right i h)).1
    rw [hcongr h le_rfl]
    refine ((hinv h).2 h (by omega) (by omega)).1 ?_
    rw [← hcongr (h - 1) (by omega)]
    exact hprev0 1 le_rfl (by omega)
  · have hcongr : hankelDet (fun n ↦ γ₀.coeff (n : ℤ)) h = hankelDet (seqAt h).2 h := by
      refine hankelDet_congr fun i hi1 hi2 ↦ ?_
      rw [coeff_laurentOfCoeff _ hi1]
      exact (hprefix i (max i h) i hi1 (by omega) (le_max_left i h)).2.symm.trans
        (hprefix h (max i h) i hi1 (by omega) (le_max_right i h)).2
    rw [hcongr]
    exact ((hinv h).2 h hh (by omega)).2
  · have hsum_coeff : ∀ n : ℕ, 1 ≤ n → βSeq n + γSeq n = α.coeff (n : ℤ) := fun n hn1 ↦
      (hinv n).1 n hn1 (by omega)
    rw [add_assoc, laurentOfCoeff_add_eq_tailCutoffProj hsum_coeff, polyAtInf_polyPartAtInf]
    exact polarCutoffProj_add_tailCutoffProj_apply K 1 α

/-- Unconditional non-vacuity witness for `hall_laurent_of_not_iso_zmodTwo`:
$\mathbb{Q} \not\cong \mathbb{F}_2$ and $\mathcal{F}(1) + \mathcal{F}(1) = \mathbb{Q}((t^{-1}))$. -/
theorem hall_laurent_of_not_iso_zmodTwo_witness :
    IsEmpty (ℚ ≃+* ZMod 2) ∧ laurentFSet ℚ 1 + laurentFSet ℚ 1 = Set.univ :=
  have hQ : IsEmpty (ℚ ≃+* ZMod 2) := ⟨fun e ↦ by
    have h : e (2 : ℚ) = e 0 := by
      rw [map_ofNat, map_zero]
      rfl
    exact absurd (e.injective h) two_ne_zero⟩
  ⟨hQ, hall_laurent_of_not_iso_zmodTwo hQ⟩

/-- Unconditional non-vacuity witness for `not_hall_laurent_one_zmodTwo` and
`hall_laurent_two_one_zmodTwo`: $\mathbb{F}_2 \cong \mathbb{F}_2$,
$\mathcal{F}(1) + \mathcal{F}(1) \ne \mathbb{F}_2((t^{-1}))$, and
$\mathcal{F}(2) + \mathcal{F}(1) = \mathbb{F}_2((t^{-1}))$. -/
theorem hall_laurent_zmodTwo_witness :
    Nonempty (ZMod 2 ≃+* ZMod 2) ∧
      laurentFSet (ZMod 2) 1 + laurentFSet (ZMod 2) 1 ≠ Set.univ ∧
      laurentFSet (ZMod 2) 2 + laurentFSet (ZMod 2) 1 = Set.univ :=
  have h2 : Nonempty (ZMod 2 ≃+* ZMod 2) := ⟨RingEquiv.refl (ZMod 2)⟩
  ⟨h2, not_hall_laurent_one_zmodTwo h2, hall_laurent_two_one_zmodTwo h2⟩

end HallLaurentTheorem

end Papers.arxiv_2511_11832

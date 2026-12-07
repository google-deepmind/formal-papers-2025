module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Juan Carlos Cortés, "On the
   dual valued generalized hypergeometric function and its special cases", arXiv:2507.19501
   (v1), https://arxiv.org/abs/2507.19501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19501.GeneralizedHypergeomODE

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Contiguous Function Relations and Euler Integral Representations of Dual `{}_pF_q`

This module completes Section 6 (`Dual valued generalized hypergeometric function`) of Dwivedi
and Cortés, *On the dual valued generalized hypergeometric function and its special cases*
(`arXiv:2507.19501v1`), formalizing all seven contiguous function relations (Eqs. (6.16)–(6.22))
and Theorem 6.2 (Euler-type integral representations, Eqs. (6.25)–(6.27)).

## Main declarations

* `Papers.«arxiv-2507.19501».dualHypergeomContigU`,
  `Papers.«arxiv-2507.19501».dualHypergeomContigW`: auxiliary rational coefficients `U_j` and
  `W_{j,k}` appearing in the contiguous relations for `{}_pF_q`.
* `Papers.«arxiv-2507.19501».dualHypergeom_contig_up_up`,
  `Papers.«arxiv-2507.19501».dualHypergeom_contig_up_down`,
  `Papers.«arxiv-2507.19501».dualHypergeom_contig_U_of_lt`,
  `Papers.«arxiv-2507.19501».dualHypergeom_contig_U_of_eq`,
  `Papers.«arxiv-2507.19501».dualHypergeom_contig_U_of_eq_succ`,
  `Papers.«arxiv-2507.19501».dualHypergeom_contig_W_of_le`,
  `Papers.«arxiv-2507.19501».dualHypergeom_contig_W_of_eq_succ`: all seven contiguous function
  relations for `{}_pF_q`.
* `Papers.«arxiv-2507.19501».dualHypergeom_eq_integral_Ioo`,
  `Papers.«arxiv-2507.19501».dualHypergeom_eq_integral_Ioi`,
  `Papers.«arxiv-2507.19501».dualHypergeom_eq_integral_Ioi_scaled`: Theorem 6.2 Euler-type
  integral representations on `(0, 1)` and `(0, ∞)`.

## Source correspondence

* Section 6.1 (`Contiguous function relations`, `arXiv:2507.19501v1`, TeX L487–517):
  - Eq. (6.15): `dualHypergeom_contig_up_up`.
  - Eq. (6.16): `dualHypergeom_contig_up_down`.
  - Eqs. (6.17), (6.18), (6.19): `dualHypergeomContigU`,
    `dualHypergeom_contig_U_of_lt`, `dualHypergeom_contig_U_of_eq`,
    `dualHypergeom_contig_U_of_eq_succ`.
  - Eqs. (6.20), (6.21): `dualHypergeomContigW`,
    `dualHypergeom_contig_W_of_le`, `dualHypergeom_contig_W_of_eq_succ`.
* Section 6.1 (`Theorem 6.2`, `arXiv:2507.19501v1`, TeX L519–540):
  - Eq. (6.22): `dualHypergeom_eq_integral_Ioo`.
  - Eq. (6.23): `dualHypergeom_eq_integral_Ioi`.
  - Eq. (6.24): `dualHypergeom_eq_integral_Ioi_scaled`.

## Formalization notes

* Section 6.1, Eqs. (6.17)–(6.19) (TeX L501): the definition of `U_j` carries a
  single factor `(\widehat{b}_j)^{-1}` outside the `p`-fold product rather than
  `(\widehat{b}_j)^{-p}` inside.
* Section 6.1, Theorem 6.2, Eqs. (6.23)–(6.24) (TeX L525, L527): the `(0, \infty)`
  Euler integrals carry `(1 + u)^{-\widehat{b}_1}` and `(1 + bu)^{-\widehat{b}_1}` (with `b > 0`)
  rather than `-\widehat{a}_1 - \widehat{b}_1`.
-/

public section

namespace Papers.arxiv_2507_19501

open Real TrivSqZeroExt Filter MeasureTheory Polynomial Set
open scoped DualNumber Nat Topology BigOperators

/-! ### 1. Algebraic Helpers and Power-Series Identities -/

private lemma fst_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → DualNumber ℝ) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih, fst_mul]

private lemma dualAscPochhammer_fst_ne_zero {c : DualNumber ℝ} {k : ℕ}
    (hc : ∀ m < k, c.fst ≠ -(m : ℝ)) : ((ascPochhammer (DualNumber ℝ) k).eval c).fst ≠ 0 := by
  rw [dualAscPochhammer_fst, ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, hmk, hm⟩; exact hc m hmk (by linarith)

private abbrev IsDualSeriesSummable (d : ℕ → DualNumber ℝ) (x : DualNumber ℝ) : Prop :=
  Summable (fun k : ℕ ↦ (d k * x ^ k).fst) ∧ Summable (fun k : ℕ ↦ (d k * x ^ k).snd)

private lemma IsDualHypergeomAbsConv.isDualSeriesSummable {p q : ℕ}
    {a : Fin p → DualNumber ℝ} {b : Fin q → DualNumber ℝ} {x : DualNumber ℝ}
    (h : IsDualHypergeomAbsConv a b x) : IsDualSeriesSummable (dualHypergeomCoeff a b) x :=
  ⟨h.1.of_norm, h.2.of_norm⟩

private lemma IsDualSeriesSummable.const_mul (c : DualNumber ℝ) {d : ℕ → DualNumber ℝ}
    {x : DualNumber ℝ} (hd : IsDualSeriesSummable d x) : IsDualSeriesSummable (fun k ↦ c * d k) x :=
  ⟨by simpa only [mul_assoc, dual_fst_mul] using hd.1.mul_left c.fst,
   by simpa only [mul_assoc, dual_snd_mul] using (hd.2.mul_left c.fst).add (hd.1.mul_left c.snd)⟩

private lemma IsDualSeriesSummable.shift {d : ℕ → DualNumber ℝ} {x : DualNumber ℝ}
    (hd : IsDualSeriesSummable d x) :
    IsDualSeriesSummable (fun k ↦ match k with | 0 => 0 | m + 1 => d m) x := by
  have hshift : ∀ k : ℕ, d k * x ^ (k + 1) = (x * d k) * x ^ k := fun k ↦ by rw [pow_succ]; ring
  exact ⟨(summable_nat_add_iff 1).mp (by simp_rw [hshift]; exact (hd.const_mul x).1),
    (summable_nat_add_iff 1).mp (by simp_rw [hshift]; exact (hd.const_mul x).2)⟩

private lemma IsDualSeriesSummable.add {d₁ d₂ : ℕ → DualNumber ℝ} {x : DualNumber ℝ}
    (hd₁ : IsDualSeriesSummable d₁ x) (hd₂ : IsDualSeriesSummable d₂ x) :
    IsDualSeriesSummable (fun k ↦ d₁ k + d₂ k) x :=
  ⟨by simpa [add_mul] using hd₁.1.add hd₂.1, by simpa [add_mul] using hd₁.2.add hd₂.2⟩

private lemma IsDualSeriesSummable.sub {d₁ d₂ : ℕ → DualNumber ℝ} {x : DualNumber ℝ}
    (hd₁ : IsDualSeriesSummable d₁ x) (hd₂ : IsDualSeriesSummable d₂ x) :
    IsDualSeriesSummable (fun k ↦ d₁ k - d₂ k) x :=
  ⟨by simpa [sub_mul] using hd₁.1.sub hd₂.1, by simpa [sub_mul] using hd₁.2.sub hd₂.2⟩

private lemma IsDualSeriesSummable.finset_sum {ι : Type*} (s : Finset ι)
    (d : ι → ℕ → DualNumber ℝ) (x : DualNumber ℝ)
    (hd : ∀ i ∈ s, IsDualSeriesSummable (d i) x) :
    IsDualSeriesSummable (fun k ↦ ∑ i ∈ s, d i k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsDualSeriesSummable, summable_zero]
  | insert a u ha ih =>
    rw [show (fun k ↦ ∑ i ∈ insert a u, d i k) = fun k ↦ d a k + ∑ i ∈ u, d i k from
      funext fun k ↦ Finset.sum_insert ha]
    exact (hd a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))

private lemma dualHypergeom_const_mul (c : DualNumber ℝ) {p q : ℕ}
    (a : Fin p → DualNumber ℝ) (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ)
    (hconv : IsDualHypergeomAbsConv a b x) :
    c * dualHypergeom a b x = dualPowerSeries (fun k ↦ c * dualHypergeomCoeff a b k) x := by
  rw [show dualHypergeom a b = dualPowerSeries (dualHypergeomCoeff a b) from rfl]
  exact (dualPowerSeries_const_mul c (dualHypergeomCoeff a b) x hconv.1.of_norm
    hconv.2.of_norm).symm

private lemma dualHypergeom_x_mul_const_mul (c : DualNumber ℝ) {p q : ℕ}
    (a : Fin p → DualNumber ℝ) (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ)
    (hconv : IsDualHypergeomAbsConv a b x) :
    x * (c * dualHypergeom a b x) =
      dualPowerSeries (fun k ↦ match k with
        | 0 => 0
        | m + 1 => c * dualHypergeomCoeff a b m) x := by
  let d : ℕ → DualNumber ℝ := fun k ↦ c * dualHypergeomCoeff a b k
  have hd : IsDualSeriesSummable d x := hconv.isDualSeriesSummable.const_mul c
  have hshift := hd.shift
  have hterm : ∀ k : ℕ, x * (d k * x ^ k) = d k * x ^ (k + 1) := fun k ↦ by rw [pow_succ]; ring
  rw [dualHypergeom_const_mul c a b x hconv]
  apply TrivSqZeroExt.ext
  · rw [dual_fst_mul, dualPowerSeries_fst, dualPowerSeries_fst, ← tsum_mul_left,
      hshift.1.tsum_eq_zero_add]
    simp only [zero_mul, fst_zero, zero_add]
    exact tsum_congr fun k ↦ by rw [← dual_fst_mul, hterm]
  · rw [dual_snd_mul, dualPowerSeries_snd, dualPowerSeries_fst, dualPowerSeries_snd,
      ← tsum_mul_left, ← tsum_mul_left, ← (hd.2.mul_left x.fst).tsum_add (hd.1.mul_left x.snd),
      hshift.2.tsum_eq_zero_add]
    simp only [zero_mul, snd_zero, zero_add]
    exact tsum_congr fun k ↦ by rw [← dual_snd_mul, hterm]

private lemma dualPowerSeries_add_self {d₁ d₂ : ℕ → DualNumber ℝ} {x : DualNumber ℝ}
    (hd₁ : IsDualSeriesSummable d₁ x) (hd₂ : IsDualSeriesSummable d₂ x) :
    dualPowerSeries d₁ x + dualPowerSeries d₂ x = dualPowerSeries (fun k ↦ d₁ k + d₂ k) x := by
  apply TrivSqZeroExt.ext
  · simp_rw [dual_fst_add, dualPowerSeries_fst, add_mul, dual_fst_add]
    exact (hd₁.1.tsum_add hd₂.1).symm
  · simp_rw [dual_snd_add, dualPowerSeries_snd, add_mul, dual_snd_add]
    exact (hd₁.2.tsum_add hd₂.2).symm

private lemma dualPowerSeries_sub_self {d₁ d₂ : ℕ → DualNumber ℝ} {x : DualNumber ℝ}
    (hd₁ : IsDualSeriesSummable d₁ x) (hd₂ : IsDualSeriesSummable d₂ x) :
    dualPowerSeries d₁ x - dualPowerSeries d₂ x = dualPowerSeries (fun k ↦ d₁ k - d₂ k) x := by
  apply TrivSqZeroExt.ext
  · simp_rw [dual_fst_sub, dualPowerSeries_fst, sub_mul, dual_fst_sub]
    exact (hd₁.1.tsum_sub hd₂.1).symm
  · simp_rw [dual_snd_sub, dualPowerSeries_snd, sub_mul, dual_snd_sub]
    exact (hd₁.2.tsum_sub hd₂.2).symm

private lemma dualPowerSeries_sum_eq {ι : Type*} (s : Finset ι)
    (d : ι → ℕ → DualNumber ℝ) (x : DualNumber ℝ)
    (hd : ∀ i ∈ s, IsDualSeriesSummable (d i) x) :
    (∑ i ∈ s, dualPowerSeries (d i) x) = dualPowerSeries (fun k ↦ ∑ i ∈ s, d i k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => apply TrivSqZeroExt.ext <;> simp [dualPowerSeries_fst, dualPowerSeries_snd]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi),
      dualPowerSeries_add_self (hd a (Finset.mem_insert_self a u))
        (IsDualSeriesSummable.finset_sum u d x fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))]
    congr 1; exact funext fun k ↦ (Finset.sum_insert (f := fun i ↦ d i k) ha).symm

/-! ### 2. Lagrange Interpolation over `DualNumber ℝ` -/

private noncomputable def linProd {ι : Type*} (s : Finset ι) (c : ι → DualNumber ℝ) :
    (DualNumber ℝ)[X] := ∏ i ∈ s, (X + C (c i))

private lemma eval_linProd {ι : Type*} (s : Finset ι) (c : ι → DualNumber ℝ) (t : DualNumber ℝ) :
    (linProd s c).eval t = ∏ i ∈ s, (c i + t) := by
  simp [linProd, Polynomial.eval_prod, add_comm]

private lemma monic_linProd {ι : Type*} (s : Finset ι) (c : ι → DualNumber ℝ) :
    (linProd s c).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C (c i)

private lemma natDegree_linProd {ι : Type*} (s : Finset ι) (c : ι → DualNumber ℝ) :
    (linProd s c).natDegree = s.card := by
  rw [linProd, Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C (c i)]
  simp

private lemma coeff_linProd_pred {ι : Type*} (s : Finset ι)
    (c : ι → DualNumber ℝ) (hs : 1 ≤ s.card) :
    (linProd s c).coeff (s.card - 1) = ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a u ha ih =>
    rw [linProd, Finset.prod_insert ha, ← linProd, Finset.sum_insert ha]
    rcases u.eq_empty_or_nonempty with rfl | hu
    · simp [linProd]
    · have hcard : 1 ≤ u.card := Finset.card_pos.mpr hu
      have hsub : (insert a u).card - 1 = u.card := by rw [Finset.card_insert_of_notMem ha]; omega
      have htop : (linProd u c).coeff u.card = 1 := by
        rw [← natDegree_linProd u c]; exact (monic_linProd u c).leadingCoeff
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hu)
      have hm' : m = u.card - 1 := by omega
      rw [hsub, hm, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        ← hm, hm', ih hcard, htop, mul_one, add_comm]

private lemma isUnit_of_fst_ne_zero {x : DualNumber ℝ} (hx : x.fst ≠ 0) : IsUnit x :=
  ⟨⟨x, x⁻¹, mul_inv_of_fst_ne_zero hx, inv_mul_of_fst_ne_zero hx⟩, rfl⟩

private lemma prod_X_sub_C_dvd_of_eval_eq_zero {ι : Type*} (s : Finset ι)
    (y : ι → DualNumber ℝ)
    (hy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (y j - y i).fst ≠ 0)
    (Q : (DualNumber ℝ)[X]) (hQ : ∀ i ∈ s, Q.eval (y i) = 0) :
    (∏ i ∈ s, (X - C (y i))) ∣ Q := by
  classical
  induction s using Finset.induction_on generalizing Q with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨Q₁, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr (hQ a (Finset.mem_insert_self a u))
    refine mul_dvd_mul_left _ (ih (fun i hi j hj hij ↦ hy i (Finset.mem_insert_of_mem hi)
      j (Finset.mem_insert_of_mem hj) hij) Q₁ fun j hj ↦ ?_)
    have hunit : IsUnit (y j - y a) := isUnit_of_fst_ne_zero
      (hy a (Finset.mem_insert_self a u) j (Finset.mem_insert_of_mem hj) fun h ↦ ha (h ▸ hj))
    have hev := hQ j (Finset.mem_insert_of_mem hj)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    exact hunit.mul_right_eq_zero.mp hev

private lemma eq_zero_of_natDegree_lt_of_eval_eq_zero {q : ℕ} (y : Fin q → DualNumber ℝ)
    (hy : ∀ i j : Fin q, i ≠ j → (y j - y i).fst ≠ 0) (Q : (DualNumber ℝ)[X])
    (hdeg : Q.natDegree < q) (hQ : ∀ i : Fin q, Q.eval (y i) = 0) : Q = 0 := by
  by_contra hQ0
  obtain ⟨R, rfl⟩ := prod_X_sub_C_dvd_of_eval_eq_zero Finset.univ y
    (fun i _ j _ hij ↦ hy i j hij) Q fun i _ ↦ hQ i
  have hmon : (∏ i : Fin q, (X - C (y i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (y i)
  have hdeg_prod : (∏ i : Fin q, (X - C (y i))).natDegree = q := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (y i)]; simp
  have hlc : (∏ i : Fin q, (X - C (y i))).leadingCoeff * R.leadingCoeff ≠ 0 := by
    rw [hmon.leadingCoeff, one_mul]
    exact Polynomial.leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul hQ0)
  rw [Polynomial.natDegree_mul' hlc, hdeg_prod] at hdeg
  omega

private lemma poly_natDegree_lt_of_coeff_eq_zero {k : ℕ} (hk : 1 ≤ k) (P : (DualNumber ℝ)[X])
    (hcoeff : ∀ n, k ≤ n → P.coeff n = 0) : P.natDegree < k := by
  suffices h : P.natDegree ≤ k - 1 by omega
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  exact hcoeff N (by omega)

private lemma lagrange_eval_eq {q : ℕ} (b : Fin q → DualNumber ℝ)
    (hb_diff : ∀ j r : Fin q, j ≠ r → (b r - b j).fst ≠ 0)
    (P : (DualNumber ℝ)[X]) (hdeg : P.natDegree < q) (T : DualNumber ℝ) :
    P.eval T = ∑ j : Fin q, P.eval (-b j) *
      ((∏ r ∈ Finset.univ.erase j, (b r + T)) *
        ∏ r ∈ Finset.univ.erase j, (b r - b j)⁻¹) := by
  have hq : 1 ≤ q := by omega
  let L : Fin q → (DualNumber ℝ)[X] := fun j ↦
    linProd (Finset.univ.erase j) b * C (∏ r ∈ Finset.univ.erase j, (b r - b j)⁻¹)
  let Q : (DualNumber ℝ)[X] := P - ∑ j : Fin q, C (P.eval (-b j)) * L j
  have hL_deg : ∀ j : Fin q, (C (P.eval (-b j)) * L j).natDegree < q := fun j ↦ by
    have h1 := ((Polynomial.natDegree_C_mul_le (P.eval (-b j)) (L j)).trans
      (Polynomial.natDegree_mul_C_le _ _)).trans_eq
      (by rw [natDegree_linProd, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin])
    omega
  have hQ_deg : Q.natDegree < q := lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
    (max_lt hdeg (lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
      ((Finset.sup_lt_iff (by omega : 0 < q)).mpr fun j _ ↦ hL_deg j)))
  have hL_eval : ∀ j j₀ : Fin q, (L j).eval (-b j₀) = if j = j₀ then 1 else 0 := by
    intro j j₀
    simp only [L, Polynomial.eval_mul, Polynomial.eval_C, eval_linProd]
    split_ifs with hjj
    · subst hjj; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun r hr ↦ ?_
      rw [show b r + -b j = b r - b j by ring,
        mul_inv_of_fst_ne_zero (hb_diff j r (Finset.ne_of_mem_erase hr).symm)]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hjj, Finset.mem_univ j₀⟩) (by ring),
        zero_mul]
  have hQ0 : Q = 0 := eq_zero_of_natDegree_lt_of_eval_eq_zero (fun j ↦ -b j)
    (fun i j hij ↦ by have h := hb_diff j i hij.symm; rwa [show -b j - -b i = b i - b j by ring])
    Q hQ_deg fun j₀ ↦ by
      have hev_sum : (∑ j : Fin q, C (P.eval (-b j)) * L j).eval (-b j₀) =
          ∑ j : Fin q, (C (P.eval (-b j)) * L j).eval (-b j₀) :=
        Finset.univ.induction_on (by simp) fun a u ha ih ↦ by
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
      dsimp only [Q]
      rw [Polynomial.eval_sub, hev_sum]
      simp [Polynomial.eval_mul, Polynomial.eval_C, hL_eval]
  have hev0 := congrArg (fun R : (DualNumber ℝ)[X] ↦ R.eval T) hQ0
  have hev_sumT : (∑ j : Fin q, C (P.eval (-b j)) * L j).eval T =
      ∑ j : Fin q, (C (P.eval (-b j)) * L j).eval T :=
    Finset.univ.induction_on (by simp) fun a u ha ih ↦ by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
  dsimp only [Q] at hev0
  rw [Polynomial.eval_sub, hev_sumT, Polynomial.eval_zero, sub_eq_zero] at hev0
  simpa only [L, Polynomial.eval_mul, Polynomial.eval_C, eval_linProd] using hev0

private lemma coeff_linProd_fin_univ {n : ℕ} (c : Fin n → DualNumber ℝ) :
    (linProd Finset.univ c).coeff n = 1 := by
  have hdeg : (linProd Finset.univ c).natDegree = n := by simp [natDegree_linProd]
  exact (congrArg (fun k ↦ (linProd Finset.univ c).coeff k) hdeg.symm).trans
    (monic_linProd Finset.univ c).leadingCoeff

private lemma lagrange_A_of_lt {p q : ℕ} (hpq : p < q) (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb_diff : ∀ j r : Fin q, j ≠ r → (b r - b j).fst ≠ 0)
    (T : DualNumber ℝ) :
    (∏ s : Fin p, (a s + T)) =
      ∑ j : Fin q, (∏ s : Fin p, (a s - b j)) *
        ((∏ r ∈ Finset.univ.erase j, (b r + T)) *
          ∏ r ∈ Finset.univ.erase j, (b r - b j)⁻¹) := by
  have h := lagrange_eval_eq b hb_diff (linProd Finset.univ a)
    (by simpa [natDegree_linProd] using hpq) T
  simpa [eval_linProd, sub_eq_add_neg] using h

private lemma lagrange_A_sub_B_of_eq {p q : ℕ} (hpq : p = q) (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb_diff : ∀ j r : Fin q, j ≠ r → (b r - b j).fst ≠ 0)
    (T : DualNumber ℝ) :
    (∏ s : Fin p, (a s + T)) - (∏ r : Fin q, (b r + T)) =
      ∑ j : Fin q, (∏ s : Fin p, (a s - b j)) *
        ((∏ r ∈ Finset.univ.erase j, (b r + T)) *
          ∏ r ∈ Finset.univ.erase j, (b r - b j)⁻¹) := by
  subst hpq
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · let P : (DualNumber ℝ)[X] := linProd Finset.univ a - linProd Finset.univ b
    have hA : (linProd Finset.univ a).coeff p = 1 := coeff_linProd_fin_univ a
    have hB : (linProd Finset.univ b).coeff p = 1 := coeff_linProd_fin_univ b
    have hdegP : P.natDegree < p := by
      refine poly_natDegree_lt_of_coeff_eq_zero hp P fun n hn ↦ ?_
      rcases eq_or_lt_of_le hn with rfl | hlt
      · dsimp only [P]; rw [Polynomial.coeff_sub, hA, hB, sub_self]
      · dsimp only [P]; rw [Polynomial.coeff_sub,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [natDegree_linProd] using hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [natDegree_linProd] using hlt),
          sub_self]
    have hev_b : ∀ j : Fin p, (linProd Finset.univ b).eval (-b j) = 0 := fun j ↦ by
      rw [eval_linProd]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by ring)
    simpa [P, eval_linProd, hev_b, sub_eq_add_neg] using lagrange_eval_eq b hb_diff P hdegP T

private lemma lagrange_A_sub_linear_B_of_eq_succ {p q : ℕ} (hpq : p = q + 1)
    (a : Fin p → DualNumber ℝ) (b : Fin q → DualNumber ℝ)
    (hb_diff : ∀ j r : Fin q, j ≠ r → (b r - b j).fst ≠ 0) (T : DualNumber ℝ) :
    (∏ s : Fin p, (a s + T)) -
      (T + ((∑ s : Fin p, a s) - (∑ r : Fin q, b r))) * (∏ r : Fin q, (b r + T)) =
      ∑ j : Fin q, (∏ s : Fin p, (a s - b j)) *
        ((∏ r ∈ Finset.univ.erase j, (b r + T)) *
          ∏ r ∈ Finset.univ.erase j, (b r - b j)⁻¹) := by
  subst hpq
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp; ring
  · set S : DualNumber ℝ := (∑ s : Fin (q + 1), a s) - (∑ r : Fin q, b r)
    let PA : (DualNumber ℝ)[X] := linProd Finset.univ a
    let PB : (DualNumber ℝ)[X] := (X + C S) * linProd Finset.univ b
    let P : (DualNumber ℝ)[X] := PA - PB
    have hPA_deg : PA.natDegree = q + 1 := by simp [PA, natDegree_linProd]
    have hPB_monic : PB.Monic := (Polynomial.monic_X_add_C S).mul (monic_linProd _ _)
    have hPB_deg : PB.natDegree = q + 1 := by
      dsimp only [PB]
      rw [(Polynomial.monic_X_add_C S).natDegree_mul (monic_linProd _ _),
        Polynomial.natDegree_X_add_C, natDegree_linProd]; simp [add_comm]
    have hdeg_le : P.natDegree ≤ q + 1 :=
      (Polynomial.natDegree_sub_le PA PB).trans (max_le hPA_deg.le hPB_deg.le)
    have hcoeff_top : P.coeff (q + 1) = 0 := by
      have hA1 : PA.coeff (q + 1) = 1 := by rw [← hPA_deg]; exact (monic_linProd _ _).leadingCoeff
      have hB1 : PB.coeff (q + 1) = 1 := by rw [← hPB_deg]; exact hPB_monic.leadingCoeff
      rw [Polynomial.coeff_sub, hA1, hB1, sub_self]
    have hcoeff_q : P.coeff q = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      have hm' : m = q - 1 := by omega
      have h1 : PA.coeff q = ∑ s : Fin (q + 1), a s := by
        simpa [PA] using coeff_linProd_pred Finset.univ a (by simp)
      have hB0 : (linProd Finset.univ b).coeff q = 1 := coeff_linProd_fin_univ b
      have hXB : (X * linProd Finset.univ b).coeff q = ∑ r : Fin q, b r := by
        have hX1 : (X * linProd Finset.univ b).coeff q =
            (linProd Finset.univ b).coeff (q - 1) := by
          calc
            (X * linProd Finset.univ b).coeff q =
                (X * linProd Finset.univ b).coeff m.succ :=
              congrArg (fun n ↦ (X * linProd Finset.univ b).coeff n) hm
            _ = (linProd Finset.univ b).coeff m := Polynomial.coeff_X_mul _ _
            _ = (linProd Finset.univ b).coeff (q - 1) :=
              congrArg (fun n ↦ (linProd Finset.univ b).coeff n) hm'
        rw [hX1]
        simpa using coeff_linProd_pred Finset.univ b (by simpa using (by omega : 1 ≤ q))
      have h2 : PB.coeff q = S + ∑ r : Fin q, b r := by
        dsimp only [PB]
        rw [add_mul, Polynomial.coeff_add, hXB, Polynomial.coeff_C_mul, hB0, mul_one, add_comm]
      rw [Polynomial.coeff_sub, h1, h2]; dsimp only [S]; ring
    have hdegP : P.natDegree < q := by
      refine poly_natDegree_lt_of_coeff_eq_zero hq P fun n hn ↦ ?_
      by_cases hnq : n = q
      · subst hnq; exact hcoeff_q
      · by_cases hnq1 : n = q + 1
        · subst hnq1; exact hcoeff_top
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hev_b : ∀ j : Fin q, PB.eval (-b j) = 0 := fun j ↦ by
      simp only [PB, Polynomial.eval_mul, eval_linProd]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by ring), mul_zero]
    simpa [P, PA, PB, eval_linProd, hev_b, sub_eq_add_neg] using
      lagrange_eval_eq b hb_diff P hdegP T

/-! ### 3. Contiguous Function Relations (Section 6.1, Eqs. (6.16)–(6.22)) -/

/-- Auxiliary rational coefficient `U_j` appearing in the contiguous relations
Eqs. (6.17)–(6.19):
`U_j = (b_j)⁻¹ * (∏ s, (a_s - b_j)) * ∏_{s ≠ j} (b_s - b_j)⁻¹`. -/
@[expose]
noncomputable def dualHypergeomContigU {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (j : Fin q) : DualNumber ℝ :=
  (b j)⁻¹ * (∏ s : Fin p, (a s - b j)) * ∏ s ∈ Finset.univ.erase j, (b s - b j)⁻¹

theorem dualHypergeomContigU_def {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (j : Fin q) :
    dualHypergeomContigU a b j =
      (b j)⁻¹ * (∏ s : Fin p, (a s - b j)) * ∏ s ∈ Finset.univ.erase j, (b s - b j)⁻¹ :=
  rfl

/-- Auxiliary rational coefficient `W_{j,k}` appearing in the contiguous relations
Eqs. (6.20)–(6.21):
`W_{j,k} = (b_j)⁻¹ * (∏_{s ≠ j} (b_s - b_j)⁻¹) * ∏_{s ≠ k} (a_s - b_j)`. -/
@[expose]
noncomputable def dualHypergeomContigW {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (j : Fin q) (k : Fin p) : DualNumber ℝ :=
  (b j)⁻¹ * (∏ s ∈ Finset.univ.erase j, (b s - b j)⁻¹) *
    ∏ s ∈ Finset.univ.erase k, (a s - b j)

theorem dualHypergeomContigW_def {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (j : Fin q) (k : Fin p) :
    dualHypergeomContigW a b j k =
      (b j)⁻¹ * (∏ s ∈ Finset.univ.erase j, (b s - b j)⁻¹) *
        ∏ s ∈ Finset.univ.erase k, (a s - b j) :=
  rfl

private lemma ascPochhammer_succ_left_eval' (R : Type*) [CommSemiring R] (c : R) (k : ℕ) :
    (ascPochhammer R (k + 1)).eval c = c * (ascPochhammer R k).eval (c + 1) := by
  simp only [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_one]

private lemma prod_update_ascPochhammer {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → DualNumber ℝ) (i : ι) (hi : i ∈ s) (v : DualNumber ℝ) (k : ℕ) :
    (∏ r ∈ s, (ascPochhammer (DualNumber ℝ) k).eval (Function.update c i v r)) =
      (ascPochhammer (DualNumber ℝ) k).eval v *
        ∏ r ∈ s.erase i, (ascPochhammer (DualNumber ℝ) k).eval (c r) := by
  rw [← Finset.mul_prod_erase s _ hi, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

private lemma dualHypergeomCoeff_eq {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (k : ℕ) :
    dualHypergeomCoeff a b k =
      (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (a i)) *
        ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j)) * inl (k ! : ℝ))⁻¹ := rfl

private lemma dualHypergeomCoeff_update_a_add_one {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (i : Fin p) (k : ℕ) :
    a i * dualHypergeomCoeff (Function.update a i (a i + 1)) b k =
      (a i + (k : DualNumber ℝ)) * dualHypergeomCoeff a b k := by
  have hpoch : a i * (ascPochhammer (DualNumber ℝ) k).eval (a i + 1) =
      (ascPochhammer (DualNumber ℝ) k).eval (a i) * (a i + (k : DualNumber ℝ)) := by
    rw [← ascPochhammer_succ_left_eval', ascPochhammer_succ_eval]
  have hprod : a i * (∏ s : Fin p, (ascPochhammer (DualNumber ℝ) k).eval
      (Function.update a i (a i + 1) s)) =
      (a i + (k : DualNumber ℝ)) * ∏ s : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (a s) := by
    rw [prod_update_ascPochhammer Finset.univ a i (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc, hpoch]; ring
  simp only [dualHypergeomCoeff_eq, ← mul_assoc, hprod]

private lemma prod_pochhammer_mul_fac_fst_ne_zero {ι : Type*} (s : Finset ι)
    (c : ι → DualNumber ℝ) (hc : ∀ i ∈ s, ∀ m : ℕ, (c i).fst ≠ -(m : ℝ)) (k : ℕ) :
    ((∏ i ∈ s, (ascPochhammer (DualNumber ℝ) k).eval (c i)) * inl (k ! : ℝ)).fst ≠ 0 := by
  simp only [dual_fst_mul, fst_finset_prod', dualAscPochhammer_fst, fst_inl, mul_ne_zero_iff]
  refine ⟨?_, Nat.cast_ne_zero.mpr k.factorial_ne_zero⟩
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, _, hm⟩
  exact hc i hi m (by linarith)

private lemma dualHypergeomCoeff_update_b_sub_one {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (j : Fin q)
    (hb : ∀ r : Fin q, ∀ m : ℕ, (b r).fst ≠ -(m : ℝ)) (hbj : (b j).fst ≠ 1) (k : ℕ) :
    (b j - 1) * dualHypergeomCoeff a (Function.update b j (b j - 1)) k =
      (b j - 1 + (k : DualNumber ℝ)) * dualHypergeomCoeff a b k := by
  have hbj_ne : ∀ m : ℕ, (b j - 1).fst ≠ -(m : ℝ) := fun m ↦ by
    rcases m with _ | m
    · simp only [fst_sub, fst_one, Nat.cast_zero, neg_zero]; exact sub_ne_zero.mpr hbj
    · have hm := hb j m; simp only [fst_sub, fst_one]
      intro h; push_cast at hm h; apply hm; linarith
  have hrel : (b j - 1) * (ascPochhammer (DualNumber ℝ) k).eval (b j) =
      (b j - 1 + (k : DualNumber ℝ)) * (ascPochhammer (DualNumber ℝ) k).eval (b j - 1) := by
    have h1 := ascPochhammer_succ_left_eval' (DualNumber ℝ) (b j - 1) k
    rw [sub_add_cancel] at h1; rw [← h1, ascPochhammer_succ_eval]; ring
  have h1_fst : ((ascPochhammer (DualNumber ℝ) k).eval (b j - 1)).fst ≠ 0 :=
    dualAscPochhammer_fst_ne_zero fun m _ ↦ hbj_ne m
  have h2_fst : ((ascPochhammer (DualNumber ℝ) k).eval (b j)).fst ≠ 0 :=
    dualAscPochhammer_fst_ne_zero fun m _ ↦ hb j m
  have hinv_rel : (b j - 1) * ((ascPochhammer (DualNumber ℝ) k).eval (b j - 1))⁻¹ =
      (b j - 1 + (k : DualNumber ℝ)) * ((ascPochhammer (DualNumber ℝ) k).eval (b j))⁻¹ :=
    calc
      (b j - 1) * ((ascPochhammer (DualNumber ℝ) k).eval (b j - 1))⁻¹
          = ((b j - 1) * (ascPochhammer (DualNumber ℝ) k).eval (b j)) *
              (((ascPochhammer (DualNumber ℝ) k).eval (b j))⁻¹ *
                ((ascPochhammer (DualNumber ℝ) k).eval (b j - 1))⁻¹) := by
            rw [mul_assoc, ← mul_assoc ((ascPochhammer (DualNumber ℝ) k).eval (b j)),
              mul_inv_of_fst_ne_zero h2_fst, one_mul]
      _ = (b j - 1 + (k : DualNumber ℝ)) * ((ascPochhammer (DualNumber ℝ) k).eval (b j))⁻¹ := by
            rw [hrel, mul_assoc, mul_comm (((ascPochhammer (DualNumber ℝ) k).eval (b j))⁻¹),
              ← mul_assoc ((ascPochhammer (DualNumber ℝ) k).eval (b j - 1)),
              mul_inv_of_fst_ne_zero h1_fst, one_mul]
  have hden_upd : ((∏ r : Fin q, (ascPochhammer (DualNumber ℝ) k).eval
      (Function.update b j (b j - 1) r)) * inl (k ! : ℝ))⁻¹ =
      ((ascPochhammer (DualNumber ℝ) k).eval (b j - 1))⁻¹ *
        ((∏ r ∈ Finset.univ.erase j, (ascPochhammer (DualNumber ℝ) k).eval (b r)) *
          inl (k ! : ℝ))⁻¹ := by
    rw [prod_update_ascPochhammer Finset.univ b j (Finset.mem_univ j), mul_assoc, dual_mul_inv]
  have hden_orig : ((∏ r : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b r)) *
      inl (k ! : ℝ))⁻¹ =
      ((ascPochhammer (DualNumber ℝ) k).eval (b j))⁻¹ *
        ((∏ r ∈ Finset.univ.erase j, (ascPochhammer (DualNumber ℝ) k).eval (b r)) *
          inl (k ! : ℝ))⁻¹ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_assoc, dual_mul_inv]
  have hassoc : ∀ X Y Z : DualNumber ℝ, (b j - 1) * (X * (Y * Z)) = X * ((b j - 1) * Y) * Z :=
    fun _ _ _ ↦ by ring
  simp only [dualHypergeomCoeff_eq, hden_upd, hden_orig, hassoc, hinv_rel]; ring

/-- First contiguous relation (Eq. (6.15), TeX L491):
`(\widehat{a}_i - \widehat{a}_k) F =
 \widehat{a}_i F(\widehat{a}_i+) - \widehat{a}_k F(\widehat{a}_k+)`. -/
theorem dualHypergeom_contig_up_up {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) (i k : Fin p)
    (hconv : IsDualHypergeomAbsConv a b x)
    (hconv_i : IsDualHypergeomAbsConv (Function.update a i (a i + 1)) b x)
    (hconv_k : IsDualHypergeomAbsConv (Function.update a k (a k + 1)) b x) :
    (a i - a k) * dualHypergeom a b x =
      a i * dualHypergeom (Function.update a i (a i + 1)) b x -
        a k * dualHypergeom (Function.update a k (a k + 1)) b x := by
  rw [dualHypergeom_const_mul (a i - a k) a b x hconv,
    dualHypergeom_const_mul (a i) (Function.update a i (a i + 1)) b x hconv_i,
    dualHypergeom_const_mul (a k) (Function.update a k (a k + 1)) b x hconv_k,
    dualPowerSeries_sub_self (hconv_i.isDualSeriesSummable.const_mul (a i))
      (hconv_k.isDualSeriesSummable.const_mul (a k))]
  congr 1; funext m
  rw [dualHypergeomCoeff_update_a_add_one, dualHypergeomCoeff_update_a_add_one, ← sub_mul]
  congr 1; ring

/-- Second contiguous relation (Eq. (6.16), TeX L492):
`(\widehat{a}_i - \widehat{b}_j + 1) F =
 \widehat{a}_i F(\widehat{a}_i+) - (\widehat{b}_j - 1) F(\widehat{b}_j-)`. -/
theorem dualHypergeom_contig_up_down {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) (i : Fin p) (j : Fin q)
    (hb : ∀ r : Fin q, ∀ m : ℕ, (b r).fst ≠ -(m : ℝ)) (hbj : (b j).fst ≠ 1)
    (hconv : IsDualHypergeomAbsConv a b x)
    (hconv_i : IsDualHypergeomAbsConv (Function.update a i (a i + 1)) b x)
    (hconv_j : IsDualHypergeomAbsConv a (Function.update b j (b j - 1)) x) :
    (a i - b j + 1) * dualHypergeom a b x =
      a i * dualHypergeom (Function.update a i (a i + 1)) b x -
        (b j - 1) * dualHypergeom a (Function.update b j (b j - 1)) x := by
  rw [dualHypergeom_const_mul (a i - b j + 1) a b x hconv,
    dualHypergeom_const_mul (a i) (Function.update a i (a i + 1)) b x hconv_i,
    dualHypergeom_const_mul (b j - 1) a (Function.update b j (b j - 1)) x hconv_j,
    dualPowerSeries_sub_self (hconv_i.isDualSeriesSummable.const_mul (a i))
      (hconv_j.isDualSeriesSummable.const_mul (b j - 1))]
  congr 1; funext m
  rw [dualHypergeomCoeff_update_a_add_one, dualHypergeomCoeff_update_b_sub_one a b j hb hbj,
    ← sub_mul]
  congr 1; ring

private noncomputable def contigBaseCoeff {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (m : ℕ) : DualNumber ℝ :=
  (∏ s : Fin p, (ascPochhammer (DualNumber ℝ) m).eval (a s)) *
    ((∏ r : Fin q, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (b r)) * inl (m ! : ℝ))⁻¹

private lemma mul_inv_eq_factor_mul_inv (X Y Z W : DualNumber ℝ)
    (hZW : W = Z * Y) (hZ : Z.fst ≠ 0) :
    X * Y⁻¹ = Z * (X * W⁻¹) := by
  rw [hZW, dual_mul_inv]
  calc
    X * Y⁻¹ = (Z * Z⁻¹) * (X * Y⁻¹) := by rw [mul_inv_of_fst_ne_zero hZ, one_mul]
    _ = Z * (X * (Z⁻¹ * Y⁻¹)) := by ring

private lemma contigBase_den_inv {q : ℕ} (b : Fin q → DualNumber ℝ) (m : ℕ) :
    ((∏ r : Fin q, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (b r)) *
      inl (((m + 1)! : ℕ) : ℝ))⁻¹ =
      ((∏ r : Fin q, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (b r)) * inl (m ! : ℝ))⁻¹ *
        inl (((m + 1 : ℕ) : ℝ)⁻¹) := by
  have hfac : (inl (((m + 1)! : ℕ) : ℝ) : DualNumber ℝ) =
      inl (m ! : ℝ) * inl ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, inl_mul, mul_comm]
  have hinv : (inl ((m + 1 : ℕ) : ℝ) : DualNumber ℝ)⁻¹ = inl (((m + 1 : ℕ) : ℝ)⁻¹) := by
    ext <;> simp
  rw [hfac, ← mul_assoc, ← hinv, dual_mul_inv]

private lemma dualHypergeomCoeff_succ_eq_contigBase {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (m : ℕ) :
    dualHypergeomCoeff a b (m + 1) =
      (∏ s : Fin p, (a s + (m : DualNumber ℝ))) * inl (((m + 1 : ℕ) : ℝ)⁻¹) *
        contigBaseCoeff a b m := by
  have hnum : (∏ s : Fin p, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (a s)) =
      (∏ s : Fin p, (ascPochhammer (DualNumber ℝ) m).eval (a s)) *
        ∏ s : Fin p, (a s + (m : DualNumber ℝ)) := by
    simp_rw [ascPochhammer_succ_eval, Finset.prod_mul_distrib]
  simp only [dualHypergeomCoeff_eq, contigBaseCoeff, hnum, contigBase_den_inv b m]; ring

private lemma dualHypergeomCoeff_update_a_sub_one_succ_eq_contigBase {p q : ℕ}
    (a : Fin p → DualNumber ℝ) (b : Fin q → DualNumber ℝ) (k : Fin p) (m : ℕ) :
    dualHypergeomCoeff (Function.update a k (a k - 1)) b (m + 1) =
      (a k - 1) * (∏ s ∈ Finset.univ.erase k, (a s + (m : DualNumber ℝ))) *
        inl (((m + 1 : ℕ) : ℝ)⁻¹) * contigBaseCoeff a b m := by
  have hpoch_k : (ascPochhammer (DualNumber ℝ) (m + 1)).eval (a k - 1) =
      (a k - 1) * (ascPochhammer (DualNumber ℝ) m).eval (a k) := by
    have h := ascPochhammer_succ_left_eval' (DualNumber ℝ) (a k - 1) m
    rwa [sub_add_cancel] at h
  have hnum : (∏ s : Fin p, (ascPochhammer (DualNumber ℝ) (m + 1)).eval
      (Function.update a k (a k - 1) s)) =
      (a k - 1) * (∏ s ∈ Finset.univ.erase k, (a s + (m : DualNumber ℝ))) *
        ∏ s : Fin p, (ascPochhammer (DualNumber ℝ) m).eval (a s) := by
    rw [prod_update_ascPochhammer Finset.univ a k (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hpoch_k]
    simp_rw [ascPochhammer_succ_eval, Finset.prod_mul_distrib]; ring
  simp only [dualHypergeomCoeff_eq, contigBaseCoeff, hnum, contigBase_den_inv b m]; ring

private lemma dualHypergeomCoeff_update_b_add_one_eq_contigBase {p q : ℕ}
    (a : Fin p → DualNumber ℝ) (b : Fin q → DualNumber ℝ)
    (hb : ∀ r : Fin q, ∀ n : ℕ, (b r).fst ≠ -(n : ℝ)) (j : Fin q) (m : ℕ) :
    dualHypergeomCoeff a (Function.update b j (b j + 1)) m =
      b j * (∏ r ∈ Finset.univ.erase j, (b r + (m : DualNumber ℝ))) *
        contigBaseCoeff a b m := by
  have hZ : (b j * ∏ r ∈ Finset.univ.erase j, (b r + (m : DualNumber ℝ))).fst ≠ 0 := by
    rw [dual_fst_mul, fst_finset_prod', mul_ne_zero_iff, Finset.prod_ne_zero_iff]
    refine ⟨by simpa using hb j 0, fun r _ ↦ ?_⟩
    have := hb r m; simp only [fst_add, fst_natCast]; exact fun h ↦ this (by linarith)
  have hZW : (∏ r : Fin q, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (b r)) * inl (m ! : ℝ) =
      (b j * ∏ r ∈ Finset.univ.erase j, (b r + (m : DualNumber ℝ))) *
        ((∏ r : Fin q, (ascPochhammer (DualNumber ℝ) m).eval
          (Function.update b j (b j + 1) r)) * inl (m ! : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      prod_update_ascPochhammer Finset.univ b j (Finset.mem_univ j),
      ascPochhammer_succ_left_eval']
    simp_rw [ascPochhammer_succ_eval, Finset.prod_mul_distrib]; ring
  exact mul_inv_eq_factor_mul_inv _ _ _ _ hZW hZ

private lemma dualHypergeomCoeff_eq_contigBase {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb : ∀ r : Fin q, ∀ n : ℕ, (b r).fst ≠ -(n : ℝ)) (m : ℕ) :
    dualHypergeomCoeff a b m =
      (∏ r : Fin q, (b r + (m : DualNumber ℝ))) * contigBaseCoeff a b m := by
  have hZ : (∏ r : Fin q, (b r + (m : DualNumber ℝ))).fst ≠ 0 := by
    rw [fst_finset_prod', Finset.prod_ne_zero_iff]
    intro r _; have := hb r m; simp only [fst_add, fst_natCast]; exact fun h ↦ this (by linarith)
  have hZW : (∏ r : Fin q, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (b r)) * inl (m ! : ℝ) =
      (∏ r : Fin q, (b r + (m : DualNumber ℝ))) *
        ((∏ r : Fin q, (ascPochhammer (DualNumber ℝ) m).eval (b r)) * inl (m ! : ℝ)) := by
    simp_rw [ascPochhammer_succ_eval, Finset.prod_mul_distrib]; ring
  exact mul_inv_eq_factor_mul_inv _ _ _ _ hZW hZ

private lemma contigFactor_mul_coeff_update_b_add_one {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb : ∀ r : Fin q, ∀ n : ℕ, (b r).fst ≠ -(n : ℝ))
    (s₀ : Finset (Fin p)) (j : Fin q) (m : ℕ) :
    ((b j)⁻¹ * (∏ s ∈ s₀, (a s - b j)) * ∏ r ∈ Finset.univ.erase j, (b r - b j)⁻¹) *
      dualHypergeomCoeff a (Function.update b j (b j + 1)) m =
      (∏ s ∈ s₀, (a s - b j)) *
        ((∏ r ∈ Finset.univ.erase j, (b r + (m : DualNumber ℝ))) *
          ∏ r ∈ Finset.univ.erase j, (b r - b j)⁻¹) * contigBaseCoeff a b m := by
  have hbj_fst : (b j).fst ≠ 0 := by simpa using hb j 0
  rw [dualHypergeomCoeff_update_b_add_one_eq_contigBase a b hb j m]
  have h1 : (b j)⁻¹ * (∏ s ∈ s₀, (a s - b j)) * (∏ r ∈ Finset.univ.erase j, (b r - b j)⁻¹) *
      (b j * (∏ r ∈ Finset.univ.erase j, (b r + (m : DualNumber ℝ))) * contigBaseCoeff a b m) =
      ((b j)⁻¹ * b j) * ((∏ s ∈ s₀, (a s - b j)) *
        ((∏ r ∈ Finset.univ.erase j, (b r + (m : DualNumber ℝ))) *
          ∏ r ∈ Finset.univ.erase j, (b r - b j)⁻¹) * contigBaseCoeff a b m) := by ring
  rw [h1, inv_mul_of_fst_ne_zero hbj_fst, one_mul]

private lemma dualHypergeom_x_sum_contig {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) (w : Fin q → DualNumber ℝ)
    (hconv_b : ∀ j : Fin q, IsDualHypergeomAbsConv a (Function.update b j (b j + 1)) x) :
    IsDualSeriesSummable (fun n ↦ match n with
      | 0 => 0
      | m + 1 =>
        ∑ j : Fin q, w j * dualHypergeomCoeff a (Function.update b j (b j + 1)) m) x ∧
    x * ∑ j : Fin q, w j * dualHypergeom a (Function.update b j (b j + 1)) x =
      dualPowerSeries (fun n ↦ match n with
        | 0 => 0
        | m + 1 =>
          ∑ j : Fin q, w j * dualHypergeomCoeff a (Function.update b j (b j + 1)) m) x := by
  let d : Fin q → ℕ → DualNumber ℝ := fun j n ↦ match n with
    | 0 => 0
    | m + 1 => w j * dualHypergeomCoeff a (Function.update b j (b j + 1)) m
  have hd : ∀ j ∈ Finset.univ, IsDualSeriesSummable (d j) x := fun j _ ↦
    ((hconv_b j).isDualSeriesSummable.const_mul (w j)).shift
  have hcomm : (fun n ↦ ∑ j : Fin q, d j n) = fun n ↦ match n with
      | 0 => 0
      | m + 1 => ∑ j : Fin q, w j * dualHypergeomCoeff a (Function.update b j (b j + 1)) m :=
    funext fun n ↦ by cases n <;> simp [d]
  refine ⟨hcomm ▸ IsDualSeriesSummable.finset_sum Finset.univ d x hd, ?_⟩
  rw [Finset.mul_sum]
  simp_rw [fun j ↦ dualHypergeom_x_mul_const_mul (w j) a (Function.update b j (b j + 1)) x
    (hconv_b j)]
  rw [dualPowerSeries_sum_eq Finset.univ d x hd, hcomm]

private lemma inl_succ_mul_inv (m : ℕ) :
    (inl ((m + 1 : ℕ) : ℝ) : DualNumber ℝ) * inl (((m + 1 : ℕ) : ℝ)⁻¹) = 1 := by
  rw [← inl_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), inl_one]

private lemma contigU_succ_coeff_step {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (i : Fin p) (m : ℕ) :
    a i * dualHypergeomCoeff (Function.update a i (a i + 1)) b (m + 1) -
      (∏ s : Fin p, (a s + (m : DualNumber ℝ))) * contigBaseCoeff a b m =
      a i * dualHypergeomCoeff a b (m + 1) := by
  rw [dualHypergeomCoeff_update_a_add_one, dualHypergeomCoeff_succ_eq_contigBase a b m,
    show ((m + 1 : ℕ) : DualNumber ℝ) = inl ((m + 1 : ℕ) : ℝ) by simp]
  linear_combination ((∏ s : Fin p, (a s + (m : DualNumber ℝ))) * contigBaseCoeff a b m) *
    inl_succ_mul_inv m

private lemma dualHypergeom_contig_U_aux {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) (i : Fin p)
    (hb : ∀ r : Fin q, ∀ n : ℕ, (b r).fst ≠ -(n : ℝ))
    (hconv_i : IsDualHypergeomAbsConv (Function.update a i (a i + 1)) b x)
    (hconv_b : ∀ j : Fin q, IsDualHypergeomAbsConv a (Function.update b j (b j + 1)) x)
    (C : ℕ → DualNumber ℝ)
    (hC : ∀ m : ℕ, (∑ j : Fin q, (∏ s : Fin p, (a s - b j)) *
      ((∏ r ∈ Finset.univ.erase j, (b r + (m : DualNumber ℝ))) *
        ∏ r ∈ Finset.univ.erase j, (b r - b j)⁻¹)) =
      (∏ s : Fin p, (a s + (m : DualNumber ℝ))) - C m) :
    a i * dualHypergeom (Function.update a i (a i + 1)) b x -
      x * ∑ j : Fin q, dualHypergeomContigU a b j *
        dualHypergeom a (Function.update b j (b j + 1)) x =
      dualPowerSeries (fun k ↦ match k with
        | 0 => a i
        | m + 1 => a i * dualHypergeomCoeff a b (m + 1) + C m * contigBaseCoeff a b m) x := by
  obtain ⟨hdU, hsum_U⟩ := dualHypergeom_x_sum_contig a b x (dualHypergeomContigU a b) hconv_b
  rw [dualHypergeom_const_mul (a i) (Function.update a i (a i + 1)) b x hconv_i, hsum_U,
    dualPowerSeries_sub_self (hconv_i.isDualSeriesSummable.const_mul (a i)) hdU]
  congr 1; funext k
  cases k with
  | zero => simp
  | succ m =>
    dsimp only
    have hsum : (∑ j : Fin q, dualHypergeomContigU a b j *
        dualHypergeomCoeff a (Function.update b j (b j + 1)) m) =
        ((∏ s : Fin p, (a s + (m : DualNumber ℝ))) - C m) * contigBaseCoeff a b m := by
      simp only [dualHypergeomContigU,
        contigFactor_mul_coeff_update_b_add_one a b hb Finset.univ, ← Finset.sum_mul, hC m]
    have hstep := contigU_succ_coeff_step a b i m
    rw [hsum, sub_mul]; linear_combination hstep

/-- Third contiguous relation (Eq. (6.17), TeX L496, for `p < q`):
`\widehat{a}_i F =
 \widehat{a}_i F(\widehat{a}_i+) - \widehat{x} \sum_{j=1}^q U_j F(\widehat{b}_j+)`. -/
theorem dualHypergeom_contig_U_of_lt {p q : ℕ} (hpq : p < q) (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) (i : Fin p)
    (hb : ∀ r : Fin q, ∀ n : ℕ, (b r).fst ≠ -(n : ℝ))
    (hb_diff : ∀ j r : Fin q, j ≠ r → (b r - b j).fst ≠ 0)
    (hconv : IsDualHypergeomAbsConv a b x)
    (hconv_i : IsDualHypergeomAbsConv (Function.update a i (a i + 1)) b x)
    (hconv_b : ∀ j : Fin q, IsDualHypergeomAbsConv a (Function.update b j (b j + 1)) x) :
    a i * dualHypergeom a b x =
      a i * dualHypergeom (Function.update a i (a i + 1)) b x -
        x * ∑ j : Fin q, dualHypergeomContigU a b j *
          dualHypergeom a (Function.update b j (b j + 1)) x := by
  rw [dualHypergeom_contig_U_aux a b x i hb hconv_i hconv_b (fun _ ↦ 0) (fun m ↦ by
      rw [sub_zero]; exact (lagrange_A_of_lt hpq a b hb_diff (m : DualNumber ℝ)).symm),
    dualHypergeom_const_mul (a i) a b x hconv]
  congr 1; funext k; cases k <;> simp

/-- Fourth contiguous relation (Eq. (6.18), TeX L497, for `p = q`):
`(\widehat{a}_i + \widehat{x}) F =
 \widehat{a}_i F(\widehat{a}_i+) - \widehat{x} \sum_{j=1}^q U_j F(\widehat{b}_j+)`. -/
theorem dualHypergeom_contig_U_of_eq {p q : ℕ} (hpq : p = q) (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) (i : Fin p)
    (hb : ∀ r : Fin q, ∀ n : ℕ, (b r).fst ≠ -(n : ℝ))
    (hb_diff : ∀ j r : Fin q, j ≠ r → (b r - b j).fst ≠ 0)
    (hconv : IsDualHypergeomAbsConv a b x)
    (hconv_i : IsDualHypergeomAbsConv (Function.update a i (a i + 1)) b x)
    (hconv_b : ∀ j : Fin q, IsDualHypergeomAbsConv a (Function.update b j (b j + 1)) x) :
    (a i + x) * dualHypergeom a b x =
      a i * dualHypergeom (Function.update a i (a i + 1)) b x -
        x * ∑ j : Fin q, dualHypergeomContigU a b j *
          dualHypergeom a (Function.update b j (b j + 1)) x := by
  have hX_mul : x * dualHypergeom a b x =
      dualPowerSeries (fun k ↦ match k with | 0 => 0 | m + 1 => dualHypergeomCoeff a b m) x := by
    simpa [one_mul] using dualHypergeom_x_mul_const_mul 1 a b x hconv
  rw [dualHypergeom_contig_U_aux a b x i hb hconv_i hconv_b
      (fun m ↦ ∏ r : Fin q, (b r + (m : DualNumber ℝ)))
      (fun m ↦ (lagrange_A_sub_B_of_eq hpq a b hb_diff (m : DualNumber ℝ)).symm),
    add_mul, dualHypergeom_const_mul (a i) a b x hconv, hX_mul,
    dualPowerSeries_add_self (hconv.isDualSeriesSummable.const_mul (a i))
      hconv.isDualSeriesSummable.shift]
  congr 1; funext k
  cases k with
  | zero => simp
  | succ m => simp [dualHypergeomCoeff_eq_contigBase a b hb m]

/-- Fifth contiguous relation (Eq. (6.19), TeX L498–499, for `p = q + 1`):
`[(1 - \widehat{x})\widehat{a}_i + (\sum \widehat{a}_s - \sum \widehat{b}_r)\widehat{x}] F =
 (1 - \widehat{x})\widehat{a}_i F(\widehat{a}_i+) - \widehat{x} \sum_{j=1}^q U_j F(\widehat{b}_j+)`.
-/
theorem dualHypergeom_contig_U_of_eq_succ {p q : ℕ} (hpq : p = q + 1)
    (a : Fin p → DualNumber ℝ) (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) (i : Fin p)
    (hb : ∀ r : Fin q, ∀ n : ℕ, (b r).fst ≠ -(n : ℝ))
    (hb_diff : ∀ j r : Fin q, j ≠ r → (b r - b j).fst ≠ 0)
    (hconv : IsDualHypergeomAbsConv a b x)
    (hconv_i : IsDualHypergeomAbsConv (Function.update a i (a i + 1)) b x)
    (hconv_b : ∀ j : Fin q, IsDualHypergeomAbsConv a (Function.update b j (b j + 1)) x) :
    ((1 - x) * a i + ((∑ s : Fin p, a s) - (∑ r : Fin q, b r)) * x) *
        dualHypergeom a b x =
      (1 - x) * a i * dualHypergeom (Function.update a i (a i + 1)) b x -
        x * ∑ j : Fin q, dualHypergeomContigU a b j *
          dualHypergeom a (Function.update b j (b j + 1)) x := by
  set S : DualNumber ℝ := (∑ s : Fin p, a s) - (∑ r : Fin q, b r)
  have hrearr : ((1 - x) * a i + S * x) * dualHypergeom a b x -
      (1 - x) * a i * dualHypergeom (Function.update a i (a i + 1)) b x =
      (a i * dualHypergeom a b x + x * ((S - a i) * dualHypergeom a b x) +
        x * (a i * dualHypergeom (Function.update a i (a i + 1)) b x)) -
      a i * dualHypergeom (Function.update a i (a i + 1)) b x := by ring
  have hgoal : a i * dualHypergeom a b x + x * ((S - a i) * dualHypergeom a b x) +
      x * (a i * dualHypergeom (Function.update a i (a i + 1)) b x) =
      a i * dualHypergeom (Function.update a i (a i + 1)) b x -
        x * ∑ j : Fin q, dualHypergeomContigU a b j *
          dualHypergeom a (Function.update b j (b j + 1)) x := by
    rw [dualHypergeom_contig_U_aux a b x i hb hconv_i hconv_b
        (fun m ↦ ((m : DualNumber ℝ) + S) * ∏ r : Fin q, (b r + (m : DualNumber ℝ)))
        (fun m ↦ (lagrange_A_sub_linear_B_of_eq_succ hpq a b hb_diff (m : DualNumber ℝ)).symm),
      dualHypergeom_const_mul (a i) a b x hconv,
      dualHypergeom_x_mul_const_mul (S - a i) a b x hconv,
      dualHypergeom_x_mul_const_mul (a i) (Function.update a i (a i + 1)) b x hconv_i,
      dualPowerSeries_add_self (hconv.isDualSeriesSummable.const_mul (a i))
        (hconv.isDualSeriesSummable.const_mul (S - a i)).shift,
      dualPowerSeries_add_self
        ((hconv.isDualSeriesSummable.const_mul (a i)).add
          (hconv.isDualSeriesSummable.const_mul (S - a i)).shift)
        (hconv_i.isDualSeriesSummable.const_mul (a i)).shift]
    congr 1; funext k; cases k with
    | zero => simp
    | succ m =>
      dsimp only
      rw [dualHypergeomCoeff_update_a_add_one, dualHypergeomCoeff_eq_contigBase a b hb m]; ring
  linear_combination hrearr + hgoal

private noncomputable def eraseFinElem {p : ℕ} (a : Fin p → DualNumber ℝ) (k : Fin p) :
    Fin (p - 1) → DualNumber ℝ := fun s ↦
  a ((Finset.univ.erase k).orderIsoOfFin
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]) s)

private lemma prod_eraseFinElem {p : ℕ} (a : Fin p → DualNumber ℝ) (k : Fin p) (T : DualNumber ℝ) :
    (∏ s ∈ Finset.univ.erase k, (a s + T)) = ∏ s : Fin (p - 1), (eraseFinElem a k s + T) := by
  let e := (Finset.univ.erase k).orderIsoOfFin
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin])
  rw [← Finset.prod_coe_sort (Finset.univ.erase k) fun s ↦ a s + T]
  exact (Equiv.prod_comp e.toEquiv fun s ↦ a s + T).symm

private lemma contigW_succ_coeff_step {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (k : Fin p) (m : ℕ) :
    dualHypergeomCoeff a b (m + 1) =
      dualHypergeomCoeff (Function.update a k (a k - 1)) b (m + 1) +
        (∏ s ∈ Finset.univ.erase k, (a s + (m : DualNumber ℝ))) * contigBaseCoeff a b m := by
  have hprod_a : (∏ s : Fin p, (a s + (m : DualNumber ℝ))) =
      (a k + (m : DualNumber ℝ)) * ∏ s ∈ Finset.univ.erase k, (a s + (m : DualNumber ℝ)) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
  have hstep : a k + (m : DualNumber ℝ) = a k - 1 + inl ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_succ, inl_add, inl_one, TrivSqZeroExt.inl_natCast]; ring
  rw [dualHypergeomCoeff_update_a_sub_one_succ_eq_contigBase a b k m,
    dualHypergeomCoeff_succ_eq_contigBase a b m, hprod_a, hstep]
  linear_combination ((∏ s ∈ Finset.univ.erase k, (a s + (m : DualNumber ℝ))) *
    contigBaseCoeff a b m) * inl_succ_mul_inv m

private lemma dualHypergeom_contig_W_aux {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) (k : Fin p)
    (hb : ∀ r : Fin q, ∀ n : ℕ, (b r).fst ≠ -(n : ℝ))
    (hconv_k : IsDualHypergeomAbsConv (Function.update a k (a k - 1)) b x)
    (hconv_b : ∀ j : Fin q, IsDualHypergeomAbsConv a (Function.update b j (b j + 1)) x)
    (C : ℕ → DualNumber ℝ)
    (hC : ∀ m : ℕ, (∑ j : Fin q, (∏ s : Fin (p - 1), (eraseFinElem a k s - b j)) *
      ((∏ r ∈ Finset.univ.erase j, (b r + (m : DualNumber ℝ))) *
        ∏ r ∈ Finset.univ.erase j, (b r - b j)⁻¹)) =
      (∏ s : Fin (p - 1), (eraseFinElem a k s + (m : DualNumber ℝ))) - C m) :
    dualHypergeom (Function.update a k (a k - 1)) b x +
      x * ∑ j : Fin q, dualHypergeomContigW a b j k *
        dualHypergeom a (Function.update b j (b j + 1)) x =
      dualPowerSeries (fun n ↦ match n with
        | 0 => 1
        | m + 1 => dualHypergeomCoeff a b (m + 1) - C m * contigBaseCoeff a b m) x := by
  obtain ⟨hdW, hsum_W⟩ :=
    dualHypergeom_x_sum_contig a b x (fun j ↦ dualHypergeomContigW a b j k) hconv_b
  rw [hsum_W, show dualHypergeom (Function.update a k (a k - 1)) b =
      dualPowerSeries (dualHypergeomCoeff (Function.update a k (a k - 1)) b) from rfl,
    dualPowerSeries_add_self hconv_k.isDualSeriesSummable hdW]
  congr 1; funext n
  cases n with
  | zero => simp
  | succ m =>
    dsimp only
    have hW_eq : ∀ j : Fin q, dualHypergeomContigW a b j k =
        (b j)⁻¹ * (∏ s ∈ Finset.univ.erase k, (a s - b j)) *
          ∏ r ∈ Finset.univ.erase j, (b r - b j)⁻¹ := fun j ↦ by
      rw [dualHypergeomContigW]; ring
    have hprod_b : ∀ j : Fin q, (∏ s ∈ Finset.univ.erase k, (a s - b j)) =
        ∏ s : Fin (p - 1), (eraseFinElem a k s - b j) := fun j ↦ by
      simpa [sub_eq_add_neg] using prod_eraseFinElem a k (-b j)
    have hprod_a : (∏ s ∈ Finset.univ.erase k, (a s + (m : DualNumber ℝ))) =
        ∏ s : Fin (p - 1), (eraseFinElem a k s + (m : DualNumber ℝ)) :=
      prod_eraseFinElem a k m
    have hsum : (∑ j : Fin q, dualHypergeomContigW a b j k *
        dualHypergeomCoeff a (Function.update b j (b j + 1)) m) =
        ((∏ s ∈ Finset.univ.erase k, (a s + (m : DualNumber ℝ))) - C m) *
          contigBaseCoeff a b m := by
      simp_rw [hW_eq, contigFactor_mul_coeff_update_b_add_one a b hb (Finset.univ.erase k),
        hprod_b]
      rw [← Finset.sum_mul, hC m, ← hprod_a]
    have hstep := contigW_succ_coeff_step a b k m
    rw [hsum, sub_mul]; linear_combination -hstep

/-- Sixth contiguous relation (Eq. (6.20), TeX L505, for `p ≤ q`):
`F = F(\widehat{a}_k-) + \widehat{x} \sum_{j=1}^q W_{j,k} F(\widehat{b}_j+)`.
-/
theorem dualHypergeom_contig_W_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) (k : Fin p)
    (hb : ∀ r : Fin q, ∀ n : ℕ, (b r).fst ≠ -(n : ℝ))
    (hb_diff : ∀ j r : Fin q, j ≠ r → (b r - b j).fst ≠ 0)
    (hconv : IsDualHypergeomAbsConv a b x)
    (hconv_k : IsDualHypergeomAbsConv (Function.update a k (a k - 1)) b x)
    (hconv_b : ∀ j : Fin q, IsDualHypergeomAbsConv a (Function.update b j (b j + 1)) x) :
    dualHypergeom a b x =
      dualHypergeom (Function.update a k (a k - 1)) b x +
        x * ∑ j : Fin q, dualHypergeomContigW a b j k *
          dualHypergeom a (Function.update b j (b j + 1)) x := by
  have _ := hconv
  have hp_lt : p - 1 < q := by have := Fin.pos k; omega
  rw [dualHypergeom_contig_W_aux a b x k hb hconv_k hconv_b (fun _ ↦ 0) (fun m ↦ by
    rw [sub_zero]
    exact (lagrange_A_of_lt hp_lt (eraseFinElem a k) b hb_diff (m : DualNumber ℝ)).symm)]
  change dualPowerSeries (dualHypergeomCoeff a b) x = _
  congr 1; funext n; cases n <;> simp

/-- Seventh contiguous relation (Eq. (6.21), TeX L507, for `p = q + 1`):
`(1 - \widehat{x}) F = F(\widehat{a}_k-) + \widehat{x} \sum_{j=1}^q W_{j,k} F(\widehat{b}_j+)`.
-/
theorem dualHypergeom_contig_W_of_eq_succ {p q : ℕ} (hpq : p = q + 1)
    (a : Fin p → DualNumber ℝ) (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) (k : Fin p)
    (hb : ∀ r : Fin q, ∀ n : ℕ, (b r).fst ≠ -(n : ℝ))
    (hb_diff : ∀ j r : Fin q, j ≠ r → (b r - b j).fst ≠ 0)
    (hconv : IsDualHypergeomAbsConv a b x)
    (hconv_k : IsDualHypergeomAbsConv (Function.update a k (a k - 1)) b x)
    (hconv_b : ∀ j : Fin q, IsDualHypergeomAbsConv a (Function.update b j (b j + 1)) x) :
    (1 - x) * dualHypergeom a b x =
      dualHypergeom (Function.update a k (a k - 1)) b x +
        x * ∑ j : Fin q, dualHypergeomContigW a b j k *
          dualHypergeom a (Function.update b j (b j + 1)) x := by
  have hp_eq : p - 1 = q := by omega
  have hX_mul : x * dualHypergeom a b x =
      dualPowerSeries (fun n ↦ match n with | 0 => 0 | m + 1 => dualHypergeomCoeff a b m) x := by
    simpa [one_mul] using dualHypergeom_x_mul_const_mul 1 a b x hconv
  rw [dualHypergeom_contig_W_aux a b x k hb hconv_k hconv_b
      (fun m ↦ ∏ r : Fin q, (b r + (m : DualNumber ℝ)))
      (fun m ↦ (lagrange_A_sub_B_of_eq hp_eq (eraseFinElem a k) b hb_diff (m : DualNumber ℝ)).symm),
    sub_mul, one_mul, hX_mul,
    show dualHypergeom a b = dualPowerSeries (dualHypergeomCoeff a b) from rfl,
    dualPowerSeries_sub_self hconv.isDualSeriesSummable hconv.isDualSeriesSummable.shift]
  congr 1; funext n
  cases n with
  | zero => simp
  | succ m => simp [dualHypergeomCoeff_eq_contigBase a b hb m]

/-! ### 4. Theorem 6.2: Euler-Type Integral Representations (Eqs. (6.25)–(6.27)) -/

private lemma integrableOn_rpow_mul_one_sub_rpow_Ioo {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ (y - 1)) (Set.Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := 0) (b := 1) zero_le_one).mp
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hx hy ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩)

private lemma abs_log_le_inv_mul_rpow_neg {t δ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hδ : 0 < δ) :
    |Real.log t| ≤ δ⁻¹ * t ^ (-δ) := by
  have h1 : -δ * Real.log t ≤ t ^ (-δ) := by
    have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (-δ))
    rw [Real.log_rpow ht0] at h0; linarith
  rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1.le), ← div_eq_inv_mul, le_div_iff₀' hδ]; linarith

private lemma integrableOn_rpow_mul_one_sub_rpow_mul_logs_Ioo {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ (y - 1) * Real.log t) (Set.Ioo 0 1) ∧
    IntegrableOn (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ (y - 1) * Real.log (1 - t))
      (Set.Ioo 0 1) := by
  have hm : ∀ g : ℝ → ℝ, Measurable g →
      AEStronglyMeasurable (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ (y - 1) * g t)
        (volume.restrict (Set.Ioo 0 1)) := fun g hg ↦
    (((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul
      hg).aestronglyMeasurable
  refine ⟨((integrableOn_rpow_mul_one_sub_rpow_Ioo (half_pos hx) hy).const_mul (x / 2)⁻¹).mono'
      (hm Real.log Real.measurable_log) ?_,
    ((integrableOn_rpow_mul_one_sub_rpow_Ioo hx (half_pos hy)).const_mul (y / 2)⁻¹).mono'
      (hm (fun t ↦ Real.log (1 - t))
        (Real.measurable_log.comp (measurable_const.sub measurable_id))) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
      abs_of_pos (Real.rpow_pos_of_pos ht1 _)]
    refine (mul_le_mul_of_nonneg_left (abs_log_le_inv_mul_rpow_neg ht.1 ht.2 (half_pos hx))
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg ht1.le _))).trans_eq ?_
    rw [show (x / 2)⁻¹ * (t ^ (x / 2 - 1) * (1 - t) ^ (y - 1)) =
      (x / 2)⁻¹ * ((t ^ (-(x / 2)) * t ^ (x - 1)) * (1 - t) ^ (y - 1)) by
        rw [← Real.rpow_add ht.1, show -(x / 2) + (x - 1) = x / 2 - 1 by ring]]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
      abs_of_pos (Real.rpow_pos_of_pos ht1 _)]
    refine (mul_le_mul_of_nonneg_left
      (abs_log_le_inv_mul_rpow_neg ht1 (by linarith [ht.1]) (half_pos hy))
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg ht1.le _))).trans_eq ?_
    rw [show (y / 2)⁻¹ * (t ^ (x - 1) * (1 - t) ^ (y / 2 - 1)) =
      (y / 2)⁻¹ * (t ^ (x - 1) * ((1 - t) ^ (-(y / 2)) * (1 - t) ^ (y - 1))) by
        rw [← Real.rpow_add ht1, show -(y / 2) + (y - 1) = y / 2 - 1 by ring]]; ring

private lemma dualHypergeomCoeff_succ_eq_dualBeta {p q : ℕ}
    (a : Fin (p + 1) → DualNumber ℝ) (b : Fin (q + 1) → DualNumber ℝ)
    (ha0 : 0 < (a 0).fst) (hba0 : 0 < (b 0 - a 0).fst) (k : ℕ) :
    dualHypergeomCoeff a b k =
      dualDiv (dualGamma (b 0)) (dualGamma (a 0) * dualGamma (b 0 - a 0)) *
        (dualBeta (a 0 + k) (b 0 - a 0) * dualHypergeomCoeff (Fin.tail a) (Fin.tail b) k) := by
  have hb0 : 0 < (b 0).fst := by simp only [fst_sub] at hba0; linarith
  have ha0_ne : ∀ m : ℕ, (a 0).fst ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb0_ne : ∀ m : ℕ, (b 0).fst ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGa := dualGamma_fst_ne_zero ha0_ne
  have hGb := dualGamma_fst_ne_zero hb0_ne
  have hGba : (dualGamma (b 0 - a 0)).fst ≠ 0 :=
    dualGamma_fst_ne_zero fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hPb := dualAscPochhammer_fst_ne_zero (k := k) fun m _ ↦ hb0_ne m
  have hdiv_eq : ∀ u v : DualNumber ℝ, dualDiv u v = u * v⁻¹ := fun _ _ ↦ rfl
  have hbeta_eq : ∀ u v : DualNumber ℝ,
      dualBeta u v = dualDiv (dualGamma u * dualGamma v) (dualGamma (u + v)) := fun _ _ ↦ rfl
  have hbeta : dualDiv (dualGamma (b 0)) (dualGamma (a 0) * dualGamma (b 0 - a 0)) *
      dualBeta (a 0 + k) (b 0 - a 0) =
      (ascPochhammer (DualNumber ℝ) k).eval (a 0) *
        ((ascPochhammer (DualNumber ℝ) k).eval (b 0))⁻¹ := by
    rw [hbeta_eq, hdiv_eq, hdiv_eq, show a 0 + k + (b 0 - a 0) = b 0 + k by ring,
      dualGamma_add_nat ha0_ne k, dualGamma_add_nat hb0_ne k, dual_mul_inv, dual_mul_inv]
    have hrearr : ∀ P1 P2 : DualNumber ℝ,
        dualGamma (b 0) * ((dualGamma (a 0))⁻¹ * (dualGamma (b 0 - a 0))⁻¹) *
          (P1 * dualGamma (a 0) * dualGamma (b 0 - a 0) * (P2 * (dualGamma (b 0))⁻¹)) =
        P1 * P2 * ((dualGamma (a 0) * (dualGamma (a 0))⁻¹) *
          (dualGamma (b 0) * (dualGamma (b 0))⁻¹) *
          (dualGamma (b 0 - a 0) * (dualGamma (b 0 - a 0))⁻¹)) := fun _ _ ↦ by ring
    rw [hrearr, mul_inv_of_fst_ne_zero hGa, mul_inv_of_fst_ne_zero hGb,
      mul_inv_of_fst_ne_zero hGba]; ring
  rw [← mul_assoc, hbeta]
  simp only [dualHypergeomCoeff_eq, Fin.prod_univ_succ, mul_assoc, dual_mul_inv, Fin.tail_def]; ring

private lemma isDualHypergeomAbsConv_tail {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin (p + 1) → DualNumber ℝ) (b : Fin (q + 1) → DualNumber ℝ)
    (hb_tail : ∀ j : Fin q, ∀ m : ℕ, (Fin.tail b j).fst ≠ -(m : ℝ))
    {y : DualNumber ℝ} (hy : p ≤ q ∨ dualAbs y < 1) :
    IsDualHypergeomAbsConv (Fin.tail a) (Fin.tail b) y := by
  by_cases hpq_le : p ≤ q
  · exact dualHypergeom_absConv_of_le hpq_le (Fin.tail a) (Fin.tail b) hb_tail y
  · have hp_eq : p = q + 1 := by omega
    subst hp_eq
    exact dualHypergeom_absConv_of_eq_succ_of_lt (Fin.tail a) (Fin.tail b) hb_tail
      (hy.resolve_left hpq_le)

private lemma isDualHypergeomAbsConv_tail_mul_inl {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin (p + 1) → DualNumber ℝ) (b : Fin (q + 1) → DualNumber ℝ)
    (hb_tail : ∀ j : Fin q, ∀ m : ℕ, (Fin.tail b j).fst ≠ -(m : ℝ))
    {x : DualNumber ℝ} (hx : p ≤ q ∨ dualAbs x < 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsDualHypergeomAbsConv (Fin.tail a) (Fin.tail b) (inl t * x) :=
  isDualHypergeomAbsConv_tail hpq a b hb_tail <| hx.imp_right fun hx_lt ↦ by
    rw [dualAbs_mul, dualAbs_inl, abs_of_pos ht0]; nlinarith [ht1, dualAbs_nonneg x]

private noncomputable def eulerWeightIoo (u v : DualNumber ℝ) (t : ℝ) : DualNumber ℝ :=
  rpowDual t (u - 1) * rpowDual (1 - t) (v - 1)

private lemma integrableOn_eulerWeightIoo (u v : DualNumber ℝ) (hu : 0 < u.fst) (hv : 0 < v.fst) :
    IntegrableOn (fun t : ℝ ↦ (eulerWeightIoo u v t).fst) (Set.Ioo 0 1) ∧
    IntegrableOn (fun t : ℝ ↦ (eulerWeightIoo u v t).snd) (Set.Ioo 0 1) := by
  obtain ⟨hl1, hl2⟩ := integrableOn_rpow_mul_one_sub_rpow_mul_logs_Ioo hu hv
  refine ⟨by simpa [eulerWeightIoo, dual_fst_mul, rpowDual_fst, fst_sub] using
    integrableOn_rpow_mul_one_sub_rpow_Ioo hu hv, ?_⟩
  have heq : (fun t : ℝ ↦ (eulerWeightIoo u v t).snd) =
      fun t : ℝ ↦ u.snd * (t ^ (u.fst - 1) * (1 - t) ^ (v.fst - 1) * Real.log t) +
        v.snd * (t ^ (u.fst - 1) * (1 - t) ^ (v.fst - 1) * Real.log (1 - t)) :=
    funext fun t ↦ by simp [eulerWeightIoo, rpowDual_fst, rpowDual_snd]; ring
  rw [heq]; exact (hl1.const_mul _).add (hl2.const_mul _)

private lemma integral_eulerWeightIoo_shift_mul (u v c : DualNumber ℝ) (hu : 0 < u.fst)
    (hv : 0 < v.fst) (k : ℕ) :
    (∫ t in Set.Ioo (0 : ℝ) 1, (eulerWeightIoo u v t * (inl (t ^ k) * c)).fst) =
      (dualBeta (u + k) v * c).fst ∧
    (∫ t in Set.Ioo (0 : ℝ) 1, (eulerWeightIoo u v t * (inl (t ^ k) * c)).snd) =
      (dualBeta (u + k) v * c).snd := by
  have huk : 0 < (u + (k : DualNumber ℝ)).fst := by
    simp only [dual_fst_add, fst_natCast]; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨hint1, hint2⟩ := integrableOn_eulerWeightIoo (u + k) v huk hv
  have hbeta := dualBeta_eq_integral huk hv
  have hfst : (dualBeta (u + k) v).fst =
      ∫ t in Set.Ioo (0 : ℝ) 1, (eulerWeightIoo (u + k) v t).fst := by
    simpa only [eulerWeightIoo, fst_add, fst_inl, fst_inr, add_zero] using congrArg fst hbeta
  have hsnd : (dualBeta (u + k) v).snd =
      ∫ t in Set.Ioo (0 : ℝ) 1, (eulerWeightIoo (u + k) v t).snd := by
    simpa only [eulerWeightIoo, snd_add, snd_inl, snd_inr, zero_add] using congrArg snd hbeta
  have hshift : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      eulerWeightIoo u v t * (inl (t ^ k) * c) = eulerWeightIoo (u + k) v t * c := by
    intro t ht
    have hr : t ^ (u.fst + (k : ℝ) - 1) = t ^ k * t ^ (u.fst - 1) := by
      calc
        t ^ (u.fst + (k : ℝ) - 1) = t ^ ((k : ℝ) + (u.fst - 1)) := by ring_nf
        _ = t ^ (k : ℝ) * t ^ (u.fst - 1) := Real.rpow_add ht.1 _ _
        _ = t ^ k * t ^ (u.fst - 1) := by rw [Real.rpow_natCast]
    have hpow : rpowDual t (u + (k : DualNumber ℝ) - 1) = inl (t ^ k) * rpowDual t (u - 1) := by
      ext
      · simp [rpowDual_fst, hr]
      · simp [rpowDual_fst, rpowDual_snd, hr]; ring
    rw [← mul_assoc, eulerWeightIoo, eulerWeightIoo, hpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ congrArg fst (hshift t ht),
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ congrArg snd (hshift t ht)]
  refine ⟨by simp_rw [dual_fst_mul]; rw [integral_mul_const, ← hfst], ?_⟩
  simp_rw [dual_snd_mul]
  rw [integral_add (hint1.mul_const _) (hint2.mul_const _),
    integral_mul_const, integral_mul_const, ← hfst, ← hsnd]

private lemma integrable_of_hasSum_of_dominated {μ : Measure ℝ} {F B : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hF_meas : ∀ k, AEStronglyMeasurable (F k) μ)
    (hbound : ∀ k, ∀ᵐ t ∂μ, ‖F k t‖ ≤ B k t)
    (hsumB : ∀ᵐ t ∂μ, Summable (fun k ↦ B k t))
    (hintB : Integrable (fun t ↦ ∑' k, B k t) μ)
    (hlim : ∀ᵐ t ∂μ, HasSum (fun k ↦ F k t) (g t)) :
    Integrable g μ := by
  refine hintB.mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hF_meas k)
    (hlim.mono fun _ ht ↦ ht.tendsto_sum_nat)) ?_
  filter_upwards [hlim, ae_all_iff.mpr hbound, hsumB] with t hlt hbt hst
  have hnorm : Summable (fun k ↦ ‖F k t‖) := hst.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbt
  rw [← hlt.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hbt hst)

private noncomputable def weightedMonomialTerm (w : ℝ → ℝ) (c : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  w t * (t ^ k * c k)

private noncomputable def weightedMonomialBound (w : ℝ → ℝ) (c : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ‖c k‖ * |w t|

private lemma hasSum_integral_Ioo_weighted {w : ℝ → ℝ} {c : ℕ → ℝ} (g : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo 0 1)) (hc : Summable fun k ↦ ‖c k‖)
    (hlim : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1),
      HasSum (fun k ↦ weightedMonomialTerm w c k t) (g t)) :
    IntegrableOn g (Set.Ioo 0 1) ∧
      (∀ k, IntegrableOn (fun t ↦ w t * (t ^ k * c k)) (Set.Ioo 0 1)) ∧
      HasSum (fun k ↦ ∫ t in Set.Ioo (0 : ℝ) 1, w t * (t ^ k * c k))
        (∫ t in Set.Ioo (0 : ℝ) 1, g t) := by
  have hF_meas : ∀ k, AEStronglyMeasurable (weightedMonomialTerm w c k)
      (volume.restrict (Set.Ioo 0 1)) := fun k ↦
    hw.aestronglyMeasurable.mul
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul aestronglyMeasurable_const)
  have hbound : ∀ k, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1),
      ‖weightedMonomialTerm w c k t‖ ≤ weightedMonomialBound w c k t := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [weightedMonomialTerm, weightedMonomialBound, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le k)]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) ht.1.le ht.2.le)
      (abs_nonneg (c k)), mul_nonneg (pow_nonneg ht.1.le k) (abs_nonneg (c k)), abs_nonneg (w t)]
  have hintB : Integrable (fun t ↦ ∑' k, weightedMonomialBound w c k t)
      (volume.restrict (Set.Ioo 0 1)) := by
    rw [show (fun t ↦ ∑' k, weightedMonomialBound w c k t) =
      fun t ↦ (∑' k, ‖c k‖) * |w t| from funext fun _ ↦ tsum_mul_right]
    exact hw.norm.const_mul _
  have hsum := MeasureTheory.hasSum_integral_of_dominated_convergence (weightedMonomialBound w c)
    hF_meas hbound (Eventually.of_forall fun _ ↦ hc.mul_right _) hintB hlim
  exact ⟨integrable_of_hasSum_of_dominated hF_meas hbound
    (Eventually.of_forall fun _ ↦ hc.mul_right _) hintB hlim,
    fun k ↦ (hw.norm.const_mul ‖c k‖).mono' (hF_meas k) (hbound k), hsum⟩

private noncomputable def eulerIntegrandIoo {p q : ℕ}
    (a : Fin (p + 1) → DualNumber ℝ) (b : Fin (q + 1) → DualNumber ℝ)
    (x : DualNumber ℝ) (t : ℝ) : DualNumber ℝ :=
  eulerWeightIoo (a 0) (b 0 - a 0) t * dualHypergeom (Fin.tail a) (Fin.tail b) (inl t * x)

private lemma euler_Ioo_fst_props {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin (p + 1) → DualNumber ℝ) (b : Fin (q + 1) → DualNumber ℝ)
    (ha0 : 0 < (a 0).fst) (hba0 : 0 < (b 0 - a 0).fst)
    (hb_tail : ∀ j : Fin q, ∀ m : ℕ, (Fin.tail b j).fst ≠ -(m : ℝ))
    {x : DualNumber ℝ} (hx : p ≤ q ∨ dualAbs x < 1) :
    IntegrableOn (fun t ↦ (eulerIntegrandIoo a b x t).fst) (Set.Ioo 0 1) ∧
      HasSum (fun k : ℕ ↦ (dualBeta (a 0 + k) (b 0 - a 0) *
        (dualHypergeomCoeff (Fin.tail a) (Fin.tail b) k * x ^ k)).fst)
        (∫ t in Set.Ioo (0 : ℝ) 1, (eulerIntegrandIoo a b x t).fst) := by
  have hc_conv := isDualHypergeomAbsConv_tail hpq a b hb_tail hx
  have hw_fst := (integrableOn_eulerWeightIoo (a 0) (b 0 - a 0) ha0 hba0).1
  obtain ⟨hint, _, hsum⟩ := hasSum_integral_Ioo_weighted
    (fun t ↦ (eulerIntegrandIoo a b x t).fst) hw_fst hc_conv.1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hts := isDualHypergeomAbsConv_tail_mul_inl hpq a b hb_tail hx ht.1 ht.2
      refine (hts.hasSum_fst.mul_left ((eulerWeightIoo (a 0) (b 0 - a 0) t).fst)).congr_fun
        fun k ↦ ?_
      have htk : ((inl t : DualNumber ℝ) ^ k).fst = t ^ k := by simp
      simp only [weightedMonomialTerm, dual_fst_mul, mul_pow, htk]; ring)
  refine ⟨hint, hsum.congr_fun fun k ↦ ?_⟩
  rw [← (integral_eulerWeightIoo_shift_mul (a 0) (b 0 - a 0) _ ha0 hba0 k).1]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp only [dual_fst_mul, fst_inl]

private lemma euler_Ioo_snd_props {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin (p + 1) → DualNumber ℝ) (b : Fin (q + 1) → DualNumber ℝ)
    (ha0 : 0 < (a 0).fst) (hba0 : 0 < (b 0 - a 0).fst)
    (hb_tail : ∀ j : Fin q, ∀ m : ℕ, (Fin.tail b j).fst ≠ -(m : ℝ))
    {x : DualNumber ℝ} (hx : p ≤ q ∨ dualAbs x < 1) :
    IntegrableOn (fun t ↦ (eulerIntegrandIoo a b x t).snd) (Set.Ioo 0 1) ∧
      HasSum (fun k : ℕ ↦ (dualBeta (a 0 + k) (b 0 - a 0) *
        (dualHypergeomCoeff (Fin.tail a) (Fin.tail b) k * x ^ k)).snd)
        (∫ t in Set.Ioo (0 : ℝ) 1, (eulerIntegrandIoo a b x t).snd) := by
  have hc_conv := isDualHypergeomAbsConv_tail hpq a b hb_tail hx
  obtain ⟨hw_fst, hw_snd⟩ := integrableOn_eulerWeightIoo (a 0) (b 0 - a 0) ha0 hba0
  obtain ⟨hint1, hint1_k, hsum1⟩ := hasSum_integral_Ioo_weighted
    (fun t ↦ (eulerWeightIoo (a 0) (b 0 - a 0) t).fst *
      (dualHypergeom (Fin.tail a) (Fin.tail b) (inl t * x)).snd) hw_fst hc_conv.2 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hts := isDualHypergeomAbsConv_tail_mul_inl hpq a b hb_tail hx ht.1 ht.2
      refine (hts.hasSum_snd.mul_left ((eulerWeightIoo (a 0) (b 0 - a 0) t).fst)).congr_fun
        fun k ↦ ?_
      have htk : ((inl t : DualNumber ℝ) ^ k).fst = t ^ k ∧ ((inl t : DualNumber ℝ) ^ k).snd = 0 :=
        by simp
      simp only [weightedMonomialTerm, dual_snd_mul, dual_fst_mul, mul_pow, htk.1, htk.2]; ring)
  obtain ⟨hint2, hint2_k, hsum2⟩ := hasSum_integral_Ioo_weighted
    (fun t ↦ (eulerWeightIoo (a 0) (b 0 - a 0) t).snd *
      (dualHypergeom (Fin.tail a) (Fin.tail b) (inl t * x)).fst) hw_snd hc_conv.1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hts := isDualHypergeomAbsConv_tail_mul_inl hpq a b hb_tail hx ht.1 ht.2
      refine (hts.hasSum_fst.mul_left ((eulerWeightIoo (a 0) (b 0 - a 0) t).snd)).congr_fun
        fun k ↦ ?_
      have htk : ((inl t : DualNumber ℝ) ^ k).fst = t ^ k := by simp
      simp only [weightedMonomialTerm, dual_fst_mul, mul_pow, htk]; ring)
  have heq : (fun t ↦ (eulerIntegrandIoo a b x t).snd) =
      fun t ↦ (eulerWeightIoo (a 0) (b 0 - a 0) t).fst *
        (dualHypergeom (Fin.tail a) (Fin.tail b) (inl t * x)).snd +
      (eulerWeightIoo (a 0) (b 0 - a 0) t).snd *
        (dualHypergeom (Fin.tail a) (Fin.tail b) (inl t * x)).fst :=
    funext fun _ ↦ dual_snd_mul _ _
  refine ⟨heq ▸ hint1.add hint2, ?_⟩
  rw [heq, integral_add hint1 hint2]
  refine (hsum1.add hsum2).congr_fun fun k ↦ ?_
  rw [← (integral_eulerWeightIoo_shift_mul (a 0) (b 0 - a 0) _ ha0 hba0 k).2,
    ← integral_add (hint1_k k) (hint2_k k)]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
    simp only [dual_snd_mul, dual_fst_mul, fst_inl, snd_inl]; ring

/-- Theorem 6.2, first Euler-type integral representation on `(0, 1)` (Eq. (6.22),
TeX L523) for `\Re(\widehat{a}_0), \Re(\widehat{b}_0 - \widehat{a}_0) > 0`. -/
theorem dualHypergeom_eq_integral_Ioo {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin (p + 1) → DualNumber ℝ) (b : Fin (q + 1) → DualNumber ℝ)
    (ha0 : 0 < (a 0).fst) (hba0 : 0 < (b 0 - a 0).fst)
    (hb_tail : ∀ j : Fin q, ∀ m : ℕ, (Fin.tail b j).fst ≠ -(m : ℝ))
    {x : DualNumber ℝ} (hx : p ≤ q ∨ dualAbs x < 1) :
    dualHypergeom a b x =
      dualDiv (dualGamma (b 0)) (dualGamma (a 0) * dualGamma (b 0 - a 0)) *
        (inl (∫ t in Set.Ioo (0 : ℝ) 1,
          (rpowDual t (a 0 - 1) * rpowDual (1 - t) (b 0 - a 0 - 1) *
            dualHypergeom (Fin.tail a) (Fin.tail b) (inl t * x)).fst) +
         inr (∫ t in Set.Ioo (0 : ℝ) 1,
          (rpowDual t (a 0 - 1) * rpowDual (1 - t) (b 0 - a 0 - 1) *
            dualHypergeom (Fin.tail a) (Fin.tail b) (inl t * x)).snd)) := by
  have hsum_fst := (euler_Ioo_fst_props hpq a b ha0 hba0 hb_tail hx).2
  have hsum_snd := (euler_Ioo_snd_props hpq a b ha0 hba0 hb_tail hx).2
  let c0 := dualDiv (dualGamma (b 0)) (dualGamma (a 0) * dualGamma (b 0 - a 0))
  let d0 : ℕ → DualNumber ℝ := fun k ↦ dualBeta (a 0 + k) (b 0 - a 0) *
    dualHypergeomCoeff (Fin.tail a) (Fin.tail b) k
  have hseries_int : (inl (∫ t in Set.Ioo (0 : ℝ) 1, (eulerIntegrandIoo a b x t).fst) +
      inr (∫ t in Set.Ioo (0 : ℝ) 1, (eulerIntegrandIoo a b x t).snd)) =
      dualPowerSeries d0 x := by
    apply TrivSqZeroExt.ext
    · simp only [fst_add, fst_inl, fst_inr, add_zero, dualPowerSeries_fst, ← hsum_fst.tsum_eq]
      exact tsum_congr fun k ↦ by simp [d0, mul_assoc]
    · simp only [snd_add, snd_inl, snd_inr, zero_add, dualPowerSeries_snd, ← hsum_snd.tsum_eq]
      exact tsum_congr fun k ↦ by simp [d0, mul_assoc]
  change dualHypergeom a b x =
    c0 * (inl (∫ t in Set.Ioo (0 : ℝ) 1, (eulerIntegrandIoo a b x t).fst) +
      inr (∫ t in Set.Ioo (0 : ℝ) 1, (eulerIntegrandIoo a b x t).snd))
  rw [hseries_int, ← dualPowerSeries_const_mul c0 d0 x
    (by simpa only [d0, mul_assoc] using hsum_fst.summable)
    (by simpa only [d0, mul_assoc] using hsum_snd.summable)]
  exact congrArg (fun d ↦ dualPowerSeries d x)
    (funext fun k ↦ dualHypergeomCoeff_succ_eq_dualBeta a b ha0 hba0 k)

private lemma rpowDual_subst_scaled {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (a₀ b₀ : DualNumber ℝ) :
    inl (s / (1 + s * u) ^ 2) *
      eulerWeightIoo a₀ (b₀ - a₀) ((s * u) / (1 + s * u)) =
      rpowDual s a₀ * (rpowDual u (a₀ - 1) * rpowDual (1 + s * u) (-b₀)) := by
  have hd : 0 < 1 + s * u := by positivity
  have h1m : 1 - (s * u) / (1 + s * u) = (1 + s * u)⁻¹ := by field_simp [hd.ne']; ring
  have hs_pow : s * s ^ (a₀.fst - 1) = s ^ a₀.fst := by
    conv_lhs => arg 1; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; congr 1; ring
  have hd_pow : ((1 + s * u) ^ 2)⁻¹ * ((1 + s * u) ^ (a₀.fst - 1))⁻¹ *
      ((1 + s * u) ^ (b₀.fst - a₀.fst - 1))⁻¹ = (1 + s * u) ^ (-b₀.fst) := by
    rw [← Real.rpow_natCast (1 + s * u) 2, ← Real.rpow_neg hd.le, ← Real.rpow_neg hd.le,
      ← Real.rpow_neg hd.le, ← Real.rpow_add hd, ← Real.rpow_add hd]; congr 1; push_cast; ring
  have hfst : (s / (1 + s * u) ^ 2) *
      (((s * u) / (1 + s * u)) ^ (a₀.fst - 1) *
        (1 - (s * u) / (1 + s * u)) ^ (b₀.fst - a₀.fst - 1)) =
      s ^ a₀.fst * (u ^ (a₀.fst - 1) * (1 + s * u) ^ (-b₀.fst)) := by
    rw [h1m, Real.div_rpow (by positivity) hd.le, Real.mul_rpow hs.le hu.le,
      Real.inv_rpow hd.le, ← hs_pow, ← hd_pow]; simp only [div_eq_mul_inv]; ring
  have hlog : a₀.snd * Real.log ((s * u) / (1 + s * u)) +
      (b₀.snd - a₀.snd) * Real.log (1 - (s * u) / (1 + s * u)) =
      a₀.snd * Real.log s + a₀.snd * Real.log u + (-b₀.snd) * Real.log (1 + s * u) := by
    rw [h1m, Real.log_div (by positivity) hd.ne', Real.log_mul hs.ne' hu.ne', Real.log_inv]; ring
  apply TrivSqZeroExt.ext
  · simpa [eulerWeightIoo, dual_fst_mul, fst_inl, rpowDual_fst, fst_sub] using hfst
  · simp only [eulerWeightIoo, dual_snd_mul, dual_fst_mul, fst_inl, snd_inl, rpowDual_fst,
      rpowDual_snd, fst_sub, snd_sub, fst_one, snd_one, sub_zero, fst_neg, snd_neg, zero_mul,
      add_zero]
    linear_combination (a₀.snd * Real.log ((s * u) / (1 + s * u)) +
      (b₀.snd - a₀.snd) * Real.log (1 - (s * u) / (1 + s * u))) * hfst +
      (s ^ a₀.fst * (u ^ (a₀.fst - 1) * (1 + s * u) ^ (-b₀.fst))) * hlog

private lemma integrableOn_Ioi_of_Ioo_subst {f f' g h : ℝ → ℝ}
    (hf_img : f '' Set.Ioi 0 = Set.Ioo 0 1)
    (hf_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Set.Ioi 0) u)
    (hf_mono : MonotoneOn f (Set.Ioi 0)) {a : ℝ} (ha : a ≠ 0)
    (hg : IntegrableOn g (Set.Ioo 0 1)) (hpt : ∀ u ∈ Set.Ioi (0 : ℝ), f' u • g (f u) = a * h u) :
    IntegrableOn h (Set.Ioi 0) := by
  have h1 := ((MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi hf_deriv hf_mono g).mp (hf_img ▸ hg)).congr_fun hpt measurableSet_Ioi
  simpa [IntegrableOn, inv_mul_cancel_left₀ ha] using h1.const_mul a⁻¹

private lemma dual_subst_Ioi_of_Ioo {f f' : ℝ → ℝ} (hf_img : f '' Set.Ioi 0 = Set.Ioo 0 1)
    (hf_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Set.Ioi 0) u)
    (hf_mono : MonotoneOn f (Set.Ioi 0)) {G H : ℝ → DualNumber ℝ} {c : DualNumber ℝ}
    (hc : c.fst ≠ 0) (hG1 : IntegrableOn (fun t ↦ (G t).fst) (Set.Ioo 0 1))
    (hG2 : IntegrableOn (fun t ↦ (G t).snd) (Set.Ioo 0 1))
    (hpt : ∀ u ∈ Set.Ioi (0 : ℝ), f' u • G (f u) = c * H u) :
    (inl (∫ t in Set.Ioo (0 : ℝ) 1, (G t).fst) +
      inr (∫ t in Set.Ioo (0 : ℝ) 1, (G t).snd)) =
      c * (inl (∫ u in Set.Ioi (0 : ℝ), (H u).fst) +
        inr (∫ u in Set.Ioi (0 : ℝ), (H u).snd)) := by
  have hpt1 : ∀ u ∈ Set.Ioi (0 : ℝ), f' u • (G (f u)).fst = c.fst * (H u).fst := fun u hu ↦ by
    simpa [smul_eq_mul, dual_fst_mul] using congrArg fst (hpt u hu)
  have hpt2 : ∀ u ∈ Set.Ioi (0 : ℝ),
      f' u • (G (f u)).snd = c.fst * (H u).snd + c.snd * (H u).fst := fun u hu ↦ by
    simpa [smul_eq_mul, dual_snd_mul] using congrArg snd (hpt u hu)
  have hH1 := integrableOn_Ioi_of_Ioo_subst hf_img hf_deriv hf_mono hc hG1 hpt1
  have hH2 : IntegrableOn (fun u ↦ (H u).snd) (Set.Ioi 0) := by
    have h2 := integrableOn_Ioi_of_Ioo_subst hf_img hf_deriv hf_mono (one_ne_zero' ℝ) hG2
      fun u hu ↦ by simpa only [one_mul] using hpt2 u hu
    have h3 : IntegrableOn (fun u ↦ c.fst * (H u).snd) (Set.Ioi 0) :=
      (h2.sub (hH1.const_mul c.snd)).congr_fun
        (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
    simpa [IntegrableOn, inv_mul_cancel_left₀ hc] using h3.const_mul c.fst⁻¹
  apply TrivSqZeroExt.ext
  · simp only [fst_add, fst_inl, fst_inr, add_zero, dual_fst_mul]
    rw [← hf_img, MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi hf_deriv hf_mono fun t ↦ (G t).fst, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi hpt1
  · simp only [snd_add, snd_inl, snd_inr, zero_add, dual_snd_mul, fst_add, fst_inl, fst_inr,
      add_zero]
    rw [← hf_img, MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi hf_deriv hf_mono fun t ↦ (G t).snd, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hH2.const_mul _) (hH1.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioi hpt2

private lemma mobius_scaled_Ioi_props {s : ℝ} (hs : 0 < s) :
    (fun u ↦ (s * u) / (1 + s * u)) '' Set.Ioi 0 = Set.Ioo 0 1 ∧
      (∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun u ↦ (s * u) / (1 + s * u)) (s / (1 + s * u) ^ 2) (Set.Ioi 0) u) ∧
      MonotoneOn (fun u ↦ (s * u) / (1 + s * u)) (Set.Ioi 0) := by
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u ↦ (s * u) / (1 + s * u)) (s / (1 + s * u) ^ 2) (Set.Ioi 0) u := by
    intro u hu; rw [mem_Ioi] at hu; have hd : 1 + s * u ≠ 0 := by positivity
    refine (((hasDerivAt_id u).const_mul s |>.div (((hasDerivAt_id u).const_mul s).const_add 1)
      hd).congr_deriv ?_).hasDerivWithinAt
    dsimp only [id_eq]; field_simp [hd]; ring
  refine ⟨?_, hderiv, monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun u hu ↦ (hderiv u hu).continuousWithinAt)
    (fun u hu ↦ by
      rw [interior_Ioi] at hu
      exact ((hderiv u hu).hasDerivAt (Ioi_mem_nhds hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      rw [interior_Ioi] at hu
      rw [((hderiv u hu).hasDerivAt (Ioi_mem_nhds hu)).deriv]; positivity)⟩
  ext t; simp only [mem_image, mem_Ioi, mem_Ioo]; constructor
  · rintro ⟨u, hu, htu⟩; rw [← htu]; have hd : 0 < 1 + s * u := by positivity
    exact ⟨div_pos (mul_pos hs hu) hd, (div_lt_one hd).mpr (by linarith [mul_pos hs hu])⟩
  · rintro ⟨ht0, ht1⟩; have ht1' : 0 < 1 - t := sub_pos.mpr ht1
    refine ⟨t / (s * (1 - t)), div_pos ht0 (mul_pos hs ht1'), ?_⟩
    have hne : 1 + s * (t / (s * (1 - t))) = (1 - t)⁻¹ := by field_simp [hs.ne', ht1'.ne']; ring
    rw [hne]; field_simp [hs.ne', ht1'.ne']

/-- Theorem 6.2, third (scaled) Euler-type integral representation on `(0, ∞)`
(Eq. (6.24), TeX L527) for `\Re(\widehat{a}_0), \Re(\widehat{b}_0 - \widehat{a}_0) > 0`
and `0 < s`. -/
theorem dualHypergeom_eq_integral_Ioi_scaled {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin (p + 1) → DualNumber ℝ) (b : Fin (q + 1) → DualNumber ℝ)
    (ha0 : 0 < (a 0).fst) (hba0 : 0 < (b 0 - a 0).fst)
    (hb_tail : ∀ j : Fin q, ∀ m : ℕ, (Fin.tail b j).fst ≠ -(m : ℝ))
    {x : DualNumber ℝ} (hx : p ≤ q ∨ dualAbs x < 1) {s : ℝ} (hs : 0 < s) :
    dualHypergeom a b x =
      dualDiv (dualGamma (b 0)) (dualGamma (a 0) * dualGamma (b 0 - a 0)) *
        (rpowDual s (a 0) *
          (inl (∫ u in Set.Ioi (0 : ℝ),
            (rpowDual u (a 0 - 1) * rpowDual (1 + s * u) (-b 0) *
              dualHypergeom (Fin.tail a) (Fin.tail b)
                (inl ((s * u) / (1 + s * u)) * x)).fst) +
           inr (∫ u in Set.Ioi (0 : ℝ),
            (rpowDual u (a 0 - 1) * rpowDual (1 + s * u) (-b 0) *
              dualHypergeom (Fin.tail a) (Fin.tail b)
                (inl ((s * u) / (1 + s * u)) * x)).snd))) := by
  obtain ⟨hf_img, hf_deriv, hf_mono⟩ := mobius_scaled_Ioi_props hs
  rw [dualHypergeom_eq_integral_Ioo hpq a b ha0 hba0 hb_tail hx]
  congr 1
  refine dual_subst_Ioi_of_Ioo hf_img hf_deriv hf_mono
    (by rw [rpowDual_fst]; exact (Real.rpow_pos_of_pos hs _).ne')
    (euler_Ioo_fst_props hpq a b ha0 hba0 hb_tail hx).1
    (euler_Ioo_snd_props hpq a b ha0 hba0 hb_tail hx).1 fun u hu ↦ ?_
  rw [mem_Ioi] at hu
  have hsmul : ∀ G : DualNumber ℝ, (s / (1 + s * u) ^ 2) • G = inl (s / (1 + s * u) ^ 2) * G :=
    fun G ↦ by apply TrivSqZeroExt.ext <;> simp [smul_eq_mul]
  rw [hsmul]
  change inl (s / (1 + s * u) ^ 2) *
      (eulerWeightIoo (a 0) (b 0 - a 0) ((s * u) / (1 + s * u)) * _) = _
  rw [← mul_assoc, rpowDual_subst_scaled hs hu (a 0) (b 0), mul_assoc]

/-- Theorem 6.2, second Euler-type integral representation on `(0, ∞)` (Eq. (6.23),
TeX L525) for `\Re(\widehat{a}_0), \Re(\widehat{b}_0 - \widehat{a}_0) > 0`. -/
theorem dualHypergeom_eq_integral_Ioi {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin (p + 1) → DualNumber ℝ) (b : Fin (q + 1) → DualNumber ℝ)
    (ha0 : 0 < (a 0).fst) (hba0 : 0 < (b 0 - a 0).fst)
    (hb_tail : ∀ j : Fin q, ∀ m : ℕ, (Fin.tail b j).fst ≠ -(m : ℝ))
    {x : DualNumber ℝ} (hx : p ≤ q ∨ dualAbs x < 1) :
    dualHypergeom a b x =
      dualDiv (dualGamma (b 0)) (dualGamma (a 0) * dualGamma (b 0 - a 0)) *
        (inl (∫ u in Set.Ioi (0 : ℝ),
          (rpowDual u (a 0 - 1) * rpowDual (1 + u) (-b 0) *
            dualHypergeom (Fin.tail a) (Fin.tail b) (inl (u / (1 + u)) * x)).fst) +
         inr (∫ u in Set.Ioi (0 : ℝ),
          (rpowDual u (a 0 - 1) * rpowDual (1 + u) (-b 0) *
            dualHypergeom (Fin.tail a) (Fin.tail b) (inl (u / (1 + u)) * x)).snd)) := by
  have hr1 : rpowDual (1 : ℝ) (a 0) = 1 := by
    apply TrivSqZeroExt.ext <;> simp [rpowDual_fst, rpowDual_snd]
  simpa only [hr1, one_mul] using
    dualHypergeom_eq_integral_Ioi_scaled hpq a b ha0 hba0 hb_tail hx zero_lt_one

end Papers.arxiv_2507_19501

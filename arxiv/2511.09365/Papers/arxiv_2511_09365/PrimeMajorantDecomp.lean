module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.Averages

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Papers.arxiv_2511_09365.PrimeMajorantAux

/-!
# Fourier Decomposition of a Prime Majorant

This module formalizes the Selberg-sieve prime majorant $\tilde{\Lambda}$ and its periodic,
Fourier-bounded, and $\ell^1$-error decomposition on dyadic intervals $[X, 2X)$ under standard
Lean axioms.

## Main declarations

* `dyadicFourierSup`: supremum over $\theta \in \mathbb{R}$ of the dyadic exponential sum
  $\bigl\|\sum_{x \in [X, 2X)} f(x) e(\theta x)\bigr\|$.
* `supNormZ`: supremum norm $\sup_{n \in \mathbb{Z}} |f(n)|$ on $\mathbb{Z}$.
* `lem4point3`: Fourier and physical-space decomposition of the Selberg prime majorant
  $\tilde{\Lambda} = \Lambda_{\mathrm{per}} + \sum_i g_i + h$.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 4:
* `\label{lem4point3}`: `dyadicFourierSup`, `supNormZ`, `lem4point3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset
open scoped ArithmeticFunction.Moebius

/-! ### 1. Dyadic Fourier Supremum and Integer Supremum Norm -/

/-- Supremum over $\theta \in \mathbb{R}$ of the dyadic exponential sum
$\bigl\|\sum_{x \in [X, 2X)} f(x) e(\theta x)\bigr\|$. -/
noncomputable def dyadicFourierSup (X : ℝ) (f : ℤ → ℝ) : ℝ :=
  sSup (Set.range fun θ : ℝ ↦
    ‖∑ x ∈ dyadicInterval X, (f (x : ℤ) : ℂ) * CircleMethod.stdExp (θ * (x : ℝ))‖)

/-- Definitional equality for `dyadicFourierSup`. -/
theorem dyadicFourierSup_def (X : ℝ) (f : ℤ → ℝ) :
    dyadicFourierSup X f =
      sSup (Set.range fun θ : ℝ ↦
        ‖∑ x ∈ dyadicInterval X, (f (x : ℤ) : ℂ) * CircleMethod.stdExp (θ * (x : ℝ))‖) := by
  rfl

private lemma bddAbove_dyadicFourier_range (X : ℝ) (f : ℤ → ℝ) :
    BddAbove (Set.range fun θ : ℝ ↦
      ‖∑ x ∈ dyadicInterval X, (f (x : ℤ) : ℂ) * CircleMethod.stdExp (θ * (x : ℝ))‖) := by
  refine ⟨∑ x ∈ dyadicInterval X, |f (x : ℤ)|, ?_⟩
  rintro _ ⟨θ, rfl⟩
  calc ‖∑ x ∈ dyadicInterval X, (f (x : ℤ) : ℂ) * CircleMethod.stdExp (θ * (x : ℝ))‖
      ≤ ∑ x ∈ dyadicInterval X, ‖(f (x : ℤ) : ℂ) * CircleMethod.stdExp (θ * (x : ℝ))‖ :=
        norm_sum_le _ _
    _ = ∑ x ∈ dyadicInterval X, |f (x : ℤ)| := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, CircleMethod.norm_stdExp, mul_one]

/-- Non-negativity of `dyadicFourierSup`. -/
theorem dyadicFourierSup_nonneg (X : ℝ) (f : ℤ → ℝ) : 0 ≤ dyadicFourierSup X f := by
  rw [dyadicFourierSup_def]
  exact (norm_nonneg _).trans (le_csSup (bddAbove_dyadicFourier_range X f) ⟨0, rfl⟩)

/-- Pointwise bound on a dyadic exponential sum by `dyadicFourierSup`. -/
theorem norm_sum_dyadicInterval_stdExp_le (X : ℝ) (f : ℤ → ℝ) (θ : ℝ) :
    ‖∑ x ∈ dyadicInterval X, (f (x : ℤ) : ℂ) * CircleMethod.stdExp (θ * (x : ℝ))‖ ≤
      dyadicFourierSup X f := by
  rw [dyadicFourierSup_def]
  exact le_csSup (bddAbove_dyadicFourier_range X f) ⟨θ, rfl⟩

/-- Pointwise bound on a negated-frequency dyadic exponential sum by `dyadicFourierSup`. -/
theorem norm_sum_dyadicInterval_stdExp_neg_le (X : ℝ) (f : ℤ → ℝ) (θ : ℝ) :
    ‖∑ x ∈ dyadicInterval X, (f (x : ℤ) : ℂ) * CircleMethod.stdExp (-(θ * (x : ℝ)))‖ ≤
      dyadicFourierSup X f := by
  have hneg : (fun x : ℕ ↦ (f (x : ℤ) : ℂ) * CircleMethod.stdExp (-(θ * (x : ℝ)))) =
      fun x : ℕ ↦ (f (x : ℤ) : ℂ) * CircleMethod.stdExp ((-θ) * (x : ℝ)) := by
    ext x; ring_nf
  rw [hneg]
  exact norm_sum_dyadicInterval_stdExp_le X f (-θ)

/-- Upper bound criterion for `dyadicFourierSup`. -/
theorem dyadicFourierSup_le_of_forall (X : ℝ) (f : ℤ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ θ : ℝ,
      ‖∑ x ∈ dyadicInterval X, (f (x : ℤ) : ℂ) * CircleMethod.stdExp (θ * (x : ℝ))‖ ≤ B) :
    dyadicFourierSup X f ≤ B := by
  rw [dyadicFourierSup_def]
  exact Real.sSup_le (by rintro _ ⟨θ, rfl⟩; exact h θ) hB

/-- Supremum norm $\sup_{n \in \mathbb{Z}} |f(n)|$ of a real-valued function on $\mathbb{Z}$. -/
noncomputable def supNormZ (f : ℤ → ℝ) : ℝ :=
  sSup (Set.range fun n : ℤ ↦ |f n|)

/-- Definitional equality for `supNormZ`. -/
theorem supNormZ_def (f : ℤ → ℝ) :
    supNormZ f = sSup (Set.range fun n : ℤ ↦ |f n|) := by
  rfl

/-- Non-negativity of `supNormZ`. -/
theorem supNormZ_nonneg (f : ℤ → ℝ) : 0 ≤ supNormZ f := by
  rw [supNormZ_def]
  exact Real.sSup_nonneg (by rintro _ ⟨n, rfl⟩; exact abs_nonneg _)

/-- Pointwise absolute value bound by `supNormZ` for bounded functions on $\mathbb{Z}$. -/
theorem abs_le_supNormZ {f : ℤ → ℝ} (hbdd : BddAbove (Set.range fun n : ℤ ↦ |f n|)) (n : ℤ) :
    |f n| ≤ supNormZ f := by
  rw [supNormZ_def]
  exact le_csSup hbdd ⟨n, rfl⟩

private lemma supNormZ_le_of_forall {f : ℤ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n : ℤ, |f n| ≤ B) : supNormZ f ≤ B := by
  rw [supNormZ_def]
  exact Real.sSup_le (by rintro _ ⟨n, rfl⟩; exact h n) hB

/-! ### 2. Dyadic Exponential Sums and Average of the Selberg Majorant -/

private lemma norm_sum_dyadicInterval_stdExp_le_expSumCap {X : ℝ} (hX : 2 ≤ X) (β : ℝ) :
    ‖∑ x ∈ dyadicInterval X, CircleMethod.stdExp (β * (x : ℝ))‖ ≤
      Real.expSumCap ((dyadicInterval X).card : ℝ) β := by
  have hc_pos : 1 ≤ ⌈X⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hle : ⌈X⌉₊ ≤ ⌈2 * X⌉₊ := Nat.ceil_mono (by linarith)
  let A : ℤ := (⌈X⌉₊ : ℤ) - 1
  let B : ℤ := (⌈2 * X⌉₊ : ℤ) - 1
  have hAB : A ≤ B := by dsimp [A, B]; omega
  have hbij : ∑ x ∈ dyadicInterval X, CircleMethod.stdExp (β * (x : ℝ)) =
      ∑ k ∈ Finset.Ioc A B, CircleMethod.stdExp ((k : ℝ) * β) := by
    refine Finset.sum_bij (fun x _ ↦ (x : ℤ)) (fun x hx ↦ ?_) (fun _ _ _ _ h12 ↦ by omega)
      (fun k hk ↦ ⟨k.toNat, ?_, ?_⟩) (fun x _ ↦ by push_cast; rw [mul_comm])
    · rw [dyadicInterval_def, Finset.mem_Ico] at hx
      rw [Finset.mem_Ioc]; dsimp [A, B]; omega
    · rw [Finset.mem_Ioc] at hk; rw [dyadicInterval_def, Finset.mem_Ico]; dsimp [A, B] at hk; omega
    · rw [Finset.mem_Ioc] at hk; dsimp [A] at hk; omega
  have hlen : ((B - A : ℤ) : ℝ) = ((dyadicInterval X).card : ℝ) := by
    have hsub : B - A = ((⌈2 * X⌉₊ - ⌈X⌉₊ : ℕ) : ℤ) := by dsimp [A, B]; omega
    rw [hsub, dyadicInterval_def, Nat.card_Ico]
    norm_cast
  rw [hbij, ← hlen]
  exact CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap hAB β

private lemma distInt_coprime_div_ge {q a : ℕ} (hq : 2 ≤ q) (ha : a ∈ coprimeIcc q) :
    (q : ℝ)⁻¹ ≤ Real.distInt ((a : ℝ) / (q : ℝ)) := by
  obtain ⟨ha1, haq, hcop⟩ := mem_coprimeIcc.mp ha
  have hne : (q, a) ≠ (1, 1) := fun h ↦ by have := congrArg Prod.fst h; omega
  have h := CircleMethod.inv_mul_le_distInt_div_sub_div (by omega) le_rfl ha1 haq le_rfl le_rfl
    hcop ((Nat.coprime_self 1).mpr rfl) hne
  simpa [div_one, mul_one, Real.distInt_sub_one] using h

private lemma scale_bounds_of_large {X : ℝ} (hX : (2 : ℝ) ^ (100 : ℕ) ≤ X) :
    16 ≤ X ∧ 32 ≤ X ^ (1 / 20 : ℝ) ∧ 1024 ≤ ⌊X ^ (1 / 10 : ℝ)⌋₊ ∧
      X ^ (1 / 20 : ℝ) ≤ (⌊X ^ (1 / 10 : ℝ)⌋₊ : ℝ) ∧
      Real.log X < (⌊X ^ (1 / 10 : ℝ)⌋₊ : ℝ) ∧
      8 * ((⌊X ^ (1 / 10 : ℝ)⌋₊ : ℝ) ^ 6) ≤ X := by
  have h16 : (16 : ℝ) ≤ X := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num]
    exact (pow_le_pow_right₀ (by norm_num) (by omega : 4 ≤ 100)).trans hX
  have hX_pos : 0 < X := by linarith
  have h32 : (32 : ℝ) ≤ X ^ (1 / 20 : ℝ) := by
    have hbase : ((2 : ℝ) ^ (100 : ℕ)) ^ (1 / 20 : ℝ) = 32 := by
      rw [← Real.rpow_natCast 2 100, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← hbase]; exact Real.rpow_le_rpow (by positivity) hX (by norm_num)
  have hsq10 : X ^ (1 / 10 : ℝ) = (X ^ (1 / 20 : ℝ)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
  have h1024_real : (1024 : ℝ) ≤ X ^ (1 / 10 : ℝ) := by rw [hsq10]; nlinarith
  have h1024 : 1024 ≤ ⌊X ^ (1 / 10 : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast h1024_real)
  let R := ⌊X ^ (1 / 10 : ℝ)⌋₊
  have hR_le : (R : ℝ) ≤ X ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hR_gt : X ^ (1 / 10 : ℝ) - 1 < (R : ℝ) := by
    linarith [Nat.lt_floor_add_one (X ^ (1 / 10 : ℝ))]
  have hR_ge20 : X ^ (1 / 20 : ℝ) ≤ (R : ℝ) := by rw [hsq10] at hR_gt; nlinarith
  have hlogX : Real.log X < (R : ℝ) := by
    have hlog_rpow := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 20 : ℝ))
    rw [Real.log_rpow hX_pos] at hlog_rpow
    rw [hsq10] at hR_gt; nlinarith
  have hR6 : 8 * ((R : ℝ) ^ 6) ≤ X := by
    have hpow6 : (R : ℝ) ^ (6 : ℕ) ≤ X ^ (6 / 10 : ℝ) := by
      calc (R : ℝ) ^ (6 : ℕ) ≤ (X ^ (1 / 10 : ℝ)) ^ (6 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le 6
        _ = X ^ (6 / 10 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hpow4 : (8 : ℝ) ≤ X ^ (4 / 10 : ℝ) := by
      have h8 : X ^ (4 / 10 : ℝ) = (X ^ (1 / 20 : ℝ)) ^ (8 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      rw [h8]
      exact (by norm_num : (8 : ℝ) ≤ (32 : ℝ) ^ (8 : ℕ)).trans
        (pow_le_pow_left₀ (by norm_num) h32 8)
    calc 8 * ((R : ℝ) ^ 6) ≤ X ^ (4 / 10 : ℝ) * X ^ (6 / 10 : ℝ) :=
          mul_le_mul hpow4 hpow6 (by positivity) (by positivity)
      _ = X ^ ((4 / 10 : ℝ) + (6 / 10 : ℝ)) := (Real.rpow_add hX_pos _ _).symm
      _ = X := by norm_num
  exact ⟨h16, h32, h1024, hR_ge20, hlogX, hR6⟩

private lemma selbergMajorant_dyadic_avg_le {X : ℝ} (hX : (2 : ℝ) ^ (100 : ℕ) ≤ X) :
    (unifAvg (dyadicInterval X)
      (fun x ↦ (selbergMajorant ⌊X ^ (1 / 10 : ℝ)⌋₊ (x : ℤ) : ℂ))).re ≤ 5 := by
  obtain ⟨h16, _, hR1024, _, _, hR6⟩ := scale_bounds_of_large hX
  let R := ⌊X ^ (1 / 10 : ℝ)⌋₊
  have hR1 : 1 ≤ R := by omega
  obtain ⟨hcard_pos, hcard_lo, _⟩ := card_dyadicInterval_bounds (by linarith : 2 ≤ X)
  have hcard_pos_r : (0 : ℝ) < (dyadicInterval X).card := Nat.cast_pos.mpr hcard_pos
  rw [unifAvg_ofReal_re]
  have hswap : ∑ x ∈ dyadicInterval X, selbergMajorant R (x : ℤ) =
      ∑ q ∈ sqfreeIcc (R ^ 2), selbergCoeff R q * ∑ x ∈ dyadicInterval X, ramZ q (x : ℤ) := by
    simp_rw [selbergMajorant_eq_sum_ramZ R]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
  have h1_mem : 1 ∈ sqfreeIcc (R ^ 2) := mem_sqfreeIcc.mpr ⟨le_rfl, by nlinarith, squarefree_one⟩
  rw [hswap, ← Finset.add_sum_erase _ _ h1_mem, selbergCoeff_one hR1]
  have hmain :
      (1 : ℝ) * ∑ x ∈ dyadicInterval X, ramZ 1 (x : ℤ) = ((dyadicInterval X).card : ℝ) := by
    simp [ramZ_one]
  have herr : ∑ q ∈ (sqfreeIcc (R ^ 2)).erase 1,
        selbergCoeff R q * ∑ x ∈ dyadicInterval X, ramZ q (x : ℤ) ≤
      4 * ((R : ℝ) ^ 6) := by
    have hterm : ∀ q ∈ (sqfreeIcc (R ^ 2)).erase 1,
        selbergCoeff R q * ∑ x ∈ dyadicInterval X, ramZ q (x : ℤ) ≤ 4 * ((R : ℝ) ^ 4) := by
      intro q hq
      obtain ⟨hq_ne1, hq_sq⟩ := Finset.mem_erase.mp hq
      obtain ⟨hq1, hqR2, _⟩ := mem_sqfreeIcc.mp hq_sq
      have hq2 : 2 ≤ q := by omega
      have hram_sum : |∑ x ∈ dyadicInterval X, ramZ q (x : ℤ)| ≤ (q.totient : ℝ) * (q : ℝ) := by
        let E (a : ℕ) : ℂ :=
          ∑ x ∈ dyadicInterval X, CircleMethod.stdExp (((a : ℝ) / (q : ℝ)) * (x : ℝ))
        have hce : ((∑ x ∈ dyadicInterval X, ramZ q (x : ℤ) : ℝ) : ℂ) =
            ∑ a ∈ coprimeIcc q, E a := by
          push_cast; simp_rw [ramZ_coe_complex_eq_sum_stdExp hq1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Int.cast_natCast, div_mul_eq_mul_div]
        have hnorm := congrArg Norm.norm hce
        rw [Complex.norm_real, Real.norm_eq_abs] at hnorm; rw [hnorm]
        calc ‖∑ a ∈ coprimeIcc q, E a‖ ≤ ∑ a ∈ coprimeIcc q, ‖E a‖ := norm_sum_le _ _
          _ ≤ ∑ _a ∈ coprimeIcc q, (q : ℝ) := by
              refine Finset.sum_le_sum fun a ha ↦ ?_
              have hd := distInt_coprime_div_ge hq2 ha
              have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
              have hd_pos : 0 < Real.distInt ((a : ℝ) / (q : ℝ)) :=
                lt_of_lt_of_le (inv_pos.mpr hq_pos) hd
              exact (norm_sum_dyadicInterval_stdExp_le_expSumCap (by linarith) _).trans
                ((Real.expSumCap_le_inv_distInt hd_pos).trans
                  (by simpa using inv_anti₀ (inv_pos.mpr hq_pos) hd))
          _ = (q.totient : ℝ) * (q : ℝ) := by
              rw [Finset.sum_const, card_coprimeIcc hq1, nsmul_eq_mul]
      have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hq_le_R2 : (q : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hqR2
      calc selbergCoeff R q * ∑ x ∈ dyadicInterval X, ramZ q (x : ℤ)
          ≤ |selbergCoeff R q| * |∑ x ∈ dyadicInterval X, ramZ q (x : ℤ)| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) * ((q.totient : ℝ) * (q : ℝ)) :=
            mul_le_mul (abs_selbergCoeff_le hR1 hq1) hram_sum (abs_nonneg _) (by positivity)
        _ = (q.divisors.card : ℝ) ^ 2 * (q : ℝ) := by field_simp [htot_pos.ne']
        _ ≤ (4 * (q : ℝ)) * (q : ℝ) :=
            mul_le_mul_of_nonneg_right (card_divisors_sq_le_four_mul q) (Nat.cast_nonneg q)
        _ ≤ (4 * ((R : ℝ) ^ 2)) * ((R : ℝ) ^ 2) := by gcongr
        _ = 4 * ((R : ℝ) ^ 4) := by ring
    have hcard_er : (((sqfreeIcc (R ^ 2)).erase 1).card : ℝ) ≤ (R : ℝ) ^ 2 := by
      have hsub : (sqfreeIcc (R ^ 2)).erase 1 ⊆ Finset.Icc 1 (R ^ 2) := fun q hq ↦ by
        obtain ⟨hq1, hqR2, _⟩ := mem_sqfreeIcc.mp (Finset.mem_erase.mp hq).2
        exact Finset.mem_Icc.mpr ⟨hq1, hqR2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    calc ∑ q ∈ (sqfreeIcc (R ^ 2)).erase 1,
            selbergCoeff R q * ∑ x ∈ dyadicInterval X, ramZ q (x : ℤ)
        ≤ ∑ _q ∈ (sqfreeIcc (R ^ 2)).erase 1, 4 * ((R : ℝ) ^ 4) := Finset.sum_le_sum hterm
      _ = (((sqfreeIcc (R ^ 2)).erase 1).card : ℝ) * (4 * ((R : ℝ) ^ 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((R : ℝ) ^ 2) * (4 * ((R : ℝ) ^ 4)) := by gcongr
      _ = 4 * ((R : ℝ) ^ 6) := by ring
  rw [hmain]
  have hsum_le : ((dyadicInterval X).card : ℝ) +
        ∑ q ∈ (sqfreeIcc (R ^ 2)).erase 1,
          selbergCoeff R q * ∑ x ∈ dyadicInterval X, ramZ q (x : ℤ) ≤
      2 * ((dyadicInterval X).card : ℝ) := by linarith
  calc ((dyadicInterval X).card : ℝ)⁻¹ * (((dyadicInterval X).card : ℝ) +
          ∑ q ∈ (sqfreeIcc (R ^ 2)).erase 1,
            selbergCoeff R q * ∑ x ∈ dyadicInterval X, ramZ q (x : ℤ))
      ≤ ((dyadicInterval X).card : ℝ)⁻¹ * (2 * ((dyadicInterval X).card : ℝ)) := by gcongr
    _ = 2 := by field_simp [hcard_pos_r.ne']
    _ ≤ 5 := by norm_num

/-! ### 3. Farey Separation and Dyadic Fourier Shell Bound -/

private lemma dyadicFourierSup_shell_le {X : ℝ} (hX : (2 : ℝ) ^ (100 : ℕ) ≤ X) (k : ℕ)
    {S : Finset ℕ} (hS : S ⊆ (sqfreeIcc (⌊X ^ (1 / 10 : ℝ)⌋₊ ^ 2)).filter (fun q ↦ 2 ^ k < q)) :
    dyadicFourierSup X (fun n ↦ ∑ q ∈ S, selbergCoeff ⌊X ^ (1 / 10 : ℝ)⌋₊ q * ramZ q n) ≤
      (8 + 2 * (Nat.divisorRpowBoundConst (1 / 16)) ^ 3) * X *
        ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨h16, _, hR1024, _, _, _⟩ := scale_bounds_of_large hX
  let R := ⌊X ^ (1 / 10 : ℝ)⌋₊
  let D16 := Nat.divisorRpowBoundConst (1 / 16)
  have hR1 : 1 ≤ R := by omega
  have hX_pos : 0 < X := by linarith
  have hdiv_pos : 0 < D16 := Nat.divisorRpowBoundConst_pos (by norm_num : (0 : ℝ) < 1 / 16)
  have hC_pos : 0 < (8 + 2 * D16 ^ 3) * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) := by positivity
  refine dyadicFourierSup_le_of_forall X _ hC_pos.le fun θ ↦ ?_
  by_cases hS_empty : S = ∅
  · simp only [hS_empty, Finset.sum_empty, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
      norm_zero]
    exact hC_pos.le
  obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
  obtain ⟨hq₀_sq, hq₀_gt⟩ := Finset.mem_filter.mp (hS hq₀)
  have h2k_lt_R2 : 2 ^ k < R ^ 2 := hq₀_gt.trans_le (mem_sqfreeIcc.mp hq₀_sq).2.1
  have hR10_le_X : (R : ℝ) ^ (10 : ℕ) ≤ X := by
    calc (R : ℝ) ^ (10 : ℕ) ≤ (X ^ (1 / 10 : ℝ)) ^ (10 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.floor_le (by positivity)) 10
      _ = X := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
  have hR8_bd : (R : ℝ) ^ (8 : ℕ) ≤ X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) := by
    have h2k_le_R2 : (2 : ℝ) ^ k ≤ (R : ℝ) ^ (2 : ℕ) := by exact_mod_cast h2k_lt_R2.le
    have h2k_rpow : ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) ≤ (R : ℝ) ^ (2 : ℕ) := by
      calc ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) ≤ ((R : ℝ) ^ (2 : ℕ)) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2k_le_R2 (by norm_num)
        _ ≤ ((R : ℝ) ^ (2 : ℕ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by nlinarith : 1 ≤ R ^ 2))
              (by norm_num)
        _ = (R : ℝ) ^ (2 : ℕ) := Real.rpow_one _
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (R : ℝ) ^ (8 : ℕ) * ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ)
        ≤ (R : ℝ) ^ (8 : ℕ) * (R : ℝ) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_left h2k_rpow (by positivity)
      _ = (R : ℝ) ^ (10 : ℕ) := (pow_add _ 8 2).symm
      _ ≤ X := hR10_le_X
  let E (β : ℝ) : ℂ := ∑ x ∈ dyadicInterval X, CircleMethod.stdExp (β * (x : ℝ))
  let P : Finset (ℕ × ℕ) := S.biUnion (fun q ↦ (coprimeIcc q).image (fun a ↦ (q, a)))
  have hdisj_S : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
      Disjoint ((coprimeIcc q₁).image (fun a ↦ (q₁, a)))
        ((coprimeIcc q₂).image (fun a ↦ (q₂, a))) := by
    intro q₁ _ q₂ _ hne; rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨a₂, _, h12⟩ := Finset.mem_image.mp hp2
    exact hne (congrArg Prod.fst h12).symm
  have hsum_rew : ∑ x ∈ dyadicInterval X,
        ((∑ q ∈ S, selbergCoeff R q * ramZ q (x : ℤ) : ℝ) : ℂ) *
          CircleMethod.stdExp (θ * (x : ℝ)) =
      ∑ p ∈ P, (selbergCoeff R p.1 : ℂ) * E (θ + (p.2 : ℝ) / (p.1 : ℝ)) := by
    have h1 : ∑ x ∈ dyadicInterval X,
          ((∑ q ∈ S, selbergCoeff R q * ramZ q (x : ℤ) : ℝ) : ℂ) *
            CircleMethod.stdExp (θ * (x : ℝ)) =
        ∑ q ∈ S, (selbergCoeff R q : ℂ) *
          ∑ a ∈ coprimeIcc q, E (θ + (a : ℝ) / (q : ℝ)) := by
      push_cast; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq1 : 1 ≤ q := (mem_sqfreeIcc.mp (Finset.mem_filter.mp (hS hq)).1).1
      simp_rw [ramZ_coe_complex_eq_sum_stdExp hq1, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Int.cast_natCast, ← CircleMethod.stdExp_add]; congr 1; ring
    rw [h1, Finset.sum_biUnion hdisj_S]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_image (fun a₁ _ a₂ _ h12 ↦ congrArg Prod.snd h12), Finset.mul_sum]
  let isClose : ℕ × ℕ → Prop := fun p ↦
    Real.distInt (θ + (p.2 : ℝ) / (p.1 : ℝ)) < (2 * (R : ℝ) ^ (4 : ℕ))⁻¹
  classical
  let P_close := P.filter isClose
  let P_far := P.filter (fun p ↦ ¬ isClose p)
  have hP_mem : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ coprimeIcc p.1 := by
    intro p hp; obtain ⟨q, hqS, hp_im⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp_im; exact ⟨hqS, ha⟩
  have hclose_card : P_close.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
    by_contra hne
    obtain ⟨hp₁P, hc₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂P, hc₂⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hq₁S, ha₁⟩ := hP_mem p₁ hp₁P
    obtain ⟨hq₂S, ha₂⟩ := hP_mem p₂ hp₂P
    obtain ⟨hq₁_1, hq₁_R2, _⟩ := mem_sqfreeIcc.mp (Finset.mem_filter.mp (hS hq₁S)).1
    obtain ⟨hq₂_1, hq₂_R2, _⟩ := mem_sqfreeIcc.mp (Finset.mem_filter.mp (hS hq₂S)).1
    obtain ⟨ha₁_1, ha₁_le, hcop₁⟩ := mem_coprimeIcc.mp ha₁
    obtain ⟨ha₂_1, ha₂_le, hcop₂⟩ := mem_coprimeIcc.mp ha₂
    have hfarey := CircleMethod.inv_mul_le_distInt_div_sub_div hq₁_1 hq₂_1 ha₁_1 ha₁_le ha₂_1 ha₂_le
      hcop₁ hcop₂ hne
    have htri : Real.distInt ((p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)) ≤
        Real.distInt (θ + (p₁.2 : ℝ) / (p₁.1 : ℝ)) +
          Real.distInt (θ + (p₂.2 : ℝ) / (p₂.1 : ℝ)) := by
      rw [show (p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ) =
        (θ + (p₁.2 : ℝ) / (p₁.1 : ℝ)) - (θ + (p₂.2 : ℝ) / (p₂.1 : ℝ)) by ring]
      have hsub0 :=
        Real.distInt_sub_le (θ + (p₁.2 : ℝ) / (p₁.1 : ℝ)) 0 (θ + (p₂.2 : ℝ) / (p₂.1 : ℝ))
      rwa [sub_zero, zero_sub, Real.distInt_neg] at hsub0
    have hprod_le : (p₁.1 : ℝ) * (p₂.1 : ℝ) ≤ (R : ℝ) ^ (4 : ℕ) := by
      have h1 : (p₁.1 : ℝ) ≤ (R : ℝ) ^ (2 : ℕ) := by exact_mod_cast hq₁_R2
      have h2 : (p₂.1 : ℝ) ≤ (R : ℝ) ^ (2 : ℕ) := by exact_mod_cast hq₂_R2
      calc (p₁.1 : ℝ) * (p₂.1 : ℝ) ≤ ((R : ℝ) ^ (2 : ℕ)) * ((R : ℝ) ^ (2 : ℕ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (R : ℝ) ^ (4 : ℕ) := by ring
    have hinv_ge : ((R : ℝ) ^ (4 : ℕ))⁻¹ ≤ 1 / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
      rw [one_div]; exact inv_anti₀ (by positivity) hprod_le
    have hhalf : (2 * (R : ℝ) ^ (4 : ℕ))⁻¹ + (2 * (R : ℝ) ^ (4 : ℕ))⁻¹ =
        ((R : ℝ) ^ (4 : ℕ))⁻¹ := by ring
    dsimp [isClose] at hc₁ hc₂; linarith
  have hclose_sum : ‖∑ p ∈ P_close, (selbergCoeff R p.1 : ℂ) * E (θ + (p.2 : ℝ) / (p.1 : ℝ))‖ ≤
      2 * D16 ^ 3 * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) := by
    have hterm : ∀ p ∈ P_close,
        ‖(selbergCoeff R p.1 : ℂ) * E (θ + (p.2 : ℝ) / (p.1 : ℝ))‖ ≤
          2 * D16 ^ 3 * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) := by
      intro p hp
      obtain ⟨hq_sq, hq_gt⟩ := Finset.mem_filter.mp (hS (hP_mem p (Finset.mem_filter.mp hp).1).1)
      have hq1 : 1 ≤ p.1 := (mem_sqfreeIcc.mp hq_sq).1
      have hq_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hq1
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h2k_le_q : (2 : ℝ) ^ k ≤ (p.1 : ℝ) := by exact_mod_cast hq_gt.le
      have hdiv_bd := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
        (by norm_num : (0 : ℝ) < 1 / 16) p.1
      have hcoeff : |selbergCoeff R p.1| ≤ D16 ^ 3 * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) := by
        calc |selbergCoeff R p.1|
            ≤ (p.1.divisors.card : ℝ) ^ 3 / (p.1 : ℝ) := abs_selbergCoeff_le_div hR1 hq1
          _ ≤ (D16 * (p.1 : ℝ) ^ (1 / 16 : ℝ)) ^ 3 / (p.1 : ℝ) := by dsimp [D16]; gcongr
          _ = D16 ^ 3 * (((p.1 : ℝ) ^ (1 / 16 : ℝ)) ^ (3 : ℕ) / (p.1 : ℝ)) := by ring
          _ ≤ D16 ^ 3 * (p.1 : ℝ) ^ (-(3 / 4 : ℝ)) := by
              gcongr
              have h1 : ((p.1 : ℝ) ^ (1 / 16 : ℝ)) ^ (3 : ℕ) = (p.1 : ℝ) ^ (3 / 16 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
              rw [h1]; conv_lhs => rhs; rw [(Real.rpow_one (p.1 : ℝ)).symm]
              rw [← Real.rpow_sub hq_pos]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1) (by norm_num)
          _ ≤ D16 ^ 3 * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h2k_pos h2k_le_q (by norm_num))
                (by positivity)
      obtain ⟨_, _, hcard_hi⟩ := card_dyadicInterval_bounds (by linarith : 2 ≤ X)
      have hexp_bd : ‖E (θ + (p.2 : ℝ) / (p.1 : ℝ))‖ ≤ 2 * X :=
        (norm_sum_dyadicInterval_stdExp_le_expSumCap (by linarith) _).trans
          ((Real.expSumCap_le_left _ _).trans hcard_hi)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |selbergCoeff R p.1| * ‖E (θ + (p.2 : ℝ) / (p.1 : ℝ))‖
          ≤ (D16 ^ 3 * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ))) * (2 * X) :=
            mul_le_mul hcoeff hexp_bd (norm_nonneg _) (by positivity)
        _ = 2 * D16 ^ 3 * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) := by ring
    calc ‖∑ p ∈ P_close, (selbergCoeff R p.1 : ℂ) * E (θ + (p.2 : ℝ) / (p.1 : ℝ))‖
        ≤ ∑ p ∈ P_close, ‖(selbergCoeff R p.1 : ℂ) * E (θ + (p.2 : ℝ) / (p.1 : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _p ∈ P_close, 2 * D16 ^ 3 * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (P_close.card : ℝ) * (2 * D16 ^ 3 * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (2 * D16 ^ 3 * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hclose_card) (by positivity)
      _ = 2 * D16 ^ 3 * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) := one_mul _
  have hfar_sum : ‖∑ p ∈ P_far, (selbergCoeff R p.1 : ℂ) * E (θ + (p.2 : ℝ) / (p.1 : ℝ))‖ ≤
      8 * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) := by
    have hq_term : ∀ q ∈ S,
        ∑ a ∈ coprimeIcc q,
          (if ¬ isClose (q, a) then |selbergCoeff R q| * ‖E (θ + (a : ℝ) / (q : ℝ))‖ else 0) ≤
          8 * ((R : ℝ) ^ (6 : ℕ)) := fun q hqS ↦ by
      obtain ⟨hq1, hqR2, _⟩ := mem_sqfreeIcc.mp (Finset.mem_filter.mp (hS hqS)).1
      have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have ha_bd : ∀ a ∈ coprimeIcc q,
          (if ¬ isClose (q, a) then |selbergCoeff R q| * ‖E (θ + (a : ℝ) / (q : ℝ))‖ else 0) ≤
            ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) * (2 * (R : ℝ) ^ (4 : ℕ)) := by
        intro a _
        by_cases hclose : isClose (q, a)
        · simp only [hclose, not_true_eq_false, ↓reduceIte]; positivity
        · simp only [hclose, not_false_eq_true, ↓reduceIte]
          dsimp only [isClose] at hclose
          have hfar' : (2 * (R : ℝ) ^ (4 : ℕ))⁻¹ ≤ Real.distInt (θ + (a : ℝ) / (q : ℝ)) :=
            not_lt.mp hclose
          have hd_pos : 0 < Real.distInt (θ + (a : ℝ) / (q : ℝ)) :=
            lt_of_lt_of_le (inv_pos.mpr (by positivity)) hfar'
          have hinv : (Real.distInt (θ + (a : ℝ) / (q : ℝ)))⁻¹ ≤ 2 * (R : ℝ) ^ (4 : ℕ) := by
            simpa using inv_anti₀ (by positivity : (0 : ℝ) < (2 * (R : ℝ) ^ (4 : ℕ))⁻¹) hfar'
          have hexp : ‖E (θ + (a : ℝ) / (q : ℝ))‖ ≤ 2 * (R : ℝ) ^ (4 : ℕ) :=
            (norm_sum_dyadicInterval_stdExp_le_expSumCap (by linarith) _).trans
              ((Real.expSumCap_le_inv_distInt hd_pos).trans hinv)
          exact mul_le_mul (abs_selbergCoeff_le hR1 hq1) hexp (norm_nonneg _) (by positivity)
      calc ∑ a ∈ coprimeIcc q,
              (if ¬ isClose (q, a) then |selbergCoeff R q| * ‖E (θ + (a : ℝ) / (q : ℝ))‖ else 0)
          ≤ ∑ _a ∈ coprimeIcc q,
              ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) * (2 * (R : ℝ) ^ (4 : ℕ)) :=
            Finset.sum_le_sum ha_bd
        _ = (q.divisors.card : ℝ) ^ 2 * (2 * (R : ℝ) ^ (4 : ℕ)) := by
            rw [Finset.sum_const, card_coprimeIcc hq1, nsmul_eq_mul]; field_simp [htot_pos.ne']
        _ ≤ (4 * (q : ℝ)) * (2 * (R : ℝ) ^ (4 : ℕ)) :=
            mul_le_mul_of_nonneg_right (card_divisors_sq_le_four_mul q) (by positivity)
        _ ≤ (4 * ((R : ℝ) ^ (2 : ℕ))) * (2 * (R : ℝ) ^ (4 : ℕ)) := by
            have hqR2_r : (q : ℝ) ≤ (R : ℝ) ^ (2 : ℕ) := by exact_mod_cast hqR2
            gcongr
        _ = 8 * ((R : ℝ) ^ (6 : ℕ)) := by ring
    have hcard_S : (S.card : ℝ) ≤ (R : ℝ) ^ (2 : ℕ) := by
      have hsub_S : S ⊆ Finset.Icc 1 (R ^ 2) := fun q hq ↦ by
        obtain ⟨hq1, hqR2, _⟩ := mem_sqfreeIcc.mp (Finset.mem_filter.mp (hS hq)).1
        exact Finset.mem_Icc.mpr ⟨hq1, hqR2⟩
      exact_mod_cast (Finset.card_le_card hsub_S).trans (by simp [Nat.card_Icc])
    calc ‖∑ p ∈ P_far, (selbergCoeff R p.1 : ℂ) * E (θ + (p.2 : ℝ) / (p.1 : ℝ))‖
        ≤ ∑ p ∈ P_far, ‖(selbergCoeff R p.1 : ℂ) * E (θ + (p.2 : ℝ) / (p.1 : ℝ))‖ :=
          norm_sum_le _ _
      _ = ∑ p ∈ P, if ¬ isClose p then
            |selbergCoeff R p.1| * ‖E (θ + (p.2 : ℝ) / (p.1 : ℝ))‖ else 0 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hc : isClose p
          · simp only [hc, not_true_eq_false, ↓reduceIte]
          · simp only [hc, not_false_eq_true, ↓reduceIte, norm_mul, Complex.norm_real,
              Real.norm_eq_abs]
      _ = ∑ q ∈ S, ∑ a ∈ coprimeIcc q,
            if ¬ isClose (q, a) then |selbergCoeff R q| * ‖E (θ + (a : ℝ) / (q : ℝ))‖ else 0 := by
          rw [Finset.sum_biUnion hdisj_S]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_image (fun a₁ _ a₂ _ h12 ↦ congrArg Prod.snd h12)]
      _ ≤ ∑ _q ∈ S, 8 * ((R : ℝ) ^ (6 : ℕ)) := Finset.sum_le_sum hq_term
      _ = (S.card : ℝ) * (8 * ((R : ℝ) ^ (6 : ℕ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((R : ℝ) ^ (2 : ℕ)) * (8 * ((R : ℝ) ^ (6 : ℕ))) := by gcongr
      _ = 8 * ((R : ℝ) ^ (8 : ℕ)) := by ring
      _ ≤ 8 * (X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hR8_bd (by norm_num)
      _ = 8 * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) := by ring
  have hP_split : ∑ p ∈ P, (selbergCoeff R p.1 : ℂ) * E (θ + (p.2 : ℝ) / (p.1 : ℝ)) =
      (∑ p ∈ P_close, (selbergCoeff R p.1 : ℂ) * E (θ + (p.2 : ℝ) / (p.1 : ℝ))) +
      (∑ p ∈ P_far, (selbergCoeff R p.1 : ℂ) * E (θ + (p.2 : ℝ) / (p.1 : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not P isClose _).symm
  rw [hsum_rew, hP_split]
  calc ‖_ + _‖ ≤ ‖∑ p ∈ P_close, _‖ + ‖∑ p ∈ P_far, _‖ := norm_add_le _ _
    _ ≤ 2 * D16 ^ 3 * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) +
          8 * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) := add_le_add hclose_sum hfar_sum
    _ = (8 + 2 * D16 ^ 3) * X * ((2 : ℝ) ^ k) ^ (-(3 / 4 : ℝ)) := by ring

/-! ### 5. Periodic Approximation and Dyadic Fourier Decomposition -/

private lemma nat_pow_mul_inv_two_pow_le (A n : ℕ) :
    (n : ℝ) ^ A * ((2 : ℝ) ^ n)⁻¹ ≤ (A.factorial : ℝ) / (Real.log 2) ^ A := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hn : n = 0
  · subst hn
    by_cases hA : A = 0
    · subst hA; simp
    · rw [Nat.cast_zero, zero_pow hA, zero_mul]; positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hx_nn : 0 ≤ (n : ℝ) * Real.log 2 := by positivity
    have hexp_sum : ((n : ℝ) * Real.log 2) ^ A / (A.factorial : ℝ) ≤
        Real.exp ((n : ℝ) * Real.log 2) :=
      (Finset.single_le_sum (fun i _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self A))).trans
        (Real.sum_le_exp_of_nonneg hx_nn (A + 1))
    have hexp_eq : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hexp_eq, mul_pow, div_le_iff₀ (by positivity)] at hexp_sum
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ h2n_pos (by positivity)]
    linarith

private lemma unifAvg_abs_le_of_sq {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ)
    {M : ℝ} (hsq : (unifAvg S (fun x ↦ ((|f x| ^ 2 : ℝ) : ℂ))).re ≤ M) :
    (unifAvg S (fun x ↦ ((|f x| : ℝ) : ℂ))).re ≤ Real.sqrt M := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  rw [unifAvg_ofReal_re] at hsq ⊢
  have hcs : ((S.card : ℝ)⁻¹ * ∑ x ∈ S, |f x|) ^ 2 ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, |f x| ^ 2 := by
    have hfin : (∑ x ∈ S, |f x|) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, |f x| ^ 2 := by
      simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq S (fun x ↦ |f x|) (fun _ ↦ (1 : ℝ))
    rw [mul_pow, sq ((S.card : ℝ)⁻¹), mul_assoc]
    calc (S.card : ℝ)⁻¹ * ((S.card : ℝ)⁻¹ * (∑ x ∈ S, |f x|) ^ 2)
        ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ)⁻¹ * ((S.card : ℝ) * ∑ x ∈ S, |f x| ^ 2)) := by
          gcongr
      _ = (S.card : ℝ)⁻¹ * ∑ x ∈ S, |f x| ^ 2 := by field_simp [hcard_pos.ne']
  exact Real.le_sqrt_of_sq_le (hcs.trans hsq)

private lemma sq_le_factorial_of_four_le {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have hk_le : k + 1 ≤ k.factorial := by
      have : k + 1 ≤ k ^ 2 := by nlinarith
      exact this.trans ih
    calc (k + 1) ^ 2 = (k + 1) * (k + 1) := sq (k + 1)
      _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_left (k + 1) hk_le
      _ = (k + 1).factorial := (Nat.factorial_succ k).symm

private lemma lamPer_props {X : ℝ} (hX : (2 : ℝ) ^ (100 : ℕ) ≤ X) {Q : ℕ} (hQ2 : 2 ≤ Q) :
    let R := ⌊X ^ (1 / 10 : ℝ)⌋₊
    let i₀ := Nat.log 2 Q
    let lamPer : ℤ → ℝ := fun n ↦
      ∑ q ∈ (sqfreeIcc (R ^ 2)).filter (fun q ↦ q ≤ 2 ^ i₀), selbergCoeff R q * ramZ q n
    let C_per := max (36 / (Real.log 2) ^ (520 : ℕ))
      (Real.sqrt ((3 / 2 : ℝ) * momentConst 2) * (1 + 1 / Real.log 2) ^ (520 : ℕ))
    Function.Periodic lamPer (Q.factorial : ℤ) ∧
      (∀ a : ℤ,
        (unifAvg (Finset.Ico a (a + (Q.factorial : ℤ))) (fun x ↦ ((|lamPer x| : ℝ) : ℂ))).re ≤
          C_per * (Real.log (Q : ℝ)) ^ (520 : ℕ)) ∧
      ((unifAvg (dyadicInterval X) (fun x ↦ ((|lamPer (x : ℤ)| : ℝ) : ℂ))).re ≤
        C_per * (Real.log (Q : ℝ)) ^ (520 : ℕ)) ∧
      (∀ n : ℤ, |lamPer n| ≤ 4 * (Q : ℝ) ^ (2 : ℕ)) := by
  intro R i₀ lamPer C_per
  obtain ⟨_, _, hR1024, _, hlogX_lt_R, _⟩ := scale_bounds_of_large hX
  have hR1 : 1 ≤ R := by omega
  have h2i0_le_Q : 2 ^ i₀ ≤ Q := Nat.pow_log_le_self 2 (by omega)
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogQ_ge : Real.log 2 ≤ Real.log (Q : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hQ2)
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := lt_of_lt_of_le hlog2 hlogQ_ge
  have hper : Function.Periodic lamPer (Q.factorial : ℤ) := by
    intro n
    dsimp only [lamPer]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hq_sq, hq_le⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, _, _⟩ := mem_sqfreeIcc.mp hq_sq
    have hqdvd : q ∣ Q.factorial := Nat.dvd_factorial hq1 (hq_le.trans h2i0_le_Q)
    rw [ramZ_add_of_dvd (q := q) (by exact_mod_cast hqdvd)]
  have hsup : ∀ n : ℤ, |lamPer n| ≤ 4 * (Q : ℝ) ^ (2 : ℕ) := by
    intro n
    dsimp only [lamPer]
    let S₀ := (sqfreeIcc (R ^ 2)).filter (fun q ↦ q ≤ 2 ^ i₀)
    have hterm : ∀ q ∈ S₀, |selbergCoeff R q * ramZ q n| ≤ 4 * (Q : ℝ) := by
      intro q hq
      obtain ⟨hq_sq, hq_le⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, _, _⟩ := mem_sqfreeIcc.mp hq_sq
      have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      rw [abs_mul]
      calc |selbergCoeff R q| * |ramZ q n|
          ≤ ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) * (q.totient : ℝ) :=
            mul_le_mul (abs_selbergCoeff_le hR1 hq1) (abs_ramZ_le_totient hq1 n) (abs_nonneg _)
              (by positivity)
        _ = (q.divisors.card : ℝ) ^ 2 := by field_simp [htot_pos.ne']
        _ ≤ 4 * (q : ℝ) := card_divisors_sq_le_four_mul q
        _ ≤ 4 * (Q : ℝ) := by
            have : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq_le.trans h2i0_le_Q
            gcongr
    have hcard_S₀ : (S₀.card : ℝ) ≤ (Q : ℝ) := by
      have hsub : S₀ ⊆ Finset.Icc 1 (2 ^ i₀) := fun q hq ↦ by
        obtain ⟨hq_sq, hq_le⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_Icc.mpr ⟨(mem_sqfreeIcc.mp hq_sq).1, hq_le⟩
      have hc : S₀.card ≤ Q := (Finset.card_le_card hsub).trans
        ((by simp [Nat.card_Icc] : (Finset.Icc 1 (2 ^ i₀)).card ≤ 2 ^ i₀).trans h2i0_le_Q)
      exact_mod_cast hc
    calc |∑ q ∈ S₀, selbergCoeff R q * ramZ q n|
        ≤ ∑ q ∈ S₀, |selbergCoeff R q * ramZ q n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ S₀, 4 * (Q : ℝ) := Finset.sum_le_sum hterm
      _ = (S₀.card : ℝ) * (4 * (Q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ) * (4 * (Q : ℝ)) := by gcongr
      _ = 4 * (Q : ℝ) ^ (2 : ℕ) := by ring
  let Z₀ := 2 ^ i₀
  have hZ₀1 : 1 ≤ Z₀ := Nat.one_le_pow i₀ 2 (by norm_num)
  let w₀ : ℕ → ℝ := fun q ↦
    if q ∈ (sqfreeIcc (R ^ 2)).filter (fun q ↦ q ≤ Z₀) then selbergCoeff R q else 0
  have hlam_eq : ∀ n : ℤ, lamPer n = ∑ q ∈ Finset.Icc 1 Z₀, w₀ q * ramZ q n := fun n ↦ by
    dsimp only [lamPer, w₀, Z₀]
    simp_rw [ite_zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q; simp only [Finset.mem_filter, Finset.mem_Icc, mem_sqfreeIcc]
    exact ⟨fun ⟨⟨a, b, c⟩, d⟩ ↦ ⟨⟨a, d⟩, ⟨a, b, c⟩, d⟩, fun ⟨_, h⟩ ↦ h⟩
  have hw₀ : ∀ q ∈ Finset.Icc 1 Z₀, |w₀ q| ≤ (q.divisors.card : ℝ) ^ 3 / (q : ℝ) := by
    intro q hq
    obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp hq
    dsimp only [w₀]; split_ifs
    · exact abs_selbergCoeff_le_div hR1 hq1
    · simp only [abs_zero]; positivity
  have hlogZ₀ : Real.log (Z₀ : ℝ) + 1 ≤ (1 + 1 / Real.log 2) * Real.log (Q : ℝ) := by
    have h1 : Real.log (Z₀ : ℝ) ≤ Real.log (Q : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hZ₀1) (by exact_mod_cast h2i0_le_Q)
    have h2 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (Q : ℝ) := by
      rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogQ_ge
    linarith
  have hsqrt_bd : ∀ c₀ : ℝ, 0 ≤ c₀ → c₀ ≤ (3 / 2 : ℝ) * momentConst 2 →
      Real.sqrt (c₀ * (Real.log (Z₀ : ℝ) + 1) ^ (momentExp 2)) ≤
        C_per * (Real.log (Q : ℝ)) ^ (520 : ℕ) := by
    intro c₀ hc₀ hc₀_hi
    have hexp2 : momentExp 2 = 520 * 2 := by rw [momentExp_def]; norm_num
    have hpow : (Real.log (Z₀ : ℝ) + 1) ^ (momentExp 2) =
        ((Real.log (Z₀ : ℝ) + 1) ^ (520 : ℕ)) ^ (2 : ℕ) := by rw [hexp2, pow_mul]
    rw [hpow, Real.sqrt_mul hc₀, Real.sqrt_sq (by positivity)]
    have hsr : Real.sqrt c₀ ≤ Real.sqrt ((3 / 2 : ℝ) * momentConst 2) := Real.sqrt_le_sqrt hc₀_hi
    have hpowQ : ((Real.log (Z₀ : ℝ) + 1) ^ (520 : ℕ)) ≤
        ((1 + 1 / Real.log 2) ^ (520 : ℕ)) * (Real.log (Q : ℝ)) ^ (520 : ℕ) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlogZ₀ 520
    have hright : Real.sqrt ((3 / 2 : ℝ) * momentConst 2) * (1 + 1 / Real.log 2) ^ (520 : ℕ) ≤
        C_per := le_max_right _ _
    calc Real.sqrt c₀ * ((Real.log (Z₀ : ℝ) + 1) ^ (520 : ℕ))
        ≤ Real.sqrt ((3 / 2 : ℝ) * momentConst 2) *
            (((1 + 1 / Real.log 2) ^ (520 : ℕ)) * (Real.log (Q : ℝ)) ^ (520 : ℕ)) :=
          mul_le_mul hsr hpowQ (by positivity) (Real.sqrt_nonneg _)
      _ = (Real.sqrt ((3 / 2 : ℝ) * momentConst 2) * (1 + 1 / Real.log 2) ^ (520 : ℕ)) *
            (Real.log (Q : ℝ)) ^ (520 : ℕ) := (mul_assoc _ _ _).symm
      _ ≤ C_per * (Real.log (Q : ℝ)) ^ (520 : ℕ) :=
          mul_le_mul_of_nonneg_right hright (by positivity)
  have hdyadic : (unifAvg (dyadicInterval X) (fun x ↦ ((|lamPer (x : ℤ)| : ℝ) : ℂ))).re ≤
      C_per * (Real.log (Q : ℝ)) ^ (520 : ℕ) := by
    obtain ⟨hL_pos, _, _⟩ := card_dyadicInterval_bounds (by linarith : 2 ≤ X)
    have hne : (dyadicInterval X).Nonempty := Finset.card_pos.mp hL_pos
    have hmom2 := dyadic_moment_ramZ_le (by linarith : 2 ≤ X) hZ₀1 (by norm_num : 1 ≤ 2) hw₀
    have hmc2 := momentConst_pos (by norm_num : 1 ≤ 2)
    simp_rw [hlam_eq] at hmom2 ⊢
    exact (unifAvg_abs_le_of_sq _ hne _ hmom2).trans
      (hsqrt_bd _ (by positivity) le_rfl)
  have hshort : ∀ a : ℤ,
      (unifAvg (Finset.Ico a (a + (Q.factorial : ℤ))) (fun x ↦ ((|lamPer x| : ℝ) : ℂ))).re ≤
        C_per * (Real.log (Q : ℝ)) ^ (520 : ℕ) := by
    intro a
    have hfact_pos : 1 ≤ Q.factorial := Nat.factorial_pos Q
    have hne : (Finset.Ico a (a + (Q.factorial : ℤ))).Nonempty := by rw [Finset.nonempty_Ico]; omega
    by_cases hQ4 : 4 ≤ Q
    · have hZ2_le : Z₀ ^ 2 ≤ Q.factorial :=
        (Nat.pow_le_pow_left h2i0_le_Q 2).trans (sq_le_factorial_of_four_le hQ4)
      have hmom2 := ico_moment_ramZ_le a hZ₀1 (by norm_num : 1 ≤ 2) hZ2_le hw₀
      simp_rw [hlam_eq] at hmom2 ⊢
      have hmc_pos := momentConst_pos (by norm_num : 1 ≤ 2)
      exact (unifAvg_abs_le_of_sq _ hne _ hmom2).trans
        (hsqrt_bd _ (by positivity) (by linarith))
    · have hQ_le3 : (Q : ℝ) ≤ 3 := by exact_mod_cast (by omega : Q ≤ 3)
      have hcard_pos : (0 : ℝ) < (Finset.Ico a (a + (Q.factorial : ℤ))).card :=
        Nat.cast_pos.mpr hne.card_pos
      rw [unifAvg_ofReal_re]
      have hpt36 : ∀ x ∈ Finset.Ico a (a + (Q.factorial : ℤ)), |lamPer x| ≤ 36 := fun x _ ↦ by
        calc |lamPer x| ≤ 4 * (Q : ℝ) ^ (2 : ℕ) := hsup x
          _ ≤ 4 * (3 : ℝ) ^ (2 : ℕ) := by gcongr
          _ = 36 := by norm_num
      have havg36 : ((Finset.Ico a (a + (Q.factorial : ℤ))).card : ℝ)⁻¹ *
          ∑ x ∈ Finset.Ico a (a + (Q.factorial : ℤ)), |lamPer x| ≤ 36 := by
        calc ((Finset.Ico a (a + (Q.factorial : ℤ))).card : ℝ)⁻¹ *
              ∑ x ∈ Finset.Ico a (a + (Q.factorial : ℤ)), |lamPer x|
            ≤ ((Finset.Ico a (a + (Q.factorial : ℤ))).card : ℝ)⁻¹ *
              ∑ _x ∈ Finset.Ico a (a + (Q.factorial : ℤ)), (36 : ℝ) := by
              gcongr with x hx; exact hpt36 x hx
          _ = 36 := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']
      have hleft : 36 / (Real.log 2) ^ (520 : ℕ) ≤ C_per := le_max_left _ _
      calc ((Finset.Ico a (a + (Q.factorial : ℤ))).card : ℝ)⁻¹ *
            ∑ x ∈ Finset.Ico a (a + (Q.factorial : ℤ)), |lamPer x|
          ≤ 36 := havg36
        _ = (36 / (Real.log 2) ^ (520 : ℕ)) * (Real.log 2) ^ (520 : ℕ) :=
            (div_mul_cancel₀ 36 (pow_ne_zero 520 hlog2.ne')).symm
        _ ≤ C_per * (Real.log (Q : ℝ)) ^ (520 : ℕ) := by gcongr
  exact ⟨hper, hshort, hdyadic, hsup⟩

private lemma shell_g'_bound {X c : ℝ} (hX : (2 : ℝ) ^ (100 : ℕ) ≤ X) (hc0 : 0 < c) (hc1 : c < 1)
    {i₀ i₁ : ℕ} (hi₀_pos : 1 ≤ i₀) (hi₀_le_i₁ : i₀ ≤ i₁)
    (hi₁_lt : ((momentExp (⌈4 / c⌉₊ + 1) + 2 : ℕ) : ℝ) *
      (Real.log (Real.log X) / Real.log 2) < ((i₁ + 1 : ℕ) : ℝ))
    (j : Fin (i₁ - i₀ + 1)) :
    let m_c := ⌈4 / c⌉₊ + 1
    let R := ⌊X ^ (1 / 10 : ℝ)⌋₊
    let m_len := i₁ - i₀ + 1
    let k := i₀ + j.1
    let S_j := if j.1 + 1 < m_len then
      (sqfreeIcc (R ^ 2)).filter (fun q ↦ 2 ^ k < q ∧ q ≤ 2 ^ (k + 1))
    else
      (sqfreeIcc (R ^ 2)).filter (fun q ↦ 2 ^ i₁ < q)
    let f_j : ℤ → ℝ := fun n ↦ ∑ q ∈ S_j, selbergCoeff R q * ramZ q n
    let T_j : ℝ := ((2 : ℝ) ^ k) ^ (c / 2)
    let g'_j : ℤ → ℝ := fun n ↦ if T_j < |f_j n| then f_j n else 0
    let C_bulk : ℝ := (3 / 2 : ℝ) * momentConst m_c *
      (2 * (1 + 1 / Real.log 2) * Real.log 2) ^ (momentExp m_c) *
      (((momentExp m_c).factorial : ℝ) / (Real.log 2) ^ (momentExp m_c))
    let C_tail : ℝ := 3 * momentConst m_c * (1 + 1 / Real.log 2) ^ (momentExp m_c)
    (unifAvg (dyadicInterval X) (fun x ↦ ((|g'_j (x : ℤ)| : ℝ) : ℂ))).re ≤
      max C_bulk C_tail * ((2 : ℝ) ^ k)⁻¹ := by
  intro m_c R m_len k S_j f_j T_j g'_j C_bulk C_tail
  let A_c := momentExp m_c + 2
  obtain ⟨h16, _, hR1024, _, _, _⟩ := scale_bounds_of_large hX
  have hR1 : 1 ≤ R := by omega
  have hX_pos : 0 < X := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX_ge2 : 2 ≤ Real.log X := by
    have h1 : Real.log 16 ≤ Real.log X := Real.log_le_log (by norm_num) h16
    have h2 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hmc_ge6 : 6 ≤ m_c := by
    have : 4 < ⌈4 / c⌉₊ := Nat.lt_ceil.mpr (by rw [lt_div_iff₀ hc0]; push_cast; linarith)
    omega
  have hmc_pos : 0 < momentConst m_c := momentConst_pos (by omega)
  have hmc_exp : 2 ≤ (c / 2) * ((m_c - 1 : ℕ) : ℝ) := by
    have h4c : 4 / c ≤ ((m_c - 1 : ℕ) : ℝ) := by
      dsimp only [m_c]; rw [Nat.add_sub_cancel]; exact Nat.le_ceil (4 / c)
    rw [div_le_iff₀ hc0] at h4c; linarith
  have hTj_pos : 0 < T_j := by dsimp [T_j]; positivity
  have hmarkov_pt : ∀ x ∈ dyadicInterval X,
      |g'_j (x : ℤ)| ≤ T_j ^ (-(m_c - 1 : ℕ) : ℝ) * |f_j (x : ℤ)| ^ m_c := by
    intro x _
    dsimp only [g'_j]
    split_ifs with hgt
    · calc |f_j (x : ℤ)| = T_j ^ (-(m_c - 1 : ℕ) : ℝ) *
            (T_j ^ ((m_c - 1 : ℕ) : ℝ) * |f_j (x : ℤ)|) := by
            rw [← mul_assoc, ← Real.rpow_add hTj_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ T_j ^ (-(m_c - 1 : ℕ) : ℝ) *
            (|f_j (x : ℤ)| ^ ((m_c - 1 : ℕ) : ℝ) * |f_j (x : ℤ)|) := by gcongr
        _ = T_j ^ (-(m_c - 1 : ℕ) : ℝ) * |f_j (x : ℤ)| ^ m_c := by
            congr 1; rw [Real.rpow_natCast, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m_c)]
    · simp only [abs_zero]; positivity
  have hmarkov : (unifAvg (dyadicInterval X) (fun x ↦ ((|g'_j (x : ℤ)| : ℝ) : ℂ))).re ≤
      T_j ^ (-(m_c - 1 : ℕ) : ℝ) *
        (unifAvg (dyadicInterval X) (fun x ↦ ((|f_j (x : ℤ)| ^ m_c : ℝ) : ℂ))).re := by
    rw [unifAvg_ofReal_re, unifAvg_ofReal_re, ← mul_assoc, mul_comm (T_j ^ _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x hx ↦ hmarkov_pt x hx
  have hT_pow_le : T_j ^ (-(m_c - 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ k) ^ (-2 : ℝ) := by
    dsimp only [T_j]
    rw [← Real.rpow_mul (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ?_
    linarith [hmc_exp]
  let Zj := if j.1 + 1 < m_len then 2 ^ (k + 1) else R ^ 2
  have hZj1 : 1 ≤ Zj := by
    dsimp [Zj]; split_ifs
    · exact Nat.one_le_pow _ 2 (by norm_num)
    · exact Nat.one_le_pow 2 R hR1
  let wj : ℕ → ℝ := fun q ↦ if q ∈ S_j then selbergCoeff R q else 0
  have hfj_eq : ∀ n : ℤ, f_j n = ∑ q ∈ Finset.Icc 1 Zj, wj q * ramZ q n := fun n ↦ by
    dsimp only [f_j, wj, Zj, S_j]
    split_ifs with hlt
    · simp_rw [ite_zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [Finset.mem_filter, Finset.mem_Icc, mem_sqfreeIcc]
      exact ⟨fun ⟨⟨a, b, c⟩, d, e⟩ ↦ ⟨⟨a, e⟩, ⟨a, b, c⟩, d, e⟩, fun ⟨_, h⟩ ↦ h⟩
    · simp_rw [ite_zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [Finset.mem_filter, Finset.mem_Icc, mem_sqfreeIcc]
      exact ⟨fun ⟨⟨a, b, c⟩, d⟩ ↦ ⟨⟨a, b⟩, ⟨a, b, c⟩, d⟩, fun ⟨_, h⟩ ↦ h⟩
  have hwj : ∀ q ∈ Finset.Icc 1 Zj, |wj q| ≤ (q.divisors.card : ℝ) ^ 3 / (q : ℝ) := fun q hq ↦ by
    dsimp only [wj]; split_ifs
    · exact abs_selbergCoeff_le_div hR1 (Finset.mem_Icc.mp hq).1
    · simp only [abs_zero]; positivity
  have hmom := dyadic_moment_ramZ_le (by linarith : 2 ≤ X) hZj1 (by omega : 1 ≤ m_c) hwj
  simp_rw [hfj_eq] at hmarkov
  have h2_split : ((2 : ℝ) ^ k) ^ (-2 : ℝ) = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ := by
    have h22 : (-2 : ℝ) = ((-1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) := by norm_num
    rw [h22, Real.rpow_add (by positivity), Real.rpow_intCast, zpow_neg_one]
  by_cases hlast : j.1 + 1 < m_len
  · have hZj_eq : Zj = 2 ^ (k + 1) := ite_eq_left_iff.mpr fun h ↦ (h hlast).elim
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hlogZj : Real.log (Zj : ℝ) + 1 ≤
        (2 * (1 + 1 / Real.log 2) * Real.log 2) * (k : ℝ) := by
      have h1 : Real.log (Zj : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [hZj_eq]; push_cast; rw [Real.log_pow]; push_cast; ring
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hcancel : (2 * (1 + 1 / Real.log 2) * Real.log 2) * (k : ℝ) =
          2 * (k : ℝ) * Real.log 2 + 2 * (k : ℝ) := by field_simp [hlog2.ne']
      have hk1_r : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [h1, hcancel, hk1_r]; nlinarith
    calc (unifAvg (dyadicInterval X) (fun x ↦ ((|g'_j (x : ℤ)| : ℝ) : ℂ))).re
        ≤ T_j ^ (-(m_c - 1 : ℕ) : ℝ) *
            ((3 / 2 : ℝ) * momentConst m_c * (Real.log (Zj : ℝ) + 1) ^ (momentExp m_c)) :=
          hmarkov.trans (mul_le_mul_of_nonneg_left hmom (by positivity))
      _ ≤ ((2 : ℝ) ^ k) ^ (-2 : ℝ) *
            ((3 / 2 : ℝ) * momentConst m_c *
              ((2 * (1 + 1 / Real.log 2) * Real.log 2) * (k : ℝ)) ^ (momentExp m_c)) :=
          mul_le_mul hT_pow_le (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hlogZj _) (by positivity))
            (by positivity) (by positivity)
      _ = ((3 / 2 : ℝ) * momentConst m_c *
            (2 * (1 + 1 / Real.log 2) * Real.log 2) ^ (momentExp m_c)) *
            ((k : ℝ) ^ (momentExp m_c) * ((2 : ℝ) ^ k)⁻¹) * ((2 : ℝ) ^ k)⁻¹ := by
          rw [h2_split, mul_pow]; ring
      _ ≤ C_bulk * ((2 : ℝ) ^ k)⁻¹ := by
          dsimp only [C_bulk]; gcongr; exact nat_pow_mul_inv_two_pow_le (momentExp m_c) k
      _ ≤ max C_bulk C_tail * ((2 : ℝ) ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hkj_eq : k = i₁ := by dsimp [k, m_len] at *; omega
    have hZj_eq : Zj = R ^ 2 := ite_eq_right_iff.mpr fun h ↦ (hlast h).elim
    have hR2_le_X : (Zj : ℝ) ≤ X := by
      rw [hZj_eq, Nat.cast_pow]; dsimp [R]
      have h1 : (⌊X ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ X ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
      calc ((⌊X ^ (1 / 10 : ℝ)⌋₊ : ℝ) ^ (2 : ℕ)) ≤ (X ^ (1 / 10 : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = X ^ (1 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = X := Real.rpow_one X
    have hlogZj : Real.log (Zj : ℝ) + 1 ≤ (1 + 1 / Real.log 2) * Real.log X := by
      have h1 : Real.log (Zj : ℝ) ≤ Real.log X :=
        Real.log_le_log (Nat.cast_pos.mpr hZj1) hR2_le_X
      have h2 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log X := by
        rw [one_div_mul_eq_div, one_le_div hlog2]; linarith [Real.log_two_lt_d9]
      linarith
    have hlogX_le_2 : Real.log X ≤ (2 : ℝ) ^ (((i₁ + 1 : ℕ) : ℝ) / (A_c : ℝ)) := by
      have hAc_pos : (0 : ℝ) < (A_c : ℝ) := Nat.cast_pos.mpr (by omega)
      have hi₁_lt' : (A_c : ℝ) * Real.log (Real.log X) < ((i₁ + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [← div_lt_iff₀ hlog2, mul_div_assoc]; exact hi₁_lt
      have hexp_lt : Real.log (Real.log X) < (((i₁ + 1 : ℕ) : ℝ) / (A_c : ℝ)) * Real.log 2 := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hAc_pos]; linarith
      calc Real.log X = Real.exp (Real.log (Real.log X)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp ((((i₁ + 1 : ℕ) : ℝ) / (A_c : ℝ)) * Real.log 2) :=
            Real.exp_le_exp.mpr hexp_lt.le
        _ = (2 : ℝ) ^ (((i₁ + 1 : ℕ) : ℝ) / (A_c : ℝ)) := by
            rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    have hpow_tail : ((2 : ℝ) ^ k) ^ (-2 : ℝ) * (Real.log X) ^ (momentExp m_c) ≤
        2 * ((2 : ℝ) ^ k)⁻¹ := by
      rw [hkj_eq] at h2_split ⊢
      have h1 : (Real.log X) ^ (momentExp m_c) ≤
          (2 : ℝ) ^ ((((i₁ + 1 : ℕ) : ℝ) / (A_c : ℝ)) * (momentExp m_c : ℝ)) := by
        calc (Real.log X) ^ (momentExp m_c)
            ≤ ((2 : ℝ) ^ (((i₁ + 1 : ℕ) : ℝ) / (A_c : ℝ))) ^ (momentExp m_c) :=
              pow_le_pow_left₀ (by linarith) hlogX_le_2 _
          _ = (2 : ℝ) ^ ((((i₁ + 1 : ℕ) : ℝ) / (A_c : ℝ)) * (momentExp m_c : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hexp_le :
          (((i₁ + 1 : ℕ) : ℝ) / (A_c : ℝ)) * (momentExp m_c : ℝ) ≤ (i₁ : ℝ) + 1 := by
        have hAc_ge : (momentExp m_c : ℝ) ≤ (A_c : ℝ) := by dsimp [A_c]; push_cast; linarith
        have hAc_pos : (0 : ℝ) < (A_c : ℝ) := Nat.cast_pos.mpr (by omega)
        calc (((i₁ + 1 : ℕ) : ℝ) / (A_c : ℝ)) * (momentExp m_c : ℝ)
            = ((i₁ + 1 : ℕ) : ℝ) * ((momentExp m_c : ℝ) / (A_c : ℝ)) := by ring
          _ ≤ ((i₁ + 1 : ℕ) : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one hAc_pos).mpr hAc_ge) (Nat.cast_nonneg _)
          _ = (i₁ : ℝ) + 1 := by push_cast; ring
      have h2 : (2 : ℝ) ^ ((((i₁ + 1 : ℕ) : ℝ) / (A_c : ℝ)) * (momentExp m_c : ℝ)) ≤
          2 * (2 : ℝ) ^ i₁ := by
        calc (2 : ℝ) ^ ((((i₁ + 1 : ℕ) : ℝ) / (A_c : ℝ)) * (momentExp m_c : ℝ))
            ≤ (2 : ℝ) ^ ((i₁ : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = 2 * (2 : ℝ) ^ i₁ := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]; ring
      have h2i1_pos : (0 : ℝ) < (2 : ℝ) ^ i₁ := by positivity
      calc ((2 : ℝ) ^ i₁) ^ (-2 : ℝ) * (Real.log X) ^ (momentExp m_c)
          ≤ ((2 : ℝ) ^ i₁) ^ (-2 : ℝ) * (2 * (2 : ℝ) ^ i₁) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = 2 * ((2 : ℝ) ^ i₁)⁻¹ := by rw [h2_split]; field_simp [h2i1_pos.ne']
    calc (unifAvg (dyadicInterval X) (fun x ↦ ((|g'_j (x : ℤ)| : ℝ) : ℂ))).re
        ≤ T_j ^ (-(m_c - 1 : ℕ) : ℝ) *
            ((3 / 2 : ℝ) * momentConst m_c * (Real.log (Zj : ℝ) + 1) ^ (momentExp m_c)) :=
          hmarkov.trans (mul_le_mul_of_nonneg_left hmom (by positivity))
      _ ≤ ((2 : ℝ) ^ k) ^ (-2 : ℝ) *
            ((3 / 2 : ℝ) * momentConst m_c *
              ((1 + 1 / Real.log 2) * Real.log X) ^ (momentExp m_c)) :=
          mul_le_mul hT_pow_le (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hlogZj _) (by positivity))
            (by positivity) (by positivity)
      _ = ((3 / 2 : ℝ) * momentConst m_c * (1 + 1 / Real.log 2) ^ (momentExp m_c)) *
            (((2 : ℝ) ^ k) ^ (-2 : ℝ) * (Real.log X) ^ (momentExp m_c)) := by rw [mul_pow]; ring
      _ ≤ ((3 / 2 : ℝ) * momentConst m_c * (1 + 1 / Real.log 2) ^ (momentExp m_c)) *
            (2 * ((2 : ℝ) ^ k)⁻¹) := mul_le_mul_of_nonneg_left hpow_tail (by positivity)
      _ = C_tail * ((2 : ℝ) ^ k)⁻¹ := by dsimp only [C_tail]; ring
      _ ≤ max C_bulk C_tail * ((2 : ℝ) ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma sum_range_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  induction n with
  | zero => simp [inv_nonneg.mpr h1r.le]
  | succ m ih =>
    have hstep : ∑ j ∈ Finset.range (m + 1), r ^ j = 1 + r * ∑ j ∈ Finset.range m, r ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ pow_succ' r j)
    rw [hstep]
    calc 1 + r * ∑ j ∈ Finset.range m, r ^ j
        ≤ 1 + r * (1 - r)⁻¹ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hr0)
      _ = (1 - r)⁻¹ := by field_simp [h1r.ne']; ring

private lemma shell_fourier_sum_bound {X c C_shell_g' K_shell : ℝ} {Q i₀ m_len : ℕ}
    (hX2 : 2 ≤ X) (hc0 : 0 < c) (hc1 : c < 1)
    (hC_shell : 0 < C_shell_g') (hK_shell : 0 < K_shell)
    (hQ1 : 1 ≤ Q) (hQ_lt : Q < 2 ^ (i₀ + 1))
    (f g g' : Fin m_len → ℤ → ℝ)
    (hf_split : ∀ j n, g j n = f j n - g' j n)
    (hg_bd : ∀ j n, |g j n| ≤ ((2 : ℝ) ^ (i₀ + j.1)) ^ (c / 2))
    (hf_hat : ∀ j,
      dyadicFourierSup X (f j) ≤ K_shell * X * ((2 : ℝ) ^ (i₀ + j.1)) ^ (-(3 / 4 : ℝ)))
    (hg'_avg : ∀ j,
      (unifAvg (dyadicInterval X) (fun x ↦ ((|g' j (x : ℤ)| : ℝ) : ℂ))).re ≤
        C_shell_g' * ((2 : ℝ) ^ (i₀ + j.1))⁻¹) :
    (∑ j : Fin m_len, (dyadicFourierSup X (g j)) ^ c * (supNormZ (g j)) ^ (1 - c)) ≤
      ((K_shell + 2 * C_shell_g') ^ c *
        ((2 : ℝ) ^ (c / 4) / ((2 : ℝ) ^ (c / 4) - 1)) * (2 : ℝ) ^ (c / 4)) *
        X ^ c * (Q : ℝ) ^ (-c / 4) := by
  let C_f_tot : ℝ := K_shell + 2 * C_shell_g'
  let S_geom : ℝ := (2 : ℝ) ^ (c / 4) / ((2 : ℝ) ^ (c / 4) - 1)
  have hX_pos : 0 < X := by linarith
  have h2c4_gt1 : 1 < (2 : ℝ) ^ (c / 4) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hS_geom_pos : 0 < S_geom := div_pos (by positivity) (by linarith)
  have hC_f_pos : 0 < C_f_tot := by positivity
  obtain ⟨hcard_pos, _, hcard_hi⟩ := card_dyadicInterval_bounds hX2
  have hterm_c : ∀ j : Fin m_len,
      (dyadicFourierSup X (g j)) ^ c * (supNormZ (g j)) ^ (1 - c) ≤
        C_f_tot ^ c * X ^ c * ((2 : ℝ) ^ (i₀ + j.1)) ^ (-c / 4) := by
    intro j
    let kj := i₀ + j.1
    have hg'_hat : dyadicFourierSup X (g' j) ≤
        2 * C_shell_g' * X * ((2 : ℝ) ^ kj) ^ (-(3 / 4 : ℝ)) := by
      refine dyadicFourierSup_le_of_forall X _ (by positivity) fun θ ↦ ?_
      have hsum_abs : ∑ x ∈ dyadicInterval X, |g' j (x : ℤ)| ≤
          2 * C_shell_g' * X * ((2 : ℝ) ^ kj)⁻¹ := by
        have havg := hg'_avg j; rw [unifAvg_ofReal_re] at havg
        calc ∑ x ∈ dyadicInterval X, |g' j (x : ℤ)|
            = ((dyadicInterval X).card : ℝ) *
                (((dyadicInterval X).card : ℝ)⁻¹ * ∑ x ∈ dyadicInterval X, |g' j (x : ℤ)|) := by
              have hpos : (0 : ℝ) < (dyadicInterval X).card := Nat.cast_pos.mpr hcard_pos
              field_simp [hpos.ne']
          _ ≤ (2 * X) * (C_shell_g' * ((2 : ℝ) ^ kj)⁻¹) :=
              mul_le_mul hcard_hi havg (by positivity) (by positivity)
          _ = 2 * C_shell_g' * X * ((2 : ℝ) ^ kj)⁻¹ := by ring
      have hinv_le : ((2 : ℝ) ^ kj)⁻¹ ≤ ((2 : ℝ) ^ kj) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)
      calc ‖∑ x ∈ dyadicInterval X, (g' j (x : ℤ) : ℂ) * CircleMethod.stdExp (θ * (x : ℝ))‖
          ≤ ∑ x ∈ dyadicInterval X, ‖(g' j (x : ℤ) : ℂ) * CircleMethod.stdExp (θ * (x : ℝ))‖ :=
            norm_sum_le _ _
        _ = ∑ x ∈ dyadicInterval X, |g' j (x : ℤ)| := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, CircleMethod.norm_stdExp, mul_one]
        _ ≤ 2 * C_shell_g' * X * ((2 : ℝ) ^ kj)⁻¹ := hsum_abs
        _ ≤ 2 * C_shell_g' * X * ((2 : ℝ) ^ kj) ^ (-(3 / 4 : ℝ)) := by gcongr
    have hg_hat : dyadicFourierSup X (g j) ≤
        C_f_tot * X * ((2 : ℝ) ^ kj) ^ (-(3 / 4 : ℝ)) := by
      refine dyadicFourierSup_le_of_forall X _ (by positivity) fun θ ↦ ?_
      have hsplit :
          ∑ x ∈ dyadicInterval X, (g j (x : ℤ) : ℂ) * CircleMethod.stdExp (θ * (x : ℝ)) =
          (∑ x ∈ dyadicInterval X, (f j (x : ℤ) : ℂ) * CircleMethod.stdExp (θ * (x : ℝ))) -
          (∑ x ∈ dyadicInterval X, (g' j (x : ℤ) : ℂ) * CircleMethod.stdExp (θ * (x : ℝ))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hf_split j (x : ℤ)]; push_cast; ring
      rw [hsplit]
      calc ‖_ - _‖ ≤ ‖∑ x ∈ dyadicInterval X, (f j (x : ℤ) : ℂ) * _‖ +
            ‖∑ x ∈ dyadicInterval X, (g' j (x : ℤ) : ℂ) * _‖ := norm_sub_le _ _
        _ ≤ dyadicFourierSup X (f j) + dyadicFourierSup X (g' j) :=
            add_le_add (norm_sum_dyadicInterval_stdExp_le _ _ _)
              (norm_sum_dyadicInterval_stdExp_le _ _ _)
        _ ≤ K_shell * X * ((2 : ℝ) ^ kj) ^ (-(3 / 4 : ℝ)) +
              2 * C_shell_g' * X * ((2 : ℝ) ^ kj) ^ (-(3 / 4 : ℝ)) :=
            add_le_add (hf_hat j) hg'_hat
        _ = C_f_tot * X * ((2 : ℝ) ^ kj) ^ (-(3 / 4 : ℝ)) := by dsimp [C_f_tot]; ring
    have hg_sup : supNormZ (g j) ≤ ((2 : ℝ) ^ kj) ^ (c / 2) :=
      supNormZ_le_of_forall (by positivity) (hg_bd j)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ kj := by positivity
    calc (dyadicFourierSup X (g j)) ^ c * (supNormZ (g j)) ^ (1 - c)
        ≤ (C_f_tot * X * ((2 : ℝ) ^ kj) ^ (-(3 / 4 : ℝ))) ^ c *
            (((2 : ℝ) ^ kj) ^ (c / 2)) ^ (1 - c) :=
          mul_le_mul (Real.rpow_le_rpow (dyadicFourierSup_nonneg _ _) hg_hat hc0.le)
            (Real.rpow_le_rpow (supNormZ_nonneg _) hg_sup (by linarith))
            (Real.rpow_nonneg (supNormZ_nonneg _) _) (by positivity)
      _ = C_f_tot ^ c * X ^ c *
            (((2 : ℝ) ^ kj) ^ (-(3 / 4 : ℝ) * c) * ((2 : ℝ) ^ kj) ^ (c / 2 * (1 - c))) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul h2k_pos.le, ← Real.rpow_mul h2k_pos.le]
          ring
      _ = C_f_tot ^ c * X ^ c *
            (((2 : ℝ) ^ kj) ^ (-(3 / 4 : ℝ) * c + c / 2 * (1 - c))) := by
          rw [← Real.rpow_add h2k_pos]
      _ ≤ C_f_tot ^ c * X ^ c * ((2 : ℝ) ^ kj) ^ (-c / 4) := by
          gcongr
          · exact one_le_pow₀ (by norm_num)
          · nlinarith [sq_nonneg c]
  have hgeom_c : (∑ j : Fin m_len, ((2 : ℝ) ^ (i₀ + j.1)) ^ (-c / 4)) ≤
      S_geom * (2 : ℝ) ^ (c / 4) * (Q : ℝ) ^ (-c / 4) := by
    let r := (2 : ℝ) ^ (-c / 4)
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hsum_eq : (∑ j : Fin m_len, ((2 : ℝ) ^ (i₀ + j.1)) ^ (-c / 4)) =
        ((2 : ℝ) ^ i₀) ^ (-c / 4) * ∑ j ∈ Finset.range m_len, r ^ j := by
      rw [Finset.sum_fin_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      split_ifs with hlt
      · dsimp [r]
        rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
          mul_comm (j : ℝ) (-c / 4), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      · exact absurd (Finset.mem_range.mp hj) hlt
    have hgeom : (∑ j ∈ Finset.range m_len, r ^ j) ≤ S_geom := by
      have h := sum_range_geom_le hr_nn hr_lt1 m_len
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (c / 4) := by positivity
      have h1r : 1 - r = ((2 : ℝ) ^ (c / 4) - 1) / (2 : ℝ) ^ (c / 4) := by
        dsimp [r]
        rw [neg_div, Real.rpow_neg (by norm_num), inv_eq_one_div, one_sub_div hpos.ne']
      have hinv : (1 - r)⁻¹ = S_geom := by dsimp only [S_geom]; rw [h1r, inv_div]
      linarith
    have hQi0 : ((2 : ℝ) ^ i₀) ^ (-c / 4) ≤ (2 : ℝ) ^ (c / 4) * (Q : ℝ) ^ (-c / 4) := by
      have hQ_lt_r : (Q : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ i₀ := by
        have h : (Q : ℝ) ≤ ((2 ^ (i₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hQ_lt.le
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h; exact h
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
      have h1 : ((2 : ℝ) * (2 : ℝ) ^ i₀) ^ (-c / 4) ≤ (Q : ℝ) ^ (-c / 4) :=
        Real.rpow_le_rpow_of_nonpos hQ_pos hQ_lt_r (by linarith)
      calc ((2 : ℝ) ^ i₀) ^ (-c / 4)
          = ((2 : ℝ) ^ (c / 4) * (2 : ℝ) ^ (-c / 4)) * ((2 : ℝ) ^ i₀) ^ (-c / 4) := by
            rw [← Real.rpow_add (by norm_num), show c / 4 + -c / 4 = 0 by ring, Real.rpow_zero,
              one_mul]
        _ = (2 : ℝ) ^ (c / 4) * (((2 : ℝ) * (2 : ℝ) ^ i₀) ^ (-c / 4)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
        _ ≤ (2 : ℝ) ^ (c / 4) * (Q : ℝ) ^ (-c / 4) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    calc (∑ j : Fin m_len, ((2 : ℝ) ^ (i₀ + j.1)) ^ (-c / 4))
        = ((2 : ℝ) ^ i₀) ^ (-c / 4) * ∑ j ∈ Finset.range m_len, r ^ j := hsum_eq
      _ ≤ ((2 : ℝ) ^ (c / 4) * (Q : ℝ) ^ (-c / 4)) * S_geom :=
          mul_le_mul hQi0 hgeom (by positivity) (by positivity)
      _ = S_geom * (2 : ℝ) ^ (c / 4) * (Q : ℝ) ^ (-c / 4) := by ring
  calc ∑ j : Fin m_len, (dyadicFourierSup X (g j)) ^ c * (supNormZ (g j)) ^ (1 - c)
      ≤ ∑ j : Fin m_len, C_f_tot ^ c * X ^ c * ((2 : ℝ) ^ (i₀ + j.1)) ^ (-c / 4) :=
        Finset.sum_le_sum fun j _ ↦ hterm_c j
    _ = C_f_tot ^ c * X ^ c * ∑ j : Fin m_len, ((2 : ℝ) ^ (i₀ + j.1)) ^ (-c / 4) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C_f_tot ^ c * X ^ c * (S_geom * (2 : ℝ) ^ (c / 4) * (Q : ℝ) ^ (-c / 4)) :=
        mul_le_mul_of_nonneg_left hgeom_c (by positivity)
    _ = (C_f_tot ^ c * S_geom * (2 : ℝ) ^ (c / 4)) * X ^ c * (Q : ℝ) ^ (-c / 4) := by ring

private noncomputable def lem4point3CPer : ℝ :=
  max (36 / ((Real.log 2) ^ (20 : ℕ)) ^ (26 : ℕ))
    (Real.sqrt ((3 / 2 : ℝ) * momentConst 2) * ((1 + 1 / Real.log 2) ^ (20 : ℕ)) ^ (26 : ℕ))

private lemma lem4point3CPer_eq :
    lem4point3CPer = max (36 / (Real.log 2) ^ (520 : ℕ))
      (Real.sqrt ((3 / 2 : ℝ) * momentConst 2) * (1 + 1 / Real.log 2) ^ (520 : ℕ)) := by
  simp only [lem4point3CPer, ← pow_mul]

private lemma lem4point3CPer_pos : 0 < lem4point3CPer := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

private lemma selbergMajorant_base_props {X : ℝ} (hX : (2 : ℝ) ^ (100 : ℕ) ≤ X) :
    (∀ n : ℤ, 0 ≤ selbergMajorant ⌊X ^ (1 / 10 : ℝ)⌋₊ n) ∧
      (∀ p ∈ dyadicInterval X, p.Prime →
        (1 / 80 : ℝ) * Real.log X ≤ selbergMajorant ⌊X ^ (1 / 10 : ℝ)⌋₊ (p : ℤ)) ∧
      ((unifAvg (dyadicInterval X)
        (fun x ↦ (selbergMajorant ⌊X ^ (1 / 10 : ℝ)⌋₊ (x : ℤ) : ℂ))).re ≤ 5) := by
  obtain ⟨_, _, _, hR_ge20, _, _⟩ := scale_bounds_of_large hX
  let R := ⌊X ^ (1 / 10 : ℝ)⌋₊
  have hR1 : 1 ≤ R := by omega
  have hX_pos : 0 < X := by positivity
  refine ⟨fun n ↦ selbergMajorant_nonneg R n, ?_, selbergMajorant_dyadic_avg_le hX⟩
  intro p hp hp_prime
  have hp_ge_X : X ≤ (p : ℝ) := (mem_dyadicInterval.mp hp).1
  have hR_le_X10 : (R : ℝ) ≤ X ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hX10_lt_X : X ^ (1 / 10 : ℝ) < X :=
    (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)).trans_eq (Real.rpow_one X)
  have hRp : R < p := by
    exact_mod_cast lt_of_le_of_lt hR_le_X10 (hX10_lt_X.trans_le hp_ge_X)
  rw [selbergMajorant_prime_eq hR1 hp_prime hRp]
  have hlogS := log_div_two_le_selbergS hR1
  have hlog20 : (1 / 20 : ℝ) * Real.log X ≤ Real.log (R : ℝ) := by
    calc (1 / 20 : ℝ) * Real.log X = Real.log (X ^ (1 / 20 : ℝ)) :=
          (Real.log_rpow hX_pos _).symm
      _ ≤ Real.log (R : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hR_ge20
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  linarith

private lemma lem4point3_decomp_raw {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ (C_h C_ginf B_ginf C_ghat : ℝ),
      0 < C_h ∧ 0 < C_ginf ∧ 0 < B_ginf ∧ 0 < C_ghat ∧
      ∀ {X : ℝ}, (2 : ℝ) ^ (100 : ℕ) ≤ X →
        ∀ {Q : ℕ}, 1 ≤ Q → (Q : ℝ) ≤ Real.log X →
          ∃ (lamPer h : ℤ → ℝ) (m : ℕ) (g : Fin m → ℤ → ℝ),
            Function.Periodic lamPer (Q.factorial : ℤ) ∧
            (∀ a : ℤ,
              (unifAvg (Finset.Ico a (a + (Q.factorial : ℤ)))
                (fun x ↦ ((|lamPer x| : ℝ) : ℂ))).re ≤
                lem4point3CPer * (Real.log (Q : ℝ)) ^ (520 : ℝ)) ∧
            ((unifAvg (dyadicInterval X) (fun x ↦ ((|lamPer (x : ℤ)| : ℝ) : ℂ))).re ≤
              lem4point3CPer * (Real.log (Q : ℝ)) ^ (520 : ℝ)) ∧
            (∀ n : ℤ, |lamPer n| ≤ 4 * (Q : ℝ) ^ 2) ∧
            (∀ i : Fin m, BddAbove (Set.range fun n : ℤ ↦ |g i n|)) ∧
            (∀ x ∈ dyadicInterval X,
              selbergMajorant ⌊X ^ (1 / 10 : ℝ)⌋₊ (x : ℤ) - lamPer (x : ℤ) =
                (∑ i : Fin m, g i (x : ℤ)) + h (x : ℤ)) ∧
            ((unifAvg (dyadicInterval X) (fun x ↦ ((|h (x : ℤ)| : ℝ) : ℂ))).re ≤
              C_h * (Q : ℝ)⁻¹) ∧
            ((∑ i : Fin m, supNormZ (g i)) ≤ C_ginf * (Real.log X) ^ B_ginf) ∧
            ((∑ i : Fin m,
              (dyadicFourierSup X (g i)) ^ c * (supNormZ (g i)) ^ (1 - c)) ≤
              C_ghat * X ^ c * (Q : ℝ) ^ (-c / 4)) := by
  let C_per := lem4point3CPer
  let m_c : ℕ := ⌈4 / c⌉₊ + 1
  have hmc_ge6 : 6 ≤ m_c := by
    have : 4 < ⌈4 / c⌉₊ := Nat.lt_ceil.mpr (by rw [lt_div_iff₀ hc0]; push_cast; linarith)
    omega
  let A_c : ℕ := momentExp m_c + 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_bulk : ℝ := (3 / 2 : ℝ) * momentConst m_c *
    (2 * (1 + 1 / Real.log 2) * Real.log 2) ^ (momentExp m_c) *
    (((momentExp m_c).factorial : ℝ) / (Real.log 2) ^ (momentExp m_c))
  let C_tail : ℝ := 3 * momentConst m_c * (1 + 1 / Real.log 2) ^ (momentExp m_c)
  let C_shell_g' : ℝ := max C_bulk C_tail
  let K_shell : ℝ := 8 + 2 * (Nat.divisorRpowBoundConst (1 / 16)) ^ 3
  let C_f_tot : ℝ := K_shell + 2 * C_shell_g'
  let S_geom : ℝ := (2 : ℝ) ^ (c / 4) / ((2 : ℝ) ^ (c / 4) - 1)
  have h2c4_gt1 : 1 < (2 : ℝ) ^ (c / 4) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hS_geom_pos : 0 < S_geom := div_pos (by positivity) (by linarith)
  have hmc_pos : 0 < momentConst m_c := momentConst_pos (by omega)
  have hC_bulk_pos : 0 < C_bulk := by
    have hfac : (0 : ℝ) < (momentExp m_c).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hC_shell_pos : 0 < C_shell_g' := lt_of_lt_of_le hC_bulk_pos (le_max_left _ _)
  have hK_shell_pos : 0 < K_shell := by
    have hdiv := Nat.divisorRpowBoundConst_pos (by norm_num : (0 : ℝ) < 1 / 16); positivity
  have hC_f_pos : 0 < C_f_tot := by positivity
  let C_h : ℝ := max 5 (4 * C_shell_g')
  let C_ginf : ℝ := (A_c : ℝ) / Real.log 2 + 1
  let B_ginf : ℝ := ((A_c + 1 : ℕ) : ℝ)
  let C_ghat : ℝ := C_f_tot ^ c * S_geom * (2 : ℝ) ^ (c / 4)
  refine ⟨C_h, C_ginf, B_ginf, C_ghat, by positivity, by positivity, by positivity,
    by positivity, ?_⟩
  intro X hX Q hQ1 hQ_log
  obtain ⟨h16, h32, hR1024, hR_ge20, hlogX_lt_R, _⟩ := scale_bounds_of_large hX
  let R := ⌊X ^ (1 / 10 : ℝ)⌋₊
  have hR1 : 1 ≤ R := by omega
  have hX_pos : 0 < X := by positivity
  by_cases hQ_eq1 : Q = 1
  · subst hQ_eq1
    have hzero_avg : ∀ {ι : Type} (s : Finset ι),
        (unifAvg s (fun _ ↦ ((|(0 : ℝ)| : ℝ) : ℂ))).re ≤
          lem4point3CPer * (Real.log ((1 : ℕ) : ℝ)) ^ (520 : ℝ) := fun s ↦ by
      simp only [abs_zero, Complex.ofReal_zero, unifAvg_def, Finset.sum_const_zero, mul_zero,
        Complex.zero_re, Nat.cast_one, Real.log_one, Real.zero_rpow (by norm_num : (520 : ℝ) ≠ 0)]
      exact le_rfl
    refine ⟨fun _ ↦ 0, selbergMajorant R, 0, Fin.elim0, fun _ ↦ rfl, fun _ ↦ hzero_avg _,
      hzero_avg _, fun _ ↦ by norm_num, fun i ↦ Fin.elim0 i,
      fun _ _ ↦ by simp only [sub_zero, Finset.univ_eq_empty, Finset.sum_empty, zero_add]; rfl,
      ?_, by simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity,
      by simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity⟩
    have habs : (fun x : ℕ ↦ ((|selbergMajorant R (x : ℤ)| : ℝ) : ℂ)) =
        fun x : ℕ ↦ (selbergMajorant R (x : ℤ) : ℂ) :=
      funext fun x ↦ by rw [abs_of_nonneg (selbergMajorant_nonneg R _)]
    rw [habs, Nat.cast_one, inv_one, mul_one]
    exact (selbergMajorant_dyadic_avg_le hX).trans (le_max_left 5 _)
  have hQ2 : 2 ≤ Q := by omega
  obtain ⟨hper, hshort, hdyadic, hsup⟩ := lamPer_props hX hQ2
  let i₀ := Nat.log 2 Q
  let lamPer : ℤ → ℝ := fun n ↦
    ∑ q ∈ (sqfreeIcc (R ^ 2)).filter (fun q ↦ q ≤ 2 ^ i₀), selbergCoeff R q * ramZ q n
  have h2i0_le_Q : 2 ^ i₀ ≤ Q := Nat.pow_log_le_self 2 (by omega)
  have hQ_lt_2i0 : Q < 2 ^ (i₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) Q
  have hlogX_ge2 : 2 ≤ Real.log X := by
    have h2Q : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
    linarith
  have hloglogX_pos : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
  let i₁ := ⌊(A_c : ℝ) * (Real.log (Real.log X) / Real.log 2)⌋₊
  have hi₀_le_i₁ : i₀ ≤ i₁ := by
    let N := ⌊Real.log X⌋₊
    have hQN : Q ≤ N := Nat.le_floor hQ_log
    have h2N : (2 : ℝ) ^ (Nat.log 2 N) ≤ Real.log X :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0) :
        (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ)).trans (Nat.floor_le (by linarith))
    have hlog2N : ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.log (Real.log X) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      have h := Real.log_le_log (by positivity) h2N; rwa [Real.log_pow] at h
    have hAc1 : (1 : ℝ) ≤ (A_c : ℝ) := by exact_mod_cast (by omega : 1 ≤ A_c)
    have hi0_r : (i₀ : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := by exact_mod_cast Nat.log_mono_right hQN
    exact Nat.le_floor (by nlinarith)
  let m_len := i₁ - i₀ + 1
  let k : Fin m_len → ℕ := fun j ↦ i₀ + j.1
  let S : Fin m_len → Finset ℕ := fun j ↦
    if j.1 + 1 < m_len then
      (sqfreeIcc (R ^ 2)).filter (fun q ↦ 2 ^ (k j) < q ∧ q ≤ 2 ^ (k j + 1))
    else
      (sqfreeIcc (R ^ 2)).filter (fun q ↦ 2 ^ i₁ < q)
  let f : Fin m_len → ℤ → ℝ := fun j n ↦ ∑ q ∈ S j, selbergCoeff R q * ramZ q n
  let T : Fin m_len → ℝ := fun j ↦ ((2 : ℝ) ^ (k j)) ^ (c / 2)
  let g : Fin m_len → ℤ → ℝ := fun j n ↦ if |f j n| ≤ T j then f j n else 0
  let g' : Fin m_len → ℤ → ℝ := fun j n ↦ if T j < |f j n| then f j n else 0
  let h : ℤ → ℝ := fun n ↦ ∑ j : Fin m_len, g' j n
  have hS_sub : ∀ j : Fin m_len,
      S j ⊆ (sqfreeIcc (R ^ 2)).filter (fun q ↦ 2 ^ (k j) < q) := by
    intro j q hq; dsimp only [S] at hq
    split_ifs at hq with hlt
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.1⟩
    · rw [show k j = i₁ by dsimp [k, m_len] at *; omega]; exact hq
  have hdecomp_all :
      ∀ n : ℤ, selbergMajorant R n - lamPer n = (∑ j : Fin m_len, g j n) + h n := by
    intro n
    have hsum_fg : (∑ j : Fin m_len, g j n) + h n = ∑ j : Fin m_len, f j n := by
      dsimp only [h]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [g, g']; split_ifs <;> linarith
    let S_per := (sqfreeIcc (R ^ 2)).filter (fun q ↦ q ≤ 2 ^ i₀)
    rw [hsum_fg, selbergMajorant_eq_sum_ramZ]
    change (∑ q ∈ sqfreeIcc (R ^ 2), selbergCoeff R q * ramZ q n) -
        (∑ q ∈ S_per, selbergCoeff R q * ramZ q n) =
      ∑ j : Fin m_len, ∑ q ∈ S j, selbergCoeff R q * ramZ q n
    have hdisj : ((Finset.univ : Finset (Fin m_len)) : Set (Fin m_len)).PairwiseDisjoint S := by
      intro j₁ _ j₂ _ hne; change Disjoint (S j₁) (S j₂)
      rw [Finset.disjoint_left]; intro q hq1 hq2; apply hne; ext
      dsimp only [S, k, m_len] at hq1 hq2
      split_ifs at hq1 hq2 with h1 h2 h2 <;> simp only [Finset.mem_filter] at hq1 hq2
      · have hlt1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (hq1.2.1.trans_le hq2.2.2)
        have hlt2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (hq2.2.1.trans_le hq1.2.2)
        omega
      · have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (hq2.2.trans_le hq1.2.2)
        omega
      · have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (hq1.2.trans_le hq2.2.2)
        omega
      · omega
    have hunion : sqfreeIcc (R ^ 2) = S_per ∪ Finset.univ.biUnion S := by
      ext q; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, S_per]
      refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
      · by_cases hq_le : q ≤ 2 ^ i₀
        · exact Or.inl (Finset.mem_filter.mpr ⟨hq, hq_le⟩)
        · right; by_cases hq_gt_i1 : 2 ^ i₁ < q
          · refine ⟨⟨i₁ - i₀, by dsimp [m_len]; omega⟩, ?_⟩
            dsimp only [S, m_len]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega)]
            exact Finset.mem_filter.mpr ⟨hq, hq_gt_i1⟩
          · push Not at hq_le hq_gt_i1; let d := Nat.log 2 (q - 1)
            have hq2 : 2 ≤ q := by have : 1 ≤ 2 ^ i₀ := Nat.one_le_pow i₀ 2 (by norm_num); omega
            have hd_lo : 2 ^ d ≤ q - 1 := Nat.pow_log_le_self 2 (by omega)
            have hd_hi : q - 1 < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) (q - 1)
            have hi0_le_d : i₀ ≤ d :=
              Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ i₀ ≤ q - 1)
            have hd_lt_i1 : d < i₁ :=
              (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
            refine ⟨⟨d - i₀, by dsimp [m_len]; omega⟩, ?_⟩
            dsimp only [S, k, m_len]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd (by omega) hc]
            simp only [show i₀ + (d - i₀) = d by omega]
            exact Finset.mem_filter.mpr ⟨hq, by omega, by omega⟩
      · rcases hq with hq | ⟨j, hq⟩
        · exact (Finset.mem_filter.mp hq).1
        · exact (Finset.mem_filter.mp (hS_sub j hq)).1
    have hdisj_per : Disjoint S_per (Finset.univ.biUnion S) := by
      rw [Finset.disjoint_left]; intro q hq1 hq2
      obtain ⟨_, hle⟩ := Finset.mem_filter.mp hq1
      obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.mp hq2
      obtain ⟨_, hgt⟩ := Finset.mem_filter.mp (hS_sub j hqj)
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show i₀ ≤ k j by dsimp [k]; omega)
      omega
    rw [hunion, Finset.sum_union hdisj_per, Finset.sum_biUnion hdisj]; ring
  have hg'_shell_bd : ∀ j : Fin m_len,
      (unifAvg (dyadicInterval X) (fun x ↦ ((|g' j (x : ℤ)| : ℝ) : ℂ))).re ≤
        C_shell_g' * ((2 : ℝ) ^ (k j))⁻¹ := fun j ↦
    shell_g'_bound hX hc0 hc1 (Nat.le_log_of_pow_le (by norm_num) hQ2) hi₀_le_i₁
      (by dsimp [i₁]; exact_mod_cast Nat.lt_floor_add_one _) j
  have hgeom_inv : (∑ j : Fin m_len, ((2 : ℝ) ^ (k j))⁻¹) ≤ 4 * (Q : ℝ)⁻¹ := by
    have hsum_eq : (∑ j : Fin m_len, ((2 : ℝ) ^ (k j))⁻¹) =
        ((2 : ℝ) ^ i₀)⁻¹ * ∑ j ∈ Finset.range m_len, ((2 : ℝ)⁻¹) ^ j := by
      rw [Finset.sum_fin_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      split_ifs with hlt
      · dsimp [k]; rw [pow_add, mul_inv, inv_pow]
      · exact absurd (Finset.mem_range.mp hj) hlt
    have hgeom : (∑ j ∈ Finset.range m_len, ((2 : ℝ)⁻¹) ^ j) ≤ 2 := by
      linarith [sum_range_geom_le (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1) m_len]
    have hQ_inv : ((2 : ℝ) ^ i₀)⁻¹ ≤ 2 * (Q : ℝ)⁻¹ := by
      have hQ_lt_r : (Q : ℝ) < 2 * (2 : ℝ) ^ i₀ := by
        have h : (Q : ℝ) < ((2 ^ (i₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hQ_lt_2i0
        rwa [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h
      have h2i0_pos : (0 : ℝ) < (2 : ℝ) ^ i₀ := by positivity
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h2i0_pos hQ_pos]; linarith
    calc (∑ j : Fin m_len, ((2 : ℝ) ^ (k j))⁻¹)
        = ((2 : ℝ) ^ i₀)⁻¹ * ∑ j ∈ Finset.range m_len, ((2 : ℝ)⁻¹) ^ j := hsum_eq
      _ ≤ (2 * (Q : ℝ)⁻¹) * 2 := mul_le_mul hQ_inv hgeom (by positivity) (by positivity)
      _ = 4 * (Q : ℝ)⁻¹ := by ring
  refine ⟨lamPer, h, m_len, g, hper,
    fun a ↦ by
      rw [lem4point3CPer_eq, show (520 : ℝ) = ((520 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hshort a,
    by
      rw [lem4point3CPer_eq, show (520 : ℝ) = ((520 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hdyadic,
    hsup, ?_, fun x _ ↦ hdecomp_all (x : ℤ), ?_, ?_, ?_⟩
  · intro j; refine ⟨T j, ?_⟩; rintro _ ⟨n, rfl⟩
    dsimp only [g]; split_ifs with hle
    · exact hle
    · simp only [abs_zero]; dsimp [T]; positivity
  · have htri : (unifAvg (dyadicInterval X) (fun x ↦ ((|h (x : ℤ)| : ℝ) : ℂ))).re ≤
        ∑ j : Fin m_len, (unifAvg (dyadicInterval X) (fun x ↦ ((|g' j (x : ℤ)| : ℝ) : ℂ))).re := by
      simp_rw [unifAvg_ofReal_re]; rw [← Finset.mul_sum, Finset.sum_comm]
      gcongr with x _; dsimp only [h]; exact abs_sum_le_sum_abs _ _
    calc (unifAvg (dyadicInterval X) (fun x ↦ ((|h (x : ℤ)| : ℝ) : ℂ))).re
        ≤ ∑ j : Fin m_len, C_shell_g' * ((2 : ℝ) ^ (k j))⁻¹ :=
          htri.trans (Finset.sum_le_sum fun j _ ↦ hg'_shell_bd j)
      _ = C_shell_g' * ∑ j : Fin m_len, ((2 : ℝ) ^ (k j))⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ C_shell_g' * (4 * (Q : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hgeom_inv hC_shell_pos.le
      _ ≤ C_h * (Q : ℝ)⁻¹ := by
          rw [show C_shell_g' * (4 * (Q : ℝ)⁻¹) = (4 * C_shell_g') * (Q : ℝ)⁻¹ by ring]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hi1_le : (i₁ : ℝ) ≤ (A_c : ℝ) * (Real.log (Real.log X) / Real.log 2) :=
      Nat.floor_le (by positivity)
    have hloglog_le : Real.log (Real.log X) ≤ Real.log X :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hm_le : (m_len : ℝ) ≤ C_ginf * Real.log X := by
      have hm_r : (m_len : ℝ) ≤ (i₁ : ℝ) + 1 := by
        exact_mod_cast (show m_len ≤ i₁ + 1 by dsimp [m_len]; omega)
      have h1 : (1 : ℝ) ≤ Real.log X := by linarith
      have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hloglog_le hlog2.le)
        (Nat.cast_nonneg A_c)
      dsimp only [C_ginf]
      linarith [show (A_c : ℝ) * (Real.log X / Real.log 2) = ((A_c : ℝ) / Real.log 2) * Real.log X
        by ring]
    have h2i1_le : (2 : ℝ) ^ i₁ ≤ (Real.log X) ^ A_c := by
      have hexp : (i₁ : ℝ) * Real.log 2 ≤ (A_c : ℝ) * Real.log (Real.log X) := by
        rw [← mul_div_assoc, le_div_iff₀ hlog2] at hi1_le; exact hi1_le
      calc (2 : ℝ) ^ i₁ = Real.exp ((i₁ : ℝ) * Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ ≤ Real.exp ((A_c : ℝ) * Real.log (Real.log X)) := Real.exp_le_exp.mpr hexp
        _ = (Real.log X) ^ A_c := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    have hsup_j : ∀ j : Fin m_len, supNormZ (g j) ≤ (Real.log X) ^ A_c := fun j ↦ by
      have hTj_le : T j ≤ (Real.log X) ^ A_c := by
        dsimp only [T]
        calc ((2 : ℝ) ^ (k j)) ^ (c / 2)
            ≤ ((2 : ℝ) ^ (k j)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
          _ = (2 : ℝ) ^ (k j) := Real.rpow_one _
          _ ≤ (2 : ℝ) ^ i₁ := pow_le_pow_right₀ (by norm_num) (by dsimp [k, m_len]; omega)
          _ ≤ (Real.log X) ^ A_c := h2i1_le
      refine (supNormZ_le_of_forall (by dsimp [T]; positivity) fun n ↦ ?_).trans hTj_le
      dsimp only [g]; split_ifs with hle
      exacts [hle, by simp only [abs_zero]; dsimp [T]; positivity]
    calc ∑ j : Fin m_len, supNormZ (g j)
        ≤ (m_len : ℝ) * (Real.log X) ^ A_c :=
          (Finset.sum_le_sum fun j _ ↦ hsup_j j).trans_eq (by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
      _ ≤ (C_ginf * Real.log X) * (Real.log X) ^ A_c := by gcongr
      _ = C_ginf * (Real.log X) ^ B_ginf := by
          dsimp only [B_ginf]; rw [Real.rpow_natCast, pow_succ]; ring
  · exact shell_fourier_sum_bound (by linarith : 2 ≤ X) hc0 hc1 hC_shell_pos hK_shell_pos hQ1
      hQ_lt_2i0 f g g' (fun j n ↦ by dsimp only [g, g']; split_ifs <;> linarith)
      (fun j n ↦ by
        dsimp only [g, T, k]; split_ifs with hle
        · exact hle
        · simp only [abs_zero]; positivity)
      (fun j ↦ dyadicFourierSup_shell_le hX (k j) (hS_sub j)) hg'_shell_bd

/-- Selberg-sieve prime majorant $\tilde{\Lambda}$ and its decomposition
$\tilde{\Lambda}(x) = \Lambda_{\mathrm{per}}(x) + \sum_{i < m} g_i(x) + h(x)$ on $[X, 2X)$ into a
$Q!$-periodic main term, Fourier-bounded shell components, and a small $\ell^1$-error term. -/
theorem lem4point3 :
    ∃ (X₀ c_maj C_avg C_per B_per C_sup : ℝ)
      (C_h C_ginf B_ginf C_ghat : ℝ → ℝ),
      16 ≤ X₀ ∧ 0 < c_maj ∧ 0 < C_avg ∧ 0 < C_per ∧ 1 ≤ B_per ∧ 0 < C_sup ∧
      (∀ {c : ℝ}, 0 < c → c < 1 →
        0 < C_h c ∧ 0 < C_ginf c ∧ 0 < B_ginf c ∧ 0 < C_ghat c) ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ tildeLam : ℤ → ℝ,
          (∀ n : ℤ, 0 ≤ tildeLam n) ∧
          (∀ p ∈ dyadicInterval X, p.Prime → c_maj * Real.log X ≤ tildeLam (p : ℤ)) ∧
          ((unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ))).re ≤ C_avg) ∧
          ∀ {c : ℝ}, 0 < c → c < 1 →
            ∀ {Q : ℕ}, 1 ≤ Q → (Q : ℝ) ≤ Real.log X →
              ∃ (lamPer h : ℤ → ℝ) (m : ℕ) (g : Fin m → ℤ → ℝ),
                Function.Periodic lamPer (Q.factorial : ℤ) ∧
                (∀ a : ℤ,
                  (unifAvg (Finset.Ico a (a + (Q.factorial : ℤ)))
                    (fun x ↦ ((|lamPer x| : ℝ) : ℂ))).re ≤
                    C_per * (Real.log (Q : ℝ)) ^ B_per) ∧
                ((unifAvg (dyadicInterval X) (fun x ↦ ((|lamPer (x : ℤ)| : ℝ) : ℂ))).re ≤
                  C_per * (Real.log (Q : ℝ)) ^ B_per) ∧
                (∀ n : ℤ, |lamPer n| ≤ C_sup * (Q : ℝ) ^ 2) ∧
                (∀ i : Fin m, BddAbove (Set.range fun n : ℤ ↦ |g i n|)) ∧
                (∀ x ∈ dyadicInterval X,
                  tildeLam (x : ℤ) - lamPer (x : ℤ) =
                    (∑ i : Fin m, g i (x : ℤ)) + h (x : ℤ)) ∧
                ((unifAvg (dyadicInterval X) (fun x ↦ ((|h (x : ℤ)| : ℝ) : ℂ))).re ≤
                  C_h c * (Q : ℝ)⁻¹) ∧
                ((∑ i : Fin m, supNormZ (g i)) ≤ C_ginf c * (Real.log X) ^ B_ginf c) ∧
                ((∑ i : Fin m,
                  (dyadicFourierSup X (g i)) ^ c * (supNormZ (g i)) ^ (1 - c)) ≤
                  C_ghat c * X ^ c * (Q : ℝ) ^ (-c / 4)) := by
  classical
  let C_h : ℝ → ℝ := fun c ↦
    if h : 0 < c ∧ c < 1 then (lem4point3_decomp_raw h.1 h.2).choose else 1
  let C_ginf : ℝ → ℝ := fun c ↦
    if h : 0 < c ∧ c < 1 then (lem4point3_decomp_raw h.1 h.2).choose_spec.choose else 1
  let B_ginf : ℝ → ℝ := fun c ↦
    if h : 0 < c ∧ c < 1 then
      (lem4point3_decomp_raw h.1 h.2).choose_spec.choose_spec.choose
    else 1
  let C_ghat : ℝ → ℝ := fun c ↦
    if h : 0 < c ∧ c < 1 then
      (lem4point3_decomp_raw h.1 h.2).choose_spec.choose_spec.choose_spec.choose
    else 1
  refine ⟨(2 : ℝ) ^ (100 : ℕ), 1 / 80, 5, lem4point3CPer, 520, 4, C_h, C_ginf, B_ginf, C_ghat,
    ?_, by norm_num, by norm_num, lem4point3CPer_pos, by norm_num, by norm_num, ?_, ?_⟩
  · have h4 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h4]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  · intro c hc0 hc1
    have hsp := (lem4point3_decomp_raw hc0 hc1).choose_spec.choose_spec.choose_spec.choose_spec
    simp only [C_h, C_ginf, B_ginf, C_ghat, dite_eq_left (And.intro hc0 hc1)]
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩
  · intro X hX
    obtain ⟨h0, h1, h2⟩ := selbergMajorant_base_props hX
    refine ⟨selbergMajorant ⌊X ^ (1 / 10 : ℝ)⌋₊, h0, h1, h2, fun {c} hc0 hc1 {Q} hQ1 hQ_log ↦ ?_⟩
    have hsp := (lem4point3_decomp_raw hc0 hc1).choose_spec.choose_spec.choose_spec.choose_spec
    simp only [C_h, C_ginf, B_ginf, C_ghat, dite_eq_left (And.intro hc0 hc1)]
    exact hsp.2.2.2.2 hX hQ1 hQ_log

end Papers.arxiv_2511_09365

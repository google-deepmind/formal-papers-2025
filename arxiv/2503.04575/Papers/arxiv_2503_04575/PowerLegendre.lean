module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "On Approximate
   Representation of Fractional Brownian Motion", arXiv:2503.04575,
   https://arxiv.org/abs/2503.04575, DOI: https://doi.org/10.1007/s11009-025-10219-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04575.LegendreBasis

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Power-Function Legendre Coefficients, Recurrences, and Raabe–Duhamel Asymptotics

Formalization under standard Lean axioms of the power-function Legendre expansion coefficients
`F_i^α`, their index and degree recurrences, Parseval identity, Raabe–Duhamel convergence test,
and `O(L^{-(2α + 1)})` truncation tail asymptotics from Konstantin A. Rybakov, *On Approximate
Representation of Fractional Brownian Motion* (`arXiv:2503.04575v3`,
`Rybakov_arXiv_v3.tex`).

## Main declarations

- **Power-function Legendre coefficients & recurrences**: `powerLegendreCoeff`,
  `powerLegendreCoeff_eq_sum`, `powerLegendreCoeff_eq_factorial_ratio`,
  `powerLegendreCoeff_index_succ`, `powerLegendreCoeff_add_nat_cleared`,
  `powerLegendreCoeff_add_nat_of_ne_zero`, `powerLegendreCoeff_add_nat`,
  `powerLegendreCoeff_mul_scale`.
- **Parseval, Raabe–Duhamel test, & tail decay**: `memLp_rpow_Icc`, `powerFunLp`,
  `coeFn_powerFunLp`, `inner_hatLegendreHilbertBasis_powerFunLp`,
  `hasSum_powerLegendreCoeff_sq`, `tsum_powerLegendreCoeff_sq`,
  `powerLegendreCoeff_natCast_eq_zero`, `powerLegendreCoeff_ne_zero`,
  `powerLegendreCoeff_sq_div_succ`, `tendsto_raabe_powerLegendreCoeff_sq`,
  `summable_dirichlet_powerLegendre_iff`, `integral_Ioi_dirichlet_powerLegendre`,
  `norm_sq_powerFunLp_sub_sum`, `exists_pos_tendsto_tail_tsum_powerLegendreCoeff_sq`,
  `exists_pos_tendsto_norm_powerFunLp_sub_sum`.

## Source correspondence

Read against `Rybakov_arXiv_v3.tex` (`arXiv:2503.04575v3`):
Section 3 (Eqs. (11)–(13), lines 196–213);
Section 4 (`T`-scaling of `F_i^{H+1/2}`, lines 388–390); Section 5, Remark 3 (lines
599–626).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04575

open Asymptotics Filter Finset MeasureTheory Polynomial Set
open scoped BigOperators ENNReal Nat NNReal Topology

/-! ### 1. Power-Function Expansion Coefficients `F_i^α` and Recurrences -/

section PowerLegendreCoeffs

/-- Expansion coefficient `F_i^α = ∫ t in [0, T], t ^ α * P̂(i, t) dt`. -/
def powerLegendreCoeff (α T : ℝ) (i : ℕ) : ℝ :=
  ∫ t in Set.Icc 0 T, t ^ α * hatLegendrePoly T i t

/-- Definitional formula for `powerLegendreCoeff`. -/
theorem powerLegendreCoeff_def (α T : ℝ) (i : ℕ) :
    powerLegendreCoeff α T i = ∫ t in Set.Icc 0 T, t ^ α * hatLegendrePoly T i t := by rfl

/-- Explicit finite-sum formula for `powerLegendreCoeff α T i` when `-1 < α` and `0 < T`. -/
theorem powerLegendreCoeff_eq_sum {α T : ℝ} (hα : -1 < α) (hT : 0 < T) (i : ℕ) :
    powerLegendreCoeff α T i = Real.sqrt ((2 * (i : ℝ) + 1) / T) * ∑ k ∈ Finset.range (i + 1),
        hatLegendreCoeff i k * (T ^ (α + 1) / (α + (k : ℝ) + 1)) := by
  rw [powerLegendreCoeff_def]
  have hterm_int : ∀ k ∈ Finset.range (i + 1),
      IntegrableOn (fun t : ℝ ↦ (hatLegendreCoeff i k / T ^ k) * t ^ (α + (k : ℝ)))
        (Set.Ioc 0 T) volume := fun k _ ↦
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith [Nat.cast_nonneg (α := ℝ) k]))).const_mul _
  have hcongr : ∫ t in Set.Icc 0 T, t ^ α * hatLegendrePoly T i t =
      Real.sqrt ((2 * (i : ℝ) + 1) / T) * ∫ t in Set.Ioc 0 T,
        ∑ k ∈ Finset.range (i + 1), (hatLegendreCoeff i k / T ^ k) * t ^ (α + (k : ℝ)) := by
    rw [integral_Icc_eq_integral_Ioc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hatLegendrePoly_def, mul_left_comm]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_natCast t k, show t ^ α * (hatLegendreCoeff i k * (t ^ (k : ℝ) / T ^ k)) =
      (hatLegendreCoeff i k / T ^ k) * (t ^ α * t ^ (k : ℝ)) by ring, ← Real.rpow_add ht.1]
  rw [hcongr, integral_finsetSum _ hterm_int]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hT.le,
    integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < α + (k : ℝ))),
    Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k] : α + (k : ℝ) + 1 ≠ 0),
    sub_zero, show α + (k : ℝ) + 1 = (α + 1) + (k : ℝ) by ring, Real.rpow_add hT,
    Real.rpow_natCast]
  field_simp [(by linarith [Nat.cast_nonneg (α := ℝ) k] : α + 1 + (k : ℝ) ≠ 0),
    pow_ne_zero k hT.ne']

private lemma prod_erase_range_sub (i r : ℕ) (hri : r ≤ i) :
    ∏ m ∈ (Finset.range (i + 1)).erase r, ((m : ℝ) - (r : ℝ)) =
      (-1 : ℝ) ^ r * (r ! : ℝ) * ((i - r)! : ℝ) := by
  have hdisj : Disjoint (Finset.range r) (Finset.Ico (r + 1) (i + 1)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    rw [Finset.mem_range] at hm1; rw [Finset.mem_Ico] at hm2; omega
  rw [show (Finset.range (i + 1)).erase r = Finset.range r ∪ Finset.Ico (r + 1) (i + 1) by
    ext m; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
    Finset.prod_union hdisj]
  have hleft : ∏ m ∈ Finset.range r, ((m : ℝ) - (r : ℝ)) = (-1 : ℝ) ^ r * (r ! : ℝ) := by
    rw [← Finset.prod_range_reflect (fun m ↦ ((m : ℝ) - (r : ℝ))) r]
    have hrew : ∏ m ∈ Finset.range r, (((r - 1 - m : ℕ) : ℝ) - (r : ℝ)) =
        ∏ m ∈ Finset.range r, (-1 : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hmr := Finset.mem_range.mp hm
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1; exact_mod_cast Finset.prod_range_add_one_eq_factorial r
  have hright : ∏ m ∈ Finset.Ico (r + 1) (i + 1), ((m : ℝ) - (r : ℝ)) = ((i - r)! : ℝ) := by
    rw [Finset.prod_Ico_eq_prod_range, show i + 1 - (r + 1) = i - r by omega]
    have hnat : ∏ m ∈ Finset.range (i - r), (((r + 1 + m : ℕ) : ℝ) - (r : ℝ)) =
        ∏ m ∈ Finset.range (i - r), ((m + 1 : ℕ) : ℝ) :=
      Finset.prod_congr rfl fun m _ ↦ by push_cast; ring
    rw [hnat]; exact_mod_cast Finset.prod_range_add_one_eq_factorial (i - r)
  rw [hleft, hright, mul_assoc]

private lemma sum_hatLegendreCoeff_div_eq (α : ℝ) (hα : -1 < α) (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), hatLegendreCoeff i k / (α + (k : ℝ) + 1) =
      fallingFactorial α i / risingFactorial (α + 1) (i + 1) := by
  let P : ℝ[X] := ∑ k ∈ Finset.range (i + 1),
    C (hatLegendreCoeff i k) * ∏ m ∈ (Finset.range (i + 1)).erase k, (X + C ((m : ℝ) + 1))
  let Q : ℝ[X] := _root_.descPochhammer ℝ i
  have hP_deg : P.natDegree ≤ i := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_le _ _).trans
      ((natDegree_prod_le _ _).trans ?_)
    rw [Finset.sum_congr rfl (fun _ _ ↦ natDegree_X_add_C _), Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_erase_of_mem hk, Finset.card_range, Nat.add_sub_cancel]
  have hPQ : P = Q := by
    by_contra hne
    have hdiff_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_deg : (P - Q).natDegree ≤ i :=
      (natDegree_sub_le P Q).trans (max_le hP_deg (_root_.descPochhammer_natDegree ℝ i).le)
    let pts : Finset ℝ := (Finset.range (i + 1)).image (fun r : ℕ ↦ -((r : ℝ) + 1))
    have hcard : pts.card = i + 1 := by
      have hinj : Function.Injective (fun r : ℕ ↦ -((r : ℝ) + 1)) := fun a b h ↦
        Nat.cast_injective (show (a : ℝ) = b by dsimp only at h; linarith)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hroots : ∀ x ∈ pts, x ∈ (P - Q).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hdiff_ne, IsRoot, eval_sub, sub_eq_zero]
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hPeval : P.eval (-((r : ℝ) + 1)) =
          hatLegendreCoeff i r * ((-1 : ℝ) ^ r * (r ! : ℝ) * ((i - r)! : ℝ)) := by
        simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
        rw [Finset.sum_eq_single r]
        · congr 1; rw [← prod_erase_range_sub i r hri]
          exact Finset.prod_congr rfl fun m _ ↦ by ring
        · intro k _ hkr
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkr.symm, hr⟩) (by ring), mul_zero]
        · intro hnr; exact absurd hr hnr
      have hQeval : Q.eval (-((r : ℝ) + 1)) =
          (-1 : ℝ) ^ i * ∏ m ∈ Finset.range i, ((r + 1 + m : ℕ) : ℝ) := by
        rw [show Q = _root_.descPochhammer ℝ i from rfl, descPochhammer_eval_eq_fallingFactorial,
          fallingFactorial_def]
        have hrew : ∏ m ∈ Finset.range i, (-((r : ℝ) + 1) - (m : ℝ)) =
            ∏ m ∈ Finset.range i, (-1 : ℝ) * ((r + 1 + m : ℕ) : ℝ) :=
          Finset.prod_congr rfl fun m _ ↦ by push_cast; ring
        rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hPeval, hQeval, hatLegendreCoeff_def]
      have hpow : (-1 : ℝ) ^ (i - r) * (-1 : ℝ) ^ r = (-1 : ℝ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hri]
      have hprod_asc (j : ℕ) : ∏ m ∈ Finset.range j, (r + 1 + m) = (r + 1).ascFactorial j := by
        induction j with | zero => simp | succ j ihj =>
          rw [Finset.prod_range_succ, Nat.ascFactorial_succ, ihj]; ring
      have hcast_eq : ((i + r).choose i : ℝ) * (i.choose r : ℝ) * ((r ! : ℝ) * ((i - r)! : ℝ)) =
          ∏ m ∈ Finset.range i, ((r + 1 + m : ℕ) : ℝ) := by
        refine mul_right_cancel₀ (Nat.cast_ne_zero.mpr r.factorial_ne_zero) ?_
        exact_mod_cast (calc
          ((i + r).choose i * i.choose r * (r ! * (i - r)!)) * r !
            = (i + r).choose i * (i.choose r * r ! * (i - r)!) * r ! := by ring
          _ = (i + r).choose i * i ! * r ! := by rw [Nat.choose_mul_factorial_mul_factorial hri]
          _ = (i + r)! := by simpa [Nat.add_sub_cancel_left] using
              Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i r)
          _ = (∏ m ∈ Finset.range i, (r + 1 + m)) * r ! := by
              rw [hprod_asc, mul_comm, Nat.factorial_mul_ascFactorial, add_comm r i])
      calc (-1 : ℝ) ^ (i - r) * ((i + r).choose i : ℝ) * (i.choose r : ℝ) *
            ((-1 : ℝ) ^ r * (r ! : ℝ) * ((i - r)! : ℝ))
          = ((-1 : ℝ) ^ (i - r) * (-1 : ℝ) ^ r) *
              (((i + r).choose i : ℝ) * (i.choose r : ℝ) * ((r ! : ℝ) * ((i - r)! : ℝ))) := by ring
        _ = (-1 : ℝ) ^ i * ∏ m ∈ Finset.range i, ((r + 1 + m : ℕ) : ℝ) := by rw [hpow, hcast_eq]
    have hle := (Finset.card_le_card hroots).trans ((Multiset.toFinset_card_le _).trans
      (card_roots' (P - Q)))
    omega
  have hev := congrArg (eval α) hPQ
  have hD_eq : ∏ m ∈ Finset.range (i + 1), (α + ((m : ℝ) + 1)) =
      risingFactorial (α + 1) (i + 1) := by
    rw [risingFactorial_def]; exact Finset.prod_congr rfl fun m _ ↦ by ring
  have hD_ne : ∏ m ∈ Finset.range (i + 1), (α + ((m : ℝ) + 1)) ≠ 0 :=
    hD_eq ▸ risingFactorial_ne_zero_of_pos (by linarith) (i + 1)
  have hP_at : P.eval α = (∑ k ∈ Finset.range (i + 1), hatLegendreCoeff i k / (α + (k : ℝ) + 1)) *
      risingFactorial (α + 1) (i + 1) := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : α + (k : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsplit : risingFactorial (α + 1) (i + 1) =
        (α + (k : ℝ) + 1) * ∏ m ∈ (Finset.range (i + 1)).erase k, (α + ((m : ℝ) + 1)) := by
      rw [← hD_eq, ← Finset.mul_prod_erase (Finset.range (i + 1)) (fun m ↦ α + ((m : ℝ) + 1)) hk]
      ring
    rw [hsplit]; field_simp [hkn]
  rw [hP_at, show Q.eval α = fallingFactorial α i by simp [Q]] at hev
  exact (eq_div_iff (hD_eq ▸ hD_ne)).mpr hev

/-- Factorial-ratio formula for `powerLegendreCoeff α T i` when `-1 < α` and `0 < T`. -/
theorem powerLegendreCoeff_eq_factorial_ratio {α T : ℝ} (hα : -1 < α) (hT : 0 < T) (i : ℕ) :
    powerLegendreCoeff α T i = T ^ α * Real.sqrt T *
      (Real.sqrt (2 * (i : ℝ) + 1) * fallingFactorial α i /
        risingFactorial (α + 1) (i + 1)) := by
  rw [powerLegendreCoeff_eq_sum hα hT i]
  have hfactor : ∑ k ∈ Finset.range (i + 1), hatLegendreCoeff i k *
      (T ^ (α + 1) / (α + (k : ℝ) + 1)) = T ^ (α + 1) * ∑ k ∈ Finset.range (i + 1),
        hatLegendreCoeff i k / (α + (k : ℝ) + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfactor, sum_hatLegendreCoeff_div_eq α hα i, Real.sqrt_div (by positivity) T,
    Real.rpow_add_one hT.ne']
  have hdiv : T / Real.sqrt T = Real.sqrt T :=
    (div_eq_iff (by positivity)).mpr (Real.mul_self_sqrt hT.le).symm
  calc Real.sqrt (2 * (i : ℝ) + 1) / Real.sqrt T * (T ^ α * T *
        (fallingFactorial α i / risingFactorial (α + 1) (i + 1)))
      = T ^ α * (T / Real.sqrt T) * (Real.sqrt (2 * (i : ℝ) + 1) *
          fallingFactorial α i / risingFactorial (α + 1) (i + 1)) := by ring
    _ = _ := by rw [hdiv]

/-- Time-scaling identity `F_i^α(T) = T ^ (α + 1 / 2) * F_i^α(1)` for `-1 < α` and `0 < T`
(in particular `F_i^{H+1/2}(T) = T ^ (H + 1) * F_i^{H+1/2}(1)`). -/
theorem powerLegendreCoeff_mul_scale {α T : ℝ} (hα : -1 < α) (hT : 0 < T) (i : ℕ) :
    powerLegendreCoeff α T i = T ^ (α + 1 / 2) * powerLegendreCoeff α 1 i := by
  rw [powerLegendreCoeff_eq_factorial_ratio hα hT i,
    powerLegendreCoeff_eq_factorial_ratio hα zero_lt_one i,
    Real.one_rpow, Real.sqrt_one, one_mul, one_mul,
    Real.rpow_add hT, Real.sqrt_eq_rpow, mul_assoc]

/-- Index recurrence for `powerLegendreCoeff α T (i + 1)` when `-1 < α` and `0 < T`. -/
theorem powerLegendreCoeff_index_succ {α T : ℝ} (hα : -1 < α) (hT : 0 < T) (i : ℕ) :
    powerLegendreCoeff α T (i + 1) = Real.sqrt ((2 * (i : ℝ) + 3) / (2 * (i : ℝ) + 1)) *
      ((α - (i : ℝ)) / (α + (i : ℝ) + 2)) * powerLegendreCoeff α T i := by
  rw [powerLegendreCoeff_eq_factorial_ratio hα hT (i + 1),
    powerLegendreCoeff_eq_factorial_ratio hα hT i,
    fallingFactorial_succ, risingFactorial_succ]
  have hs1 : Real.sqrt (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  have hris : risingFactorial (α + 1) (i + 1) ≠ 0 :=
    risingFactorial_ne_zero_of_pos (by linarith) (i + 1)
  have hden : α + (i : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hsqrt : Real.sqrt (2 * ((i + 1 : ℕ) : ℝ) + 1) =
      Real.sqrt ((2 * (i : ℝ) + 3) / (2 * (i : ℝ) + 1)) * Real.sqrt (2 * (i : ℝ) + 1) := by
    rw [show 2 * ((i + 1 : ℕ) : ℝ) + 1 = 2 * (i : ℝ) + 3 by push_cast; ring,
      Real.sqrt_div (by positivity)]
    field_simp [hs1]
  rw [hsqrt, show α + 1 + ((i + 1 : ℕ) : ℝ) = α + (i : ℝ) + 2 by push_cast; ring]
  field_simp [hs1, hris, hden]

/-- Denominator-cleared degree-shift recurrence for `powerLegendreCoeff (α + k) T i`. -/
theorem powerLegendreCoeff_add_nat_cleared {α T : ℝ} (hα : -1 < α) (hT : 0 < T) (i k : ℕ) :
    risingFactorial (α - (i : ℝ) + 1) k * risingFactorial (α + (i : ℝ) + 2) k *
        powerLegendreCoeff (α + (k : ℝ)) T i =
      T ^ k * risingFactorial (α + 1) k ^ 2 * powerLegendreCoeff α T i := by
  rw [powerLegendreCoeff_eq_factorial_ratio (by linarith [Nat.cast_nonneg (α := ℝ) k]) hT i,
    powerLegendreCoeff_eq_factorial_ratio hα hT i]
  have hris1 : risingFactorial (α + 1) (i + 1) ≠ 0 :=
    risingFactorial_ne_zero_of_pos (by linarith) (i + 1)
  have hris2 : risingFactorial (α + (k : ℝ) + 1) (i + 1) ≠ 0 :=
    risingFactorial_ne_zero_of_pos (by linarith) (i + 1)
  have hris_prod :
      risingFactorial (α + (k : ℝ) + 1) (i + 1) * risingFactorial (α + 1) k =
        risingFactorial (α + 1) (i + 1) * risingFactorial (α + (i : ℝ) + 2) k := by
    have h1 := risingFactorial_add (α + 1) k (i + 1)
    have h2 := risingFactorial_add (α + 1) (i + 1) k
    rw [show k + (i + 1) = (i + 1) + k by omega] at h1; rw [h1] at h2
    rw [show α + 1 + (k : ℝ) = α + (k : ℝ) + 1 by ring,
      show α + 1 + ((i + 1 : ℕ) : ℝ) = α + (i : ℝ) + 2 by push_cast; ring] at h2
    linarith
  have hfall := fallingFactorial_add_nat_mul_risingFactorial α i k
  rw [Real.rpow_add hT, Real.rpow_natCast, mul_comm (T ^ α) (T ^ k)]
  field_simp [hris1, hris2]
  calc risingFactorial (α - (i : ℝ) + 1) k * risingFactorial (α + (i : ℝ) + 2) k *
        fallingFactorial (α + (k : ℝ)) i * risingFactorial (α + 1) (i + 1)
      = (fallingFactorial (α + (k : ℝ)) i * risingFactorial (α - (i : ℝ) + 1) k) *
          (risingFactorial (α + 1) (i + 1) * risingFactorial (α + (i : ℝ) + 2) k) := by
        ring
    _ = (fallingFactorial α i * risingFactorial (α + 1) k) *
          (risingFactorial (α + (k : ℝ) + 1) (i + 1) * risingFactorial (α + 1) k) := by
        rw [hfall, hris_prod]
    _ = _ := by ring

/-- Divided degree-shift recurrence for `powerLegendreCoeff (α + k) T i` under
`risingFactorial (α - i + 1) k ≠ 0`. -/
theorem powerLegendreCoeff_add_nat_of_ne_zero {α T : ℝ} (hα : -1 < α) (hT : 0 < T) {i k : ℕ}
    (hne : risingFactorial (α - (i : ℝ) + 1) k ≠ 0) :
    powerLegendreCoeff (α + (k : ℝ)) T i =
      (T ^ k * risingFactorial (α + 1) k ^ 2 /
        (risingFactorial (α - (i : ℝ) + 1) k * risingFactorial (α + (i : ℝ) + 2) k)) *
        powerLegendreCoeff α T i := by
  have hpos2 : risingFactorial (α + (i : ℝ) + 2) k ≠ 0 :=
    risingFactorial_ne_zero_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) i]) k
  have hcl := powerLegendreCoeff_add_nat_cleared hα hT i k
  field_simp [hne, hpos2]; linear_combination hcl

/-- Degree-shift recurrence for `powerLegendreCoeff (α + k) T i` when `-1 < α`, `0 < T`, and
`α ∉ ℕ`. -/
theorem powerLegendreCoeff_add_nat {α T : ℝ} (hα : -1 < α) (hT : 0 < T)
    (hnotNat : ∀ n : ℕ, α ≠ (n : ℝ)) (i k : ℕ) :
    powerLegendreCoeff (α + (k : ℝ)) T i =
      (T ^ k * risingFactorial (α + 1) k ^ 2 /
        (risingFactorial (α - (i : ℝ) + 1) k * risingFactorial (α + (i : ℝ) + 2) k)) *
        powerLegendreCoeff α T i := by
  refine powerLegendreCoeff_add_nat_of_ne_zero hα hT (risingFactorial_ne_zero_iff.mpr ?_)
  intro m _ hm; by_cases hmi : m + 1 ≤ i
  · exact hnotNat (i - (m + 1)) (by rw [Nat.cast_sub hmi]; push_cast; linarith)
  · have him : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : i ≤ m)
    linarith

end PowerLegendreCoeffs

/-! ### 2. Power-Function Parseval Identity, Raabe–Duhamel Test, and Tail Decay -/

section Remark3Asymptotics

/-- For `-1 / 2 < α` and `0 ≤ T`, the power function `t ↦ t ^ α` belongs to `L²([0, T])`. -/
theorem memLp_rpow_Icc {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 ≤ T) :
    MemLp (fun t : ℝ ↦ t ^ α) 2 (volume.restrict (Set.Icc 0 T)) := by
  have hm : Measurable (fun t : ℝ ↦ t ^ α) := measurable_id.pow_const α
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (2 * α)) (Set.Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * α))
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
  rw [← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht.1.le, Nat.cast_ofNat, mul_comm α 2]

/-- The `L²([0, T])` class of the power function `t ↦ t ^ α` for `-1 / 2 < α` and `0 < T`. -/
def powerFunLp (α T : ℝ) (hα : -1 / 2 < α) (hT : 0 < T) :
    Lp ℝ 2 (volume.restrict (Set.Icc 0 T)) := (memLp_rpow_Icc hα hT.le).toLp (fun t ↦ t ^ α)

/-- Almost-everywhere representative of `powerFunLp`. -/
theorem coeFn_powerFunLp (α T : ℝ) (hα : -1 / 2 < α) (hT : 0 < T) :
    ⇑(powerFunLp α T hα hT) =ᵐ[volume.restrict (Set.Icc 0 T)] fun t ↦ t ^ α :=
  (memLp_rpow_Icc hα hT.le).coeFn_toLp

/-- Inner product of `hatLegendreHilbertBasis T hT i` with `powerFunLp α T hα hT`. -/
theorem inner_hatLegendreHilbertBasis_powerFunLp {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T)
    (i : ℕ) :
    inner ℝ (hatLegendreHilbertBasis T hT i) (powerFunLp α T hα hT) =
      powerLegendreCoeff α T i := by
  rw [← HilbertBasis.repr_apply_apply, hatLegendreHilbertBasis_repr_eq_integral hT,
    powerLegendreCoeff_def]
  refine integral_congr_ae ?_; filter_upwards [coeFn_powerFunLp α T hα hT] with t ht; rw [ht]

/-- **Parseval's identity** (`HasSum` form) for the power-function Legendre coefficients. -/
theorem hasSum_powerLegendreCoeff_sq {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T) :
    HasSum (fun i : ℕ ↦ powerLegendreCoeff α T i ^ 2) (∫ t in Set.Icc 0 T, (t ^ α) ^ 2) := by
  have hnorm : ‖powerFunLp α T hα hT‖ ^ 2 = ∫ t in Set.Icc 0 T, (t ^ α) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_powerFunLp α T hα hT] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, sq]
  have hsum := (hatLegendreHilbertBasis T hT).hasSum_norm_sq_inner (powerFunLp α T hα hT)
  rw [hnorm] at hsum
  exact hsum.congr_fun fun i ↦ by
    rw [inner_hatLegendreHilbertBasis_powerFunLp hα hT i, Real.norm_eq_abs, sq_abs]

/-- Closed-form Parseval sum `∑' i, (F_i^α)² = T^{2α + 1} / (2α + 1)`. -/
theorem tsum_powerLegendreCoeff_sq {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T) :
    ∑' i : ℕ, powerLegendreCoeff α T i ^ 2 = T ^ (2 * α + 1) / (2 * α + 1) := by
  rw [(hasSum_powerLegendreCoeff_sq hα hT).tsum_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT.le]
  have hcon : ∫ t in (0 : ℝ)..T, (t ^ α) ^ 2 = ∫ t in (0 : ℝ)..T, t ^ (2 * α) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hT.le] at ht
    rw [← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht.1.le, Nat.cast_ofNat, mul_comm α 2]
  rw [hcon, integral_rpow (Or.inl (by linarith : -1 < 2 * α)),
    Real.zero_rpow (by linarith : 2 * α + 1 ≠ 0), sub_zero]

/-- For a natural exponent `n`, all coefficients `powerLegendreCoeff n T i` (`n + 1 ≤ i`)
vanish. -/
theorem powerLegendreCoeff_natCast_eq_zero {T : ℝ} (hT : 0 < T) {n i : ℕ} (hi : n + 1 ≤ i) :
    powerLegendreCoeff (n : ℝ) T i = 0 := by
  rw [powerLegendreCoeff_eq_factorial_ratio (by linarith [Nat.cast_nonneg (α := ℝ) n]) hT i,
    fallingFactorial_eq_zero_of_nat_lt (by omega)]
  simp

/-- For `-1 / 2 < α`, `0 < T`, and non-natural `α`, every coefficient `powerLegendreCoeff α T i`
is nonzero. -/
theorem powerLegendreCoeff_ne_zero {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T)
    (hnotNat : ∀ n : ℕ, α ≠ (n : ℝ)) (i : ℕ) : powerLegendreCoeff α T i ≠ 0 := by
  rw [powerLegendreCoeff_eq_factorial_ratio (by linarith) hT i]
  have h1 : T ^ α ≠ 0 := (Real.rpow_pos_of_pos hT α).ne'
  have h4 : fallingFactorial α i ≠ 0 := fallingFactorial_ne_zero_of_not_nat hnotNat i
  have h5 : risingFactorial (α + 1) (i + 1) ≠ 0 :=
    risingFactorial_ne_zero_of_pos (by linarith) (i + 1)
  positivity

/-- Consecutive squared coefficient ratio `(F_i^α)² / (F_{i+1}^α)²` for non-natural `α > -1/2`. -/
theorem powerLegendreCoeff_sq_div_succ {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T)
    (hnotNat : ∀ n : ℕ, α ≠ (n : ℝ)) (i : ℕ) :
    powerLegendreCoeff α T i ^ 2 / powerLegendreCoeff α T (i + 1) ^ 2 =
      ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 3)) * ((α + (i : ℝ) + 2) / (α - (i : ℝ))) ^ 2 := by
  have hrec := powerLegendreCoeff_index_succ (by linarith : -1 < α) hT i
  have hFi : powerLegendreCoeff α T i ≠ 0 := powerLegendreCoeff_ne_zero hα hT hnotNat i
  have hnum_ne : α - (i : ℝ) ≠ 0 := fun h ↦ hnotNat i (sub_eq_zero.mp h)
  have hden_ne : α + (i : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [hrec, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) (by positivity))]
  field_simp [hFi, (by positivity : (2 * (i : ℝ) + 1) ≠ 0),
    (by positivity : (2 * (i : ℝ) + 3) ≠ 0), hnum_ne, hden_ne]

/-- **Raabe–Duhamel limit** for the squared Legendre coefficients `(F_i^α)²`:
`i * ((F_i^α)² / (F_{i+1}^α)² - 1) → 4α + 3` as `i → ∞`. -/
theorem tendsto_raabe_powerLegendreCoeff_sq {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T)
    (hnotNat : ∀ n : ℕ, α ≠ (n : ℝ)) :
    Filter.Tendsto (fun i : ℕ ↦ (i : ℝ) *
        (powerLegendreCoeff α T i ^ 2 / powerLegendreCoeff α T (i + 1) ^ 2 - 1))
      Filter.atTop (nhds (4 * α + 3)) := by
  let num : ℕ → ℝ := fun i ↦
    (8 * α + 6) + (16 * α + 12) / (i : ℝ) + ((α + 2) ^ 2 - 3 * α ^ 2) / (i : ℝ) ^ 2
  let den : ℕ → ℝ := fun i ↦ (2 + 3 / (i : ℝ)) * (α / (i : ℝ) - 1) ^ 2
  have hnum : Tendsto num atTop (𝓝 (8 * α + 6)) := by
    have hinv := ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).pow 2).const_mul
      ((α + 2) ^ 2 - 3 * α ^ 2)
    rw [zero_pow two_ne_zero, mul_zero] at hinv
    simpa only [num, add_zero] using
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (16 * α + 12))).add
        (hinv.congr fun i ↦ by rw [one_div, inv_pow, div_eq_mul_inv])
  have hden : Tendsto den atTop (𝓝 2) := by
    have h1 := (tendsto_const_nhds (x := (2 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
    have h2 := ((tendsto_const_div_atTop_nhds_zero_nat α).sub
      (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
    simpa only [den, add_zero, zero_sub, neg_one_sq, mul_one] using h1.mul h2
  have hrat : Tendsto (fun i : ℕ ↦ num i / den i) atTop (𝓝 ((8 * α + 6) / 2)) :=
    (hnum.div hden two_ne_zero).congr fun _ ↦ rfl
  rw [show (8 * α + 6) / 2 = 4 * α + 3 by ring] at hrat
  refine hrat.congr' (by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (max 0 |α|)] with i hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := lt_of_le_of_lt (le_max_left _ _) hi
    have hαi : α - (i : ℝ) ≠ 0 := by
      have hlt : |α| < (i : ℝ) := lt_of_le_of_lt (le_max_right _ _) hi
      linarith [(abs_lt.mp hlt).2]
    rw [powerLegendreCoeff_sq_div_succ hα hT hnotNat i]; dsimp only [num, den]
    have hnum_id :
        (2 * (i : ℝ) + 1) * (α + (i : ℝ) + 2) ^ 2 - (2 * (i : ℝ) + 3) * (α - (i : ℝ)) ^ 2 =
          (8 * α + 6) * (i : ℝ) ^ 2 + (16 * α + 12) * (i : ℝ) + ((α + 2) ^ 2 - 3 * α ^ 2) := by
      ring
    field_simp [hi_pos.ne', hαi, (by positivity : 2 * (i : ℝ) + 3 ≠ 0)]
    linear_combination hnum_id.symm)

/-- Dirichlet series convergence criterion: `∑' i, 1 / (i + 1)^{4α + 3}` converges iff
`0 < 2α + 1`. -/
theorem summable_dirichlet_powerLegendre_iff (α : ℝ) :
    Summable (fun i : ℕ ↦ 1 / ((i + 1 : ℝ) ^ (4 * α + 3))) ↔ 0 < 2 * α + 1 := by
  rw [show (fun i : ℕ ↦ 1 / ((i + 1 : ℝ) ^ (4 * α + 3))) =
    fun i : ℕ ↦ 1 / (((i + 1 : ℕ) : ℝ) ^ (4 * α + 3)) by ext i; push_cast; rfl,
    _root_.summable_nat_add_iff (f := fun n : ℕ ↦ 1 / ((n : ℝ) ^ (4 * α + 3))) 1,
    Real.summable_one_div_nat_rpow]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Improper integral evaluation `∫_1^∞ t^{-(4α + 3)} dt = 1 / (4α + 2)` when `0 < 2α + 1`. -/
theorem integral_Ioi_dirichlet_powerLegendre {α : ℝ} (hα : 0 < 2 * α + 1) :
    ∫ t in Set.Ioi (1 : ℝ), 1 / t ^ (4 * α + 3) = 1 / (4 * α + 2) := by
  have hcon : Set.EqOn (fun t : ℝ ↦ 1 / t ^ (4 * α + 3)) (fun t : ℝ ↦ t ^ (-(4 * α + 3)))
      (Set.Ioi (1 : ℝ)) := fun t ht ↦ by
    dsimp only; rw [Real.rpow_neg (zero_le_one.trans ht.le), one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hcon,
    integral_Ioi_rpow_of_lt (by linarith : -(4 * α + 3) < -1) zero_lt_one, Real.one_rpow,
    show -(4 * α + 3) + 1 = -(4 * α + 2) by ring, neg_div_neg_eq, one_div]

/-- Exact squared `L²([0, T])` truncation error formula for partial Legendre sums of order `L`. -/
theorem norm_sq_powerFunLp_sub_sum {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T) (L : ℕ) :
    ‖powerFunLp α T hα hT - ∑ i ∈ Finset.range L,
        powerLegendreCoeff α T i • hatLegendreHilbertBasis T hT i‖ ^ 2 =
      ∑' i : ℕ, powerLegendreCoeff α T (L + i) ^ 2 := by
  let b := hatLegendreHilbertBasis T hT
  have hinner (j : ℕ) : inner ℝ (b j) (powerFunLp α T hα hT - ∑ i ∈ Finset.range L,
      powerLegendreCoeff α T i • b i) = if j < L then 0 else powerLegendreCoeff α T j := by
    rw [inner_sub_right, inner_hatLegendreHilbertBasis_powerFunLp hα hT j, inner_sum]
    have hsum : ∑ i ∈ Finset.range L, inner ℝ (b j) (powerLegendreCoeff α T i • b i) =
        if j < L then powerLegendreCoeff α T j else 0 := by
      have horth : ∀ i ∈ Finset.range L, inner ℝ (b j) (powerLegendreCoeff α T i • b i) =
          if j = i then powerLegendreCoeff α T i else 0 := fun i _ ↦ by
        rw [inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) j i]; split_ifs <;> ring
      rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq]; simp only [Finset.mem_range]
    rw [hsum]; split_ifs <;> ring
  have hsum_ite : Summable (fun j : ℕ ↦ if j < L then (0 : ℝ) else powerLegendreCoeff α T j ^ 2) :=
    (hasSum_powerLegendreCoeff_sq hα hT).summable.of_nonneg_of_le
      (fun j ↦ by split_ifs <;> positivity) (fun j ↦ by split_ifs <;> simp [sq_nonneg])
  have hcoord : (fun j : ℕ ↦ ‖inner ℝ (b j) (powerFunLp α T hα hT - ∑ i ∈ Finset.range L,
      powerLegendreCoeff α T i • b i)‖ ^ 2) =
      fun j : ℕ ↦ if j < L then 0 else powerLegendreCoeff α T j ^ 2 := by
    ext j; rw [hinner j, Real.norm_eq_abs, sq_abs]; split_ifs <;> simp
  rw [← b.tsum_norm_sq_inner _, hcoord, ← hsum_ite.sum_add_tsum_nat_add L,
    Finset.sum_eq_zero (fun j hj ↦ by simp [Finset.mem_range.mp hj]), zero_add]
  refine tsum_congr fun i ↦ ?_; simp [add_comm i L]

private lemma rpow_sub_succ_bounds {p a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    (p - 1) * (a + 1) ^ (-p) ≤ a ^ (1 - p) - (a + 1) ^ (1 - p) ∧
      a ^ (1 - p) - (a + 1) ^ (1 - p) ≤ (p - 1) * a ^ (-p) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - p)) (Set.Icc a (a + 1)) :=
    continuousOn_id.rpow_const fun x (hx : x ∈ Set.Icc a (a + 1)) ↦
      Or.inl (by dsimp; linarith [hx.1])
  have hderiv : ∀ x ∈ Set.Ioo a (a + 1),
      HasDerivAt (fun x : ℝ ↦ x ^ (1 - p)) ((1 - p) * x ^ (-p)) x := fun x hx ↦ by
    simpa [show (1 - p) - 1 = -p by ring] using
      Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl (by linarith [hx.1]))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - p))
    (fun x ↦ (1 - p) * x ^ (-p)) (by linarith) hcont hderiv
  rw [add_sub_cancel_left, div_one] at hslope
  rw [show a ^ (1 - p) - (a + 1) ^ (1 - p) = (p - 1) * c ^ (-p) by linarith]
  have hc_pos : 0 < c := lt_trans ha hc.1
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith))
      (by linarith),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith)) (by linarith)⟩

private lemma summable_nat_add_rpow_neg {p : ℝ} (hp : 1 < p) (L : ℕ) :
    Summable (fun i : ℕ ↦ ((L + i : ℕ) : ℝ) ^ (-p)) := by
  have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-p)) := by
    refine (Real.summable_one_div_nat_rpow.mpr hp).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : -p ≠ 0), Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]
  exact ((_root_.summable_nat_add_iff L).mpr hs0).congr fun i ↦ by rw [add_comm L i]

private lemma tendsto_rpow_mul_tsum_nat_add_rpow_neg {p : ℝ} (hp : 1 < p) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (p - 1) * ∑' i : ℕ, ((L + i : ℕ) : ℝ) ^ (-p))
      atTop (nhds (1 / (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hbounds : ∀ᶠ L : ℕ in atTop,
      1 / (p - 1) ≤ (L : ℝ) ^ (p - 1) * ∑' i : ℕ, ((L + i : ℕ) : ℝ) ^ (-p) ∧
        (L : ℝ) ^ (p - 1) * ∑' i : ℕ, ((L + i : ℕ) : ℝ) ^ (-p) ≤
          ((L : ℝ) / ((L : ℝ) - 1)) ^ (p - 1) / (p - 1) := by
    filter_upwards [eventually_ge_atTop 2] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hLm1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
    have hpart_lb (M : ℕ) : ((L : ℝ) ^ (1 - p) - ((L + M : ℕ) : ℝ) ^ (1 - p)) / (p - 1) ≤
        ∑ i ∈ Finset.range M, ((L + i : ℕ) : ℝ) ^ (-p) := by
      rw [div_le_iff₀ hp1, mul_comm, Finset.mul_sum]
      calc (L : ℝ) ^ (1 - p) - ((L + M : ℕ) : ℝ) ^ (1 - p)
          = ∑ i ∈ Finset.range M,
              (((L + i : ℕ) : ℝ) ^ (1 - p) - ((L + (i + 1) : ℕ) : ℝ) ^ (1 - p)) := by
            have hs := Finset.sum_range_sub' (fun k ↦ ((L + k : ℕ) : ℝ) ^ (1 - p)) M
            simp only [Nat.add_zero] at hs; exact hs.symm.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
        _ ≤ ∑ i ∈ Finset.range M, (p - 1) * ((L + i : ℕ) : ℝ) ^ (-p) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hb := (rpow_sub_succ_bounds hp (a := ((L + i : ℕ) : ℝ)) (by positivity)).2
              rw [show ((L + i : ℕ) : ℝ) + 1 = ((L + (i + 1) : ℕ) : ℝ) by push_cast; ring] at hb
              exact hb
    have hpart_ub (M : ℕ) : ∑ i ∈ Finset.range M, ((L + i : ℕ) : ℝ) ^ (-p) ≤
        ((L : ℝ) - 1) ^ (1 - p) / (p - 1) := by
      rw [le_div_iff₀ hp1, mul_comm, Finset.mul_sum]
      calc ∑ i ∈ Finset.range M, (p - 1) * ((L + i : ℕ) : ℝ) ^ (-p)
          ≤ ∑ i ∈ Finset.range M,
              (((L - 1 + i : ℕ) : ℝ) ^ (1 - p) - ((L - 1 + (i + 1) : ℕ) : ℝ) ^ (1 - p)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hki : (0 : ℝ) < ((L - 1 + i : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < L - 1 + i)
            have hc1 : ((L - 1 + i : ℕ) : ℝ) + 1 = ((L + i : ℕ) : ℝ) := by
              rw [← Nat.cast_add_one]; congr 1; omega
            have hc2 : ((L - 1 + i : ℕ) : ℝ) + 1 = ((L - 1 + (i + 1) : ℕ) : ℝ) := by
              rw [← Nat.cast_add_one]; congr 1
            have hb := (rpow_sub_succ_bounds hp hki).1
            nth_rw 1 [hc1] at hb; rw [hc2] at hb; exact hb
        _ = ((L - 1 : ℕ) : ℝ) ^ (1 - p) - ((L - 1 + M : ℕ) : ℝ) ^ (1 - p) := by
            have hs := Finset.sum_range_sub' (fun k ↦ ((L - 1 + k : ℕ) : ℝ) ^ (1 - p)) M
            simp only [Nat.add_zero] at hs
            exact (Finset.sum_congr rfl fun i _ ↦ by simp).trans hs
        _ ≤ ((L : ℝ) - 1) ^ (1 - p) := by
            rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
            exact sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hshift : Tendsto (fun M : ℕ ↦ ((L + M : ℕ) : ℝ)) atTop atTop :=
      Tendsto.congr (fun M ↦ by simp [Nat.add_comm])
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat L))
    have h0 : Tendsto (fun M : ℕ ↦ ((L + M : ℕ) : ℝ) ^ (1 - p)) atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop hp1).comp hshift).congr
        fun M ↦ by simp [Function.comp_apply, show -(p - 1) = 1 - p by ring]
    have htsum := (summable_nat_add_rpow_neg hp L).hasSum.tendsto_sum_nat
    have htsum_lb := le_of_tendsto_of_tendsto
      (by simpa only [sub_zero] using (tendsto_const_nhds.sub h0).div_const (p - 1))
      htsum (Eventually.of_forall hpart_lb)
    have htsum_ub := le_of_tendsto htsum (Eventually.of_forall hpart_ub)
    have hLp := (Real.rpow_pos_of_pos hLpos (p - 1)).le
    have hpow1 : (L : ℝ) ^ (p - 1) * ((L : ℝ) ^ (1 - p) / (p - 1)) = 1 / (p - 1) := by
      rw [mul_div_assoc', ← Real.rpow_add hLpos, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero]
    have hpow2 : (L : ℝ) ^ (p - 1) * (((L : ℝ) - 1) ^ (1 - p) / (p - 1)) =
        ((L : ℝ) / ((L : ℝ) - 1)) ^ (p - 1) / (p - 1) := by
      rw [Real.div_rpow hLpos.le hLm1.le, div_eq_mul_inv (a := (L : ℝ) ^ (p - 1)),
        ← Real.rpow_neg hLm1.le, show -(p - 1) = 1 - p by ring]; ring
    exact ⟨by linarith [mul_le_mul_of_nonneg_left htsum_lb hLp, hpow1],
      by linarith [mul_le_mul_of_nonneg_left htsum_ub hLp, hpow2]⟩
  have hbase : Tendsto (fun L : ℕ ↦ (L : ℝ) / ((L : ℝ) - 1)) atTop (nhds 1) := by
    have h1 : Tendsto (fun L : ℕ ↦ (1 : ℝ) / (1 - (1 : ℝ) / (L : ℝ))) atTop (nhds 1) := by
      simpa only [Pi.div_def, sub_zero, div_one] using (tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)))
        (by norm_num)
    refine h1.congr' (by
      filter_upwards [eventually_ge_atTop 2] with L hL
      have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      field_simp [(by positivity : (L : ℝ) ≠ 0), (by linarith : (L : ℝ) - 1 ≠ 0)])
  have hratio_lim : Tendsto (fun L : ℕ ↦ ((L : ℝ) / ((L : ℝ) - 1)) ^ (p - 1) / (p - 1))
      atTop (nhds (1 / (p - 1))) := by
    simpa only [Real.one_rpow] using
      (Filter.Tendsto.rpow_const hbase (p := p - 1) (Or.inl one_ne_zero)).div_const (p - 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio_lim
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

private lemma tendsto_rpow_mul_tsum_add_of_tendsto {a : ℕ → ℝ} {p A : ℝ}
    (ha_sum : Summable a) (hp : 1 < p) (hA : 0 < A)
    (heq : Tendsto (fun i : ℕ ↦ (i : ℝ) ^ p * a i) atTop (nhds A)) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (p - 1) * ∑' i : ℕ, a (L + i))
      atTop (nhds (A / (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpow := tendsto_rpow_mul_tsum_nat_add_rpow_neg hp
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ : ℝ := ε * (p - 1) / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp heq δ hδ)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hpow (min (1 / (p - 1)) (ε / (2 * A))) (by positivity))
  refine eventually_atTop.mpr ⟨max (max N₁ 1) N₂, fun L hL ↦ ?_⟩
  have hLN₁ : N₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLN₂ : N₂ ≤ L := (le_max_right _ _).trans hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hpt (i : ℕ) : (A - δ) * ((L + i : ℕ) : ℝ) ^ (-p) ≤ a (L + i) ∧
      a (L + i) ≤ (A + δ) * ((L + i : ℕ) : ℝ) ^ (-p) := by
    have hki_pos : (0 : ℝ) < ((L + i : ℕ) : ℝ) := by positivity
    have hdist := abs_lt.mp (Real.dist_eq _ _ ▸ hN₁ (L + i) (hLN₁.trans (Nat.le_add_right L i)))
    have hneg_pos : 0 ≤ ((L + i : ℕ) : ℝ) ^ (-p) := Real.rpow_nonneg hki_pos.le _
    have hcancel : ((L + i : ℕ) : ℝ) ^ p * a (L + i) * ((L + i : ℕ) : ℝ) ^ (-p) = a (L + i) := by
      rw [mul_right_comm, ← Real.rpow_add hki_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    have hlo : (A - δ) * ((L + i : ℕ) : ℝ) ^ (-p) ≤ a (L + i) := by
      have h := mul_le_mul_of_nonneg_right
        (by linarith : A - δ ≤ ((L + i : ℕ) : ℝ) ^ p * a (L + i)) hneg_pos
      rwa [hcancel] at h
    have hhi : a (L + i) ≤ (A + δ) * ((L + i : ℕ) : ℝ) ^ (-p) := by
      have h := mul_le_mul_of_nonneg_right
        (by linarith : ((L + i : ℕ) : ℝ) ^ p * a (L + i) ≤ A + δ) hneg_pos
      rwa [hcancel] at h
    exact ⟨hlo, hhi⟩
  have hsum_aL : Summable (fun i : ℕ ↦ a (L + i)) :=
    ((_root_.summable_nat_add_iff L).mpr ha_sum).congr fun i ↦ by rw [add_comm L i]
  have htsum_lb : (A - δ) * ∑' i : ℕ, ((L + i : ℕ) : ℝ) ^ (-p) ≤ ∑' i : ℕ, a (L + i) := by
    rw [← tsum_mul_left]
    exact ((summable_nat_add_rpow_neg hp L).mul_left (A - δ)).tsum_le_tsum (fun i ↦ (hpt i).1)
      hsum_aL
  have htsum_ub : ∑' i : ℕ, a (L + i) ≤ (A + δ) * ∑' i : ℕ, ((L + i : ℕ) : ℝ) ^ (-p) := by
    rw [← tsum_mul_left]
    exact hsum_aL.tsum_le_tsum (fun i ↦ (hpt i).2) ((summable_nat_add_rpow_neg hp L).mul_left
      (A + δ))
  have hLp_pos : 0 < (L : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hLpos (p - 1)
  set S := (L : ℝ) ^ (p - 1) * ∑' i : ℕ, ((L + i : ℕ) : ℝ) ^ (-p)
  have hS_dist := abs_lt.mp (show |S - 1 / (p - 1)| < min (1 / (p - 1)) (ε / (2 * A)) from
    hN₂ L hLN₂)
  have hS_bound : |S - 1 / (p - 1)| < ε / (2 * A) :=
    lt_of_lt_of_le (abs_lt.mpr hS_dist) (min_le_right _ _)
  have hS_ub : S < 2 / (p - 1) := by
    have h1 := lt_of_lt_of_le hS_dist.2 (min_le_left _ _)
    linarith [show 1 / (p - 1) + 1 / (p - 1) = 2 / (p - 1) by ring]
  have hbound_lo : (A - δ) * S ≤ (L : ℝ) ^ (p - 1) * ∑' i : ℕ, a (L + i) :=
    (mul_le_mul_of_nonneg_left htsum_lb hLp_pos.le).trans_eq' (by dsimp [S]; ring)
  have hbound_hi : (L : ℝ) ^ (p - 1) * ∑' i : ℕ, a (L + i) ≤ (A + δ) * S :=
    (mul_le_mul_of_nonneg_left htsum_ub hLp_pos.le).trans_eq (by dsimp [S]; ring)
  have hAS : |A * S - A / (p - 1)| < ε / 2 := by
    rw [show A * S - A / (p - 1) = A * (S - 1 / (p - 1)) by ring, abs_mul, abs_of_pos hA]
    calc A * |S - 1 / (p - 1)| < A * (ε / (2 * A)) := mul_lt_mul_of_pos_left hS_bound hA
      _ = ε / 2 := by field_simp [hA.ne']
  have hδS : δ * S < ε / 2 := by
    calc δ * S < δ * (2 / (p - 1)) := mul_lt_mul_of_pos_left hS_ub hδ
      _ = ε / 2 := by dsimp [δ]; field_simp [hp1.ne']; norm_num
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(abs_lt.mp hAS).1, (abs_lt.mp hAS).2]

private lemma tendsto_rpow_mul_powerLegendreCoeff_sq {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T)
    (hnotNat : ∀ n : ℕ, α ≠ (n : ℝ)) :
    Tendsto (fun i : ℕ ↦ (i : ℝ) ^ (4 * α + 3) * powerLegendreCoeff α T i ^ 2) atTop
      (nhds (2 * (T ^ α * Real.sqrt T * (Real.Gamma (α + 1) / Real.Gamma (-α))) ^ 2)) := by
  have hα1 : -1 < α := by linarith
  have hnotNeg : ∀ k : ℕ, -α ≠ -(k : ℝ) := fun k h ↦ hnotNat k (by linarith)
  have hΓα1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓneg : Real.Gamma (-α) ≠ 0 := Real.Gamma_ne_zero hnotNeg
  have hform (i : ℕ) : powerLegendreCoeff α T i ^ 2 =
      (T ^ α * Real.sqrt T * (Real.Gamma (α + 1) / Real.Gamma (-α))) ^ 2 *
        ((2 * (i : ℝ) + 1) *
          (Real.Gamma ((i : ℝ) + 1 + (-α - 1)) / Real.Gamma ((i : ℝ) + 1 + (α + 1))) ^ 2) := by
    rw [powerLegendreCoeff_eq_factorial_ratio hα1 hT i]
    have h1 : risingFactorial (α + 1) (i + 1) =
        Real.Gamma ((i : ℝ) + 1 + (α + 1)) / Real.Gamma (α + 1) := by
      rw [risingFactorial_eq_ascPochhammer, ← Real.Gamma_add_nat_div_Gamma_eq (α + 1)
        (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])]
      congr 2; push_cast; ring
    have h2 : (-1 : ℝ) ^ i * fallingFactorial α i =
        Real.Gamma ((i : ℝ) + 1 + (-α - 1)) / Real.Gamma (-α) := by
      rw [fallingFactorial_eq_descPochhammer, ← ascPochhammer_eval_neg_eq_descPochhammer,
        ← Real.Gamma_add_nat_div_Gamma_eq (-α) hnotNeg]
      congr 2; ring
    have hff : fallingFactorial α i ^ 2 = ((-1 : ℝ) ^ i * fallingFactorial α i) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, neg_one_sq, one_pow, one_mul]
    simp only [mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (i : ℝ) + 1),
      Real.sq_sqrt hT.le]
    rw [hff, h1, h2]; field_simp [hΓα1, hΓneg]
  have hG := (Real.isEquivalent_Gamma_natCast_add_one_add (-α - 1)).div
    (Real.isEquivalent_Gamma_natCast_add_one_add (α + 1))
  have hlin : (fun i : ℕ ↦ 2 * (i : ℝ) + 1) ~[atTop] fun i : ℕ ↦ 2 * (i : ℝ) :=
    IsEquivalent.refl.add_isLittleO (((isLittleO_const_id_atTop 1).comp_tendsto
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl))
  have heq : (fun i : ℕ ↦ (i : ℝ) ^ (4 * α + 3) * ((2 * (i : ℝ) + 1) *
      (Real.Gamma ((i : ℝ) + 1 + (-α - 1)) / Real.Gamma ((i : ℝ) + 1 + (α + 1))) ^ 2)) ~[atTop]
      fun _ : ℕ ↦ (2 : ℝ) := by
    refine (IsEquivalent.refl.mul (hlin.mul (hG.pow 2))).congr_right ?_
    filter_upwards [eventually_ne_atTop 0] with i hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
    have hfac : (i ! : ℝ) ≠ 0 := by positivity
    have hdiv : ((i : ℝ) ^ (-α - 1) * (i ! : ℝ)) / ((i : ℝ) ^ (α + 1) * (i ! : ℝ)) =
        (i : ℝ) ^ (-α - 1) / (i : ℝ) ^ (α + 1) := mul_div_mul_right _ _ hfac
    dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.div_apply]
    rw [hdiv, div_pow, ← Real.rpow_natCast ((i : ℝ) ^ (-α - 1)) 2,
      ← Real.rpow_natCast ((i : ℝ) ^ (α + 1)) 2, ← Real.rpow_mul hi_pos.le,
      ← Real.rpow_mul hi_pos.le, Nat.cast_ofNat]
    calc (i : ℝ) ^ (4 * α + 3) * (2 * (i : ℝ) *
          ((i : ℝ) ^ ((-α - 1) * 2) / (i : ℝ) ^ ((α + 1) * 2)))
        = 2 * ((i : ℝ) ^ (4 * α + 3) * (i : ℝ) ^ (1 : ℝ) *
            (i : ℝ) ^ ((-α - 1) * 2 - (α + 1) * 2)) := by
          rw [Real.rpow_one, Real.rpow_sub hi_pos]; ring
      _ = 2 * (i : ℝ) ^ (4 * α + 3 + 1 + ((-α - 1) * 2 - (α + 1) * 2)) := by
          rw [← Real.rpow_add hi_pos, ← Real.rpow_add hi_pos]
      _ = 2 := by rw [show 4 * α + 3 + 1 + ((-α - 1) * 2 - (α + 1) * 2) = 0 by ring,
          Real.rpow_zero, mul_one]
  rw [mul_comm 2]
  exact ((heq.symm.tendsto_nhds tendsto_const_nhds).const_mul
    ((T ^ α * Real.sqrt T * (Real.Gamma (α + 1) / Real.Gamma (-α))) ^ 2)).congr
    fun i ↦ by rw [hform i]; ring

/-- **Exact polynomial decay rate for the squared Legendre tail sum** (Remark 3):
for `-1 / 2 < α`, `0 < T`, and non-natural `α`, there exists `C > 0` such that
`L ^ (4α + 2) * ∑' i, (F_{L+i}^α)² → C²` as `L → ∞`. -/
theorem exists_pos_tendsto_tail_tsum_powerLegendreCoeff_sq {α T : ℝ} (hα : -1 / 2 < α)
    (hT : 0 < T) (hnotNat : ∀ n : ℕ, α ≠ (n : ℝ)) :
    ∃ C > 0, Filter.Tendsto
      (fun L : ℕ ↦ (L : ℝ) ^ (4 * α + 2) * ∑' i : ℕ, powerLegendreCoeff α T (L + i) ^ 2)
      Filter.atTop (nhds (C ^ 2)) := by
  have hnotNeg : ∀ k : ℕ, -α ≠ -(k : ℝ) := fun k h ↦ hnotNat k (by linarith)
  have hΓα1_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hΓneg_ne : Real.Gamma (-α) ≠ 0 := Real.Gamma_ne_zero hnotNeg
  let C : ℝ := T ^ α * Real.sqrt (T / (2 * α + 1)) * (Real.Gamma (α + 1) / |Real.Gamma (-α)|)
  have h2α : 0 < 2 * α + 1 := by linarith
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  have hC_sq : C ^ 2 * (4 * α + 2) =
      2 * (T ^ α * Real.sqrt T * (Real.Gamma (α + 1) / Real.Gamma (-α))) ^ 2 := by
    dsimp only [C]
    simp only [mul_pow, div_pow, sq_abs, Real.sq_sqrt (div_nonneg hT.le h2α.le),
      Real.sq_sqrt hT.le]
    rw [show 4 * α + 2 = 2 * (2 * α + 1) by ring]; field_simp [h2α.ne']
  have h42 : 0 < 4 * α + 2 := by linarith
  have hA_pos : 0 < 2 * (T ^ α * Real.sqrt T * (Real.Gamma (α + 1) / Real.Gamma (-α))) ^ 2 := by
    rw [← hC_sq]; positivity
  have htend := tendsto_rpow_mul_tsum_add_of_tendsto
    (a := fun i : ℕ ↦ powerLegendreCoeff α T i ^ 2)
    (hasSum_powerLegendreCoeff_sq hα hT).summable
    (by linarith : 1 < 4 * α + 3) hA_pos (tendsto_rpow_mul_powerLegendreCoeff_sq hα hT hnotNat)
  have hlim_eq :
      2 * (T ^ α * Real.sqrt T * (Real.Gamma (α + 1) / Real.Gamma (-α))) ^ 2 / (4 * α + 2) =
        C ^ 2 := by
    rw [← hC_sq]; field_simp [h42.ne']
  rw [show 4 * α + 3 - 1 = 4 * α + 2 by ring, hlim_eq] at htend
  exact htend

/-- **Exact polynomial decay rate for the `L²([0, T])` Legendre truncation error** (Remark 3):
for `-1 / 2 < α`, `0 < T`, and non-natural `α`, there exists `C > 0` such that
`L ^ (2α + 1) * ‖f_α - ∑_{i < L} F_i^α P̂(i, ·)‖ → C` as `L → ∞`. -/
theorem exists_pos_tendsto_norm_powerFunLp_sub_sum {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T)
    (hnotNat : ∀ n : ℕ, α ≠ (n : ℝ)) :
    ∃ C > 0, Filter.Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (2 * α + 1) *
        ‖powerFunLp α T hα hT - ∑ i ∈ Finset.range L,
          powerLegendreCoeff α T i • hatLegendreHilbertBasis T hT i‖)
      Filter.atTop (nhds C) := by
  obtain ⟨C, hC_pos, htend⟩ := exists_pos_tendsto_tail_tsum_powerLegendreCoeff_sq hα hT hnotNat
  refine ⟨C, hC_pos, ?_⟩
  have hsqrt := htend.sqrt
  rw [Real.sqrt_sq hC_pos.le] at hsqrt
  refine hsqrt.congr fun L ↦ ?_
  rw [← norm_sq_powerFunLp_sub_sum hα hT L]
  have hpow : (L : ℝ) ^ (4 * α + 2) = ((L : ℝ) ^ (2 * α + 1)) ^ 2 := by
    rw [← Real.rpow_natCast ((L : ℝ) ^ (2 * α + 1)) 2, ← Real.rpow_mul (Nat.cast_nonneg L),
      Nat.cast_ofNat]
    congr 1; ring
  rw [hpow, ← mul_pow, Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)
    (norm_nonneg _))]

end Remark3Asymptotics

end Papers.arxiv_2503_04575

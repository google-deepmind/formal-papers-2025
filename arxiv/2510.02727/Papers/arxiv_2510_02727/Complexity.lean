module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Torres, Ramavarapu Sreenivas, Richard
   Sowers, "Path Enumeration by Position-Visit Counts in Recombining Trinomial Trees",
   arXiv:2510.02727 (v2), https://arxiv.org/abs/2510.02727v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02727.Tree
public import Papers.arxiv_2510_02727.RawDFS
public import Papers.arxiv_2510_02727.Cardinality
public import Papers.arxiv_2510_02727.PositiveSeed
public import Papers.arxiv_2510_02727.MassLayers
public import Papers.arxiv_2510_02727.Symmetry
public import Papers.arxiv_2510_02727.StageReduction
public import Papers.arxiv_2510_02727.TupleEnumerator
public import Papers.arxiv_2510_02727.DegeneracyFormula
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Words.InfiniteWord
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Complexity Analysis, Cardinality Bounds, Exponential Base, and Numerical Checks

Formalizes Sections 6 and 7 of `arXiv:2510.02727v2`:

- Full tuple length `tupleFullLen` ($L = k_+ - k_- + 1 = D + 2 - \beta$).
- Paired positive binomial sum `card_PosCardSet_eq_paired_sum` and endpoint bounds
  `choose_le_card_cardSet`,
  `card_cardSet_le_binom_sum`, `binom_sum_le_real`, `card_cardSet_le_real`.
- Word-RAM operation and working-memory accounting (`layerHeaderCount`, `residualPartialStates`,
  `enumWordRamOps`, `enumWorkingMemory`) matching `genUniqueComb`:
  `H = (T + 1)(T + β - 1) ≤ L * N`, $\sum_{q=0}^{\ell-1} \binom{i+q}{q} = \binom{i+\ell}{\ell-1}
  \le \ell Q_{i,\ell}$, exact `L * N ≤ enumWordRamOps D kStar ≤ 3 * L * N`, binomial-sum and
  uniform `O(D * 2^D)` bounds
  `enumWordRamOps_le_binom_sum`, `enumWordRamOps_le_uniform`, `enumWordRamOps_le_twelve_mul`,
  and `O(D + 1)` space.
- Worst-case runtime `worstCaseWordRamOps` ($R_D$), bounds
  $\Omega(D \binom{D}{\lfloor D/2 \rfloor})$ and $O(D 2^D)$
  (`worstCaseWordRamOps_le_twelve_mul`), and exact exponential growth limit
  `lim_{D→∞} R_D^{1/D} = 2`.
- Exact `D = 4` (`3^4 = 81` vs `∑ |C_{4,k}| = 56`) and `D = 7` tuple/raw count checks.
-/

@[expose] public section

open Finset Filter

namespace Papers.arxiv_2510_02727

/-! ### Full Tuple Length, Paired Positive Sum, and Cardinality Bounds -/

/-- Full coordinate vector length $L = k_+ - k_- + 1$ of a cardinality tuple in
`VisitCounts D kStar`. -/
def tupleFullLen (D : ℕ) (kStar : ℤ) : ℕ :=
  (kPlus D kStar - kMinus D kStar + 1).toNat

/-- Cardinality of `cardRange D kStar` equals `tupleFullLen D kStar`. -/
theorem card_cardRange_eq_tupleFullLen (D : ℕ) (kStar : ℤ) :
    (cardRange D kStar).card = tupleFullLen D kStar := by
  rw [cardRange_def, Int.card_Icc]; dsimp only [tupleFullLen]; ring_nf

/-- Exact formula `tupleFullLen D kStar = D + 2 - betaTerm D kStar`. -/
theorem tupleFullLen_eq_sub_betaTerm (D : ℕ) (kStar : ℤ) :
    tupleFullLen D kStar = D + 2 - betaTerm D kStar := by
  have hadd := kMinus_add_kPlus D kStar
  have hbt := betaTerm_spec D kStar
  have h1 := two_mul_kMinus_ge D kStar
  have h2 := two_mul_kPlus_le D kStar
  dsimp only [tupleFullLen]; omega

/-- Positivity and `D + 1` upper bound on `tupleFullLen D kStar` when `|kStar| ≤ D`. -/
theorem tupleFullLen_bounds {D : ℕ} {kStar : ℤ} (habs : |kStar| ≤ (D : ℤ)) :
    1 ≤ tupleFullLen D kStar ∧ tupleFullLen D kStar ≤ D + 1 := by
  have hlen := tupleFullLen_eq_sub_betaTerm D kStar
  have hbt := (betaTerm_spec D kStar).2
  have hkm := kMinus_le_kPlus_of_abs_le habs
  dsimp only [tupleFullLen] at hlen ⊢
  omega

/-- Reflection invariance `tupleFullLen D (-kStar) = tupleFullLen D kStar`. -/
theorem tupleFullLen_neg (D : ℕ) (kStar : ℤ) :
    tupleFullLen D (-kStar) = tupleFullLen D kStar := by
  dsimp only [tupleFullLen]
  rw [kPlus_eq_neg_kMinus_neg, kMinus_eq_neg_kPlus_neg]; ring_nf

private lemma binomZ_nonneg_eq {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binomZ a b = a.toNat.choose b.toNat := by
  rw [binomZ_def, ite_eq_left ⟨ha, hb⟩]

private lemma card_PosCardSet_eq_paired_sum_odd {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    (hk : kStar ≤ D) (hodd : ((D : ℤ) + kStar) % 2 = 1) :
    (PosCardSet D kStar).card =
      ∑ q ∈ Finset.Icc 0 (maxStage D kStar),
        ((kPlus D kStar).toNat + q + 1).choose (2 * q + 1) := by
  have hspec := maxStage_spec h0 hk
  have hb2 := betaTerm_eq_two_iff.mpr hodd
  have hbt1 := (betaTerm_spec D kStar).1
  have hkp_def := kPlus_def D kStar
  have hkp := zero_le_kPlus (abs_le.mpr ⟨by omega, hk⟩)
  have hdk : D - kStar.toNat = 2 * maxStage D kStar + 1 := by omega
  have heq_pairs : ∀ q ∈ Finset.Icc 1 (maxStage D kStar),
      (binomZ ((2 * q : ℕ) + kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2))
          (kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2)) +
        (betaTerm D kStar - 1) * deltaEven (2 * q) *
          binomZ ((2 * q : ℕ) + kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2))
            (kPlus D kStar + 1 - (((2 * q : ℕ) + 2 : ℤ) / 2))) +
      (binomZ ((2 * q + 1 : ℕ) + kPlus D kStar - (((2 * q + 1 : ℕ) + 2 : ℤ) / 2))
          (kPlus D kStar - (((2 * q + 1 : ℕ) + 2 : ℤ) / 2)) +
        (betaTerm D kStar - 1) * deltaEven (2 * q + 1) *
          binomZ ((2 * q + 1 : ℕ) + kPlus D kStar - (((2 * q + 1 : ℕ) + 2 : ℤ) / 2))
            (kPlus D kStar + 1 - (((2 * q + 1 : ℕ) + 2 : ℤ) / 2))) =
      ((kPlus D kStar).toNat + q + 1).choose (2 * q + 1) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hd_ev : deltaEven (2 * q) = 1 := by rw [deltaEven_def, ite_eq_left (even_two_mul q)]
    have hd_odd : deltaEven (2 * q + 1) = 0 := by
      rw [deltaEven_def, ite_eq_right (Nat.not_even_two_mul_add_one q)]
    rw [hb2, hd_ev, hd_odd]
    simp only [Nat.reduceSub, one_mul, mul_one, zero_mul, add_zero]
    rcases Nat.lt_or_eq_of_le (show q ≤ (kPlus D kStar).toNat by omega) with hqlt | hqeq
    · have ha1 : ((2 * q : ℕ) : ℤ) + kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2) =
          ((kPlus D kStar).toNat + q - 1 : ℕ) := by omega
      have hb1 : kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2) =
          ((kPlus D kStar).toNat - q - 1 : ℕ) := by omega
      have hb1' : kPlus D kStar + 1 - (((2 * q : ℕ) + 2 : ℤ) / 2) =
          ((kPlus D kStar).toNat - q : ℕ) := by omega
      have ha2 : ((2 * q + 1 : ℕ) : ℤ) + kPlus D kStar - (((2 * q + 1 : ℕ) + 2 : ℤ) / 2) =
          ((kPlus D kStar).toNat + q : ℕ) := by omega
      have hb2' : kPlus D kStar - (((2 * q + 1 : ℕ) + 2 : ℤ) / 2) =
          ((kPlus D kStar).toNat - q - 1 : ℕ) := by omega
      rw [ha1, hb1, hb1', ha2, hb2']
      simp only [binomZ_nonneg_eq (Int.natCast_nonneg _) (Int.natCast_nonneg _), Int.toNat_natCast]
      have hpas : ((kPlus D kStar).toNat + q - 1).choose ((kPlus D kStar).toNat - q - 1) +
          ((kPlus D kStar).toNat + q - 1).choose ((kPlus D kStar).toNat - q) =
          ((kPlus D kStar).toNat + q).choose ((kPlus D kStar).toNat - q) := by
        have hch := Nat.choose_succ_succ ((kPlus D kStar).toNat + q - 1)
          ((kPlus D kStar).toNat - q - 1)
        simp only [Nat.succ_eq_add_one] at hch
        rw [show (kPlus D kStar).toNat - q - 1 + 1 = (kPlus D kStar).toNat - q by omega,
          show (kPlus D kStar).toNat + q - 1 + 1 = (kPlus D kStar).toNat + q by omega] at hch
        exact hch.symm
      rw [hpas]
      have hsym1 : ((kPlus D kStar).toNat + q).choose ((kPlus D kStar).toNat - q) =
          ((kPlus D kStar).toNat + q).choose (2 * q) := by
        rw [← Nat.choose_symm (by omega : (kPlus D kStar).toNat - q ≤ (kPlus D kStar).toNat + q)]
        congr 1; omega
      have hsym2 : ((kPlus D kStar).toNat + q).choose ((kPlus D kStar).toNat - q - 1) =
          ((kPlus D kStar).toNat + q).choose (2 * q + 1) := by
        rw [← Nat.choose_symm
          (by omega : (kPlus D kStar).toNat - q - 1 ≤ (kPlus D kStar).toNat + q)]
        congr 1; omega
      rw [hsym1, hsym2, Nat.choose_succ_succ]
    · have ha1 : ((2 * q : ℕ) : ℤ) + kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2) =
          ((2 * q - 1 : ℕ) : ℤ) := by omega
      have hb1 : kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2) = -1 := by omega
      have hb1' : kPlus D kStar + 1 - (((2 * q : ℕ) + 2 : ℤ) / 2) = 0 := by omega
      have ha2 : ((2 * q + 1 : ℕ) : ℤ) + kPlus D kStar - (((2 * q + 1 : ℕ) + 2 : ℤ) / 2) =
          ((2 * q : ℕ) : ℤ) := by omega
      have hb2' : kPlus D kStar - (((2 * q + 1 : ℕ) + 2 : ℤ) / 2) = -1 := by omega
      rw [ha1, hb1, hb1', ha2, hb2']
      rw [binomZ_def, ite_eq_right (by omega), binomZ_nonneg_eq (Int.natCast_nonneg _) le_rfl,
        binomZ_def, ite_eq_right (by omega), Int.toNat_zero, Nat.choose_zero_right]
      rw [hqeq, show (kPlus D kStar).toNat + (kPlus D kStar).toNat + 1 =
        2 * (kPlus D kStar).toNat + 1 by omega, Nat.choose_self]
  have hf1 : (1 : ℕ) + (binomZ ((1 : ℕ) + kPlus D kStar - (((1 : ℕ) + 2 : ℤ) / 2))
        (kPlus D kStar - (((1 : ℕ) + 2 : ℤ) / 2)) +
      (betaTerm D kStar - 1) * deltaEven 1 *
        binomZ ((1 : ℕ) + kPlus D kStar - (((1 : ℕ) + 2 : ℤ) / 2))
          (kPlus D kStar + 1 - (((1 : ℕ) + 2 : ℤ) / 2))) =
      ((kPlus D kStar).toNat + 1).choose 1 := by
    have hd1 : deltaEven 1 = 0 := by rw [deltaEven_def, ite_eq_right Nat.not_even_one]
    rw [hd1, mul_zero, zero_mul, add_zero]
    have ha0 : ((1 : ℕ) : ℤ) + kPlus D kStar - (((1 : ℕ) + 2 : ℤ) / 2) =
        ((kPlus D kStar).toNat : ℕ) := by omega
    by_cases hkp0 : (kPlus D kStar).toNat = 0
    · rw [ha0, hkp0, show kPlus D kStar - (((1 : ℕ) + 2 : ℤ) / 2) = -1 by omega]
      rw [binomZ_def]; simp
    · have hb0 : kPlus D kStar - (((1 : ℕ) + 2 : ℤ) / 2) =
          ((kPlus D kStar).toNat - 1 : ℕ) := by omega
      rw [ha0, hb0]
      simp only [binomZ_nonneg_eq (Int.natCast_nonneg _) (Int.natCast_nonneg _), Int.toNat_natCast]
      rw [Nat.choose_symm (by omega), Nat.choose_one_right, Nat.choose_one_right]; omega
  rw [card_PosCardSet_eq_closed_form h0 hk, hdk]
  have hsplit : ∀ f : ℕ → ℕ, (1 + ∑ i ∈ Finset.Icc 1 (2 * maxStage D kStar + 1), f i) =
      (1 + f 1) + ∑ q ∈ Finset.Icc 1 (maxStage D kStar), (f (2 * q) + f (2 * q + 1)) := by
    intro f; induction maxStage D kStar with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * (T + 1) + 1),
        show 2 * (T + 1) = (2 * T + 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * T + 1) + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1),
        show 2 * (T + 1) = 2 * T + 2 by omega]
      have hfa : f (2 * T + 2) = f (2 * T + 1 + 1) := congrArg f (by omega)
      have hfb : f (2 * T + 2 + 1) = f (2 * T + 1 + 1 + 1) := congrArg f (by omega)
      omega
  rw [hsplit, hf1]
  have hIcc0 : Finset.Icc 0 (maxStage D kStar) = insert 0 (Finset.Icc 1 (maxStage D kStar)) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc0, Finset.sum_insert (by simp), add_zero, mul_zero, zero_add]
  congr 1; exact Finset.sum_congr rfl heq_pairs

private lemma card_PosCardSet_eq_paired_sum_even {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    (hk : kStar ≤ D) (hev : ((D : ℤ) + kStar) % 2 = 0) :
    (PosCardSet D kStar).card =
      ∑ q ∈ Finset.Icc 0 (maxStage D kStar),
        ((kPlus D kStar).toNat + q).choose (2 * q) := by
  have hspec := maxStage_spec h0 hk
  have hb1 := betaTerm_eq_one_iff.mpr hev
  have hbt1 := (betaTerm_spec D kStar).1
  have hkp_def := kPlus_def D kStar
  have hkp := zero_le_kPlus (abs_le.mpr ⟨by omega, hk⟩)
  have hdk : D - kStar.toNat = 2 * maxStage D kStar := by omega
  have heq_pairs : ∀ q ∈ Finset.Icc 1 (maxStage D kStar),
      (binomZ ((2 * q - 1 : ℕ) + kPlus D kStar - (((2 * q - 1 : ℕ) + 2 : ℤ) / 2))
          (kPlus D kStar - (((2 * q - 1 : ℕ) + 2 : ℤ) / 2)) +
        (betaTerm D kStar - 1) * deltaEven (2 * q - 1) *
          binomZ ((2 * q - 1 : ℕ) + kPlus D kStar - (((2 * q - 1 : ℕ) + 2 : ℤ) / 2))
            (kPlus D kStar + 1 - (((2 * q - 1 : ℕ) + 2 : ℤ) / 2))) +
      (binomZ ((2 * q : ℕ) + kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2))
          (kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2)) +
        (betaTerm D kStar - 1) * deltaEven (2 * q) *
          binomZ ((2 * q : ℕ) + kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2))
            (kPlus D kStar + 1 - (((2 * q : ℕ) + 2 : ℤ) / 2))) =
      ((kPlus D kStar).toNat + q).choose (2 * q) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    rw [hb1]; simp only [Nat.sub_self, zero_mul, add_zero]
    rcases Nat.lt_or_eq_of_le (show q ≤ (kPlus D kStar).toNat by omega) with hqlt | hqeq
    · have ha1 : ((2 * q - 1 : ℕ) : ℤ) + kPlus D kStar - (((2 * q - 1 : ℕ) + 2 : ℤ) / 2) =
          ((kPlus D kStar).toNat + q - 1 : ℕ) := by omega
      have hb1' : kPlus D kStar - (((2 * q - 1 : ℕ) + 2 : ℤ) / 2) =
          ((kPlus D kStar).toNat - q : ℕ) := by omega
      have ha2 : ((2 * q : ℕ) : ℤ) + kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2) =
          ((kPlus D kStar).toNat + q - 1 : ℕ) := by omega
      have hb2' : kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2) =
          ((kPlus D kStar).toNat - q - 1 : ℕ) := by omega
      rw [ha1, hb1', ha2, hb2']
      simp only [binomZ_nonneg_eq (Int.natCast_nonneg _) (Int.natCast_nonneg _), Int.toNat_natCast]
      have hsym1 : ((kPlus D kStar).toNat + q - 1).choose ((kPlus D kStar).toNat - q) =
          ((kPlus D kStar).toNat + q - 1).choose (2 * q - 1) := by
        rw [← Nat.choose_symm (by omega)]
        congr 1; omega
      have hsym2 : ((kPlus D kStar).toNat + q - 1).choose ((kPlus D kStar).toNat - q - 1) =
          ((kPlus D kStar).toNat + q - 1).choose (2 * q) := by
        rw [← Nat.choose_symm (by omega)]
        congr 1; omega
      have hch := Nat.choose_succ_succ ((kPlus D kStar).toNat + q - 1) (2 * q - 1)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
        show (2 * q - 1) + 1 = 2 * q by omega,
        show (kPlus D kStar).toNat + q - 1 + 1 = (kPlus D kStar).toNat + q by omega] at hch
      rw [hsym1, hsym2, ← hch]
    · have ha1 : ((2 * q - 1 : ℕ) : ℤ) + kPlus D kStar - (((2 * q - 1 : ℕ) + 2 : ℤ) / 2) =
          ((2 * q - 1 : ℕ) : ℤ) := by omega
      have hb1' : kPlus D kStar - (((2 * q - 1 : ℕ) + 2 : ℤ) / 2) = 0 := by omega
      have ha2 : ((2 * q : ℕ) : ℤ) + kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2) =
          ((2 * q - 1 : ℕ) : ℤ) := by omega
      have hb2' : kPlus D kStar - (((2 * q : ℕ) + 2 : ℤ) / 2) = -1 := by omega
      rw [ha1, hb1', ha2, hb2']
      rw [binomZ_nonneg_eq (Int.natCast_nonneg _) le_rfl, binomZ_def, ite_eq_right (by omega),
        Int.toNat_zero, Nat.choose_zero_right, add_zero, hqeq,
        show (kPlus D kStar).toNat + (kPlus D kStar).toNat = 2 * (kPlus D kStar).toNat by omega,
        Nat.choose_self]
  rw [card_PosCardSet_eq_closed_form h0 hk, hdk]
  have hsplit : ∀ f : ℕ → ℕ, (1 + ∑ i ∈ Finset.Icc 1 (2 * maxStage D kStar), f i) =
      1 + ∑ q ∈ Finset.Icc 1 (maxStage D kStar), (f (2 * q - 1) + f (2 * q)) := by
    intro f; induction maxStage D kStar with
    | zero => simp
    | succ T ih =>
      rw [show 2 * (T + 1) = (2 * T + 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * T + 1) + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * T + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1),
        show 2 * (T + 1) - 1 = 2 * T + 1 by omega,
        show 2 * (T + 1) = 2 * T + 2 by omega]
      have hfa : f (2 * T + 2) = f (2 * T + 1 + 1) := congrArg f (by omega)
      omega
  rw [hsplit]
  have hIcc0 : Finset.Icc 0 (maxStage D kStar) = insert 0 (Finset.Icc 1 (maxStage D kStar)) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc0, Finset.sum_insert (by simp), add_zero, mul_zero, Nat.choose_zero_right]
  congr 1; exact Finset.sum_congr rfl heq_pairs

/-- Paired positive-tuple binomial sum formula. -/
theorem card_PosCardSet_eq_paired_sum {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    (PosCardSet D kStar).card =
      ∑ q ∈ Finset.Icc 0 (maxStage D kStar),
        ((kPlus D kStar).toNat + q + betaTerm D kStar - 1).choose
          (2 * q + betaTerm D kStar - 1) := by
  rcases Int.emod_two_eq_zero_or_one ((D : ℤ) + kStar) with hev | hodd
  · rw [card_PosCardSet_eq_paired_sum_even h0 hk hev, betaTerm_eq_one_iff.mpr hev]
    simp
  · rw [card_PosCardSet_eq_paired_sum_odd h0 hk hodd, betaTerm_eq_two_iff.mpr hodd]
    simp

/-- Reindexed form of the positive-tuple binomial sum over $j \in [k^*, k_+]$:
$|\mathcal{C}^+_{D, k^*}| = \sum_{j=k^*}^{k_+} \binom{D + k^* - j}{j}$. -/
theorem card_PosCardSet_eq_sum_binom_sub {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    (PosCardSet D kStar).card =
      ∑ j ∈ Finset.Icc kStar.toNat (kPlus D kStar).toNat,
        (D + kStar.toNat - j).choose j := by
  have hspec := maxStage_spec h0 hk
  have hbt := (betaTerm_spec D kStar).1
  have hkp := zero_le_kPlus (abs_le.mpr ⟨by omega, hk⟩)
  rw [card_PosCardSet_eq_paired_sum h0 hk]
  refine Finset.sum_bij (fun q _ ↦ (kPlus D kStar).toNat - q)
    (fun q hq ↦ by rw [Finset.mem_Icc] at hq ⊢; omega)
    (fun q₁ hq₁ q₂ hq₂ h ↦ by rw [Finset.mem_Icc] at hq₁ hq₂; omega)
    (fun j hj ↦ ⟨(kPlus D kStar).toNat - j, Finset.mem_Icc.mpr (by
      rw [Finset.mem_Icc] at hj; omega), by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun q hq ↦ by
      rw [Finset.mem_Icc] at hq
      have htop : (kPlus D kStar).toNat + q + betaTerm D kStar - 1 =
          D + kStar.toNat - ((kPlus D kStar).toNat - q) := by omega
      have hbot : (kPlus D kStar).toNat - q ≤
          (kPlus D kStar).toNat + q + betaTerm D kStar - 1 := by
        have := (betaTerm_spec D kStar).2; omega
      rw [htop, ← Nat.choose_symm (by omega)]
      congr 1; omega)

/-- Lower bound $\binom{D}{k^*} \le |\mathcal{C}_{D, k^*}|$ for `0 ≤ kStar ≤ D`. -/
theorem choose_le_card_cardSet {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    D.choose kStar.toNat ≤ (cardSet D kStar).card := by
  have hsub := Finset.card_le_card (PosCardSet_subset_cardSet D kStar)
  have hkp := zero_le_kPlus (abs_le.mpr ⟨by omega, hk⟩)
  have hk_le : kStar.toNat ≤ (kPlus D kStar).toNat := by
    have := kStar_le_kPlus (abs_le.mpr ⟨by omega, hk⟩); omega
  have hmem : kStar.toNat ∈ Finset.Icc kStar.toNat (kPlus D kStar).toNat :=
    Finset.mem_Icc.mpr ⟨le_rfl, hk_le⟩
  have hterm := Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((D + kStar.toNat - j).choose j)) hmem
  rw [Nat.add_sub_cancel] at hterm
  exact hterm.trans ((card_PosCardSet_eq_sum_binom_sub h0 hk).symm.trans_le hsub)

/-- Stage-by-stage binomial upper bound
$|\mathcal{C}_{D, k^*}| \le \sum_{M=0}^T \sum_{j = k^* + M}^{k_+} \binom{D - M}{j}$. -/
theorem card_cardSet_le_binom_sum {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    (cardSet D kStar).card ≤
      ∑ M ∈ Finset.Icc 0 (maxStage D kStar),
        ∑ j ∈ Finset.Icc (kStar.toNat + M) (kPlus D kStar).toNat, (D - M).choose j := by
  have hspec := maxStage_spec h0 hk
  rw [cardSet_eq_biUnion_stageBlock D kStar,
    Finset.card_biUnion (fun _ _ _ _ hne ↦ stageBlock_disjoint D kStar hne)]
  refine Finset.sum_le_sum fun M hM ↦ ?_
  rw [Finset.mem_Icc] at hM
  have hMD : M ≤ D := by omega
  have h0' : 0 ≤ kStar + (M : ℤ) := by omega
  have hks' : kStar + (M : ℤ) ≤ (D - M : ℕ) := by rw [Int.ofNat_sub hMD]; omega
  rw [← Fintype.card_coe (stageBlock D kStar M),
    Fintype.card_congr (stageBlockEquivPosCardSet h0 hk hM.2), Fintype.card_coe,
    card_PosCardSet_eq_sum_binom_sub h0' hks', kPlus_shift hMD,
    show (kStar + (M : ℤ)).toNat = kStar.toNat + M by omega]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  exact Nat.choose_le_choose j (by omega)

/-- Stage-by-stage binomial sum geometric upper bound
$\sum_{M=0}^T \sum_{j = k^* + M}^{k_+} \binom{D - M}{j} \le 2^{D+1}(1 - 2^{-(T+1)})$. -/
theorem binom_sum_le_real {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    (((∑ M ∈ Finset.Icc 0 (maxStage D kStar),
        ∑ j ∈ Finset.Icc (kStar.toNat + M) (kPlus D kStar).toNat,
          (D - M).choose j) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (D + 1) * (1 - 1 / (2 : ℝ) ^ (maxStage D kStar + 1)) := by
  have hspec := maxStage_spec h0 hk
  have hnat : (∑ M ∈ Finset.Icc 0 (maxStage D kStar),
      ∑ j ∈ Finset.Icc (kStar.toNat + M) (kPlus D kStar).toNat, (D - M).choose j) ≤
      ∑ M ∈ Finset.Icc 0 (maxStage D kStar), 2 ^ (D - M) := by
    refine Finset.sum_le_sum fun M hM ↦ ?_
    rw [Finset.mem_Icc] at hM
    have hMD : M ≤ D := by omega
    have hk_le : (kPlus D kStar).toNat ≤ D - M := by
      have h1 := two_mul_kPlus_le D kStar; omega
    have hsub : Finset.Icc (kStar.toNat + M) (kPlus D kStar).toNat ⊆ Finset.range (D - M + 1) :=
      fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega)
    calc ∑ j ∈ Finset.Icc (kStar.toNat + M) (kPlus D kStar).toNat, (D - M).choose j
        ≤ ∑ j ∈ Finset.range (D - M + 1), (D - M).choose j :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 ^ (D - M) := Nat.sum_range_choose (D - M)
  have hreal : (((∑ M ∈ Finset.Icc 0 (maxStage D kStar),
      ∑ j ∈ Finset.Icc (kStar.toNat + M) (kPlus D kStar).toNat, (D - M).choose j) : ℕ) : ℝ) ≤
      ∑ M ∈ Finset.Icc 0 (maxStage D kStar), (2 : ℝ) ^ (D - M) := by
    exact_mod_cast hnat
  refine hreal.trans_eq ?_
  have hgeom : ∀ T : ℕ, T ≤ D →
      ∑ M ∈ Finset.Icc 0 T, (2 : ℝ) ^ (D - M) =
        (2 : ℝ) ^ (D + 1) * (1 - 1 / (2 : ℝ) ^ (T + 1)) := by
    intro T hTD; induction T with
    | zero => simp [pow_succ]; ring
    | succ T ih =>
      rw [Finset.sum_Icc_succ_top (Nat.zero_le _), ih (by omega)]
      have hpow : (2 : ℝ) ^ (D + 1) = (2 : ℝ) ^ (D - (T + 1)) * (2 : ℝ) ^ (T + 2) := by
        rw [← pow_add, show D - (T + 1) + (T + 2) = D + 1 by omega]
      rw [hpow, pow_succ (2 : ℝ) (T + 1)]
      have hne : (2 : ℝ) ^ (T + 1) ≠ 0 := by positivity
      field_simp [hne]; ring
  exact hgeom (maxStage D kStar) (by omega)

/-- Real geometric-sum bound
$|\mathcal{C}_{D, k^*}| \le 2^{D+1}(1 - 2^{-(T+1)})$. -/
theorem card_cardSet_le_real {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    ((cardSet D kStar).card : ℝ) ≤
      (2 : ℝ) ^ (D + 1) * (1 - 1 / (2 : ℝ) ^ (maxStage D kStar + 1)) :=
  (Nat.cast_le.mpr (card_cardSet_le_binom_sum h0 hk)).trans (binom_sum_le_real h0 hk)

/-- Uniform exponential cardinality bound `|\mathcal{C}_{D, k^*}| ≤ 2^{D+1}` for all `kStar`. -/
theorem card_cardSet_le_pow {D : ℕ} (kStar : ℤ) :
    (cardSet D kStar).card ≤ 2 ^ (D + 1) := by
  by_cases habs : |kStar| ≤ (D : ℤ)
  · rcases le_or_gt 0 kStar with h0 | hneg
    · have hk : kStar ≤ D := (abs_le.mp habs).2
      have hle : ((cardSet D kStar).card : ℝ) ≤ (2 : ℝ) ^ (D + 1) := by
        refine (card_cardSet_le_real h0 hk).trans ?_
        have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (maxStage D kStar + 1) := by positivity
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (D + 1) by positivity]
      exact_mod_cast hle
    · rw [← card_cardSet_neg]
      have h0' : 0 ≤ -kStar := by omega
      have hk' : -kStar ≤ D := by rw [abs_le] at habs; omega
      have hle : ((cardSet D (-kStar)).card : ℝ) ≤ (2 : ℝ) ^ (D + 1) := by
        refine (card_cardSet_le_real h0' hk').trans ?_
        have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (maxStage D (-kStar) + 1) := by positivity
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (D + 1) by positivity]
      exact_mod_cast hle
  · have hemp : cardSet D kStar = ∅ := by
      ext c; simp only [Finset.notMem_empty, iff_false]; intro hc
      obtain ⟨p, hp, _⟩ := mem_cardSet.mp hc
      have hle := p.abs_endPos_le; rw [mem_WalksAt.mp hp] at hle; exact habs hle
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-! ### Word-RAM Operation Accounting, Residual States, and Working Memory -/

/-- Total number of stage-layer headers `(M, i)` scanned by `genUniqueComb D kStar`. -/
def layerHeaderCount (D : ℕ) (kStar : ℤ) : ℕ :=
  ∑ M ∈ Finset.Icc 0 (maxStage D kStar), (D - kStar.toNat - 2 * M)

/-- Exact closed form `H = (T + 1)(T + β - 1)` for `layerHeaderCount` when `0 ≤ kStar ≤ D`. -/
theorem layerHeaderCount_eq {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    layerHeaderCount D kStar =
      (maxStage D kStar + 1) * (maxStage D kStar + betaTerm D kStar - 1) := by
  have hspec := maxStage_spec h0 hk
  have hbt := betaTerm_spec D kStar
  have hrem : D - kStar.toNat = 2 * maxStage D kStar + (betaTerm D kStar - 1) := by omega
  dsimp only [layerHeaderCount]; rw [hrem]
  have haux : ∀ T b : ℕ, ∑ M ∈ Finset.Icc 0 T, (2 * T + b - 2 * M) = (T + 1) * (T + b) := by
    intro T b; induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_Icc_succ_top (Nat.zero_le _)]
      have hcon : ∑ M ∈ Finset.Icc 0 T, (2 * (T + 1) + b - 2 * M) =
          ∑ M ∈ Finset.Icc 0 T, (2 + (2 * T + b - 2 * M)) :=
        Finset.sum_congr rfl fun M hM ↦ by rw [Finset.mem_Icc] at hM; omega
      rw [hcon, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, ih]
      simp [show 2 * (T + 1) + b - 2 * (T + 1) = b by omega]; ring
  rw [haux (maxStage D kStar) (betaTerm D kStar - 1)]
  congr 1; omega

/-- Layer-header bound `H ≤ L * N`. -/
theorem layerHeaderCount_le {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    layerHeaderCount D kStar ≤ tupleFullLen D kStar * (cardSet D kStar).card := by
  have hspec := maxStage_spec h0 hk
  have hbt := betaTerm_spec D kStar
  have hkp_def := kPlus_def D kStar
  have hL := tupleFullLen_eq_sub_betaTerm D kStar
  have hN : maxStage D kStar + 1 ≤ (cardSet D kStar).card := by
    rw [card_cardSet_eq_dynamic h0 hk]; omega
  have hH_le : maxStage D kStar + betaTerm D kStar - 1 ≤ tupleFullLen D kStar := by omega
  rw [layerHeaderCount_eq h0 hk, mul_comm]
  exact Nat.mul_le_mul hH_le hN

/-- Number of residual partial-composition prefix states across levels `0 ≤ q < ℓ` for total mass
`i`: $\sum_{q=0}^{\ell-1} \binom{i+q}{q}$. -/
def residualPartialStates (ℓ i : ℕ) : ℕ :=
  ∑ q ∈ Finset.range ℓ, (i + q).choose q

/-- Hockey-stick identity $\sum_{q=0}^{\ell-1} \binom{i+q}{q} = \binom{i+\ell}{\ell-1}$ for
`1 ≤ ℓ`. -/
theorem residualPartialStates_eq_choose {ℓ i : ℕ} (hℓ : 1 ≤ ℓ) :
    residualPartialStates ℓ i = (i + ℓ).choose (ℓ - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Nat.add_sub_cancel]; dsimp only [residualPartialStates]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (Nat.succ_pos m), show i + (m + 1) = (i + m + 1) by omega]
    have hm : i + (m + 1 + 1) = (i + m + 1) + 1 := by omega
    rw [hm, Nat.choose_succ_succ (i + m + 1) m, add_comm]

/-- Leaf-amortized partial-state bound `residualPartialStates ℓ i ≤ ℓ * Q_{i, ℓ}` for `1 ≤ ℓ`. -/
theorem residualPartialStates_le {ℓ i : ℕ} (hℓ : 1 ≤ ℓ) :
    residualPartialStates ℓ i ≤ ℓ * (i + ℓ - 1).choose (ℓ - 1) := by
  rw [residualPartialStates_eq_choose hℓ]
  have hmul : (i + 1) * (i + ℓ).choose (ℓ - 1) = (i + ℓ) * (i + ℓ - 1).choose (ℓ - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (i + ℓ - 1) i
    rw [show i + ℓ - 1 + 1 = i + ℓ by omega,
      ← Nat.choose_symm (by omega : i ≤ i + ℓ - 1),
      show i + ℓ - 1 - i = ℓ - 1 by omega,
      ← Nat.choose_symm (by omega : i + 1 ≤ i + ℓ),
      show i + ℓ - (i + 1) = ℓ - 1 by omega] at h1
    linarith
  have hle : (i + 1) * (i + ℓ).choose (ℓ - 1) ≤ (i + 1) * (ℓ * (i + ℓ - 1).choose (ℓ - 1)) := by
    rw [hmul, ← mul_assoc, mul_comm (i + 1) ℓ]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos i)

/-- Stage-`M`, layer-`i` word-RAM work performed by `genUniqueComb`: residual composition partial
states plus `L` operations per emitted layer tuple. -/
def layerWork (D : ℕ) (kStar : ℤ) (i : ℕ) : ℕ :=
  let ℓ := availSlots D kStar i
  if 1 ≤ ℓ then
    residualPartialStates ℓ i + tupleFullLen D kStar * (weakCompListDesc ℓ i).length
  else 0

/-- Total word-RAM operations of direct cardinality-tuple enumeration (`genUniqueComb`) at endpoint
`kStar` (defined symmetrically via `|kStar|` for all `|kStar| ≤ D`). -/
def enumWordRamOps (D : ℕ) (kStar : ℤ) : ℕ :=
  let k := |kStar|
  if k ≤ D then
    let L := tupleFullLen D k
    (maxStage D k + 1) * L +
      layerHeaderCount D k +
      ∑ M ∈ Finset.Icc 0 (maxStage D k),
        ∑ i ∈ Finset.Icc 1 (D - k.toNat - 2 * M), layerWork D k i
  else 1

/-- Reflection symmetry of `enumWordRamOps`: negative and positive symmetric endpoints require the
exact same word-RAM operations. -/
theorem enumWordRamOps_neg (D : ℕ) (kStar : ℤ) :
    enumWordRamOps D (-kStar) = enumWordRamOps D kStar := by
  simp only [enumWordRamOps, abs_neg]

/-- Word-RAM working-memory size (in words) maintained by `genUniqueComb`: `3 * L` words for the
active tuple, stage seed, and residual weak composition. -/
def enumWorkingMemory (D : ℕ) (kStar : ℤ) : ℕ :=
  3 * tupleFullLen D kStar

/-- Linear working-memory bound `enumWorkingMemory D kStar ≤ 3 * (D + 1)` for `|kStar| ≤ D`. -/
theorem enumWorkingMemory_le {D : ℕ} {kStar : ℤ} (habs : |kStar| ≤ (D : ℤ)) :
    enumWorkingMemory D kStar ≤ 3 * (D + 1) :=
  Nat.mul_le_mul_left 3 (tupleFullLen_bounds habs).2

private lemma sum_layerWork_nonneg {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    let L := tupleFullLen D kStar
    let rest := (cardSet D kStar).card - (maxStage D kStar + 1)
    L * rest ≤ (∑ M ∈ Finset.Icc 0 (maxStage D kStar),
        ∑ i ∈ Finset.Icc 1 (D - kStar.toNat - 2 * M), layerWork D kStar i) ∧
      (∑ M ∈ Finset.Icc 0 (maxStage D kStar),
        ∑ i ∈ Finset.Icc 1 (D - kStar.toNat - 2 * M), layerWork D kStar i) ≤
        2 * L * rest := by
  intro L rest
  have hspec := maxStage_spec h0 hk
  have hL_pos := (tupleFullLen_bounds (abs_le.mpr ⟨by omega, hk⟩)).1
  have hrest_eq : rest = ∑ M ∈ Finset.Icc 0 (maxStage D kStar),
      ∑ i ∈ Finset.Icc 1 (D - kStar.toNat - 2 * M),
        (if 1 ≤ availSlots D kStar i then
          (weakCompListDesc (availSlots D kStar i) i).length else 0) := by
    dsimp only [rest]
    rw [card_cardSet_eq_dynamic h0 hk, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun M hM ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hM hi
    have hMD : M ≤ D := by omega
    have h0' : 0 ≤ kStar + (M : ℤ) := by omega
    have hks' : kStar + (M : ℤ) ≤ (D - M : ℕ) := by rw [Int.ofNat_sub hMD]; omega
    have hi2' : i ≤ (D - M) - (kStar + (M : ℤ)).toNat := by omega
    rcases Nat.eq_zero_or_pos (availSlots D kStar i) with hℓ0 | hℓ1
    · rw [ite_eq_right (by omega)]
      have hℓ0' : availSlots (D - M) (kStar + (M : ℤ)) i = 0 := by
        rwa [availSlots_shift h0 hk hM.2 hi.1 hi.2]
      have hcard0 := congrArg Finset.card (posLayer_eq_empty_of_availSlots_zero hi.1 hℓ0')
      rw [Finset.card_empty, card_posLayer_eq_binomZ h0' hks' hi.1 hi2',
        availSlots_shift h0 hk hM.2 hi.1 hi.2] at hcard0
      exact hcard0
    · rw [ite_eq_left (by omega : 1 ≤ availSlots D kStar i),
        show (i : ℤ) + availSlots D kStar i - 1 = ((i + availSlots D kStar i - 1 : ℕ) : ℤ) by
          omega,
        show (availSlots D kStar i : ℤ) - 1 = ((availSlots D kStar i - 1 : ℕ) : ℤ) by omega,
        binomZ_nonneg_eq (Int.natCast_nonneg _) (Int.natCast_nonneg _), Int.toNat_natCast,
        Int.toNat_natCast, ← card_weakCompositions hℓ1]
      have hset : (weakCompListDesc (availSlots D kStar i) i).toFinset =
          Combinatorics.weakCompositions (availSlots D kStar i) i := by
        ext α; rw [List.mem_toFinset, mem_weakCompListDesc_iff]
      rw [← hset, List.toFinset_card_of_nodup (weakCompListDesc_nodup _ _)]
  have hterm_le : ∀ M ∈ Finset.Icc 0 (maxStage D kStar),
      ∀ i ∈ Finset.Icc 1 (D - kStar.toNat - 2 * M),
        L * (if 1 ≤ availSlots D kStar i then
            (weakCompListDesc (availSlots D kStar i) i).length else 0) ≤
          layerWork D kStar i ∧
        layerWork D kStar i ≤
          2 * L * (if 1 ≤ availSlots D kStar i then
            (weakCompListDesc (availSlots D kStar i) i).length else 0) := by
    intro M hM i hi
    rw [Finset.mem_Icc] at hM hi
    dsimp only [layerWork]
    by_cases hℓ : 1 ≤ availSlots D kStar i
    · rw [ite_eq_left hℓ, ite_eq_left hℓ]
      have hlen_eq : (weakCompListDesc (availSlots D kStar i) i).length =
          (i + availSlots D kStar i - 1).choose (availSlots D kStar i - 1) := by
        have hset : (weakCompListDesc (availSlots D kStar i) i).toFinset =
            Combinatorics.weakCompositions (availSlots D kStar i) i := by
          ext α; rw [List.mem_toFinset, mem_weakCompListDesc_iff]
        rw [← List.toFinset_card_of_nodup (weakCompListDesc_nodup _ _), hset,
          card_weakCompositions hℓ]
      have hℓ_le_L : availSlots D kStar i ≤ L := by
        have hav_def := availSlots_def D kStar i
        have hbt := (betaTerm_spec D kStar).2
        have hL_eq := tupleFullLen_eq_sub_betaTerm D kStar
        dsimp only [L] at *
        omega
      have hrps : residualPartialStates (availSlots D kStar i) i ≤
          L * (weakCompListDesc (availSlots D kStar i) i).length := by
        rw [hlen_eq]
        exact (residualPartialStates_le hℓ).trans (Nat.mul_le_mul_right _ hℓ_le_L)
      refine ⟨Nat.le_add_left _ _, ?_⟩
      rw [show 2 * L * (weakCompListDesc (availSlots D kStar i) i).length =
        L * (weakCompListDesc (availSlots D kStar i) i).length +
        L * (weakCompListDesc (availSlots D kStar i) i).length by ring]
      exact Nat.add_le_add_right hrps _
    · rw [ite_eq_right hℓ, ite_eq_right hℓ]; simp
  refine ⟨?_, ?_⟩
  · rw [hrest_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun M hM ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ (hterm_le M hM i hi).1
  · rw [hrest_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun M hM ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ (hterm_le M hM i hi).2

/-- Exact runtime theorem: for every `|kStar| ≤ D`,
`enumWordRamOps D kStar` satisfies `L * N ≤ enumWordRamOps D kStar ≤ 3 * L * N`. -/
theorem enumWordRamOps_bounds {D : ℕ} {kStar : ℤ} (habs : |kStar| ≤ (D : ℤ)) :
    tupleFullLen D kStar * (cardSet D kStar).card ≤ enumWordRamOps D kStar ∧
      enumWordRamOps D kStar ≤ 3 * tupleFullLen D kStar * (cardSet D kStar).card := by
  have hk_abs : 0 ≤ |kStar| := abs_nonneg kStar
  have hsum := sum_layerWork_nonneg hk_abs habs
  have hH := layerHeaderCount_le hk_abs habs
  have hN_ge : maxStage D |kStar| + 1 ≤ (cardSet D |kStar|).card := by
    rw [card_cardSet_eq_dynamic hk_abs habs]; omega
  have hcard_eq : (cardSet D |kStar|).card = (cardSet D kStar).card := by
    rcases abs_choice kStar with h | h
    · rw [h]
    · rw [h, card_cardSet_neg]
  have hlen_eq : tupleFullLen D |kStar| = tupleFullLen D kStar := by
    rcases abs_choice kStar with h | h
    · rw [h]
    · rw [h, tupleFullLen_neg]
  dsimp only [enumWordRamOps]
  rw [ite_eq_left habs, ← hlen_eq, ← hcard_eq]
  have hsplit_N : (maxStage D |kStar| + 1) * tupleFullLen D |kStar| +
      tupleFullLen D |kStar| * ((cardSet D |kStar|).card - (maxStage D |kStar| + 1)) =
      tupleFullLen D |kStar| * (cardSet D |kStar|).card := by
    rw [mul_comm (maxStage D |kStar| + 1) _, ← Nat.mul_add, Nat.add_sub_cancel' hN_ge]
  refine ⟨?_, ?_⟩
  · have h1 : tupleFullLen D |kStar| * (cardSet D |kStar|).card ≤
        (maxStage D |kStar| + 1) * tupleFullLen D |kStar| +
          ∑ M ∈ Finset.Icc 0 (maxStage D |kStar|),
            ∑ i ∈ Finset.Icc 1 (D - |kStar|.toNat - 2 * M), layerWork D |kStar| i := by
      rw [← hsplit_N]; exact Nat.add_le_add_left hsum.1 _
    omega
  · have h2 : (maxStage D |kStar| + 1) * tupleFullLen D |kStar| +
        ∑ M ∈ Finset.Icc 0 (maxStage D |kStar|),
          ∑ i ∈ Finset.Icc 1 (D - |kStar|.toNat - 2 * M), layerWork D |kStar| i ≤
        2 * (tupleFullLen D |kStar| * (cardSet D |kStar|).card) := by
      calc (maxStage D |kStar| + 1) * tupleFullLen D |kStar| +
            ∑ M ∈ Finset.Icc 0 (maxStage D |kStar|),
              ∑ i ∈ Finset.Icc 1 (D - |kStar|.toNat - 2 * M), layerWork D |kStar| i
          ≤ (maxStage D |kStar| + 1) * tupleFullLen D |kStar| +
              2 * tupleFullLen D |kStar| *
                ((cardSet D |kStar|).card - (maxStage D |kStar| + 1)) :=
            Nat.add_le_add_left hsum.2 _
        _ ≤ 2 * (maxStage D |kStar| + 1) * tupleFullLen D |kStar| +
              2 * tupleFullLen D |kStar| *
                ((cardSet D |kStar|).card - (maxStage D |kStar| + 1)) :=
            Nat.add_le_add_right
              (Nat.mul_le_mul_right _ (by omega : maxStage D |kStar| + 1 ≤
                2 * (maxStage D |kStar| + 1))) _
        _ = 2 * (tupleFullLen D |kStar| * (cardSet D |kStar|).card) := by
            rw [show 2 * (maxStage D |kStar| + 1) * tupleFullLen D |kStar| =
              2 * tupleFullLen D |kStar| * (maxStage D |kStar| + 1) by ring,
              ← Nat.mul_add, Nat.add_sub_cancel' hN_ge]; ring
    linarith

/-- Stage-by-stage binomial upper bound on endpoint runtime: for `0 ≤ kStar ≤ D`,
`enumWordRamOps D kStar ≤ 3 * L * ∑_{M=0}^T ∑_{j=k^*+M}^{k_+} (D - M).choose j`. -/
theorem enumWordRamOps_le_binom_sum {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    enumWordRamOps D kStar ≤
      3 * tupleFullLen D kStar *
        ∑ M ∈ Finset.Icc 0 (maxStage D kStar),
          ∑ j ∈ Finset.Icc (kStar.toNat + M) (kPlus D kStar).toNat, (D - M).choose j :=
  (enumWordRamOps_bounds (abs_le.mpr ⟨by omega, hk⟩)).2.trans
    (Nat.mul_le_mul_left _ (card_cardSet_le_binom_sum h0 hk))

/-- Uniform endpoint runtime bound `enumWordRamOps D kStar ≤ 6 * (D + 1) * 2 ^ D`. -/
theorem enumWordRamOps_le_uniform (D : ℕ) (kStar : ℤ) :
    enumWordRamOps D kStar ≤ 6 * (D + 1) * 2 ^ D := by
  by_cases habs : |kStar| ≤ (D : ℤ)
  · have hup := (enumWordRamOps_bounds habs).2
    have hL := (tupleFullLen_bounds habs).2
    have hN := card_cardSet_le_pow (D := D) kStar
    calc enumWordRamOps D kStar
        ≤ 3 * tupleFullLen D kStar * (cardSet D kStar).card := hup
      _ ≤ 3 * (D + 1) * 2 ^ (D + 1) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 hL) hN
      _ = 6 * (D + 1) * 2 ^ D := by rw [pow_succ]; ring
  · dsimp only [enumWordRamOps]; rw [ite_eq_right habs]
    have hpos : 1 ≤ 2 ^ D := Nat.one_le_pow D 2 (by decide)
    calc (1 : ℕ) ≤ 6 * 1 * 1 := by decide
      _ ≤ 6 * (D + 1) * 2 ^ D := Nat.mul_le_mul (Nat.mul_le_mul_left 6 (by omega)) hpos

/-- Uniform linear-exponential endpoint runtime bound:
for `1 ≤ D`, `enumWordRamOps D kStar ≤ 12 * (D * 2 ^ D)`. -/
theorem enumWordRamOps_le_twelve_mul {D : ℕ} (hD : 1 ≤ D) (kStar : ℤ) :
    enumWordRamOps D kStar ≤ 12 * (D * 2 ^ D) := by
  refine (enumWordRamOps_le_uniform D kStar).trans ?_
  have hle : 6 * (D + 1) ≤ 12 * D := by omega
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right (2 ^ D) hle

/-! ### Worst-Case Complexity $R_D$ and Exponential-Base Limit -/

/-- Worst-case enumeration operation count
$R_D = \max_{|k^*| \le D} \mathrm{enumWordRamOps}(D, k^*)$. -/
def worstCaseWordRamOps (D : ℕ) : ℕ :=
  (Finset.Icc (0 : ℤ) (D : ℤ)).sup fun kStar ↦ enumWordRamOps D kStar

/-- Upper bound `worstCaseWordRamOps D ≤ 6 * (D + 1) * 2 ^ D` (`O(D * 2^D)`). -/
theorem worstCaseWordRamOps_le (D : ℕ) :
    worstCaseWordRamOps D ≤ 6 * (D + 1) * 2 ^ D :=
  Finset.sup_le fun kStar _ ↦ enumWordRamOps_le_uniform D kStar

/-- Linear-exponential worst-case runtime bound:
for `1 ≤ D`, `worstCaseWordRamOps D ≤ 12 * (D * 2 ^ D)`. -/
theorem worstCaseWordRamOps_le_twelve_mul {D : ℕ} (hD : 1 ≤ D) :
    worstCaseWordRamOps D ≤ 12 * (D * 2 ^ D) :=
  Finset.sup_le fun kStar _ ↦ enumWordRamOps_le_twelve_mul hD kStar

/-- Lower bound `enumWordRamOps D kStar ≤ worstCaseWordRamOps D` for all `|kStar| ≤ D`. -/
theorem enumWordRamOps_le_worstCase {D : ℕ} {kStar : ℤ} (habs : |kStar| ≤ (D : ℤ)) :
    enumWordRamOps D kStar ≤ worstCaseWordRamOps D := by
  have hk : |kStar| ∈ Finset.Icc (0 : ℤ) (D : ℤ) := Finset.mem_Icc.mpr ⟨abs_nonneg kStar, habs⟩
  have hle := Finset.le_sup (f := fun k ↦ enumWordRamOps D k) hk
  rcases abs_choice kStar with h | h
  · rwa [h] at hle
  · rwa [h, enumWordRamOps_neg] at hle

/-- Worst-case lower bound $\Omega(D \binom{D}{\lfloor D/2 \rfloor})$: for all `D`,
`D * D.choose (D / 2) ≤ worstCaseWordRamOps D`. -/
theorem mul_choose_mid_le_worstCaseWordRamOps (D : ℕ) :
    D * D.choose (D / 2) ≤ worstCaseWordRamOps D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · have habs : |((D / 2 : ℕ) : ℤ)| ≤ (D : ℤ) := by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast Nat.div_le_self D 2
    have hL : D ≤ tupleFullLen D ((D / 2 : ℕ) : ℤ) := by
      have hlen := tupleFullLen_eq_sub_betaTerm D ((D / 2 : ℕ) : ℤ)
      have hbt := (betaTerm_spec D ((D / 2 : ℕ) : ℤ)).2
      omega
    have hC := choose_le_card_cardSet (Int.natCast_nonneg (D / 2))
      (by exact_mod_cast Nat.div_le_self D 2)
    rw [Int.toNat_natCast] at hC
    have hops := (enumWordRamOps_bounds habs).1
    exact (Nat.mul_le_mul hL hC).trans (hops.trans (enumWordRamOps_le_worstCase habs))

/-- Exponential-base limit:
$\lim_{D \to \infty} R_D^{1/D} = 2$. -/
theorem tendsto_worstCaseWordRamOps_root :
    Tendsto (fun D : ℕ ↦ (worstCaseWordRamOps D : ℝ) ^ (1 / (D : ℝ))) atTop (nhds 2) := by
  have hpoly_up : InfiniteWord.IsPolynomiallyBounded (fun D ↦ 6 * (D + 1)) :=
    ⟨12, 1, fun D hD ↦ by simp only [pow_one]; omega⟩
  have hpoly_lo : InfiniteWord.IsPolynomiallyBounded (fun D ↦ D + 1) :=
    ⟨2, 1, fun D hD ↦ by simp only [pow_one]; omega⟩
  have hroot_up : Tendsto (fun D : ℕ ↦ ((6 * (D + 1) : ℕ) : ℝ) ^ (1 / (D : ℝ))) atTop (nhds 1) :=
    (InfiniteWord.isSubexponentialSeq_iff_tendsto_root
      (Eventually.of_forall fun _ ↦ by omega)).mp hpoly_up.isSubexponentialSeq
  have hroot_lo : Tendsto (fun D : ℕ ↦ ((D + 1 : ℕ) : ℝ) ^ (1 / (D : ℝ))) atTop (nhds 1) :=
    (InfiniteWord.isSubexponentialSeq_iff_tendsto_root
      (Eventually.of_forall fun _ ↦ by omega)).mp hpoly_lo.isSubexponentialSeq
  have hlim_up : Tendsto (fun D : ℕ ↦ (2 : ℝ) * ((6 * (D + 1) : ℕ) : ℝ) ^ (1 / (D : ℝ)))
      atTop (nhds 2) := by
    simpa only [mul_one] using hroot_up.const_mul (2 : ℝ)
  have hlim_lo : Tendsto (fun D : ℕ ↦ (2 : ℝ) / ((D + 1 : ℕ) : ℝ) ^ (1 / (D : ℝ)))
      atTop (nhds 2) := by
    have hdiv : (fun D : ℕ ↦ (2 : ℝ) / ((D + 1 : ℕ) : ℝ) ^ (1 / (D : ℝ))) =
        (fun _ ↦ (2 : ℝ)) / (fun D : ℕ ↦ ((D + 1 : ℕ) : ℝ) ^ (1 / (D : ℝ))) := rfl
    rw [hdiv]
    simpa only [div_one] using tendsto_const_nhds.div hroot_lo one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_up ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with D hD
    have hD0 : (0 : ℝ) < (D : ℝ) := by positivity
    have hmid : 2 ^ D ≤ (D + 1) * D.choose (D / 2) := by
      have hsum := Nat.sum_range_choose D
      have hle : ∑ k ∈ Finset.range (D + 1), D.choose k ≤
          ∑ _k ∈ Finset.range (D + 1), D.choose (D / 2) :=
        Finset.sum_le_sum fun k _ ↦ Nat.choose_le_middle k D
      rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
      exact hle
    have hmid2 : 2 ^ D ≤ 2 * (D * D.choose (D / 2)) := by
      have hle : D + 1 ≤ 2 * D := by omega
      exact hmid.trans (by
        calc (D + 1) * D.choose (D / 2) ≤ (2 * D) * D.choose (D / 2) :=
              Nat.mul_le_mul_right _ hle
          _ = 2 * (D * D.choose (D / 2)) := by ring)
    have hw_ge : 2 ^ D ≤ (D + 1) * worstCaseWordRamOps D := by
      exact hmid.trans (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ hD).trans
        (mul_choose_mid_le_worstCaseWordRamOps D)))
    have hr_ge : (2 : ℝ) ^ D / ((D + 1 : ℕ) : ℝ) ≤ (worstCaseWordRamOps D : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((D + 1 : ℕ) : ℝ))]
      rw [mul_comm]
      exact_mod_cast hw_ge
    have hdiv_rpow : (2 : ℝ) / ((D + 1 : ℕ) : ℝ) ^ (1 / (D : ℝ)) =
        ((2 : ℝ) ^ D / ((D + 1 : ℕ) : ℝ)) ^ (1 / (D : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ) D, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hD0.ne', Real.rpow_one]
    rw [hdiv_rpow]
    exact Real.rpow_le_rpow (by positivity) hr_ge (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with D hD
    have hD0 : (0 : ℝ) < (D : ℝ) := by positivity
    have hr_le : (worstCaseWordRamOps D : ℝ) ≤
        (2 : ℝ) ^ D * ((6 * (D + 1) : ℕ) : ℝ) := by
      rw [mul_comm]; exact_mod_cast worstCaseWordRamOps_le D
    have hmul_rpow : ((2 : ℝ) ^ D * ((6 * (D + 1) : ℕ) : ℝ)) ^ (1 / (D : ℝ)) =
        (2 : ℝ) * ((6 * (D + 1) : ℕ) : ℝ) ^ (1 / (D : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ) D, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hD0.ne', Real.rpow_one]
    rw [← hmul_rpow]
    exact Real.rpow_le_rpow (by positivity) hr_le (by positivity)

/-! ### Exact `D = 4` and `D = 7` Numerical Checks -/

private lemma maxStage_eq_of_le {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {T : ℕ} (h1 : kStar - (D : ℤ) ≤ -2 * (T : ℤ))
    (h2 : -2 * ((T : ℤ) + 1) < kStar - (D : ℤ)) : maxStage D kStar = T := by
  have hspec := (maxStage_spec h0 hk).1
  have hg := two_mul_kMinus_ge D kStar
  have hl := two_mul_kMinus_le_succ D kStar
  omega

private lemma card_cardSet_eval_nonneg {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {T : ℕ} (h1 : kStar - (D : ℤ) ≤ -2 * (T : ℤ))
    (h2 : -2 * ((T : ℤ) + 1) < kStar - (D : ℤ)) :
    (cardSet D kStar).card =
      (T + 1) + ∑ M ∈ Finset.Icc 0 T, ∑ i ∈ Finset.Icc 1 (D - kStar.toNat - 2 * M),
        binomZ ((i : ℤ) + availSlots D kStar i - 1) ((availSlots D kStar i : ℤ) - 1) := by
  rw [card_cardSet_eq_dynamic h0 hk, maxStage_eq_of_le h0 hk h1 h2]

private lemma laurent_trinomial_pow (D : ℕ) :
    (LaurentPolynomial.T (-1) + 1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ D =
      LaurentPolynomial.T (-(D : ℤ)) *
        (1 + LaurentPolynomial.T 1 + (LaurentPolynomial.T 1) ^ 2) ^ D := by
  have h1 : (LaurentPolynomial.T (-1) + 1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (-1) * (1 + LaurentPolynomial.T 1 + (LaurentPolynomial.T 1) ^ 2) := by
    rw [mul_add, mul_add, mul_one, ← LaurentPolynomial.T_add, sq, ← mul_assoc,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    norm_num
  rw [h1, mul_pow, LaurentPolynomial.T_pow, mul_neg_one]

private lemma coeff_C_mul_T_pow (c : ℤ) (m : ℕ) (k : ℤ) :
    (LaurentPolynomial.C c * (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ m).coeff k =
      if k = (m : ℤ) then c else 0 := by
  rw [LaurentPolynomial.T_pow, mul_one, LaurentPolynomial.coeff_C_mul,
    ← mul_one (LaurentPolynomial.T (m : ℤ)), LaurentPolynomial.coeff_T_mul,
    LaurentPolynomial.coeff_one]
  split_ifs <;> omega

private lemma coeff_C_mul_T (c : ℤ) (k : ℤ) :
    (LaurentPolynomial.C c * (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)).coeff k =
      if k = 1 then c else 0 := by
  rw [← pow_one (LaurentPolynomial.T 1 : LaurentPolynomial ℤ), coeff_C_mul_T_pow,
    Nat.cast_one]

private lemma coeff_T_pow (m : ℕ) (k : ℤ) :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ m).coeff k =
      if k = (m : ℤ) then 1 else 0 := by
  simpa using coeff_C_mul_T_pow 1 m k

private lemma card_cardSet_four_nonneg :
    (cardSet 4 0).card = 10 ∧ (cardSet 4 1).card = 10 ∧ (cardSet 4 2).card = 8 ∧
      (cardSet 4 3).card = 4 ∧ (cardSet 4 4).card = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_cardSet_eval_nonneg (T := 2) (by decide) (by decide) (by decide) (by decide)]
    simp only [binomZ_def, availSlots_def]; decide
  · rw [card_cardSet_eval_nonneg (T := 1) (by decide) (by decide) (by decide) (by decide)]
    simp only [binomZ_def, availSlots_def]; decide
  · have h42 := card_cardSet_eq_sub_two (D := 4) (by decide)
    rw [show ((4 : ℕ) : ℤ) - 2 = (2 : ℤ) by decide] at h42
    exact h42.trans (by decide)
  · exact card_cardSet_eq_of_eq_sub_one (D := 4) (by decide) (kStar := 3) (by decide)
  · exact card_cardSet_eq_one_of_eq (D := 4) (kStar := 4) rfl

/-- Exact `D = 4` cardinality-tuple counts `[1, 4, 8, 10, 10, 10, 8, 4, 1]` for `k ∈ [-4, 4]`
(`1`–`56`). -/
theorem cardSet_four_eval :
    (fun k : Fin 9 ↦ (cardSet 4 ((k : ℤ) - 4)).card) =
      ![1, 4, 8, 10, 10, 10, 8, 4, 1] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := card_cardSet_four_nonneg
  ext k; fin_cases k
  · change (cardSet 4 (-4)).card = 1; rw [← neg_neg (4 : ℤ), ← card_cardSet_neg]; exact h4
  · change (cardSet 4 (-3)).card = 4; rw [← neg_neg (3 : ℤ), ← card_cardSet_neg]; exact h3
  · change (cardSet 4 (-2)).card = 8; rw [← neg_neg (2 : ℤ), ← card_cardSet_neg]; exact h2
  · change (cardSet 4 (-1)).card = 10; rw [← neg_neg (1 : ℤ), ← card_cardSet_neg]; exact h1
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Exact `D = 4` total cardinality-tuple sum $\sum_{k=-4}^4 |\mathcal{C}_{4,k}| = 56$
compared against $3^4 = 81$ total walks. -/
theorem sum_cardSet_four_eq :
    (∑ k ∈ Finset.Icc (-4 : ℤ) 4, (cardSet 4 k).card) = 56 := by
  have hbij : ∑ k ∈ Finset.Icc (-4 : ℤ) 4, (cardSet 4 k).card =
      ∑ k : Fin 9, (cardSet 4 ((k : ℤ) - 4)).card :=
    (Finset.sum_bij (fun (k : Fin 9) _ ↦ (k : ℤ) - 4)
      (fun k _ ↦ Finset.mem_Icc.mpr (by omega))
      (fun k₁ k₂ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨(j + 4).toNat, by rw [Finset.mem_Icc] at hj; omega⟩,
        Finset.mem_univ _, by rw [Finset.mem_Icc] at hj; dsimp; omega⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij]
  have hvec := congrArg (fun v : Fin 9 → ℕ ↦ ∑ k : Fin 9, v k) cardSet_four_eval
  rw [hvec]; decide

private lemma coeff_laurent_four_fin (k : Fin 9) :
    ((LaurentPolynomial.T (-1) + 1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ 4).coeff
        ((k : ℤ) - 4) =
      ((![1, 4, 10, 16, 19, 16, 10, 4, 1] : Fin 9 → ℕ) k : ℤ) := by
  let t : LaurentPolynomial ℤ := LaurentPolynomial.T 1
  have hexp : (1 + t + t ^ 2) ^ 4 =
      1 + LaurentPolynomial.C 4 * t + LaurentPolynomial.C 10 * t ^ 2 +
        LaurentPolynomial.C 16 * t ^ 3 + LaurentPolynomial.C 19 * t ^ 4 +
        LaurentPolynomial.C 16 * t ^ 5 + LaurentPolynomial.C 10 * t ^ 6 +
        LaurentPolynomial.C 4 * t ^ 7 + t ^ 8 := by
    simp only [map_ofNat]; ring
  rw [laurent_trinomial_pow 4]
  change (LaurentPolynomial.T (-4 : ℤ) * (1 + t + t ^ 2) ^ 4).coeff ((k : ℤ) - 4) = _
  rw [LaurentPolynomial.coeff_T_mul, hexp]
  dsimp only [t]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_one,
    coeff_C_mul_T, coeff_C_mul_T_pow, coeff_T_pow]
  fin_cases k <;> decide

/-- Exact `D = 4` raw walk counts `[1, 4, 10, 16, 19, 16, 10, 4, 1]` for `k ∈ [-4, 4]` and
total count `81 = 3^4`. -/
theorem walksAt_four_eval_and_sum :
    (fun k : Fin 9 ↦ (WalksAt 4 ((k : ℤ) - 4)).card) =
      ![1, 4, 10, 16, 19, 16, 10, 4, 1] ∧
      (∑ k ∈ Finset.Icc (-4 : ℤ) 4, (WalksAt 4 k).card) = 81 ∧
      Fintype.card (TrinomialWalk 4) = 81 := by
  have hvec : (fun k : Fin 9 ↦ (WalksAt 4 ((k : ℤ) - 4)).card) =
      ![1, 4, 10, 16, 19, 16, 10, 4, 1] := by
    ext k
    have hc := card_WalksAt_eq_laurent_coeff 4 ((k : ℤ) - 4)
    rw [coeff_laurent_four_fin k] at hc
    exact_mod_cast hc
  refine ⟨hvec, ?_, by rw [TrinomialWalk.card_eq_three_pow 4]; decide⟩
  have hbij : ∑ k ∈ Finset.Icc (-4 : ℤ) 4, (WalksAt 4 k).card =
      ∑ k : Fin 9, (WalksAt 4 ((k : ℤ) - 4)).card :=
    (Finset.sum_bij (fun (k : Fin 9) _ ↦ (k : ℤ) - 4)
      (fun k _ ↦ Finset.mem_Icc.mpr (by omega))
      (fun k₁ k₂ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨(j + 4).toNat, by rw [Finset.mem_Icc] at hj; omega⟩,
        Finset.mem_univ _, by rw [Finset.mem_Icc] at hj; dsimp; omega⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij]
  have hsum := congrArg (fun v : Fin 9 → ℕ ↦ ∑ k : Fin 9, v k) hvec
  rw [hsum]; decide

private lemma binomZ_nonneg_ofNat (a b : ℕ) : binomZ (a : ℤ) (b : ℤ) = a.choose b :=
  (binomZ_nonneg_eq (Int.natCast_nonneg a) (Int.natCast_nonneg b)).trans (by simp)

/-- Exact `D = 7` cardinality-tuple counts `[59, 71, 76, 68, 47, 23, 7, 1]` for `k ∈ [0, 7]`,
with maximum `76` at `k = 2` strictly exceeding `59` at `k = 0`. -/
theorem cardSet_seven_eval :
    (fun k : Fin 8 ↦ (cardSet 7 (k : ℤ)).card) = ![59, 71, 76, 68, 47, 23, 7, 1] := by
  have heval : ∀ kStar : ℤ, 0 ≤ kStar → kStar ≤ 7 → ∀ T : ℕ,
      kStar - 7 ≤ -2 * (T : ℤ) → -2 * ((T : ℤ) + 1) < kStar - 7 →
      (cardSet 7 kStar).card =
        (T + 1) + ∑ M ∈ Finset.Icc 0 T, ∑ i ∈ Finset.Icc 1 (7 - kStar.toNat - 2 * M),
          (if 1 ≤ availSlots 7 kStar i then
            (i + availSlots 7 kStar i - 1).choose (availSlots 7 kStar i - 1) else 0) := by
    intro kStar h0 hk T h1 h2
    rw [card_cardSet_eval_nonneg h0 hk h1 h2]
    congr 1; refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    by_cases hℓ : 1 ≤ availSlots 7 kStar i
    · rw [ite_eq_left hℓ,
        show (i : ℤ) + availSlots 7 kStar i - 1 = ((i + availSlots 7 kStar i - 1 : ℕ) : ℤ) by
          omega,
        show (availSlots 7 kStar i : ℤ) - 1 = ((availSlots 7 kStar i - 1 : ℕ) : ℤ) by omega,
        binomZ_nonneg_ofNat]
    · have hℓ0 : availSlots 7 kStar i = 0 := by omega
      rw [ite_eq_right hℓ, hℓ0, Nat.cast_zero, zero_sub, binomZ_def, ite_eq_right (by omega)]
  ext k; fin_cases k
  · change (cardSet 7 0).card = 59
    rw [heval 0 (by decide) (by decide) 3 (by decide) (by decide)]
    simp only [availSlots_def]; decide
  · change (cardSet 7 1).card = 71
    rw [heval 1 (by decide) (by decide) 3 (by decide) (by decide)]
    simp only [availSlots_def]; decide
  · change (cardSet 7 2).card = 76; exact card_cardSet_seven_two
  · change (cardSet 7 3).card = 68
    rw [heval 3 (by decide) (by decide) 2 (by decide) (by decide)]
    simp only [availSlots_def]; decide
  · change (cardSet 7 4).card = 47
    rw [heval 4 (by decide) (by decide) 1 (by decide) (by decide)]
    simp only [availSlots_def]; decide
  · change (cardSet 7 5).card = 23
    have h75 := card_cardSet_eq_sub_two (D := 7) (by decide)
    rw [show ((7 : ℕ) : ℤ) - 2 = (5 : ℤ) by decide] at h75
    exact h75.trans (by decide)
  · change (cardSet 7 6).card = 7
    exact card_cardSet_eq_of_eq_sub_one (D := 7) (by decide) (kStar := 6) (by decide)
  · change (cardSet 7 7).card = 1
    exact card_cardSet_eq_one_of_eq (D := 7) (kStar := 7) rfl

private lemma coeff_laurent_seven_fin (k : Fin 8) :
    ((LaurentPolynomial.T (-1) + 1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ 7).coeff
        (k : ℤ) =
      ((![393, 357, 266, 161, 77, 28, 7, 1] : Fin 8 → ℕ) k : ℤ) := by
  let t : LaurentPolynomial ℤ := LaurentPolynomial.T 1
  have hexp : (1 + t + t ^ 2) ^ 7 =
      1 + LaurentPolynomial.C 7 * t + LaurentPolynomial.C 28 * t ^ 2 +
        LaurentPolynomial.C 77 * t ^ 3 + LaurentPolynomial.C 161 * t ^ 4 +
        LaurentPolynomial.C 266 * t ^ 5 + LaurentPolynomial.C 357 * t ^ 6 +
        LaurentPolynomial.C 393 * t ^ 7 + LaurentPolynomial.C 357 * t ^ 8 +
        LaurentPolynomial.C 266 * t ^ 9 + LaurentPolynomial.C 161 * t ^ 10 +
        LaurentPolynomial.C 77 * t ^ 11 + LaurentPolynomial.C 28 * t ^ 12 +
        LaurentPolynomial.C 7 * t ^ 13 + t ^ 14 := by
    simp only [map_ofNat]; ring
  rw [laurent_trinomial_pow 7]
  change (LaurentPolynomial.T (-7 : ℤ) * (1 + t + t ^ 2) ^ 7).coeff (k : ℤ) = _
  rw [LaurentPolynomial.coeff_T_mul, hexp]
  dsimp only [t]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_one,
    coeff_C_mul_T, coeff_C_mul_T_pow, coeff_T_pow]
  fin_cases k <;> decide

/-- Exact `D = 7` raw walk counts `[393, 357, 266, 161, 77, 28, 7, 1]` for `k ∈ [0, 7]`, showing
the `k = 0` maximum (`393` vs `266` at `k = 2`), contrasting with `(cardSet 7 0).card = 59 < 76 =
(cardSet 7 2).card`. -/
theorem walksAt_seven_eval_and_peak_shift :
    (fun k : Fin 8 ↦ (WalksAt 7 (k : ℤ)).card) =
      ![393, 357, 266, 161, 77, 28, 7, 1] ∧
      (cardSet 7 0).card < (cardSet 7 2).card ∧
      (WalksAt 7 2).card < (WalksAt 7 0).card := by
  have hvec : (fun k : Fin 8 ↦ (WalksAt 7 (k : ℤ)).card) =
      ![393, 357, 266, 161, 77, 28, 7, 1] := by
    ext k
    have hc := card_WalksAt_eq_laurent_coeff 7 (k : ℤ)
    rw [coeff_laurent_seven_fin k] at hc
    exact_mod_cast hc
  have hc0 : (cardSet 7 0).card = 59 := congrFun cardSet_seven_eval 0
  have hc2 : (cardSet 7 2).card = 76 := card_cardSet_seven_two
  have hw0 : (WalksAt 7 0).card = 393 := congrFun hvec 0
  have hw2 : (WalksAt 7 2).card = 266 := congrFun hvec 2
  exact ⟨hvec, by omega, by omega⟩

end Papers.arxiv_2510_02727

end

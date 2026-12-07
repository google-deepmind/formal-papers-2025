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
public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.Combinatorics.Enumerative.Lukasiewicz
public import PaperLib.RingTheory.PowerSeries.Sqrt

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-!
# Motzkin Specialization and Horizontal-Step / Dyck Refinements

Formalizes Section 8.1 and the first part of Appendix N
from `arXiv:2510.02727v2`:

- Explicit bijection `posWalksEquivMotzkinPath : { p // p ∈ PosWalksAt D 0 } ≃ MotzkinPath D`
  and first-return decomposition `posWalksAtDecompEquiv`.
- Recurrence `card_PosWalksAt_zero_add_two`, cardinality
  identity `card_PosWalksAt_zero_eq_motzkin`, and
  Catalan-binomial formula `card_PosWalksAt_zero_eq_sum_choose_catalan`.
- Generating series `motzkinWalkSeries` solving $M(t) = 1 + tM(t) + t^2M(t)^2$ and
  $2t^2 M(t) = 1 - t - \sqrt{1 - 2t - 3t^2}$.
- Horizontal-step refinement `motzkinHorizSeries`,
  its bivariate quadratic equation and radical solution, explicit
  binomial-Catalan polynomial coefficients, and specializations at `q = 1` and `q = 0`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2510_02727

/-! ### Bijection with `MotzkinPath` and First-Return Decomposition -/

/-- The sum of step increments of a `TrinomialWalk D` equals `p.endPos`. -/
theorem sum_stepInc_eq_endPos {D : ℕ} (p : TrinomialWalk D) :
    ∑ i : Fin D, (p.stepInc i).1 = p.endPos := by
  have hwalk : p = TrinomialWalk.ofSteps p.stepInc :=
    ((TrinomialWalk.walkEquivSteps D).left_inv p).symm
  conv_rhs => rw [hwalk]
  exact (TrinomialWalk.endPos_ofSteps p.stepInc).symm

/-- Increment-encoding bijection between nonnegative depth-`D` walks ending at `0` and
canonical `MotzkinPath D`. -/
def posWalksEquivMotzkinPath (D : ℕ) :
    { p : TrinomialWalk D // p ∈ PosWalksAt D 0 } ≃ MotzkinPath D where
  toFun p :=
    ⟨{ steps i := (p.1.stepInc i).1
       step_ge i := (abs_le.mp (p.1.stepInc i).abs_le_one).1
       prefix_nonneg k hk := by
         have hpref := p.1.stepPrefixSum_stepInc k hk
         change TrinomialWalk.stepPrefixSum p.1.stepInc k = _ at hpref
         change 0 ≤ TrinomialWalk.stepPrefixSum p.1.stepInc k
         rw [hpref]
         exact (mem_PosWalksAt.mp p.2).2 ⟨k, Nat.lt_succ_of_le hk⟩
       final_zero := (sum_stepInc_eq_endPos p.1).trans (mem_PosWalksAt.mp p.2).1 },
     fun i ↦ (abs_le.mp (p.1.stepInc i).abs_le_one).2⟩
  invFun m :=
    let s : Fin D → TriStep := fun i ↦
      ⟨m.1.steps i, by
        have h1 := m.1.step_ge i; have h2 := m.2 i; omega⟩
    ⟨TrinomialWalk.ofSteps s, mem_PosWalksAt.mpr
      ⟨by rw [TrinomialWalk.endPos_ofSteps]; exact m.1.final_zero,
       fun d ↦ by
         rw [TrinomialWalk.posProj_ofSteps]
         exact m.1.prefix_nonneg d.1 (Nat.lt_succ_iff.mp d.2)⟩⟩
  left_inv p := by
    apply Subtype.ext; apply (TrinomialWalk.walkEquivSteps D).injective
    exact ((TrinomialWalk.walkEquivSteps D).right_inv _).trans (by
      ext i; rfl)
  right_inv m := by
    apply MotzkinPath.ext; apply LukasiewiczPath.ext; funext i
    exact congrArg (fun f : Fin D → TriStep ↦ (f i).1)
      ((TrinomialWalk.walkEquivSteps D).right_inv
        (fun j ↦ ⟨m.1.steps j, by have := m.1.step_ge j; have := m.2 j; omega⟩))

/-- Horizontal stay count `staySteps p.1` equals `totalHorizCount` under `posWalksEquivMotzkinPath`.
-/
theorem staySteps_eq_totalHorizCount {D : ℕ}
    (p : { p : TrinomialWalk D // p ∈ PosWalksAt D 0 }) :
    staySteps p.1 = (posWalksEquivMotzkinPath D p).1.totalHorizCount := by
  rw [staySteps_def, LukasiewiczPath.totalHorizCount_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, TriStep.ext_iff, TriStep.stay_val]
  rfl

private theorem totalHorizCount_nest {k : ℕ} (q : LukasiewiczPath k) :
    q.nest.totalHorizCount = q.totalHorizCount := by
  rw [LukasiewiczPath.totalHorizCount_def, LukasiewiczPath.totalHorizCount_def,
    Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    q.steps_nest_zero, Fin.succ_last, q.steps_nest_last]
  simp only [show (1 : ℤ) ≠ 0 by omega, ↓reduceIte, show (-1 : ℤ) ≠ 0 by omega, zero_add, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [q.steps_nest_succ_castSucc i]

/-- Disjoint first-return decomposition equivalence for `PosWalksAt (n + 2) 0`. -/
noncomputable def posWalksAtDecompEquiv (n : ℕ) :
    { p : TrinomialWalk (n + 2) // p ∈ PosWalksAt (n + 2) 0 } ≃
      { p : TrinomialWalk (n + 1) // p ∈ PosWalksAt (n + 1) 0 } ⊕
        Σ r : Fin (n + 1),
          { p : TrinomialWalk r.1 // p ∈ PosWalksAt r.1 0 } ×
          { p : TrinomialWalk (n - r.1) // p ∈ PosWalksAt (n - r.1) 0 } :=
  (posWalksEquivMotzkinPath (n + 2)).trans <|
    (MotzkinPath.decompEquiv n).trans <|
      Equiv.sumCongr (posWalksEquivMotzkinPath (n + 1)).symm <|
        Equiv.sigmaCongrRight fun r ↦
          Equiv.prodCongr (posWalksEquivMotzkinPath r.1).symm
            (posWalksEquivMotzkinPath (n - r.1)).symm

/-- Underlying Lukasiewicz path image of the left branch of `posWalksAtDecompEquiv`. -/
theorem posWalksAtDecompEquiv_symm_inl_path (n : ℕ)
    (q : { p : TrinomialWalk (n + 1) // p ∈ PosWalksAt (n + 1) 0 }) :
    (posWalksEquivMotzkinPath (n + 2) ((posWalksAtDecompEquiv n).symm (Sum.inl q))).1 =
      (LukasiewiczPath.horizOne.append (posWalksEquivMotzkinPath (n + 1) q).1).cast
        (by omega) := by
  dsimp only [posWalksAtDecompEquiv]
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply,
    Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

/-- Underlying Lukasiewicz path image of the right branch of `posWalksAtDecompEquiv`. -/
theorem posWalksAtDecompEquiv_symm_inr_path (n : ℕ) (r : Fin (n + 1))
    (q₁ : { p : TrinomialWalk r.1 // p ∈ PosWalksAt r.1 0 })
    (q₂ : { p : TrinomialWalk (n - r.1) // p ∈ PosWalksAt (n - r.1) 0 }) :
    (posWalksEquivMotzkinPath (n + 2)
        ((posWalksAtDecompEquiv n).symm (Sum.inr ⟨r, q₁, q₂⟩))).1 =
      ((posWalksEquivMotzkinPath r.1 q₁).1.nest.append
        (posWalksEquivMotzkinPath (n - r.1) q₂).1).cast (by omega) := by
  dsimp only [posWalksAtDecompEquiv]
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply,
    Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply]
  rfl

/-- First step and stay count on the left (`H`-initial) branch of `posWalksAtDecompEquiv`. -/
theorem posWalksAtDecompEquiv_symm_inl_spec (n : ℕ)
    (q : { p : TrinomialWalk (n + 1) // p ∈ PosWalksAt (n + 1) 0 }) :
    let p := (posWalksAtDecompEquiv n).symm (Sum.inl q)
    p.1.stepInc 0 = TriStep.stay ∧ staySteps p.1 = 1 + staySteps q.1 := by
  intro p
  have hm := posWalksAtDecompEquiv_symm_inl_path n q
  refine ⟨TriStep.ext ?_, ?_⟩
  · have h0 := congrArg (fun l : LukasiewiczPath (n + 2) ↦ l.steps 0) hm
    rw [LukasiewiczPath.cast_steps,
      show ((0 : Fin (n + 2)).cast (by omega) : Fin (1 + (n + 1))) = Fin.castAdd (n + 1) 0 from
        rfl,
      LukasiewiczPath.steps_append_castAdd, LukasiewiczPath.horizOne_steps] at h0
    exact h0
  · rw [staySteps_eq_totalHorizCount, hm, LukasiewiczPath.totalHorizCount_cast,
      LukasiewiczPath.totalHorizCount_append, LukasiewiczPath.totalHorizCount_horizOne,
      ← staySteps_eq_totalHorizCount q]

/-- First/return steps and additive stay count on the right (`U ... D ...`) branch of
`posWalksAtDecompEquiv`. -/
theorem posWalksAtDecompEquiv_symm_inr_spec (n : ℕ) (r : Fin (n + 1))
    (q₁ : { p : TrinomialWalk r.1 // p ∈ PosWalksAt r.1 0 })
    (q₂ : { p : TrinomialWalk (n - r.1) // p ∈ PosWalksAt (n - r.1) 0 }) :
    let p := (posWalksAtDecompEquiv n).symm (Sum.inr ⟨r, q₁, q₂⟩)
    p.1.stepInc 0 = TriStep.up ∧
      p.1.stepInc ⟨r.1 + 1, by omega⟩ = TriStep.down ∧
      (∀ d : Fin (n + 3), 1 ≤ d.1 → d.1 ≤ r.1 + 1 → 1 ≤ p.1.posProj d) ∧
      p.1.posProj ⟨r.1 + 2, by omega⟩ = 0 ∧
      staySteps p.1 = staySteps q₁.1 + staySteps q₂.1 := by
  intro p
  set m₁ := (posWalksEquivMotzkinPath r.1 q₁).1
  set m₂ := (posWalksEquivMotzkinPath (n - r.1) q₂).1
  have hm := posWalksAtDecompEquiv_symm_inr_path n r q₁ q₂
  have hht : ∀ k (hk : k ≤ n + 2), (p.1.posProj ⟨k, Nat.lt_succ_of_le hk⟩) =
      ((posWalksEquivMotzkinPath (n + 2) p).1.prefixHeight k : ℤ) := fun k hk ↦ by
    rw [LukasiewiczPath.intCast_prefixHeight]
    exact (p.1.stepPrefixSum_stepInc k hk).symm
  refine ⟨TriStep.ext ?_, TriStep.ext ?_, fun d hd1 hd2 ↦ ?_, ?_, ?_⟩
  · have h0 := congrArg (fun l : LukasiewiczPath (n + 2) ↦ l.steps 0) hm
    rw [LukasiewiczPath.cast_steps,
      show ((0 : Fin (n + 2)).cast (by omega) : Fin (r.1 + 2 + (n - r.1))) =
        Fin.castAdd (n - r.1) 0 from rfl,
      LukasiewiczPath.steps_append_castAdd, m₁.steps_nest_zero] at h0
    exact h0
  · have hret := congrArg (fun l : LukasiewiczPath (n + 2) ↦ l.steps ⟨r.1 + 1, by omega⟩) hm
    rw [LukasiewiczPath.cast_steps,
      show ((⟨r.1 + 1, by omega⟩ : Fin (n + 2)).cast (by omega) : Fin (r.1 + 2 + (n - r.1))) =
        Fin.castAdd (n - r.1) (Fin.last (r.1 + 1)) from Fin.ext rfl,
      LukasiewiczPath.steps_append_castAdd, m₁.steps_nest_last] at hret
    exact hret
  · have hp_eq := hht d.1 (Nat.lt_succ_iff.mp d.2)
    rw [show (⟨d.1, by omega⟩ : Fin (n + 3)) = d from Fin.ext rfl] at hp_eq
    rw [hp_eq, hm, LukasiewiczPath.prefixHeight_cast,
      LukasiewiczPath.prefixHeight_append_of_le _ _ (by omega : d.1 ≤ r.1 + 2)]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hd1
    rw [ht, m₁.prefixHeight_nest_succ (by omega : t ≤ r.1)]; omega
  · rw [hht (r.1 + 2) (by omega), hm, LukasiewiczPath.prefixHeight_cast,
      LukasiewiczPath.prefixHeight_append_of_le _ _ le_rfl,
      LukasiewiczPath.prefixHeight_self, Nat.cast_zero]
  · rw [staySteps_eq_totalHorizCount, hm, LukasiewiczPath.totalHorizCount_cast,
      LukasiewiczPath.totalHorizCount_append, totalHorizCount_nest,
      ← staySteps_eq_totalHorizCount q₁, ← staySteps_eq_totalHorizCount q₂]

/-! ### Exact Motzkin Recurrence, Generating Series, and Catalan-Binomial Sum -/

/-- The number of nonnegative depth-`D` trinomial walks ending at `0` is `Nat.motzkin D`. -/
theorem card_PosWalksAt_zero_eq_motzkin (D : ℕ) : (PosWalksAt D 0).card = Nat.motzkin D := by
  rw [← Fintype.card_coe, Fintype.card_congr (posWalksEquivMotzkinPath D), card_motzkinPath]

/-- Base value `|(PosWalksAt 0 0)| = 1`. -/
@[simp] theorem card_PosWalksAt_zero_zero : (PosWalksAt 0 0).card = 1 := by
  rw [card_PosWalksAt_zero_eq_motzkin, Nat.motzkin_zero]

/-- First-return convolution recurrence for `|(PosWalksAt D 0)|`.
-/
theorem card_PosWalksAt_zero_add_two (n : ℕ) :
    (PosWalksAt (n + 2) 0).card =
      (PosWalksAt (n + 1) 0).card +
        ∑ r ∈ Finset.range (n + 1), (PosWalksAt r 0).card * (PosWalksAt (n - r) 0).card := by
  simp only [card_PosWalksAt_zero_eq_motzkin, Nat.motzkin_add_two]

/-- Direct recurrence on `PosWalksAt D 0` for `D ≥ 1` matching `\label{eq:motzkin-recurrence}`. -/
theorem card_PosWalksAt_zero_of_pos {D : ℕ} (hD : 1 ≤ D) :
    (PosWalksAt D 0).card =
      (PosWalksAt (D - 1) 0).card +
        ∑ r ∈ Finset.range (D - 1), (PosWalksAt r 0).card * (PosWalksAt (D - 2 - r) 0).card := by
  rcases eq_or_lt_of_le hD with rfl | hD2
  · simp [card_PosWalksAt_zero_eq_motzkin]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hD2
    rw [show n + 2 - 1 = n + 1 by omega, card_PosWalksAt_zero_add_two]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun r _ ↦
      congrArg _ (congrArg (fun k ↦ (PosWalksAt k 0).card) (by omega)))

/-- Catalan-binomial closed form for `|(PosWalksAt D 0)|`. -/
theorem card_PosWalksAt_zero_eq_sum_choose_catalan (D : ℕ) :
    (PosWalksAt D 0).card =
      ∑ r ∈ Finset.range (D / 2 + 1), D.choose (2 * r) * catalan r := by
  rw [card_PosWalksAt_zero_eq_motzkin, Nat.motzkin_eq_sum_choose_mul_catalan]

/-- Rational Catalan-binomial sum matching `1/(r+1) * choose (2r) r` in
`\label{eq:motzkin-explicit-count}`. -/
theorem card_PosWalksAt_zero_eq_sum_choose_div_rat (D : ℕ) :
    ((PosWalksAt D 0).card : ℚ) =
      ∑ r ∈ Finset.range (D / 2 + 1),
        (D.choose (2 * r) : ℚ) * ((1 / ((r : ℚ) + 1)) * ((2 * r).choose r : ℚ)) := by
  rw [card_PosWalksAt_zero_eq_sum_choose_catalan, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcat : ((r + 1 : ℕ) : ℚ) * (catalan r : ℚ) = ((2 * r).choose r : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom r
  have hne : ((r : ℚ) + 1) ≠ 0 := by positivity
  rw [Nat.cast_mul]; push_cast at hcat; rw [← hcat]; field_simp [hne]

/-- Ordinary generating function $M(t) = \sum_{D \ge 0} |\mathcal{P}^+_{D,0}| t^D$. -/
noncomputable def motzkinWalkSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun D ↦ ((PosWalksAt D 0).card : R)

/-- Degree-`D` coefficient of `motzkinWalkSeries R`. -/
@[simp] theorem coeff_motzkinWalkSeries (R : Type*) [Semiring R] (D : ℕ) :
    PowerSeries.coeff D (motzkinWalkSeries R) = ((PosWalksAt D 0).card : R) :=
  PowerSeries.coeff_mk D _

/-- `motzkinWalkSeries R` coincides with `PowerSeries.motzkinSeries R`. -/
theorem motzkinWalkSeries_eq_motzkinSeries (R : Type*) [Semiring R] :
    motzkinWalkSeries R = PowerSeries.motzkinSeries R := by
  ext D
  rw [coeff_motzkinWalkSeries, PowerSeries.coeff_motzkinSeries,
    card_PosWalksAt_zero_eq_motzkin]

/-- Functional equation $M(t) = 1 + t M(t) + t^2 M(t)^2$. -/
theorem motzkinWalkSeries_eq (R : Type*) [Semiring R] :
    motzkinWalkSeries R =
      1 + PowerSeries.X * motzkinWalkSeries R + PowerSeries.X ^ 2 * motzkinWalkSeries R ^ 2 := by
  rw [motzkinWalkSeries_eq_motzkinSeries]
  nth_rw 1 [← PowerSeries.motzkinSeries_eq R]; abel

/-- Explicit formal square-root solution $2t^2 M(t) = 1 - t - \sqrt{1 - 2t - 3t^2}$. -/
theorem two_mul_X_sq_mul_motzkinWalkSeries_eq_sub_posSqrt (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    2 * PowerSeries.X ^ 2 * motzkinWalkSeries R =
      1 - PowerSeries.X - PowerSeries.posSqrt (1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2) := by
  rw [motzkinWalkSeries_eq_motzkinSeries, ← PowerSeries.motzkinDiscriminant_def]
  exact PowerSeries.two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt R

/-! ### Horizontal-Step Refinement and Dyck Specialization -/

private theorem quad_series_unique {S : Type*} [Semiring S] {q : S} {F G : PowerSeries S}
    (hF : F = 1 + PowerSeries.C q * PowerSeries.X * F + PowerSeries.X ^ 2 * F ^ 2)
    (hG : G = 1 + PowerSeries.C q * PowerSeries.X * G + PowerSeries.X ^ 2 * G ^ 2) :
    F = G := by
  suffices ∀ n : ℕ, PowerSeries.coeff n F = PowerSeries.coeff n G by ext n; exact this n
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · have h0F := congrArg PowerSeries.constantCoeff hF
      have h0G := congrArg PowerSeries.constantCoeff hG
      simp only [map_add, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X,
        mul_zero, zero_mul, zero_pow two_ne_zero, add_zero] at h0F h0G
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0F, h0G]
    · have h1F := congrArg (PowerSeries.coeff 1) hF
      have h1G := congrArg (PowerSeries.coeff 1) hG
      rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right one_ne_zero, zero_add, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
        ite_eq_right (by omega : ¬ 2 ≤ 1), add_zero] at h1F h1G
      rw [h1F, h1G, ih 0 (by omega)]
    · have hstep : ∀ H : PowerSeries S,
          PowerSeries.coeff (n + 2)
            (1 + PowerSeries.C q * PowerSeries.X * H + PowerSeries.X ^ 2 * H ^ 2) =
          q * PowerSeries.coeff (n + 1) H +
            ∑ k ∈ Finset.range (n + 1),
              PowerSeries.coeff k H * PowerSeries.coeff (n - k) H := fun H ↦ by
        rw [map_add, map_add, PowerSeries.coeff_one,
          ite_eq_right (Nat.add_one_ne_zero (n + 1)), zero_add, mul_assoc,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul,
          sq, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun x y ↦ PowerSeries.coeff x H * PowerSeries.coeff y H)]
      have hF' := congrArg (PowerSeries.coeff (n + 2)) hF
      have hG' := congrArg (PowerSeries.coeff (n + 2)) hG
      rw [hstep F] at hF'; rw [hstep G] at hG'
      rw [hF', hG', ih (n + 1) (by omega)]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [ih k (by omega), ih (n - k) (by omega)]

/-- Horizontal-step refinement generating function
$M(t, q) = \sum_{D \ge 0} t^D \sum_{p \in \mathcal{P}^+_{D,0}} q^{j_0(p)}$. -/
noncomputable def motzkinHorizSeries (R : Type*) [CommSemiring R] :
    PowerSeries (Polynomial R) :=
  PowerSeries.mk fun D ↦ ∑ p ∈ PosWalksAt D 0, (Polynomial.X : Polynomial R) ^ staySteps p

/-- Degree-`D` coefficient of `motzkinHorizSeries R`. -/
@[simp] theorem coeff_motzkinHorizSeries (R : Type*) [CommSemiring R] (D : ℕ) :
    PowerSeries.coeff D (motzkinHorizSeries R) =
      ∑ p ∈ PosWalksAt D 0, (Polynomial.X : Polynomial R) ^ staySteps p :=
  PowerSeries.coeff_mk D _

/-- Bivariate quadratic functional equation $M(t, q) = 1 + q t M(t, q) + t^2 M(t, q)^2$. -/
theorem motzkinHorizSeries_eq (R : Type*) [CommSemiring R] :
    motzkinHorizSeries R =
      1 + PowerSeries.C Polynomial.X * PowerSeries.X * motzkinHorizSeries R +
        PowerSeries.X ^ 2 * motzkinHorizSeries R ^ 2 := by
  have hPos0 : PosWalksAt 0 0 = {TrinomialWalk.ofSteps Fin.elim0} := by
    ext p; rw [Finset.mem_singleton, mem_PosWalksAt]
    constructor
    · rintro ⟨_, _⟩; apply TrinomialWalk.posProj_injective; ext d
      have hd : d = 0 := Fin.ext (by omega)
      rw [hd, TrinomialWalk.posProj_zero, TrinomialWalk.posProj_zero]
    · rintro rfl; refine ⟨by simp, fun d ↦ by
        have hd : d = 0 := Fin.ext (by omega); rw [hd, TrinomialWalk.posProj_zero]⟩
  have hPos1 : PosWalksAt 1 0 = {TrinomialWalk.ofSteps (fun _ ↦ TriStep.stay)} := by
    ext p; rw [Finset.mem_singleton, mem_PosWalksAt]
    constructor
    · rintro ⟨hend, _⟩; apply TrinomialWalk.posProj_injective; ext d
      fin_cases d
      · simp
      · have h1 : p.posProj ⟨1, by omega⟩ = 0 := by
          rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, TrinomialWalk.posProj_last,
            hend]
        change p.posProj ⟨1, by omega⟩ =
          (TrinomialWalk.ofSteps fun _ ↦ TriStep.stay).posProj ⟨1, by omega⟩
        rw [h1, TrinomialWalk.posProj_ofSteps]
        change 0 = TrinomialWalk.stepPrefixSum (fun _ ↦ TriStep.stay) ((0 : Fin 1).1 + 1)
        rw [TrinomialWalk.stepPrefixSum_succ, Fin.val_zero, TrinomialWalk.stepPrefixSum_zero,
          zero_add, TriStep.stay_val]
    · rintro rfl; refine ⟨by simp, fun d ↦ ?_⟩
      fin_cases d
      · change 0 ≤ (TrinomialWalk.ofSteps (D := 1) fun _ ↦ TriStep.stay).posProj 0
        rw [TrinomialWalk.posProj_zero]
      · rw [TrinomialWalk.posProj_ofSteps]
        change 0 ≤ TrinomialWalk.stepPrefixSum (fun _ ↦ TriStep.stay) ((0 : Fin 1).1 + 1)
        rw [TrinomialWalk.stepPrefixSum_succ, Fin.val_zero, TrinomialWalk.stepPrefixSum_zero,
          zero_add, TriStep.stay_val]
  ext D : 1
  rcases D with _ | _ | n
  · have hstay0 : staySteps (TrinomialWalk.ofSteps (D := 0) Fin.elim0) = 0 := by
      simp [staySteps_ofSteps]
    rw [coeff_motzkinHorizSeries, hPos0, Finset.sum_singleton, hstay0, pow_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_add, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X,
      mul_zero, zero_mul, zero_pow two_ne_zero, add_zero]
  · have hstay0 : staySteps (TrinomialWalk.ofSteps (D := 0) Fin.elim0) = 0 := by
      simp [staySteps_ofSteps]
    have hstay1 : staySteps (TrinomialWalk.ofSteps (D := 1) fun _ ↦ TriStep.stay) = 1 := by
      simp [staySteps_ofSteps]
    rw [coeff_motzkinHorizSeries, hPos1, Finset.sum_singleton, hstay1, pow_one,
      map_add, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero 0), zero_add,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ 2 ≤ 0 + 1), add_zero,
      coeff_motzkinHorizSeries, hPos0, Finset.sum_singleton, hstay0, pow_zero, mul_one]
  · rw [coeff_motzkinHorizSeries,
      ← Finset.sum_coe_sort (PosWalksAt (n + 2) 0)
        (fun p ↦ (Polynomial.X : Polynomial R) ^ staySteps p),
      ← (Fintype.sum_equiv (posWalksAtDecompEquiv n).symm
        (fun x ↦ match x with
          | Sum.inl q => (Polynomial.X : Polynomial R) ^ (1 + staySteps q.1)
          | Sum.inr ⟨_, q₁, q₂⟩ =>
              (Polynomial.X : Polynomial R) ^ (staySteps q₁.1 + staySteps q₂.1))
        (fun p ↦ (Polynomial.X : Polynomial R) ^ staySteps p.1)
        (fun x ↦ by
          rcases x with q | ⟨r, q₁, q₂⟩
          · exact congrArg ((Polynomial.X : Polynomial R) ^ ·)
              (posWalksAtDecompEquiv_symm_inl_spec n q).2.symm
          · exact congrArg ((Polynomial.X : Polynomial R) ^ ·)
              (posWalksAtDecompEquiv_symm_inr_spec n r q₁ q₂).2.2.2.2.symm)),
      Fintype.sum_sum_type, Fintype.sum_sigma,
      Fin.sum_univ_eq_sum_range (fun r ↦ ∑ q : { p // p ∈ PosWalksAt r 0 } ×
        { p // p ∈ PosWalksAt (n - r) 0 },
        (Polynomial.X : Polynomial R) ^ (staySteps q.1.1 + staySteps q.2.1))]
    have hl : (∑ q : { p // p ∈ PosWalksAt (n + 1) 0 },
        (Polynomial.X : Polynomial R) ^ (1 + staySteps q.1)) =
        Polynomial.X * ∑ p ∈ PosWalksAt (n + 1) 0, (Polynomial.X : Polynomial R) ^ staySteps p := by
      simp_rw [pow_add, pow_one, ← Finset.mul_sum,
        Finset.sum_coe_sort (PosWalksAt (n + 1) 0)
          (fun p ↦ (Polynomial.X : Polynomial R) ^ staySteps p)]
    have hr : (∑ r ∈ Finset.range (n + 1),
        ∑ q : { p // p ∈ PosWalksAt r 0 } × { p // p ∈ PosWalksAt (n - r) 0 },
          (Polynomial.X : Polynomial R) ^ (staySteps q.1.1 + staySteps q.2.1)) =
        ∑ r ∈ Finset.range (n + 1),
          PowerSeries.coeff r (motzkinHorizSeries R) *
            PowerSeries.coeff (n - r) (motzkinHorizSeries R) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [pow_add, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_coe_sort (PosWalksAt r 0) (fun p ↦ (Polynomial.X : Polynomial R) ^ staySteps p),
        Finset.sum_coe_sort (PosWalksAt (n - r) 0)
          (fun p ↦ (Polynomial.X : Polynomial R) ^ staySteps p),
        coeff_motzkinHorizSeries]
    rw [hl, hr, show n + 1 + 1 = n + 2 from rfl, map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right (Nat.add_one_ne_zero (n + 1)), zero_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_motzkinHorizSeries, PowerSeries.coeff_X_pow_mul, sq,
      PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ PowerSeries.coeff x (motzkinHorizSeries R) *
          PowerSeries.coeff y (motzkinHorizSeries R))]

/-- Explicit `Invertible (2 : Polynomial R)` witness lifted from `[Invertible (2 : R)]`. -/
@[instance_reducible] noncomputable def polyInvertibleTwo (R : Type*) [Semiring R]
    [Invertible (2 : R)] :
    Invertible (2 : Polynomial R) where
  invOf := Polynomial.C ⅟(2 : R)
  invOf_mul_self := by
    rw [show (2 : Polynomial R) = Polynomial.C (2 : R) from (map_ofNat Polynomial.C 2).symm,
      ← map_mul, invOf_mul_self, map_one]
  mul_invOf_self := by
    rw [show (2 : Polynomial R) = Polynomial.C (2 : R) from (map_ofNat Polynomial.C 2).symm,
      ← map_mul, mul_invOf_self, map_one]

/-- Radical formula for the horizontal-step refinement $M(t, q)$ over any commutative ring `R`
in which `2` is invertible. -/
theorem two_mul_X_sq_mul_motzkinHorizSeries_eq_sub_posSqrt (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    2 * PowerSeries.X ^ 2 * motzkinHorizSeries R =
      1 - PowerSeries.C Polynomial.X * PowerSeries.X -
        @PowerSeries.posSqrt (Polynomial R) _ (polyInvertibleTwo R)
          ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ 2 - 4 * PowerSeries.X ^ 2) := by
  have hfe := motzkinHorizSeries_eq R
  have hsq : ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) -
      2 * PowerSeries.X ^ 2 * motzkinHorizSeries R) ^ 2 =
      (1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ 2 - 4 * PowerSeries.X ^ 2 := by
    linear_combination -4 * PowerSeries.X ^ 2 * hfe
  have hpos := @PowerSeries.eq_posSqrt_of_sq_eq (Polynomial R) _ (polyInvertibleTwo R) _ _
    (by simp [PowerSeries.constantCoeff_X]) hsq
  linear_combination -hpos

private theorem mk_rescale_mul_one_sub {S : Type*} [CommRing S] (q : S) :
    (PowerSeries.rescale q (PowerSeries.mk 1 : PowerSeries S)) *
      (1 - PowerSeries.C q * PowerSeries.X) = 1 := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_mk, Pi.one_apply, one_mul,
      map_sub, PowerSeries.coeff_one, ite_eq_left rfl,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
      mul_zero, sub_zero]
  | succ n =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), PowerSeries.coeff_mk, Pi.one_apply, mul_one,
      show (PowerSeries.rescale q (PowerSeries.mk 1 : PowerSeries S)) *
          (PowerSeries.C q * PowerSeries.X) =
          PowerSeries.C q * (PowerSeries.X * PowerSeries.rescale q (PowerSeries.mk 1)) by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_mk, Pi.one_apply, mul_one, ← pow_succ', sub_self]

/-- Explicit binomial-Catalan coefficient formula for $M(t, q)$. -/
theorem coeff_motzkinHorizSeries_eq_sum_choose_catalan (R : Type*) [CommRing R] (D : ℕ) :
    PowerSeries.coeff D (motzkinHorizSeries R) =
      ∑ r ∈ Finset.range (D / 2 + 1),
        (D.choose (2 * r) * catalan r : R) • (Polynomial.X : Polynomial R) ^ (D - 2 * r) := by
  let S := Polynomial R
  let mkQ : PowerSeries S := PowerSeries.rescale (Polynomial.X : S) (PowerSeries.mk 1)
  let C_S : PowerSeries S := PowerSeries.catalanSeries.map (Nat.castRingHom S)
  let u : PowerSeries S := PowerSeries.X * mkQ
  let Ser : PowerSeries S := C_S.subst (u ^ 2)
  let A : PowerSeries S := mkQ * Ser
  have hu2 : PowerSeries.HasSubst (u ^ 2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hCeq : C_S ^ 2 * PowerSeries.X + 1 = C_S := by
    simpa [C_S] using congrArg (PowerSeries.map (Nat.castRingHom S))
      PowerSeries.catalanSeries_sq_mul_X_add_one
  have hSeq : Ser ^ 2 * u ^ 2 + 1 = Ser := by
    have h := congrArg (PowerSeries.substAlgHom hu2) hCeq
    simpa [map_add, map_mul, map_pow, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hu2] using h
  have h1sub : (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * A = Ser := by
    calc (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * A
        = (mkQ * (1 - PowerSeries.C Polynomial.X * PowerSeries.X)) * Ser := by dsimp [A]; ring
      _ = Ser := by rw [mk_rescale_mul_one_sub, one_mul]
  have hAeq : A = 1 + PowerSeries.C Polynomial.X * PowerSeries.X * A +
      PowerSeries.X ^ 2 * A ^ 2 := by
    have hsq : Ser ^ 2 * u ^ 2 = PowerSeries.X ^ 2 * A ^ 2 := by dsimp [A, u]; ring
    rw [hsq, ← h1sub] at hSeq
    linear_combination -hSeq
  have hMA : motzkinHorizSeries R = A := quad_series_unique (motzkinHorizSeries_eq R) hAeq
  have hmul_mkQ : ∀ φ : PowerSeries S, PowerSeries.coeff D (mkQ * φ) =
      ∑ j ∈ Finset.range (D + 1), (Polynomial.X : S) ^ (D - j) * PowerSeries.coeff j φ := by
    intro φ
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ PowerSeries.coeff x mkQ * PowerSeries.coeff y φ)]
    refine Finset.sum_bij (fun k _ ↦ D - k)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨D - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega), by
        rw [Finset.mem_range] at hj; omega⟩)
      (fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    rw [show D - (D - k) = k by omega]
    simp [mkQ, PowerSeries.coeff_rescale]
  have hpow_coeff : ∀ k j : ℕ, D + 1 ≤ k → j ≤ D →
      PowerSeries.coeff j ((u ^ 2) ^ k) = 0 := fun k j hk hj ↦ by
    have hpow : (u ^ 2) ^ k = PowerSeries.X ^ (2 * k) * mkQ ^ (2 * k) := by dsimp [u]; ring
    rw [hpow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hsubst_sum : ∀ j ≤ D, PowerSeries.coeff j Ser =
      ∑ k ∈ Finset.range (D + 1), (catalan k : S) * PowerSeries.coeff j ((u ^ 2) ^ k) :=
    fun j hj ↦ by
      rw [PowerSeries.coeff_subst' hu2 C_S j,
        finsum_eq_sum_of_support_subset (s := Finset.range (D + 1))]
      · refine Finset.sum_congr rfl fun k _ ↦ by simp [C_S]
      · intro k hk; rw [Function.mem_support, ne_eq] at hk
        rw [Finset.coe_range, Set.mem_Iio]; by_contra hge
        exact hk (by rw [hpow_coeff k j (not_lt.mp hge) hj, smul_zero])
  rw [hMA]
  calc PowerSeries.coeff D (mkQ * Ser)
      = ∑ j ∈ Finset.range (D + 1), (Polynomial.X : S) ^ (D - j) * PowerSeries.coeff j Ser :=
          hmul_mkQ Ser
    _ = ∑ j ∈ Finset.range (D + 1), ∑ k ∈ Finset.range (D + 1),
          (catalan k : S) * ((Polynomial.X : S) ^ (D - j) *
            PowerSeries.coeff j ((u ^ 2) ^ k)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hsubst_sum j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range (D + 1), (catalan k : S) *
          PowerSeries.coeff D (mkQ * (u ^ 2) ^ k) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, hmul_mkQ]
    _ = ∑ k ∈ Finset.range (D + 1), (D.choose (2 * k) * catalan k : R) •
          (Polynomial.X : S) ^ (D - 2 * k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hterm : mkQ * (u ^ 2) ^ k =
            PowerSeries.X ^ (2 * k) * PowerSeries.rescale (Polynomial.X : S)
              ((PowerSeries.mk 1 : PowerSeries S) ^ (2 * k + 1)) := by
          dsimp [u, mkQ]; rw [map_pow]; ring
        rw [hterm, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_X_pow_mul']
        split_ifs with h
        · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Nat.add_sub_cancel' h,
            Polynomial.smul_eq_C_mul]
          simp only [map_mul, Polynomial.C_eq_natCast]; ring
        · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
    _ = ∑ r ∈ Finset.range (D / 2 + 1),
          (D.choose (2 * r) * catalan r : R) • (Polynomial.X : S) ^ (D - 2 * r) := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_).symm
        rw [Finset.mem_range, not_lt] at hk
        simp [Nat.choose_eq_zero_of_lt (by omega : D < 2 * k)]

/-- Evaluating `motzkinHorizSeries R` at `q = 1` recovers `motzkinWalkSeries R`. -/
theorem map_eval_one_motzkinHorizSeries (R : Type*) [CommRing R] :
    (motzkinHorizSeries R).map (Polynomial.evalRingHom 1) = motzkinWalkSeries R := by
  ext D; simp [PowerSeries.coeff_map, motzkinWalkSeries]

/-- Evaluating `motzkinHorizSeries R` at `q = 0` gives the Dyck-path generating function counting
even-length Motzkin paths without horizontal steps. -/
theorem map_eval_zero_motzkinHorizSeries (R : Type*) [CommRing R] [Invertible (2 : R)] :
    let F₀ := (motzkinHorizSeries R).map (Polynomial.evalRingHom (0 : R))
    2 * PowerSeries.X ^ 2 * F₀ = 1 - PowerSeries.posSqrt (1 - 4 * PowerSeries.X ^ 2) ∧
      (∀ r : ℕ, PowerSeries.coeff (2 * r) F₀ = (catalan r : R) ∧
        PowerSeries.coeff (2 * r + 1) F₀ = 0) ∧
      (∀ D : ℕ, PowerSeries.coeff D F₀ =
        (((PosWalksAt D 0).filter fun p ↦ staySteps p = 0).card : R)) := by
  intro F₀
  have h2 := congrArg (PowerSeries.map (Polynomial.evalRingHom (0 : R)))
    (two_mul_X_sq_mul_motzkinHorizSeries_eq_sub_posSqrt R)
  have hsqrt :
      (@PowerSeries.posSqrt (Polynomial R) _ (polyInvertibleTwo R)
        ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ 2 - 4 * PowerSeries.X ^ 2)).map
          (Polynomial.evalRingHom (0 : R)) =
      PowerSeries.posSqrt (1 - 4 * PowerSeries.X ^ 2) := by
    rw [@PowerSeries.map_posSqrt (Polynomial R) _ (polyInvertibleTwo R) R _ _
      (Polynomial.evalRingHom (0 : R))]
    congr 1
    rw [map_sub, map_pow, map_sub, map_one, map_mul, PowerSeries.map_C,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero, zero_mul, sub_zero, one_pow,
      map_mul, show (4 : PowerSeries (Polynomial R)) = PowerSeries.C (Polynomial.C (4 : R)) by
        simp [map_ofNat],
      PowerSeries.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C, map_ofNat, map_pow,
      PowerSeries.map_X]
  have heq : 2 * PowerSeries.X ^ 2 * F₀ = 1 - PowerSeries.posSqrt (1 - 4 * PowerSeries.X ^ 2) := by
    simp only [map_sub, map_mul, map_pow, map_one, PowerSeries.map_C, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, map_zero, zero_mul, sub_zero, PowerSeries.map_X, map_ofNat, hsqrt] at h2
    exact h2
  refine ⟨heq, fun r ↦ ⟨?_, ?_⟩, fun D ↦ ?_⟩
  · have hc := congrArg (Polynomial.eval (0 : R))
      (coeff_motzkinHorizSeries_eq_sum_choose_catalan R (2 * r))
    rw [← Polynomial.coe_evalRingHom, ← PowerSeries.coeff_map] at hc
    change PowerSeries.coeff (2 * r) F₀ = _ at hc
    rw [hc, map_sum, Finset.sum_eq_single r (fun k hk hne ↦ by
      rw [Finset.mem_range] at hk
      simp [show 2 * r - 2 * k ≠ 0 by omega])
      (fun hr ↦ absurd (Finset.mem_range.mpr (by omega)) hr)]
    simp
  · have hc := congrArg (Polynomial.eval (0 : R))
      (coeff_motzkinHorizSeries_eq_sum_choose_catalan R (2 * r + 1))
    rw [← Polynomial.coe_evalRingHom, ← PowerSeries.coeff_map] at hc
    change PowerSeries.coeff (2 * r + 1) F₀ = _ at hc
    rw [hc, map_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp [show 2 * r + 1 - 2 * k ≠ 0 by omega]
  · rw [PowerSeries.coeff_map, coeff_motzkinHorizSeries, map_sum, Finset.card_filter,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    by_cases hs : staySteps p = 0 <;> simp [hs]

end Papers.arxiv_2510_02727

end

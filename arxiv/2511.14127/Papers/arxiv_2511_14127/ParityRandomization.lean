module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2511_14127.Defs

import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.ParityRandomizationHelper
import Papers.arxiv_2511_14127.ParityRandomizationSubspace

/-!
# Parity Randomization Theorem and Sparse `𝔽₂`-Parity Representation

This module derives Theorem 4.17 (`parity randomization theorem`, `char.tex:494-499`) from the
subspace re-randomization theorem (`subspace_parity_randomization`), connects it to the output
parity of `d`-local functions, and records the boundary witness for `log₂(1 / δ)`:

- `parity_randomization_theorem`: single-polynomial re-randomization bound with
  `|R| ≤ (log₂(2 / δ)) ^ ((27 * max d 1) ^ d)` for all `δ ∈ (0, 1 / 2)`.
- `hasSparseF2Rep_weight_mod_two` and `weight_mod_two_mem_lowDegree`: the output parity of any
  `d`-local Boolean map is a sparse degree-`d` `𝔽₂`-polynomial with at most `2 ^ d * n` monomials.
- `parity_randomization_log_inv_false`: witness that the literal `log₂(1 / δ) ^ K` bound fails as
  `δ → (1 / 2)⁻` for every fixed exponent `K ≥ 0`, justifying the `log₂(2 / δ)` normalization.
-/

open scoped BigOperators
open Cslib Cslib.BitString Finset

namespace Papers.arxiv_2511_14127

public section

/-- **Theorem 4.17 (`parity randomization theorem`, `char.tex:494-499`, CHHLZ STOC 2020 Thm 3.1)**:
for every degree-`d` polynomial `p : BitString n → ZMod 2` and every `δ ∈ (0, 1 / 2)`, there
exists `R ⊆ Fin n` of size `|R| ≤ (log₂(2 / δ)) ^ ((27 * max d 1) ^ d)` such that with
probability at least `1 - δ` over uniform `x_{Rᶜ}`,
`|Pr_{x_R}[p(x_{Rᶜ}, x_R) = 1] - Pr_x[p(x) = 1]| < δ`. -/
theorem parity_randomization_theorem {n d : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ R : Finset (Fin n),
      (#R : ℝ) ≤ (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d) ∧
      ((Finset.univ.filter fun x : BitString n =>
        δ ≤ |(𝔼 z : BitString n, if p (R.piecewise z x) = 1 then (1 : ℝ) else 0) -
          (𝔼 y : BitString n, if p y = 1 then (1 : ℝ) else 0)|).card : ℝ) /
        (2 : ℝ) ^ n ≤ δ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨∅, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero, pow_zero, pow_one]
      have hL : 2 < Real.logb 2 (2 / δ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
        have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [this, lt_div_iff₀ hδ0]; linarith
      linarith
    · have hconst : ∀ x : BitString n, p x = p 0 := by
        intro x
        have hderiv := derivDir_mem_lowDegree x hp
        simp only [↓reduceIte] at hderiv
        have h0 := congrFun hderiv 0
        simp only [derivDir_apply, zero_add, Pi.zero_apply] at h0
        have : p x + p 0 + p 0 = 0 + p 0 := congrArg (· + p 0) h0
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this
      have hfilt : (Finset.univ.filter fun x : BitString n =>
          δ ≤ |(𝔼 z : BitString n, if p (Finset.piecewise ∅ z x) = 1 then (1 : ℝ) else 0) -
            (𝔼 y : BitString n, if p y = 1 then (1 : ℝ) else 0)|) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_le, hconst, expect_const univ_nonempty, sub_self, abs_zero]
        exact hδ0
      rw [hfilt]
      simp [hδ0.le]
  · have hd1 : 1 ≤ d := by omega
    let V : Submodule (ZMod 2) (BitString n → ZMod 2) := Submodule.span (ZMod 2) {p}
    have hVdeg : V ≤ lowDegree (ZMod 2) (Fin n) d :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp)
    have hVdim : Module.finrank (ZMod 2) V ≤ 1 := by
      by_cases hp0 : p = 0
      · subst hp0
        have hbot : V = ⊥ := by simp [V]
        rw [hbot, finrank_bot]
        exact Nat.zero_le 1
      · exact (finrank_span_singleton hp0).le
    let ε : ℝ := δ ^ 3
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 / 2 := by
      have : δ ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hδ1 hδ0.le (by norm_num)
      linarith
    obtain ⟨R, hRcard, hRdelta⟩ :=
      subspace_parity_randomization d (le_refl 1) V hVdeg hVdim hε0 hε1
    have hdelta_p : deltaS R (charZ2 p) ≤ δ ^ 3 := hRdelta p (Submodule.subset_span rfl)
    refine ⟨R, ?_, ?_⟩
    · have hL : 2 < Real.logb 2 (2 / δ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
        have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [this, lt_div_iff₀ hδ0]; linarith
      have hlog_ε : Real.logb 2 (2 / ε) ≤ (Real.logb 2 (2 / δ)) ^ 3 := by
        have h1 : 2 / ε ≤ (2 / δ) ^ 3 := by
          simp only [ε, div_pow]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have h2 : Real.logb 2 (2 / ε) ≤ 3 * Real.logb 2 (2 / δ) := by
          have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
          rwa [Real.logb_pow] at this
        have h3 : (3 : ℝ) ≤ (Real.logb 2 (2 / δ)) ^ 2 := by nlinarith
        nlinarith
      have h3pow : 3 * (9 * max d 1) ^ d ≤ (27 * max d 1) ^ d := by
        have h1 : 3 ≤ 3 ^ d := by
          calc (3 : ℕ) = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
        calc
          3 * (9 * max d 1) ^ d ≤ 3 ^ d * (9 * max d 1) ^ d := Nat.mul_le_mul_right _ h1
          _ = (3 * (9 * max d 1)) ^ d := (Nat.mul_pow _ _ _).symm
          _ = (27 * max d 1) ^ d := by ring_nf
      calc
        (#R : ℝ) ≤ ((1 : ℕ) * Real.logb 2 (2 / ε)) ^ ((9 * max d 1) ^ d) := hRcard
        _ = (Real.logb 2 (2 / ε)) ^ ((9 * max d 1) ^ d) := by simp
        _ ≤ ((Real.logb 2 (2 / δ)) ^ 3) ^ ((9 * max d 1) ^ d) := by
              refine pow_le_pow_left₀ ?_ hlog_ε _
              refine Real.logb_nonneg (by norm_num) ?_
              rw [one_le_div hε0]; linarith
        _ = (Real.logb 2 (2 / δ)) ^ (3 * (9 * max d 1) ^ d) := by rw [← pow_mul]
        _ ≤ (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d) :=
              pow_le_pow_right₀ (by linarith) h3pow
    · have hind : ∀ z : ZMod 2, (if z = 1 then (1 : ℝ) else 0) = (1 - signZ2 z) * (1 / 2) := by
        intro z
        rcases zmod2_eq_zero_or_one z with rfl | rfl <;> norm_num [signZ2_zero, signZ2_one]
      have hdiff_eq : ∀ x : BitString n,
          (𝔼 z : BitString n, if p (R.piecewise z x) = 1 then (1 : ℝ) else 0) -
            (𝔼 y : BitString n, if p y = 1 then (1 : ℝ) else 0) =
            -(avgOn R (charZ2 p) x - 𝔼 y : BitString n, charZ2 p y) / 2 := by
        intro x
        simp_rw [hind, ← expect_mul, expect_sub_distrib, expect_const univ_nonempty]
        rw [avgOn_eq_expect_piecewise]
        simp only [charZ2_apply]
        ring
      have hfilt_eq :
          (Finset.univ.filter fun x : BitString n =>
            δ ≤ |(𝔼 z : BitString n, if p (R.piecewise z x) = 1 then (1 : ℝ) else 0) -
              (𝔼 y : BitString n, if p y = 1 then (1 : ℝ) else 0)|) =
          (Finset.univ.filter fun x : BitString n =>
            2 * δ ≤ |avgOn R (charZ2 p) x - 𝔼 y : BitString n, charZ2 p y|) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdiff_eq, abs_div, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        constructor <;> intro h <;> linarith
      rw [hfilt_eq]
      have hmarkov := card_filter_avgOn_sub_le_deltaS R (charZ2 p) (c := 2 * δ) (by positivity)
      have h4δ : 0 < (2 * δ) ^ 2 := by positivity
      calc
        (#(Finset.univ.filter fun x : BitString n =>
            2 * δ ≤ |avgOn R (charZ2 p) x - 𝔼 y : BitString n, charZ2 p y|) : ℝ) / (2 : ℝ) ^ n
            ≤ deltaS R (charZ2 p) / (2 * δ) ^ 2 := (le_div_iff₀ h4δ).mpr hmarkov
        _ ≤ δ ^ 3 / (2 * δ) ^ 2 := div_le_div_of_nonneg_right hdelta_p h4δ.le
        _ = δ / 4 := by field_simp [hδ0.ne']; ring
        _ ≤ δ := by linarith

/-! ### Output parity of a `d`-local function as a sparse degree-`d` `𝔽₂`-polynomial -/

/-- Any Boolean function depending only on a set `D` of at most `d` inputs equals a sum of at most
`2 ^ d` monomials of degree at most `d` over `ZMod 2`. -/
private theorem exists_monomialSum_of_depends_on_subset {m d : ℕ} (g : BitString m → Bool)
    (D : Finset (Fin m)) (hD : #D ≤ d)
    (hdep : ∀ x y : BitString m, (∀ j ∈ D, x j = y j) → g x = g y) :
    ∃ 𝓜 : Finset (Finset (Fin m)),
      #𝓜 ≤ 2 ^ d ∧ (∀ M ∈ 𝓜, #M ≤ d) ∧
      (fun x : BitString m => bitVal (ZMod 2) (g x)) = monomialSum (ZMod 2) 𝓜 := by
  classical
  let ind : Finset (Fin m) → BitString m := fun A j => decide (j ∈ A)
  let c : Finset (Fin m) → ZMod 2 := fun M => ∑ A ∈ M.powerset, bitVal (ZMod 2) (g (ind A))
  let 𝓜 : Finset (Finset (Fin m)) := D.powerset.filter (fun M => c M ≠ 0)
  refine ⟨𝓜, ?_, ?_, ?_⟩
  · calc
      #𝓜 ≤ #D.powerset := Finset.card_filter_le _ _
      _ = 2 ^ #D := Finset.card_powerset D
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hD
  · intro M hM
    exact (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1)).trans hD
  · funext x
    let Sx : Finset (Fin m) := D.filter (fun j => x j = true)
    have hgx : g x = g (ind Sx) := hdep x (ind Sx) fun j hj => by
      simp [ind, Sx, hj]
    rw [hgx, monomialSum, Finset.sum_filter]
    have hcoeff : ∀ M ∈ D.powerset,
        (if c M ≠ 0 then monomial (ZMod 2) M x else 0) = c M * monomial (ZMod 2) M x := by
      intro M _
      rcases zmod2_eq_zero_or_one (c M) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [Finset.sum_congr rfl hcoeff]
    have hmon : ∀ M ∈ D.powerset,
        monomial (ZMod 2) M x = if M ⊆ Sx then 1 else 0 := by
      intro M hM
      rw [monomial_apply]
      have hiff : (∀ i ∈ M, x i = true) ↔ M ⊆ Sx := by
        constructor
        · intro h j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hM hj, h j hj⟩
        · intro h j hj
          exact (Finset.mem_filter.mp (h hj)).2
      simp only [hiff]
    have hsum1 : ∑ M ∈ D.powerset, c M * monomial (ZMod 2) M x =
        ∑ M ∈ Sx.powerset, c M := by
      rw [Finset.sum_congr rfl fun M hM => by rw [hmon M hM, mul_ite, mul_one, mul_zero]]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext M
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
    rw [hsum1]
    have hdouble : ∑ M ∈ Sx.powerset, c M =
        ∑ A ∈ Sx.powerset, bitVal (ZMod 2) (g (ind A)) *
          (#(Sx.powerset.filter fun M => A ⊆ M) : ZMod 2) := by
      have hrewrite : ∀ M ∈ Sx.powerset,
          c M = ∑ A ∈ Sx.powerset, if A ⊆ M then bitVal (ZMod 2) (g (ind A)) else 0 := by
        intro M hM
        simp only [c]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext A
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun hAM => ⟨hAM.trans (Finset.mem_powerset.mp hM), hAM⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hdouble, Finset.sum_eq_single Sx]
    · have honly : Sx.powerset.filter (fun M => Sx ⊆ M) = {Sx} := by
        ext M
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩
      rw [honly, Finset.card_singleton, Nat.cast_one, mul_one]
    · intro A hA hne
      have hcard_filt : #(Sx.powerset.filter fun M => A ⊆ M) = 2 ^ #(Sx \ A) := by
        have hbij : #(Sx.powerset.filter fun M => A ⊆ M) = #(Sx \ A).powerset := by
          refine Finset.card_bij (fun M _ => M \ A) ?_ ?_ ?_
          · intro M hM
            rw [Finset.mem_powerset]
            exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1)
              Subset.rfl
          · intro M₁ hM₁ M₂ hM₂ hEq
            have h1 : A ⊆ M₁ := (Finset.mem_filter.mp hM₁).2
            have h2 : A ⊆ M₂ := (Finset.mem_filter.mp hM₂).2
            rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
          · intro B hB
            refine ⟨A ∪ B, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.union_subset (Finset.mem_powerset.mp hA)
                ((Finset.mem_powerset.mp hB).trans Finset.sdiff_subset), Finset.subset_union_left⟩
            · have hdisj : Disjoint B A :=
                Disjoint.mono_left (Finset.mem_powerset.mp hB) disjoint_sdiff_self_left
              rw [Finset.union_sdiff_cancel_left hdisj.symm]
        rw [hbij, Finset.card_powerset]
      have hpos : 1 ≤ #(Sx \ A) := by
        rw [Finset.one_le_card]
        exact Finset.sdiff_nonempty.mpr (fun h => hne (Finset.Subset.antisymm
          (Finset.mem_powerset.mp hA) h))
      have heven : Even (2 ^ #(Sx \ A)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      rw [hcard_filt, ZMod.natCast_eq_zero_iff_even.mpr heven, mul_zero]
    · intro hnot; exact absurd (Finset.mem_powerset_self Sx) hnot

/-- The parity `x ↦ (weight (f x) : ZMod 2)` of a `d`-local map `f : BitString m → BitString n`
has a sparse degree-`d` `𝔽₂`-polynomial representation with at most `2 ^ d * n` monomials. -/
theorem hasSparseF2Rep_weight_mod_two {m n d : ℕ} {f : BitString m → BitString n}
    (hf : IsLocal d f) :
    HasSparseF2Rep (fun x : BitString m => (weight (f x) : ZMod 2)) d (2 ^ d * n) := by
  classical
  have hex : ∀ i : Fin n, ∃ 𝓜 : Finset (Finset (Fin m)),
      #𝓜 ≤ 2 ^ d ∧ (∀ M ∈ 𝓜, #M ≤ d) ∧
      (fun x : BitString m => bitVal (ZMod 2) (f x i)) = monomialSum (ZMod 2) 𝓜 := fun i =>
    exists_monomialSum_of_depends_on_subset (fun x => f x i) (depInputs f i) (hf i)
      (fun _ _ hxy => eq_of_eq_on_depInputs f hxy)
  choose 𝓜 h𝓜card h𝓜deg h𝓜eq using hex
  let allM : Finset (Finset (Fin m)) := Finset.univ.biUnion 𝓜
  let 𝓜tot : Finset (Finset (Fin m)) :=
    allM.filter fun M => Odd #(Finset.univ.filter fun i : Fin n => M ∈ 𝓜 i)
  refine ⟨𝓜tot, ?_, ?_, ?_⟩
  · calc
      #𝓜tot ≤ #allM := Finset.card_filter_le _ _
      _ ≤ ∑ i : Fin n, #(𝓜 i) := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, 2 ^ d := Finset.sum_le_sum fun i _ => h𝓜card i
      _ = 2 ^ d * n := by simp [mul_comm]
  · intro M hM
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hM).1 with ⟨i, _, hi⟩
    exact h𝓜deg i M hi
  · funext x
    have hw : (weight (f x) : ZMod 2) = ∑ i : Fin n, bitVal (ZMod 2) (f x i) := by
      rw [weight_eq_sum_toNat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases f x i <;> simp [bitVal]
    rw [hw]
    have hsum : (∑ i : Fin n, bitVal (ZMod 2) (f x i)) =
        ∑ i : Fin n, ∑ M ∈ 𝓜 i, monomial (ZMod 2) M x :=
      Finset.sum_congr rfl fun i _ => congrFun (h𝓜eq i) x
    rw [hsum]
    have hswap : (∑ i : Fin n, ∑ M ∈ 𝓜 i, monomial (ZMod 2) M x) =
        ∑ M ∈ allM, (#(Finset.univ.filter fun i : Fin n => M ∈ 𝓜 i) : ZMod 2) *
          monomial (ZMod 2) M x := by
      have h1 : ∀ i : Fin n, (∑ M ∈ 𝓜 i, monomial (ZMod 2) M x) =
          ∑ M ∈ allM, if M ∈ 𝓜 i then monomial (ZMod 2) M x else 0 := fun i => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext M
        simp only [Finset.mem_filter, allM, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨⟨i, h⟩, h⟩, fun h => h.2⟩
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, monomialSum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hodd : Odd #(Finset.univ.filter fun i : Fin n => M ∈ 𝓜 i)
    · have h1 : (#(Finset.univ.filter fun i : Fin n => M ∈ 𝓜 i) : ZMod 2) = 1 := by
        rcases hodd with ⟨r, hr⟩
        have h20 : (2 : ZMod 2) = 0 := rfl
        rw [hr]
        push_cast
        rw [h20, zero_mul, zero_add]
      simp [hodd, h1]
    · have hev : Even #(Finset.univ.filter fun i : Fin n => M ∈ 𝓜 i) :=
        Nat.not_odd_iff_even.mp hodd
      simp [hodd, ZMod.natCast_eq_zero_iff_even.mpr hev]

/-- The parity `x ↦ (weight (f x) : ZMod 2)` of a `d`-local map lies in
`lowDegree (ZMod 2) (Fin m) d`. -/
theorem weight_mod_two_mem_lowDegree {m n d : ℕ} {f : BitString m → BitString n}
    (hf : IsLocal d f) :
    (fun x : BitString m => (weight (f x) : ZMod 2)) ∈ lowDegree (ZMod 2) (Fin m) d := by
  obtain ⟨S, _, hSdeg, hSeq⟩ := hasSparseF2Rep_weight_mod_two hf
  rw [hSeq]
  have hsum_eq : monomialSum (ZMod 2) S = ∑ M ∈ S, monomial (ZMod 2) M := by
    funext x; simp [monomialSum]
  rw [hsum_eq]
  exact sum_mem_lowDegree (R := ZMod 2) S fun M hM =>
    monomial_mem_lowDegree (R := ZMod 2) (hSdeg M hM)

/-! ### Source note witness: literal `log₂(1 / δ) ^ K` fails as `δ → (1 / 2)⁻` -/

/-- Witness for `## Formalization Notes` (`char.tex:494-499`): for every fixed exponent `K ≥ 0`,
there exists `δ ∈ (0, 1 / 2)` and a degree-`2` `𝔽₂`-polynomial `p` such that no subset `R` of
size at most `(log₂(1 / δ)) ^ K` satisfies the parity randomization conclusion. The normalized
bound `(log₂(2 / δ)) ^ ((27 * max d 1) ^ d)` in `parity_randomization_theorem` holds uniformly on
all of `(0, 1 / 2)`. -/
theorem parity_randomization_log_inv_false (K : ℕ) :
    ∃ (n : ℕ) (p : BitString n → ZMod 2) (δ : ℝ),
      p ∈ lowDegree (ZMod 2) (Fin n) 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      ∀ R : Finset (Fin n), (#R : ℝ) ≤ (Real.logb 2 (1 / δ)) ^ K →
        δ < ((Finset.univ.filter fun x : BitString n =>
          δ ≤ |(𝔼 z : BitString n, if p (R.piecewise z x) = 1 then (1 : ℝ) else 0) -
            (𝔼 y : BitString n, if p y = 1 then (1 : ℝ) else 0)|).card : ℝ) /
          (2 : ℝ) ^ n := by
  classical
  let t : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have ht_pos : 0 < t := by positivity
  let δ : ℝ := 1 / (2 : ℝ) ^ (1 + t)
  have hδ0 : 0 < δ := by positivity
  have h2t_gt1 : (1 : ℝ) < (2 : ℝ) ^ t := Real.one_lt_rpow (by norm_num) ht_pos
  have h21t_gt2 : (2 : ℝ) < (2 : ℝ) ^ (1 + t) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    linarith
  have hδ1 : δ < 1 / 2 := by
    simp only [δ]
    exact one_div_lt_one_div_of_lt (by norm_num) h21t_gt2
  have hlog_δ : Real.logb 2 (1 / δ) = 1 + t := by
    simp only [δ, one_div_one_div]
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  have hpow_lt2 : (Real.logb 2 (1 / δ)) ^ K < 2 := by
    rw [hlog_δ]
    have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    calc
      (1 + t) ^ K ≤ (Real.exp t) ^ K := pow_le_pow_left₀ (by positivity) h1 K
      _ = Real.exp ((K : ℝ) * t) := by rw [← Real.exp_nat_mul]
      _ < Real.exp (1 / 2) := by
            refine Real.exp_lt_exp.mpr ?_
            simp only [t]
            rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith
      _ < 2 := by
            have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
              rw [← Real.exp_nat_mul]
              norm_num
              linarith [Real.exp_one_lt_d9]
            have hnn := Real.exp_nonneg (1 / 2)
            nlinarith
  have hgap : 0 < 1 / 2 - δ := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / (2 : ℝ) ^ (m + 1) < 1 / 2 - δ := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hgap (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨m, ?_⟩
    rw [one_div_pow] at hm
    calc
      1 / (2 : ℝ) ^ (m + 1) ≤ 1 / (2 : ℝ) ^ m :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
      _ < 1 / 2 - δ := hm
  let p : BitString (2 * m) → ZMod 2 := fun x =>
    ∑ j : Fin m, bitVal (ZMod 2) (x ⟨2 * j.1, by omega⟩) *
      bitVal (ZMod 2) (x ⟨2 * j.1 + 1, by omega⟩)
  have hp_deg : p ∈ lowDegree (ZMod 2) (Fin (2 * m)) 2 := by
    have hfun : p = ∑ j : Fin m,
        monomial (ZMod 2) ({⟨2 * j.1, by omega⟩, ⟨2 * j.1 +
          1, by omega⟩} : Finset (Fin (2 * m))) := by
      funext x
      simp only [p, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * j.1 + 1, by omega⟩ := by
        intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
      simp [monomial, Finset.prod_pair hne]
    rw [hfun]
    refine sum_mem_lowDegree (R := ZMod 2) Finset.univ fun j _ =>
      monomial_mem_lowDegree (R := ZMod 2) ?_
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hbias_p : biasZ2 p = 1 / (2 : ℝ) ^ m := by
    have hfact : ∀ x : BitString (2 * m),
        charZ2 p x = ∏ j : Fin m, signZ2 (bitVal (ZMod 2) (x ⟨2 * j.1, by omega⟩) *
          bitVal (ZMod 2) (x ⟨2 * j.1 + 1, by omega⟩)) := fun x => signZ2_sum _ _
    have hbias_eq : biasZ2 p = 𝔼 x : BitString (2 * m), charZ2 p x :=
      (fourierCoeff_charZ2_empty p).symm.trans (fourierCoeff_empty (charZ2 p))
    rw [hbias_eq]
    simp_rw [hfact]
    let e : (Fin m → Bool × Bool) ≃ BitString (2 * m) :=
      { toFun := fun g i => if i.1 % 2 = 0 then (g ⟨i.1 / 2, by omega⟩).1
          else (g ⟨i.1 / 2, by omega⟩).2
        invFun := fun x j => (x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩)
        left_inv := fun g => by
          funext j
          refine Prod.ext ?_ ?_
          · simp only [Nat.mul_mod_right, ↓reduceIte]
            congr 2; ext; dsimp; omega
          · have hmod1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
            simp only [hmod1, ↓reduceIte]
            congr 2; ext; dsimp; omega
        right_inv := fun x => by
          funext i
          by_cases hmod : i.1 % 2 = 0
          · simp only [hmod, ↓reduceIte]
            congr 1; ext; dsimp; omega
          · simp only [hmod, ↓reduceIte]
            congr 1; ext; dsimp; omega }
    rw [← Fintype.expect_equiv e
      (fun g => ∏ j : Fin m, signZ2 (bitVal (ZMod 2) (g j).1 * bitVal (ZMod 2) (g j).2))
      (fun x => ∏ j : Fin m, signZ2 (bitVal (ZMod 2) (x ⟨2 * j.1, by omega⟩) *
        bitVal (ZMod 2) (x ⟨2 * j.1 + 1, by omega⟩)))
      (fun g => by
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : e g ⟨2 * j.1, by omega⟩ = (g j).1 := by
          simp only [e, Equiv.coe_fn_mk, Nat.mul_mod_right, ↓reduceIte]
          congr 2; ext; dsimp; omega
        have h2 : e g ⟨2 * j.1 + 1, by omega⟩ = (g j).2 := by
          have hmod1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
          simp only [e, Equiv.coe_fn_mk, hmod1, ↓reduceIte]
          congr 2; ext; dsimp; omega
        rw [h1, h2])]
    rw [Fintype.expect_eq_sum_div_card]
    have hsum_prod : (∑ g : Fin m → Bool × Bool,
        ∏ j : Fin m, signZ2 (bitVal (ZMod 2) (g j).1 * bitVal (ZMod 2) (g j).2)) =
        ∏ _j : Fin m, ∑ b : Bool × Bool,
          signZ2 (bitVal (ZMod 2) b.1 * bitVal (ZMod 2) b.2) :=
      (Fintype.prod_sum fun (_j : Fin m) (b : Bool × Bool) =>
        signZ2 (bitVal (ZMod 2) b.1 * bitVal (ZMod 2) b.2)).symm
    have hpair : (∑ b : Bool × Bool,
        signZ2 (bitVal (ZMod 2) b.1 * bitVal (ZMod 2) b.2)) = 2 := by
      simp [Fintype.sum_prod_type, bitVal, signZ2_zero, signZ2_one]
      norm_num
    rw [hsum_prod, hpair, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcard : (Fintype.card (Fin m → Bool × Bool) : ℝ) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
      simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_bool, Nat.reduceMul,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    rw [hcard]
    field_simp
  have hpr_p : (𝔼 y : BitString (2 * m), if p y = 1 then (1 : ℝ) else 0) =
      1 / 2 - 1 / (2 : ℝ) ^ (m + 1) := by
    have hind : ∀ y : BitString (2 * m),
        (if p y = 1 then (1 : ℝ) else 0) = (1 - charZ2 p y) * (1 / 2) := fun y => by
      simp only [charZ2_apply]
      rcases zmod2_eq_zero_or_one (p y) with h0 | h1
      · rw [h0]; norm_num [signZ2_zero, signZ2_one]
      · rw [h1]; norm_num [signZ2_zero, signZ2_one]
    simp_rw [hind, ← expect_mul, expect_sub_distrib, expect_const univ_nonempty]
    have hbias_eq : (𝔼 y : BitString (2 * m), charZ2 p y) = biasZ2 p :=
      (fourierCoeff_empty (charZ2 p)).symm.trans (fourierCoeff_charZ2_empty p)
    rw [hbias_eq, hbias_p, pow_succ]
    ring
  refine ⟨2 * m, p, δ, hp_deg, hδ0, hδ1, fun R hR => ?_⟩
  have hRcard : #R ≤ 1 := by
    have hlt : (#R : ℝ) < (2 : ℕ) := by simpa using hR.trans_lt hpow_lt2
    have hnat : #R < 2 := Nat.cast_lt.mp hlt
    omega
  have hex_good : ∃ good : Finset (BitString (2 * m)),
      (2 : ℝ) ^ (2 * m) / 2 ≤ (#good : ℝ) ∧
      ∀ x ∈ good, ∀ z : BitString (2 * m), p (R.piecewise z x) = p x := by
    by_cases hR0 : R = ∅
    · refine ⟨Finset.univ, ?_, fun x _ z => by
        congr 1; funext i; simp [hR0, Finset.piecewise]⟩
      simp only [Finset.card_univ, Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
      linarith
    · have hcard1 : #R = 1 := by
        have hpos : 0 < #R := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR0)
        omega
      obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard1
      let i₁ : Fin (2 * m) :=
        if hmod : i₀.1 % 2 = 0 then ⟨i₀.1 + 1, by omega⟩ else ⟨i₀.1 - 1, by omega⟩
      have hi₁_ne : i₁ ≠ i₀ := by
        intro hEq
        have hv := congrArg Fin.val hEq
        simp only [i₁] at hv
        split_ifs at hv <;> dsimp at hv <;> omega
      let good : Finset (BitString (2 * m)) :=
        Finset.univ.filter fun x : BitString (2 * m) => x i₁ = false
      refine ⟨good, ?_, ?_⟩
      · have hcard_good : #good = 2 ^ (2 * m - 1) := by
          have hpair : #good + #(Finset.univ.filter fun x : BitString (2 * m) => x i₁ = true) =
              2 ^ (2 * m) := by
            have hdisj : Disjoint good
                (Finset.univ.filter fun x : BitString (2 * m) => x i₁ = true) := by
              rw [Finset.disjoint_left]
              intro x h1 h2
              have a := (Finset.mem_filter.mp h1).2
              have b := (Finset.mem_filter.mp h2).2
              rw [a] at b; exact Bool.false_ne_true b
            have hunion : good ∪
                (Finset.univ.filter fun x : BitString (2 * m) => x i₁ = true) = Finset.univ := by
              ext x; simp only [good, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, iff_true]; cases x i₁ <;> simp
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
              Cslib.BitString.card]
          have heq : #good = #(Finset.univ.filter fun x : BitString (2 * m) => x i₁ = true) := by
            refine Finset.card_bij (fun x _ => Function.update x i₁ true) ?_ ?_ ?_
            · intro x _; simp
            · intro x₁ hx₁ x₂ hx₂ hEq
              funext i
              by_cases hi : i = i₁
              · subst hi
                rw [(Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2]
              · have := congrFun hEq i
                simpa [Function.update_of_ne hi] using this
            · intro y hy
              refine ⟨Function.update y i₁ false, by simp [good], ?_⟩
              funext i
              by_cases hi : i = i₁
              · subst hi; simp [(Finset.mem_filter.mp hy).2]
              · simp [Function.update_of_ne hi]
          have hm1 : 1 ≤ 2 * m := by have := i₀.2; omega
          have hpow : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
            conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
          omega
        have hm1 : 1 ≤ 2 * m := by have := i₀.2; omega
        rw [hcard_good]
        have hpow : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
          conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, Nat.cast_pow, Nat.cast_ofNat]
        linarith
      · intro x hx z
        have hxi₁ : x i₁ = false := (Finset.mem_filter.mp hx).2
        simp only [p]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.1 = i₀.1 / 2
        · by_cases hmod : i₀.1 % 2 = 0
          · have h2j1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) = i₁ := by
              ext; simp only [i₁, hmod, ↓reduceDIte]; omega
            rw [h2j1]
            have hnot : i₁ ∉ ({i₀} : Finset (Fin (2 * m))) := by
              rw [Finset.mem_singleton]; exact hi₁_ne
            simp [Finset.piecewise, hnot, hxi₁, bitVal]
          · have h2j : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) = i₁ := by
              ext; simp only [i₁, hmod, ↓reduceDIte]; omega
            rw [h2j]
            have hnot : i₁ ∉ ({i₀} : Finset (Fin (2 * m))) := by
              rw [Finset.mem_singleton]; exact hi₁_ne
            simp [Finset.piecewise, hnot, hxi₁, bitVal]
        · have hne1 : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ∉ ({i₀} : Finset (Fin (2 * m))) := by
            rw [Finset.mem_singleton]
            intro hEq
            have := congrArg Fin.val hEq
            dsimp at this; omega
          have hne2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ∉ ({i₀} : Finset (Fin (2 * m))) := by
            rw [Finset.mem_singleton]
            intro hEq
            have := congrArg Fin.val hEq
            dsimp at this; omega
          simp [Finset.piecewise, hne1, hne2]
  obtain ⟨good, hgood_card, hgood_const⟩ := hex_good
  have hsub : good ⊆ Finset.univ.filter fun x : BitString (2 * m) =>
      δ ≤ |(𝔼 z : BitString (2 * m), if p (R.piecewise z x) = 1 then (1 : ℝ) else 0) -
        (𝔼 y : BitString (2 * m), if p y = 1 then (1 : ℝ) else 0)| := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [hgood_const x hx, expect_const univ_nonempty, hpr_p]
    rcases zmod2_eq_zero_or_one (p x) with h0 | h1
    · rw [h0]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp only [h01, ↓reduceIte, zero_sub, abs_neg]
      rw [abs_of_pos (by linarith)]
      linarith
    · rw [h1]
      simp only [↓reduceIte]
      have hge : 1 / 2 ≤ 1 - (1 / 2 - 1 / (2 : ℝ) ^ (m + 1)) := by
        have : (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 1) := by positivity
        linarith
      rw [abs_of_pos (by linarith)]
      linarith
  have hcard_le : (#good : ℝ) ≤ (#(Finset.univ.filter fun x : BitString (2 * m) =>
      δ ≤ |(𝔼 z : BitString (2 * m), if p (R.piecewise z x) = 1 then (1 : ℝ) else 0) -
        (𝔼 y : BitString (2 * m), if p y = 1 then (1 : ℝ) else 0)|) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    δ < 1 / 2 := hδ1
    _ = ((2 : ℝ) ^ (2 * m) / 2) / (2 : ℝ) ^ (2 * m) := by field_simp
    _ ≤ (#good : ℝ) / (2 : ℝ) ^ (2 * m) :=
          div_le_div_of_nonneg_right hgood_card (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_right hcard_le (by positivity)

end

end Papers.arxiv_2511_14127

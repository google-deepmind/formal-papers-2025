module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthon, Joost-Pieter Katoen, Zihan
   Zhou, "A Direct Reduction from Stochastic Parity Games to Simple Stochastic Games",
   arXiv:2506.06223, https://arxiv.org/abs/2506.06223. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06223.Determinacy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Direct Polynomial Reduction from Stochastic Parity Games to Simple Stochastic Games

This module formalizes Section 4 ("Reducing SPGs to SSGs") of Berthon, Katoen, and Zhou
(`arXiv:2506.06223`):

1. **Lemma `lm:epsilon`** (`epsilon_lower_bound`): for any finite stochastic arena `G` whose random
   transition probabilities are rationals with denominators bounded by `M`, any two distinct
   pure-memoryless parity winning probabilities differ by strictly more than
   `ε = 1 / ((n!)^2 * M^(2 * n^2))`.
2. **Theorem `th:reduction`** (`direct_reduction_eve`, `direct_reduction_adam`,
   `direct_reduction_values`): when the gadget probabilities satisfy
   `crossPath > (4 - ε) / 4`, `winEven ≥ 4 / (4 + ε)`, and `winOdd ≤ 1 - 4 / (4 + ε)`, every
   optimal pure memoryless strategy of Eve (resp. Adam) in the gadget SSG `(G̃, Reach(v_win))` is
   optimal in the original SPG `(G, PA(p))`, and the game values are tightly coupled.
3. **Lemma `lm:ar-alpha`** (`arrange_alpha_crosspath`, `arrange_alpha_wineven`): sufficient
   thresholds on `α_0` and `α_{k+1} / α_k` ensuring the conditions of Theorem `th:reduction`.
4. **Theorem `th:size`** (`priority_compression`, `polynomial_size_reduction`):
   priority compression to `{0, ..., 2 |V| - 1}` and explicit geometric valuation `α_k = B^{-(k+1)}`
   satisfying Theorem `th:reduction` whose gadget SSG has binary encoding size `O(n^5 log M)`.
5. **Running-example non-vacuity witness** (`runningExampleArena`, `running_example_witness`):
   unconditional instantiation of the 6-vertex running example from Figures 2–3 (`main.tex:566–652`)
   discharging all hypotheses of Lemma `lm:epsilon`, Theorem `th:reduction`, Lemma `lm:ar-alpha`,
   and Theorem `th:size`.

## Main definitions

* `HasRationalTransitions`: rational transition probabilities with denominators bounded by `M`.
* `epsilonBound`: `1 / ((n!)^2 * M^(2 * n^2))`.
* `natBitLen`, `gadgetBinarySize`: binary encoding size of the constructed gadget SSG.
* `runningExampleArena`: the 6-vertex stochastic arena of Figures 2–3.

## Main results

* `epsilon_lower_bound`: Lemma `lm:epsilon`.
* `direct_reduction_eve`, `direct_reduction_adam`, `direct_reduction_values`: Theorem
  `th:reduction`.
* `arrange_alpha_crosspath`, `arrange_alpha_wineven`: Lemma `lm:ar-alpha`.
* `priority_compression`, `polynomial_size_reduction`: Theorem `th:size`.
* `running_example_witness`: joint non-vacuity witness on `runningExampleArena`.
-/

namespace Papers.arxiv_2506_06223

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

public section

section RationalTransitions

/-- Random transition probabilities of `G` are rational numbers `a / b` with `1 ≤ b ≤ M` and
`a ≤ b` (`main.tex:1016`). -/
def HasRationalTransitions {V : Type*} (G : StochasticArena V) (M : ℕ) : Prop :=
  ∀ u w : V, G.owner u = Owner.rand →
    ∃ a b : ℕ, 1 ≤ b ∧ b ≤ M ∧ a ≤ b ∧ randProb G u w = (a : ℝ) / (b : ℝ)

/-- Every positive random transition probability is at least `1 / M`, hence `1 / M ≤ δ_min`. -/
theorem inv_le_deltaMin_of_rational {V : Type*} [Fintype V] (G : StochasticArena V) {M : ℕ}
    (hM : 1 ≤ M) (hrat : HasRationalTransitions G M) :
    (1 : ℝ) / (M : ℝ) ≤ deltaMin G := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have h1leM : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  refine le_deltaMin G ((div_le_one hMpos).mpr h1leM) fun u w hu hpos => ?_
  obtain ⟨a, b, hb1, hbM, _, hEq⟩ := hrat u w hu
  rw [hEq] at hpos ⊢
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hb1)
  have ha_pos : 0 < a := by
    by_contra ha0
    have ha_eq : a = 0 := Nat.eq_zero_of_not_pos ha0
    rw [ha_eq] at hpos
    simp at hpos
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
  have hbM' : (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast hbM
  rw [div_le_div_iff₀ hMpos hbpos]
  nlinarith

/-- The gap bound `ε = 1 / ((n!)^2 * M^(2 * n^2))` of Lemma `lm:epsilon` (`main.tex:1022`). -/
noncomputable def epsilonBound (n M : ℕ) : ℝ :=
  1 / (((n.factorial : ℝ) ^ 2) * (M : ℝ) ^ (2 * n ^ 2))

theorem epsilonBound_eq (n M : ℕ) :
    epsilonBound n M = 1 / (((n.factorial : ℝ) ^ 2) * (M : ℝ) ^ (2 * n ^ 2)) := by
  rfl

theorem epsilonBound_pos (n : ℕ) {M : ℕ} (hM : 1 ≤ M) : 0 < epsilonBound n M := by
  rw [epsilonBound_eq]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  positivity

end RationalTransitions

section EpsilonLowerBound

private theorem int_det_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {K : ℤ} (hA : ∀ i j, |A i j| ≤ K) :
    |A.det| ≤ ((Fintype.card ι).factorial : ℤ) * K ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  have htri : |∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i| ≤
      ∑ σ : Equiv.Perm ι, |Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ σ : Equiv.Perm ι,
      |Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i| ≤ K ^ Fintype.card ι := by
    intro σ
    have hsign : |Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i| = |∏ i : ι, A (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hsign, Finset.abs_prod]
    calc ∏ i : ι, |A (σ i) i|
        ≤ ∏ _i : ι, K := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hA (σ i) i)
      _ = K ^ Fintype.card ι := by simp
  calc |∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm ι, |Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i| := htri
    _ ≤ ∑ _σ : Equiv.Perm ι, K ^ Fintype.card ι := Finset.sum_le_sum fun σ _ => hterm σ
    _ = ((Fintype.card ι).factorial : ℤ) * K ^ Fintype.card ι := by
        simp [Fintype.card_perm]

/-- Every pure-memoryless parity winning probability in a rational arena `G` (with `|V| ≥ 2` and
denominators `≤ M`) is a rational number `num / den` with `0 < den < n! * M^(n^2)`. -/
private theorem parity_winProb_rational {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    {M : ℕ} (hM : 1 ≤ M) (hrat : HasRationalTransitions G M)
    (hn2 : 2 ≤ Fintype.card V)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V) :
    ∃ num den : ℤ, 0 < den ∧
      (den : ℝ) < ((Fintype.card V).factorial : ℝ) * (M : ℝ) ^ (Fintype.card V ^ 2) ∧
      winProb G σ.toStrategy γ.toStrategy (parityObjective G p) v = (num : ℝ) / (den : ℝ) := by
  classical
  let P := inducedMC G σ γ
  let T := evenBSCCUnion P p
  let n := Fintype.card V
  have h1_lt_bound : (1 : ℝ) < (n.factorial : ℝ) * (M : ℝ) ^ (n ^ 2) := by
    have hfac2 : 2 ≤ n.factorial := by
      have : 2 = (2 : ℕ).factorial := rfl
      rw [this]
      exact Nat.factorial_le hn2
    have hfac2' : (2 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast hfac2
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hpow1 : (1 : ℝ) ≤ (M : ℝ) ^ (n ^ 2) := one_le_pow₀ hM1
    nlinarith
  rw [winProb_parityObjective_pureMemoryless G σ γ p v]
  by_cases hvT : v ∈ T
  · refine ⟨1, 1, by norm_num, by simpa using h1_lt_bound, ?_⟩
    rw [reachProb_eq_one_of_mem P hvT]; norm_num
  · by_cases hvPre : v ∈ preStar P T
    · have hvQ : v ∈ reachState P T := (mem_reachState_iff P T v).mpr ⟨hvPre, hvT⟩
      let S := ↥(reachState P T)
      let s := Fintype.card S
      -- `s ≤ n - 1` because `v ∈ preStar P T` implies `T` is nonempty and disjoint from `S`.
      have hs_lt : s < n := by
        obtain ⟨t, htT, _⟩ := (mem_preStar_iff P T v).mp hvPre
        have ht_not : t ∉ reachState P T := fun h => ((mem_reachState_iff P T t).mp h).2 htT
        have hlt : (reachState P T).card < (Finset.univ : Finset V).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun h => ht_not (h ▸ Finset.mem_univ t)⟩)
        simpa [S, s, n, Fintype.card_coe] using hlt
      -- Rational representation of every entry `transProb P u w`.
      have htrans_rat : ∀ u w : V,
          ∃ a b : ℕ, 1 ≤ b ∧ b ≤ M ∧ a ≤ b ∧ transProb P u w = (a : ℝ) / (b : ℝ) := by
        intro u w
        cases ho : G.owner u with
        | eve =>
          rw [transProb_inducedMC_eve G σ γ ho w]
          split_ifs
          · exact ⟨1, 1, le_rfl, hM, le_rfl, by norm_num⟩
          · exact ⟨0, 1, le_rfl, hM, Nat.zero_le 1, by norm_num⟩
        | adam =>
          rw [transProb_inducedMC_adam G σ γ ho w]
          split_ifs
          · exact ⟨1, 1, le_rfl, hM, le_rfl, by norm_num⟩
          · exact ⟨0, 1, le_rfl, hM, Nat.zero_le 1, by norm_num⟩
        | rand =>
          rw [transProb_inducedMC_rand G σ γ ho w]
          exact hrat u w ho
      choose aFn bFn hb1 hbM hab hEq using htrans_rat
      -- Row clearing factor `D u = ∏ w, bFn u w ≤ M^n`.
      let D : V → ℕ := fun u => ∏ w : V, bFn u w
      have hD_pos : ∀ u : V, 1 ≤ D u := fun u =>
        Finset.one_le_prod fun w _ => hb1 u w
      have hD_le : ∀ u : V, D u ≤ M ^ n := fun u => by
        calc D u = ∏ w : V, bFn u w := rfl
          _ ≤ ∏ _w : V, M := Finset.prod_le_prod fun w _ => hbM u w
          _ = M ^ n := by simp [n]
      let eInt : V → V → ℕ := fun u w => (∏ z ∈ Finset.univ.erase w, bFn u z) * aFn u w
      have heInt_le : ∀ u w : V, eInt u w ≤ D u := fun u w => by
        have hsplit : D u = (∏ z ∈ Finset.univ.erase w, bFn u z) * bFn u w := by
          dsimp only [D]
          rw [← Finset.mul_prod_erase Finset.univ (bFn u) (Finset.mem_univ w), mul_comm]
        rw [hsplit]
        exact Nat.mul_le_mul_left _ (hab u w)
      have heInt_cast : ∀ u w : V, (eInt u w : ℝ) = (D u : ℝ) * transProb P u w := fun u w => by
        rw [hEq u w]
        have hbne : (bFn u w : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hb1 u w)))
        have hsplit : (D u : ℝ) = (∏ z ∈ Finset.univ.erase w, (bFn u z : ℝ)) * (bFn u w : ℝ) := by
          have hnat : D u = (∏ z ∈ Finset.univ.erase w, bFn u z) * bFn u w := by
            dsimp only [D]
            rw [← Finset.mul_prod_erase Finset.univ (bFn u) (Finset.mem_univ w), mul_comm]
          exact_mod_cast hnat
        dsimp only [eInt]
        push_cast
        rw [hsplit]
        field_simp [hbne]
      -- Cleared integer matrix `Q_int` and integer RHS `b_int`.
      let Q_int : Matrix S S ℤ := fun i j =>
        (if i = j then (D i.1 : ℤ) else 0) - (eInt i.1 j.1 : ℤ)
      let b_int : S → ℤ := fun i => ∑ w : V, if w ∈ T then (eInt i.1 w : ℤ) else 0
      have hQ_bound : ∀ i j : S, |Q_int i j| ≤ (M ^ n : ℤ) := by
        intro i j
        have hDM : (D i.1 : ℤ) ≤ (M ^ n : ℤ) := by exact_mod_cast hD_le i.1
        have heD : (eInt i.1 j.1 : ℤ) ≤ (D i.1 : ℤ) := by exact_mod_cast heInt_le i.1 j.1
        dsimp only [Q_int]
        split_ifs
        · rw [abs_of_nonneg (by omega)]
          omega
        · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
          omega
      have hb_bound : ∀ i : S, |b_int i| ≤ (M ^ n : ℤ) := by
        intro i
        have hnn : 0 ≤ b_int i := Finset.sum_nonneg fun w _ => by
          split_ifs
          · exact Int.natCast_nonneg _
          · exact le_rfl
        have hle_D : (b_int i : ℝ) ≤ (D i.1 : ℝ) := by
          have hcast : (b_int i : ℝ) = (D i.1 : ℝ) * transProbSet P i.1 T := by
            rw [transProbSet_eq_sum, Finset.mul_sum]
            dsimp only [b_int]
            push_cast
            refine Finset.sum_congr rfl fun w _ => ?_
            split_ifs
            · exact heInt_cast i.1 w
            · simp
          rw [hcast]
          have ht1 : transProbSet P i.1 T ≤ 1 := by
            rw [transProbSet_eq_sum, ← sum_transProb_eq_one P i.1]
            refine Finset.sum_le_sum fun w _ => ?_
            split_ifs
            · exact le_rfl
            · exact transProb_nonneg P i.1 w
          nlinarith [show (0 : ℝ) ≤ (D i.1 : ℝ) by positivity]
        have hle_Di : b_int i ≤ (D i.1 : ℤ) := by exact_mod_cast hle_D
        have hDM : (D i.1 : ℤ) ≤ (M ^ n : ℤ) := by exact_mod_cast hD_le i.1
        rw [abs_of_nonneg hnn]
        omega
      -- Cast matrix equation `Q_R *ᵥ x = b_R`.
      let Q_R : Matrix S S ℝ := Q_int.map (Int.cast : ℤ → ℝ)
      let b_R : S → ℝ := fun i => (b_int i : ℝ)
      let diagD : Matrix S S ℝ := Matrix.diagonal fun i => (D i.1 : ℝ)
      have hQ_eq : Q_R = diagD * (1 - reachMatrix P T) := by
        ext i j
        simp only [Q_R, Q_int, diagD, Matrix.diagonal_mul, Matrix.sub_apply,
          Matrix.one_apply, reachMatrix_apply]
        change (((if i = j then (D i.1 : ℤ) else 0) - (eInt i.1 j.1 : ℤ) : ℤ) : ℝ) = _
        push_cast
        rw [heInt_cast i.1 j.1]
        split_ifs <;> ring
      have hb_eq : b_R = diagD *ᵥ reachTargetVec P T := by
        ext i
        simp only [b_R, b_int, diagD, Matrix.mulVec_diagonal, reachTargetVec_apply,
          transProbSet_eq_sum, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs
        · exact heInt_cast i.1 w
        · simp
      let xVec : S → ℝ := fun i => reachProb P T i.1
      have hsol : (1 - reachMatrix P T) *ᵥ xVec = reachTargetVec P T := by
        have hx_eq := (reachability_unique_solution P T).2
        ext i
        have hi := congrFun hx_eq i
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        simp only [Pi.add_apply] at hi
        linarith
      have hQsol : Q_R *ᵥ xVec = b_R := by
        rw [hQ_eq, hb_eq, ← Matrix.mulVec_mulVec, hsol]
      -- Nonzero determinant `Q_int.det ≠ 0`.
      have hQdet_R : Q_R.det ≠ 0 := by
        rw [hQ_eq, Matrix.det_mul, Matrix.det_diagonal]
        refine mul_ne_zero ?_ (det_one_sub_reachMatrix_ne_zero P T)
        refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        exact_mod_cast (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hD_pos i.1)))
      have hQdet_cast : Q_R.det = (Q_int.det : ℝ) := by
        dsimp only [Q_R]
        exact ((Int.castRingHom ℝ).map_det Q_int).symm
      have hQdet_ne : Q_int.det ≠ 0 := by
        intro h0
        rw [hQdet_cast, h0, Int.cast_zero] at hQdet_R
        exact hQdet_R rfl
      -- Cramer's rule at `vIdx := ⟨v, hvQ⟩`.
      let vIdx : S := ⟨v, hvQ⟩
      have hcramer : (Q_int.det : ℝ) * xVec vIdx = ((Q_int.updateCol vIdx b_int).det : ℝ) := by
        have h1 : Q_R.adjugate *ᵥ b_R = Q_R.det • xVec := by
          rw [← hQsol, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
            Matrix.one_mulVec]
        have h2 := congrFun h1 vIdx
        rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply] at h2
        simp only [Pi.smul_apply, smul_eq_mul] at h2
        have hupd : (Q_R.updateCol vIdx b_R) =
            (Q_int.updateCol vIdx b_int).map (Int.cast : ℤ → ℝ) := by
          ext i j
          by_cases hj : j = vIdx
          · subst hj; simp [Q_R, b_R]
          · simp [Q_R, hj]
        have hdet_upd : ((Q_int.updateCol vIdx b_int).map (Int.cast : ℤ → ℝ)).det =
            ((Q_int.updateCol vIdx b_int).det : ℝ) :=
          ((Int.castRingHom ℝ).map_det (Q_int.updateCol vIdx b_int)).symm
        rw [hupd, hdet_upd, hQdet_cast] at h2
        exact h2.symm
      -- Determinant bound `|Q_int.det| < n! * M^(n^2)`.
      have hdet_le : |Q_int.det| ≤ (s.factorial : ℤ) * ((M ^ n : ℤ) ^ s) :=
        int_det_abs_le Q_int hQ_bound
      have hdet_lt : ((|Q_int.det| : ℤ) : ℝ) < (n.factorial : ℝ) * (M : ℝ) ^ (n ^ 2) := by
        have hdet_R : ((|Q_int.det| : ℤ) : ℝ) ≤ (s.factorial : ℝ) * ((M : ℝ) ^ n) ^ s := by
          exact_mod_cast hdet_le
        have hs_fac_lt : (s.factorial : ℝ) < (n.factorial : ℝ) := by
          have hnat : s.factorial < n.factorial := by
            have hs1 : s ≤ n - 1 := Nat.le_sub_one_of_lt hs_lt
            have hle1 : s.factorial ≤ (n - 1).factorial := Nat.factorial_le hs1
            have hn_eq : n.factorial = n * (n - 1).factorial := by
              cases hn : n with
              | zero => omega
              | succ m => simp [Nat.factorial_succ]
            have hpos : 0 < (n - 1).factorial := Nat.factorial_pos (n - 1)
            nlinarith
          exact_mod_cast hnat
        have hpow_le : ((M : ℝ) ^ n) ^ s ≤ (M : ℝ) ^ (n ^ 2) := by
          rw [← pow_mul]
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          have hexp : n * s ≤ n ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul_left n (le_of_lt hs_lt)
          exact pow_le_pow_right₀ hM1 hexp
        have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ (n ^ 2) := by
          have hMpos : (0 : ℝ) < (M : ℝ) := by
            exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
          positivity
        have hfac_nn : (0 : ℝ) ≤ (s.factorial : ℝ) := Nat.cast_nonneg _
        calc ((|Q_int.det| : ℤ) : ℝ)
            ≤ (s.factorial : ℝ) * ((M : ℝ) ^ n) ^ s := hdet_R
          _ ≤ (s.factorial : ℝ) * (M : ℝ) ^ (n ^ 2) :=
              mul_le_mul_of_nonneg_left hpow_le hfac_nn
          _ < (n.factorial : ℝ) * (M : ℝ) ^ (n ^ 2) :=
              mul_lt_mul_of_pos_right hs_fac_lt hMpow_pos
      rcases lt_or_gt_of_ne hQdet_ne with hneg | hpos
      · refine ⟨-(Q_int.updateCol vIdx b_int).det, -Q_int.det, by omega, ?_, ?_⟩
        · have habs : |Q_int.det| = -Q_int.det := abs_of_neg hneg
          rw [← habs]; exact hdet_lt
        · have hne : (Q_int.det : ℝ) ≠ 0 := by exact_mod_cast hQdet_ne
          have hx : xVec vIdx = ((Q_int.updateCol vIdx b_int).det : ℝ) / (Q_int.det : ℝ) :=
            eq_div_of_mul_eq hne (by linarith [hcramer])
          rw [Int.cast_neg, Int.cast_neg, neg_div_neg_eq]
          exact hx
      · refine ⟨(Q_int.updateCol vIdx b_int).det, Q_int.det, hpos, ?_, ?_⟩
        · have habs : |Q_int.det| = Q_int.det := abs_of_pos hpos
          rw [← habs]; exact hdet_lt
        · have hne : (Q_int.det : ℝ) ≠ 0 := by exact_mod_cast hQdet_ne
          exact eq_div_of_mul_eq hne (by linarith [hcramer])
    · refine ⟨0, 1, by norm_num, by simpa using h1_lt_bound, ?_⟩
      rw [reachProb_eq_zero_of_notMem_preStar P hvPre]; norm_num

/-- **Lemma `lm:epsilon` (`main.tex:1017–1024`)**:
In a finite stochastic arena `G` whose random transitions are rationals with denominators at most
`M ≥ 1`, any two pure memoryless strategy pairs `(σ, γ)` and `(σ', γ')` that yield different parity
winning probabilities from `v` differ by strictly more than `1 / ((n!)^2 * M^(2 * n^2))`. -/
theorem epsilon_lower_bound {V : Type*} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : StochasticArena V) (p : V → ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hrat : HasRationalTransitions G M)
    (σ σ' : PureMemorylessEve G) (γ γ' : PureMemorylessAdam G) (v : V)
    (hne : winProb G σ.toStrategy γ.toStrategy (parityObjective G p) v ≠
      winProb G σ'.toStrategy γ'.toStrategy (parityObjective G p) v) :
    epsilonBound (Fintype.card V) M <
      |winProb G σ.toStrategy γ.toStrategy (parityObjective G p) v -
        winProb G σ'.toStrategy γ'.toStrategy (parityObjective G p) v| := by
  have hn2 : 2 ≤ Fintype.card V := by
    by_contra hlt
    have hle1 : Fintype.card V ≤ 1 := by omega
    have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
    have hσ : σ = σ' := by
      cases σ; cases σ'; congr; funext u _; exact Subsingleton.elim _ _
    have hγ : γ = γ' := by
      cases γ; cases γ'; congr; funext u _; exact Subsingleton.elim _ _
    exact hne (by rw [hσ, hγ])
  obtain ⟨num₁, den₁, hd₁_pos, hd₁_lt, hp₁⟩ := parity_winProb_rational G p hM hrat hn2 σ γ v
  obtain ⟨num₂, den₂, hd₂_pos, hd₂_lt, hp₂⟩ := parity_winProb_rational G p hM hrat hn2 σ' γ' v
  rw [hp₁, hp₂] at hne ⊢
  have hd₁_R : (0 : ℝ) < (den₁ : ℝ) := by exact_mod_cast hd₁_pos
  have hd₂_R : (0 : ℝ) < (den₂ : ℝ) := by exact_mod_cast hd₂_pos
  have hprod_pos : (0 : ℝ) < (den₁ : ℝ) * (den₂ : ℝ) := mul_pos hd₁_R hd₂_R
  have hdiff_ne : num₁ * den₂ - num₂ * den₁ ≠ 0 := by
    intro h0
    apply hne
    rw [div_eq_div_iff (ne_of_gt hd₁_R) (ne_of_gt hd₂_R)]
    have : (num₁ * den₂ - num₂ * den₁ : ℝ) = 0 := by exact_mod_cast h0
    linarith
  have hdiff_ge1 : (1 : ℝ) ≤ |(num₁ * den₂ - num₂ * den₁ : ℝ)| := by
    have hint : (1 : ℤ) ≤ |num₁ * den₂ - num₂ * den₁| := Int.one_le_abs hdiff_ne
    exact_mod_cast hint
  have hsub : |(num₁ : ℝ) / (den₁ : ℝ) - (num₂ : ℝ) / (den₂ : ℝ)| =
      |(num₁ * den₂ - num₂ * den₁ : ℝ)| / ((den₁ : ℝ) * (den₂ : ℝ)) := by
    rw [div_sub_div _ _ (ne_of_gt hd₁_R) (ne_of_gt hd₂_R), abs_div, abs_of_pos hprod_pos]
    congr 1; ring_nf
  rw [hsub, epsilonBound_eq]
  have hB : ((Fintype.card V).factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * Fintype.card V ^ 2) =
      (((Fintype.card V).factorial : ℝ) * (M : ℝ) ^ (Fintype.card V ^ 2)) *
      (((Fintype.card V).factorial : ℝ) * (M : ℝ) ^ (Fintype.card V ^ 2)) := by
    rw [two_mul, pow_add]; ring
  rw [hB]
  have hprod_lt : (den₁ : ℝ) * (den₂ : ℝ) <
      (((Fintype.card V).factorial : ℝ) * (M : ℝ) ^ (Fintype.card V ^ 2)) *
      (((Fintype.card V).factorial : ℝ) * (M : ℝ) ^ (Fintype.card V ^ 2)) :=
    mul_lt_mul'' hd₁_lt hd₂_lt (le_of_lt hd₁_R) (le_of_lt hd₂_R)
  have h1 : (1 : ℝ) / ((((Fintype.card V).factorial : ℝ) * (M : ℝ) ^ (Fintype.card V ^ 2)) *
      (((Fintype.card V).factorial : ℝ) * (M : ℝ) ^ (Fintype.card V ^ 2))) <
      1 / ((den₁ : ℝ) * (den₂ : ℝ)) :=
    one_div_lt_one_div_of_lt hprod_pos hprod_lt
  have h2 : 1 / ((den₁ : ℝ) * (den₂ : ℝ)) ≤
      |(num₁ * den₂ - num₂ * den₁ : ℝ)| / ((den₁ : ℝ) * (den₂ : ℝ)) :=
    div_le_div_of_nonneg_right hdiff_ge1 (le_of_lt hprod_pos)
  exact lt_of_lt_of_le h1 h2

end EpsilonLowerBound

section DirectReduction

/-- **Core saddle-point transfer for Theorem `th:reduction`**: under the hypotheses of Theorem
`th:reduction`, any pair `(σ̃, γ̃)` of optimal pure memoryless strategies in the gadget SSG pulls
back to a uniform saddle point `(σ, γ)` over all general strategies in the original SPG. -/
private theorem direct_reduction_saddle {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    {M : ℕ} (hM : 1 ≤ M) (hrat : HasRationalTransitions G M)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1)
    (hcross : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V),
      (4 - epsilonBound (Fintype.card V) M) / 4 <
        reachProb (gadgetMC G p α hα0 hα1 σ γ) (pBSCC (bsccUnion (inducedMC G σ γ))) (.bar v))
    (heven : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G),
      ∀ w ∈ pBSCC (evenBSCCUnion (inducedMC G σ γ) p),
        4 / (4 + epsilonBound (Fintype.card V) M) ≤
          reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w)
    (hodd : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G),
      ∀ w ∈ pBSCC (oddBSCCUnion (inducedMC G σ γ) p),
        reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w ≤
          1 - 4 / (4 + epsilonBound (Fintype.card V) M))
    (σt : PureMemorylessEve (gadgetArena G p α hα0 hα1))
    (γt : PureMemorylessAdam (gadgetArena G p α hα0 hα1))
    (hσt : ∀ x : GadgetVertex V,
      IsOptimalEve (gadgetArena G p α hα0 hα1)
        (reachObjective (gadgetArena G p α hα0 hα1) {.win}) σt.toStrategy x)
    (hγt : ∀ x : GadgetVertex V,
      IsOptimalAdam (gadgetArena G p α hα0 hα1)
        (reachObjective (gadgetArena G p α hα0 hα1) {.win}) γt.toStrategy x) :
    (∀ v : V, IsOptimalEve G (parityObjective G p)
      ((liftPureEve G p α hα0 hα1).symm σt).toStrategy v) ∧
    (∀ v : V, IsOptimalAdam G (parityObjective G p)
      ((liftPureAdam G p α hα0 hα1).symm γt).toStrategy v) := by
  let ε := epsilonBound (Fintype.card V) M
  have hε0 : 0 < ε := epsilonBound_pos (Fintype.card V) hM
  let Gt := gadgetArena G p α hα0 hα1
  let σStar := (liftPureEve G p α hα0 hα1).symm σt
  let γStar := (liftPureAdam G p α hα0 hα1).symm γt
  have hσt_eq : liftPureEve G p α hα0 hα1 σStar = σt :=
    (liftPureEve G p α hα0 hα1).apply_symm_apply σt
  have hγt_eq : liftPureAdam G p α hα0 hα1 γStar = γt :=
    (liftPureAdam G p α hα0 hα1).apply_symm_apply γt
  have hdet_t := (srg_determinacy Gt ({.win} : Set (GadgetVertex V))).1
  have hval_t : ∀ x : GadgetVertex V,
      winProb Gt σt.toStrategy γt.toStrategy (reachObjective Gt {.win}) x =
        eveValue Gt (reachObjective Gt {.win}) x :=
    winProb_eq_eveValue_of_isOptimal Gt (measurableSet_reachObjective Gt {.win})
      (reachObjective_subset_playSet Gt {.win}) hdet_t hσt hγt
  have hint : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V),
      (4 / (4 + ε)) * winProb G σ.toStrategy γ.toStrategy (parityObjective G p) v -
        4 / (4 + ε) + ((4 - ε) / 4) * (4 / (4 + ε)) ≤
          reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} (.bar v) ∧
      reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} (.bar v) ≤
        winProb G σ.toStrategy γ.toStrategy (parityObjective G p) v +
          1 - ((4 - ε) / 4) * (4 / (4 + ε)) := fun σ γ v =>
    interval_bounds G p α hα0 hα1 σ γ v
      (div_nonneg (by norm_num) (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith))
      (le_of_lt (hcross σ γ v)) (heven σ γ) (hodd σ γ)
  -- Show `(σStar, γStar)` is a pure-memoryless saddle point in `G`.
  have hPM_eve : ∀ (σ : PureMemorylessEve G) (v : V),
      winProb G σ.toStrategy γStar.toStrategy (parityObjective G p) v ≤
        winProb G σStar.toStrategy γStar.toStrategy (parityObjective G p) v := by
    intro σ v
    by_contra hlt
    push Not at hlt
    have hgap : winProb G σStar.toStrategy γStar.toStrategy (parityObjective G p) v + ε <
        winProb G σ.toStrategy γStar.toStrategy (parityObjective G p) v := by
      have habs := epsilon_lower_bound G p hM hrat σStar σ γStar γStar v (ne_of_lt hlt)
      rw [abs_of_neg (sub_neg.mpr hlt)] at habs
      linarith
    have hstrict := gadget_order_preservation hε0
      (winProb_le_one G σStar.toStrategy γStar.toStrategy (parityObjective G p) v)
      hgap (hint σStar γStar v).2 (hint σ γStar v).1
    have hbdd : BddBelow (Set.range fun σ' : EveStrategy Gt =>
        winProb Gt σ' γt.toStrategy (playSet Gt \ reachObjective Gt {.win}) (.bar v)) :=
      ⟨0, by rintro _ ⟨σ', rfl⟩; exact winProb_nonneg Gt σ' γt.toStrategy _ (.bar v)⟩
    have hle_adam : adamValue Gt (reachObjective Gt {.win}) (.bar v) ≤
        winProb Gt (liftPureEve G p α hα0 hα1 σ).toStrategy γt.toStrategy
          (playSet Gt \ reachObjective Gt {.win}) (.bar v) := by
      rw [← (isOptimalAdam_iff Gt (reachObjective Gt {.win}) γt.toStrategy (.bar v)).mp
        (hγt (.bar v))]
      exact ciInf_le hbdd (liftPureEve G p α hα0 hα1 σ).toStrategy
    rw [winProb_compl_playSet Gt _ _ (measurableSet_reachObjective Gt {.win})
      (reachObjective_subset_playSet Gt {.win}) (.bar v)] at hle_adam
    have hle_t : winProb Gt (liftPureEve G p α hα0 hα1 σ).toStrategy γt.toStrategy
        (reachObjective Gt {.win}) (.bar v) ≤
        winProb Gt σt.toStrategy γt.toStrategy (reachObjective Gt {.win}) (.bar v) := by
      rw [hval_t (.bar v)]
      linarith [hdet_t (.bar v)]
    rw [← hσt_eq, ← hγt_eq,
        winProb_reachObjective_pureMemoryless Gt (liftPureEve G p α hα0 hα1 σ)
          (liftPureAdam G p α hα0 hα1 γStar) {.win} (.bar v),
        winProb_reachObjective_pureMemoryless Gt (liftPureEve G p α hα0 hα1 σStar)
          (liftPureAdam G p α hα0 hα1 γStar) {.win} (.bar v),
        ← gadgetMC_eq G p α hα0 hα1 σ γStar, ← gadgetMC_eq G p α hα0 hα1 σStar γStar] at hle_t
    linarith
  have hPM_adam : ∀ (γ : PureMemorylessAdam G) (v : V),
      winProb G σStar.toStrategy γStar.toStrategy (parityObjective G p) v ≤
        winProb G σStar.toStrategy γ.toStrategy (parityObjective G p) v := by
    intro γ v
    by_contra hlt
    push Not at hlt
    have hgap : winProb G σStar.toStrategy γ.toStrategy (parityObjective G p) v + ε <
        winProb G σStar.toStrategy γStar.toStrategy (parityObjective G p) v := by
      have habs := epsilon_lower_bound G p hM hrat σStar σStar γ γStar v (ne_of_lt hlt)
      rw [abs_of_neg (sub_neg.mpr hlt)] at habs
      linarith
    have hstrict := gadget_order_preservation hε0
      (winProb_le_one G σStar.toStrategy γ.toStrategy (parityObjective G p) v)
      hgap (hint σStar γ v).2 (hint σStar γStar v).1
    have hbdd : BddBelow (Set.range fun γ' : AdamStrategy Gt =>
        winProb Gt σt.toStrategy γ' (reachObjective Gt {.win}) (.bar v)) :=
      ⟨0, by rintro _ ⟨γ', rfl⟩; exact winProb_nonneg Gt σt.toStrategy γ' _ (.bar v)⟩
    have hle_t : winProb Gt σt.toStrategy γt.toStrategy (reachObjective Gt {.win}) (.bar v) ≤
        winProb Gt σt.toStrategy (liftPureAdam G p α hα0 hα1 γ).toStrategy
          (reachObjective Gt {.win}) (.bar v) := by
      rw [hval_t (.bar v),
        ← (isOptimalEve_iff Gt (reachObjective Gt {.win}) σt.toStrategy (.bar v)).mp
          (hσt (.bar v))]
      exact ciInf_le hbdd (liftPureAdam G p α hα0 hα1 γ).toStrategy
    rw [← hσt_eq, ← hγt_eq,
        winProb_reachObjective_pureMemoryless Gt (liftPureEve G p α hα0 hα1 σStar)
          (liftPureAdam G p α hα0 hα1 γStar) {.win} (.bar v),
        winProb_reachObjective_pureMemoryless Gt (liftPureEve G p α hα0 hα1 σStar)
          (liftPureAdam G p α hα0 hα1 γ) {.win} (.bar v),
        ← gadgetMC_eq G p α hα0 hα1 σStar γStar, ← gadgetMC_eq G p α hα0 hα1 σStar γ] at hle_t
    linarith
  obtain ⟨σBR, hσBR⟩ := parity_best_response_eve G p γStar
  obtain ⟨γBR, hγBR⟩ := parity_best_response_adam G p σStar
  have hdet := determinacy_of_saddle_point G (measurableSet_parityObjective G p)
    (parityObjective_subset_playSet G p) σStar γStar
    (fun v σ => (hσBR σ v).trans (hPM_eve σBR v))
    (fun v γ => (hPM_adam γBR v).trans (hγBR γ v))
  exact ⟨fun v => (hdet.2.2.1 v).1, fun v => (hdet.2.2.1 v).2⟩

/-- **Theorem `th:reduction` (Eve optimality, `main.tex:1075–1085`)**:
Under the conditions of Theorem `th:reduction`, every optimal pure memoryless Eve strategy `σ̃` in
the gadget SSG `(G̃, Reach(v_win))` yields an optimal Eve strategy `σ = liftPureEve⁻¹(σ̃)` in the
original SPG `(G, PA(p))`. -/
theorem direct_reduction_eve {V : Type*} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : StochasticArena V) (p : V → ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hrat : HasRationalTransitions G M)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1)
    (hcross : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V),
      (4 - epsilonBound (Fintype.card V) M) / 4 <
        reachProb (gadgetMC G p α hα0 hα1 σ γ) (pBSCC (bsccUnion (inducedMC G σ γ))) (.bar v))
    (heven : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G),
      ∀ w ∈ pBSCC (evenBSCCUnion (inducedMC G σ γ) p),
        4 / (4 + epsilonBound (Fintype.card V) M) ≤
          reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w)
    (hodd : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G),
      ∀ w ∈ pBSCC (oddBSCCUnion (inducedMC G σ γ) p),
        reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w ≤
          1 - 4 / (4 + epsilonBound (Fintype.card V) M))
    (σt : PureMemorylessEve (gadgetArena G p α hα0 hα1))
    (hσt : ∀ x : GadgetVertex V,
      IsOptimalEve (gadgetArena G p α hα0 hα1)
        (reachObjective (gadgetArena G p α hα0 hα1) {.win}) σt.toStrategy x) :
    ∀ v : V, IsOptimalEve G (parityObjective G p)
      ((liftPureEve G p α hα0 hα1).symm σt).toStrategy v := by
  obtain ⟨γt, hγt⟩ := (srg_determinacy (gadgetArena G p α hα0 hα1) {.win}).2.2.1
  exact (direct_reduction_saddle G p hM hrat α hα0 hα1 hcross heven hodd σt γt hσt hγt).1

/-- **Theorem `th:reduction` (Adam optimality, `main.tex:1075–1085`)**:
Under the conditions of Theorem `th:reduction`, every optimal pure memoryless Adam strategy `γ̃` in
the gadget SSG `(G̃, Reach(v_win))` yields an optimal Adam strategy `γ = liftPureAdam⁻¹(γ̃)` in the
original SPG `(G, PA(p))`. -/
theorem direct_reduction_adam {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    {M : ℕ} (hM : 1 ≤ M) (hrat : HasRationalTransitions G M)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1)
    (hcross : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V),
      (4 - epsilonBound (Fintype.card V) M) / 4 <
        reachProb (gadgetMC G p α hα0 hα1 σ γ) (pBSCC (bsccUnion (inducedMC G σ γ))) (.bar v))
    (heven : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G),
      ∀ w ∈ pBSCC (evenBSCCUnion (inducedMC G σ γ) p),
        4 / (4 + epsilonBound (Fintype.card V) M) ≤
          reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w)
    (hodd : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G),
      ∀ w ∈ pBSCC (oddBSCCUnion (inducedMC G σ γ) p),
        reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w ≤
          1 - 4 / (4 + epsilonBound (Fintype.card V) M))
    (γt : PureMemorylessAdam (gadgetArena G p α hα0 hα1))
    (hγt : ∀ x : GadgetVertex V,
      IsOptimalAdam (gadgetArena G p α hα0 hα1)
        (reachObjective (gadgetArena G p α hα0 hα1) {.win}) γt.toStrategy x) :
    ∀ v : V, IsOptimalAdam G (parityObjective G p)
      ((liftPureAdam G p α hα0 hα1).symm γt).toStrategy v := by
  obtain ⟨σt, hσt⟩ := (srg_determinacy (gadgetArena G p α hα0 hα1) {.win}).2.1
  exact (direct_reduction_saddle G p hM hrat α hα0 hα1 hcross heven hodd σt γt hσt hγt).2

/-- **Quantitative value correspondence for Theorem `th:reduction`**:
Under the conditions of Theorem `th:reduction`, for every vertex `v ∈ V`, the SSG value
`⟨E⟩(RE(v_win))(v̄)` approximates the SPG value `⟨E⟩(PA(p))(v)` within `< ε / 2`, uniquely
determining the exact rational SPG value from the SSG value. -/
theorem direct_reduction_values {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    {M : ℕ} (hM : 1 ≤ M) (hrat : HasRationalTransitions G M)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1)
    (hcross : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V),
      (4 - epsilonBound (Fintype.card V) M) / 4 <
        reachProb (gadgetMC G p α hα0 hα1 σ γ) (pBSCC (bsccUnion (inducedMC G σ γ))) (.bar v))
    (heven : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G),
      ∀ w ∈ pBSCC (evenBSCCUnion (inducedMC G σ γ) p),
        4 / (4 + epsilonBound (Fintype.card V) M) ≤
          reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w)
    (hodd : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G),
      ∀ w ∈ pBSCC (oddBSCCUnion (inducedMC G σ γ) p),
        reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w ≤
          1 - 4 / (4 + epsilonBound (Fintype.card V) M))
    (v : V) :
    |eveValue (gadgetArena G p α hα0 hα1)
        (reachObjective (gadgetArena G p α hα0 hα1) {.win}) (.bar v) -
      eveValue G (parityObjective G p) v| ≤
      2 * epsilonBound (Fintype.card V) M / (4 + epsilonBound (Fintype.card V) M) := by
  let ε := epsilonBound (Fintype.card V) M
  have hε0 : 0 < ε := epsilonBound_pos (Fintype.card V) hM
  let Gt := gadgetArena G p α hα0 hα1
  have hsrg := srg_determinacy Gt ({.win} : Set (GadgetVertex V))
  obtain ⟨σt, hσt⟩ := hsrg.2.1
  obtain ⟨γt, hγt⟩ := hsrg.2.2.1
  obtain ⟨hσ, hγ⟩ := direct_reduction_saddle G p hM hrat α hα0 hα1 hcross heven hodd σt γt hσt hγt
  let σ := (liftPureEve G p α hα0 hα1).symm σt
  let γ := (liftPureAdam G p α hα0 hα1).symm γt
  have hval_G : winProb G σ.toStrategy γ.toStrategy (parityObjective G p) v =
      eveValue G (parityObjective G p) v :=
    winProb_eq_eveValue_of_isOptimal G (measurableSet_parityObjective G p)
      (parityObjective_subset_playSet G p) (spg_determinacy G p).1 hσ hγ v
  have hval_Gt : reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} (.bar v) =
      eveValue Gt (reachObjective Gt {.win}) (.bar v) := by
    have h1 := winProb_eq_eveValue_of_isOptimal Gt (measurableSet_reachObjective Gt {.win})
      (reachObjective_subset_playSet Gt {.win}) hsrg.1 hσt hγt (.bar v)
    rw [← (liftPureEve G p α hα0 hα1).apply_symm_apply σt,
        ← (liftPureAdam G p α hα0 hα1).apply_symm_apply γt,
        winProb_reachObjective_pureMemoryless, ← gadgetMC_eq] at h1
    exact h1
  have hint := interval_bounds G p α hα0 hα1 σ γ v
    (div_nonneg (by norm_num) (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith))
    (le_of_lt (hcross σ γ v)) (heven σ γ) (hodd σ γ)
  rw [hval_G, hval_Gt] at hint
  have hle1 : eveValue G (parityObjective G p) v ≤ 1 := by
    rw [← hval_G]; exact winProb_le_one G σ.toStrategy γ.toStrategy _ v
  have h1xy : 1 - ((4 - ε) / 4) * (4 / (4 + ε)) = 2 * ε / (4 + ε) := by
    have hne : (4 + ε : ℝ) ≠ 0 := by linarith
    field_simp [hne]; ring
  have hlb_eq : (4 / (4 + ε)) * eveValue G (parityObjective G p) v - 4 / (4 + ε) +
      ((4 - ε) / 4) * (4 / (4 + ε)) - eveValue G (parityObjective G p) v =
      -(ε / (4 + ε)) * (eveValue G (parityObjective G p) v + 1) := by
    have hne : (4 + ε : ℝ) ≠ 0 := by linarith
    field_simp [hne]; ring
  have hlb : -(2 * ε / (4 + ε)) ≤
      eveValue Gt (reachObjective Gt {.win}) (.bar v) - eveValue G (parityObjective G p) v := by
    have hbound :
        -(2 * ε / (4 + ε)) ≤ -(ε / (4 + ε)) * (eveValue G (parityObjective G p) v + 1) := by
      have hpos : 0 ≤ ε / (4 + ε) := div_nonneg (le_of_lt hε0) (by linarith)
      have h2 : -(2 * ε / (4 + ε)) = -(ε / (4 + ε)) * 2 := by ring
      rw [h2]
      nlinarith
    linarith [hint.1, hlb_eq]
  have hub : eveValue Gt (reachObjective Gt {.win}) (.bar v) - eveValue G (parityObjective G p) v ≤
      2 * ε / (4 + ε) := by
    linarith [hint.2, h1xy]
  exact abs_le.mpr ⟨hlb, hub⟩

end DirectReduction

section ArrangeAlpha

/-- **Lemma `lm:ar-alpha` Part 1 (`main.tex:1122–1125`)**:
If `0 < δ_min ≤ 1 / 2` and `α 0 ≤ δ_min^n / (8 * (n!)^2 * M^(2 * n^2))`, then Condition 1 of
Theorem `th:reduction` holds for all pure memoryless `(σ, γ)` and all `v ∈ V`. -/
theorem arrange_alpha_crosspath {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    {M : ℕ} (hM : 1 ≤ M) (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1)
    (hα_anti : Antitone α) (hδhalf : deltaMin G ≤ 1 / 2)
    (hα0_le : α 0 ≤ deltaMin G ^ Fintype.card V /
      (8 * (((Fintype.card V).factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * Fintype.card V ^ 2))))
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V) :
    (4 - epsilonBound (Fintype.card V) M) / 4 <
      reachProb (gadgetMC G p α hα0 hα1 σ γ) (pBSCC (bsccUnion (inducedMC G σ γ))) (.bar v) := by
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hle' : α 0 ≤ epsilonBound (Fintype.card V) M * deltaMin G ^ Fintype.card V / 8 := by
    rw [epsilonBound_eq]
    have hEq : 1 / (((Fintype.card V).factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * Fintype.card V ^ 2)) *
        deltaMin G ^ Fintype.card V / 8 =
        deltaMin G ^ Fintype.card V /
        (8 * (((Fintype.card V).factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * Fintype.card V ^ 2))) := by
      ring
    rwa [hEq]
  exact lt_of_lt_of_le
    (arrange_alpha_crosspath_bound hn1 (deltaMin_pos G) hδhalf
      (epsilonBound_pos (Fintype.card V) hM) (hα0 0) (hα1 0) hle')
    (formal_crosspath G p α hα0 hα1 hα_anti (by linarith) σ γ v)

/-- **Lemma `lm:ar-alpha` Part 2 (`main.tex:1126–1131`)**:
If `0 < δ_min ≤ 1 / 2` and for all `k`,
`α (k + 1) / α k ≤ δ_min^n * (1 - δ_min) / (8 * (n!)^2 * M^(2 * n^2) + 1)`, then Condition 2 of
Theorem `th:reduction` holds for all pure memoryless `(σ, γ)` (both even and odd pBSCCs). -/
theorem arrange_alpha_wineven {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    {M : ℕ} (hM : 1 ≤ M) (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1)
    (hα_anti : Antitone α) (hδhalf : deltaMin G ≤ 1 / 2)
    (hratio : ∀ k : ℕ, α (k + 1) / α k ≤
      deltaMin G ^ Fintype.card V * (1 - deltaMin G) /
        (8 * (((Fintype.card V).factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * Fintype.card V ^ 2)) + 1))
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) :
    (∀ w ∈ pBSCC (evenBSCCUnion (inducedMC G σ γ) p),
      4 / (4 + epsilonBound (Fintype.card V) M) ≤
        reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w) ∧
    (∀ w ∈ pBSCC (oddBSCCUnion (inducedMC G σ γ) p),
      reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w ≤
        1 - 4 / (4 + epsilonBound (Fintype.card V) M)) := by
  have hε0 := epsilonBound_pos (Fintype.card V) hM
  have hr' : ∀ k : ℕ, α (k + 1) / α k ≤
      epsilonBound (Fintype.card V) M * deltaMin G ^ Fintype.card V * (1 - deltaMin G) /
        (8 + epsilonBound (Fintype.card V) M) := by
    intro k
    have hfac_pos : (0 : ℝ) <
        ((Fintype.card V).factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * Fintype.card V ^ 2) := by
      have h1 : (0 : ℝ) < ((Fintype.card V).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (Fintype.card V)
      have h2 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
      positivity
    have hEq : epsilonBound (Fintype.card V) M * deltaMin G ^ Fintype.card V * (1 - deltaMin G) /
        (8 + epsilonBound (Fintype.card V) M) =
        deltaMin G ^ Fintype.card V * (1 - deltaMin G) /
          (8 * (((Fintype.card V).factorial : ℝ) ^ 2 *
            (M : ℝ) ^ (2 * Fintype.card V ^ 2)) + 1) := by
      rw [epsilonBound_eq]
      have hne : ((Fintype.card V).factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * Fintype.card V ^ 2) ≠ 0 :=
        ne_of_gt hfac_pos
      field_simp [hne]
    rw [hEq]
    exact hratio k
  exact ⟨gadget_even_bscc_lower G p α hα0 hα1 hα_anti (deltaMin_pos G) hδhalf le_rfl hε0 hr' σ γ,
    gadget_odd_bscc_upper G p α hα0 hα1 hα_anti (deltaMin_pos G) hδhalf le_rfl hε0 hr' σ γ⟩

end ArrangeAlpha

section ComplexityAndSize

/-- Binary bit-length of a natural number `k` (`⌊log₂ k⌋ + 1` bits). -/
def natBitLen (k : ℕ) : ℕ := Nat.log 2 k + 1

/-- Binary encoding size `|Ṽ ⊎ {v_win, v_lose}| + |Ẽ| + |Δ̃|` of the gadget SSG `G̃` when `G` has
`n` vertices, rational random transitions with denominators `≤ M`, priorities `< K`, and geometric
gadget probabilities `α_k = 1 / B^(k + 1)` (`main.tex:1139–1165`). -/
def gadgetBinarySize (n M K B : ℕ) : ℕ :=
  (2 * n + 2) + (n * n + 2 * n + 2) +
    (n * n * (2 * natBitLen M) + n * (4 * natBitLen (B ^ K)) + 4)

/-- Standard priority compression for finite-state parity games: any priority function `p : V → ℕ`
admits a strictly order-preserving and parity-preserving compression `p' : V → ℕ` with
`∀ v, p' v < 2 * |V|` and identical parity objective `parityObjective G p' = parityObjective G p`.
-/
theorem priority_compression {V : Type*} [Fintype V] (G : StochasticArena V) (p : V → ℕ) :
    ∃ p' : V → ℕ, (∀ v : V, p' v < 2 * Fintype.card V) ∧
      (∀ u v : V, p' u ≤ p' v ↔ p u ≤ p v) ∧
      (∀ v : V, Even (p' v) ↔ Even (p v)) ∧
      parityObjective G p' = parityObjective G p := by
  classical
  let rank : V → ℕ := fun v =>
    ((Finset.univ.image p).filter fun c => c < p v).card
  let p' : V → ℕ := fun v => 2 * rank v + p v % 2
  have hrank_lt : ∀ v : V, rank v < Fintype.card V := by
    intro v
    have hsub : ((Finset.univ.image p).filter fun c => c < p v) ⊂ Finset.univ.image p := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have hmem : p v ∈ Finset.univ.image p := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
      rw [← h] at hmem
      exact lt_irrefl (p v) (Finset.mem_filter.mp hmem).2
    calc rank v < (Finset.univ.image p).card := Finset.card_lt_card hsub
      _ ≤ (Finset.univ : Finset V).card := Finset.card_image_le
      _ = Fintype.card V := Finset.card_univ
  have hlt_imp : ∀ u v : V, p u < p v → rank u < rank v := by
    intro u v huv
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro c hc
      obtain ⟨hcm, hcu⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨hcm, lt_trans hcu huv⟩
    · intro hEq
      have hmem : p u ∈ (Finset.univ.image p).filter fun c => c < p v :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩, huv⟩
      rw [← hEq] at hmem
      exact lt_irrefl (p u) (Finset.mem_filter.mp hmem).2
  have hord : ∀ u v : V, p' u ≤ p' v ↔ p u ≤ p v := by
    intro u v
    constructor
    · intro hle
      by_contra hgt
      have hlt : p v < p u := Nat.lt_of_not_ge hgt
      have hr : rank v < rank u := hlt_imp v u hlt
      have hmod : p v % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt (p v) (by norm_num))
      dsimp only [p'] at hle
      omega
    · intro hle
      rcases eq_or_lt_of_le hle with hEq | hlt
      · have hr : rank u = rank v := by simp only [rank, hEq]
        dsimp only [p']; rw [hr, hEq]
      · have hr : rank u < rank v := hlt_imp u v hlt
        have hmod : p u % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt (p u) (by norm_num))
        dsimp only [p']; omega
  have heven : ∀ v : V, Even (p' v) ↔ Even (p v) := by
    intro v
    dsimp only [p']
    rw [Nat.even_iff, Nat.even_iff]
    omega
  have hobj : parityObjective G p' = parityObjective G p := by
    ext π
    rw [parityObjective_eq, parityObjective_eq]
    simp only [Set.mem_inter_iff, mem_parityEvent_iff]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨k', hk'e, ⟨u, hu, hpu⟩, hmin⟩
      refine ⟨p u, (heven u).mp (hpu ▸ hk'e), ⟨u, hu, rfl⟩, fun w hw => ?_⟩
      exact (hord u w).mp (hpu ▸ hmin w hw)
    · rintro ⟨k, hke, ⟨u, hu, hpu⟩, hmin⟩
      refine ⟨p' u, (heven u).mpr (hpu ▸ hke), ⟨u, hu, rfl⟩, fun w hw => ?_⟩
      exact (hord u w).mpr (hpu ▸ hmin w hw)
  refine ⟨p', fun v => ?_, hord, heven, hobj⟩
  have h1 := hrank_lt v
  have h2 : p v % 2 < 2 := Nat.mod_lt (p v) (by norm_num)
  dsimp only [p']; omega

private theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

/-- **Theorem `th:size` (`main.tex:1150–1165`)**:
Given any finite rational SPG `(G, PA(p))` with `n = |V| ≥ 1`, transition denominators `≤ M`, and
`δ_min ≤ 1 / 2` (so `M ≥ 2`), there exist a priority-compressed function `p' : V → ℕ` with
`∀ v, p' v < 2 * n` and `parityObjective G p' = parityObjective G p` together with the explicit
polynomial base `B = 16 * (n!)^2 * M^(2 * n^2 + n) + 2 * M^n` and `α_k = (1 / B)^(k + 1)` such that
all hypotheses of Theorem `th:reduction` hold for `(G, p', α)` and the gadget SSG `G̃` has binary
encoding size `≤ 120 * n^5 * log₂ M = O(n^5 log M)`. -/
theorem polynomial_size_reduction {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    {M : ℕ} (hM : 1 ≤ M) (hrat : HasRationalTransitions G M)
    (hδhalf : deltaMin G ≤ 1 / 2) :
    ∃ (p' : V → ℕ) (B : ℕ) (hB : 2 ≤ B),
      (∀ v : V, p' v < 2 * Fintype.card V) ∧
      parityObjective G p' = parityObjective G p ∧
      let α : ℕ → ℝ := fun k => (1 / (B : ℝ)) ^ (k + 1)
      have hα0 : ∀ k, 0 < α k := fun k => pow_pos (by positivity) (k + 1)
      have hα1 : ∀ k, α k < 1 := fun k =>
        pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).mpr (by exact_mod_cast hB))
          (Nat.succ_ne_zero k)
      (∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V),
        (4 - epsilonBound (Fintype.card V) M) / 4 <
          reachProb (gadgetMC G p' α hα0 hα1 σ γ)
            (pBSCC (bsccUnion (inducedMC G σ γ))) (.bar v)) ∧
      (∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G),
        ∀ w ∈ pBSCC (evenBSCCUnion (inducedMC G σ γ) p'),
          4 / (4 + epsilonBound (Fintype.card V) M) ≤
            reachProb (gadgetMC G p' α hα0 hα1 σ γ) {.win} w) ∧
      (∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G),
        ∀ w ∈ pBSCC (oddBSCCUnion (inducedMC G σ γ) p'),
          reachProb (gadgetMC G p' α hα0 hα1 σ γ) {.win} w ≤
            1 - 4 / (4 + epsilonBound (Fintype.card V) M)) ∧
      ((gadgetBinarySize (Fintype.card V) M (2 * Fintype.card V) B : ℝ) ≤
        120 * (Fintype.card V : ℝ) ^ 5 * Real.logb 2 (M : ℝ)) := by
  obtain ⟨p', hp'_lt, _, _, hp'_obj⟩ := priority_compression G p
  let n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr inferInstance
  have hM2 : 2 ≤ M := by
    have h1 := inv_le_deltaMin_of_rational G hM hrat
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by
      have hdiv : (1 : ℝ) / (M : ℝ) ≤ 1 / 2 := h1.trans hδhalf
      rw [div_le_div_iff₀ hMpos (by norm_num)] at hdiv
      linarith
    exact_mod_cast h2
  let B : ℕ := 16 * n.factorial ^ 2 * M ^ (2 * n ^ 2 + n) + 2 * M ^ n
  have hB2 : 2 ≤ B := by
    have h1 : 1 ≤ M ^ n := Nat.one_le_pow n M (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
    dsimp only [B]; omega
  refine ⟨p', B, hB2, hp'_lt, hp'_obj, ?_⟩
  let α : ℕ → ℝ := fun k => (1 / (B : ℝ)) ^ (k + 1)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) hB2)
  have hB_gt1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) hB2)
  have h1B0 : 0 < 1 / (B : ℝ) := div_pos zero_lt_one hB_pos
  have h1B1 : 1 / (B : ℝ) < 1 := (div_lt_one hB_pos).mpr hB_gt1
  have hα0 : ∀ k, 0 < α k := fun k => pow_pos h1B0 (k + 1)
  have hα1 : ∀ k, α k < 1 := fun k => pow_lt_one₀ (le_of_lt h1B0) h1B1 (Nat.succ_ne_zero k)
  have hα_anti : Antitone α := fun i j hij =>
    pow_le_pow_of_le_one (le_of_lt h1B0) (le_of_lt h1B1) (Nat.succ_le_succ hij)
  have hδ_lb : (1 : ℝ) / (M : ℝ) ≤ deltaMin G := inv_le_deltaMin_of_rational G hM hrat
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hδn_lb : (1 : ℝ) / (M : ℝ) ^ n ≤ deltaMin G ^ n := by
    have hpow := pow_le_pow_left₀ (by positivity) hδ_lb n
    rwa [div_pow, one_pow] at hpow
  have hE_pos : (0 : ℝ) < (n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2) := by
    have h1 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  have hB_cast : (B : ℝ) =
      16 * (n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2 + n) + 2 * (M : ℝ) ^ n := by
    dsimp only [B]; push_cast; ring
  -- Condition 1 via `arrange_alpha_crosspath`.
  have hα0_le : α 0 ≤ deltaMin G ^ n /
      (8 * ((n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2))) := by
    dsimp only [α]; rw [pow_one]
    have h1 : 1 / (B : ℝ) ≤ 1 / (8 * (n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2 + n)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [hB_cast]
      have hmn : (0 : ℝ) < (M : ℝ) ^ n := pow_pos hMpos n
      have hterm : (0 : ℝ) < (n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2 + n) := by
        have h1 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        positivity
      linarith
    have h2 : 1 / (8 * (n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2 + n)) ≤
        deltaMin G ^ n / (8 * ((n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2))) := by
      have hrew : (1 : ℝ) / (8 * (n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2 + n)) =
          ((1 : ℝ) / (M : ℝ) ^ n) / (8 * ((n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2))) := by
        rw [pow_add]
        have hne1 : (M : ℝ) ^ n ≠ 0 := ne_of_gt (pow_pos hMpos n)
        have hne2 : (n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2) ≠ 0 := ne_of_gt hE_pos
        field_simp [hne1, hne2]
      rw [hrew]
      exact div_le_div_of_nonneg_right hδn_lb (by positivity)
    exact h1.trans h2
  -- Condition 2 via `arrange_alpha_wineven`.
  have hratio_le : ∀ k : ℕ, α (k + 1) / α k ≤
      deltaMin G ^ n * (1 - deltaMin G) /
        (8 * ((n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2)) + 1) := by
    intro k
    have hdiv : α (k + 1) / α k = 1 / (B : ℝ) := by
      dsimp only [α]
      rw [pow_succ, mul_div_cancel_left₀ _ (ne_of_gt (pow_pos h1B0 (k + 1)))]
    rw [hdiv]
    have hprod_lb : (1 : ℝ) / (2 * (M : ℝ) ^ n) ≤ deltaMin G ^ n * (1 - deltaMin G) := by
      have h12 : (1 : ℝ) / 2 ≤ 1 - deltaMin G := by linarith
      calc (1 : ℝ) / (2 * (M : ℝ) ^ n)
          = (1 / (M : ℝ) ^ n) * (1 / 2) := by ring
        _ ≤ deltaMin G ^ n * (1 - deltaMin G) :=
            mul_le_mul hδn_lb h12 (by norm_num) (pow_nonneg (le_of_lt (deltaMin_pos G)) n)
    have hrew : (1 : ℝ) / (B : ℝ) =
        ((1 : ℝ) / (2 * (M : ℝ) ^ n)) /
          (8 * ((n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2)) + 1) := by
      rw [hB_cast, pow_add]
      have hne1 : (M : ℝ) ^ n ≠ 0 := ne_of_gt (pow_pos hMpos n)
      have hne2 : 8 * ((n.factorial : ℝ) ^ 2 * (M : ℝ) ^ (2 * n ^ 2)) + 1 ≠ 0 := by positivity
      field_simp [hne1, hne2]
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hprod_lb (by positivity)
  have hc1 := fun σ γ v => arrange_alpha_crosspath G p' hM α hα0 hα1 hα_anti hδhalf hα0_le σ γ v
  have hc2 := fun σ γ => arrange_alpha_wineven G p' hM α hα0 hα1 hα_anti hδhalf hratio_le σ γ
  -- Binary size bound `gadgetBinarySize n M (2 * n) B ≤ 120 * n^5 * log₂ M`.
  have hsize : (gadgetBinarySize n M (2 * n) B : ℝ) ≤ 120 * (n : ℝ) ^ 5 * Real.logb 2 (M : ℝ) := by
    have hlogM_ge1 : (1 : ℝ) ≤ Real.logb 2 (M : ℝ) := by
      have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2M
    have hnatLog_le : ∀ k : ℕ, 1 ≤ k → (Nat.log 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) := by
      intro k hk
      have hpow : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hk)
      have hpow_R : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by exact_mod_cast hpow
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_R
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      exact h1
    -- Bound `B ≤ M ^ (5 * n ^ 2 + 5)`.
    have hfac_le : n.factorial ≤ M ^ (n ^ 2) := by
      have h1 : n.factorial ≤ n ^ n := factorial_le_pow_self n
      have h2 : n ≤ 2 ^ n := le_of_lt (Nat.lt_two_pow_self)
      have h3 : n ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left h2 n
      have h4 : (2 ^ n) ^ n = 2 ^ (n ^ 2) := by rw [← pow_mul, sq]
      have h5 : 2 ^ (n ^ 2) ≤ M ^ (n ^ 2) := Nat.pow_le_pow_left hM2 (n ^ 2)
      omega
    have hB_le_M : B ≤ M ^ (5 * n ^ 2 + 5) := by
      have hfac2 : n.factorial ^ 2 ≤ M ^ (2 * n ^ 2) := by
        calc n.factorial ^ 2 ≤ (M ^ (n ^ 2)) ^ 2 := Nat.pow_le_pow_left hfac_le 2
          _ = M ^ (2 * n ^ 2) := by rw [← pow_mul, mul_comm]
      have hn_le_sq : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
      have hterm1 : n.factorial ^ 2 * M ^ (2 * n ^ 2 + n) ≤ M ^ (5 * n ^ 2) := by
        calc n.factorial ^ 2 * M ^ (2 * n ^ 2 + n)
            ≤ M ^ (2 * n ^ 2) * M ^ (2 * n ^ 2 + n) := Nat.mul_le_mul_right _ hfac2
          _ = M ^ (4 * n ^ 2 + n) := by rw [← pow_add]; congr 1; omega
          _ ≤ M ^ (5 * n ^ 2) := Nat.pow_le_pow_right hM (by omega)
      have hterm2 : M ^ n ≤ M ^ (5 * n ^ 2) := Nat.pow_le_pow_right hM (by omega)
      have h18 : 18 ≤ M ^ 5 := by
        calc 18 ≤ 2 ^ 5 := by norm_num
          _ ≤ M ^ 5 := Nat.pow_le_pow_left hM2 5
      calc B = 16 * (n.factorial ^ 2 * M ^ (2 * n ^ 2 + n)) + 2 * M ^ n := by dsimp only [B]; ring
        _ ≤ 16 * M ^ (5 * n ^ 2) + 2 * M ^ (5 * n ^ 2) :=
            Nat.add_le_add (Nat.mul_le_mul_left 16 hterm1) (Nat.mul_le_mul_left 2 hterm2)
        _ = 18 * M ^ (5 * n ^ 2) := by ring
        _ ≤ M ^ 5 * M ^ (5 * n ^ 2) := Nat.mul_le_mul_right _ h18
        _ = M ^ (5 * n ^ 2 + 5) := by rw [← pow_add]; congr 1; omega
    have hBK_le : B ^ (2 * n) ≤ M ^ (20 * n ^ 3) := by
      have hexp : (5 * n ^ 2 + 5) * (2 * n) ≤ 20 * n ^ 3 := by
        have h1 : n ≤ n ^ 3 := by
          calc n = n * 1 := (mul_one n).symm
            _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n (by nlinarith)
            _ = n ^ 3 := by ring
        have h2 : 10 * n ^ 3 + 10 * n ≤ 20 * n ^ 3 := by omega
        linarith
      calc B ^ (2 * n) ≤ (M ^ (5 * n ^ 2 + 5)) ^ (2 * n) := Nat.pow_le_pow_left hB_le_M (2 * n)
        _ = M ^ ((5 * n ^ 2 + 5) * (2 * n)) := by rw [← pow_mul]
        _ ≤ M ^ (20 * n ^ 3) := Nat.pow_le_pow_right hM hexp
    have hlogBK : (natBitLen (B ^ (2 * n)) : ℝ) ≤ 20 * (n : ℝ) ^ 3 * Real.logb 2 (M : ℝ) + 1 := by
      dsimp only [natBitLen]; push_cast
      have h1 : Nat.log 2 (B ^ (2 * n)) ≤ Nat.log 2 (M ^ (20 * n ^ 3)) := Nat.log_mono_right hBK_le
      have h1_R : (Nat.log 2 (B ^ (2 * n)) : ℝ) ≤ (Nat.log 2 (M ^ (20 * n ^ 3)) : ℝ) := by
        exact_mod_cast h1
      have h2 := hnatLog_le (M ^ (20 * n ^ 3)) (Nat.one_le_pow _ _ hM)
      push_cast at h2
      rw [Real.logb_pow] at h2
      push_cast at h2
      linarith
    have hlogM : (natBitLen M : ℝ) ≤ Real.logb 2 (M : ℝ) + 1 := by
      dsimp only [natBitLen]; push_cast
      linarith [hnatLog_le M hM]
    have hn_R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by linarith
    have hL_nn : (0 : ℝ) ≤ Real.logb 2 (M : ℝ) := by linarith
    set X : ℝ := (n : ℝ) ^ 5 * Real.logb 2 (M : ℝ)
    have hpow_le5 : ∀ k : ℕ, k ≤ 5 → (n : ℝ) ^ k ≤ (n : ℝ) ^ 5 :=
      fun k hk => pow_le_pow_right₀ hn_R hk
    have h1_le_X : (1 : ℝ) ≤ X := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (n : ℝ) ^ 5 * Real.logb 2 (M : ℝ) :=
            mul_le_mul (one_le_pow₀ hn_R) hlogM_ge1 zero_le_one (by positivity)
    have hn_le_X : (n : ℝ) ≤ X := by
      calc (n : ℝ) = (n : ℝ) ^ 1 * 1 := by ring
        _ ≤ (n : ℝ) ^ 5 * Real.logb 2 (M : ℝ) :=
            mul_le_mul (hpow_le5 1 (by norm_num)) hlogM_ge1 zero_le_one (by positivity)
    have hn2_le_X : (n : ℝ) ^ 2 ≤ X := by
      calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := by ring
        _ ≤ (n : ℝ) ^ 5 * Real.logb 2 (M : ℝ) :=
            mul_le_mul (hpow_le5 2 (by norm_num)) hlogM_ge1 zero_le_one (by positivity)
    have hn2L_le_X : (n : ℝ) ^ 2 * Real.logb 2 (M : ℝ) ≤ X :=
      mul_le_mul_of_nonneg_right (hpow_le5 2 (by norm_num)) hL_nn
    have hn4L_le_X : (n : ℝ) ^ 4 * Real.logb 2 (M : ℝ) ≤ X :=
      mul_le_mul_of_nonneg_right (hpow_le5 4 (by norm_num)) hL_nn
    dsimp only [gadgetBinarySize]
    push_cast
    have hhat : (n : ℝ) * (4 * (natBitLen (B ^ (2 * n)) : ℝ)) ≤ 84 * X := by
      have h1 : (n : ℝ) * (4 * (natBitLen (B ^ (2 * n)) : ℝ)) ≤
          (n : ℝ) * (4 * (20 * (n : ℝ) ^ 3 * Real.logb 2 (M : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogBK (by norm_num)) hn_nn
      have h2 : (n : ℝ) * (4 * (20 * (n : ℝ) ^ 3 * Real.logb 2 (M : ℝ) + 1)) =
          80 * ((n : ℝ) ^ 4 * Real.logb 2 (M : ℝ)) + 4 * (n : ℝ) := by ring
      linarith
    have hbar : (n : ℝ) * (n : ℝ) * (2 * (natBitLen M : ℝ)) ≤ 4 * X := by
      have h1 : (n : ℝ) * (n : ℝ) * (2 * (natBitLen M : ℝ)) ≤
          (n : ℝ) ^ 2 * (2 * (Real.logb 2 (M : ℝ) + 1)) := by
        rw [← sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogM (by norm_num))
          (sq_nonneg _)
      have h2 : (n : ℝ) ^ 2 * (2 * (Real.logb 2 (M : ℝ) + 1)) =
          2 * ((n : ℝ) ^ 2 * Real.logb 2 (M : ℝ)) + 2 * (n : ℝ) ^ 2 := by ring
      linarith
    have hrest : 2 * (n : ℝ) + 2 + ((n : ℝ) * (n : ℝ) + 2 * (n : ℝ) + 2) + 4 ≤ 32 * X := by
      have hsq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := (sq _).symm
      linarith
    have hgoal : (2 * (n : ℝ) + 2 + ((n : ℝ) * (n : ℝ) + 2 * (n : ℝ) + 2) +
        ((n : ℝ) * (n : ℝ) * (2 * (natBitLen M : ℝ)) +
          (n : ℝ) * (4 * (natBitLen (B ^ (2 * n)) : ℝ)) + 4)) ≤ 120 * X := by
      linarith
    simpa only [X, mul_assoc] using hgoal
  exact ⟨hc1, fun σ γ => (hc2 σ γ).1, fun σ γ => (hc2 σ γ).2, hsize⟩

end ComplexityAndSize

section RunningExampleWitness

private noncomputable def runningExampleRow (u w : Fin 6) : ℝ :=
  if u = 0 then if w = 0 then 9 / 10 else if w = 1 then 1 / 10 else 0
  else if u = 1 then if w = 0 then 9 / 10 else if w = 2 then 1 / 10 else 0
  else if u = 2 then if w = 0 then 9 / 10 else if w = 4 then 1 / 10 else 0
  else if u = 5 then if w = 3 then 1 / 2 else if w = 4 then 1 / 2 else 0
  else if w = 0 then 1 else 0

private theorem runningExampleRow_nonneg (u w : Fin 6) : 0 ≤ runningExampleRow u w := by
  fin_cases u <;> fin_cases w <;> simp [runningExampleRow] <;> norm_num

private theorem runningExampleRow_sum (u : Fin 6) : ∑ w : Fin 6, runningExampleRow u w = 1 := by
  fin_cases u <;> simp [runningExampleRow, Fin.sum_univ_six] <;> norm_num

/-- The 6-vertex running example stochastic arena `G` from Figures 2–3 (`main.tex:566–652`):
* Random vertices: `v₀` (`0.9 → v₀, 0.1 → v₁`), `v₁` (`0.9 → v₀, 0.1 → v₂`),
  `v₂` (`0.9 → v₀, 0.1 → v₄`), `v₅` (`0.5 → v₃, 0.5 → v₄`).
* Eve vertex: `v₃` (edges to `v₂` and `v₅`).
* Adam vertex: `v₄` (edges to `v₁`, `v₃`, and `v₅`). -/
noncomputable def runningExampleArena : StochasticArena (Fin 6) where
  owner
    | 3 => Owner.eve
    | 4 => Owner.adam
    | _ => Owner.rand
  edges := {e | match e.1.1 with
    | 0 => e.2 = 0 ∨ e.2 = 1
    | 1 => e.2 = 0 ∨ e.2 = 2
    | 2 => e.2 = 0 ∨ e.2 = 4
    | 3 => e.2 = 2 ∨ e.2 = 5
    | 4 => e.2 = 1 ∨ e.2 = 3 ∨ e.2 = 5
    | _ => e.2 = 3 ∨ e.2 = 4}
  nonBlocking u := by
    fin_cases u
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨5, Or.inr rfl⟩
    · exact ⟨5, Or.inr (Or.inr rfl)⟩
    · exact ⟨3, Or.inl rfl⟩
  trans u := mkPMFReal (runningExampleRow u) (runningExampleRow_nonneg u) (runningExampleRow_sum u)
  edge_iff_rand u hu w := by
    have hpos_iff : (mkPMFReal (runningExampleRow u) (runningExampleRow_nonneg u)
        (runningExampleRow_sum u) w ≠ 0) ↔ 0 < runningExampleRow u w := by
      rw [← mkPMFReal_toReal (runningExampleRow u) (runningExampleRow_nonneg u)
        (runningExampleRow_sum u) w, ENNReal.toReal_pos_iff]
      exact ⟨fun h => ⟨pos_iff_ne_zero.mpr h, PMF.apply_lt_top _ _⟩, fun h => ne_of_gt h.1⟩
    rw [hpos_iff]
    fin_cases u <;> fin_cases w <;> simp_all [runningExampleRow]

/-- Joint non-vacuity witness on the paper's 6-vertex running example (`main.tex:566–652`):
`runningExampleArena` satisfies `HasRationalTransitions runningExampleArena 10`,
`deltaMin runningExampleArena ≤ 1 / 2`, and instantiates `polynomial_size_reduction` and
`direct_reduction_eve` / `direct_reduction_adam` simultaneously. -/
theorem running_example_witness (p : Fin 6 → ℕ) :
    HasRationalTransitions runningExampleArena 10 ∧
    deltaMin runningExampleArena ≤ 1 / 2 ∧
    ∃ (p' : Fin 6 → ℕ) (B : ℕ) (hB : 2 ≤ B),
      (∀ v : Fin 6, p' v < 12) ∧
      parityObjective runningExampleArena p' = parityObjective runningExampleArena p ∧
      let α : ℕ → ℝ := fun k => (1 / (B : ℝ)) ^ (k + 1)
      have hα0 : ∀ k, 0 < α k := fun k => pow_pos (by positivity) (k + 1)
      have hα1 : ∀ k, α k < 1 := fun k =>
        pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).mpr (by exact_mod_cast hB))
          (Nat.succ_ne_zero k)
      (∀ σt : PureMemorylessEve (gadgetArena runningExampleArena p' α hα0 hα1),
        (∀ x, IsOptimalEve (gadgetArena runningExampleArena p' α hα0 hα1)
          (reachObjective (gadgetArena runningExampleArena p' α hα0 hα1) {.win})
          σt.toStrategy x) →
        ∀ v, IsOptimalEve runningExampleArena (parityObjective runningExampleArena p)
          ((liftPureEve runningExampleArena p' α hα0 hα1).symm σt).toStrategy v) ∧
      ((gadgetBinarySize 6 10 12 B : ℝ) ≤ 120 * (6 : ℝ) ^ 5 * Real.logb 2 (10 : ℝ)) := by
  have hrand : ∀ u w : Fin 6, randProb runningExampleArena u w = runningExampleRow u w := by
    intro u w
    rw [randProb_eq]
    exact mkPMFReal_toReal (runningExampleRow u) (runningExampleRow_nonneg u)
      (runningExampleRow_sum u) w
  have hrat : HasRationalTransitions runningExampleArena 10 := by
    intro u w _
    rw [hrand u w]
    dsimp only [runningExampleRow]
    split_ifs <;> first
      | (refine ⟨9, 10, ?_, ?_, ?_, ?_⟩ <;> (norm_num; done))
      | (refine ⟨1, 10, ?_, ?_, ?_, ?_⟩ <;> (norm_num; done))
      | (refine ⟨1, 2, ?_, ?_, ?_, ?_⟩ <;> (norm_num; done))
      | (refine ⟨1, 1, ?_, ?_, ?_, ?_⟩ <;> (norm_num; done))
      | (refine ⟨0, 1, ?_, ?_, ?_, ?_⟩ <;> norm_num)
  have hδhalf : deltaMin runningExampleArena ≤ 1 / 2 := by
    have h01 : randProb runningExampleArena 0 1 = 1 / 10 := by
      rw [hrand]; simp [runningExampleRow]
    have hle := deltaMin_le_randProb runningExampleArena (u := 0) (w := 1) rfl (by linarith)
    linarith
  obtain ⟨p', B, hB, hp'_lt, hp'_obj, hcross, heven, hodd, hsize⟩ :=
    polynomial_size_reduction runningExampleArena p (by norm_num : 1 ≤ 10) hrat hδhalf
  refine ⟨hrat, hδhalf, p', B, hB, by simpa using hp'_lt, hp'_obj, ?_, ?_⟩
  · intro σt hσt v
    rw [← hp'_obj]
    exact direct_reduction_eve runningExampleArena p' (by norm_num : 1 ≤ 10) hrat _ _ _
      hcross heven hodd σt hσt v
  · simpa using hsize

end RunningExampleWitness

end

end Papers.arxiv_2506_06223

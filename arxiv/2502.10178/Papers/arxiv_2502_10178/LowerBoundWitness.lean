module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10178.WitnessTrace

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Dirichlet.Marginal

/-!
# Explicit Witness for Finite-State Recurrent High-Probability Convergence

Constructs an explicit finite-state time-varying recurrent architecture `(h, g, s₀)` satisfying
`FiniteStateRecurrentHighProbConvergence k ε h g s₀` for any `1 ≤ k` and `0 < ε`,
establishing joint non-vacuity of the hypothesis in `recurrent_card_state_lower_bound` and
`recurrent_lower_bound_high_prob` (`LowerBound.lean`).

## Main declaration

- `exists_high_prob_finiteStateRecurrent_witness`: for every `1 ≤ k` and `0 < ε`,
  constructs `S` (`[Fintype S]`, `[Nonempty S]`), `(h, g, s₀)` satisfying
  `FiniteStateRecurrentHighProbConvergence k ε h g s₀`.

## Source correspondence

Supports the repaired high-probability formulation of Theorem 2
(`theory.tex:84-103`) in `Papers/arxiv_2502_10178/LowerBound.lean`.
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-! ### Epoch committed accuracy bound -/

private lemma one_sub_pow_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M : ℕ) :
    (1 - x) ^ M ≤ 1 / (1 + (M : ℝ) * x) := by
  have h1 : 1 + (M : ℝ) * x ≤ (1 + x) ^ M := by
    simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) M
  have h2 : (1 - x) * (1 + x) ≤ 1 := by nlinarith [sq_nonneg x]
  have h3 : (1 - x) ^ M * (1 + x) ^ M ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) h2
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) M)).trans h3

private lemma one_add_pow_ge_quad {a : ℝ} (ha : 0 ≤ a) :
    ∀ m : ℕ, 1 + (m : ℝ) * a + ((m * (m - 1) : ℕ) : ℝ) / 2 * a ^ 2 ≤ (1 + a) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := one_add_pow_ge_quad ha m
    have hcoeff : ((m * (m - 1) : ℕ) : ℝ) / 2 + (m : ℝ) = (((m + 1) * m : ℕ) : ℝ) / 2 := by
      have hid : m * (m - 1) + 2 * m = (m + 1) * m := by
        cases m with | zero => rfl | succ n => simp; ring
      have : ((m * (m - 1) : ℕ) : ℝ) + 2 * (m : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by
        exact_mod_cast hid
      linarith
    have hnn : 0 ≤ ((m * (m - 1) : ℕ) : ℝ) / 2 * a ^ 3 := by positivity
    have hstep := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + a)
    rw [← pow_succ] at hstep
    calc 1 + ((m + 1 : ℕ) : ℝ) * a + (((m + 1) * ((m + 1) - 1) : ℕ) : ℝ) / 2 * a ^ 2
        = 1 + ((m : ℝ) + 1) * a + (((m + 1) * m : ℕ) : ℝ) / 2 * a ^ 2 := by
          push_cast; simp
      _ = (1 + (m : ℝ) * a + ((m * (m - 1) : ℕ) : ℝ) / 2 * a ^ 2) * (1 + a) -
            ((m * (m - 1) : ℕ) : ℝ) / 2 * a ^ 3 := by
          rw [← hcoeff]; ring
      _ ≤ (1 + a) ^ (m + 1) - 0 := sub_le_sub hstep hnn
      _ = (1 + a) ^ (m + 1) := sub_zero _

private lemma two_m_mul_rho_pow_le {B m : ℕ} (hB : 3 ≤ B) (hm : 2 ≤ m) :
    2 * (m : ℝ) * ((4 * (B : ℝ)) / (4 * (B : ℝ) + 1)) ^ m ≤ 64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hsub]; exact_mod_cast (by omega : 0 < m - 1)
  set a : ℝ := 1 / (4 * (B : ℝ))
  have h1a : 1 + a = (4 * (B : ℝ) + 1) / (4 * (B : ℝ)) := by dsimp [a]; field_simp
  have hquad := one_add_pow_ge_quad (by positivity : 0 ≤ a) m
  have hmm1 : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hden : (m : ℝ) * ((m : ℝ) - 1) / (32 * (B : ℝ) ^ 2) ≤ (1 + a) ^ m := by
    have hlin : (m : ℝ) * ((m : ℝ) - 1) / (32 * (B : ℝ) ^ 2) =
        ((m * (m - 1) : ℕ) : ℝ) / 2 * a ^ 2 := by rw [hmm1]; dsimp [a]; ring
    linarith [show 0 ≤ 1 + (m : ℝ) * a by positivity]
  have hinv : ((4 * (B : ℝ)) / (4 * (B : ℝ) + 1)) ^ m ≤
      32 * (B : ℝ) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) := by
    rw [show (4 * (B : ℝ)) / (4 * (B : ℝ) + 1) = (1 + a)⁻¹ by rw [h1a, inv_div], inv_pow,
      inv_le_iff_one_le_mul₀ (by positivity)]
    calc 1 = (32 * (B : ℝ) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) *
          ((m : ℝ) * ((m : ℝ) - 1) / (32 * (B : ℝ) ^ 2)) := by field_simp
      _ ≤ (32 * (B : ℝ) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) * (1 + a) ^ m :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  calc 2 * (m : ℝ) * ((4 * (B : ℝ)) / (4 * (B : ℝ) + 1)) ^ m
      ≤ 2 * (m : ℝ) * (32 * (B : ℝ) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1) := by field_simp; ring

private lemma epoch_committed_bad_le {k B m : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B) (hm : 2 ≤ m)
    (hB0 : 0 < B) {c : ℝ} (hc_lo : 1 / ((m : ℝ) + 10) ≤ c) (hc_hi : c ≤ 1 / 2)
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (hP : ∀ v, P v 1 ∈ Set.Icc c (1 - c)) :
    (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P (epochStart k B (m + 1))).toMeasure
        {x : Fin (epochStart k B (m + 1)) → Bool | ∃ u : Fin k → Bool,
          1 / (B : ℝ) < |(((runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0)
            (epochStart k B (m + 1)) x).committed u : ℕ) + 1 : ℝ) / (B : ℝ) - P u 1|} ≤
      ENNReal.ofReal ((2 ^ k : ℝ) * 96 * (B : ℝ) ^ 3 / ((m : ℝ) - 1)) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB0
  have hm1 : 1 ≤ m := by omega
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc_lo
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hsub]; exact_mod_cast (by omega : 0 < m - 1)
  set ρ : ℝ := (4 * (B : ℝ)) / (4 * (B : ℝ) + 1)
  have hρ0 : 0 ≤ ρ := by positivity
  have h1m_le : (1 - c ^ (k + 1)) ^ witnessM k B m ≤ 1 / (1 + 4 * (B : ℝ)) := by
    have hMc : 4 * (B : ℝ) ≤ (witnessM k B m : ℝ) * c ^ (k + 1) := by
      have hpow : 1 / ((m : ℝ) + 10) ^ (k + 1) ≤ c ^ (k + 1) := by
        simpa [one_div_pow] using pow_le_pow_left₀ (by positivity) hc_lo (k + 1)
      have hM_eq : (witnessM k B m : ℝ) = 4 * (B : ℝ) * ((m : ℝ) + 10) ^ (k + 1) := by
        rw [witnessM_def]; push_cast; rfl
      calc 4 * (B : ℝ) =
            (4 * (B : ℝ) * ((m : ℝ) + 10) ^ (k + 1)) * (1 / ((m : ℝ) + 10) ^ (k + 1)) := by
              field_simp
        _ ≤ (witnessM k B m : ℝ) * c ^ (k + 1) := by
            rw [hM_eq]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
    exact (one_sub_pow_le_one_add (pow_nonneg hc0.le _)
      (pow_le_one₀ hc0.le (by linarith)) _).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hq_factor : ρ ≤ 1 - (1 - c ^ (k + 1)) ^ witnessM k B m := by
    have : 1 - 1 / (1 + 4 * (B : ℝ)) = ρ := by dsimp [ρ]; field_simp; ring
    linarith
  let t_end := epochStart k B (m + 1)
  let ν := PMF.uniformFintype (Fin k → Bool)
  have hka : ∀ (u : Fin k → Bool) (b : Fin (B - 1)),
      k ≤ epochStart k B m + slotOffset k B m (Fintype.equivFin (Fin k → Bool) u).1 b.1 :=
    fun _ _ ↦ by
      have := (epochStart_strictMono hk hB).monotone hm1
      rw [epochStart_one] at this; omega
  have hle : ∀ (u : Fin k → Bool) (b : Fin (B - 1)),
      epochStart k B m + slotOffset k B m (Fintype.equivFin (Fin k → Bool) u).1 b.1 +
        witnessN B m (b.1 + 1) * witnessTrialLen k B m ≤ t_end := fun u b ↦ by
    have := slot_in_epoch_le (k := k) (B := B) hm1 u b
    have : t_end = epochStart k B m + witnessEpochLen k B m := epochStart_succ k B m
    omega
  let ev (u : Fin k → Bool) (b : Fin (B - 1)) (x : Fin t_end → Bool) : Bool :=
    anyTrialPasses u m (witnessW k B m)
      (lastContext k _ (hka u b) (fun i ↦ x ⟨i.1,
        lt_of_lt_of_le i.2 (le_trans (Nat.le_add_right _ _) (hle u b))⟩))
      (witnessN B m (b.1 + 1))
      (fun i ↦ x ⟨epochStart k B m + slotOffset k B m (Fintype.equivFin (Fin k → Bool) u).1 b.1 +
          i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 _) (hle u b)⟩)
  let E_set : (Fin k → Bool) → Fin (B - 1) → Set (Fin t_end → Bool) := fun u b ↦
    if P u 1 < (b.1 + 1 : ℝ) / (B : ℝ) then {x | ev u b x = true}
    else if (b.1 + 2 : ℝ) / (B : ℝ) < P u 1 then {x | ev u b x = false}
    else ∅
  have hsub : {x : Fin t_end → Bool | ∃ u, 1 / (B : ℝ) < |(((runRecurrent (witnessH k B hB0)
        (witnessS₀ k B hB0) t_end x).committed u : ℕ) + 1 : ℝ) / (B : ℝ) - P u 1|} ⊆
      ⋃ p : (Fin k → Bool) × Fin (B - 1), E_set p.1 p.2 := by
    intro x ⟨u, hu⟩
    set s_end := runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) t_end x
    have hspec := runRecurrent_epoch_committed_spec hk hB hm1 hB0 x u
    dsimp only at hspec
    rcases lt_abs.mp hu with hhi | hlo
    · have hp_lt : P u 1 < ((s_end.committed u : ℕ) : ℝ) / (B : ℝ) := by
        rw [lt_div_iff₀ hB_pos]
        have hhi' : 1 / (B : ℝ) * (B : ℝ) <
            (((s_end.committed u : ℕ) + 1 : ℝ) / (B : ℝ) - P u 1) * (B : ℝ) :=
          mul_lt_mul_of_pos_right hhi hB_pos
        rw [div_mul_cancel₀ _ hB_pos.ne', sub_mul, div_mul_cancel₀ _ hB_pos.ne'] at hhi'
        linarith
      have hj_pos : 1 ≤ (s_end.committed u : ℕ) := by
        by_contra h0; have h0' : (s_end.committed u : ℕ) = 0 := by omega
        rw [h0', Nat.cast_zero, zero_div] at hp_lt; linarith [(hP u).1]
      obtain ⟨b, hb_eq, hb_pass⟩ := hspec.1 hj_pos
      refine Set.mem_iUnion.mpr ⟨(u, b), ?_⟩
      have hcond : P u 1 < (b.1 + 1 : ℝ) / (B : ℝ) := by
        rw [← hb_eq] at hp_lt; push_cast at hp_lt ⊢; exact hp_lt
      simp only [E_set, hcond, ↓reduceIte]; exact hb_pass
    · have hp_gt : (((s_end.committed u : ℕ) : ℝ) + 2) / (B : ℝ) < P u 1 := by
        have hlo' : 1 / (B : ℝ) * (B : ℝ) <
            (P u 1 - ((s_end.committed u : ℕ) + 1 : ℝ) / (B : ℝ)) * (B : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith) hB_pos
        rw [div_mul_cancel₀ _ hB_pos.ne', sub_mul, div_mul_cancel₀ _ hB_pos.ne'] at hlo'
        rw [div_lt_iff₀ hB_pos]; linarith
      have hj_lt : (s_end.committed u : ℕ) + 2 < B := by
        have hp1 : P u 1 ≤ 1 := (hP u).2.trans (by linarith)
        have : (((s_end.committed u : ℕ) + 2 : ℕ) : ℝ) / (B : ℝ) < 1 := by
          push_cast; exact hp_gt.trans_le hp1
        rw [div_lt_one hB_pos] at this; exact_mod_cast this
      let b : Fin (B - 1) := ⟨(s_end.committed u : ℕ), by omega⟩
      refine Set.mem_iUnion.mpr ⟨(u, b), ?_⟩
      have hcond1 : ¬ (P u 1 < (b.1 + 1 : ℝ) / (B : ℝ)) := by
        have hle1 : (b.1 + 1 : ℝ) / (B : ℝ) ≤ (b.1 + 2 : ℝ) / (B : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hB_pos.le
        exact not_lt.mpr (hle1.trans hp_gt.le)
      have hcond2 : (b.1 + 2 : ℝ) / (B : ℝ) < P u 1 := hp_gt
      simp only [E_set, hcond1, hcond2, ↓reduceIte]
      change ev u b x = false
      by_contra hne
      have ht : ev u b x = true := Bool.eq_true_of_not_eq_false hne
      have hle_j : b.1 + 1 ≤ (s_end.committed u : ℕ) := hspec.2 b ht
      dsimp [b] at hle_j; omega
  have hpair : ∀ (u : Fin k → Bool) (b : Fin (B - 1)),
      (markovSeqPMF k ν P t_end).toMeasure (E_set u b) ≤
        ENNReal.ofReal (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1)) := by
    intro u b
    have hP01 : ∀ v, P v 1 ∈ Set.Icc 0 1 := fun v ↦
      ⟨hc0.le.trans (hP v).1, (hP v).2.trans (by linarith)⟩
    by_cases h1 : P u 1 < (b.1 + 1 : ℝ) / (B : ℝ)
    · simp only [E_set, h1, ↓reduceIte]
      have hp_ρ : P u 1 ≤ ρ := by
        have hb1 : (b.1 + 1 : ℝ) / (B : ℝ) ≤ ((B : ℝ) - 1) / (B : ℝ) := by
          apply div_le_div_of_nonneg_right _ hB_pos.le
          have hsub : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [← hsub]
          exact_mod_cast (by omega : b.1 + 1 ≤ B - 1)
        have hBρ : ((B : ℝ) - 1) / (B : ℝ) ≤ ρ := by
          dsimp [ρ]; rw [div_le_div_iff₀ hB_pos (by positivity)]; nlinarith
        exact h1.le.trans (hb1.trans hBρ)
      have hrat_ρ : (2 * (B : ℝ)) * P u 1 / (2 * (b.1 : ℝ) + 3) ≤ ρ := by
        have h2b3_pos : (0 : ℝ) < 2 * (b.1 : ℝ) + 3 := by positivity
        have hlt2 : (2 * (B : ℝ)) * P u 1 ≤ 2 * (b.1 : ℝ) + 2 := by
          have h1' : P u 1 * (B : ℝ) < (b.1 + 1 : ℝ) := (lt_div_iff₀ hB_pos).mp h1
          linarith
        have h2b_le : (2 * (b.1 : ℝ) + 2) / (2 * (b.1 : ℝ) + 3) ≤ ρ := by
          dsimp [ρ]; rw [div_le_div_iff₀ h2b3_pos (by positivity)]
          have hb_le : (b.1 : ℝ) ≤ (B : ℝ) - 2 := by
            have hsub : ((B - 2 : ℕ) : ℝ) = (B : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
            rw [← hsub]
            exact_mod_cast (by omega : b.1 ≤ B - 2)
          nlinarith
        exact ((div_le_div_of_nonneg_right hlt2 h2b3_pos.le).trans h2b_le)
      have hNb_le : (witnessN B m (b.1 + 1) : ℝ) * P u 1 ^ m ≤
          2 * (m : ℝ) * ρ ^ m := by
        have hN_le : (witnessN B m (b.1 + 1) : ℝ) ≤
            (m : ℝ) * (((2 * (B : ℝ)) / (2 * (b.1 : ℝ) + 3)) ^ m + 1) := by
          rw [witnessN_def]; push_cast
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hdiv : (((2 * B) ^ m / (2 * (b.1 + 1) + 1) ^ m : ℕ) : ℝ) ≤
              (((2 * B) ^ m : ℕ) : ℝ) / (((2 * (b.1 + 1) + 1) ^ m : ℕ) : ℝ) :=
            Nat.cast_div_le
          have hdiv' : (((2 * B) ^ m / (2 * (b.1 + 1) + 1) ^ m : ℕ) : ℝ) ≤
              ((2 * (B : ℝ)) / (2 * (b.1 : ℝ) + 3)) ^ m := by
            rw [div_pow]; convert hdiv using 2 <;> push_cast <;> ring
          linarith
        have hrat_nn : 0 ≤ (2 * (B : ℝ)) * P u 1 / (2 * (b.1 : ℝ) + 3) :=
          div_nonneg (mul_nonneg (by positivity) (hP01 u).1) (by positivity)
        calc (witnessN B m (b.1 + 1) : ℝ) * P u 1 ^ m
            ≤ (m : ℝ) * (((2 * (B : ℝ)) / (2 * (b.1 : ℝ) + 3)) ^ m + 1) * P u 1 ^ m :=
              mul_le_mul_of_nonneg_right hN_le (pow_nonneg (hP01 u).1 m)
          _ = (m : ℝ) * (((2 * (B : ℝ)) * P u 1 / (2 * (b.1 : ℝ) + 3)) ^ m + P u 1 ^ m) := by
              rw [mul_assoc (m : ℝ), add_mul, one_mul, ← mul_pow, div_mul_eq_mul_div]
          _ ≤ (m : ℝ) * (ρ ^ m + ρ ^ m) := mul_le_mul_of_nonneg_left
              (add_le_add (pow_le_pow_left₀ hrat_nn hrat_ρ m)
                (pow_le_pow_left₀ (hP01 u).1 hp_ρ m)) (by positivity)
          _ = 2 * (m : ℝ) * ρ ^ m := by ring
      refine (markovSeqPMF_subblock_le (hka u b) (hle u b) ν P
        (fun ctx z ↦ anyTrialPasses u m (witnessW k B m) ctx (witnessN B m (b.1 + 1)) z)
        (fun ctx ↦ (sum_anyTrialPasses_le P hP01 u m (witnessW k B m) _ ctx).trans
          (hNb_le.trans (two_m_mul_rho_pow_le hB hm)))).trans_eq rfl
    · by_cases h2 : (b.1 + 2 : ℝ) / (B : ℝ) < P u 1
      · simp only [E_set, h1, ↓reduceIte, h2]
        have hq_ge : (2 * (b.1 : ℝ) + 3) / (2 * (B : ℝ)) ≤
            P u 1 * (1 - (1 - c ^ (k + 1)) ^ witnessM k B m) := by
          have hb_le : (b.1 : ℝ) ≤ (B : ℝ) - 2 := by
            have hsub : ((B - 2 : ℕ) : ℝ) = (B : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
            rw [← hsub]
            exact_mod_cast (by omega : b.1 ≤ B - 2)
          have h12 : ((2 * (b.1 : ℝ) + 3) / (2 * (B : ℝ))) ≤
              ((b.1 + 2 : ℝ) / (B : ℝ)) * ρ := by
            dsimp [ρ]; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          exact h12.trans (mul_le_mul h2.le hq_factor hρ0 (le_trans (by positivity) h2.le))
        have hm_le_prod : (m : ℝ) ≤ (witnessN B m (b.1 + 1) : ℝ) *
            (P u 1 * (1 - (1 - c ^ (k + 1)) ^ witnessM k B m)) ^ m := by
          have hq_pow : ((2 * (b.1 : ℝ) + 3) / (2 * (B : ℝ))) ^ m ≤
              (P u 1 * (1 - (1 - c ^ (k + 1)) ^ witnessM k B m)) ^ m :=
            pow_le_pow_left₀ (by positivity) hq_ge m
          have hN_ge : (m : ℝ) * ((2 * (B : ℝ)) / (2 * (b.1 : ℝ) + 3)) ^ m ≤
              (witnessN B m (b.1 + 1) : ℝ) := by
            rw [witnessN_def]; push_cast
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hlt : (2 * B) ^ m < ((2 * B) ^ m / (2 * (b.1 + 1) + 1) ^ m + 1) *
                (2 * (b.1 + 1) + 1) ^ m := by
              have := Nat.lt_mul_div_succ ((2 * B) ^ m)
                (by positivity : 0 < (2 * (b.1 + 1) + 1) ^ m)
              linarith [Nat.div_add_mod ((2 * B) ^ m) ((2 * (b.1 + 1) + 1) ^ m),
                Nat.mod_lt ((2 * B) ^ m) (by positivity : 0 < (2 * (b.1 + 1) + 1) ^ m)]
            have hlt_r : ((2 * (B : ℝ)) ^ m : ℝ) <
                ((((2 * B) ^ m / (2 * (b.1 + 1) + 1) ^ m : ℕ) : ℝ) + 1) *
                  ((2 * (b.1 : ℝ) + 3) ^ m : ℝ) := by
              exact_mod_cast hlt
            rw [div_pow, div_le_iff₀ (by positivity)]
            exact hlt_r.le
          calc (m : ℝ) = (m : ℝ) * ((2 * (B : ℝ)) / (2 * (b.1 : ℝ) + 3)) ^ m *
                ((2 * (b.1 : ℝ) + 3) / (2 * (B : ℝ))) ^ m := by
                rw [div_pow, div_pow]; field_simp
            _ ≤ (witnessN B m (b.1 + 1) : ℝ) *
                (P u 1 * (1 - (1 - c ^ (k + 1)) ^ witnessM k B m)) ^ m :=
                mul_le_mul hN_ge hq_pow (by positivity) (by positivity)
        have hq_nn : 0 ≤ P u 1 * (1 - (1 - c ^ (k + 1)) ^ witnessM k B m) :=
          le_trans (by positivity) hq_ge
        have hck0 : 0 ≤ c ^ (k + 1) := pow_nonneg hc0.le (k + 1)
        have hck1 : c ^ (k + 1) ≤ 1 := pow_le_one₀ hc0.le (by linarith)
        have h1ck_nn : 0 ≤ 1 - c ^ (k + 1) := sub_nonneg.mpr hck1
        have h1ck_le1 : 1 - c ^ (k + 1) ≤ 1 := sub_le_self 1 hck0
        have hpow_le1 : (1 - c ^ (k + 1)) ^ witnessM k B m ≤ 1 := pow_le_one₀ h1ck_nn h1ck_le1
        have hq_le1 : P u 1 * (1 - (1 - c ^ (k + 1)) ^ witnessM k B m) ≤ 1 :=
          (mul_le_mul (hP01 u).2 (sub_le_self _ (pow_nonneg h1ck_nn _))
            (sub_nonneg.mpr hpow_le1) zero_le_one).trans_eq (one_mul 1)
        have hpow_le : (1 - (P u 1 * (1 - (1 - c ^ (k + 1)) ^ witnessM k B m)) ^ m) ^
              witnessN B m (b.1 + 1) ≤ 64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1) := by
          refine (one_sub_pow_le_one_add (pow_nonneg hq_nn m) (pow_le_one₀ hq_nn hq_le1) _).trans ?_
          have h1m : 1 / (1 + (m : ℝ)) ≤ 64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1) := by
            rw [div_le_div_iff₀ (by positivity) hm_sub_pos]
            have hB1 : (1 : ℝ) ≤ 64 * (B : ℝ) ^ 2 := by
              have hB3_r : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
              nlinarith
            nlinarith
          exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans h1m
        have hnot_eq : {x : Fin t_end → Bool | ev u b x = false} =
            {x : Fin t_end → Bool | (! anyTrialPasses u m (witnessW k B m)
              (lastContext k _ (hka u b) (fun i ↦ x ⟨i.1,
                lt_of_lt_of_le i.2 (le_trans (Nat.le_add_right _ _) (hle u b))⟩))
              (witnessN B m (b.1 + 1))
              (fun i ↦ x ⟨epochStart k B m +
                slotOffset k B m (Fintype.equivFin (Fin k → Bool) u).1 b.1 + i.1,
                lt_of_lt_of_le (Nat.add_lt_add_left i.2 _) (hle u b)⟩)) = true} := by
          ext x; simp [ev]
        rw [hnot_eq]
        refine (markovSeqPMF_subblock_le (hka u b) (hle u b) ν P
          (fun ctx z ↦ ! anyTrialPasses u m (witnessW k B m) ctx (witnessN B m (b.1 + 1)) z)
          (fun ctx ↦ ?_)).trans (ENNReal.ofReal_le_ofReal hpow_le)
        · simp only [Bool.not_eq_true']
          exact sum_not_anyTrialPasses_le hc0.le hc_hi hP u m (witnessM k B m) _ ctx
      · simp [E_set, h1, h2]
  calc (markovSeqPMF k ν P t_end).toMeasure {x | ∃ u, 1 / (B : ℝ) < |(((runRecurrent
          (witnessH k B hB0) (witnessS₀ k B hB0) t_end x).committed u : ℕ) + 1 : ℝ) / (B : ℝ) -
          P u 1|}
      ≤ (markovSeqPMF k ν P t_end).toMeasure (⋃ p : (Fin k → Bool) × Fin (B - 1), E_set p.1 p.2) :=
        measure_mono hsub
    _ ≤ ∑' p : (Fin k → Bool) × Fin (B - 1), (markovSeqPMF k ν P t_end).toMeasure (E_set p.1 p.2) :=
        measure_iUnion_le _
    _ = ∑ p : (Fin k → Bool) × Fin (B - 1), (markovSeqPMF k ν P t_end).toMeasure (E_set p.1 p.2) :=
        tsum_fintype _
    _ ≤ ∑ _ : (Fin k → Bool) × Fin (B - 1), ENNReal.ofReal (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1)) :=
        Finset.sum_le_sum fun p _ ↦ hpair p.1 p.2
    _ = ENNReal.ofReal ((2 ^ k : ℝ) * ((B - 1 : ℕ) : ℝ) *
          (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin k, Fintype.card_fin (B - 1), nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ENNReal.ofReal ((2 ^ k : ℝ) * 96 * (B : ℝ) ^ 3 / ((m : ℝ) - 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hBm1 : ((B - 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast Nat.sub_le B 1
        have h64 : (2 ^ k : ℝ) * ((B - 1 : ℕ) : ℝ) * (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1)) ≤
            (2 ^ k : ℝ) * (B : ℝ) * (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBm1 (by positivity)) (by positivity)
        have h96 : (2 ^ k : ℝ) * (B : ℝ) * (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1)) ≤
            (2 ^ k : ℝ) * 96 * (B : ℝ) ^ 3 / ((m : ℝ) - 1) := by
          rw [show (2 ^ k : ℝ) * (B : ℝ) * (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1)) =
            (2 ^ k : ℝ) * 64 * (B : ℝ) ^ 3 / ((m : ℝ) - 1) by ring]
          have hnn : (0 : ℝ) ≤ (2 ^ k : ℝ) * (B : ℝ) ^ 3 := by positivity
          exact div_le_div_of_nonneg_right (by linarith) hm_sub_pos.le
        exact h64.trans h96

/-! ### Explicit finite-state recurrent witness theorem -/

private lemma dirichletKernelPrior_map_eval_one' (k : ℕ) :
    (dirichletKernelPrior k 1).map
        (fun (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) u ↦ P u 1) =
      Measure.pi (fun _ : Fin k → Bool ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
  have hφ : Measurable φ := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable
  have h1 : (TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))).map φ =
      TauCeti.Probability.uniformMeasure 0 1 := by
    change (TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))).map (fun x ↦ x 1) = _
    rw [TauCeti.Probability.map_eval_dirichletMeasure (fun _ ↦ zero_lt_one) 1]
    have hsum : (∑ j : Fin 2 with j ≠ 1, (1 : ℝ)) = 1 := by
      rw [Finset.sum_filter, Fin.sum_univ_two]; norm_num
    rw [hsum, TauCeti.Probability.betaMeasure_one_one]
  have hsf : ∀ _ : Fin k → Bool,
      SigmaFinite ((TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))).map φ) :=
    fun _ ↦ by rw [h1]; infer_instance
  rw [dirichletKernelPrior_def]
  have hmp := @Measure.pi_map_pi (Fin k → Bool) _ (fun _ ↦ EuclideanSpace ℝ (Fin 2))
    (fun _ ↦ ℝ) _ (fun _ ↦ TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))) _
    (fun _ ↦ φ) hsf (fun _ ↦ hφ.aemeasurable)
  simpa [φ, h1] using hmp

/-- Explicit finite-state time-varying recurrent witness establishing joint non-vacuity of
`FiniteStateRecurrentHighProbConvergence` for every `1 ≤ k` and `0 < ε`. -/
public theorem exists_high_prob_finiteStateRecurrent_witness {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ)
      (s₀ : S), FiniteStateRecurrentHighProbConvergence k ε h g s₀ := by
  let B := Nat.ceil (4 / ε) + 3
  have hB3 : 3 ≤ B := by omega
  have hB0 : 0 < B := by omega
  have hB_real : (0 : ℝ) < B := by exact_mod_cast hB0
  have hinvB : 1 / (B : ℝ) ≤ ε / 4 := by
    have h1 : 4 / ε ≤ (B : ℝ) := (Nat.le_ceil (4 / ε)).trans
      (by exact_mod_cast (by omega : Nat.ceil (4 / ε) ≤ B))
    rw [div_le_iff₀ hε0] at h1
    rw [div_le_div_iff₀ hB_real (by norm_num : (0 : ℝ) < 4)]; linarith
  let : Fintype ProbeState := Fintype.ofEquiv (Fin 3) probeStateEquiv.symm
  let instS : Fintype (RecurrentEstState k B) :=
    Fintype.ofEquiv _ (recurrentEstStateEquiv k B).symm
  refine ⟨RecurrentEstState k B, instS, ⟨witnessS₀ k B hB0⟩,
    witnessH k B hB0, witnessG k B, witnessS₀ k B hB0, ?_⟩
  rw [finiteStateRecurrentHighProbConvergence_iff]
  intro δ hδ
  let c : ℝ := min (1 / 12) (δ / (3 * (2 : ℝ) ^ (k + 1)))
  have hc0 : 0 < c := by positivity
  have hc12 : c ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hc_δ : (2 : ℝ) ^ (k + 1) * c ≤ δ / 3 := by
    calc (2 : ℝ) ^ (k + 1) * c ≤ (2 : ℝ) ^ (k + 1) * (δ / (3 * (2 : ℝ) ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = δ / 3 := by field_simp
  let m'₀ := max 2 (max (Nat.ceil (1 / c)) (Nat.ceil ((2 ^ k : ℝ) * 288 * (B : ℝ) ^ 3 / δ) + 2))
  let m₀ := m'₀ + 1
  obtain ⟨T_lln, hT_lln_k, hT_lln⟩ :=
    laplacianProb_bad_measure_le hk hc0 hc12 (by positivity : 0 < ε / 2) (by positivity : 0 < δ / 3)
  refine ⟨max T_lln (epochStart k B m₀), fun t htT ht_k ↦ ?_⟩
  have ht_lln : T_lln ≤ t := (le_max_left _ _).trans htT
  have hkt : k ≤ t := hT_lln_k.trans ht_lln
  have ht_ep : epochStart k B m₀ ≤ t + k := ((le_max_right _ _).trans htT).trans (by omega)
  let m := epochIndex k B (t + k)
  obtain ⟨hlo, hhi⟩ := epochIndex_spec hk hB3 (t + k)
  have hm_ge : m₀ ≤ m := by
    by_contra hlt
    have hm_le : m + 1 ≤ m₀ := by omega
    have hsm : epochStart k B (m + 1) ≤ epochStart k B m₀ :=
      (epochStart_strictMono hk hB3).monotone hm_le
    have hlt_tk : t + k < epochStart k B m₀ := lt_of_lt_of_le hhi hsm
    exact absurd ht_ep (not_le.mpr hlt_tk)
  obtain ⟨m', hm'_succ⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hm'_eq : m = m' + 1 := hm'_succ
  change epochStart k B m ≤ t + k at hlo
  change t + k < epochStart k B (m + 1) at hhi
  rw [hm'_eq] at hm_ge hlo hhi
  have hm'_ge : m'₀ ≤ m' := by omega
  have hm'2 : 2 ≤ m' := (le_max_left _ _).trans hm'_ge
  have hc_lo : 1 / ((m' : ℝ) + 10) ≤ c := by
    have h1c : 1 / c ≤ (m' : ℝ) := (Nat.le_ceil (1 / c)).trans
      (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hm'_ge)
    have h1c' : 1 / c ≤ (m' : ℝ) + 10 := h1c.trans (by linarith)
    exact (one_div_le hc0 (by positivity)).mp h1c'
  have h_ep_err : (2 ^ k : ℝ) * 96 * (B : ℝ) ^ 3 / ((m' : ℝ) - 1) ≤ δ / 3 := by
    have hm1_pos : (0 : ℝ) < (m' : ℝ) - 1 := by
      have hsub : ((m' - 1 : ℕ) : ℝ) = (m' : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← hsub]; exact_mod_cast (by omega : 0 < m' - 1)
    have hceil : (2 ^ k : ℝ) * 288 * (B : ℝ) ^ 3 / δ ≤ (m' : ℝ) - 1 := by
      have h1 : Nat.ceil ((2 ^ k : ℝ) * 288 * (B : ℝ) ^ 3 / δ) + 2 ≤ m' :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hm'_ge
      have h2 : (Nat.ceil ((2 ^ k : ℝ) * 288 * (B : ℝ) ^ 3 / δ) : ℝ) ≤ (m' : ℝ) - 1 := by
        have hsub : ((m' - 1 : ℕ) : ℝ) = (m' : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← hsub]
        exact_mod_cast (by omega : Nat.ceil ((2 ^ k : ℝ) * 288 * (B : ℝ) ^ 3 / δ) ≤ m' - 1)
      exact (Nat.le_ceil _).trans h2
    rw [div_le_iff₀ hm1_pos]
    rw [div_le_iff₀ hδ] at hceil; linarith
  let Φ : ((Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) → (Fin k → Bool) → ℝ := fun P u ↦ P u 1
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun u ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable.comp (measurable_pi_apply u)
  let EcSet : Set ((Fin k → Bool) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc c (1 - c)
  have hEcSet : MeasurableSet EcSet := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let Ec := Φ ⁻¹' EcSet
  have hEc : MeasurableSet Ec := hΦ hEcSet
  have h12c : 0 ≤ 1 - 2 * c := by
    have : c ≤ 1 / 12 := min_le_left _ _
    linarith
  have hEc_meas : dirichletKernelPrior k 1 Ec = ENNReal.ofReal ((1 - 2 * c) ^ (2 ^ k)) := by
    rw [← Measure.map_apply hΦ hEcSet, dirichletKernelPrior_map_eval_one', Measure.pi_pi]
    have hcoord : TauCeti.Probability.uniformMeasure 0 1 (Set.Icc c (1 - c)) =
        ENNReal.ofReal (1 - 2 * c) := by
      rw [TauCeti.Probability.uniformMeasure_apply, show (ENNReal.ofReal (1 - 0))⁻¹ = 1 by simp,
        one_mul]
      have hsub : Set.Icc c (1 - c) ∩ Set.Ioc 0 1 = Set.Icc c (1 - c) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc, and_iff_left_iff_imp]
        intro ⟨h1, h2⟩; exact ⟨lt_of_lt_of_le hc0 h1, h2.trans (by linarith)⟩
      rw [hsub, Real.volume_Icc]; ring_nf
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ← ENNReal.ofReal_pow h12c]
  have hprob_prior : IsProbabilityMeasure (dirichletKernelPrior k 1) :=
    isProbabilityMeasure_dirichletKernelPrior k zero_lt_one
  have hEcc_le : dirichletKernelPrior k 1 Ecᶜ ≤ ENNReal.ofReal (δ / 3) := by
    rw [measure_compl hEc (measure_ne_top _ _), measure_univ, hEc_meas,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (pow_nonneg h12c _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2c : (-2 : ℝ) ≤ -2 * c := by
      have : c ≤ 1 / 12 := min_le_left _ _
      linarith
    have hpow := one_add_mul_le_pow h2c (2 ^ k)
    have hpow_eq : (1 + -2 * c) ^ 2 ^ k = (1 - 2 * c) ^ 2 ^ k := by ring_nf
    have hmul_eq : 1 + ((2 ^ k : ℕ) : ℝ) * (-2 * c) = 1 - (2 : ℝ) ^ (k + 1) * c := by
      push_cast; rw [pow_succ]; ring
    rw [hpow_eq, hmul_eq] at hpow
    linarith
  let ν := PMF.uniformFintype (Fin k → Bool)
  let bad (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) : Set (Fin (t + k) → Bool) :=
    {x | ε < |witnessG k B (t + k)
        (runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) (t + k) x) -
      laplacianProb k (t + k) ht_k 1 x true|}
  have hEc_bound : ∀ P ∈ Ec, (markovSeqPMF k ν P (t + k)).toMeasure (bad P) ≤
      ENNReal.ofReal (2 * δ / 3) := by
    intro P hP_mem
    have hP_Icc : ∀ u, P u 1 ∈ Set.Icc c (1 - c) := fun u ↦ hP_mem u (Set.mem_univ u)
    let bad1 : Set (Fin (epochStart k B (m' + 1)) → Bool) := {x' | ∃ u, 1 / (B : ℝ) <
      |(((runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) (epochStart k B (m' + 1))
        x').committed u : ℕ) + 1 : ℝ) / (B : ℝ) - P u 1|}
    let bad2 : Set (Fin t → Bool) := {y | ∃ u, ε / 2 <
      |laplacianProb k (t + k) ht_k 1 (appendSeq y u) true - P u 1|}
    have hkm : k ≤ epochStart k B (m' + 1) := by
      have := (epochStart_strictMono hk hB3).monotone (by omega : 1 ≤ m' + 1)
      rw [epochStart_one] at this; exact this
    have hsub : bad P ⊆
        {x | (fun i : Fin (epochStart k B (m' + 1)) ↦ x ⟨i.1, lt_of_lt_of_le i.2 hlo⟩) ∈ bad1} ∪
        {x | (fun i : Fin t ↦ x ⟨i.1, lt_of_lt_of_le i.2 (by omega : t ≤ t + k)⟩) ∈ bad2} := by
      intro x hx
      by_contra hnot; rw [Set.mem_union, not_or] at hnot
      let y : Fin t → Bool := prefixOf t k x
      let u : Fin k → Bool := suffixOf t k x
      have hxy : appendSeq y u = x := appendSeq_prefix_suffix t k x
      have hlast : (runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) (t + k) x).lastCtx = u := by
        rw [runRecurrent_witnessH_lastCtx_ge ht_k hB0 x]
        ext j; rw [lastContext_apply]; dsimp only [u]; rw [suffixOf_apply]
        exact congrArg x (Fin.ext (by dsimp; omega))
      have hcomm :=
        runRecurrent_witnessH_committed_of_epoch hk hB3 (by omega : 1 ≤ m' + 1) hB0 hlo hhi x
      have h1 : |witnessG k B (t + k)
            (runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) (t + k) x) - P u 1| ≤
          1 / (B : ℝ) := by
        rw [witnessG_def, hlast, hcomm]
        by_contra hlt; exact hnot.1 ⟨u, not_le.mp hlt⟩
      have h2 : |laplacianProb k (t + k) ht_k 1 x true - P u 1| ≤ ε / 2 := by
        rw [← hxy]; by_contra hlt; exact hnot.2 ⟨u, not_le.mp hlt⟩
      have htri := abs_sub_le (witnessG k B (t + k) (runRecurrent (witnessH k B hB0)
        (witnessS₀ k B hB0) (t + k) x)) (P u 1) (laplacianProb k (t + k) ht_k 1 x true)
      rw [abs_sub_comm (P u 1)] at htri
      have hx' : ε < _ := hx
      linarith
    have hm1_ep : (markovSeqPMF k ν P (t + k)).toMeasure
          {x | (fun i : Fin (epochStart k B (m' + 1)) ↦
            x ⟨i.1, lt_of_lt_of_le i.2 hlo⟩) ∈ bad1} ≤
        ENNReal.ofReal (δ / 3) := by
      rw [markovSeqPMF_prefix_eq hkm hlo ν P bad1]
      exact (epoch_committed_bad_le hk hB3 hm'2 hB0 hc_lo hc12 P hP_Icc).trans
        (ENNReal.ofReal_le_ofReal h_ep_err)
    have hm2_lln : (markovSeqPMF k ν P (t + k)).toMeasure
          {x | (fun i : Fin t ↦ x ⟨i.1, lt_of_lt_of_le i.2 (by omega : t ≤ t + k)⟩) ∈ bad2} ≤
        ENNReal.ofReal (δ / 3) := by
      rw [markovSeqPMF_prefix_eq hkt (by omega : t ≤ t + k) ν P bad2]
      exact hT_lln t ht_lln ht_k P hP_Icc
    calc (markovSeqPMF k ν P (t + k)).toMeasure (bad P)
        ≤ (markovSeqPMF k ν P (t + k)).toMeasure _ := measure_mono hsub
      _ ≤ _ + _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) := add_le_add hm1_ep hm2_lln
      _ = ENNReal.ofReal (2 * δ / 3) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hprob : ∀ P, (markovSeqPMF k ν P (t + k)).toMeasure (bad P) ≤ 1 := fun P ↦
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  calc ∫⁻ P, (markovSeqPMF k ν P (t + k)).toMeasure (bad P) ∂dirichletKernelPrior k 1
      = (∫⁻ P in Ec, (markovSeqPMF k ν P (t + k)).toMeasure (bad P)
            ∂dirichletKernelPrior k 1) +
        (∫⁻ P in Ecᶜ, (markovSeqPMF k ν P (t + k)).toMeasure (bad P)
            ∂dirichletKernelPrior k 1) :=
          (lintegral_add_compl _ hEc).symm
    _ ≤ (∫⁻ _ in Ec, ENNReal.ofReal (2 * δ / 3) ∂dirichletKernelPrior k 1) +
        (∫⁻ _ in Ecᶜ, (1 : ENNReal) ∂dirichletKernelPrior k 1) :=
          add_le_add (setLIntegral_mono' hEc hEc_bound)
            (setLIntegral_mono' hEc.compl fun P _ ↦ hprob P)
    _ = ENNReal.ofReal (2 * δ / 3) * dirichletKernelPrior k 1 Ec +
        1 * dirichletKernelPrior k 1 Ecᶜ := by simp_rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (2 * δ / 3) * 1 + ENNReal.ofReal (δ / 3) := by
          rw [one_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left
            ((measure_mono (Set.subset_univ _)).trans_eq
              hprob_prior.measure_univ) zero_le) hEcc_le
    _ = ENNReal.ofReal δ := by
          rw [mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end Papers.arxiv_2502_10178

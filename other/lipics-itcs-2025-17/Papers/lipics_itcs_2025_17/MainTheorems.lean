module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya, "Random
   Restrictions of Bounded Low Degree Polynomials Are Juntas", lipics-itcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_itcs_2025_17.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2025_17.Anticoncentration
import Papers.lipics_itcs_2025_17.PartitionBlockSensitivity
import Papers.lipics_itcs_2025_17.Restrictions
import Papers.lipics_itcs_2025_17.TailLowerBound

/-!
# Main Theorems: Random Restrictions of Bounded Low-Degree Polynomials

Formalizes Section 6.2 and the Section 1 main theorems of `lipics-itcs-2025-17`:

* `theorem29_random_restriction_junta`, `theorem1_main`: random restrictions `f_ρ` at survival
  probability `log d / (C₃ d)` are `(d^{-C₁} Var[f], Var[f]^{-2} d^{C₄})`-juntas with high
  probability, and each coordinate `j ∈ J` satisfies `Inf_j[f_ρ] ≥ Var[f]^2 d^{-C₅}`.
* `theorem30_random_restriction_influence`, `theorem5_aaronson_ambainis_rr`: Aaronson–Ambainis
  influence lower bound for a non-negligible fraction of random restrictions.
* `corollary_one_eps_sensitive_fraction`: `(1, ε)`-sensitivity corollary (`paper.md:62`).
-/

namespace Papers.lipics_itcs_2025_17

open Cslib.BitString Finset
open scoped BigOperators

public section

universe u

/-! ### Theorem 29 / Theorem 1: Random restrictions are juntas -/

section MainProbability

private theorem one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rwa [← Real.lt_log_iff_exp_lt (by norm_num)] at hexp

private theorem log_le_self_of_two_le {d : ℕ} (hd : 2 ≤ d) : Real.log d ≤ d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  linarith [Real.log_le_sub_one_of_pos hd_pos]

private theorem pow_le_rpow_of_le_log {C_base : ℝ} (hC : 1 ≤ C_base) {d : ℕ} (hd : 2 ≤ d)
    {k : ℕ} {m : ℝ} (_hm : 0 ≤ m) (hk : (k : ℝ) ≤ m * Real.log d) :
    C_base ^ k ≤ (d : ℝ) ^ (m * Real.log C_base) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlogC : 0 ≤ Real.log C_base := Real.log_nonneg hC
  rw [← Real.exp_log (by positivity : (0 : ℝ) < C_base ^ k), Real.log_pow,
    Real.rpow_def_of_pos hd_pos]
  refine Real.exp_le_exp.2 ?_
  calc (k : ℝ) * Real.log C_base ≤ (m * Real.log d) * Real.log C_base :=
        mul_le_mul_of_nonneg_right hk hlogC
    _ = Real.log d * (m * Real.log C_base) := by ring

/-- **Theorem 29 (Restatement of Theorem 1)**: for every `C₁, C₂ > 0`, there exist `C₃, C₄, C₅ > 0`
such that for any `[0, 1]`-valued degree-`d` polynomial `f` (`d ≥ 2`), hitting `f` with a random
restriction of survival probability `p = log d / (C₃ d)` yields with probability at least
`1 - d^{-C₂}` a `(d^{-C₁} Var[f], Var[f]^{-2} d^{C₄})`-junta `J` whose active coordinates all
satisfy `Inf_j[f_ρ] ≥ Var[f]² d^{-C₅}`. -/
public theorem theorem29_random_restriction_junta (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C₃ C₄ C₅ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ},
        2 ≤ d → ∀ {f : (ι → Bool) → ℝ}, f ∈ lowDegree ℝ ι d →
        (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        (let V : ℝ := 𝔼 x, (f x - 𝔼 z, f z) ^ 2
        let p : ℝ := Real.log d / (C₃ * d)
        0 ≤ p ∧ p ≤ 1 ∧
          1 - (d : ℝ) ^ (-C₂) ≤
            bernoulliAverage p fun s =>
              (dens (@Finset.filter (ι → Bool) (fun y =>
                ∃ J : Finset ι,
                  (#J : ℝ) ≤ V ^ (-2 : ℝ) * (d : ℝ) ^ C₄ ∧
                  DependsOn (juntaApprox (restrictFun f (liveSet s) y) J) (J : Set ι) ∧
                  (∀ x, juntaApprox (restrictFun f (liveSet s) y) J x ∈ Set.Icc (0 : ℝ) 1) ∧
                  𝔼 x, (restrictFun f (liveSet s) y x -
                    juntaApprox (restrictFun f (liveSet s) y) J x) ^ 2 ≤
                      (d : ℝ) ^ (-C₁) * V ∧
                  ∀ j ∈ J, V ^ 2 * (d : ℝ) ^ (-C₅) ≤
                    influence j (restrictFun f (liveSet s) y))
                (Classical.decPred _) Finset.univ) : ℝ)) := by
  obtain ⟨C, hC_ge, hthm28⟩ := theorem28_fourier_tail_lower_bound
  set Bexp : ℝ := (C : ℝ) + 3 * Real.log (C : ℝ)
  have hBexp_pos : 0 < Bexp := by
    have h1 : (2 : ℝ) ≤ C := by exact_mod_cast hC_ge
    have h2 : 0 ≤ Real.log C := Real.log_nonneg (by linarith)
    linarith
  set K : ℝ := C₁ + Bexp + 1
  set C₃ : ℝ := Real.exp (1 + C₂ + K)
  set C₅ : ℝ := 2 * C₁ + Bexp
  set C₄ : ℝ := C₅ + 1
  have hC₃_ge1 : 1 ≤ C₃ := Real.one_le_exp (by positivity)
  refine ⟨C₃, C₄, C₅, by positivity, by positivity, by positivity, ?_⟩
  intro ι _ _ d hd f hf_deg hf_rng V p
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) < d := by linarith
  have hlogd_pos : 0 < Real.log d := Real.log_pos hd1
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    calc Real.log d ≤ (d : ℝ) := log_le_self_of_two_le hd
      _ = 1 * d := (one_mul _).symm
      _ ≤ C₃ * d := mul_le_mul_of_nonneg_right hC₃_ge1 hd_pos.le
  refine ⟨hp0, hp1, ?_⟩
  have hV_nn : 0 ≤ V := Finset.expect_nonneg fun _ _ => sq_nonneg _
  rcases hV_nn.eq_or_lt with hV0 | hV_pos
  · have hprob1 (s : ι → Bool) :
        (dens (@Finset.filter (ι → Bool) (fun y =>
          ∃ J : Finset ι,
            (#J : ℝ) ≤ V ^ (-2 : ℝ) * (d : ℝ) ^ C₄ ∧
            DependsOn (juntaApprox (restrictFun f (liveSet s) y) J) (J : Set ι) ∧
            (∀ x, juntaApprox (restrictFun f (liveSet s) y) J x ∈ Set.Icc (0 : ℝ) 1) ∧
            𝔼 x, (restrictFun f (liveSet s) y x -
              juntaApprox (restrictFun f (liveSet s) y) J x) ^ 2 ≤
                (d : ℝ) ^ (-C₁) * V ∧
            ∀ j ∈ J, V ^ 2 * (d : ℝ) ^ (-C₅) ≤
              influence j (restrictFun f (liveSet s) y))
          (Classical.decPred _) Finset.univ) : ℝ) = 1 := by
      have hexp_var0 :
          𝔼 y : ι → Bool, 𝔼 x, (restrictFun f (liveSet s) y x -
            𝔼 x', restrictFun f (liveSet s) y x') ^ 2 = 0 := by
        have hle := expect_variance_restrictFun_le f (liveSet s)
        have hnn : 0 ≤ 𝔼 y : ι → Bool, 𝔼 x, (restrictFun f (liveSet s) y x -
            𝔼 x', restrictFun f (liveSet s) y x') ^ 2 :=
          Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
        change _ ≤ V at hle
        linarith
      have hfilt :
          (@Finset.filter (ι → Bool) (fun y =>
            ∃ J : Finset ι,
              (#J : ℝ) ≤ V ^ (-2 : ℝ) * (d : ℝ) ^ C₄ ∧
              DependsOn (juntaApprox (restrictFun f (liveSet s) y) J) (J : Set ι) ∧
              (∀ x, juntaApprox (restrictFun f (liveSet s) y) J x ∈ Set.Icc (0 : ℝ) 1) ∧
              𝔼 x, (restrictFun f (liveSet s) y x -
                juntaApprox (restrictFun f (liveSet s) y) J x) ^ 2 ≤
                  (d : ℝ) ^ (-C₁) * V ∧
              ∀ j ∈ J, V ^ 2 * (d : ℝ) ^ (-C₅) ≤
                influence j (restrictFun f (liveSet s) y))
            (Classical.decPred _) Finset.univ) = Finset.univ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨∅, by simp [← hV0], dependsOn_juntaApprox _ _,
          juntaApprox_mem_Icc (restrictFun_mem_Icc hf_rng _ y) _, ?_, fun _ h => by simp at h⟩
        have hvar_y :
            𝔼 x, (restrictFun f (liveSet s) y x -
              𝔼 x', restrictFun f (liveSet s) y x') ^ 2 = 0 := by
          have hnn : ∀ z : ι → Bool,
              0 ≤ 𝔼 x, (restrictFun f (liveSet s) z x -
                𝔼 x', restrictFun f (liveSet s) z x') ^ 2 :=
            fun z => Finset.expect_nonneg fun _ _ => sq_nonneg _
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hnn z).1
            (by simpa [Finset.expect_eq_sum_div_card] using hexp_var0) y (Finset.mem_univ y)
          exact h0
        have heq_empty :
            juntaApprox (restrictFun f (liveSet s) y) ∅ =
              fun _ => 𝔼 x', restrictFun f (liveSet s) y x' := by
          funext x
          rw [juntaApprox_apply]
          refine Finset.expect_congr rfl fun z _ => ?_
          congr 1
        rw [heq_empty, hvar_y, ← hV0, mul_zero]
      rw [hfilt, dens_univ, NNRat.cast_one]
    simp_rw [hprob1, bernoulliAverage_const]
    have : 0 ≤ (d : ℝ) ^ (-C₂) := by positivity
    linarith
  have h15 := lemma15_tail_bound_log hd hf_deg hC₃_ge1 hp1
  have hlogC₃ : -(Real.log C₃ - 1) = -(C₂ + K) := by
    simp only [C₃, Real.log_exp]; ring
  rw [hlogC₃] at h15
  set thr : ℝ := (d : ℝ) ^ (-K) * V
  have hthr_pos : 0 < thr := by positivity
  let k : ℕ := Nat.floor (Real.log d) + 1
  have hk_pos : 1 ≤ k := by omega
  have hlog_lt_k : Real.log d < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
  have hk_le_3log : (k : ℝ) ≤ 3 * Real.log d := by
    have h1 : (Nat.floor (Real.log d) : ℝ) ≤ Real.log d := Nat.floor_le hlogd_pos.le
    have h2 : (1 : ℝ) ≤ 2 * Real.log d := by
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := one_half_lt_log_two
      have hle : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd_ge2
      linarith
    dsimp only [k]
    push_cast
    linarith
  have hC_pow_le : (d : ℝ) ^ C * (C : ℝ) ^ k ≤ (d : ℝ) ^ Bexp := by
    have h1 : (C : ℝ) ^ k ≤ (d : ℝ) ^ (3 * Real.log (C : ℝ)) :=
      pow_le_rpow_of_le_log (by exact_mod_cast (by omega : 1 ≤ C)) hd (by norm_num) hk_le_3log
    calc (d : ℝ) ^ C * (C : ℝ) ^ k
        = (d : ℝ) ^ (C : ℝ) * (C : ℝ) ^ k := by rw [Real.rpow_natCast]
      _ ≤ (d : ℝ) ^ (C : ℝ) * (d : ℝ) ^ (3 * Real.log (C : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (d : ℝ) ^ Bexp := by
          rw [← Real.rpow_add hd_pos]
  let Good (s y : ι → Bool) : Prop :=
    ∑ T with Real.log d < (#T : ℝ), fourierCoeff (restrictFun f (liveSet s) y) T ^ 2 ≤ thr
  have hfail_le :
      bernoulliAverage p (fun s => (dens {y : ι → Bool | ¬Good s y} : ℝ)) ≤ (d : ℝ) ^ (-C₂) := by
    have hmarkov (s : ι → Bool) :
        thr * (dens {y : ι → Bool | ¬Good s y} : ℝ) ≤
          𝔼 y, ∑ T with Real.log d < (#T : ℝ),
            fourierCoeff (restrictFun f (liveSet s) y) T ^ 2 := by
      rw [← Fintype.expect_boole, Finset.mul_expect]
      refine Finset.expect_le_expect fun y _ => ?_
      simp only [Good, not_le]
      split_ifs with hy
      · rw [mul_one]; exact hy.le
      · rw [mul_zero]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have havg :
        thr * bernoulliAverage p (fun s => (dens {y : ι → Bool | ¬Good s y} : ℝ)) ≤
          (d : ℝ) ^ (-(C₂ + K)) * V := by
      calc thr * bernoulliAverage p (fun s => (dens {y : ι → Bool | ¬Good s y} : ℝ))
          = bernoulliAverage p (fun s => thr * (dens {y : ι → Bool | ¬Good s y} : ℝ)) :=
            (bernoulliAverage_const_mul _ _ _).symm
        _ ≤ bernoulliAverage p (fun s =>
              𝔼 y, ∑ T with Real.log d < (#T : ℝ),
                fourierCoeff (restrictFun f (liveSet s) y) T ^ 2) :=
            bernoulliAverage_mono hp0 hp1 hmarkov
        _ ≤ (d : ℝ) ^ (-(C₂ + K)) * V := h15
    have hEq : (d : ℝ) ^ (-(C₂ + K)) * V = thr * (d : ℝ) ^ (-C₂) := by
      dsimp only [thr]
      rw [show -(C₂ + K) = -K + -C₂ by ring, Real.rpow_add hd_pos]
      ring
    rw [hEq] at havg
    exact le_of_mul_le_mul_left havg hthr_pos
  have hgood_ge :
      1 - (d : ℝ) ^ (-C₂) ≤
        bernoulliAverage p (fun s => (dens {y : ι → Bool | Good s y} : ℝ)) := by
    have hcomp (s : ι → Bool) :
        (dens {y : ι → Bool | Good s y} : ℝ) + (dens {y : ι → Bool | ¬Good s y} : ℝ) = 1 := by
      simp only [dens, NNRat.cast_div, NNRat.cast_natCast, ← add_div]
      have hcard := Finset.card_filter_add_card_filter_not (fun y => Good s y)
        (s := (Finset.univ : Finset (ι → Bool)))
      rw [← Nat.cast_add, hcard, Finset.card_univ, div_self (by positivity)]
    have heq :
        bernoulliAverage p (fun s => (dens {y : ι → Bool | Good s y} : ℝ)) =
          1 - bernoulliAverage p (fun s => (dens {y : ι → Bool | ¬Good s y} : ℝ)) := by
      have hpt (s : ι → Bool) :
          (dens {y : ι → Bool | Good s y} : ℝ) = 1 - (dens {y : ι → Bool | ¬Good s y} : ℝ) := by
        linarith [hcomp s]
      simp_rw [hpt, bernoulliAverage_sub, bernoulliAverage_const]
    linarith
  refine hgood_ge.trans (bernoulliAverage_mono hp0 hp1 fun s => NNRat.cast_le.2 (dens_le_dens ?_))
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  let fρ : (ι → Bool) → ℝ := restrictFun f (liveSet s) y
  have hfρ_deg : fρ ∈ lowDegree ℝ ι d := restrictFun_mem_lowDegree hf_deg _ _
  have hfρ_rng : ∀ x, fρ x ∈ Set.Icc (0 : ℝ) 1 := restrictFun_mem_Icc hf_rng _ _
  set μ : ℝ := (d : ℝ) ^ (-C₁) * V
  have hμ_pos : 0 < μ := by positivity
  set θ : ℝ := μ ^ 2 / ((d : ℝ) ^ C * (C : ℝ) ^ k)
  let J : Finset ι := Finset.univ.filter fun j => θ ≤ influence j fρ
  have hθ_ge : V ^ 2 * (d : ℝ) ^ (-C₅) ≤ θ := by
    have h1 : V ^ 2 * (d : ℝ) ^ (-C₅) = μ ^ 2 / (d : ℝ) ^ Bexp := by
      dsimp only [μ, C₅]
      calc V ^ 2 * (d : ℝ) ^ (-(2 * C₁ + Bexp))
          = (d : ℝ) ^ (-C₁ * 2 + -Bexp) * V ^ 2 := by
            rw [show -(2 * C₁ + Bexp) = -C₁ * 2 + -Bexp by ring, mul_comm]
        _ = ((d : ℝ) ^ (-C₁ * 2) * (d : ℝ) ^ (-Bexp)) * V ^ 2 := by
            rw [Real.rpow_add hd_pos]
        _ = ((d : ℝ) ^ (-C₁) * V) ^ 2 / (d : ℝ) ^ Bexp := by
            rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (-C₁)), ← Real.rpow_mul hd_pos.le,
              Nat.cast_ofNat, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
            ring
    rw [h1]
    dsimp only [θ]
    gcongr
  have hinf_J : ∀ j ∈ J, V ^ 2 * (d : ℝ) ^ (-C₅) ≤ influence j fρ := fun j hj =>
    hθ_ge.trans (Finset.mem_filter.1 hj).2
  have hJ_card : (#J : ℝ) ≤ V ^ (-2 : ℝ) * (d : ℝ) ^ C₄ := by
    have hθ_pos : 0 < θ := by positivity
    have htot := totalInfluence_le_mul_variance_of_mem_lowDegree hfρ_deg
    have hvar_le : 𝔼 x, (fρ x - 𝔼 z, fρ z) ^ 2 ≤ 1 :=
      (variance_le_one_fourth_of_mem_Icc hfρ_rng).trans (by norm_num)
    have hsum_J : (#J : ℝ) * (V ^ 2 * (d : ℝ) ^ (-C₅)) ≤ (d : ℝ) := by
      calc (#J : ℝ) * (V ^ 2 * (d : ℝ) ^ (-C₅))
          = ∑ _j ∈ J, V ^ 2 * (d : ℝ) ^ (-C₅) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ J, influence j fρ := Finset.sum_le_sum hinf_J
        _ ≤ ∑ j : ι, influence j fρ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ =>
              influence_nonneg j fρ
        _ = totalInfluence fρ := rfl
        _ ≤ (d : ℝ) * 𝔼 x, (fρ x - 𝔼 z, fρ z) ^ 2 := htot
        _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hvar_le hd_pos.le
        _ = (d : ℝ) := mul_one _
    have hpos : 0 < V ^ 2 * (d : ℝ) ^ (-C₅) := by positivity
    calc (#J : ℝ) ≤ (d : ℝ) / (V ^ 2 * (d : ℝ) ^ (-C₅)) := (le_div_iff₀ hpos).2 hsum_J
      _ = V ^ (-2 : ℝ) * (d : ℝ) ^ C₄ := by
          rw [show V ^ (-2 : ℝ) = (V ^ 2)⁻¹ by
            rw [Real.rpow_neg hV_pos.le, show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]]
          dsimp only [C₄]
          rw [Real.rpow_add hd_pos, Real.rpow_one, Real.rpow_neg hd_pos.le]
          field_simp [hV_pos.ne']
  have hnot_sub : ∑ S with ¬S ⊆ J, fourierCoeff fρ S ^ 2 ≤ μ := by
    by_contra hgt
    push Not at hgt
    have htail_ge := hthm28 hk_pos (by omega) hfρ_deg hfρ_rng hμ_pos hgt.le
    have htail_lt : thr < ∑ S with k < #S, fourierCoeff fρ S ^ 2 := by
      calc thr = (d : ℝ) ^ (-(C₁ + Bexp + 1)) * V := rfl
        _ < (d : ℝ) ^ (-(C₁ + Bexp)) * V := by
            gcongr
            exact Real.rpow_lt_rpow_of_exponent_lt hd1 (by linarith)
        _ = μ / (d : ℝ) ^ Bexp := by
            dsimp only [μ]
            rw [div_eq_mul_inv, ← Real.rpow_neg hd_pos.le, mul_right_comm, ← Real.rpow_add hd_pos,
              show -(C₁ + Bexp) = -C₁ + -Bexp by ring]
        _ ≤ μ / ((d : ℝ) ^ C * (C : ℝ) ^ k) := by gcongr
        _ ≤ ∑ S with k < #S, fourierCoeff fρ S ^ 2 := htail_ge
    have hsub :
        (Finset.univ.filter fun T : Finset ι => k < #T) ⊆
          Finset.univ.filter fun T : Finset ι => Real.log d < (#T : ℝ) := by
      intro T hT
      have hTk : k < #T := (Finset.mem_filter.1 hT).2
      have hTkR : (k : ℝ) < (#T : ℝ) := by exact_mod_cast hTk
      exact Finset.mem_filter.2 ⟨Finset.mem_univ T, hlog_lt_k.trans hTkR⟩
    have htail_le :
        (∑ S with k < #S, fourierCoeff fρ S ^ 2) ≤
          ∑ T with Real.log d < (#T : ℝ), fourierCoeff fρ T ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    linarith [hy]
  refine ⟨J, hJ_card, dependsOn_juntaApprox _ _, juntaApprox_mem_Icc hfρ_rng _, ?_, hinf_J⟩
  rw [expect_sub_juntaApprox_sq]
  exact hnot_sub

/-- **Theorem 1 (Main Theorem)**: transparent alias of `theorem29_random_restriction_junta`. -/
public theorem theorem1_main (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C₃ C₄ C₅ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ},
        2 ≤ d → ∀ {f : (ι → Bool) → ℝ}, f ∈ lowDegree ℝ ι d →
        (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        (let V : ℝ := 𝔼 x, (f x - 𝔼 z, f z) ^ 2
        let p : ℝ := Real.log d / (C₃ * d)
        0 ≤ p ∧ p ≤ 1 ∧
          1 - (d : ℝ) ^ (-C₂) ≤
            bernoulliAverage p fun s =>
              (dens (@Finset.filter (ι → Bool) (fun y =>
                ∃ J : Finset ι,
                  (#J : ℝ) ≤ V ^ (-2 : ℝ) * (d : ℝ) ^ C₄ ∧
                  DependsOn (juntaApprox (restrictFun f (liveSet s) y) J) (J : Set ι) ∧
                  (∀ x, juntaApprox (restrictFun f (liveSet s) y) J x ∈ Set.Icc (0 : ℝ) 1) ∧
                  𝔼 x, (restrictFun f (liveSet s) y x -
                    juntaApprox (restrictFun f (liveSet s) y) J x) ^ 2 ≤
                      (d : ℝ) ^ (-C₁) * V ∧
                  ∀ j ∈ J, V ^ 2 * (d : ℝ) ^ (-C₅) ≤
                    influence j (restrictFun f (liveSet s) y))
                (Classical.decPred _) Finset.univ) : ℝ)) :=
  theorem29_random_restriction_junta C₁ C₂ hC₁ hC₂

/-! ### Theorem 30 / Theorem 5: Aaronson–Ambainis for random restrictions -/

/-- **Theorem 30 (Restatement of Theorem 5)**: there exist constants `C₁, C₂ > 0` such that for
every `[0, 1]`-valued degree-`d` polynomial `f` (`d ≥ 2`) with `Var[f] ≥ 1 / d`, hitting `f` with
a random restriction `ρ` of survival probability `p = log d / (C₁ d)` produces a coordinate `j` with
`Inf_j[f_ρ] ≥ Var[f]² / d^{C₂}` with probability at least `Var[f] log d / (50 C₁ d)`. -/
public theorem theorem30_random_restriction_influence :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ},
        2 ≤ d → ∀ {f : (ι → Bool) → ℝ}, f ∈ lowDegree ℝ ι d →
        (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        (1 : ℝ) / d ≤ 𝔼 x, (f x - 𝔼 z, f z) ^ 2 →
        (let V : ℝ := 𝔼 x, (f x - 𝔼 z, f z) ^ 2
        let p : ℝ := Real.log d / (C₁ * d)
        0 ≤ p ∧ p ≤ 1 ∧
          V * Real.log d / (50 * C₁ * d) ≤
            bernoulliAverage p fun s =>
              (dens {y : ι → Bool |
                ∃ j : ι, V ^ 2 / (d : ℝ) ^ C₂ ≤
                  influence j (restrictFun f (liveSet s) y)} : ℝ)) := by
  obtain ⟨C, hC_ge, hthm28⟩ := theorem28_fourier_tail_lower_bound
  set Bexp : ℝ := (C : ℝ) + 11 * Real.log (C : ℝ)
  have hBexp_pos : 0 < Bexp := by
    have h1 : (2 : ℝ) ≤ C := by exact_mod_cast hC_ge
    have h2 : 0 ≤ Real.log C := Real.log_nonneg (by linarith)
    linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := one_half_lt_log_two
  -- Pick `C₁ = exp L` with `L` large enough that `2^(5 L - B₀) ≥ 128 exp(2 L)` for all `d ≥ 2`.
  set B₀ : ℝ := 5 * Real.log 5 + 5 + Bexp + 3
  -- With `L = 2 * B₀ + 28`, `(5 L - B₀) * log 2 ≥ (5 L - B₀)/2 ≥ 2 L + 7`.
  set L : ℝ := 2 * B₀ + 28
  set C₁ : ℝ := Real.exp L
  set C₂ : ℝ := Bexp + 2 + 4 * L + 6
  have hC₁_ge5 : 5 ≤ C₁ := by
    have hL5 : Real.log 5 ≤ L := by
      have : Real.log 5 < 5 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
      have hB0_pos : 0 < B₀ := by
        have : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
        dsimp only [B₀]; linarith
      linarith
    exact (Real.exp_log (by norm_num : (0 : ℝ) < 5)).symm.trans_le (Real.exp_le_exp.2 hL5)
  have hC₁_ge1 : 1 ≤ C₁ := by linarith
  refine ⟨C₁, C₂, by positivity, by positivity, ?_⟩
  intro ι _ _ d hd f hf_deg hf_rng hV V p
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) < d := by linarith
  have hlogd_pos : 0 < Real.log d := Real.log_pos hd1
  have hlogd_ge_half : (1 / 2 : ℝ) ≤ Real.log d :=
    hlog2.le.trans (Real.log_le_log (by norm_num) hd_ge2)
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    calc Real.log d ≤ (d : ℝ) := log_le_self_of_two_le hd
      _ = 1 * d := (one_mul _).symm
      _ ≤ C₁ * d := mul_le_mul_of_nonneg_right hC₁_ge1 hd_pos.le
  refine ⟨hp0, hp1, ?_⟩
  -- Step 1: `Pr[Var[f_ρ] ≥ p V / 2] ≥ 2 p V` since `E_ρ[Var[f_ρ]] ≥ p V` and `Var[f_ρ] ≤ 1/4`.
  let varRho (s y : ι → Bool) : ℝ :=
    𝔼 x, (restrictFun f (liveSet s) y x - 𝔼 x', restrictFun f (liveSet s) y x') ^ 2
  have hvar_bd (s y : ι → Bool) : varRho s y ≤ 1 / 4 :=
    variance_le_one_fourth_of_mem_Icc (restrictFun_mem_Icc hf_rng (liveSet s) y)
  have h16 := lemma16_expect_variance_ge f hp0 hp1
  change p * V ≤ bernoulliAverage p (fun s => 𝔼 y, varRho s y) at h16
  have hhigh_var :
      2 * (p * V) ≤
        bernoulliAverage p fun s => (dens {y : ι → Bool | p * V / 2 ≤ varRho s y} : ℝ) := by
    have hpV_nn : 0 ≤ p * V := by positivity
    have hpt (s : ι → Bool) :
        𝔼 y, varRho s y ≤ p * V / 2 +
          (dens {y : ι → Bool | p * V / 2 ≤ varRho s y} : ℝ) * (1 / 4) := by
      have h0 (y : ι → Bool) :
          varRho s y ≤ p * V / 2 + (if p * V / 2 ≤ varRho s y then (1 / 4 : ℝ) else 0) := by
        split_ifs with hy
        · linarith [hvar_bd s y, hpV_nn]
        · push Not at hy
          linarith
      calc 𝔼 y, varRho s y
          ≤ 𝔼 y, (p * V / 2 + if p * V / 2 ≤ varRho s y then (1 / 4 : ℝ) else 0) :=
            Finset.expect_le_expect fun y _ => h0 y
        _ = p * V / 2 + (dens {y : ι → Bool | p * V / 2 ≤ varRho s y} : ℝ) * (1 / 4) := by
            rw [Finset.expect_add_distrib, Fintype.expect_const]
            congr 1
            rw [← Fintype.expect_boole, Finset.expect_mul]
            refine Finset.expect_congr rfl fun y _ => by split_ifs <;> ring
    have havg :
        p * V ≤
          p * V / 2 +
            (bernoulliAverage p fun s =>
              (dens {y : ι → Bool | p * V / 2 ≤ varRho s y} : ℝ)) * (1 / 4) := by
      calc p * V ≤ bernoulliAverage p (fun s => 𝔼 y, varRho s y) := h16
        _ ≤ bernoulliAverage p (fun s => p * V / 2 +
              (dens {y : ι → Bool | p * V / 2 ≤ varRho s y} : ℝ) * (1 / 4)) :=
            bernoulliAverage_mono hp0 hp1 hpt
        _ = p * V / 2 +
              (bernoulliAverage p fun s =>
                (dens {y : ι → Bool | p * V / 2 ≤ varRho s y} : ℝ)) * (1 / 4) := by
            rw [bernoulliAverage_add, bernoulliAverage_const]
            congr 1
            calc bernoulliAverage p (fun s =>
                    (dens {y : ι → Bool | p * V / 2 ≤ varRho s y} : ℝ) * (1 / 4))
                = bernoulliAverage p (fun s =>
                    (1 / 4 : ℝ) * (dens {y : ι → Bool | p * V / 2 ≤ varRho s y} : ℝ)) := by
                  congr 1; funext s; ring
              _ = _ := by rw [bernoulliAverage_const_mul]; ring
    linarith
  -- Step 2: By Lemma 15 at level `r = 5 * log d`, bound the tail above `r`.
  have h15 := lemma15_tail_bound_general hf_deg hp0 hp1 (r := 5 * Real.log d) (C := C₁ / 5)
    (by positivity) (by linarith) (by
      dsimp only [p]
      have : C₁ / 5 ≠ 0 := by linarith
      field_simp [hd_pos.ne', this]
      norm_num)
  let k : ℕ := Nat.floor (5 * Real.log d) + 1
  have hk_pos : 1 ≤ k := by omega
  have hr_lt_k : 5 * Real.log d < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
  have hk_le_11log : (k : ℝ) ≤ 11 * Real.log d := by
    have h1 : (Nat.floor (5 * Real.log d) : ℝ) ≤ 5 * Real.log d :=
      Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ 6 * Real.log d := by linarith
    dsimp only [k]; push_cast; linarith
  have hC_pow_le : (d : ℝ) ^ C * (C : ℝ) ^ k ≤ (d : ℝ) ^ Bexp := by
    have h1 : (C : ℝ) ^ k ≤ (d : ℝ) ^ (11 * Real.log (C : ℝ)) :=
      pow_le_rpow_of_le_log (by exact_mod_cast (by omega : 1 ≤ C)) hd (by norm_num) hk_le_11log
    calc (d : ℝ) ^ C * (C : ℝ) ^ k
        = (d : ℝ) ^ (C : ℝ) * (C : ℝ) ^ k := by rw [Real.rpow_natCast]
      _ ≤ (d : ℝ) ^ (C : ℝ) * (d : ℝ) ^ (11 * Real.log (C : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (d : ℝ) ^ Bexp := by
          rw [← Real.rpow_add hd_pos]
  set μ : ℝ := p * V / 4
  have hμ_pos : 0 < μ := by positivity
  set thr : ℝ := μ / (d : ℝ) ^ Bexp
  have hthr_pos : 0 < thr := by positivity
  have hexp_tail_le :
      Real.exp (-(5 * Real.log d) * (Real.log (C₁ / 5) - 1)) * V ≤
        (p * V / 2) * thr := by
    have hC₁_pos : 0 < C₁ := by positivity
    have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have hB0_pos : 0 < B₀ := by dsimp only [B₀]; linarith
    have hlog_div : Real.log (C₁ / 5) = L - Real.log 5 := by
      rw [Real.log_div hC₁_pos.ne' (by norm_num)]; simp [C₁]
    have h5L_eq : 5 * (Real.log (C₁ / 5) - 1) - (Bexp + 3) = 5 * L - B₀ := by
      rw [hlog_div]; dsimp only [B₀]; ring
    have h5L_nn : 0 ≤ 5 * L - B₀ := by dsimp only [L]; linarith
    have hexp_ge : 2 * L + 7 ≤ (5 * L - B₀) * Real.log 2 := by
      have h1 : 2 * L + 7 ≤ (5 * L - B₀) * (1 / 2 : ℝ) := by dsimp only [L]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hlog2.le h5L_nn)
    have hlog_d2 : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd_ge2
    have h2pow : 128 * C₁ ^ 2 ≤ (d : ℝ) ^ (5 * (Real.log (C₁ / 5) - 1) - (Bexp + 3)) := by
      rw [h5L_eq, Real.rpow_def_of_pos hd_pos]
      have h128 : (128 : ℝ) ≤ Real.exp 7 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (128 : ℝ) = 2 ^ 7 := by norm_num
          _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he2 7
          _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
      calc 128 * C₁ ^ 2
          ≤ Real.exp 7 * (Real.exp L) ^ 2 := by gcongr
        _ = Real.exp (2 * L + 7) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((5 * L - B₀) * Real.log 2) := Real.exp_le_exp.2 hexp_ge
        _ ≤ Real.exp (Real.log d * (5 * L - B₀)) := by
            refine Real.exp_le_exp.2 ?_
            rw [mul_comm (Real.log d)]
            exact mul_le_mul_of_nonneg_left hlog_d2 h5L_nn
    have hd_exp :
        Real.exp (-(5 * Real.log d) * (Real.log (C₁ / 5) - 1)) =
          (d : ℝ) ^ (-(5 * (Real.log (C₁ / 5) - 1))) := by
      rw [Real.rpow_def_of_pos hd_pos]
      congr 1; ring
    have hp_lo : (1 : ℝ) / (2 * C₁ * d) ≤ p := by
      dsimp only [p]
      calc (1 : ℝ) / (2 * C₁ * d) = (1 / 2 : ℝ) / (C₁ * d) := by ring
        _ ≤ Real.log d / (C₁ * d) :=
            div_le_div_of_nonneg_right hlogd_ge_half (by positivity)
    have hthr_lo : V / (8 * C₁ * d ^ (Bexp + 1)) ≤ thr := by
      dsimp only [thr, μ]
      calc V / (8 * C₁ * (d : ℝ) ^ (Bexp + 1))
          = (1 / (2 * C₁ * d)) * V / 4 / (d : ℝ) ^ Bexp := by
            rw [Real.rpow_add hd_pos, Real.rpow_one]
            field_simp [hd_pos.ne', hC₁_pos.ne']
            ring
        _ ≤ p * V / 4 / (d : ℝ) ^ Bexp := by gcongr
    have hrhs_lo : V / (128 * C₁ ^ 2 * (d : ℝ) ^ (Bexp + 3)) ≤ (p * V / 2) * thr := by
      have hd_b3 : (d : ℝ) ^ (Bexp + 3) = (d : ℝ) ^ Bexp * (d : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_add hd_pos]
        norm_num
      have hd_b1 : (d : ℝ) ^ (Bexp + 1) = (d : ℝ) ^ Bexp * d := by
        rw [Real.rpow_add hd_pos, Real.rpow_one]
      calc V / (128 * C₁ ^ 2 * (d : ℝ) ^ (Bexp + 3))
          = (1 / (2 * C₁ * d) * (1 / d) / 2) * (V / (8 * C₁ * (d : ℝ) ^ (Bexp + 1))) * (1 / 4) := by
            rw [hd_b3, hd_b1]
            field_simp [hd_pos.ne', hC₁_pos.ne']
            ring
        _ ≤ (1 / (2 * C₁ * d) * (1 / d) / 2) * (V / (8 * C₁ * (d : ℝ) ^ (Bexp + 1))) := by
            have : 0 ≤ (1 / (2 * C₁ * d) * (1 / d) / 2) *
                (V / (8 * C₁ * (d : ℝ) ^ (Bexp + 1))) := by
              positivity
            linarith
        _ ≤ (p * V / 2) * thr := by gcongr
    have hlhs_hi : (d : ℝ) ^ (-(5 * (Real.log (C₁ / 5) - 1))) * V ≤
        V / (128 * C₁ ^ 2 * (d : ℝ) ^ (Bexp + 3)) := by
      rw [Real.rpow_neg hd_pos.le, div_eq_mul_inv V, mul_comm V]
      refine mul_le_mul_of_nonneg_right ?_ hV_pos.le
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      calc 128 * C₁ ^ 2 * (d : ℝ) ^ (Bexp + 3)
          ≤ (d : ℝ) ^ (5 * (Real.log (C₁ / 5) - 1) - (Bexp + 3)) * (d : ℝ) ^ (Bexp + 3) := by
            gcongr
        _ = (d : ℝ) ^ (5 * (Real.log (C₁ / 5) - 1)) := by
            rw [← Real.rpow_add hd_pos]
            congr 1; ring
    rw [hd_exp]
    exact hlhs_hi.trans hrhs_lo
  let Good (s y : ι → Bool) : Prop :=
    ∑ T with 5 * Real.log d < (#T : ℝ), fourierCoeff (restrictFun f (liveSet s) y) T ^ 2 ≤ thr
  have hfail_le :
      bernoulliAverage p (fun s => (dens {y : ι → Bool | ¬Good s y} : ℝ)) ≤ p * V / 2 := by
    have hmarkov (s : ι → Bool) :
        thr * (dens {y : ι → Bool | ¬Good s y} : ℝ) ≤
          𝔼 y, ∑ T with 5 * Real.log d < (#T : ℝ),
            fourierCoeff (restrictFun f (liveSet s) y) T ^ 2 := by
      rw [← Fintype.expect_boole, Finset.mul_expect]
      refine Finset.expect_le_expect fun y _ => ?_
      simp only [Good, not_le]
      split_ifs with hy
      · rw [mul_one]; exact hy.le
      · rw [mul_zero]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have havg :
        thr * bernoulliAverage p (fun s => (dens {y : ι → Bool | ¬Good s y} : ℝ)) ≤
          (p * V / 2) * thr := by
      calc thr * bernoulliAverage p (fun s => (dens {y : ι → Bool | ¬Good s y} : ℝ))
          = bernoulliAverage p (fun s => thr * (dens {y : ι → Bool | ¬Good s y} : ℝ)) :=
            (bernoulliAverage_const_mul _ _ _).symm
        _ ≤ bernoulliAverage p (fun s =>
              𝔼 y, ∑ T with 5 * Real.log d < (#T : ℝ),
                fourierCoeff (restrictFun f (liveSet s) y) T ^ 2) :=
            bernoulliAverage_mono hp0 hp1 hmarkov
        _ ≤ Real.exp (-(5 * Real.log d) * (Real.log (C₁ / 5) - 1)) * V := h15
        _ ≤ (p * V / 2) * thr := hexp_tail_le
    rw [mul_comm (p * V / 2) thr] at havg
    exact le_of_mul_le_mul_left havg hthr_pos
  have hboth_ge :
      p * V ≤
        bernoulliAverage p fun s =>
          (dens {y : ι → Bool | p * V / 2 ≤ varRho s y ∧ Good s y} : ℝ) := by
    have hpt (s : ι → Bool) :
        (dens {y : ι → Bool | p * V / 2 ≤ varRho s y} : ℝ) -
            (dens {y : ι → Bool | ¬Good s y} : ℝ) ≤
          (dens {y : ι → Bool | p * V / 2 ≤ varRho s y ∧ Good s y} : ℝ) := by
      simp only [dens, NNRat.cast_div, NNRat.cast_natCast, ← sub_div]
      gcongr
      have hsub :
          (Finset.univ.filter fun y : ι → Bool => p * V / 2 ≤ varRho s y) ⊆
            (Finset.univ.filter fun y : ι → Bool => p * V / 2 ≤ varRho s y ∧ Good s y) ∪
              (Finset.univ.filter fun y : ι → Bool => ¬Good s y) := by
        intro y hy
        have h1 : p * V / 2 ≤ varRho s y := (Finset.mem_filter.1 hy).2
        by_cases h2 : Good s y
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
      have hcard :
          ((Finset.univ.filter fun y : ι → Bool => p * V / 2 ≤ varRho s y).card : ℝ) ≤
            ((Finset.univ.filter fun y : ι → Bool =>
                p * V / 2 ≤ varRho s y ∧ Good s y).card : ℝ) +
              ((Finset.univ.filter fun y : ι → Bool => ¬Good s y).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith
    have havg_diff :
        2 * (p * V) - p * V / 2 ≤
          bernoulliAverage p (fun s =>
            (dens {y : ι → Bool | p * V / 2 ≤ varRho s y} : ℝ) -
              (dens {y : ι → Bool | ¬Good s y} : ℝ)) := by
      rw [bernoulliAverage_sub]
      linarith
    have hpV_le : p * V ≤ 2 * (p * V) - p * V / 2 := by
      have : 0 ≤ p * V := by positivity
      linarith
    exact hpV_le.trans (havg_diff.trans (bernoulliAverage_mono hp0 hp1 hpt))
  have hgoal_lo : V * Real.log d / (50 * C₁ * d) ≤ p * V := by
    have : V * Real.log d / (50 * C₁ * d) = (1 / 50 : ℝ) * (p * V) := by
      dsimp only [p]; ring
    rw [this]
    have : 0 ≤ p * V := by positivity
    linarith
  refine hgoal_lo.trans (hboth_ge.trans (bernoulliAverage_mono hp0 hp1 fun s =>
    NNRat.cast_le.2 (dens_le_dens ?_)))
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  rcases hy with ⟨hvar_y, hgood_y⟩
  let fρ : (ι → Bool) → ℝ := restrictFun f (liveSet s) y
  have hfρ_deg : fρ ∈ lowDegree ℝ ι d := restrictFun_mem_lowDegree hf_deg _ _
  have hfρ_rng : ∀ x, fρ x ∈ Set.Icc (0 : ℝ) 1 := restrictFun_mem_Icc hf_rng _ _
  set μ₂ : ℝ := p * V / 2
  have hμ₂_pos : 0 < μ₂ := by positivity
  set θ₂ : ℝ := μ₂ ^ 2 / ((d : ℝ) ^ C * (C : ℝ) ^ k)
  let J₂ : Finset ι := Finset.univ.filter fun j => θ₂ ≤ influence j fρ
  have hnot_empty : J₂.Nonempty := by
    by_contra hJe
    rw [Finset.not_nonempty_iff_eq_empty] at hJe
    have hsum_nonempty :
        μ₂ ≤ ∑ S with ¬S ⊆ J₂, fourierCoeff fρ S ^ 2 := by
      have hvar_eq : varRho s y = ∑ S with S ≠ ∅, fourierCoeff fρ S ^ 2 := by
        dsimp only [varRho, fρ]
        exact expect_sub_expect_sq_eq_sum_fourierCoeff_sq fρ
      have hfilt_eq :
          (Finset.univ.filter fun S : Finset ι => ¬S ⊆ J₂) =
            Finset.univ.filter fun S : Finset ι => S ≠ ∅ := by
        ext S
        simp [hJe, Finset.subset_empty]
      rw [hfilt_eq, ← hvar_eq]
      exact hvar_y
    have htail_ge := hthm28 hk_pos (by omega) hfρ_deg hfρ_rng hμ₂_pos hsum_nonempty
    have h2thr_le_tail : 2 * thr ≤ ∑ S with k < #S, fourierCoeff fρ S ^ 2 := by
      have h2 : 2 * thr = μ₂ / (d : ℝ) ^ Bexp := by
        dsimp only [thr, μ, μ₂]; ring
      rw [h2]
      exact (div_le_div_of_nonneg_left hμ₂_pos.le (by positivity) hC_pow_le).trans htail_ge
    have hsub :
        (Finset.univ.filter fun T : Finset ι => k < #T) ⊆
          Finset.univ.filter fun T : Finset ι => 5 * Real.log d < (#T : ℝ) := by
      intro T hT
      have hTk : (k : ℝ) < (#T : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hT).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ T, hr_lt_k.trans hTk⟩
    have htail_le :
        (∑ S with k < #S, fourierCoeff fρ S ^ 2) ≤
          ∑ T with 5 * Real.log d < (#T : ℝ), fourierCoeff fρ T ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have : 2 * thr ≤ thr := h2thr_le_tail.trans (htail_le.trans hgood_y)
    linarith
  rcases hnot_empty with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  have hθ_ge : V ^ 2 / (d : ℝ) ^ C₂ ≤ θ₂ := by
    have hC₁_pos : 0 < C₁ := by positivity
    have hL_nn : 0 ≤ L := by
      have : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      dsimp only [L, B₀]; linarith
    have hp_lo : (1 : ℝ) / (2 * C₁ * d) ≤ p := by
      dsimp only [p]
      calc (1 : ℝ) / (2 * C₁ * d) = (1 / 2 : ℝ) / (C₁ * d) := by ring
        _ ≤ Real.log d / (C₁ * d) :=
            div_le_div_of_nonneg_right hlogd_ge_half (by positivity)
    have hμ₂_lo : V / (8 * C₁ * d) ≤ μ₂ := by
      dsimp only [μ₂]
      calc V / (8 * C₁ * d) ≤ (1 / (2 * C₁ * d)) * V / 2 := by
            have : (1 / (2 * C₁ * d)) * V / 2 = V / (4 * C₁ * d) := by ring
            rw [this]
            gcongr
            norm_num
        _ ≤ p * V / 2 := by gcongr
    have hexp_2L : 64 * C₁ ^ 2 ≤ (d : ℝ) ^ (4 * L + 6) := by
      have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 ≤ 16 := by
        calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 4 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 2
          _ = 16 := by norm_num
      have hC₁_rpow : C₁ ^ 2 ≤ (2 : ℝ) ^ (4 * L) := by
        calc C₁ ^ 2 = (Real.exp L) ^ 2 := rfl
          _ = (Real.exp 2) ^ L := by
              rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (Real.exp_pos 2), Real.log_exp,
                Nat.cast_ofNat]
          _ ≤ (16 : ℝ) ^ L := Real.rpow_le_rpow (Real.exp_pos 2).le he2 hL_nn
          _ = (2 : ℝ) ^ (4 * L) := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      calc 64 * C₁ ^ 2 ≤ 64 * (2 : ℝ) ^ (4 * L) := by gcongr
        _ = (2 : ℝ) ^ (4 * L + 6) := by
            rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (6 : ℝ) = 64 by norm_num]; ring
        _ ≤ (d : ℝ) ^ (4 * L + 6) := Real.rpow_le_rpow (by norm_num) hd_ge2 (by linarith)
    have hden_le :
        (d : ℝ) ^ C * (C : ℝ) ^ k * (8 * C₁ * d) ^ 2 ≤ (d : ℝ) ^ C₂ := by
      calc (d : ℝ) ^ C * (C : ℝ) ^ k * (8 * C₁ * d) ^ 2
          ≤ (d : ℝ) ^ Bexp * ((64 * C₁ ^ 2) * (d : ℝ) ^ 2) := by
            gcongr; ring_nf; exact le_rfl
        _ ≤ (d : ℝ) ^ Bexp * ((d : ℝ) ^ (4 * L + 6) * (d : ℝ) ^ 2) := by gcongr
        _ = (d : ℝ) ^ C₂ := by
            rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
            dsimp only [C₂]
            congr 1; ring
    calc V ^ 2 / (d : ℝ) ^ C₂
        ≤ V ^ 2 / ((d : ℝ) ^ C * (C : ℝ) ^ k * (8 * C₁ * d) ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg V) (by positivity) hden_le
      _ = (V / (8 * C₁ * d)) ^ 2 / ((d : ℝ) ^ C * (C : ℝ) ^ k) := by ring
      _ ≤ μ₂ ^ 2 / ((d : ℝ) ^ C * (C : ℝ) ^ k) := by gcongr
  exact hθ_ge.trans (Finset.mem_filter.1 hj).2

/-- **Theorem 5**: Aaronson–Ambainis influence lower bound for random restrictions of
`[0, 1]`-valued degree-`d` polynomials with `Var[f] ≥ 1 / d`. -/
public theorem theorem5_aaronson_ambainis_rr :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ},
        2 ≤ d → ∀ {f : (ι → Bool) → ℝ}, f ∈ lowDegree ℝ ι d →
        (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        (1 : ℝ) / d ≤ 𝔼 x, (f x - 𝔼 z, f z) ^ 2 →
        (let V : ℝ := 𝔼 x, (f x - 𝔼 z, f z) ^ 2
        let p : ℝ := Real.log d / (C₁ * d)
        0 ≤ p ∧ p ≤ 1 ∧
          V * Real.log d / (50 * C₁ * d) ≤
            bernoulliAverage p fun s =>
              (dens {y : ι → Bool |
                ∃ j : ι, V ^ 2 / (d : ℝ) ^ C₂ ≤
                  influence j (restrictFun f (liveSet s) y)} : ℝ)) :=
  theorem30_random_restriction_influence

/-! ### Corollary: `(1, ε)`-sensitive fraction of inputs (`paper.md:62`) -/

private theorem influence_eq_quarter_expect_sub_flipOn {ι : Type u} [Fintype ι] [DecidableEq ι]
    (j : ι) (g : (ι → Bool) → ℝ) :
    4 * influence j g = 𝔼 x, (g x - g (flipOn {j} x)) ^ 2 := by
  simp only [influence, derivative]
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  have h1 : Function.update x j false = if x j then flipOn {j} x else x := by
    funext i
    by_cases hij : i = j
    · subst hij
      cases hx : x i <;> simp [Function.update, flipOn, hx]
    · cases x j <;> simp [Function.update, flipOn, hij]
  have h2 : Function.update x j true = if x j then x else flipOn {j} x := by
    funext i
    by_cases hij : i = j
    · subst hij
      cases hx : x i <;> simp [Function.update, flipOn, hx]
    · cases x j <;> simp [Function.update, flipOn, hij]
  cases hxj : x j <;> simp only [hxj, Bool.false_eq_true, ↓reduceIte] at h1 h2
  · rw [h1, h2]; ring
  · rw [h1, h2]; ring

/-- **Corollary (Sensitivity on block size 1)**: for `[0, 1]`-valued degree-`d` polynomials
(`d ≥ 2`) with `Var[f] ≥ 1 / d`, at least a `c (Var[f] / d)^{K}` fraction of inputs are
`(1, 2 Var[f]² / d^{C₂})`-sensitive (`paper.md:62`). -/
public theorem corollary_one_eps_sensitive_fraction :
    ∃ c C₂ K : ℝ, 0 < c ∧ 0 < C₂ ∧ 0 < K ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ},
        2 ≤ d → ∀ {f : (ι → Bool) → ℝ}, f ∈ lowDegree ℝ ι d →
        (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        (1 : ℝ) / d ≤ 𝔼 x, (f x - 𝔼 z, f z) ^ 2 →
        (let V : ℝ := 𝔼 x, (f x - 𝔼 z, f z) ^ 2
        c * (V / d) ^ K ≤
          (dens (@Finset.filter (ι → Bool)
            (fun x => HasSensitiveBlock f 1 (2 * V ^ 2 / (d : ℝ) ^ C₂) x)
            (Classical.decPred _) Finset.univ) : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁_pos, hC₂_pos, hthm30⟩ := theorem30_random_restriction_influence
  refine ⟨1 / (100 * C₁), C₂, C₂ + 3, by positivity, hC₂_pos, by linarith, ?_⟩
  intro ι _ _ d hd f hf_deg hf_rng hV V
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hV_le : V ≤ 1 / 4 := variance_le_one_fourth_of_mem_Icc hf_rng
  obtain ⟨hp0, hp1, havg⟩ := hthm30 hd hf_deg hf_rng hV
  let p : ℝ := Real.log d / (C₁ * d)
  let G (s : ι → Bool) : ℝ :=
    (dens {y : ι → Bool |
      ∃ j : ι, V ^ 2 / (d : ℝ) ^ C₂ ≤ influence j (restrictFun f (liveSet s) y)} : ℝ)
  have hexists_s : ∃ s : ι → Bool, V * Real.log d / (50 * C₁ * d) ≤ G s := by
    by_contra hall
    push Not at hall
    have hw_nn (s : ι → Bool) : 0 ≤ bernoulliWeight p s :=
      Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
    have hex_pos : ∃ s₀ : ι → Bool, 0 < bernoulliWeight p s₀ := by
      by_contra hnone
      push Not at hnone
      have hsum0 : bernoulliAverage p (fun _ : ι → Bool => (1 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun s _ => by
          have hs0 : bernoulliWeight p s = 0 := le_antisymm (hnone s) (hw_nn s)
          simp [hs0]
      rw [bernoulliAverage_const] at hsum0
      norm_num at hsum0
    rcases hex_pos with ⟨s₀, hs₀_pos⟩
    have hlt : bernoulliAverage p G < V * Real.log d / (50 * C₁ * d) := by
      have hs0 : s₀ ∈ Finset.univ := Finset.mem_univ _
      have hterm :
          bernoulliWeight p s₀ * G s₀ <
            bernoulliWeight p s₀ * (V * Real.log d / (50 * C₁ * d)) :=
        mul_lt_mul_of_pos_left (hall s₀) hs₀_pos
      have hsum_lt :
          ∑ s : ι → Bool, bernoulliWeight p s * G s <
            ∑ s : ι → Bool, bernoulliWeight p s * (V * Real.log d / (50 * C₁ * d)) :=
        Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hall s).le (hw_nn s))
          ⟨s₀, hs0, hterm⟩
      calc bernoulliAverage p G < bernoulliAverage p (fun _ => V * Real.log d / (50 * C₁ * d)) :=
            hsum_lt
        _ = V * Real.log d / (50 * C₁ * d) := bernoulliAverage_const _ _
    exact absurd havg (not_le.2 hlt)
  rcases hexists_s with ⟨s, hs⟩
  set S : Finset ι := liveSet s
  set ε : ℝ := 2 * V ^ 2 / (d : ℝ) ^ C₂
  have hε_pos : 0 < ε := by positivity
  have hfiber (y : ι → Bool) :
      (if ∃ j : ι, V ^ 2 / (d : ℝ) ^ C₂ ≤ influence j (restrictFun f S y) then 1 else 0) * ε ≤
        (dens (@Finset.filter (ι → Bool) (fun x => HasSensitiveBlock f 1 ε (S.piecewise x y))
          (Classical.decPred _) Finset.univ) : ℝ) := by
    split_ifs with hy
    · rw [one_mul]
      rcases hy with ⟨j, hj⟩
      have hjS : j ∈ S := by
        by_contra hjn
        have hzero : influence j (restrictFun f S y) = 0 :=
          influence_restrictFun_eq_zero_of_notMem f S y hjn
        rw [hzero] at hj
        have : (0 : ℝ) < V ^ 2 / (d : ℝ) ^ C₂ := by positivity
        linarith
      let X (x : ι → Bool) : ℝ := |f (S.piecewise x y) - f (flipOn {j} (S.piecewise x y))|
      have hX_le (x : ι → Bool) : X x ≤ 1 := by
        have ha := hf_rng (S.piecewise x y)
        have hb := hf_rng (flipOn {j} (S.piecewise x y))
        rw [abs_le]
        exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      have hsq_le (x : ι → Bool) : X x ^ 2 ≤ X x := by
        have h0 : 0 ≤ X x := abs_nonneg _
        nlinarith [hX_le x]
      have hpiece (x : ι → Bool) :
          S.piecewise (flipOn {j} x) y = flipOn {j} (S.piecewise x y) := by
        funext i
        by_cases hiS : i ∈ S <;> by_cases hij : i = j <;> simp_all [Finset.piecewise, flipOn]
      have h4inf : 4 * influence j (restrictFun f S y) = 𝔼 x, X x ^ 2 := by
        rw [influence_eq_quarter_expect_sub_flipOn]
        refine Finset.expect_congr rfl fun x _ => ?_
        dsimp only [X]
        rw [restrictFun_apply, restrictFun_apply, hpiece x, sq_abs]
      have hEX : 2 * ε ≤ 𝔼 x, X x := by
        calc 2 * ε = 4 * (V ^ 2 / (d : ℝ) ^ C₂) := by dsimp only [ε]; ring
          _ ≤ 4 * influence j (restrictFun f S y) := by gcongr
          _ = 𝔼 x, X x ^ 2 := h4inf
          _ ≤ 𝔼 x, X x := Finset.expect_le_expect fun x _ => hsq_le x
      have hmarkov := lemma13_reverse_markov X (by norm_num) (by positivity) hX_le hEX
      rw [mul_one, show (2 * ε) / 2 = ε by ring] at hmarkov
      have hsub :
          ({x : ι → Bool | ε ≤ X x} : Finset (ι → Bool)) ⊆
            @Finset.filter (ι → Bool) (fun x => HasSensitiveBlock f 1 ε (S.piecewise x y))
              (Classical.decPred _) Finset.univ := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨{j}, by simp, (Finset.mem_filter.1 hx).2⟩
      exact hmarkov.trans (NNRat.cast_le.2 (dens_le_dens hsub))
    · rw [zero_mul]
      exact NNRat.cast_nonneg _
  have hdens_eq :
      (dens (@Finset.filter (ι → Bool) (fun z => HasSensitiveBlock f 1 ε z)
        (Classical.decPred _) Finset.univ) : ℝ) =
        𝔼 y : ι → Bool, (dens (@Finset.filter (ι → Bool)
          (fun x => HasSensitiveBlock f 1 ε (S.piecewise x y))
          (Classical.decPred _) Finset.univ) : ℝ) := by
    have hL :
        (dens (@Finset.filter (ι → Bool) (fun z => HasSensitiveBlock f 1 ε z)
          (Classical.decPred _) Finset.univ) : ℝ) =
          𝔼 z : ι → Bool, @ite ℝ (HasSensitiveBlock f 1 ε z) (Classical.propDecidable _) 1 0 := by
      rw [dens, NNRat.cast_div, NNRat.cast_natCast, Finset.card_filter,
        Finset.expect_eq_sum_div_card, Finset.card_univ]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rfl
    have hR (y : ι → Bool) :
        (dens (@Finset.filter (ι → Bool) (fun x => HasSensitiveBlock f 1 ε (S.piecewise x y))
          (Classical.decPred _) Finset.univ) : ℝ) =
          𝔼 x : ι → Bool, @ite ℝ (HasSensitiveBlock f 1 ε (S.piecewise x y))
            (Classical.propDecidable _) 1 0 := by
      rw [dens, NNRat.cast_div, NNRat.cast_natCast, Finset.card_filter,
        Finset.expect_eq_sum_div_card, Finset.card_univ]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rfl
    simp_rw [hL, hR]
    exact (expect_expect_piecewise
      (fun z => @ite ℝ (HasSensitiveBlock f 1 ε z) (Classical.propDecidable _) 1 0) S).symm
  have havg_dens :
      G s * ε ≤ (dens (@Finset.filter (ι → Bool) (fun z => HasSensitiveBlock f 1 ε z)
        (Classical.decPred _) Finset.univ) : ℝ) := by
    rw [hdens_eq]
    calc G s * ε
        = (𝔼 y : ι → Bool,
            if ∃ j : ι, V ^ 2 / (d : ℝ) ^ C₂ ≤ influence j (restrictFun f S y) then (1 : ℝ)
            else 0) * ε := by
          rw [Fintype.expect_boole]
      _ = 𝔼 y : ι → Bool,
            (if ∃ j : ι, V ^ 2 / (d : ℝ) ^ C₂ ≤ influence j (restrictFun f S y) then (1 : ℝ)
              else 0) * ε := by
          rw [Finset.expect_mul]
      _ ≤ 𝔼 y : ι → Bool,
            (dens (@Finset.filter (ι → Bool)
              (fun x => HasSensitiveBlock f 1 ε (S.piecewise x y))
              (Classical.decPred _) Finset.univ) : ℝ) :=
          Finset.expect_le_expect fun y _ => hfiber y
  have hlogd_ge_half : (1 / 2 : ℝ) ≤ Real.log d :=
    one_half_lt_log_two.le.trans (Real.log_le_log (by norm_num) hd_ge2)
  have hlower : 1 / (100 * C₁) * (V / d) ^ (C₂ + 3) ≤ G s * ε := by
    have hVs : 1 / (50 * C₁) * (V ^ 3 / (d : ℝ) ^ (C₂ + 1)) ≤ G s * ε := by
      calc 1 / (50 * C₁) * (V ^ 3 / (d : ℝ) ^ (C₂ + 1))
          = (V * (1 / 2) / (50 * C₁ * d)) * ε := by
            dsimp only [ε]
            rw [Real.rpow_add hd_pos, Real.rpow_one]
            field_simp [hd_pos.ne', hC₁_pos.ne']
        _ ≤ (V * Real.log d / (50 * C₁ * d)) * ε := by gcongr
        _ ≤ G s * ε := mul_le_mul_of_nonneg_right hs hε_pos.le
    have hV3_eq : (V / d) ^ (3 : ℝ) = V ^ 3 / (d : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
    have hrpow_le : (V / d) ^ (C₂ + 3) ≤ V ^ 3 / (d : ℝ) ^ (C₂ + 1) := by
      have hVd_le : V / d ≤ 1 := by
        rw [div_le_one hd_pos]
        linarith [hV_le]
      calc (V / d) ^ (C₂ + 3)
          = (V / d) ^ C₂ * (V / d) ^ (3 : ℝ) := Real.rpow_add (by positivity) C₂ 3
        _ = (V / d) ^ C₂ * (V ^ 3 / (d : ℝ) ^ 3) := by rw [hV3_eq]
        _ ≤ (1 / d : ℝ) ^ C₂ * (V ^ 3 / (d : ℝ) ^ 3) := by
            gcongr
            linarith [hV_le]
        _ ≤ (1 / d : ℝ) ^ C₂ * (V ^ 3 / (d : ℝ)) := by
            gcongr
            exact le_self_pow₀ (by linarith [hd_ge2]) (by norm_num : (3 : ℕ) ≠ 0)
        _ = V ^ 3 / (d : ℝ) ^ (C₂ + 1) := by
            rw [one_div, Real.inv_rpow hd_pos.le, Real.rpow_add hd_pos, Real.rpow_one]
            ring
    calc 1 / (100 * C₁) * (V / d) ^ (C₂ + 3)
        ≤ 1 / (50 * C₁) * (V / d) ^ (C₂ + 3) := by gcongr; norm_num
      _ ≤ 1 / (50 * C₁) * (V ^ 3 / (d : ℝ) ^ (C₂ + 1)) := by gcongr
      _ ≤ G s * ε := hVs
  exact hlower.trans havg_dens

end MainProbability

end

end Papers.lipics_itcs_2025_17

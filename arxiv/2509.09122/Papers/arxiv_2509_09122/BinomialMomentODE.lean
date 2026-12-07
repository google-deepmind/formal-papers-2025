module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntao Lu, Yunxin Zhang, "Approximation
   Error of the Burst Approximation for a Stochastic Gene Expression Model", arXiv:2509.09122
   (v3), https://arxiv.org/abs/2509.09122. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09122.BinomialMoments
public import Papers.arxiv_2509_09122.ModelEquivalence

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Time-Dependent Binomial Moment ODE Hierarchy and Poisson–Markov Witnesses

Formalization of the time-dependent binomial moment ODE hierarchy in Section 3.3 (Eq. `\eqref{ODE}`)
of Yuntao Lu and Yunxin Zhang, *Approximation Error of the Burst Approximation for a Stochastic
Gene Expression Model* (`arXiv:2509.09122v3`), proved under standard Lean axioms, together with
joint non-vacuity witnesses on the explicit 2-state Poisson–Markov solution `twoStatePoissonSol`:

1. **Binomial moment ODE hierarchy (`binomialMoment_ode_hierarchy_series`,
   `binomialMoment_ode_hierarchy`)**: termwise derivation from `SatisfiesCME` to the coupled linear
   ODE system
   `d/dt 𝓑_{p,q}(t) = 𝓑_{p,q}(t)(D - (up + δq)I) + 𝓑_{p-1,q}(t) D₁ + vp 𝓑_{p,q-1}(t) +
   v(p + 1) 𝓑_{p+1,q-1}(t)`.
2. **2-State Poisson–Markov witnesses (`twoStatePoissonSol_satisfies_moment_hyp`,
   `twoStatePoissonSol_binomialMoment_ode_witness`,
   `twoStatePoissonSol_pmf_reconstruction_witness`)**: joint non-vacuity certificates for the
   binomial moment ODE hierarchy, generating function expansion, and alternating binomial PMF
   reconstruction.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Topology
open scoped BigOperators Matrix.Norms.Operator

namespace Papers.arxiv_2509_09122

/-! ### Time-dependent binomial moment ODE hierarchy -/

section MomentODE

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma choose_succ_eq_add_ite (m p : ℕ) :
    Nat.choose (m + 1) p = Nat.choose m p + if 0 < p then Nat.choose m (p - 1) else 0 := by
  cases p with | zero => simp | succ p => simp [Nat.choose_succ_succ, add_comm]

private lemma choose_sub_one_le_choose_succ (n q : ℕ) (hq : 0 < q) :
    Nat.choose n (q - 1) ≤ Nat.choose (n + 1) q := by
  cases q with | zero => omega | succ q' => simp [Nat.choose_succ_succ]

private lemma mul_choose_eq_succ_add (m p : ℕ) :
    m * Nat.choose m p = (p + 1) * Nat.choose m (p + 1) + p * Nat.choose m p := by
  have h1 : (m + 1) * Nat.choose m p = (p + 1) * Nat.choose (m + 1) (p + 1) :=
    (Nat.add_one_mul_choose_eq m p).trans (Nat.mul_comm _ _)
  rw [Nat.choose_succ_succ] at h1; linarith

private lemma choose_add_one_mul_real (m p : ℕ) :
    (((m + 1) * Nat.choose m p : ℕ) : ℝ) =
      ((p : ℝ) + 1) * (Nat.choose (m + 1) (p + 1) : ℝ) := by
  exact_mod_cast (Nat.add_one_mul_choose_eq m p).trans (Nat.mul_comm _ _)

private lemma mul_choose_real (m p : ℕ) :
    (m : ℝ) * (Nat.choose m p : ℝ) =
      ((p : ℝ) + 1) * (Nat.choose m (p + 1) : ℝ) + (p : ℝ) * (Nat.choose m p : ℝ) := by
  exact_mod_cast mul_choose_eq_succ_add m p

private lemma summable_binomialMoment_slice {Q : ℕ → ℕ → Matrix S S ℝ} {p q a b : ℕ}
    (hsumm : Summable fun k : ℕ × ℕ ↦
      ((k.1 + 1 : ℝ) * (k.2 + 1 : ℝ) *
        ((Nat.choose (k.1 + 1) p * Nat.choose (k.2 + 1) q : ℕ) : ℝ)) * ‖Q k.1 k.2‖)
    (ha : a = p ∨ (0 < p ∧ a = p - 1) ∨ a = p + 1) (hb : b = q ∨ (0 < q ∧ b = q - 1)) :
    Summable fun k : ℕ × ℕ ↦ ((Nat.choose k.1 a * Nat.choose k.2 b : ℕ) : ℝ) • Q k.1 k.2 := by
  refine Summable.of_norm_bounded hsumm fun ⟨m, n⟩ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
  have hb_le : (Nat.choose n b : ℝ) ≤ (Nat.choose (n + 1) q : ℝ) := by
    rcases hb with rfl | ⟨hq, rfl⟩
    · exact Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.le_succ n))
    · exact Nat.cast_le.mpr (choose_sub_one_le_choose_succ n q hq)
  have ha_le : ((Nat.choose m a : ℕ) : ℝ) ≤ (m + 1 : ℝ) * (Nat.choose (m + 1) p : ℝ) := by
    rcases ha with rfl | ⟨hp, rfl⟩ | rfl
    · have h1 := Nat.cast_le (α := ℝ).mpr (Nat.choose_le_choose a (Nat.le_succ m))
      nlinarith [show (1 : ℝ) ≤ (m : ℝ) + 1 by exact_mod_cast Nat.succ_pos m,
        show (0 : ℝ) ≤ (Nat.choose (m + 1) a : ℝ) by positivity]
    · have h1 := Nat.cast_le (α := ℝ).mpr (choose_sub_one_le_choose_succ m p hp)
      nlinarith [show (1 : ℝ) ≤ (m : ℝ) + 1 by exact_mod_cast Nat.succ_pos m,
        show (0 : ℝ) ≤ (Nat.choose (m + 1) p : ℝ) by positivity]
    · have h1 : (p + 1) * Nat.choose m (p + 1) ≤ (m + 1) * Nat.choose (m + 1) p := by
        have := mul_choose_eq_succ_add m p
        exact (by omega : (p + 1) * Nat.choose m (p + 1) ≤ m * Nat.choose m p).trans
          (Nat.mul_le_mul (Nat.le_succ m) (Nat.choose_le_choose p (Nat.le_succ m)))
      exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.succ_pos p)).trans h1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
  push_cast
  calc ((Nat.choose m a : ℝ) * (Nat.choose n b : ℝ)) * ‖Q m n‖
      ≤ (((m : ℝ) + 1) * (Nat.choose (m + 1) p : ℝ) * (Nat.choose (n + 1) q : ℝ)) * ‖Q m n‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul ha_le hb_le (by positivity) (by positivity))
          (norm_nonneg (Q m n))
    _ = (((m : ℝ) + 1) * 1 * ((Nat.choose (m + 1) p : ℝ) * (Nat.choose (n + 1) q : ℝ))) *
          ‖Q m n‖ := by ring
    _ ≤ (((m : ℝ) + 1) * ((n : ℝ) + 1) *
          ((Nat.choose (m + 1) p : ℝ) * (Nat.choose (n + 1) q : ℝ))) * ‖Q m n‖ := by gcongr

private lemma summable_binomialMoment_mul_coord {Q : ℕ → ℕ → Matrix S S ℝ} {p q : ℕ}
    (hsumm : Summable fun k : ℕ × ℕ ↦
      ((k.1 + 1 : ℝ) * (k.2 + 1 : ℝ) *
        ((Nat.choose (k.1 + 1) p * Nat.choose (k.2 + 1) q : ℕ) : ℝ)) * ‖Q k.1 k.2‖)
    {c : ℕ × ℕ → ℝ} (hc0 : ∀ k, 0 ≤ c k) (hc : ∀ k, c k ≤ (k.1 + 1 : ℝ) * (k.2 + 1 : ℝ)) :
    Summable fun k : ℕ × ℕ ↦
      (c k * ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ)) • Q k.1 k.2 := by
  refine Summable.of_norm_bounded hsumm fun ⟨m, n⟩ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 (m, n)), Nat.abs_cast]
  have hch : ((Nat.choose m p * Nat.choose n q : ℕ) : ℝ) ≤
      ((Nat.choose (m + 1) p * Nat.choose (n + 1) q : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul (Nat.choose_le_choose p (Nat.le_succ m))
      (Nat.choose_le_choose q (Nat.le_succ n)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hc (m, n)) hch (Nat.cast_nonneg _) (by positivity)) (norm_nonneg _)

private lemma tsum_cme_D₀_D₁ (R : GeneExpressionRates S) {Q : ℕ → ℕ → Matrix S S ℝ} {p q : ℕ}
    (hsumm : Summable fun k : ℕ × ℕ ↦
      ((k.1 + 1 : ℝ) * (k.2 + 1 : ℝ) *
        ((Nat.choose (k.1 + 1) p * Nat.choose (k.2 + 1) q : ℕ) : ℝ)) * ‖Q k.1 k.2‖) :
    (Summable fun k : ℕ × ℕ ↦
      ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) • (Q k.1 k.2 * R.D₀)) ∧
    (∑' k : ℕ × ℕ, ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) • (Q k.1 k.2 * R.D₀)) =
      binomialMoment Q p q * R.D₀ ∧
    (Summable fun k : ℕ × ℕ ↦
      ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) •
        (if 0 < k.1 then Q (k.1 - 1) k.2 * R.D₁ else 0)) ∧
    (∑' k : ℕ × ℕ, ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) •
      (if 0 < k.1 then Q (k.1 - 1) k.2 * R.D₁ else 0)) =
      binomialMoment Q p q * R.D₁ +
        (if 0 < p then binomialMoment Q (p - 1) q * R.D₁ else 0) := by
  let w (a b : ℕ) (k : ℕ × ℕ) : ℝ := ((Nat.choose k.1 a * Nat.choose k.2 b : ℕ) : ℝ)
  have hbase := summable_binomialMoment_slice hsumm (Or.inl rfl) (Or.inl rfl)
  let mulD₀ : Matrix S S ℝ →L[ℝ] Matrix S S ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix S S ℝ)).flip R.D₀
  let mulD₁ : Matrix S S ℝ →L[ℝ] Matrix S S ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix S S ℝ)).flip R.D₁
  let g : ℕ × ℕ → Matrix S S ℝ := fun k ↦ w p q (k.1 + 1, k.2) • (Q k.1 k.2 * R.D₁)
  have h1s := (mulD₁.summable hbase).congr fun _ ↦ smul_mul_assoc _ _ _
  have h1t : (∑' k, w p q k • (Q k.1 k.2 * R.D₁)) = binomialMoment Q p q * R.D₁ :=
    (tsum_congr fun _ ↦ (smul_mul_assoc _ _ _).symm).trans (mulD₁.map_tsum hbase).symm
  have hg : Summable g ∧ (∑' k, g k) = binomialMoment Q p q * R.D₁ +
      (if 0 < p then binomialMoment Q (p - 1) q * R.D₁ else 0) := by
    by_cases hp : 0 < p
    · simp only [hp, ↓reduceIte]
      have hb2 := summable_binomialMoment_slice hsumm (Or.inr (Or.inl ⟨hp, rfl⟩)) (Or.inl rfl)
      have h2s := (mulD₁.summable hb2).congr fun _ ↦ smul_mul_assoc _ _ _
      have h2t : (∑' k, w (p - 1) q k • (Q k.1 k.2 * R.D₁)) =
          binomialMoment Q (p - 1) q * R.D₁ :=
        (tsum_congr fun _ ↦ (smul_mul_assoc _ _ _).symm).trans (mulD₁.map_tsum hb2).symm
      have hpt : g = fun k ↦ w p q k • (Q k.1 k.2 * R.D₁) + w (p - 1) q k • (Q k.1 k.2 * R.D₁) := by
        funext ⟨m, n⟩
        simp only [g, w, choose_succ_eq_add_ite, hp, ↓reduceIte, Nat.add_mul, Nat.cast_add,
          add_smul]
      exact ⟨hpt ▸ h1s.add h2s, by rw [hpt, h1s.tsum_add h2s, h1t, h2t]⟩
    · simp only [hp, ↓reduceIte, add_zero]
      have hpt : g = fun k ↦ w p q k • (Q k.1 k.2 * R.D₁) := by
        funext ⟨m, n⟩; simp only [g, w, choose_succ_eq_add_ite, hp, ↓reduceIte, add_zero]
      exact ⟨hpt ▸ h1s, by rw [hpt, h1t]⟩
  have hshift : (fun k : ℕ × ℕ ↦ w p q k • (if 0 < k.1 then Q (k.1 - 1) k.2 * R.D₁ else 0)) =
      fun k ↦ if 0 < k.1 then g (k.1 - 1, k.2) else 0 := by funext ⟨m, n⟩; cases m <;> simp [g, w]
  exact ⟨(mulD₀.summable hbase).congr fun _ ↦ smul_mul_assoc _ _ _,
    (tsum_congr fun _ ↦ (smul_mul_assoc _ _ _).symm).trans (mulD₀.map_tsum hbase).symm,
    hshift ▸ summable_prod_shift_fst hg.1, by rw [hshift, tsum_prod_shift_fst, hg.2]⟩

private lemma tsum_cme_v (R : GeneExpressionRates S) {Q : ℕ → ℕ → Matrix S S ℝ} {p q : ℕ}
    (hsumm : Summable fun k : ℕ × ℕ ↦
      ((k.1 + 1 : ℝ) * (k.2 + 1 : ℝ) *
        ((Nat.choose (k.1 + 1) p * Nat.choose (k.2 + 1) q : ℕ) : ℝ)) * ‖Q k.1 k.2‖) :
    (Summable fun k : ℕ × ℕ ↦
      ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) •
        (if 0 < k.2 then ((k.1 : ℝ) * R.v) • Q k.1 (k.2 - 1) else 0)) ∧
    (∑' k : ℕ × ℕ, ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) •
      (if 0 < k.2 then ((k.1 : ℝ) * R.v) • Q k.1 (k.2 - 1) else 0)) =
      (R.v • ∑' k : ℕ × ℕ,
        ((k.1 : ℝ) * ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ)) • Q k.1 k.2) +
        (if 0 < q then
          ((p : ℝ) * R.v) • binomialMoment Q p (q - 1) +
          (((p + 1 : ℕ) : ℝ) * R.v) • binomialMoment Q (p + 1) (q - 1)
        else 0) := by
  let w (a b : ℕ) (k : ℕ × ℕ) : ℝ := ((Nat.choose k.1 a * Nat.choose k.2 b : ℕ) : ℝ)
  have hm_summ := summable_binomialMoment_mul_coord hsumm (c := fun k ↦ (k.1 : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) fun ⟨m, n⟩ ↦ by
      nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  let g : ℕ × ℕ → Matrix S S ℝ := fun k ↦ w p q (k.1, k.2 + 1) • (((k.1 : ℝ) * R.v) • Q k.1 k.2)
  have h1s := hm_summ.const_smul R.v; have h1t := hm_summ.tsum_const_smul R.v
  have hg : Summable g ∧ (∑' k, g k) = (R.v • ∑' k, ((k.1 : ℝ) * w p q k) • Q k.1 k.2) +
      (if 0 < q then ((p : ℝ) * R.v) • binomialMoment Q p (q - 1) +
        (((p + 1 : ℕ) : ℝ) * R.v) • binomialMoment Q (p + 1) (q - 1) else 0) := by
    by_cases hq : 0 < q
    · simp only [hq, ↓reduceIte, binomialMoment_def]
      have hbm1 := summable_binomialMoment_slice hsumm (Or.inl rfl) (Or.inr ⟨hq, rfl⟩)
      have hbm2 := summable_binomialMoment_slice hsumm (Or.inr (Or.inr rfl)) (Or.inr ⟨hq, rfl⟩)
      have h2s := (hbm1.const_smul ((p : ℝ) * R.v)).add
        (hbm2.const_smul (((p + 1 : ℕ) : ℝ) * R.v))
      have hpt : g = fun k ↦ R.v • ((k.1 : ℝ) * w p q k) • Q k.1 k.2 +
          (((p : ℝ) * R.v) • w p (q - 1) k • Q k.1 k.2 +
           (((p + 1 : ℕ) : ℝ) * R.v) • w (p + 1) (q - 1) k • Q k.1 k.2) := by
        funext ⟨m, n⟩
        simp only [g, w, choose_succ_eq_add_ite, hq, ↓reduceIte, Nat.mul_add, Nat.cast_add,
          smul_smul, ← add_smul]
        congr 1; push_cast
        linear_combination (Nat.choose n (q - 1) : ℝ) * R.v * mul_choose_real m p
      refine ⟨hpt ▸ h1s.add h2s, ?_⟩
      rw [hpt, h1s.tsum_add h2s, h1t, (hbm1.const_smul _).tsum_add (hbm2.const_smul _),
        hbm1.tsum_const_smul, hbm2.tsum_const_smul]
    · simp only [hq, ↓reduceIte, add_zero]
      have hpt : g = fun k ↦ R.v • ((k.1 : ℝ) * w p q k) • Q k.1 k.2 := by
        funext ⟨m, n⟩
        simp only [g, w, choose_succ_eq_add_ite, hq, ↓reduceIte, add_zero, smul_smul]; congr 1; ring
      exact ⟨hpt ▸ h1s, by rw [hpt, h1t]⟩
  have hshift : (fun k : ℕ × ℕ ↦ w p q k • (if 0 < k.2 then ((k.1 : ℝ) * R.v) • Q k.1 (k.2 - 1)
      else 0)) = fun k ↦ if 0 < k.2 then g (k.1, k.2 - 1) else 0 := by
    funext ⟨m, n⟩; cases n <;> simp [g, w]
  exact ⟨hshift ▸ summable_prod_shift_snd hg.1, by rw [hshift, tsum_prod_shift_snd, hg.2]⟩

private lemma tsum_cme_u_δ (R : GeneExpressionRates S) {Q : ℕ → ℕ → Matrix S S ℝ} {p q : ℕ}
    (hsumm : Summable fun k : ℕ × ℕ ↦
      ((k.1 + 1 : ℝ) * (k.2 + 1 : ℝ) *
        ((Nat.choose (k.1 + 1) p * Nat.choose (k.2 + 1) q : ℕ) : ℝ)) * ‖Q k.1 k.2‖) :
    (Summable fun k : ℕ × ℕ ↦
      ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) •
        ((((k.1 + 1 : ℕ) : ℝ) * R.u) • Q (k.1 + 1) k.2)) ∧
    (Summable fun k : ℕ × ℕ ↦
      ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) •
        ((((k.2 + 1 : ℕ) : ℝ) * R.δ) • Q k.1 (k.2 + 1))) ∧
    (Summable fun k : ℕ × ℕ ↦
      ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) •
        (((k.1 : ℝ) * R.u + (k.2 : ℝ) * R.δ + (k.1 : ℝ) * R.v) • Q k.1 k.2)) ∧
    ((∑' k : ℕ × ℕ, ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) •
        ((((k.1 + 1 : ℕ) : ℝ) * R.u) • Q (k.1 + 1) k.2)) +
      (∑' k : ℕ × ℕ, ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) •
        ((((k.2 + 1 : ℕ) : ℝ) * R.δ) • Q k.1 (k.2 + 1))) -
      (∑' k : ℕ × ℕ, ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) •
        (((k.1 : ℝ) * R.u + (k.2 : ℝ) * R.δ + (k.1 : ℝ) * R.v) • Q k.1 k.2)) =
      -((p : ℝ) * R.u) • binomialMoment Q p q +
        -((q : ℝ) * R.δ) • binomialMoment Q p q -
        (R.v • ∑' k : ℕ × ℕ,
          ((k.1 : ℝ) * ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ)) • Q k.1 k.2)) := by
  let w (a b : ℕ) (k : ℕ × ℕ) : ℝ := ((Nat.choose k.1 a * Nat.choose k.2 b : ℕ) : ℝ)
  have hbase := summable_binomialMoment_slice hsumm (Or.inl rfl) (Or.inl rfl)
  have hm_summ := summable_binomialMoment_mul_coord hsumm (c := fun k ↦ (k.1 : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) fun ⟨m, n⟩ ↦ by
      nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hn_summ := summable_binomialMoment_mul_coord hsumm (c := fun k ↦ (k.2 : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) fun ⟨m, n⟩ ↦ by
      nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hs4_full : Summable fun k ↦ ((((p + 1 : ℕ) : ℝ) * R.u) * w (p + 1) q k) • Q k.1 k.2 :=
    (((hm_summ.add hbase).const_smul R.u).sub
      (hbase.const_smul (((p + 1 : ℕ) : ℝ) * R.u))).congr fun ⟨m, n⟩ ↦ by
        simp only [w, smul_smul, ← add_smul, ← sub_smul]; congr 1; push_cast
        linear_combination R.u * (Nat.choose n q : ℝ) * mul_choose_real m p
  have hterm4_pt : (fun k : ℕ × ℕ ↦ w p q k • ((((k.1 + 1 : ℕ) : ℝ) * R.u) • Q (k.1 + 1) k.2)) =
      fun k ↦ ((((p + 1 : ℕ) : ℝ) * R.u) * w (p + 1) q (k.1 + 1, k.2)) • Q (k.1 + 1) k.2 := by
    funext ⟨m, n⟩; simp only [w, smul_smul]; congr 1; push_cast
    have hch := choose_add_one_mul_real m p; push_cast at hch
    linear_combination (Nat.choose n q : ℝ) * R.u * hch
  have hs5_full : Summable fun k ↦ ((((q + 1 : ℕ) : ℝ) * R.δ) * w p (q + 1) k) • Q k.1 k.2 :=
    (((hn_summ.add hbase).const_smul R.δ).sub
      (hbase.const_smul (((q + 1 : ℕ) : ℝ) * R.δ))).congr fun ⟨m, n⟩ ↦ by
        simp only [w, smul_smul, ← add_smul, ← sub_smul]; congr 1; push_cast
        linear_combination R.δ * (Nat.choose m p : ℝ) * mul_choose_real n q
  have hterm5_pt : (fun k : ℕ × ℕ ↦ w p q k • ((((k.2 + 1 : ℕ) : ℝ) * R.δ) • Q k.1 (k.2 + 1))) =
      fun k ↦ ((((q + 1 : ℕ) : ℝ) * R.δ) * w p (q + 1) (k.1, k.2 + 1)) • Q k.1 (k.2 + 1) := by
    funext ⟨m, n⟩; simp only [w, smul_smul]; congr 1; push_cast
    have hch := choose_add_one_mul_real n q; push_cast at hch
    linear_combination (Nat.choose m p : ℝ) * R.δ * hch
  have hterm6_pt : (fun k : ℕ × ℕ ↦
      w p q k • (((k.1 : ℝ) * R.u + (k.2 : ℝ) * R.δ + (k.1 : ℝ) * R.v) • Q k.1 k.2)) =
      fun k ↦ (R.u • ((k.1 : ℝ) * w p q k) • Q k.1 k.2 + R.δ • ((k.2 : ℝ) * w p q k) • Q k.1 k.2) +
        R.v • ((k.1 : ℝ) * w p q k) • Q k.1 k.2 := by
    funext ⟨m, n⟩; simp only [w, smul_smul, ← add_smul]; congr 1; ring
  have hs4 : Summable fun k ↦ w p q k • ((((k.1 + 1 : ℕ) : ℝ) * R.u) • Q (k.1 + 1) k.2) := by
    rw [hterm4_pt]; exact hs4_full.comp_injective shiftFst_injective
  have hs5 : Summable fun k ↦ w p q k • ((((k.2 + 1 : ℕ) : ℝ) * R.δ) • Q k.1 (k.2 + 1)) := by
    rw [hterm5_pt]; exact hs5_full.comp_injective shiftSnd_injective
  have hs6 := hterm6_pt ▸ ((hm_summ.const_smul R.u).add (hn_summ.const_smul R.δ)).add
    (hm_summ.const_smul R.v)
  have hu_diff : (∑' k, w p q k • ((((k.1 + 1 : ℕ) : ℝ) * R.u) • Q (k.1 + 1) k.2)) -
      (R.u • ∑' k, ((k.1 : ℝ) * w p q k) • Q k.1 k.2) =
        -((p : ℝ) * R.u) • binomialMoment Q p q := by
    rw [hterm4_pt, tsum_prod_succ_fst (fun k ↦
        ((((p + 1 : ℕ) : ℝ) * R.u) * w (p + 1) q k) • Q k.1 k.2) (fun _ ↦ by simp [w]),
      ← hm_summ.tsum_const_smul R.u, binomialMoment_def,
      ← hbase.tsum_const_smul (-((p : ℝ) * R.u)), ← hs4_full.tsum_sub (hm_summ.const_smul R.u)]
    exact tsum_congr fun ⟨m, n⟩ ↦ by
      simp only [w, smul_smul, ← sub_smul]; congr 1; push_cast
      linear_combination -R.u * (Nat.choose n q : ℝ) * mul_choose_real m p
  have hδ_diff : (∑' k, w p q k • ((((k.2 + 1 : ℕ) : ℝ) * R.δ) • Q k.1 (k.2 + 1))) -
      (R.δ • ∑' k, ((k.2 : ℝ) * w p q k) • Q k.1 k.2) =
        -((q : ℝ) * R.δ) • binomialMoment Q p q := by
    rw [hterm5_pt, tsum_prod_succ_snd (fun k ↦
        ((((q + 1 : ℕ) : ℝ) * R.δ) * w p (q + 1) k) • Q k.1 k.2) (fun _ ↦ by simp [w]),
      ← hn_summ.tsum_const_smul R.δ, binomialMoment_def,
      ← hbase.tsum_const_smul (-((q : ℝ) * R.δ)), ← hs5_full.tsum_sub (hn_summ.const_smul R.δ)]
    exact tsum_congr fun ⟨m, n⟩ ↦ by
      simp only [w, smul_smul, ← sub_smul]; congr 1; push_cast
      linear_combination -R.δ * (Nat.choose m p : ℝ) * mul_choose_real n q
  refine ⟨hs4, hs5, hs6, ?_⟩
  have ha := hm_summ.const_smul R.u; have hb := hn_summ.const_smul R.δ
  rw [hterm6_pt, (ha.add hb).tsum_add (hm_summ.const_smul R.v), ha.tsum_add hb,
    hm_summ.tsum_const_smul, hn_summ.tsum_const_smul, hm_summ.tsum_const_smul,
    ← hu_diff, ← hδ_diff]; abel

/-- Termwise algebraic identity for the binomial moment ODE hierarchy from the matrix CME. -/
theorem binomialMoment_ode_hierarchy_series (R : GeneExpressionRates S)
    {P dP : ℝ → ℕ → ℕ → Matrix S S ℝ} {t : ℝ} {p q : ℕ}
    (hcme : SatisfiesCME R P dP t)
    {dB : Matrix S S ℝ}
    (hdB : dB = ∑' k : ℕ × ℕ, ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) • dP t k.1 k.2)
    (hsumm : Summable fun k : ℕ × ℕ ↦
      ((k.1 + 1 : ℝ) * (k.2 + 1 : ℝ) *
        ((Nat.choose (k.1 + 1) p * Nat.choose (k.2 + 1) q : ℕ) : ℝ)) * ‖P t k.1 k.2‖) :
    dB = binomialMoment (P t) p q * (R.D - ((p : ℝ) * R.u + (q : ℝ) * R.δ) • 1) +
      (if 0 < p then binomialMoment (P t) (p - 1) q * R.D₁ else 0) +
      (if 0 < q then
        ((p : ℝ) * R.v) • binomialMoment (P t) p (q - 1) +
        (((p + 1 : ℕ) : ℝ) * R.v) • binomialMoment (P t) (p + 1) (q - 1)
      else 0) := by
  obtain ⟨hs1, ht1, hs2, ht2⟩ := tsum_cme_D₀_D₁ R hsumm
  obtain ⟨hs3, ht3⟩ := tsum_cme_v R hsumm
  obtain ⟨hs4, hs5, hs6, huδ⟩ := tsum_cme_u_δ R hsumm
  let w (k : ℕ × ℕ) : ℝ := ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ)
  have hpoint : (fun k : ℕ × ℕ ↦ w k • dP t k.1 k.2) = fun k : ℕ × ℕ ↦
      w k • (P t k.1 k.2 * R.D₀) + w k • (if 0 < k.1 then P t (k.1 - 1) k.2 * R.D₁ else 0) +
      w k • (if 0 < k.2 then ((k.1 : ℝ) * R.v) • P t k.1 (k.2 - 1) else 0) +
      w k • ((((k.1 + 1 : ℕ) : ℝ) * R.u) • P t (k.1 + 1) k.2) +
      w k • ((((k.2 + 1 : ℕ) : ℝ) * R.δ) • P t k.1 (k.2 + 1)) -
      w k • (((k.1 : ℝ) * R.u + (k.2 : ℝ) * R.δ + (k.1 : ℝ) * R.v) • P t k.1 k.2) := by
    funext ⟨m, n⟩
    rw [hcme.2 m n, GeneExpressionRates.cmeRhs_def, smul_sub, smul_add, smul_add, smul_add,
      smul_add]
  rw [hdB, hpoint, (((hs1.add hs2).add hs3).add hs4 |>.add hs5).tsum_sub hs6,
    (((hs1.add hs2).add hs3).add hs4).tsum_add hs5, ((hs1.add hs2).add hs3).tsum_add hs4,
    (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, ht1, ht2, ht3]
  have h_diag : binomialMoment (P t) p q * R.D₀ + binomialMoment (P t) p q * R.D₁ +
      (-((p : ℝ) * R.u) • binomialMoment (P t) p q +
        -((q : ℝ) * R.δ) • binomialMoment (P t) p q) =
      binomialMoment (P t) p q * (R.D - ((p : ℝ) * R.u + (q : ℝ) * R.δ) • 1) := by
    change binomialMoment (P t) p q * R.D₀ + binomialMoment (P t) p q * R.D₁ + _ =
      binomialMoment (P t) p q * ((R.D₀ + R.D₁) - ((p : ℝ) * R.u + (q : ℝ) * R.δ) • 1)
    rw [mul_sub, mul_add, mul_smul_comm, mul_one, ← add_smul, ← neg_add, neg_smul, sub_eq_add_neg]
  rw [← h_diag]
  have hrearr : ∀ a b c d e f g h : Matrix S S ℝ,
      a + (b + c) + (d + e) + f + g - h = (a + b + ((f + g - h) + d)) + c + e :=
        fun _ _ _ _ _ _ _ _ ↦
    by abel
  rw [hrearr, huδ, sub_add_cancel]

private lemma norm_choose_smul_cmeRhs_le (R : GeneExpressionRates S)
    {P : ℝ → ℕ → ℕ → Matrix S S ℝ} {M : ℕ × ℕ → ℝ} {τ : ℝ} {p q : ℕ}
    (hdom : ∀ k : ℕ × ℕ,
      ((k.1 + 1 : ℝ) * (k.2 + 1 : ℝ) *
        ((Nat.choose (k.1 + 1) p * Nat.choose (k.2 + 1) q : ℕ) : ℝ)) * ‖P τ k.1 k.2‖ ≤ M k)
    (hM_nonneg : ∀ k : ℕ × ℕ, 0 ≤ M k) (m n : ℕ) :
    ‖((Nat.choose m p * Nat.choose n q : ℕ) : ℝ) • R.cmeRhs (P τ) m n‖ ≤
      (‖R.D₀‖ + ‖R.D₁‖ + R.v + R.u + R.δ + (R.u + R.δ + R.v)) *
        (M (m, n) + (if 0 < m then M (m - 1, n) else 0) +
          (if 0 < n then M (m, n - 1) else 0) + M (m + 1, n) + M (m, n + 1)) := by
  let w (u v : ℕ) : ℝ := ((Nat.choose u p * Nat.choose v q : ℕ) : ℝ)
  rw [GeneExpressionRates.cmeRhs_def]
  have hwt : ∀ (a b : ℕ) (ca cb : ℝ), 0 ≤ ca → ca ≤ (a : ℝ) + 1 → 0 ≤ cb → cb ≤ (b : ℝ) + 1 →
      ∀ u v : ℕ, u ≤ a + 1 → v ≤ b + 1 → ca * cb * w u v * ‖P τ a b‖ ≤ M (a, b) := by
    intro a b ca cb hca0 hca hcb0 hcb u v hu hv
    have hch : w u v ≤ w (a + 1) (b + 1) :=
      Nat.cast_le.mpr (Nat.mul_le_mul (Nat.choose_le_choose p hu) (Nat.choose_le_choose q hv))
    exact (mul_le_mul_of_nonneg_right (by gcongr : ca * cb * w u v ≤ _) (norm_nonneg _)).trans
      (hdom (a, b))
  have hbase : w m n * ‖P τ m n‖ ≤ M (m, n) := by
    simpa only [one_mul] using hwt m n 1 1 zero_le_one (by linarith) zero_le_one (by linarith)
      m n (Nat.le_succ m) (Nat.le_succ n)
  have hb1 : w m n * ‖P τ m n * R.D₀‖ ≤ ‖R.D₀‖ * M (m, n) := by
    nlinarith [norm_mul_le (P τ m n) R.D₀, norm_nonneg R.D₀, show 0 ≤ w m n by positivity]
  have hb2 : w m n * ‖if 0 < m then P τ (m - 1) n * R.D₁ else 0‖ ≤
      ‖R.D₁‖ * (if 0 < m then M (m - 1, n) else 0) := by
    cases m with | zero => simp | succ m' =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
      have hle : w (m' + 1) n * ‖P τ m' n‖ ≤ M (m', n) := by
        simpa only [one_mul] using hwt m' n 1 1 zero_le_one (by linarith) zero_le_one (by linarith)
          (m' + 1) n le_rfl (Nat.le_succ n)
      nlinarith [norm_mul_le (P τ m' n) R.D₁, norm_nonneg R.D₁, show 0 ≤ w (m' + 1) n by positivity]
  have hb3 : w m n * ‖if 0 < n then ((m : ℝ) * R.v) • P τ m (n - 1) else 0‖ ≤
      R.v * (if 0 < n then M (m, n - 1) else 0) := by
    cases n with | zero => simp | succ n' =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_of_nonneg R.v_nonneg]
      have hle : (m : ℝ) * w m (n' + 1) * ‖P τ m n'‖ ≤ M (m, n') := by
        simpa only [mul_one] using hwt m n' m 1 (Nat.cast_nonneg _) (by linarith) zero_le_one
          (by linarith) m (n' + 1) (Nat.le_succ m) le_rfl
      nlinarith [R.v_nonneg]
  have hb4 : w m n * ‖(((m + 1 : ℕ) : ℝ) * R.u) • P τ (m + 1) n‖ ≤ R.u * M (m + 1, n) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_of_nonneg R.u_pos.le]
    have hle : ((m + 1 : ℕ) : ℝ) * w m n * ‖P τ (m + 1) n‖ ≤ M (m + 1, n) := by
      simpa only [mul_one] using hwt (m + 1) n ((m + 1 : ℕ) : ℝ) 1 (Nat.cast_nonneg _)
        (by push_cast; linarith) zero_le_one (by linarith) m n (by omega) (Nat.le_succ n)
    nlinarith [R.u_pos.le]
  have hb5 : w m n * ‖(((n + 1 : ℕ) : ℝ) * R.δ) • P τ m (n + 1)‖ ≤ R.δ * M (m, n + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_of_nonneg R.δ_pos.le]
    have hle : ((n + 1 : ℕ) : ℝ) * w m n * ‖P τ m (n + 1)‖ ≤ M (m, n + 1) := by
      simpa only [one_mul] using hwt m (n + 1) 1 ((n + 1 : ℕ) : ℝ) zero_le_one (by linarith)
        (Nat.cast_nonneg _) (by push_cast; linarith) m n (Nat.le_succ m) (by omega)
    nlinarith [R.δ_pos.le]
  have hb6 : w m n * ‖((m : ℝ) * R.u + (n : ℝ) * R.δ + (m : ℝ) * R.v) • P τ m n‖ ≤
      (R.u + R.δ + R.v) * M (m, n) := by
    have hu := R.u_pos.le; have hδ := R.δ_pos.le; have hv := R.v_nonneg
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hzm : (m : ℝ) * w m n * ‖P τ m n‖ ≤ M (m, n) := by
      simpa only [mul_one] using hwt m n m 1 (Nat.cast_nonneg _) (by linarith) zero_le_one
        (by linarith) m n (Nat.le_succ m) (Nat.le_succ n)
    have hwn : (n : ℝ) * w m n * ‖P τ m n‖ ≤ M (m, n) := by
      simpa only [one_mul] using hwt m n 1 n zero_le_one (by linarith) (Nat.cast_nonneg _)
        (by linarith) m n (Nat.le_succ m) (Nat.le_succ n)
    nlinarith
  set T1 := P τ m n * R.D₀; set T2 := if 0 < m then P τ (m - 1) n * R.D₁ else 0
  set T3 := if 0 < n then ((m : ℝ) * R.v) • P τ m (n - 1) else 0
  set T4 := (((m + 1 : ℕ) : ℝ) * R.u) • P τ (m + 1) n
  set T5 := (((n + 1 : ℕ) : ℝ) * R.δ) • P τ m (n + 1)
  set T6 := ((m : ℝ) * R.u + (n : ℝ) * R.δ + (m : ℝ) * R.v) • P τ m n
  have htri : ‖T1 + T2 + T3 + T4 + T5 - T6‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖ + ‖T5‖ + ‖T6‖ := by
    linarith [norm_sub_le (T1 + T2 + T3 + T4 + T5) T6, norm_add_le (T1 + T2 + T3 + T4) T5,
      norm_add_le (T1 + T2 + T3) T4, norm_add_le (T1 + T2) T3, norm_add_le T1 T2]
  have hm10 : 0 ≤ (if 0 < m then M (m - 1, n) else 0) := by
    split_ifs <;> [exact hM_nonneg _; exact le_rfl]
  have hm01 : 0 ≤ (if 0 < n then M (m, n - 1) else 0) := by
    split_ifs <;> [exact hM_nonneg _; exact le_rfl]
  rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
  have hmul_tri := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ w m n)
  nlinarith [norm_nonneg R.D₀, norm_nonneg R.D₁, R.u_pos.le, R.v_nonneg, R.δ_pos.le,
    hM_nonneg (m, n), hM_nonneg (m + 1, n), hM_nonneg (m, n + 1)]

/-- **Binomial Moment ODE Hierarchy (Eq. `\eqref{ODE}`)**: if `P` satisfies the matrix-form
Chemical Master Equation on a neighborhood `Metric.ball t r` (`r > 0`) and is dominated by a
summable weight `M`, then `τ ↦ 𝓑_{p,q}(τ)` is differentiable at `t` and satisfies
`d/dt 𝓑_{p,q}(t) = 𝓑_{p,q}(t) (D - (u p + δ q) I) + 𝓑_{p-1,q}(t) D₁ + v p 𝓑_{p,q-1}(t) +
v (p + 1) 𝓑_{p+1,q-1}(t)`. -/
theorem binomialMoment_ode_hierarchy (R : GeneExpressionRates S)
    {P dP : ℝ → ℕ → ℕ → Matrix S S ℝ} {t r : ℝ} {p q : ℕ} (hr : 0 < r)
    (hcme : ∀ τ ∈ Metric.ball t r, SatisfiesCME R P dP τ)
    {M : ℕ × ℕ → ℝ} (hM : Summable M)
    (hdom : ∀ τ ∈ Metric.ball t r, ∀ k : ℕ × ℕ,
      ((k.1 + 1 : ℝ) * (k.2 + 1 : ℝ) *
        ((Nat.choose (k.1 + 1) p * Nat.choose (k.2 + 1) q : ℕ) : ℝ)) *
        ‖P τ k.1 k.2‖ ≤ M k) :
    HasDerivAt (fun τ ↦ binomialMoment (P τ) p q)
      (binomialMoment (P t) p q * (R.D - ((p : ℝ) * R.u + (q : ℝ) * R.δ) • 1) +
        (if 0 < p then binomialMoment (P t) (p - 1) q * R.D₁ else 0) +
        (if 0 < q then
          ((p : ℝ) * R.v) • binomialMoment (P t) p (q - 1) +
          (((p + 1 : ℕ) : ℝ) * R.v) • binomialMoment (P t) (p + 1) (q - 1)
        else 0)) t := by
  let C : ℝ := ‖R.D₀‖ + ‖R.D₁‖ + R.v + R.u + R.δ + (R.u + R.δ + R.v)
  have hU_summ : Summable fun k : ℕ × ℕ ↦ C * (M k + (if 0 < k.1 then M (k.1 - 1, k.2) else 0) +
      (if 0 < k.2 then M (k.1, k.2 - 1) else 0) + M (k.1 + 1, k.2) + M (k.1, k.2 + 1)) :=
    (((hM.add (summable_prod_shift_fst hM)).add (summable_prod_shift_snd hM)).add
      (hM.comp_injective shiftFst_injective)).add
      (hM.comp_injective shiftSnd_injective) |>.const_smul C
  have hM_nonneg : ∀ k : ℕ × ℕ, 0 ≤ M k := fun k ↦
    (mul_nonneg (by positivity) (norm_nonneg _)).trans (hdom t (Metric.mem_ball_self hr) k)
  have hsumm_t : Summable fun k : ℕ × ℕ ↦
      ((k.1 + 1 : ℝ) * (k.2 + 1 : ℝ) *
        ((Nat.choose (k.1 + 1) p * Nat.choose (k.2 + 1) q : ℕ) : ℝ)) * ‖P t k.1 k.2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _))
      (hdom t (Metric.mem_ball_self hr)) hM
  have hderiv : HasDerivAt (fun τ ↦ binomialMoment (P τ) p q)
      (∑' k : ℕ × ℕ, ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) • dP t k.1 k.2) t := by
    simp_rw [binomialMoment_def]
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (k : ℕ × ℕ) (τ : ℝ) ↦ ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) • P τ k.1 k.2)
      (g' := fun (k : ℕ × ℕ) (τ : ℝ) ↦
        ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) • dP τ k.1 k.2)
      hU_summ Metric.isOpen_ball (convex_ball t r).isPreconnected
      (fun ⟨m, n⟩ τ hτ ↦
        ((hcme τ hτ).1 m n).const_smul ((Nat.choose m p * Nat.choose n q : ℕ) : ℝ))
      (fun ⟨m, n⟩ τ hτ ↦ by
        rw [(hcme τ hτ).2 m n]; exact norm_choose_smul_cmeRhs_le R (hdom τ hτ) hM_nonneg m n)
      (Metric.mem_ball_self hr) (summable_binomialMoment_slice hsumm_t (Or.inl rfl) (Or.inl rfl))
      (Metric.mem_ball_self hr)
  exact hderiv.congr_deriv
    (binomialMoment_ode_hierarchy_series R (hcme t (Metric.mem_ball_self hr)) rfl hsumm_t)

end MomentODE

/-! ### Joint non-vacuity witnesses for the ODE hierarchy and PMF reconstruction -/

section Witness

private lemma summable_succ_mul_pow_div_factorial (r : ℝ) :
    Summable fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m / (m.factorial : ℝ) := by
  have h0 : Summable fun m : ℕ ↦ r ^ m / (m.factorial : ℝ) := Real.summable_pow_div_factorial r
  have hshift : Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    refine (h0.mul_left r).congr fun m ↦ ?_
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac, pow_succ']; field_simp [hm_ne]
  have hm_summ : Summable fun m : ℕ ↦ (m : ℝ) * r ^ m / (m.factorial : ℝ) :=
    (summable_nat_add_iff 1).mp hshift
  exact (hm_summ.add h0).congr fun m ↦ by ring

private lemma summable_prod_indicator_zero {f : ℕ → ℝ} (hf : Summable f) :
    Summable fun k : ℕ × ℕ ↦ if k.2 = 0 then f k.1 else 0 := by
  have hinj : Function.Injective (fun m : ℕ ↦ (m, 0)) := fun _ _ h ↦ (Prod.mk.inj h).1
  refine (hinj.summable_iff (f := fun k : ℕ × ℕ ↦ if k.2 = 0 then f k.1 else 0) ?_).1 ?_
  · rintro ⟨m, n⟩ hx; cases n with | zero => exact (hx ⟨m, rfl⟩).elim | succ n => simp
  · exact hf.congr fun _ ↦ by simp

private lemma twoStatePoissonSol_zero (τ : ℝ) (m : ℕ) :
    twoStatePoissonSol τ m 0 =
      (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ)) •
        NormedSpace.exp (τ • twoStatePoissonRates.D) := rfl

private lemma twoStatePoissonSol_succ (τ : ℝ) (m n : ℕ) :
    twoStatePoissonSol τ m (n + 1) = 0 := rfl

private lemma twoStatePoissonSol_ne_zero (τ : ℝ) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    twoStatePoissonSol τ m n = 0 := by
  cases n with | zero => exact (hn rfl).elim | succ _ => rfl

/-- Joint non-vacuity witness for `binomialMoment_ode_hierarchy`: on `Metric.ball t 1`,
`twoStatePoissonSol` is dominated by a summable weight `M : ℕ × ℕ → ℝ` for every `(p, q)`. -/
theorem twoStatePoissonSol_satisfies_moment_hyp (p q : ℕ) (t : ℝ) :
    ∃ M : ℕ × ℕ → ℝ, Summable M ∧
      ∀ τ ∈ Metric.ball t 1, ∀ k : ℕ × ℕ,
        ((k.1 + 1 : ℝ) * (k.2 + 1 : ℝ) *
          ((Nat.choose (k.1 + 1) p * Nat.choose (k.2 + 1) q : ℕ) : ℝ)) *
          ‖twoStatePoissonSol τ k.1 k.2‖ ≤ M k := by
  let C : ℝ := ‖NormedSpace.exp ((t - 1) • twoStatePoissonRates.D)‖
  have hC : ∀ τ ∈ Metric.ball t 1, ‖NormedSpace.exp (τ • twoStatePoissonRates.D)‖ ≤ C := by
    intro τ hτ
    have hcomm : Commute ((t - 1) • twoStatePoissonRates.D)
        ((τ - (t - 1)) • twoStatePoissonRates.D) :=
      (Commute.refl twoStatePoissonRates.D).smul_left _ |>.smul_right _
    have hsplit : NormedSpace.exp (τ • twoStatePoissonRates.D) =
        NormedSpace.exp ((t - 1) • twoStatePoissonRates.D) *
          NormedSpace.exp ((τ - (t - 1)) • twoStatePoissonRates.D) := by
      rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_sub_cancel]
    have h1 : ‖NormedSpace.exp ((τ - (t - 1)) • twoStatePoissonRates.D)‖ ≤ 1 :=
      Matrix.linfty_opNorm_exp_smul_le twoStatePoissonRates.isMarkovGenerator_D (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ; linarith)
    rw [hsplit]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (mul_one _).le)
  let M : ℕ × ℕ → ℝ := fun k ↦ if k.2 = 0 then
    (4 * C * Real.exp (-2)) * (((k.1 : ℝ) + 1) * (4 : ℝ) ^ k.1 / (k.1.factorial : ℝ)) else 0
  refine ⟨M, summable_prod_indicator_zero
    ((summable_succ_mul_pow_div_factorial 4).mul_left (4 * C * Real.exp (-2))),
    fun τ hτ ⟨m, n⟩ ↦ ?_⟩
  cases n with
  | zero =>
    rw [twoStatePoissonSol_zero]
    simp only [Nat.cast_zero, zero_add, norm_smul, Real.norm_eq_abs, M, ↓reduceIte]
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.exp (-2) * 2 ^ m / (m.factorial : ℝ))]
    have hch1 : (Nat.choose (m + 1) p : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
      have h : Nat.choose (m + 1) p ≤ 2 * 2 ^ m := by
        simpa only [pow_succ'] using Nat.choose_le_two_pow (m + 1) p
      exact_mod_cast h
    have hch2 : (Nat.choose 1 q : ℝ) ≤ 2 := by
      simpa using (Nat.cast_le (α := ℝ).mpr (Nat.choose_le_two_pow 1 q))
    push_cast; have hcC : 0 ≤ C := norm_nonneg _; have hτC := hC τ hτ
    have h4 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    calc ((m : ℝ) + 1) * 1 * ((Nat.choose (m + 1) p : ℝ) * (Nat.choose 1 q : ℝ)) *
          (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ) *
            ‖NormedSpace.exp (τ • twoStatePoissonRates.D)‖)
        ≤ ((m : ℝ) + 1) * 1 * ((2 * (2 : ℝ) ^ m) * 2) *
            (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ) * C) := by gcongr
      _ = 4 * C * Real.exp (-2) *
            (((m : ℝ) + 1) * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) / (m.factorial : ℝ)) := by ring
      _ = 4 * C * Real.exp (-2) * (((m : ℝ) + 1) * 4 ^ m / (m.factorial : ℝ)) := by rw [h4]
  | succ n' => rw [twoStatePoissonSol_succ]; simp [M]

/-- **Concrete Witness of the Binomial Moment ODE Hierarchy**: `twoStatePoissonSol` satisfies the
full time-dependent ODE hierarchy `binomialMoment_ode_hierarchy` at every time `t : ℝ` and order
`(p, q)`. -/
theorem twoStatePoissonSol_binomialMoment_ode_witness (p q : ℕ) (t : ℝ) :
    HasDerivAt (fun τ ↦ binomialMoment (twoStatePoissonSol τ) p q)
      (binomialMoment (twoStatePoissonSol t) p q *
        (twoStatePoissonRates.D -
          ((p : ℝ) * twoStatePoissonRates.u + (q : ℝ) * twoStatePoissonRates.δ) • 1) +
        (if 0 < p then
          binomialMoment (twoStatePoissonSol t) (p - 1) q * twoStatePoissonRates.D₁
        else 0) +
        (if 0 < q then
          ((p : ℝ) * twoStatePoissonRates.v) •
            binomialMoment (twoStatePoissonSol t) p (q - 1) +
          (((p + 1 : ℕ) : ℝ) * twoStatePoissonRates.v) •
            binomialMoment (twoStatePoissonSol t) (p + 1) (q - 1)
        else 0)) t := by
  obtain ⟨M, hM, hdom⟩ := twoStatePoissonSol_satisfies_moment_hyp p q t
  exact binomialMoment_ode_hierarchy twoStatePoissonRates zero_lt_one
    (fun τ _ ↦ twoStatePoissonSol_satisfiesCME τ) hM hdom

private lemma summable_choose_poisson_two (p : ℕ) :
    Summable fun m : ℕ ↦ (Nat.choose m p : ℝ) * (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial 4).mul_left (Real.exp (-2)))
  have hch : (Nat.choose m p : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m p
  have h4 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  calc (Nat.choose m p : ℝ) * (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ))
      ≤ (2 : ℝ) ^ m * (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ)) := by gcongr
    _ = Real.exp (-2) * (((2 : ℝ) ^ m * (2 : ℝ) ^ m) / (m.factorial : ℝ)) := by ring
    _ = Real.exp (-2) * (4 ^ m / (m.factorial : ℝ)) := by rw [h4]

private lemma tsum_choose_poisson_two (p : ℕ) :
    (∑' m : ℕ, (Nat.choose m p : ℝ) * (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ))) =
      2 ^ p / (p.factorial : ℝ) := by
  have hsplit := (summable_choose_poisson_two p).sum_add_tsum_nat_add p
  have hzero : (∑ m ∈ Finset.range p,
      (Nat.choose m p : ℝ) * (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ))) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hm)]
  rw [hzero, zero_add] at hsplit; rw [← hsplit]
  have hshift : (fun k : ℕ ↦
      (Nat.choose (k + p) p : ℝ) * (Real.exp (-2) * 2 ^ (k + p) / ((k + p).factorial : ℝ))) =
      fun k : ℕ ↦ (Real.exp (-2) * 2 ^ p / (p.factorial : ℝ)) * (2 ^ k / (k.factorial : ℝ)) := by
    funext k
    have hfac : (Nat.choose (k + p) p : ℝ) * (p.factorial : ℝ) * (k.factorial : ℝ) =
        ((k + p).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left p k)
      rw [Nat.add_sub_cancel] at hnat; exact_mod_cast hnat
    have hch_ne : (Nat.choose (k + p) p : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left p k)).ne'
    have hp_ne : (p.factorial : ℝ) ≠ 0 := by positivity
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [pow_add, ← hfac]; field_simp [hp_ne, hk_ne, hch_ne]
  have hexp2 : (∑' k : ℕ, (2 : ℝ) ^ k / (k.factorial : ℝ)) = Real.exp 2 := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hcancel : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  rw [hshift, tsum_mul_left, hexp2]
  calc Real.exp (-2) * 2 ^ p / (p.factorial : ℝ) * Real.exp 2
      = (Real.exp (-2) * Real.exp 2) * (2 ^ p / (p.factorial : ℝ)) := by ring
    _ = 2 ^ p / (p.factorial : ℝ) := by rw [hcancel, one_mul]

private lemma binomialMoment_twoStatePoissonSol (t : ℝ) (p q : ℕ) :
    binomialMoment (twoStatePoissonSol t) p q =
      if q = 0 then (2 ^ p / (p.factorial : ℝ)) • NormedSpace.exp (t • twoStatePoissonRates.D)
      else 0 := by
  rw [binomialMoment_def]
  by_cases hq : q = 0
  · subst hq; simp only [↓reduceIte]
    have hterm_summ : Summable fun k : ℕ × ℕ ↦
        ((Nat.choose k.1 p * Nat.choose k.2 0 : ℕ) : ℝ) • twoStatePoissonSol t k.1 k.2 := by
      have h1d := (summable_choose_poisson_two p).mul_right
        ‖NormedSpace.exp (t • twoStatePoissonRates.D)‖
      refine Summable.of_norm ((summable_prod_indicator_zero h1d).congr fun ⟨m, n⟩ ↦ ?_)
      cases n with
      | zero =>
        rw [twoStatePoissonSol_zero]
        simp only [Nat.choose_zero_right, mul_one, ↓reduceIte, smul_smul, norm_smul,
          Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity :
          0 ≤ (Nat.choose m p : ℝ) * (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ)))]
      | succ n' => rw [twoStatePoissonSol_succ]; simp
    rw [hterm_summ.tsum_prod]
    have hinner : ∀ m : ℕ, (∑' n : ℕ,
        ((Nat.choose m p * Nat.choose n 0 : ℕ) : ℝ) • twoStatePoissonSol t m n) =
        ((Nat.choose m p : ℝ) * (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ))) •
          NormedSpace.exp (t • twoStatePoissonRates.D) := fun m ↦ by
      rw [tsum_eq_single 0 (fun n hn ↦ by rw [twoStatePoissonSol_ne_zero t m hn]; simp),
        twoStatePoissonSol_zero]
      simp [smul_smul]
    rw [tsum_congr hinner, (summable_choose_poisson_two p).tsum_smul_const, tsum_choose_poisson_two]
  · simp only [hq, ↓reduceIte]
    refine (tsum_congr fun ⟨m, n⟩ ↦ ?_).trans tsum_zero
    cases n with
    | zero => simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hq)]
    | succ n' => rw [twoStatePoissonSol_succ]; simp

private lemma summable_twoStatePoissonSol_genFun (t z w : ℝ) :
    Summable fun k : ℕ × ℕ ↦
      ((|z - 1| + 1) ^ k.1 * (|w - 1| + 1) ^ k.2) * ‖twoStatePoissonSol t k.1 k.2‖ := by
  have h1d : Summable fun m : ℕ ↦
      (Real.exp (-2) * ‖NormedSpace.exp (t • twoStatePoissonRates.D)‖) *
        ((2 * (|z - 1| + 1)) ^ m / (m.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (2 * (|z - 1| + 1))).mul_left _
  refine (summable_prod_indicator_zero h1d).congr fun ⟨m, n⟩ ↦ ?_
  cases n with
  | zero =>
    rw [twoStatePoissonSol_zero]
    simp only [↓reduceIte, pow_zero, mul_one, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.exp (-2) * 2 ^ m / (m.factorial : ℝ)), mul_pow]
    ring
  | succ n' => rw [twoStatePoissonSol_succ]; simp

private lemma summable_twoStatePoissonSol_moments (t : ℝ) :
    Summable fun pq : ℕ × ℕ ↦
      ((2 : ℝ) ^ pq.1 * (2 : ℝ) ^ pq.2) * ‖binomialMoment (twoStatePoissonSol t) pq.1 pq.2‖ := by
  have h1d : Summable fun p : ℕ ↦
      ‖NormedSpace.exp (t • twoStatePoissonRates.D)‖ * ((4 : ℝ) ^ p / (p.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial 4).mul_left _
  refine (summable_prod_indicator_zero h1d).congr fun ⟨p, q⟩ ↦ ?_
  cases q with
  | zero =>
    rw [binomialMoment_twoStatePoissonSol t p 0]
    simp only [↓reduceIte, pow_zero, mul_one, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ p / (p.factorial : ℝ))]
    have h4 : (4 : ℝ) ^ p = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by rw [← mul_pow]; norm_num
    rw [h4]; ring
  | succ q' => rw [binomialMoment_twoStatePoissonSol t p (q' + 1)]; simp

/-- **Joint Non-Vacuity Witness for Generating Function Expansion and PMF Reconstruction**:
for every `t : ℝ`, `twoStatePoissonSol t` has explicit closed-form binomial moments
`𝓑_{p,q}(t) = 1_{q = 0} (2^p / p!) exp(t D)`, satisfies all hypotheses of both
`genFun_eq_binomialMoment_series` and `pmf_eq_alternating_binomialMoment_series` on `[-1, 1]^2`,
and is reconstructed exactly by the alternating binomial moment series. -/
theorem twoStatePoissonSol_pmf_reconstruction_witness (t : ℝ) :
    (∀ p q : ℕ, binomialMoment (twoStatePoissonSol t) p q =
      if q = 0 then (2 ^ p / (p.factorial : ℝ)) • NormedSpace.exp (t • twoStatePoissonRates.D)
      else 0) ∧
    (∀ z w : ℝ, |z| ≤ 1 → |w| ≤ 1 →
      Summable fun k : ℕ × ℕ ↦
        ((|z - 1| + 1) ^ k.1 * (|w - 1| + 1) ^ k.2) * ‖twoStatePoissonSol t k.1 k.2‖) ∧
    (Summable fun pq : ℕ × ℕ ↦
      ((2 : ℝ) ^ pq.1 * (2 : ℝ) ^ pq.2) * ‖binomialMoment (twoStatePoissonSol t) pq.1 pq.2‖) ∧
    (Summable fun k : ℕ × ℕ ↦ ‖twoStatePoissonSol t k.1 k.2‖) ∧
    (∀ z w : ℝ, |z| ≤ 1 → |w| ≤ 1 →
      matrixGenFun twoStatePoissonSol t z w =
        ∑' pq : ℕ × ℕ, ((z - 1) ^ pq.1 * (w - 1) ^ pq.2) •
          binomialMoment (twoStatePoissonSol t) pq.1 pq.2) ∧
    (∀ m n : ℕ, twoStatePoissonSol t m n =
      ∑' pq : ℕ × ℕ,
        ((-1 : ℝ) ^ (pq.1 + pq.2 + m + n) *
          (Nat.choose pq.1 m * Nat.choose pq.2 n : ℕ)) •
          binomialMoment (twoStatePoissonSol t) pq.1 pq.2) := by
  have hP : Summable fun k : ℕ × ℕ ↦ ‖twoStatePoissonSol t k.1 k.2‖ :=
    (summable_twoStatePoissonSol_genFun t 1 1).congr fun ⟨_, _⟩ ↦ by
      simp only [sub_self, abs_zero, zero_add, one_pow, mul_one, one_mul]
  have hgen : ∀ z w : ℝ, |z| ≤ 1 → |w| ≤ 1 →
      matrixGenFun twoStatePoissonSol t z w =
        ∑' pq : ℕ × ℕ, ((z - 1) ^ pq.1 * (w - 1) ^ pq.2) •
          binomialMoment (twoStatePoissonSol t) pq.1 pq.2 := fun z w _ _ ↦
    genFun_eq_binomialMoment_series twoStatePoissonSol t z w
      (summable_twoStatePoissonSol_genFun t z w)
  exact ⟨binomialMoment_twoStatePoissonSol t,
    fun z w _ _ ↦ summable_twoStatePoissonSol_genFun t z w,
    summable_twoStatePoissonSol_moments t, hP, hgen, fun m n ↦
      pmf_eq_alternating_binomialMoment_series (twoStatePoissonSol t)
        (binomialMoment (twoStatePoissonSol t)) (summable_twoStatePoissonSol_moments t) hP
        (fun z w hz hw ↦ by rw [← matrixGenFun_def]; exact hgen z w hz hw) m n⟩

end Witness

end Papers.arxiv_2509_09122

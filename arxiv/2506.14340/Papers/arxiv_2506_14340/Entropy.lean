module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buniechukwu Njoku, Sonai Biswas, Milad
   Ghadimi, Mohammad Shojafar, Gabriele Gradoni, Riccardo Bassoli, Frank H. P. Fitzek, "Quantum
   Enhanced Entropy Pool for Cryptographic Applications and Proofs", arXiv:2506.14340,
   https://arxiv.org/abs/2506.14340. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Papers.arxiv_2506_14340.Defs

import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy, Seed Unpredictability, and Nonce-Bias Security Analysis (`arXiv:2506.14340`)

This module formalizes the cryptographic entropy and randomness-quality claims in Section 3.1 of
Njoku et al. (`arXiv:2506.14340`, `main.tex`, lines 179, 189, 215):

* **ECVRF Nonce-Exposure and Nonce-Reuse Key Recovery** (`ecvrf_known_nonce_key_recovery`,
  `ecvrf_nonce_reuse_key_recovery`): if the prover's nonce `r` in Eq. (8) is leaked or reused
  across two proofs with distinct challenges modulo prime `q`, the secret key `x` is completely
  recovered (`main.tex:215`).
* **Seed-to-Output Entropy Preservation** (`ecvrf_output_entropy_eq_seed_entropy`,
  `ecvrf_output_entropy_uniform`, `ecvrf_output_entropy_le_uniform`): for any non-identity
  hash-to-curve point `P ≠ 1` in a group of prime exponent `q`, the ECVRF evaluation `x ↦ P^x`
  preserves the exact Shannon entropy (`Cslib.Probability.PMF.entropy`) of the seed distribution
  on `(ZMod q)ˣ`, achieving the maximum `log₂ (q - 1)` under a uniform entropy source
  (`main.tex:179`).
* **Response Uniformity under Uniform Nonces** (`ecvrf_response_uniform_of_uniform_nonce`): when
  the nonce `r` is uniformly distributed on `ZMod q`, the ECVRF proof response `s = r + x · ι(c)`
  is uniformly distributed on `ZMod q` independently of the secret key `x` (`main.tex:215`).
* **Guessing-Probability and Nonce-Collision Optimality of Uniform Sources**
  (`guessingProb_ge_inv_card`, `guessingProb_eq_inv_card_iff`,
  `neg_logb_guessingProb_le_entropy`, `collisionProb_ge_inv_card`,
  `collisionProb_eq_inv_card_iff`): over any nonempty finite alphabet `α`, the uniform distribution
  uniquely minimizes both the maximum guessing probability and the independent-sample collision
  (nonce-reuse) probability at `1 / |α|`, and min-entropy `-log₂ (guessingProb p)` lower-bounds
  Shannon entropy.
-/

public section

namespace Papers.arxiv_2506_14340

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### ECVRF Nonce-Exposure and Nonce-Reuse Key Recovery (`main.tex:215`) -/

section NonceAttacks

variable {q : ℕ} [Fact q.Prime] {G H α : Type*} [CommGroup G]

/-- **Known-Nonce ECVRF Key Recovery** (`main.tex:215`): if an attacker knows the nonce `r`
used to construct an ECVRF proof `π = ecvrfProve B htc hash ι x r a` and the embedded challenge
`ι π.challenge` is nonzero modulo prime `q`, then `(π.response - r) · (ι π.challenge)⁻¹`
recovers the exact secret key `x`. -/
theorem ecvrf_known_nonce_key_recovery (B : G) (htc : G → α → G)
    (hash : G → G → G → G → H) (ι : H ↪ ZMod q)
    (x : (ZMod q)ˣ) (r : ZMod q) (a : α)
    (hc : ι (ecvrfProve B htc hash ι x r a).challenge ≠ 0) :
    ((ecvrfProve B htc hash ι x r a).response - r) *
      (ι (ecvrfProve B htc hash ι x r a).challenge)⁻¹ = (x : ZMod q) := by
  simp only [ecvrfProve_response, ecvrfProve_challenge, add_sub_cancel_left] at hc ⊢
  rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]

/-- **Nonce-Reuse ECVRF Key Recovery** (`main.tex:215`): reusing the same nonce `r` across two
ECVRF proofs `π₁, π₂` on inputs `a₁, a₂` with distinct challenges modulo prime `q` reveals the
exact secret key `x = (s₁ - s₂) · (ι(c₁) - ι(c₂))⁻¹`. -/
theorem ecvrf_nonce_reuse_key_recovery (B : G) (htc : G → α → G)
    (hash : G → G → G → G → H) (ι : H ↪ ZMod q)
    (x : (ZMod q)ˣ) (r : ZMod q) (a₁ a₂ : α)
    (hne : (ecvrfProve B htc hash ι x r a₁).challenge ≠
      (ecvrfProve B htc hash ι x r a₂).challenge) :
    ((ecvrfProve B htc hash ι x r a₁).response - (ecvrfProve B htc hash ι x r a₂).response) *
      (ι (ecvrfProve B htc hash ι x r a₁).challenge -
        ι (ecvrfProve B htc hash ι x r a₂).challenge)⁻¹ = (x : ZMod q) := by
  set c₁ := (ecvrfProve B htc hash ι x r a₁).challenge
  set c₂ := (ecvrfProve B htc hash ι x r a₂).challenge
  have hsub : ι c₁ - ι c₂ ≠ 0 := sub_ne_zero.mpr (ι.injective.ne hne)
  have hs₁ : (ecvrfProve B htc hash ι x r a₁).response = r + (x : ZMod q) * ι c₁ := rfl
  have hs₂ : (ecvrfProve B htc hash ι x r a₂).response = r + (x : ZMod q) * ι c₂ := rfl
  rw [hs₁, hs₂]
  have hnum : (r + (x : ZMod q) * ι c₁) - (r + (x : ZMod q) * ι c₂) =
      (x : ZMod q) * (ι c₁ - ι c₂) := by ring
  rw [hnum, mul_assoc, mul_inv_cancel₀ hsub, mul_one]

end NonceAttacks

/-! ### Seed-to-Output Entropy Preservation and Uniform Nonce Masking (`main.tex:179, 215`) -/

section EntropyPreservation

variable {q : ℕ} [Fact q.Prime] {G H : Type*} [CommGroup G] [Finite G]

/-- **Seed-to-Output Entropy Preservation** (Section 3.1, `main.tex:179`): in a group of prime
exponent `q`, for any non-identity hash-to-curve point `P ≠ 1`, the ECVRF evaluation output
`Z = P ^ x` has the exact same Shannon entropy as the secret-key seed distribution
`p : PMF (ZMod q)ˣ`. Consequently, any entropy loss in the seed source transfers one-for-one
to the VRF output. -/
theorem ecvrf_output_entropy_eq_seed_entropy {P : G} (hPq : P ^ q = 1) (hP : P ≠ 1)
    (p : PMF (ZMod q)ˣ) :
    entropy (p.map fun x : (ZMod q)ˣ => ecvrfPow P (x : ZMod q)) = entropy p := by
  refine entropy_map_of_injective p fun x y hxy => ?_
  exact Units.ext (ecvrfPow_injective hPq hP hxy)

/-- **Upper Bound on ECVRF Output Entropy**: for any seed distribution `p : PMF (ZMod q)ˣ` and
non-identity `P ≠ 1`, the ECVRF output entropy is at most `log₂ (q - 1)`. -/
theorem ecvrf_output_entropy_le_uniform {P : G} (hPq : P ^ q = 1) (hP : P ≠ 1)
    (p : PMF (ZMod q)ˣ) :
    entropy (p.map fun x : (ZMod q)ˣ => ecvrfPow P (x : ZMod q)) ≤
      Real.logb 2 ((q - 1 : ℕ) : ℝ) := by
  rw [ecvrf_output_entropy_eq_seed_entropy hPq hP]
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  simpa [hcard] using entropy_le_log_card p

/-- **Maximum Entropy under Uniform (Ideal QRNG) Key Generation** (`main.tex:179, 189`):
sampling the nonzero secret key `x` uniformly from `(ZMod q)ˣ` achieves the maximum possible
ECVRF output entropy `log₂ (q - 1)`. -/
theorem ecvrf_output_entropy_uniform {P : G} (hPq : P ^ q = 1) (hP : P ≠ 1) :
    entropy ((PMF.uniformOfFintype (ZMod q)ˣ).map fun x : (ZMod q)ˣ =>
      ecvrfPow P (x : ZMod q)) = Real.logb 2 ((q - 1 : ℕ) : ℝ) := by
  rw [ecvrf_output_entropy_eq_seed_entropy hPq hP, entropy_uniform]
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  rw [hcard]

/-- **Response Uniformity under Uniform Nonce** (`main.tex:215`): when the nonce `r` is drawn
uniformly from `ZMod q`, for any secret key `x : (ZMod q)ˣ` and challenge `c : H`, the ECVRF
response `s = r + x · ι(c)` is uniformly distributed on `ZMod q`, leaking zero marginal
information about `x`. -/
theorem ecvrf_response_uniform_of_uniform_nonce (ι : H ↪ ZMod q)
    (x : (ZMod q)ˣ) (c : H) :
    (PMF.uniformOfFintype (ZMod q)).map (fun r : ZMod q => r + (x : ZMod q) * ι c) =
      PMF.uniformOfFintype (ZMod q) :=
  uniformOfFintype_map_add_right ((x : ZMod q) * ι c)

end EntropyPreservation

/-! ### Guessing Probability and Collision (Nonce-Reuse) Optimality of Uniform Sources -/

section UniformOptimality

variable {α : Type*} [Fintype α]

/-- Maximum outcome probability (optimal single-guess success probability) of a finite
distribution `p : PMF α`. -/
noncomputable def guessingProb [Nonempty α] (p : PMF α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a => (p a).toReal

/-- Independent-sample collision probability `∑ a, p(a)²` of a finite distribution `p : PMF α`
(equivalently, the probability that two independent nonce draws collide and trigger key
recovery). -/
noncomputable def collisionProb (p : PMF α) : ℝ :=
  ∑ a : α, (p a).toReal ^ 2

/-- Every outcome's probability is bounded above by `guessingProb p`. -/
theorem toReal_le_guessingProb [Nonempty α] (p : PMF α) (a : α) :
    (p a).toReal ≤ guessingProb p :=
  Finset.le_sup' (f := fun x : α => (p x).toReal) (Finset.mem_univ a)

/-- `guessingProb p` is strictly positive for any distribution on a nonempty finite type. -/
theorem guessingProb_pos [Nonempty α] (p : PMF α) : 0 < guessingProb p := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  exact (ENNReal.toReal_pos ha (PMF.apply_ne_top p a)).trans_le (toReal_le_guessingProb p a)

/-- The guessing probability of the uniform distribution is `1 / |α|`. -/
@[simp] theorem guessingProb_uniform [Nonempty α] :
    guessingProb (PMF.uniformOfFintype α) = (Fintype.card α : ℝ)⁻¹ := by
  unfold guessingProb
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a _ => ?_
    simp [PMF.uniformOfFintype_apply]
  · obtain ⟨a⟩ := ‹Nonempty α›
    have hle := Finset.le_sup' (f := fun x : α => ((PMF.uniformOfFintype α) x).toReal)
      (Finset.mem_univ a)
    calc (Fintype.card α : ℝ)⁻¹
        = ((PMF.uniformOfFintype α) a).toReal := by simp [PMF.uniformOfFintype_apply]
      _ ≤ _ := hle

/-- **Optimal Guessing Lower Bound**: every distribution on a nonempty finite alphabet `α` has
guessing probability at least `1 / |α|`. -/
theorem inv_card_le_guessingProb [Nonempty α] (p : PMF α) :
    (Fintype.card α : ℝ)⁻¹ ≤ guessingProb p := by
  have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hsum : (1 : ℝ) ≤ (Fintype.card α : ℝ) * guessingProb p := by
    calc (1 : ℝ) = ∑ a : α, (p a).toReal := (sum_toReal p).symm
      _ ≤ ∑ _ : α, guessingProb p := Finset.sum_le_sum fun a _ => toReal_le_guessingProb p a
      _ = (Fintype.card α : ℝ) * guessingProb p := by simp
  rwa [inv_le_iff_one_le_mul₀ hcard, mul_comm]

/-- **Uniqueness of Minimum Guessing Probability**: a distribution `p : PMF α` achieves the
minimum guessing probability `1 / |α|` iff `p` is the uniform distribution on `α`. -/
theorem guessingProb_eq_inv_card_iff [Nonempty α] (p : PMF α) :
    guessingProb p = (Fintype.card α : ℝ)⁻¹ ↔ p = PMF.uniformOfFintype α := by
  constructor
  · intro h
    have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hle : ∀ a : α, (p a).toReal ≤ (Fintype.card α : ℝ)⁻¹ := fun a =>
      h ▸ toReal_le_guessingProb p a
    have hsum_zero : ∑ a : α, ((Fintype.card α : ℝ)⁻¹ - (p a).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard, sum_toReal p, sub_self]
    have hzero : ∀ a ∈ (Finset.univ : Finset α),
        (Fintype.card α : ℝ)⁻¹ - (p a).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sub_nonneg.mpr (hle a)).mp hsum_zero
    ext a
    have ha : (p a).toReal = (Fintype.card α : ℝ)⁻¹ :=
      (sub_eq_zero.mp (hzero a (Finset.mem_univ a))).symm
    rw [PMF.uniformOfFintype_apply]
    have htoReal : ((Fintype.card α : ℝ≥0∞)⁻¹).toReal = (Fintype.card α : ℝ)⁻¹ := by simp
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p a) (by
      rw [ENNReal.inv_ne_top]
      exact_mod_cast Fintype.card_ne_zero)).mp (ha.trans htoReal.symm)
  · rintro rfl
    exact guessingProb_uniform

/-- **Min-Entropy Lower Bounds Shannon Entropy**: for any distribution `p : PMF α`,
`-log₂ (guessingProb p) ≤ entropy p`. -/
theorem neg_logb_guessingProb_le_entropy [Nonempty α] (p : PMF α) :
    -Real.logb 2 (guessingProb p) ≤ entropy p := by
  rw [entropy_eq_sum_surprisal]
  calc -Real.logb 2 (guessingProb p)
      = ∑ a : α, (p a).toReal * (-Real.logb 2 (guessingProb p)) := by
          rw [← Finset.sum_mul, sum_toReal p, one_mul]
    _ ≤ ∑ a : α, (p a).toReal * surprisal p a := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : (p a).toReal = 0
          · simp [ha]
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hpos : 0 < (p a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha)
            exact neg_le_neg (Real.logb_le_logb_of_le (by norm_num) hpos
              (toReal_le_guessingProb p a))

/-- Variance identity connecting collision probability to deviation from uniformity:
`∑ a, (p(a) - 1/|α|)² = collisionProb p - 1/|α|`. -/
private lemma sum_sq_sub_inv_card [Nonempty α] (p : PMF α) :
    ∑ a : α, ((p a).toReal - (Fintype.card α : ℝ)⁻¹) ^ 2 =
      collisionProb p - (Fintype.card α : ℝ)⁻¹ := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold collisionProb
  have hexp : ∀ a : α, ((p a).toReal - (Fintype.card α : ℝ)⁻¹) ^ 2 =
      (p a).toReal ^ 2 - 2 * (Fintype.card α : ℝ)⁻¹ * (p a).toReal +
        ((Fintype.card α : ℝ)⁻¹) ^ 2 := fun a => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_toReal p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : (Fintype.card α : ℝ) * ((Fintype.card α : ℝ)⁻¹) ^ 2 = (Fintype.card α : ℝ)⁻¹ := by
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
  rw [hsq]
  ring

/-- The collision probability of the uniform distribution on `α` is `1 / |α|`. -/
@[simp] theorem collisionProb_uniform [Nonempty α] :
    collisionProb (PMF.uniformOfFintype α) = (Fintype.card α : ℝ)⁻¹ := by
  have h := sum_sq_sub_inv_card (PMF.uniformOfFintype α)
  have hzero : ∑ a : α, (((PMF.uniformOfFintype α) a).toReal - (Fintype.card α : ℝ)⁻¹) ^ 2 = 0 := by
    simp [PMF.uniformOfFintype_apply]
  linarith

/-- **Optimal Collision (Nonce-Reuse) Lower Bound**: every distribution on a nonempty finite
alphabet `α` has independent-sample collision probability at least `1 / |α|`. -/
theorem inv_card_le_collisionProb [Nonempty α] (p : PMF α) :
    (Fintype.card α : ℝ)⁻¹ ≤ collisionProb p := by
  have hnn : 0 ≤ ∑ a : α, ((p a).toReal - (Fintype.card α : ℝ)⁻¹) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  linarith [sum_sq_sub_inv_card p]

/-- **Uniqueness of Minimum Collision Probability**: a distribution `p : PMF α` achieves the
minimum nonce-reuse collision probability `1 / |α|` iff `p` is the uniform distribution on `α`. -/
theorem collisionProb_eq_inv_card_iff [Nonempty α] (p : PMF α) :
    collisionProb p = (Fintype.card α : ℝ)⁻¹ ↔ p = PMF.uniformOfFintype α := by
  constructor
  · intro h
    have hsum_zero : ∑ a : α, ((p a).toReal - (Fintype.card α : ℝ)⁻¹) ^ 2 = 0 := by
      linarith [sum_sq_sub_inv_card p]
    have hzero : ∀ a ∈ (Finset.univ : Finset α),
        ((p a).toReal - (Fintype.card α : ℝ)⁻¹) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp hsum_zero
    ext a
    have ha : (p a).toReal = (Fintype.card α : ℝ)⁻¹ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero a (Finset.mem_univ a)))
    rw [PMF.uniformOfFintype_apply]
    have htoReal : ((Fintype.card α : ℝ≥0∞)⁻¹).toReal = (Fintype.card α : ℝ)⁻¹ := by simp
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p a) (by
      rw [ENNReal.inv_ne_top]
      exact_mod_cast Fintype.card_ne_zero)).mp (ha.trans htoReal.symm)
  · rintro rfl
    exact collisionProb_uniform

end UniformOptimality

/-! ### Concrete Non-Degenerate Entropy Comparison Witness -/

/-- Concrete non-degenerate witness on the prime-order group `Multiplicative (ZMod 7)` with
non-identity base `P = ofAdd 2`: comparing a uniform key source on `(ZMod 7)ˣ` (entropy
`log₂ 6`, guessing probability `1/6`, collision probability `1/6`) against a deterministic seed
`PMF.pure 1` (entropy `0`, guessing probability `1`, collision probability `1`). -/
theorem ecvrf_entropy_nondegenerate_witness :
    let P : Multiplicative (ZMod 7) := Multiplicative.ofAdd 2
    let pUnif : PMF (ZMod 7)ˣ := PMF.uniformOfFintype (ZMod 7)ˣ
    let pDet : PMF (ZMod 7)ˣ := PMF.pure 1
    P ≠ 1 ∧
      entropy (pUnif.map fun x : (ZMod 7)ˣ => ecvrfPow P (x : ZMod 7)) = Real.logb 2 6 ∧
      entropy (pDet.map fun x : (ZMod 7)ˣ => ecvrfPow P (x : ZMod 7)) = 0 ∧
      guessingProb pUnif = 1 / 6 ∧ guessingProb pDet = 1 ∧
      collisionProb pUnif = 1 / 6 ∧ collisionProb pDet = 1 := by
  have h2ne0 : (2 : ZMod 7) ≠ 0 := by decide
  have h7mul : (7 : ℕ) • (2 : ZMod 7) = 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  set P : Multiplicative (ZMod 7) := Multiplicative.ofAdd 2
  have hP1 : P ≠ 1 := fun h => h2ne0 (Multiplicative.ofAdd.injective h)
  have hPq : P ^ 7 = 1 := by
    change Multiplicative.ofAdd ((7 : ℕ) • (2 : ZMod 7)) = Multiplicative.ofAdd 0
    rw [h7mul]
  have hcard : Fintype.card (ZMod 7)ˣ = 6 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (by decide)]
  refine ⟨hP1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using ecvrf_output_entropy_uniform (q := 7) hPq hP1
  · rw [ecvrf_output_entropy_eq_seed_entropy hPq hP1, entropy_pure]
  · simp [guessingProb_uniform, hcard]
  · unfold guessingProb
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun a _ => ?_
      exact toReal_apply_le_one _ a
    · calc (1 : ℝ) = ((PMF.pure (1 : (ZMod 7)ˣ)) 1).toReal := by simp
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
            fun x : (ZMod 7)ˣ => ((PMF.pure (1 : (ZMod 7)ˣ)) x).toReal :=
          Finset.le_sup' (f := fun x : (ZMod 7)ˣ => ((PMF.pure (1 : (ZMod 7)ˣ)) x).toReal)
            (Finset.mem_univ (1 : (ZMod 7)ˣ))
  · simp [collisionProb_uniform, hcard]
  · unfold collisionProb
    rw [Finset.sum_eq_single (1 : (ZMod 7)ˣ)]
    · simp
    · intro b _ hb
      simp [PMF.pure_apply_of_ne _ _ hb]
    · intro h
      exact absurd (Finset.mem_univ _) h

end Papers.arxiv_2506_14340

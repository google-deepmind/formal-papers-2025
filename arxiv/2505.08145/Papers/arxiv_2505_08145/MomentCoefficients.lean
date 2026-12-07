module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2505_08145.Protocol

/-!
# Repaired Variance Coefficients, Partial Block Transitions, and Nested Gradient Sums

This module defines the repaired multi-layer variance coefficients, prefix quantization products,
elementary exponential-free Young-inflation bounds, partial layer-`k` block transitions, and nested
global-gradient and drift functionals with weighted Cauchy-Schwarz and inner-product identities for
`arXiv:2505.08145v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.meanGradCoeff`, `noiseFactor`, `pow_one_add_inv_two_mul_le_two`,
  `noiseFactor_le_two`, `noiseFactor_eq_one_of_unit`, `quantProd`, `repairedVarCoeff`,
  `repairedVarCoeff_mono`, `repairedCloudVarCoeff`, `unitRepairedNodeCoeff`,
  `repairedCloudVarCoeff_unit_eq`: repaired recursive variance constants, unit-schedule (`τ ≡ 1`)
  equivalence with the Appendix recursion, and `(1 + 1 / (2 * N))^N ≤ 2`.
* `Papers.arxiv_2505_08145.blockStep`, `blockGradVec`, `blockGradSq`, `blockDriftSq`,
  `roundGradVec`, `roundGradSq`, `roundDriftSq`, `blockGradSq_mono`, `blockDriftSq_nonneg`,
  `blockDriftSq_mono`, `norm_blockGradVec_sq_le`, `norm_roundGradVec_sq_le`,
  `two_mul_inner_gradF_blockGradVec_ge`, `two_mul_inner_gradF_roundGradVec_ge`: partial block
  transitions, nested gradient and drift functionals, monotonicity, weighted Cauchy-Schwarz bounds,
  and smoothness inner-product lower bounds.

## Source correspondence

* Appendix A (`Proof of Theorem 1`, `QMLHFL_Revised2.tex:917–982`): `quantProd`,
  `repairedVarCoeff`, `repairedCloudVarCoeff`, `blockStep`, `blockGradVec`, `blockGradSq`,
  `blockDriftSq`, `norm_blockGradVec_sq_le`, `norm_roundGradVec_sq_le`,
  `two_mul_inner_gradF_blockGradVec_ge`, `two_mul_inner_gradF_roundGradVec_ge`.

## Formalization notes

* Replaces the extraneous `|C_{n-1}|` factor in Theorem 1 and
  the multi-step variance gaps in Appendix A Steps `(a)`–`(c)` with the exact Young-splitting
  variance recursion `repairedVarCoeff` / `repairedCloudVarCoeff` (matching `unitRepairedNodeCoeff`
  when `∀ n, τ n = 1`).
-/

public section

namespace Papers.arxiv_2505_08145

open scoped BigOperators InnerProductSpace

universe u v

/-! ### Repaired Coefficients and Elementary `exp`-Free Bound -/

section RepairedCoefficients

/-- Effective local-step multiplier `m * prefixSteps τ k` for `m` iterations at layer `k`. -/
def meanGradCoeff {N : ℕ} (τ : Fin N → ℕ) (k m : ℕ) : ℝ := (m : ℝ) * (prefixSteps τ k : ℝ)

theorem meanGradCoeff_def {N : ℕ} (τ : Fin N → ℕ) (k m : ℕ) :
    meanGradCoeff τ k m = (m : ℝ) * (prefixSteps τ k : ℝ) := (rfl)

@[simp] theorem meanGradCoeff_zero {N : ℕ} (τ : Fin N → ℕ) (m : ℕ) :
    meanGradCoeff τ 0 m = (m : ℝ) := by simp [meanGradCoeff_def]

theorem meanGradCoeff_nonneg {N : ℕ} (τ : Fin N → ℕ) (k m : ℕ) : 0 ≤ meanGradCoeff τ k m := by
  rw [meanGradCoeff_def]; positivity

/-- For `k : Fin N`, `meanGradCoeff τ k.val (τ k) = (prefixSteps τ (k.val + 1) : ℝ)`. -/
theorem meanGradCoeff_tau_eq_prefixSteps {N : ℕ} (τ : Fin N → ℕ) (k : Fin N) :
    meanGradCoeff τ k.val (τ k) = (prefixSteps τ (k.val + 1) : ℝ) := by
  rw [meanGradCoeff_def, prefixSteps_succ, Nat.cast_mul, mul_comm]

/-- Recursive Young-inflation noise factor accumulating `1 + 1 / (2 * N)` only at layers with
`m > 1` (staying `1` whenever `m ≤ 1`). -/
noncomputable def noiseFactor (N : ℕ) (τ : Fin N → ℕ) : (k : ℕ) → k < N → ℕ → ℝ
  | 0, _, m => if m ≤ 1 then 1 else 1 + 1 / (2 * (N : ℝ))
  | k + 1, hk, m => (if m ≤ 1 then 1 else 1 + 1 / (2 * (N : ℝ))) *
      noiseFactor N τ k (Nat.lt_of_succ_lt hk) (τ ⟨k, Nat.lt_of_succ_lt hk⟩)

@[simp] theorem noiseFactor_zero {N : ℕ} (τ : Fin N → ℕ) (h0 : 0 < N) (m : ℕ) :
    noiseFactor N τ 0 h0 m = if m ≤ 1 then 1 else 1 + 1 / (2 * (N : ℝ)) := (rfl)

@[simp] theorem noiseFactor_succ {N : ℕ} (τ : Fin N → ℕ) {k : ℕ} (hk : k + 1 < N) (m : ℕ) :
    noiseFactor N τ (k + 1) hk m = (if m ≤ 1 then 1 else 1 + 1 / (2 * (N : ℝ))) *
      noiseFactor N τ k (Nat.lt_of_succ_lt hk) (τ ⟨k, Nat.lt_of_succ_lt hk⟩) := (rfl)

/-- Every `noiseFactor` value is at least `1` (hence nonnegative). -/
theorem one_le_noiseFactor {N : ℕ} (τ : Fin N → ℕ) :
    ∀ (k : ℕ) (hk : k < N) (m : ℕ), 1 ≤ noiseFactor N τ k hk m
  | 0, _, m => by
    rw [noiseFactor_zero]; split_ifs
    · exact le_rfl
    · linarith [show (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) by positivity]
  | k + 1, hk, m => by
    rw [noiseFactor_succ]
    refine one_le_mul_of_one_le_of_one_le ?_
      (one_le_noiseFactor τ k (Nat.lt_of_succ_lt hk) (τ ⟨k, Nat.lt_of_succ_lt hk⟩))
    split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) by positivity]

theorem noiseFactor_nonneg {N : ℕ} (τ : Fin N → ℕ) (k : ℕ) (hk : k < N) (m : ℕ) :
    0 ≤ noiseFactor N τ k hk m := zero_le_one.trans (one_le_noiseFactor τ k hk m)

private theorem one_sub_mul_le_pow_aux {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * t ≤ (1 - t) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_pow_aux ht0 ht1 n
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - t)
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) * t ^ 2 by positivity]

/-- Elementary exponential-free bound `(1 + 1 / (2 * N)) ^ N ≤ 2` for all `0 < N`, proved via
`(1 + t) * (1 - t) ≤ 1` and Bernoulli's inequality. -/
theorem pow_one_add_inv_two_mul_le_two {N : ℕ} (hN : 0 < N) :
    (1 + (1 : ℝ) / (2 * (N : ℝ))) ^ N ≤ 2 := by
  set t : ℝ := 1 / (2 * (N : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have ht_pos : 0 < t := by positivity
  have hNt : (N : ℝ) * t = 1 / 2 := by dsimp only [t]; field_simp [hNpos.ne']
  have ht1 : t ≤ 1 := by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hN]
  have hbern : (1 : ℝ) / 2 ≤ (1 - t) ^ N := by linarith [one_sub_mul_le_pow_aux ht_pos.le ht1 N]
  have hprod : ((1 + t) * (1 - t)) ^ N ≤ 1 :=
    (pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith) N).trans_eq
      (one_pow N)
  rw [mul_pow] at hprod
  linarith [mul_le_mul_of_nonneg_right hbern (pow_nonneg (by linarith : 0 ≤ 1 + t) N)]

private theorem noiseFactor_le_pow {N : ℕ} (τ : Fin N → ℕ) :
    ∀ (k : ℕ) (hk : k < N) (m : ℕ),
      noiseFactor N τ k hk m ≤ (1 + (1 : ℝ) / (2 * (N : ℝ))) ^ (k + 1)
  | 0, _, m => by
    rw [noiseFactor_zero, pow_one]
    split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) by positivity]
  | k + 1, hk, m => by
    rw [noiseFactor_succ, pow_succ']
    refine mul_le_mul
      (by split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) by positivity])
      (noiseFactor_le_pow τ k (Nat.lt_of_succ_lt hk) (τ ⟨k, Nat.lt_of_succ_lt hk⟩))
      (noiseFactor_nonneg τ k (Nat.lt_of_succ_lt hk) _) (by positivity)

/-- Uniform upper bound `noiseFactor N τ k hk m ≤ 2` across every layer `k < N` and step count `m`.
-/
theorem noiseFactor_le_two {N : ℕ} (τ : Fin N → ℕ) (hN : 0 < N) (k : ℕ) (hk : k < N) (m : ℕ) :
    noiseFactor N τ k hk m ≤ 2 :=
  (noiseFactor_le_pow τ k hk m).trans
    ((pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) by positivity]) hk).trans
      (pow_one_add_inv_two_mul_le_two hN))

/-- Under unit schedule `∀ n, τ n = 1` and `m ≤ 1`, `noiseFactor` equals `1`. -/
theorem noiseFactor_eq_one_of_unit {N : ℕ} {τ : Fin N → ℕ} (hτ : ∀ n, τ n = 1) :
    ∀ (k : ℕ) (hk : k < N) {m : ℕ}, m ≤ 1 → noiseFactor N τ k hk m = 1
  | 0, _, _, hm => by rw [noiseFactor_zero, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  | k + 1, hk, _, hm => by
    rw [noiseFactor_succ, ite_eq_left_iff.mpr fun h ↦ absurd hm h, one_mul]
    exact noiseFactor_eq_one_of_unit hτ k (Nat.lt_of_succ_lt hk)
      (by rw [hτ ⟨k, Nat.lt_of_succ_lt hk⟩])

/-- Repaired node-wise conditional-variance gradient coefficient at layer `k < N` after `m` steps,
accounting for unbiased quantization variance, cross-layer martingale aggregation, and Young
splitting for multi-step blocks (`m > 1`). -/
noncomputable def repairedVarCoeff {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ) (τ : Fin N → ℕ)
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) : ℝ :=
  match k, hk, u, m with
  | 0, _, i, m =>
    if m ≤ 1 then 0 else (1 + 2 * (N : ℝ)) * (H.deviceCount i : ℝ) * meanGradCoeff τ 0 m
  | k + 1, hk, u, m =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let supNum := (H.children k' u).sup' (H.children_nonempty k' u) fun v ↦
      (H.deviceCount v : ℝ) * q k' * meanGradCoeff τ k' (τ k') +
        (1 + q k') * repairedVarCoeff H q τ k k'.isLt v (τ k')
    (if m ≤ 1 then 1 else 1 + 1 / (2 * (N : ℝ))) * supNum +
      if m ≤ 1 then 0
      else (1 + 2 * (N : ℝ)) * (H.deviceCount u : ℝ) * meanGradCoeff τ (k + 1) m

@[simp] theorem repairedVarCoeff_zero {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (h0 : 0 < N) (i : H.Node 0) (m : ℕ) :
    repairedVarCoeff H q τ 0 h0 i m =
      if m ≤ 1 then 0
      else (1 + 2 * (N : ℝ)) * (H.deviceCount i : ℝ) * meanGradCoeff τ 0 m := by rfl

@[simp] theorem repairedVarCoeff_succ {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) {k : ℕ} (hk : k + 1 < N)
    (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ) (m : ℕ) :
    repairedVarCoeff H q τ (k + 1) hk u m =
      (if m ≤ 1 then 1 else 1 + 1 / (2 * (N : ℝ))) *
          ((H.children ⟨k, Nat.lt_of_succ_lt hk⟩ u).sup'
            (H.children_nonempty ⟨k, Nat.lt_of_succ_lt hk⟩ u) fun v ↦
            (H.deviceCount v : ℝ) * q ⟨k, Nat.lt_of_succ_lt hk⟩ *
                meanGradCoeff τ k (τ ⟨k, Nat.lt_of_succ_lt hk⟩) +
              (1 + q ⟨k, Nat.lt_of_succ_lt hk⟩) *
                repairedVarCoeff H q τ k (Nat.lt_of_succ_lt hk) v
                  (τ ⟨k, Nat.lt_of_succ_lt hk⟩)) +
        if m ≤ 1 then 0
        else (1 + 2 * (N : ℝ)) * (H.deviceCount u : ℝ) * meanGradCoeff τ (k + 1) m := by rfl

/-- Nonnegativity of `repairedVarCoeff` whenever all quantization parameters satisfy `0 ≤ q n`. -/
theorem repairedVarCoeff_nonneg {N : ℕ} (H : Hierarchy.{u} N) {q : Fin N → ℝ} (hq : ∀ n, 0 ≤ q n)
    (τ : Fin N → ℕ) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ),
      0 ≤ repairedVarCoeff H q τ k hk u m
  | 0, h0, i, m => by
    let i₀ : H.Node 0 := i
    change 0 ≤ repairedVarCoeff H q τ 0 h0 i₀ m
    rw [repairedVarCoeff_zero]; split_ifs
    · exact le_rfl
    · have := meanGradCoeff_nonneg τ 0 m; positivity
  | k + 1, hk, u, m => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    rw [repairedVarCoeff_succ]
    obtain ⟨v₀, hv₀⟩ := H.children_nonempty k' u
    have hq' := hq k'; have hmg := meanGradCoeff_nonneg τ k' (τ k')
    have hih := repairedVarCoeff_nonneg H hq τ k k'.isLt v₀ (τ k')
    have hsup_nn : 0 ≤ (H.children k' u).sup' (H.children_nonempty k' u) fun v ↦
        (H.deviceCount v : ℝ) * q k' * meanGradCoeff τ k' (τ k') +
          (1 + q k') * repairedVarCoeff H q τ k k'.isLt v (τ k') :=
      (by positivity : (0 : ℝ) ≤ _).trans (Finset.le_sup' (f := fun v ↦
        (H.deviceCount v : ℝ) * q k' * meanGradCoeff τ k' (τ k') +
          (1 + q k') * repairedVarCoeff H q τ k k'.isLt v (τ k')) hv₀)
    refine add_nonneg (mul_nonneg (by split_ifs <;> positivity) hsup_nn) ?_
    split_ifs
    · exact le_rfl
    · have := meanGradCoeff_nonneg τ (k + 1) m; positivity

/-- Top-level cloud-round repaired variance coefficient entering the second-moment bound for
`qmlhflRound`. -/
noncomputable def repairedCloudVarCoeff {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (hN : 0 < N) : ℝ :=
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  (H.children kTop (topCloud H hN)).sup' (H.children_nonempty kTop (topCloud H hN)) fun u ↦
    (H.deviceCount u : ℝ) * q kTop * meanGradCoeff τ kTop (τ kTop) +
      (1 + q kTop) * repairedVarCoeff H q τ kTop.val kTop.isLt u (τ kTop)

theorem repairedCloudVarCoeff_def {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (hN : 0 < N) :
    repairedCloudVarCoeff H q τ hN =
      (H.children ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN)).sup'
        (H.children_nonempty ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN)) fun u ↦
        (H.deviceCount u : ℝ) * q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ *
            meanGradCoeff τ (N - 1) (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) +
          (1 + q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
            repairedVarCoeff H q τ (N - 1) (Nat.sub_lt hN zero_lt_one) u
              (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by rfl

/-- Nonnegativity of `repairedCloudVarCoeff` for `0 ≤ q`. -/
theorem repairedCloudVarCoeff_nonneg {N : ℕ} (H : Hierarchy.{u} N) {q : Fin N → ℝ}
    (hq : ∀ n, 0 ≤ q n) (τ : Fin N → ℕ) (hN : 0 < N) : 0 ≤ repairedCloudVarCoeff H q τ hN := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  rw [repairedCloudVarCoeff_def]
  obtain ⟨u₀, hu₀⟩ := H.children_nonempty kTop (topCloud H hN)
  have hq' := hq kTop; have hmg := meanGradCoeff_nonneg τ kTop (τ kTop)
  have hrv := repairedVarCoeff_nonneg H hq τ kTop.val kTop.isLt u₀ (τ kTop)
  exact (by positivity : (0 : ℝ) ≤ _).trans (Finset.le_sup' (f := fun u ↦
    (H.deviceCount u : ℝ) * q kTop * meanGradCoeff τ kTop (τ kTop) +
      (1 + q kTop) * repairedVarCoeff H q τ kTop.val kTop.isLt u (τ kTop)) hu₀)

/-- Unit-schedule (`τ ≡ 1`) node-wise Appendix-repaired recursion (without the extraneous
`|C_{n-1}|` factor). -/
noncomputable def unitRepairedNodeCoeff {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ) :
    (k : ℕ) → (hk : k < N) → H.Node ⟨k, Nat.lt_succ_of_lt hk⟩ → ℝ
  | 0, h0, u => (H.deviceCount u : ℝ) * q ⟨0, h0⟩
  | k + 1, hk, u =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    (H.deviceCount u : ℝ) * q ⟨k + 1, hk⟩ +
      (1 + q ⟨k + 1, hk⟩) * (H.children k' u).sup' (H.children_nonempty k' u) fun v ↦
        unitRepairedNodeCoeff H q k k'.isLt v

@[simp] theorem unitRepairedNodeCoeff_zero {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (h0 : 0 < N) (i : H.Node 0) :
    unitRepairedNodeCoeff H q 0 h0 i = (H.deviceCount i : ℝ) * q ⟨0, h0⟩ := by rfl

@[simp] theorem unitRepairedNodeCoeff_succ {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    {k : ℕ} (hk : k + 1 < N) (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ) :
    unitRepairedNodeCoeff H q (k + 1) hk u = (H.deviceCount u : ℝ) * q ⟨k + 1, hk⟩ +
      (1 + q ⟨k + 1, hk⟩) * (H.children ⟨k, Nat.lt_of_succ_lt hk⟩ u).sup'
        (H.children_nonempty ⟨k, Nat.lt_of_succ_lt hk⟩ u) fun v ↦
          unitRepairedNodeCoeff H q k (Nat.lt_of_succ_lt hk) v := by rfl

private theorem repairedVarCoeff_node_unit_eq {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    {τ : Fin N → ℕ} (hτ : ∀ n, τ n = 1) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩),
      (H.deviceCount u : ℝ) * q ⟨k, hk⟩ * meanGradCoeff τ k (τ ⟨k, hk⟩) +
        (1 + q ⟨k, hk⟩) * repairedVarCoeff H q τ k hk u (τ ⟨k, hk⟩) =
        unitRepairedNodeCoeff H q k hk u
  | 0, h0, i => by
    let i₀ : H.Node 0 := i
    change (H.deviceCount i₀ : ℝ) * q ⟨0, h0⟩ * meanGradCoeff τ 0 (τ ⟨0, h0⟩) +
        (1 + q ⟨0, h0⟩) * repairedVarCoeff H q τ 0 h0 i₀ (τ ⟨0, h0⟩) =
      unitRepairedNodeCoeff H q 0 h0 i₀
    rw [repairedVarCoeff_zero, unitRepairedNodeCoeff_zero, hτ ⟨0, h0⟩]; simp
  | k + 1, hk, u => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    have hpre : prefixSteps τ (k + 1) = 1 := by
      rw [prefixSteps_def]; exact Finset.prod_eq_one fun m _ ↦ hτ m
    have hmg : meanGradCoeff τ (k + 1) (τ ⟨k + 1, hk⟩) = 1 := by
      rw [meanGradCoeff_def, hτ ⟨k + 1, hk⟩, hpre, Nat.cast_one, mul_one]
    rw [repairedVarCoeff_succ, unitRepairedNodeCoeff_succ, hmg, mul_one, hτ ⟨k + 1, hk⟩]
    simp only [le_refl, ↓reduceIte, one_mul, add_zero]
    congr 2
    exact Finset.sup'_congr (H.children_nonempty k' u) rfl fun v _ ↦
      repairedVarCoeff_node_unit_eq H q hτ k k'.isLt v

/-- At unit schedule `∀ n, τ n = 1`, `repairedCloudVarCoeff` matches the exact Appendix-repaired
`A_{N-1}` recursion (`unitRepairedNodeCoeff`, without the extraneous `|C_{n-1}|` factor). -/
theorem repairedCloudVarCoeff_unit_eq {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    {τ : Fin N → ℕ} (hτ : ∀ n, τ n = 1) (hN : 0 < N) :
    repairedCloudVarCoeff H q τ hN =
      Finset.univ.sup' Finset.univ_nonempty
        (unitRepairedNodeCoeff H q (N - 1) (Nat.sub_lt hN zero_lt_one)) := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  rw [repairedCloudVarCoeff_def]
  exact Finset.sup'_congr (H.children_nonempty kTop (topCloud H hN)) (children_topCloud H hN)
    fun u _ ↦ repairedVarCoeff_node_unit_eq H q hτ kTop.val kTop.isLt u

/-- Prefix quantization variance inflation product `∏_{r < k} (1 + q r)`. -/
def quantProd {N : ℕ} (q : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin N ↦ r.val < k), (1 + q r)

theorem quantProd_def {N : ℕ} (q : Fin N → ℝ) (k : ℕ) :
    quantProd q k = ∏ r ∈ Finset.univ.filter (fun r : Fin N ↦ r.val < k), (1 + q r) := (rfl)

@[simp] theorem quantProd_zero {N : ℕ} (q : Fin N → ℝ) : quantProd q 0 = 1 := by
  simp [quantProd_def]

theorem quantProd_succ {N : ℕ} (q : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    quantProd q (k + 1) = (1 + q ⟨k, hk⟩) * quantProd q k := by
  have hsub : Finset.univ.filter (fun r : Fin N ↦ r.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun r : Fin N ↦ r.val < k)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [quantProd_def, hsub, Finset.prod_insert (by simp), quantProd_def]

theorem quantProd_ge {N : ℕ} (q : Fin N → ℝ) {k : ℕ} (hk : N ≤ k) :
    quantProd q k = ∏ r : Fin N, (1 + q r) := by
  rw [quantProd_def]
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact lt_of_lt_of_le r.isLt hk

theorem one_le_quantProd {N : ℕ} {q : Fin N → ℝ} (hq : ∀ n, 0 ≤ q n) (k : ℕ) :
    1 ≤ quantProd q k :=
  Finset.prod_induction _ (fun x ↦ 1 ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun r _ ↦ by linarith [hq r]

theorem quantProd_nonneg {N : ℕ} {q : Fin N → ℝ} (hq : ∀ n, 0 ≤ q n) (k : ℕ) :
    0 ≤ quantProd q k :=
  zero_le_one.trans (one_le_quantProd hq k)

@[simp] theorem quantProd_zero_profile {N : ℕ} (k : ℕ) :
    quantProd (fun _ : Fin N ↦ (0 : ℝ)) k = 1 := by
  rw [quantProd_def]; exact Finset.prod_eq_one fun _ _ ↦ by norm_num

theorem quantProd_mono_right {N : ℕ} {q : Fin N → ℝ} (hq : ∀ n, 0 ≤ q n) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : quantProd q k₁ ≤ quantProd q k₂ := by
  let S₁ := Finset.univ.filter (fun r : Fin N ↦ r.val < k₁)
  let S₂ := Finset.univ.filter (fun r : Fin N ↦ r.val < k₂)
  have hsub : S₁ ⊆ S₂ := fun r hr ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact lt_of_lt_of_le hr hk
  have hge : 1 ≤ ∏ r ∈ S₂ \ S₁, (1 + q r) := Finset.prod_induction _ (fun x ↦ 1 ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun r _ ↦ by linarith [hq r]
  rw [quantProd_def, quantProd_def, ← Finset.prod_sdiff hsub]
  exact le_mul_of_one_le_left (quantProd_nonneg hq k₁) hge

theorem quantProd_mono_q {N : ℕ} {q₁ q₂ : Fin N → ℝ} (hq₁ : ∀ n, 0 ≤ q₁ n)
    (hq : ∀ n, q₁ n ≤ q₂ n) (k : ℕ) : quantProd q₁ k ≤ quantProd q₂ k := by
  rw [quantProd_def, quantProd_def]
  refine Finset.induction_on (Finset.univ.filter (fun r : Fin N ↦ r.val < k)) le_rfl ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact mul_le_mul (by linarith [hq a]) ih
    (Finset.prod_nonneg fun r _ ↦ by linarith [hq₁ r]) (by linarith [hq₁ a, hq a])

/-- Monotonicity of `repairedVarCoeff` in the step count `m₁ ≤ m₂` when `0 ≤ q`. -/
theorem repairedVarCoeff_mono {N : ℕ} (H : Hierarchy.{u} N) {q : Fin N → ℝ} (hq : ∀ n, 0 ≤ q n)
    (τ : Fin N → ℕ) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      repairedVarCoeff H q τ k hk u m₁ ≤ repairedVarCoeff H q τ k hk u m₂
  | 0, h0, i, m₁, m₂, hm => by
    let i₀ : H.Node 0 := i
    change repairedVarCoeff H q τ 0 h0 i₀ m₁ ≤ repairedVarCoeff H q τ 0 h0 i₀ m₂
    rw [repairedVarCoeff_zero, repairedVarCoeff_zero]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · have := meanGradCoeff_nonneg τ 0 m₂; positivity
    · exact absurd (hm.trans h₂) h₁
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [meanGradCoeff_zero, meanGradCoeff_zero]; exact Nat.cast_le.mpr hm
  | k + 1, hk, u, m₁, m₂, hm => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    rw [repairedVarCoeff_succ, repairedVarCoeff_succ]
    obtain ⟨v₀, hv₀⟩ := H.children_nonempty k' u
    have hsup_nn : 0 ≤ (H.children k' u).sup' (H.children_nonempty k' u) fun v ↦
        (H.deviceCount v : ℝ) * q k' * meanGradCoeff τ k' (τ k') +
          (1 + q k') * repairedVarCoeff H q τ k k'.isLt v (τ k') := by
      have hq' := hq k'; have hmg := meanGradCoeff_nonneg τ k' (τ k')
      have hrv := repairedVarCoeff_nonneg H hq τ k k'.isLt v₀ (τ k')
      exact (by positivity : (0 : ℝ) ≤ _).trans (Finset.le_sup' (f := fun v ↦
        (H.deviceCount v : ℝ) * q k' * meanGradCoeff τ k' (τ k') +
          (1 + q k') * repairedVarCoeff H q τ k k'.isLt v (τ k')) hv₀)
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ hsup_nn) ?_
    · split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · linarith [show (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) by positivity]
      · exact absurd (hm.trans h₂) h₁
      · exact le_rfl
    · split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · have := meanGradCoeff_nonneg τ (k + 1) m₂; positivity
      · exact absurd (hm.trans h₂) h₁
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [meanGradCoeff_def, meanGradCoeff_def]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg _)

end RepairedCoefficients

/-! ### Partial Block Transitions, Nested Gradient Sums, and Drift Sums -/

section PartialBlocks

noncomputable section

variable {N d : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ) (μ : ℝ)
  {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
  (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
  (Q : ∀ n : Fin N, R_q n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Partial layer-`k` block transition executing `m ≤ τ ⟨k, hk⟩` intra-layer steps from `x₀` along
`ω : BlockNoise H τ R_g R_q k hk`. -/
def blockStep :
    (k : ℕ) → (hk : k < N) → H.Node ⟨k, Nat.lt_succ_of_lt hk⟩ → (m : ℕ) → m ≤ τ ⟨k, hk⟩ →
      BlockNoise H τ R_g R_q k hk → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, h0, i, m, hm, ω, x₀ =>
    loopIntermediate (localStep H μ g_loc i) m hm (blockNoiseZeroEquiv H τ R_g R_q h0 ω) x₀
  | k + 1, hk, u, m, hm, ω, x₀ =>
    loopIntermediate (aggStep H τ μ g_loc Q ⟨k, Nat.lt_of_succ_lt hk⟩ u) m hm
      (blockNoiseSuccEquiv H τ R_g R_q hk ω) x₀

@[simp] theorem blockStep_zero (h0 : 0 < N) (i : H.Node 0) (m : ℕ) (hm : m ≤ τ ⟨0, h0⟩)
    (ω : BlockNoise H τ R_g R_q 0 h0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockStep H τ μ g_loc Q 0 h0 i m hm ω x₀ =
      loopIntermediate (localStep H μ g_loc i) m hm
        (blockNoiseZeroEquiv H τ R_g R_q h0 ω) x₀ := (rfl)

@[simp] theorem blockStep_succ {k : ℕ} (hk : k + 1 < N)
    (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ) (m : ℕ) (hm : m ≤ τ ⟨k + 1, hk⟩)
    (ω : BlockNoise H τ R_g R_q (k + 1) hk) (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockStep H τ μ g_loc Q (k + 1) hk u m hm ω x₀ =
      loopIntermediate (aggStep H τ μ g_loc Q ⟨k, Nat.lt_of_succ_lt hk⟩ u) m hm
        (blockNoiseSuccEquiv H τ R_g R_q hk ω) x₀ := (rfl)

@[simp] theorem blockStep_top :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
      (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)),
      blockStep H τ μ g_loc Q k hk u (τ ⟨k, hk⟩) le_rfl ω x₀ =
        nodeBlock H τ μ g_loc Q k hk u ω x₀
  | 0, h0, i, ω, x₀ => by
    let i₀ : H.Node 0 := i
    change blockStep H τ μ g_loc Q 0 h0 i₀ (τ ⟨0, h0⟩) le_rfl ω x₀ =
      nodeBlock H τ μ g_loc Q 0 h0 i₀ ω x₀
    rw [blockStep_zero, loopIntermediate_top, nodeBlock_zero]
  | k + 1, hk, u, ω, x₀ => by rw [blockStep_succ, loopIntermediate_top, nodeBlock_succ]

@[simp] theorem blockStep_zero_step :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
      (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)),
      blockStep H τ μ g_loc Q k hk u 0 (Nat.zero_le _) ω x₀ = x₀
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, _ => rfl

private def blockSum {M : Type*} [AddCommMonoid M] (φ : EuclideanSpace ℝ (Fin d) → M) :
    (k : ℕ) → (hk : k < N) → H.Node ⟨k, Nat.lt_succ_of_lt hk⟩ → (m : ℕ) → m ≤ τ ⟨k, hk⟩ →
      BlockNoise H τ R_g R_q k hk → EuclideanSpace ℝ (Fin d) → M
  | 0, h0, i, m, hm, ω, x₀ =>
    ∑ s : Fin m, φ (loopIntermediate (localStep H μ g_loc i) s.val
      (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) (blockNoiseZeroEquiv H τ R_g R_q h0 ω) x₀)
  | k + 1, hk, u, m, hm, ω, x₀ =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let ωk := blockNoiseSuccEquiv H τ R_g R_q hk ω
    ∑ s : Fin m, ∑ v ∈ H.children k' u, blockSum φ k k'.isLt v (τ k') le_rfl
      ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm) ωk)).1 v)
      (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
        (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) ωk x₀)

/-- Nested sum of true global gradients `gradF` over all local SGD iterates visited during `m` steps
of a layer-`k` block at node `u`. -/
def blockGradVec (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
    (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  blockSum H τ μ g_loc Q gradF k hk u m hm ω x₀

/-- Nested sum of squared global gradient norms `‖gradF‖ ^ 2` over all local SGD iterates visited
during `m` steps of a layer-`k` block at node `u`. -/
def blockGradSq (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
    (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  blockSum H τ μ g_loc Q (fun w ↦ ‖gradF w‖ ^ 2) k hk u m hm ω x₀

/-- Nested sum of squared client drift distances `‖w - x_ref‖ ^ 2` over all local SGD iterates
visited during `m` steps of a layer-`k` block at node `u` starting at `x₀`. -/
def blockDriftSq (x_ref : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
    (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  blockSum H τ μ g_loc Q (fun w ↦ ‖w - x_ref‖ ^ 2) k hk u m hm ω x₀

@[simp] theorem blockGradVec_zero (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h0 : 0 < N) (i : H.Node 0) (m : ℕ) (hm : m ≤ τ ⟨0, h0⟩)
    (ω : BlockNoise H τ R_g R_q 0 h0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockGradVec H τ μ g_loc Q gradF 0 h0 i m hm ω x₀ =
      ∑ s : Fin m, gradF (loopIntermediate (localStep H μ g_loc i) s.val
        (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) (blockNoiseZeroEquiv H τ R_g R_q h0 ω) x₀) :=
  (rfl)

@[simp] theorem blockGradVec_succ (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k + 1 < N) (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ)
    (m : ℕ) (hm : m ≤ τ ⟨k + 1, hk⟩) (ω : BlockNoise H τ R_g R_q (k + 1) hk)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockGradVec H τ μ g_loc Q gradF (k + 1) hk u m hm ω x₀ =
      ∑ s : Fin m, ∑ v ∈ H.children ⟨k, Nat.lt_of_succ_lt hk⟩ u,
        blockGradVec H τ μ g_loc Q gradF k (Nat.lt_of_succ_lt hk) v (τ ⟨k, Nat.lt_of_succ_lt hk⟩)
          le_rfl ((stepNoiseEquiv H τ R_g R_q ⟨k, Nat.lt_of_succ_lt hk⟩
            (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
              (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
          (loopIntermediate (aggStep H τ μ g_loc Q ⟨k, Nat.lt_of_succ_lt hk⟩ u) s.val
            (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
            (blockNoiseSuccEquiv H τ R_g R_q hk ω) x₀) := (rfl)

@[simp] theorem blockGradSq_zero (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h0 : 0 < N) (i : H.Node 0) (m : ℕ) (hm : m ≤ τ ⟨0, h0⟩)
    (ω : BlockNoise H τ R_g R_q 0 h0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockGradSq H τ μ g_loc Q gradF 0 h0 i m hm ω x₀ =
      ∑ s : Fin m, ‖gradF (loopIntermediate (localStep H μ g_loc i) s.val
        (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
        (blockNoiseZeroEquiv H τ R_g R_q h0 ω) x₀)‖ ^ 2 := (rfl)

@[simp] theorem blockGradSq_succ (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k + 1 < N) (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ)
    (m : ℕ) (hm : m ≤ τ ⟨k + 1, hk⟩) (ω : BlockNoise H τ R_g R_q (k + 1) hk)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm ω x₀ =
      ∑ s : Fin m, ∑ v ∈ H.children ⟨k, Nat.lt_of_succ_lt hk⟩ u,
        blockGradSq H τ μ g_loc Q gradF k (Nat.lt_of_succ_lt hk) v (τ ⟨k, Nat.lt_of_succ_lt hk⟩)
          le_rfl ((stepNoiseEquiv H τ R_g R_q ⟨k, Nat.lt_of_succ_lt hk⟩
            (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
              (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
          (loopIntermediate (aggStep H τ μ g_loc Q ⟨k, Nat.lt_of_succ_lt hk⟩ u) s.val
            (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
            (blockNoiseSuccEquiv H τ R_g R_q hk ω) x₀) := (rfl)

@[simp] theorem blockDriftSq_zero (x_ref : EuclideanSpace ℝ (Fin d))
    (h0 : 0 < N) (i : H.Node 0) (m : ℕ) (hm : m ≤ τ ⟨0, h0⟩)
    (ω : BlockNoise H τ R_g R_q 0 h0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockDriftSq H τ μ g_loc Q x_ref 0 h0 i m hm ω x₀ =
      ∑ s : Fin m, ‖loopIntermediate (localStep H μ g_loc i) s.val
        (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
        (blockNoiseZeroEquiv H τ R_g R_q h0 ω) x₀ - x_ref‖ ^ 2 := (rfl)

@[simp] theorem blockDriftSq_succ (x_ref : EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k + 1 < N) (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ)
    (m : ℕ) (hm : m ≤ τ ⟨k + 1, hk⟩) (ω : BlockNoise H τ R_g R_q (k + 1) hk)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockDriftSq H τ μ g_loc Q x_ref (k + 1) hk u m hm ω x₀ =
      ∑ s : Fin m, ∑ v ∈ H.children ⟨k, Nat.lt_of_succ_lt hk⟩ u,
        blockDriftSq H τ μ g_loc Q x_ref k (Nat.lt_of_succ_lt hk) v (τ ⟨k, Nat.lt_of_succ_lt hk⟩)
          le_rfl ((stepNoiseEquiv H τ R_g R_q ⟨k, Nat.lt_of_succ_lt hk⟩
            (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
              (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
          (loopIntermediate (aggStep H τ μ g_loc Q ⟨k, Nat.lt_of_succ_lt hk⟩ u) s.val
            (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
            (blockNoiseSuccEquiv H τ R_g R_q hk ω) x₀) := (rfl)

@[simp] theorem blockGradVec_zero_step (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (ω : BlockNoise H τ R_g R_q k hk)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockGradVec H τ μ g_loc Q gradF k hk u 0 (Nat.zero_le _) ω x₀ = 0 := by
  cases k <;> simp [blockGradVec, blockSum]

@[simp] theorem blockGradSq_zero_step (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (ω : BlockNoise H τ R_g R_q k hk)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockGradSq H τ μ g_loc Q gradF k hk u 0 (Nat.zero_le _) ω x₀ = 0 := by
  cases k <;> simp [blockGradSq, blockSum]

@[simp] theorem blockDriftSq_zero_step (x_ref : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (ω : BlockNoise H τ R_g R_q k hk)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockDriftSq H τ μ g_loc Q x_ref k hk u 0 (Nat.zero_le _) ω x₀ = 0 := by
  cases k <;> simp [blockDriftSq, blockSum]

private theorem fin_sum_castLE_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (g : Fin m₂ → ℝ)
    (hg : ∀ s, 0 ≤ g s) : ∑ s : Fin m₁, g (Fin.castLE hm s) ≤ ∑ s : Fin m₂, g s := by
  have hmap : (∑ s : Fin m₁, g (Fin.castLE hm s)) =
      ∑ s ∈ (Finset.univ : Finset (Fin m₁)).map (Fin.castLEEmb hm), g s := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  exact Finset.sum_le_univ_sum_of_nonneg hg

private theorem blockSum_nonneg {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ w, 0 ≤ φ w) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
      (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)),
      0 ≤ blockSum H τ μ g_loc Q φ k hk u m hm ω x₀
  | 0, _, _, _, _, _, _ => Finset.sum_nonneg fun _ _ ↦ hφ _
  | k + 1, hk, _, _, _, _, _ =>
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun v _ ↦
      blockSum_nonneg hφ k (Nat.lt_of_succ_lt hk) v _ le_rfl _ _

private theorem blockSum_mono {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ w, 0 ≤ φ w) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
      {m₁ m₂ : ℕ} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ τ ⟨k, hk⟩)
      (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)),
      blockSum H τ μ g_loc Q φ k hk u m₁ (hm₁₂.trans hm₂) ω x₀ ≤
        blockSum H τ μ g_loc Q φ k hk u m₂ hm₂ ω x₀
  | 0, h0, i, _, m₂, hm₁₂, hm₂, ω, x₀ =>
    fin_sum_castLE_le hm₁₂ (fun s : Fin m₂ ↦ φ (loopIntermediate (localStep H μ g_loc i) s.val
      (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm₂)) (blockNoiseZeroEquiv H τ R_g R_q h0 ω) x₀))
      fun _ ↦ hφ _
  | k + 1, hk, u, _, m₂, hm₁₂, hm₂, ω, x₀ =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    fin_sum_castLE_le hm₁₂ (fun s : Fin m₂ ↦ ∑ v ∈ H.children k' u,
      blockSum H τ μ g_loc Q φ k k'.isLt v (τ k') le_rfl
        ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm₂)
          (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
        (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
          (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm₂))
          (blockNoiseSuccEquiv H τ R_g R_q hk ω) x₀))
      fun _ ↦ Finset.sum_nonneg fun v _ ↦ blockSum_nonneg H τ μ g_loc Q hφ k k'.isLt v _ le_rfl _ _

/-- Pointwise nonnegativity of `blockGradSq`. -/
theorem blockGradSq_nonneg (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
    (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ blockGradSq H τ μ g_loc Q gradF k hk u m hm ω x₀ :=
  blockSum_nonneg H τ μ g_loc Q (fun w ↦ sq_nonneg ‖gradF w‖) k hk u m hm ω x₀

/-- Pointwise monotonicity of `blockGradSq` in the prefix step count `m₁ ≤ m₂ ≤ τ k`. -/
theorem blockGradSq_mono (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
    {m₁ m₂ : ℕ} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ τ ⟨k, hk⟩)
    (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockGradSq H τ μ g_loc Q gradF k hk u m₁ (hm₁₂.trans hm₂) ω x₀ ≤
      blockGradSq H τ μ g_loc Q gradF k hk u m₂ hm₂ ω x₀ :=
  blockSum_mono H τ μ g_loc Q (fun w ↦ sq_nonneg ‖gradF w‖) k hk u hm₁₂ hm₂ ω x₀

/-- Pointwise nonnegativity of `blockDriftSq`. -/
theorem blockDriftSq_nonneg (x_ref : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
    (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ blockDriftSq H τ μ g_loc Q x_ref k hk u m hm ω x₀ :=
  blockSum_nonneg H τ μ g_loc Q (fun w ↦ sq_nonneg ‖w - x_ref‖) k hk u m hm ω x₀

/-- Pointwise monotonicity of `blockDriftSq` in the prefix step count `m₁ ≤ m₂ ≤ τ k`. -/
theorem blockDriftSq_mono (x_ref : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
    {m₁ m₂ : ℕ} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ τ ⟨k, hk⟩)
    (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)) :
    blockDriftSq H τ μ g_loc Q x_ref k hk u m₁ (hm₁₂.trans hm₂) ω x₀ ≤
      blockDriftSq H τ μ g_loc Q x_ref k hk u m₂ hm₂ ω x₀ :=
  blockSum_mono H τ μ g_loc Q (fun w ↦ sq_nonneg ‖w - x_ref‖) k hk u hm₁₂ hm₂ ω x₀

/-- Total nested gradient vector sum across all devices and local steps during one global round. -/
def roundGradVec (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hN : 0 < N)
    (η : RoundNoise H τ R_g R_q hN) (x₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  ∑ u ∈ H.children kTop (topCloud H hN),
    blockGradVec H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl
      ((stepNoiseEquiv H τ R_g R_q kTop (roundNoiseEquiv H τ R_g R_q hN η)).1 u) x₀

theorem roundGradVec_def (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hN : 0 < N)
    (η : RoundNoise H τ R_g R_q hN) (x₀ : EuclideanSpace ℝ (Fin d)) :
    roundGradVec H τ μ g_loc Q gradF hN η x₀ =
      ∑ u ∈ H.children ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN),
        blockGradVec H τ μ g_loc Q gradF (N - 1) (Nat.sub_lt hN zero_lt_one) u
          (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) le_rfl
          ((stepNoiseEquiv H τ R_g R_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
            (roundNoiseEquiv H τ R_g R_q hN η)).1 u) x₀ := (rfl)

/-- Total nested squared gradient norm sum across all devices and local steps during one global
round. -/
def roundGradSq (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hN : 0 < N)
    (η : RoundNoise H τ R_g R_q hN) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  ∑ u ∈ H.children kTop (topCloud H hN),
    blockGradSq H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl
      ((stepNoiseEquiv H τ R_g R_q kTop (roundNoiseEquiv H τ R_g R_q hN η)).1 u) x₀

theorem roundGradSq_def (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hN : 0 < N)
    (η : RoundNoise H τ R_g R_q hN) (x₀ : EuclideanSpace ℝ (Fin d)) :
    roundGradSq H τ μ g_loc Q gradF hN η x₀ =
      ∑ u ∈ H.children ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN),
        blockGradSq H τ μ g_loc Q gradF (N - 1) (Nat.sub_lt hN zero_lt_one) u
          (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) le_rfl
          ((stepNoiseEquiv H τ R_g R_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
            (roundNoiseEquiv H τ R_g R_q hN η)).1 u) x₀ := (rfl)

/-- Total nested squared drift sum across all devices and local steps during one global round. -/
def roundDriftSq (hN : 0 < N) (η : RoundNoise H τ R_g R_q hN) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  ∑ u ∈ H.children kTop (topCloud H hN),
    blockDriftSq H τ μ g_loc Q x₀ kTop.val kTop.isLt u (τ kTop) le_rfl
      ((stepNoiseEquiv H τ R_g R_q kTop (roundNoiseEquiv H τ R_g R_q hN η)).1 u) x₀

theorem roundDriftSq_def (hN : 0 < N) (η : RoundNoise H τ R_g R_q hN)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    roundDriftSq H τ μ g_loc Q hN η x₀ =
      ∑ u ∈ H.children ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN),
        blockDriftSq H τ μ g_loc Q x₀ (N - 1) (Nat.sub_lt hN zero_lt_one) u
          (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) le_rfl
          ((stepNoiseEquiv H τ R_g R_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
            (roundNoiseEquiv H τ R_g R_q hN η)).1 u) x₀ := (rfl)

theorem roundGradSq_nonneg (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hN : 0 < N) (η : RoundNoise H τ R_g R_q hN) (x₀ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ roundGradSq H τ μ g_loc Q gradF hN η x₀ :=
  Finset.sum_nonneg fun u _ ↦ blockGradSq_nonneg H τ μ g_loc Q gradF _ _ u _ le_rfl _ x₀

theorem roundDriftSq_nonneg (hN : 0 < N) (η : RoundNoise H τ R_g R_q hN)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ roundDriftSq H τ μ g_loc Q hN η x₀ :=
  Finset.sum_nonneg fun u _ ↦ blockDriftSq_nonneg H τ μ g_loc Q x₀ _ _ u _ le_rfl _ x₀

private theorem sq_sum_le_sum_mul_sum_div {ι : Type*} (S : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) : (∑ i ∈ S, a i) ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, a i ^ 2 / w i := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ Real.sqrt (w i))
    (fun i ↦ a i / Real.sqrt (w i))
  have h1 : (∑ i ∈ S, Real.sqrt (w i) * (a i / Real.sqrt (w i))) = ∑ i ∈ S, a i :=
    Finset.sum_congr rfl fun i hi ↦ mul_div_cancel₀ (a i) (Real.sqrt_pos.mpr (hw i hi)).ne'
  have h2 : (∑ i ∈ S, Real.sqrt (w i) ^ 2) = ∑ i ∈ S, w i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi).le
  have h3 : (∑ i ∈ S, (a i / Real.sqrt (w i)) ^ 2) = ∑ i ∈ S, a i ^ 2 / w i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [div_pow, Real.sq_sqrt (hw i hi).le]
  rwa [h1, h2, h3] at hcs

private theorem norm_sum_sq_le_card_mul_sum_sq {ι E : Type*} [SeminormedAddCommGroup E]
    (S : Finset ι) (f : ι → E) : ‖∑ i ∈ S, f i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2).trans
    (by simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖f i‖))

private theorem norm_sum_children_blockGradVec_sq_le
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : Fin N) (u : H.Node k.succ)
    (ωc : H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt) (x₀ : EuclideanSpace ℝ (Fin d))
    (hchild : ∀ v ∈ H.children k u,
      ‖blockGradVec H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl (ωc v) x₀‖ ^ 2 ≤
        ((τ k * prefixSteps τ k.val * H.deviceCount v : ℕ) : ℝ) *
          blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl (ωc v) x₀) :
    ‖∑ v ∈ H.children k u,
        blockGradVec H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl (ωc v) x₀‖ ^ 2 ≤
      ((prefixSteps τ (k.val + 1) * H.deviceCount u : ℕ) : ℝ) * ∑ v ∈ H.children k u,
        blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl (ωc v) x₀ := by
  have htri : ‖∑ v ∈ H.children k u,
        blockGradVec H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl (ωc v) x₀‖ ^ 2 ≤
      (∑ v ∈ H.children k u,
        ‖blockGradVec H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl (ωc v) x₀‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have hcs := sq_sum_le_sum_mul_sum_div (H.children k u) (fun v ↦ (H.deviceCount v : ℝ))
    (fun v ↦ ‖blockGradVec H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl (ωc v) x₀‖)
    (fun v _ ↦ H.cast_deviceCount_pos v)
  have hsum_d : (∑ v ∈ H.children k u, (H.deviceCount v : ℝ)) = (H.deviceCount u : ℝ) := by
    rw [← Nat.cast_sum, ← H.deviceCount_succ_eq_sum_children k u]
  have hdiv : (∑ v ∈ H.children k u,
        ‖blockGradVec H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl (ωc v) x₀‖ ^ 2 /
          (H.deviceCount v : ℝ)) ≤
      (prefixSteps τ (k.val + 1) : ℝ) * ∑ v ∈ H.children k u,
        blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl (ωc v) x₀ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v hv ↦ ?_
    rw [div_le_iff₀ (H.cast_deviceCount_pos v)]
    refine (hchild v hv).trans_eq ?_
    rw [prefixSteps_succ τ k, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; ring
  refine (htri.trans hcs).trans ?_; rw [hsum_d, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg (H.deviceCount u))).trans_eq ?_; ring

/-- Weighted Cauchy-Schwarz inequality bounding `‖blockGradVec‖ ^ 2` by
`(m * prefixSteps τ k * H.deviceCount u : ℝ) * blockGradSq`. -/
theorem norm_blockGradVec_sq_le (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
      (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)),
      ‖blockGradVec H τ μ g_loc Q gradF k hk u m hm ω x₀‖ ^ 2 ≤
        ((m * prefixSteps τ k * H.deviceCount u : ℕ) : ℝ) *
          blockGradSq H τ μ g_loc Q gradF k hk u m hm ω x₀
  | 0, h0, i, m, hm, ω, x₀ => by
    let i₀ : H.Node 0 := i
    change ‖blockGradVec H τ μ g_loc Q gradF 0 h0 i₀ m hm ω x₀‖ ^ 2 ≤
      ((m * prefixSteps τ 0 * H.deviceCount i₀ : ℕ) : ℝ) *
        blockGradSq H τ μ g_loc Q gradF 0 h0 i₀ m hm ω x₀
    rw [blockGradVec_zero, blockGradSq_zero, prefixSteps_zero, H.deviceCount_zero, mul_one, mul_one]
    simpa using norm_sum_sq_le_card_mul_sum_sq Finset.univ
      (fun s : Fin m ↦ gradF (loopIntermediate (localStep H μ g_loc i₀) s.val
        (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) (blockNoiseZeroEquiv H τ R_g R_q h0 ω) x₀))
  | k + 1, hk, u, m, hm, ω, x₀ => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    rw [blockGradVec_succ, blockGradSq_succ]
    refine (norm_sum_sq_le_card_mul_sum_sq (Finset.univ : Finset (Fin m)) _).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    have hsum : (∑ s : Fin m,
        ‖∑ v ∈ H.children k' u,
            blockGradVec H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl
              ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
                (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
              (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
                (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
                (blockNoiseSuccEquiv H τ R_g R_q hk ω) x₀)‖ ^ 2) ≤
        ((prefixSteps τ (k + 1) * H.deviceCount u : ℕ) : ℝ) * ∑ s : Fin m, ∑ v ∈ H.children k' u,
          blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl
            ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
              (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
              (blockNoiseSuccEquiv H τ R_g R_q hk ω) x₀) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ ↦
        norm_sum_children_blockGradVec_sq_le H τ μ g_loc Q gradF k' u _ _ fun v _ ↦
          norm_blockGradVec_sq_le gradF k k'.isLt v (τ k') le_rfl _ _
    refine (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)).trans_eq ?_
    simp only [Nat.cast_mul]; ring

/-- Weighted Cauchy-Schwarz inequality bounding `‖roundGradVec‖ ^ 2` by
`(totalLocalSteps τ * H.totalDevices : ℝ) * roundGradSq`. -/
theorem norm_roundGradVec_sq_le (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hN : 0 < N) (η : RoundNoise H τ R_g R_q hN) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖roundGradVec H τ μ g_loc Q gradF hN η x₀‖ ^ 2 ≤
      ((totalLocalSteps τ * H.totalDevices : ℕ) : ℝ) * roundGradSq H τ μ g_loc Q gradF hN η x₀ :=
  by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  rw [roundGradVec_def, roundGradSq_def]
  refine (norm_sum_children_blockGradVec_sq_le H τ μ g_loc Q gradF kTop (topCloud H hN) _ x₀
    fun u _ ↦ norm_blockGradVec_sq_le H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl _
      x₀).trans_eq ?_
  have htot : prefixSteps τ (kTop.val + 1) = totalLocalSteps τ := by
    change prefixSteps τ (N - 1 + 1) = totalLocalSteps τ
    rw [Nat.sub_add_cancel hN, prefixSteps_ge τ le_rfl]
  rw [htot, deviceCount_topCloud]

/-- Pointwise smoothness lower bound on `2 * ⟪gradF x_ref, blockGradVec ...⟫` via
`2 * ⟪a, b⟫ = ‖a‖^2 + ‖b‖^2 - ‖b - a‖^2` and `‖gradF w - gradF x_ref‖ ≤ L * ‖w - x_ref‖`. -/
theorem two_mul_inner_gradF_blockGradVec_ge {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (x_ref : EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
      (ω : BlockNoise H τ R_g R_q k hk) (x₀ : EuclideanSpace ℝ (Fin d)),
      ((m * prefixSteps τ k * H.deviceCount u : ℕ) : ℝ) * ‖gradF x_ref‖ ^ 2 +
          blockGradSq H τ μ g_loc Q gradF k hk u m hm ω x₀ -
          L ^ 2 * blockDriftSq H τ μ g_loc Q x_ref k hk u m hm ω x₀ ≤
        2 * ⟪gradF x_ref, blockGradVec H τ μ g_loc Q gradF k hk u m hm ω x₀⟫_ℝ
  | 0, h0, i, m, hm, ω, x₀ => by
    let i₀ : H.Node 0 := i
    change ((m * prefixSteps τ 0 * H.deviceCount i₀ : ℕ) : ℝ) * ‖gradF x_ref‖ ^ 2 +
        blockGradSq H τ μ g_loc Q gradF 0 h0 i₀ m hm ω x₀ -
        L ^ 2 * blockDriftSq H τ μ g_loc Q x_ref 0 h0 i₀ m hm ω x₀ ≤
      2 * ⟪gradF x_ref, blockGradVec H τ μ g_loc Q gradF 0 h0 i₀ m hm ω x₀⟫_ℝ
    rw [blockGradVec_zero, blockGradSq_zero, blockDriftSq_zero, prefixSteps_zero,
      H.deviceCount_zero, mul_one, mul_one, inner_sum, Finset.mul_sum]
    have hpt : ∀ s : Fin m,
        let w := loopIntermediate (localStep H μ g_loc i₀) s.val
          (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) (blockNoiseZeroEquiv H τ R_g R_q h0 ω) x₀
        ‖gradF x_ref‖ ^ 2 + ‖gradF w‖ ^ 2 - L ^ 2 * ‖w - x_ref‖ ^ 2 ≤
          2 * ⟪gradF x_ref, gradF w⟫_ℝ := fun s ↦ by
      intro w
      have hid : 2 * ⟪gradF x_ref, gradF w⟫_ℝ =
          ‖gradF x_ref‖ ^ 2 + ‖gradF w‖ ^ 2 - ‖gradF w - gradF x_ref‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm (gradF w) (gradF x_ref)]; ring
      have hlip : ‖gradF w - gradF x_ref‖ ^ 2 ≤ L ^ 2 * ‖w - x_ref‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hF.lipschitz w x_ref) 2
      linarith
    have hsum :
        (∑ s : Fin m,
          (‖gradF x_ref‖ ^ 2 +
            ‖gradF (loopIntermediate (localStep H μ g_loc i₀) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
              (blockNoiseZeroEquiv H τ R_g R_q h0 ω) x₀)‖ ^ 2 -
            L ^ 2 * ‖loopIntermediate (localStep H μ g_loc i₀) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
              (blockNoiseZeroEquiv H τ R_g R_q h0 ω) x₀ - x_ref‖ ^ 2)) ≤
          ∑ s : Fin m,
            2 * ⟪gradF x_ref, gradF (loopIntermediate (localStep H μ g_loc i₀) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
              (blockNoiseZeroEquiv H τ R_g R_q h0 ω) x₀)⟫_ℝ :=
      Finset.sum_le_sum fun (s : Fin m) _ ↦ hpt s
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    simp_rw [Finset.mul_sum]
    exact hsum
  | k + 1, hk, u, m, hm, ω, x₀ => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    rw [blockGradVec_succ, blockGradSq_succ, blockDriftSq_succ, inner_sum, Finset.mul_sum]
    have hstep : ∀ s : Fin m,
        ((τ k' * prefixSteps τ k * H.deviceCount u : ℕ) : ℝ) * ‖gradF x_ref‖ ^ 2 +
            (∑ v ∈ H.children k' u,
              blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl
                ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
                  (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
                (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
                  (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
                  (blockNoiseSuccEquiv H τ R_g R_q hk ω) x₀)) -
            L ^ 2 * (∑ v ∈ H.children k' u,
              blockDriftSq H τ μ g_loc Q x_ref k k'.isLt v (τ k') le_rfl
                ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
                  (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
                (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
                  (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
                  (blockNoiseSuccEquiv H τ R_g R_q hk ω) x₀)) ≤
          2 * ⟪gradF x_ref, ∑ v ∈ H.children k' u,
            blockGradVec H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl
              ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
                (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
              (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
                (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
                (blockNoiseSuccEquiv H τ R_g R_q hk ω) x₀)⟫_ℝ := by
      intro s
      rw [inner_sum, Finset.mul_sum]
      have hsub := Finset.sum_le_sum fun v (_ : v ∈ H.children k' u) ↦
        two_mul_inner_gradF_blockGradVec_ge hF x_ref k k'.isLt v (τ k') le_rfl
          ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
            (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
          (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
            (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
            (blockNoiseSuccEquiv H τ R_g R_q hk ω) x₀)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsub
      have hsum_d : (∑ v ∈ H.children k' u,
          ((τ k' * prefixSteps τ k * H.deviceCount v : ℕ) : ℝ) * ‖gradF x_ref‖ ^ 2) =
          ((τ k' * prefixSteps τ k * H.deviceCount u : ℕ) : ℝ) * ‖gradF x_ref‖ ^ 2 := by
        rw [← Finset.sum_mul]
        congr 1
        simp_rw [Nat.cast_mul, ← Finset.mul_sum, ← Nat.cast_sum,
          ← H.deviceCount_succ_eq_sum_children k' u]
      rw [hsum_d] at hsub
      simp_rw [Finset.mul_sum]
      exact hsub
    have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun s _ ↦ hstep s
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at htot
    simp_rw [Finset.mul_sum] at htot ⊢
    refine le_trans (le_of_eq ?_) htot
    rw [prefixSteps_succ τ k']; simp only [Nat.cast_mul]; ring

/-- Round-level smoothness lower bound on `2 * ⟪gradF x₀, roundGradVec ... x₀⟫`. -/
theorem two_mul_inner_gradF_roundGradVec_ge {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (hN : 0 < N)
    (η : RoundNoise H τ R_g R_q hN) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ((totalLocalSteps τ * H.totalDevices : ℕ) : ℝ) * ‖gradF x₀‖ ^ 2 +
        roundGradSq H τ μ g_loc Q gradF hN η x₀ -
        L ^ 2 * roundDriftSq H τ μ g_loc Q hN η x₀ ≤
      2 * ⟪gradF x₀, roundGradVec H τ μ g_loc Q gradF hN η x₀⟫_ℝ := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  rw [roundGradVec_def, roundGradSq_def, roundDriftSq_def, inner_sum, Finset.mul_sum]
  have hsub := Finset.sum_le_sum fun u (_ : u ∈ H.children kTop (topCloud H hN)) ↦
    two_mul_inner_gradF_blockGradVec_ge H τ μ g_loc Q hF x₀ kTop.val kTop.isLt u (τ kTop) le_rfl
      ((stepNoiseEquiv H τ R_g R_q kTop (roundNoiseEquiv H τ R_g R_q hN η)).1 u) x₀
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsub
  have hsum_d : (∑ u ∈ H.children kTop (topCloud H hN),
      ((τ kTop * prefixSteps τ kTop.val * H.deviceCount u : ℕ) : ℝ) * ‖gradF x₀‖ ^ 2) =
      ((totalLocalSteps τ * H.totalDevices : ℕ) : ℝ) * ‖gradF x₀‖ ^ 2 := by
    have htot : τ kTop * prefixSteps τ kTop.val = totalLocalSteps τ := by
      rw [mul_comm, ← prefixSteps_succ τ kTop]
      change prefixSteps τ (N - 1 + 1) = totalLocalSteps τ
      rw [Nat.sub_add_cancel hN, prefixSteps_ge τ le_rfl]
    rw [← Finset.sum_mul]
    congr 1
    simp_rw [Nat.cast_mul, ← Finset.mul_sum, ← Nat.cast_sum,
      ← H.deviceCount_succ_eq_sum_children kTop (topCloud H hN), deviceCount_topCloud,
      ← Nat.cast_mul, htot]
  rw [hsum_d] at hsub
  simp_rw [Finset.mul_sum]
  exact hsub

end

end PartialBlocks

end Papers.arxiv_2505_08145

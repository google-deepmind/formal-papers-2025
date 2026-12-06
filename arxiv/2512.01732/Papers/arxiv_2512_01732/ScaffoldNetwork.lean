module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Huang, Jinming Xu, Jiming Chen, Karl
   Henrik Johansson, "Beyond Scaffold: A Unified Spatio-Temporal Gradient Tracking Method",
   arXiv:2512.01732 (v1), https://arxiv.org/abs/2512.01732v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2512_01732.Scaffold

/-!
# Random-Network Reformulation, Uniform Sampling, and `ST-GT` Connections for `Scaffold⁺`

Formalization of the equivalent random-network mixing matrix (`scaffoldWeightMatrix`), the
random-network reformulation of `Scaffold⁺` (`scaffoldPlus_random_network_eq`), uniform worker
sampling expectations and spectral contraction, partial-participation gradient-tracking
expectations (`uniformAvg_sampled_scaffoldY_eq`, `uniformAvg_scaffoldPlus_round_zero_eq`), the
`SAGA` global control-average invariant (`IsScaffoldPlusSeq.cSrv_eq_mean_cLoc`), and
full-participation `ST-GT` equivalence (`IsScaffoldPlusSeq.isSTGTSeq_of_univ`,
`IsScaffoldPlusSeq.mean_y_eq_mean_g_of_univ`) under standard Lean axioms for Yan Huang, Jinming
Xu, Jiming Chen, and Karl Henrik Johansson, *Beyond Scaffold: A Unified Spatio-Temporal Gradient
Tracking Method* (`arXiv:2512.01732v1`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2512_01732

open Matrix (IsBalancedConsensus agentMean completeConsensus)
open Optimization (consensusVec)

section ScaffoldConnections

/-! ### 1. Random-Network Reformulation -/

section RandomNetwork

private lemma sum_range_sub_eq_sum_range_add {M : Type*} [AddCommMonoid M]
    (τ r : ℕ) (φ : ℕ → M) :
    ∑ t ∈ Finset.range τ, φ ((r * τ + τ - 1) - t) =
      ∑ t ∈ Finset.range τ, φ (r * τ + t) := by
  have hcongr : ∑ t ∈ Finset.range τ, φ ((r * τ + τ - 1) - t) =
      ∑ t ∈ Finset.range τ, φ (r * τ + (τ - 1 - t)) :=
    Finset.sum_congr rfl fun t ht ↦ by
      have hlt := Finset.mem_range.mp ht
      congr 1; omega
  rw [hcongr, Finset.sum_range_reflect (fun t ↦ φ (r * τ + t)) τ]

/-- Indicator vector `e_A : ι → ℝ` taking value `1` on `i ∈ A` and `0` outside `A`. -/
@[expose] def scaffoldIndicatorVec {ι : Type*} [DecidableEq ι] (A : Finset ι) : ι → ℝ :=
  fun i ↦ if i ∈ A then 1 else 0

/-- Definitional formula for `scaffoldIndicatorVec`. -/
theorem scaffoldIndicatorVec_def {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    scaffoldIndicatorVec A = fun i ↦ if i ∈ A then 1 else 0 := rfl

/-- Coordinate evaluation of `scaffoldIndicatorVec`. -/
@[simp, grind =] theorem scaffoldIndicatorVec_apply {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (i : ι) : scaffoldIndicatorVec A i = if i ∈ A then 1 else 0 := rfl

/-- Sum of `scaffoldIndicatorVec A` over `ι` equals `A.card`. -/
theorem sum_scaffoldIndicatorVec {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) :
    ∑ i : ι, scaffoldIndicatorVec A i = (A.card : ℝ) := by
  simp [scaffoldIndicatorVec_apply]

/-- Equivalent random-network mixing matrix
`W_r = s⁻¹ • e_{S_curr} e_{S_prev}ᵀ + I - diag(e_{S_curr})` for `Scaffold⁺` at `γ_g = γ_c = 1`. -/
@[expose] noncomputable def scaffoldWeightMatrix {ι : Type*} [DecidableEq ι] (s : ℕ)
    (S_curr S_prev : Finset ι) : Matrix ι ι ℝ :=
  (s : ℝ)⁻¹ • Matrix.vecMulVec (scaffoldIndicatorVec S_curr) (scaffoldIndicatorVec S_prev) +
    1 - Matrix.diagonal (scaffoldIndicatorVec S_curr)

/-- Definitional formula for `scaffoldWeightMatrix`. -/
theorem scaffoldWeightMatrix_def {ι : Type*} [DecidableEq ι] (s : ℕ)
    (S_curr S_prev : Finset ι) :
    scaffoldWeightMatrix s S_curr S_prev =
      (s : ℝ)⁻¹ • Matrix.vecMulVec (scaffoldIndicatorVec S_curr) (scaffoldIndicatorVec S_prev) +
        1 - Matrix.diagonal (scaffoldIndicatorVec S_curr) := rfl

/-- Entrywise formula for `scaffoldWeightMatrix`. -/
@[simp, grind =] theorem scaffoldWeightMatrix_apply {ι : Type*} [DecidableEq ι] (s : ℕ)
    (S_curr S_prev : Finset ι) (i j : ι) :
    scaffoldWeightMatrix s S_curr S_prev i j =
      (s : ℝ)⁻¹ * (scaffoldIndicatorVec S_curr i * scaffoldIndicatorVec S_prev j) +
        (if i = j then 1 else 0) - (if i = j then scaffoldIndicatorVec S_curr i else 0) := by
  simp [scaffoldWeightMatrix_def, Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.diagonal_apply]

/-- Every entry of `scaffoldWeightMatrix s S_curr S_prev` is nonnegative. -/
theorem scaffoldWeightMatrix_nonneg {ι : Type*} [DecidableEq ι] (s : ℕ)
    (S_curr S_prev : Finset ι) (i j : ι) :
    0 ≤ scaffoldWeightMatrix s S_curr S_prev i j := by
  rw [scaffoldWeightMatrix_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S_curr <;> by_cases hj : i ∈ S_prev <;>
      simp [scaffoldIndicatorVec_apply, hi, hj]
  · by_cases hi : i ∈ S_curr <;> by_cases hj : j ∈ S_prev <;>
      simp [scaffoldIndicatorVec_apply, hi, hj, hij]

/-- Row-stochasticity of `scaffoldWeightMatrix`: every row sums to `1` when `S_prev.card = s` and
`1 ≤ s`. -/
theorem scaffoldWeightMatrix_rowSum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) {S_curr S_prev : Finset ι} (hcard : S_prev.card = s) (i : ι) :
    ∑ j : ι, scaffoldWeightMatrix s S_curr S_prev i j = 1 := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hi : i ∈ S_curr
  · have hcongr : ∑ j : ι, scaffoldWeightMatrix s S_curr S_prev i j =
        (s : ℝ)⁻¹ * ∑ j : ι, scaffoldIndicatorVec S_prev j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [scaffoldWeightMatrix_apply, hi]
      · simp [scaffoldWeightMatrix_apply, hi, hij]
    rw [hcongr, sum_scaffoldIndicatorVec, hcard, inv_mul_cancel₀ hs0]
  · have hcongr : ∑ j : ι, scaffoldWeightMatrix s S_curr S_prev i j =
        ∑ j : ι, (if i = j then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hij : i = j
        · subst hij; simp [scaffoldWeightMatrix_apply, hi]
        · simp [scaffoldWeightMatrix_apply, hi, hij]
    rw [hcongr]; simp

/-- Coordinate action of `Matrix.kronIdMap (scaffoldWeightMatrix s S_curr S_prev)` on `PiLp 2`. -/
theorem kronIdMap_scaffoldWeightMatrix_apply {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : ℕ) (S_curr S_prev : Finset ι)
    (v : PiLp 2 fun _ : ι ↦ E) (i : ι) :
    Matrix.kronIdMap (scaffoldWeightMatrix s S_curr S_prev) v i =
      if i ∈ S_curr then (s : ℝ)⁻¹ • ∑ j ∈ S_prev, v j else v i := by
  rw [Matrix.kronIdMap_apply]
  by_cases hi : i ∈ S_curr
  · rw [ite_eq_left_iff.mpr fun hni ↦ absurd hi hni, Finset.smul_sum]
    have hcongr : ∑ j : ι, scaffoldWeightMatrix s S_curr S_prev i j • v j =
        ∑ j ∈ Finset.univ, (if j ∈ S_prev then (s : ℝ)⁻¹ • v j else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hij : i = j
        · subst hij
          by_cases hj : i ∈ S_prev <;>
            simp [scaffoldWeightMatrix_apply, scaffoldIndicatorVec_apply, hi, hj]
        · by_cases hj : j ∈ S_prev <;>
            simp [scaffoldWeightMatrix_apply, scaffoldIndicatorVec_apply, hi, hj, hij]
    rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter]
  · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi]
    have hcongr : ∑ j : ι, scaffoldWeightMatrix s S_curr S_prev i j • v j =
        ∑ j : ι, (if i = j then v j else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hij : i = j
        · subst hij; simp [scaffoldWeightMatrix_apply, scaffoldIndicatorVec_apply, hi]
        · simp [scaffoldWeightMatrix_apply, scaffoldIndicatorVec_apply, hi, hij]
    rw [hcongr]; simp

/-- Random-network reformulation of `Scaffold⁺` at `γ_g = 1` and `γ_c = 1`: when `1 ≤ r` and
`(S (r - 1)).card = s` with `1 ≤ s`, the stacked model `xLoc (r * τ)` is given across all nodes by
`Matrix.kronIdMap (scaffoldWeightMatrix s (S r) (S (r - 1)))` applied to `scaffoldEndX`, and
`y (r * τ)` matches the `scaffoldWeightMatrix` spatio-temporal tracking update on `S r` while
remaining unchanged outside `S r`. -/
theorem scaffoldPlus_random_network_eq {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {τ s : ℕ} (hτ : 1 ≤ τ) (hs : 1 ≤ s)
    {γ_l : ℝ} (hγl : γ_l ≠ 0) {S : ℕ → Finset ι} {xSrv cSrv : ℕ → E}
    {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ 1 γ_l 1 S xSrv cSrv xLoc cLoc y g)
    {r : ℕ} (hr : 1 ≤ r) (hcard : (S (r - 1)).card = s) :
    let W_r := scaffoldWeightMatrix s (S r) (S (r - 1))
    let X_end : PiLp 2 fun _ : ι ↦ E :=
      WithLp.toLp 2 (scaffoldEndX S xLoc cSrv cLoc g γ_l τ (r - 1))
    let Z_prev : PiLp 2 fun _ : ι ↦ E :=
      WithLp.toLp 2 fun j ↦ (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y ((r - 1) * τ + t) j
    WithLp.toLp 2 (xLoc (r * τ)) = Matrix.kronIdMap W_r X_end ∧
    (∀ j ∈ S (r - 1),
      X_end j = xLoc ((r - 1) * τ) j - γ_l • ∑ t ∈ Finset.range τ, y ((r - 1) * τ + t) j) ∧
    (∀ i ∈ S r,
      y (r * τ) i =
        Matrix.kronIdMap W_r Z_prev i + g (r * τ) i - cLoc (lastSampledTime S τ i r) i) ∧
    (∀ i, i ∉ S r → y (r * τ) i = y (r * τ - 1) i ∧
      (i ∉ S (r - 1) → y (r * τ) i = Matrix.kronIdMap W_r Z_prev i)) := by
  have hSr_ne : (S (r - 1)).Nonempty := Finset.card_pos.mp (by omega)
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have href := prop_reform_scaffold hτ hγl h
  have hsum_y : ∀ j, ∑ t ∈ Finset.range τ, y ((r * τ - 1) - t) j =
      ∑ t ∈ Finset.range τ, y ((r - 1) * τ + t) j := fun j ↦ by
    have hk_eq : r * τ - 1 = (r - 1) * τ + τ - 1 := by
      have : r * τ = (r - 1) * τ + τ := by
        calc r * τ = (r - 1 + 1) * τ := by rw [Nat.sub_add_cancel hr]
          _ = (r - 1) * τ + τ := by rw [Nat.succ_mul]
      omega
    rw [hk_eq]
    exact sum_range_sub_eq_sum_range_add τ (r - 1) (fun m ↦ y m j)
  have hXend : ∀ j ∈ S (r - 1),
      scaffoldEndX S xLoc cSrv cLoc g γ_l τ (r - 1) j =
        xLoc ((r - 1) * τ) j - γ_l • ∑ t ∈ Finset.range τ, y ((r - 1) * τ + t) j := by
    intro j hj
    simp only [scaffoldEndX_apply, hj, ↓reduceIte, h.scaffoldHalfStep_eq hτ hj]
  refine ⟨?_, hXend, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · ext i
    rw [kronIdMap_scaffoldWeightMatrix_apply]
    change xLoc (r * τ) i = _
    by_cases hi : i ∈ S r
    · rw [ite_eq_left_iff.mpr fun hni ↦ absurd hi hni]
      have hx := (href.2.1 r hr hSr_ne i hi).2.1
      rw [hcard, one_mul] at hx
      rw [hx]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hsum_y j]; exact (hXend j hj).symm
    · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi]
      exact ((href.2.2.2.2 r i hi).2.2 hr).1
  · rw [kronIdMap_scaffoldWeightMatrix_apply, ite_eq_left_iff.mpr fun hni ↦ absurd hi hni]
    have hy := (href.2.1 r hr hSr_ne i hi).2.2
    rw [hcard, sub_self, zero_smul, zero_add, one_div] at hy
    rw [hy]
    congr 2
    refine congrArg ((s : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    change (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y ((r * τ - 1) - t) j =
      (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y ((r - 1) * τ + t) j
    rw [hsum_y j]
  · have huns := (href.2.2.2.2 r i hi).2.2 hr
    refine ⟨huns.2.1, fun hi_prev ↦ ?_⟩
    rw [kronIdMap_scaffoldWeightMatrix_apply, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi,
      (huns.2.2 hi_prev).2.2]
    have hloc_prev := (href.2.2.2.2 (r - 1) i hi_prev).1
    change y ((r - 1) * τ) i = (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y ((r - 1) * τ + t) i
    rw [Finset.sum_congr rfl fun t ht ↦ (hloc_prev t (Finset.mem_range.mp ht)).2.2,
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hτ0, one_smul]

end RandomNetwork

/-! ### 2. Uniform Worker Sampling and Spectral Contraction -/

section UniformSampling

private lemma sum_powersetCard_indicatorVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (i i' : ι) :
    ∑ A ∈ (Finset.univ : Finset ι).powersetCard s, scaffoldIndicatorVec A i =
      ∑ A ∈ (Finset.univ : Finset ι).powersetCard s, scaffoldIndicatorVec A i' := by
  let σ := Equiv.swap i i'
  refine Finset.sum_bij (fun A _ ↦ A.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_powersetCard_univ] at hA ⊢
    simpa using hA
  · intro A₁ _ A₂ _ hmap
    exact Finset.map_inj.mp hmap
  · intro B hB
    refine ⟨B.map σ.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard_univ] at hB ⊢
      simpa using hB
    · ext x
      simp [σ]
  · intro A _
    simp [scaffoldIndicatorVec_apply, Finset.mem_map_equiv, σ]

/-- Uniform average of `scaffoldIndicatorVec A i` over `A ∈ univ.powersetCard s` equals `s / n`. -/
theorem uniformAvg_scaffoldIndicatorVec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {s : ℕ} (hs_le : s ≤ Fintype.card ι) (i : ι) :
    let Ω_s := (Finset.univ : Finset ι).powersetCard s
    (Ω_s.card : ℝ)⁻¹ * ∑ A ∈ Ω_s, scaffoldIndicatorVec A i =
      (s : ℝ) / (Fintype.card ι : ℝ) := by
  intro Ω_s
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hΩ_pos : 0 < Ω_s.card := by
    dsimp only [Ω_s]
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hs_le
  have hΩ0 : (Ω_s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΩ_pos.ne'
  have htot : (Fintype.card ι : ℝ) * ∑ A ∈ Ω_s, scaffoldIndicatorVec A i =
      (Ω_s.card : ℝ) * (s : ℝ) := by
    calc (Fintype.card ι : ℝ) * ∑ A ∈ Ω_s, scaffoldIndicatorVec A i
        = ∑ _j : ι, ∑ A ∈ Ω_s, scaffoldIndicatorVec A i := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ j : ι, ∑ A ∈ Ω_s, scaffoldIndicatorVec A j :=
            Finset.sum_congr rfl fun j _ ↦ sum_powersetCard_indicatorVec_eq s i j
      _ = ∑ A ∈ Ω_s, ∑ j : ι, scaffoldIndicatorVec A j := Finset.sum_comm
      _ = ∑ _A ∈ Ω_s, (s : ℝ) :=
            Finset.sum_congr rfl fun A hA ↦ by
              rw [sum_scaffoldIndicatorVec, (Finset.mem_powersetCard_univ.mp hA)]
      _ = (Ω_s.card : ℝ) * (s : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_left_cancel₀ hn0
  calc (Fintype.card ι : ℝ) * ((Ω_s.card : ℝ)⁻¹ * ∑ A ∈ Ω_s, scaffoldIndicatorVec A i)
      = (Ω_s.card : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * ∑ A ∈ Ω_s, scaffoldIndicatorVec A i) := by ring
    _ = (Ω_s.card : ℝ)⁻¹ * ((Ω_s.card : ℝ) * (s : ℝ)) := by rw [htot]
    _ = (s : ℝ) := inv_mul_cancel_left₀ hΩ0 (s : ℝ)
    _ = (Fintype.card ι : ℝ) * ((s : ℝ) / (Fintype.card ι : ℝ)) :=
          (mul_div_cancel₀ (s : ℝ) hn0).symm

/-- Uniform expectation of `scaffoldWeightMatrix s S_curr S_prev` under independent uniform size-`s`
worker sampling equals `(s / n) • completeConsensus ι + ((n - s) / n) • 1`. -/
theorem uniformAvg_scaffoldWeightMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {s : ℕ} (hs : 1 ≤ s) (hs_le : s ≤ Fintype.card ι) :
    let Ω_s := (Finset.univ : Finset ι).powersetCard s
    let P := Ω_s ×ˢ Ω_s
    (P.card : ℝ)⁻¹ • ∑ p ∈ P, scaffoldWeightMatrix s p.1 p.2 =
      ((s : ℝ) / (Fintype.card ι : ℝ)) • completeConsensus ι +
        (((Fintype.card ι : ℝ) - (s : ℝ)) / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ) := by
  intro Ω_s P
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hΩ_pos : 0 < Ω_s.card := by
    dsimp only [Ω_s]
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hs_le
  have hΩ0 : (Ω_s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΩ_pos.ne'
  ext i j
  have hPcard : (P.card : ℝ) = (Ω_s.card : ℝ) * (Ω_s.card : ℝ) := by
    dsimp only [P]
    rw [Finset.card_product, Nat.cast_mul]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.completeConsensus_apply,
    Matrix.one_apply, smul_eq_mul]
  dsimp only [P]
  rw [Finset.sum_product, hPcard]
  have havg_i := uniformAvg_scaffoldIndicatorVec hs_le i
  have havg_j := uniformAvg_scaffoldIndicatorVec hs_le j
  dsimp only [Ω_s] at havg_i havg_j ⊢
  set M : ℝ := (((Finset.univ : Finset ι).powersetCard s).card : ℝ)
  have hsum_i : ∑ A ∈ (Finset.univ : Finset ι).powersetCard s, scaffoldIndicatorVec A i =
      M * ((s : ℝ) / (Fintype.card ι : ℝ)) := by
    calc ∑ A ∈ (Finset.univ : Finset ι).powersetCard s, scaffoldIndicatorVec A i
        = M * (M⁻¹ * ∑ A ∈ (Finset.univ : Finset ι).powersetCard s, scaffoldIndicatorVec A i) :=
            (mul_inv_cancel_left₀ hΩ0 _).symm
      _ = M * ((s : ℝ) / (Fintype.card ι : ℝ)) := by rw [havg_i]
  have hsum_j : ∑ B ∈ (Finset.univ : Finset ι).powersetCard s, scaffoldIndicatorVec B j =
      M * ((s : ℝ) / (Fintype.card ι : ℝ)) := by
    calc ∑ B ∈ (Finset.univ : Finset ι).powersetCard s, scaffoldIndicatorVec B j
        = M * (M⁻¹ * ∑ B ∈ (Finset.univ : Finset ι).powersetCard s, scaffoldIndicatorVec B j) :=
            (mul_inv_cancel_left₀ hΩ0 _).symm
      _ = M * ((s : ℝ) / (Fintype.card ι : ℝ)) := by rw [havg_j]
  have hinner : ∀ A ∈ (Finset.univ : Finset ι).powersetCard s,
      ∑ B ∈ (Finset.univ : Finset ι).powersetCard s, scaffoldWeightMatrix s A B i j =
        (s : ℝ)⁻¹ * scaffoldIndicatorVec A i * (M * ((s : ℝ) / (Fintype.card ι : ℝ))) +
          M * ((if i = j then (1 : ℝ) else 0) -
            (if i = j then scaffoldIndicatorVec A i else 0)) := by
    intro A _
    have h1 : ∑ B ∈ (Finset.univ : Finset ι).powersetCard s,
        (s : ℝ)⁻¹ * (scaffoldIndicatorVec A i * scaffoldIndicatorVec B j) =
          (s : ℝ)⁻¹ * scaffoldIndicatorVec A i * (M * ((s : ℝ) / (Fintype.card ι : ℝ))) := by
      calc ∑ B ∈ (Finset.univ : Finset ι).powersetCard s,
            (s : ℝ)⁻¹ * (scaffoldIndicatorVec A i * scaffoldIndicatorVec B j)
          = ∑ B ∈ (Finset.univ : Finset ι).powersetCard s,
              ((s : ℝ)⁻¹ * scaffoldIndicatorVec A i) * scaffoldIndicatorVec B j :=
              Finset.sum_congr rfl fun B _ ↦ by ring
        _ = ((s : ℝ)⁻¹ * scaffoldIndicatorVec A i) *
              ∑ B ∈ (Finset.univ : Finset ι).powersetCard s, scaffoldIndicatorVec B j :=
              (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [hsum_j]
    simp only [scaffoldWeightMatrix_apply, sub_eq_add_neg, Finset.sum_add_distrib, h1,
      Finset.sum_const, nsmul_eq_mul]
    change _ + M * _ + M * _ = _
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hsum_i]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_i]
    field_simp [hΩ0, hs0, hn0]
    ring
  · simp only [hij, ↓reduceIte, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    field_simp [hΩ0, hs0, hn0]

/-- Spectral norm of the deviation `𝔼[W_r] - completeConsensus ι` under uniform size-`s` worker
sampling equals `1 - s / n` whenever `2 ≤ card ι`. -/
theorem spectralNorm_uniformAvg_scaffoldWeightMatrix_sub_completeConsensus
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ} (hs : 1 ≤ s) (hs_le : s ≤ Fintype.card ι)
    (hcard : 2 ≤ Fintype.card ι) :
    let Ω_s := (Finset.univ : Finset ι).powersetCard s
    let P := Ω_s ×ˢ Ω_s
    Matrix.spectralNorm
        ((P.card : ℝ)⁻¹ • ∑ p ∈ P, scaffoldWeightMatrix s p.1 p.2 - completeConsensus ι) =
      1 - (s : ℝ) / (Fintype.card ι : ℝ) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_real : (s : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hs_le
  have hnonneg : 0 ≤ 1 - (s : ℝ) / (Fintype.card ι : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hs_real
  dsimp only
  rw [uniformAvg_scaffoldWeightMatrix hs hs_le]
  have hdiff : ((s : ℝ) / (Fintype.card ι : ℝ)) • completeConsensus ι +
        (((Fintype.card ι : ℝ) - (s : ℝ)) / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ) -
        completeConsensus ι =
      (1 - (s : ℝ) / (Fintype.card ι : ℝ)) • Matrix.consensusProjMatrix ι := by
    ext a b
    have hcoef : ((Fintype.card ι : ℝ) - (s : ℝ)) / (Fintype.card ι : ℝ) =
        1 - (s : ℝ) / (Fintype.card ι : ℝ) := by
      rw [sub_div, div_self hn0]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.completeConsensus_apply, Matrix.one_apply, Matrix.consensusProjMatrix_apply,
      smul_eq_mul, hcoef]
    ring
  have hP1 : Matrix.spectralNorm (Matrix.consensusProjMatrix ι) = 1 := by
    rw [Matrix.spectralNorm_eq_l2OpNorm, ← Matrix.l2_opNorm_toEuclideanCLM,
      Matrix.l2OpNorm_consensusProjMatrix]
  rw [hdiff, Matrix.spectralNorm_smul, abs_of_nonneg hnonneg, hP1, mul_one]

end UniformSampling

/-! ### 3. `SAGA` Control-Average Invariant and Full-Participation Equivalence -/

section SAGAControlAndFullParticipation

/-- `SAGA`-table global control invariant: when `γ_c = s / n`, `(S r).card = s` (`1 ≤ s`), and
`cSrv 0` equals the average of `cLoc 0`, `cSrv (r * τ)` equals the global average of `cLoc (r * τ)`
for every round `r`, and admits the incremental `SAGA` table representation at `1 ≤ r`. -/
theorem IsScaffoldPlusSeq.cSrv_eq_mean_cLoc {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] {τ s : ℕ} (hτ : 1 ≤ τ) (hs : 1 ≤ s)
    {γ_g γ_l γ_c : ℝ} {S : ℕ → Finset ι} {xSrv cSrv : ℕ → E}
    {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g)
    (hcard : ∀ r, (S r).card = s)
    (hγc : γ_c = (s : ℝ) / (Fintype.card ι : ℝ))
    (hinit : cSrv 0 = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, cLoc 0 i) :
    (∀ r, cSrv (r * τ) = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, cLoc (r * τ) i) ∧
    (∀ r, 1 ≤ r →
      cSrv (r * τ) = (Fintype.card ι : ℝ)⁻¹ •
        ((∑ i : ι, cLoc (lastSampledTime S τ i (r - 1)) i) +
          ∑ j ∈ S (r - 1),
            (cLoc (r * τ) j - cLoc (lastSampledTime S τ j (r - 1)) j))) := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean : ∀ r, cSrv (r * τ) = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, cLoc (r * τ) i := by
    intro r
    induction r with
    | zero => simpa using hinit
    | succ r ih =>
      have hk : r * τ + τ - 1 = r * τ + (τ - 1) := by omega
      obtain ⟨_, hcs_const, hcl_const⟩ := h.server_and_cLoc_const r (t := τ - 1) (by omega)
      have hcs_upd := (h.2.2 r).2.2.1
      rw [hk, hcs_const, hcard r, hγc, div_div_cancel_left₀ hs0] at hcs_upd
      have hsum_diff : ∑ j ∈ S r, (cLoc ((r + 1) * τ) j - cLoc (r * τ + (τ - 1)) j) =
          ∑ i : ι, (cLoc ((r + 1) * τ) i - cLoc (r * τ) i) := by
        calc ∑ j ∈ S r, (cLoc ((r + 1) * τ) j - cLoc (r * τ + (τ - 1)) j)
            = ∑ j ∈ S r, (cLoc ((r + 1) * τ) j - cLoc (r * τ) j) :=
                Finset.sum_congr rfl fun j _ ↦ by rw [hcl_const j]
          _ = ∑ i : ι, (cLoc ((r + 1) * τ) i - cLoc (r * τ) i) := by
                refine Finset.sum_subset (Finset.subset_univ (S r)) fun i _ hi ↦ ?_
                rw [(h.unsampled_const hτ hi).2.1, sub_self]
      rw [hcs_upd, ih, hsum_diff, Finset.sum_sub_distrib, smul_sub, add_sub_cancel]
  refine ⟨hmean, fun r hr ↦ ?_⟩
  have hr_eq : (r - 1 + 1) * τ = r * τ := by rw [Nat.sub_add_cancel hr]
  rw [hmean r]
  congr 1
  have hlast : ∀ i, cLoc ((r - 1) * τ) i = cLoc (lastSampledTime S τ i (r - 1)) i :=
    h.cLoc_round_eq_lastSampledTime hτ (r - 1)
  have hsum_diff : ∑ j ∈ S (r - 1),
        (cLoc (r * τ) j - cLoc (lastSampledTime S τ j (r - 1)) j) =
      ∑ i : ι, (cLoc (r * τ) i - cLoc ((r - 1) * τ) i) := by
    calc ∑ j ∈ S (r - 1), (cLoc (r * τ) j - cLoc (lastSampledTime S τ j (r - 1)) j)
        = ∑ j ∈ S (r - 1), (cLoc (r * τ) j - cLoc ((r - 1) * τ) j) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hlast j]
      _ = ∑ i : ι, (cLoc (r * τ) i - cLoc ((r - 1) * τ) i) := by
            refine Finset.sum_subset (Finset.subset_univ (S (r - 1))) fun i _ hi ↦ ?_
            have huns := (h.unsampled_const hτ hi).2.1
            rw [hr_eq] at huns
            rw [huns, sub_self]
  rw [Finset.sum_congr rfl fun i _ ↦ (hlast i).symm, hsum_diff, Finset.sum_sub_distrib,
    add_sub_cancel]

/-- Full-participation (`s = n`, `S r = Finset.univ`) forward equivalence: when `γ_g = 1`,
`γ_c = 1`, `cSrv 0 = 0`, and `cLoc 0 = 0`, any `Scaffold⁺` sequence `(xLoc, y)` stacked in
`PiLp 2` is an exact `ST-GT` sequence (`IsSTGTSeq`) with constant mixing matrix
`completeConsensus ι` and step `γ_l`. -/
theorem IsScaffoldPlusSeq.isSTGTSeq_of_univ {ι E : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {τ : ℕ} (hτ : 1 ≤ τ)
    {γ_l : ℝ} (hγl : γ_l ≠ 0) {S : ℕ → Finset ι} {xSrv cSrv : ℕ → E}
    {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ 1 γ_l 1 S xSrv cSrv xLoc cLoc y g)
    (hS : ∀ r, S r = Finset.univ) (hcSrv0 : cSrv 0 = 0) (hcLoc0 : cLoc 0 = 0) :
    IsSTGTSeq τ γ_l (fun _ ↦ completeConsensus ι)
      (fun k ↦ WithLp.toLp 2 (xLoc k))
      (fun k ↦ WithLp.toLp 2 (y k))
      (fun k ↦ WithLp.toLp 2 (g k)) := by
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem : ∀ r (i : ι), i ∈ S r := fun r i ↦ by rw [hS r]; exact Finset.mem_univ i
  have hSu_ne : ∀ r, (S r).Nonempty := fun r ↦ by rw [hS r]; exact Finset.univ_nonempty
  set X : ℕ → PiLp 2 fun _ : ι ↦ E := fun k ↦ WithLp.toLp 2 (xLoc k)
  set Y : ℕ → PiLp 2 fun _ : ι ↦ E := fun k ↦ WithLp.toLp 2 (y k)
  set G : ℕ → PiLp 2 fun _ : ι ↦ E := fun k ↦ WithLp.toLp 2 (g k)
  refine isSTGTSeq_iff.mpr ⟨?_, fun r t ht ↦ ⟨?_, ?_⟩, fun r ↦ ?_⟩
  · ext i
    have hy0 := (h.1 0 i (hmem 0 i)).2 0 hτ
    simp only [zero_mul, add_zero, hcSrv0, hcLoc0, Pi.zero_apply, sub_zero, zero_add] at hy0
    exact hy0
  · ext i
    exact (h.sampled_local_step ht (hmem r i)).1
  · ext i
    exact (h.sampled_local_step ht (hmem r i)).2
  · dsimp only
    set Z := (γ_l * (τ : ℝ))⁻¹ • (X (r * τ) - X (r * τ + τ - 1) + γ_l • Y (r * τ + τ - 1))
    have hZi : ∀ j : ι, Z j = (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y (r * τ + t) j := by
      intro j
      have hk : r * τ + τ - 1 = r * τ + (τ - 1) := by omega
      have hx := h.sampled_xLoc_eq (t := τ - 1) (by omega) (hmem r j)
      have hsum := Finset.sum_range_succ (fun s ↦ y (r * τ + s) j) (τ - 1)
      rw [show τ - 1 + 1 = τ by omega] at hsum
      change (γ_l * (τ : ℝ))⁻¹ •
          (xLoc (r * τ) j - xLoc (r * τ + τ - 1) j + γ_l • y (r * τ + τ - 1) j) = _
      rw [hk, hx]
      have hinner : xLoc (r * τ) j -
            (xLoc (r * τ) j - γ_l • ∑ s ∈ Finset.range (τ - 1), y (r * τ + s) j) +
            γ_l • y (r * τ + (τ - 1)) j =
          γ_l • ∑ t ∈ Finset.range τ, y (r * τ + t) j := by
        rw [hsum, smul_add]; abel
      rw [hinner, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hγl, mul_one]
    refine ⟨?_, ?_⟩
    · ext i
      rw [Matrix.kronIdMap_apply]
      have hx_next := (h.1 (r + 1) i (hmem (r + 1) i)).1.trans
        (h.xSrv_next_round_eq hτ (hSu_ne r)).2
      rw [hS r, Finset.card_univ, one_mul] at hx_next
      change xLoc ((r + 1) * τ) i = _
      rw [hx_next, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.completeConsensus_apply]
      congr 1
      change xLoc (r * τ) j - γ_l • ∑ t ∈ Finset.range τ, y (r * τ + t) j =
        xLoc (r * τ) j - ((τ : ℝ) * γ_l) • Z j
      rw [hZi j, smul_smul, show ((τ : ℝ) * γ_l) * (τ : ℝ)⁻¹ = γ_l by field_simp [hτ0]]
    · ext i
      have hy_next := (h.1 (r + 1) i (hmem (r + 1) i)).2 0 hτ
      rw [add_zero] at hy_next
      have hcs_next := h.cSrv_next_round_eq hτ hγl (hSu_ne r)
      rw [sub_self, zero_smul, zero_add, hS r, Finset.card_univ, one_div] at hcs_next
      have hcl_next := h.sampled_cLoc_next_round hτ hγl (hmem r i)
      have hsum_G : ((τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t)) i =
          (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, g (r * τ + t) i := by
        simp [G, WithLp.ofLp_sum, Finset.sum_apply]
      change y ((r + 1) * τ) i =
        Matrix.kronIdMap (completeConsensus ι) Z i + g ((r + 1) * τ) i -
          ((τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t)) i
      rw [hy_next, hcs_next, hcl_next, hsum_G, Matrix.kronIdMap_apply, Finset.smul_sum]
      congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.completeConsensus_apply, hZi j]

private lemma isSTGTSeq_eq_of_init_eq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {τ : ℕ} (hτ : 1 ≤ τ) {γ : ℝ} {W : ℕ → Matrix ι ι ℝ}
    {X₁ Y₁ X₂ Y₂ G : ℕ → PiLp 2 fun _ : ι ↦ E}
    (h₁ : IsSTGTSeq τ γ W X₁ Y₁ G) (h₂ : IsSTGTSeq τ γ W X₂ Y₂ G)
    (hX0 : X₁ 0 = X₂ 0) : ∀ k, X₁ k = X₂ k ∧ Y₁ k = Y₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact ⟨hX0, h₁.1.trans h₂.1.symm⟩
    | succ m =>
      set r := m / τ
      set t := m % τ
      have hmt : r * τ + t = m := by
        simpa [r, t, Nat.mul_comm] using (Nat.div_add_mod m τ)
      have ht_lt : t < τ := Nat.mod_lt m (by omega)
      by_cases hlast : t + 1 < τ
      · have hprev := ih m (Nat.lt_succ_self m)
        have hs1 := h₁.local_step (r := r) (t := t) hlast
        have hs2 := h₂.local_step (r := r) (t := t) hlast
        rw [hmt] at hs1 hs2
        exact ⟨by rw [hs1.1, hs2.1, hprev.1, hprev.2], by rw [hs1.2, hs2.2, hprev.2]⟩
      · have ht_eq : t = τ - 1 := by omega
        have hm_succ : m + 1 = (r + 1) * τ := by
          rw [Nat.succ_mul]; omega
        have hr_le : r * τ ≤ m := by omega
        have hr_lt : r * τ < m + 1 := by omega
        have hm_lt : m < m + 1 := Nat.lt_succ_self m
        have hprev_r := ih (r * τ) hr_lt
        have hprev_m := ih m hm_lt
        have hrm : r * τ + τ - 1 = m := by omega
        have hs1 := h₁.round_step r
        have hs2 := h₂.round_step r
        rw [← hm_succ, hrm] at hs1 hs2
        exact ⟨by rw [hs1.1, hs2.1, hprev_r.1, hprev_m.1, hprev_m.2],
          by rw [hs1.2, hs2.2, hprev_r.1, hprev_m.1, hprev_m.2]⟩

/-- Full-participation (`s = n`) converse equivalence: any consensus-initialized `ST-GT` sequence
with constant mixing matrix `completeConsensus ι` is realized by a full-participation `Scaffold⁺`
sequence (`S r = Finset.univ`, `γ_g = γ_c = 1`, `cSrv 0 = 0`, `cLoc 0 = 0`). -/
theorem IsSTGTSeq.exists_isScaffoldPlusSeq_of_completeConsensus {ι E : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {τ : ℕ} (hτ : 1 ≤ τ) {γ : ℝ} (hγ : γ ≠ 0) {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E}
    (hstgt : IsSTGTSeq τ γ (fun _ ↦ completeConsensus ι) X Y G)
    (hX0_cons : X 0 = consensusVec ι (agentMean (X 0))) :
    ∃ (xSrv cSrv : ℕ → E) (xLoc cLoc y : ℕ → ι → E),
      IsScaffoldPlusSeq τ 1 γ 1 (fun _ ↦ Finset.univ) xSrv cSrv xLoc cLoc y (fun k i ↦ G k i) ∧
      cSrv 0 = 0 ∧ cLoc 0 = 0 ∧
      ∀ k, WithLp.toLp 2 (xLoc k) = X k ∧ WithLp.toLp 2 (y k) = Y k := by
  let x₀ : E := agentMean (X 0)
  let xLoc₀ : ι → E := fun i ↦ X 0 i
  let g : ℕ → ι → E := fun k i ↦ G k i
  let xSrv := scaffoldXSrv τ 1 γ 1 (fun _ ↦ Finset.univ) x₀ 0 xLoc₀ 0 g
  let cSrv := scaffoldCSrv τ 1 γ 1 (fun _ ↦ Finset.univ) x₀ 0 xLoc₀ 0 g
  let xLoc := scaffoldXLoc τ 1 γ 1 (fun _ ↦ Finset.univ) x₀ 0 xLoc₀ 0 g
  let cLoc := scaffoldCLoc τ 1 γ 1 (fun _ ↦ Finset.univ) x₀ 0 xLoc₀ 0 g
  let y := scaffoldY τ 1 γ 1 (fun _ ↦ Finset.univ) x₀ 0 xLoc₀ 0 g
  have hsc : IsScaffoldPlusSeq τ 1 γ 1 (fun _ ↦ Finset.univ) xSrv cSrv xLoc cLoc y g :=
    isScaffoldPlusSeq_scaffoldRec hτ 1 γ 1 (fun _ ↦ Finset.univ) x₀ 0 xLoc₀ 0 g
  have hcSrv0 : cSrv 0 = 0 := scaffoldCSrv_zero τ 1 γ 1 (fun _ ↦ Finset.univ) x₀ 0 xLoc₀ 0 g
  have hcLoc0 : cLoc 0 = 0 := scaffoldCLoc_zero τ 1 γ 1 (fun _ ↦ Finset.univ) x₀ 0 xLoc₀ 0 g
  have hstgt' := hsc.isSTGTSeq_of_univ hτ hγ (fun _ ↦ rfl) hcSrv0 hcLoc0
  have hX0' : WithLp.toLp 2 (xLoc 0) = X 0 := by
    ext i
    have hx0i := (hsc.1 0 i (Finset.mem_univ i)).1
    simp only [zero_mul] at hx0i
    have hxs0 : xSrv 0 = x₀ := scaffoldXSrv_zero τ 1 γ 1 (fun _ ↦ Finset.univ) x₀ 0 xLoc₀ 0 g
    change xLoc 0 i = X 0 i
    rw [hx0i, hxs0, hX0_cons, Optimization.consensusVec_apply]
  refine ⟨xSrv, cSrv, xLoc, cLoc, y, hsc, hcSrv0, hcLoc0, ?_⟩
  exact isSTGTSeq_eq_of_init_eq hτ hstgt' hstgt hX0'

/-- Full-participation (`S r = Finset.univ`) gradient-tracking conservation: when `γ_g = 1`,
`γ_c = 1`, `γ_l ≠ 0`, `cSrv 0 = 0`, and `cLoc 0 = 0`, the all-node tracking average equals the
all-node gradient average at every iteration `k` and over every communication round `r`
(matching `s / n = 1` when `s = card ι`). -/
theorem IsScaffoldPlusSeq.mean_y_eq_mean_g_of_univ {ι E : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {τ : ℕ} (hτ : 1 ≤ τ)
    {γ_l : ℝ} (hγl : γ_l ≠ 0) {S : ℕ → Finset ι} {xSrv cSrv : ℕ → E}
    {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ 1 γ_l 1 S xSrv cSrv xLoc cLoc y g)
    (hS : ∀ r, S r = Finset.univ) (hcSrv0 : cSrv 0 = 0) (hcLoc0 : cLoc 0 = 0) :
    (∀ k, (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, y k i =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g k i) ∧
    (∀ r, (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y (r * τ + t) i =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, g (r * τ + t) i) := by
  have hstgt := h.isSTGTSeq_of_univ hτ hγl hS hcSrv0 hcLoc0
  have hiter : ∀ k, (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, y k i =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g k i :=
    fun k ↦ agentMean_Y hτ hγl (fun _ ↦ Matrix.IsBalancedConsensus.completeConsensus) hstgt k
  refine ⟨hiter, fun r ↦ ?_⟩
  calc (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y (r * τ + t) i
      = (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, y (r * τ + t) i := by
          rw [← Finset.smul_sum, Finset.sum_comm, ← Finset.smul_sum, smul_comm, Finset.smul_sum]
    _ = (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g (r * τ + t) i := by
          congr 1
          exact Finset.sum_congr rfl fun t _ ↦ hiter (r * τ + t)
    _ = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, g (r * τ + t) i := by
          rw [← Finset.smul_sum, Finset.sum_comm, ← Finset.smul_sum, smul_comm, Finset.smul_sum]

private lemma sum_mem_eq_sum_scaffoldIndicatorVec_smul {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (A : Finset ι) (v : ι → E) :
    ∑ i ∈ A, v i = ∑ i : ι, scaffoldIndicatorVec A i • v i := by
  have hcongr : ∑ i : ι, scaffoldIndicatorVec A i • v i =
      ∑ i ∈ Finset.univ, (if i ∈ A then v i else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i ∈ A <;> simp [scaffoldIndicatorVec_apply, hi]
  rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter]

private lemma uniformAvg_powersetCard_sum_mem {ι E : Type*} [Fintype ι]
    [Nonempty ι] [AddCommGroup E] [Module ℝ E] {s : ℕ} (hs_le : s ≤ Fintype.card ι) (v : ι → E) :
    let Ω_s := (Finset.univ : Finset ι).powersetCard s
    (Ω_s.card : ℝ)⁻¹ • ∑ A ∈ Ω_s, ∑ i ∈ A, v i =
      ((s : ℝ) / (Fintype.card ι : ℝ)) • ∑ i : ι, v i := by
  classical
  intro Ω_s
  calc (Ω_s.card : ℝ)⁻¹ • ∑ A ∈ Ω_s, ∑ i ∈ A, v i
      = (Ω_s.card : ℝ)⁻¹ • ∑ A ∈ Ω_s, ∑ i : ι, scaffoldIndicatorVec A i • v i := by
          congr 1
          exact Finset.sum_congr rfl fun A _ ↦ sum_mem_eq_sum_scaffoldIndicatorVec_smul A v
    _ = (Ω_s.card : ℝ)⁻¹ • ∑ i : ι, ∑ A ∈ Ω_s, scaffoldIndicatorVec A i • v i := by
          rw [Finset.sum_comm]
    _ = ∑ i : ι, ((Ω_s.card : ℝ)⁻¹ * ∑ A ∈ Ω_s, scaffoldIndicatorVec A i) • v i := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_smul, smul_smul]
    _ = ∑ i : ι, ((s : ℝ) / (Fintype.card ι : ℝ)) • v i :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [uniformAvg_scaffoldIndicatorVec hs_le i]
    _ = ((s : ℝ) / (Fintype.card ι : ℝ)) • ∑ i : ι, v i := by rw [← Finset.smul_sum]

/-- Sampled-worker partial-participation tracking expectation under the balanced-control invariant
`cSrv_r = (card ι)⁻¹ • ∑ i, cLoc_r i` (satisfied at all rounds under `γ_c = s / n` via
`IsScaffoldPlusSeq.cSrv_eq_mean_cLoc`; note that the general-`r` all-node identity stated for
`γ_c = 1, s < n` at `main_arXiv.tex:569` fails at `r = 1`, see
`errata_scaffold_partial_tracking_identity` in `Errata.lean`): for uniform size-`s` sampling
`A ∈ univ.powersetCard s`, the expectation of the sampled-worker tracking sum
`(card ι)⁻¹ • ∑ i ∈ A, τ⁻¹ • ∑ t < τ, y_A A t i` equals
`(s / card ι) • ((card ι)⁻¹ • ∑ i, τ⁻¹ • ∑ t < τ, g_r t i)`. -/
theorem uniformAvg_sampled_scaffoldY_eq {ι E : Type*} [Fintype ι] [Nonempty ι]
    [AddCommGroup E] [Module ℝ E] {τ s : ℕ} (hτ : 1 ≤ τ) (hs_le : s ≤ Fintype.card ι)
    {cSrv_r : E} {cLoc_r : ι → E}
    (hmean : cSrv_r = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, cLoc_r i)
    (g_r : ℕ → ι → E) (y_A : Finset ι → ℕ → ι → E)
    (hy : ∀ A ∈ (Finset.univ : Finset ι).powersetCard s,
      ∀ t < τ, ∀ i ∈ A, y_A A t i = cSrv_r + g_r t i - cLoc_r i) :
    let Ω_s := (Finset.univ : Finset ι).powersetCard s
    (Ω_s.card : ℝ)⁻¹ • ∑ A ∈ Ω_s,
        (Fintype.card ι : ℝ)⁻¹ • ∑ i ∈ A, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y_A A t i =
      ((s : ℝ) / (Fintype.card ι : ℝ)) •
        ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, g_r t i) := by
  classical
  intro Ω_s
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let v : ι → E := fun i ↦ (cSrv_r - cLoc_r i) + (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, g_r t i
  have hA_eq : ∀ A ∈ Ω_s,
      ∑ i ∈ A, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y_A A t i = ∑ i ∈ A, v i := by
    intro A hA
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsum : ∑ t ∈ Finset.range τ, y_A A t i =
        (∑ _t ∈ Finset.range τ, (cSrv_r - cLoc_r i)) + ∑ t ∈ Finset.range τ, g_r t i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hy A hA t (Finset.mem_range.mp ht) i hi]
      abel
    rw [hsum, smul_add, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hτ0, one_smul]
  have hctrl_zero : ∑ i : ι, (cSrv_r - cLoc_r i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      hmean, smul_smul, mul_inv_cancel₀ hn0, one_smul, sub_self]
  have hv_sum : ∑ i : ι, v i = ∑ i : ι, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, g_r t i := by
    dsimp only [v]
    rw [Finset.sum_add_distrib, hctrl_zero, zero_add]
  rw [Finset.sum_congr rfl fun A hA ↦ congrArg ((Fintype.card ι : ℝ)⁻¹ • ·) (hA_eq A hA),
    ← Finset.smul_sum, smul_comm, uniformAvg_powersetCard_sum_mem hs_le v, hv_sum, smul_comm]

/-- Initial-round (`r = 0`) all-worker partial-participation tracking expectation for
`Scaffold⁺`: when `cSrv A 0 = 0`, `cLoc A 0 = 0`, and unsampled workers start with `y A 0 i = 0`
for `i ∉ A`, the uniform expectation over `A ∈ univ.powersetCard s` of the all-node tracking sum
equals `(s / card ι) • ((card ι)⁻¹ • ∑ i, τ⁻¹ • ∑ t < τ, g t i)`. For `r ≥ 1` under `γ_c = 1` and
`s < n`, this all-node identity fails (`errata_scaffold_partial_tracking_identity`). -/
theorem uniformAvg_scaffoldPlus_round_zero_eq {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [AddCommGroup E] [Module ℝ E] {τ s : ℕ} (hτ : 1 ≤ τ)
    (hs_le : s ≤ Fintype.card ι) {γ_g γ_l γ_c : ℝ}
    {S : Finset ι → ℕ → Finset ι} {xSrv cSrv : Finset ι → ℕ → E}
    {xLoc cLoc y : Finset ι → ℕ → ι → E} (g : ℕ → ι → E)
    (hseq : ∀ A ∈ (Finset.univ : Finset ι).powersetCard s,
      IsScaffoldPlusSeq τ γ_g γ_l γ_c (S A) (xSrv A) (cSrv A) (xLoc A) (cLoc A) (y A) g)
    (hS0 : ∀ A ∈ (Finset.univ : Finset ι).powersetCard s, S A 0 = A)
    (hcSrv0 : ∀ A ∈ (Finset.univ : Finset ι).powersetCard s, cSrv A 0 = 0)
    (hcLoc0 : ∀ A ∈ (Finset.univ : Finset ι).powersetCard s, cLoc A 0 = 0)
    (hy0 : ∀ A ∈ (Finset.univ : Finset ι).powersetCard s, ∀ i, i ∉ A → y A 0 i = 0) :
    let Ω_s := (Finset.univ : Finset ι).powersetCard s
    (Ω_s.card : ℝ)⁻¹ • ∑ A ∈ Ω_s,
        (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y A t i =
      ((s : ℝ) / (Fintype.card ι : ℝ)) •
        ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, g t i) := by
  intro Ω_s
  have hall_eq : ∀ A ∈ Ω_s,
      ∑ i : ι, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y A t i =
        ∑ i ∈ A, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y A t i := by
    intro A hA
    symm
    refine Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ ?_
    have hiS : i ∉ S A 0 := by rwa [hS0 A hA]
    have huns := ((hseq A hA).unsampled_const hτ hiS).1
    have hzero : ∀ t ∈ Finset.range τ, y A t i = 0 := fun t ht ↦ by
      have hy_t := (huns t (Finset.mem_range.mp ht)).2.2
      simp only [zero_mul, zero_add] at hy_t
      exact hy_t.trans (hy0 A hA i hi)
    rw [Finset.sum_eq_zero hzero, smul_zero]
  rw [Finset.sum_congr rfl fun A hA ↦ congrArg ((Fintype.card ι : ℝ)⁻¹ • ·) (hall_eq A hA)]
  refine uniformAvg_sampled_scaffoldY_eq hτ hs_le (cSrv_r := (0 : E)) (cLoc_r := (0 : ι → E))
    (by simp) g y fun A hA t ht i hi ↦ ?_
  have hiS : i ∈ S A 0 := by rwa [hS0 A hA]
  obtain ⟨_, hcs_t, hcl_t⟩ := (hseq A hA).server_and_cLoc_const 0 ht
  have hy_t := ((hseq A hA).1 0 i hiS).2 t ht
  simp only [zero_mul, zero_add] at hcs_t hcl_t hy_t
  rw [hy_t, hcs_t, hcl_t i, hcSrv0 A hA, hcLoc0 A hA, Pi.zero_apply]

end SAGAControlAndFullParticipation

end ScaffoldConnections

end Papers.arxiv_2512_01732

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narutaka Ozawa, "Total sequences and the
   lower frame inequality", arXiv:2507.04899, https://arxiv.org/abs/2507.04899v2. Original
   paper copyright (c) 2025 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2507_04899.PerturbationExpansion

/-!
# Ozawa's Lower Frame Inequality and Infinite-Dimensional Witnesses (`arXiv:2507.04899`)

Proves Part 2 and the combined main theorem of Narutaka Ozawa,
*"Total sequences and the lower frame inequality"* (`arXiv:2507.04899`,
`lower_frame.tex`), using the strong-operator-topology rank-one
expansion from `Papers.arxiv_2507_04899.PerturbationExpansion`, the canonical `PaperLib`
carriers `InnerProductSpace.IsTotalFamily` and `InnerProductSpace.IsLowerSemiFrame`, and the
`H_∞` witness recalls from `PaperLib.Analysis.InnerProductSpace.TailSubspaceBasis`, together
with `ℕ`-indexed and complex specializations and infinite-dimensional `ℓ²` non-vacuity and
sharpness witnesses inside `namespace Papers.arxiv_2507_04899` under standard Lean axioms.

## Main declarations

- `exists_pos_lower_frame_inequality_of_rankOne_sum`, `exists_pos_lower_frame_inequality`:
  existence of strictly positive scalars `(λ_n)_{n ≥ 1}` such that `(λ_n^{1/2} v_n)_{n ≥ 1}`
  satisfies the lower frame inequality `IsLowerSemiFrame 𝕜 (fun n ↦ (√(lam n) : 𝕜) • v n) 1`.
- `exists_rankOne_sot_sum_and_lower_frame_inequality`: combined main theorem over `[RCLike 𝕜]`
  (with `ℂ`-specialization `exists_rankOne_sot_sum_and_lower_frame_inequality_complex` and
  `ℕ`-indexed form `exists_rankOne_sot_sum_and_lower_frame_inequality_nat`).
- Infinite-dimensional `lp (fun _ : ℕ+ ↦ ℂ) 2` witnesses:
  `shrinkingCoordSeq`, `isTotalFamily_shrinkingCoordSeq`,
  `not_isLowerSemiFrame_shrinkingCoordSeq`, `shrinkingCoordSeq_joint_main_theorem_witness`,
  `nontrivialTailInftySeq`, `isTotalFamily_nontrivialTailInftySeq`,
  `nontrivial_tailInfty_nontrivialTailInftySeq`,
  `nontrivial_orthogonal_tailInfty_nontrivialTailInftySeq`,
  `not_isLowerSemiFrame_nontrivialTailInftySeq`, and
  `nontrivialTailInftySeq_joint_main_theorem_witness`.

## Source correspondence

- `lower_frame.tex` (lines 71–85 and 111–135):
  - Main Theorem (lines 71–85):
    `exists_rankOne_sot_sum_and_lower_frame_inequality`,
    `exists_rankOne_sot_sum_and_lower_frame_inequality_complex`,
    `exists_rankOne_sot_sum_and_lower_frame_inequality_nat`.
  - Lower frame weights `λ_k` (lines 111–135):
    `exists_pos_lower_frame_inequality_of_rankOne_sum`, `exists_pos_lower_frame_inequality`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_04899

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal InnerProductSpace NNReal lp

/-! ### Lower frame inequality and main theorems -/

section MainTheorems

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma exists_finsupp_tail_coeff (v : ℕ+ → H) (n : ℕ+) {z : H}
    (hz : z ∈ Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℝ) / 2 ≤ (k : ℝ)})) :
    ∃ γ : ℕ+ →₀ 𝕜,
      (∀ k ∈ γ.support, (n : ℕ) ≤ 2 * (k : ℕ)) ∧
      (∑ k ∈ γ.support, γ k • v k) = z := by
  obtain ⟨γ, hγ_supp, hγ_eq⟩ := (Finsupp.mem_span_image_iff_linearCombination 𝕜).mp hz
  refine ⟨γ, fun k hk ↦ ?_, ?_⟩
  · have hmem : k ∈ {k : ℕ+ | (n : ℝ) / 2 ≤ (k : ℝ)} :=
      (Finsupp.mem_supported 𝕜 γ).mp hγ_supp hk
    exact (pnat_half_le_iff n k).mp hmem
  · simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hγ_eq

private lemma two_pow_ennreal_mul_rpow_mul_two_pow (n k : ℕ+) :
    (2 : ℝ≥0∞) ^ (n : ℕ) * ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2 + 1)) *
      (2 : ℝ≥0∞) ^ (k : ℕ) =
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2 + (k : ℝ) + 1)) := by
  have h2n : (2 : ℝ≥0∞) ^ (n : ℕ) = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ))) := by
    rw [Real.rpow_natCast, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have h2k : (2 : ℝ≥0∞) ^ (k : ℕ) = ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ))) := by
    rw [Real.rpow_natCast, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [h2n, h2k, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by norm_num) _))]
  congr 1
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  ring

omit [CompleteSpace H] in
/-- Lower frame inequality from any SOT rank-one expansion `id_H = ∑ w_n z_n^*` with
`z_n ∈ \mathrm{span}\{v_k : k ≥ n / 2\}`. -/
theorem exists_pos_lower_frame_inequality_of_rankOne_sum {v w z : ℕ+ → H}
    (hz_span : ∀ n : ℕ+, z n ∈ Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℝ) / 2 ≤ (k : ℝ)}))
    (hwz : ∀ x : H, HasSum (fun n : ℕ+ ↦ ⟪z n, x⟫_𝕜 • w n) x) :
    ∃ lam : ℕ+ → ℝ, (∀ n : ℕ+, 0 < lam n) ∧
      IsLowerSemiFrame 𝕜 (fun n : ℕ+ ↦ (√(lam n) : 𝕜) • v n) 1 := by
  let γ : ℕ+ → ℕ+ →₀ 𝕜 := fun n ↦ Classical.choose (exists_finsupp_tail_coeff v n (hz_span n))
  have hγ_supp : ∀ n k : ℕ+, k ∈ (γ n).support → (n : ℕ) ≤ 2 * (k : ℕ) := fun n k hk ↦
    (Classical.choose_spec (exists_finsupp_tail_coeff v n (hz_span n))).1 k hk
  have hγ_sum : ∀ n : ℕ+, (∑ k ∈ (γ n).support, γ n k • v k) = z n := fun n ↦
    (Classical.choose_spec (exists_finsupp_tail_coeff v n (hz_span n))).2
  let c : ℕ+ → ℕ+ → ℝ := fun n k ↦ (2 : ℝ) ^ ((n : ℝ) / 2 + (k : ℝ) + 1) * ‖w n‖ ^ 2 * ‖γ n k‖ ^ 2
  have hc_nn : ∀ n k : ℕ+, 0 ≤ c n k := fun _ _ ↦ by positivity
  let lamRaw : ℕ+ → ℝ := fun k ↦ ∑ n ∈ Finset.Iic (2 * k), c n k
  let lam : ℕ+ → ℝ := fun k ↦ lamRaw k + 1
  have hlamRaw_nn : ∀ k : ℕ+, 0 ≤ lamRaw k := fun k ↦ Finset.sum_nonneg fun n _ ↦ hc_nn n k
  have hlam_pos : ∀ k : ℕ+, 0 < lam k := fun k ↦ by
    dsimp [lam]
    linarith [hlamRaw_nn k]
  refine ⟨lam, hlam_pos, ?_⟩
  rw [isLowerSemiFrame_one_sqrt_smul_iff (fun k ↦ (hlam_pos k).le)]
  intro x
  have h1 : ‖x‖ₑ ^ 2 ≤ (∑' n : ℕ+, ‖w n‖ₑ * ‖⟪z n, x⟫_𝕜‖ₑ) ^ 2 := by
    have hnorm := ennreal_norm_le_tsum_enorm_of_hasSum (hwz x)
    have hterm : ∀ n : ℕ+, ‖⟪z n, x⟫_𝕜 • w n‖ₑ = ‖w n‖ₑ * ‖⟪z n, x⟫_𝕜‖ₑ := fun n ↦ by
      rw [eNorm_smul, mul_comm]
    simp_rw [hterm] at hnorm
    exact pow_left_mono 2 hnorm
  have h2 : (∑' n : ℕ+, ‖w n‖ₑ * ‖⟪z n, x⟫_𝕜‖ₑ) ^ 2 ≤
      ∑' n : ℕ+, (2 : ℝ≥0∞) ^ (n : ℕ) * ‖w n‖ₑ ^ 2 * ‖⟪z n, x⟫_𝕜‖ₑ ^ 2 := by
    have hcs := ennreal_tsum_sq_le_tsum_two_pow_mul_sq (fun n ↦ ‖w n‖ₑ * ‖⟪z n, x⟫_𝕜‖ₑ)
    refine hcs.trans_eq (tsum_congr fun n ↦ ?_)
    rw [mul_pow, mul_assoc]
  have hz_bound : ∀ n : ℕ+, ‖⟪z n, x⟫_𝕜‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2 + 1)) *
        ∑' k : ℕ+, (2 : ℝ≥0∞) ^ (k : ℕ) * ‖γ n k‖ₑ ^ 2 * ‖⟪v k, x⟫_𝕜‖ₑ ^ 2 := fun n ↦ by
    have hinner : ⟪z n, x⟫_𝕜 = ∑ k ∈ (γ n).support, starRingEnd 𝕜 (γ n k) * ⟪v k, x⟫_𝕜 := by
      rw [← hγ_sum n, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left]
    have hle_sum : ‖⟪z n, x⟫_𝕜‖ₑ ≤ ∑ k ∈ (γ n).support, ‖γ n k‖ₑ * ‖⟪v k, x⟫_𝕜‖ₑ := by
      rw [hinner]
      refine (eNorm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [eNorm_mul, RCLike.eNorm_conj]
    have hsq := (pow_left_mono 2 hle_sum).trans
      (ennreal_sum_tail_sq_le n (γ n).support (hγ_supp n)
        (fun k ↦ ‖γ n k‖ₑ * ‖⟪v k, x⟫_𝕜‖ₑ))
    refine hsq.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    calc ∑ k ∈ (γ n).support, (2 : ℝ≥0∞) ^ (k : ℕ) * (‖γ n k‖ₑ * ‖⟪v k, x⟫_𝕜‖ₑ) ^ 2
        = ∑ k ∈ (γ n).support, (2 : ℝ≥0∞) ^ (k : ℕ) * ‖γ n k‖ₑ ^ 2 * ‖⟪v k, x⟫_𝕜‖ₑ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_pow, mul_assoc]
      _ ≤ ∑' k : ℕ+, (2 : ℝ≥0∞) ^ (k : ℕ) * ‖γ n k‖ₑ ^ 2 * ‖⟪v k, x⟫_𝕜‖ₑ ^ 2 :=
            sum_le_tsum _
  have h3 : (∑' n : ℕ+, (2 : ℝ≥0∞) ^ (n : ℕ) * ‖w n‖ₑ ^ 2 * ‖⟪z n, x⟫_𝕜‖ₑ ^ 2) ≤
      ∑' n : ℕ+, ∑' k : ℕ+, ENNReal.ofReal (c n k) * ‖⟪v k, x⟫_𝕜‖ₑ ^ 2 := by
    refine tsum_le_tsum fun n ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hz_bound n)
      (bot_le : 0 ≤ (2 : ℝ≥0∞) ^ (n : ℕ) * ‖w n‖ₑ ^ 2)
    refine hmul.trans_eq ?_
    rw [← mul_assoc, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hcnk : ENNReal.ofReal (c n k) =
        (2 : ℝ≥0∞) ^ (n : ℕ) * ‖w n‖ₑ ^ 2 * ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2 + 1)) *
          ((2 : ℝ≥0∞) ^ (k : ℕ) * ‖γ n k‖ₑ ^ 2) := by
      dsimp [c]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ← ofReal_norm (w n), ← ofReal_norm (γ n k),
        ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ← two_pow_ennreal_mul_rpow_mul_two_pow n k]
      ring
    rw [hcnk]
    ring
  have h4 : (∑' n : ℕ+, ∑' k : ℕ+, ENNReal.ofReal (c n k) * ‖⟪v k, x⟫_𝕜‖ₑ ^ 2) =
      ∑' k : ℕ+, ENNReal.ofReal (lamRaw k) * ‖⟪v k, x⟫_𝕜‖ₑ ^ 2 := by
    rw [tsum_comm]
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.tsum_mul_right]
    congr 1
    have hzero : ∀ n : ℕ+, n ∉ Finset.Iic (2 * k) → ENNReal.ofReal (c n k) = 0 := fun n hn ↦ by
      rw [Finset.mem_Iic, not_le] at hn
      have hnot_supp : k ∉ (γ n).support := fun hmem ↦ by
        have hle := hγ_supp n k hmem
        have hlt : 2 * (k : ℕ) < (n : ℕ) := by
          change ((2 * k : ℕ+) : ℕ) < (n : ℕ) at hn
          simpa [PNat.mul_coe] using hn
        omega
      dsimp [c]
      rw [Finsupp.notMem_support_iff.mp hnot_supp]
      simp
    rw [tsum_eq_sum hzero, ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hc_nn n k]
  have h5 : (∑' k : ℕ+, ENNReal.ofReal (lamRaw k) * ‖⟪v k, x⟫_𝕜‖ₑ ^ 2) ≤
      ∑' k : ℕ+, ENNReal.ofReal (lam k) * ‖⟪v k, x⟫_𝕜‖ₑ ^ 2 := by
    refine tsum_le_tsum fun k ↦ ?_
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by dsimp [lam]; linarith)) bot_le
  exact ((h1.trans h2).trans h3).trans (h4.le.trans h5)

/-- **Ozawa's Theorem (Part 2, Lower Frame Inequality)**:
Every total sequence `(v_n)_{n ≥ 1}` in a Hilbert space `H` admits a sequence `(λ_n)_{n ≥ 1}` of
positive real numbers such that `(λ_n^{1/2} v_n)_{n ≥ 1}` satisfies the lower frame inequality
`‖x‖² ≤ ∑_{n=1}^∞ λ_n |⟪v_n, x⟫|²` for all `x : H` (with the right-hand side in `ℝ≥0∞`,
possibly `∞`). -/
theorem exists_pos_lower_frame_inequality {v : ℕ+ → H} (hv : IsTotalFamily 𝕜 v) :
    ∃ lam : ℕ+ → ℝ, (∀ n : ℕ+, 0 < lam n) ∧
      IsLowerSemiFrame 𝕜 (fun n : ℕ+ ↦ (√(lam n) : 𝕜) • v n) 1 :=
  exists_pos_lower_frame_inequality_of_rankOne_sum (approxSeq_mem_span v)
    (hasSum_inner_approxSeq_smul_dualFrameVec hv)

/-- **Ozawa's Main Theorem (`lower_frame.tex`, Theorem)**:
Let `(v_n)_{n=1}^∞` be a total sequence in a Hilbert space `H`. Then:
1. There exist sequences `(w_n)_{n=1}^∞` and `(z_n)_{n=1}^∞` in `H` with
   `z_n ∈ \mathrm{span}\{v_k : k ≥ n / 2\}` such that `id_H = ∑_{n=1}^∞ w_n z_n^*` in the
   strong operator topology.
2. In particular, there is a sequence `(λ_n)_{n=1}^∞` of positive numbers such that
   `(λ_n^{1/2} v_n)_{n=1}^∞` satisfies the lower frame inequality
   `‖x‖² ≤ ∑_{n=1}^∞ λ_n |⟪v_n, x⟫|²` for every `x ∈ H` (with the right-hand side possibly `∞`). -/
theorem exists_rankOne_sot_sum_and_lower_frame_inequality {v : ℕ+ → H} (hv : IsTotalFamily 𝕜 v) :
    (∃ w z : ℕ+ → H,
      (∀ n : ℕ+, z n ∈ Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℝ) / 2 ≤ (k : ℝ)})) ∧
      HasSum (fun n : ℕ+ ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
            (rankOne 𝕜 (w n) (z n)))
        (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
          (ContinuousLinearMap.id 𝕜 H)) ∧
      Tendsto (fun N : ℕ+ ↦ ∑ n ∈ Finset.Iic N,
          ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
            (rankOne 𝕜 (w n) (z n)))
        atTop
        (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
          (ContinuousLinearMap.id 𝕜 H)))) ∧
    (∃ lam : ℕ+ → ℝ, (∀ n : ℕ+, 0 < lam n) ∧
      IsLowerSemiFrame 𝕜 (fun n : ℕ+ ↦ (√(lam n) : 𝕜) • v n) 1) :=
  ⟨exists_rankOne_sot_sum_eq_id hv, exists_pos_lower_frame_inequality hv⟩

/-- Complex specialization of Ozawa's theorem matching the paper's `ℂ`-Hilbert-space setting. -/
theorem exists_rankOne_sot_sum_and_lower_frame_inequality_complex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {v : ℕ+ → E}
    (hv : IsTotalFamily ℂ v) :
    (∃ w z : ℕ+ → E,
      (∀ n : ℕ+, z n ∈ Submodule.span ℂ (v '' {k : ℕ+ | (n : ℝ) / 2 ≤ (k : ℝ)})) ∧
      HasSum (fun n : ℕ+ ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E
            (rankOne ℂ (w n) (z n)))
        (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E
          (ContinuousLinearMap.id ℂ E))) ∧
    (∃ lam : ℕ+ → ℝ, (∀ n : ℕ+, 0 < lam n) ∧
      ∀ x : E, ‖x‖ₑ ^ 2 ≤ ∑' n : ℕ+, ENNReal.ofReal (lam n) * ‖⟪v n, x⟫_ℂ‖ₑ ^ 2) := by
  obtain ⟨⟨w, z, hz_span, hz_sum, -⟩, lam, hpos, hlfi⟩ :=
    exists_rankOne_sot_sum_and_lower_frame_inequality hv
  exact ⟨⟨w, z, hz_span, hz_sum⟩, lam, hpos,
    (isLowerSemiFrame_one_sqrt_smul_iff fun n ↦ (hpos n).le).mp hlfi⟩

/-- Zero-indexed `ℕ` sequence formulation of Ozawa's lower frame inequality. -/
theorem exists_rankOne_sot_sum_and_lower_frame_inequality_nat {v : ℕ → H}
    (hv : IsTotalFamily 𝕜 v) :
    (∃ w z : ℕ → H,
      (∀ n : ℕ, z n ∈ Submodule.span 𝕜 (v '' {k : ℕ | n / 2 ≤ k})) ∧
      HasSum (fun n : ℕ ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
            (rankOne 𝕜 (w n) (z n)))
        (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
          (ContinuousLinearMap.id 𝕜 H))) ∧
    (∃ lam : ℕ → ℝ, (∀ n : ℕ, 0 < lam n) ∧
      ∀ x : H, ‖x‖ₑ ^ 2 ≤ ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖⟪v n, x⟫_𝕜‖ₑ ^ 2) := by
  let v' : ℕ+ → H := fun n ↦ v n.natPred
  have hv' : IsTotalFamily 𝕜 v' := by
    rw [isTotalFamily_iff] at hv ⊢
    have hrange : Set.range v' = Set.range v := by
      ext y
      simp only [Set.mem_range, v']
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨n.natPred, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨⟨k + 1, Nat.succ_pos k⟩, rfl⟩
    rwa [hrange]
  obtain ⟨⟨w', z', hz'_span, hz'_sum, -⟩, ⟨lam', hlam'_pos, hlfi'⟩⟩ :=
    exists_rankOne_sot_sum_and_lower_frame_inequality hv'
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun n ↦ n.natPred
      left_inv := fun k ↦ by simp
      right_inv := fun n ↦ PNat.eq (PNat.natPred_add_one n) }
  refine ⟨⟨fun n ↦ w' (e n), fun n ↦ z' (e n), fun n ↦ ?_, ?_⟩,
    ⟨fun n ↦ lam' (e n), fun n ↦ hlam'_pos (e n), fun x ↦ ?_⟩⟩
  · have hmem := hz'_span (e n)
    have himg : v' '' {k : ℕ+ | ((e n : ℕ+) : ℝ) / 2 ≤ (k : ℝ)} ⊆
        v '' {k : ℕ | n / 2 ≤ k} := by
      rintro y ⟨k, hk, rfl⟩
      refine ⟨k.natPred, ?_, rfl⟩
      have h1 : n + 1 ≤ 2 * (k : ℕ) := (pnat_half_le_iff (e n) k).mp hk
      have hk1 : k.natPred + 1 = (k : ℕ) := PNat.natPred_add_one k
      change n / 2 ≤ k.natPred
      omega
    exact Submodule.span_mono himg hmem
  · exact (e.hasSum_iff (f := fun m : ℕ+ ↦
      ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
        (rankOne 𝕜 (w' m) (z' m)))).mpr hz'_sum
  · have h := (isLowerSemiFrame_one_sqrt_smul_iff fun m ↦ (hlam'_pos m).le).mp hlfi' x
    exact h.trans_eq (e.tsum_eq (fun m : ℕ+ ↦ ENNReal.ofReal (lam' m) * ‖⟪v' m, x⟫_𝕜‖ₑ ^ 2)).symm

end MainTheorems

/-! ### Infinite-dimensional `ℓ²` non-vacuity and sharpness witnesses -/

section InfiniteDimWitnesses

private lemma not_le_inv_sq_of_one_div_lt {A : ℝ} (hA : 0 < A) {N : ℕ}
    (hN : 1 / A < (N : ℝ)) : ¬ A ≤ (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  intro hle
  have hm_ge : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hm_gt : 1 / A < ((N + 1 : ℕ) : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
  have h1 : 1 < A * ((N + 1 : ℕ) : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hA).mp hm_gt
  have hm_sq : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
    simpa [sq] using le_mul_of_one_le_right (by positivity) hm_ge
  have h2 : 1 < A * ((N + 1 : ℕ) : ℝ) ^ 2 :=
    lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hm_sq hA.le)
  have h3 := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ 2)
  rw [inv_mul_cancel₀ (by positivity)] at h3
  linarith

/-- Shrinking coordinate sequence `v_n = n⁻¹ e_n` in `lp (fun _ : ℕ+ ↦ ℂ) 2`. -/
def shrinkingCoordSeq (n : ℕ+) : lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  (((n : ℕ) : ℂ)⁻¹) • lp.single (2 : ℝ≥0∞) n (1 : ℂ)

/-- Definitional unfolding of `shrinkingCoordSeq`. -/
theorem shrinkingCoordSeq_def :
    shrinkingCoordSeq = fun n : ℕ+ ↦
      (((n : ℕ) : ℂ)⁻¹) • lp.single (2 : ℝ≥0∞) n (1 : ℂ) := by
  unfold shrinkingCoordSeq
  rfl

/-- Evaluation of `shrinkingCoordSeq` at index `n : ℕ+`. -/
@[simp]
theorem shrinkingCoordSeq_apply (n : ℕ+) :
    shrinkingCoordSeq n = (((n : ℕ) : ℂ)⁻¹) • lp.single (2 : ℝ≥0∞) n (1 : ℂ) := by
  unfold shrinkingCoordSeq
  rfl

/-- `shrinkingCoordSeq` is total in `lp (fun _ : ℕ+ ↦ ℂ) 2`. -/
theorem isTotalFamily_shrinkingCoordSeq :
    IsTotalFamily ℂ shrinkingCoordSeq := by
  rw [isTotalFamily_pnat_iff_orthogonal_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  ext k
  have hk_orth := (Submodule.mem_orthogonal _ _).mp hx (shrinkingCoordSeq k)
    (Submodule.subset_span (Set.mem_range_self k))
  rw [shrinkingCoordSeq_apply, inner_smul_left, map_inv₀, RCLike.conj_natCast,
    lp.inner_single_left] at hk_orth
  have hk_ne : (((k : ℕ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr k.pos.ne')
  have h1x : ⟪(1 : ℂ), x k⟫_ℂ = 0 := (mul_eq_zero.mp hk_orth).resolve_left hk_ne
  simpa using h1x

/-- Without positive rescaling, `shrinkingCoordSeq` fails the lower frame inequality for every
lower bound `A : ℝ`. -/
theorem not_isLowerSemiFrame_shrinkingCoordSeq (A : ℝ) :
    ¬ IsLowerSemiFrame ℂ shrinkingCoordSeq A := by
  intro h
  obtain ⟨hA, hle⟩ := isLowerSemiFrame_iff.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / A)
  let m : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
  let em : lp (fun _ : ℕ+ ↦ ℂ) 2 := lp.single (2 : ℝ≥0∞) m (1 : ℂ)
  have hle_m := hle em
  have hlhs : ENNReal.ofReal (A * ‖em‖ ^ 2) = ENNReal.ofReal A := by
    have hn : ‖em‖ = 1 := by simp [em, lp.norm_single]
    rw [hn, one_pow, mul_one]
  have hrhs : ∑' n : ℕ+, ENNReal.ofReal (‖⟪shrinkingCoordSeq n, em⟫_ℂ‖ ^ 2) =
      ENNReal.ofReal (((m : ℝ) ^ 2)⁻¹) := by
    have hterm : ∀ n : ℕ+, ENNReal.ofReal (‖⟪shrinkingCoordSeq n, em⟫_ℂ‖ ^ 2) =
        if n = m then ENNReal.ofReal (((m : ℝ) ^ 2)⁻¹) else 0 := fun n ↦ by
      rw [shrinkingCoordSeq_apply, inner_smul_left, map_inv₀, RCLike.conj_natCast,
        lp.inner_single_left]
      dsimp [em]
      rw [Pi.single_apply]
      split_ifs with hnm
      · subst hnm
        simp only [mul_one, map_one, norm_inv, RCLike.norm_natCast, inv_pow]
      · simp
    simp_rw [hterm, tsum_ite_eq]
  rw [hlhs, hrhs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle_m
  exact not_le_inv_sq_of_one_div_lt hA hN (by simpa [m] using hle_m)

/-- Joint non-vacuity witness: `shrinkingCoordSeq` satisfies all hypotheses of Ozawa's theorem
on the infinite-dimensional Hilbert space `lp (fun _ : ℕ+ ↦ ℂ) 2`. -/
theorem shrinkingCoordSeq_joint_main_theorem_witness :
    (∃ w z : ℕ+ → lp (fun _ : ℕ+ ↦ ℂ) 2,
      (∀ n : ℕ+, z n ∈ Submodule.span ℂ
        (shrinkingCoordSeq '' {k : ℕ+ | (n : ℝ) / 2 ≤ (k : ℝ)})) ∧
      HasSum (fun n : ℕ+ ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
            (lp (fun _ : ℕ+ ↦ ℂ) 2) (lp (fun _ : ℕ+ ↦ ℂ) 2)
            (rankOne ℂ (w n) (z n)))
        (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
          (lp (fun _ : ℕ+ ↦ ℂ) 2) (lp (fun _ : ℕ+ ↦ ℂ) 2)
          (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ+ ↦ ℂ) 2)))) ∧
    (∃ lam : ℕ+ → ℝ, (∀ n : ℕ+, 0 < lam n) ∧
      ∀ x : lp (fun _ : ℕ+ ↦ ℂ) 2,
        ‖x‖ₑ ^ 2 ≤ ∑' n : ℕ+, ENNReal.ofReal (lam n) * ‖⟪shrinkingCoordSeq n, x⟫_ℂ‖ₑ ^ 2) :=
  exists_rankOne_sot_sum_and_lower_frame_inequality_complex isTotalFamily_shrinkingCoordSeq

/-- A total sequence in `lp (fun _ : ℕ+ ↦ ℂ) 2` for which both `H_∞` and `H_∞ᗮ` are nontrivial:
even terms equal `e_1` repeatedly and odd terms `2m - 1` equal `m⁻¹ e_{m+1}`. -/
abbrev nontrivialTailInftySeq := InnerProductSpace.nontrivialTailInftySeq

/-- `nontrivialTailInftySeq` is total in `lp (fun _ : ℕ+ ↦ ℂ) 2`. -/
theorem isTotalFamily_nontrivialTailInftySeq :
    IsTotalFamily ℂ nontrivialTailInftySeq :=
  InnerProductSpace.isTotalFamily_nontrivialTailInftySeq

/-- `e_1` belongs to `tailInfty ℂ nontrivialTailInftySeq`, so `H_∞ ≠ ⊥`. -/
theorem nontrivial_tailInfty_nontrivialTailInftySeq :
    tailInfty ℂ nontrivialTailInftySeq ≠ ⊥ :=
  InnerProductSpace.nontrivial_tailInfty_nontrivialTailInftySeq

/-- `e_2` belongs to `(tailInfty ℂ nontrivialTailInftySeq)ᗮ`, so `H_∞ᗮ ≠ ⊥`. -/
theorem nontrivial_orthogonal_tailInfty_nontrivialTailInftySeq :
    (tailInfty ℂ nontrivialTailInftySeq)ᗮ ≠ ⊥ :=
  InnerProductSpace.nontrivial_orthogonal_tailInfty_nontrivialTailInftySeq

/-- Without positive rescaling, `nontrivialTailInftySeq` fails the lower frame inequality for
every lower bound `A : ℝ`. -/
theorem not_isLowerSemiFrame_nontrivialTailInftySeq (A : ℝ) :
    ¬ IsLowerSemiFrame ℂ nontrivialTailInftySeq A := by
  intro h
  obtain ⟨hA, hle⟩ := isLowerSemiFrame_iff.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / A)
  let m : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
  let k : ℕ+ := Nat.succPNat (m : ℕ)
  let ek : lp (fun _ : ℕ+ ↦ ℂ) 2 := lp.single (2 : ℝ≥0∞) k (1 : ℂ)
  have hk1 : k ≠ 1 := by
    intro heq
    have hval := congrArg PNat.val heq
    rw [Nat.succPNat_coe, PNat.val_ofNat] at hval
    have := m.pos
    omega
  let n₀ : ℕ+ := ⟨2 * (m : ℕ) - 1, by have := m.pos; omega⟩
  have hn₀_odd : ¬ Even (n₀ : ℕ) := by
    change ¬ Even (2 * (m : ℕ) - 1)
    rw [Nat.even_iff]
    have := m.pos
    omega
  have hn₀_div : ((n₀ : ℕ) + 1) / 2 = (m : ℕ) := by
    change (2 * (m : ℕ) - 1 + 1) / 2 = (m : ℕ)
    have := m.pos
    omega
  have hle_k := hle ek
  have hlhs : ENNReal.ofReal (A * ‖ek‖ ^ 2) = ENNReal.ofReal A := by
    have hn : ‖ek‖ = 1 := by simp [ek, lp.norm_single]
    rw [hn, one_pow, mul_one]
  have hrhs : ∑' n : ℕ+, ENNReal.ofReal (‖⟪nontrivialTailInftySeq n, ek⟫_ℂ‖ ^ 2) =
      ENNReal.ofReal (((m : ℝ) ^ 2)⁻¹) := by
    have hterm : ∀ n : ℕ+, ENNReal.ofReal (‖⟪nontrivialTailInftySeq n, ek⟫_ℂ‖ ^ 2) =
        if n = n₀ then ENNReal.ofReal (((m : ℝ) ^ 2)⁻¹) else 0 := fun n ↦ by
      dsimp only [nontrivialTailInftySeq]
      split_ifs with hn
      · subst hn
        rw [InnerProductSpace.nontrivialTailInftySeq_of_not_even hn₀_odd, hn₀_div,
          inner_smul_left, map_inv₀, RCLike.conj_natCast, lp.inner_single_left]
        dsimp [ek, k]
        rw [Pi.single_eq_same]
        simp only [mul_one, map_one, norm_inv, RCLike.norm_natCast, inv_pow]
      · by_cases hev : Even (n : ℕ)
        · obtain ⟨r, hr⟩ := hev
          have hr_pos : 0 < r := by have := n.pos; omega
          let r' : ℕ+ := ⟨r, hr_pos⟩
          have hn_eq : n = 2 * r' := by
            apply PNat.eq
            rw [PNat.mul_coe]
            change (n : ℕ) = 2 * r
            omega
          rw [hn_eq, InnerProductSpace.nontrivialTailInftySeq_two_mul, lp.inner_single_left]
          dsimp [ek]
          rw [Pi.single_eq_of_ne hk1.symm]
          simp
        · rw [InnerProductSpace.nontrivialTailInftySeq_of_not_even hev, inner_smul_left,
            lp.inner_single_left]
          have hne : Nat.succPNat (((n : ℕ) + 1) / 2) ≠ k := by
            intro heq
            have hval := congrArg PNat.val heq
            rw [Nat.succPNat_coe, Nat.succPNat_coe] at hval
            rw [Nat.even_iff] at hev
            apply hn
            apply PNat.eq
            change (n : ℕ) = 2 * (m : ℕ) - 1
            omega
          dsimp [ek]
          rw [Pi.single_eq_of_ne hne]
          simp
    simp_rw [hterm, tsum_ite_eq]
  rw [hlhs, hrhs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle_k
  exact not_le_inv_sq_of_one_div_lt hA hN (by simpa [m] using hle_k)

/-- Joint main-theorem witness on `nontrivialTailInftySeq` (with nontrivial `H_∞` and `H_∞ᗮ`). -/
theorem nontrivialTailInftySeq_joint_main_theorem_witness :
    (∃ w z : ℕ+ → lp (fun _ : ℕ+ ↦ ℂ) 2,
      (∀ n : ℕ+, z n ∈ Submodule.span ℂ
        (nontrivialTailInftySeq '' {k : ℕ+ | (n : ℝ) / 2 ≤ (k : ℝ)})) ∧
      HasSum (fun n : ℕ+ ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
            (lp (fun _ : ℕ+ ↦ ℂ) 2) (lp (fun _ : ℕ+ ↦ ℂ) 2)
            (rankOne ℂ (w n) (z n)))
        (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
          (lp (fun _ : ℕ+ ↦ ℂ) 2) (lp (fun _ : ℕ+ ↦ ℂ) 2)
          (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ+ ↦ ℂ) 2)))) ∧
    (∃ lam : ℕ+ → ℝ, (∀ n : ℕ+, 0 < lam n) ∧
      ∀ x : lp (fun _ : ℕ+ ↦ ℂ) 2,
        ‖x‖ₑ ^ 2 ≤ ∑' n : ℕ+, ENNReal.ofReal (lam n) * ‖⟪nontrivialTailInftySeq n, x⟫_ℂ‖ₑ ^ 2) :=
  exists_rankOne_sot_sum_and_lower_frame_inequality_complex isTotalFamily_nontrivialTailInftySeq

end InfiniteDimWitnesses

end Papers.arxiv_2507_04899

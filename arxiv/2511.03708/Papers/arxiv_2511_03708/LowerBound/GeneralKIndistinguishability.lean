module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.LowerBound.GeneralKSchedule

/-!
# General-`K` Coin-Model Indistinguishability

Extends the consecutive-mixture total-variation bound (`lemma_consecutive_family_tv_gen`) and the
bad-batch level existence lemma (`lemma_exist_i_gen`) to arbitrary compact margin knowledge sets
`K ⊆ [d / (2β), d / β] ∪ {∞}`, where `1 / 2 ≤ batchGamma d β α` holds automatically across `K`.

## Main declarations

- `Papers.arxiv_2511_03708.lemma_consecutive_family_tv_gen`
- `Papers.arxiv_2511_03708.lemma_exist_i_gen`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 6.2 (`Theorem 3`, lines 1899–1920): coin-model indistinguishability
  for `K ⊆ [d / (2β), d / β] ∪ {∞}` using `γ(α) ≥ 1 / 2`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Coin-model thresholds and prefix total-variation bounds for general `(u, α)` -/

section AdaptiveIndistinguishability

private lemma gen_inv_numCells_le {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin (M - 1))) {m : Fin M} (hm : 1 ≤ m.val) :
    ((genStripeLayout d M T hd hM β u).numCells m : ℝ)⁻¹ ≤
      2 * (M : ℝ) * (genStripeLayout d M T hd hM β u).cellWidth m ^ d := by
  let S_lay := genStripeLayout d M T hd hM β u
  change (S_lay.numCells m : ℝ)⁻¹ ≤ 2 * (M : ℝ) * S_lay.cellWidth m ^ d
  have hz_pos : (0 : ℝ) < S_lay.numCells m := Nat.cast_pos.mpr (S_lay.numCells_pos m)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hmul := S_lay.numCells_mul_cellWidth_pow m
  have hinv_w : S_lay.invWidth m = 2 * (M - 1) := by
    simp [S_lay, genStripeLayout_def, splitStripeSpec_invWidth, show m.val ≠ 0 by omega]
  rw [hinv_w] at hmul
  have hinv_le : (2 * (M : ℝ))⁻¹ ≤ ((2 * (M - 1) : ℕ) : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (Nat.cast_pos.mpr (by omega))).mpr
      (by exact_mod_cast (by omega : 2 * (M - 1) ≤ 2 * M))
  have hle : (2 * (M : ℝ))⁻¹ ≤ (S_lay.numCells m : ℝ) * S_lay.cellWidth m ^ d :=
    hinv_le.trans_eq hmul.symm
  rw [inv_le_iff_one_le_mul₀ hz_pos]
  calc (1 : ℝ) = (2 * (M : ℝ)) * (2 * (M : ℝ))⁻¹ := by field_simp [hM_pos.ne']
    _ ≤ (2 * (M : ℝ)) * ((S_lay.numCells m : ℝ) * S_lay.cellWidth m ^ d) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * (M : ℝ) * S_lay.cellWidth m ^ d * (S_lay.numCells m : ℝ) := by ring

private lemma gen_stripeDelta_sq_le {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hL : 0 < L_lip) (m : Fin M) :
    S_lay.stripeDelta β L_lip m ^ 2 ≤ (1 / 16 : ℝ) * S_lay.cellWidth m ^ (2 * β) := by
  have hw_pos := S_lay.cellWidth_pos m
  have hδ_pos := S_lay.stripeDelta_pos β hL m
  have hδ_le : S_lay.stripeDelta β L_lip m ≤ (1 / 4 : ℝ) * S_lay.cellWidth m ^ β := by
    rw [StripeLayout.stripeDelta_def]
    exact mul_le_mul_of_nonneg_right (bumpConst_le_quarter β L_lip)
      (Real.rpow_nonneg hw_pos.le _)
  calc S_lay.stripeDelta β L_lip m ^ 2
      ≤ ((1 / 4 : ℝ) * S_lay.cellWidth m ^ β) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le 2
    _ = (1 / 16 : ℝ) * S_lay.cellWidth m ^ (2 * β) := by
        rw [mul_pow, ← Real.rpow_natCast (S_lay.cellWidth m ^ β) 2, ← Real.rpow_mul hw_pos.le]
        norm_num [mul_comm]

private lemma genCoinSmall_le_one {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))}
    (hu : u ∈ uGrid M) (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K)
    (hgap : ∀ k : ℕ, k < M → optExp d M β K ≤ uExt M u (k + 1) - uExt M u k)
    (i : Fin M) (hi : i.val + 1 < M) :
    let S_lay := genStripeLayout d M T hd hM β u
    let m : Fin M := ⟨i.val + 1, hi⟩
    let n := genCut M T u i.val
    let z := S_lay.numCells m
    let δ := S_lay.stripeDelta β L_lip m
    4 * (n : ℝ) * δ ^ 2 / (z : ℝ) ≤ 1 := by
  intro S_lay m n z δ
  have hm1 : 1 ≤ m.val := by dsimp [m]; omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hw_pos := S_lay.cellWidth_pos m
  have hδ2_le := gen_stripeDelta_sq_le (β := β) S_lay hL m
  have hsqrt := sqrt_genCut_mul_cellWidth_pow_le hd hM hβ0 hu hψ_pos hψ_lt hHor m
  have hprod_le : (genCut M T u m.val : ℝ) * S_lay.cellWidth m ^ (2 * β + (d : ℝ)) ≤
      1 / (16 * (M : ℝ) ^ 2) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rw [Real.sq_sqrt (by positivity)] at hsq; exact hsq.trans_eq (by ring)
  have hn_le : (n : ℝ) ≤ genCut M T u m.val := by
    exact_mod_cast monotone_genCut hd hM hβ0 hu hψ_pos hψ_lt hHor hgap
      (show i.val ≤ m.val by dsimp [m]; omega)
  have hinv_z : (z : ℝ)⁻¹ ≤ 2 * (M : ℝ) * S_lay.cellWidth m ^ d :=
    gen_inv_numCells_le (T := T) hd hM β u hm1
  have hrpow_add : S_lay.cellWidth m ^ (2 * β) * S_lay.cellWidth m ^ d =
      S_lay.cellWidth m ^ (2 * β + (d : ℝ)) := by
    rw [← Real.rpow_natCast (S_lay.cellWidth m) d, ← Real.rpow_add hw_pos]
  calc 4 * (n : ℝ) * δ ^ 2 / (z : ℝ)
      = 4 * (n : ℝ) * δ ^ 2 * (z : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ 4 * (n : ℝ) * ((1 / 16 : ℝ) * S_lay.cellWidth m ^ (2 * β)) *
          (2 * (M : ℝ) * S_lay.cellWidth m ^ d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδ2_le (by positivity)) hinv_z
          (inv_nonneg.mpr (Nat.cast_nonneg _)) (by positivity)
    _ = ((M : ℝ) / 2) * ((n : ℝ) * S_lay.cellWidth m ^ (2 * β + (d : ℝ))) := by
        rw [← hrpow_add]; ring
    _ ≤ ((M : ℝ) / 2) * ((genCut M T u m.val : ℝ) * S_lay.cellWidth m ^ (2 * β + (d : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hn_le (Real.rpow_nonneg hw_pos.le _)) (by positivity)
    _ ≤ ((M : ℝ) / 2) * (1 / (16 * (M : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 1 / (32 * (M : ℝ)) := by field_simp [hM_pos.ne']; ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)

private lemma gen_coin_tail_rpow_bound {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K) {i : Fin M} (hi : i.val + 1 < M) {γ W c_M e : ℝ}
    (h12 : 1 / 2 ≤ (2 * β + (d : ℝ)) * e) (hcM : c_M - 5 * e ≤ -2) (hγe : γ + 1 / 2 ≤ e)
    (hW : W ^ ((2 * β + (d : ℝ)) * e) ≤
      (16 : ℝ) ^ (-((2 * β + (d : ℝ)) * e)) * (M : ℝ) ^ (-5 * e) *
        (T : ℝ) ^ (-uExt M u (i.val + 1) * e)) :
    √2 * (M : ℝ) ^ c_M * (T : ℝ) ^ uExt M u i.val * W ^ ((2 * β + (d : ℝ)) * e) ≤
      (1 / (2 * (M : ℝ) ^ 2)) *
        (T : ℝ) ^ (uExt M u i.val - uExt M u (i.val + 1) * (γ + 1 / 2)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hT_pos : (0 : ℝ) < T := by nlinarith
  have hT1 : (1 : ℝ) ≤ T := by nlinarith
  have h16_half : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have h16_le : (16 : ℝ) ^ (-((2 * β + (d : ℝ)) * e)) ≤ 1 / 4 := by
    rw [← h16_half]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hM_exp : (M : ℝ) ^ c_M * (M : ℝ) ^ (-5 * e) ≤ ((M : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_add hM_pos]
    calc (M : ℝ) ^ (c_M + -5 * e)
        ≤ (M : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      _ = ((M : ℝ) ^ 2)⁻¹ := by
          rw [Real.rpow_neg hM_pos.le, ← Real.rpow_natCast (M : ℝ) 2]; norm_num
  have hu_nn : 0 ≤ uExt M u (i.val + 1) := by
    simpa [uExt_zero] using uExt_mono_of_uGrid (by omega) hu (Nat.zero_le (i.val + 1)) hi.le
  have hT_exp : (T : ℝ) ^ uExt M u i.val * (T : ℝ) ^ (-uExt M u (i.val + 1) * e) ≤
      (T : ℝ) ^ (uExt M u i.val - uExt M u (i.val + 1) * (γ + 1 / 2)) := by
    rw [← Real.rpow_add hT_pos]; exact Real.rpow_le_rpow_of_exponent_le hT1 (by nlinarith)
  have hsq2_le : √2 * (1 / 4 : ℝ) ≤ 1 / 2 := by
    have hlt : √2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  calc √2 * (M : ℝ) ^ c_M * (T : ℝ) ^ uExt M u i.val * W ^ ((2 * β + (d : ℝ)) * e)
      ≤ √2 * (M : ℝ) ^ c_M * (T : ℝ) ^ uExt M u i.val *
          ((16 : ℝ) ^ (-((2 * β + (d : ℝ)) * e)) * (M : ℝ) ^ (-5 * e) *
            (T : ℝ) ^ (-uExt M u (i.val + 1) * e)) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (√2 * (16 : ℝ) ^ (-((2 * β + (d : ℝ)) * e))) * ((M : ℝ) ^ c_M * (M : ℝ) ^ (-5 * e)) *
          ((T : ℝ) ^ uExt M u i.val * (T : ℝ) ^ (-uExt M u (i.val + 1) * e)) := by ring
    _ ≤ (√2 * (1 / 4 : ℝ)) * ((M : ℝ) ^ 2)⁻¹ *
          (T : ℝ) ^ (uExt M u i.val - uExt M u (i.val + 1) * (γ + 1 / 2)) := by gcongr
    _ ≤ (1 / 2 : ℝ) * ((M : ℝ) ^ 2)⁻¹ *
          (T : ℝ) ^ (uExt M u i.val - uExt M u (i.val + 1) * (γ + 1 / 2)) := by gcongr
    _ = (1 / (2 * (M : ℝ) ^ 2)) *
          (T : ℝ) ^ (uExt M u i.val - uExt M u (i.val + 1) * (γ + 1 / 2)) := by ring

private lemma genCoinTV_le {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L_lip : ℝ} (hβ0 : 0 < β)
    (hL : 0 < L_lip) {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (α : Fin M → ℝ≥0∞) (hα_sub : ∀ m : Fin M, 1 ≤ m.val → α m ≤ ENNReal.ofReal ((d : ℝ) / β))
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K) (i : Fin M) (hi : i.val + 1 < M) :
    let S_lay := genStripeLayout d M T hd hM β u
    let m : Fin M := ⟨i.val + 1, hi⟩
    let n := genCut M T u i.val
    let z := S_lay.numCells m
    let s := genSubsetCard d M T β S_lay α m
    let δ := S_lay.stripeDelta β L_lip m
    4 * (n : ℝ) * (s : ℝ) * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ) ≤
      (1 / (2 * (M : ℝ) ^ 2)) *
        (T : ℝ) ^ (uExt M u i.val - uExt M u (i.val + 1) * (batchGamma d β (α m) + 1 / 2)) := by
  intro S_lay m n z s δ
  have hm1 : 1 ≤ m.val := by dsimp [m]; omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT_pos : (0 : ℝ) < T := by nlinarith
  rcases Nat.eq_zero_or_pos i.val with hi0 | _
  · simp only [n, hi0, genCut_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div]; positivity
  · have hw_pos := S_lay.cellWidth_pos m
    have hw_le1 := S_lay.cellWidth_le_one m
    have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (S_lay.numCells_pos m)
    have hδ2_le := gen_stripeDelta_sq_le (β := β) S_lay hL m
    have hinv_z32 : (z : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (2 * (M : ℝ)) ^ (3 / 2 : ℝ) * S_lay.cellWidth m ^ ((3 / 2 : ℝ) * (d : ℝ)) := by
      have h2 := Real.rpow_le_rpow (inv_nonneg.mpr hz_pos.le)
        (gen_inv_numCells_le (T := T) hd hM β u hm1) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rwa [Real.inv_rpow hz_pos.le, ← Real.rpow_neg hz_pos.le,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (S_lay.cellWidth m) d,
        ← Real.rpow_mul hw_pos.le, mul_comm (d : ℝ) (3 / 2 : ℝ)] at h2
    have hn_le := genCut_le_two_mul_rpow hd hM hβ0 hu hψ_pos hψ_lt hHor i.isLt
    have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    let a : ℝ := (α m).toReal; let γ : ℝ := batchGamma d β (α m)
    have hγ_mem := batchGamma_mem_gammaInterval hd hβ0 (hα_sub m hm1)
    have hγ_Ioo := gammaInterval_subset_Ioo hd hβ0 hγ_mem
    have hγ_le_gMax : γ ≤ gMax d β := by rw [gammaInterval_def] at hγ_mem; exact hγ_mem.2
    have hγ_exp : (2 * β + (d : ℝ)) * (γ + 1 / 2) = a * β + 2 * β + (d : ℝ) / 2 := by
      have hden_ne : (2 * β + (d : ℝ)) ≠ 0 := by positivity
      calc (2 * β + (d : ℝ)) * (γ + 1 / 2)
          = (2 * β + (d : ℝ)) * (β * (a + 1) / (2 * β + (d : ℝ))) +
              (2 * β + (d : ℝ)) / 2 := by dsimp only [γ]; rw [batchGamma_def]; ring
        _ = a * β + 2 * β + (d : ℝ) / 2 := by rw [mul_div_cancel₀ _ hden_ne]; ring
    let X : ℝ := (2 * (M : ℝ))⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - a * β)
    have hX_pos : 0 < X := mul_pos (inv_pos.mpr (by positivity))
      (Real.rpow_pos_of_pos (inv_pos.mpr hw_pos) _)
    have hs_eq : s = Nat.ceil X := genSubsetCard_eq_ceil hd hM hβ0 u α hm1
    by_cases hX1 : 1 ≤ X
    · have hs_le : (s : ℝ) ≤ (M : ℝ)⁻¹ * S_lay.cellWidth m ^ (a * β - (d : ℝ)) := by
        have hceil := Nat.ceil_lt_add_one hX_pos.le
        have h2X : (s : ℝ) ≤ 2 * X := by rw [hs_eq]; linarith
        refine h2X.trans_eq ?_; dsimp [X]
        rw [Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le, neg_sub]
        field_simp [hM_pos.ne']
      have hM_mul : (M : ℝ)⁻¹ * (M : ℝ) ^ (3 / 2 : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hM_pos]; congr 1; norm_num
      have hw_comb : S_lay.cellWidth m ^ (a * β - (d : ℝ)) * S_lay.cellWidth m ^ (2 * β) *
            S_lay.cellWidth m ^ ((3 / 2 : ℝ) * (d : ℝ)) =
          S_lay.cellWidth m ^ ((2 * β + (d : ℝ)) * (γ + 1 / 2)) := by
        rw [← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos, hγ_exp]; congr 1; ring
      have htarg := genCellWidth_rpow_neg_mul_le hd hM hβ0 (u := u) hψ_pos hψ_lt hHor hm1
        (show 0 ≤ γ + 1 / 2 by linarith [hγ_Ioo.1])
      calc 4 * (n : ℝ) * (s : ℝ) * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ)
          = 4 * (n : ℝ) * (s : ℝ) * δ ^ 2 * (z : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hz_pos.le]
        _ ≤ 4 * (2 * (T : ℝ) ^ uExt M u i.val) *
              ((M : ℝ)⁻¹ * S_lay.cellWidth m ^ (a * β - (d : ℝ))) *
              ((1 / 16 : ℝ) * S_lay.cellWidth m ^ (2 * β)) *
              ((2 * (M : ℝ)) ^ (3 / 2 : ℝ) * S_lay.cellWidth m ^ ((3 / 2 : ℝ) * (d : ℝ))) := by
            gcongr
        _ = √2 * (M : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ uExt M u i.val *
              S_lay.cellWidth m ^ ((2 * β + (d : ℝ)) * (γ + 1 / 2)) := by
            rw [← hw_comb, ← hM_mul, Real.mul_rpow (by norm_num) (Nat.cast_nonneg M), h232]; ring
        _ ≤ _ := gen_coin_tail_rpow_bound hd hM hβ0 hu hψ_pos hψ_lt hHor hi
              (by nlinarith [hγ_Ioo.1]) (by linarith [hγ_Ioo.1]) le_rfl htarg
    · push Not at hX1
      have hs1 : (s : ℝ) = 1 := by
        have hs_nat : s = 1 := le_antisymm
          (by rw [hs_eq]; exact Nat.ceil_le.mpr (by exact_mod_cast hX1.le))
          (one_le_genSubsetCard d M T β S_lay α m)
        rw [hs_nat, Nat.cast_one]
      let e : ℝ := max (γ + 1 / 2) (7 / 10)
      have he7 : 7 / 10 ≤ e := le_max_right _ _
      have he_bd : (2 * β + (d : ℝ)) * e ≤ 2 * β + (3 / 2 : ℝ) * (d : ℝ) := by
        have hden_pos : 0 < 2 * β + (d : ℝ) := by positivity
        rcases le_total (γ + 1 / 2) (7 / 10) with hmax | hmax
        · simp only [e, max_eq_right hmax]; linarith
        · simp only [e, max_eq_left hmax]
          have h1 : (2 * β + (d : ℝ)) * γ ≤ (d : ℝ) + β := by
            have hm' := mul_le_mul_of_nonneg_left hγ_le_gMax hden_pos.le
            rwa [gMax_def, mul_div_cancel₀ _ hden_pos.ne'] at hm'
          linarith
      have hw_step : S_lay.cellWidth m ^ (2 * β + (3 / 2 : ℝ) * (d : ℝ)) ≤
          S_lay.cellWidth m ^ ((2 * β + (d : ℝ)) * e) :=
        Real.rpow_le_rpow_of_exponent_ge hw_pos hw_le1 he_bd
      have hw_comb : S_lay.cellWidth m ^ (2 * β) * S_lay.cellWidth m ^ ((3 / 2 : ℝ) * (d : ℝ)) =
          S_lay.cellWidth m ^ (2 * β + (3 / 2 : ℝ) * (d : ℝ)) := (Real.rpow_add hw_pos _ _).symm
      have htarg := genCellWidth_rpow_neg_mul_le hd hM hβ0 (u := u) hψ_pos hψ_lt hHor hm1
        (by positivity : 0 ≤ e)
      calc 4 * (n : ℝ) * (s : ℝ) * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ)
          = 4 * (n : ℝ) * 1 * δ ^ 2 * (z : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [hs1, div_eq_mul_inv, ← Real.rpow_neg hz_pos.le]
        _ ≤ 4 * (2 * (T : ℝ) ^ uExt M u i.val) * 1 *
              ((1 / 16 : ℝ) * S_lay.cellWidth m ^ (2 * β)) *
              ((2 * (M : ℝ)) ^ (3 / 2 : ℝ) * S_lay.cellWidth m ^ ((3 / 2 : ℝ) * (d : ℝ))) := by
            gcongr
        _ = √2 * (M : ℝ) ^ (3 / 2 : ℝ) * (T : ℝ) ^ uExt M u i.val *
              S_lay.cellWidth m ^ (2 * β + (3 / 2 : ℝ) * (d : ℝ)) := by
            rw [← hw_comb, Real.mul_rpow (by norm_num) (Nat.cast_nonneg M), h232]; ring
        _ ≤ √2 * (M : ℝ) ^ (3 / 2 : ℝ) * (T : ℝ) ^ uExt M u i.val *
              S_lay.cellWidth m ^ ((2 * β + (d : ℝ)) * e) :=
            mul_le_mul_of_nonneg_left hw_step (by positivity)
        _ ≤ _ := gen_coin_tail_rpow_bound hd hM hβ0 hu hψ_pos hψ_lt hHor hi
              (by nlinarith) (by linarith) (le_max_left _ _) htarg

private lemma genCoinQuad_le {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L_lip : ℝ} (hβ0 : 0 < β)
    (hL : 0 < L_lip) {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (α : Fin M → ℝ≥0∞) (hα_sub : ∀ m : Fin M, 1 ≤ m.val → α m ≤ ENNReal.ofReal ((d : ℝ) / β))
    (hHalf : ∀ m : Fin M, 1 ≤ m.val → 1 / 2 ≤ batchGamma d β (α m))
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K) (i : Fin M) (hi : i.val + 1 < M) :
    let S_lay := genStripeLayout d M T hd hM β u
    let m : Fin M := ⟨i.val + 1, hi⟩
    let n := genCut M T u i.val
    let z := S_lay.numCells m
    let s := genSubsetCard d M T β S_lay α m
    let δ := S_lay.stripeDelta β L_lip m
    (n : ℝ) ^ 2 * (s : ℝ) ^ 2 * δ ^ 4 / (z : ℝ) ^ 3 ≤ 1 / 32 := by
  intro S_lay m n z s δ
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (S_lay.numCells_pos m)
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT1 : (1 : ℝ) ≤ T := by nlinarith
  let B : ℝ := 4 * (n : ℝ) * (s : ℝ) * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ)
  have hB0 : 0 ≤ B := by positivity
  have hB_le : B ≤ 1 / 8 := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | _
    · simp only [B, n, hi0, genCut_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div]; norm_num
    · have hexp_le :
          uExt M u i.val - uExt M u (i.val + 1) * (batchGamma d β (α m) + 1 / 2) ≤ 0 := by
        have hle := uExt_mono_of_uGrid (by omega) hu (Nat.le_succ i.val) hi.le
        have hu_nn : 0 ≤ uExt M u (i.val + 1) := by
          simpa [uExt_zero] using uExt_mono_of_uGrid (by omega) hu (Nat.zero_le (i.val + 1)) hi.le
        have h1 : 1 ≤ batchGamma d β (α m) + 1 / 2 := by
          have := hHalf m (by dsimp [m]; omega); linarith
        nlinarith
      have hT_le : (T : ℝ) ^ (uExt M u i.val -
          uExt M u (i.val + 1) * (batchGamma d β (α m) + 1 / 2)) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hT1 hexp_le).trans_eq (Real.rpow_zero _)
      have hM_inv : 1 / (2 * (M : ℝ) ^ 2) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have htv := genCoinTV_le hd hM hβ0 hL hu α hα_sub hψ_pos hψ_lt hHor i hi
      calc B ≤ (1 / (2 * (M : ℝ) ^ 2)) * 1 :=
            htv.trans (mul_le_mul_of_nonneg_left hT_le (by positivity))
        _ ≤ 1 / 8 := by linarith
  have hz32 : ((z : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (z : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((z : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hz_pos.le]; norm_num
  have hLHS : (n : ℝ) ^ 2 * (s : ℝ) ^ 2 * δ ^ 4 / (z : ℝ) ^ 3 = B ^ 2 / 16 := by
    dsimp [B]; rw [div_pow, hz32]; ring
  rw [hLHS]; linarith [pow_le_pow_left₀ hB0 hB_le 2]

/-- Consecutive prefix-sample TV bound for a general `(u, α)` schedule. -/
theorem lemma_consecutive_family_tv_gen {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))}
    (hu : u ∈ uGrid M) (α : Fin M → ℝ≥0∞)
    (hα_sub : ∀ m : Fin M, 1 ≤ m.val → α m ≤ ENNReal.ofReal ((d : ℝ) / β))
    (hHalf : ∀ m : Fin M, 1 ≤ m.val → 1 / 2 ≤ batchGamma d β (α m))
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K)
    (hgap : ∀ k : ℕ, k < M → optExp d M β K ≤ uExt M u (k + 1) - uExt M u k)
    (i : Fin M) (hi : i.val + 1 < M) :
    let S_lay := genStripeLayout d M T hd hM β u
    let s := genSubsetCard d M T β S_lay α
    let n := genCut M T u i.val
    probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s i T n)
        (mixPrefixSampleLaw S_lay hβ0 hL s ⟨i.val + 1, hi⟩ T n) ≤
      (1 / (2 * (M : ℝ) ^ 2)) *
        (T : ℝ) ^ (uExt M u i.val -
          uExt M u (i.val + 1) * (batchGamma d β (α ⟨i.val + 1, hi⟩) + 1 / 2)) := by
  intro S_lay s n
  let m : Fin M := ⟨i.val + 1, hi⟩
  have h1 := probTvDist_mixPrefixSampleLaw_succ_le_coin S_lay hβ0 hL s
    (genSubsetCard_le_numCells d M T β S_lay α) i hi T n
  have h2 := probTvDist_coinNullLaw_coinAltLaw_le (S_lay.numCells_pos m)
    (genSubsetCard_le_numCells d M T β S_lay α m) n
    (S_lay.stripeDelta_pos β hL m).le
    (lt_of_le_of_lt (S_lay.stripeDelta_le_quarter hβ0.le L_lip m) (by norm_num))
    (genCoinSmall_le_one hd hM hβ0 hL hu hψ_pos hψ_lt hHor hgap i hi)
    (genCoinQuad_le hd hM hβ0 hL hu α hα_sub hHalf hψ_pos hψ_lt hHor i hi)
  have h3 := genCoinTV_le hd hM hβ0 hL hu α hα_sub hψ_pos hψ_lt hHor i hi
  exact h1.trans (h2.trans h3)

/-- Existence of a bad-batch level `iStar` under the adaptive `1 / 2 ≤ batchGamma` regime. -/
theorem lemma_exist_i_gen {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L_lip : ℝ} (hβ0 : 0 < β)
    (hL : 0 < L_lip) {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (α : Fin M → ℝ≥0∞) (hα_sub : ∀ m : Fin M, 1 ≤ m.val → α m ≤ ENNReal.ofReal ((d : ℝ) / β))
    (hHalf : ∀ m : Fin M, 1 ≤ m.val → 1 / 2 ≤ batchGamma d β (α m))
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K)
    (hgap : ∀ k : ℕ, k < M → optExp d M β K ≤ uExt M u (k + 1) - uExt M u k)
    (pol : BatchedPolicy d M T) :
    let S_lay := genStripeLayout d M T hd hM β u
    let s := genSubsetCard d M T β S_lay α
    ∃ iStar : Fin M,
      1 / (2 * (M : ℝ)) ≤
        (mixFullLaw S_lay hβ0 hL s iStar T).real
          {p | badBatchEvent (genCut M T u) iStar (runPolicy pol p.1 p.2).1} := by
  intro S_lay s
  let cut := genCut M T u
  let hs := genSubsetCard_le_numCells d M T β S_lay α
  have hMT : M ≤ T := M_le_T_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT1 : (1 : ℝ) ≤ T := by nlinarith
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hmono : Monotone cut := monotone_genCut hd hM hβ0 hu hψ_pos hψ_lt hHor hgap
  have hcutM : cut M = T := genCut_M (by omega) u
  let last : Fin M := ⟨M - 1, by omega⟩
  have hprob_pfx : ∀ k n, IsProbabilityMeasure (mixPrefixSampleLaw S_lay hβ0 hL s k T n) :=
    fun k n ↦ isProbabilityMeasure_mixPrefixSampleLaw S_lay hβ0 hL s hs k T n
  have hstep_bd (j : Fin M) (hj : j.val + 1 < M) (n : ℕ) (hn : n ≤ cut j.val) :
      probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s j T n)
          (mixPrefixSampleLaw S_lay hβ0 hL s ⟨j.val + 1, hj⟩ T n) ≤
        1 / (2 * (M : ℝ) ^ 2) := by
    have hm := probTvDist_mixPrefixSampleLaw_mono S_lay hβ0 hL s j ⟨j.val + 1, hj⟩ T hn
    have htv := lemma_consecutive_family_tv_gen hd hM hβ0 hL hu α hα_sub hHalf hψ_pos hψ_lt hHor
      hgap j hj
    have hexp_le : uExt M u j.val -
        uExt M u (j.val + 1) * (batchGamma d β (α ⟨j.val + 1, hj⟩) + 1 / 2) ≤ 0 := by
      have hu_le := uExt_mono_of_uGrid (by omega) hu (Nat.le_succ j.val) hj.le
      have hu_nn : 0 ≤ uExt M u (j.val + 1) := by
        simpa [uExt_zero] using uExt_mono_of_uGrid (by omega) hu (Nat.zero_le (j.val + 1)) hj.le
      have h1 : 1 ≤ batchGamma d β (α ⟨j.val + 1, hj⟩) + 1 / 2 := by
        have := hHalf ⟨j.val + 1, hj⟩ (by simp); linarith
      nlinarith
    have hT_le : (T : ℝ) ^ (uExt M u j.val -
        uExt M u (j.val + 1) * (batchGamma d β (α ⟨j.val + 1, hj⟩) + 1 / 2)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hT1 hexp_le).trans_eq (Real.rpow_zero _)
    calc probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s j T n)
          (mixPrefixSampleLaw S_lay hβ0 hL s ⟨j.val + 1, hj⟩ T n)
        ≤ probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s j T (cut j.val))
            (mixPrefixSampleLaw S_lay hβ0 hL s ⟨j.val + 1, hj⟩ T (cut j.val)) := hm
      _ ≤ (1 / (2 * (M : ℝ) ^ 2)) * 1 :=
            htv.trans (mul_le_mul_of_nonneg_left hT_le (by positivity))
      _ = 1 / (2 * (M : ℝ) ^ 2) := mul_one _
  have htelesc (r : ℕ) : ∀ (k m : Fin M), k.val + r = m.val →
      probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s k T (cut k.val))
          (mixPrefixSampleLaw S_lay hβ0 hL s m T (cut k.val)) ≤
        (r : ℝ) / (2 * (M : ℝ) ^ 2) := by
    induction r with
    | zero =>
      intro k m hkm; have heq : k = m := Fin.ext (by omega); subst heq; simp
    | succ r ih =>
      intro k m hkm
      let k' : Fin M := ⟨k.val + r, by omega⟩
      have hk' : k'.val + 1 < M := by dsimp [k']; omega
      have hkm' : (⟨k'.val + 1, hk'⟩ : Fin M) = m := Fin.ext (by dsimp [k']; omega)
      have h1 := ih k k' rfl
      have h2 := hstep_bd k' hk' (cut k.val) (hmono (by dsimp [k']; omega))
      rw [hkm'] at h2
      have := hprob_pfx k' (cut k.val)
      have htri := probTvDist_triangle
        (mixPrefixSampleLaw S_lay hβ0 hL s k T (cut k.val))
        (mixPrefixSampleLaw S_lay hβ0 hL s k' T (cut k.val))
        (mixPrefixSampleLaw S_lay hβ0 hL s m T (cut k.val))
      calc probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s k T (cut k.val))
            (mixPrefixSampleLaw S_lay hβ0 hL s m T (cut k.val))
          ≤ (r : ℝ) / (2 * (M : ℝ) ^ 2) + 1 / (2 * (M : ℝ) ^ 2) := htri.trans (add_le_add h1 h2)
        _ = ((r + 1 : ℕ) : ℝ) / (2 * (M : ℝ) ^ 2) := by push_cast; ring
  have hdiff (k : Fin M) :
      (mixFullLaw S_lay hβ0 hL s last T).real {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} ≤
        (mixFullLaw S_lay hβ0 hL s k T).real {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} +
          1 / (2 * (M : ℝ)) := by
    rw [mixFullLaw_real_badBatchEvent_eq hMT S_lay hβ0 hL s hs pol hmono hcutM last k,
      mixFullLaw_real_badBatchEvent_eq hMT S_lay hβ0 hL s hs pol hmono hcutM k k]
    let n := cut k.val
    let A₀ : Set (PolicySeed T × (Fin n → (Fin d → ℝ) × ℝ × ℝ)) :=
      {q | badBatchEvent cut k (runPolicy pol q.1 (extendPrefix n q.2)).1}
    have hA₀ : MeasurableSet A₀ := (measurableSet_badBatchEvent_grid cut k).preimage
      (measurable_fst.comp ((measurable_runPolicy pol).comp
        (measurable_fst.prodMk ((measurable_extendPrefix n).comp measurable_snd))))
    have := hprob_pfx k n; have := hprob_pfx last n
    have habs := abs_measureReal_sub_le_probTvDist
      (mixPrefixSampleLaw S_lay hβ0 hL s last T n) (mixPrefixSampleLaw S_lay hβ0 hL s k T n) hA₀
    rw [probTvDist_comm] at habs
    have htv_le : probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s k T n)
        (mixPrefixSampleLaw S_lay hβ0 hL s last T n) ≤ 1 / (2 * (M : ℝ)) := by
      have htel := htelesc (M - 1 - k.val) k last (by dsimp [last]; omega)
      have hnat : ((M - 1 - k.val : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : M - 1 - k.val ≤ M)
      calc probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s k T n)
            (mixPrefixSampleLaw S_lay hβ0 hL s last T n)
          ≤ ((M - 1 - k.val : ℕ) : ℝ) / (2 * (M : ℝ) ^ 2) := htel
        _ ≤ (M : ℝ) / (2 * (M : ℝ) ^ 2) := div_le_div_of_nonneg_right hnat (by positivity)
        _ = 1 / (2 * (M : ℝ)) := by field_simp [hM_pos.ne']
    linarith [(abs_le.mp habs).2]
  by_contra hnone; push Not at hnone
  have hsum_last : ∑ k : Fin M, (mixFullLaw S_lay hβ0 hL s last T).real
      {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} = 1 := by
    have := isProbabilityMeasure_mixFullLaw S_lay hβ0 hL s hs last T
    exact sum_measureReal_badBatchEvent_eq_one (by omega) pol hcutM.le _
  have hlt_each (k : Fin M) :
      (mixFullLaw S_lay hβ0 hL s last T).real {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} <
        1 / (M : ℝ) := by
    have hk := hnone k; have hd_k := hdiff k
    have hhalf : 1 / (2 * (M : ℝ)) + 1 / (2 * (M : ℝ)) = 1 / (M : ℝ) := by
      field_simp [hM_pos.ne']; ring
    linarith
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hlt_each k
  have hsum_rhs : ∑ _k : Fin M, (1 / (M : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hM_pos.ne'
  linarith

end AdaptiveIndistinguishability

end Papers.arxiv_2511_03708

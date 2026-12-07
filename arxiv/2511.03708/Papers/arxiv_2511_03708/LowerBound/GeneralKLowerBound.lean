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

public import Papers.arxiv_2511_03708.LowerBound.GeneralKIndistinguishability

/-!
# General-`K` Regret-Inflation Lower Bounds (`Theorem 3`, `Theorem 4`)

Establishes the stripe-mass lower bounds, general bad-batch lower-bound bridge (`gen_lower_core`),
and the two general-`K` regret-inflation lower bounds:
- `thm_general_K_fixed_lower`: for any nonempty compact `K ⊆ [0, d / β] ∪ {∞}` and every
  fixed-grid policy `pol`.
- `thm_general_K_adaptive_lower`: for any nonempty compact `K ⊆ [d / (2β), d / β] ∪ {∞}` and
  every adaptive policy `pol`.

## Main declarations

- `Papers.arxiv_2511_03708.thm_general_K_fixed_lower`
- `Papers.arxiv_2511_03708.thm_general_K_adaptive_lower`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 6.2 (`Theorem 3`, lines 1899–1920): adaptive-policy lower bound.
- Section 6.2 (`Theorem 4`, lines 1923–1940): fixed-grid lower bound.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Stripe-mass lower bounds and main general-`K` lower-bound theorems -/

section GeneralKLowerBounds

private lemma gen_stripe_lower_zero {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L : ℝ} (hβ0 : 0 < β)
    (hL : 0 < L) {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (α : Fin M → ℝ≥0∞) (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K)
    (hu1_eq : uExt M u 1 = optExp d M β K + oracleExponent d M β (α ⟨0, by omega⟩))
    (hgap0 : optExp d M β K ≤ uExt M u 1 - uExt M u 0) {iStar : Fin M} (hi0 : iStar.val = 0) :
    let S_lay := genStripeLayout d M T hd hM β u
    let s := genSubsetCard d M T β S_lay α
    let cut := genCut M T u
    let c_num : ℝ := (1 / 4 : ℝ) * bumpConst β L * (32 : ℝ) ^ (-(2 * β + (d : ℝ)))
    c_num * (M : ℝ) ^ (-6 : ℝ) * (T : ℝ) ^ (optExp d M β K + oracleExponent d M β (α iStar)) ≤
      S_lay.stripeDelta β L iStar * ((cut (iStar.val + 1) - cut iStar.val : ℕ) : ℝ) *
        (s iStar : ℝ) * S_lay.cellWidth iStar ^ d := by
  intro S_lay s cut c_num
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hT_pos : (0 : ℝ) < T := by nlinarith
  have hi_eq : iStar = ⟨0, by omega⟩ := Fin.ext hi0
  rw [hi_eq]
  have hcut_lb : (1 / 2 : ℝ) * (T : ℝ) ^ (optExp d M β K + oracleExponent d M β (α ⟨0, by omega⟩)) ≤
      ((cut ((⟨0, by omega⟩ : Fin M).val + 1) - cut (⟨0, by omega⟩ : Fin M).val : ℕ) : ℝ) := by
    have h0 := half_rpow_le_genCut_sub hd hM hβ0 hu hψ_pos hψ_lt hHor (k := 0) (by omega) hgap0
    rw [zero_add, hu1_eq, genCut_zero, Nat.sub_zero] at h0
    dsimp only [cut]; rw [zero_add, genCut_zero, Nat.sub_zero]; exact h0
  have hw0 : S_lay.cellWidth ⟨0, by omega⟩ = 1 / 2 := by
    rw [StripeLayout.cellWidth_def]
    simp [S_lay, genStripeLayout_def, splitStripeSpec_invWidth, splitStripeSpec_subdiv]
  have hs_mul : (s ⟨0, by omega⟩ : ℝ) * S_lay.cellWidth ⟨0, by omega⟩ ^ d = 1 / 2 := by
    rw [show s ⟨0, by omega⟩ = S_lay.numCells ⟨0, by omega⟩ by simp [s, genSubsetCard_def],
      S_lay.numCells_mul_cellWidth_pow ⟨0, by omega⟩]
    simp [S_lay, genStripeLayout_def, splitStripeSpec_invWidth]
  have hdel0 : S_lay.stripeDelta β L ⟨0, by omega⟩ = bumpConst β L * (2 : ℝ) ^ (-β) := by
    rw [StripeLayout.stripeDelta_def, hw0, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  have hbump_nn := (bumpConst_pos β hL).le
  have h32_le : (32 : ℝ) ^ (-(2 * β + (d : ℝ))) ≤ (2 : ℝ) ^ (-β) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
        (Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)))
  have hc_le : c_num * (M : ℝ) ^ (-6 : ℝ) ≤ (1 / 4 : ℝ) * bumpConst β L * (2 : ℝ) ^ (-β) := by
    have hM6 : (M : ℝ) ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
    dsimp [c_num]
    calc (1 / 4 : ℝ) * bumpConst β L * (32 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-6 : ℝ)
        ≤ (1 / 4 : ℝ) * bumpConst β L * (2 : ℝ) ^ (-β) * 1 := by gcongr
      _ = _ := mul_one _
  calc c_num * (M : ℝ) ^ (-6 : ℝ) *
        (T : ℝ) ^ (optExp d M β K + oracleExponent d M β (α ⟨0, by omega⟩))
      ≤ ((1 / 4 : ℝ) * bumpConst β L * (2 : ℝ) ^ (-β)) *
          (T : ℝ) ^ (optExp d M β K + oracleExponent d M β (α ⟨0, by omega⟩)) :=
        mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hT_pos.le _)
    _ = (bumpConst β L * (2 : ℝ) ^ (-β)) *
          ((1 / 2 : ℝ) * (T : ℝ) ^ (optExp d M β K + oracleExponent d M β (α ⟨0, by omega⟩))) *
          (1 / 2 : ℝ) := by ring
    _ ≤ S_lay.stripeDelta β L ⟨0, by omega⟩ *
          ((cut ((⟨0, by omega⟩ : Fin M).val + 1) - cut (⟨0, by omega⟩ : Fin M).val : ℕ) : ℝ) *
          ((s ⟨0, by omega⟩ : ℝ) * S_lay.cellWidth ⟨0, by omega⟩ ^ d) := by
        rw [hdel0, hs_mul]; gcongr
    _ = _ := by ring

private lemma gen_stripe_lower_pos {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L : ℝ} (hβ0 : 0 < β)
    (hL : 0 < L) {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (α : Fin M → ℝ≥0∞) (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K) (hgap0 : optExp d M β K ≤ uExt M u 1 - uExt M u 0)
    {iStar : Fin M} (hi1 : 1 ≤ iStar.val)
    (hgap_i : optExp d M β K ≤ uExt M u (iStar.val + 1) - uExt M u iStar.val)
    (hγ_mem : batchGamma d β (α iStar) ∈ gammaInterval d β)
    (hrec : uExt M u (iStar.val + 1) - batchGamma d β (α iStar) * uExt M u iStar.val =
      optExp d M β K + oracleExponent d M β (α iStar)) :
    let S_lay := genStripeLayout d M T hd hM β u
    let s := genSubsetCard d M T β S_lay α
    let cut := genCut M T u
    let c_num : ℝ := (1 / 4 : ℝ) * bumpConst β L * (32 : ℝ) ^ (-(2 * β + (d : ℝ)))
    c_num * (M : ℝ) ^ (-6 : ℝ) * (T : ℝ) ^ (optExp d M β K + oracleExponent d M β (α iStar)) ≤
      S_lay.stripeDelta β L iStar * ((cut (iStar.val + 1) - cut iStar.val : ℕ) : ℝ) *
        (s iStar : ℝ) * S_lay.cellWidth iStar ^ d := by
  intro S_lay s cut c_num
  have hD_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hT_pos : (0 : ℝ) < T := by nlinarith
  let γ := batchGamma d β (α iStar)
  obtain ⟨hγ_pos, hγ_lt1⟩ := gammaInterval_subset_Ioo hd hβ0 hγ_mem
  have hexp_eq : optExp d M β K + oracleExponent d M β (α iStar) =
      uExt M u (iStar.val + 1) - γ * uExt M u iStar.val := hrec.symm
  have hcut_lb : (1 / 2 : ℝ) * (T : ℝ) ^ uExt M u (iStar.val + 1) ≤
      ((cut (iStar.val + 1) - cut iStar.val : ℕ) : ℝ) :=
    half_rpow_le_genCut_sub hd hM hβ0 hu hψ_pos hψ_lt hHor iStar.isLt hgap_i
  have hw_pos := S_lay.cellWidth_pos iStar
  have hs_lb : (2 * (M : ℝ))⁻¹ *
        (S_lay.cellWidth iStar)⁻¹ ^ ((d : ℝ) - (α iStar).toReal * β) ≤ (s iStar : ℝ) := by
    dsimp [s, S_lay]; rw [genSubsetCard_eq_ceil hd hM hβ0 u α hi1]; exact Nat.le_ceil _
  have hw_exp : S_lay.cellWidth iStar ^ β *
        (S_lay.cellWidth iStar)⁻¹ ^ ((d : ℝ) - (α iStar).toReal * β) * S_lay.cellWidth iStar ^ d =
      S_lay.cellWidth iStar ^ (γ * (2 * β + (d : ℝ))) := by
    rw [Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le, ← Real.rpow_natCast _ d,
      ← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]
    congr 1; dsimp [γ]; rw [batchGamma_def]; field_simp [hD_pos.ne']; ring
  have hA_pos : 0 < genTargetInvWidth d M T β u iStar := by rw [genTargetInvWidth_def]; positivity
  have hw_lb : (2 * genTargetInvWidth d M T β u iStar)⁻¹ ≤ S_lay.cellWidth iStar := by
    rw [← inv_inv (S_lay.cellWidth iStar)]
    exact inv_anti₀ (inv_pos.mpr hw_pos)
      (invCellWidth_le_two_mul_genTargetInvWidth hd hM hβ0 hu hψ_pos hψ_lt hHor hgap0 hi1)
  have hTu_pos : 0 < (T : ℝ) ^ uExt M u iStar.val := Real.rpow_pos_of_pos hT_pos _
  have hpow_lb : (32 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) *
        (T : ℝ) ^ (-(γ * uExt M u iStar.val)) ≤
      S_lay.cellWidth iStar ^ (γ * (2 * β + (d : ℝ))) := by
    have hpow := Real.rpow_le_rpow (by positivity) hw_lb (by positivity : 0 ≤ γ * (2 * β + (d : ℝ)))
    have h2A : 2 * genTargetInvWidth d M T β u iStar =
        32 * ((M : ℝ) ^ 5 * (T : ℝ) ^ uExt M u iStar.val) ^ (1 / (2 * β + (d : ℝ))) := by
      rw [genTargetInvWidth_def]; ring
    rw [h2A, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
      show (1 / (2 * β + (d : ℝ))) * -(γ * (2 * β + (d : ℝ))) = -γ by field_simp [hD_pos.ne'],
      Real.mul_rpow (by positivity) hTu_pos.le, ← Real.rpow_natCast (M : ℝ) 5,
      ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hT_pos.le, ← mul_assoc] at hpow
    have h32_le : (32 : ℝ) ^ (-(2 * β + (d : ℝ))) ≤ (32 : ℝ) ^ (-(γ * (2 * β + (d : ℝ)))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hM5_le : (M : ℝ) ^ (-5 : ℝ) ≤ (M : ℝ) ^ ((5 : ℕ) * -γ) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by push_cast; nlinarith)
    calc (32 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) *
          (T : ℝ) ^ (-(γ * uExt M u iStar.val))
        = (32 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) *
            (T : ℝ) ^ (uExt M u iStar.val * -γ) := by congr 2; ring
      _ ≤ (32 : ℝ) ^ (-(γ * (2 * β + (d : ℝ)))) * (M : ℝ) ^ ((5 : ℕ) * -γ) *
            (T : ℝ) ^ (uExt M u iStar.val * -γ) := by gcongr
      _ ≤ _ := hpow
  have hbump_nn := (bumpConst_pos β hL).le
  calc c_num * (M : ℝ) ^ (-6 : ℝ) * (T : ℝ) ^ (optExp d M β K + oracleExponent d M β (α iStar))
      = bumpConst β L * ((1 / 2 : ℝ) * (T : ℝ) ^ uExt M u (iStar.val + 1)) * (2 * (M : ℝ))⁻¹ *
          ((32 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) *
            (T : ℝ) ^ (-(γ * uExt M u iStar.val))) := by
        dsimp [c_num]
        rw [show (-6 : ℝ) = -1 + -5 by norm_num, Real.rpow_add hM_pos, Real.rpow_neg_one,
          hexp_eq, sub_eq_add_neg, Real.rpow_add hT_pos]; ring
    _ ≤ bumpConst β L * ((1 / 2 : ℝ) * (T : ℝ) ^ uExt M u (iStar.val + 1)) * (2 * (M : ℝ))⁻¹ *
          S_lay.cellWidth iStar ^ (γ * (2 * β + (d : ℝ))) := by gcongr
    _ = (bumpConst β L * S_lay.cellWidth iStar ^ β) *
          ((1 / 2 : ℝ) * (T : ℝ) ^ uExt M u (iStar.val + 1)) *
          ((2 * (M : ℝ))⁻¹ * (S_lay.cellWidth iStar)⁻¹ ^ ((d : ℝ) - (α iStar).toReal * β)) *
          S_lay.cellWidth iStar ^ d := by rw [← hw_exp]; ring
    _ ≤ S_lay.stripeDelta β L iStar * ((cut (iStar.val + 1) - cut iStar.val : ℕ) : ℝ) *
          (s iStar : ℝ) * S_lay.cellWidth iStar ^ d := by rw [S_lay.stripeDelta_def]; gcongr

private lemma gen_lower_core {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) (hMT : M ≤ T) (hT2 : 2 ≤ T)
    {β L cLow cHigh δ₀ D₀ c₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) (hc₂_pos : 0 < c₂)
    (horacle_all : ∀ α ∈ marginKnowledgeSet d β,
      oracleRegret d M T β L cLow cHigh δ₀ D₀ α ≤
        c₂ * (M : ℝ) * Real.log T * (T : ℝ) ^ oracleExponent d M β α)
    {K : Set ℝ≥0∞} (hK_nontriv : ∃ α₁ ∈ K, ∃ α₂ ∈ K, α₁ ≠ α₂)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ marginKnowledgeSet d β)
    (hHor : GenHorizonCond d M T β K) (pol : BatchedPolicy d M T)
    (hbad_ex : ∀ (u : EuclideanSpace ℝ (Fin (M - 1))) (α : Fin M → ℝ≥0∞),
      u ∈ uGridInterior M → (∀ m, α m ∈ K) →
      (∀ m : Fin M, 1 ≤ m.val → α m ≤ ENNReal.ofReal ((d : ℝ) / β)) →
      (∀ k : ℕ, k < M → optExp d M β K ≤ uExt M u (k + 1) - uExt M u k) →
      ∃ iStar : Fin M, 1 / (2 * (M : ℝ)) ≤
        (mixFullLaw (genStripeLayout d M T hd hM β u) hβ0 hL
          (genSubsetCard d M T β (genStripeLayout d M T hd hM β u) α) iStar T).real
          {p | badBatchEvent (genCut M T u) iStar (runPolicy pol p.1 p.2).1}) :
    let c_num : ℝ := (1 / 4 : ℝ) * bumpConst β L * (32 : ℝ) ^ (-(2 * β + (d : ℝ)))
    (c_num / (8 * c₂)) * (M : ℝ) ^ (-8 : ℝ) * (Real.log T)⁻¹ * (T : ℝ) ^ optExp d M β K ≤
      regretInflation d M T β L cLow cHigh δ₀ D₀ K pol := by
  intro c_num
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  rcases hK_nontriv with ⟨α₁, hα₁, α₂, hα₂, hne12⟩
  obtain ⟨u, hu, hmin, _⟩ := exists_isMinOn_psiObj hd hM1 hβ0 ⟨α₁, hα₁⟩ hK_comp hK_sub
  obtain ⟨hu_int, _⟩ := isMinOn_psiObj_mem_uGridInterior hd hM hβ0 ⟨α₁, hα₁, α₂, hα₂, hne12⟩
    hK_comp hK_sub hu hmin
  obtain ⟨α, hαK, hα_anti, hα_le, _, hα_act⟩ := exists_active_margin_seq_of_isMinOn hd hM hβ0
    ⟨α₁, hα₁, α₂, hα₂, hne12⟩ hK_comp hK_sub hu hmin
  have hψ_pos : 0 < optExp d M β K :=
    optExp_pos_of_nontrivial hd hM hβ0 ⟨α₁, hα₁, α₂, hα₂, hne12⟩ hK_comp hK_sub
  obtain ⟨hψ_lt, hu1_eq, hpos_eq, hgap⟩ := active_seq_gap_bounds hd hM hβ0 hK_sub hu_int hαK
    hα_le fun i ↦ (hα_act i).2
  obtain ⟨iStar, hbad⟩ := hbad_ex u α hu_int hαK hα_le hgap
  let S_lay := genStripeLayout d M T hd hM β u
  let s := genSubsetCard d M T β S_lay α
  let cut := genCut M T u
  have hα_sub : ∀ m : Fin M, 1 ≤ m.val → α m ≠ ⊤ ∧ (α m).toReal ≤ (d : ℝ) / β := fun m hm ↦ by
    have hle := hα_le m hm
    exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle, by
      simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (d : ℝ) / β)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle⟩
  have hbdd : HasBoundedDensity S_lay.hardCovariateLaw cLow cHigh := by
    dsimp only [S_lay]; rw [genStripeLayout_def]
    exact hasBoundedDensity_splitStripeSpec hd hM (genSubdiv d M T β u)
      (one_le_genSubdiv d M T β u) hcLow_pos hcLow hcHigh
  have hgap0 : δ₀ < S_lay.stripeDelta β L ⟨0, by omega⟩ := by
    rw [StripeLayout.stripeDelta_def, StripeLayout.cellWidth_def]
    simpa [S_lay, genStripeLayout_def, splitStripeSpec_invWidth, splitStripeSpec_subdiv,
      one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] using hδ₀_gap
  have hw_geom : ∀ m₁ m₂ : Fin M, 1 ≤ m₁.val → m₁.val < m₂.val →
      2 * S_lay.cellWidth m₂ ≤ S_lay.cellWidth m₁ := fun m₁ m₂ hm₁ hlt ↦ by
    rw [StripeLayout.cellWidth_def, StripeLayout.cellWidth_def]
    simp only [S_lay, genStripeLayout_def, splitStripeSpec_invWidth, splitStripeSpec_subdiv,
      show m₁.val ≠ 0 by omega, show m₂.val ≠ 0 by omega, ↓reduceIte]
    have hpos (m : Fin M) : (0 : ℝ) < (2 * (M - 1) * genSubdiv d M T β u m : ℕ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by omega) (one_le_genSubdiv d M T β u m))
    have hmul_nat : 2 * (2 * (M - 1) * genSubdiv d M T β u m₁) ≤
        2 * (M - 1) * genSubdiv d M T β u m₂ := by
      have h2 := two_mul_genSubdiv_le hd hM hβ0 hu hψ_pos hψ_lt hHor hgap m₁ m₂ hm₁ hlt
      nlinarith
    have hmul_real : (2 : ℝ) * (2 * (M - 1) * genSubdiv d M T β u m₁ : ℕ) ≤
        (2 * (M - 1) * genSubdiv d M T β u m₂ : ℕ) := by exact_mod_cast hmul_nat
    rw [show 2 * ((2 * (M - 1) * genSubdiv d M T β u m₂ : ℕ) : ℝ)⁻¹ =
        (((2 * (M - 1) * genSubdiv d M T β u m₂ : ℕ) : ℝ) / 2)⁻¹ by field_simp,
      inv_le_inv₀ (div_pos (hpos m₂) (by norm_num)) (hpos m₁)]
    linarith
  have hstripe : c_num * (M : ℝ) ^ (-6 : ℝ) *
        (T : ℝ) ^ (optExp d M β K + oracleExponent d M β (α iStar)) ≤
      S_lay.stripeDelta β L iStar * ((cut (iStar.val + 1) - cut iStar.val : ℕ) : ℝ) *
        (s iStar : ℝ) * S_lay.cellWidth iStar ^ d := by
    rcases Nat.eq_zero_or_pos iStar.val with hi0 | hi1
    · exact gen_stripe_lower_zero hd hM hβ0 hL hu α hψ_pos hψ_lt hHor hu1_eq
        (hgap 0 (by omega)) hi0
    · obtain ⟨_, hg_mem, hrec⟩ := hpos_eq iStar hi1
      exact gen_stripe_lower_pos hd hM hβ0 hL hu α hψ_pos hψ_lt hHor (hgap 0 (by omega))
        hi1 (hgap iStar.val iStar.isLt) hg_mem hrec
  have hlow := lower_of_mixFullLaw_badBatch hd hM hMT hT2 hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀
    hD₀ K pol S_lay s cut iStar α (hαK iStar) (fun _ _ _ hle ↦ hα_anti hle) hα_sub hbdd hgap0
    hw_geom (genSubsetCard_le_numCells d M T β S_lay α)
    (fun m hm ↦ genSubsetCard_le_formula hM β S_lay α hm)
    (genCut_zero M T u) (genCut_M hM1 u) (monotone_genCut hd hM hβ0 hu hψ_pos hψ_lt hHor hgap)
    (by positivity : 0 < 1 / (2 * (M : ℝ))) hbad
    ((sqrt_genCut_mul_cellWidth_pow_le hd hM hβ0 hu hψ_pos hψ_lt hHor iStar).trans_eq (by ring))
    hc₂_pos (horacle_all (α iStar) (hK_sub (hαK iStar))) hstripe
  have hconst_eq : (1 / (2 * (M : ℝ)) * c_num / (4 * c₂)) * (M : ℝ) ^ (-6 - 1 : ℝ) =
      c_num / (8 * c₂) * (M : ℝ) ^ (-8 : ℝ) := by
    rw [show (-8 : ℝ) = -1 + (-6 - 1) by norm_num, Real.rpow_add hM_pos, Real.rpow_neg_one]; ring
  rwa [hconst_eq] at hlow

/-- **General-`K` fixed-grid regret-inflation lower bound**:
for every nonempty compact `K ⊆ [0, d / β] ∪ {∞}`, `2 ≤ M ≤ T`, and every fixed-grid policy `pol`,
`c₁ M^{-8} (log T)^{-1} T^{optExp d M β K} ≤ regretInflation ... K pol`, with `c₁ > 0`
independent of `M, T, K, pol`. -/
theorem thm_general_K_fixed_lower {d : ℕ} (hd : 1 ≤ d) {β L cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (M T : ℕ) (K : Set ℝ≥0∞) (pol : BatchedPolicy d M T),
        2 ≤ M → M ≤ T → 2 ≤ T →
        K.Nonempty → IsCompact K → K ⊆ marginKnowledgeSet d β → pol.IsFixedGrid →
        c₁ * (M : ℝ) ^ (-8 : ℝ) * (Real.log T)⁻¹ * (T : ℝ) ^ optExp d M β K ≤
          regretInflation d M T β L cLow cHigh δ₀ D₀ K pol := by
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (bumpConst_pos β hL) _)) hD₀
  obtain ⟨c₀, hc₀_pos, hsmall⟩ := small_T_or_singleton_lower_bound hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hD₀_pos
  obtain ⟨_, c₂, _, hc₂_pos, horacle_all⟩ := proposition_oracle_rate hd hβ0 hβ1 hL hcLow_pos
    hcLow hcHigh hδ₀ hδ₀_gap hD₀
  let c_num : ℝ := (1 / 4 : ℝ) * bumpConst β L * (32 : ℝ) ^ (-(2 * β + (d : ℝ)))
  have hc_num_pos : 0 < c_num := by have := bumpConst_pos β hL; positivity
  refine ⟨min c₀ (c_num / (8 * c₂)), lt_min hc₀_pos (by positivity),
    fun M T K pol hM hMT hT2 hK_ne hK_comp hK_sub hfix ↦ ?_⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM8_nn : 0 ≤ (M : ℝ) ^ (-8 : ℝ) := Real.rpow_nonneg hM_pos.le _
  have hlogT_nn : 0 ≤ (Real.log T)⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T)))
  have hTψ_nn : 0 ≤ (T : ℝ) ^ optExp d M β K := Real.rpow_nonneg (Nat.cast_nonneg T) _
  by_cases hnt : ∃ α₁ ∈ K, ∃ α₂ ∈ K, α₁ ≠ α₂
  · by_cases hHor : GenHorizonCond d M T β K
    · have hlow := gen_lower_core hd hM hMT hT2 hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hδ₀_gap
        hD₀ hc₂_pos (fun α hα ↦ (horacle_all M T α hM hMT hT2 hα).2) hnt hK_comp hK_sub hHor
        pol fun u α _ _ _ _ ↦ lemma_exist_i_fixed_grid hM (genStripeLayout d M T hd hM β u)
          hβ0 hL (genSubsetCard d M T β (genStripeLayout d M T hd hM β u) α)
          (genSubsetCard_le_numCells d M T β _ α) (genCut_M (by omega) u) pol hfix
      exact le_trans (by gcongr; exact min_le_right _ _) hlow
    · rw [genHorizonCond_def, not_le] at hHor
      exact le_trans (by gcongr; exact min_le_left _ _)
        (hsmall M T K pol hM hMT hT2 hK_ne hK_comp hK_sub (Or.inr hHor))
  · exact le_trans (by gcongr; exact min_le_left _ _)
      (hsmall M T K pol hM hMT hT2 hK_ne hK_comp hK_sub (Or.inl hnt))

/-- **General-`K` adaptive regret-inflation lower bound**:
for every nonempty compact `K ⊆ [d / (2β), d / β] ∪ {∞}`, `2 ≤ M ≤ T`, and every adaptive policy
`pol`, `c₁ M^{-8} (log T)^{-1} T^{optExp d M β K} ≤ regretInflation ... K pol`, with `c₁ > 0`
independent of `M, T, K, pol`. -/
theorem thm_general_K_adaptive_lower {d : ℕ} (hd : 1 ≤ d) {β L cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (M T : ℕ) (K : Set ℝ≥0∞) (pol : BatchedPolicy d M T),
        2 ≤ M → M ≤ T → 2 ≤ T →
        K.Nonempty → IsCompact K →
        K ⊆ Set.Icc (ENNReal.ofReal ((d : ℝ) / (2 * β))) (ENNReal.ofReal ((d : ℝ) / β)) ∪ {⊤} →
        c₁ * (M : ℝ) ^ (-8 : ℝ) * (Real.log T)⁻¹ * (T : ℝ) ^ optExp d M β K ≤
          regretInflation d M T β L cLow cHigh δ₀ D₀ K pol := by
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (bumpConst_pos β hL) _)) hD₀
  obtain ⟨c₀, hc₀_pos, hsmall⟩ := small_T_or_singleton_lower_bound hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hD₀_pos
  obtain ⟨_, c₂, _, hc₂_pos, horacle_all⟩ := proposition_oracle_rate hd hβ0 hβ1 hL hcLow_pos
    hcLow hcHigh hδ₀ hδ₀_gap hD₀
  let c_num : ℝ := (1 / 4 : ℝ) * bumpConst β L * (32 : ℝ) ^ (-(2 * β + (d : ℝ)))
  have hc_num_pos : 0 < c_num := by have := bumpConst_pos β hL; positivity
  refine ⟨min c₀ (c_num / (8 * c₂)), lt_min hc₀_pos (by positivity),
    fun M T K pol hM hMT hT2 hK_ne hK_comp hK_hi ↦ ?_⟩
  have hK_sub : K ⊆ marginKnowledgeSet d β := fun α hα ↦ by
    rw [marginKnowledgeSet_def]
    rcases hK_hi hα with ⟨_, hhi⟩ | htop
    · exact Or.inl ⟨zero_le, hhi⟩
    · exact Or.inr htop
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM8_nn : 0 ≤ (M : ℝ) ^ (-8 : ℝ) := Real.rpow_nonneg hM_pos.le _
  have hlogT_nn : 0 ≤ (Real.log T)⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T)))
  have hTψ_nn : 0 ≤ (T : ℝ) ^ optExp d M β K := Real.rpow_nonneg (Nat.cast_nonneg T) _
  by_cases hnt : ∃ α₁ ∈ K, ∃ α₂ ∈ K, α₁ ≠ α₂
  · by_cases hHor : GenHorizonCond d M T β K
    · have hhalf_mem : ∀ {γ : ℝ≥0∞}, γ ∈ K → γ ≤ ENNReal.ofReal ((d : ℝ) / β) →
          1 / 2 ≤ batchGamma d β γ := fun {γ} hγ hle ↦ by
        have hne : γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
        have hlo : ENNReal.ofReal ((d : ℝ) / (2 * β)) ≤ γ := by
          rcases hK_hi hγ with ⟨hlo, _⟩ | htop
          · exact hlo
          · exact absurd (Set.mem_singleton_iff.mp htop) hne
        have htoR : (d : ℝ) / (2 * β) ≤ γ.toReal := by
          have := ENNReal.toReal_mono hne hlo
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        have hden_pos : 0 < 2 * β + (d : ℝ) := by positivity
        rw [batchGamma_def, le_div_iff₀ hden_pos]
        have hmul : (d : ℝ) / 2 ≤ β * γ.toReal := by
          calc (d : ℝ) / 2 = β * ((d : ℝ) / (2 * β)) := by field_simp [hβ0.ne']
            _ ≤ β * γ.toReal := mul_le_mul_of_nonneg_left htoR hβ0.le
        linarith
      have hψ_pos : 0 < optExp d M β K := optExp_pos_of_nontrivial hd hM hβ0 hnt hK_comp hK_sub
      have hlow := gen_lower_core hd hM hMT hT2 hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hδ₀_gap
        hD₀ hc₂_pos (fun α hα ↦ (horacle_all M T α hM hMT hT2 hα).2) hnt hK_comp hK_sub hHor
        pol fun u α hu_int hαK hα_le hgap ↦ by
          have hu := uGridInterior_subset_uGrid M hu_int
          have hψ_lt : optExp d M β K < 1 := by
            have := ((mem_uGridInterior_iff.mp hu_int).2 ⟨0, by omega⟩).2
            rw [← uExt_one hM] at this
            linarith [hgap 0 (by omega), show uExt M u 0 = 0 from uExt_zero M u]
          exact lemma_exist_i_gen hd hM hβ0 hL hu α hα_le
            (fun m hm ↦ hhalf_mem (hαK m) (hα_le m hm)) hψ_pos hψ_lt hHor hgap pol
      exact le_trans (by gcongr; exact min_le_right _ _) hlow
    · rw [genHorizonCond_def, not_le] at hHor
      exact le_trans (by gcongr; exact min_le_left _ _)
        (hsmall M T K pol hM hMT hT2 hK_ne hK_comp hK_sub (Or.inr hHor))
  · exact le_trans (by gcongr; exact min_le_left _ _)
      (hsmall M T K pol hM hMT hT2 hK_ne hK_comp hK_sub (Or.inl hnt))

end GeneralKLowerBounds

end Papers.arxiv_2511_03708

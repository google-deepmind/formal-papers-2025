module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Yuehaw Khoo, Lexing
   Ying, "Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State",
   arXiv:2512.03333 (v2), https://arxiv.org/abs/2512.03333. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03333.BlockMergedTT
public import Papers.arxiv_2512_03333.LocalPerturbation
public import Papers.arxiv_2512_03333.TTPerturbation

/-!
# Global Perturbation Bound and Sample Complexity for Sketch Tomography

Formalizes the global relative Frobenius accuracy bound, the informal sample-complexity
guarantee, and a joint `n = 2` non-vacuity witness
(`arXiv:2512.03333v2`, `sn-article.tex` §2 L184–187 and §4.4 L942–1027).

## Main declarations

* `global_perturbation_prob`, `global_perturbation_prob_of_sq_lt`,
  `global_perturbation_prob_of_rank_eq`.
* `informal_global_sample_complexity`, `informal_global_sample_complexity_total`.
* `exists_global_perturbation_witness`.

## Source correspondence

* `\label{prop:global-perturbation}` and `\label{eqn: total bound}` (L950–966, L1006–1021) ->
  `global_perturbation_prob`, `global_perturbation_prob_of_sq_lt`,
  `global_perturbation_prob_of_rank_eq`.
* `\label{prop: informal global sample complexity}` (L184–187, L1020) ->
  `informal_global_sample_complexity`, `informal_global_sample_complexity_total`.
-/

public section

namespace Papers.arxiv_2512_03333

open Matrix Complex MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Global perturbation theorems (`prop:global-perturbation`, `prop: informal ...`) -/

section GlobalPerturbation

private lemma one_le_ttCoreCondConst_of_density {a b L n : ℕ} (hL : 1 ≤ L)
    (hn_eq : a * L + b * (L + 1) = n) (hd : 1 ≤ a + b)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    {r : Fin (n + 1) → ℕ} [∀ c, NeZero (r c)] (hTT : HasRealTTCoeff ρ r)
    (hfull : ∀ j : Fin (a + b),
      Function.Injective (corePhysMat ((mergedTT hn_eq hTT.G).cores j)).mulVec) :
    1 ≤ ttCoreCondConst (mergedTT hn_eq hTT.G) ∧ 0 < ‖ρ‖ := by
  let F := mergedTT hn_eq hTT.G
  have : ∀ c : Fin (a + b + 1), NeZero (mergedRank r hn_eq c) := fun c ↦
    ⟨by rw [mergedRank_apply]; exact NeZero.ne _⟩
  have hr0 : mergedRank r hn_eq 0 = 1 := (mergedRank_zero r hn_eq).trans hTT.hr0
  have hrd : mergedRank r hn_eq (Fin.last (a + b)) = 1 :=
    (mergedRank_last r hn_eq).trans hTT.hrn
  have hfrob_eq : ttFrobNorm F.eval = ‖ρ‖ := by
    rw [ttFrobNorm_mergedTT_eval hL hn_eq hTT.G]
    have heq : hTT.G.eval = coeffTensor ρ := funext fun i ↦ (hTT.heq i).symm
    rw [heq, ttFrobNorm_coeffTensor hρ.isHermitian]
  have hfrob_pos : 0 < ttFrobNorm F.eval :=
    ttFrobNorm_pos_of_injective hd hr0 hrd F hfull
  have hrho_pos : 0 < ‖ρ‖ := hfrob_eq ▸ hfrob_pos
  have hrho_le : ttFrobNorm F.eval ≤ 1 := by
    rw [hfrob_eq]; exact frobeniusNorm_densityMatrix_le_one hρ
  have hinv_le := inv_ttFrobNorm_le_ttCoreCondConst_pow hd hr0 hrd F hfull
  have hinv_ge : 1 ≤ (ttFrobNorm F.eval)⁻¹ := (one_le_inv₀ hfrob_pos).mpr hrho_le
  have hpow_ge : 1 ≤ ttCoreCondConst F ^ (a + b) := hinv_ge.trans hinv_le
  have hcF1 : 1 ≤ ttCoreCondConst F := by
    by_contra hlt
    push Not at hlt
    have hpow_lt : ttCoreCondConst F ^ (a + b) < 1 :=
      pow_lt_one₀ (ttCoreCondConst_nonneg F) hlt (by omega)
    linarith
  exact ⟨hcF1, hrho_pos⟩

/-- **Global error bound on sketch tomography**
(`\label{prop:global-perturbation}`, `sn-article.tex:950–966`):
for any `{L, L + 1}` partition `a * L + b * (L + 1) = n` (`1 ≤ a + b`, `L = mergedBlockLen r_max`)
with full-column-rank merged cores `(F_j)_{j=1}^{a+b}`, `ε ∈ (0, 1)`, `δ > 0`, `W ≥ 2 log(12 n
r_max^2 / δ)`, and `B ≥ 128 n^2 c_G^(2L) c_F^2 c_S r_max^2 c_Z^2 (c_G^2 + 4) ε^(-2)`, with
probability at least `1 - δ`, `‖sketchTomographyState sk batches - ρ‖ / ‖ρ‖ ≤ ε`. -/
theorem global_perturbation_prob {n W B D₁ r_max a b : ℕ} [NeZero W]
    (hr_max : 1 ≤ r_max) (hB : 1 ≤ B)
    (hn_eq : a * mergedBlockLen r_max + b * (mergedBlockLen r_max + 1) = n) (hd : 1 ≤ a + b)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    {r : Fin (n + 1) → ℕ} (hr_le : ∀ c : Fin (n + 1), r c ≤ r_max) [∀ c, NeZero (r c)]
    (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n r) {D₂ ε δ : ℝ}
    (hsk : IsLocalSketchOps sk D₁ D₂) (hg : IsCanonicalSketchGauge hTT sk)
    (hinj : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → Function.Injective (sketchZ ρ sk c)ᵀ.mulVec)
    (hfull : ∀ j : Fin (a + b),
      Function.Injective (corePhysMat ((mergedTT hn_eq hTT.G).cores j)).mulVec)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hW_ge : 2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) ≤ (W : ℝ))
    (hB_ge : 128 * (n : ℝ) ^ 2 * (localConstG hTT.G) ^ (2 * mergedBlockLen r_max) *
      (ttCoreCondConst (mergedTT hn_eq hTT.G)) ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
      (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4) / ε ^ 2 ≤ (B : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
        {batches | ‖sketchTomographyState sk batches - ρ‖ / ‖ρ‖ ≤ ε} := by
  let L := mergedBlockLen r_max
  have hL : 1 ≤ L := one_le_mergedBlockLen r_max
  let F := mergedTT hn_eq hTT.G
  let cG := localConstG hTT.G
  let cF := ttCoreCondConst F
  let cZ := localConstZ ρ sk
  have hcG1 : 1 ≤ cG := one_le_localConstG hTT.G
  have ⟨hcF1, hrho_pos⟩ := one_le_ttCoreCondConst_of_density hL hn_eq hd hρ hTT hfull
  have hL_le_n : L ≤ n := by
    have haL : L ≤ a * L + b * (L + 1) := by
      by_cases ha : 1 ≤ a
      · exact (Nat.le_mul_of_pos_left L ha).trans (Nat.le_add_right _ _)
      · have hb : 1 ≤ b := by omega
        exact ((Nat.le_succ L).trans (Nat.le_mul_of_pos_left (L + 1) hb)).trans
          (Nat.le_add_left _ _)
    exact haL.trans hn_eq.le
  have hn1 : 1 ≤ n := hL.trans hL_le_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hcG_pos : 0 < cG := zero_lt_one.trans_le hcG1
  have hcF_pos : 0 < cF := zero_lt_one.trans_le hcF1
  have hcGL_ge : 1 ≤ cG ^ L := one_le_pow₀ hcG1
  let den := 8 * (n : ℝ) * cF * cG ^ L
  have h1c : 1 ≤ cF * cG ^ L := one_le_mul_of_one_le_of_one_le hcF1 hcGL_ge
  have hden_ge8 : 8 ≤ den := by
    have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    dsimp only [den]
    nlinarith
  have hden_pos : 0 < den := by linarith
  let εtilde := ε / den
  have hεt0 : 0 < εtilde := div_pos hε0 hden_pos
  have hεt1 : εtilde < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hB_loc :
      2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 * cZ ^ 2 * (cG ^ 2 + 4) / εtilde ^ 2 ≤ (B : ℝ) := by
    have heq :
        2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 * cZ ^ 2 * (cG ^ 2 + 4) / εtilde ^ 2 =
          128 * (n : ℝ) ^ 2 * cG ^ (2 * L) * cF ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
            cZ ^ 2 * (cG ^ 2 + 4) / ε ^ 2 := by
      have hpow2 : (cG ^ L) ^ 2 = cG ^ (2 * L) := by
        rw [← pow_mul, mul_comm L 2]
      dsimp only [εtilde, den]
      rw [div_pow, mul_pow, mul_pow, mul_pow, hpow2]
      field_simp [hε0.ne', hn_pos.ne', hcF_pos.ne', hcG_pos.ne']
      ring
    rw [heq]; exact hB_ge
  have hloc := local_perturbation_prob hn1 hr_max hB hρ hr_le hTT sk hsk hg hinj
    hεt0 hεt1 hδ hW_ge hB_loc
  refine hloc.trans (measureReal_mono ?_)
  intro batches hcore
  have hεt_le : εtilde ≤ cG / ((L : ℝ) + 1) := by
    have hL1_le : (L : ℝ) + 1 ≤ 8 * (n : ℝ) := by
      have hLn : (L : ℝ) ≤ n := Nat.cast_le.mpr hL_le_n
      have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
      linarith
    have hden_ge : (L : ℝ) + 1 ≤ den := by
      have h8_le : 8 * (n : ℝ) ≤ den := by
        dsimp only [den]
        nlinarith
      exact hL1_le.trans h8_le
    calc εtilde = ε / den := rfl
      _ ≤ 1 / den := div_le_div_of_nonneg_right hε1.le hden_pos.le
      _ ≤ 1 / ((L : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hden_ge
      _ ≤ cG / ((L : ℝ) + 1) := div_le_div_of_nonneg_right hcG1 (by positivity)
  have hcomp := global_component_perturbation_bound hL hn_eq hTT.G
    (sketchTomographyTT sk batches) hεt0.le hεt_le hcore
  let Fhat := mergedTT hn_eq (sketchTomographyTT sk batches)
  have hF_err : ∀ j : Fin (a + b),
      ‖corePhysMat (F.cores j - Fhat.cores j)‖ ≤ 2 * ((L : ℝ) + 1) * cG ^ L * εtilde := by
    intro j
    have hneg : corePhysMat (F.cores j - Fhat.cores j) =
        -corePhysMat (Fhat.cores j - F.cores j) := by
      rw [← corePhysMat_neg, neg_sub]
    rw [hneg, norm_neg]
    exact hcomp j
  have hpack := blockCount_mul_succ_le hL hn_eq
  have hdL : ((a + b : ℕ) : ℝ) * ((L : ℝ) + 1) ≤ 2 * (n : ℝ) := by exact_mod_cast hpack.1
  have hcF_eps : ((a + b : ℕ) : ℝ) * cF * (2 * ((L : ℝ) + 1) * cG ^ L * εtilde) ≤ 1 := by
    have hmul :
        ((a + b : ℕ) : ℝ) * cF * (2 * ((L : ℝ) + 1) * cG ^ L * εtilde) =
          (((a + b : ℕ) : ℝ) * ((L : ℝ) + 1)) * (2 * cF * cG ^ L * εtilde) := by ring
    rw [hmul]
    calc (((a + b : ℕ) : ℝ) * ((L : ℝ) + 1)) * (2 * cF * cG ^ L * εtilde)
        ≤ (2 * (n : ℝ)) * (2 * cF * cG ^ L * εtilde) :=
          mul_le_mul_of_nonneg_right hdL (by positivity)
      _ = ε / 2 := by
          dsimp only [εtilde, den]
          field_simp [hn_pos.ne', hcF_pos.ne', hcG_pos.ne']
          ring
      _ ≤ 1 := by linarith
  have : ∀ c : Fin (a + b + 1), NeZero (mergedRank r hn_eq c) := fun c ↦
    ⟨by rw [mergedRank_apply]; exact NeZero.ne _⟩
  have hhr0 : mergedRank r hn_eq 0 = 1 := (mergedRank_zero r hn_eq).trans hTT.hr0
  have hhrd : mergedRank r hn_eq (Fin.last (a + b)) = 1 :=
    (mergedRank_last r hn_eq).trans hTT.hrn
  have htt := tt_perturbation_bound hd hhr0 hhrd F Fhat hfull (by positivity) hF_err hcF_eps
  have hnum_eq :
      ttFrobNorm (F.eval - Fhat.eval) = ‖sketchTomographyState sk batches - ρ‖ := by
    rw [ttFrobNorm_mergedTT_sub_eval hL hn_eq, ttFrobNorm_sub_rev]
    have heq : (sketchTomographyTT sk batches).eval - hTT.G.eval =
        coeffTensor (sketchTomographyState sk batches - ρ) := by
      ext i
      rw [Pi.sub_apply, coeffTensor_sub, Pi.sub_apply, coeffTensor_sketchTomographyState,
        hTT.heq i]
    rw [heq]
    exact ttFrobNorm_coeffTensor ((isHermitian_sketchTomographyState sk batches).sub hρ.isHermitian)
  have hden_eq : ttFrobNorm F.eval = ‖ρ‖ := by
    rw [ttFrobNorm_mergedTT_eval hL hn_eq]
    have heq : hTT.G.eval = coeffTensor ρ := funext fun i ↦ (hTT.heq i).symm
    rw [heq]
    exact ttFrobNorm_coeffTensor hρ.isHermitian
  rw [hnum_eq, hden_eq] at htt
  refine htt.trans ?_
  have hfinal_eq :
      2 * ((a + b : ℕ) : ℝ) * cF * (2 * ((L : ℝ) + 1) * cG ^ L * εtilde) =
        (((a + b : ℕ) : ℝ) * ((L : ℝ) + 1)) * (4 * cF * cG ^ L * εtilde) := by ring
  rw [hfinal_eq]
  calc (((a + b : ℕ) : ℝ) * ((L : ℝ) + 1)) * (4 * cF * cG ^ L * εtilde)
      ≤ (2 * (n : ℝ)) * (4 * cF * cG ^ L * εtilde) :=
        mul_le_mul_of_nonneg_right hdL (by positivity)
    _ = ε := by
        dsimp only [εtilde, den]
        field_simp [hn_pos.ne', hcF_pos.ne', hcG_pos.ne']
        ring

/-- Canonical `{L, L + 1}` specialization of `global_perturbation_prob` when `n > L ^ 2`
(`\label{prop:global-perturbation}`, `sn-article.tex:954–966`). -/
theorem global_perturbation_prob_of_sq_lt {n W B D₁ r_max : ℕ} [NeZero W]
    (hr_max : 1 ≤ r_max) (hB : 1 ≤ B) (hn : (mergedBlockLen r_max) ^ 2 < n)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    {r : Fin (n + 1) → ℕ} (hr_le : ∀ c : Fin (n + 1), r c ≤ r_max) [∀ c, NeZero (r c)]
    (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n r) {D₂ ε δ : ℝ}
    (hsk : IsLocalSketchOps sk D₁ D₂) (hg : IsCanonicalSketchGauge hTT sk)
    (hinj : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → Function.Injective (sketchZ ρ sk c)ᵀ.mulVec)
    (hfull :
      let L := mergedBlockLen r_max
      let a := mergedBlockCountA n L
      let b := mergedBlockCountB n L
      ∀ j : Fin (a + b),
        Function.Injective
          (corePhysMat ((mergedTT (mergedBlockCounts_spec (one_le_mergedBlockLen r_max) hn).1
            hTT.G).cores j)).mulVec)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hW_ge : 2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) ≤ (W : ℝ))
    (hB_ge :
      let L := mergedBlockLen r_max
      let hn_eq := (mergedBlockCounts_spec (one_le_mergedBlockLen r_max) hn).1
      128 * (n : ℝ) ^ 2 * (localConstG hTT.G) ^ (2 * L) *
        (ttCoreCondConst (mergedTT hn_eq hTT.G)) ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
        (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4) / ε ^ 2 ≤ (B : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
        {batches | ‖sketchTomographyState sk batches - ρ‖ / ‖ρ‖ ≤ ε} := by
  have hspec := mergedBlockCounts_spec (one_le_mergedBlockLen r_max) hn
  exact global_perturbation_prob hr_max hB hspec.1 (by omega) hρ hr_le hTT sk hsk hg hinj
    hfull hε0 hε1 hδ hW_ge hB_ge

/-- Global perturbation bound under the explicit 3-case rank conditions on the merged tensor train
(`2 ≤ a + b`, matching items 1–3 of `\label{lemma: perturbational bound for TT}`). -/
theorem global_perturbation_prob_of_rank_eq {n W B D₁ r_max a b : ℕ} [NeZero W]
    (hr_max : 1 ≤ r_max) (hB : 1 ≤ B) (hd : 2 ≤ a + b)
    (hn_eq : a * mergedBlockLen r_max + b * (mergedBlockLen r_max + 1) = n)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    {r : Fin (n + 1) → ℕ} (hr_le : ∀ c : Fin (n + 1), r c ≤ r_max) [∀ c, NeZero (r c)]
    (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n r) {D₂ ε δ : ℝ}
    (hsk : IsLocalSketchOps sk D₁ D₂) (hg : IsCanonicalSketchGauge hTT sk)
    (hinj : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → Function.Injective (sketchZ ρ sk c)ᵀ.mulVec)
    (hrank0 :
      let F := mergedTT hn_eq hTT.G
      let rB := mergedRank r hn_eq
      rB ⟨1, by omega⟩ ≤ 4 ^ mergedLen a b (mergedBlockLen r_max) ⟨0, by omega⟩ ∧
      (coreFirstMat ((mergedRank_zero r hn_eq).trans hTT.hr0) (F.cores ⟨0, by omega⟩)).rank =
        rB ⟨1, by omega⟩)
    (hrank_mid :
      let F := mergedTT hn_eq hTT.G
      let rB := mergedRank r hn_eq
      ∀ j : Fin (a + b), 0 < j.1 → j.1 < (a + b) - 1 →
        rB j.castSucc * rB j.succ ≤ 4 ^ mergedLen a b (mergedBlockLen r_max) j ∧
        (corePhysMat (F.cores j)).rank = rB j.castSucc * rB j.succ)
    (hrank_last :
      let F := mergedTT hn_eq hTT.G
      let rB := mergedRank r hn_eq
      rB ⟨(a + b) - 1, by omega⟩ ≤
        4 ^ mergedLen a b (mergedBlockLen r_max) ⟨(a + b) - 1, by omega⟩ ∧
      (coreLastMat
        (show rB (⟨(a + b) - 1, by omega⟩ : Fin (a + b)).succ = 1 from
          (congr_arg rB (Fin.ext (by simp; omega))).trans ((mergedRank_last r hn_eq).trans hTT.hrn))
        (F.cores ⟨(a + b) - 1, by omega⟩)).rank = rB ⟨(a + b) - 1, by omega⟩)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hW_ge : 2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) ≤ (W : ℝ))
    (hB_ge : 128 * (n : ℝ) ^ 2 * (localConstG hTT.G) ^ (2 * mergedBlockLen r_max) *
      (ttCoreCondConst (mergedTT hn_eq hTT.G)) ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
      (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4) / ε ^ 2 ≤ (B : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
        {batches | ‖sketchTomographyState sk batches - ρ‖ / ‖ρ‖ ≤ ε} := by
  let F := mergedTT hn_eq hTT.G
  let rB := mergedRank r hn_eq
  have hhr0 : rB 0 = 1 := (mergedRank_zero r hn_eq).trans hTT.hr0
  have hhrd : rB (Fin.last (a + b)) = 1 := (mergedRank_last r hn_eq).trans hTT.hrn
  have hfull : ∀ j : Fin (a + b), Function.Injective (corePhysMat (F.cores j)).mulVec := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hjeq, corePhysMat_zero_injective_iff (by omega) hhr0 F]
      exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mp
        ((Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card _).mpr
          (by rw [Fintype.card_fin]; exact hrank0.2))
    · by_cases hjd : j.1 = (a + b) - 1
      · have hjeq : j = ⟨(a + b) - 1, by omega⟩ := Fin.ext hjd
        rw [hjeq, corePhysMat_last_injective_iff (by omega) hhrd F]
        exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mp
          ((Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card _).mpr
            (by rw [Fintype.card_fin]; exact hrank_last.2))
      · refine (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mp ?_
        refine (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card _).mpr ?_
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact (hrank_mid j (Nat.pos_of_ne_zero hj0) (by have := j.2; omega)).2
  exact global_perturbation_prob hr_max hB hn_eq (by omega) hρ hr_le hTT sk hsk hg hinj
    hfull hε0 hε1 hδ hW_ge hB_ge

/-- **Absolute Frobenius guarantee (`\label{prop: informal global sample complexity}`,
`sn-article.tex:184–187, 1020`)**: replacing `ε` by `ε / 2` and using `‖ρ‖ ≤ 1` yields strict
absolute accuracy `‖ρ - sketchTomographyState sk batches‖ < ε` with probability at least `1 - δ`. -/
theorem informal_global_sample_complexity {n W B D₁ r_max a b : ℕ} [NeZero W]
    (hr_max : 1 ≤ r_max) (hB : 1 ≤ B)
    (hn_eq : a * mergedBlockLen r_max + b * (mergedBlockLen r_max + 1) = n) (hd : 1 ≤ a + b)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    {r : Fin (n + 1) → ℕ} (hr_le : ∀ c : Fin (n + 1), r c ≤ r_max) [∀ c, NeZero (r c)]
    (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n r) {D₂ ε δ : ℝ}
    (hsk : IsLocalSketchOps sk D₁ D₂) (hg : IsCanonicalSketchGauge hTT sk)
    (hinj : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → Function.Injective (sketchZ ρ sk c)ᵀ.mulVec)
    (hfull : ∀ j : Fin (a + b),
      Function.Injective (corePhysMat ((mergedTT hn_eq hTT.G).cores j)).mulVec)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hW_ge : 2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) ≤ (W : ℝ))
    (hB_ge : 512 * (n : ℝ) ^ 2 * (localConstG hTT.G) ^ (2 * mergedBlockLen r_max) *
      (ttCoreCondConst (mergedTT hn_eq hTT.G)) ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
      (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4) / ε ^ 2 ≤ (B : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
        {batches | ‖ρ - sketchTomographyState sk batches‖ < ε} := by
  have hB_half :
      128 * (n : ℝ) ^ 2 * (localConstG hTT.G) ^ (2 * mergedBlockLen r_max) *
        (ttCoreCondConst (mergedTT hn_eq hTT.G)) ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
        (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4) / (ε / 2) ^ 2 ≤ (B : ℝ) := by
    have heq :
        128 * (n : ℝ) ^ 2 * (localConstG hTT.G) ^ (2 * mergedBlockLen r_max) *
          (ttCoreCondConst (mergedTT hn_eq hTT.G)) ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
          (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4) / (ε / 2) ^ 2 =
        512 * (n : ℝ) ^ 2 * (localConstG hTT.G) ^ (2 * mergedBlockLen r_max) *
          (ttCoreCondConst (mergedTT hn_eq hTT.G)) ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
          (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4) / ε ^ 2 := by
      field_simp [hε0.ne']; ring
    rw [heq]; exact hB_ge
  have hprob := global_perturbation_prob hr_max hB hn_eq hd hρ hr_le hTT sk hsk hg hinj
    hfull (half_pos hε0) (by linarith) hδ hW_ge hB_half
  refine hprob.trans (measureReal_mono ?_)
  intro batches hrel
  have hL : 1 ≤ mergedBlockLen r_max := one_le_mergedBlockLen r_max
  have hrho_pos : 0 < ‖ρ‖ := (one_le_ttCoreCondConst_of_density hL hn_eq hd hρ hTT hfull).2
  have hrho_le : ‖ρ‖ ≤ 1 := frobeniusNorm_densityMatrix_le_one hρ
  have hle : ‖sketchTomographyState sk batches - ρ‖ ≤ (ε / 2) * ‖ρ‖ :=
    (div_le_iff₀ hrho_pos).mp hrel
  rw [Set.mem_ofPred_eq, norm_sub_rev]
  calc ‖sketchTomographyState sk batches - ρ‖ ≤ (ε / 2) * ‖ρ‖ := hle
    _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hrho_le (by positivity)
    _ < ε := by linarith

/-- **Sample-complexity big-O guarantee (`\label{prop: informal global sample complexity}`,
`sn-article.tex:184–187`)**: for fixed `r_max, D₁, D₂` and conditioning upper bounds
`c_G_bd, c_F_bd, c_Z_bd`, there exists a universal constant `K > 0` (independent of `n, ρ, r, sk,
ε, δ`) such that for every `n > L^2`, density matrix `ρ`, rank-`≤ r_max` real TT representation,
canonical local sketch `sk` bounded by `c_G_bd, c_F_bd, c_Z_bd`, and `ε, δ ∈ (0, 1)`, at most
`K * n ^ 2 * log (n / δ) / ε ^ 2` total Pauli measurements (`W * B`) suffice for accuracy
`‖ρ - tilde ρ‖_F < ε` with probability at least `1 - δ`. -/
theorem informal_global_sample_complexity_total {D₁ r_max : ℕ} (hr_max : 1 ≤ r_max)
    {D₂ c_G_bd c_F_bd c_Z_bd : ℝ} :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n : ℕ} (hn : (mergedBlockLen r_max) ^ 2 < n)
        {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
        {r : Fin (n + 1) → ℕ}, (∀ c : Fin (n + 1), r c ≤ r_max) → [∀ c, NeZero (r c)] →
        ∀ (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n r),
        IsLocalSketchOps sk D₁ D₂ → IsCanonicalSketchGauge hTT sk →
        (∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → Function.Injective (sketchZ ρ sk c)ᵀ.mulVec) →
        (let L := mergedBlockLen r_max
         let hn_eq := (mergedBlockCounts_spec (one_le_mergedBlockLen r_max) hn).1
         ∀ j : Fin (mergedBlockCountA n L + mergedBlockCountB n L),
           Function.Injective (corePhysMat ((mergedTT hn_eq hTT.G).cores j)).mulVec) →
        localConstG hTT.G ≤ c_G_bd →
        (let hn_eq := (mergedBlockCounts_spec (one_le_mergedBlockLen r_max) hn).1
         ttCoreCondConst (mergedTT hn_eq hTT.G) ≤ c_F_bd) →
        localConstZ ρ sk ≤ c_Z_bd →
        ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∃ (W B : ℕ) (_ : NeZero W),
          1 ≤ B ∧
          (W : ℝ) * (B : ℝ) ≤ K * (n : ℝ) ^ 2 * Real.log ((n : ℝ) / δ) / ε ^ 2 ∧
          1 - δ ≤
            (Measure.pi fun _ : Fin W ↦
              Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
              {batches | ‖ρ - sketchTomographyState sk batches‖ < ε} := by
  let L := mergedBlockLen r_max
  have hL : 1 ≤ L := one_le_mergedBlockLen r_max
  let C_W : ℝ := 2 * (Real.log (12 * (r_max : ℝ) ^ 2) / Real.log 2 + 1) + 1 / Real.log 2
  let C_B : ℝ := 512 * c_G_bd ^ (2 * L) * c_F_bd ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
    c_Z_bd ^ 2 * (c_G_bd ^ 2 + 4) + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_pos : (0 : ℝ) < r_max := Nat.cast_pos.mpr hr_max
  have hr1 : (1 : ℝ) ≤ r_max := Nat.one_le_cast.mpr hr_max
  have h12r_ge : 1 ≤ 12 * (r_max : ℝ) ^ 2 := by nlinarith
  have hlog_12r : 0 ≤ Real.log (12 * (r_max : ℝ) ^ 2) := Real.log_nonneg h12r_ge
  have hCW_pos : 0 < C_W := by positivity
  have hshadow0 : 0 ≤ shadowConst D₁ D₂ := by
    rw [shadowConst_def]
    have hD2_pow : 0 ≤ D₂ ^ 4 := Even.pow_nonneg (by decide) D₂
    positivity
  have hCB_pos : 0 < C_B := by
    dsimp only [C_B]
    have h1 : 0 ≤ c_G_bd ^ (2 * L) := Even.pow_nonneg ⟨L, two_mul L⟩ c_G_bd
    have h2 : 0 ≤ c_F_bd ^ 2 := sq_nonneg c_F_bd
    have h3 : 0 ≤ c_Z_bd ^ 2 := sq_nonneg c_Z_bd
    positivity
  refine ⟨C_W * C_B, mul_pos hCW_pos hCB_pos, ?_⟩
  intro n hn ρ hρ r hr_le _ hTT sk hsk hg hinj hfull hcG_bd hcF_bd hcZ_bd
    ε δ hε0 hε1 hδ0 hδ1
  have hspec := mergedBlockCounts_spec hL hn
  have hn2 : 2 ≤ n := by nlinarith [hn, hL]
  let W_real := 2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ)
  let B_req := 512 * (n : ℝ) ^ 2 * (localConstG hTT.G) ^ (2 * L) *
    (ttCoreCondConst (mergedTT hspec.1 hTT.G)) ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
    (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4) / ε ^ 2
  let W : ℕ := max 1 (Nat.ceil W_real)
  let B : ℕ := max 1 (Nat.ceil B_req)
  have hW_ne : NeZero W := ⟨by simp [W]⟩
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hW_ge : W_real ≤ (W : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hB_ge : B_req ≤ (B : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hnd_ge2 : (2 : ℝ) ≤ (n : ℝ) / δ := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    exact (le_div_iff₀ hδ0).mpr (by nlinarith)
  have hlog_nd : Real.log 2 ≤ Real.log ((n : ℝ) / δ) :=
    Real.log_le_log (by norm_num) hnd_ge2
  have hlog_nd_pos : 0 < Real.log ((n : ℝ) / δ) := hlog2.trans_le hlog_nd
  have hW_le : (W : ℝ) ≤ C_W * Real.log ((n : ℝ) / δ) := by
    have hsplit : 12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ = (12 * (r_max : ℝ) ^ 2) * ((n : ℝ) / δ) := by
      ring
    have hlog_eq : Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) =
        Real.log (12 * (r_max : ℝ) ^ 2) + Real.log ((n : ℝ) / δ) := by
      rw [hsplit, Real.log_mul (by positivity) (by positivity)]
    have hW_pos : 0 ≤ W_real := by
      dsimp only [W_real]; rw [hlog_eq]; positivity
    have hceil_le : (W : ℝ) ≤ W_real + 1 := by
      have h1 : (Nat.ceil W_real : ℝ) ≤ W_real + 1 := (Nat.ceil_lt_add_one hW_pos).le
      have hW_cast : (W : ℝ) = max 1 (Nat.ceil W_real : ℝ) := by simp [W]
      rw [hW_cast]
      exact max_le (by linarith) h1
    have hconst : Real.log (12 * (r_max : ℝ) ^ 2) ≤
        (Real.log (12 * (r_max : ℝ) ^ 2) / Real.log 2) * Real.log ((n : ℝ) / δ) := by
      calc Real.log (12 * (r_max : ℝ) ^ 2)
          = (Real.log (12 * (r_max : ℝ) ^ 2) / Real.log 2) * Real.log 2 := by
            field_simp [hlog2.ne']
        _ ≤ (Real.log (12 * (r_max : ℝ) ^ 2) / Real.log 2) * Real.log ((n : ℝ) / δ) :=
            mul_le_mul_of_nonneg_left hlog_nd (div_nonneg hlog_12r hlog2.le)
    have h1_le : 1 ≤ (1 / Real.log 2) * Real.log ((n : ℝ) / δ) := by
      calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ (1 / Real.log 2) * Real.log ((n : ℝ) / δ) :=
            mul_le_mul_of_nonneg_left hlog_nd (by positivity)
    refine hceil_le.trans ?_
    dsimp only [W_real, C_W]
    rw [hlog_eq]
    linarith
  have hB_le : (B : ℝ) ≤ C_B * (n : ℝ) ^ 2 / ε ^ 2 := by
    have hB_req_le :
        B_req ≤ (C_B - 1) * (n : ℝ) ^ 2 / ε ^ 2 := by
      have hcG0 : 0 ≤ localConstG hTT.G := (one_le_localConstG hTT.G).trans_lt' zero_lt_one |>.le
      have hcF0 : 0 ≤ ttCoreCondConst (mergedTT hspec.1 hTT.G) := ttCoreCondConst_nonneg _
      have hcZ0 : 0 ≤ localConstZ ρ sk := (one_le_localConstZ ρ sk).trans_lt' zero_lt_one |>.le
      have hcG_bd0 : 0 ≤ c_G_bd := hcG0.trans hcG_bd
      have hcF_bd0 : 0 ≤ c_F_bd := hcF0.trans hcF_bd
      have hcZ_bd0 : 0 ≤ c_Z_bd := hcZ0.trans hcZ_bd
      have hpow_le : (localConstG hTT.G) ^ (2 * L) ≤ c_G_bd ^ (2 * L) :=
        pow_le_pow_left₀ hcG0 hcG_bd _
      have hF_sq : (ttCoreCondConst (mergedTT hspec.1 hTT.G)) ^ 2 ≤ c_F_bd ^ 2 :=
        pow_le_pow_left₀ hcF0 hcF_bd 2
      have hZ_sq : (localConstZ ρ sk) ^ 2 ≤ c_Z_bd ^ 2 := pow_le_pow_left₀ hcZ0 hcZ_bd 2
      have hG_sq : (localConstG hTT.G) ^ 2 + 4 ≤ c_G_bd ^ 2 + 4 := by gcongr
      dsimp only [B_req, C_B]
      have hden : 0 < ε ^ 2 := sq_pos_of_pos hε0
      refine div_le_div_of_nonneg_right ?_ hden.le
      calc 512 * (n : ℝ) ^ 2 * (localConstG hTT.G) ^ (2 * L) *
            (ttCoreCondConst (mergedTT hspec.1 hTT.G)) ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
            (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4)
          = (n : ℝ) ^ 2 * (512 * (localConstG hTT.G) ^ (2 * L) *
            (ttCoreCondConst (mergedTT hspec.1 hTT.G)) ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
            (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4)) := by ring
        _ ≤ (n : ℝ) ^ 2 * (512 * c_G_bd ^ (2 * L) * c_F_bd ^ 2 * shadowConst D₁ D₂ *
            (r_max : ℝ) ^ 2 * c_Z_bd ^ 2 * (c_G_bd ^ 2 + 4)) := by
              gcongr
        _ = (512 * c_G_bd ^ (2 * L) * c_F_bd ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
            c_Z_bd ^ 2 * (c_G_bd ^ 2 + 4) + 1 - 1) * (n : ℝ) ^ 2 := by ring
    have hB_req0 : 0 ≤ B_req := by
      have hcG0 : 0 ≤ localConstG hTT.G := (one_le_localConstG hTT.G).trans_lt' zero_lt_one |>.le
      have hcF0 : 0 ≤ ttCoreCondConst (mergedTT hspec.1 hTT.G) := ttCoreCondConst_nonneg _
      have hcZ0 : 0 ≤ localConstZ ρ sk := (one_le_localConstZ ρ sk).trans_lt' zero_lt_one |>.le
      dsimp only [B_req]
      positivity
    have hceil_B : (B : ℝ) ≤ B_req + 1 := by
      have h1 : (Nat.ceil B_req : ℝ) < B_req + 1 := Nat.ceil_lt_add_one hB_req0
      have hB_cast : (B : ℝ) = max 1 (Nat.ceil B_req : ℝ) := by simp [B]
      rw [hB_cast]
      exact max_le (by linarith) h1.le
    have h1_le_n2_e2 : 1 ≤ (n : ℝ) ^ 2 / ε ^ 2 := by
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hne : ε ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith [hε0, hε1, hnR]
      exact (one_le_div (sq_pos_of_pos hε0)).mpr hne
    calc (B : ℝ) ≤ B_req + 1 := hceil_B
      _ ≤ (C_B - 1) * (n : ℝ) ^ 2 / ε ^ 2 + 1 * ((n : ℝ) ^ 2 / ε ^ 2) :=
          add_le_add hB_req_le (by linarith)
      _ = C_B * (n : ℝ) ^ 2 / ε ^ 2 := by ring
  have hWB_le : (W : ℝ) * (B : ℝ) ≤
      (C_W * C_B) * (n : ℝ) ^ 2 * Real.log ((n : ℝ) / δ) / ε ^ 2 := by
    have hmul := mul_le_mul hW_le hB_le (Nat.cast_nonneg B) (mul_nonneg hCW_pos.le hlog_nd_pos.le)
    refine hmul.trans_eq ?_
    ring
  exact ⟨W, B, hW_ne, hB1, hWB_le, informal_global_sample_complexity hr_max hB1 hspec.1
    (by omega) hρ hr_le hTT sk hsk hg hinj hfull hε0 hε1 hδ0 hW_ge hB_ge⟩

end GlobalPerturbation

/-! ### 2. Joint non-vacuity witness -/

/-- Joint non-vacuity witness for `global_perturbation_prob`, `global_perturbation_prob_of_sq_lt`,
and `informal_global_sample_complexity` at `n = 2`, `r_max = 1`, `L = 1`, `a = 2`, `b = 0`, and
pure product state `ρ = |00⟩⟨00|`. -/
theorem exists_global_perturbation_witness :
    ∃ (n W B D₁ r_max a b : ℕ) (_ : NeZero W)
      (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hρ : ρ.IsDensityMatrix)
      (r : Fin (n + 1) → ℕ) (_ : ∀ c, NeZero (r c))
      (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n r)
      (hn_eq : a * mergedBlockLen r_max + b * (mergedBlockLen r_max + 1) = n)
      (D₂ ε δ : ℝ),
      1 ≤ r_max ∧ 1 ≤ B ∧ (mergedBlockLen r_max) ^ 2 < n ∧ 1 ≤ a + b ∧
      (∀ c : Fin (n + 1), r c ≤ r_max) ∧ IsLocalSketchOps sk D₁ D₂ ∧
      IsCanonicalSketchGauge hTT sk ∧
      (∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → Function.Injective (sketchZ ρ sk c)ᵀ.mulVec) ∧
      (∀ j : Fin (a + b),
        Function.Injective (corePhysMat ((mergedTT hn_eq hTT.G).cores j)).mulVec) ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) ≤ (W : ℝ) ∧
      512 * (n : ℝ) ^ 2 * (localConstG hTT.G) ^ (2 * mergedBlockLen r_max) *
        (ttCoreCondConst (mergedTT hn_eq hTT.G)) ^ 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 *
        (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4) / ε ^ 2 ≤ (B : ℝ) ∧
      1 - δ ≤
        (Measure.pi fun _ : Fin W ↦
          Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
          {batches | ‖sketchTomographyState sk batches - ρ‖ / ‖ρ‖ ≤ ε ∧
            ‖ρ - sketchTomographyState sk batches‖ < ε} := by
  let ψ : (Fin 2 → Fin 2) → ℂ := fun x ↦ if x = 0 then 1 else 0
  let ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := ketbra ψ
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_ketbra (by
    rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [ψ, hx]) (by simp)]; simp [ψ])
  let r : Fin 3 → ℕ := fun _ ↦ 1
  have hr_ne : ∀ c : Fin 3, NeZero (r c) := fun _ ↦ ⟨Nat.one_ne_zero⟩
  let G : TensorTrain.TTDecomposition 2 (fun _ ↦ 4) r ℝ := TensorTrain.TTDecomposition.ofOuterProd
    (fun _ i ↦ if i = 0 ∨ i = 3 then 1 / Real.sqrt 2 else 0)
  have hcoeff : ∀ i : Fin 2 → Fin 4, coeffTensor ρ i = G.eval i := fun i ↦ by
    rw [TensorTrain.TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply, coeffTensor_apply]
    have hprod : (ρ * pauliString 2 i).trace = ∏ l : Fin 2, scaledPauli (i l) 0 0 := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, ρ, ketbra_apply, ψ, pauliString_apply]
      rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [hx]) (by simp),
        Finset.sum_eq_single 0 (fun y _ hy ↦ by simp [hy]) (by simp)]; simp
    have hsite : ∀ j : Fin 4, scaledPauli j 0 0 =
        ((if j = 0 ∨ j = 3 then 1 / Real.sqrt 2 else (0 : ℝ) : ℝ) : ℂ) := fun j ↦ by
      fin_cases j <;> simp [scaledPauli_apply]
    rw [hprod]; simp_rw [hsite, ← Complex.ofReal_prod, Complex.ofReal_re]
  let hTT : HasRealTTCoeff ρ r := ⟨rfl, rfl, G, hcoeff⟩
  let sk : SketchOps 2 r :=
    { hr0 := rfl, hrn := rfl, leftLocal := fun _ _ ↦ 1, rightLocal := fun _ _ ↦ 1,
      leftLocal_hermitian := fun _ _ ↦ isHermitian_one,
      rightLocal_hermitian := fun _ _ ↦ isHermitian_one,
      leftLocal_zero := fun _ ↦ rfl, rightLocal_last := fun _ ↦ rfl }
  have hloc : IsLocalSketchOps sk 1 1 := (isLocalSketchOps_iff sk 1 1).mpr
    ⟨fun c _ ↦ by simpa [leftObs_def, sk] using hasLocalDecomp_one (prefixSites 2 c.1) 1 le_rfl,
     fun c _ ↦ by simpa [rightObs_def, sk] using hasLocalDecomp_one (suffixSites 2 c.1) 1 le_rfl⟩
  have hgauge : IsCanonicalSketchGauge hTT sk := (isCanonicalSketchGauge_iff hTT sk).mpr
    fun c _ _ ↦ by
      ext ζ α
      rw [Subsingleton.elim ζ 0, Subsingleton.elim α 0, sketchALeft_apply, one_apply_eq]
      have htr : ∀ j : Fin 4, (scaledPauli j).trace = if j = 0 then (Real.sqrt 2 : ℂ) else 0 :=
        fun j ↦ by
          fin_cases j
          · simp only [Matrix.trace_fin_two, scaledPauli_apply, Fin.zero_eta, Fin.isValue,
              ↓reduceIte, pauliUnscaled_zero, one_apply_eq, mul_one]
            rw [← Complex.ofReal_add]; norm_cast
            field_simp; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          · simp [Matrix.trace_fin_two, scaledPauli_apply]
          · simp [Matrix.trace_fin_two, scaledPauli_apply]
          · simp [Matrix.trace_fin_two, scaledPauli_apply]
      have hst : ∀ iL : prefixSites 2 c.1 → Fin 4, sketchTensorLeft sk c 0 iL =
          if iL = 0 then (Real.sqrt 2) ^ (prefixSites 2 c.1).card else 0 := fun iL ↦ by
        rw [sketchTensorLeft_apply]; dsimp [sk]; rw [Matrix.one_mul, Matrix.trace_piKronecker]
        by_cases hi : iL = 0
        · subst hi; simp [htr, ← Complex.ofReal_pow]
        · obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hi
          have hne : iL l₀ ≠ 0 := hl₀
          rw [Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [htr, hne]), Complex.zero_re,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      rw [Finset.sum_eq_single 0
        (fun iL _ hiL ↦ by rw [hst iL, ite_eq_right_iff.mpr fun h ↦ absurd h hiL, zero_mul])
        (by simp)]
      simp only [hst, ↓reduceIte, ttPrefixTensor_def, Pi.zero_apply]
      have hpref : ∀ (m : ℕ) (hm : m ≤ 2),
          G.prefixMat m hm (fun _ ↦ 0) 0 0 = (1 / Real.sqrt 2) ^ m := fun m hm ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply, Fin.sum_univ_one,
            ih (Nat.le_of_succ_le hm), TensorTrain.TTDecomposition.slice_apply]; simp [G, pow_succ]
      have hpm : hTT.G.prefixMat c.1 (Nat.le_of_lt_succ c.2)
          (fun l ↦ if h : l ∈ prefixSites 2 c.1 then (0 : Fin 4) else 0) ⟨0, by decide⟩ 0 =
          (1 / Real.sqrt 2) ^ c.1 := by
        convert hpref c.1 (Nat.le_of_lt_succ c.2) using 2; ext l; split_ifs <;> rfl
      have hcard : (prefixSites 2 c.1).card = c.1 :=
        Finset.card_eq_of_bijective (fun a ha ↦ (⟨a, by omega⟩ : Fin 2))
          (fun ⟨b, hb⟩ hm ↦ ⟨b, mem_prefixSites.mp hm, rfl⟩)
          (fun a ha ↦ mem_prefixSites.mpr ha) (fun _ _ _ _ h ↦ congrArg Fin.val h)
      rw [hpm, hcard, ← mul_pow, mul_one_div_cancel (by positivity), one_pow]
  have hinj : ∀ c : Fin 3, 0 < c.1 → c.1 < 2 → Function.Injective (sketchZ ρ sk c)ᵀ.mulVec :=
    fun c _ _ ↦ by
      have hZ1 : sketchZ ρ sk c = 1 := by
        ext ζ' μ; rw [Subsingleton.elim ζ' 0, Subsingleton.elim μ 0]
        simp [sketchZ_apply, leftObs_def, rightObs_def, sk, hρ.trace]
      rw [hZ1, Matrix.transpose_one]; exact fun x y h ↦ by simpa using h
  have hL_eq : mergedBlockLen 1 = 1 := by
    rw [mergedBlockLen_def, Nat.clog_one_right]; decide
  have hsq : (mergedBlockLen 1) ^ 2 < 2 := by rw [hL_eq]; decide
  have hn_eq : 2 * mergedBlockLen 1 + 0 * (mergedBlockLen 1 + 1) = 2 := by
    rw [hL_eq]
  have hfull : ∀ j : Fin (2 + 0),
      Function.Injective (corePhysMat ((mergedTT hn_eq hTT.G).cores j)).mulVec := fun j ↦ by
    have hlen1 : mergedLen 2 0 (mergedBlockLen 1) j = 1 := by
      simp [mergedLen_def, hL_eq, j.2]
    have : ∀ c : Fin (2 + 0 + 1), NeZero (mergedRank r hn_eq c) := fun c ↦
      ⟨by rw [mergedRank_apply]; exact NeZero.ne _⟩
    have hr0_1 : mergedRank r hn_eq j.castSucc = 1 := by simp [r]
    have hr1_1 : mergedRank r hn_eq j.succ = 1 := by simp [r]
    let z0 : Fin (mergedRank r hn_eq j.castSucc) := ⟨0, by rw [hr0_1]; decide⟩
    let z1 : Fin (mergedRank r hn_eq j.succ) := ⟨0, by rw [hr1_1]; decide⟩
    let sIdx : Fin (4 ^ mergedLen 2 0 (mergedBlockLen 1) j) := tuplePhysEquiv _ 0
    have hval : corePhysMat ((mergedTT hn_eq hTT.G).cores j) sIdx (z0, z1) ≠ 0 := by
      rw [corePhysMat_apply, mergedTT_cores_apply, mergeCore_apply, Equiv.symm_apply_apply]
      have hm1 : ∀ {t : ℕ} (ht : t = 1) {rSeg : Fin (t + 1) → ℕ}
          (T : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ)
          (u : Fin t → Fin 4) (α : Fin (rSeg 0)) (β : Fin (rSeg (Fin.last t))),
          T.prefixMat t le_rfl u α β =
            T.cores ⟨0, ht ▸ Nat.zero_lt_one⟩ (Fin.cast (congrArg rSeg (Fin.ext rfl)) α)
              (u ⟨0, ht ▸ Nat.zero_lt_one⟩)
              (Fin.cast (congrArg rSeg (Fin.ext (by simp [ht]))) β) := by
        intro t ht rSeg T u α β
        subst ht
        rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_zero,
          Matrix.one_mul, TensorTrain.TTDecomposition.slice_apply]
        rfl
      refine ne_of_eq_of_ne (hm1 hlen1 _ _ _ _) ?_
      rw [restrictTT_cores_apply]
      dsimp only [hTT, G]
      refine ne_of_eq_of_ne (TensorTrain.TTDecomposition.cores_ofOuterProd _ _ _ _ _) ?_
      simp
    intro x y hxy
    have hs := congr_fun hxy sIdx
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hs
    have hsL : ∀ a : Fin (mergedRank r hn_eq j.castSucc), a = z0 := fun a ↦
      Fin.ext (by have hlt : a.1 < 1 := Nat.lt_of_lt_of_eq a.2 hr0_1; omega)
    have hsR : ∀ b : Fin (mergedRank r hn_eq j.succ), b = z1 := fun b ↦
      Fin.ext (by have hlt : b.1 < 1 := Nat.lt_of_lt_of_eq b.2 hr1_1; omega)
    have hsL_sum (f : Fin (mergedRank r hn_eq j.castSucc) → ℝ) : (∑ a, f a) = f z0 :=
      Fintype.sum_eq_single z0 fun a ha ↦ absurd (hsL a) ha
    have hsR_sum (g : Fin (mergedRank r hn_eq j.succ) → ℝ) : (∑ b, g b) = g z1 :=
      Fintype.sum_eq_single z1 fun b hb ↦ absurd (hsR b) hb
    simp_rw [hsL_sum, hsR_sum] at hs
    have h0 : x (z0, z1) = y (z0, z1) := mul_left_cancel₀ hval hs
    ext ⟨a, b⟩
    rw [hsL a, hsR b, h0]
  let W : ℕ := max 1 (Nat.ceil (2 * Real.log (12 * ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 / (1 / 2))))
  let B : ℕ := max 1 (Nat.ceil (512 * ((2 : ℕ) : ℝ) ^ 2 *
    (localConstG hTT.G) ^ (2 * mergedBlockLen 1) *
    (ttCoreCondConst (mergedTT hn_eq hTT.G)) ^ 2 * shadowConst 1 1 * ((1 : ℕ) : ℝ) ^ 2 *
    (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4) / (1 / 2 : ℝ) ^ 2))
  have hW_ne : NeZero W := ⟨by simp [W]⟩
  have hW_ge : 2 * Real.log (12 * ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 / (1 / 2)) ≤ (W : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hB_ge : 512 * ((2 : ℕ) : ℝ) ^ 2 * (localConstG hTT.G) ^ (2 * mergedBlockLen 1) *
      (ttCoreCondConst (mergedTT hn_eq hTT.G)) ^ 2 * shadowConst 1 1 * ((1 : ℕ) : ℝ) ^ 2 *
      (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4) / (1 / 2 : ℝ) ^ 2 ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hprob := informal_global_sample_complexity (W := W) (B := B) (D₁ := 1) (r_max := 1)
    (a := 2) (b := 0) (D₂ := 1) (ε := 1 / 2) (δ := 1 / 2) le_rfl (le_max_left 1 _) hn_eq
    (by decide) hρ (fun _ ↦ le_rfl) hTT sk hloc hgauge hinj hfull (by norm_num) (by norm_num)
    (by norm_num) hW_ge hB_ge
  have hprob' :
      1 - (1 / 2 : ℝ) ≤
        (Measure.pi fun _ : Fin W ↦
          Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
          {batches | ‖sketchTomographyState sk batches - ρ‖ / ‖ρ‖ ≤ (1 / 2 : ℝ) ∧
            ‖ρ - sketchTomographyState sk batches‖ < (1 / 2 : ℝ)} := by
    refine hprob.trans (measureReal_mono ?_)
    intro batches hlt
    have hrho1 : ‖ρ‖ = 1 := by
      have h1 : ‖ρ‖ ^ 2 = 1 := by
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
        simp only [ρ, ketbra_apply, ψ]
        rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [hx]) (by simp),
          Finset.sum_eq_single 0 (fun y _ hy ↦ by simp [hy]) (by simp)]
        simp
      nlinarith [norm_nonneg ρ]
    refine ⟨?_, hlt⟩
    rw [hrho1, div_one, norm_sub_rev]
    exact hlt.le
  exact ⟨2, W, B, 1, 1, 2, 0, hW_ne, ρ, hρ, r, hr_ne, hTT, sk, hn_eq, 1, 1 / 2, 1 / 2,
    le_rfl, le_max_left 1 _, hsq, by decide, fun _ ↦ le_rfl, hloc, hgauge, hinj, hfull,
    by norm_num, by norm_num, by norm_num, by norm_num, hW_ge, hB_ge, hprob'⟩

end Papers.arxiv_2512_03333

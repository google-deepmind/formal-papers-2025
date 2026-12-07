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

public import Papers.arxiv_2511_03708.Variational.System

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Parameter and Batch-Budget Monotonicity of the Optimal Exponent

Formalizes the monotonicity properties of the variational objective `psiStd` and the optimal
regret-inflation exponent `optExpStd` with respect to dimension `d`, Hölder smoothness `β`, and
batch budget `M`:

1. **Parameter monotonicity (`Section 3.5`)**: Increasing `d` or decreasing `β` enlarges the
   feasible rate-exponent interval `gammaInterval d β`, so `psiStd` and `optExpStd` are monotone
   nondecreasing in `d` (`psiStd_mono_d`, `optExpStd_mono_d`) and antitone in `β`
   (`psiStd_anti_beta`, `optExpStd_anti_beta`).
2. **Batch-budget strict monotonicity (`Section 6.2`)**: Evaluates
   `optExpStd d 1 β = 1` and proves strict decrease `optExpStd d (M + 1) β < optExpStd d M β`
   for all `1 ≤ M ≤ 4` (`prop_monot`) under standard Lean axioms (`propext`, `Classical.choice`,
   `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_03708.gammaInterval_mono_d`,
  `Papers.arxiv_2511_03708.psiStd_mono_d`,
  `Papers.arxiv_2511_03708.optExpStd_mono_d`
- `Papers.arxiv_2511_03708.gammaInterval_anti_beta`,
  `Papers.arxiv_2511_03708.psiStd_anti_beta`,
  `Papers.arxiv_2511_03708.optExpStd_anti_beta`
- `Papers.arxiv_2511_03708.optExpStd_one`,
  `Papers.arxiv_2511_03708.prop_monot`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 3.5 (lines 645–662): monotonicity of `ψ_M^\star` in `d` and `β` via inclusion of the
  allowable `γ`-intervals.
- Section 6.2 (`Proposition 7`, lines 1941–1952) and Appendix B.2.3
  (lines 2628–2693): strict decrease `ψ_{M+1}^\star < ψ_M^\star` for
  `M ≤ 4`.

## Formalization Notes

- In Appendix B.2.3 (`main.tex`, lines 2669 and 2685–2690), the proof writes `S_n(\gamma_{\max})`
  (defined earlier in Appendix B.2 as the inverse-power sum `\sum_{k=0}^{n-1} \gamma_{\max}^{-k}`)
  where the positive-power geometric sum `geomPoly` (`\sum_{k=0}^{n-1} \gamma_{\max}^k`) is
  intended (with `S_{M-2}(\gamma_{\max})` at line 2669 corresponding to
  `geomPoly (M - 1) (gMax d β)`). Proposition 7 itself holds as stated for all
  `1 ≤ M ≤ 4`.
-/

public section

open Optimization Real Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2511_03708

/-! ### Parameter monotonicity in `d` and `β` (`Section 3.5`) -/

section ParameterMonotonicity

/-- Increasing the ambient dimension `d` enlarges the feasible rate-exponent interval
`gammaInterval d β`. -/
theorem gammaInterval_mono_d {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd : d₁ ≤ d₂) {β : ℝ}
    (hβ0 : 0 < β) :
    gammaInterval d₁ β ⊆ gammaInterval d₂ β := by
  intro g hg
  rw [gammaInterval_def] at hg ⊢
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (by omega)
  have hd_le : (d₁ : ℝ) ≤ d₂ := by exact_mod_cast hd
  have hden1 : 0 < 2 * β + (d₁ : ℝ) := by positivity
  have hden2 : 0 < 2 * β + (d₂ : ℝ) := by linarith
  have hgmin : gMin d₂ β ≤ gMin d₁ β := by
    rw [gMin_def, gMin_def]
    exact div_le_div_of_nonneg_left hβ0.le hden1 (by linarith)
  have hgmax : gMax d₁ β ≤ gMax d₂ β := by
    rw [gMax_def, gMax_def, div_le_div_iff₀ hden1 hden2]
    nlinarith
  exact ⟨hgmin.trans hg.1, hg.2.trans hgmax⟩

/-- Increasing the Hölder smoothness `β` shrinks the feasible rate-exponent interval
`gammaInterval d β`. -/
theorem gammaInterval_anti_beta {d : ℕ} (hd : 1 ≤ d) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ : β₁ ≤ β₂) :
    gammaInterval d β₂ ⊆ gammaInterval d β₁ := by
  intro g hg
  rw [gammaInterval_def] at hg ⊢
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden1 : 0 < 2 * β₁ + (d : ℝ) := by positivity
  have hden2 : 0 < 2 * β₂ + (d : ℝ) := by linarith
  have hgmin : gMin d β₁ ≤ gMin d β₂ := by
    rw [gMin_def, gMin_def, div_le_div_iff₀ hden1 hden2]
    nlinarith
  have hgmax : gMax d β₂ ≤ gMax d β₁ := by
    rw [gMax_def, gMax_def, div_le_div_iff₀ hden2 hden1]
    nlinarith
  exact ⟨hgmin.trans hg.1, hg.2.trans hgmax⟩

private lemma psiStd_le_of_gammaInterval_subset {d₁ d₂ M : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hM : 1 ≤ M) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hsub : gammaInterval d₁ β₁ ⊆ gammaInterval d₂ β₂)
    (u : EuclideanSpace ℝ (Fin (M - 1))) :
    psiStd d₁ M β₁ u ≤ psiStd d₂ M β₂ u := by
  have hne1 := nonempty_marginKnowledgeSet d₁ β₁
  have hcomp1 := isCompact_marginKnowledgeSet d₁ β₁
  have hne2 := nonempty_marginKnowledgeSet d₂ β₂
  have hcomp2 := isCompact_marginKnowledgeSet d₂ β₂
  rw [psiStd_def, psiStd_def,
    psiObj_eq_supEnvelope hd₁ hM hβ₁ hne1 hcomp1 Subset.rfl u,
    psiObj_eq_supEnvelope hd₂ hM hβ₂ hne2 hcomp2 Subset.rfl u,
    Optimization.supEnvelope_le_iff (paramSet_nonempty hM hne1)
      (paramSet_isCompact hM hβ₁ hcomp1 Subset.rfl)
      (continuousOn_branchPayoff hd₁ hM hβ₁ Subset.rfl u)]
  intro p hp
  by_cases htop : p.2 = ⊤
  · have hp1 : p.1 = ⟨0, hM⟩ := by
      rw [paramSet_def] at hp
      rcases hp with ⟨_, _, hne⟩ | ⟨hp1, _⟩
      · exact (hne htop).elim
      · exact Set.mem_singleton_iff.mp hp1
    let q : Fin M × ℝ≥0∞ := (⟨0, hM⟩, ⊤)
    have hq_mem : q ∈ paramSet M hM (marginKnowledgeSet d₂ β₂) := by
      rw [paramSet_def]
      exact Or.inr ⟨rfl, by dsimp [q]; simp [marginKnowledgeSet_def], rfl⟩
    have hp_val : branchPayoff d₁ M β₁ p u = uExt M u 1 := by
      rw [branchPayoff_def, hp1, htop, etaBranch_zero_top hM β₁ u, EReal.toReal_coe,
        oracleExponent_top, sub_zero]
    have hq_val : branchPayoff d₂ M β₂ q u = uExt M u 1 := by
      rw [branchPayoff_def, etaBranch_zero_top hM β₂ u, EReal.toReal_coe,
        oracleExponent_top, sub_zero]
    rw [hp_val, ← hq_val]
    exact Optimization.le_supEnvelope (paramSet_isCompact hM hβ₂ hcomp2 Subset.rfl)
      (continuousOn_branchPayoff hd₂ hM hβ₂ Subset.rfl u) hq_mem
  · have hpK : p.2 ∈ marginKnowledgeSet d₁ β₁ := by
      rw [paramSet_def] at hp
      rcases hp with ⟨_, hK, _⟩ | ⟨_, hK, _⟩ <;> exact hK
    have hp_le : p.2 ≤ ENNReal.ofReal ((d₁ : ℝ) / β₁) := by
      rw [marginKnowledgeSet_def] at hpK
      rcases hpK with ⟨_, hle⟩ | ht
      · exact hle
      · exact (htop (Set.mem_singleton_iff.mp ht)).elim
    have hg₁ : batchGamma d₁ β₁ p.2 ∈ gammaInterval d₁ β₁ :=
      batchGamma_mem_gammaInterval hd₁ hβ₁ hp_le
    have hg₂ : batchGamma d₁ β₁ p.2 ∈ gammaInterval d₂ β₂ := hsub hg₁
    let α₂ := alphaOfGamma d₂ β₂ (batchGamma d₁ β₁ p.2)
    have hα₂_le : α₂ ≤ ENNReal.ofReal ((d₂ : ℝ) / β₂) := alphaOfGamma_le hd₂ hβ₂ hg₂
    have hα₂_ne : α₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hα₂_le
    have hα₂_K : α₂ ∈ marginKnowledgeSet d₂ β₂ := by
      rw [marginKnowledgeSet_def]; exact Or.inl ⟨zero_le, hα₂_le⟩
    have hq_mem : (p.1, α₂) ∈ paramSet M hM (marginKnowledgeSet d₂ β₂) := by
      rw [paramSet_def]; exact Or.inl ⟨Set.mem_univ _, hα₂_K, hα₂_ne⟩
    have heq_pay : branchPayoff d₁ M β₁ p u = branchPayoff d₂ M β₂ (p.1, α₂) u := by
      rw [branchPayoff_def, branchPayoff_def, etaBranch_of_ne_top _ _ htop,
        etaBranch_of_ne_top _ _ hα₂_ne, EReal.toReal_coe, EReal.toReal_coe,
        oracleExponent_def, oracleExponent_def,
        ite_eq_right_iff.mpr fun h ↦ (htop h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hα₂_ne h).elim]
      dsimp [α₂]
      rw [batchGamma_alphaOfGamma hd₂ hβ₂ hg₂]
    rw [heq_pay]
    exact Optimization.le_supEnvelope (paramSet_isCompact hM hβ₂ hcomp2 Subset.rfl)
      (continuousOn_branchPayoff hd₂ hM hβ₂ Subset.rfl u) hq_mem

private lemma optExpStd_le_of_gammaInterval_subset {d₁ d₂ M : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hM : 1 ≤ M) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hsub : gammaInterval d₁ β₁ ⊆ gammaInterval d₂ β₂) :
    optExpStd d₁ M β₁ ≤ optExpStd d₂ M β₂ := by
  obtain ⟨u, hu, _, hopt₂⟩ := exists_isMinOn_psiObj hd₂ hM hβ₂
    (nonempty_marginKnowledgeSet d₂ β₂) (isCompact_marginKnowledgeSet d₂ β₂) Subset.rfl
  have hle₁ := optExp_le_psiObj_of_mem_uGrid hd₁ hM hβ₁
    (nonempty_marginKnowledgeSet d₁ β₁) (isCompact_marginKnowledgeSet d₁ β₁) Subset.rfl hu
  have hle_psi := psiStd_le_of_gammaInterval_subset hd₁ hd₂ hM hβ₁ hβ₂ hsub u
  rw [optExpStd_def, optExpStd_def, ← hopt₂]
  rw [psiStd_def, psiStd_def] at hle_psi
  exact hle₁.trans hle_psi

/-- Pointwise monotonicity of `psiStd d M β u` in dimension `d` (`Section 3.5`). -/
theorem psiStd_mono_d {d₁ d₂ M : ℕ} (hd₁ : 1 ≤ d₁) (hd : d₁ ≤ d₂) (hM : 1 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    psiStd d₁ M β u ≤ psiStd d₂ M β u :=
  psiStd_le_of_gammaInterval_subset hd₁ (hd₁.trans hd) hM hβ0 hβ0
    (gammaInterval_mono_d hd₁ hd hβ0) u

/-- Monotonicity of the optimal exponent `optExpStd d M β` in dimension `d` (`Section 3.5`). -/
theorem optExpStd_mono_d {d₁ d₂ M : ℕ} (hd₁ : 1 ≤ d₁) (hd : d₁ ≤ d₂) (hM : 1 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) :
    optExpStd d₁ M β ≤ optExpStd d₂ M β :=
  optExpStd_le_of_gammaInterval_subset hd₁ (hd₁.trans hd) hM hβ0 hβ0
    (gammaInterval_mono_d hd₁ hd hβ0)

/-- Pointwise antitonicity of `psiStd d M β u` in smoothness `β` (`Section 3.5`). -/
theorem psiStd_anti_beta {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ : β₁ ≤ β₂) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    psiStd d M β₂ u ≤ psiStd d M β₁ u :=
  psiStd_le_of_gammaInterval_subset hd hd hM (hβ₁.trans_le hβ) hβ₁
    (gammaInterval_anti_beta hd hβ₁ hβ) u

/-- Antitonicity of the optimal exponent `optExpStd d M β` in smoothness `β` (`Section 3.5`). -/
theorem optExpStd_anti_beta {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ : β₁ ≤ β₂) :
    optExpStd d M β₂ ≤ optExpStd d M β₁ :=
  optExpStd_le_of_gammaInterval_subset hd hd hM (hβ₁.trans_le hβ) hβ₁
    (gammaInterval_anti_beta hd hβ₁ hβ)

end ParameterMonotonicity

/-! ### Batch-budget strict monotonicity (`prop_monot`, `1 ≤ M ≤ 4`) -/

section BatchBudgetMonotonicity

/-- Exact evaluation `optExpStd d 1 β = 1` for a single batch (`M = 1`). -/
theorem optExpStd_one {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) :
    optExpStd d 1 β = 1 := by
  have hne := nonempty_marginKnowledgeSet d β
  have hcomp := isCompact_marginKnowledgeSet d β
  have hpsi_one :
      ∀ u : EuclideanSpace ℝ (Fin (1 - 1)), psiObj d 1 β (marginKnowledgeSet d β) u = 1 :=
    fun u ↦ by
      rw [psiObj_eq_supEnvelope hd le_rfl hβ0 hne hcomp Subset.rfl u]
      refine le_antisymm ?_ ?_
      · rw [Optimization.supEnvelope_le_iff (paramSet_nonempty le_rfl hne)
          (paramSet_isCompact le_rfl hβ0 hcomp Subset.rfl)
          (continuousOn_branchPayoff hd le_rfl hβ0 Subset.rfl u)]
        intro p hp
        by_cases htop : p.2 = ⊤
        · have hp1 : p.1 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          rw [branchPayoff_def, hp1, htop, etaBranch_zero_top Nat.zero_lt_one β u,
            EReal.toReal_coe, oracleExponent_top, sub_zero, uExt_M le_rfl]
        · have hpK : p.2 ∈ marginKnowledgeSet d β := by
            rw [paramSet_def] at hp
            rcases hp with ⟨_, hK, _⟩ | ⟨_, hK, _⟩ <;> exact hK
          have hp_le : p.2 ≤ ENNReal.ofReal ((d : ℝ) / β) := by
            rw [marginKnowledgeSet_def] at hpK
            rcases hpK with ⟨_, hle⟩ | ht
            · exact hle
            · exact (htop (Set.mem_singleton_iff.mp ht)).elim
          have hg_Ioo :=
            gammaInterval_subset_Ioo hd hβ0 (batchGamma_mem_gammaInterval hd hβ0 hp_le)
          have hp1 : p.1 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          rw [branchPayoff_def, hp1, etaBranch_of_ne_top _ _ htop, EReal.toReal_coe,
            oracleExponent_def, ite_eq_right_iff.mpr fun h ↦ (htop h).elim,
            etaBranchOfGamma_def, hFun_eq_inv_geomPoly hg_Ioo.2.ne]
          simp [geomPoly_def]
      · have htop_mem : ((⟨0, Nat.zero_lt_one⟩ : Fin 1), (⊤ : ℝ≥0∞)) ∈
            paramSet 1 le_rfl (marginKnowledgeSet d β) := by
          rw [paramSet_def]
          exact Or.inr ⟨rfl, by simp [marginKnowledgeSet_def], rfl⟩
        have hle := Optimization.le_supEnvelope (paramSet_isCompact le_rfl hβ0 hcomp Subset.rfl)
          (continuousOn_branchPayoff hd le_rfl hβ0 Subset.rfl u) htop_mem
        simpa [branchPayoff_def, etaBranch_zero_top Nat.zero_lt_one β u, EReal.toReal_coe,
          uExt_M le_rfl] using hle
  obtain ⟨u, _, _, hopt⟩ := exists_isMinOn_psiObj hd le_rfl hβ0 hne hcomp Subset.rfl
  rw [optExpStd_def, ← hopt, hpsi_one u]

private noncomputable def hDiff (M : ℕ) (g : ℝ) : ℝ :=
  g ^ M / (geomPoly M g * geomPoly (M + 1) g)

private lemma hFun_sub_hFun_eq_hDiff {M : ℕ} (hM : 1 ≤ M) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    hFun M g - hFun (M + 1) g = hDiff M g := by
  rw [hDiff, hFun_eq_inv_geomPoly hg1.ne, hFun_eq_inv_geomPoly hg1.ne]
  have hp1 : 0 < geomPoly M g := by linarith [geomPoly_pos hM hg0]
  have hp2 : 0 < geomPoly (M + 1) g := by linarith [geomPoly_pos (by omega : 1 ≤ M + 1) hg0]
  have hsucc : geomPoly (M + 1) g = geomPoly M g + g ^ M := by
    rw [geomPoly_def (M + 1), Finset.sum_range_succ, ← geomPoly_def M]
  rw [eq_div_iff (mul_pos hp1 hp2).ne']
  calc ((geomPoly M g)⁻¹ - (geomPoly (M + 1) g)⁻¹) * (geomPoly M g * geomPoly (M + 1) g)
      = ((geomPoly M g)⁻¹ * geomPoly M g) * geomPoly (M + 1) g -
          geomPoly M g * ((geomPoly (M + 1) g)⁻¹ * geomPoly (M + 1) g) := by ring
    _ = geomPoly (M + 1) g - geomPoly M g := by
          rw [inv_mul_cancel₀ hp1.ne', inv_mul_cancel₀ hp2.ne', one_mul, mul_one]
    _ = g ^ M := by linarith [hsucc]

private lemma hDiff_nonneg {M : ℕ} (hM : 1 ≤ M) {g : ℝ} (hg0 : 0 ≤ g) :
    0 ≤ hDiff M g := by
  rw [hDiff]
  have hp1 : 0 < geomPoly M g := by linarith [geomPoly_pos hM hg0]
  have hp2 : 0 < geomPoly (M + 1) g := by linarith [geomPoly_pos (by omega : 1 ≤ M + 1) hg0]
  exact div_nonneg (pow_nonneg hg0 M) (mul_nonneg hp1.le hp2.le)

private lemma monotoneOn_hDiff {M : ℕ} (hM2 : 2 ≤ M) (hM4 : M ≤ 4) :
    MonotoneOn (hDiff M) (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hM1 : 1 ≤ M := by omega
  rw [hDiff, hDiff]
  have hpa1 : 0 < geomPoly M a := by linarith [geomPoly_pos hM1 ha.1]
  have hpa2 : 0 < geomPoly (M + 1) a := by linarith [geomPoly_pos (by omega : 1 ≤ M + 1) ha.1]
  have hpb1 : 0 < geomPoly M b := by linarith [geomPoly_pos hM1 hb.1]
  have hpb2 : 0 < geomPoly (M + 1) b := by linarith [geomPoly_pos (by omega : 1 ≤ M + 1) hb.1]
  rw [div_le_div_iff₀ (mul_pos hpa1 hpa2) (mul_pos hpb1 hpb2)]
  suffices 0 ≤ b ^ M * (geomPoly M a * geomPoly (M + 1) a) -
      a ^ M * (geomPoly M b * geomPoly (M + 1) b) by linarith
  have ha0 : 0 ≤ a := ha.1
  have hb0 : 0 ≤ b := hb.1
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
  have hab_le1 : a * b ≤ 1 := by nlinarith [ha.2, hb.2]
  have hab_nn : 0 ≤ a * b := mul_nonneg ha0 hb0
  rcases (by omega : M = 2 ∨ M = 3 ∨ M = 4) with rfl | rfl | rfl
  · simp only [geomPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
    have hid : b ^ 2 * ((0 + a ^ 0 + a ^ 1) * (0 + a ^ 0 + a ^ 1 + a ^ 2)) -
          a ^ 2 * ((0 + b ^ 0 + b ^ 1) * (0 + b ^ 0 + b ^ 1 + b ^ 2)) =
        (b - a) * ((a + b) + a * b * (2 - a * b)) := by ring
    rw [hid]
    exact mul_nonneg hsub (add_nonneg (by linarith) (mul_nonneg hab_nn (by linarith)))
  · simp only [geomPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
    have hid : b ^ 3 * ((0 + a ^ 0 + a ^ 1 + a ^ 2) * (0 + a ^ 0 + a ^ 1 + a ^ 2 + a ^ 3)) -
          a ^ 3 * ((0 + b ^ 0 + b ^ 1 + b ^ 2) * (0 + b ^ 0 + b ^ 1 + b ^ 2 + b ^ 3)) =
        (b - a) * ((a ^ 2 + a * b + b ^ 2) +
          a * b * (a + b) * (2 - (a * b) ^ 2) +
          (a * b) ^ 2 * (3 - 2 * (a * b))) := by ring
    rw [hid]
    have hab2_le1 : (a * b) ^ 2 ≤ 1 := pow_le_one₀ hab_nn hab_le1
    refine mul_nonneg hsub (add_nonneg (add_nonneg (by positivity) ?_) ?_)
    · exact mul_nonneg (mul_nonneg hab_nn (by linarith)) (by linarith)
    · exact mul_nonneg (sq_nonneg _) (by linarith)
  · simp only [geomPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
    have hid : b ^ 4 * ((0 + a ^ 0 + a ^ 1 + a ^ 2 + a ^ 3) *
            (0 + a ^ 0 + a ^ 1 + a ^ 2 + a ^ 3 + a ^ 4)) -
          a ^ 4 * ((0 + b ^ 0 + b ^ 1 + b ^ 2 + b ^ 3) *
            (0 + b ^ 0 + b ^ 1 + b ^ 2 + b ^ 3 + b ^ 4)) =
        (b - a) * ((a + b) * (a ^ 2 + b ^ 2) +
          a * b * (a ^ 2 + a * b + b ^ 2) * (2 - (a * b) ^ 3) +
          (a * b) ^ 2 * (a + b) * (3 - 2 * (a * b) ^ 2) +
          (a * b) ^ 3 * (4 - 3 * (a * b))) := by ring
    rw [hid]
    have hab2_le1 : (a * b) ^ 2 ≤ 1 := pow_le_one₀ hab_nn hab_le1
    have hab3_le1 : (a * b) ^ 3 ≤ 1 := pow_le_one₀ hab_nn hab_le1
    refine mul_nonneg hsub (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_)
    · exact mul_nonneg (by linarith) (by positivity)
    · exact mul_nonneg (mul_nonneg hab_nn (by positivity)) (by linarith)
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
    · exact mul_nonneg (pow_nonneg hab_nn 3) (by linarith)

private lemma monotoneOn_div_geomPoly_sq {M : ℕ} (hM2 : 2 ≤ M) (hM4 : M ≤ 4) :
    MonotoneOn (fun g ↦ g ^ (M - 1) / (geomPoly M g) ^ 2) (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hM1 : 1 ≤ M := by omega
  have hpa : 0 < geomPoly M a := by linarith [geomPoly_pos hM1 ha.1]
  have hpb : 0 < geomPoly M b := by linarith [geomPoly_pos hM1 hb.1]
  rw [div_le_div_iff₀ (sq_pos_of_pos hpa) (sq_pos_of_pos hpb)]
  suffices 0 ≤ b ^ (M - 1) * (geomPoly M a) ^ 2 - a ^ (M - 1) * (geomPoly M b) ^ 2 by linarith
  have ha0 : 0 ≤ a := ha.1
  have hb0 : 0 ≤ b := hb.1
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
  have hab_le1 : a * b ≤ 1 := by nlinarith [ha.2, hb.2]
  have hab_nn : 0 ≤ a * b := mul_nonneg ha0 hb0
  rcases (by omega : M = 2 ∨ M = 3 ∨ M = 4) with rfl | rfl | rfl
  · simp only [geomPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
    have hid : b ^ 1 * (0 + a ^ 0 + a ^ 1) ^ 2 - a ^ 1 * (0 + b ^ 0 + b ^ 1) ^ 2 =
        (b - a) * (1 - a * b) := by ring
    rw [hid]
    exact mul_nonneg hsub (by linarith)
  · simp only [geomPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
    have hid : b ^ 2 * (0 + a ^ 0 + a ^ 1 + a ^ 2) ^ 2 -
          a ^ 2 * (0 + b ^ 0 + b ^ 1 + b ^ 2) ^ 2 =
        (b - a) * (1 - a * b) * ((a + b) * (1 + a * b) + 2 * (a * b)) := by ring
    rw [hid]
    refine mul_nonneg (mul_nonneg hsub (by linarith)) ?_
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  · simp only [geomPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
    have hid : b ^ 3 * (0 + a ^ 0 + a ^ 1 + a ^ 2 + a ^ 3) ^ 2 -
          a ^ 3 * (0 + b ^ 0 + b ^ 1 + b ^ 2 + b ^ 3) ^ 2 =
        (b - a) * (1 - a * b) *
          ((a ^ 2 + a * b + b ^ 2) * (1 + a * b + (a * b) ^ 2) +
            2 * (a * b) * (a + b) * (1 + a * b) + 3 * (a * b) ^ 2) := by ring
    rw [hid]
    refine mul_nonneg (mul_nonneg hsub (by linarith)) (add_nonneg (add_nonneg ?_ ?_) ?_)
    · exact mul_nonneg (by positivity) (by positivity)
    · exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    · positivity

private lemma uExt_optGridStd_succ_M_ge {d M : ℕ} (hd : 1 ≤ d) (hM2 : 2 ≤ M) (hM4 : M ≤ 4)
    {β : ℝ} (hβ0 : 0 < β) (hu1 : optExpStd d M β ≤ optExpStd d (M + 1) β) :
    ∀ k : ℕ, 1 ≤ k → k ≤ M →
      uExt M (optGridStd d M β) k - geomPoly (k - 1) (gMax d β) * hDiff M (gMax d β) ≤
        uExt (M + 1) (optGridStd d (M + 1) β) k := by
  have hM1 : 1 ≤ M := by omega
  set g := gMax d β
  have hg_lt1 : g < 1 := gMax_lt_one hd hβ0
  have hg_pos : 0 < g := (gMin_pos hd hβ0).trans (gMin_lt_gMax_of_pos hd hβ0)
  have hdiff_nn : 0 ≤ hDiff M g := hDiff_nonneg hM1 hg_pos.le
  intro k hk1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  induction r with
  | zero =>
    intro _
    simp only [Nat.sub_self, geomPoly_def, Finset.range_zero, Finset.sum_empty, zero_mul,
      sub_zero]
    rw [uExt_optGridStd_one hd hM2 hβ0, uExt_optGridStd_one hd (by omega : 2 ≤ M + 1) hβ0]
    exact hu1
  | succ r ih =>
    intro hrM
    have ih_r := ih (by omega) (by omega)
    have hsys_M1 := uExt_optGridStd_eq_add_phiM hd (by omega : 2 ≤ M + 1) hβ0
      (m := r + 1 + 1) (by omega) (by omega)
    have hsys_M := uExt_optGridStd_eq_add_phiM hd hM2 hβ0
      (m := r + 1 + 1) (by omega) hrM
    simp only [Nat.add_sub_cancel] at hsys_M1 hsys_M ⊢
    set x_next := uExt (M + 1) (optGridStd d (M + 1) β) (r + 1)
    set x_cur := uExt M (optGridStd d M β) (r + 1)
    set γ := gammaStar d (M + 1) β x_next
    have hγ_mem : γ ∈ gammaInterval d β :=
      gammaStar_mem_gammaInterval hd (by omega : 1 ≤ M + 1) hβ0 x_next
    have hγ_Ioo := gammaInterval_subset_Ioo hd hβ0 hγ_mem
    have hγ_le_g : γ ≤ g := by rw [gammaInterval_def] at hγ_mem; exact hγ_mem.2
    have hphi_M1 : phiM d (M + 1) β x_next = γ * x_next + hFun (M + 1) γ :=
      phiM_eq_eval_gammaStar hd (by omega : 1 ≤ M + 1) hβ0 x_next
    have hphi_M_le : phiM d M β x_cur ≤ γ * x_cur + hFun M γ :=
      phiM_le_of_mem_gammaInterval hd hM1 hβ0 x_cur hγ_mem
    have hh_sub : hFun M γ - hDiff M g ≤ hFun (M + 1) γ := by
      have hm := monotoneOn_hDiff hM2 hM4 ⟨hγ_Ioo.1.le, hγ_Ioo.2.le⟩ ⟨hg_pos.le, hg_lt1.le⟩
        hγ_le_g
      have hsub_eq := hFun_sub_hFun_eq_hDiff hM1 hγ_Ioo.1.le hγ_Ioo.2
      linarith
    have hgp_nn : 0 ≤ geomPoly r g := by
      rw [geomPoly_def]
      exact Finset.sum_nonneg fun j _ ↦ pow_nonneg hg_pos.le j
    have hmul_x : γ * x_cur - g * (geomPoly r g * hDiff M g) ≤ γ * x_next := by
      have h1 : γ * (x_cur - geomPoly r g * hDiff M g) ≤ γ * x_next :=
        mul_le_mul_of_nonneg_left (by simpa using ih_r) hγ_Ioo.1.le
      have h2 : γ * (geomPoly r g * hDiff M g) ≤ g * (geomPoly r g * hDiff M g) :=
        mul_le_mul_of_nonneg_right hγ_le_g (mul_nonneg hgp_nn hdiff_nn)
      linarith
    have hgp_step : 1 + g * geomPoly r g = geomPoly (r + 1) g := by
      rw [geomPoly_def (r + 1), Finset.sum_range_succ', pow_zero, geomPoly_def r, Finset.mul_sum]
      simp_rw [← pow_succ']
      ring
    rw [hsys_M1, hsys_M, hphi_M1]
    have hstep_comb : (optExpStd d M β + phiM d M β x_cur) -
        (1 + g * geomPoly r g) * hDiff M g ≤
        optExpStd d (M + 1) β + (γ * x_next + hFun (M + 1) γ) := by
      linarith
    rwa [hgp_step] at hstep_comb

private lemma hFun_tangent_le {M : ℕ} (hM : 2 ≤ M) {c γ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    hFun M c + hFunDeriv M c * (γ - c) ≤ hFun M γ := by
  have hM1 : 1 ≤ M := by omega
  let f : ℝ → ℝ := fun t ↦ hFun M t - hFunDeriv M c * t
  have hderiv : ∀ t, 0 ≤ t → t < 1 → HasDerivAt f (hFunDeriv M t - hFunDeriv M c) t :=
    fun t ht0 ht1 ↦ (hasDerivAt_hFun hM1 ht0 ht1).sub
      (by simpa using (hasDerivAt_id t).const_mul (hFunDeriv M c))
  rcases le_total c γ with hle | hle
  · have hmono : MonotoneOn f (Set.Icc c γ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc c γ) ?_ ?_ ?_
      · intro t ht
        exact (hderiv t (hc0.le.trans ht.1) (lt_of_le_of_lt ht.2 hγ1)).continuousAt
          |>.continuousWithinAt
      · rw [interior_Icc]
        intro t ht
        exact (hderiv t (hc0.trans ht.1).le (ht.2.trans hγ1)).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hderiv t (hc0.trans ht.1).le (ht.2.trans hγ1)).deriv]
        have hm := strictMono_hFunDeriv hM ⟨hc0, hc1⟩ ⟨hc0.trans ht.1, ht.2.trans hγ1⟩ ht.1
        linarith
    have h := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    dsimp [f] at h
    linarith [show hFunDeriv M c * (γ - c) = hFunDeriv M c * γ - hFunDeriv M c * c by ring]
  · have hanti : AntitoneOn f (Set.Icc γ c) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc γ c) ?_ ?_ ?_
      · intro t ht
        exact (hderiv t (hγ0.trans ht.1) (lt_of_le_of_lt ht.2 hc1)).continuousAt
          |>.continuousWithinAt
      · rw [interior_Icc]
        intro t ht
        exact (hderiv t (lt_of_le_of_lt hγ0 ht.1).le (ht.2.trans hc1)).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hderiv t (lt_of_le_of_lt hγ0 ht.1).le (ht.2.trans hc1)).deriv]
        have hm := strictMono_hFunDeriv hM ⟨lt_of_le_of_lt hγ0 ht.1, ht.2.trans hc1⟩ ⟨hc0, hc1⟩
          ht.2
        linarith
    have h := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    dsimp [f] at h
    linarith [show hFunDeriv M c * (γ - c) = hFunDeriv M c * γ - hFunDeriv M c * c by ring]

private def monotCert (M : ℕ) (lo hi g₀ : ℝ) : Prop :=
  let u1_lo := lo ^ (M - 1) / (geomPoly M lo) ^ 2
  let uM_lo := 1 - geomPoly (M - 1) hi * hDiff M hi
  let h0 := (geomPoly (M + 1) g₀)⁻¹
  let hd0 := -geomPolyDeriv (M + 1) g₀ / (geomPoly (M + 1) g₀) ^ 2
  0 < u1_lo + h0 - hd0 * g₀ - 1 ∧ 0 < u1_lo + uM_lo + h0 + hd0 * (1 - g₀) - 1

private lemma contra_of_monotCert {d M : ℕ} (hd : 1 ≤ d) (hM2 : 2 ≤ M) (hM4 : M ≤ 4)
    {β lo hi g₀ : ℝ} (hβ0 : 0 < β) (hu1 : optExpStd d M β ≤ optExpStd d (M + 1) β)
    (hlo_pos : 0 < lo) (hlo_g : lo ≤ gMax d β) (hg_hi : gMax d β ≤ hi) (hhi_le1 : hi ≤ 1)
    (hg₀_pos : 0 < g₀) (hg₀_lt1 : g₀ < 1) (hcert : monotCert M lo hi g₀) :
    False := by
  have hM1 : 1 ≤ M := by omega
  rcases hcert with ⟨hat0, hat1⟩
  set g := gMax d β
  have hg_lt1 : g < 1 := gMax_lt_one hd hβ0
  have hg_pos : 0 < g := hlo_pos.trans_le hlo_g
  have hu1_ge : lo ^ (M - 1) / (geomPoly M lo) ^ 2 ≤ optExpStd d (M + 1) β := by
    have hmono := monotoneOn_div_geomPoly_sq hM2 hM4 ⟨hlo_pos.le, (hlo_g.trans_lt hg_lt1).le⟩
      ⟨hg_pos.le, hg_lt1.le⟩ hlo_g
    exact hmono.trans ((optExpStd_ge_div_geomPoly_sq hd hM2 hβ0).trans hu1)
  have huM_rec := uExt_optGridStd_succ_M_ge hd hM2 hM4 hβ0 hu1 M hM1 le_rfl
  rw [uExt_M hM1] at huM_rec
  have hgp_mono : geomPoly (M - 1) g ≤ geomPoly (M - 1) hi := by
    rw [geomPoly_def, geomPoly_def]
    exact Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ hg_pos.le hg_hi k
  have hhdiff_le : hDiff M g ≤ hDiff M hi :=
    monotoneOn_hDiff hM2 hM4 ⟨hg_pos.le, hg_lt1.le⟩ ⟨hg_pos.le.trans hg_hi, hhi_le1⟩ hg_hi
  have hprod_le : geomPoly (M - 1) g * hDiff M g ≤ geomPoly (M - 1) hi * hDiff M hi :=
    mul_le_mul hgp_mono hhdiff_le (hDiff_nonneg hM1 hg_pos.le)
      (by linarith [geomPoly_pos (by omega : 1 ≤ M - 1) (hg_pos.le.trans hg_hi)])
  set uM_next := uExt (M + 1) (optGridStd d (M + 1) β) M
  have huM_ge : 1 - geomPoly (M - 1) hi * hDiff M hi ≤ uM_next := by linarith
  set γ := gammaStar d (M + 1) β uM_next
  have hγ_Ioo := gammaInterval_subset_Ioo hd hβ0
    (gammaStar_mem_gammaInterval hd (by omega : 1 ≤ M + 1) hβ0 uM_next)
  have hterm_eq : 1 = optExpStd d (M + 1) β + γ * uM_next + hFun (M + 1) γ := by
    have hsys := uExt_optGridStd_eq_add_phiM hd (by omega : 2 ≤ M + 1) hβ0
      (m := M + 1) (by omega) le_rfl
    rw [uExt_M (by omega : 1 ≤ M + 1), Nat.add_sub_cancel,
      phiM_eq_eval_gammaStar hd (by omega : 1 ≤ M + 1) hβ0 uM_next] at hsys
    dsimp [uM_next, γ]
    linarith
  have htan := hFun_tangent_le (by omega : 2 ≤ M + 1) hg₀_pos hg₀_lt1 hγ_Ioo.1.le hγ_Ioo.2
  rw [hFun_eq_inv_geomPoly hg₀_lt1.ne, hFunDeriv_def] at htan
  have hmul_uM : γ * (1 - geomPoly (M - 1) hi * hDiff M hi) ≤ γ * uM_next :=
    mul_le_mul_of_nonneg_left huM_ge hγ_Ioo.1.le
  set u1_lo := lo ^ (M - 1) / (geomPoly M lo) ^ 2
  set uM_lo := 1 - geomPoly (M - 1) hi * hDiff M hi
  set h0 := (geomPoly (M + 1) g₀)⁻¹
  set hd0 := -geomPolyDeriv (M + 1) g₀ / (geomPoly (M + 1) g₀) ^ 2
  have hconv : u1_lo + γ * uM_lo + h0 + hd0 * (γ - g₀) - 1 =
      (1 - γ) * (u1_lo + h0 - hd0 * g₀ - 1) +
        γ * (u1_lo + uM_lo + h0 + hd0 * (1 - g₀) - 1) := by ring
  have hpos_comb : 0 < u1_lo + γ * uM_lo + h0 + hd0 * (γ - g₀) - 1 := by
    rw [hconv]
    exact add_pos (mul_pos (sub_pos.mpr hγ_Ioo.2) hat0) (mul_pos hγ_Ioo.1 hat1)
  dsimp [u1_lo, uM_lo, h0, hd0] at hpos_comb
  linarith

/-- **Proposition**:
For all `1 ≤ d`, `1 ≤ M ≤ 4`, and `0 < β ≤ 1`, the optimal regret-inflation exponent strictly
decreases with an additional batch: `optExpStd d (M + 1) β < optExpStd d M β`. -/
theorem prop_monot {d M : ℕ} (hd : 1 ≤ d) (hM1 : 1 ≤ M) (hM4 : M ≤ 4) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    optExpStd d (M + 1) β < optExpStd d M β := by
  rcases eq_or_lt_of_le hM1 with h1 | hgt1
  · subst h1
    rw [optExpStd_one hd hβ0]
    have hint := optGridStd_mem_uGridInterior hd (by omega : 2 ≤ 2) hβ0
    rw [mem_uGridInterior_iff] at hint
    rw [← optGridStd_first_eq_optExpStd hd (by omega : 2 ≤ 2) hβ0]
    exact (hint.2 ⟨0, by omega⟩).2
  · by_contra hle
    push Not at hle
    have hg₀ : 2 / 3 ≤ gMax d β := two_thirds_le_gMax hd hβ0 hβ1
    have hg1 : gMax d β ≤ 1 := (gMax_lt_one hd hβ0).le
    have hcases : M = 2 ∨ M = 3 ∨ M = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact contra_of_monotCert hd (by omega) (by omega) hβ0 hle
        (by norm_num) hg₀ hg1 le_rfl (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num)
        (by simp only [monotCert, hDiff, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact contra_of_monotCert hd (by omega) (by omega) hβ0 hle
        (by norm_num) hg₀ hg1 le_rfl (by norm_num : (0 : ℝ) < 11 / 25) (by norm_num)
        (by simp only [monotCert, hDiff, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · rcases le_total (gMax d β) (5 / 6) with hg56 | hg56
      · exact contra_of_monotCert hd (by omega) (by omega) hβ0 hle
          (by norm_num) hg₀ hg56 (by norm_num) (by norm_num : (0 : ℝ) < 23 / 50) (by norm_num)
          (by simp only [monotCert, hDiff, geomPoly_def, geomPolyDeriv_def,
            Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
      · exact contra_of_monotCert hd (by omega) (by omega) hβ0 hle
          (by norm_num) hg56 hg1 le_rfl (by norm_num : (0 : ℝ) < 13 / 25) (by norm_num)
          (by simp only [monotCert, hDiff, geomPoly_def, geomPolyDeriv_def,
            Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

end BatchBudgetMonotonicity

end Papers.arxiv_2511_03708

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hong Wang, Hongfei Fu,
   "High-order nonuniform time-stepping and MBP-preserving linear schemes for the time-fractional
   Allen-Cahn equation", arXiv:2508.19965, https://arxiv.org/abs/2508.19965. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_19965.L21Scheme

/-!
# Unbalanced $L2$-$1_\sigma$-sESAV Scheme: Solvability, Energy Stability, and MBP (Section 4.3)

Formalizes Section 4.3 of Zhang, Wang, and Fu (`arXiv:2508.19965`) on the two-dimensional periodic
finite-difference grid `ZMod M × ZMod M → ℝ` (`[NeZero M]`) under standard Lean axioms:

1. **Unique trajectory solvability**: `existsUnique_unbalancedL21SESAV_step` and
   `existsUnique_unbalancedL21SESAVScheme` (via the parameterized solver
   `l21SESAV_general_traj_existsUnique` with unit stabilization weight `c_stab = fun _ ↦ 1`).
2. **Unconditional energy stability** (Theorem 4.6):
   `thm_energy_un_L21` under adjacent step ratios $r_k \ge r_* = 4036 / 10000$.
3. **Penalty-sharpened and standard discrete MBP** (Theorem 4.7, Remark 7):
   `unbalancedPenalty_nonpos`, `rem_MBP_un_L21`, `rem_MBP_un_L21_strict`, `thm_MBP_un_L21`,
   `thm_MBP_un_L21_of_predIter`, and `thm_MBP_un_L21_of_isPotentialMonotone`.

## Main declarations

- `Papers.arxiv_2508_19965.existsUnique_unbalancedL21SESAV_step`,
  `Papers.arxiv_2508_19965.existsUnique_unbalancedL21SESAVScheme`.
- `Papers.arxiv_2508_19965.thm_energy_un_L21`.
- `Papers.arxiv_2508_19965.unbalancedPenalty_nonpos`,
  `Papers.arxiv_2508_19965.rem_MBP_un_L21`,
  `Papers.arxiv_2508_19965.rem_MBP_un_L21_strict`,
  `Papers.arxiv_2508_19965.thm_MBP_un_L21`,
  `Papers.arxiv_2508_19965.thm_MBP_un_L21_of_predIter`,
  `Papers.arxiv_2508_19965.thm_MBP_un_L21_of_isPotentialMonotone`.

## Source correspondence

- `tFAC_sESAV_MBP.tex` (`arXiv:2508.19965`):
  - Section 4.3 (Eqs. (4.24)–(4.28), L1674–1707):
    `existsUnique_unbalancedL21SESAV_step`, `existsUnique_unbalancedL21SESAVScheme`.
  - Section 4.3 Theorem 4.6 (L1711–1713): `thm_energy_un_L21`.
  - Section 4.3 Theorem 4.7 & Remark 7 (Eqs. (4.29)–(4.30), L1715–1741):
    `unbalancedPenalty_nonpos`, `rem_MBP_un_L21`, `rem_MBP_un_L21_strict`, `thm_MBP_un_L21`,
    `thm_MBP_un_L21_of_predIter`, `thm_MBP_un_L21_of_isPotentialMonotone`.

## Formalization Notes

None (all unbalanced $L2$-$1_\sigma$-sESAV statements are formalized directly as stated, using the
repaired `lem_L21_DC` and `lem_L21_iter` foundations).
-/

public section

namespace Papers.arxiv_2508_19965

open Filter Matrix NumericalAnalysis Real Set
open scoped BigOperators NNReal Topology

private lemma periodicInner_div_right' (M : ℕ) [NeZero M] (h τ : ℝ)
    (u v : ZMod M × ZMod M → ℝ) :
    periodicInner M h u (fun p ↦ v p / τ) = periodicInner M h u v / τ := by
  simp only [periodicInner_def, dotProduct, ← mul_div_assoc, ← Finset.sum_div]

/-- **Unique solvability of the unbalanced $L2$-$1_\sigma$-sESAV trajectory** given initial data
`(φ₀, R₀)` and any first-step predictor `φhat₁`: Steps 1–2 uniquely determine `(φ, φhat, R)` for
all `n ≥ 0`. -/
theorem existsUnique_unbalancedL21SESAV_step (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    {t : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 ≤ m)
    (hκ : 0 ≤ κ) (F f V : ℝ → ℝ) (φ₀ φhat₁ : ZMod M × ZMod M → ℝ) (R₀ : ℝ) :
    ∃! tr : (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ),
      tr.1 0 = φ₀ ∧ tr.2.1 0 = φ₀ ∧ tr.2.2 0 = R₀ ∧ tr.2.1 1 = φhat₁ ∧
        IsUnbalancedL21Step1 M α h m ε κ t F f V tr.1 tr.2.1 tr.2.2 ∧
        ∀ n : ℕ, 2 ≤ n → IsUnbalancedL21StepN M α h m ε κ β t F f V tr.1 tr.2.1 tr.2.2 n := by
  have hgen := l21SESAV_general_traj_existsUnique M (ε := ε) (β := β) hα0 hα1 ht hh hm hκ
    F f V (fun _ ↦ 1) (fun _ ↦ zero_le_one) φ₀ φhat₁ R₀
  have hstep_iff : ∀ (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ),
      (IsUnbalancedL21Step1 M α h m ε κ t F f V φ φhat R ∧
        ∀ n : ℕ, 2 ≤ n → IsUnbalancedL21StepN M α h m ε κ β t F f V φ φhat R n) ↔
      ((∀ n : ℕ, 2 ≤ n → φhat n = cutOffExtrap (gridRatio t n) β (φ (n - 1)) (φ (n - 2))) ∧
        (∀ n : ℕ, 1 ≤ n →
          let φhatnσ := (1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)
          let φnσ := l21WeightGrid α φ n
          let Vnσ := V (esavRatio M h F φhatnσ (R (n - 1)))
          (∀ p, l21Caputo α t (fun k ↦ φ k p) n =
              m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φnσ) p + Vnσ * f (φhatnσ p) -
                κ * ((fun _ ↦ (1 : ℝ)) Vnσ * φnσ p - Vnσ * φhatnσ p))) ∧
          (R n - R (n - 1)) / gridStep t n =
            -Vnσ * periodicInner M h (fun p ↦ f (φhatnσ p))
                (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n) +
              κ * periodicInner M h (fun p ↦ (fun _ ↦ (1 : ℝ)) Vnσ * φnσ p - Vnσ * φhatnσ p)
                (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n))) := by
    intro φ φhat R
    constructor
    · rintro ⟨hs1, hsN⟩
      refine ⟨fun n hn2 ↦ ((isUnbalancedL21StepN_iff ..).mp (hsN n hn2)).1, fun n hn1 ↦ ?_⟩
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · rw [isUnbalancedL21Step1_iff] at hs1
        refine ⟨fun p ↦ ?_, ?_⟩
        · have hp := hs1.1 p; simp only [Nat.sub_self, one_mul]; exact hp
        · simpa only [Nat.sub_self, one_mul] using hs1.2
      · have hs := (isUnbalancedL21StepN_iff ..).mp (hsN n hn2)
        refine ⟨fun p ↦ ?_, by simpa only [one_mul] using hs.2.2⟩
        have hp := hs.2.1 p; simpa only [one_mul] using hp
    · rintro ⟨hcut, hsys⟩
      refine ⟨?_, fun n hn2 ↦ ?_⟩
      · have hs1 := hsys 1 le_rfl
        rw [isUnbalancedL21Step1_iff]
        refine ⟨fun p ↦ ?_, ?_⟩
        · have hp := hs1.1 p; simp only [Nat.sub_self, one_mul] at hp; exact hp
        · simpa only [Nat.sub_self, one_mul] using hs1.2
      · have hs := hsys n (by omega)
        rw [isUnbalancedL21StepN_iff]
        refine ⟨hcut n hn2, fun p ↦ ?_, by simpa only [one_mul] using hs.2⟩
        have hp := hs.1 p; simpa only [one_mul] using hp
  convert hgen using 2
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (hstep_iff ..))))

/-- **Full-trajectory unique solvability of the unbalanced $L2$-$1_\sigma$-sESAV scheme**: under
Theorem 4.3 (Eqs. (4.9)–(4.10)), given initial
data `(φ₀, R₀)` with `‖φ₀‖_∞ ≤ β`, there exists a unique unbalanced trajectory `(φ, φhat, R)`
satisfying `φ 0 = φ₀`, `R 0 = R₀`, `‖φhat 1‖_∞ ≤ β`, and `IsUnbalancedL21SESAVScheme`. -/
theorem existsUnique_unbalancedL21SESAVScheme (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    {t : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m)
    (hε : 0 < ε) (hκ0 : 0 ≤ κ) (F f V : ℝ → ℝ) (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    {φ₀ : ZMod M × ZMod M → ℝ} (hφ₀ : gridSupNorm M φ₀ ≤ β)
    (hτ_mbp : gridStep t 1 ≤
      (4 / (11 * l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) * Real.Gamma (2 - α))) ^ (1 / α))
    (hτ_cov : κ = 0 ∨ gridStep t 1 ≤
      (4 / (11 * κ * (1 - l21Sigma α) * m * Real.Gamma (2 - α))) ^ (1 / α))
    (R₀ : ℝ) :
    ∃! tr : (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ),
      tr.1 0 = φ₀ ∧ tr.2.2 0 = R₀ ∧ gridSupNorm M (tr.2.1 1) ≤ β ∧
        IsUnbalancedL21SESAVScheme M α h m ε κ β t F f V tr.1 tr.2.1 tr.2.2 := by
  have hσ0 : 0 ≤ l21Sigma α := by rw [l21Sigma_def]; linarith
  have hσ1 : l21Sigma α ≤ 1 := by rw [l21Sigma_def]; linarith
  obtain ⟨φhat₁, hhat1_ball, hhat1_sol, hhat1_uniq, _⟩ :=
    lem_L21_iter M hα0 hα1 ht hh hm hε hκ0 hf_neg hf_pos hdiff hκ hφ₀ hτ_mbp hτ_cov
  obtain ⟨⟨φ, φhat, R⟩, ⟨hφ0', hhat0', hR0', hhat1', hstep1, hstepN⟩, huniq⟩ :=
    existsUnique_unbalancedL21SESAV_step M hα0 hα1 ht hh hm.le hκ0 F f V φ₀ φhat₁ R₀
  refine ⟨(φ, φhat, R), ⟨hφ0', hR0', hhat1' ▸ hhat1_ball, ?_⟩, ?_⟩
  · rw [isUnbalancedL21SESAVScheme_iff]
    exact ⟨hhat0'.trans hφ0'.symm, hφ0'.symm ▸ hhat1'.symm ▸ hhat1_sol, hstep1, hstepN⟩
  · rintro ⟨φ', φhat', R'⟩ ⟨hφ'0, hR'0, hball', hsch'⟩
    rw [isUnbalancedL21SESAVScheme_iff] at hsch'
    rcases hsch' with ⟨hhat'0, hpred', hstep1', hstepN'⟩
    rw [hφ'0] at hhat'0 hpred'
    have hw_ball : gridSupNorm M ((1 - l21Sigma α) • φhat' 1 + l21Sigma α • φ₀) ≤ β :=
      gridSupNorm_convex_combo_le M hσ0 hσ1 hball' hφ₀
    have hhat1_eq : φhat' 1 = φhat₁ := hhat1_uniq (φhat' 1) hw_ball hpred'
    exact huniq (φ', φhat', R') ⟨hφ'0, hhat'0, hR'0, hhat1_eq, hstep1', hstepN'⟩

/-- **Theorem 4.6 (`thm:energy_un_L21`)**: Unconditional discrete energy stability of the
unbalanced $L2$-$1_\sigma$-sESAV scheme under adjacent step ratios
$r_k \ge r_* = 4036 / 10000$ ($2 \le k \le n$):
$\mathcal{E}_h[\phi^n, R^n] \le \mathcal{E}_h[\phi^0, R^0]$. -/
theorem thm_energy_un_L21 (M : ℕ) [NeZero M] {α h m ε κ β : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m)
    {F f V : ℝ → ℝ} {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hsch : IsUnbalancedL21SESAVScheme M α h m ε κ β t F f V φ φhat R)
    (n : ℕ) (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    discreteEnergy M h ε (φ n) (R n) ≤ discreteEnergy M h ε (φ 0) (R 0) := by
  rw [isUnbalancedL21SESAVScheme_iff] at hsch; rcases hsch with ⟨_, _, hstep1, hstepN⟩
  refine l21Step_energy_decrease_of_step_le M hα0 hα1 ht hm φ R n hr fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  set φhatkσ := (1 - l21Sigma α) • φhat k + l21Sigma α • φ (k - 1)
  set Vkσ := V (esavRatio M h F φhatkσ (R (k - 1)))
  set g : ZMod M × ZMod M → ℝ :=
    fun p ↦ -Vkσ * f (φhatkσ p) + κ * (l21WeightGrid α φ k p - Vkσ * φhatkσ p)
  have hτ : gridStep t k ≠ 0 := (gridStep_pos ht hk.1).ne'
  have hpde_sav :
      (∀ p, l21Caputo α t (fun j ↦ φ j p) k =
          m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ l21WeightGrid α φ k) p - g p)) ∧
        (R k - R (k - 1)) / gridStep t k =
          -Vkσ * periodicInner M h (fun p ↦ f (φhatkσ p))
              (fun p ↦ (φ k p - φ (k - 1) p) / gridStep t k) +
            κ * periodicInner M h (fun p ↦ l21WeightGrid α φ k p - Vkσ * φhatkσ p)
              (fun p ↦ (φ k p - φ (k - 1) p) / gridStep t k) := by
    rcases eq_or_lt_of_le hk.1 with rfl | hk2
    · rw [isUnbalancedL21Step1_iff] at hstep1
      exact ⟨fun p ↦ by rw [hstep1.1 p]; simp only [g, φhatkσ, Vkσ, Nat.sub_self]; ring,
        by simpa only [φhatkσ, Vkσ, Nat.sub_self] using hstep1.2⟩
    · have hkN := hstepN k (by omega); rw [isUnbalancedL21StepN_iff] at hkN
      exact ⟨fun p ↦ by rw [hkN.2.1 p]; simp only [g, φhatkσ, Vkσ]; ring, hkN.2.2⟩
  refine l21Step_energy_le_of_pde_sav M hα1 hh hm φ R k g hpde_sav.1 ?_
  have hs := hpde_sav.2
  rw [show (fun p ↦ (φ k p - φ (k - 1) p) / gridStep t k) =
      (fun p ↦ (φ k - φ (k - 1)) p / gridStep t k) from rfl,
    periodicInner_div_right', periodicInner_div_right', ← mul_div_assoc, ← mul_div_assoc,
    ← add_div] at hs
  rw [(div_left_inj₀ hτ).mp hs]
  simp only [periodicInner_def, dotProduct, Pi.sub_apply, g, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Nonpositivity of the unbalanced penalty $\mathcal{P}^k = \kappa m (V^{k-\varsigma} - 1)\beta$
whenever `IsAuxFunctional V K1 1`, `0 ≤ κ`, `0 ≤ m`, and `0 ≤ β`. -/
theorem unbalancedPenalty_nonpos (M : ℕ) [NeZero M] (α h : ℝ) {m κ β K1 : ℝ}
    (F : ℝ → ℝ) {V : ℝ → ℝ} (hm : 0 ≤ m) (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hV : IsAuxFunctional V K1 1)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (k : ℕ) :
    unbalancedPenalty M α h m κ β F V φ φhat R k ≤ 0 := by
  rw [unbalancedPenalty_def]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hκ hm) (sub_nonpos.mpr (hV.le_K2 _))) hβ

/-- **Remark 7 (`rem:MBP`) / Eq. (4.30)**: Penalty-sharpened MBP bound
for the unbalanced $L2$-$1_\sigma$-sESAV scheme with `IsAuxFunctional V K1 1` and
Eq. (4.29): every level `1 ≤ k ≤ n` satisfies
$(B_0^{(k)} + \kappa(1 - \varsigma) m)\|\phi^k\|_\infty \le
(B_0^{(k)} + \kappa(1 - \varsigma) m)\beta + \mathcal{P}^k$, its divided form, and
$\mathcal{P}^k \le 0$. -/
theorem rem_MBP_un_L21 (M : ℕ) [NeZero M] {α h m ε κ β K1 : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hε : 0 < ε)
    (hβ : 0 < β) (hκ0 : 0 ≤ κ) {F f V : ℝ → ℝ} (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) (hV : IsAuxFunctional V K1 1)
    {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hsch : IsUnbalancedL21SESAVScheme M α h m ε κ β t F f V φ φhat R)
    (n : ℕ) (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j)
    (hτ : ∀ k, 1 ≤ k → k ≤ n → gridStep t k ≤
      (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ) *
        Real.Gamma (2 - α))) ^ (1 / α))
    (hφ₀ : gridSupNorm M (φ 0) ≤ β) (hφhat1 : gridSupNorm M (φhat 1) ≤ β) :
    (∀ k ≤ n, gridSupNorm M (φ k) ≤ β) ∧
      (∀ k, 1 ≤ k → k ≤ n →
        unbalancedPenalty M α h m κ β F V φ φhat R k ≤ 0 ∧
        (l21Kernel α t k k + κ * (1 - l21Sigma α) * m) * gridSupNorm M (φ k) ≤
          (l21Kernel α t k k + κ * (1 - l21Sigma α) * m) * β +
            unbalancedPenalty M α h m κ β F V φ φhat R k ∧
        gridSupNorm M (φ k) ≤ β + unbalancedPenalty M α h m κ β F V φ φhat R k /
          (l21Kernel α t k k + κ * (1 - l21Sigma α) * m)) := by
  have hσ_pos : 0 < l21Sigma α := by rw [l21Sigma_def]; linarith
  have h1σ_pos : 0 < 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hC_pos : 0 < (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ) :=
    mul_pos (mul_pos h1σ_pos hm) (by
      have : 0 < 4 * ε ^ 2 / h ^ 2 := div_pos (by positivity) (sq_pos_of_ne_zero hh); linarith)
  rw [isUnbalancedL21SESAVScheme_iff] at hsch; rcases hsch with ⟨_, _, hstep1, hstepN⟩
  have hmain : ∀ k ≤ n, gridSupNorm M (φ k) ≤ β ∧
      (1 ≤ k → (l21Kernel α t k k + κ * (1 - l21Sigma α) * m) * gridSupNorm M (φ k) ≤
        (l21Kernel α t k k + κ * (1 - l21Sigma α) * m) * β +
          unbalancedPenalty M α h m κ β F V φ φhat R k) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact ⟨hφ₀, fun h1 ↦ by omega⟩
      · have hk1 : 1 ≤ k := hk_pos
        have hprev : ∀ j < k, gridSupNorm M (φ j) ≤ β := fun j hjk ↦ (ih j hjk (by omega)).1
        have hB0_gt : (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * 1) < l21Kernel α t k k := by
          simpa only [mul_one] using l21Kernel_diag_gt_of_step_le hα0 hα1 hC_pos ht hk1
            (by simpa only [mul_assoc] using hτ k hk1 hkn)
        set φhatkσ := (1 - l21Sigma α) • φhat k + l21Sigma α • φ (k - 1)
        set Vkσ := V (esavRatio M h F φhatkσ (R (k - 1)))
        have hφhatk : gridSupNorm M (φhat k) ≤ β := by
          rcases eq_or_lt_of_le hk1 with rfl | hk2
          · exact hφhat1
          · have hkN := hstepN k (by omega); rw [isUnbalancedL21StepN_iff] at hkN
            rw [hkN.1]; exact gridSupNorm_cutOffExtrap_le M _ hβ.le _ _
        have hφhatkσ := gridSupNorm_convex_combo_le M hσ_pos.le (by rw [l21Sigma_def]; linarith)
          hφhatk (hprev (k - 1) (by omega))
        have hpde : ∀ p, l21Caputo α t (fun j ↦ φ j p) k =
            m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ l21WeightGrid α φ k) p +
              Vkσ * f (φhatkσ p) - κ * (1 * l21WeightGrid α φ k p - Vkσ * φhatkσ p)) := by
          rcases eq_or_lt_of_le hk1 with rfl | hk2
          · rw [isUnbalancedL21Step1_iff] at hstep1
            intro p; rw [hstep1.1 p]; simp only [φhatkσ, Vkσ, Nat.sub_self]; ring
          · have hkN := hstepN k (by omega); rw [isUnbalancedL21StepN_iff] at hkN
            intro p; rw [hkN.2.1 p]; simp only [φhatkσ, Vkσ]; ring
        have hbd := l21_mbp_step_general M hα0 hα1 ht hh hm hκ0 (hV.nonneg _) zero_le_one
          hf_neg hf_pos hdiff hκ hk1 (fun j hj2 hjk ↦ hr j hj2 (hjk.trans hkn)) hprev hφhatkσ
          hB0_gt hpde
        have hpen_le : (l21Kernel α t k k + κ * (1 - l21Sigma α) * m) * gridSupNorm M (φ k) ≤
            (l21Kernel α t k k + κ * (1 - l21Sigma α) * m) * β +
              unbalancedPenalty M α h m κ β F V φ φhat R k := by
          rw [unbalancedPenalty_def]; simpa only [mul_one] using hbd
        have hP := unbalancedPenalty_nonpos M α h F hm.le hκ0 hβ.le hV φ φhat R k
        have hlam : 0 < l21Kernel α t k k + κ * (1 - l21Sigma α) * m :=
          add_pos_of_pos_of_nonneg (l21Kernel_pos hα0 hα1 ht hk1 le_rfl) (by positivity)
        exact ⟨le_of_mul_le_mul_left (by linarith) hlam, fun _ ↦ hpen_le⟩
  refine ⟨fun k hkn ↦ (hmain k hkn).1, fun k hk1 hkn ↦ ?_⟩
  have hP := unbalancedPenalty_nonpos M α h F hm.le hκ0 hβ.le hV φ φhat R k
  have hmul := (hmain k hkn).2 hk1
  have hlam : 0 < l21Kernel α t k k + κ * (1 - l21Sigma α) * m :=
    add_pos_of_pos_of_nonneg (l21Kernel_pos hα0 hα1 ht hk1 le_rfl) (by positivity)
  have hdiv : gridSupNorm M (φ k) ≤ β + unbalancedPenalty M α h m κ β F V φ φhat R k /
      (l21Kernel α t k k + κ * (1 - l21Sigma α) * m) := by
    have h1 := (le_div_iff₀' hlam).mpr hmul
    rw [add_div, mul_div_cancel_left₀ β hlam.ne'] at h1; exact h1
  exact ⟨hP, hmul, hdiv⟩

/-- Strict MBP contraction for the unbalanced scheme (Remark 7): whenever `0 < κ` and
$V(g_h(\hat{\phi}^{k-\varsigma}, R^{k-1})) < 1$, $\mathcal{P}^k < 0$ and `‖φ k‖_∞ < β`. -/
theorem rem_MBP_un_L21_strict (M : ℕ) [NeZero M] {α h m ε κ β K1 : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hε : 0 < ε)
    (hβ : 0 < β) (hκ_pos : 0 < κ) {F f V : ℝ → ℝ} (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) (hV : IsAuxFunctional V K1 1)
    {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hsch : IsUnbalancedL21SESAVScheme M α h m ε κ β t F f V φ φhat R)
    (n : ℕ) (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j)
    (hτ : ∀ k, 1 ≤ k → k ≤ n → gridStep t k ≤
      (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ) *
        Real.Gamma (2 - α))) ^ (1 / α))
    (hφ₀ : gridSupNorm M (φ 0) ≤ β) (hφhat1 : gridSupNorm M (φhat 1) ≤ β)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hV_lt : V (esavRatio M h F ((1 - l21Sigma α) • φhat k + l21Sigma α • φ (k - 1))
      (R (k - 1))) < 1) :
    unbalancedPenalty M α h m κ β F V φ φhat R k < 0 ∧ gridSupNorm M (φ k) < β := by
  have hrem := (rem_MBP_un_L21 M hα0 hα1 ht hh hm hε hβ hκ_pos.le hf_neg hf_pos hdiff hκ hV hsch n
    hr hτ hφ₀ hφhat1).2 k hk1 hkn
  have hP_neg : unbalancedPenalty M α h m κ β F V φ φhat R k < 0 := by
    rw [unbalancedPenalty_def]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hκ_pos hm) (sub_neg.mpr hV_lt)) hβ
  have h1σ : 0 < 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hlam : 0 < l21Kernel α t k k + κ * (1 - l21Sigma α) * m :=
    add_pos_of_pos_of_nonneg (l21Kernel_pos hα0 hα1 ht hk1 le_rfl) (by positivity)
  exact ⟨hP_neg, lt_of_le_of_lt hrem.2.2 (by linarith [div_neg_of_neg_of_pos hP_neg hlam])⟩

/-- **Theorem 4.7**: Discrete maximum-bound principle for the novel unbalanced
$L2$-$1_\sigma$-sESAV scheme under `IsAuxFunctional V K1 1`, `r_j ≥ 4 / 7`, and
Eq. (4.29): if `‖φ 0‖_∞ ≤ β`, then `‖φ k‖_∞ ≤ β` for every `k ≤ n`. -/
theorem thm_MBP_un_L21 (M : ℕ) [NeZero M] {α h m ε κ β K1 : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hε : 0 < ε)
    (hβ : 0 < β) (hκ0 : 0 ≤ κ) {F f V : ℝ → ℝ} (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) (hV : IsAuxFunctional V K1 1)
    {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hsch : IsUnbalancedL21SESAVScheme M α h m ε κ β t F f V φ φhat R)
    (n : ℕ) (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j)
    (hτ : ∀ k, 1 ≤ k → k ≤ n → gridStep t k ≤
      (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ) *
        Real.Gamma (2 - α))) ^ (1 / α))
    (hφ₀ : gridSupNorm M (φ 0) ≤ β) (hφhat1 : gridSupNorm M (φhat 1) ≤ β) :
    ∀ k ≤ n, gridSupNorm M (φ k) ≤ β :=
  (rem_MBP_un_L21 M hα0 hα1 ht hh hm hε hβ hκ0 hf_neg hf_pos hdiff hκ hV hsch n hr hτ hφ₀
    hφhat1).1

/-- Self-contained variant of `thm_MBP_un_L21` when `φhat 1` is the limit of `IsL21PredIterSeq`,
deriving `‖φhat 1‖_∞ ≤ β` from Eq. (4.29) via `lem_L21_iter`. -/
theorem thm_MBP_un_L21_of_predIter (M : ℕ) [NeZero M] {α h m ε κ β K1 : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hε : 0 < ε)
    (hβ : 0 < β) (hκ0 : 0 ≤ κ) {F f V : ℝ → ℝ} (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) (hV : IsAuxFunctional V K1 1)
    {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hsch : IsUnbalancedL21SESAVScheme M α h m ε κ β t F f V φ φhat R)
    {n : ℕ} (hn : 1 ≤ n) (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j)
    (hτ : ∀ k, 1 ≤ k → k ≤ n → gridStep t k ≤
      (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ) *
        Real.Gamma (2 - α))) ^ (1 / α))
    (hφ₀ : gridSupNorm M (φ 0) ≤ β) {ψseq : ℕ → ZMod M × ZMod M → ℝ}
    (hseq : IsL21PredIterSeq M α h m ε κ t f (φ 0) ψseq)
    (hlim : Tendsto ψseq atTop (𝓝 (φhat 1))) :
    ∀ k ≤ n, gridSupNorm M (φ k) ≤ β := by
  obtain ⟨hτ_mbp, hτ_cov⟩ := step_le_implies_inner_and_cov hα0 hα1 hh hm hε hκ0 le_rfl
    (by simpa only [mul_one] using hτ 1 le_rfl hn)
  obtain ⟨φhat₁, hφhat₁_mbp, _, _, hconv⟩ :=
    lem_L21_iter M hα0 hα1 ht hh hm hε hκ0 hf_neg hf_pos hdiff hκ hφ₀ hτ_mbp hτ_cov
  exact thm_MBP_un_L21 M hα0 hα1 ht hh hm hε hβ hκ0 hf_neg hf_pos hdiff hκ hV hsch n hr hτ hφ₀
    (tendsto_nhds_unique hlim (hconv ψseq hseq).2.1 ▸ hφhat₁_mbp)

/-- Self-contained variant of `thm_MBP_un_L21` under `IsPotentialMonotone dom f β`, deriving
`‖φhat 1‖_∞ ≤ β` directly from `IsL21PredSolution`. -/
theorem thm_MBP_un_L21_of_isPotentialMonotone (M : ℕ) [NeZero M] {α h m ε κ β K1 : ℝ}
    {t : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m)
    (hε : 0 < ε) (hκ0 : 0 ≤ κ) {dom : Set ℝ} {F f V : ℝ → ℝ}
    (hpot : IsPotentialMonotone dom f β) (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) (hV : IsAuxFunctional V K1 1)
    {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hsch : IsUnbalancedL21SESAVScheme M α h m ε κ β t F f V φ φhat R)
    (hdom : ∀ p, ((1 - l21Sigma α) • φhat 1 + l21Sigma α • φ 0) p ∈ dom)
    {n : ℕ} (hn : 1 ≤ n) (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j)
    (hτ : ∀ k, 1 ≤ k → k ≤ n → gridStep t k ≤
      (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ) *
        Real.Gamma (2 - α))) ^ (1 / α))
    (hφ₀ : gridSupNorm M (φ 0) ≤ β) :
    ∀ k ≤ n, gridSupNorm M (φ k) ≤ β := by
  obtain ⟨hτ_mbp, hτ_cov⟩ := step_le_implies_inner_and_cov hα0 hα1 hh hm hε hκ0 le_rfl
    (by simpa only [mul_one] using hτ 1 le_rfl hn)
  obtain ⟨φhat₁, hφhat₁_mbp, _, huniq, _⟩ :=
    lem_L21_iter M hα0 hα1 ht hh hm hε hκ0 hpot.apply_neg_beta.ge hpot.apply_beta.le
      hdiff hκ hφ₀ hτ_mbp hτ_cov
  have hpred := ((isUnbalancedL21SESAVScheme_iff ..).mp hsch).2.1
  have hw_mbp := l21PredSolution_mbp_of_isPotentialMonotone M hα0 hα1 ht hh hm hpot hφ₀ hdom hpred
  exact thm_MBP_un_L21 M hα0 hα1 ht hh hm hε hpot.beta_pos hκ0 hpot.apply_neg_beta.ge
    hpot.apply_beta.le hdiff hκ hV hsch n hr hτ hφ₀ (huniq (φhat 1) hw_mbp hpred ▸ hφhat₁_mbp)

end Papers.arxiv_2508_19965

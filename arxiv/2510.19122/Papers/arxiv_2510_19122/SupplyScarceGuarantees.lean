module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.ExponentialConeApprox
public import Papers.arxiv_2510_19122.DeterministicApprox
public import Papers.arxiv_2510_19122.PerformanceBounds
public import Papers.arxiv_2510_19122.HeterogeneousGuarantees
public import Papers.arxiv_2510_19122.SupplyScarceStructure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supply-Scarce (`|S| < |D|`, `⌊γ⌋ = 0`) Guarantees for `[ECA-SP]_ε` (Remark 2)

Formalization of the Remark 2 `ε`-shifted performance guarantees for `[ECA-SP]_ε` in the
supply-scarce regime `0 < |S| < |D|` (`⌊γ⌋ = 0`) of Liu, Liu, and Qi (`arXiv:2510.19122v3`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Corollary 3 shifted (`corollary_homo_exact_shift_bound`, `corollary_homo_exact_shift`)**:
  at `θ = 1`, `[ECA-SP]_ε` satisfies `Obj^E(x_star) - Obj^E(xA) ≤ p₀ * |S| * τ * log (1 + ε/p₀)`
  for every `ε > 0`, and attains exactness `Obj^E(xA) = Obj^E(x_star)` for all sufficiently small
  `ε > 0`.
- **Theorem 2 for `⌊γ⌋ = 0` (`theorem_heter_shift_explicit`, `theorem_heter_shift`)**: under
  per-demand supplier independence and `0 < ε ≤ pLo / θ`, the explicit `ε`-shifted bound holds for
  `θ ≥ 1` and yields Theorem 2 verbatim for `θ ≥ 2`.
- **Corollary 4 for `⌊γ⌋ = 0` (`corollary_general_shift_explicit`, `corollary_general_shift`)**:
  without supplier independence and with `A^{\underline{D}} = A^{D'}`, yields Corollary 4
  verbatim for `θ ≥ 2` and `0 < ε ≤ pLo / θ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ProbabilityTheory unitInterval

namespace Papers.arxiv_2510_19122

section ShiftedGuarantees

variable {D S Ω : Type*}

/-- Core comparison between `Obj^E(x_star)` and `Obj^E(xA)` for `[ECA-SP]_ε` in the supply-scarce
regime `0 < |S| < |D|` with `0 < ε ≤ pLo / θ`. -/
lemma heter_objE_shift_lower_bound [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (hS : 0 < Fintype.card S) (hcard : Fintype.card S < Fintype.card D) {θ : ℕ} (hθ : 1 ≤ θ)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j)
    {p : D → S → unitInterval} {pLo pHi qTop : ℝ} (hpLo : 0 < pLo) (hε_le : ε ≤ pLo / (θ : ℝ))
    (hp : ∀ i j, pLo ≤ (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi) (hqTop : 0 < qTop)
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω}
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ} (hx_star : IsFeasibleRec θ x_star)
    (hVstar : ∀ i : D, valE u ξ μ x_star i ≤ qTop * demandMaxRec u x_star i)
    (hxA : IsOptimalECASPShift ε τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z)
    (hVA : ∀ i : D, pLo * demandMaxRec u xA i ≤ valE u ξ μ xA i) :
    (pLo / qTop) * objE u ξ μ x_star -
        τ * pLo * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo)) ≤
      objE u ξ μ xA := by
  have hD_pos : 0 < Fintype.card D := hS.trans hcard
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hD_pos
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hS
  have hpHi_pos : 0 < pHi := hpLo.trans_le ((hp i₀ j₀).1.trans (hp i₀ j₀).2)
  have hxA_asp : IsOptimalASPShift ε τ θ u (fun i j ↦ (p i j : ℝ)) xA :=
    ((isOptimalECASPShift_iff_isOptimalASPShift hε hτ fun i j ↦ (p i j).2.1).mp hxA).1
  obtain ⟨hxA_le1, hAA_card⟩ := card_activeSupSet_le_one_of_isOptimalASPShift hθ hcard hε hpLo
    hε_le hτ hu (fun i j ↦ (hp i j).1) hxA_asp
  obtain ⟨x_tilde, hx_tilde1, hx_tildeθ, _, hAtilde_card, hx_tilde_U⟩ :=
    exists_isFeasibleRec_one_rep_pad_of_card_lt hcard hθ hu hx_star
  have hE_star : objE u ξ μ x_star ≤ qTop * ∑ i : D, demandMaxRec u x_tilde i := by
    rw [objE_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (hVstar i).trans (mul_le_mul_of_nonneg_left (hx_tilde_U i) hqTop.le)
  have hA_tilde := objAShift_ge_of_activeCard_eq hε hτ hpLo hu (fun i j ↦ (hp i j).1)
    hx_tilde1.1 hAtilde_card
  have hA_xA := objAShift_le_of_card_le_one_activeCard_eq hε hτ hpLo hpHi_pos hu hp
    hxA_asp.1.1 hxA_le1 hAA_card
  have hA_opt : objAShift ε τ u (fun i j ↦ (p i j : ℝ)) x_tilde ≤
      objAShift ε τ u (fun i j ↦ (p i j : ℝ)) xA := hxA_asp.2 x_tilde hx_tildeθ
  have hE_A : pLo * ∑ i : D, demandMaxRec u xA i ≤ objE u ξ μ xA := by
    rw [objE_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hVA i
  have h1eps_pos : 0 < 1 + ε / pLo := add_pos one_pos (div_pos hε hpLo)
  have hlog_eq : Real.log ((pHi / pLo) * (1 + ε / pLo)) =
      Real.log pHi - Real.log pLo + Real.log (1 + ε / pLo) := by
    rw [Real.log_mul (div_pos hpHi_pos hpLo).ne' h1eps_pos.ne',
      Real.log_div hpHi_pos.ne' hpLo.ne']
  have hU_diff : ∑ i : D, demandMaxRec u x_tilde i - ∑ i : D, demandMaxRec u xA i ≤
      τ * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo)) := by
    rw [hlog_eq]
    linarith
  have h1 : objE u ξ μ x_star / qTop ≤ ∑ i : D, demandMaxRec u x_tilde i :=
    (div_le_iff₀ hqTop).mpr (by linarith)
  have h2 : (objE u ξ μ x_star / qTop - objE u ξ μ xA / pLo) * pLo ≤
      τ * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo)) * pLo := by
    have hsum_A : ∑ i : D, demandMaxRec u xA i ≤ objE u ξ μ xA / pLo :=
      (le_div_iff₀ hpLo).mpr (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) hpLo.le
  have hlhs : (objE u ξ μ x_star / qTop - objE u ξ μ xA / pLo) * pLo =
      (pLo / qTop) * objE u ξ μ x_star - objE u ξ μ xA := by
    field_simp [hpLo.ne']
  linarith

private lemma shift_log_bound_le_paper [Fintype D] [Fintype S]
    (hcard : Fintype.card S < Fintype.card D) {θ : ℕ} (hθ2 : 2 ≤ θ) {ε τ pLo pHi : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hpLo : 0 < pLo) (hε_le : ε ≤ pLo / (θ : ℝ))
    (hp_le : pLo ≤ pHi) :
    τ * pLo * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo)) ≤
      τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo) := by
  have hpHi_pos : 0 < pHi := hpLo.trans_le hp_le
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := by positivity
  have hθ_ge2 : (2 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast hθ2
  have hε_div : ε / pLo ≤ 1 / (θ : ℝ) := by
    rw [div_le_div_iff₀ hpLo hθ_pos]
    calc
      ε * (θ : ℝ) ≤ pLo := (le_div_iff₀ hθ_pos).mp hε_le
      _ = 1 * pLo := (one_mul pLo).symm
  have hinv_le : 1 / (θ : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hθ_pos.le
  have h1eps_le : 1 + ε / pLo ≤ (θ : ℝ) := by linarith
  have harg_pos : 0 < (pHi / pLo) * (1 + ε / pLo) :=
    mul_pos (div_pos hpHi_pos hpLo) (add_pos one_pos (div_pos hε hpLo))
  have harg_le : (pHi / pLo) * (1 + ε / pLo) ≤ (θ : ℝ) * pHi / pLo := by
    calc
      (pHi / pLo) * (1 + ε / pLo) ≤ (pHi / pLo) * (θ : ℝ) :=
        mul_le_mul_of_nonneg_left h1eps_le (div_pos hpHi_pos hpLo).le
      _ = (θ : ℝ) * pHi / pLo := by ring
  have hlog_le : Real.log ((pHi / pLo) * (1 + ε / pLo)) ≤
      Real.log ((θ : ℝ) * pHi / pLo) := Real.log_le_log harg_pos harg_le
  have hlog_nn : 0 ≤ Real.log ((pHi / pLo) * (1 + ε / pLo)) := by
    refine Real.log_nonneg ?_
    have h1 : 1 ≤ pHi / pLo := (one_le_div hpLo).mpr hp_le
    have h2 : 1 ≤ 1 + ε / pLo := by linarith [div_pos hε hpLo]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hS_le : (Fintype.card S : ℝ) ≤ (Fintype.card D : ℝ) := by exact_mod_cast hcard.le
  calc
    τ * pLo * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo))
        ≤ τ * pLo * (Fintype.card D : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo)) := by
          gcongr
    _ ≤ τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo) := by
          gcongr

/-- **Corollary 3 for Remark 2 shifted `[ECA-SP]_ε` (`0 < |S| < |D|`)**: explicit
`ε`-dependent additive gap bound `Obj^E(x_star) - Obj^E(xA) ≤ p₀ * |S| * τ * log (1 + ε / p₀)`
holding for every `ε > 0` when `θ = 1`. -/
theorem corollary_homo_exact_shift_bound [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (hcard : Fintype.card S < Fintype.card D) {ε τ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j)
    {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ)) {ξ : D → S → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ}
    (hx_star : IsOptimalSP 1 u ξ μ x_star)
    (hxA : IsOptimalECASPShift ε τ 1 u (fun _ _ ↦ (p₀ : ℝ)) xA Y Z) :
    objE u ξ μ x_star - objE u ξ μ xA ≤
      (p₀ : ℝ) * (Fintype.card S : ℝ) * τ * Real.log (1 + ε / (p₀ : ℝ)) := by
  classical
  have hxA_asp : IsOptimalASPShift ε τ 1 u (fun _ _ ↦ (p₀ : ℝ)) xA :=
    ((isOptimalECASPShift_iff_isOptimalASPShift hε hτ fun _ _ ↦ p₀.2.1).mp hxA).1
  have hS_le : Fintype.card S ≤ 1 * Fintype.card D := by omega
  have hsum_eq := sum_card_activeSupSet_eq_card_S_of_isOptimalASPShift hS_le hε hτ
    (fun _ _ ↦ hp₀) hxA_asp
  have hxA_le1 : ∀ i : D, (activeSupSet xA i).card ≤ 1 :=
    fun i ↦ card_activeSupSet_le hxA_asp.1 i
  let A_A : Finset D := Finset.univ.filter fun i : D ↦ (activeSupSet xA i).Nonempty
  have hAA_card : A_A.card = Fintype.card S := by
    have hzero : ∑ i ∈ Finset.univ \ A_A, (activeSupSet xA i).card = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_not : i ∉ A_A := (Finset.mem_sdiff.mp hi).2
      have hemp : ¬ (activeSupSet xA i).Nonempty := by simpa [A_A] using hi_not
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have hones : ∑ i ∈ A_A, (activeSupSet xA i).card = A_A.card := by
      calc
        ∑ i ∈ A_A, (activeSupSet xA i).card = ∑ _i ∈ A_A, 1 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hpos : 0 < (activeSupSet xA i).card :=
            Finset.card_pos.mpr (Finset.mem_filter.mp hi).2
          exact le_antisymm (hxA_le1 i) hpos
        _ = A_A.card := by simp
    have hsplit := Finset.sum_sdiff (Finset.subset_univ A_A) (f := fun i ↦ (activeSupSet xA i).card)
    rw [hzero, zero_add, hones] at hsplit
    exact hsplit.trans hsum_eq
  obtain ⟨x_tilde, hx_tilde1, _, _, hAtilde_card, hx_tilde_U⟩ :=
    exists_isFeasibleRec_one_rep_pad_of_card_lt hcard le_rfl hu hx_star.1
  have hvalE_one_le : ∀ x : D → S → ℝ, IsFeasibleRec 1 x →
      ∀ i : D, valE u ξ μ x i ≤ (p₀ : ℝ) * demandMaxRec u x i := fun x hx i ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (card_activeSupSet_le hx i) with h0 | h1
    · have hemp := Finset.card_eq_zero.mp h0
      rw [valE_eq_subsetValE, hemp, subsetValE_def]
      simp [mul_nonneg p₀.2.1 (demandMaxRec_nonneg u x i)]
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
      have hxj0 : x i j₀ = 1 := mem_activeSupSet_iff.mp (hj₀ ▸ Finset.mem_singleton_self j₀)
      have hact : valE u ξ μ x i = (p₀ : ℝ) * u i j₀ := by
        rw [valE_eq_subsetValE, hj₀, subsetValE_def]
        have hae : (fun ω ↦ subsetMaxUtil u ξ ({j₀} : Finset S) i ω) =ᵐ[μ]
            fun ω ↦ u i j₀ * ξ i j₀ ω := by
          filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli (hLaw i j₀)] with ω hω
          refine le_antisymm ?_ (le_subsetMaxUtil_of_mem u ξ (Finset.mem_singleton_self j₀) i ω)
          rw [subsetMaxUtil_le_iff]
          refine ⟨?_, fun k hk ↦ by rw [Finset.mem_singleton.mp hk]⟩
          rcases hω with h0' | h1'
          · simp [h0']
          · simp [h1', hu i j₀]
        rw [integral_congr_ae hae, integral_const_mul,
          TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw i j₀), mul_comm]
      have hu_le : u i j₀ ≤ demandMaxRec u x i := by
        have h := le_demandMaxRec u x i j₀
        rwa [hxj0, mul_one] at h
      rw [hact]
      exact mul_le_mul_of_nonneg_left hu_le p₀.2.1
  have hE_star : objE u ξ μ x_star ≤ (p₀ : ℝ) * ∑ i : D, demandMaxRec u x_tilde i := by
    rw [objE_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (hvalE_one_le x_star hx_star.1 i).trans (mul_le_mul_of_nonneg_left (hx_tilde_U i) p₀.2.1)
  have hE_A : (p₀ : ℝ) * ∑ i : D, demandMaxRec u xA i ≤ objE u ξ μ xA := by
    rw [objE_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      p_mul_demandMaxRec_le_valE (p := fun _ _ ↦ p₀) (fun j _ ↦ hu i j) (hxA_asp.1.1 i)
        (fun _ _ ↦ le_rfl) (hLaw i)
  have hA_tilde := objAShift_ge_of_activeCard_eq hε hτ hp₀ hu (fun _ _ ↦ le_rfl)
    hx_tilde1.1 hAtilde_card
  have hA_xA := objAShift_le_of_card_le_one_activeCard_eq hε hτ hp₀ hp₀ hu
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hxA_asp.1.1 hxA_le1 hAA_card
  have hU_diff : ∑ i : D, demandMaxRec u x_tilde i - ∑ i : D, demandMaxRec u xA i ≤
      (Fintype.card S : ℝ) * τ * Real.log (1 + ε / (p₀ : ℝ)) := by
    linarith [hxA_asp.2 x_tilde hx_tilde1]
  have hdiff_mul := mul_le_mul_of_nonneg_left hU_diff p₀.2.1
  linarith

/-- **Corollary 3 for Remark 2 shifted `[ECA-SP]_ε` (`0 < |S| < |D|`)**: when `θ = 1`
and `u ≥ 0`, there exists `ε₀ > 0` such that for all `0 < ε < ε₀`, every `[ECA-SP]_ε` optimal
solution is exact for `[SP]`. -/
theorem corollary_homo_exact_shift [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (hS : 0 < Fintype.card S) (hcard : Fintype.card S < Fintype.card D) {τ : ℝ} (hτ : 0 < τ)
    {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j) {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ))
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    {x_star : D → S → ℝ} (hx_star : IsOptimalSP 1 u ξ μ x_star) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, ε ∈ Set.Ioo 0 ε₀ →
      ∀ {xA : D → S → ℝ} {Y Z : D → ℝ},
        IsOptimalECASPShift ε τ 1 u (fun _ _ ↦ (p₀ : ℝ)) xA Y Z →
        objE u ξ μ xA = objE u ξ μ x_star := by
  classical
  let F : Finset (D → S → Bool) := Finset.univ.filter fun b ↦
    IsFeasibleRec 1 (boolToRealMat b) ∧ objE u ξ μ (boolToRealMat b) < objE u ξ μ x_star
  let gap : ℝ := if hF : F.Nonempty then
    ((F.image fun b ↦ objE u ξ μ x_star - objE u ξ μ (boolToRealMat b)).min'
      (Finset.image_nonempty.mpr hF)) else 1
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    split_ifs with hF
    · have hmem := Finset.min'_mem
        (F.image fun b ↦ objE u ξ μ x_star - objE u ξ μ (boolToRealMat b))
        (Finset.image_nonempty.mpr hF)
      obtain ⟨b₀, hb₀_mem, hb₀_eq⟩ := Finset.mem_image.mp hmem
      have hlt := (Finset.mem_filter.mp hb₀_mem).2.2
      rw [← hb₀_eq]
      linarith
    · exact one_pos
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast hS
  let denom : ℝ := (p₀ : ℝ) * (Fintype.card S : ℝ) * τ
  have hdenom_pos : 0 < denom := mul_pos (mul_pos hp₀ hS_pos) hτ
  let ε₀ : ℝ := (p₀ : ℝ) * (Real.exp (gap / denom) - 1)
  have hε₀_pos : 0 < ε₀ := by
    have hexp : 1 < Real.exp (gap / denom) := Real.one_lt_exp_iff.mpr (div_pos hgap_pos hdenom_pos)
    exact mul_pos hp₀ (sub_pos.mpr hexp)
  refine ⟨ε₀, hε₀_pos, fun {ε} hε {xA Y Z} hxA ↦ ?_⟩
  have hgap_ub := corollary_homo_exact_shift_bound hcard hε.1 hτ hu hp₀ hLaw hx_star hxA
  have hstrict : denom * Real.log (1 + ε / (p₀ : ℝ)) < gap := by
    have hε_lt : 1 + ε / (p₀ : ℝ) < Real.exp (gap / denom) := by
      have h1 : ε / (p₀ : ℝ) < Real.exp (gap / denom) - 1 := by
        rw [div_lt_iff₀ hp₀]
        calc
          ε < ε₀ := hε.2
          _ = (Real.exp (gap / denom) - 1) * (p₀ : ℝ) := by dsimp [ε₀]; ring
      linarith
    have hlog_lt : Real.log (1 + ε / (p₀ : ℝ)) < gap / denom := by
      calc
        Real.log (1 + ε / (p₀ : ℝ)) < Real.log (Real.exp (gap / denom)) :=
          Real.log_lt_log (add_pos one_pos (div_pos hε.1 hp₀)) hε_lt
        _ = gap / denom := Real.log_exp _
    exact (lt_div_iff₀' hdenom_pos).mp hlog_lt
  have hdiff_lt : objE u ξ μ x_star - objE u ξ μ xA < gap := hgap_ub.trans_lt hstrict
  have hxA_feas : IsFeasibleRec 1 xA := hxA.1.1
  have hle_opt : objE u ξ μ xA ≤ objE u ξ μ x_star := hx_star.2 xA hxA_feas
  refine le_antisymm hle_opt ?_
  by_contra hlt_star
  push Not at hlt_star
  let bA := realToBoolMat xA
  have hbA_eq : boolToRealMat bA = xA := boolToRealMat_realToBoolMat hxA_feas.1
  have hbA_mem : bA ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hbA_eq]; exact ⟨hxA_feas, hlt_star⟩⟩
  have hF_ne : F.Nonempty := ⟨bA, hbA_mem⟩
  have hmin_le : gap ≤ objE u ξ μ x_star - objE u ξ μ xA := by
    dsimp only [gap]
    split_ifs
    have hmem := Finset.min'_le _ _ (Finset.mem_image_of_mem
      (fun b ↦ objE u ξ μ x_star - objE u ξ μ (boolToRealMat b)) hbA_mem)
    simpa [hbA_eq] using hmem
  linarith

/-- **Theorem 2 for Remark 2 shifted `[ECA-SP]_ε` (`0 < |S| < |D|`, `1 ≤ θ`)**:
explicit `ε`-shifted bound with `|S| * log ((pHi / pLo) * (1 + ε / pLo))`. -/
theorem theorem_heter_shift_explicit [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (hS : 0 < Fintype.card S) (hcard : Fintype.card S < Fintype.card D) {θ : ℕ} (hθ : 1 ≤ θ)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) {u : D → S → ℝ} {a : D → ℝ} (ha_nn : ∀ i, 0 ≤ a i)
    (ha_pos : ∃ i₀, 0 < a i₀) (hu : ∀ i j, a i ≤ u i j) {p : D → S → unitInterval}
    {pLo pHi : ℝ} (hpLo : 0 < pLo) (hpHi : pHi ≤ 1) (hε_le : ε ≤ pLo / (θ : ℝ))
    (hp : ∀ i j, pLo ≤ (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi)
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {AD' : Finset D} (hAD' : IsHeterTopDemands S θ a AD')
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ}
    (hx_star : IsOptimalSP θ u ξ μ x_star)
    (hxA : IsOptimalECASPShift ε τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z) :
    let qHi : ℝ := 1 - (1 - pHi) ^ θ
    0 < objE u ξ μ x_star ∧
      approxGap u ξ μ x_star xA ≤
        1 - pLo / qHi +
          (τ * pLo * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo))) /
            heterDenominator S θ pLo a AD' := by
  have hD_pos : 0 < Fintype.card D := hS.trans hcard
  have : Nonempty D := Fintype.card_pos_iff.mp hD_pos
  obtain ⟨i₀⟩ := ‹Nonempty D›
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hS
  have hpLo1 : pLo ≤ 1 := (hp i₀ j₀).1.trans (p i₀ j₀).2.2
  have hpHi_pos : 0 < pHi := hpLo.trans_le ((hp i₀ j₀).1.trans (hp i₀ j₀).2)
  let qHi : ℝ := 1 - (1 - pHi) ^ θ
  have hqHi_pos : 0 < qHi :=
    sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hpHi) (sub_lt_self 1 hpHi_pos) (by omega))
  have hu_nn : ∀ i j, 0 ≤ u i j := fun i j ↦ (ha_nn i).trans (hu i j)
  have hVstar : ∀ i : D, valE u ξ μ x_star i ≤ qHi * demandMaxRec u x_star i := fun i ↦
    valE_le_one_sub_pow_mul_demandMaxRec (hx_star.1.1 i) (card_activeSupSet_le hx_star.1 i)
      (fun j _ ↦ (hp i j).2) hpHi (hLaw i) (hIndep i)
  have hVA : ∀ i : D, pLo * demandMaxRec u xA i ≤ valE u ξ μ xA i := fun i ↦
    p_mul_demandMaxRec_le_valE (fun j _ ↦ hu_nn i j) (hxA.1.1.1 i) (fun j _ ↦ (hp i j).1) (hLaw i)
  have hEA := heter_objE_shift_lower_bound hS hcard hθ hε hτ hu_nn hpLo hε_le hp hqHi_pos
    hx_star.1 hVstar hxA hVA
  have hden_pos : 0 < heterDenominator S θ pLo a AD' :=
    heterDenominator_pos S hS hθ hpLo hpLo1 ha_nn ha_pos hAD'
  have hstar_lb : heterDenominator S θ pLo a AD' ≤ objE u ξ μ x_star :=
    heterDenominator_le_objE_of_isOptimalSP ha_nn hu hpLo1 (fun i j ↦ (hp i j).1)
      hLaw hIndep hAD' hx_star
  have hstar_pos : 0 < objE u ξ μ x_star := hden_pos.trans_le hstar_lb
  have hp_le : pLo ≤ pHi := (hp i₀ j₀).1.trans (hp i₀ j₀).2
  have hlog_nn : 0 ≤ Real.log ((pHi / pLo) * (1 + ε / pLo)) := by
    refine Real.log_nonneg ?_
    exact one_le_mul_of_one_le_of_one_le ((one_le_div hpLo).mpr hp_le)
      (by linarith [div_pos hε hpLo])
  have hnum_nn : 0 ≤ τ * pLo * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hτ.le hpLo.le) (Nat.cast_nonneg _)) hlog_nn
  refine ⟨hstar_pos, ?_⟩
  rw [approxGap_def]
  calc
    (objE u ξ μ x_star - objE u ξ μ xA) / objE u ξ μ x_star
        ≤ ((1 - pLo / qHi) * objE u ξ μ x_star +
            τ * pLo * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo))) /
            objE u ξ μ x_star :=
          div_le_div_of_nonneg_right (by linarith) hstar_pos.le
    _ = 1 - pLo / qHi +
          (τ * pLo * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo))) /
            objE u ξ μ x_star := by
          rw [add_div, mul_div_cancel_right₀ _ hstar_pos.ne']
    _ ≤ 1 - pLo / qHi +
          (τ * pLo * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo))) /
            heterDenominator S θ pLo a AD' := by
          gcongr

/-- **Theorem 2 for Remark 2 shifted `[ECA-SP]_ε` (`0 < |S| < |D|`, `θ ≥ 2`)**:
for `0 < ε ≤ pLo / θ`, the exact Theorem 2 approximation bound holds verbatim in the
supply-scarce regime `⌊γ⌋ = 0`. -/
theorem theorem_heter_shift [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (hS : 0 < Fintype.card S) (hcard : Fintype.card S < Fintype.card D) {θ : ℕ} (hθ : 2 ≤ θ)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) {u : D → S → ℝ} {a : D → ℝ} (ha_nn : ∀ i, 0 ≤ a i)
    (ha_pos : ∃ i₀, 0 < a i₀) (hu : ∀ i j, a i ≤ u i j) {p : D → S → unitInterval}
    {pLo pHi : ℝ} (hpLo : 0 < pLo) (hpHi : pHi ≤ 1) (hε_le : ε ≤ pLo / (θ : ℝ))
    (hp : ∀ i j, pLo ≤ (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi)
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ}
    (hx_star : IsOptimalSP θ u ξ μ x_star)
    (hxA : IsOptimalECASPShift ε τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z) :
    let qHi : ℝ := 1 - (1 - pHi) ^ θ
    let AD' : Finset D := heterTopDemands S θ a
    0 < objE u ξ μ x_star ∧
      approxGap u ξ μ x_star xA ≤
        1 - pLo / qHi +
          (τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            heterDenominator S θ pLo a AD' := by
  have hD_pos : 0 < Fintype.card D := hS.trans hcard
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hD_pos
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hS
  have hpLo1 : pLo ≤ 1 := (hp i₀ j₀).1.trans (p i₀ j₀).2.2
  have hp_le : pLo ≤ pHi := (hp i₀ j₀).1.trans (hp i₀ j₀).2
  have hexp := theorem_heter_shift_explicit hS hcard (by omega : 1 ≤ θ) hε hτ ha_nn ha_pos hu
    hpLo hpHi hε_le hp hLaw hIndep (isHeterTopDemands_heterTopDemands S θ a) hx_star hxA
  have hden_pos : 0 < heterDenominator S θ pLo a (heterTopDemands S θ a) :=
    heterDenominator_pos S hS (by omega : 1 ≤ θ) hpLo hpLo1 ha_nn ha_pos
      (isHeterTopDemands_heterTopDemands S θ a)
  have hnum_le := shift_log_bound_le_paper hcard hθ hε hτ hpLo hε_le hp_le
  refine ⟨hexp.1, hexp.2.trans (add_le_add_right (div_le_div_of_nonneg_right hnum_le
    hden_pos.le) _)⟩

/-- **Corollary 4 for Remark 2 shifted `[ECA-SP]_ε` (`0 < |S| < |D|`, `1 ≤ θ`)**:
explicit `ε`-shifted bound without supplier independence, with `A^{\underline{D}} = A^{D'}`. -/
theorem corollary_general_shift_explicit [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (hS : 0 < Fintype.card S) (hcard : Fintype.card S < Fintype.card D) {θ : ℕ} (hθ : 1 ≤ θ)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) {u : D → S → ℝ} {a : D → ℝ} (ha_nn : ∀ i, 0 ≤ a i)
    (ha_pos : ∃ i₀, 0 < a i₀) (hu : ∀ i j, a i ≤ u i j) {p : D → S → unitInterval}
    {pLo pHi : ℝ} (hpLo : 0 < pLo) (hε_le : ε ≤ pLo / (θ : ℝ))
    (hp : ∀ i j, pLo ≤ (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi)
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {AD' : Finset D} (hAD' : IsHeterTopDemands S θ a AD')
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ}
    (hx_star : IsOptimalSP θ u ξ μ x_star)
    (hxA : IsOptimalECASPShift ε τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z) :
    0 < objE u ξ μ x_star ∧
      approxGap u ξ μ x_star xA ≤
        1 - pLo +
          (τ * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo))) /
            ∑ i ∈ AD', a i := by
  have hD_pos : 0 < Fintype.card D := hS.trans hcard
  have : Nonempty D := Fintype.card_pos_iff.mp hD_pos
  obtain ⟨i₀⟩ := ‹Nonempty D›
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hS
  have hp_le : pLo ≤ pHi := (hp i₀ j₀).1.trans (hp i₀ j₀).2
  have hu_nn : ∀ i j, 0 ≤ u i j := fun i j ↦ (ha_nn i).trans (hu i j)
  have hVstar : ∀ i : D, valE u ξ μ x_star i ≤ 1 * demandMaxRec u x_star i := fun i ↦ by
    simpa only [one_mul] using valE_le_demandMaxRec (hLaw i)
  have hVA : ∀ i : D, pLo * demandMaxRec u xA i ≤ valE u ξ μ xA i := fun i ↦
    p_mul_demandMaxRec_le_valE (fun j _ ↦ hu_nn i j) (hxA.1.1.1 i) (fun j _ ↦ (hp i j).1) (hLaw i)
  have hEA := heter_objE_shift_lower_bound hS hcard hθ hε hτ hu_nn hpLo hε_le hp one_pos
    hx_star.1 hVstar hxA hVA
  have hfl0 : Nat.floor (supplyDemandRatio D S) = 0 := by
    rw [supplyDemandRatio_def, Nat.floor_eq_zero, div_lt_one (by exact_mod_cast hD_pos)]
    exact_mod_cast hcard
  have hγ_lt : supplyDemandRatio D S < (θ : ℝ) := by
    have h1 : supplyDemandRatio D S < 1 := by
      rw [supplyDemandRatio_def, div_lt_one (by exact_mod_cast hD_pos)]
      exact_mod_cast hcard
    exact h1.trans_le (by exact_mod_cast hθ)
  have hAD_low : if Nat.floor (supplyDemandRatio D S) = 0 then
      IsHeterTopDemands S θ a AD' else AD' = Finset.univ := by
    simpa [hfl0] using hAD'
  have hAD_top : IsTopKDemands a (Fintype.card S) AD' := by
    simpa [isHeterTopDemands_def, hγ_lt, hfl0] using hAD'
  have hAD_card : AD'.card = Fintype.card S := hAD_top.1.trans (min_eq_left hcard.le)
  obtain ⟨i_pos, hi_pos⟩ := ha_pos
  have hsum_pos : 0 < ∑ i ∈ AD', a i := by
    obtain ⟨j_ex, hj_ex⟩ := Finset.card_pos.mp (by rw [hAD_card]; exact hS)
    have hex_pos : ∃ i ∈ AD', 0 < a i := by
      by_cases hin : i_pos ∈ AD'
      · exact ⟨i_pos, hin, hi_pos⟩
      · exact ⟨j_ex, hj_ex, hi_pos.trans_le (hAD_top.2 j_ex hj_ex i_pos hin)⟩
    obtain ⟨i₁, hi₁, hai₁⟩ := hex_pos
    exact Finset.sum_pos' (fun i _ ↦ ha_nn i) ⟨i₁, hi₁, hai₁⟩
  have hstar_lb : pLo * ∑ i ∈ AD', a i ≤ objE u ξ μ x_star :=
    pLo_mul_sum_lower_le_objE_of_isOptimalSP hθ ha_nn hu hpLo.le
      (fun i j ↦ (hp i j).1) hLaw hAD_low hx_star
  have hstar_pos : 0 < objE u ξ μ x_star := (mul_pos hpLo hsum_pos).trans_le hstar_lb
  have hlog_nn : 0 ≤ Real.log ((pHi / pLo) * (1 + ε / pLo)) := by
    refine Real.log_nonneg ?_
    exact one_le_mul_of_one_le_of_one_le ((one_le_div hpLo).mpr hp_le)
      (by linarith [div_pos hε hpLo])
  have hnum_nn : 0 ≤ τ * pLo * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hτ.le hpLo.le) (Nat.cast_nonneg _)) hlog_nn
  refine ⟨hstar_pos, ?_⟩
  rw [approxGap_def]
  calc
    (objE u ξ μ x_star - objE u ξ μ xA) / objE u ξ μ x_star
        ≤ ((1 - pLo) * objE u ξ μ x_star +
            τ * pLo * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo))) /
            objE u ξ μ x_star := by
          refine div_le_div_of_nonneg_right ?_ hstar_pos.le
          rw [div_one] at hEA
          linarith
    _ = 1 - pLo +
          (τ * pLo * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo))) /
            objE u ξ μ x_star := by
          rw [add_div, mul_div_cancel_right₀ _ hstar_pos.ne']
    _ ≤ 1 - pLo +
          (τ * pLo * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo))) /
            (pLo * ∑ i ∈ AD', a i) :=
          add_le_add_right (div_le_div_of_nonneg_left hnum_nn (mul_pos hpLo hsum_pos) hstar_lb) _
    _ = 1 - pLo +
          (τ * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo))) /
            ∑ i ∈ AD', a i := by
          congr 1
          field_simp [hpLo.ne']

/-- **Corollary 4 for Remark 2 shifted `[ECA-SP]_ε` (`0 < |S| < |D|`, `θ ≥ 2`)**:
under `0 < ε ≤ pLo / θ`, the exact Corollary 4 approximation bound holds verbatim in the
`⌊γ⌋ = 0` regime (`A^{\underline{D}} = A^{D'}`). -/
theorem corollary_general_shift [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (hS : 0 < Fintype.card S) (hcard : Fintype.card S < Fintype.card D) {θ : ℕ} (hθ : 2 ≤ θ)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) {u : D → S → ℝ} {a : D → ℝ} (ha_nn : ∀ i, 0 ≤ a i)
    (ha_pos : ∃ i₀, 0 < a i₀) (hu : ∀ i j, a i ≤ u i j) {p : D → S → unitInterval}
    {pLo pHi : ℝ} (hpLo : 0 < pLo) (hε_le : ε ≤ pLo / (θ : ℝ))
    (hp : ∀ i j, pLo ≤ (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi)
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ}
    (hx_star : IsOptimalSP θ u ξ μ x_star)
    (hxA : IsOptimalECASPShift ε τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z) :
    let AD_low : Finset D := heterLowerDemands S θ a
    0 < objE u ξ μ x_star ∧
      approxGap u ξ μ x_star xA ≤
        1 - pLo +
          (τ * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            ∑ i ∈ AD_low, a i := by
  have hD_pos : 0 < Fintype.card D := hS.trans hcard
  have hfl0 : Nat.floor (supplyDemandRatio D S) = 0 := by
    rw [supplyDemandRatio_def, Nat.floor_eq_zero, div_lt_one (by exact_mod_cast hD_pos)]
    exact_mod_cast hcard
  have hAD_eq : heterLowerDemands S θ a = heterTopDemands S θ a := by
    simp [heterLowerDemands_def, hfl0]
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hD_pos
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hS
  have hp_le : pLo ≤ pHi := (hp i₀ j₀).1.trans (hp i₀ j₀).2
  have hexp := corollary_general_shift_explicit hS hcard (by omega : 1 ≤ θ) hε hτ ha_nn ha_pos
    hu hpLo hε_le hp hLaw (isHeterTopDemands_heterTopDemands S θ a) hx_star hxA
  have hnum_le := shift_log_bound_le_paper hcard hθ hε hτ hpLo hε_le hp_le
  have hnum_div : τ * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo)) ≤
      τ * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo) := by
    have hmul : pLo * (τ * (Fintype.card S : ℝ) * Real.log ((pHi / pLo) * (1 + ε / pLo))) ≤
        pLo * (τ * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) := by
      linarith
    exact le_of_mul_le_mul_left hmul hpLo
  have hsum_nn : 0 ≤ ∑ i ∈ heterTopDemands S θ a, a i :=
    Finset.sum_nonneg fun i _ ↦ ha_nn i
  refine ⟨hexp.1, ?_⟩
  rw [hAD_eq]
  exact hexp.2.trans (add_le_add_right (div_le_div_of_nonneg_right hnum_div hsum_nn) _)

end ShiftedGuarantees

end Papers.arxiv_2510_19122

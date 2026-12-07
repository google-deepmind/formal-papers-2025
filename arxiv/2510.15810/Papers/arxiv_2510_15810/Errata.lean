module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis F. Abanto-Leon, Setareh Maghsudi,
   "Resilient Full-Duplex ISAC in the Face of Imperfect SI Cancellation: Globally Optimal
   Timeslot Allocation and Beam Selection", arXiv:2510.15810 (v2),
   https://arxiv.org/abs/2510.15810v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15810.Complexity
public import Papers.arxiv_2510_15810.Reformulation

/-!
# Formalization Witnesses and Source Discrepancy Examples

Provides joint non-vacuity verification for `IsReformFeasible`, `reformThroughputObj`, and
`problem_equiv` on `benchmarkParams`, together with explicit compiling witnesses documenting two
statement discrepancies in Section III (`sections/proposed-approach.tex`) of
`arXiv:2510.15810v2`:

1. In the Remark (`sec:proposed-approach`), the stated worst-case cardinality
   $\binom{S}{M_{\mathrm{sen}}} L_{\mathrm{rx}}^{M_{\mathrm{sen}}}
   L_{\mathrm{tx}}^{S - M_{\mathrm{sen}}}$ undercounts the feasible discrete beam-selection
   configurations of $\mathcal{P}'(\boldsymbol{\Omega}')$ because every active sensing slot
   ($\zeta_s = 1 \implies \gamma_s = 1$) also selects a transmit codeword via $\mathrm{C}_6$,
   giving $(L_{\mathrm{tx}} L_{\mathrm{rx}})^{M_{\mathrm{sen}}}$ choices on sensing slots,
   and $\mathrm{C}_1, \mathrm{C}_4, \mathrm{C}_{13}$ allow more than $M_{\mathrm{sen}}$
   sensing slots, communication on sensing slots, and idle slots.
2. In Procedure 2 (`proc:procedure-2`), replacing $\mathrm{E}_{\mathrm{aux},3}$ by
   $\mathrm{E}_1$--$\mathrm{E}_3$ leaves the epigraph variable $z_s$ non-unique whenever the
   signal bound strictly exceeds the worst-case interference-plus-noise threshold.

## Main declarations

- `Papers.arxiv_2510_15810.benchmarkReformVars`: Reformulated lift of `benchmarkOrigVars`.
- `Papers.arxiv_2510_15810.benchmark_reform_feasible_pos`: Joint non-vacuity witness showing
  `IsReformFeasible benchmarkParams benchmarkReformVars` with strictly positive objective
  `0 < reformThroughputObj benchmarkParams benchmarkReformVars` (equal to `400`).
- `Papers.arxiv_2510_15810.remarkComplexityParams` and
  `Papers.arxiv_2510_15810.remark_complexity_undercounts`: Explicit parameter configuration
  ($S = M_{\mathrm{sen}} = 1$, $L_{\mathrm{tx}} = 2$, $L_{\mathrm{rx}} = 1$) with two distinct
  feasible reformulated solutions while $\binom{1}{1} \cdot 1^1 \cdot 2^0 = 1$.
- `Papers.arxiv_2510_15810.proc2_nonunique_z_witness`: Witness exhibiting two feasible
  `ReformulatedVars` instances on `remarkComplexityParams` sharing the exact same underlying
  original solution but having distinct `z` components.

## Source correspondence

- `sections/proposed-approach.tex` (Procedure 2 `proc:procedure-2` and Complexity Remark):
  `remark_complexity_undercounts`, `proc2_nonunique_z_witness`.

## Formalization Notes

- Both discrepancies are recorded in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_15810

open scoped BigOperators

/-- Reformulated solution lifted from `benchmarkOrigVars` via `origToReform`. -/
noncomputable def benchmarkReformVars : ReformulatedVars benchmarkParams :=
  origToReform benchmarkParams benchmarkOrigVars

/-- Joint non-vacuity and non-triviality check for $\mathcal{P}'(\boldsymbol{\Omega}')$:
`benchmarkReformVars` satisfies `IsReformFeasible` and achieves positive throughput equal
to `400` ($2 \times 200 \cdot \log_2(1 + 1)$). -/
theorem benchmark_reform_feasible_pos :
    IsReformFeasible benchmarkParams benchmarkReformVars ∧
      reformThroughputObj benchmarkParams benchmarkReformVars =
        throughputObj benchmarkParams benchmarkOrigVars ∧
      0 < reformThroughputObj benchmarkParams benchmarkReformVars ∧
      throughputObj benchmarkParams benchmarkOrigVars = 400 := by
  obtain ⟨hf, hobj⟩ :=
    origToReform_feasible_and_obj benchmarkParams benchmarkParams_wellPosed
      benchmarkOrigVars benchmark_feasible
  have hval : throughputObj benchmarkParams benchmarkOrigVars = 400 :=
    benchmarkOrigVars_throughputObj
  refine ⟨hf, hobj, ?_, hval⟩
  change 0 < reformThroughputObj benchmarkParams (origToReform benchmarkParams benchmarkOrigVars)
  rw [hobj, hval]
  norm_num

/-- Minimal well-posed parameter configuration with $S = M_{\mathrm{sen}} = 1$,
$L_{\mathrm{tx}} = 2$, and $L_{\mathrm{rx}} = 1$, for which the Remark complexity formula
$\binom{S}{M_{\mathrm{sen}}} L_{\mathrm{rx}}^{M_{\mathrm{sen}}}
L_{\mathrm{tx}}^{S - M_{\mathrm{sen}}}$ evaluates to $1$. -/
noncomputable def remarkComplexityParams : SystemParams where
  S := 1
  Ntx := 2
  Nrx := 1
  Dtx := 2
  Btx := 1
  Drx := 1
  Brx := 1
  txCodebook := fun b ↦ EuclideanSpace.single ⟨b.val, by omega⟩ 1
  rxCodebook := fun _ ↦ EuclideanSpace.single (0 : Fin 1) 1
  commChannel := WithLp.toLp 2 ![1, 1]
  noiseCom := 1
  targetAngle := Real.pi / 2
  reflectionCoeff := 1
  wavelength := 1
  txSpacing := 1 / 2
  rxSpacing := 1 / 2
  siChannel := 0
  estSiFactor := 0
  siErrorBound := 0
  noiseSen := 1
  sinrThreshold := 1 / 4
  minSenSlots := 1
  bandwidth := 200
  slotDuration := 1

private lemma norm_euclideanSpace_single_one_errata {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℂ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ x : Fin n, ‖(EuclideanSpace.single i (1 : ℂ)) x‖ ^ 2 =
        if x = i then (1 : ℝ) else 0 := by
      intro x
      simp only [PiLp.single_apply]
      split_ifs <;> norm_num
    simp_rw [hpt]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℂ))]

lemma remarkComplexityParams_wellPosed : remarkComplexityParams.IsWellPosed where
  noiseCom_pos := by norm_num [remarkComplexityParams]
  noiseSen_pos := by norm_num [remarkComplexityParams]
  reflectionCoeff_ne_zero := by norm_num [remarkComplexityParams]
  estSiFactor_nonneg := by norm_num [remarkComplexityParams]
  siErrorBound_nonneg := by norm_num [remarkComplexityParams]
  sinrThreshold_nonneg := by norm_num [remarkComplexityParams]
  bandwidth_pos := by norm_num [remarkComplexityParams]
  slotDuration_pos := by norm_num [remarkComplexityParams]
  txCodebook_norm := fun b ↦ by
    dsimp [remarkComplexityParams]
    exact norm_euclideanSpace_single_one_errata ⟨b.val, by omega⟩
  rxCodebook_norm := fun _ ↦ by
    dsimp [remarkComplexityParams]
    exact norm_euclideanSpace_single_one_errata 0
  minSenSlots_le := by norm_num [remarkComplexityParams]
  ltx_pos := by norm_num [remarkComplexityParams]
  lrx_pos := by norm_num [remarkComplexityParams]

private noncomputable def remarkOrigBeam (b₀ : Fin 2) : OriginalVars remarkComplexityParams where
  κ := fun _ ↦ 0
  ζ := fun _ ↦ 1
  γ := fun _ ↦ 1
  χ := fun b _ ↦ if b.val = b₀.val then 1 else 0
  ρ := fun _ _ ↦ 1
  t := fun _ ↦ remarkComplexityParams.txCodebook ⟨b₀.val, by dsimp [remarkComplexityParams]; omega⟩
  r := fun _ ↦ remarkComplexityParams.rxCodebook ⟨0, by norm_num [remarkComplexityParams]⟩

private lemma remarkSteering_normSq (b₀ : Fin 2) :
    ‖inner ℂ (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))
      (WithLp.toLp 2 (remarkComplexityParams.sensingSteeringMatrix.mulVec
        (EuclideanSpace.single b₀ (1 : ℂ)).ofLp))‖ ^ 2 = 1 / 2 := by
  rw [EuclideanSpace.inner_single_left]
  have hmv :
      (WithLp.toLp 2 (remarkComplexityParams.sensingSteeringMatrix.mulVec
        (EuclideanSpace.single b₀ (1 : ℂ)).ofLp)).ofLp (0 : Fin 1) =
        remarkComplexityParams.sensingSteeringMatrix ⟨0, by norm_num [remarkComplexityParams]⟩
          ⟨b₀.val, by dsimp [remarkComplexityParams]; omega⟩ := by
    change (∑ j : Fin 2,
      remarkComplexityParams.sensingSteeringMatrix ⟨0, by norm_num [remarkComplexityParams]⟩
        ⟨j.val, by dsimp [remarkComplexityParams]; omega⟩ *
        (EuclideanSpace.single b₀ (1 : ℂ)).ofLp j) =
      remarkComplexityParams.sensingSteeringMatrix ⟨0, by norm_num [remarkComplexityParams]⟩
        ⟨b₀.val, by dsimp [remarkComplexityParams]; omega⟩
    have hsingle : ∀ j : Fin 2, (EuclideanSpace.single b₀ (1 : ℂ)).ofLp j =
        if j = b₀ then (1 : ℂ) else 0 := fun j ↦ by simp [PiLp.single_apply]
    simp_rw [hsingle]
    rw [Fin.sum_univ_two]
    fin_cases b₀ <;> simp
  change ‖(starRingEnd ℂ) (1 : ℂ) *
      (WithLp.toLp 2 (remarkComplexityParams.sensingSteeringMatrix.mulVec
        (EuclideanSpace.single b₀ (1 : ℂ)).ofLp)).ofLp (0 : Fin 1)‖ ^ 2 = 1 / 2
  rw [hmv, SystemParams.sensingSteeringMatrix_apply, SystemParams.rxSteering_def,
    SystemParams.txSteering_def]
  simp only [steeringVec_apply]
  dsimp [remarkComplexityParams]
  fin_cases b₀ <;>
    simp only [map_one, one_mul, one_div, div_one, CharP.cast_eq_zero,
      Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv, Complex.norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)] <;>
    norm_num

private lemma remarkOrigBeam_feasible (b₀ : Fin 2) :
    IsOrigFeasible remarkComplexityParams (remarkOrigBeam b₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; simp [remarkOrigBeam]
  · intro s; simp [remarkOrigBeam]
  · intro s; simp [remarkOrigBeam]
  · rw [c4_slotHorizon_iff]
    dsimp [remarkOrigBeam]
    simp
  · intro b s
    dsimp [remarkOrigBeam]
    split_ifs <;> simp
  · intro s
    dsimp [remarkOrigBeam]
    change ∑ b : Fin (2 * 1), (if b.val = b₀.val then (1 : ℝ) else 0) = 1
    rw [Fin.sum_univ_two]
    fin_cases b₀ <;> norm_num
  · intro s
    ext i
    dsimp [remarkOrigBeam, remarkComplexityParams]
    change (EuclideanSpace.single b₀ (1 : ℂ)).ofLp i =
      (∑ b : Fin 2,
        ((if b.val = b₀.val then (1 : ℝ) else 0 : ℝ) : ℂ) •
          EuclideanSpace.single b (1 : ℂ)).ofLp i
    rw [Fin.sum_univ_two]
    change (EuclideanSpace.single b₀ (1 : ℂ)).ofLp i =
      ((if (0 : Fin 2).val = b₀.val then (1 : ℝ) else 0 : ℝ) : ℂ) *
          (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp i +
        ((if (1 : Fin 2).val = b₀.val then (1 : ℝ) else 0 : ℝ) : ℂ) *
          (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp i
    fin_cases b₀ <;> fin_cases i <;> simp
  · intro c s; simp [remarkOrigBeam]
  · intro s
    dsimp [remarkOrigBeam]
    change ∑ _ : Fin (1 * 1), (1 : ℝ) = 1
    simp
  · intro s
    ext i
    dsimp [remarkOrigBeam, remarkComplexityParams]
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)).ofLp i =
      (∑ _ : Fin (1 * 1), (1 : ℂ) • EuclideanSpace.single (0 : Fin 1) (1 : ℂ)).ofLp i
    simp
  · intro υ _ s
    have hsi0 : remarkComplexityParams.residualSiChannel υ = 0 := by
      ext m n
      rw [SystemParams.residualSiChannel_apply]
      dsimp [remarkComplexityParams]
      exact mul_zero _
    have hsteer :
        ‖inner ℂ (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))
          (WithLp.toLp 2 (remarkComplexityParams.sensingChannel.mulVec
            (EuclideanSpace.single b₀ (1 : ℂ)).ofLp))‖ ^ 2 = 1 / 2 := by
      have hsc : remarkComplexityParams.sensingChannel =
          remarkComplexityParams.sensingSteeringMatrix := by
        rw [SystemParams.sensingChannel_def]
        dsimp [remarkComplexityParams]
        exact one_smul _ _
      rw [hsc]
      exact remarkSteering_normSq b₀
    have hnorm0 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℂ)‖ = 1 :=
      norm_euclideanSpace_single_one_errata 0
    rw [sensingSinr_def, hsi0]
    have hζ : (remarkOrigBeam b₀).ζ s = 1 := rfl
    have hr : (remarkOrigBeam b₀).r s = EuclideanSpace.single (0 : Fin 1) (1 : ℂ) := rfl
    have ht : (remarkOrigBeam b₀).t s = EuclideanSpace.single b₀ (1 : ℂ) := rfl
    have hzero_in :
        inner ℂ (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))
          (WithLp.toLp 2 ((0 : Matrix (Fin 1) (Fin 2) ℂ).mulVec
            (EuclideanSpace.single b₀ (1 : ℂ)).ofLp)) = 0 := by
      rw [Matrix.zero_mulVec, WithLp.toLp_zero, inner_zero_right]
    have hsinr_val : remarkComplexityParams.sinrThreshold = 1 / 4 := rfl
    have hnoise_val : remarkComplexityParams.noiseSen = 1 := rfl
    rw [hζ, hr, ht]
    change (remarkComplexityParams.sinrThreshold : ℝ) * (1 : ℝ) ≤
      ‖inner ℂ (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))
          (WithLp.toLp 2 (remarkComplexityParams.sensingChannel.mulVec
            (EuclideanSpace.single b₀ (1 : ℂ)).ofLp)) * (1 : ℂ)‖ ^ 2 /
        (‖inner ℂ (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))
            (WithLp.toLp 2 ((0 : Matrix (Fin 1) (Fin 2) ℂ).mulVec
              (EuclideanSpace.single b₀ (1 : ℂ)).ofLp)) * (1 : ℂ)‖ ^ 2 +
          remarkComplexityParams.noiseSen * ‖EuclideanSpace.single (0 : Fin 1) (1 : ℂ)‖ ^ 2)
    rw [mul_one, mul_one, hzero_in, zero_mul, norm_zero, zero_pow (by decide), zero_add,
      hsteer, hnorm0, hsinr_val, hnoise_val]
    norm_num
  · change (remarkComplexityParams.minSenSlots : ℝ) ≤ ∑ _ : Fin 1, (1 : ℝ)
    norm_num [remarkComplexityParams]

/-- Explicit counterexample to the Remark complexity formula (`sec:proposed-approach`):
for `remarkComplexityParams` ($S = M_{\mathrm{sen}} = 1$, $L_{\mathrm{tx}} = 2$,
$L_{\mathrm{rx}} = 1$), the formula $\binom{S}{M_{\mathrm{sen}}} L_{\mathrm{rx}}^{M_{\mathrm{sen}}}
L_{\mathrm{tx}}^{S - M_{\mathrm{sen}}}$ equals $1$, yet there exist two distinct feasible
reformulated schedules $\boldsymbol{\Omega}'_0 \neq \boldsymbol{\Omega}'_1$ (selecting
transmit beams $b = 0$ and $b = 1$ in the sensing slot). -/
theorem remark_complexity_undercounts :
    Nat.card (SlotBeamSchedule remarkComplexityParams.S remarkComplexityParams.minSenSlots
      remarkComplexityParams.Ltx remarkComplexityParams.Lrx) = 1 ∧
      ∃ Ω'₀ Ω'₁ : ReformulatedVars remarkComplexityParams,
        IsReformFeasible remarkComplexityParams Ω'₀ ∧
        IsReformFeasible remarkComplexityParams Ω'₁ ∧
        Ω'₀.χ ≠ Ω'₁.χ := by
  have hcard : Nat.card (SlotBeamSchedule remarkComplexityParams.S
      remarkComplexityParams.minSenSlots remarkComplexityParams.Ltx
      remarkComplexityParams.Lrx) = 1 := by
    rw [arbitrarySensingSlots_worstCase_card]
    norm_num [remarkComplexityParams]
  let Ω'₀ := origToReform remarkComplexityParams (remarkOrigBeam 0)
  let Ω'₁ := origToReform remarkComplexityParams (remarkOrigBeam 1)
  have hf0 := (origToReform_feasible_and_obj remarkComplexityParams
    remarkComplexityParams_wellPosed (remarkOrigBeam 0) (remarkOrigBeam_feasible 0)).1
  have hf1 := (origToReform_feasible_and_obj remarkComplexityParams
    remarkComplexityParams_wellPosed (remarkOrigBeam 1) (remarkOrigBeam_feasible 1)).1
  have hne : Ω'₀.χ ≠ Ω'₁.χ := by
    intro h
    have hval := congrFun (congrFun h ⟨0, by norm_num [remarkComplexityParams]⟩)
      ⟨0, by norm_num [remarkComplexityParams]⟩
    change (remarkOrigBeam 0).χ ⟨0, by norm_num [remarkComplexityParams]⟩
      ⟨0, by norm_num [remarkComplexityParams]⟩ =
      (remarkOrigBeam 1).χ ⟨0, by norm_num [remarkComplexityParams]⟩
      ⟨0, by norm_num [remarkComplexityParams]⟩ at hval
    dsimp [remarkOrigBeam] at hval
    norm_num at hval
  exact ⟨hcard, Ω'₀, Ω'₁, hf0, hf1, hne⟩

/-- Epigraph slack witness for Procedure 2 (`proc:procedure-2`): replacing
$\mathrm{E}_{\mathrm{aux},3}$ by $\mathrm{E}_1$--$\mathrm{E}_3$ leaves `z` non-unique on a
feasible solution whenever signal power strictly exceeds the worst-case interference-plus-noise
lower bound. On `remarkComplexityParams`, signal power equals `1 / 2` while the $\mathrm{E}_3$
lower bound equals `1 / 4`, admitting distinct feasible `z` values `1 / 2` and `1 / 4` for the
same underlying slot and beam allocation. -/
theorem proc2_nonunique_z_witness :
    ∃ Ω'₀ Ω'₁ : ReformulatedVars remarkComplexityParams,
      IsReformFeasible remarkComplexityParams Ω'₀ ∧
      IsReformFeasible remarkComplexityParams Ω'₁ ∧
      reformToOrig remarkComplexityParams Ω'₀ = reformToOrig remarkComplexityParams Ω'₁ ∧
      Ω'₀.z ≠ Ω'₁.z := by
  let Ω₀ := remarkOrigBeam 0
  let Ω'₀ := origToReform remarkComplexityParams Ω₀
  let Ω'₁ : ReformulatedVars remarkComplexityParams := { Ω'₀ with z := fun _ ↦ 1 / 4 }
  have hf0 := (origToReform_feasible_and_obj remarkComplexityParams
    remarkComplexityParams_wellPosed Ω₀ (remarkOrigBeam_feasible 0)).1
  have hz0 : ∀ s : Fin remarkComplexityParams.S, Ω'₀.z s = 1 / 2 := by
    intro s
    have hr : Ω₀.r s = EuclideanSpace.single (0 : Fin 1) (1 : ℂ) := rfl
    have ht : Ω₀.t s = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := rfl
    change ‖inner ℂ (Ω₀.r s) (remarkComplexityParams.sensingSteeringMatrix.mulVec
      (Ω₀.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 = 1 / 2
    rw [hr, ht]
    exact remarkSteering_normSq 0
  have hf1 : IsReformFeasible remarkComplexityParams Ω'₁ := by
    rcases hf0 with ⟨hc1, hc2, hc4, hc5, hc6, hc8, hc9, hc13,
      hd1, hd2, hd3, hd4, _, hf1, hf2, hf3, hf4, hg1, hg2, hg3, hg4, hg5, hg6⟩
    refine ⟨hc1, hc2, hc4, hc5, hc6, hc8, hc9, hc13,
      hd1, hd2, hd3, hd4, ?_, hf1, hf2, hf3, hf4, ?_, hg2, hg3, hg4, hg5, ?_⟩
    · intro _; norm_num [Ω'₁]
    · intro s
      have h0 := hg1 s
      change (1 / 4 : ℝ) ≤ _
      have hz0' := h0
      rw [hz0 s] at hz0'
      linarith
    · intro s
      have hnorm : ∀ c : Fin remarkComplexityParams.Lrx,
          ‖remarkComplexityParams.rxCodebook c‖ ^ 2 = 1 := fun c ↦ by
        rw [remarkComplexityParams_wellPosed.rxCodebook_norm c]
        norm_num
      have hsi : ∀ b c,
          ‖inner ℂ (remarkComplexityParams.rxCodebook c)
            (remarkComplexityParams.siChannel.mulVec
              (remarkComplexityParams.txCodebook b).ofLp |> WithLp.toLp 2) *
            (Ω'₁.π b c s : ℂ)‖ ^ 2 = 0 := by
        intro b c
        have hzero : remarkComplexityParams.siChannel = 0 := rfl
        rw [hzero]
        simp
      change (1 / 4 : ℝ) ≥
        (remarkComplexityParams.sinrThreshold / ‖remarkComplexityParams.reflectionCoeff‖ ^ 2) *
          ((remarkComplexityParams.estSiFactor + remarkComplexityParams.siErrorBound) ^ 2 *
            (∑ b : Fin remarkComplexityParams.Ltx, ∑ c : Fin remarkComplexityParams.Lrx,
              ‖inner ℂ (remarkComplexityParams.rxCodebook c)
                (remarkComplexityParams.siChannel.mulVec
                  (remarkComplexityParams.txCodebook b).ofLp |> WithLp.toLp 2) *
                (Ω'₁.π b c s : ℂ)‖ ^ 2) +
            remarkComplexityParams.noiseSen *
              ∑ c : Fin remarkComplexityParams.Lrx,
                ‖remarkComplexityParams.rxCodebook c‖ ^ 2 * Ω'₁.ρ c s)
      simp_rw [hsi, Finset.sum_const_zero, mul_zero, zero_add]
      have hsum : ∑ c : Fin remarkComplexityParams.Lrx,
          ‖remarkComplexityParams.rxCodebook c‖ ^ 2 * Ω'₁.ρ c s = 1 := by
        simp_rw [hnorm, one_mul]
        exact hc9 s
      rw [hsum]
      norm_num [remarkComplexityParams]
  have heq : reformToOrig remarkComplexityParams Ω'₀ =
      reformToOrig remarkComplexityParams Ω'₁ := rfl
  have hzne : Ω'₀.z ≠ Ω'₁.z := by
    intro h
    have hzval := congrFun h ⟨0, by norm_num [remarkComplexityParams]⟩
    rw [hz0 ⟨0, by norm_num [remarkComplexityParams]⟩] at hzval
    dsimp [Ω'₁] at hzval
    norm_num at hzval
  exact ⟨Ω'₀, Ω'₁, hf0, hf1, heq, hzne⟩

end Papers.arxiv_2510_15810

module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.VariationOfConstants

/-!
# Moment Estimates for Option Inventory and Controlled Hawkes Intensities (Lemmas A.1–A.2)

Formalization of Lemma A.1 (`\label{LEM:market_making_inventory_moments}`) and Lemma A.2
(`\label{LEM:market_making_hawkes_bounds_with_intervention}`) from Paulin Aubert, Etienne
Chevalier, and Vathana Ly Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, Appendix A.1).

## Main declarations

- **Option inventory moment bounds (Lemma A.1, `main.tex` lines 1506–1546)**:
  `boundedIntensity_counting_moments`, `optionInventory_moments`.
- **Controlled Hawkes intensity & counting moment bounds (Lemma A.2, `main.tex` lines 1548–1666)**:
  `hawkes_moments_with_intervention_first`, `hawkes_moments_with_intervention_second`.

## Source correspondence

- `\label{LEM:market_making_inventory_moments}`, `\label{eq:inventory_moments_bound}`
  (`main.tex` lines 1506–1546): `boundedIntensity_counting_moments`, `optionInventory_moments`.
- `\label{LEM:market_making_hawkes_bounds_with_intervention}`,
  `\label{EQN:hawkes_bound_with_intervention}` (`main.tex` lines 1548–1666):
  `hawkes_moments_with_intervention_first`, `hawkes_moments_with_intervention_second`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2511_02518

section OptionInventoryMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- First and second moment bounds for an orderly counting process `N` whose `(ℱ, μ)`-stochastic
intensity `r` is uniformly bounded by `lamBar ≥ 0` on `[0, T]` (`main.tex` lines 1518–1537):
`𝔼[N_u] ≤ lamBar * u`, `MemLp (N u) 2 μ`, and
`𝔼[(N_u)²] ≤ 2 * lamBar * u + 2 * (lamBar * u)²`. -/
theorem boundedIntensity_counting_moments {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    {T lamBar u : ℝ} (hu : u ∈ Icc 0 T) (hlamBar : 0 ≤ lamBar)
    (hr : IsStochasticIntensity ℱ μ N r)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hN : ∀ s ≥ 0, ∀ ω, N s ω = seqCountingProcess τ s ω)
    (hr_le : ∀ s ∈ Icc 0 T, ∀ ω, r s ω ≤ lamBar) :
    ∫ ω, N u ω ∂μ ≤ lamBar * u ∧
    MemLp (N u) 2 μ ∧
    ∫ ω, (N u ω) ^ 2 ∂μ ≤ 2 * (lamBar * u) + 2 * (lamBar * u) ^ 2 := by
  have hN0 : N 0 =ᵐ[μ] 0 := ae_of_all μ fun ω ↦ by
    rw [Pi.zero_apply, hN 0 le_rfl ω, seqCountingProcess_eq_epochCount (hτ ω) 0,
      epochCount_zero_of_pos (hτ ω) (hτ0 ω), Nat.cast_zero]
  have hΛ_bd : ∀ ω, 0 ≤ integratedIntensity r u ω ∧ integratedIntensity r u ω ≤ lamBar * u := by
    intro ω
    have hnn : 0 ≤ integratedIntensity r u ω :=
      setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hr.nonneg hs.1.le ω
    have hle : integratedIntensity r u ω ≤ ∫ _ in Ioc 0 u, lamBar := by
      refine setIntegral_mono_on (hr.integrableOn_Ioc hu.1 ω)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s hs ↦ ?_
      exact hr_le s ⟨hs.1.le, hs.2.trans hu.2⟩ ω
    have hconst : (∫ _ in Ioc 0 u, lamBar) = lamBar * u := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hu.1, sub_zero, smul_eq_mul, mul_comm]
    exact ⟨hnn, hle.trans_eq hconst⟩
  have hEN_eq : ∫ ω, N u ω ∂μ = ∫ ω, integratedIntensity r u ω ∂μ :=
    hr.integral_eq_integral_setIntegral_Ioc hN0 hu.1
  have hEN_le : ∫ ω, N u ω ∂μ ≤ lamBar * u := by
    rw [hEN_eq]
    calc ∫ ω, integratedIntensity r u ω ∂μ
        ≤ ∫ _, lamBar * u ∂μ := integral_mono (hr.integrable_integratedIntensity u)
          (integrable_const _) fun ω ↦ (hΛ_bd ω).2
      _ = lamBar * u := by simp
  have hΛ_L2 : MemLp (integratedIntensity r u) 2 μ := by
    refine (memLp_const (lamBar * u)).mono
      (hr.integrable_integratedIntensity u).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hΛ_bd ω).1,
      abs_of_nonneg (mul_nonneg hlamBar hu.1)]
    exact (hΛ_bd ω).2
  have hM_L2 := (memLp_two_compensatedCount_and_integral_sq_le hr hτ hτ0 hN hu.1).1
  have hM_sq := integral_sq_compensatedCount_eq_of_memLp_two hr hτ hτ0 hN hu.1 hΛ_L2
  have hNu_decomp : N u = compensatedCount N r u + integratedIntensity r u := by
    ext ω; simp [compensatedCount_apply]
  have hNu_L2 : MemLp (N u) 2 μ := hNu_decomp ▸ (hM_L2.add hΛ_L2)
  have hΛ_sq_le : ∫ ω, (integratedIntensity r u ω) ^ 2 ∂μ ≤ (lamBar * u) ^ 2 := by
    calc ∫ ω, (integratedIntensity r u ω) ^ 2 ∂μ
        ≤ ∫ _, (lamBar * u) ^ 2 ∂μ := integral_mono hΛ_L2.integrable_sq (integrable_const _)
          fun ω ↦ pow_le_pow_left₀ (hΛ_bd ω).1 (hΛ_bd ω).2 2
      _ = (lamBar * u) ^ 2 := by simp
  have hNu_sq_le : ∫ ω, (N u ω) ^ 2 ∂μ ≤ 2 * (lamBar * u) + 2 * (lamBar * u) ^ 2 := by
    have hpt : ∀ ω, (N u ω) ^ 2 ≤
        2 * (compensatedCount N r u ω) ^ 2 + 2 * (integratedIntensity r u ω) ^ 2 := by
      intro ω
      have heq : N u ω = compensatedCount N r u ω + integratedIntensity r u ω := by
        simp [compensatedCount_apply]
      rw [heq]
      nlinarith [sq_nonneg (compensatedCount N r u ω - integratedIntensity r u ω)]
    have hint_rhs : Integrable (fun ω ↦ 2 * (compensatedCount N r u ω) ^ 2 +
        2 * (integratedIntensity r u ω) ^ 2) μ :=
      (hM_L2.integrable_sq.const_mul 2).add (hΛ_L2.integrable_sq.const_mul 2)
    calc ∫ ω, (N u ω) ^ 2 ∂μ
        ≤ ∫ ω, (2 * (compensatedCount N r u ω) ^ 2 + 2 * (integratedIntensity r u ω) ^ 2) ∂μ :=
          integral_mono hNu_L2.integrable_sq hint_rhs hpt
      _ = 2 * (∫ ω, (compensatedCount N r u ω) ^ 2 ∂μ) +
          2 * (∫ ω, (integratedIntensity r u ω) ^ 2 ∂μ) := by
          rw [integral_add (hM_L2.integrable_sq.const_mul 2) (hΛ_L2.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (lamBar * u) + 2 * (lamBar * u) ^ 2 := by rw [hM_sq, ← hEN_eq]; linarith
  exact ⟨hEN_le, hNu_L2, hNu_sq_le⟩

private lemma sq_add_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := by
  linarith [sq_add_two_le (a + b) (c + d), sq_add_two_le a b, sq_add_two_le c d]

/-- **Lemma A.1 (Moment bounds for the option inventory)**
(`\label{LEM:market_making_inventory_moments}`, `main.tex` lines 1506–1546):
For `I_u = optionInventoryProcess i Nb Na t u` on `t ≤ u ≤ T` driven by orderly bid/ask Cox
arrivals with `(ℱ, μ)`-stochastic intensities bounded by `lamBBar > 0` and `lamABar > 0`, there
exist constants `C1_I, C2_I > 0` depending only on `(T, lamBBar, lamABar)` such that
`𝔼[|I_u|] ≤ C1_I * (1 + |i|)`, `MemLp (I_u) 2 μ`, and `𝔼[|I_u|²] ≤ C2_I * (1 + i²)` uniformly for
all `t, u` with `0 ≤ t ≤ u ≤ T` and all `i : ℤ`. -/
theorem optionInventory_moments {T lamBBar lamABar : ℝ}
    (hT : 0 ≤ T) (hlamB : 0 < lamBBar) (hlamA : 0 < lamABar) :
    ∃ C1_I C2_I : ℝ, 0 < C1_I ∧ 0 < C2_I ∧
      ∀ {Nb Na rb ra : ℝ → Ω → ℝ} {τb τa : ℕ → Ω → ℝ} {t u : ℝ} (i : ℤ),
        0 ≤ t → t ≤ u → u ≤ T →
        IsStochasticIntensity ℱ μ Nb rb →
        IsStochasticIntensity ℱ μ Na ra →
        (∀ ω, IsOrderlyJumpSeq (fun n ↦ τb n ω)) → (∀ ω, 0 < τb 0 ω) →
        (∀ s ≥ 0, ∀ ω, Nb s ω = seqCountingProcess τb s ω) →
        (∀ ω, IsOrderlyJumpSeq (fun n ↦ τa n ω)) → (∀ ω, 0 < τa 0 ω) →
        (∀ s ≥ 0, ∀ ω, Na s ω = seqCountingProcess τa s ω) →
        (∀ s ∈ Icc 0 T, ∀ ω, rb s ω ≤ lamBBar) →
        (∀ s ∈ Icc 0 T, ∀ ω, ra s ω ≤ lamABar) →
        Integrable (optionInventoryProcess i Nb Na t u) μ ∧
        MemLp (optionInventoryProcess i Nb Na t u) 2 μ ∧
        ∫ ω, |optionInventoryProcess i Nb Na t u ω| ∂μ ≤ C1_I * (1 + |(i : ℝ)|) ∧
        ∫ ω, |optionInventoryProcess i Nb Na t u ω| ^ 2 ∂μ ≤ C2_I * (1 + (i : ℝ) ^ 2) := by
  let C1_I : ℝ := max 1 (T * (lamABar + lamBBar))
  let C2_I : ℝ := 3 + 6 * (lamABar + lamBBar) * T + 6 * (lamABar ^ 2 + lamBBar ^ 2) * T ^ 2
  have hC1_pos : 0 < C1_I := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC2_pos : 0 < C2_I := by dsimp only [C2_I]; positivity
  refine ⟨C1_I, C2_I, hC1_pos, hC2_pos, ?_⟩
  intro Nb Na rb ra τb τa t u i ht htu huT hrb hra hτb hτb0 hNb hτa hτa0 hNa hrb_le hra_le
  have hu_mem : u ∈ Icc 0 T := ⟨ht.trans htu, huT⟩
  have ht_mem : t ∈ Icc 0 T := ⟨ht, htu.trans huT⟩
  obtain ⟨hENb_u, hNb_u_L2, hNb_u_sq⟩ :=
    boundedIntensity_counting_moments hu_mem hlamB.le hrb hτb hτb0 hNb hrb_le
  obtain ⟨_, hNb_t_L2, _⟩ :=
    boundedIntensity_counting_moments ht_mem hlamB.le hrb hτb hτb0 hNb hrb_le
  obtain ⟨hENa_u, hNa_u_L2, hNa_u_sq⟩ :=
    boundedIntensity_counting_moments hu_mem hlamA.le hra hτa hτa0 hNa hra_le
  obtain ⟨_, hNa_t_L2, _⟩ :=
    boundedIntensity_counting_moments ht_mem hlamA.le hra hτa hτa0 hNa hra_le
  have hinc (N : ℝ → Ω → ℝ) (τ : ℕ → Ω → ℝ) (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω))
      (hN : ∀ s ≥ 0, ∀ ω, N s ω = seqCountingProcess τ s ω) :
      ∀ ω, 0 ≤ N u ω - N t ω ∧ N u ω - N t ω ≤ N u ω := by
    intro ω
    rw [hN u (ht.trans htu) ω, hN t ht ω, seqCountingProcess_eq_epochCount (hτ ω) t,
      seqCountingProcess_eq_epochCount (hτ ω) u]
    have hle : (epochCount (fun n ↦ τ n ω) t : ℝ) ≤ epochCount (fun n ↦ τ n ω) u := by
      exact_mod_cast epochCount_mono (hτ ω) htu
    have h0 : (0 : ℝ) ≤ epochCount (fun n ↦ τ n ω) t := by positivity
    exact ⟨sub_nonneg.mpr hle, by linarith⟩
  have hinc_b := hinc Nb τb hτb hNb
  have hinc_a := hinc Na τa hτa hNa
  have hIu_eq : optionInventoryProcess i Nb Na t u =
      (fun _ ↦ (i : ℝ)) + (Nb u - Nb t) - (Na u - Na t) := by
    ext ω; simp [optionInventoryProcess_apply]
  have hIu_L2 : MemLp (optionInventoryProcess i Nb Na t u) 2 μ := by
    rw [hIu_eq]
    exact ((memLp_const (i : ℝ)).add (hNb_u_L2.sub hNb_t_L2)).sub (hNa_u_L2.sub hNa_t_L2)
  have hIu_int : Integrable (optionInventoryProcess i Nb Na t u) μ := hIu_L2.integrable one_le_two
  have hL1 : ∫ ω, |optionInventoryProcess i Nb Na t u ω| ∂μ ≤ C1_I * (1 + |(i : ℝ)|) := by
    have hpt : ∀ ω, |optionInventoryProcess i Nb Na t u ω| ≤ |(i : ℝ)| + Na u ω + Nb u ω := by
      intro ω
      rw [optionInventoryProcess_apply]
      have h1 : |(i : ℝ) + (Nb u ω - Nb t ω) - (Na u ω - Na t ω)| ≤
          |(i : ℝ)| + |Nb u ω - Nb t ω| + |Na u ω - Na t ω| := by
        calc |(i : ℝ) + (Nb u ω - Nb t ω) - (Na u ω - Na t ω)|
            ≤ |(i : ℝ) + (Nb u ω - Nb t ω)| + |Na u ω - Na t ω| := abs_sub _ _
          _ ≤ |(i : ℝ)| + |Nb u ω - Nb t ω| + |Na u ω - Na t ω| := by
            linarith [abs_add_le (i : ℝ) (Nb u ω - Nb t ω)]
      rw [abs_of_nonneg (hinc_b ω).1, abs_of_nonneg (hinc_a ω).1] at h1
      linarith [(hinc_b ω).2, (hinc_a ω).2]
    have hint_rhs : Integrable (fun ω ↦ |(i : ℝ)| + Na u ω + Nb u ω) μ :=
      ((integrable_const |(i : ℝ)|).add (hra.integrable_process u)).add (hrb.integrable_process u)
    calc ∫ ω, |optionInventoryProcess i Nb Na t u ω| ∂μ
        ≤ ∫ ω, (|(i : ℝ)| + Na u ω + Nb u ω) ∂μ := integral_mono hIu_int.abs hint_rhs hpt
      _ = |(i : ℝ)| + (∫ ω, Na u ω ∂μ) + (∫ ω, Nb u ω ∂μ) := by
          rw [integral_add (f := fun ω ↦ |(i : ℝ)| + Na u ω) (g := Nb u)
              ((integrable_const _).add (hra.integrable_process u)) (hrb.integrable_process u),
            integral_add (f := fun _ ↦ |(i : ℝ)|) (g := Na u)
              (integrable_const _) (hra.integrable_process u)]
          simp
      _ ≤ |(i : ℝ)| + T * (lamABar + lamBBar) := by
          have : u * (lamABar + lamBBar) ≤ T * (lamABar + lamBBar) :=
            mul_le_mul_of_nonneg_right huT (by positivity)
          linarith
      _ ≤ C1_I * (1 + |(i : ℝ)|) := by
          nlinarith [abs_nonneg (i : ℝ), le_max_left (1 : ℝ) (T * (lamABar + lamBBar)),
            le_max_right (1 : ℝ) (T * (lamABar + lamBBar))]
  have hL2 : ∫ ω, |optionInventoryProcess i Nb Na t u ω| ^ 2 ∂μ ≤ C2_I * (1 + (i : ℝ) ^ 2) := by
    have hpt : ∀ ω, |optionInventoryProcess i Nb Na t u ω| ^ 2 ≤
        3 * (i : ℝ) ^ 2 + 3 * (Na u ω) ^ 2 + 3 * (Nb u ω) ^ 2 := by
      intro ω
      rw [sq_abs, optionInventoryProcess_apply]
      set db := Nb u ω - Nb t ω
      set da := Na u ω - Na t ω
      have h3 : ((i : ℝ) + db - da) ^ 2 ≤ 3 * (i : ℝ) ^ 2 + 3 * da ^ 2 + 3 * db ^ 2 := by
        nlinarith [sq_nonneg ((i : ℝ) - db), sq_nonneg ((i : ℝ) + da), sq_nonneg (db + da)]
      linarith [pow_le_pow_left₀ (hinc_a ω).1 (hinc_a ω).2 2,
        pow_le_pow_left₀ (hinc_b ω).1 (hinc_b ω).2 2]
    have hint_lhs : Integrable (fun ω ↦ |optionInventoryProcess i Nb Na t u ω| ^ 2) μ := by
      simpa only [sq_abs] using hIu_L2.integrable_sq
    have hint_rhs : Integrable
        (fun ω ↦ 3 * (i : ℝ) ^ 2 + 3 * (Na u ω) ^ 2 + 3 * (Nb u ω) ^ 2) μ :=
      ((integrable_const _).add (hNa_u_L2.integrable_sq.const_mul 3)).add
        (hNb_u_L2.integrable_sq.const_mul 3)
    have hu2_le : u ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hu_mem.1 huT 2
    have hNa_T : 2 * (lamABar * u) + 2 * (lamABar * u) ^ 2 ≤
        2 * lamABar * T + 2 * lamABar ^ 2 * T ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left huT hlamA.le,
        mul_le_mul_of_nonneg_left hu2_le (sq_nonneg lamABar)]
    have hNb_T : 2 * (lamBBar * u) + 2 * (lamBBar * u) ^ 2 ≤
        2 * lamBBar * T + 2 * lamBBar ^ 2 * T ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left huT hlamB.le,
        mul_le_mul_of_nonneg_left hu2_le (sq_nonneg lamBBar)]
    calc ∫ ω, |optionInventoryProcess i Nb Na t u ω| ^ 2 ∂μ
        ≤ ∫ ω, (3 * (i : ℝ) ^ 2 + 3 * (Na u ω) ^ 2 + 3 * (Nb u ω) ^ 2) ∂μ :=
          integral_mono hint_lhs hint_rhs hpt
      _ = 3 * (i : ℝ) ^ 2 + 3 * (∫ ω, (Na u ω) ^ 2 ∂μ) + 3 * (∫ ω, (Nb u ω) ^ 2 ∂μ) := by
          rw [integral_add
              (f := fun ω ↦ 3 * (i : ℝ) ^ 2 + 3 * (Na u ω) ^ 2)
              (g := fun ω ↦ 3 * (Nb u ω) ^ 2)
              ((integrable_const _).add (hNa_u_L2.integrable_sq.const_mul 3))
              (hNb_u_L2.integrable_sq.const_mul 3),
            integral_add (f := fun _ ↦ 3 * (i : ℝ) ^ 2) (g := fun ω ↦ 3 * (Na u ω) ^ 2)
              (integrable_const _) (hNa_u_L2.integrable_sq.const_mul 3)]
          simp [integral_const_mul]
      _ ≤ 3 * (i : ℝ) ^ 2 + 6 * (lamABar + lamBBar) * T +
          6 * (lamABar ^ 2 + lamBBar ^ 2) * T ^ 2 := by
          linarith [hNa_u_sq.trans hNa_T, hNb_u_sq.trans hNb_T]
      _ ≤ C2_I * (1 + (i : ℝ) ^ 2) := by
          dsimp only [C2_I]
          have h1 : 0 ≤ (lamABar + lamBBar) * T := mul_nonneg (add_pos hlamA hlamB).le hT
          have h2 : 0 ≤ (lamABar ^ 2 + lamBBar ^ 2) * T ^ 2 := by positivity
          nlinarith [sq_nonneg (i : ℝ), h1, h2]
  exact ⟨hIu_int, hIu_L2, hL1, hL2⟩

end OptionInventoryMoments

section HawkesMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **Lemma A.2 Part 1 (First-moment bounds for Hawkes processes with interventions)**
(`\label{LEM:market_making_hawkes_bounds_with_intervention}`, `main.tex` lines 1548–1611):
Under subcritical Hawkes parameters `0 < θ`, `0 ≤ κ`, `κ / θ < 1` (`0 ≤ μ0`), and an adapted
nondecreasing intervention process `H` with `H 0 = 0` and `sup_{t ∈ [0, T]} 𝔼[H_t] ≤ H1Bar`
(`0 ≤ H1Bar`), there exist explicit constants `C1_H, C1_tilde_H > 0` depending only on
`(T, θ, μ0, κ, H1Bar)` such that for all `lam0 ≥ 0` and `t ∈ Icc 0 T`,
`𝔼[λ_t] ≤ C1_H * (1 + lam0)` and `𝔼[N_t] ≤ C1_tilde_H * (1 + lam0)`. -/
theorem hawkes_moments_with_intervention_first {T θ μ0 κ H1Bar : ℝ}
    (hT : 0 ≤ T) (hθ : 0 < θ) (hμ0 : 0 ≤ μ0) (hκ : 0 ≤ κ) (hsub : κ / θ < 1)
    (hH1Bar : 0 ≤ H1Bar) :
    let a := θ - κ
    let C1_H := 1 + θ * μ0 / a + κ * H1Bar
    let C1_tilde_H := (1 + θ * μ0 * T + κ * H1Bar) / a
    0 < C1_H ∧ 0 < C1_tilde_H ∧
      ∀ {N lam H : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ} {lam0 t : ℝ},
        0 ≤ lam0 → t ∈ Icc 0 T →
        IsStochasticIntensity ℱ μ N lam →
        (∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) → (∀ ω, 0 < τ 0 ω) →
        (∀ s ≥ 0, ∀ ω, N s ω = seqCountingProcess τ s ω) →
        (∀ ω, H 0 ω = 0) →
        (∀ ω, MonotoneOn (fun u ↦ H u ω) (Icc 0 T)) →
        (∀ s ∈ Icc 0 T, Integrable (H s) μ ∧ ∫ ω, H s ω ∂μ ≤ H1Bar) →
        (∀ s ∈ Icc 0 T, Integrable (lam s) μ) →
        (∀ ω, ∀ s ∈ Icc 0 T, lam s ω =
          lam0 + θ * μ0 * s - θ * (∫ u in Ioc 0 s, lam u ω) + κ * N s ω + κ * H s ω) →
        ∫ ω, lam t ω ∂μ ≤ C1_H * (1 + lam0) ∧
        ∫ ω, N t ω ∂μ ≤ C1_tilde_H * (1 + lam0) := by
  intro a C1_H C1_tilde_H
  have ha : 0 < a := by dsimp only [a]; linarith [(div_lt_iff₀ hθ).mp hsub]
  have hC1_pos : 0 < C1_H := by dsimp only [C1_H]; positivity
  have hC1t_pos : 0 < C1_tilde_H := by dsimp only [C1_tilde_H]; positivity
  refine ⟨hC1_pos, hC1t_pos, ?_⟩
  intro N lam H τ lam0 t hlam0 ht hr hτ hτ0 hN hH0 hH_mono hH_mom hlam_int hsde
  have hvoc_pt : ∀ u ∈ Icc 0 T, ∀ ω, lam u ω =
      Real.exp (-a * u) * lam0 + (θ * μ0 / a) * (1 - Real.exp (-a * u)) +
      κ * martingaleStieltjesIntegral (fun v ↦ Real.exp (-a * (u - v))) τ lam u ω +
      κ * monotoneExpResidual a (fun v ↦ H v ω) u := by
    intro u hu ω
    exact linearHawkesSDE_eq_variationOfConstants ha.ne' hu.1 (hτ ω) (hτ0 ω)
      (fun s hs ↦ hN s hs.1 ω) (hr.integrableOn_Ioc hu.1 ω)
      ((hH_mono ω).mono (Icc_subset_Icc_right hu.2))
      (fun s hs ↦ hsde ω s ⟨hs.1, hs.2.trans hu.2⟩)
  have hM_int_zero : ∀ u ∈ Icc 0 T,
      Integrable (martingaleStieltjesIntegral (fun v ↦ Real.exp (-a * (u - v))) τ lam u) μ ∧
      ∫ ω, martingaleStieltjesIntegral (fun v ↦ Real.exp (-a * (u - v))) τ lam u ω ∂μ = 0 := by
    intro u hu
    have hg_cont : ContinuousOn (fun v ↦ Real.exp (-a * (u - v))) (Icc 0 u) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.continuousOn
    have hg_bdd : ∀ v ∈ Icc 0 u, |Real.exp (-a * (u - v))| ≤ 1 := by
      intro v hv
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hv.2])
    have hm := martingaleStieltjesIntegral_L2_and_mean_zero hr hτ hτ0 hN hu.1 zero_le_one
      hg_cont hg_bdd
    exact ⟨hm.1.integrable one_le_two, hm.2.1⟩
  have hElam_u : ∀ u ∈ Icc 0 T,
      ∫ ω, lam u ω ∂μ = Real.exp (-a * u) * lam0 + (θ * μ0 / a) * (1 - Real.exp (-a * u)) +
        κ * ∫ ω, monotoneExpResidual a (fun v ↦ H v ω) u ∂μ := by
    intro u hu
    set c_u := Real.exp (-a * u) * lam0 + (θ * μ0 / a) * (1 - Real.exp (-a * u))
    set M_u := martingaleStieltjesIntegral (fun v ↦ Real.exp (-a * (u - v))) τ lam u
    set R_u : Ω → ℝ := fun ω ↦ monotoneExpResidual a (fun v ↦ H v ω) u
    have hKR_int : Integrable (fun ω ↦ κ * R_u ω) μ := by
      rw [show (fun ω ↦ κ * R_u ω) = fun ω ↦ lam u ω - c_u - κ * M_u ω from
        funext fun ω ↦ by linarith [hvoc_pt u hu ω]]
      exact ((hlam_int u hu).sub (integrable_const c_u)).sub ((hM_int_zero u hu).1.const_mul κ)
    have hM_mul_int : Integrable (fun ω ↦ κ * M_u ω) μ := (hM_int_zero u hu).1.const_mul κ
    have h_add1 : Integrable (fun ω ↦ c_u + κ * M_u ω) μ :=
      (integrable_const c_u).add hM_mul_int
    rw [show (fun ω ↦ lam u ω) = fun ω ↦ (c_u + κ * M_u ω) + κ * R_u ω from
        funext fun ω ↦ hvoc_pt u hu ω,
      integral_add h_add1 hKR_int,
      integral_add (integrable_const c_u) hM_mul_int,
      integral_const_mul, (hM_int_zero u hu).2, mul_zero, add_zero, integral_const_mul]
    simp [c_u, R_u]
  have hElam_t : ∫ ω, lam t ω ∂μ ≤ C1_H * (1 + lam0) := by
    have hR_le : ∀ ω, monotoneExpResidual a (fun v ↦ H v ω) t ≤ H t ω := fun ω ↦
      monotoneExpResidual_le ha.le ht.1 ((hH0 ω).symm ▸ le_rfl)
        ((hH_mono ω).mono (Icc_subset_Icc_right ht.2))
    set c_t := Real.exp (-a * t) * lam0 + (θ * μ0 / a) * (1 - Real.exp (-a * t))
    set M_t := martingaleStieltjesIntegral (fun v ↦ Real.exp (-a * (t - v))) τ lam t
    have hKR_int : Integrable (fun ω ↦ κ * monotoneExpResidual a (fun v ↦ H v ω) t) μ := by
      rw [show (fun ω ↦ κ * monotoneExpResidual a (fun v ↦ H v ω) t) =
          fun ω ↦ lam t ω - c_t - κ * M_t ω from funext fun ω ↦ by linarith [hvoc_pt t ht ω]]
      exact ((hlam_int t ht).sub (integrable_const c_t)).sub ((hM_int_zero t ht).1.const_mul κ)
    have hKR_le : ∫ ω, κ * monotoneExpResidual a (fun v ↦ H v ω) t ∂μ ≤ κ * H1Bar := by
      calc ∫ ω, κ * monotoneExpResidual a (fun v ↦ H v ω) t ∂μ
          ≤ ∫ ω, κ * H t ω ∂μ := integral_mono hKR_int ((hH_mom t ht).1.const_mul κ)
            fun ω ↦ mul_le_mul_of_nonneg_left (hR_le ω) hκ
        _ = κ * ∫ ω, H t ω ∂μ := integral_const_mul _ _
        _ ≤ κ * H1Bar := mul_le_mul_of_nonneg_left (hH_mom t ht).2 hκ
    have hexp1 : Real.exp (-a * t) * lam0 ≤ 1 * lam0 :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])) hlam0
    have hexp2 : (θ * μ0 / a) * (1 - Real.exp (-a * t)) ≤ (θ * μ0 / a) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-a * t)]) (by positivity)
    rw [hElam_u t ht, ← integral_const_mul]
    dsimp only [C1_H]
    nlinarith [mul_nonneg (by positivity : 0 ≤ θ * μ0 / a + κ * H1Bar) hlam0]
  have hEN_t : ∫ ω, N t ω ∂μ ≤ C1_tilde_H * (1 + lam0) := by
    have hN0 : N 0 =ᵐ[μ] 0 := ae_of_all μ fun ω ↦ by
      rw [Pi.zero_apply, hN 0 le_rfl ω, seqCountingProcess_eq_epochCount (hτ ω) 0,
        epochCount_zero_of_pos (hτ ω) (hτ0 ω), Nat.cast_zero]
    rw [hr.integral_eq_integral_setIntegral_Ioc hN0 ht.1]
    have hΛ_pt : ∀ ω, ∫ u in Ioc 0 t, lam u ω ≤
        lam0 / a + (θ * μ0 / a) * t +
        (κ / a) * compensatedCount N lam t ω + (κ / a) * H t ω := by
      intro ω
      have hsde_t := hsde ω t ht
      have hNt_decomp : N t ω = compensatedCount N lam t ω + ∫ u in Ioc 0 t, lam u ω := by
        simp [compensatedCount_apply, integratedIntensity_apply]
      have ha_mul : (∫ u in Ioc 0 t, lam u ω) * a ≤
          lam0 + θ * μ0 * t + κ * compensatedCount N lam t ω + κ * H t ω := by
        rw [hNt_decomp] at hsde_t
        have hlam_nn : 0 ≤ lam t ω := hr.nonneg ht.1 ω
        dsimp only [a]; linarith
      calc ∫ u in Ioc 0 t, lam u ω
          ≤ (lam0 + θ * μ0 * t + κ * compensatedCount N lam t ω + κ * H t ω) / a :=
            (le_div_iff₀ ha).mpr ha_mul
        _ = lam0 / a + (θ * μ0 / a) * t + (κ / a) * compensatedCount N lam t ω +
            (κ / a) * H t ω := by ring
    have hM_int : Integrable (compensatedCount N lam t) μ :=
      (hr.integrable_process t).sub (hr.integrable_integratedIntensity t)
    have hM_zero : ∫ ω, compensatedCount N lam t ω ∂μ = 0 := by
      rw [← funext fun ω ↦ martingaleStieltjesIntegral_one_eq hτ hτ0 hN ht.1 ω]
      exact integral_martingaleStieltjesIntegral_eq_zero hr hτ hτ0 hN ht.1 zero_le_one
        continuousOn_const fun _ _ ↦ by norm_num
    have hM_mul_int : Integrable (fun ω ↦ (κ / a) * compensatedCount N lam t ω) μ :=
      hM_int.const_mul (κ / a)
    have h_add_cm : Integrable
        (fun ω ↦ lam0 / a + (θ * μ0 / a) * t + (κ / a) * compensatedCount N lam t ω) μ :=
      (integrable_const _).add hM_mul_int
    have hH_mul_int : Integrable (fun ω ↦ (κ / a) * H t ω) μ :=
      (hH_mom t ht).1.const_mul (κ / a)
    have hint_rhs : Integrable (fun ω ↦ lam0 / a + (θ * μ0 / a) * t +
        (κ / a) * compensatedCount N lam t ω + (κ / a) * H t ω) μ :=
      h_add_cm.add hH_mul_int
    have hΛ_int_le : ∫ ω, (∫ u in Ioc 0 t, lam u ω) ∂μ ≤
        lam0 / a + (θ * μ0 / a) * t + (κ / a) * H1Bar := by
      calc ∫ ω, (∫ u in Ioc 0 t, lam u ω) ∂μ
          ≤ ∫ ω, (lam0 / a + (θ * μ0 / a) * t +
              (κ / a) * compensatedCount N lam t ω + (κ / a) * H t ω) ∂μ :=
            integral_mono (hr.integrable_integratedIntensity t) hint_rhs hΛ_pt
        _ = (lam0 / a + (θ * μ0 / a) * t) + (κ / a) * (∫ ω, compensatedCount N lam t ω ∂μ) +
            (κ / a) * (∫ ω, H t ω ∂μ) := by
            rw [integral_add h_add_cm hH_mul_int,
              integral_add (integrable_const _) hM_mul_int]
            simp [integral_const_mul]
        _ ≤ lam0 / a + (θ * μ0 / a) * t + (κ / a) * H1Bar := by
            rw [hM_zero, mul_zero, add_zero]; gcongr; exact (hH_mom t ht).2
    have ht_le : (θ * μ0 / a) * t ≤ (θ * μ0 / a) * T :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    calc ∫ ω, (∫ u in Ioc 0 t, lam u ω) ∂μ
        ≤ lam0 / a + (θ * μ0 / a) * T + (κ / a) * H1Bar := by linarith
      _ ≤ C1_tilde_H * (1 + lam0) := by
          dsimp only [C1_tilde_H]
          have h1 : (lam0 / a + (θ * μ0 / a) * T + (κ / a) * H1Bar) * a =
              lam0 + θ * μ0 * T + κ * H1Bar := by field_simp [ha.ne']
          have h2 : ((1 + θ * μ0 * T + κ * H1Bar) / a * (1 + lam0)) * a =
              (1 + θ * μ0 * T + κ * H1Bar) * (1 + lam0) := by field_simp [ha.ne']
          have h3 : lam0 + θ * μ0 * T + κ * H1Bar ≤
              (1 + θ * μ0 * T + κ * H1Bar) * (1 + lam0) := by
            nlinarith [mul_nonneg (by positivity : 0 ≤ θ * μ0 * T + κ * H1Bar) hlam0]
          exact (mul_le_mul_iff_left₀ ha).mp (by linarith)
  exact ⟨hElam_t, hEN_t⟩

private lemma hawkes_intensity_second_moment_aux
    {T θ μ0 κ H1Bar H2Bar : ℝ}
    (hT : 0 ≤ T) (hθ : 0 < θ) (hμ0 : 0 ≤ μ0) (hκ : 0 ≤ κ) (hsub : κ / θ < 1)
    (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar)
    {N lam H : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ} {lam0 u : ℝ}
    (hlam0 : 0 ≤ lam0) (hu : u ∈ Icc 0 T)
    (hr : IsStochasticIntensity ℱ μ N lam)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hN : ∀ s ≥ 0, ∀ ω, N s ω = seqCountingProcess τ s ω)
    (hH0 : ∀ ω, H 0 ω = 0)
    (hH_mono : ∀ ω, MonotoneOn (fun v ↦ H v ω) (Icc 0 T))
    (hH_mom1 : ∀ s ∈ Icc 0 T, Integrable (H s) μ ∧ ∫ ω, H s ω ∂μ ≤ H1Bar)
    (hH_mom2 : ∀ s ∈ Icc 0 T, MemLp (H s) 2 μ ∧ ∫ ω, (H s ω) ^ 2 ∂μ ≤ H2Bar)
    (hlam_int : ∀ s ∈ Icc 0 T, Integrable (lam s) μ)
    (hsde : ∀ ω, ∀ s ∈ Icc 0 T, lam s ω =
      lam0 + θ * μ0 * s - θ * (∫ v in Ioc 0 s, lam v ω) + κ * N s ω + κ * H s ω) :
    let a := θ - κ
    let C1_tilde_H := (1 + θ * μ0 * T + κ * H1Bar) / a
    let C2_H := 4 + 4 * (θ * μ0 / a) ^ 2 + 8 * κ ^ 2 * C1_tilde_H + 4 * κ ^ 2 * H2Bar
    MemLp (lam u) 2 μ ∧ ∫ ω, (lam u ω) ^ 2 ∂μ ≤ C2_H * (1 + lam0 ^ 2) := by
  intro a C1_tilde_H C2_H
  have ha : 0 < a := by dsimp only [a]; linarith [(div_lt_iff₀ hθ).mp hsub]
  have hC1t_pos : 0 < C1_tilde_H := by dsimp only [C1_tilde_H]; positivity
  obtain ⟨_, _, hfirst⟩ :=
    hawkes_moments_with_intervention_first (ℱ := ℱ) (μ := μ) hT hθ hμ0 hκ hsub hH1Bar
  have hN0 : N 0 =ᵐ[μ] 0 := ae_of_all μ fun ω ↦ by
    rw [Pi.zero_apply, hN 0 le_rfl ω, seqCountingProcess_eq_epochCount (hτ ω) 0,
      epochCount_zero_of_pos (hτ ω) (hτ0 ω), Nat.cast_zero]
  have hEN_u : ∫ ω, integratedIntensity lam u ω ∂μ ≤ C1_tilde_H * (1 + lam0) := by
    simp_rw [integratedIntensity_apply]
    rw [← hr.integral_eq_integral_setIntegral_Ioc hN0 hu.1]
    exact (hfirst hlam0 hu hr hτ hτ0 hN hH0 hH_mono hH_mom1 hlam_int hsde).2
  have hg_cont : ContinuousOn (fun v ↦ Real.exp (-a * (u - v))) (Icc 0 u) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      |>.continuousOn
  have hg_bdd : ∀ v ∈ Icc 0 u, |Real.exp (-a * (u - v))| ≤ 1 := fun v hv ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith [hv.2])
  have hMu := martingaleStieltjesIntegral_L2_and_mean_zero hr hτ hτ0 hN hu.1 zero_le_one
    hg_cont hg_bdd
  set Mu := martingaleStieltjesIntegral (fun v ↦ Real.exp (-a * (u - v))) τ lam u
  set cu := Real.exp (-a * u) * lam0 + (θ * μ0 / a) * (1 - Real.exp (-a * u))
  set Ru : Ω → ℝ := fun ω ↦ monotoneExpResidual a (fun v ↦ H v ω) u
  have hvoc_u : ∀ ω, lam u ω = cu + κ * Mu ω + κ * Ru ω := fun ω ↦
    linearHawkesSDE_eq_variationOfConstants ha.ne' hu.1 (hτ ω) (hτ0 ω)
      (fun s hs ↦ hN s hs.1 ω) (hr.integrableOn_Ioc hu.1 ω)
      ((hH_mono ω).mono (Icc_subset_Icc_right hu.2))
      (fun s hs ↦ hsde ω s ⟨hs.1, hs.2.trans hu.2⟩)
  have hRu_nn : ∀ ω, 0 ≤ Ru ω := fun ω ↦
    monotoneExpResidual_nonneg ha.le hu.1 ((hH0 ω).symm ▸ le_rfl)
      ((hH_mono ω).mono (Icc_subset_Icc_right hu.2))
  have hRu_le : ∀ ω, Ru ω ≤ H u ω := fun ω ↦
    monotoneExpResidual_le ha.le hu.1 ((hH0 ω).symm ▸ le_rfl)
      ((hH_mono ω).mono (Icc_subset_Icc_right hu.2))
  have hKRu_meas : AEStronglyMeasurable (fun ω ↦ κ * Ru ω) μ := by
    rw [show (fun ω ↦ κ * Ru ω) = fun ω ↦ lam u ω - cu - κ * Mu ω from
      funext fun ω ↦ by linarith [hvoc_u ω]]
    exact (((hlam_int u hu).aestronglyMeasurable.sub aestronglyMeasurable_const).sub
      (hMu.1.aestronglyMeasurable.const_mul κ))
  have hKRu_L2 : MemLp (fun ω ↦ κ * Ru ω) 2 μ := by
    refine ((hH_mom2 u hu).1.const_mul κ).mono hKRu_meas (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hκ (hRu_nn ω)),
      abs_of_nonneg (mul_nonneg hκ ((hH0 ω).symm ▸ hH_mono ω ⟨le_rfl, hT⟩ hu hu.1))]
    exact mul_le_mul_of_nonneg_left (hRu_le ω) hκ
  have hlam_u_L2 : MemLp (lam u) 2 μ := by
    rw [show lam u = ((fun _ ↦ cu) + fun ω ↦ κ * Mu ω) + fun ω ↦ κ * Ru ω from funext hvoc_u]
    exact ((memLp_const cu).add (hMu.1.const_mul κ)).add hKRu_L2
  have hcu_sq : cu ^ 2 ≤ 2 * lam0 ^ 2 + 2 * (θ * μ0 / a) ^ 2 := by
    have he1_le : Real.exp (-a * u) * lam0 ≤ lam0 :=
      mul_le_of_le_one_left hlam0 (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
    have he2 : 0 ≤ (θ * μ0 / a) * (1 - Real.exp (-a * u)) :=
      mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.1])))
    have he2_le : (θ * μ0 / a) * (1 - Real.exp (-a * u)) ≤ θ * μ0 / a :=
      mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-a * u)])
    have hsq1 := pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) hlam0) he1_le 2
    have hsq2 := pow_le_pow_left₀ he2 he2_le 2
    have h2 := sq_add_two_le (Real.exp (-a * u) * lam0) ((θ * μ0 / a) * (1 - Real.exp (-a * u)))
    dsimp only [cu]; linarith only [hsq1, hsq2, h2]
  have hpt_sq : ∀ ω, (lam u ω) ^ 2 ≤
      2 * cu ^ 2 + 4 * κ ^ 2 * (Mu ω) ^ 2 + 4 * κ ^ 2 * (H u ω) ^ 2 := by
    intro ω
    rw [hvoc_u ω, add_assoc]
    have hR_sq : (κ * Ru ω) ^ 2 ≤ κ ^ 2 * (H u ω) ^ 2 := by
      have h1 := pow_le_pow_left₀ (hRu_nn ω) (hRu_le ω) 2
      calc (κ * Ru ω) ^ 2 = κ ^ 2 * (Ru ω) ^ 2 := by ring
        _ ≤ κ ^ 2 * (H u ω) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg κ)
    linarith only [sq_add_two_le cu (κ * Mu ω + κ * Ru ω), sq_add_two_le (κ * Mu ω) (κ * Ru ω),
      hR_sq, show (κ * Mu ω) ^ 2 = κ ^ 2 * (Mu ω) ^ 2 by ring]
  have hint_rhs : Integrable (fun ω ↦
      2 * cu ^ 2 + 4 * κ ^ 2 * (Mu ω) ^ 2 + 4 * κ ^ 2 * (H u ω) ^ 2) μ :=
    ((integrable_const _).add (hMu.1.integrable_sq.const_mul (4 * κ ^ 2))).add
      ((hH_mom2 u hu).1.integrable_sq.const_mul (4 * κ ^ 2))
  have hMu_sq_le : ∫ ω, (Mu ω) ^ 2 ∂μ ≤ C1_tilde_H * (1 + lam0) := by
    have h1 := hMu.2.2; rw [one_pow, one_mul] at h1; exact h1.trans hEN_u
  have hlam_sq_le : ∫ ω, (lam u ω) ^ 2 ∂μ ≤ C2_H * (1 + lam0 ^ 2) := by
    calc ∫ ω, (lam u ω) ^ 2 ∂μ
        ≤ ∫ ω, (2 * cu ^ 2 + 4 * κ ^ 2 * (Mu ω) ^ 2 + 4 * κ ^ 2 * (H u ω) ^ 2) ∂μ :=
          integral_mono hlam_u_L2.integrable_sq hint_rhs hpt_sq
      _ = 2 * cu ^ 2 + 4 * κ ^ 2 * (∫ ω, (Mu ω) ^ 2 ∂μ) +
          4 * κ ^ 2 * (∫ ω, (H u ω) ^ 2 ∂μ) := by
          rw [integral_add
              (f := fun ω ↦ 2 * cu ^ 2 + 4 * κ ^ 2 * (Mu ω) ^ 2)
              (g := fun ω ↦ 4 * κ ^ 2 * (H u ω) ^ 2)
              ((integrable_const _).add (hMu.1.integrable_sq.const_mul _))
              ((hH_mom2 u hu).1.integrable_sq.const_mul _),
            integral_add (f := fun _ ↦ 2 * cu ^ 2) (g := fun ω ↦ 4 * κ ^ 2 * (Mu ω) ^ 2)
              (integrable_const _) (hMu.1.integrable_sq.const_mul _)]
          simp [integral_const_mul]
      _ ≤ 2 * (2 * lam0 ^ 2 + 2 * (θ * μ0 / a) ^ 2) +
          4 * κ ^ 2 * (2 * C1_tilde_H * (1 + lam0 ^ 2)) + 4 * κ ^ 2 * H2Bar := by
          have hM_term : 4 * κ ^ 2 * (∫ ω, (Mu ω) ^ 2 ∂μ) ≤
              4 * κ ^ 2 * (2 * C1_tilde_H * (1 + lam0 ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (hMu_sq_le.trans (by nlinarith [sq_nonneg (lam0 - 1), hC1t_pos.le])) (by positivity)
          have hH_term : 4 * κ ^ 2 * (∫ ω, (H u ω) ^ 2 ∂μ) ≤ 4 * κ ^ 2 * H2Bar :=
            mul_le_mul_of_nonneg_left (hH_mom2 u hu).2 (by positivity)
          linarith only [hcu_sq, hM_term, hH_term]
      _ ≤ C2_H * (1 + lam0 ^ 2) := by
          dsimp only [C2_H]
          have h1 : 0 ≤ (θ * μ0 / a) ^ 2 * lam0 ^ 2 := by positivity
          have h2 : 0 ≤ κ ^ 2 * H2Bar * lam0 ^ 2 :=
            mul_nonneg (mul_nonneg (sq_nonneg κ) hH2Bar) (sq_nonneg lam0)
          linarith only [h1, h2]
  exact ⟨hlam_u_L2, hlam_sq_le⟩

/-- **Lemma A.2 Part 2 (Second-moment bounds for Hawkes processes with interventions)**
(`\label{LEM:market_making_hawkes_bounds_with_intervention}`, `main.tex` lines 1562–1666):
If in addition `H` is square-integrable on `[0, T]` with `sup_{t ∈ [0, T]} 𝔼[(H_t)²] ≤ H2Bar`
(`0 ≤ H2Bar`), there exist explicit constants `C2_H, C2_tilde_H > 0` depending only on
`(T, θ, μ0, κ, H1Bar, H2Bar)` such that for all `lam0 ≥ 0` and `t ∈ Icc 0 T`,
`MemLp (lam t) 2 μ`, `MemLp (N t) 2 μ`, `𝔼[(λ_t)²] ≤ C2_H * (1 + lam0²)`, and
`𝔼[(N_t)²] ≤ C2_tilde_H * (1 + lam0²)`. -/
theorem hawkes_moments_with_intervention_second {T θ μ0 κ H1Bar H2Bar : ℝ}
    (hT : 0 ≤ T) (hθ : 0 < θ) (hμ0 : 0 ≤ μ0) (hκ : 0 ≤ κ) (hsub : κ / θ < 1)
    (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar) :
    ∃ C2_H C2_tilde_H : ℝ, 0 < C2_H ∧ 0 < C2_tilde_H ∧
      ∀ {N lam H : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ} {lam0 t : ℝ},
        0 ≤ lam0 → t ∈ Icc 0 T →
        IsStochasticIntensity ℱ μ N lam →
        (∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) → (∀ ω, 0 < τ 0 ω) →
        (∀ s ≥ 0, ∀ ω, N s ω = seqCountingProcess τ s ω) →
        (∀ ω, H 0 ω = 0) →
        (∀ ω, MonotoneOn (fun u ↦ H u ω) (Icc 0 T)) →
        (∀ s ∈ Icc 0 T, Integrable (H s) μ ∧ ∫ ω, H s ω ∂μ ≤ H1Bar) →
        (∀ s ∈ Icc 0 T, MemLp (H s) 2 μ ∧ ∫ ω, (H s ω) ^ 2 ∂μ ≤ H2Bar) →
        (∀ s ∈ Icc 0 T, Integrable (lam s) μ) →
        (∀ ω, ∀ s ∈ Icc 0 T, lam s ω =
          lam0 + θ * μ0 * s - θ * (∫ u in Ioc 0 s, lam u ω) + κ * N s ω + κ * H s ω) →
        MemLp (lam t) 2 μ ∧ MemLp (N t) 2 μ ∧
        ∫ ω, (lam t ω) ^ 2 ∂μ ≤ C2_H * (1 + lam0 ^ 2) ∧
        ∫ ω, (N t ω) ^ 2 ∂μ ≤ C2_tilde_H * (1 + lam0 ^ 2) := by
  set a := θ - κ
  have ha : 0 < a := by dsimp only [a]; linarith [(div_lt_iff₀ hθ).mp hsub]
  let C1_tilde_H := (1 + θ * μ0 * T + κ * H1Bar) / a
  have hC1t_pos : 0 < C1_tilde_H := by dsimp only [C1_tilde_H]; positivity
  let C2_H := 4 + 4 * (θ * μ0 / a) ^ 2 + 8 * κ ^ 2 * C1_tilde_H + 4 * κ ^ 2 * H2Bar
  let C2_tilde_H :=
    4 * C1_tilde_H + (1 / a ^ 2) * (8 + 8 * (θ * μ0 * T) ^ 2 +
      16 * κ ^ 2 * C1_tilde_H + 8 * κ ^ 2 * H2Bar)
  have hC2_pos : 0 < C2_H := by dsimp only [C2_H]; positivity
  have hC2t_pos : 0 < C2_tilde_H := by dsimp only [C2_tilde_H]; positivity
  refine ⟨C2_H, C2_tilde_H, hC2_pos, hC2t_pos, ?_⟩
  intro N lam H τ lam0 t hlam0 ht hr hτ hτ0 hN hH0 hH_mono hH_mom1 hH_mom2 hlam_int hsde
  obtain ⟨_, _, hfirst⟩ :=
    hawkes_moments_with_intervention_first (ℱ := ℱ) (μ := μ) hT hθ hμ0 hκ hsub hH1Bar
  have hN0 : N 0 =ᵐ[μ] 0 := ae_of_all μ fun ω ↦ by
    rw [Pi.zero_apply, hN 0 le_rfl ω, seqCountingProcess_eq_epochCount (hτ ω) 0,
      epochCount_zero_of_pos (hτ ω) (hτ0 ω), Nat.cast_zero]
  obtain ⟨hlam_t_L2, hlam_t_sq⟩ := hawkes_intensity_second_moment_aux (ℱ := ℱ) (μ := μ)
    hT hθ hμ0 hκ hsub hH1Bar hH2Bar hlam0 ht hr hτ hτ0 hN hH0 hH_mono hH_mom1 hH_mom2
    hlam_int hsde
  have hMt_info := memLp_two_compensatedCount_and_integral_sq_le hr hτ hτ0 hN ht.1
  have hEN_t : ∫ ω, integratedIntensity lam t ω ∂μ ≤ C1_tilde_H * (1 + lam0) := by
    simp_rw [integratedIntensity_apply]
    rw [← hr.integral_eq_integral_setIntegral_Ioc hN0 ht.1]
    exact (hfirst hlam0 ht hr hτ hτ0 hN hH0 hH_mono hH_mom1 hlam_int hsde).2
  have hMt_sq_le : ∫ ω, (compensatedCount N lam t ω) ^ 2 ∂μ ≤ 2 * C1_tilde_H * (1 + lam0 ^ 2) :=
    hMt_info.2.trans (hEN_t.trans (by nlinarith [sq_nonneg (lam0 - 1), hC1t_pos.le]))
  have hΛ_eq : integratedIntensity lam t = fun ω ↦
      (1 / a) * (lam0 + θ * μ0 * t - lam t ω + κ * compensatedCount N lam t ω + κ * H t ω) := by
    ext ω
    have hsde_t := hsde ω t ht
    have hNt_decomp : N t ω = compensatedCount N lam t ω + integratedIntensity lam t ω := by
      simp [compensatedCount_apply]
    rw [integratedIntensity_apply] at hNt_decomp ⊢
    have ha_eq : a * (∫ u in Ioc 0 t, lam u ω) =
        lam0 + θ * μ0 * t - lam t ω + κ * compensatedCount N lam t ω + κ * H t ω := by
      rw [hNt_decomp] at hsde_t; dsimp only [a]; linarith
    field_simp [ha.ne']; linarith
  have hΛ_L2 : MemLp (integratedIntensity lam t) 2 μ := by
    rw [hΛ_eq]
    exact (((((memLp_const (lam0 + θ * μ0 * t)).sub hlam_t_L2).add
      (hMt_info.1.const_mul κ)).add ((hH_mom2 t ht).1.const_mul κ)).const_mul (1 / a))
  have hNt_L2 : MemLp (N t) 2 μ :=
    (show N t = compensatedCount N lam t + integratedIntensity lam t from
      funext fun ω ↦ by simp [compensatedCount_apply]) ▸ (hMt_info.1.add hΛ_L2)
  have hΛ_pt_sq : ∀ ω, (integratedIntensity lam t ω) ^ 2 ≤ (1 / a ^ 2) *
      (4 * lam0 ^ 2 + 4 * (θ * μ0 * T) ^ 2 +
        4 * κ ^ 2 * (compensatedCount N lam t ω) ^ 2 + 4 * κ ^ 2 * (H t ω) ^ 2) := by
    intro ω
    have hΛ_nn : 0 ≤ integratedIntensity lam t ω :=
      setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hr.nonneg hs.1.le ω
    have hsde_t := hsde ω t ht
    have hNt_decomp : N t ω = compensatedCount N lam t ω + integratedIntensity lam t ω := by
      simp [compensatedCount_apply]
    have ha_le : a * integratedIntensity lam t ω ≤
        lam0 + θ * μ0 * t + κ * compensatedCount N lam t ω + κ * H t ω := by
      rw [integratedIntensity_apply] at hNt_decomp ⊢
      rw [hNt_decomp] at hsde_t
      have hlam_nn : 0 ≤ lam t ω := hr.nonneg ht.1 ω
      dsimp only [a]; linarith only [hsde_t, hlam_nn]
    have hΛ_ub : integratedIntensity lam t ω ≤
        (1 / a) * (lam0 + θ * μ0 * t + κ * compensatedCount N lam t ω + κ * H t ω) := by
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ ha).mpr (by linarith only [ha_le])
    have hsq_ub := pow_le_pow_left₀ hΛ_nn hΛ_ub 2
    have h4sq := sq_add_four_le lam0 (θ * μ0 * t) (κ * compensatedCount N lam t ω) (κ * H t ω)
    have hθμt : 0 ≤ θ * μ0 * t := mul_nonneg (mul_nonneg hθ.le hμ0) ht.1
    have hm2_le : (θ * μ0 * t) ^ 2 ≤ (θ * μ0 * T) ^ 2 :=
      pow_le_pow_left₀ hθμt (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hθ.le hμ0)) 2
    calc (integratedIntensity lam t ω) ^ 2
        ≤ (1 / a ^ 2) *
          (lam0 + θ * μ0 * t + κ * compensatedCount N lam t ω + κ * H t ω) ^ 2 := by
          rwa [mul_pow, one_div_pow] at hsq_ub
      _ ≤ (1 / a ^ 2) * (4 * lam0 ^ 2 + 4 * (θ * μ0 * T) ^ 2 +
            4 * κ ^ 2 * (compensatedCount N lam t ω) ^ 2 + 4 * κ ^ 2 * (H t ω) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith only [h4sq, hm2_le, show (κ * compensatedCount N lam t ω) ^ 2 =
              κ ^ 2 * (compensatedCount N lam t ω) ^ 2 by ring,
            show (κ * H t ω) ^ 2 = κ ^ 2 * (H t ω) ^ 2 by ring]
  have hΛ_sq_le : ∫ ω, (integratedIntensity lam t ω) ^ 2 ∂μ ≤ (1 / a ^ 2) *
      (4 + 4 * (θ * μ0 * T) ^ 2 + 8 * κ ^ 2 * C1_tilde_H + 4 * κ ^ 2 * H2Bar) *
      (1 + lam0 ^ 2) := by
    have hint_rhs : Integrable (fun ω ↦ (1 / a ^ 2) *
        (4 * lam0 ^ 2 + 4 * (θ * μ0 * T) ^ 2 +
          4 * κ ^ 2 * (compensatedCount N lam t ω) ^ 2 + 4 * κ ^ 2 * (H t ω) ^ 2)) μ :=
      (((integrable_const _).add (hMt_info.1.integrable_sq.const_mul (4 * κ ^ 2))).add
        ((hH_mom2 t ht).1.integrable_sq.const_mul (4 * κ ^ 2))).const_mul (1 / a ^ 2)
    calc ∫ ω, (integratedIntensity lam t ω) ^ 2 ∂μ
        ≤ ∫ ω, (1 / a ^ 2) * (4 * lam0 ^ 2 + 4 * (θ * μ0 * T) ^ 2 +
            4 * κ ^ 2 * (compensatedCount N lam t ω) ^ 2 + 4 * κ ^ 2 * (H t ω) ^ 2) ∂μ :=
          integral_mono hΛ_L2.integrable_sq hint_rhs hΛ_pt_sq
      _ = (1 / a ^ 2) * ((4 * lam0 ^ 2 + 4 * (θ * μ0 * T) ^ 2) +
            4 * κ ^ 2 * (∫ ω, (compensatedCount N lam t ω) ^ 2 ∂μ) +
            4 * κ ^ 2 * (∫ ω, (H t ω) ^ 2 ∂μ)) := by
          rw [integral_const_mul,
            integral_add
              (f := fun ω ↦ 4 * lam0 ^ 2 + 4 * (θ * μ0 * T) ^ 2 +
                4 * κ ^ 2 * (compensatedCount N lam t ω) ^ 2)
              (g := fun ω ↦ 4 * κ ^ 2 * (H t ω) ^ 2)
              ((integrable_const _).add (hMt_info.1.integrable_sq.const_mul _))
              ((hH_mom2 t ht).1.integrable_sq.const_mul _),
            integral_add (f := fun _ ↦ 4 * lam0 ^ 2 + 4 * (θ * μ0 * T) ^ 2)
              (g := fun ω ↦ 4 * κ ^ 2 * (compensatedCount N lam t ω) ^ 2)
              (integrable_const _) (hMt_info.1.integrable_sq.const_mul _)]
          simp [integral_const_mul]
      _ ≤ (1 / a ^ 2) * ((4 * lam0 ^ 2 + 4 * (θ * μ0 * T) ^ 2) +
            4 * κ ^ 2 * (2 * C1_tilde_H * (1 + lam0 ^ 2)) + 4 * κ ^ 2 * H2Bar) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith only [mul_le_mul_of_nonneg_left hMt_sq_le (by positivity : 0 ≤ 4 * κ ^ 2),
            mul_le_mul_of_nonneg_left (hH_mom2 t ht).2 (by positivity : 0 ≤ 4 * κ ^ 2)]
      _ ≤ (1 / a ^ 2) *
            (4 + 4 * (θ * μ0 * T) ^ 2 + 8 * κ ^ 2 * C1_tilde_H + 4 * κ ^ 2 * H2Bar) *
            (1 + lam0 ^ 2) := by
          have h_in : (4 * lam0 ^ 2 + 4 * (θ * μ0 * T) ^ 2) +
              4 * κ ^ 2 * (2 * C1_tilde_H * (1 + lam0 ^ 2)) + 4 * κ ^ 2 * H2Bar ≤
              (4 + 4 * (θ * μ0 * T) ^ 2 + 8 * κ ^ 2 * C1_tilde_H + 4 * κ ^ 2 * H2Bar) *
                (1 + lam0 ^ 2) := by
            have h1 : 0 ≤ (θ * μ0 * T) ^ 2 * lam0 ^ 2 := by positivity
            have h2 : 0 ≤ κ ^ 2 * H2Bar * lam0 ^ 2 :=
              mul_nonneg (mul_nonneg (sq_nonneg κ) hH2Bar) (sq_nonneg lam0)
            linarith only [h1, h2]
          have hmul := mul_le_mul_of_nonneg_left h_in (by positivity : 0 ≤ 1 / a ^ 2)
          linarith only [hmul]
  have hNt_sq_le : ∫ ω, (N t ω) ^ 2 ∂μ ≤ C2_tilde_H * (1 + lam0 ^ 2) := by
    have hpt : ∀ ω, (N t ω) ^ 2 ≤
        2 * (compensatedCount N lam t ω) ^ 2 + 2 * (integratedIntensity lam t ω) ^ 2 := by
      intro ω
      rw [show N t ω = compensatedCount N lam t ω + integratedIntensity lam t ω by
        simp [compensatedCount_apply]]
      exact sq_add_two_le _ _
    have hint_rhs : Integrable (fun ω ↦ 2 * (compensatedCount N lam t ω) ^ 2 +
        2 * (integratedIntensity lam t ω) ^ 2) μ :=
      (hMt_info.1.integrable_sq.const_mul 2).add (hΛ_L2.integrable_sq.const_mul 2)
    calc ∫ ω, (N t ω) ^ 2 ∂μ
        ≤ ∫ ω, (2 * (compensatedCount N lam t ω) ^ 2 +
            2 * (integratedIntensity lam t ω) ^ 2) ∂μ :=
          integral_mono hNt_L2.integrable_sq hint_rhs hpt
      _ = 2 * (∫ ω, (compensatedCount N lam t ω) ^ 2 ∂μ) +
          2 * (∫ ω, (integratedIntensity lam t ω) ^ 2 ∂μ) := by
          rw [integral_add (hMt_info.1.integrable_sq.const_mul 2) (hΛ_L2.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ C2_tilde_H * (1 + lam0 ^ 2) := by dsimp only [C2_tilde_H]; linarith [hMt_sq_le, hΛ_sq_le]
  exact ⟨hlam_t_L2, hNt_L2, hlam_t_sq, hNt_sq_le⟩

end HawkesMoments

end Papers.arxiv_2511_02518

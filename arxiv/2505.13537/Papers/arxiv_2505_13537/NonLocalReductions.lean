module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romi Lifshitz, "Noise-Robust Self-Testing:
   Detecting Non-Locality in Noisy Non-Local Inputs", arXiv:2505.13537 (v1),
   https://arxiv.org/abs/2505.13537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13537.NonConvertibility
public import Papers.arxiv_2505_13537.NoiseRobustness

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Operational Noise-Robustness Orderings, Non-Local Reductions, and State-Level LOSR

Formalization of Sections VI.A–VI.B, VII (Definitions VII.42–VII.43), and XI.A
(`Non-Local Reductions`) of `arXiv:2505.13537v1` under standard Lean axioms.

## Main declarations

1. **Operational and gapped-score noise-robustness rankings (`Secs. VI.A–VI.B, VII`)**:
   `MoreNoiseRobustConv`, `MoreNoiseRobustGapped`, strict-order properties (`irrefl`, `trans`),
   asymptotic equal-resource and equal-EPR-supply rankings (`CHSH > 2-CHSH > MSG`), exact
   gapped-score rankings (`moreNoiseRobustGapped_chsh_twoChsh`,
   `moreNoiseRobustGapped_twoChsh_msg`), and finite-trial unequal-resource crossing inversion
   (Observation 2).
2. **Non-local reduction preorder (`Sec. XI.A`)**: `ViolatingStates`, `NonLocalReduction`,
   preorder laws (`nonLocalReduction_refl`, `nonLocalReduction_trans`), and entanglement inclusion
   `violatingStates_subset_entangled`.
3. **State-level LOSR operations (`Sec. XI.A`)**: convex mixtures of local CPTP channels
   `StateLOSR`, channel bundling `StateLOSR.toQuantumChannel`, identity and composition, preorder
   `IsLOSRStateConvertible`, Heisenberg-dual POVM pullback `pullbackObservable`, separability
   preservation `isSeparable_of_losrStateConvertible`, and monotonicity of Bell-violation capability
   `stateViolatesGame_of_losrStateConvertible` (LOSR cannot create Bell violations).
4. **State-level vs. box-level separation (`Sec. XI.A`, Appendix E)**: on
   `msgOptFlatState = msgFlattenState msgOptState`, `msgGame` is violated via `msgOptCorrelation`,
   `IsLOSRStateConvertible msgOptFlatState eprState` and
   `StateViolatesGame chshGame msgOptFlatState` both hold (realizing `tsirelsonBox`), whereas
   DI-LOSR conversion from `msgOptCorrelation` to `tsirelsonBox` is impossible
   (`not_exists_diLosr_msg_to_tsirelson`).

## Source correspondence

- `main.tex` (`arXiv:2505.13537v1`, Secs. VI.A–VI.B, VII, XI.A):
  - Observations 1 & 2 (lines 1035–1077).
  - Noise-robustness Definitions VII.42 & VII.43 (lines 1223–1232).
  - Sec. XI.A "Non-Local Reductions" (lines 1259–1293).
-/

public section

namespace Papers.arxiv_2505_13537

open Filter MeasureTheory ProbabilityTheory Set
open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder ProbabilityTheory Topology
  unitInterval
open QuantumInformation

/-! ### Formal Noise-Robustness Definitions and Rankings (`Secs. VI–VII`) -/

section NoiseRobustnessOrderings

/-- **Convincingness noise-robustness ordering**: configuration `1` is strictly more noise-robust
than configuration `2` at significance level `α` (using `n₁` and `n₂` rounds respectively) if
configuration `1` reaches threshold `α` (`sigCrossingSet` is nonempty) and either configuration `2`
never reaches threshold `α` on `[0, 1]` (`sigCrossingSet` is empty) or configuration `1` crosses at
a strictly lower critical visibility `η†₁ < η†₂`. Guarding both crossing sets prevents the
empty-set default `sInf ∅ = 0` from inverting comparisons when configuration `2` never crosses `α`.
-/
def MoreNoiseRobustConv (n₁ n₂ : ℕ) (ωc₁ ωc₂ : unitInterval)
    (ωfn₁ ωfn₂ : unitInterval → unitInterval) (α : ℝ) : Prop :=
  (sigCrossingSet n₁ ωc₁ ωfn₁ α).Nonempty ∧
    (¬ (sigCrossingSet n₂ ωc₂ ωfn₂ α).Nonempty ∨
      sigCrossing n₁ ωc₁ ωfn₁ α < sigCrossing n₂ ωc₂ ωfn₂ α)

/-- Definitional unfolding of `MoreNoiseRobustConv`. -/
theorem moreNoiseRobustConv_def (n₁ n₂ : ℕ) (ωc₁ ωc₂ : unitInterval)
    (ωfn₁ ωfn₂ : unitInterval → unitInterval) (α : ℝ) :
    MoreNoiseRobustConv n₁ n₂ ωc₁ ωc₂ ωfn₁ ωfn₂ α =
      ((sigCrossingSet n₁ ωc₁ ωfn₁ α).Nonempty ∧
        (¬ (sigCrossingSet n₂ ωc₂ ωfn₂ α).Nonempty ∨
          sigCrossing n₁ ωc₁ ωfn₁ α < sigCrossing n₂ ωc₂ ωfn₂ α)) := by rfl

/-- Characterization of `MoreNoiseRobustConv`. -/
theorem moreNoiseRobustConv_iff (n₁ n₂ : ℕ) (ωc₁ ωc₂ : unitInterval)
    (ωfn₁ ωfn₂ : unitInterval → unitInterval) (α : ℝ) :
    MoreNoiseRobustConv n₁ n₂ ωc₁ ωc₂ ωfn₁ ωfn₂ α ↔
      (sigCrossingSet n₁ ωc₁ ωfn₁ α).Nonempty ∧
        (¬ (sigCrossingSet n₂ ωc₂ ωfn₂ α).Nonempty ∨
          sigCrossing n₁ ωc₁ ωfn₁ α < sigCrossing n₂ ωc₂ ωfn₂ α) := by exact Iff.rfl

/-- When configuration `2` has a nonempty crossing set, `MoreNoiseRobustConv` reduces to
nonemptiness of configuration `1`'s crossing set and `sigCrossing n₁ < sigCrossing n₂`. -/
theorem moreNoiseRobustConv_iff_of_nonempty {n₁ n₂ : ℕ} {ωc₁ ωc₂ : unitInterval}
    {ωfn₁ ωfn₂ : unitInterval → unitInterval} {α : ℝ}
    (hne₂ : (sigCrossingSet n₂ ωc₂ ωfn₂ α).Nonempty) :
    MoreNoiseRobustConv n₁ n₂ ωc₁ ωc₂ ωfn₁ ωfn₂ α ↔
      (sigCrossingSet n₁ ωc₁ ωfn₁ α).Nonempty ∧
        sigCrossing n₁ ωc₁ ωfn₁ α < sigCrossing n₂ ωc₂ ωfn₂ α := by
  simp [moreNoiseRobustConv_iff, hne₂]

/-- Any configuration that reaches significance `α` on `[0, 1]` is `MoreNoiseRobustConv` than a
configuration whose crossing set is empty. -/
theorem MoreNoiseRobustConv.of_empty_right {n₁ n₂ : ℕ} {ωc₁ ωc₂ : unitInterval}
    {ωfn₁ ωfn₂ : unitInterval → unitInterval} {α : ℝ}
    (hne₁ : (sigCrossingSet n₁ ωc₁ ωfn₁ α).Nonempty)
    (hemp₂ : sigCrossingSet n₂ ωc₂ ωfn₂ α = ∅) :
    MoreNoiseRobustConv n₁ n₂ ωc₁ ωc₂ ωfn₁ ωfn₂ α :=
  ⟨hne₁, Or.inl (by simp [hemp₂])⟩

/-- `MoreNoiseRobustConv` is irreflexive. -/
theorem MoreNoiseRobustConv.irrefl (n : ℕ) (ωc : unitInterval)
    (ωfn : unitInterval → unitInterval) (α : ℝ) :
    ¬ MoreNoiseRobustConv n n ωc ωc ωfn ωfn α := by
  rintro ⟨hne, h | hlt⟩
  · exact h hne
  · exact lt_irrefl _ hlt

/-- `MoreNoiseRobustConv` is transitive. -/
theorem MoreNoiseRobustConv.trans {n₁ n₂ n₃ : ℕ} {ωc₁ ωc₂ ωc₃ : unitInterval}
    {ωfn₁ ωfn₂ ωfn₃ : unitInterval → unitInterval} {α : ℝ}
    (h₁₂ : MoreNoiseRobustConv n₁ n₂ ωc₁ ωc₂ ωfn₁ ωfn₂ α)
    (h₂₃ : MoreNoiseRobustConv n₂ n₃ ωc₂ ωc₃ ωfn₂ ωfn₃ α) :
    MoreNoiseRobustConv n₁ n₃ ωc₁ ωc₃ ωfn₁ ωfn₃ α := by
  refine ⟨h₁₂.1, ?_⟩
  rcases h₁₂.2 with hemp₂ | hlt₁₂
  · exact absurd h₂₃.1 hemp₂
  · rcases h₂₃.2 with hemp₃ | hlt₂₃
    · exact Or.inl hemp₃
    · exact Or.inr (hlt₁₂.trans hlt₂₃)

private lemma eventually_sigCrossing_le_of_lt {ωc : unitInterval}
    {ωfn : unitInterval → unitInterval} {η₀ : unitInterval} {α : ℝ}
    (hα0 : 0 < α) (hviol : (ωc : ℝ) < (ωfn η₀ : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      (sigCrossingSet n ωc ωfn α).Nonempty ∧ sigCrossing n ωc ωfn α ≤ (η₀ : ℝ) := by
  have htend := tendsto_convincingness_zero_of_lt hviol
  filter_upwards [htend.eventually (gt_mem_nhds hα0)] with n hn
  have hmem : (η₀ : ℝ) ∈ sigCrossingSet n ωc ωfn α := ⟨η₀, rfl, hn.le⟩
  have hbdd : BddBelow (sigCrossingSet n ωc ωfn α) :=
    ⟨0, fun y hy ↦ (sigCrossingSet_subset_Icc n ωc ωfn α hy).1⟩
  refine ⟨⟨(η₀ : ℝ), hmem⟩, ?_⟩
  rw [sigCrossing_def]
  exact csInf_le hbdd hmem

/-- **Asymptotic crossing ranking (`CHSH > 2-CHSH`)**: for any significance level `α ∈ (0, 1 / 2)`,
once `n₁` and `n₂` are sufficiently large, CHSH becomes `MoreNoiseRobustConv` than 2-CHSH via the
separating visibility `88 / 100`. -/
theorem moreNoiseRobustConv_chsh_twoChsh_asymptotic {α : ℝ} (hα0 : 0 < α)
    (hαhalf : α < 1 / 2) :
    ∃ N₁ N₂ : ℕ, ∀ n₁ : ℕ, N₁ ≤ n₁ → ∀ n₂ : ℕ, N₂ ≤ n₂ →
      MoreNoiseRobustConv n₁ n₂ (classicalBoundUnit chshGame) (classicalBoundUnit twoChshGame)
        chshDepolarizedScoreUnit twoChshDepolarizedScoreUnit α := by
  let η : unitInterval := ⟨88 / 100, by norm_num, by norm_num⟩
  have hviol : (classicalBoundUnit chshGame : ℝ) < (chshDepolarizedScoreUnit η : ℝ) := by
    have h := (noiseTolerant_chsh_iff η).mpr (by
      change etaStarCHSH < (88 / 100 : ℝ)
      linarith [etaStarCHSH_bounds.2])
    rw [noiseTolerant_def, violatesGame_def] at h
    rw [classicalBoundUnit_coe, chshDepolarizedScoreUnit_coe, ← chsh_depolarized_score η.2.1 η.2.2]
    exact h
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_sigCrossing_le_of_lt hα0 hviol)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_etaStarTwoChsh_lt_sigCrossing hα0 hαhalf)
  refine ⟨N₁, N₂, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
  obtain ⟨hne₁, hle₁⟩ := hN₁ n₁ hn₁
  obtain ⟨_, hlt₂⟩ := hN₂ n₂ hn₂
  have hmid : (η : ℝ) < etaStarTwoChsh := by
    change (88 / 100 : ℝ) < etaStarTwoChsh
    linarith [etaStarTwoChsh_bounds.1]
  exact ⟨hne₁, Or.inr (hle₁.trans_lt (hmid.trans hlt₂))⟩

/-- **Asymptotic crossing ranking (`2-CHSH > MSG`)**: for any `α ∈ (0, 1 / 2)`, once `n₁` and `n₂`
are sufficiently large, 2-CHSH becomes `MoreNoiseRobustConv` than MSG via the separating
visibility `93 / 100`. -/
theorem moreNoiseRobustConv_twoChsh_msg_asymptotic {α : ℝ} (hα0 : 0 < α)
    (hαhalf : α < 1 / 2) :
    ∃ N₁ N₂ : ℕ, ∀ n₁ : ℕ, N₁ ≤ n₁ → ∀ n₂ : ℕ, N₂ ≤ n₂ →
      MoreNoiseRobustConv n₁ n₂ (classicalBoundUnit twoChshGame) (classicalBoundUnit msgGame)
        twoChshDepolarizedScoreUnit msgDepolarizedScoreUnit α := by
  let η : unitInterval := ⟨93 / 100, by norm_num, by norm_num⟩
  have hviol : (classicalBoundUnit twoChshGame : ℝ) < (twoChshDepolarizedScoreUnit η : ℝ) := by
    have h := (noiseTolerant_twoChsh_iff η).mpr (by
      change etaStarTwoChsh < (93 / 100 : ℝ)
      linarith [etaStarTwoChsh_bounds.2])
    rw [noiseTolerant_def, violatesGame_def] at h
    have heq :
        quantumCorrelation (twoChshDepolarizedChannel η twoChshRefState)
            ((twoChshDepolarizedChannel η).map_isDensityMatrix isDensityMatrix_twoChshRefState)
            twoChshOptAlice twoChshOptBob =
          quantumCorrelation (twoChshDepolarizedState η η.2.1 η.2.2)
            (isDensityMatrix_twoChshDepolarizedState η.2.1 η.2.2)
            twoChshOptAlice twoChshOptBob := by
      ext x y a b
      simp [twoChshDepolarizedChannel_refState]
    rw [heq] at h
    rw [classicalBoundUnit_coe, twoChshDepolarizedScoreUnit_coe,
      ← twoChsh_depolarized_score_poly η.2.1 η.2.2]
    exact h
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_sigCrossing_le_of_lt hα0 hviol)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_etaStarMSG_lt_sigCrossing hα0 hαhalf)
  refine ⟨N₁, N₂, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
  obtain ⟨hne₁, hle₁⟩ := hN₁ n₁ hn₁
  obtain ⟨_, hlt₂⟩ := hN₂ n₂ hn₂
  have hmid : (η : ℝ) < etaStarMSG := by
    change (93 / 100 : ℝ) < etaStarMSG
    linarith [etaStarMSG_bounds.1]
  exact ⟨hne₁, Or.inr (hle₁.trans_lt (hmid.trans hlt₂))⟩

/-- **Asymptotic crossing ranking (`CHSH > MSG`)**: for any `α ∈ (0, 1 / 2)`, once `n₁` and `n₂`
are sufficiently large, CHSH becomes `MoreNoiseRobustConv` than MSG. -/
theorem moreNoiseRobustConv_chsh_msg_asymptotic {α : ℝ} (hα0 : 0 < α)
    (hαhalf : α < 1 / 2) :
    ∃ N₁ N₂ : ℕ, ∀ n₁ : ℕ, N₁ ≤ n₁ → ∀ n₂ : ℕ, N₂ ≤ n₂ →
      MoreNoiseRobustConv n₁ n₂ (classicalBoundUnit chshGame) (classicalBoundUnit msgGame)
        chshDepolarizedScoreUnit msgDepolarizedScoreUnit α := by
  obtain ⟨A₁, A₂, hA⟩ := moreNoiseRobustConv_chsh_twoChsh_asymptotic hα0 hαhalf
  obtain ⟨B₁, B₂, hB⟩ := moreNoiseRobustConv_twoChsh_msg_asymptotic hα0 hαhalf
  refine ⟨A₁, B₂, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
  exact (hA n₁ hn₁ (max A₂ B₁) (le_max_left _ _)).trans
    (hB (max A₂ B₁) (le_max_right _ _) n₂ hn₂)

/-- **Equal noisy EPR supply ranking**: given `N_res` noisy EPR pairs (`N_res` rounds for CHSH and
`N_res / 2` rounds for the 4-qubit games 2-CHSH and MSG), for all sufficiently large `N_res` and
any `α ∈ (0, 1 / 2)`, the convincingness noise-robustness ordering is strictly
`CHSH > 2-CHSH > MSG`. -/
theorem moreNoiseRobustConv_equal_epr_supply {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    ∀ᶠ N_res : ℕ in atTop,
      MoreNoiseRobustConv N_res (N_res / 2)
        (classicalBoundUnit chshGame) (classicalBoundUnit twoChshGame)
        chshDepolarizedScoreUnit twoChshDepolarizedScoreUnit α ∧
      MoreNoiseRobustConv (N_res / 2) (N_res / 2)
        (classicalBoundUnit twoChshGame) (classicalBoundUnit msgGame)
        twoChshDepolarizedScoreUnit msgDepolarizedScoreUnit α ∧
      MoreNoiseRobustConv N_res (N_res / 2)
        (classicalBoundUnit chshGame) (classicalBoundUnit msgGame)
        chshDepolarizedScoreUnit msgDepolarizedScoreUnit α := by
  obtain ⟨A₁, A₂, hA⟩ := moreNoiseRobustConv_chsh_twoChsh_asymptotic hα0 hαhalf
  obtain ⟨B₁, B₂, hB⟩ := moreNoiseRobustConv_twoChsh_msg_asymptotic hα0 hαhalf
  refine eventually_atTop.mpr ⟨max A₁ (2 * max A₂ (max B₁ B₂)), fun N hN ↦ ?_⟩
  have hN1 : A₁ ≤ N := (le_max_left _ _).trans hN
  have hN2_base : 2 * max A₂ (max B₁ B₂) ≤ N := (le_max_right _ _).trans hN
  have hdiv : max A₂ (max B₁ B₂) ≤ N / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  have h1 := hA N hN1 (N / 2) ((le_max_left _ _).trans hdiv)
  have h2 := hB (N / 2) (((le_max_left _ _).trans (le_max_right _ _)).trans hdiv)
    (N / 2) (((le_max_right _ _).trans (le_max_right _ _)).trans hdiv)
  exact ⟨h1, h2, h1.trans h2⟩

/-- **Gapped-score noise-robustness ordering**: configuration `1` is more noise-robust than
configuration `2` when its quadratic gapped score `κ₁` strictly exceeds `κ₂`. -/
noncomputable def MoreNoiseRobustGapped (c₁₁ c₁₂ d₁ ωc₁ c₂₁ c₂₂ d₂ ωc₂ N_res₁ N_res₂ α : ℝ) :
    Prop :=
  gappedScore c₂₁ c₂₂ d₂ ωc₂ N_res₂ α < gappedScore c₁₁ c₁₂ d₁ ωc₁ N_res₁ α

/-- Definitional unfolding of `MoreNoiseRobustGapped`. -/
theorem moreNoiseRobustGapped_def (c₁₁ c₁₂ d₁ ωc₁ c₂₁ c₂₂ d₂ ωc₂ N_res₁ N_res₂ α : ℝ) :
    MoreNoiseRobustGapped c₁₁ c₁₂ d₁ ωc₁ c₂₁ c₂₂ d₂ ωc₂ N_res₁ N_res₂ α =
      (gappedScore c₂₁ c₂₂ d₂ ωc₂ N_res₂ α < gappedScore c₁₁ c₁₂ d₁ ωc₁ N_res₁ α) := by rfl

/-- Characterization of `MoreNoiseRobustGapped`. -/
theorem moreNoiseRobustGapped_iff (c₁₁ c₁₂ d₁ ωc₁ c₂₁ c₂₂ d₂ ωc₂ N_res₁ N_res₂ α : ℝ) :
    MoreNoiseRobustGapped c₁₁ c₁₂ d₁ ωc₁ c₂₁ c₂₂ d₂ ωc₂ N_res₁ N_res₂ α ↔
      gappedScore c₂₁ c₂₂ d₂ ωc₂ N_res₂ α < gappedScore c₁₁ c₁₂ d₁ ωc₁ N_res₁ α := by exact Iff.rfl

/-- `MoreNoiseRobustGapped` is irreflexive. -/
theorem MoreNoiseRobustGapped.irrefl (c₁ c₂ d ωc N_res α : ℝ) :
    ¬ MoreNoiseRobustGapped c₁ c₂ d ωc c₁ c₂ d ωc N_res N_res α := lt_irrefl _

/-- `MoreNoiseRobustGapped` is transitive. -/
theorem MoreNoiseRobustGapped.trans
    {c₁₁ c₁₂ d₁ ωc₁ c₂₁ c₂₂ d₂ ωc₂ c₃₁ c₃₂ d₃ ωc₃ N₁ N₂ N₃ α : ℝ}
    (h₁₂ : MoreNoiseRobustGapped c₁₁ c₁₂ d₁ ωc₁ c₂₁ c₂₂ d₂ ωc₂ N₁ N₂ α)
    (h₂₃ : MoreNoiseRobustGapped c₂₁ c₂₂ d₂ ωc₂ c₃₁ c₃₂ d₃ ωc₃ N₂ N₃ α) :
    MoreNoiseRobustGapped c₁₁ c₁₂ d₁ ωc₁ c₃₁ c₃₂ d₃ ωc₃ N₁ N₃ α :=
  lt_trans h₂₃ h₁₂

/-- Equal-resource gapped-score ranking: `CHSH` strictly dominates `2-CHSH` for all `0 < N_res`
and `α ∈ (0, 1)`. -/
theorem moreNoiseRobustGapped_chsh_twoChsh {N_res α : ℝ} (hN : 0 < N_res) (hα0 : 0 < α)
    (hα1 : α < 1) :
    MoreNoiseRobustGapped (Real.sqrt 2 / 4) 0 (1 / 2) (3 / 4)
      (Real.sqrt 2 / 4) (1 / 8) (1 / 4) (5 / 8) N_res N_res α :=
  gappedScore_twoChsh_lt_chsh hN hα0 hα1

/-- Equal-resource gapped-score ranking: `2-CHSH` strictly dominates `MSG` for all `0 < N_res`
and `α ∈ (0, 1)`. -/
theorem moreNoiseRobustGapped_twoChsh_msg {N_res α : ℝ} (hN : 0 < N_res) (hα0 : 0 < α)
    (hα1 : α < 1) :
    MoreNoiseRobustGapped (Real.sqrt 2 / 4) (1 / 8) (1 / 4) (5 / 8)
      (2 / 9) (5 / 18) (1 / 2) (17 / 18) N_res N_res α :=
  gappedScore_msg_lt_twoChsh hN hα0 hα1

/-- Equal-resource gapped-score ranking: `CHSH` strictly dominates `MSG` for all `0 < N_res` and
`α ∈ (0, 1)`. -/
theorem moreNoiseRobustGapped_chsh_msg {N_res α : ℝ} (hN : 0 < N_res) (hα0 : 0 < α)
    (hα1 : α < 1) :
    MoreNoiseRobustGapped (Real.sqrt 2 / 4) 0 (1 / 2) (3 / 4)
      (2 / 9) (5 / 18) (1 / 2) (17 / 18) N_res N_res α :=
  (moreNoiseRobustGapped_chsh_twoChsh hN hα0 hα1).trans
    (moreNoiseRobustGapped_twoChsh_msg hN hα0 hα1)

/-- **General unequal-resource inversion**: whenever configuration `2` detects non-locality at
visibility `η₁` where configuration `1` (at `n₁` trials) remains above threshold `α` for all
`η ≤ η₁`, supplying sufficiently many trials `N₂` makes configuration `2` strictly more
convincingness-noise-robust than configuration `1` (whether or not configuration `1` ever crosses
`α` on `[0, 1]`). -/
theorem moreNoiseRobustConv_of_unequal_resources
    {n₁ : ℕ} {ωc₁ ωc₂ : unitInterval} {ωfn₁ ωfn₂ : unitInterval → unitInterval}
    {η₁ : unitInterval} {α : ℝ} (hα : 0 < α)
    (hviol₂ : (ωc₂ : ℝ) < (ωfn₂ η₁ : ℝ))
    (hconv₁ : ∀ η : unitInterval, (η : ℝ) ≤ (η₁ : ℝ) → α < convincingness n₁ ωc₁ (ωfn₁ η))
    (hcont₁ : Continuous ωfn₁) :
    ∃ N₀ : ℕ, ∀ N₂ : ℕ, N₀ ≤ N₂ →
      MoreNoiseRobustConv N₂ n₁ ωc₂ ωc₁ ωfn₂ ωfn₁ α := by
  by_cases hne₁ : (sigCrossingSet n₁ ωc₁ ωfn₁ α).Nonempty
  · obtain ⟨N₀, hN₀⟩ := exists_sigCrossing_lt_of_unequal_resources hα hviol₂ hconv₁ hcont₁ hne₁
    exact ⟨N₀, fun N₂ hN₂ ↦ ⟨(hN₀ N₂ hN₂).1, Or.inr (hN₀ N₂ hN₂).2.2⟩⟩
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_sigCrossing_le_of_lt hα hviol₂)
    exact ⟨N₀, fun N₂ hN₂ ↦ ⟨(hN₀ N₂ hN₂).1, Or.inl hne₁⟩⟩

/-- **Concrete unequal-resource inversion**: with `n₁ = 8` CHSH trials and significance threshold
`α = 2 / 5`, CHSH has a nonempty crossing set on `[0, 1]` and granting `2-CHSH` sufficiently many
trials `N₂` makes `2-CHSH` strictly more convincingness-noise-robust than `CHSH`. -/
theorem twoChsh_moreNoiseRobustConv_chsh_of_unequal_resources :
    (sigCrossingSet 8 (classicalBoundUnit chshGame) chshDepolarizedScoreUnit
      (2 / 5)).Nonempty ∧
    ∃ N₀ : ℕ, ∀ N₂ : ℕ, N₀ ≤ N₂ →
      MoreNoiseRobustConv N₂ 8
        (classicalBoundUnit twoChshGame) (classicalBoundUnit chshGame)
        twoChshDepolarizedScoreUnit chshDepolarizedScoreUnit (2 / 5) := by
  let η₁ : unitInterval := ⟨91 / 100, by norm_num, by norm_num⟩
  have h2lo : (1.414 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2hi : Real.sqrt 2 < 1.41422 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hviol₂ :
      (classicalBoundUnit twoChshGame : ℝ) < (twoChshDepolarizedScoreUnit η₁ : ℝ) := by
    have h := (noiseTolerant_twoChsh_iff η₁).mpr (by
      change etaStarTwoChsh < (91 / 100 : ℝ)
      linarith [etaStarTwoChsh_bounds.2])
    rw [noiseTolerant_def, violatesGame_def] at h
    have heq :
        quantumCorrelation (twoChshDepolarizedChannel η₁ twoChshRefState)
            ((twoChshDepolarizedChannel η₁).map_isDensityMatrix isDensityMatrix_twoChshRefState)
            twoChshOptAlice twoChshOptBob =
          quantumCorrelation (twoChshDepolarizedState η₁ η₁.2.1 η₁.2.2)
            (isDensityMatrix_twoChshDepolarizedState η₁.2.1 η₁.2.2)
            twoChshOptAlice twoChshOptBob := by
      ext x y a b
      simp [twoChshDepolarizedChannel_refState]
    rw [heq] at h
    rw [classicalBoundUnit_coe, twoChshDepolarizedScoreUnit_coe,
      ← twoChsh_depolarized_score_poly η₁.2.1 η₁.2.2]
    exact h
  have hconv₁ : ∀ η : unitInterval, (η : ℝ) ≤ (η₁ : ℝ) →
      (2 / 5 : ℝ) < convincingness 8 (classicalBoundUnit chshGame)
        (chshDepolarizedScoreUnit η) := by
    intro η hη
    have hle_val : (chshDepolarizedScoreUnit η : ℝ) ≤ 4 / 5 := by
      rw [chshDepolarizedScoreUnit_coe]
      have hsq : (η : ℝ) ^ 2 ≤ (91 / 100 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (unitInterval.nonneg η) hη 2
      nlinarith
    have hround_le :
        roundHalfUp ((8 : ℝ) * (chshDepolarizedScoreUnit η : ℝ)) ≤
          roundHalfUp ((8 : ℝ) * (classicalBoundUnit chshGame : ℝ)) := by
      rw [classicalBoundUnit_coe, chsh_classicalBound]
      have h6 : roundHalfUp ((8 : ℝ) * (3 / 4 : ℝ)) = 6 := by
        rw [show (8 : ℝ) * (3 / 4 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, roundHalfUp_natCast]
      rw [h6, roundHalfUp_def]
      exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (Nat.succ_ne_zero 6)).2 (by push_cast; linarith))
    have hconv_le :
        convincingness 8 (classicalBoundUnit chshGame) (classicalBoundUnit chshGame) ≤
          convincingness 8 (classicalBoundUnit chshGame) (chshDepolarizedScoreUnit η) := by
      rw [convincingness_def, convincingness_def]
      exact measureReal_mono (Set.Ici_subset_Ici.mpr hround_le)
    have hlord : (1 / 2 : ℝ) <
        convincingness 8 (classicalBoundUnit chshGame) (classicalBoundUnit chshGame) := by
      refine one_half_lt_convincingness_at_eq (n := 8) (m := 6) (by norm_num) (by norm_num) ?_
      rw [classicalBoundUnit_coe, chsh_classicalBound]
      norm_num
    linarith
  have hne₁ : (sigCrossingSet 8 (classicalBoundUnit chshGame) chshDepolarizedScoreUnit
      (2 / 5)).Nonempty := by
    refine ⟨(1 : unitInterval), 1, rfl, ?_⟩
    have h8_ge : 7 ≤ roundHalfUp ((8 : ℝ) * (chshDepolarizedScoreUnit 1 : ℝ)) := by
      rw [roundHalfUp_def,
        Nat.le_floor_iff (by linarith [unitInterval.nonneg (chshDepolarizedScoreUnit 1)])]
      rw [chshDepolarizedScoreUnit_coe, show ((1 : unitInterval) : ℝ) = 1 from rfl]
      linarith
    have hmono : convincingness 8 (classicalBoundUnit chshGame) (chshDepolarizedScoreUnit 1) ≤
        Bin(8, classicalBoundUnit chshGame).real (Set.Ici 7) := by
      rw [convincingness_def]
      exact measureReal_mono (Set.Ici_subset_Ici.mpr h8_ge)
    have htail : Bin(8, classicalBoundUnit chshGame).real (Set.Ici 7) =
        (8 : ℝ) * (3 / 4 : ℝ) ^ 7 * (1 / 4 : ℝ) + (3 / 4 : ℝ) ^ 8 := by
      let ω78 : unitInterval := ⟨7 / 8, by norm_num, by norm_num⟩
      have h7 : roundHalfUp ((8 : ℝ) * (ω78 : ℝ)) = 7 := by
        change roundHalfUp ((8 : ℝ) * (7 / 8 : ℝ)) = 7
        rw [show (8 : ℝ) * (7 / 8 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, roundHalfUp_natCast]
      have hconv := convincingness_eq_sum 8 (classicalBoundUnit chshGame) ω78
      rw [convincingness_def] at hconv
      simp only [Nat.cast_ofNat, h7] at hconv
      rw [hconv, show (Finset.Icc 7 8 : Finset ℕ) = {7, 8} by decide, Finset.sum_pair (by norm_num),
        classicalBoundUnit_coe, chsh_classicalBound]
      norm_num [Nat.choose]
    have hle_two_fifths : Bin(8, classicalBoundUnit chshGame).real (Set.Ici 7) ≤ 2 / 5 := by
      rw [htail]
      norm_num
    exact hmono.trans hle_two_fifths
  exact ⟨hne₁, moreNoiseRobustConv_of_unequal_resources (by norm_num) hviol₂ hconv₁
    chshDepolarizedScoreUnit_props.1⟩

end NoiseRobustnessOrderings

/-! ### Non-Local Reduction Preorder (`Sec. XI.A`) -/

section NonLocalReductions

/-- The set `V(G)` of `(Fin dA × Fin dB)` bipartite quantum states violating game `G`. -/
def ViolatingStates {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) (dA dB : ℕ) :
    Set (CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :=
  { ρ | StateViolatesGame G ρ }

/-- Definitional unfolding of `ViolatingStates`. -/
theorem violatingStates_def {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) (dA dB : ℕ) :
    ViolatingStates G dA dB = { ρ | StateViolatesGame G ρ } := by rfl

/-- Membership characterization for `ViolatingStates`. -/
@[simp] theorem mem_violatingStates_iff {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : NonLocalGame X Y A B) {dA dB : ℕ}
    (ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    ρ ∈ ViolatingStates G dA dB ↔ StateViolatesGame G ρ := by
  rw [violatingStates_def G dA dB]; rfl

/-- **Non-local reduction preorder (`B ⪯_NR A`)**: every bipartite quantum state violating `B`
(for any finite local dimensions `dA, dB`) also violates `A`. -/
def NonLocalReduction {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*} [Fintype X₁] [Fintype Y₁] [Fintype A₁]
    [Fintype B₁] [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
    (B : NonLocalGame X₁ Y₁ A₁ B₁) (A : NonLocalGame X₂ Y₂ A₂ B₂) : Prop :=
  ∀ (dA dB : ℕ) (ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
    StateViolatesGame B ρ → StateViolatesGame A ρ

/-- Definitional unfolding of `NonLocalReduction`. -/
theorem nonLocalReduction_def {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*} [Fintype X₁] [Fintype Y₁]
    [Fintype A₁] [Fintype B₁] [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
    (B : NonLocalGame X₁ Y₁ A₁ B₁) (A : NonLocalGame X₂ Y₂ A₂ B₂) :
    NonLocalReduction B A =
      ∀ (dA dB : ℕ) (ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
        StateViolatesGame B ρ → StateViolatesGame A ρ := by rfl

/-- Equivalence `B ⪯_NR A ↔ ∀ dA dB, ViolatingStates B dA dB ⊆ ViolatingStates A dA dB`. -/
theorem nonLocalReduction_iff_subset {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*} [Fintype X₁] [Fintype Y₁]
    [Fintype A₁] [Fintype B₁] [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
    (B : NonLocalGame X₁ Y₁ A₁ B₁) (A : NonLocalGame X₂ Y₂ A₂ B₂) :
    NonLocalReduction B A ↔ ∀ dA dB : ℕ, ViolatingStates B dA dB ⊆ ViolatingStates A dA dB := by
  rw [nonLocalReduction_def B A]
  simp only [Set.subset_def, mem_violatingStates_iff]

/-- Reflexivity of `NonLocalReduction`. -/
theorem nonLocalReduction_refl {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) : NonLocalReduction G G := by
  rw [nonLocalReduction_def G G]
  exact fun _ _ _ h ↦ h

/-- Transitivity of `NonLocalReduction`. -/
theorem nonLocalReduction_trans {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ X₃ Y₃ A₃ B₃ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
    [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
    [Fintype X₃] [Fintype Y₃] [Fintype A₃] [Fintype B₃]
    {C : NonLocalGame X₁ Y₁ A₁ B₁} {B : NonLocalGame X₂ Y₂ A₂ B₂} {A : NonLocalGame X₃ Y₃ A₃ B₃}
    (hCB : NonLocalReduction C B) (hBA : NonLocalReduction B A) :
    NonLocalReduction C A :=
  fun dA dB ρ hC ↦ hBA dA dB ρ (hCB dA dB ρ hC)

/-- Every state in `ViolatingStates G dA dB` is entangled (`nonlocality_implies_entanglement`). -/
theorem violatingStates_subset_entangled {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : NonLocalGame X Y A B) {dA dB : ℕ}
    {ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ ∈ ViolatingStates G dA dB) : IsEntangled ρ :=
  nonlocality_implies_entanglement G hρ

/-- `maximallyMixed (Fin dA × Fin dB)` is separable whenever `[NeZero dA]` and `[NeZero dB]`. -/
theorem isSeparable_maximallyMixed_prod (dA dB : ℕ) [NeZero dA] [NeZero dB] :
    IsSeparable (maximallyMixed (Fin dA × Fin dB)) := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ maximallyMixed (Fin dA), fun _ ↦ maximallyMixed (Fin dB),
    fun _ ↦ zero_le_one, by simp, fun _ ↦ isDensityMatrix_maximallyMixed (Fin dA),
    fun _ ↦ isDensityMatrix_maximallyMixed (Fin dB), ?_⟩
  rw [Fin.sum_univ_one, Complex.ofReal_one, one_smul]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  dsimp only
  rw [maximallyMixed_apply, kron_apply, maximallyMixed_apply, maximallyMixed_apply,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
    simp [h₁, h₂, mul_comm]

/-- No maximally mixed product state belongs to `ViolatingStates G dA dB`. -/
theorem maximallyMixed_not_mem_violatingStates {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : NonLocalGame X Y A B) (dA dB : ℕ) [NeZero dA] [NeZero dB] :
    maximallyMixed (Fin dA × Fin dB) ∉ ViolatingStates G dA dB := fun h ↦
  (violatingStates_subset_entangled G h).2 (isSeparable_maximallyMixed_prod dA dB)

end NonLocalReductions

/-! ### State-Level LOSR Operations and Monotonicity of Non-Locality (`Sec. XI.A`) -/

section StateLevelLOSR

/-- **State-level LOSR operation**: a finite convex combination of local quantum channels
`(chanA r) ⊗ (chanB r)` driven by shared randomness `prob : Fin numSeeds → ℝ`. -/
structure StateLOSR (dA₁ dB₁ dA₂ dB₂ : ℕ) where
  /-- Number of shared random seed outcomes. -/
  numSeeds : ℕ
  /-- Probability distribution over shared random seeds. -/
  prob : Fin numSeeds → ℝ
  /-- Nonnegativity of seed probabilities. -/
  prob_nonneg : ∀ r, 0 ≤ prob r
  /-- Normalization of seed probabilities. -/
  prob_sum : ∑ r, prob r = 1
  /-- Alice's local CPTP channel for seed `r`. -/
  chanA : Fin numSeeds → QuantumChannel (Fin dA₁) (Fin dA₂)
  /-- Bob's local CPTP channel for seed `r`. -/
  chanB : Fin numSeeds → QuantumChannel (Fin dB₁) (Fin dB₂)

/-- The bipartite CPTP quantum channel implemented by a `StateLOSR` protocol. -/
noncomputable def StateLOSR.toQuantumChannel {dA₁ dB₁ dA₂ dB₂ : ℕ}
    (Λ : StateLOSR dA₁ dB₁ dA₂ dB₂) :
    QuantumChannel (Fin dA₁ × Fin dB₁) (Fin dA₂ × Fin dB₂) :=
  ⟨CompletelyPositiveMap.sumCP Finset.univ fun r ↦
    CompletelyPositiveMap.smulNonneg (Λ.prob r) (Λ.prob_nonneg r)
      (((Λ.chanA r).kronecker (Λ.chanB r)).toCP), fun X ↦ by
    change CStarMatrix.trace ((CompletelyPositiveMap.sumCP Finset.univ fun r ↦
      CompletelyPositiveMap.smulNonneg (Λ.prob r) (Λ.prob_nonneg r)
        (((Λ.chanA r).kronecker (Λ.chanB r)).toCP)) X) = CStarMatrix.trace X
    rw [CompletelyPositiveMap.sumCP_apply]
    simp only [CompletelyPositiveMap.smulNonneg_apply, QuantumChannel.toCP_apply,
      CStarMatrix.trace_sum, CStarMatrix.trace_smul, smul_eq_mul, QuantumChannel.trace_map,
      ← Finset.sum_mul, ← Complex.ofReal_sum, Λ.prob_sum, Complex.ofReal_one, one_mul]⟩

/-- Action of a `StateLOSR` protocol on a bipartite operator `X`. -/
noncomputable def StateLOSR.apply {dA₁ dB₁ dA₂ dB₂ : ℕ} (Λ : StateLOSR dA₁ dB₁ dA₂ dB₂)
    (X : CStarMatrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ) :
    CStarMatrix (Fin dA₂ × Fin dB₂) (Fin dA₂ × Fin dB₂) ℂ :=
  Λ.toQuantumChannel X

/-- Evaluating `Λ.toQuantumChannel` coincides with `Λ.apply`. -/
theorem StateLOSR.toQuantumChannel_apply {dA₁ dB₁ dA₂ dB₂ : ℕ}
    (Λ : StateLOSR dA₁ dB₁ dA₂ dB₂)
    (X : CStarMatrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ) :
    Λ.toQuantumChannel X = Λ.apply X := by rfl

/-- Convex-sum expansion of `StateLOSR.apply`. -/
theorem StateLOSR.apply_def {dA₁ dB₁ dA₂ dB₂ : ℕ} (Λ : StateLOSR dA₁ dB₁ dA₂ dB₂)
    (X : CStarMatrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ) :
    Λ.apply X = ∑ r : Fin Λ.numSeeds,
      (Λ.prob r : ℂ) • ((Λ.chanA r).kronecker (Λ.chanB r)) X := by
  change (CompletelyPositiveMap.sumCP Finset.univ fun r ↦
    CompletelyPositiveMap.smulNonneg (Λ.prob r) (Λ.prob_nonneg r)
      (((Λ.chanA r).kronecker (Λ.chanB r)).toCP)) X = _
  rw [CompletelyPositiveMap.sumCP_apply]
  rfl

/-- A `StateLOSR` protocol preserves density matrices. -/
theorem StateLOSR.apply_isDensityMatrix {dA₁ dB₁ dA₂ dB₂ : ℕ}
    (Λ : StateLOSR dA₁ dB₁ dA₂ dB₂)
    {ρ : CStarMatrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (Λ.apply ρ) :=
  Λ.toQuantumChannel.map_isDensityMatrix hρ

/-- Identity `StateLOSR` protocol. -/
noncomputable def StateLOSR.id (dA dB : ℕ) : StateLOSR dA dB dA dB where
  numSeeds := 1
  prob _ := 1
  prob_nonneg _ := zero_le_one
  prob_sum := by simp
  chanA _ := QuantumChannel.id (Fin dA)
  chanB _ := QuantumChannel.id (Fin dB)

/-- `StateLOSR.id` acts as the identity map. -/
@[simp] theorem StateLOSR.id_apply (dA dB : ℕ)
    (X : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (StateLOSR.id dA dB).apply X = X := by
  simp only [StateLOSR.apply_def, StateLOSR.id, Fin.sum_univ_one, Complex.ofReal_one, one_smul,
    QuantumChannel.kronecker_id_id, QuantumChannel.id_apply]

/-- Sequential composition of two `StateLOSR` protocols using product shared randomness. -/
noncomputable def StateLOSR.comp {dA₁ dB₁ dA₂ dB₂ dA₃ dB₃ : ℕ}
    (Λ₂ : StateLOSR dA₂ dB₂ dA₃ dB₃) (Λ₁ : StateLOSR dA₁ dB₁ dA₂ dB₂) :
    StateLOSR dA₁ dB₁ dA₃ dB₃ where
  numSeeds := Λ₁.numSeeds * Λ₂.numSeeds
  prob r := let p := finProdFinEquiv.symm r; Λ₁.prob p.1 * Λ₂.prob p.2
  prob_nonneg r := mul_nonneg (Λ₁.prob_nonneg _) (Λ₂.prob_nonneg _)
  prob_sum := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin Λ₁.numSeeds × Fin Λ₂.numSeeds ↦ Λ₁.prob p.1 * Λ₂.prob p.2) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Λ₂.prob_sum, mul_one, Λ₁.prob_sum]
  chanA r := let p := finProdFinEquiv.symm r; (Λ₂.chanA p.2).comp (Λ₁.chanA p.1)
  chanB r := let p := finProdFinEquiv.symm r; (Λ₂.chanB p.2).comp (Λ₁.chanB p.1)

/-- Action of `StateLOSR.comp Λ₂ Λ₁` equals `Λ₂.apply (Λ₁.apply X)`. -/
@[simp] theorem StateLOSR.comp_apply {dA₁ dB₁ dA₂ dB₂ dA₃ dB₃ : ℕ}
    (Λ₂ : StateLOSR dA₂ dB₂ dA₃ dB₃) (Λ₁ : StateLOSR dA₁ dB₁ dA₂ dB₂)
    (X : CStarMatrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ) :
    (Λ₂.comp Λ₁).apply X = Λ₂.apply (Λ₁.apply X) := by
  rw [StateLOSR.apply_def, StateLOSR.apply_def, StateLOSR.apply_def]
  trans ∑ r : Fin (Λ₁.numSeeds * Λ₂.numSeeds),
      (Λ₂.prob (finProdFinEquiv.symm r).2 : ℂ) •
        ((Λ₂.chanA (finProdFinEquiv.symm r).2).kronecker (Λ₂.chanB (finProdFinEquiv.symm r).2))
          ((Λ₁.prob (finProdFinEquiv.symm r).1 : ℂ) •
            ((Λ₁.chanA (finProdFinEquiv.symm r).1).kronecker
              (Λ₁.chanB (finProdFinEquiv.symm r).1)) X)
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    change ((Λ₁.prob (finProdFinEquiv.symm r).1 * Λ₂.prob (finProdFinEquiv.symm r).2 : ℝ) : ℂ) •
        (((Λ₂.chanA _).comp (Λ₁.chanA _)).kronecker ((Λ₂.chanB _).comp (Λ₁.chanB _))) X = _
    rw [QuantumChannel.kronecker_comp, QuantumChannel.comp_apply, map_smul, smul_smul,
      Complex.ofReal_mul, mul_comm]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin Λ₁.numSeeds × Fin Λ₂.numSeeds ↦
      (Λ₂.prob p.2 : ℂ) • ((Λ₂.chanA p.2).kronecker (Λ₂.chanB p.2))
        ((Λ₁.prob p.1 : ℂ) • ((Λ₁.chanA p.1).kronecker (Λ₁.chanB p.1)) X))
    (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [map_sum, Finset.smul_sum]

/-- **State-level LOSR convertibility (`ρ₁ →_LOSR ρ₂`)**: `ρ₁` is convertible to `ρ₂` under
state-level LOSR if some `StateLOSR` protocol maps `ρ₁` to `ρ₂`. -/
def IsLOSRStateConvertible {dA₁ dB₁ dA₂ dB₂ : ℕ}
    (ρ₁ : CStarMatrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ)
    (ρ₂ : CStarMatrix (Fin dA₂ × Fin dB₂) (Fin dA₂ × Fin dB₂) ℂ) : Prop :=
  ∃ Λ : StateLOSR dA₁ dB₁ dA₂ dB₂, Λ.apply ρ₁ = ρ₂

/-- Definitional unfolding of `IsLOSRStateConvertible`. -/
theorem isLOSRStateConvertible_def {dA₁ dB₁ dA₂ dB₂ : ℕ}
    (ρ₁ : CStarMatrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ)
    (ρ₂ : CStarMatrix (Fin dA₂ × Fin dB₂) (Fin dA₂ × Fin dB₂) ℂ) :
    IsLOSRStateConvertible ρ₁ ρ₂ =
      ∃ Λ : StateLOSR dA₁ dB₁ dA₂ dB₂, Λ.apply ρ₁ = ρ₂ := by rfl

/-- State-level LOSR convertibility is reflexive. -/
theorem isLOSRStateConvertible_refl {dA dB : ℕ}
    (ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    IsLOSRStateConvertible ρ ρ :=
  ⟨StateLOSR.id dA dB, StateLOSR.id_apply dA dB ρ⟩

/-- State-level LOSR convertibility is transitive. -/
theorem isLOSRStateConvertible_trans {dA₁ dB₁ dA₂ dB₂ dA₃ dB₃ : ℕ}
    {ρ₁ : CStarMatrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ}
    {ρ₂ : CStarMatrix (Fin dA₂ × Fin dB₂) (Fin dA₂ × Fin dB₂) ℂ}
    {ρ₃ : CStarMatrix (Fin dA₃ × Fin dB₃) (Fin dA₃ × Fin dB₃) ℂ}
    (h₁₂ : IsLOSRStateConvertible ρ₁ ρ₂) (h₂₃ : IsLOSRStateConvertible ρ₂ ρ₃) :
    IsLOSRStateConvertible ρ₁ ρ₃ := by
  rcases h₁₂ with ⟨Λ₁, rfl⟩
  rcases h₂₃ with ⟨Λ₂, rfl⟩
  exact ⟨Λ₂.comp Λ₁, StateLOSR.comp_apply Λ₂ Λ₁ ρ₁⟩

/-- Heisenberg-dual pullback `ω ↦ Φ.toCP.dual (M ω)` of a `QuantumObservable` through a quantum
channel `Φ`. -/
noncomputable def pullbackObservable {n k Ω : Type*} [Fintype n] [Fintype k] [Fintype Ω]
    [DecidableEq n] [DecidableEq k] (Φ : QuantumChannel n k) (M : QuantumObservable k Ω) :
    QuantumObservable n Ω :=
  QuantumObservable.mk
    (fun ω ↦ Φ.toCP.dual (M ω))
    (fun ω ↦ map_nonneg Φ.toCP.dual (M.nonneg ω))
    (by rw [← map_sum, M.sum_eq_one, Φ.dual_one])

/-- Pointwise evaluation of `pullbackObservable`. -/
@[simp] theorem pullbackObservable_apply {n k Ω : Type*} [Fintype n] [Fintype k] [Fintype Ω]
    [DecidableEq n] [DecidableEq k] (Φ : QuantumChannel n k) (M : QuantumObservable k Ω)
    (ω : Ω) : pullbackObservable Φ M ω = Φ.toCP.dual (M ω) := by rfl

/-- Tensor-product Heisenberg duality:
`Tr(((Φ₁ ⊗ Φ₂) X) * (A ⊗ B)) = Tr(X * (Φ₁†(A) ⊗ Φ₂†(B)))`. -/
theorem trace_quantumChannel_kronecker_mul_kron {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (X : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ)
    (A : CStarMatrix k₁ k₁ ℂ) (B : CStarMatrix k₂ k₂ ℂ) :
    CStarMatrix.trace ((Φ₁.kronecker Φ₂) X * kron A B) =
      CStarMatrix.trace (X * kron (Φ₁.toCP.dual A) (Φ₂.toCP.dual B)) := by
  classical
  have hbasis : ∀ p q : n₁ × n₂,
      CStarMatrix.trace ((Φ₁.kronecker Φ₂) (CStarMatrix.stdBasis p q) * kron A B) =
        CStarMatrix.trace (CStarMatrix.stdBasis p q * kron (Φ₁.toCP.dual A) (Φ₂.toCP.dual B)) := by
    intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hstd : CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂) =
        CStarMatrix.ofMatrix (Matrix.single i₁ j₁ (1 : ℂ) ⊗ₖ Matrix.single i₂ j₂ (1 : ℂ)) := by
      rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
    have hkron : (Φ₁.kronecker Φ₂) (CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂)) =
        kron (Φ₁ (CStarMatrix.stdBasis i₁ j₁)) (Φ₂ (CStarMatrix.stdBasis i₂ j₂)) := by
      rw [hstd, Φ₁.kronecker_ofMatrix_kronecker Φ₂]
      rfl
    have hstd_kron : CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂) =
        kron (CStarMatrix.stdBasis i₁ j₁) (CStarMatrix.stdBasis i₂ j₂) := by
      rw [hstd]; rfl
    rw [hkron, kron_mul_kron, trace_kron,
      ← Φ₁.toCP_apply, ← Φ₂.toCP_apply,
      ← CompletelyPositiveMap.trace_mul_dual Φ₁.toCP _ A,
      ← CompletelyPositiveMap.trace_mul_dual Φ₂.toCP _ B,
      ← trace_kron, ← kron_mul_kron, ← hstd_kron]
  conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis X, map_sum]
  conv_rhs => rw [CStarMatrix.matrix_eq_sum_stdBasis X]
  simp_rw [map_sum, map_smul, Finset.sum_mul, CStarMatrix.trace_sum, CStarMatrix.smul_mul,
    CStarMatrix.trace_smul, smul_eq_mul, hbasis]

/-- State-level LOSR preserves separability (`IsSeparable`). -/
theorem isSeparable_of_losrStateConvertible {dA₁ dB₁ dA₂ dB₂ : ℕ}
    {ρ₁ : CStarMatrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ}
    {ρ₂ : CStarMatrix (Fin dA₂ × Fin dB₂) (Fin dA₂ × Fin dB₂) ℂ}
    (hsep : IsSeparable ρ₁) (hconv : IsLOSRStateConvertible ρ₁ ρ₂) :
    IsSeparable ρ₂ := by
  rcases hconv with ⟨Λ, rfl⟩
  rcases hsep with ⟨k, p, ρA, ρB, hp, hsum, hA, hB, hEq⟩
  refine ⟨Λ.numSeeds * k,
    fun idx ↦ let s := finProdFinEquiv.symm idx; Λ.prob s.1 * p s.2,
    fun idx ↦ let s := finProdFinEquiv.symm idx; Λ.chanA s.1 (ρA s.2),
    fun idx ↦ let s := finProdFinEquiv.symm idx; Λ.chanB s.1 (ρB s.2),
    fun idx ↦ mul_nonneg (Λ.prob_nonneg _) (hp _), ?_,
    fun idx ↦ (Λ.chanA _).map_isDensityMatrix (hA _),
    fun idx ↦ (Λ.chanB _).map_isDensityMatrix (hB _), ?_⟩
  · rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun s : Fin Λ.numSeeds × Fin k ↦ Λ.prob s.1 * p s.2) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hsum, mul_one, Λ.prob_sum]
  · rw [StateLOSR.apply_def, hEq]
    have hkron (r : Fin Λ.numSeeds) (i : Fin k) :
        ((Λ.chanA r).kronecker (Λ.chanB r)) (kron (ρA i) (ρB i)) =
          kron (Λ.chanA r (ρA i)) (Λ.chanB r (ρB i)) :=
      quantumChannel_kronecker_kron (Λ.chanA r) (Λ.chanB r) (ρA i) (ρB i)
    simp_rw [map_sum, map_smul, Finset.smul_sum, hkron, smul_smul]
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun s : Fin Λ.numSeeds × Fin k ↦
        ((Λ.prob s.1 * p s.2 : ℝ) : ℂ) • kron (Λ.chanA s.1 (ρA s.2)) (Λ.chanB s.1 (ρB s.2)))
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    rfl

private lemma gameScore_convex_apply {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] {dA₁ dB₁ dA₂ dB₂ : ℕ}
    (G : NonLocalGame X Y A B) (Λ : StateLOSR dA₁ dB₁ dA₂ dB₂)
    {ρ₁ : CStarMatrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ}
    (hρ₁ : CStarMatrix.IsDensityMatrix ρ₁)
    (M : X → QuantumObservable (Fin dA₂) A) (N : Y → QuantumObservable (Fin dB₂) B) :
    gameScore G (quantumCorrelation (Λ.apply ρ₁) (Λ.apply_isDensityMatrix hρ₁) M N) =
      ∑ r : Fin Λ.numSeeds, Λ.prob r *
        gameScore G (quantumCorrelation (((Λ.chanA r).kronecker (Λ.chanB r)) ρ₁)
          (((Λ.chanA r).kronecker (Λ.chanB r)).map_isDensityMatrix hρ₁) M N) := by
  have hprob (x : X) (y : Y) (a : A) (b : B) :
      (quantumCorrelation (Λ.apply ρ₁) (Λ.apply_isDensityMatrix hρ₁) M N).prob x y a b =
        ∑ r : Fin Λ.numSeeds, Λ.prob r *
          (quantumCorrelation (((Λ.chanA r).kronecker (Λ.chanB r)) ρ₁)
            (((Λ.chanA r).kronecker (Λ.chanB r)).map_isDensityMatrix hρ₁) M N).prob x y a b := by
    rw [quantumCorrelation_prob, StateLOSR.apply_def, Finset.sum_mul, CStarMatrix.trace_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [CStarMatrix.smul_mul, ofReal_trace_mul_re, quantumCorrelation_prob]
  rw [gameScore_def]
  have hterm (x : X) (y : Y) :
      G.pi x y * ∑ a : A, ∑ b : B,
        (if G.win x y a b then
          (quantumCorrelation (Λ.apply ρ₁) (Λ.apply_isDensityMatrix hρ₁) M N).prob x y a b
        else 0) =
      ∑ r : Fin Λ.numSeeds, Λ.prob r * (G.pi x y * ∑ a : A, ∑ b : B,
        if G.win x y a b then
          (quantumCorrelation (((Λ.chanA r).kronecker (Λ.chanB r)) ρ₁)
            (((Λ.chanA r).kronecker (Λ.chanB r)).map_isDensityMatrix hρ₁) M N).prob x y a b
        else 0) := by
    have hite (a : A) (b : B) :
        (if G.win x y a b then
          (quantumCorrelation (Λ.apply ρ₁) (Λ.apply_isDensityMatrix hρ₁) M N).prob x y a b
        else 0) =
        ∑ r : Fin Λ.numSeeds, Λ.prob r *
          (if G.win x y a b then
            (quantumCorrelation (((Λ.chanA r).kronecker (Λ.chanB r)) ρ₁)
              (((Λ.chanA r).kronecker (Λ.chanB r)).map_isDensityMatrix hρ₁) M N).prob x y a b
          else 0) := by
      by_cases hw : G.win x y a b
      · simp only [hw, ↓reduceIte]
        rw [hprob]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    simp_rw [hite]
    have hswap : (∑ a : A, ∑ b : B, ∑ r : Fin Λ.numSeeds, Λ.prob r *
          (if G.win x y a b then
            (quantumCorrelation (((Λ.chanA r).kronecker (Λ.chanB r)) ρ₁)
              (((Λ.chanA r).kronecker (Λ.chanB r)).map_isDensityMatrix hρ₁) M N).prob x y a b
          else 0)) =
        ∑ r : Fin Λ.numSeeds, Λ.prob r * ∑ a : A, ∑ b : B,
          (if G.win x y a b then
            (quantumCorrelation (((Λ.chanA r).kronecker (Λ.chanB r)) ρ₁)
              (((Λ.chanA r).kronecker (Λ.chanB r)).map_isDensityMatrix hρ₁) M N).prob x y a b
          else 0) := by
      trans ∑ r : Fin Λ.numSeeds, ∑ a : A, ∑ b : B, Λ.prob r *
          (if G.win x y a b then
            (quantumCorrelation (((Λ.chanA r).kronecker (Λ.chanB r)) ρ₁)
              (((Λ.chanA r).kronecker (Λ.chanB r)).map_isDensityMatrix hρ₁) M N).prob x y a b
          else 0)
      · exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp_rw [← Finset.mul_sum]
    rw [hswap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hterm]
  have houter :
      (∑ x : X, ∑ y : Y, ∑ r : Fin Λ.numSeeds, Λ.prob r * (G.pi x y * ∑ a : A, ∑ b : B,
        if G.win x y a b then
          (quantumCorrelation (((Λ.chanA r).kronecker (Λ.chanB r)) ρ₁)
            (((Λ.chanA r).kronecker (Λ.chanB r)).map_isDensityMatrix hρ₁) M N).prob x y a b
        else 0)) =
      ∑ r : Fin Λ.numSeeds, Λ.prob r * ∑ x : X, ∑ y : Y, G.pi x y * ∑ a : A, ∑ b : B,
        if G.win x y a b then
          (quantumCorrelation (((Λ.chanA r).kronecker (Λ.chanB r)) ρ₁)
            (((Λ.chanA r).kronecker (Λ.chanB r)).map_isDensityMatrix hρ₁) M N).prob x y a b
        else 0 := by
    trans ∑ r : Fin Λ.numSeeds, ∑ x : X, ∑ y : Y, Λ.prob r * (G.pi x y * ∑ a : A, ∑ b : B,
        if G.win x y a b then
          (quantumCorrelation (((Λ.chanA r).kronecker (Λ.chanB r)) ρ₁)
            (((Λ.chanA r).kronecker (Λ.chanB r)).map_isDensityMatrix hρ₁) M N).prob x y a b
        else 0)
    · exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [← Finset.mul_sum]
  rw [houter]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [gameScore_def]

/-- **Pullback monotonicity of Bell violations under state-level LOSR**: if `ρ₁ →_LOSR ρ₂` and
`ρ₂` violates `G`, then `ρ₁` already violates `G` via Heisenberg-dual pullback measurements at an
extremal positive-probability seed. -/
theorem stateViolatesGame_of_losrStateConvertible {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : NonLocalGame X Y A B) {dA₁ dB₁ dA₂ dB₂ : ℕ}
    {ρ₁ : CStarMatrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ}
    (hρ₁ : CStarMatrix.IsDensityMatrix ρ₁)
    {ρ₂ : CStarMatrix (Fin dA₂ × Fin dB₂) (Fin dA₂ × Fin dB₂) ℂ}
    (hconv : IsLOSRStateConvertible ρ₁ ρ₂) (hviol : StateViolatesGame G ρ₂) :
    StateViolatesGame G ρ₁ := by
  rcases hconv with ⟨Λ, rfl⟩
  rcases hviol with ⟨hρ₂, M, N, hscore⟩
  rw [violatesGame_iff] at hscore
  have hlin := gameScore_convex_apply G Λ hρ₁ M N
  have hcorr_eq :
      gameScore G (quantumCorrelation (Λ.apply ρ₁) hρ₂ M N) =
        gameScore G (quantumCorrelation (Λ.apply ρ₁) (Λ.apply_isDensityMatrix hρ₁) M N) := by rfl
  rw [hcorr_eq, hlin] at hscore
  obtain ⟨r₀, hr₀⟩ : ∃ r : Fin Λ.numSeeds,
      classicalBound G < gameScore G (quantumCorrelation (((Λ.chanA r).kronecker (Λ.chanB r)) ρ₁)
        (((Λ.chanA r).kronecker (Λ.chanB r)).map_isDensityMatrix hρ₁) M N) := by
    by_contra hnone
    push Not at hnone
    have hle : (∑ r : Fin Λ.numSeeds, Λ.prob r *
        gameScore G (quantumCorrelation (((Λ.chanA r).kronecker (Λ.chanB r)) ρ₁)
          (((Λ.chanA r).kronecker (Λ.chanB r)).map_isDensityMatrix hρ₁) M N)) ≤
        classicalBound G := by
      calc (∑ r : Fin Λ.numSeeds, Λ.prob r * _) ≤
            ∑ r : Fin Λ.numSeeds, Λ.prob r * classicalBound G :=
              Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hnone r) (Λ.prob_nonneg r)
        _ = classicalBound G := by rw [← Finset.sum_mul, Λ.prob_sum, one_mul]
    linarith
  have hpull_corr :
      quantumCorrelation (((Λ.chanA r₀).kronecker (Λ.chanB r₀)) ρ₁)
          (((Λ.chanA r₀).kronecker (Λ.chanB r₀)).map_isDensityMatrix hρ₁) M N =
        quantumCorrelation ρ₁ hρ₁
          (fun x ↦ pullbackObservable (Λ.chanA r₀) (M x))
          (fun y ↦ pullbackObservable (Λ.chanB r₀) (N y)) := by
    ext x y a b
    simp only [quantumCorrelation_prob, pullbackObservable_apply]
    rw [trace_quantumChannel_kronecker_mul_kron]
  rw [hpull_corr] at hr₀
  exact ⟨hρ₁, fun x ↦ pullbackObservable (Λ.chanA r₀) (M x),
    fun y ↦ pullbackObservable (Λ.chanB r₀) (N y), hr₀⟩

/-- **State-level LOSR cannot create Bell violations**: if `ρ₁` does not violate `G` and
`ρ₁ →_LOSR ρ₂`, then `ρ₂` does not violate `G`. -/
theorem not_stateViolatesGame_of_losrStateConvertible_of_not {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (G : NonLocalGame X Y A B)
    {dA₁ dB₁ dA₂ dB₂ : ℕ}
    {ρ₁ : CStarMatrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ}
    (hρ₁ : CStarMatrix.IsDensityMatrix ρ₁)
    {ρ₂ : CStarMatrix (Fin dA₂ × Fin dB₂) (Fin dA₂ × Fin dB₂) ℂ}
    (hnot : ¬ StateViolatesGame G ρ₁) (hconv : IsLOSRStateConvertible ρ₁ ρ₂) :
    ¬ StateViolatesGame G ρ₂ := fun hviol ↦
  hnot (stateViolatesGame_of_losrStateConvertible G hρ₁ hconv hviol)

end StateLevelLOSR

/-! ### State-Level vs. Box-Level (DI-LOSR) Separation (`Sec. XI.A`, `App. E`) -/

section StateVsDILOSRSeparation

/-- The two-singlet optimal Magic Square state flattened onto `Fin 4 × Fin 4` (`msgOptState`
permuted so Alice holds qubits `(1, 3)` and Bob holds qubits `(2, 4)`). -/
noncomputable def msgOptFlatState : CStarMatrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  msgFlattenState msgOptState

/-- Definitional unfolding of `msgOptFlatState`. -/
theorem msgOptFlatState_def : msgOptFlatState = msgFlattenState msgOptState := by rfl

/-- `msgOptFlatState` is a valid density matrix. -/
theorem isDensityMatrix_msgOptFlatState : CStarMatrix.IsDensityMatrix msgOptFlatState :=
  isDensityMatrix_msgFlattenState isDensityMatrix_msgOptState

/-- On `msgOptFlatState`, the Magic Square measurements `(msgAlicePOVM4, msgBobPOVM4)` realize
the exact `msgOptCorrelation` box and violate `msgGame`. -/
theorem msgOptFlatState_violates_msg :
    quantumCorrelation msgOptFlatState isDensityMatrix_msgOptFlatState
        msgAlicePOVM4 msgBobPOVM4 = msgOptCorrelation ∧
      StateViolatesGame msgGame msgOptFlatState := by
  have hcorr :
      quantumCorrelation msgOptFlatState isDensityMatrix_msgOptFlatState
          msgAlicePOVM4 msgBobPOVM4 = msgOptCorrelation := by
    rw [msgOptCorrelation_def, bipartiteQuantumCorrelation_eq_quantumCorrelation
      (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2))]
    rfl
  refine ⟨hcorr, isDensityMatrix_msgOptFlatState, msgAlicePOVM4, msgBobPOVM4, ?_⟩
  rw [violatesGame_iff, hcorr, gameScore_msgOptCorrelation, msg_classicalBound]
  norm_num

/-- **State-level LOSR convertibility**: `msgOptFlatState` converts under local partial traces
(`StateLOSR`) to the single-copy EPR state `eprState`. -/
theorem isLOSRStateConvertible_msgOptFlatState_epr :
    IsLOSRStateConvertible msgOptFlatState eprState := by
  let e : (Fin 2 × Fin 2) ≃ Fin 4 := finProdFinEquiv (m := 2) (n := 2)
  let traceOutSecond : QuantumChannel (Fin 4) (Fin 2) :=
    (QuantumChannel.partialTraceRight (Fin 2) (Fin 2)).comp (reindexChannel e.symm)
  let Λ : StateLOSR 4 4 2 2 :=
    { numSeeds := 1
      prob := fun _ ↦ 1
      prob_nonneg := fun _ ↦ zero_le_one
      prob_sum := by simp
      chanA := fun _ ↦ traceOutSecond
      chanB := fun _ ↦ traceOutSecond }
  refine ⟨Λ, ?_⟩
  have hcomp : traceOutSecond.kronecker traceOutSecond =
      ((QuantumChannel.partialTraceRight (Fin 2) (Fin 2)).kronecker
          (QuantumChannel.partialTraceRight (Fin 2) (Fin 2))).comp
        ((reindexChannel e.symm).kronecker (reindexChannel e.symm)) :=
    QuantumChannel.kronecker_comp _ _ _ _
  have hreidx : ((reindexChannel e.symm).kronecker (reindexChannel e.symm)) msgOptFlatState =
      msgOptState := by
    rw [msgOptFlatState_def]
    have hker : ∀ X : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
        ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ,
        ((reindexChannel e.symm).kronecker (reindexChannel e.symm)) (msgFlattenState X) = X := by
      intro X
      have hexp : X = ∑ p, ∑ q, X p q • CStarMatrix.stdBasis p q :=
        CStarMatrix.matrix_eq_sum_stdBasis X
      have hstd (p q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
          ((reindexChannel e.symm).kronecker (reindexChannel e.symm))
              (msgFlattenState (CStarMatrix.stdBasis p q)) = CStarMatrix.stdBasis p q := by
        have hm : msgFlattenState (CStarMatrix.stdBasis p q) =
            CStarMatrix.ofMatrix (Matrix.single (e p.1) (e q.1) (1 : ℂ) ⊗ₖ
              Matrix.single (e p.2) (e q.2) (1 : ℂ)) := by
          ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
          change CStarMatrix.stdBasis p q (e.symm i₁, e.symm i₂) (e.symm j₁, e.symm j₂) = _
          rw [CStarMatrix.stdBasis_apply, CStarMatrix.ofMatrix_apply, Matrix.kroneckerMap_apply,
            Matrix.single_apply, Matrix.single_apply]
          have hiff : (p = (e.symm i₁, e.symm i₂) ∧ q = (e.symm j₁, e.symm j₂)) ↔
              ((e p.1 = i₁ ∧ e q.1 = j₁) ∧ (e p.2 = i₂ ∧ e q.2 = j₂)) := by
            simp only [Prod.ext_iff, ← e.eq_symm_apply]
            tauto
          by_cases hL : p = (e.symm i₁, e.symm i₂) ∧ q = (e.symm j₁, e.symm j₂)
          · have hR := hiff.mp hL
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hL h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hR.1 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hR.2 h), mul_one]
          · have hR : ¬ ((e p.1 = i₁ ∧ e q.1 = j₁) ∧ (e p.2 = i₂ ∧ e q.2 = j₂)) :=
              fun h ↦ hL (hiff.mpr h)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hL)]
            by_cases h1 : e p.1 = i₁ ∧ e q.1 = j₁
            · have h2 : ¬ (e p.2 = i₂ ∧ e q.2 = j₂) := fun h ↦ hR ⟨h1, h⟩
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
        rw [hm, QuantumChannel.kronecker_ofMatrix_kronecker]
        have h1 : reindexChannel e.symm (CStarMatrix.ofMatrix (Matrix.single (e p.1) (e q.1) 1)) =
            CStarMatrix.stdBasis p.1 q.1 := by
          ext a b
          rw [reindexChannel_apply, reindexCStar_apply]
          simp [e.symm_symm, CStarMatrix.stdBasis_apply, Matrix.single_apply]
        have h2 : reindexChannel e.symm (CStarMatrix.ofMatrix (Matrix.single (e p.2) (e q.2) 1)) =
            CStarMatrix.stdBasis p.2 q.2 := by
          ext a b
          rw [reindexChannel_apply, reindexCStar_apply]
          simp [e.symm_symm, CStarMatrix.stdBasis_apply, Matrix.single_apply]
        rw [h1, h2]
        ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
        change (if p.1 = a₁ ∧ q.1 = b₁ then (1 : ℂ) else 0) *
            (if p.2 = a₂ ∧ q.2 = b₂ then 1 else 0) =
          if p = (a₁, a₂) ∧ q = (b₁, b₂) then 1 else 0
        have hiff : (p = (a₁, a₂) ∧ q = (b₁, b₂)) ↔
            ((p.1 = a₁ ∧ q.1 = b₁) ∧ (p.2 = a₂ ∧ q.2 = b₂)) := by
          simp only [Prod.ext_iff]
          tauto
        by_cases hL : p = (a₁, a₂) ∧ q = (b₁, b₂)
        · have hR := hiff.mp hL
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hL h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hR.1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hR.2 h), mul_one]
        · have hR : ¬ ((p.1 = a₁ ∧ q.1 = b₁) ∧ (p.2 = a₂ ∧ q.2 = b₂)) :=
            fun h ↦ hL (hiff.mpr h)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hL)]
          by_cases h1 : p.1 = a₁ ∧ q.1 = b₁
          · have h2 : ¬ (p.2 = a₂ ∧ q.2 = b₂) := fun h ↦ hR ⟨h1, h⟩
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
      conv_lhs => rw [hexp, map_sum]
      conv_rhs => rw [hexp]
      simp_rw [map_sum, map_smul, hstd]
    exact hker msgOptState
  have hpt :
      ((QuantumChannel.partialTraceRight (Fin 2) (Fin 2)).kronecker
          (QuantumChannel.partialTraceRight (Fin 2) (Fin 2))) msgOptState = eprState := by
    have hsplit : msgOptState = ∑ p, ∑ q, (kron eprState eprState) p q •
        CStarMatrix.stdBasis (msgQubitPerm p) (msgQubitPerm q) := by
      have hexp := CStarMatrix.matrix_eq_sum_stdBasis (kron eprState eprState)
      have hmap (p q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
          msgPermuteState (CStarMatrix.stdBasis p q) =
            CStarMatrix.stdBasis (msgQubitPerm p) (msgQubitPerm q) := by
        ext i j
        change CStarMatrix.stdBasis p q (msgQubitPerm.symm i) (msgQubitPerm.symm j) = _
        simp [CStarMatrix.stdBasis_apply, Equiv.eq_symm_apply]
      rw [msgOptState_def]
      conv_lhs => rw [hexp, map_sum]
      simp_rw [map_sum, map_smul, hmap]
    have hbasis (p q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
        ((QuantumChannel.partialTraceRight (Fin 2) (Fin 2)).kronecker
            (QuantumChannel.partialTraceRight (Fin 2) (Fin 2)))
            (CStarMatrix.stdBasis (msgQubitPerm p) (msgQubitPerm q)) =
          (if p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then (1 : ℂ) else 0) •
            CStarMatrix.stdBasis (p.1.1, p.1.2) (q.1.1, q.1.2) := by
      have hm : CStarMatrix.stdBasis (msgQubitPerm p) (msgQubitPerm q) =
          CStarMatrix.ofMatrix
            (Matrix.single (p.1.1, p.2.1) (q.1.1, q.2.1) (1 : ℂ) ⊗ₖ
              Matrix.single (p.1.2, p.2.2) (q.1.2, q.2.2) (1 : ℂ)) := by
        rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
        rfl
      have hptSingle (a b c d : Fin 2) :
          QuantumChannel.partialTraceRight (Fin 2) (Fin 2)
              (CStarMatrix.ofMatrix (Matrix.single (a, c) (b, d) (1 : ℂ))) =
            (if c = d then (1 : ℂ) else 0) • CStarMatrix.stdBasis a b := by
        rw [show Matrix.single (a, c) (b, d) (1 : ℂ) =
            Matrix.single a b (1 : ℂ) ⊗ₖ Matrix.single c d (1 : ℂ) by
          rw [Matrix.single_kronecker_single, mul_one]]
        rw [QuantumChannel.partialTraceRight_apply,
          CStarMatrix.partialTraceRightCP_ofMatrix_kronecker]
        have htrSingle : (Matrix.single c d (1 : ℂ)).trace = if c = d then 1 else 0 := by
          rw [Matrix.trace, Fin.sum_univ_two]
          fin_cases c <;> fin_cases d <;> simp
        ext i j
        simp only [CStarMatrix.ofMatrix_apply, Matrix.smul_apply, smul_eq_mul, htrSingle,
          Matrix.single_apply, CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply]
      rw [hm, QuantumChannel.kronecker_ofMatrix_kronecker, hptSingle, hptSingle]
      change kron ((if p.2.1 = q.2.1 then (1 : ℂ) else 0) • CStarMatrix.stdBasis p.1.1 q.1.1)
          ((if p.2.2 = q.2.2 then (1 : ℂ) else 0) • CStarMatrix.stdBasis p.1.2 q.1.2) = _
      rw [kron_smul_left, kron_smul_right, smul_smul]
      have hkronStd :
          kron (CStarMatrix.stdBasis p.1.1 q.1.1) (CStarMatrix.stdBasis p.1.2 q.1.2) =
            CStarMatrix.stdBasis (p.1.1, p.1.2) (q.1.1, q.1.2) := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        change (if p.1.1 = i₁ ∧ q.1.1 = j₁ then (1 : ℂ) else 0) *
            (if p.1.2 = i₂ ∧ q.1.2 = j₂ then (1 : ℂ) else 0) =
          if (p.1.1, p.1.2) = (i₁, i₂) ∧ (q.1.1, q.1.2) = (j₁, j₂) then (1 : ℂ) else 0
        have hiff : ((p.1.1, p.1.2) = (i₁, i₂) ∧ (q.1.1, q.1.2) = (j₁, j₂)) ↔
            ((p.1.1 = i₁ ∧ q.1.1 = j₁) ∧ (p.1.2 = i₂ ∧ q.1.2 = j₂)) := by
          simp only [Prod.ext_iff]
          tauto
        by_cases hL : (p.1.1, p.1.2) = (i₁, i₂) ∧ (q.1.1, q.1.2) = (j₁, j₂)
        · have hR := hiff.mp hL
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hL h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hR.1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hR.2 h), mul_one]
        · have hR : ¬ ((p.1.1 = i₁ ∧ q.1.1 = j₁) ∧ (p.1.2 = i₂ ∧ q.1.2 = j₂)) :=
            fun h ↦ hL (hiff.mpr h)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hL)]
          by_cases h1 : p.1.1 = i₁ ∧ q.1.1 = j₁
          · have h2 : ¬ (p.1.2 = i₂ ∧ q.1.2 = j₂) := fun h ↦ hR ⟨h1, h⟩
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
      rw [hkronStd]
      by_cases h1 : p.2.1 = q.2.1 <;> by_cases h2 : p.2.2 = q.2.2 <;> simp [h1, h2]
    rw [hsplit, map_sum]
    simp_rw [map_sum, map_smul, hbasis]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      CStarMatrix.stdBasis_apply]
    have hsumPair :
        ∀ f : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) → ℂ,
          (∑ x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), f x) =
            ∑ x₁ : Fin 2 × Fin 2, ∑ x₂ : Fin 2 × Fin 2, f (x₁, x₂) :=
      fun f ↦ Fintype.sum_prod_type f
    rw [hsumPair]
    simp_rw [hsumPair, kron_apply]
    rw [Finset.sum_eq_single (a, b)]
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (a', b')]
      · trans ∑ p₂ : Fin 2 × Fin 2, eprState (a, b) (a', b') * eprState p₂ p₂
        · refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
          rw [Finset.sum_eq_single p₂]
          · simp
          · intro q₂ _ hne
            have hnot : ¬ (p₂.1 = q₂.1 ∧ p₂.2 = q₂.2) := fun ⟨h1, h2⟩ ↦
              hne (Prod.ext h1 h2).symm
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul, mul_zero]
          · intro hp₂; exact absurd (Finset.mem_univ p₂) hp₂
        · rw [← Finset.mul_sum,
            show ∑ p₂ : Fin 2 × Fin 2, eprState p₂ p₂ = CStarMatrix.trace eprState from rfl,
            isDensityMatrix_eprState.trace_eq_one, mul_one]
      · intro q₁ _ hq₁
        refine Finset.sum_eq_zero fun p₂ _ ↦ Finset.sum_eq_zero fun q₂ _ ↦ ?_
        have hnot : ¬ (((a, b).1, (a, b).2) = (a, b) ∧ (q₁.1, q₁.2) = (a', b')) := fun ⟨_, h⟩ ↦
          hq₁ (by simpa [Prod.ext_iff] using h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero, mul_zero]
      · intro hq₁; exact absurd (Finset.mem_univ (a', b')) hq₁
    · intro p₁ _ hp₁
      refine Finset.sum_eq_zero fun p₂ _ ↦ Finset.sum_eq_zero fun q₁ _ ↦
        Finset.sum_eq_zero fun q₂ _ ↦ ?_
      have hnot : ¬ ((p₁.1, p₁.2) = (a, b) ∧ (q₁.1, q₁.2) = (a', b')) := fun ⟨h, _⟩ ↦
        hp₁ (by simpa [Prod.ext_iff] using h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero, mul_zero]
    · intro hp₁; exact absurd (Finset.mem_univ (a, b)) hp₁
  rw [StateLOSR.apply_def, Fin.sum_univ_one]
  change ((1 : ℝ) : ℂ) • (traceOutSecond.kronecker traceOutSecond) msgOptFlatState = eprState
  rw [Complex.ofReal_one, one_smul, hcomp, QuantumChannel.comp_apply, hreidx, hpt]

/-- Alice's optimal CHSH POVM lifted to act on qubit 1 of `Fin 4` (`(chshOptAlice x a) ⊗ 1`,
reindexed along `finProdFinEquiv`). -/
@[expose] noncomputable def chshOnTwoQubitsAlice (x : Fin 2) : QuantumObservable (Fin 4) (Fin 2) :=
  reindexObservable finProdFinEquiv
    (QuantumObservable.mk (fun a ↦ kron (chshOptAlice x a) (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))
      (fun a ↦ kron_nonneg ((chshOptAlice x).nonneg a) zero_le_one)
      (by rw [← kron_sum_left, (chshOptAlice x).sum_eq_one, kron_one_one]))

/-- Effect evaluation for `chshOnTwoQubitsAlice`. -/
@[simp] theorem chshOnTwoQubitsAlice_apply (x a : Fin 2) :
    chshOnTwoQubitsAlice x a =
      reindexCStar finProdFinEquiv (kron (chshOptAlice x a) (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) :=
  by simp [chshOnTwoQubitsAlice]

/-- Bob's optimal CHSH POVM lifted to act on qubit 2 of `Fin 4` (`(chshOptBob y b) ⊗ 1`,
reindexed along `finProdFinEquiv`). -/
@[expose] noncomputable def chshOnTwoQubitsBob (y : Fin 2) : QuantumObservable (Fin 4) (Fin 2) :=
  reindexObservable finProdFinEquiv
    (QuantumObservable.mk (fun b ↦ kron (chshOptBob y b) (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))
      (fun b ↦ kron_nonneg ((chshOptBob y).nonneg b) zero_le_one)
      (by rw [← kron_sum_left, (chshOptBob y).sum_eq_one, kron_one_one]))

/-- Effect evaluation for `chshOnTwoQubitsBob`. -/
@[simp] theorem chshOnTwoQubitsBob_apply (y b : Fin 2) :
    chshOnTwoQubitsBob y b =
      reindexCStar finProdFinEquiv (kron (chshOptBob y b) (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) :=
  by simp [chshOnTwoQubitsBob]

/-- `eprState` violates `chshGame` (realizing `tsirelsonBox`). -/
theorem eprState_violates_chsh : StateViolatesGame chshGame eprState := by
  refine ⟨isDensityMatrix_eprState, chshOptAlice, chshOptBob, ?_⟩
  rw [violatesGame_iff, chsh_opt_score_epr, chsh_classicalBound]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Measuring `chshOnTwoQubitsAlice` and `chshOnTwoQubitsBob` directly on `msgOptFlatState`
produces the exact `tsirelsonBox` correlation and witnesses `StateViolatesGame chshGame
msgOptFlatState`. -/
theorem msgOptFlatState_realizes_tsirelsonBox :
    quantumCorrelation msgOptFlatState isDensityMatrix_msgOptFlatState
        chshOnTwoQubitsAlice chshOnTwoQubitsBob = tsirelsonBox ∧
      StateViolatesGame chshGame msgOptFlatState := by
  have hcorr :
      quantumCorrelation msgOptFlatState isDensityMatrix_msgOptFlatState
          chshOnTwoQubitsAlice chshOnTwoQubitsBob = tsirelsonBox := by
    ext x y a b
    rw [quantumCorrelation_prob, tsirelsonBox_def, quantumCorrelation_prob]
    congr 1
    have hflat_op :
        kron (chshOnTwoQubitsAlice x a) (chshOnTwoQubitsBob y b) =
          msgFlattenState (kron (kron (chshOptAlice x a) (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))
            (kron (chshOptBob y b) (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [chshOnTwoQubitsAlice, chshOnTwoQubitsBob, reindexObservable_apply]
      rfl
    have hperm_op :
        kron (kron (chshOptAlice x a) (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))
            (kron (chshOptBob y b) (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) =
          msgPermuteState
            (kron (kron (chshOptAlice x a) (chshOptBob y b)) (1 : CStarMatrix (Fin 2 × Fin 2)
              (Fin 2 × Fin 2) ℂ)) := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a'₁, a'₂⟩, ⟨b'₁, b'₂⟩⟩
      change _ = (kron (kron (chshOptAlice x a) (chshOptBob y b))
          (1 : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
          ((a₁, b₁), (a₂, b₂)) ((a'₁, b'₁), (a'₂, b'₂))
      simp only [kron_apply, CStarMatrix.one_apply, Prod.ext_iff]
      by_cases h₂ : a₂ = a'₂ <;> by_cases h₄ : b₂ = b'₂ <;> simp [h₂, h₄]
    have htr_flat : ∀ Z : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
        ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ,
        CStarMatrix.trace (msgFlattenState Z) = CStarMatrix.trace Z := fun Z ↦ by
      let eqv := Equiv.prodCongr (finProdFinEquiv (m := 2) (n := 2))
        (finProdFinEquiv (m := 2) (n := 2))
      change ∑ i : Fin 4 × Fin 4, Z (eqv.symm i) (eqv.symm i) = _
      exact Equiv.sum_comp eqv.symm (fun j ↦ Z j j)
    have htr_perm : ∀ Z : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
        ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ,
        CStarMatrix.trace (msgPermuteState Z) = CStarMatrix.trace Z := fun Z ↦ by
      change ∑ i : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        Z (msgQubitPerm.symm i) (msgQubitPerm.symm i) = _
      exact Equiv.sum_comp msgQubitPerm.symm (fun j ↦ Z j j)
    rw [msgOptFlatState_def, hflat_op, ← map_mul, htr_flat, msgOptState_def, hperm_op, ← map_mul,
      htr_perm, kron_mul_kron, mul_one, trace_kron, isDensityMatrix_eprState.trace_eq_one, mul_one]
  refine ⟨hcorr, isDensityMatrix_msgOptFlatState, chshOnTwoQubitsAlice, chshOnTwoQubitsBob, ?_⟩
  rw [violatesGame_iff, hcorr, gameScore_tsirelsonBox, chsh_classicalBound]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- **State-level vs. box-level (DI-LOSR) separation**:
1. `msgOptFlatState` generates `msgOptCorrelation` and violates `msgGame`.
2. Under state-level LOSR, `msgOptFlatState` converts to `eprState` (`StateViolatesGame chshGame`),
   and with fresh measurements directly realizes `tsirelsonBox` (`StateViolatesGame chshGame
   msgOptFlatState`).
3. In contrast, under box-level DI-LOSR, no wiring converts `msgOptCorrelation` into
   `tsirelsonBox`. -/
theorem msgOptFlatState_separates_state_and_di_losr :
    (quantumCorrelation msgOptFlatState isDensityMatrix_msgOptFlatState
        msgAlicePOVM4 msgBobPOVM4 = msgOptCorrelation ∧
      StateViolatesGame msgGame msgOptFlatState) ∧
    (IsLOSRStateConvertible msgOptFlatState eprState ∧
      StateViolatesGame chshGame eprState ∧
      StateViolatesGame chshGame msgOptFlatState) ∧
    ¬ ∃ Λ : DILOSRWiring (Fin 6) (Fin 9) (Fin 3 → Bool) Bool (Fin 2) (Fin 2) (Fin 2) (Fin 2),
      Λ.apply msgOptCorrelation = tsirelsonBox :=
  ⟨msgOptFlatState_violates_msg,
    ⟨isLOSRStateConvertible_msgOptFlatState_epr, eprState_violates_chsh,
      msgOptFlatState_realizes_tsirelsonBox.2⟩,
    not_exists_diLosr_msg_to_tsirelson⟩

end StateVsDILOSRSeparation

end Papers.arxiv_2505_13537

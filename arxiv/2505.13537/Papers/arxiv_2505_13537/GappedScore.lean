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

public import Papers.arxiv_2505_13537.Convincingness
public import Papers.arxiv_2505_13537.MsgGame
public import Papers.arxiv_2505_13537.TwoChshOptGame

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gapped Expressions, Significance Crossings, Gapped Score, and Polynomial Comparisons

Formalization of Sections V.A, V.B, V.C, and VI.A (Tables 1, 2, and 3; Observations 1–4) of
`arXiv:2505.13537v1` under standard Lean axioms.

## Main declarations

1. **4-qubit depolarizing Bernstein polynomials and gapped expressions (`Sec. V.A`, Table 1 & 3)**:
   `fourQubitBernsteinPoly`, `depolarizingGapPoly`, exact algebraic equivalence
   `fourQubitBernsteinPoly_sub_eq_depolarizingGapPoly`, even degree-8 squared expansion
   `sq_depolarizingGapPoly`, general 4-qubit depolarizing score splitting theorems
   (`trace_permute4Qubit_depolarized_eq`, `trace_msgPermuteState_depolarized_eq`), and exact
   closed forms `chshGap`, `twoChshGap`, `msgGap`, `twoChshOptGap`, plus the zero-gap
   degenerate configuration lemma (`fourQubitBernsteinPoly_sub_self_eq_zero`, `η' = 0.83, 0.84`).
2. **Significance crossings and quadratic gapped score (Definitions V.40–V.41, Table 2,
   Observation 2)**:
   `sigCrossingSet`, `sigCrossing`, lower-semicontinuity attainment
   `convincingness_at_sigCrossing_le`, `gappedScore`, closed forms for CHSH (`2 * s`),
   2-CHSH (`(1 + 4√2 / 9) * s`), and MSG (`(81 / 64) * s`), strict ranking
   `κ_MSG < κ_2CHSH < κ_CHSH`, explicit `N_res = 1000` and `10000` numerical bounds (`α = 1 / 20`),
   and unequal-resource significance-crossing inversion
   (`exists_sigCrossing_lt_of_unequal_resources`).
3. **Fine-grained polynomial comparison (`Sec. V.C`)**:
   general unique-crossing theorem `exists_unique_root_depolarizingDiffPoly` for
   `a * η ^ 2 + b * η ^ 4 - c` and explicit `2-CHSH` vs `2-CHSH-OPT (η' = 1)` comparison
   `twoChshOpt1Diff` with unique root `η₀ ∈ (0.90, 0.91)`.

## Source correspondence

- `main.tex` (`arXiv:2505.13537v1`, Secs. V.A–V.C, VI.A, App. A):
  - Gapped expressions & 4-qubit theorem (Theorem V.5, lines 851–962), Table 1 (lines 912–961),
    Table 3 (lines 1337–1380).
  - Significance Crossing (Definition V.40, lines 965–967) and Quadratic Noisy Gapped Ratio Scoring
    (Definition V.41, lines 975–981).
  - Polynomial Comparisons (Sec. V.C, lines 998–1024).
  - Observations 1–2 (lines 1035–1077) and Table 2 (lines 1089–1123).

## Formalization notes

See `Papers/arxiv_2505_13537/Errata.lean` and `README.md#formalization-notes` for the `main.tex:899`
display vs. Tables 1 and 3 and for the MSG Table 2 constant `-1.389` / `κ_MSG` discrepancy
(`43.26` vs. `422.48`).
-/

public section

namespace Papers.arxiv_2505_13537

open Filter MeasureTheory ProbabilityTheory Set
open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder ProbabilityTheory Topology
  unitInterval
open QuantumInformation

/-! ### Section V.A: 4-Qubit Bernstein Polynomials and Gapped Expressions -/

section GappedExpressions

/-- Four-qubit depolarizing Bernstein polynomial
`η ^ 4 * k_ideal + η ^ 2 * (1 - η ^ 2) * k_part + (1 - η ^ 2) ^ 2 * k_mixed`. -/
def fourQubitBernsteinPoly (k_ideal k_part k_mixed η : ℝ) : ℝ :=
  η ^ 4 * k_ideal + η ^ 2 * (1 - η ^ 2) * k_part + (1 - η ^ 2) ^ 2 * k_mixed

/-- Definitional unfolding of `fourQubitBernsteinPoly`. -/
theorem fourQubitBernsteinPoly_def (k_ideal k_part k_mixed η : ℝ) :
    fourQubitBernsteinPoly k_ideal k_part k_mixed η =
      η ^ 4 * k_ideal + η ^ 2 * (1 - η ^ 2) * k_part + (1 - η ^ 2) ^ 2 * k_mixed := by rfl

/-- Expanded even quartic gap polynomial `c₁ * η ^ 2 + c₂ * η ^ 4 + d - ωc`. -/
@[expose] def depolarizingGapPoly (c₁ c₂ d ωc η : ℝ) : ℝ :=
  c₁ * η ^ 2 + c₂ * η ^ 4 + d - ωc

/-- Definitional unfolding of `depolarizingGapPoly`. -/
theorem depolarizingGapPoly_def (c₁ c₂ d ωc η : ℝ) :
    depolarizingGapPoly c₁ c₂ d ωc η = c₁ * η ^ 2 + c₂ * η ^ 4 + d - ωc := by rfl

/-- Exact algebraic equivalence between the 4-qubit depolarizing Bernstein gap and
`depolarizingGapPoly` with `c₁ = k_part - 2 * k_mixed`, `c₂ = k_ideal - k_part + k_mixed`,
and `d = k_mixed`. -/
theorem fourQubitBernsteinPoly_sub_eq_depolarizingGapPoly
    (k_ideal k_part k_mixed ωc η : ℝ) :
    fourQubitBernsteinPoly k_ideal k_part k_mixed η - ωc =
      depolarizingGapPoly (k_part - 2 * k_mixed) (k_ideal - k_part + k_mixed) k_mixed ωc η := by
  simp only [fourQubitBernsteinPoly_def, depolarizingGapPoly_def]
  ring

/-- Squared depolarizing gap expansion as an even degree-8 polynomial. -/
theorem sq_depolarizingGapPoly (c₁ c₂ d ωc η : ℝ) :
    (depolarizingGapPoly c₁ c₂ d ωc η) ^ 2 =
      (d - ωc) ^ 2 +
        (2 * (d - ωc) * c₁) * η ^ 2 +
        (c₁ ^ 2 + 2 * (d - ωc) * c₂) * η ^ 4 +
        (2 * c₁ * c₂) * η ^ 6 +
        c₂ ^ 2 * η ^ 8 := by
  simp only [depolarizingGapPoly_def]
  ring

/-- General 4-qubit depolarizing trace splitting under `permute4Qubit`: the trace expectation of
any operator `O` on `permute4Qubit (depolarizing4Qubit η h0 h1 (kron eprState eprState))` equals
`fourQubitBernsteinPoly k_ideal k_part k_mixed η`. -/
theorem trace_permute4Qubit_depolarized_eq {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (O : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) :
    let ρ_ideal := permute4Qubit (kron eprState eprState)
    let ρ_p1 := permute4Qubit (kron eprState (maximallyMixed (Fin 2 × Fin 2)))
    let ρ_p2 := permute4Qubit (kron (maximallyMixed (Fin 2 × Fin 2)) eprState)
    let ρ_mix := permute4Qubit
      (kron (maximallyMixed (Fin 2 × Fin 2)) (maximallyMixed (Fin 2 × Fin 2)))
    (CStarMatrix.trace
      (permute4Qubit (depolarizing4Qubit η h0 h1 (kron eprState eprState)) * O)).re =
      fourQubitBernsteinPoly
        (CStarMatrix.trace (ρ_ideal * O)).re
        ((CStarMatrix.trace (ρ_p1 * O)).re + (CStarMatrix.trace (ρ_p2 * O)).re)
        (CStarMatrix.trace (ρ_mix * O)).re η := by
  intro ρ_ideal ρ_p1 ρ_p2 ρ_mix
  have h4 := depolarizing4Qubit_kron h0 h1
    isDensityMatrix_eprState.trace_eq_one isDensityMatrix_eprState.trace_eq_one
  have hlin : permute4Qubit (depolarizing4Qubit η h0 h1 (kron eprState eprState)) =
      ((η ^ 4 : ℝ) : ℂ) • ρ_ideal +
        ((η ^ 2 * (1 - η ^ 2) : ℝ) : ℂ) • ρ_p1 +
        ((η ^ 2 * (1 - η ^ 2) : ℝ) : ℂ) • ρ_p2 +
        (((1 - η ^ 2) ^ 2 : ℝ) : ℂ) • ρ_mix := by
    ext i j
    have hij := congrArg (fun M : CStarMatrix _ _ ℂ ↦
      M (eprToAliceBobEquiv.symm i) (eprToAliceBobEquiv.symm j)) h4
    simpa only [permute4Qubit_def, reindexCStar_apply, ρ_ideal, ρ_p1, ρ_p2, ρ_mix,
      CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul, Complex.ofReal_pow] using hij
  rw [hlin, CStarMatrix.add_mul, CStarMatrix.add_mul, CStarMatrix.add_mul,
    CStarMatrix.trace_add, CStarMatrix.trace_add, CStarMatrix.trace_add,
    CStarMatrix.smul_mul, CStarMatrix.smul_mul, CStarMatrix.smul_mul, CStarMatrix.smul_mul,
    CStarMatrix.trace_smul, CStarMatrix.trace_smul, CStarMatrix.trace_smul,
    CStarMatrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Complex.add_re, Complex.add_re, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    fourQubitBernsteinPoly_def]
  ring

/-- General 4-qubit depolarizing trace splitting for `msgDepolarizedState`. -/
theorem trace_msgPermuteState_depolarized_eq {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (O : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) :
    let ρ_ideal := msgPermuteState (kron eprState eprState)
    let ρ_p1 := msgPermuteState (kron eprState (maximallyMixed (Fin 2 × Fin 2)))
    let ρ_p2 := msgPermuteState (kron (maximallyMixed (Fin 2 × Fin 2)) eprState)
    let ρ_mix := msgPermuteState
      (kron (maximallyMixed (Fin 2 × Fin 2)) (maximallyMixed (Fin 2 × Fin 2)))
    (CStarMatrix.trace (msgDepolarizedState η h0 h1 * O)).re =
      fourQubitBernsteinPoly
        (CStarMatrix.trace (ρ_ideal * O)).re
        ((CStarMatrix.trace (ρ_p1 * O)).re + (CStarMatrix.trace (ρ_p2 * O)).re)
        (CStarMatrix.trace (ρ_mix * O)).re η := by
  have heq : msgQubitPerm = eprToAliceBobEquiv := by
    ext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ <;> rfl
  have hperm : ∀ X : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ,
      msgPermuteState X = permute4Qubit X := fun X ↦ by
    ext i j
    change X (msgQubitPerm.symm i) (msgQubitPerm.symm j) =
      X (eprToAliceBobEquiv.symm i) (eprToAliceBobEquiv.symm j)
    rw [heq]
  simp only [msgDepolarizedState_def, hperm]
  exact trace_permute4Qubit_depolarized_eq h0 h1 O

/-- A 4-qubit Bernstein polynomial with `k_ideal = c`, `k_part = 2 * c`, and `k_mixed = c` has
identically zero gap `fourQubitBernsteinPoly c (2 * c) c η - c = 0` for every visibility `η`. -/
theorem fourQubitBernsteinPoly_sub_self_eq_zero (c η : ℝ) :
    fourQubitBernsteinPoly c (2 * c) c η - c = 0 := by
  rw [fourQubitBernsteinPoly_sub_eq_depolarizingGapPoly, depolarizingGapPoly_def]
  ring

/-- Depolarizing gapped expression `Δ_CHSH(η) = (√2 / 4) η² + 1 / 2 - 3 / 4` for `chshGame`. -/
@[expose] noncomputable def chshGap (η : ℝ) : ℝ :=
  depolarizingGapPoly (Real.sqrt 2 / 4) 0 (1 / 2) (3 / 4) η

/-- Definitional unfolding of `chshGap`. -/
theorem chshGap_def (η : ℝ) :
    chshGap η = (Real.sqrt 2 / 4) * η ^ 2 + 1 / 2 - 3 / 4 := by
  simp only [chshGap, depolarizingGapPoly_def, zero_mul, add_zero]

/-- Exact equality between `chshGap η` and the actual CHSH depolarized score minus
`classicalBound chshGame`. -/
theorem chshGap_eq_sub {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    let ρ := depolarizing2Qubit η h0 h1 eprState
    gameScore chshGame
        (quantumCorrelation ρ
          ((depolarizing2Qubit η h0 h1).map_isDensityMatrix isDensityMatrix_eprState)
          chshOptAlice chshOptBob) -
        classicalBound chshGame =
      chshGap η := by
  intro ρ
  rw [chsh_depolarized_score h0 h1, chsh_classicalBound, chshGap_def]

/-- Depolarizing gapped expression `Δ_{2-CHSH}(η) = (√2 / 4) η² + (1 / 8) η⁴ + 1 / 4 - 5 / 8`
for `twoChshGame`. -/
@[expose] noncomputable def twoChshGap (η : ℝ) : ℝ :=
  depolarizingGapPoly (Real.sqrt 2 / 4) (1 / 8) (1 / 4) (5 / 8) η

/-- Definitional unfolding of `twoChshGap`. -/
theorem twoChshGap_def (η : ℝ) :
    twoChshGap η = (Real.sqrt 2 / 4) * η ^ 2 + (1 / 8) * η ^ 4 + 1 / 4 - 5 / 8 := by rfl

/-- Exact equality between `twoChshGap η` and the 2-CHSH depolarized score minus
`classicalBound twoChshGame`. -/
theorem twoChshGap_eq_sub {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    gameScore twoChshGame
        (quantumCorrelation (twoChshDepolarizedState η h0 h1)
          (isDensityMatrix_twoChshDepolarizedState h0 h1) twoChshOptAlice twoChshOptBob) -
        classicalBound twoChshGame =
      twoChshGap η := by
  rw [twoChsh_depolarized_score_poly h0 h1, twoChsh_classicalBound, twoChshGap_def]
  ring

/-- Depolarizing gapped expression `Δ_MSG(η) = (2 / 9) η² + (5 / 18) η⁴ + 1 / 2 - 17 / 18` for
`msgGame`. -/
@[expose] noncomputable def msgGap (η : ℝ) : ℝ :=
  depolarizingGapPoly (2 / 9) (5 / 18) (1 / 2) (17 / 18) η

/-- Definitional unfolding of `msgGap`. -/
theorem msgGap_def (η : ℝ) :
    msgGap η = (2 / 9) * η ^ 2 + (5 / 18) * η ^ 4 + 1 / 2 - 17 / 18 := by rfl

/-- Exact equality between `msgGap η` and the MSG depolarized score minus
`classicalBound msgGame`. -/
theorem msgGap_eq_sub {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    gameScore msgGame
        (bipartiteQuantumCorrelation (msgDepolarizedState η h0 h1)
          (isDensityMatrix_msgDepolarizedState h0 h1) msgAlicePOVM msgBobPOVM) -
        classicalBound msgGame =
      msgGap η := by
  rw [msg_depolarized_score_expanded h0 h1, msg_classicalBound, msgGap_def]
  ring

/-- Gapped expression `Δ_{2-CHSH-OPT}(B, η)` for an arbitrary `16 × 16` Bell matrix `B`
under the 4-qubit depolarizing channel. -/
noncomputable def twoChshOptGap (B : Matrix (Fin 16) (Fin 16) ℝ) (η : ℝ) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) : ℝ :=
  twoChshOptScore (permute4Qubit (depolarizing4Qubit η h0 h1 (kron eprState eprState))) B -
    twoChshOptLocalBound B

/-- Definitional unfolding of `twoChshOptGap`. -/
theorem twoChshOptGap_def (B : Matrix (Fin 16) (Fin 16) ℝ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    twoChshOptGap B η h0 h1 =
      twoChshOptScore (permute4Qubit (depolarizing4Qubit η h0 h1 (kron eprState eprState))) B -
        twoChshOptLocalBound B := by rfl

/-- Explicit `depolarizingGapPoly` decomposition of `twoChshOptGap B η`. -/
theorem twoChshOptGap_eq_depolarizingGapPoly (B : Matrix (Fin 16) (Fin 16) ℝ) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    let O := twoChshOptBellOp B
    let ρ_ideal := permute4Qubit (kron eprState eprState)
    let ρ_p1 := permute4Qubit (kron eprState (maximallyMixed (Fin 2 × Fin 2)))
    let ρ_p2 := permute4Qubit (kron (maximallyMixed (Fin 2 × Fin 2)) eprState)
    let ρ_mix := permute4Qubit
      (kron (maximallyMixed (Fin 2 × Fin 2)) (maximallyMixed (Fin 2 × Fin 2)))
    let k_ideal := (1 / 16 : ℝ) * (CStarMatrix.trace (ρ_ideal * O)).re
    let k_part := (1 / 16 : ℝ) *
      ((CStarMatrix.trace (ρ_p1 * O)).re + (CStarMatrix.trace (ρ_p2 * O)).re)
    let k_mixed := (1 / 16 : ℝ) * (CStarMatrix.trace (ρ_mix * O)).re
    twoChshOptGap B η h0 h1 =
      depolarizingGapPoly (k_part - 2 * k_mixed) (k_ideal - k_part + k_mixed) k_mixed
        (twoChshOptLocalBound B) η := by
  intro O ρ_ideal ρ_p1 ρ_p2 ρ_mix k_ideal k_part k_mixed
  rw [twoChshOptGap_def, twoChshOptScore_depolarized_eq h0 h1 B,
    ← fourQubitBernsteinPoly_def, fourQubitBernsteinPoly_sub_eq_depolarizingGapPoly]

end GappedExpressions

/-! ### Section V.B: Significance Crossings, Gapped Score, and Table 2 -/

section SignificanceCrossingAndGappedScore

/-- Set of visibilities `η ∈ [0, 1]` at which `convincingness n ωc (ωfn η) ≤ α`. -/
@[expose] def sigCrossingSet (n : ℕ) (ωc : unitInterval) (ωfn : unitInterval → unitInterval)
    (α : ℝ) : Set ℝ :=
  { x : ℝ | ∃ η : unitInterval, (η : ℝ) = x ∧ convincingness n ωc (ωfn η) ≤ α }

/-- Definitional unfolding of `sigCrossingSet`. -/
theorem sigCrossingSet_def (n : ℕ) (ωc : unitInterval) (ωfn : unitInterval → unitInterval)
    (α : ℝ) :
    sigCrossingSet n ωc ωfn α =
      { x : ℝ | ∃ η : unitInterval, (η : ℝ) = x ∧ convincingness n ωc (ωfn η) ≤ α } := by rfl

/-- Significance crossing `η†_G = inf { η ∈ [0, 1] | C_G(η) ≤ α }`. -/
noncomputable def sigCrossing (n : ℕ) (ωc : unitInterval)
    (ωfn : unitInterval → unitInterval) (α : ℝ) : ℝ :=
  sInf (sigCrossingSet n ωc ωfn α)

/-- Definitional unfolding of `sigCrossing`. -/
theorem sigCrossing_def (n : ℕ) (ωc : unitInterval) (ωfn : unitInterval → unitInterval)
    (α : ℝ) :
    sigCrossing n ωc ωfn α = sInf (sigCrossingSet n ωc ωfn α) := by rfl

/-- `sigCrossingSet` is contained in `[0, 1]`. -/
theorem sigCrossingSet_subset_Icc (n : ℕ) (ωc : unitInterval)
    (ωfn : unitInterval → unitInterval) (α : ℝ) :
    sigCrossingSet n ωc ωfn α ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro x ⟨η, rfl, _⟩
  exact η.2

/-- Every significance crossing of a nonempty crossing set satisfies
`0 ≤ sigCrossing n ωc ωfn α ≤ 1`. -/
theorem sigCrossing_mem_Icc {n : ℕ} {ωc : unitInterval} {ωfn : unitInterval → unitInterval}
    {α : ℝ} (hne : (sigCrossingSet n ωc ωfn α).Nonempty) :
    sigCrossing n ωc ωfn α ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sigCrossing_def]
  refine ⟨le_csInf hne (fun x hx ↦ (sigCrossingSet_subset_Icc n ωc ωfn α hx).1), ?_⟩
  obtain ⟨x, hx⟩ := hne
  exact (csInf_le ⟨0, fun y hy ↦ (sigCrossingSet_subset_Icc n ωc ωfn α hy).1⟩ hx).trans
    (sigCrossingSet_subset_Icc n ωc ωfn α hx).2

/-- Lower bound `0 ≤ sigCrossing n ωc ωfn α` when the crossing set is nonempty. -/
theorem sigCrossing_nonneg {n : ℕ} {ωc : unitInterval} {ωfn : unitInterval → unitInterval}
    {α : ℝ} (hne : (sigCrossingSet n ωc ωfn α).Nonempty) :
    0 ≤ sigCrossing n ωc ωfn α :=
  (sigCrossing_mem_Icc hne).1

/-- Upper bound `sigCrossing n ωc ωfn α ≤ 1` when the crossing set is nonempty. -/
theorem sigCrossing_le_one {n : ℕ} {ωc : unitInterval} {ωfn : unitInterval → unitInterval}
    {α : ℝ} (hne : (sigCrossingSet n ωc ωfn α).Nonempty) :
    sigCrossing n ωc ωfn α ≤ 1 :=
  (sigCrossing_mem_Icc hne).2

/-- `sigCrossing` is antitone in the threshold `α` whenever the stricter crossing set is
nonempty. -/
theorem sigCrossing_antitone_alpha (n : ℕ) (ωc : unitInterval)
    (ωfn : unitInterval → unitInterval) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (hne : (sigCrossingSet n ωc ωfn α₁).Nonempty) :
    sigCrossing n ωc ωfn α₂ ≤ sigCrossing n ωc ωfn α₁ := by
  refine csInf_le_csInf ⟨0, fun y hy ↦ (sigCrossingSet_subset_Icc n ωc ωfn α₂ hy).1⟩ hne ?_
  rintro x ⟨η, rfl, hconv⟩
  exact ⟨η, rfl, hconv.trans hα⟩

/-- Upper semicontinuity step for `roundHalfUp`: values near `x₀` cannot round strictly above
`roundHalfUp x₀`. -/
theorem roundHalfUp_le_of_lt {x x₀ : ℝ} (hx : x + 1 / 2 < (roundHalfUp x₀ : ℝ) + 1) :
    roundHalfUp x ≤ roundHalfUp x₀ := by
  rw [roundHalfUp_def]
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (Nat.succ_ne_zero _)).2 (by push_cast; exact hx))

/-- **Attainment of the significance crossing**: because `ωv ↦ convincingness n ωc ωv` is lower
semicontinuous on `unitInterval`, whenever `ωfn` is continuous and `sigCrossingSet` is nonempty,
the infimum `sigCrossing` already attains `convincingness ≤ α`. -/
theorem convincingness_at_sigCrossing_le {n : ℕ} {ωc : unitInterval}
    {ωfn : unitInterval → unitInterval} (hcont : Continuous ωfn) {α : ℝ}
    (hne : (sigCrossingSet n ωc ωfn α).Nonempty) :
    convincingness n ωc (ωfn ⟨sigCrossing n ωc ωfn α, sigCrossing_mem_Icc hne⟩) ≤
      α := by
  let η₀ : unitInterval := ⟨sigCrossing n ωc ωfn α, sigCrossing_mem_Icc hne⟩
  let k₀ : ℕ := roundHalfUp ((n : ℝ) * (ωfn η₀ : ℝ))
  have hk₀_lt : (n : ℝ) * (ωfn η₀ : ℝ) + 1 / 2 < (k₀ : ℝ) + 1 := by
    simp only [k₀, roundHalfUp_def]
    exact Nat.lt_floor_add_one _
  have hcont_f : Continuous (fun η : unitInterval ↦ (n : ℝ) * (ωfn η : ℝ) + 1 / 2) :=
    ((continuous_const.mul (continuous_subtype_val.comp hcont)).add continuous_const)
  have hε : 0 < (k₀ : ℝ) + 1 - ((n : ℝ) * (ωfn η₀ : ℝ) + 1 / 2) := sub_pos.mpr hk₀_lt
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hcont_f.continuousAt (x := η₀)) _ hε
  obtain ⟨x, hx_mem, hx_lt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sigCrossing n ωc ωfn α) hδ_pos)
  rcases hx_mem with ⟨η, rfl, hconv_η⟩
  have hle_inf : sigCrossing n ωc ωfn α ≤ (η : ℝ) :=
    csInf_le ⟨0, fun y hy ↦ (sigCrossingSet_subset_Icc n ωc ωfn α hy).1⟩
      ⟨η, rfl, hconv_η⟩
  have hdist : dist η η₀ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hf_lt : (n : ℝ) * (ωfn η : ℝ) + 1 / 2 < (k₀ : ℝ) + 1 := by
    have h1 := hδ hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hk_le : roundHalfUp ((n : ℝ) * (ωfn η : ℝ)) ≤ k₀ := roundHalfUp_le_of_lt hf_lt
  have hconv_le : convincingness n ωc (ωfn η₀) ≤ convincingness n ωc (ωfn η) := by
    simp only [convincingness_def]
    exact measureReal_mono (Set.Ici_subset_Ici.mpr hk_le)
  exact hconv_le.trans hconv_η

/-- **Quadratic noisy gapped ratio score**:
`κ_G = ((c₁ + c₂) / |d - ωc|) ^ 2 * (N_res / (-Real.log α))`. -/
noncomputable def gappedScore (c₁ c₂ d ωc N_res α : ℝ) : ℝ :=
  ((c₁ + c₂) / |d - ωc|) ^ 2 * (N_res / (-Real.log α))

/-- Definitional unfolding of `gappedScore`. -/
theorem gappedScore_def (c₁ c₂ d ωc N_res α : ℝ) :
    gappedScore c₁ c₂ d ωc N_res α =
      ((c₁ + c₂) / |d - ωc|) ^ 2 * (N_res / (-Real.log α)) := by rfl

/-- Closed form of the CHSH gapped score: `κ_CHSH = 2 * (N_res / (-Real.log α))`. -/
theorem gappedScore_chsh_eq (N_res α : ℝ) :
    gappedScore (Real.sqrt 2 / 4) 0 (1 / 2) (3 / 4) N_res α =
      2 * (N_res / (-Real.log α)) := by
  rw [gappedScore_def]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have habs : |(1 / 2 : ℝ) - 3 / 4| = 1 / 4 := by norm_num
  rw [add_zero, habs, div_pow, div_pow, hsq2]
  ring

/-- Closed form of the 2-CHSH gapped score:
`κ_{2-CHSH} = (1 + 4 * √2 / 9) * (N_res / (-Real.log α))`. -/
theorem gappedScore_twoChsh_eq (N_res α : ℝ) :
    gappedScore (Real.sqrt 2 / 4) (1 / 8) (1 / 4) (5 / 8) N_res α =
      (1 + 4 * Real.sqrt 2 / 9) * (N_res / (-Real.log α)) := by
  rw [gappedScore_def]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have habs : |(1 / 4 : ℝ) - 5 / 8| = 3 / 8 := by norm_num
  rw [habs]
  have hid : ((Real.sqrt 2 / 4 + 1 / 8) / (3 / 8 : ℝ)) ^ 2 =
      (8 / 3 : ℝ) ^ 2 * ((Real.sqrt 2 / 4) ^ 2 + 2 * (Real.sqrt 2 / 4) * (1 / 8) +
        (1 / 8) ^ 2) := by
    ring
  rw [hid]
  simp only [div_pow, hsq2]
  ring

/-- Exact closed form of the MSG gapped score (`κ_MSG = (81 / 64) * (N_res / (-Real.log α))`). -/
theorem gappedScore_msg_eq (N_res α : ℝ) :
    gappedScore (2 / 9) (5 / 18) (1 / 2) (17 / 18) N_res α =
      (81 / 64 : ℝ) * (N_res / (-Real.log α)) := by
  rw [gappedScore_def]
  norm_num

private lemma sqrt2_gt_14142135 : (1.4142135 : ℝ) < Real.sqrt 2 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

private lemma sqrt2_lt_14142136 : Real.sqrt 2 < 1.4142136 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Strict gapped-score gap comparison `81 / 64 < 1 + 4 * √2 / 9`. -/
private lemma msg_coeff_lt_twoChsh_coeff : (81 / 64 : ℝ) < 1 + 4 * Real.sqrt 2 / 9 := by
  linarith [sqrt2_gt_14142135]

/-- Strict gapped-score gap comparison `1 + 4 * √2 / 9 < 2`. -/
private lemma twoChsh_coeff_lt_chsh_coeff : 1 + 4 * Real.sqrt 2 / 9 < 2 := by
  linarith [sqrt2_lt_14142136]

/-- Strict gapped-score ranking: `κ_MSG < κ_{2-CHSH}` for any `0 < N_res` and `α ∈ (0, 1)`. -/
theorem gappedScore_msg_lt_twoChsh {N_res α : ℝ} (hN : 0 < N_res) (hα0 : 0 < α)
    (hα1 : α < 1) :
    gappedScore (2 / 9) (5 / 18) (1 / 2) (17 / 18) N_res α <
      gappedScore (Real.sqrt 2 / 4) (1 / 8) (1 / 4) (5 / 8) N_res α := by
  have hlog : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα0 hα1)
  rw [gappedScore_msg_eq, gappedScore_twoChsh_eq]
  exact mul_lt_mul_of_pos_right msg_coeff_lt_twoChsh_coeff (div_pos hN hlog)

/-- Strict gapped-score ranking: `κ_{2-CHSH} < κ_CHSH` for any `0 < N_res` and `α ∈ (0, 1)`. -/
theorem gappedScore_twoChsh_lt_chsh {N_res α : ℝ} (hN : 0 < N_res) (hα0 : 0 < α)
    (hα1 : α < 1) :
    gappedScore (Real.sqrt 2 / 4) (1 / 8) (1 / 4) (5 / 8) N_res α <
      gappedScore (Real.sqrt 2 / 4) 0 (1 / 2) (3 / 4) N_res α := by
  have hlog : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα0 hα1)
  rw [gappedScore_twoChsh_eq, gappedScore_chsh_eq]
  exact mul_lt_mul_of_pos_right twoChsh_coeff_lt_chsh_coeff (div_pos hN hlog)

private lemma neg_log_one_div_twenty_eq :
    -Real.log (1 / 20 : ℝ) = 2 * Real.log 2 + Real.log 5 := by
  have h1 : (1 / 20 : ℝ) = ((2 : ℝ) * 10)⁻¹ := by norm_num
  rw [h1, Real.log_inv, neg_neg, Real.log_mul (by norm_num) (by norm_num), Real.log_ten_eq]
  ring

private lemma neg_log_one_div_twenty_bounds :
    (2.9957322729 : ℝ) < -Real.log (1 / 20 : ℝ) ∧ -Real.log (1 / 20 : ℝ) < 2.9957322742 := by
  rw [neg_log_one_div_twenty_eq]
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_five_gt_d9],
    by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]⟩

/-- Integer enclosures at `N_res = 1000`, `α = 1 / 20` for the MSG, 2-CHSH, and CHSH gapped
scores: `422 < κ_MSG < 423`, `543 < κ_{2-CHSH} < 544`, and `667 < κ_CHSH < 668`. -/
theorem gappedScore_table2_1k_bounds :
    let L_msg := gappedScore (2 / 9) (5 / 18) (1 / 2) (17 / 18) 1000 (1 / 20)
    let L_two := gappedScore (Real.sqrt 2 / 4) (1 / 8) (1 / 4) (5 / 8) 1000 (1 / 20)
    let L_chsh := gappedScore (Real.sqrt 2 / 4) 0 (1 / 2) (3 / 4) 1000 (1 / 20)
    (422 < L_msg ∧ L_msg < 423) ∧
      (543 < L_two ∧ L_two < 544) ∧
      (667 < L_chsh ∧ L_chsh < 668) := by
  obtain ⟨hlog_lo, hlog_hi⟩ := neg_log_one_div_twenty_bounds
  have hlog_pos : 0 < -Real.log (1 / 20 : ℝ) := lt_trans (by norm_num) hlog_lo
  have h_msg_lo : (422 : ℝ) < (81 / 64) * (1000 / (-Real.log (1 / 20 : ℝ))) := by
    rw [mul_div_assoc', lt_div_iff₀ hlog_pos]; nlinarith
  have h_msg_hi : (81 / 64) * (1000 / (-Real.log (1 / 20 : ℝ))) < 423 := by
    rw [mul_div_assoc', div_lt_iff₀ hlog_pos]; nlinarith
  have h_two_lo :
      (543 : ℝ) < (1 + 4 * Real.sqrt 2 / 9) * (1000 / (-Real.log (1 / 20 : ℝ))) := by
    rw [mul_div_assoc', lt_div_iff₀ hlog_pos]
    nlinarith [sqrt2_gt_14142135]
  have h_two_hi :
      (1 + 4 * Real.sqrt 2 / 9) * (1000 / (-Real.log (1 / 20 : ℝ))) < 544 := by
    rw [mul_div_assoc', div_lt_iff₀ hlog_pos]
    nlinarith [sqrt2_lt_14142136]
  have h_chsh_lo : (667 : ℝ) < 2 * (1000 / (-Real.log (1 / 20 : ℝ))) := by
    rw [mul_div_assoc', lt_div_iff₀ hlog_pos]; nlinarith
  have h_chsh_hi : 2 * (1000 / (-Real.log (1 / 20 : ℝ))) < 668 := by
    rw [mul_div_assoc', div_lt_iff₀ hlog_pos]; nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [gappedScore_msg_eq, gappedScore_twoChsh_eq, gappedScore_chsh_eq] <;>
    assumption

/-- Integer enclosures at `N_res = 10000`, `α = 1 / 20` for the MSG, 2-CHSH, and CHSH gapped
scores: `4224 < κ_MSG < 4225`, `5436 < κ_{2-CHSH} < 5437`, and `6676 < κ_CHSH < 6677`. -/
theorem gappedScore_table2_10k_bounds :
    let L_msg := gappedScore (2 / 9) (5 / 18) (1 / 2) (17 / 18) 10000 (1 / 20)
    let L_two := gappedScore (Real.sqrt 2 / 4) (1 / 8) (1 / 4) (5 / 8) 10000 (1 / 20)
    let L_chsh := gappedScore (Real.sqrt 2 / 4) 0 (1 / 2) (3 / 4) 10000 (1 / 20)
    (4224 < L_msg ∧ L_msg < 4225) ∧
      (5436 < L_two ∧ L_two < 5437) ∧
      (6676 < L_chsh ∧ L_chsh < 6677) := by
  obtain ⟨hlog_lo, hlog_hi⟩ := neg_log_one_div_twenty_bounds
  have hlog_pos : 0 < -Real.log (1 / 20 : ℝ) := lt_trans (by norm_num) hlog_lo
  have h_msg_lo : (4224 : ℝ) < (81 / 64) * (10000 / (-Real.log (1 / 20 : ℝ))) := by
    rw [mul_div_assoc', lt_div_iff₀ hlog_pos]; nlinarith
  have h_msg_hi : (81 / 64) * (10000 / (-Real.log (1 / 20 : ℝ))) < 4225 := by
    rw [mul_div_assoc', div_lt_iff₀ hlog_pos]; nlinarith
  have h_two_lo :
      (5436 : ℝ) < (1 + 4 * Real.sqrt 2 / 9) * (10000 / (-Real.log (1 / 20 : ℝ))) := by
    rw [mul_div_assoc', lt_div_iff₀ hlog_pos]; nlinarith [sqrt2_gt_14142135]
  have h_two_hi :
      (1 + 4 * Real.sqrt 2 / 9) * (10000 / (-Real.log (1 / 20 : ℝ))) < 5437 := by
    rw [mul_div_assoc', div_lt_iff₀ hlog_pos]; nlinarith [sqrt2_lt_14142136]
  have h_chsh_lo : (6676 : ℝ) < 2 * (10000 / (-Real.log (1 / 20 : ℝ))) := by
    rw [mul_div_assoc', lt_div_iff₀ hlog_pos]; nlinarith
  have h_chsh_hi : 2 * (10000 / (-Real.log (1 / 20 : ℝ))) < 6677 := by
    rw [mul_div_assoc', div_lt_iff₀ hlog_pos]; nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [gappedScore_msg_eq, gappedScore_twoChsh_eq, gappedScore_chsh_eq] <;>
    assumption

/-- **Unequal-resource significance-crossing inversion**: if configuration `2` detects
non-locality (`ωc₂ < ωfn₂ η₁`) at a visibility `η₁` on `[0, η₁]` where configuration `1` remains
above threshold `α` (`α < convincingness n₁ ωc₁ (ωfn₁ η)` for all `η ≤ η₁`), then granting
configuration `2` sufficiently many rounds `N₂` yields
`sigCrossing N₂ ωc₂ ωfn₂ α ≤ η₁ < sigCrossing n₁ ωc₁ ωfn₁ α`. -/
theorem exists_sigCrossing_lt_of_unequal_resources
    {n₁ : ℕ} {ωc₁ ωc₂ : unitInterval} {ωfn₁ ωfn₂ : unitInterval → unitInterval}
    {η₁ : unitInterval} {α : ℝ} (hα : 0 < α)
    (hviol₂ : (ωc₂ : ℝ) < (ωfn₂ η₁ : ℝ))
    (hconv₁ : ∀ η : unitInterval, (η : ℝ) ≤ (η₁ : ℝ) →
      α < convincingness n₁ ωc₁ (ωfn₁ η))
    (hcont₁ : Continuous ωfn₁)
    (hne₁ : (sigCrossingSet n₁ ωc₁ ωfn₁ α).Nonempty) :
    ∃ N₀ : ℕ, ∀ N₂ : ℕ, N₀ ≤ N₂ →
      (sigCrossingSet N₂ ωc₂ ωfn₂ α).Nonempty ∧
        sigCrossing N₂ ωc₂ ωfn₂ α ≤ (η₁ : ℝ) ∧
        sigCrossing N₂ ωc₂ ωfn₂ α < sigCrossing n₁ ωc₁ ωfn₁ α := by
  have htend : Tendsto (fun N : ℕ ↦ convincingness N ωc₂ (ωfn₂ η₁)) atTop (𝓝 0) :=
    tendsto_convincingness_zero_of_lt hviol₂
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hα))
  refine ⟨N₀, fun N₂ hN₂ ↦ ?_⟩
  have hle_α : convincingness N₂ ωc₂ (ωfn₂ η₁) ≤ α := (hN₀ N₂ hN₂).le
  have hne₂ : (sigCrossingSet N₂ ωc₂ ωfn₂ α).Nonempty := ⟨(η₁ : ℝ), η₁, rfl, hle_α⟩
  have hbdd₂ : BddBelow (sigCrossingSet N₂ ωc₂ ωfn₂ α) :=
    ⟨0, fun y hy ↦ (sigCrossingSet_subset_Icc N₂ ωc₂ ωfn₂ α hy).1⟩
  have hcross₂_le : sigCrossing N₂ ωc₂ ωfn₂ α ≤ (η₁ : ℝ) :=
    csInf_le hbdd₂ ⟨η₁, rfl, hle_α⟩
  have hlt₁ : (η₁ : ℝ) < sigCrossing n₁ ωc₁ ωfn₁ α := by
    by_contra hle
    push Not at hle
    let η_c : unitInterval := ⟨sigCrossing n₁ ωc₁ ωfn₁ α, sigCrossing_mem_Icc hne₁⟩
    have hconv_le := convincingness_at_sigCrossing_le hcont₁ hne₁
    exact (not_lt_of_ge hconv_le) (hconv₁ η_c hle)
  exact ⟨hne₂, hcross₂_le, hcross₂_le.trans_lt hlt₁⟩

end SignificanceCrossingAndGappedScore

/-! ### Section V.C: Fine-Grained Polynomial Comparison -/

section PolynomialComparisons

/-- General unique-crossing theorem for even quartic difference polynomials
`D(η) = a * η ^ 2 + b * η ^ 4 - c`: when `0 < a`, `0 ≤ b`, and `0 < c < a + b`, `D` is strictly
increasing on `[0, ∞)` and admits a unique zero `η₀ ∈ (0, 1)`. -/
theorem exists_unique_root_depolarizingDiffPoly {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc0 : 0 < c) (hc1 : c < a + b) :
    let D : ℝ → ℝ := fun η ↦ a * η ^ 2 + b * η ^ 4 - c
    StrictMonoOn D (Set.Ici 0) ∧
      ∃! η₀ : ℝ, η₀ ∈ Set.Icc (0 : ℝ) 1 ∧ D η₀ = 0 ∧
        η₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ η ∈ Set.Ico 0 η₀, D η < 0) ∧
        (∀ η ∈ Set.Ioc η₀ 1, 0 < D η) := by
  intro D
  have hderiv : ∀ η : ℝ, HasDerivAt D (2 * a * η + 4 * b * η ^ 3) η := fun η ↦ by
    have h1 := ((hasDerivAt_pow 2 η).const_mul a)
    have h2 := ((hasDerivAt_pow 4 η).const_mul b)
    refine ((h1.add h2).sub_const c).congr_deriv ?_
    ring
  have hmono : StrictMonoOn D (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (by fun_prop : Continuous D).continuousOn fun η hη ↦ ?_
    rw [interior_Ici] at hη
    rw [(hderiv η).deriv]
    have hpos1 : 0 < 2 * a * η := mul_pos (mul_pos two_pos ha) hη
    have hnn2 : 0 ≤ 4 * b * η ^ 3 :=
      mul_nonneg (mul_nonneg (by norm_num) hb) (pow_nonneg hη.le 3)
    linarith
  have h0 : D 0 < 0 := by simp [D, hc0]
  have h1 : 0 < D 1 := by simp [D]; linarith
  have hcont : ContinuousOn D (Set.Icc 0 1) := (by fun_prop : Continuous D).continuousOn
  have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont
  obtain ⟨η₀, hη₀_mem, hη₀_zero⟩ := hivt ⟨h0.le, h1.le⟩
  have hη₀_pos : 0 < η₀ := by
    rcases hη₀_mem.1.eq_or_lt with hzero | hpos
    · rw [← hzero] at hη₀_zero; linarith
    · exact hpos
  have hη₀_lt1 : η₀ < 1 := by
    rcases hη₀_mem.2.eq_or_lt with hone | hlt
    · rw [hone] at hη₀_zero; linarith
    · exact hlt
  refine ⟨hmono, η₀, ⟨hη₀_mem, hη₀_zero, ⟨hη₀_pos, hη₀_lt1⟩, ?_, ?_⟩, ?_⟩
  · intro η hη
    rw [← hη₀_zero]
    exact hmono hη.1 hη₀_mem.1 hη.2
  · intro η hη
    rw [← hη₀_zero]
    exact hmono hη₀_mem.1 (hη₀_mem.1.trans hη.1.le) hη.1
  · rintro η' ⟨hη'_mem, hη'_zero, _⟩
    rcases lt_trichotomy η' η₀ with hlt | heq | hgt
    · exact absurd (hη'_zero.trans hη₀_zero.symm)
        (hmono hη'_mem.1 hη₀_mem.1 hlt).ne
    · exact heq
    · exact absurd (hη₀_zero.trans hη'_zero.symm)
        (hmono hη₀_mem.1 hη'_mem.1 hgt).ne

/-- Difference polynomial `D(η) = 0.04419 * η^2 + 0.01563 * η^4 - 0.04688` comparing the
standard `2-CHSH` gap and the `(η' = 1)`-optimized `2-CHSH-OPT` gap. -/
noncomputable def twoChshOpt1Diff (η : ℝ) : ℝ :=
  (4419 / 100000 : ℝ) * η ^ 2 + (1563 / 100000 : ℝ) * η ^ 4 - 4688 / 100000

/-- Definitional unfolding of `twoChshOpt1Diff`. -/
theorem twoChshOpt1Diff_def (η : ℝ) :
    twoChshOpt1Diff η =
      (4419 / 100000 : ℝ) * η ^ 2 + (1563 / 100000 : ℝ) * η ^ 4 - 4688 / 100000 := by rfl

/-- Endpoint evaluation at maximal noise (`η = 0`): `twoChshOpt1Diff 0 < 0`. -/
theorem twoChshOpt1Diff_zero : twoChshOpt1Diff 0 < 0 := by
  rw [twoChshOpt1Diff_def]; norm_num

/-- Endpoint evaluation in the noiseless limit (`η = 1`): `0 < twoChshOpt1Diff 1`. -/
theorem twoChshOpt1Diff_one : 0 < twoChshOpt1Diff 1 := by
  rw [twoChshOpt1Diff_def]; norm_num

/-- Strict monotonicity and localized unique crossing `η₀ ∈ (0.90, 0.91)` for `twoChshOpt1Diff`:
`twoChshOpt1Diff < 0` on `[0, 0.90]` and `0 < twoChshOpt1Diff` on `[0.91, 1]`. -/
theorem twoChshOpt1Diff_crossing :
    StrictMonoOn twoChshOpt1Diff (Set.Ici 0) ∧
      ∃! η₀ : ℝ, η₀ ∈ Set.Icc (0 : ℝ) 1 ∧ twoChshOpt1Diff η₀ = 0 ∧
        η₀ ∈ Set.Ioo (90 / 100 : ℝ) (91 / 100 : ℝ) ∧
        (∀ η ∈ Set.Icc (0 : ℝ) (90 / 100 : ℝ), twoChshOpt1Diff η < 0) ∧
        (∀ η ∈ Set.Icc (91 / 100 : ℝ) 1, 0 < twoChshOpt1Diff η) := by
  have hgen := exists_unique_root_depolarizingDiffPoly
    (a := (4419 / 100000 : ℝ)) (b := (1563 / 100000 : ℝ)) (c := (4688 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases hgen with ⟨hmono, η₀, ⟨hη₀_mem, hη₀_zero, _, hlt_neg, hgt_pos⟩, huniq⟩
  dsimp only at hη₀_zero hlt_neg hgt_pos
  change twoChshOpt1Diff η₀ = 0 at hη₀_zero
  change ∀ η ∈ Set.Ico 0 η₀, twoChshOpt1Diff η < 0 at hlt_neg
  change ∀ η ∈ Set.Ioc η₀ 1, 0 < twoChshOpt1Diff η at hgt_pos
  have h90 : twoChshOpt1Diff (90 / 100 : ℝ) < 0 := by
    rw [twoChshOpt1Diff_def]; norm_num
  have h91 : 0 < twoChshOpt1Diff (91 / 100 : ℝ) := by
    rw [twoChshOpt1Diff_def]; norm_num
  have h90_lt : (90 / 100 : ℝ) < η₀ := by
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, hη₀_zero] at h90; exact lt_irrefl _ h90
    · exact absurd h90 (not_lt_of_gt (hgt_pos (90 / 100) ⟨hlt, by norm_num⟩))
  have hlt_91 : η₀ < (91 / 100 : ℝ) := by
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, hη₀_zero] at h91; exact lt_irrefl _ h91
    · exact absurd h91 (not_lt_of_gt (hlt_neg (91 / 100) ⟨by norm_num, hlt⟩))
  refine ⟨hmono, η₀, ⟨hη₀_mem, hη₀_zero, ⟨h90_lt, hlt_91⟩, ?_, ?_⟩, ?_⟩
  · intro η hη
    exact hlt_neg η ⟨hη.1, hη.2.trans_lt h90_lt⟩
  · intro η hη
    exact hgt_pos η ⟨hlt_91.trans_le hη.1, hη.2⟩
  · intro η' ⟨hη'_mem, hη'_zero, _⟩
    exact huniq η' ⟨hη'_mem, hη'_zero, ⟨hη'_mem.1.lt_of_ne (fun h ↦ by
      rw [← h] at hη'_zero; exact twoChshOpt1Diff_zero.ne hη'_zero),
      hη'_mem.2.lt_of_ne (fun h ↦ by
      rw [h] at hη'_zero; exact twoChshOpt1Diff_one.ne' hη'_zero)⟩,
      fun u hu ↦ by rw [← hη'_zero]; exact hmono hu.1 hη'_mem.1 hu.2,
      fun u hu ↦ by rw [← hη'_zero]; exact hmono hη'_mem.1 (hη'_mem.1.trans hu.1.le) hu.1⟩

end PolynomialComparisons

end Papers.arxiv_2505_13537

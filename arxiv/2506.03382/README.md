# Towards a Characterization of Two-way Bijections in a Reversible Computational Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Towards a Characterization of Two-way Bijections in a Reversible
Computational Model* by Matteo Palazzo and Luca Roversi (`arXiv:2506.03382`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview & Scope

The paper introduces **`ForNo`**, a reversible imperative stack-based language whose bounded
iterations (`FOR x` / `ROF x`) are stratified by `NORMAL x₁,…,xₘ { s }` blocks in which the loop
drivers `x₁,…,xₘ` are read-only, preventing nested exponential blowup while avoiding explicit step
bounds or primitive recursion. All definitions, intermediate constructions, main theorems
(Definition 1, Theorems 1–4, and Corollary 1), and non-vacuity checks from Sections 2–5 of
`arXiv:2506.03382` are formalized inside `namespace Papers.arxiv_2506_03382` under standard Lean
axioms, reusing `Cslib`'s step-indexed relation API (`Relation.RelatesInSteps`) and polynomial
monotonicity (`Polynomial.monotone_eval`), together with the textbook complexity theory of
polynomially honest functions and two-way bijections in
`PaperLib.Computability.Complexity.HonestBijection`.

## Source & Attribution

- **Title**: *Towards a Characterization of Two-way Bijections in a Reversible Computational Model*
- **Author(s)**: Matteo Palazzo, Luca Roversi
- **Copyright**: Copyright © 2025 Matteo Palazzo, Luca Roversi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03382 (`arXiv:2506.03382v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Main Results

- `Papers/arxiv_2506_03382/Defs.lean` — Section 2 (`forno.tex`) and Eq. (3)
  (`fornoCorrect_possibileNuovaVersione.tex:25-28`):
  - `RawTerm`, `BodyList`, `RawTerm.IsSafe`, `RawTerm.IsTermGrammar`,
    `RawTerm.ProvisoReadOnlyLead`, `RawTerm.AllNormalsRespect`, `RawTerm.IsForNo`: syntax and
    proviso stratification of `ForNo`.
  - `not_isForNo_exponentialRuledOutTerm`: Eq. (3) (`fornoCorrect_possibileNuovaVersione.tex:26`),
    verifying that nested loops mutating an outer driver are ruled out by `ForNo`.
  - `Eval`, `eval`, `RawTerm.inv`: big-step operational semantics `⟨T, σ⟩ ⇓ τ` (Figure 1),
    equivalent total deterministic evaluator (`eval_iff`), syntactic inversion `-T` (Figure 2),
    involution (`RawTerm.inv_inv`), syntactic closure (`RawTerm.isForNo_inv_iff`), read-only and
    frame invariance (`eval_readOnly`, `eval_frame`), and exact round-trip reversibility under the
    read-only lead proviso (`eval_inv_eval`, `eval_seq_inv`, `eval_inv_seq`, `reversibility_eval`).
- `Papers/arxiv_2506_03382/TuringDefs.lean` — Sections 3 & 5 computational models:
  - `Encoding`, `initInputState`, `Computes`, `ComputesZeroGarbage`, `ForNoComputable`,
    `ForNoComputableZeroGarbage`: Definition 1 (`Riscrittura_completezza_PTIME.tex:21-28`), with
    big-step equivalences `computes_iff` and `computesZeroGarbage_iff`.
  - `TuringMachine`, `TMCfg`, `TuringMachine.Step`, `TuringMachine.YieldsIn`, `InFPTIME`,
    `IsHonest`, `IsTwoWayBijection`: deterministic single-tape semi-infinite Turing machines and
    complexity predicates, deriving `InFPTIME.isPolyLengthBounded` and connecting to
    `PaperLib.Computability.IsPolynomiallyHonest` and `PaperLib.Computability.IsTwoWayBijectionWrt`.
- `Papers/arxiv_2506_03382/CompilerDefs.lean` & `Papers/arxiv_2506_03382/Completeness.lean` —
  Section 3 (`Riscrittura_completezza_PTIME.tex`):
  - `Simulates`, `CleanlySimulates`, `compileTM`, `compileTM_isForNo`: encoding of Turing machine
    configurations and compilation of `(M, p)` into `ForNo`.
  - `theorem_1_simulate_step` and `theorem_1_simulate_iter`: **Theorem 1**
    (`Riscrittura_completezza_PTIME.tex:96-102`).
  - `theorem_2_soundness_simulation`: **Theorem 2** (`Riscrittura_completezza_PTIME.tex:117-121`).
  - `corollary_1_fptime_completeness`: **Corollary 1**
    (`Riscrittura_completezza_PTIME.tex:125-127`), `InFPTIME f → ForNoComputable f`.
- `Papers/arxiv_2506_03382/CompletenessNotes.lean` — compiling witnesses accompanying
  `## Formalization Notes` below.
- `Papers/arxiv_2506_03382/SoundnessBounds.lean`, `Papers/arxiv_2506_03382/MultiTrackTM.lean`, &
  `Papers/arxiv_2506_03382/Soundness.lean` — Section 4 (`fornoCorrect_possibileNuovaVersione.tex`):
  - `exists_fin_forNo_computes`, `stateDim`, `topDimPoly`, `stateDim_eval_forNo_le`: reduction of
    any `ForNo` computation to `Fin K` and polynomial configuration-dimension bounds.
  - `SubTM`, `BoundedTrackRun`, `compileTerm`, `compileTerm_forNo_bounded`: composable multi-track
    Turing machine compiler with polynomial step bounds.
  - `theorem_3_forno_fptime_sound` and `forNoComputable_imp_inFPTIME`: **Theorem 3**
    (`fornoCorrect_possibileNuovaVersione.tex:7-9`), `ForNoComputable f → InFPTIME f`.
- `Papers/arxiv_2506_03382/TwoWayBijection.lean` — Section 5 (`two-ways-bijection.tex`):
  - `forNoComputable_iff_inFPTIME`: `ForNoComputable f ↔ InFPTIME f`.
  - `copyWordTerm`, `bennettTerm`, `eval_bennettTerm`, `zeroGarbageBijectionTerm`: `COPY`,
    Bennett's trick `B[T]`, and the zero-garbage reversible composition `R_f = B[T_f] ; -B[T_{f⁻¹}]`
    (Figure 3).
  - `theorem_4_forno_characterizes_two_way_bijection`: **Theorem 4**
    (`two-ways-bijection.tex:14-16`), `IsTwoWayBijection f ↔ ForNoComputableZeroGarbage f` for
    every bijection `f : List Sym → List Sym`.
  - `bitReverseNot_twoWayBijection_and_forNoZeroGarbage`: concrete non-degenerate intended-domain
    witness (`w ↦ (¬w)ᴿ` on `List Bool`) computed with zero-garbage by `bitReverseNotTerm ∈ ForNo`.

## Formalization Notes

Three local details in the Section 3 Turing-machine simulation macros (`Riscrittura_completezza_PTIME.tex`,
`arXiv:2506.03382`) are adjusted so that Theorems 1–2 and Corollary 1 hold uniformly across all
configurations and inputs:

1. **Halted-state latching and empty right-tape materialization in `SIMULATE`**
   (`Listing 4`, `Riscrittura_completezza_PTIME.tex:84-90`, and **Theorem 1**,
   `Riscrittura_completezza_PTIME.tex:96-102`, `arXiv:2506.03382`). In Listing 4, `qStart` is
   pushed only for non-halting states $q \in Q \setminus \{q_{\mathrm{HALT}}\}$ and `aStart` is
   latched from `rgt` before an empty `rgt` stack is materialized as $[\llangle \blank \rrangle]$.
   After a simulated computation reaches $q_{\mathrm{HALT}}$ on an earlier step, `qStart` still
   retains the prior non-halting state code on its top, so a subsequent `SIMULATE` step
   re-executes that non-halting transition instead of preserving the halting configuration
   (`Papers.arxiv_2506_03382.literalSimulate_halted_counterexample`, on the `PTIME TM`
   `Papers.arxiv_2506_03382.oneStepRightTM` certified by
   `Papers.arxiv_2506_03382.oneStepRightTM_isPTime`). Materializing a blank on `rgt` when
   `rgt = []` and latching `qStart` across all $q \in Q$
   (`Papers.arxiv_2506_03382.simulateTerm`) leaves halted configurations invariant and yields both
   parts of Theorem 1 (`Papers.arxiv_2506_03382.theorem_1_simulate_step`,
   `Papers.arxiv_2506_03382.theorem_1_simulate_iter`).
2. **Trailing-only blank stripping in `REMOVE-BLANK`** (`Listing 5`,
   `Riscrittura_completezza_PTIME.tex:104-109`, and **Theorem 2**,
   `Riscrittura_completezza_PTIME.tex:117-121`, `arXiv:2506.03382`). Listing 5 reverses `rgt` into
   `g1` and back while retaining only symbols in $\Sigma$ (dropping all blank symbols). On
   blank-free output words $y \in \Sigma^*$ (as in Corollary 1), this agrees with trailing-blank
   removal (`Papers.arxiv_2506_03382.literalRemoveBlanks_clean_of_sigma_output`), whereas on a
   general configuration $(u, q, v)$ whose meaningful right-hand tape $v \in \Gamma^*$ contains an
   internal blank followed by a non-blank symbol, it also removes the internal blank
   (`Papers.arxiv_2506_03382.literalRemoveBlanks_internal_blank_counterexample`, on the `PTIME TM`
   `Papers.arxiv_2506_03382.internalBlankTM` certified by
   `Papers.arxiv_2506_03382.internalBlankTM_isPTime`). Gating blank deletion on a `seen` flag
   (`Papers.arxiv_2506_03382.removeTrailingBlanksTerm`) removes strictly the trailing blanks so
   Theorem 2 (`Papers.arxiv_2506_03382.theorem_2_soundness_simulation`) holds for arbitrary
   terminal configurations $(u, q, v)$.
3. **General polynomials over $\mathbb{N}$ on empty input**
   (`Riscrittura_completezza_PTIME.tex:18, 53-57`, `arXiv:2506.03382`). The prose remarks that one
   may restrict polynomial time bounds to homogeneous monomials $a x^b$ ($a, b \in \mathbb{Z}^+$);
   however, at input length $|w| = 0$, $a \cdot 0^b = 0$, while halting from a non-halting initial
   state $q_0 \neq q_{\mathrm{HALT}}$ requires at least one transition step
   (`Papers.arxiv_2506_03382.homogeneous_monomial_empty_input_counterexample`, witnessed on
   `Papers.arxiv_2506_03382.oneStepRightTM` via
   `Papers.arxiv_2506_03382.oneStepRightTM_isPTime`). Parameterizing `IsPTime` and `POLYNOMIAL_p`
   (`Papers.arxiv_2506_03382.polynomialTerm`) by general polynomials $p \in \mathbb{N}[X]$
   (`Polynomial ℕ`) allows nonzero constant terms $p(0) \ge 1$ and covers the empty input word
   uniformly.

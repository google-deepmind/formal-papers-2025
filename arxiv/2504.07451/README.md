# Continuity Conditions Weaker Than Lower Semi-Continuity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jacob Westerhout, Xin Guo, and Hien Duy Nguyen, *"Continuity conditions weaker than lower semi-continuity"*.

## Formalization Notes

The notes below record two minor statement discrepancies identified during formalization of Jacob Westerhout, Xin Guo, and Hien Duy Nguyen, *"Continuity conditions weaker than lower semi-continuity"* (`arXiv:2504.07451v1`, submitted 2025-04-10, `main.tex`), together with explicit Lean 4 counterexamples and amended statements.

---

### 1. Trivial Nets on Non-$T_1$ Spaces in $(\mathtt{SDSC} + N_1) \Rightarrow (\mathtt{DSC})$ and $(\mathtt{PLC}) \Rightarrow (\mathtt{DSC})$

- **Source location**: `main.tex`, Section 2 (lines 290 and 720–721) and Section 4.1 (lines 789–793 for $(\mathtt{SDSC} + N_1) \Rightarrow (\mathtt{DSC})$, and lines 960–964 for $(\mathtt{PLC}) \Rightarrow (\mathtt{DSC})$).
- **Note**: In Section 2, a net $(x_\alpha)_{\alpha \in A}$ is permitted to be *trivial* (i.e., its directed index set $A$ contains a maximal element $\beta$, such as a singleton index set), and $(y_\alpha)$ is defined to be strictly decreasing if $\forall \alpha, \forall \beta > \alpha,\, y_\beta < y_\alpha$, which is satisfied vacuously when $A$ has a maximal element. In Section 4.1, the proofs of $(\mathtt{SDSC} + N_1) \Rightarrow (\mathtt{DSC})$ (lines 791–793) and $(\mathtt{PLC}) \Rightarrow (\mathtt{DSC})$ (lines 962–963) state that if a net $(x_\alpha)$ converging to $x$ is trivial, then $\lim_\alpha f(x_\alpha) = f(x)$. On a non-$T_1$ topological space $\mathcal{X}$, however, a singleton net $x_\star \neq x$ can converge to $x$ while $f(x_\star) \neq f(x)$.
- **Counterexample (`CounterexamplesPart1.lean`)**: Let $\mathcal{X} = \{\mathtt{false}, \mathtt{true}\}$ (`IndiscreteBool`) carry the indiscrete topology $\{\emptyset, \mathcal{X}\}$ (which is first-countable, hence satisfies $N_1$, but is not $T_1$), and define $f : \mathcal{X} \to \overline{\mathbb{R}}$ (`erratum1Fun`) by $f(\mathtt{false}) = 0$ and $f(\mathtt{true}) = 1$.
  - `isPLC_erratum1Fun`: $f$ is `PLC` everywhere because $(0, 1)$ is a jump of $f$.
  - `isSDSC_erratum1Fun` and `isNonTrivDSC_erratum1Fun`: $f$ takes only two values, so no net indexed by a preorder without a maximal element can have $(f(x_\alpha))$ strictly decreasing.
  - `not_isDSCAt_erratum1Fun`: the singleton net $u : \mathtt{Unit} \to \mathcal{X}$ with $u(\star) = \mathtt{false}$ converges to $\mathtt{true}$, is vacuously strictly decreasing, and satisfies $\lim_\alpha f(u(\alpha)) = 0 < 1 = f(\mathtt{true})$, so $f$ is not `DSC` at $\mathtt{true}$.
- **Amended Statements (`PointwiseImplications.lean`, `GlobalImplications.lean`)**:
  - Without any separation axiom, both implications hold when `DSC` is restricted to nets indexed by preorders without a maximal element (`IsSDSCAt.isNonTrivDSCAt` and `IsPLCAt.isNonTrivDSCAt`).
  - For unrestricted `DSC`, both implications hold under `[T1Space X]` (`IsSDSCAt.isDSCAt` and `IsPLCAt.isDSCAt`). (By contrast, $(\mathtt{LPC}) \Rightarrow (\mathtt{DSC})$ holds unconditionally via $(\mathtt{LPC}) \Rightarrow (\mathtt{SM}) \Rightarrow (\mathtt{DSC})$ in `IsLPCAt.isDSCAt`.)

---

### 2. The Constant $+\infty$ Edge Case for $(\mathtt{B})\mathtt{LSCA}$ and $\mathtt{UB}(\mathtt{S})\mathtt{LSCA}$

- **Source location**: `main.tex`, Section 2.1 (Definitions 20–23, lines 382–389), Section 4.1 (lines 618–619 and 881–887), Section 4.2 (lines 1104–1109), and the Appendix (items 28 and 35, lines 1632 and 1639).
- **Note**: Definitions 20–23 define `UBLSCA`, `UBSLSCA`, `BLSCA`, and `BSLSCA` by requiring the existence of a threshold $a \in (\inf_{\mathcal{X}} f, \infty]$ below which decreasing sequences or nets satisfy $f(x) \leq \lim f(x_\alpha)$. When $f : \mathcal{X} \to \overline{\mathbb{R}}$ is identically $+\infty$ on a nonempty space $\mathcal{X}$, one has $\inf_{\mathcal{X}} f = +\infty$, so the interval $(\inf_{\mathcal{X}} f, \infty] = (+\infty, +\infty]$ is empty. Hence `BLSCA`, `BSLSCA`, `UBLSCA`, and `UBSLSCA` are false for $f \equiv +\infty$, whereas `SM`, `LM`, `LSCA`, `RGI`, and `ISLSC` hold for $f \equiv +\infty$.
- **Counterexample (`CounterexamplesPart1.lean`)**: Let $\mathcal{X} = \mathbb{R}$ with the Euclidean topology and $f(x) = +\infty$ for all $x \in \mathbb{R}$ (`erratum2Fun`).
  - `isRGI_erratum2Fun`, `isSM_erratum2Fun`, `isLSCA_erratum2Fun`, and `isISLSC_erratum2Fun` all hold.
  - `not_isBLSCAAt_erratum2Fun`, `not_isBSLSCAAt_erratum2Fun`, `not_isUBLSCA_erratum2Fun`, and `not_isUBSLSCA_erratum2Fun` refute `BLSCA`, `BSLSCA`, `UBLSCA`, and `UBSLSCA`.
- **Amended Statements (`PointwiseImplications.lean`, `GlobalImplications.lean`, `KnownResults.lean`)**: All implications from `SM`, `LM`, `LSCA`, `RGI`, and `ISLSC + N₁` into `BLSCA`, `BSLSCA`, `UBLSCA`, and `UBSLSCA` hold under the properness hypothesis $\inf_{\mathcal{X}} f < +\infty$ (`(⨅ z, f z) < ⊤`).

---

### 3. Additional Reading Notes on Source Proofs

The following two points do not affect any theorem statements in `arXiv:2504.07451v1` and are noted only for clarity when comparing the Lean proofs with `main.tex`:

1. **Proof of $(\mathtt{STLC} + N_1) \Rightarrow (\mathtt{TLC})$ (Section 4.1, lines 933–948)**: The theorem statement is completely true (`IsSTLCAt.isTLCAt`). In the contrapositive argument at lines 945–947, the inequality $f(x_n) \leq y$ for all $y \in f(\mathcal{X})$ and $n$ sufficiently large holds when $f$ does not attain its global infimum; when $f$ does attain its global infimum at some $y_0$ with $f(y_0) < f(x)$, a sequence converging to $x$ can be chosen with $f(x_n) = \inf_{\mathcal{X}} f = f(y_0)$ (matching the case split in lines 920–932).
2. **Index signature in `lemma:subnet` (Section 4.1, line 774)**: The statement writes $\phi : I \to \mathbb{N}$ where $x(\phi(n))$ in lines 774, 781, and 784 requires $\phi : \mathbb{N} \to I$ (formalized in `exists_monotone_subseq_of_tendsto` and `exists_strictMono_subseq_of_tendsto`).

## Source & Attribution

- **Title**: *Continuity conditions weaker than lower semi-continuity*
- **Author(s)**: Jacob Westerhout, Xin Guo, Hien Duy Nguyen
- **Copyright**: Copyright © 2025 Jacob Westerhout, Xin Guo, Hien Duy Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.07451 (`arXiv:2504.07451v1`, submitted 2025-04-10); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All definitions, equivalences, implications, counterexamples, and Appendix results from `main.tex` are formalized inside `namespace Papers.arxiv_2504_07451` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external axioms or conjectures.

Two minor statement discrepancies in the preprint (trivial nets on non-$T_1$ spaces in `DSC` implications, and the $f \equiv +\infty$ edge case for `(BS)LSCA` and `UB(S)LSCA`) are shown not to hold as stated via counterexample and proved in amended form; see `## Formalization Notes` for details. In addition, the four external PDF figure files (`fig1.pdf`–`fig4.pdf`) referenced by `\includegraphics` in `main.tex` are not present in the staged arXiv source archive, so all implication and counterexample claims are verified directly against the prose, formulas, and Appendix of `main.tex`.

## The 27 Continuity Conditions

For a topological space $X$ and a function $f : X \to \overline{\mathbb{R}}$ (`EReal`), the 27 conditions are formalized in [`Defs.lean`](Papers/arxiv_2504_07451/Defs.lean):

| # | Condition | Pointwise Predicate | Global Predicate |
|:-: |:--- |:--- |:--- |
| 1 | Lower semi-continuous (`LSC`) | `IsLSCAt` | `IsLSC` |
| 2 | Sequentially lower semi-continuous (`SLSC`) | `IsSLSCAt` | `IsSLSC` |
| 3 | Lower pseudo-continuous (`LPC`) | `IsLPCAt` | `IsLPC` |
| 4 | Sequentially lower pseudo-continuous (`SLPC`) | `IsSLPCAt` | `IsSLPC` |
| 5 | Weakly lower continuous (`WLC`) | `IsWLCAt` | `IsWLC` |
| 6 | Sequentially weakly lower continuous (`SWLC`) | `IsSWLCAt` | `IsSWLC` |
| 7 | Lower quasi-continuous (`LQC`) | `IsLQCAt` | `IsLQC` |
| 8 | Sequentially lower quasi-continuous (`SLQC`) | `IsSLQCAt` | `IsSLQC` |
| 9 | Partially lower continuous (`PLC`) | `IsPLCAt` | `IsPLC` |
| 10 | Sequentially partially lower continuous (`SPLC`) | `IsSPLCAt` | `IsSPLC` |
| 11 | Submonotone (`SM`) | `IsSMAt` | `IsSM` |
| 12 | Lower monotone (`LM`) | `IsLMAt` | `IsLM` |
| 13 | Lower semi-continuous from above (`LSCA`) | `IsLSCAAt` | `IsLSCA` |
| 14 | Decreasing semi-continuous (`DSC`) | `IsDSCAt` (`IsNonTrivDSCAt`) | `IsDSC` (`IsNonTrivDSC`) |
| 15 | Sequentially decreasing semi-continuous (`SDSC`) | `IsSDSCAt` | `IsSDSC` |
| 16 | Regular global infimum (`RGI`) | `IsRGIAt` | `IsRGI` |
| 17 | Inf-sequentially lower semi-continuous (`ISLSC`) | `IsISLSCAt` | `IsISLSC` |
| 18 | Quasi-regular global infimum (`QRGI`) | `IsQRGIAt` | `IsQRGI` |
| 19 | Sequentially quasi-regular global infimum (`SQRGI`) | `IsSQRGIAt` | `IsSQRGI` |
| 20 | Uniformly below lower semi-continuous from above (`UBLSCA`) | — | `IsUBLSCA` |
| 21 | Uniformly below sequentially lower semi-continuous from above (`UBSLSCA`) | — | `IsUBSLSCA` |
| 22 | Below lower semi-continuous from above (`BLSCA`) | `IsBLSCAAt` | `IsBLSCA` |
| 23 | Below sequentially lower semi-continuous from above (`BSLSCA`) | `IsBSLSCAAt` | `IsBSLSCA` |
| 24 | Transfer lower continuous (`TLC`) | `IsTLCAt` | `IsTLC` |
| 25 | Sequentially transfer lower continuous (`STLC`) | `IsSTLCAt` | `IsSTLC` |
| 26 | Transfer weakly lower continuous (`TWLC`) | `IsTWLCAt` | `IsTWLC` |
| 27 | Sequentially transfer weakly lower continuous (`STWLC`) | `IsSTWLCAt` | `IsSTWLC` |

## Module Structure

- [`../arxiv-2504.07451.lean`](Papers/arxiv_2504_07451/): Root umbrella module re-exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2504_07451/Defs.lean): Section 2 preliminaries (`IsNonTrivialPreorder`, `IsEventuallyConst`, `IsMinimizingSeq`, `IsMinimizingNet`, `argmin`, `IsJump`, `IsJumpPoint`, `HasJumpAt`, `HasJump`), jump examples (`noJumpEx`, `jumpEx`), all 27 continuity conditions, and `EReal` filter/semicontinuity API (including bridges to Mathlib `LowerSemicontinuous` and `IsLowerPseudocontinuous`).
- [`Equivalences.lean`](Papers/arxiv_2504_07451/Equivalences.lean): Section 2.2 characterizations (4-way `isTWLCAt_tfae`, closedness and sequential closedness of range-indexed epigraphs and sublevel sets for `LPC` and `SLPC`, minimizing-net characterizations of `QRGI` and `RGI`, countability of jumps `countable_jumps` and `isPLC_iff_countable_jumps_and`) and Section 4.1 subnet/subsequence extraction lemmas (`exists_strictAnti_subnet_of_tendsto_iInf`, `exists_strictAnti_subnet_of_tendsto_iInf_real`, `exists_monotone_subseq_of_tendsto`, `exists_strictMono_subseq_of_tendsto`).
- [`PointwiseImplications.lean`](Papers/arxiv_2504_07451/PointwiseImplications.lean): Section 4.1 pointwise implications (unconditional, first-countable `N₁`, absence of jumps, convergent minimizing sequence/net, `N₁*`, empty `argmin`, and repaired `DSC` and `(BS)LSCA` theorems).
- [`GlobalImplications.lean`](Papers/arxiv_2504_07451/GlobalImplications.lean): Section 4.2 global implications over the entire domain, including `UBLSCA`/`UBSLSCA` implications and global convergent minimizing sequence/net theorems.
- [`CounterexamplesPart1.lean`](Papers/arxiv_2504_07451/CounterexamplesPart1.lean): Explicit counterexamples to the two source discrepancies (`erratum1Fun` on `IndiscreteBool` and `erratum2Fun`) and Section 4.3 counterexamples 1–6 (`SLSC ⇏ TWLC`, `WLC ⇏ STLC`/`ISLSC`, `LQC ⇏ SWLC`, `LPC ⇏ SLSC`, `LM ⇏ STWLC` on the quotient `(ℝ × ℕ)/({0} × ℕ)`, and `UBLSCA ⇏ SDSC`).
- [`CounterexamplesPart2.lean`](Papers/arxiv_2504_07451/CounterexamplesPart2.lean): Section 4.3 counterexamples 7–12 (`RGI`/`BLSCA ⇏ UBSLSCA`, `ISLSC ⇏ BSLSCA` on `WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`, `TLC ⇏ SQRGI`, `PLC ⇏ SLQC`, `SM ⇏ SPLC`, and `QRGI ⇏ SQRGI` on `CocountableReal × ℝ`).
- [`KnownResults.lean`](Papers/arxiv_2504_07451/KnownResults.lean): Additional separating witnesses (`spikeZeroEx`, `twlcNotQrgiEx`, `stwlcNotTwlcEx`, `twlcNotLqcEx`), counterexample summary theorems (`not_imp_of_cex1`–`not_imp_of_cex12`), and all 51 Appendix implications and separations (`knownResult_01`–`knownResult_51`).

# Compositional symbolic execution semantics

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

For each trace, a path condition determines which initial states can follow it, and a substitution determines the final state. The Lean development proves this correspondence for traces and lifts it to nondeterministic programs. It also proves operational soundness and the box and diamond precondition results. **Operational completeness (Theorem 4) remains open in this translation.** The [formalization notes](#formalization-notes) explain the distinction.

## Source & Attribution

- Erik Voogd, Åsmund Aqissiaq Arild Kløvstad, Einar Broch Johnsen and Andrzej Wąsowski, [*Compositional symbolic execution semantics*](https://doi.org/10.1016/j.tcs.2025.115263), *Theoretical Computer Science* 1044 (2025), 115263. Copyright © 2025 the authors.
- Åsmund Kløvstad, [*Aqissiaq/ICTAC-DenotSymbEx: TCS Revision*](https://doi.org/10.5281/zenodo.14698419), Zenodo (2025). This is the Rocq development cited on p. 3 of the article, at [revision `dc73ccc`](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/tree/dc73cccea813a53b40717a48d5f77c72298d87e2).
- Both sources are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) and provided without warranties under [section 5](https://creativecommons.org/licenses/by/4.0/legalcode#s5).
- This AI-assisted adaptation builds on [Sophie’s Lean port](https://github.com/heartpunk/formalized-papers/tree/c3a96ce507d695338cd4618c2616de747c61b635/TCS). It translates the authors’ definitions and proofs into Lean 4, makes two assumptions explicit, and adds checked counterexamples. No endorsement by the original authors is implied. The Lean package and documentation are released under [Apache 2.0](LICENSE). The original port’s [MIT notice](#original-lean-port) is retained below.

## Main Results

The modules live in [`Papers/compositional_symbolic_execution_semantics/`](Papers/compositional_symbolic_execution_semantics/). Declaration names below omit the shared `Papers.compositional_symbolic_execution_semantics` prefix.

| Paper | Lean modules | What to inspect |
| --- | --- | --- |
| §§2–3, Lemmas 1–3 | `Expr`, `Maps`, `Syntax`, `Utils` | Expression and Boolean substitution in `comp_sub`, `comp_subB`, and composition in `compose_sub_spec` |
| §3, Lemmas 4–5 and Theorem 1 | `Traces` | `trace_correspondence` characterizes successful execution by `PC` and `Sub` |
| §4, Lemma 6 and Proposition 1 | `TraceDL` | `TraceDL.box_weakest_precond`, `TraceDL.diamond_weakest_precond`, and the four box rules |
| §5, Lemmas 7–9 | `Programs`, `Deterministic` | `unfolding_iterations`, `choice_distributes`, `encoding_deterministic`, `traces_of_correspondence` |
| §6, Lemma 10 and Theorem 2 | `Programs` | `denotS` collects symbolic branches. `SE_complete` and `SE_correct` relate them to concrete outcomes in both directions |
| §7, Lemma 11, Corollary 1 and Theorem 3 | `Operational` | `canonical_soundness_step`, `canonical_soundness`, `soundness` |
| §7, Propositions 2–3 and Theorem 4 | `Operational`, `Gap` | `canonical_SE_step`, `prop2Test`, `noPrg`, `noBAnd`, and the limitations below |
| §8, Theorems 5–6 and Corollary 2 | `ProgramDL` | `ProgramDL.box_weakest_precond`, `ProgramDL.diamond_weakest_precond`, `ProgramDL.arbitrary_precond` |

`assignmentWitness` in `Examples.lean` instantiates Theorems 1–3 and 5–6 on the same run. Assigning `x := 1` changes a zero store and makes the previously false postcondition `1 ≤ x` true.

## Formalization Notes

**Scope.** The package follows the expression language in the journal’s Rocq development. Variables are byte strings, valuations are total maps to natural numbers, and expressions use constants, variables and addition. Comparisons use `≤`. This instantiates the general signatures of §2. The results cover the artifact’s syntax, including choice and finite iteration. The examples with integer division and remainder fall outside this instance. `Classical.choice` enters the loop determinism and diamond arguments.

**Order of composition.** In §3.1, `(σ ⋆ τ)(x) = σ(τ(x))`. Proposition 2 on p. 12 prints `σ′ = σ₁ ⋆ σ`, while its proof uses `σ′ = σ ⋆ σ₁`. The difference matters even for one assignment. Start with `σ(x) = 0` and execute `x := 1`. The result maps `x` to `1`, but `(σ₁ ⋆ σ)(x) = σ₁(0) = 0` for every substitution `σ₁`. The theorem `prop2Test` checks this example. The port follows the proof’s order in the **one-step** result `canonical_SE_step`. The Rocq source [aborts the converse one-step lemma](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/blob/dc73cccea813a53b40717a48d5f77c72298d87e2/Operational.v#L223-L238).

**Syntax and semantics.** The journal artifact postulates associativity as equality of raw syntax trees. The port gives each proposition a name and takes it as an explicit premise in the affected proofs. The separate file `Gap.lean` shows why neither premise has a witness.

- `noPrg` refutes `NonDet.prgAssoc` (Rocq `Prg_assoc`). With three copies of `PSkip`, equality of the left children would identify `PSkip` with a sequence. The proof of `while_T` uses this premise for the residual program in Proposition 3(iii).
- `noBAnd` refutes `bAndAssoc` (Rocq `BAnd_assoc`). With three copies of `BTrue`, equality of the left children would identify `BTrue` with a conjunction. The assertion case of `compose_step` uses this premise. It propagates through `SE_canonical`, `seq_canonical`, `loop_complete` and `completeness`.

Thus the conditional declarations record how the mechanization proceeds. They cannot establish Proposition 3(iii) or Theorem 4 unconditionally. The counterexamples concern raw tree equality. They leave open what can be proved by comparing residual programs up to reassociation and path conditions by their satisfying valuations. Theorem 3 already compares path conditions by denotation and needs neither premise. The program correspondence in Theorem 2 and the §8 results are independent of the operational completeness proof.

## Verification

Run these commands from `journals/compositional-symbolic-execution-semantics/` with the pinned Lean toolchain.

```sh
lake exe cache get
lake build --no-ansi -q
lake exe runLinter --no-build Papers.compositional_symbolic_execution_semantics
lake exe module-system Papers.compositional_symbolic_execution_semantics
lake exe axioms --root Papers
```

To review §7, start with the statements of `soundness` and `completeness` in [Operational.lean](Papers/compositional_symbolic_execution_semantics/Operational.lean). The axiom audit alone cannot detect an impossible local hypothesis. Compare the hypotheses with [Gap.lean](Papers/compositional_symbolic_execution_semantics/Gap.lean), then see [Examples.lean](Papers/compositional_symbolic_execution_semantics/Examples.lean) for a concrete witness to the independent results.

## Original Lean port

```text
MIT License

Copyright (c) 2026 Sophie (heartpunk)

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

```

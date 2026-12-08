# A Proof of the Schröder–Bernstein Theorem in ACL2 (`arXiv:2507.19008`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of Grant Jurgensen, *"A Proof of the
Schröder–Bernstein Theorem in ACL2"* (`arXiv:2507.19008`).

## Source & Attribution

- **Title**: *A Proof of the Schröder-Bernstein Theorem in ACL2*
- **Author(s)**: Grant Jurgensen
- **Copyright**: Copyright © 2025 Grant Jurgensen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19008 (`arXiv:2507.19008v1`); DOI:
  https://doi.org/10.4204/EPTCS.423.3; EPTCS 423, 2025, pp. 36–45
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, and theorem from Section 2 (`informal.tex`) and Section 3
(`formal.tex`) of `arXiv:2507.19008` is formalized completely with zero `sorry`s and using only the
standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`:

- **Section 2 (The Informal Proof)**: Disjoint union transition map $\tau = f \sqcup g$, chain
  preorder $\sqsubseteq$, equivalence closure and partition into chains, identification with
  connected components of an injective functional graph (`Dynamics.funcGraphComp`), equivalence of
  initiality and $\sqsubseteq$-minimality, uniqueness of initial elements, trichotomy/four-way
  taxonomy of chains (finite cycles, two-sided $\mathbb{Z}$-chain non-stoppers, $P$-stoppers, and
  $Q$-stoppers), preorder/partial-order/equivalence properties on chains, countability of infinite
  chains, and bijectivity of the piecewise witness $h$.
- **Sections 3.1–3.2 (Setup and Function Inverses)**: Arbitrary predicates `P Q : Set α` and total
  maps `f g : α → α` with `Set.MapsTo` and `Set.InjOn`, together with the `definverse` schema
  (`IsDomInverse`, `domInverse`, `inDomImage`) instantiated for `f` and `g`.
- **Section 3.3 (The Theory of Chains)**: Tagged chain elements `ChainElem α = Bool × α` (allowing
  $P$ and $Q$ to overlap), validity predicate `chainElemp`, step maps `chainStep`/`chainSteps`,
  reachability preorder `chainLe`, equivalence `chainEq`, initiality `initialp` vs. `initialpAlt`,
  minimality theorem `chainLe_of_initialp`, `initialWrt`, chosen initial element `getInitial`,
  `existsInitial`, and $Q$-stopper predicate `inQStopper`.
- **Section 3.4 (The Bijective Witness)**: Non-computable witness `sbWitness`, inverse-existence
  theorems (`inGImagep_of_inQStopper`, `inFImagep_of_not_inQStopper`), chain preservation
  `chainEq_sbWitness`, codomain membership, injectivity, surjectivity, and `Set.BijOn` for
  `sbWitness`, plus non-degenerate concrete witnesses (`witness_all_chain_categories` and
  `witness_overlapping_acl2_sets`).

## Section-to-Module Mapping

| Source section / label | Lean module | Key declarations |
| :--- | :--- | :--- |
| Top-level export | `Papers/arxiv_2507_19008.lean` | Umbrella importing all four submodules |
| Sec. 2 (`\label{sec:informal}`, `informal.tex`) | `Papers/arxiv_2507_19008/Informal.lean` | `chainTau`, `ChainOrder`, `chainRel`, `chainOf`, `isPartition_range_chainOf`, `IsInitialElement`, `IsMinimalElement`, `initialElement_unique`, `chain_classification`, `chainOrder_antisymm_of_isInfiniteChain`, `chainOrder_symm_of_isCyclicChain`, `informalWitness`, `schroeder_bernstein_informal` |
| Sec. 3.1–3.2 (`\label{subsec:formal-setup}`, `formal.tex`) | `Papers/arxiv_2507_19008/Inverses.lean` | `IsDomInverse`, `domInverse`, `inDomImage`, `isFInverse`, `fInverse`, `inFImagep`, `isGInverse`, `gInverse`, `inGImagep` |
| Sec. 3.3 (`\label{subsec:formal-chains}`, `formal.tex`) | `Papers/arxiv_2507_19008/Chains.lean` | `ChainElem`, `chainElemp`, `chainStep`, `chainSteps`, `chainLe`, `chainEq`, `initialp`, `initialpAlt`, `chainLe_of_initialp`, `initialWrt`, `getInitial`, `existsInitial`, `inQStopper` |
| Sec. 3.4 (`\label{subsec:formal-witness}`, `formal.tex`) | `Papers/arxiv_2507_19008/Witnesses.lean` | `sbWitness`, `inGImagep_of_inQStopper`, `inFImagep_of_not_inQStopper`, `chainEq_sbWitness`, `mem_cod_sbWitness_of_mem`, `sbWitness_injOn`, `existsSbInverse_of_mem`, `sbWitness_bijOn`, `schroeder_bernstein_acl2`, `witness_all_chain_categories`, `witness_overlapping_acl2_sets`, `chainOrder_not_symm_and_not_antisymm`, `cardinal_le_antisymm_of_schroeder_bernstein` |

## Formalization Notes

None.

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2507_19008'`

## Related formalizations

- **Companion ACL2 formalization (Grant Jurgensen)** ([https://github.com/acl2/acl2](https://github.com/acl2/acl2)) — Original ACL2 formalization referenced in arXiv:2507.19008; this Lean 4 package is an independent AI-generated formalization from the paper.

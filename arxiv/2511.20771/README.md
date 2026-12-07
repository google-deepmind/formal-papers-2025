# Exploiting Low Scanwidth to Resolve Soft Polytomies (`arXiv:2511.20771`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of every compiled definition, lemma, algorithm, proposition,
and theorem in *Exploiting Low Scanwidth to Resolve Soft Polytomies* by Sebastian Bruchhold and
Mathias Weller (`arXiv:2511.20771v1`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Exploiting Low Scanwidth to Resolve Soft Polytomies*
- **Author(s)**: Sebastian Bruchhold, Mathias Weller
- **Copyright**: Copyright © 2025 Sebastian Bruchhold, Mathias Weller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20771v1 (`arXiv:2511.20771v1`, November 25, 2025); SOFSEM 2026 extended abstract DOI: https://doi.org/10.1007/978-3-032-17801-5_25
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

This formalization covers **100%** of the compiled mathematical statements in
`main.tex` (`arXiv:2511.20771v1`, main text and appendix), including both:

1. **Abstract graph-theoretic statements** over arbitrary finite vertex types `V` (`[DecidableEq V]`,
   and `[Infinite V]` where fresh vertex allocation is required for resolutions and gadgets).
2. **Concrete multi-tape Turing-machine complexity bounds** (`DecidableInExpTime` and `FPT`)
   on `Cslib.Complexity.Graph` using `CslibFrontier` for **Proposition 1 (`prop:stc`)** and
   **Theorem 1 (`thm:stc`)**, including polynomial-time executable implementations of all five
   reduction stages (vertex stretching, exhaustive in-splitting, excess-leaf pruning, root
   attachment, and tree-extension canonicalization) and Algorithm 1.

All declarations live inside `namespace Papers.arxiv_2511_20771` under `Papers/arxiv_2511_20771/`
and are exported via `Papers/arxiv_2511_20771.lean`.

## Statement Map (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2511_20771` | Module |
| :--- | :--- | :--- |
| Preliminaries: Digraphs, Phylogenetic Networks, Scanwidth (`main.tex:387-467`) | `FinDigraph`, `FinDigraph.IsNetwork`, `FinDigraph.IsTree`, `FinDigraph.IsBinary`, `IsTreeExtension`, `gwSet`, `hwSet`, `scanwidthOf`, `scanwidth`, `IsCanonicalTreeExtension` | `Defs`, `DAGBasics`, `TreeExtension` |
| Definitions 1–3: Out-splitting, In-splitting, Binary Resolutions (`main.tex:481-518`) | `IsOutSplitStep`, `IsInSplitStep`, `IsBinaryOutResolution`, `IsBinaryInResolution`, `IsBinaryResolution` | `Defs`, `Resolutions`, `InResolution` |
| Definitions 4–5 (`def:fdsd`): Leaf-respecting Isomorphism, Firm & Soft Display (`main.tex:525-548`) | `IsLeafRespectingIso`, `FirmlyDisplays`, `SoftlyDisplays` | `Defs` |
| Problem 1 (`prob:stc`): Soft Tree Containment (`main.tex:555-558`) | `STCInstance`, `SoftTreeContainment` | `Theorem1` |
| Assumption 1 (`as:NTGamma`): Root-attached Binary Network & Canonical Tree Extension (`main.tex:590-599`) | `BinNetSetup`, `BinNetInstance`, `BinNetSoftTreeContainment` | `Defs`, `ListDP` |
| Definitions 6–9: Generalized Reachability, Downward-closed Subforest & Top-arc Set, Eventually Arc-disjoint Paths, Soft Pseudo-embedding (`main.tex:605-672`) | `FinDigraph.StrictReaches`, `ExtStrictReaches`, `IsDownwardClosedSubforest`, `IsTopArcSetFor`, `EventuallyArcDisjoint`, `IsSoftPseudoEmbedding` | `Defs` |
| Lemma 1 (`lem:sdiffspe`): Soft Display iff Soft Pseudo-embedding (`main.tex:674-677, 1139-1220`) | `softlyDisplays_iff_exists_softPseudoEmbedding` | `SoftPseudoEmbedding` |
| Definition 10: Signature and Valid Signature (`main.tex:757-767`) | `IsSignature`, `IsValidSignature` | `Defs` |
| Lemma 2 (`lem:vsigbound`): Valid Signature Count Bound (`main.tex:773-777, 1222-1246`) | `card_validSignatures_le` | `ValidSignatureBound` |
| Lemma 3 (`lem:vsigleaf`): Unique Valid Signature at a Leaf (`main.tex:788-792, 1248-1255`) | `isValidSignature_leaf_iff`, `existsUnique_validSignature_leaf` | `SignatureLemmas` |
| Lemma 4 (`lem:vsigHW`): Valid Signature Decomposition for `HW_v(Γ)` (`main.tex:802-815, 1257-1294`) | `isValidSignature_HW_iff` | `SignatureLemmas` |
| Algorithm 1 (`alg:stc`): `SolveSTC` and `PopulateGWS` (`main.tex:817-880`) | `populateGWS`, `combineHWS`, `computeGWS`, `solveSTC`, `solveSTCPad` | `SignatureDP`, `ListDP` |
| Lemma 5 (`lem:vsigGW`): Three-Case Characterization for `GW_v(Γ)` (`main.tex:891-921, 1296-1369`) | `isValidSignature_GW_iff` | `SignatureGW` |
| Lemma 6 (`lem:vsigtoparc`): Root-Child Valid Signature Criterion (`main.tex:926-934, 1371-1386`) | `softlyDisplays_iff_exists_validSignature_topArc` | `SignatureLemmas` |
| Proposition 1 (`prop:stc`): Binary-Network STC Correctness & `O*(2^(Δ⁺(T)·(sw+1)·log₂(4·sw+4)))` Time (`main.tex:938-959`) | `solveSTC_eq_true_iff`, `card_dp_tables_le`, `solveSTCPad_eq_true_iff`, `BinNetSoftTreeContainment_decidableInExpTime`, `BinNetSoftTreeContainment_mem_FPT` | `SignatureDP`, `ListDPCorrect` |
| Definition 11 (`def:str`, `def:strfull`): Vertex & Network Stretching (`main.tex:994-1001, 1390-1429`) | `GadgetVert`, `stretchVertexWith`, `IsStretchStep`, `IsStretched`, `stretchNetwork` | `StretchGadget` |
| Lemma 11 (`lem:strfdiffoutfd`, Appendix): `str(N)` Firmly Displays `T` iff Some Binary Out-Resolution Does (`main.tex:1434-1486`) | `firmlyDisplays_stretch_iff_exists_binaryOutResolution` | `StretchDisplay` |
| Lemma 7 (`lem:strsd`): Stretching Preserves Soft Display (`main.tex:1040-1048, 1489-1512`) | `softlyDisplays_iff_of_isStretched`, `softlyDisplays_iff_stretchNetwork` | `StretchDisplay` |
| Lemma 8 (`lem:binressd`): In-Resolution Preserves Firm & Soft Display (`main.tex:1054-1060, 1514-1534`) | `firmlyDisplays_iff_of_binaryInResolution`, `softlyDisplays_iff_of_binaryInResolution` | `InResolutionDisplay` |
| Lemma 9 (`lem:swstr`): `sw(str(N)) ≤ sw(N) + 2 · Δ⁺(N)` (`main.tex:1065-1068, 1536-1574`) | `exists_treeExtension_isStretched_le`, `scanwidth_le_of_isStretched`, `scanwidth_stretchNetwork_le` | `StretchScanwidth` |
| Lemma 10 (`lem:swin`): In-Splitting Does Not Increase Scanwidth (`main.tex:1070-1073, 1576-1607`) | `exists_treeExtension_inSplits_le`, `scanwidth_le_of_inSplits`, `scanwidth_le_of_binaryInResolution` | `InResolution` |
| Theorem 1 (`thm:stc`): General STC in `O*(2^(O(Δ⁺(T)·k·log k)))` Time with `k = sw_N(Γ) + Δ⁺(N)` (`main.tex:1076-1101`) | `theorem_1_stc`, `reduceSTC_spec`, `SoftTreeContainment_decidableInExpTime`, `SoftTreeContainment_mem_FPT` | `Theorem1` |
| Figure 1 (`fig:exampleABCD`) & Non-Binary Joint Witnesses (`main.tex:269-337`) | `fig1_softlyDisplays_D`, `fig1_not_firmlyDisplays_D`, `fig1BinNetSetup`, `fig1BinNetInstance_mem`, `nonBinNet_maxOutDeg`, `nonBinNet_not_isBinary`, `nonBinSTCInstance_mem` | `Witnesses` |

## Upstream Declarations Reused

- **`Mathlib`**: `Finset`, `Relation.ReflTransGen`, `Relation.TransGen`, `Equiv.Perm`,
  `Nat.log`, `Real.logb`, `Set.InjOn`, `Set.SurjOn`, `Function.Injective`.
- **`Cslib`**: `Cslib.Complexity.Graph`, `Cslib.PolynomiallyBounded`,
  `Cslib.polynomiallyBounded_iff_le`.
- **`CslibFrontier`**:
  - Multi-tape Turing-machine complexity classes: `Turing.MultiTapeTM.ComputableInPolyTime`,
    `Turing.MultiTapeTM.DecidableInExpTime`, `Turing.MultiTapeTM.FPT`,
    `DecidableInExpTime.of_computableInPolyTime_pad`, `DecidableInExpTime.mem_FPT`.
  - Encodings & polynomial-time combinators: `encGraph`, `encNat`, `encUnary`, `encBool`,
    `encPair`, `encList`, `encOption`, `enc_structure`, `length_encPair`,
    `Graph.computableInPolyTime_distinctVertices`, `Graph.length_vertices_add_length_edges_le_encGraph`,
    `ComputableInPolyTime.foldlWith`, `ComputableInPolyTime.iterate`,
    `ComputableInPolyTime.filterWithInput`, `ComputableInPolyTime.mapWithInput`,
    `ComputableInPolyTime.anyWithInput`, `ComputableInPolyTime.findWithInput`,
    `ComputableInPolyTime.optionElimWithInput`, `ComputableInPolyTime.unary_log_two`.

## Module Structure (`Papers/arxiv_2511_20771/`)

- **Core definitions & DAG/tree-extension foundations**: `Defs`, `DAGBasics`, `TreeExtension`,
  `TreeExtOps`, `Resolutions`, `CladeContraction`.
- **Binary-network soft pseudo-embeddings & signature DP (Section 2.1)**:
  `SoftPseudoEmbeddingForward`, `SoftPseudoEmbedding`, `ValidSignatureBound`, `SignatureLemmas`,
  `SignatureGW`, `SignatureDP`.
- **In-resolution & stretching gadget theory (Section 2.2 & Appendix)**:
  `InResolution`, `InResolutionDisplay`, `StretchGadget`, `StretchCommute`, `StretchScanwidth`,
  `StretchSwitchRouting`, `StretchUpperTriangle`, `StretchRouting`, `StretchOutSplit`,
  `StretchEmbedLift`, `StretchDisplayFwd`, `StretchDisplay`, `ExcessLeaves`.
- **Multi-tape Turing-machine algorithms & reductions**:
  `ListGraph`, `ListDP`, `ListDPCorrect`, `PolyReduceGadget`, `PolyReduceStretch`,
  `PolyReduceInSplit`, `PolyReducePrune`, `Theorem1`.
- **Non-degenerate ground witnesses**: `Witnesses`.
- **Top-level export**: `Papers/arxiv_2511_20771.lean`.

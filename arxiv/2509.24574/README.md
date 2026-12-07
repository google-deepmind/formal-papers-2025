# Whittaker Modules over the Loop Virasoro Algebra (`arXiv:2509.24574v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhiqiang Li, Shaobin Tan, and Qing Wang, *Whittaker modules over the loop
Virasoro algebra* (`arXiv:2509.24574v1`, compiled source:
`Whittaker-mod-Li-Tan-Wang.tex`).

All definitions, proofs, repairs, and refutations are formalized strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

* **Formalized content**: every sound definition, construction, lemma, proposition, theorem, and
  corollary across Sections 2–5 of `arXiv:2509.24574v1` is formalized and proved without `sorry`:
  * Section 2: general Whittaker pairs, universal Whittaker modules $W(\mathfrak{a}, \phi)$,
    Lemmas 2.1 and 2.2 proved unconditionally under joint local
    nilpotency, loop Witt algebra $\mathfrak{g} = \mathcal{W} \otimes \mathcal{A}$, and subalgebras
    $\mathfrak{g}_{\ge N}$ ($N \ge 1$) and $\mathfrak{g}_{-1}$.
  * Section 3: exp-polynomial functionals $\mathcal{E} \subseteq \mathcal{A}^*$, annihilators
    $\mathrm{Ann}(\phi)$, PBW bases and principal total order $\succ$, and the simplicity criterion
    for $W(\mathfrak{g}_{\ge N}, \psi)$ (**Theorem 3.3**).
  * Section 4: PBW support analysis and simplicity criterion for $W(\mathfrak{g}_{-1}, \varphi)$
    (**Theorem 4.1**), together with explicit annihilator Whittaker
    vectors (**Proposition 4.7**).
  * Section 5: loop Virasoro algebra $\mathfrak{L} = \mathrm{Vir} \otimes \mathcal{A}$, simplicity
    criteria for $W(\mathfrak{L}_{\ge N}, \phi)$ (**Theorem 5.5**)
    and $W(\mathfrak{L}_{\le -N}, \phi)$ (**Remark 5.1**), annihilator Whittaker vectors
    (**Corollary 5.6**), and universal Whittaker modules over $\widehat{\mathfrak{sl}_2}$
    (**Proposition 5.8**; repaired **Proposition 5.9**).
* **Statement discrepancy repaired**: literal **Proposition 5.9** is refuted
  under standard Lean axioms and proved in sharp repaired form (see
  [Formalization Notes](#formalization-notes)).
* **Irreparably false remark**: **Remark 5.10** (`.tex:1255–1266`, on the extended affine Kac–Moody
  algebra $\widetilde{\mathfrak{sl}_2}$) is false under both $\iff \phi \in \mathcal{E}$ and the
  sign-flipped $\iff \phi \notin \mathcal{E}$ (see [Formalization Notes](#formalization-notes)).
* **Expository / open remarks**: **Remark 4.8** (`.tex:1050–1054`) poses an open exhaustion question
  without a theorem claim; **Remark 5.7** (`.tex:1214–1221`) summarizes `[LGZ]` for $Vir_{\ge N}$
  for comparison.

## Source & Attribution

- **Title**: *Whittaker modules over the loop Virasoro algebra*
- **Author(s)**: Zhiqiang Li, Shaobin Tan, Qing Wang
- **Copyright**: Copyright © 2025 Zhiqiang Li, Shaobin Tan, Qing Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.24574 (`arXiv:2509.24574v1`); arXiv math.RT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Mathematical Content |
| :--- | :--- |
| [../arxiv_2509_24574.lean](Papers/arxiv_2509_24574/) | Umbrella re-exporting all 18 leaf modules |
| [ExpPolynomial.lean](Papers/arxiv_2509_24574/ExpPolynomial.lean) | $\mathcal{A}$-action on $\mathcal{A}^*$, $\mathrm{Ann}(\phi)$, $\mathcal{E}$, Lemmas 3.1–3.2 |
| [WhittakerGeneral.lean](Papers/arxiv_2509_24574/WhittakerGeneral.lean) | Whittaker pairs, universal Whittaker modules $W(\mathfrak{a}, \phi)$, Lemma 2.1, Lemma 2.2 |
| [LoopWitt.lean](Papers/arxiv_2509_24574/LoopWitt.lean) | Polynomial Witt $\mathcal{W}$, loop Witt $\mathfrak{g}$, $\mathfrak{g}_{\ge N}$, $\mathfrak{g}_{-1}$, PBW invariants & $\succ$ |
| [PBWAction.lean](Papers/arxiv_2509_24574/PBWAction.lean) | Relative PBW basis $B(\mathfrak{a}, \varphi)$ and shifted Leibniz commutator expansions |
| [Section3Setup.lean](Papers/arxiv_2509_24574/Section3Setup.lean) | PBW basis for $W(\mathfrak{g}_{\ge N}, \psi)$, Proposition 3.4, Proposition 3.10 |
| [Section3PBW.lean](Papers/arxiv_2509_24574/Section3PBW.lean) | Shifted action formulas on PBW basis vectors and Lemma 3.5 |
| [Section3.lean](Papers/arxiv_2509_24574/Section3.lean) | Proposition 3.6 |
| [Section3Main.lean](Papers/arxiv_2509_24574/Section3Main.lean) | Propositions 3.7–3.9; Theorem 3.3 |
| [Section4.lean](Papers/arxiv_2509_24574/Section4.lean) | PBW setup for $(\mathfrak{g}, \mathfrak{g}_{-1})$ and Proposition 4.2 |
| [Section4PBW.lean](Papers/arxiv_2509_24574/Section4PBW.lean) | PBW weight decrease and degree-$0$ action for $W(\mathfrak{g}_{-1}, \varphi)$ |
| [Section4Main.lean](Papers/arxiv_2509_24574/Section4Main.lean) | Lemmas 4.3–4.4; Propositions 4.5–4.7; Theorem 4.1 |
| [LoopVirasoroSetup.lean](Papers/arxiv_2509_24574/LoopVirasoroSetup.lean) | Loop Virasoro $\mathfrak{L}$, involution, $\mathfrak{L}_{\ge N}$, $\mathfrak{L}_{\le -N}$, PBW bases |
| [LoopVirasoroProps.lean](Papers/arxiv_2509_24574/LoopVirasoroProps.lean) | Proposition 5.2; Proposition 5.3 for $W(\mathfrak{L}_{\ge N}, \phi)$ |
| [LoopVirasoro.lean](Papers/arxiv_2509_24574/LoopVirasoro.lean) | Remark 5.1; Corollary 5.4; Theorem 5.5; Corollary 5.6 |
| [AffineSl2Setup.lean](Papers/arxiv_2509_24574/AffineSl2Setup.lean) | $\mathfrak{sl}_2(\mathbb{C})$, trace form, $\widehat{\mathfrak{sl}_2}$, Whittaker pair and PBW basis |
| [AffineSl2PBW.lean](Papers/arxiv_2509_24574/AffineSl2PBW.lean) | PBW bi-degree invariants and shifted raising action for $W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})$ |
| [AffineSl2.lean](Papers/arxiv_2509_24574/AffineSl2.lean) | Proposition 5.8; Proposition 5.9 (disproofs + sharp repair) |
| [AffineSl2Ext.lean](Papers/arxiv_2509_24574/AffineSl2Ext.lean) | Extended $\widetilde{\mathfrak{sl}_2}$, $\mathrm{expTailDual} \notin \mathcal{E}$, Remark 5.10 disproofs |

## Source-to-Lean Correspondence

| Source Item (`.tex` line) | Lean Declaration(s) |
| :--- | :--- |
| Defs: Whittaker pair / vector / module (`.tex:263–275`) | `IsLocallyNilpotentAction`, `IsWhittakerPair`, `WhittakerFunction`, `whittakerSpace`, `IsWhittakerVector`, `IsWhittakerModule` |
| Lemma 2.1 (`.tex:278–286`) | `whittakerShift_locallyNilpotent`, `whittakerEnvelopingSubalgebra_locallyNilpotent`, `whittaker_sub_locallyNilpotent`, `exists_nonzero_mem_whittakerSpace_of_ne_bot`, `isIrreducible_of_whittakerSpace_le_span`, `isIrreducible_of_finrank_whittakerSpace_eq_one` |
| Lemma 2.2 (`.tex:289–294`) | `whittakerVector_type_eq` |
| Loop Witt & universal Whittaker modules (`.tex:297–336`) | `wittSubalgebra`, `LoopWitt`, `gGe`, `gNegOne`, `gGeWhittakerPair`, `gNegOneWhittakerPair`, `UniversalWhittakerModule`, `liftWhittaker`, `pbwComplementEquiv` |
| Lemma 3.1 (`.tex:358`) | `laurentAnn_ne_bot_iff_mem_expPolySubmodule` |
| Lemma 3.2 (`.tex:365`) | `laurentAct_mem_expPolySubmodule_iff_eq_zero` |
| Theorem 3.3 (`.tex:376`) | `isIrreducible_universalWhittakerModule_gGe_iff`, `isSimpleModule_universalWhittakerModule_gGe_iff` |
| Proposition 3.4 (`.tex:387`) | `isReducible_gGe_of_mem_expPolySubmodule` |
| Lemma 3.5 (`.tex:453`) | `shifted_smul_gGePBWBasis_eq_sum`, `lth_le_of_mem_support_shifted_smul_gGePBWBasis` |
| Proposition 3.6 (`.tex:472`) | `mem_support_shifted_smul_gGePBWBasis_of_lthAt_negOne_eq_zero`, `shifted_smul_gGePBWBasis_of_lthAt_negOne_pos`, `modeSet_subset_of_lthAt_negOne_eq` |
| Proposition 3.7 (`.tex:515`) | `shifted_smul_ne_zero_of_exists_lthAt_negOne_pos`, `lthAt_negOne_eq_zero_of_mem_whittakerSpace` |
| Proposition 3.8 (`.tex:551`) | `whittakerSpace_le_span_of_two_mul_not_mem`, `whittakerSpace_eq_span_of_two_mul_not_mem` |
| Proposition 3.9 (`.tex:599`) | `whittakerSpace_le_span_of_not_mem_two_mul_sub_one`, `whittakerSpace_eq_span_of_not_mem_two_mul_sub_one` |
| Proposition 3.10 (`.tex:727`) | `prod_DPoly_mem_whittakerSpace_gGe` |
| Theorem 4.1 (`.tex:759`) | `isIrreducible_universalWhittakerModule_gNegOne_iff`, `isSimpleModule_universalWhittakerModule_gNegOne_iff` |
| Proposition 4.2 (`.tex:763`) | `isReducible_gNegOne_of_mem_expPolySubmodule` |
| Lemma 4.3 (`.tex:822`) | `shiftNegOne_smul_pbwBasis_pos` |
| Lemma 4.4 (`.tex:845`) | `shiftNegOne_smul_pbwBasis_zero` |
| Proposition 4.5 (`.tex:886`) | `eq_zero_or_degSet_eq_singleton_zero_of_mem_whittakerSpace` |
| Proposition 4.6 (`.tex:1009`) | `whittakerSpace_le_span_of_not_mem_expPolySubmodule`, `whittakerSpace_gNegOne_eq_span_of_not_mem_expPolySubmodule` |
| Proposition 4.7 (`.tex:1045`) | `prod_DPoly_mem_whittakerSpace_gNegOne` |
| Remark 5.1 (`.tex:1086`) | `LLeNegWhittakerPair`, `isIrreducible_universalWhittakerModule_LLeNeg_iff`, `isSimpleModule_universalWhittakerModule_LLeNeg_iff` |
| Proposition 5.2 (`.tex:1151`) | `isReducible_LGe_of_mem_expPolySubmodule` |
| Proposition 5.3 (`.tex:1162`) | `lthAt_neg_eq_zero_of_mem_whittakerSpace_LGe` |
| Corollary 5.4 (`.tex:1197`) | `whittakerSpace_LGe_eq_span_of_two_mul_not_mem`, `whittakerSpace_LGe_eq_span_of_not_mem_two_mul_sub_one` |
| Theorem 5.5 (`.tex:1202`) | `isIrreducible_universalWhittakerModule_LGe_iff`, `isSimpleModule_universalWhittakerModule_LGe_iff` |
| Corollary 5.6 (`.tex:1207`) | `prod_virDPoly_mem_whittakerSpace_LGe` |
| Proposition 5.8 (`.tex:1244`) | `whittakerSpace_affineSl2_subset_hSpan` |
| Proposition 5.9 (`.tex:1251`) | Disproofs `not_prop_sl2_literal*`; repairs `whittakerSpace_affineSl2_eq_span_of_notMem_expPolySubmodule`, `isIrreducible_universalWhittakerModule_affineSl2_iff`, `isSimpleModule_universalWhittakerModule_affineSl2_iff` |
| Remark 5.10 (`.tex:1255`) | Disproved by `not_remark_affineSl2Ext_literal*`, `not_remark_affineSl2Ext_flipped*`; `nonvacuity_affineSl2Ext` |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2509_24574
```

## Formalization Notes

This document records mathematical statement discrepancies identified between the compiled LaTeX
source `Whittaker-mod-Li-Tan-Wang.tex` (`arXiv:2509.24574v1`) and
faithful formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Proposition 5.9 (`Whittaker-mod-Li-Tan-Wang.tex:1251–1253`) — Repaired

### Statement in Source
Proposition 5.9 states that for any $\phi \in \mathcal{A}^*$ and $\dot{k} \in \mathbb{C}$, the
universal Whittaker $\widehat{\mathfrak{sl}_2}$-module $W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})$
is simple if and only if $\phi \in \mathcal{E}$.

### Discrepancy and Repair
The membership sign in the simplicity criterion is inverted: just prior to Proposition 5.9, the
source invokes the analogy with Propositions 4.2 and 4.6 (lines 1249–1250), which show reducibility
inside $\mathcal{E}$ and simplicity outside $\mathcal{E}$. When $\phi \in \mathcal{E}$ (for instance
at $\phi = 0$), any nonzero Laurent polynomial $f(t) \in \mathrm{Ann}(\phi)$ yields a non-scalar
Whittaker vector in $\mathrm{U}(\mathrm{h} \otimes \mathbb{C}[t, t^{-1}]) w_\phi$, generating a
proper nonzero submodule; conversely, when $\phi \notin \mathcal{E}$,
$W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})_\phi = \mathbb{C} w_\phi$ and every nonzero
submodule meets $\mathbb{C} w_\phi$, so the module is simple.

### Formalized Disproofs and Sharp Repair (`Papers/arxiv_2509_24574/AffineSl2.lean`)
* **Disproofs**: `Papers.arxiv_2509_24574.not_prop_sl2_literal` and
  `Papers.arxiv_2509_24574.not_prop_sl2_literal_isSimpleModule` (using the canonical
  nondegenerate trace form `sl2TraceForm` and $\phi = 0 \in \mathcal{E}$, proved reducible in
  `Papers.arxiv_2509_24574.not_isIrreducible_affineSl2_at_zero`).
* **Sharp repair**:
  `Papers.arxiv_2509_24574.whittakerSpace_affineSl2_eq_span_of_notMem_expPolySubmodule`,
  `Papers.arxiv_2509_24574.isIrreducible_universalWhittakerModule_affineSl2_iff`, and
  `Papers.arxiv_2509_24574.isSimpleModule_universalWhittakerModule_affineSl2_iff` establish that
  $W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})$ is simple if and only if $\phi \notin \mathcal{E}$.

---

### 2. Remark 5.10 (`Whittaker-mod-Li-Tan-Wang.tex:1255–1266`) — Irreparably False

### Statement in Source
For the extended affine Kac–Moody Lie algebra
$\widetilde{\mathfrak{sl}_2} = \widehat{\mathfrak{sl}_2} \oplus \mathbb{C}\mathbf{d}$ (with
$[\mathbf{d}, x \otimes t^k] = k(x \otimes t^k)$ and $[\mathbf{d}, \mathbf{k}] = 0$) and the
Whittaker pair
$(\widetilde{\mathfrak{sl}_2}, \mathrm{e} \otimes \mathbb{C}[t, t^{-1}] \oplus \mathbb{C}\mathbf{k})$,
Remark 5.10 asserts that the universal Whittaker module $W(\widetilde{\mathfrak{sl}_2}, \phi, \dot{k})$
is simple if and only if $\phi \in \mathcal{E}$, by appealing to Proposition 5.9.

### Why the Criterion Fails Both Ways
Unlike $\widehat{\mathfrak{sl}_2}$, the universal Whittaker module
$W(\widetilde{\mathfrak{sl}_2}, \phi, \dot{k})$ admits non-scalar Whittaker vectors involving the
degree derivation $\mathbf{d}$ both inside $\mathcal{E}$ and outside $\mathcal{E}$:
1. **At $\phi = 0 \in \mathcal{E}$**: since $(\mathrm{e} \otimes t^k) \cdot \mathbf{d} w_0 =
   \mathbf{d} \cdot (\mathrm{e} \otimes t^k) w_0 - k (\mathrm{e} \otimes t^k) w_0 = 0$, the
   non-scalar vector $\mathbf{d} w_0$ lies in $W(\widetilde{\mathfrak{sl}_2}, 0, \dot{k})_0$ and
   generates a proper nonzero submodule not containing $w_0$
   (`Papers.arxiv_2509_24574.not_isIrreducible_affineSl2Ext_at_zero`).
2. **At $\phi = \mathrm{expTailDual} \notin \mathcal{E}$** (given by $\phi(t^n) = (n!)^{-1}$ for
   $n \ge 0$ and $\phi(t^n) = 0$ for $n < 0$, proved outside $\mathcal{E}$ in
   `Papers.arxiv_2509_24574.expTailDual_notMem_expPolySubmodule`): since
   $k \phi(t^k) = \phi(t^{k-1})$ for every $k \in \mathbb{Z}$, the non-scalar vector
   $(2\mathbf{d} - \mathrm{h} \otimes t^{-1}) w_\phi$ satisfies
   $(\mathrm{e} \otimes t^k - \phi(t^k)) \cdot (2\mathbf{d} - \mathrm{h} \otimes t^{-1}) w_\phi
   = (-2k \phi(t^k) + 2\phi(t^{k-1})) w_\phi = 0$
   and generates a proper nonzero submodule (`Papers.arxiv_2509_24574.not_isIrreducible_affineSl2Ext_at_expTailDual`).

Consequently, neither $\iff \phi \in \mathcal{E}$ nor the sign-corrected equivalence
$\iff \phi \notin \mathcal{E}$ holds for $W(\widetilde{\mathfrak{sl}_2}, \phi, \dot{k})$.

### Formalized Refutations and Non-Vacuity (`Papers/arxiv_2509_24574/AffineSl2Ext.lean`)
* Literal claim ($\iff \phi \in \mathcal{E}$) disproved by
  `Papers.arxiv_2509_24574.not_remark_affineSl2Ext_literal` and
  `Papers.arxiv_2509_24574.not_remark_affineSl2Ext_literal_isSimpleModule`.
* Flipped claim ($\iff \phi \notin \mathcal{E}$) disproved by
  `Papers.arxiv_2509_24574.not_remark_affineSl2Ext_flipped` and
  `Papers.arxiv_2509_24574.not_remark_affineSl2Ext_flipped_isSimpleModule`.
* Standing-hypothesis non-vacuity witness: `Papers.arxiv_2509_24574.nonvacuity_affineSl2Ext`.
* Downstream results in the paper depending on Remark 5.10: none.

---

### 3. Minor Source Typo and Cocycle Sign Convention

#### Lemma 3.5 (`Whittaker-mod-Li-Tan-Wang.tex:453–467`)
In Lemma 3.5 (`.tex:462`), the source writes a product symbol ($\prod_{i=1}^{n}\prod_{j=1}^{s_i}$)
in place of the intended Leibniz derivation sum replacing one PBW factor at a time. The
formalization proves the intended Leibniz sum formula in
`Papers.arxiv_2509_24574.shifted_smul_gGePBWBasis_eq_sum` together with the length bound
$\mathrm{lth}(v_l) \le \mathrm{lth}(\mu)$ in
`Papers.arxiv_2509_24574.lth_le_of_mem_support_shifted_smul_gGePBWBasis`
(`Papers/arxiv_2509_24574/Section3PBW.lean`).

#### Affine $\widehat{\mathfrak{sl}_2}$ Cocycle Convention (`Papers/arxiv_2509_24574/AffineSl2Setup.lean`)
The affine Lie algebra $\widehat{\mathfrak{sl}_2}$ is formalized for any Lie-invariant symmetric
bilinear form $\Phi$ on $\mathfrak{sl}_2(\mathbb{C})$ (with the canonical nondegenerate trace form
`sl2TraceForm` as a concrete witness) using Mathlib's `residuePairing` cocycle. Because
`residuePairing` pairs $x \otimes t^k$ and $y \otimes t^l$ with coefficient $l\,\Phi(x, y) =
-k\,\Phi(x, y)$ when $k + l = 0$, the central extension carries the opposite cocycle sign to the
$k\,\Phi(x, y)$ convention in the source; the two Lie algebras are isomorphic via
$\mathbf{k} \mapsto -\mathbf{k}$ (equivalently $\dot{k} \mapsto -\dot{k}$), and all Section 5
results hold uniformly for all $\dot{k} \in \mathbb{C}$.

# Discrete Frames of Non-Uniform Shifts in Frequency Domain (`arXiv:2508.00389v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Hari Krishan Malhotra, Manisha Chhillar, and Lalit Kumar Vashisht,
*"Discrete frames of non-uniform shifts in frequency domain"* (`arXiv:2508.00389v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom axioms or megatheorems.

## Formalization Notes

Collegial notes on minor oversights and typographical slips encountered in the compiled LaTeX
source `lalitkv-2.tex` of Hari Krishan Malhotra, Manisha Chhillar,
and Lalit Kumar Vashisht, *Discrete frames of non-uniform shifts in frequency domain*
(`arXiv:2508.00389v1`). All main theoretical results of the paper — Theorem 2.4,
Theorem 2.8, Corollary 2.9, Lemma 2.11,
Theorem 2.12, Theorem 3.1, and Theorem 3.3 — hold as intended under standard Lean axioms.

### 1. Example 2.13 (`lalitkv-2.tex` lines 794–815)

- **Source version and location**: `arXiv:2508.00389v1`, Section 2, Example 2.13
  (`lalitkv-2.tex` lines 794–815, equation `(2.29)`).
- **Note**: For $N = 2$, $r = 1$, $n = 2$, and $p = 8$, the `8`-generator family
  $\{\mathbf{f}_j\}_{j=1}^8 \subset \ell^2(\Lambda, \mathcal{M}_2)$ from Example 2.5
  is asserted to satisfy
  $\Gamma_{m,k}(x)\Gamma_{m',k'}^*(x) = 8 \delta_{k k'}\delta_{m m'} \mathbf{I}_8$ (equation `(2.29)`)
  and hence to generate a matrix-valued DFNS with frame bounds $1$ and $2^{11}$.
  1. **Dimension bound ($2p < 4 N n^2$)**: By Theorem 2.12, a bounded-Fourier
     family $\{\mathbf{f}_j\}_{j=1}^p \subset \ell^2(\Lambda, \mathcal{M}_n)$ generates a
     matrix-valued DFNS if and only if the linear map
     $(\mathbf{w}_{m,k})_{m,k=1}^n \mapsto \sum_{m,k=1}^n \Gamma_{m,k}^*(x)\mathbf{w}_{m,k}$ from
     $\mathbb{C}^{4 N n^2}$ to $\mathbb{C}^{2p}$ is bounded below almost everywhere on
     $(0, 1/(4N))$, which requires $2p \ge 4 N n^2 = 2 N n^2 \cdot 2$. For $N = 2$, $n = 2$, and
     $p = 8$, one has $2p = 16 < 32 = 4 N n^2$, so the map always has a nontrivial kernel of
     complex dimension at least $16$ and no positive lower frame bound $a_0 > 0$ exists.
  2. **Off-diagonal block product `(2.29)`**: Explicitly, for $(m,k) = (1,1)$ and
     $(m',k') = (2,2)$ (`(0, 0)` and `(1, 1)` in `0`-indexed coordinates), the $(1,1)$ entry of
     $\Gamma_{1,1}(x)\Gamma_{2,2}^*(x)$ equals
     $2 \sum_{j=1}^8 \mathcal{F}(\mathbf{f}_j)_{1,1}(x)\overline{\mathcal{F}(\mathbf{f}_j)_{2,2}(x)}
     = 2(1 - 1 + 0 - 1 + 1 - 1 + 0 - 1) = -4 \ne 0$ almost everywhere on $(0, 1/8)$ (since
     $j = 4$ and $j = 8$ both contribute $-1$ rather than canceling).
- **Formal verification and repair**:
  - Formal disproofs on `exam1Seq`:
    `Papers.arxiv_2508_00389.not_isMatrixDFNS_exam1Seq`,
    `Papers.arxiv_2508_00389.gammaMat_exam1Seq_mul_conjTranspose_ae`, and
    `Papers.arxiv_2508_00389.not_gammaMat_exam1Seq_orthogonality` in
    `Papers/arxiv_2508_00389/Perturbation.lean` (via the general rank-obstruction theorem
    `Papers.arxiv_2508_00389.not_isMatrixDFNS_of_two_mul_lt` in
    `Papers/arxiv_2508_00389/FrameCharacterization.lean`).
  - Concrete $p = 16$ Parseval DFNS replacement ($2p = 32 = 4 N n^2$) for $N = 2, r = 1, n = 2$:
    `Papers.arxiv_2508_00389.validParsevalSeq` and
    `Papers.arxiv_2508_00389.isMatrixDFNS_validParsevalSeq` in
    `Papers/arxiv_2508_00389/FrameCharacterization.lean`.

### 2. Example 3.2 (`lalitkv-2.tex` lines 865–997)

- **Source version and location**: `arXiv:2508.00389v1`, Section 3, Example 3.2 (`lalitkv-2.tex`
  lines 865–997).
- **Note**: Building on Example 2.13 ($p = 8$), the example defines
  $\{\mathbf{g}_j\}_{j=1}^8 \subset \ell^2(\Lambda, \mathcal{M}_2)$ and asserts
  $\|\mathcal{F}(\mathbf{f}_j + \mathbf{g}_j)(x)\|_{\mathcal{M}_2} \le 1/25$ on $\Omega$, concluding
  via Theorem 3.1 that $\{\mathcal{D}_{2N\lambda}\mathbf{g}_j\}$ is a
  matrix-valued DFNS.
  1. In line 893, the $(2,1)$ entry of $\mathbf{g}_3(0)$ is written as $-\frac{24}{25}i$ instead of
     $+\frac{24}{25}i$ (whereas $\mathbf{f}_3(0)_{2,1} = -i$ in line 260), so
     $(\mathbf{f}_3 + \mathbf{g}_3)(0)_{2,1} = -\frac{49}{25}i$ and
     $\|\mathcal{F}(\mathbf{f}_3 + \mathbf{g}_3)(x)\|_{\mathcal{M}_2} = \frac{\sqrt{2402}}{25} >
     \frac{1}{25}$ almost everywhere on $\Omega$.
  2. Independently of that sign slip, both $\{\mathbf{f}_j\}_{j=1}^8$ and
     $\{\mathbf{g}_j\}_{j=1}^8$ have $p = 8$ generators with $L^\infty$-bounded Fourier matrices for
     $N = 2, n = 2$, so $2p = 16 < 32 = 4 N n^2$ prevents either family from forming a
     matrix-valued DFNS.
- **Formal verification and repair**:
  - Formal disproofs on `pertExamSeq`:
    `Papers.arxiv_2508_00389.exam1Seq_add_pertExamSeq_two`,
    `Papers.arxiv_2508_00389.not_norm_fourierEquiv_exam1Seq_add_pertExamSeq_le`, and
    `Papers.arxiv_2508_00389.not_isMatrixDFNS_pertExamSeq` in
    `Papers/arxiv_2508_00389/Perturbation.lean`.
  - Genuine $p = 16$ perturbation witness instantiating all hypotheses of Theorem 3.1:
    `Papers.arxiv_2508_00389.pertValidSumSeq` and
    `Papers.arxiv_2508_00389.isMatrixDFNS_pertValidSumSeq` in
    `Papers/arxiv_2508_00389/Perturbation.lean`.

### 3. Minor Index Typo in Theorem 3.3 (`lalitkv-2.tex` line 1020)

- **Source version and location**: `arXiv:2508.00389v1`, Section 3, Theorem 3.3
  (`lalitkv-2.tex` line 1020).
- **Note**: Both hypotheses (1)–(2) (`lalitkv-2.tex` lines 1014–1019) and the proof
  (`lalitkv-2.tex` lines 1026–1055) work over an arbitrary index set $j \in \mathbb{N}_p$, whereas
  line 1020 writes $j \in \mathbb{N}_8$ in the displayed conclusion
  $\{\mathcal{D}_{2N\lambda}\mathbf{g}_j\}_{\lambda \in \Lambda, j \in \mathbb{N}_8}$ before
  returning to $j \in \mathbb{N}_p$ in line 1055. For instance, when $N = 2$, $r = 1$, $n = 2$, and
  $p = 16$, any bounded-Fourier perturbation $\{\mathbf{g}_j\}_{j=1}^{16}$ satisfies Theorem 3.3
  over $j \in \mathbb{N}_{16}$, whereas restricting to the first $8$ generators
  $\{\mathbf{g}_j\}_{j \in \mathbb{N}_8}$ violates $2 \cdot 8 = 16 \ge 32 = 4 N n^2$ and therefore
  cannot form a matrix-valued DFNS.
- **Formal verification and repair**:
  - `Papers.arxiv_2508_00389.thm_PerMIIx` and `Papers.arxiv_2508_00389.thm_PerMIIx_mul` prove
    Theorem 3.3 for general generator count $p$.
  - On $N = 2, r = 1, n = 2, p = 16$ with $\varepsilon = 1/2000$, `validParsevalSeq` and
    `pertValidRelSeq` satisfy all standing assumptions and hypotheses of Theorem 3.3 and form a
    matrix-valued DFNS over $\mathbb{N}_{16}$
    (`Papers.arxiv_2508_00389.isMatrixDFNS_pertValidRelSeq`), while the literal $8$-generator
    subfamily `fun j : Fin 8 ↦ pertValidRelSeq ⟨j.1, by omega⟩` fails `IsMatrixDFNS` for all bounds
    `(a₀, b₀)` (`Papers.arxiv_2508_00389.not_isMatrixDFNS_pertValidRelSeq_fin8` in
    `Papers/arxiv_2508_00389/Perturbation.lean`).

## Source & Attribution

- **Title**: *Discrete frames of non-uniform shifts in frequency domain*
- **Authors**: Hari Krishan Malhotra, Manisha Chhillar, Lalit Kumar Vashisht
- **arXiv Identifier & Version**: `arXiv:2508.00389v1` (<https://arxiv.org/abs/2508.00389>,
  published 2025-08-01; compiled TeX source: `lalitkv-2.tex`)
- **Copyright**: Copyright (c) 2025 Hari Krishan Malhotra, Manisha Chhillar, Lalit Kumar Vashisht
- **Source License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**)
  - License deed: <https://creativecommons.org/licenses/by/4.0/>
  - Legal code & disclaimer of warranties (Section 5 of CC BY 4.0):
    <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Adaptation & Modification Notice**: Adapted (AI-generated Lean 4 formalization) from the source
  paper above. Mathematical definitions, lemmas, propositions, theorems, corollaries, examples, and
  proofs have been translated into and machine-verified in Lean 4, including formal disproofs and
  repaired $16$-generator counterparts for two illustrative examples and one display-index typo
  documented in `## Formalization Notes`. No endorsement by the original authors or licensors is implied, and per
  Section 5 of CC BY 4.0 the source work is provided without warranties of any kind.

## Formalization Scope & Module Layout

Every declaration specific to this paper resides strictly inside `namespace Papers.arxiv_2508_00389`
and is exported by `Papers/arxiv_2508_00389.lean`:

- **`Papers/arxiv_2508_00389/Defs.lean`**: Gabardo–Nashed spectral pair $(\Omega, \Lambda)$
  (`omegaSet`, `lambdaSet`, `Lambda`, `isSpectralPair_exp12`, `omegaLambdaHilbertBasis`), Frobenius
  matrix space `Mat n` (`Matrix (Fin n) (Fin n) ℂ` via `TauCeti.Analysis.Matrix.Frobenius`),
  Hilbert spaces `l2Matrix N r n`, `l2Coeff N r p`, and `L2Matrix N n`, nonuniform shift operator
  `shiftOp` ($\mathcal{D}_{2N\lambda}$), frame/Bessel predicates `IsMatrixDFNS` and
  `IsMatrixBessel`, and operator triple `synthesisOp`, `analysisOp`, `frameOp`.
- **`Papers/arxiv_2508_00389/FourierTransform.lean`**: Unitary matrix-valued Fourier isomorphism
  `fourierEquiv` ($\mathcal{F} : \ell^2(\Lambda, \mathcal{M}_n) \simeq_{L^2} L^2(\Omega, \mathcal{M}_n)$),
  Plancherel inner-product and norm preservation (`inner_fourierEquiv`, `norm_fourierEquiv`),
  entrywise unconditional $L^2$ expansion (`hasSum_fourierEquiv_entry`), Fourier-coefficient
  inversion (`fourierEquiv_symm_apply_eq_integral`), and shift-to-modulation intertwiner
  (`fourierEquiv_shiftOp`, `inner_shiftOp_eq_integral`).
- **`Papers/arxiv_2508_00389/FrequencyFolding.lean`**: Partition and folding of
  $\Omega = [0, 1/2) \cup [N/2, (N+1)/2)$ onto $(0, 1/(4N))$ (`omegaFoldPt`,
  `ae_omegaSet_iff_forall_omegaFoldPt_Ioo`, `integral_omegaSet_eq_sum_Ioo`), characterization
  vectors `upsilonVec` ($\Upsilon_{j,m,k}$), `phaseVec` ($\mathbf{E}$), `psiVec` ($\Psi_{j,m,k}$),
  `gfVec` ($\mathscr{G}_{\mathbf{f}_{m,k}}$), and block matrix `gammaMat` ($\Gamma_{m,k}(x)$).
- **`Papers/arxiv_2508_00389/BesselConditions.lean`**: Finite-sum Bessel criterion (`prop_Bes1`),
  Cauchy–Schwarz power-of-two inequality (`lem_Blem1`), sufficient and necessary Fourier $L^\infty$
  bounds (`thm_thmM1`, `thm_thmM2_sqrt`, `thm_thmM2`), exact Bessel characterization (`cor_corM3`),
  `8`-generator Bessel example (`exam1Seq`, `isMatrixBessel_exam1Seq`), and Remark 2.10
  (`remarkSeq`, `isMatrixBessel_remarkSeq`, `not_exists_lowerFrame_remarkSeq`).
- **`Papers/arxiv_2508_00389/FrameCharacterization.lean`**: Folded analysis-energy identity
  (`lem_Blem12`, `lem_Blem12_Ico`), exact characterization of matrix-valued DFNS (`thm_MainthmI`),
  dimension obstruction $2p < 4 N n^2$ (`not_isMatrixDFNS_of_two_mul_lt`), and concrete
  $16$-generator Parseval DFNS witness (`validParsevalSeq`, `isMatrixDFNS_validParsevalSeq`).
- **`Papers/arxiv_2508_00389/Perturbation.lean`**: General Bessel perturbation
  (`isMatrixDFNS_add_of_isMatrixBessel`), Fourier-sum perturbation (`thm_PerMI`), relative-error
  perturbation (`thm_PerMIIx_mul` in cleared-denominator product form, plus `thm_PerMIIx` in literal
  quotient form with the explicit a.e. non-vanishing denominator guard `hnz` required because real
  division in Lean totalizes `x / 0 = 0`), formal disproofs of the Example 2.13, Example 3.2, and
  line-1020 $\mathbb{N}_8$ oversights (`not_isMatrixDFNS_exam1Seq`,
  `not_gammaMat_exam1Seq_orthogonality`, `not_norm_fourierEquiv_exam1Seq_add_pertExamSeq_le`,
  `not_isMatrixDFNS_pertExamSeq`, `not_isMatrixDFNS_pertValidRelSeq_fin8`), and intended-domain
  perturbation witnesses (`isMatrixDFNS_pertValidSumSeq`, `isMatrixDFNS_pertValidRelSeq`).

### Shared Prerequisite Leaves (`PaperLib/`)

Two paper-independent prerequisite modules were authored under standard Lean axioms:

- `PaperLib/Analysis/Fourier/NonuniformSpectralPair.lean`: scaled exponential `HilbertBasis` on
  $[0, 1/b)$ and $(0, 1/b)$ (`MeasureTheory.expScaledHilbertBasis`,
  `MeasureTheory.expScaledIooHilbertBasis`) and the Gabardo–Nashed (1998) spectral-pair
  characterization for $(\Omega_N, \Lambda_{N,r})$ (`MeasureTheory.isSpectralPair_nonuniformDomain`)
  on upstream `MeasureTheory.IsSpectralPair`.
- `PaperLib/Analysis/InnerProductSpace/BesselSynthesis.lean`: finite-sum squared-norm Bessel
  criteria (`InnerProductSpace.isBesselFamily_iff_finset_norm_sum_sq_le`), synthesis operator-norm
  equivalence (`InnerProductSpace.isBesselFamily_iff_exists_norm_synthesisCLM_sq_le`), and power-of-two
  finite-sum inequalities (`InnerProductSpace.norm_sum_fin_sq_le_two_pow`) on upstream
  `InnerProductSpace.IsBesselFamily` and `InnerProductSpace.IsHilbertFrame`.

## Statement-Level Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Def. 1.1 & Example 1.2 (`lalitkv-2.tex:76-79`) | `Papers.arxiv_2508_00389.isSpectralPair_exp12`, `Papers.arxiv_2508_00389.omegaLambdaHilbertBasis` | Source assumes $N \in \mathbb{N}$ positive and $r$ an odd integer with $\gcd(r,N)=1$ and $1 \le r \le 2N - 1$; Lean binders `(hN : 0 < N)` and `(hr : Odd r)` drop coprimality/range and infer all `Lp` and measure instances automatically. | $(\Omega, \Lambda)$ is a Fuglede spectral pair (`MeasureTheory.IsSpectralPair`) and $\{e^{2\pi i \lambda x}\}_{\lambda \in \Lambda}$ is a `HilbertBasis` of $L^2(\Omega)$. | Canonical `MeasureTheory.IsSpectralPair`, `MeasureTheory.Lp`, `HilbertBasis` on `omegaSet N` and `lambdaSet N r`. | Verified $N=2, r=1$ non-vacuity and Lebesgue measure `volume_omegaSet hN : volume (omegaSet N) = 1`. | `GENERALIZES` |
| Sec. 1.2 Spaces, Def. 1.3–1.4 & Fourier Identities (`lalitkv-2.tex:90-176`) | `Papers.arxiv_2508_00389.Mat`, `Papers.arxiv_2508_00389.l2Matrix`, `Papers.arxiv_2508_00389.L2Matrix`, `Papers.arxiv_2508_00389.shiftOp`, `Papers.arxiv_2508_00389.fourierEquiv`, `Papers.arxiv_2508_00389.hasSum_fourierEquiv_entry`, `Papers.arxiv_2508_00389.fourierEquiv_symm_apply_eq_integral`, `Papers.arxiv_2508_00389.fourierEquiv_shiftOp_ae` | Source assumes $N \ge 1$, odd coprime $r$, $n \ge 1$; Lean uses `(hN : 0 < N)`, `(hr : Odd r)`, `{n : ℕ}` with canonical Frobenius `InnerProductSpace ℂ (Mat n)`. | Unitary `shiftOp` ($\mathcal{D}_{2N\lambda}$) and `fourierEquiv` $\mathcal{F} : \ell^2(\Lambda, \mathcal{M}_n) \simeq_{L^2} L^2(\Omega, \mathcal{M}_n)$ with unconditional $L^2$ series, integral inversion, shift-modulation $e^{4\pi i N \lambda x}$, Parseval, and Plancherel. | Canonical `lp` (`p = 2`), `MeasureTheory.Lp`, `TauCeti.Analysis.Matrix.Frobenius` (`Matrix (Fin n) (Fin n) ℂ`). | Checked $+2\pi i \lambda x$ in forward $\mathcal{F}$, $-2\pi i \lambda x$ in $\mathcal{F}^{-1}$, and $+4\pi i N \lambda x$ in shift modulation against `L144–176`. | `GENERALIZES` |
| Def. 2.1 & Eq. `(2.1)` (`lalitkv-2.tex:180-196`) | `Papers.arxiv_2508_00389.IsMatrixDFNS`, `Papers.arxiv_2508_00389.IsMatrixBessel`, `Papers.arxiv_2508_00389.synthesisOp`, `Papers.arxiv_2508_00389.analysisOp`, `Papers.arxiv_2508_00389.frameOp` | Source defines DFNS ($0 < a_0, b_0$), Bessel sequence ($0 < b_0$), $\mathcal{T}$, $\mathcal{T}^*$, and $\mathcal{S} = \mathcal{T}\mathcal{T}^*$ for `f : Fin p → l2Matrix N r n` (dropping unused `f j ≠ 0`). | Exact frame bounds $0 < a_0 \le b_0$ (`isMatrixDFNS_iff`), Bessel bound $0 < b_0$ (`isMatrixBessel_iff`), adjoint identity `adjoint_synthesisOp`, and unconditional series expansions. | Canonical `InnerProductSpace.IsHilbertFrame`, `InnerProductSpace.IsBesselFamily`, `ContinuousLinearMap.adjoint`. | Verified inner-product slot alignment and `validParsevalSeq` DFNS witness. | `FAITHFUL` |
| Prop. 2.2 (`lalitkv-2.tex:197-202`) | `Papers.arxiv_2508_00389.prop_Bes1` | Universe-polymorphic complex Hilbert space `H`, index type `ι`, `(hb₀ : 0 < b₀)`, and finite-sum bound `∀ (s : Finset ι) (a : ι → ℂ), ‖∑ k ∈ s, a k • g k‖ ^ 2 ≤ b₀ * ∑ k ∈ s, ‖a k‖ ^ 2`. | Unconditional $\ell^2$-summability `∀ a : lp _ 2, Summable (fun k ↦ a k • g k)` and `InnerProductSpace.IsBesselFamily ℂ g b₀`. | Canonical `lp`, `Summable`, `InnerProductSpace.IsBesselFamily` on arbitrary `[InnerProductSpace ℂ H] [CompleteSpace H]`. | Verified zero domain-narrowing typeclasses (`ι` arbitrary, `H` universe-polymorphic) and used directly in `thm_thmM1`. | `GENERALIZES` |
| Lemma 2.3 (`lalitkv-2.tex:204-205`) | `Papers.arxiv_2508_00389.lem_Blem1` | Arbitrary `(t : ℕ)` and `(w : Fin t → ℂ)` with zero extra hypotheses. | $\lvert\sum_{k=1}^t w_k\rvert^2 \le 2^{t-1} \sum_{k=1}^t \lvert w_k\rvert^2$. | Standard `Fin t → ℂ` and complex norm `‖·‖`. | Checked both $t = 0$ (`0 ≤ 0`) and $t \ge 1$ (`2^{t-1}` sharp at constant vectors). | `FAITHFUL` |
| Theorem 2.4 (`lalitkv-2.tex:207-233`) | `Papers.arxiv_2508_00389.thm_thmM1` | Explicit binders `(hN : 0 < N)`, `(hr : Odd r)`, `(hn : 0 < n)`, `(hb₀ : 0 < b₀)`, and a.e. Frobenius bound `∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N), ‖fourierEquiv hN hr (f j) x‖ ≤ b₀`. | `IsMatrixBessel f ((2 : ℝ) ^ (p - 1) * b₀ ^ 2 * (n : ℝ) ^ 2)`. | `IsMatrixBessel`, `fourierEquiv`, `Mat n` Frobenius norm, `omegaSet N`. | Instantiated on `exam1Seq` ($N=2, r=1, n=2, p=8, b_0=2$, bound $2^{11}$) and inside `thm_PerMI` and `thm_PerMIIx`. | `GENERALIZES` |
| Example 2.5 (`lalitkv-2.tex:235-360`) | `Papers.arxiv_2508_00389.exam1Seq`, `Papers.arxiv_2508_00389.exam1FourierMat`, `Papers.arxiv_2508_00389.fourierEquiv_exam1Seq_ae`, `Papers.arxiv_2508_00389.norm_fourierEquiv_exam1Seq_le`, `Papers.arxiv_2508_00389.isMatrixBessel_exam1Seq` | Concrete parameters $N = 2, r = 1, n = 2, p = 8$ on $\Lambda = \{0, 1/2\} + 2\mathbb{Z}$ and $\Omega = [0, 1/2) \cup [1, 3/2)$. | Exact Fourier matrices on $\Omega$, uniform bound $\lVert\mathcal{F}(\mathbf{f}_j)(x)\rVert_{\mathcal{M}_2} \le 2$ a.e., and `IsMatrixBessel exam1Seq (2 ^ 11)`. | `l2Matrix 2 1 2`, `l2MatrixSingle`, `fourierEquiv`, `IsMatrixBessel`. | Every matrix entry of `exam1Seq` (`j = 0..7`) checked against lines 238–353; norm equals $2$ everywhere on $\Omega$. | `FAITHFUL` |
| Theorem 2.6 & Lemma 2.7 (`lalitkv-2.tex:361-365`) | `Papers.arxiv_2508_00389.thm_RefH1`, `Papers.arxiv_2508_00389.lem_RefH2` | `thm_RefH1`: arbitrary complete complex inner-product space `H` and family `g : ι → H`; `lem_RefH2`: `(hb : 0 < b)` and shift `(c₀ : ℝ)`. | `thm_RefH1`: equivalence between `IsBesselFamily ℂ g b₀` and bounded synthesis `T` with $\lVert T\rVert^2 \le b_0$; `lem_RefH2`: orthonormality and dense span of $\{\sqrt{b}\,e^{2\pi i b l(\xi + c_0)}\}_{l \in \mathbb{Z}}$ in $L^2(0, 1/b)$. | `InnerProductSpace.IsBesselFamily`, `ContinuousLinearMap`, `MeasureTheory.expScaledIooHilbertBasis`. | Verified `0 < b` guards `1 / b` against division by zero; Parseval identity used in `thm_thmM2_sqrt` and `lem_Blem12`. | `GENERALIZES` |
| Theorem 2.8 & Cor. 2.9 (`lalitkv-2.tex:367-420`) | `Papers.arxiv_2508_00389.thm_thmM2_sqrt`, `Papers.arxiv_2508_00389.thm_thmM2`, `Papers.arxiv_2508_00389.cor_corM3` | `(hN : 0 < N)`, `(hr : Odd r)`, `{n p : ℕ}`, and `hb : IsMatrixBessel f b₀` (`cor_corM3` characterizes `∃ b₀, IsMatrixBessel f b₀`). | Both the intermediate bound $\lVert\mathcal{F}(\mathbf{f}_j)(x)\rVert \le 2\sqrt{N b_0}$ (`thm_thmM2_sqrt`) and stated bound $\le N + b_0$ (`thm_thmM2`) a.e. on $\Omega$, plus the iff characterization `cor_corM3`. | `IsMatrixBessel`, `fourierEquiv`, `omegaSet N`. | Guarded `Real.sqrt ((N : ℝ) * b₀)` via `0 < b₀` from `IsMatrixBessel`; verified $n = 0$ and $n > 0$ cases in `cor_corM3`. | `GENERALIZES` |
| Remark 2.10 (`lalitkv-2.tex:421-476`) | `Papers.arxiv_2508_00389.remarkSeq`, `Papers.arxiv_2508_00389.isMatrixBessel_remarkSeq`, `Papers.arxiv_2508_00389.not_exists_lowerFrame_remarkSeq`, `Papers.arxiv_2508_00389.not_isMatrixDFNS_remarkSeq` | `(hN : 0 < N)` and `(hr : Odd r)` for the `2`-generator `[0, 1/(4N))`-indicator family in $\ell^2(\Lambda, \mathcal{M}_2)$. | `remarkSeq` is a Bessel sequence (`bound ≤ 2√N` via `cor_corM3`) that admits no positive lower frame bound `a₀ > 0`. | `l2Matrix N r 2`, `fourierEquiv`, `IsMatrixBessel`, `IsMatrixDFNS`. | Verified on arbitrary $N \ge 1$ and odd $r$ via nonzero `L^2` test signals supported on $[1/(4N), 2/(4N)) \subseteq \Omega$. | `GENERALIZES` |
| Lemma 2.11 (`lalitkv-2.tex:478-656`) | `Papers.arxiv_2508_00389.summable_norm_inner_shiftOp_sq`, `Papers.arxiv_2508_00389.lem_Blem12`, `Papers.arxiv_2508_00389.lem_Blem12_Ico` | `(hN : 0 < N)`, `(hr : Odd r)`, `(hb₀ : 0 < b₀)`, a.e. Fourier bound `hF` by `b₀` on `omegaSet N`, and arbitrary `g : l2Matrix N r n`. | Summability of $\lvert\langle \mathcal{D}_{2N\lambda}\mathbf{f}_j, \mathbf{g}\rangle\rvert^2$ and exact identity $4N \sum_{\lambda, j} \lvert\langle \mathcal{D}_{2N\lambda}\mathbf{f}_j, \mathbf{g}\rangle\rvert^2 = \int_0^{1/(4N)} \lVert\sum_{m,k} \Gamma_{m,k}^*(x)\mathscr{G}_{\mathbf{g}_{m,k}}(x)\rVert_{\mathbb{C}^{2p}}^2\,dx$. | `gammaMat`, `gfVec`, `upsilonVec`, `psiVec`, `phaseVec`, `EuclideanSpace ℂ (Fin (2 * p))`. | Guarded `1 / (4 * (N : ℝ))` via `0 < N` and `tsum` via proved `summable_norm_inner_shiftOp_sq`. | `GENERALIZES` |
| Theorem 2.12 (`lalitkv-2.tex:658-792`) | `Papers.arxiv_2508_00389.thm_MainthmI` | `(hN : 0 < N)`, `(hr : Odd r)`, `(hb₀ : 0 < b₀)`, `(ha₀ : 0 < a₀)`, and a.e. Fourier bound `hF` by `b₀` on `omegaSet N`. | `(∃ B : ℝ, IsMatrixDFNS f a₀ B)` holds iff for a.e. $x \in (0, 1/(4N))$ and all $\mathbf{w}_{m,k} \in \mathbb{C}^{4N}$, $4 N a_0 \sum_{m,k} \lVert\mathbf{w}_{m,k}\rVert^2 \le \lVert\sum_{m,k} \Gamma_{m,k}^*(x)\mathbf{w}_{m,k}\rVert_{\mathbb{C}^{2p}}^2$. | `IsMatrixDFNS`, `gammaMat`, `EuclideanSpace ℂ (Fin (4 * N))`. | Both directions proved in full generality; inhabited on `validParsevalSeq` ($N=2, r=1, n=2, p=16, a_0=b_0=1$). | `GENERALIZES` |
| Example 2.13 (`lalitkv-2.tex:794-815`) | `Papers.arxiv_2508_00389.not_isMatrixDFNS_exam1Seq`, `Papers.arxiv_2508_00389.gammaMat_exam1Seq_mul_conjTranspose_ae`, `Papers.arxiv_2508_00389.not_gammaMat_exam1Seq_orthogonality`, `Papers.arxiv_2508_00389.validParsevalSeq`, `Papers.arxiv_2508_00389.isMatrixDFNS_validParsevalSeq` | Concrete parameters $N = 2, r = 1, n = 2$; source uses $p = 8$ (`exam1Seq`), repaired witness uses $p = 16$ (`validParsevalSeq`). | Disproves eq. `(2.29)` (`(0,0)` entry is $-4 \ne 0$ a.e.) and DFNS claim for `exam1Seq` ($2p = 16 < 32 = 4 N n^2$), and proves `IsMatrixDFNS validParsevalSeq 1 1` for $p = 16$. | `exam1Seq`, `gammaMat`, `validParsevalSeq`, `IsMatrixDFNS`. | Documented in `## Formalization Notes` §1 with compiling counterexample on `exam1Seq` and repaired $p = 16$ Parseval DFNS. | `SOURCE_ERRATA_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Theorem 3.1 (`lalitkv-2.tex:822-863`) | `Papers.arxiv_2508_00389.thm_PerMI`, `Papers.arxiv_2508_00389.isMatrixDFNS_add_of_isMatrixBessel` | `(hN : 0 < N)`, `(hr : Odd r)`, `(hn : 0 < n)`, `hf : IsMatrixDFNS f a₀ b₀`, a.e. bound `‖F(f j + g j)(x)‖ ≤ ε`, `ε < 2^(p-1) * ε^2 * n^2`, and `2^(p-1) * ε^2 * n^2 < a₀`. | `IsMatrixDFNS g ((√a₀ - √(2^(p-1) ε^2 n^2))^2) (2^p ε^2 n^2 + 2 b₀)`. | `IsMatrixDFNS`, `fourierEquiv`, `omegaSet N`. | Jointly instantiated on `validParsevalSeq` and `pertValidSumSeq` ($N=2, r=1, n=2, p=16, a_0=b_0=1, \varepsilon=1/500$) in `isMatrixDFNS_pertValidSumSeq`; `0 < p` and `0 < ε` derived without extra binders. | `GENERALIZES` |
| Example 3.2 (`lalitkv-2.tex:865-997`) | `Papers.arxiv_2508_00389.pertExamSeq`, `Papers.arxiv_2508_00389.fourierEquiv_pertExamSeq_ae`, `Papers.arxiv_2508_00389.not_norm_fourierEquiv_exam1Seq_add_pertExamSeq_le`, `Papers.arxiv_2508_00389.not_isMatrixDFNS_pertExamSeq`, `Papers.arxiv_2508_00389.isMatrixDFNS_pertValidSumSeq` | Concrete $N = 2, r = 1, n = 2$; source uses $p = 8$ (`pertExamSeq`), repaired witness uses $p = 16$ (`pertValidSumSeq`). | Disproves both $\lVert\mathcal{F}(\mathbf{f}_j + \mathbf{g}_j)(x)\rVert \le 1/25$ (for $j=2$, norm is $\sqrt{2402}/25$ a.e.) and DFNS property of `pertExamSeq`, and proves DFNS property of `pertValidSumSeq`. | `pertExamSeq`, `exam1Seq`, `pertValidSumSeq`, `IsMatrixDFNS`. | Documented in `## Formalization Notes` §2 with compiling counterexamples and $p = 16$ intended-domain witness. | `SOURCE_ERRATA_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Theorem 3.3 (`lalitkv-2.tex:1011-1056`) | `Papers.arxiv_2508_00389.thm_PerMIIx`, `Papers.arxiv_2508_00389.thm_PerMIIx_mul`, `Papers.arxiv_2508_00389.isMatrixDFNS_pertValidRelSeq`, `Papers.arxiv_2508_00389.not_isMatrixDFNS_pertValidRelSeq_fin8` | `(hN : 0 < N)`, `(hr : Odd r)`, `(hn : 0 < n)`, `hf : IsMatrixDFNS f a₀ b₀`, `(hε0 : 0 < ε)`, a.e. relative-error bound (with explicit `F(f j)(x) ≠ 0` a.e. guard in quotient form `thm_PerMIIx`), and `ε^2 < a₀ / (2^(p-1) (N + b₀)^2 n^2)`. | `IsMatrixDFNS g ((√a₀ - √(2^(p-1) ε^2 (N + b₀)^2 n^2))^2) (2^p ε^2 (N + b₀)^2 n^2 + 2 b₀)` for general `p` (fixing line 1020 `\mathbb{N}_8` typo). | `IsMatrixDFNS`, `fourierEquiv`, `omegaSet N`. | Guarded `/ 0` in both quotient hypothesis (`hnz`) and `a₀ / (...)` (`hn : 0 < n`); jointly instantiated on `pertValidRelSeq` ($\varepsilon = 1/2000$) in `isMatrixDFNS_pertValidRelSeq` with $\mathbb{N}_8$ counterexample `not_isMatrixDFNS_pertValidRelSeq_fin8` (`## Formalization Notes` §3). | `SOURCE_ERRATA_REPAIRED` (with counterexample in `## Formalization Notes`) |

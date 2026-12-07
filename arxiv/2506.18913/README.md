# Formalization of *p-adic Ghobber-Jaming Uncertainty Principle* (`arXiv:2506.18913`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Mahesh Krishna, *p-adic Ghobber-Jaming Uncertainty Principle* (`arXiv:2506.18913`, source dated 2026-02-13, `P-ADIC_GHOBBER-JAMING.tex`), built inside `namespace Papers.arxiv_2506_18913` on shared canonical carriers from `Mathlib` and `PaperLib`.

## Formalization Notes

Compiled source checked: `P-ADIC_GHOBBER-JAMING.tex` (`arXiv:2506.18913`, dated 2026-02-13). Both discrepancies below are minor typographical misprints in the preprint whose intended statements are clear from the surrounding proofs and are proved in full downstream.

### 1. Bilinear Left-Additivity Misprint in Definition 2.1 (item (iii))

- **Location**: `P-ADIC_GHOBBER-JAMING.tex`, Section 2, Definition 2.1, item (iii) (line 160).
- **Literal printed text**:
  $$\langle \alpha x + y, z \rangle = \alpha \langle x, y \rangle + \langle y, z \rangle \quad \forall \alpha \in \mathbb{K},\, x, y, z \in \mathcal{X}.$$
- **Note**: The first right-hand inner product misprints $\langle x, y \rangle$ in place of $\langle x, z \rangle$. On any space satisfying nondegeneracy (i) and symmetry (ii), the literal equation forces $\mathcal{X} = \{0\}$ (`Papers.arxiv_2506_18913.padicInnerProduct_literal_add_left_forces_zero` in [EntropyAndErrata.lean](Papers/arxiv_2506_18913/EntropyAndErrata.lean)).
- **Genuine-carrier counterexample**: On Kalisch's standard $1$-dimensional $2$-adic Hilbert space $\mathbb{Q}_2^1$ (`Fin 1 → ℚ_[2]`, verified in `Papers.arxiv_2506_18913.padicPi_two_one_isPadicHilbertSpace`), taking $\alpha = 1$, $x = (1)$, $y = (0)$, $z = (1)$ yields $\langle \alpha x + y, z \rangle = 1 \neq 0 = \alpha \langle x, y \rangle + \langle y, z \rangle$. Formalized in `Papers.arxiv_2506_18913.padicInnerProduct_literal_add_left_false`.
- **Resolution used in the formalization**: We use the intended left-linear axiom $\langle \alpha x + y, z \rangle = \alpha \langle x, z \rangle + \langle y, z \rangle$ carried by `NormedSpace.IsPadicInnerProduct` (`PaperLib.Analysis.NormedSpace.PadicHilbert`), under which all Section 2 results hold verbatim.

### 2. Swapped Complement Sets in Theorem 3.5

- **Location**: `P-ADIC_GHOBBER-JAMING.tex`, Section 3, Theorem 3.5 (following Theorem 3.4; lines 458–469, inequality at line 466).
- **Literal printed text**: Under the hypothesis $\max_{j \in M, k \in N} |f_j(\omega_k)| < 1$ (line 462), the displayed inequality (line 466) reads
  $$\|x\| \leq \left(\frac{1}{1 - \max_{j \in M, k \in N} |f_j(\omega_k)|}\right) \max\left\{\max_{k \in M^c} |g_k(x)|, \max_{j \in N^c} |f_j(x)|\right\}.$$
- **Note**: Interchanging $(\{f_j\}, \{\tau_j\})$ with $(\{g_k\}, \{\omega_k\})$ and $M$ with $N$ in Theorem 3.4 yields $k \in N^c$ on $|g_k(x)|$ and $j \in M^c$ on $|f_j(x)|$; line 466 inadvertently keeps $M^c$ with $g_k$ and $N^c$ with $f_j$. Note that the subsequent support-uniqueness sentence (line 468, assuming $x$ is supported on $M$ in $\{\tau_j\}$ and on $N$ in $\{\omega_k\}$) already matches the intended indexing.
- **Genuine-carrier counterexample**: On $\mathbb{Q}_2^3$ (`Fin 3 → ℚ_[2]`) with the standard orthonormal basis $(f_j, \tau_j) = (\zeta_j, e_j)$, its cyclic shift $(g_k, \omega_k) = (\zeta_{k+1 \bmod 3}, e_{k+1 \bmod 3})$, $M = \{0\}$, $N = \{1\}$, and $x = e_1 = (0, 1, 0)$, all standing hypotheses hold with $\max_{j \in M, k \in N} |f_j(\omega_k)| = |\zeta_0(e_2)| = 0 < 1$, while $\|x\| = 1 > 0 = \max\{\max_{k \in M^c} |g_k(x)|, \max_{j \in N^c} |f_j(x)|\}$. Formalized in `Papers.arxiv_2506_18913.nonarchimedeanGhobberJaming_swapped_literal_false` ([NonarchimedeanGhobberJaming.lean](Papers/arxiv_2506_18913/NonarchimedeanGhobberJaming.lean)).
- **Formalization**: Replacing $\max\{\max_{k \in M^c} |g_k(x)|, \max_{j \in N^c} |f_j(x)|\}$ with $\max\{\max_{j \in M^c} |f_j(x)|, \max_{k \in N^c} |g_k(x)|\}$ gives the valid uncertainty inequality (`Papers.arxiv_2506_18913.nonarchimedeanGhobberJaming_swapped`), from which the unchanged support-uniqueness corollary (line 468) follows directly (`Papers.arxiv_2506_18913.nonarchimedeanGhobberJaming_swapped_support_uniqueness`).

## Source & Attribution

- **Title**: *p-adic Ghobber-Jaming Uncertainty Principle*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2026 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.18913 (`arXiv:2506.18913v2`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- All results in Sections 2 and 3—together with the finite-dimensional classical uncertainty principles (`functionalGhobberJaming_*`, `ghobberJaming_*`, `deutsch_uncertainty`, `buzano_inequality`)—are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.
- In Section 1, the Euclidean Nazarov–Jaming uncertainty theorems (`nazarovJaming_uncertainty`, `nazarovJaming_support_uniqueness`, `nazarovJaming_unitBall_witness` in `ClassicalUncertainty.lean`) invoke the published external pillar `MeasureTheory.nazarov_jaming_uncertainty` from `PaperLib.Analysis.Fourier.NazarovJaming` (Nazarov 1993; Jaming 2007).
- Two minor typographical discrepancies in the compiled preprint source are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`; all downstream theorems use the intended mathematical statements.
- Two open research questions posed at the end of Section 3 (Questions 3.7 and 3.9: p-adic analogues of Deutsch's entropic uncertainty principle and Buzano's inequality) are recorded as open problems rather than claimed theorems; `classicalBuzano_fails_padicFive` illustrates why the classical factor `1/2` in Buzano's inequality fails on `Fin 2 → ℚ_[5]`.

## Module Map

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2506_18913`) |
|:--- |:--- |:--- |
| [ClassicalUncertainty.lean](Papers/arxiv_2506_18913/ClassicalUncertainty.lean) | Sec. 1 (Thms. 1.1, 1.2, 1.3), Sec. 3 (Thms. 3.6, 3.8) | `nazarovJaming_uncertainty`, `functionalGhobberJaming_uncertainty`, `ghobberJaming_uncertainty`, `ghobberJaming_support_uniqueness`, `deutsch_uncertainty`, `buzano_inequality` |
| [PadicHilbertBasis.lean](Papers/arxiv_2506_18913/PadicHilbertBasis.lean) | Sec. 2 (Def. 2.1, Ex. 2.2, Def. 2.3, properties (i)–(iv), Thm. 2.4) | `IsPadicOrthonormalBasis`, `IsPadicOrthonormalBasis.fourier_expansion`, `IsPadicOrthonormalBasis.parseval_norm`, `IsPadicOrthonormalBasis.parseval_inner`, `exists_padicIsometry_not_preservesInner`, `exists_padicPreservesInner_not_isometry`, `isPadicOrthonormalBasis_iff_exists_unitary` |
| [NonarchimedeanBanachBasis.lean](Papers/arxiv_2506_18913/NonarchimedeanBanachBasis.lean) | Sec. 3 (Def. 3.1, Ex. 3.2, properties (i)–(v), Thm. 3.3) | `IsDualOrthonormalBasis`, `IsDualOrthonormalBasis.toIsAuerbachSystem`, `IsDualOrthonormalBasis.basis_expansion`, `IsDualOrthonormalBasis.parseval_norm`, `IsDualOrthonormalBasis.dual_expansion`, `IsDualOrthonormalBasis.dual_parseval_norm`, `isDualOrthonormalBasis_iff_exists_linearIsometryEquiv` |
| [PadicGhobberJaming.lean](Papers/arxiv_2506_18913/PadicGhobberJaming.lean) | Sec. 2 (Thm. 2.5, Eqs. (2)–(4)) | `padicSubsetNorm`, `padicProj`, `padicProjCLM`, `padicCrossCoherence`, `opNorm_padicCrossProj_le`, `padicSupport_lower_bound`, `padicGhobberJaming_uncertainty`, `padicGhobberJaming_support_uniqueness`, `padicGhobberJaming_witness_padicThree` |
| [NonarchimedeanGhobberJaming.lean](Papers/arxiv_2506_18913/NonarchimedeanGhobberJaming.lean) | Sec. 3 (Thm. 3.4, Eqs. (5)–(7), Thm. 3.5, norm remark) | `banachSubsetNorm`, `banachProj`, `banachBasisChangeEquiv`, `opNorm_banachCrossProj_le`, `banachSupport_lower_bound`, `nonarchimedeanGhobberJaming_uncertainty`, `nonarchimedeanGhobberJaming_support_uniqueness`, `nonarchimedeanGhobberJaming_swapped_literal_false`, `nonarchimedeanGhobberJaming_swapped`, `nonarchimedeanGhobberJaming_witness_padicThree` |
| [EntropyAndErrata.lean](Papers/arxiv_2506_18913/EntropyAndErrata.lean) | Sec. 3 (`p`-adic Shannon entropy, Question 3.9 illustration), Sec. 2 (Def. 2.1 (iii) refutation) | `padicShannonEntropy`, `padicEntropyDomain`, `padicShannonEntropy_nonneg`, `padicShannonEntropy_witness_padicFive`, `classicalBuzano_fails_padicFive`, `padicInnerProduct_literal_add_left_false`, `padicInnerProduct_literal_add_left_forces_zero` |

## Upstream Canonical Carriers

- `PaperLib.Analysis.NormedSpace.PadicHilbert`: `NormedSpace.IsPadicInnerProduct`, `NormedSpace.IsPadicHilbertSpace`, `NormedSpace.PadicInnerProductSpace`, `NormedSpace.padicInner`, `NormedSpace.isPadicHilbertSpace_padicPi`
- `PaperLib.Analysis.NormedSpace.Auerbach`: `NormedSpace.IsAuerbachSystem`
- `PaperLib.Analysis.PFrame.FiniteOrthonormal`: `NormedSpace.IsFinitePOrthonormalBasis`
- `PaperLib.Analysis.InnerProductSpace.BasisCoherence`: `OrthonormalBasis.mutualCoherence`
- `PaperLib.Analysis.InnerProductSpace.NumericalRange`: `InnerProductSpace.norm_inner_mul_inner_le`
- `PaperLib.InformationTheory.EntropicUncertainty.Basic`: `InnerProductSpace.frameShannonEntropy`, `InnerProductSpace.frameShannonEntropy_le_log_card`
- `PaperLib.Analysis.Fourier.NazarovJaming`: `MeasureTheory.nazarov_jaming_uncertainty`, `MeasureTheory.nazarov_jaming_support_uniqueness`

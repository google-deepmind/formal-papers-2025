# A unified approach to spinor duals via Clifford algebras and $G_\Omega$ groups (`arXiv:2512.00238v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

> **Important Scope Notice (Refuted Claims):** Three key results claimed in the source preprint—**Theorem II.2** (`dual_TCAM_arxiv.tex:346–369`), **Theorem IV.1** (`dual_TCAM_arxiv.tex:538–544`), and **Corollary IV.1** (`dual_TCAM_arxiv.tex:562–568`)—are irreparably false under all standing hypotheses on well-posed canonical definitions. Rather than admitting unsound assumptions, this formalization proves explicit, `sorry`-free disproof theorems for all three results under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) together with joint standing-hypothesis non-vacuity witnesses, omits conditional proofs of their refuted maximal-group claims, and formalizes every sound definition, theorem, table, equation, diagram, and repaired identity of the paper. See [Formalization Notes](#formalization-notes).

Formalization in Lean 4 of R. T. Cavalcanti and J. M. Hoff da Silva, *A unified approach to spinor duals via Clifford algebras and $G_\Omega$ groups*, pinned to [`arXiv:2512.00238v1`](https://arxiv.org/abs/2512.00238) (`dual_TCAM_arxiv.tex`). All Lean declarations live inside `namespace Papers.arxiv_2512_00238`, depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), and use zero `sorry`s and zero external megatheorem or conjecture axioms.

## Source & Attribution

* **Title:** A unified approach to spinor duals via Clifford algebras and $G_\Omega$ groups
* **Authors / Creators:** R. T. Cavalcanti, J. M. Hoff da Silva
* **Copyright:** Copyright © 2025 the author(s)
* **Source:** [`https://arxiv.org/abs/2512.00238`](https://arxiv.org/abs/2512.00238) (`arXiv:2512.00238v1`; categories `math-ph`, `math.MP`; submitted 2025-11-28, updated 2025-12-02)
* **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties (CC BY 4.0 §5).
* **Adaptation Notice:** This formalization is an AI-generated adaptation translating and verifying mathematical definitions, proofs, explicit matrix computations, and counterexamples in Lean 4 from the LaTeX preprint (`dual_TCAM_arxiv.tex`). No endorsement by the original authors is implied.

## Module Architecture

| File | Coverage (`dual_TCAM_arxiv.tex`) | Key Formalized Declarations |
| :--- | :--- | :--- |
| [../arxiv-2512.00238.lean](Papers/arxiv_2512_00238/) | Barrel export | Re-exports all eight modules in `Papers.arxiv_2512_00238` |
| [AlgebraicSpinors.lean](Papers/arxiv_2512_00238/AlgebraicSpinors.lean) | §II, Defs II.1–II.4 | `CliffordOneThree`, `clifford_anticomm`, `algebraicSpinorIdeal`, `algebraicDualSpinorIdeal`, `corner_eq_cornerSubmodule`, `algebraicDualPairing`, `algebraicAdjointSpinor`, `algebraicSpinorInner`, `algebraicSpinorInner_mul_left`, `weylPrimitiveIdempotent_isPrimitive`, `algebraicSpinorInner_nonvacuity` |
| [DiracMatrices.lean](Papers/arxiv_2512_00238/DiracMatrices.lean) | §II Eq. (2) | `matTwo`, `blockFour`, `pauliOne_eq_TauCeti_pauli`, `pauliTwo_eq_TauCeti_pauli`, `pauliThree_eq_TauCeti_pauli`, `pauliSigma`, `pauliBarSigma`, `weylGamma`, `weylGammaFive`, `weylGamma_anticomm`, `weylGamma_ordered_prod_eq_I_smul_weylGammaFive`, `weylCliffordRealHom`, `weylCliffordRealHom_injective`, `complexCliffordOneThreeEquivMatrixFour` |
| [WeylDiracDual.lean](Papers/arxiv_2512_00238/WeylDiracDual.lean) | §II Eqs. (1), (3)–(4), Thm II.1, Thm II.2 (refuted) | `generalSpinorDual`, `IsAdmissibleDelta`, `isAdmissibleDelta_blockFour_iff`, `isAdmissibleDelta_iff_entries`, `tauGammaZero`, `bivectorSigma`, `multivectorExpansion`, `isAdmissibleDelta_weylCliffordRealHom_iff_reverse`, `isAdmissibleDelta_not_mul_closed`, `theorem_2_2_disproof`, `isAdmissibleDelta_nonvacuity` |
| [DualMappingGroups.lean](Papers/arxiv_2512_00238/DualMappingGroups.lean) | §III, Def III.1, Eqs. (5)–(8), Thm III.1 | `IsReferenceDualMatrix`, `tauXi`, `IsAdmissibleOmega`, `omegaSpinorDual`, `omegaSpinorDual_eq_conjTranspose_mul`, `omegaSpinorDual_eq_conjTranspose_mul_reversed_iff`, `omegaSpinorDual_eq_conjTranspose_mul_of_commute`, `omegaSpinorDual_eq_conjTranspose_reversed_counterexample`, `deltaOfOmega`, `omegaOfDelta`, `isAdmissibleOmega_mul_iff_commute`, `isAdmissibleOmegaSubgroup_closure_iff`, `isAdmissibleOmegaSubgroup_nonvacuity`, `OmegaEquiv`, `omegaEquivClass`, `omegaEquiv_of_le` |
| [ElkoDualOperators.lean](Papers/arxiv_2512_00238/ElkoDualOperators.lean) | §III.A Table 1 & Appendix | `elkoXiDagger`, `elkoXi`, `isReferenceDualMatrix_elkoXi`, `dualMapG`, `dualMapF`, `dualMapFAppendix`, `dualMapH`, `dualMapHInv`, `dualMapHInv_eq_matrix`, `dualMapH_mul_dualMapHInv`, `isAdmissibleOmega_dualMap*`, `omegaSpinorDual_elko_counterexample` |
| [ParticularDualGroups.lean](Papers/arxiv_2512_00238/ParticularDualGroups.lean) | §III.A Table 2, §III.A L530, §V L639 | `groupGF`, `groupGXiDagger`, `groupGH`, `groupGF_mulEquiv_kleinFour`, `groupGXiDagger_mulEquiv_kleinFour`, `isKleinFour_groupGF`, `isKleinFour_groupGXiDagger`, `infinite_groupGH`, `groupGF_lt_groupGH`, `groupGF_entry_norm_le_one`, `groupGXiDagger_entry_norm_gt_one`, `unbounded_elkoXiDagger_family`, `omegaEquivClass_groupGF_ssubset_groupGH`, `exists_omegaEquivClass_groupGF_ssubset_groupGH` |
| [CliffordMatrixEmbeddings.lean](Papers/arxiv_2512_00238/CliffordMatrixEmbeddings.lean) | §IV, Thm IV.1 & Cor IV.1 isomorphisms, Eq. (9), block-diagonal embedding, `tikzcd` | `cliffordOneThreeEquivQuaternionMatrix`, `cliffordOneThreeUnitsEquivGL2H`, `gl2HToGL4C`, `cliffordOneThreeEvenEquivMatrixTwoC`, `cliffordOneThreeEvenUnitsEquivGL2C`, `gl2CToGL2H`, `gl2CToGL4C`, `spinOneThreeEquivSL2C`, `cliffordEvenGL2CToGL2H`, `tikzcd_upper_left_square_commutes`, `tikzcd_upper_left_square_not_commute_forall_algHom`, `tikzcd_triangle_not_commute_forall_algHom`, `tikzcd_compatible_right_triangle_not_commute`, `tikzcd_bottom_square_commutes`, `tikzcd_bottom_triangle_commutes` |
| [CliffordGroupHierarchy.lean](Papers/arxiv_2512_00238/CliffordGroupHierarchy.lean) | §IV, Eq. (10), `tikzpicture`, `SO⁺(1,3)`, Thm IV.1 & Cor IV.1 (refuted) | `spinToPinOneThree`, `pinToLipschitzOneThree`, `lipschitzToCliffordUnitsOneThree`, `mem_lipschitzGroup_iff_untwisted`, `restrictedLorentzGroup`, `mem_restrictedLorentzGroup_iff_orthochronous`, `mem_restrictedLorentzGroup_iff_matrix_zero_zero_pos`, `restrictedLorentzGroup_lt_top`, `specialOrthogonalToOrthogonal_range_lt_top`, `spinToPinOneThree_not_surjective`, `weylCliffordUnits_not_surjective`, `mem_ker_cliffordFullCoverToOrthogonal_one_three_iff`, `mem_ker_spinToOrthogonal_one_three_iff`, `pinOneThreeQuotientEquivOrthogonal`, `spinOneThreeQuotientEquivRestrictedLorentz`, `theorem_4_1_disproof`, `corollary_4_1_disproof`, `section_4_standing_nonvacuity` |
| [Formalization Notes](#formalization-notes) | Discrepancies & repairs | Detailed log of refuted claims and repaired identities mapping `arXiv:2512.00238v1` lines to formal theorems |

## Verification Status

* **Axioms:** All formalized declarations depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero `sorry`s, zero megatheorems, zero conjecture axioms.
* **Checks:** Passes `lake build`, `runLinter --no-build`, `module-system`, and static source/fidelity checks.

## Formalization Notes

All citations below refer to R. T. Cavalcanti and J. M. Hoff da Silva, *A unified approach to spinor duals via Clifford algebras and $G_\Omega$ groups*, [`arXiv:2512.00238v1`](https://arxiv.org/abs/2512.00238) (`dual_TCAM_arxiv.tex`). Every counterexample, disproof, and repair is formally verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

### Refuted Claims (False Under All Standing Hypotheses)

### 1. Theorem II.2 (`dual_TCAM_arxiv.tex:346–369`, `arXiv:2512.00238v1`)

* **Claim:** Under the generalized Dirac dual admissibility condition $\Delta^\dagger \gamma^0 = \gamma^0 \Delta$ (Eq. (3), `IsAdmissibleDelta`) and invertibility $\det(\Delta) \neq 0$, the corresponding multivector $A \in \mathbb{C} \otimes \mathcal{C}\ell_{1,3}$ constitutes a generic invertible element of the real Clifford algebra $\mathcal{C}\ell_{1,3}$.
* **Reason for falsity:** The conjugate-linear anti-involution $\tau(X) = \gamma^0 X^\dagger \gamma^0$ preserves real Clifford elements only when Clifford reversal preserves them ($\tau(\varphi(x)) = \varphi(\widetilde{x})$, proved in `tauGammaZero_weylCliffordRealHom`), because $\tau(XY) = \tau(Y)\tau(X)$ reverses products. On real Clifford basis multivectors, $\tau$ fixes scalars ($1$), vectors ($\gamma^\mu$), and the Eq. (4) pseudoscalar ($\gamma^5 = \gamma^0\gamma^1\gamma^2\gamma^3 = i\gamma_5$), while it **negates** real Clifford bivectors $\gamma^\mu \gamma^\nu$ ($\mu \neq \nu$) and spatial/Lorentzian trivectors $\gamma^\mu \gamma^\nu \gamma^\delta$ ($\mu,\nu,\delta$ distinct) — and likewise negates the Eq. (2) chiral matrix $\gamma_5 = \mathrm{diag}(-\mathbb{I}, \mathbb{I})$ — while fixing the Hermitian-covariant complexified generators $\sigma^{\mu\nu} = \frac{i}{2}[\gamma^\mu, \gamma^\nu] = i\gamma^\mu\gamma^\nu$ and $i\gamma^\mu\gamma^\nu\gamma^\delta$. Consequently:
  1. Invertible admissible matrices exist outside $\mathcal{C}\ell_{1,3}$ (e.g. $\sigma^{01} = i\gamma^0\gamma^1$ satisfies `IsAdmissibleDelta` and `det ≠ 0` yet lies outside `Set.range weylCliffordRealHom`);
  2. Invertible elements of $\mathcal{C}\ell_{1,3}^\times$ fail admissibility (e.g. $e_1 e_2 \in \mathcal{C}\ell_{1,3}^\times$ has $\widetilde{e_1 e_2} = e_2 e_1 = -e_1 e_2 \neq e_1 e_2$, so $\gamma^1 \gamma^2$ violates $\Delta^\dagger \gamma^0 = \gamma^0 \Delta$);
  3. Admissible invertible matrices $\Delta$ are not closed under multiplication ($\sigma^{01}\sigma^{02} = \gamma^1\gamma^2$ is inadmissible).
* **Formal disproof & sharp repair (`WeylDiracDual.lean`):**
  * Disproof: `Papers.arxiv_2512_00238.theorem_2_2_disproof` and `Papers.arxiv_2512_00238.isAdmissibleDelta_not_mul_closed`.
  * Sharp repair: `Papers.arxiv_2512_00238.isAdmissibleDelta_weylCliffordRealHom_iff_reverse` (`IsAdmissibleDelta (weylCliffordRealHom x) ↔ reverse x = x`).
  * Standing non-vacuity: `Papers.arxiv_2512_00238.isAdmissibleDelta_nonvacuity` (joint witness exhibiting non-identity invertible admissible elements inside and outside $\mathcal{C}\ell_{1,3}$).
* **Affected downstream results:** Theorem IV.1 (`dual_TCAM_arxiv.tex:538–544`) and Corollary IV.1 (`dual_TCAM_arxiv.tex:562–568`) rely on Theorem II.2 and are independently refuted below.

### 2. Theorem IV.1 (Section IV, `dual_TCAM_arxiv.tex:538–544`, `arXiv:2512.00238v1`)

* **Claim:** With $\Xi = \mathbb{I}$ ($\Omega = \gamma^0 \Delta \gamma^0$), the largest admissible $G_\Omega$ group is, up to isomorphism, $GL(2,\mathbb{H}) \simeq \mathcal{C}\ell_{1,3}^\times$.
* **Reason for falsity:** Both ingredients fail independently:
  1. By Theorem III.1 (`dual_TCAM_arxiv.tex:402–434`, formalized as `isAdmissibleOmegaSubgroup_commute`), *every* admissible subgroup $G_\Omega \le GL(4,\mathbb{C})$ is Abelian for any reference dual operator $\Xi$ satisfying $\Xi^2 = \mathbb{I}$ and $\Xi^\dagger = \gamma^0 \Xi \gamma^0$. Since $GL(2,\mathbb{H}) \simeq \mathcal{C}\ell_{1,3}^\times$ is non-Abelian, no injective group homomorphism from $GL(2,\mathbb{H})$ or $\mathcal{C}\ell_{1,3}^\times$ into $GL(4,\mathbb{C})$ can ever have an admissible $G_\Omega$ image;
  2. Under the Section IV choice $\Xi = \mathbb{I}$, both $\mathrm{diag}(i, 1) \in GL(2,\mathbb{H})$ (embedded via Eq. (9)) and $e_1 e_2 \in \mathcal{C}\ell_{1,3}^\times$ (embedded via `weylCliffordRealHom`) directly violate `IsAdmissibleOmega 1`.
* **Formal disproof & non-vacuity (`CliffordGroupHierarchy.lean`):**
  * Disproof: `Papers.arxiv_2512_00238.theorem_4_1_disproof`.
  * Joint standing non-vacuity: `Papers.arxiv_2512_00238.section_4_standing_nonvacuity`.

### 3. Corollary IV.1 (Section IV, `dual_TCAM_arxiv.tex:562–568`, `arXiv:2512.00238v1`)

* **Claim:** Restricting $\Delta$ to the even subalgebra $\mathcal{C}\ell_{1,3}^+$, the largest admissible $G_\Omega$ group is, up to isomorphism, $GL(2,\mathbb{C}) \simeq (\mathcal{C}\ell_{1,3}^+)^\times$.
* **Reason for falsity:** As with Theorem IV.1, $GL(2,\mathbb{C}) \simeq (\mathcal{C}\ell_{1,3}^+)^\times$ is non-Abelian (so no injective homomorphism into $GL(4,\mathbb{C})$ can land in an admissible $G_\Omega$ subgroup for any `IsReferenceDualMatrix Ξ`), and under $\Xi = \mathbb{I}$ both $i I_2 \in GL(2,\mathbb{C})$ (via the unnumbered block-diagonal embedding $\iota$) and $e_1 e_2 \in (\mathcal{C}\ell_{1,3}^+)^\times$ fail `IsAdmissibleOmega 1`.
* **Formal disproof (`CliffordGroupHierarchy.lean`):** `Papers.arxiv_2512_00238.corollary_4_1_disproof`.

**Affected downstream claims:** Conditional wrappers (`(hFalse : ...) -> ...`) for the refuted maximal-admissible-$G_\Omega$ claims of Theorem IV.1 (`dual_TCAM_arxiv.tex:538–544`) and Corollary IV.1 (`dual_TCAM_arxiv.tex:562–568`) — which depend on refuted Theorem II.2 (`dual_TCAM_arxiv.tex:346–369`) — are omitted in favor of the direct refutations `Papers.arxiv_2512_00238.theorem_2_2_disproof`, `Papers.arxiv_2512_00238.theorem_4_1_disproof`, and `Papers.arxiv_2512_00238.corollary_4_1_disproof`. All sound structural isomorphisms, embeddings, subgroup inclusions, diagram comparisons, and double-cover quotients in Section IV (`Cl(1,3)ˣ ≃* GL(2, ℍ)`, `(Cl⁺(1,3))ˣ ≃* GL(2, ℂ)`, `Spin⁺(1,3) ≃* SL(2, ℂ)`, Equations (9)–(10), the unnumbered block-diagonal embedding $\iota$, strict inclusions `SO⁺(1,3) < SO(1,3) < O(1,3)`, and `Pin(1,3)/{±1} ≃* O(1,3)`, `Spin⁺(1,3)/{±1} ≃* SO⁺(1,3)`) are fully formalized.

---

### Minor Discrepancies (Repaired and Proved Alongside Source Equations)

### 1. Pseudoscalar Normalization ($\gamma^0\gamma^1\gamma^2\gamma^3 = i\gamma_5$, `dual_TCAM_arxiv.tex:269–273` vs `344`)

* **Discrepancy:** Equation (2) (`dual_TCAM_arxiv.tex:269–273`) defines $\gamma_5 = \mathrm{diag}(-\mathbb{I}, \mathbb{I})$, whereas `dual_TCAM_arxiv.tex:344` writes $\gamma^5 = \gamma^0\gamma^1\gamma^2\gamma^3$. Direct multiplication in the Weyl representation gives $\gamma^0\gamma^1\gamma^2\gamma^3 = i \gamma_5$. In `WeylDiracDual.lean`, `multivectorExpansion` and `tauGammaZero_multivectorExpansion` follow Equation (4) (`dual_TCAM_arxiv.tex:344`) with $\gamma^5 = \gamma^0\gamma^1\gamma^2\gamma^3$.
* **Formal verification (`DiracMatrices.lean`, `WeylDiracDual.lean`):** `Papers.arxiv_2512_00238.weylGamma_ordered_prod_eq_I_smul_weylGammaFive` and `Papers.arxiv_2512_00238.tauGammaZero_volume_and_gammaFive` ($\tau(\gamma^0\gamma^1\gamma^2\gamma^3) = \gamma^0\gamma^1\gamma^2\gamma^3$, whereas $\tau(\gamma_5) = -\gamma_5$).

### 2. Trivector Conjugation Sign (`dual_TCAM_arxiv.tex:361–365`)

* **Discrepancy:** In the proof display at `dual_TCAM_arxiv.tex:361–365`, $\gamma^0 (\gamma^\mu \gamma^\nu \gamma^\delta)^\dagger \gamma^0$ (for distinct $\mu, \nu, \delta$) is written as $+\gamma^\mu \gamma^\nu \gamma^\delta$, omitting the minus sign arising from product reversal of three anticommuting matrices:
  $$\gamma^0 (\gamma^\mu \gamma^\nu \gamma^\delta)^\dagger \gamma^0 = \gamma^\delta \gamma^\nu \gamma^\mu = -\gamma^\mu \gamma^\nu \gamma^\delta.$$
  By contrast, the Hermitian-covariant basis element $i\gamma^\mu\gamma^\nu\gamma^\delta$ is fixed by $\tau$, as is $\gamma^5 = \gamma^0\gamma^1\gamma^2\gamma^3$.
* **Formal verification (`WeylDiracDual.lean`):** `Papers.arxiv_2512_00238.tauGammaZero_trivector` and `Papers.arxiv_2512_00238.tauGammaZero_multivectorExpansion`.

### 3. Factor Ordering in Definition III.1 Eq. (5) ($\psi^\star = \psi^\dagger \Omega \gamma^0 \Xi$ vs $\psi^\dagger \gamma^0 \Xi \Omega$, `dual_TCAM_arxiv.tex:376–382`)

* **Discrepancy:** Definition III.1 Eq. (5) (`dual_TCAM_arxiv.tex:379–380`) writes $\psi^\star = [\,\Omega\,\gamma^0\,\Xi\,\psi\,]^\dagger = \psi^\dagger\,\gamma^0\,\Xi\,\Omega$. Under the standing hypotheses $\Xi^2 = \mathbb{I}$, $\Xi^\dagger = \gamma^0 \Xi \gamma^0$ (`IsReferenceDualMatrix Ξ`), and $\Omega^\dagger = \Xi \gamma^0 \Omega \gamma^0 \Xi$ (`IsAdmissibleOmega Ξ Ω`), taking the conjugate transpose yields
  $$[\,\Omega\,\gamma^0\,\Xi\,\psi\,]^\dagger = \psi^\dagger (\gamma^0 \Xi)^\dagger \Omega^\dagger = \psi^\dagger (\gamma^0 \Xi)(\Xi \gamma^0 \Omega \gamma^0 \Xi) = \psi^\dagger\,\Omega\,\gamma^0\,\Xi.$$
  The paper's reversed ordering $\psi^\dagger\,\gamma^0\,\Xi\,\Omega$ holds for all $\psi$ if and only if $\Omega$ commutes with $\gamma^0\Xi$, and fails in general—both for $\Xi = \mathbb{I}, \Omega = \gamma^1, \psi = e_0$ (entry $(0,1)$ is $-1$ vs $1$) and at the Section III.A Elko parameters `(m, E, p, θ, φ) = (4, 5, 3, 0, 0)` with $\Xi = \mathrm{elkoXi}$, $\Omega = \Xi^\dagger$, $\psi = e_0$ (entry $(0,2)$ is $1$ vs $1/4$).
* **Formal verification (`DualMappingGroups.lean`, `ElkoDualOperators.lean`):**
  * Unconditional identity: `Papers.arxiv_2512_00238.omegaSpinorDual_eq_conjTranspose_mul`.
  * Exact criterion & restricted repair: `Papers.arxiv_2512_00238.omegaSpinorDual_eq_conjTranspose_mul_reversed_iff` and `Papers.arxiv_2512_00238.omegaSpinorDual_eq_conjTranspose_mul_of_commute`.
  * Counterexamples: `Papers.arxiv_2512_00238.omegaSpinorDual_eq_conjTranspose_reversed_counterexample` and `Papers.arxiv_2512_00238.omegaSpinorDual_elko_counterexample`.

### 4. Missing Factor of $i$ in Appendix Display of $\mathcal{F}(\theta,\phi)$ (`dual_TCAM_arxiv.tex:467–468` vs `667–674`)

* **Discrepancy:** Table 1 (`dual_TCAM_arxiv.tex:467–468`) defines $\mathcal{F}(\theta,\phi) = \frac{m}{2p}[\gamma^0, \Xi]$, whose matrix has a factor of $i$ in front of the real/phase matrix printed in the Appendix (`dual_TCAM_arxiv.tex:667–674`). With the Appendix display unscaled, `dualMapFAppendix^2 = -I_4`, whereas Table 1's $\mathcal{F} = i \cdot \mathrm{dualMapFAppendix}$ satisfies $\mathcal{F}^2 = \mathbb{I}$ (as required by Table 2, `dual_TCAM_arxiv.tex:509`).
* **Formal verification (`ElkoDualOperators.lean`):** `Papers.arxiv_2512_00238.dualMapF_eq_I_smul_appendixMatrix`, `Papers.arxiv_2512_00238.dualMapFAppendix_mul_self`, and `Papers.arxiv_2512_00238.dualMapF_mul_self`.

### 5. Missing $m^{-4}$ Prefactor in Appendix Display of $\mathcal{H}^{-1}(p^\mu)$ (`dual_TCAM_arxiv.tex:484–486` vs `718–725`)

* **Discrepancy:** Table 1 (`dual_TCAM_arxiv.tex:484–486`) states $\mathcal{H}^{-1}(p^\mu) = m^{-2}\Xi^\dagger\Xi = m^{-4}\gamma^0\mathcal{H}\gamma^0$, whereas the Appendix display (`dual_TCAM_arxiv.tex:718–725`) omits the overall $m^{-4}$ factor; without $m^{-4}$, $\mathcal{H}\mathcal{H}^{-1} = m^4 \mathbb{I}$ on the mass shell $E^2 - p^2 = m^2$.
* **Formal verification (`ElkoDualOperators.lean`):** `Papers.arxiv_2512_00238.dualMapHInv_eq_conjTranspose_conjugate`, `Papers.arxiv_2512_00238.dualMapHInv_eq_matrix`, and `Papers.arxiv_2512_00238.dualMapH_mul_dualMapHInv`.

### 6. Non-Commutativity of the Upper-Left Square and Right Triangle in the Section IV `tikzcd` Diagram (`dual_TCAM_arxiv.tex:573–586`)

* **Discrepancy:** Two upper faces of the Section IV `tikzcd` diagram fail to commute under the canonical Clifford matrix isomorphisms and entrywise embeddings:
  1. **Upper-left square (`dual_TCAM_arxiv.tex:574–575`):** Comparing $(\mathcal{C}\ell_{1,3}^+)^\times \xrightarrow{\simeq} GL(2,\mathbb{C}) \hookrightarrow GL(2,\mathbb{H})$ against $(\mathcal{C}\ell_{1,3}^+)^\times \hookrightarrow \mathcal{C}\ell_{1,3}^\times \xrightarrow{\simeq} GL(2,\mathbb{H})$, no entrywise $\mathbb{R}$-algebra embedding $f : \mathbb{C} \to \mathbb{H}$ (including `complexToQuaternion` / `gl2CToGL2H`) makes the square commute: the central volume unit $\omega = e_0 e_1 e_2 e_3 \in (\mathcal{C}\ell_{1,3}^+)^\times$ maps to scalar $i I_2 \in M_2(\mathbb{C})$ (hence diagonal $(f i) I_2$), whereas under `cliffordOneThreeEquivQuaternionMatrix` its $(0,0)$ entry vanishes. Defining instead the Clifford-compatible embedding `cliffordEvenGL2CToGL2H` induced by $\mathcal{C}\ell_{1,3}^+ \hookrightarrow \mathcal{C}\ell_{1,3}$ makes the upper-left square commute.
  2. **Right-hand triangle (`dual_TCAM_arxiv.tex:574–576`):** Equation (9) (`dual_TCAM_arxiv.tex:547–557`) embeds $GL(2,\mathbb{H}) \hookrightarrow GL(4,\mathbb{C})$ as an $\mathbb{R}$-algebra homomorphism whose images in $M_4(\mathbb{C})$ always have real trace (`trace.im = 0`), whereas the unnumbered block-diagonal embedding $\iota(A) = \mathrm{diag}(A, A)$ (`dual_TCAM_arxiv.tex:583–586`) maps $i I_2$ to trace $4i$. Consequently, the right-hand triangle $GL(2,\mathbb{C}) \hookrightarrow GL(2,\mathbb{H}) \hookrightarrow GL(4,\mathbb{C})$ versus $\iota$ fails at $i I_2$ for every entrywise $\mathbb{R}$-algebra embedding $\mathbb{C} \hookrightarrow \mathbb{H}$, and likewise fails for the compatible embedding `cliffordEvenGL2CToGL2H`.
  Meanwhile, the lower square (`Spin⁺(1,3) ≃ SL(2, ℂ) ↪ GL(2, ℂ)` vs `(Cl⁺(1,3))ˣ ≃ GL(2, ℂ)`) and bottom triangle commute unconditionally.
* **Formal verification (`CliffordMatrixEmbeddings.lean`):**
  * Upper-left square: `Papers.arxiv_2512_00238.tikzcd_upper_left_square_not_commute_forall_algHom`, `Papers.arxiv_2512_00238.tikzcd_upper_left_square_not_commute`, and compatible repair `Papers.arxiv_2512_00238.tikzcd_upper_left_square_commutes`.
  * Right-hand triangle: `Papers.arxiv_2512_00238.tikzcd_triangle_not_commute_forall_algHom`, `Papers.arxiv_2512_00238.tikzcd_triangle_not_commute`, and `Papers.arxiv_2512_00238.tikzcd_compatible_right_triangle_not_commute`.
  * Commuting lower faces: `Papers.arxiv_2512_00238.tikzcd_bottom_square_commutes` and `Papers.arxiv_2512_00238.tikzcd_bottom_triangle_commutes`.
* *(Notation note: in the Section IV `tikzpicture` nodes at `dual_TCAM_arxiv.tex:611, 615`, $\operatorname{Spin}(1,3)$ denotes the connected spin group $\operatorname{Spin}^+(1,3)$ written in Equation (10) at line 592.)*

# Tensorization of Neural Networks for Improved Privacy and Interpretability (`arXiv:2501.06300v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, cross-interpolation
theory, gauge-freedom and privacy properties, AKLT symmetry-protected topological (SPT) phase
invariants, and Tensor Train Matrix (TTM) compression/complexity analysis from **Pareja Monturiol,
Pozas-Kerstjens, and Pérez-García (2025)**.

---

## Formalization Notes

The notes below record four statement discrepancies in `arXiv:2501.06300v3` (plus one `v2`-only
quantization typo already fixed in `v3`, documented in Note 3 for historical completeness)
identified while formalizing the compiled LaTeX source `tensorization.tex` (and `tensorization.bbl`)
of:

> José Ramón Pareja Monturiol, Alejandro Pozas-Kerstjens, and David Pérez-García,
> *"Tensorization of neural networks for improved privacy and interpretability"*,
> `arXiv:2501.06300v3` (*SciPost Phys. Core* **8**, 095 (2025),
> DOI: `10.21468/SciPostPhysCore.8.4.095`).

For each item below, we cite the exact section and equation numbering in `arXiv:2501.06300v3`
(following the section-wise numbering of `tensorization.tex` / `tensorization.bbl`), explain the
mathematical discrepancy, reference the formal Lean 4 counterexample evaluated on concrete
intended-domain objects satisfying all standing assumptions, and state the amended theorem proved
under standard Lean axioms.

---

### 1. Non-Uniqueness of Core Determining Equations under Non-Minimal TT Ranks

* **Source location**: Section 2.1, Proposition 2.1 (eqs. (2.4)–(2.5)), `tensorization.tex` (`arXiv:2501.06300v3`).
* **Statement in the paper**: Proposition 2.1 assumes that $f : [d_1] \times \cdots \times [d_n] \to \mathbb{R}$
  admits a tensor-train representation with bond dimensions $r_1, \ldots, r_{n-1}$ (Definition 1.1)
  and that each matrix $\Phi_k : ([d_1] \times \cdots \times [d_k]) \times [r_k] \to \mathbb{R}$
  has the same column space as the $k$-th unfolding matrix of $f$. It concludes that each of the Core
  Determining Equations (eqs. (2.4)–(2.5)) has a **unique** solution $G_1, \ldots, G_n$, and that
  these solutions contract to $f$. (The text cites Hur, Hoskins, Lindsey, Stoudenmire, and Khoo,
  Ref. [63] / `arXiv:2202.11788`, where uniqueness holds when $r_k$ equals the exact unfolding rank
  so that $\Phi_k$ has full column rank.)
* **Note**: Definition 1.1 only requires the existence of a TT representation
  with bond dimensions $r_1, \ldots, r_{n-1}$, which imposes the upper bound
  $\mathrm{rank}(f_{1:k}) \le r_k$ rather than equality. Whenever $r_k > \mathrm{rank}(f_{1:k})$,
  any $d_{1:k} \times r_k$ matrix $\Phi_k$ whose column space equals $\mathrm{range}(f_{1:k})$ has a
  nontrivial right kernel ($\dim \ker(\Phi_k) \ge r_k - \mathrm{rank}(f_{1:k}) \ge 1$). Adding any
  nonzero vector from $\ker(\Phi_{k-1})$ to a column of $G_k(\cdot, x_k, \alpha_k)$ (or to
  $G_n(\cdot, x_n)$) yields a distinct solution to eqs. (2.4)–(2.5) that still contracts to $f$.
  Existence of a solution and exact reconstruction $G_1 \cdots G_n = f$ hold unconditionally under
  the stated column-space hypothesis; uniqueness requires $\Phi_k$ to have full column rank, i.e.,
  minimal TT ranks $r_k = \mathrm{rank}(f_{1:k})$.
* **Formal counterexample**: `Papers.arxiv_2501_06300.erratum1_cde_nonunique_fin_two`
  (`Papers/arxiv-2501.06300/CoreEquations.lean`): for $n = 2$ modes with $d_1 = d_2 = 2$, bond
  dimensions $(r_0, r_1, r_2) = (1, 2, 1)$, the nonzero constant tensor $f \equiv 1$ over
  $\mathbb{R}$, and the $2 \times 2$ all-ones factor $\Phi_1$, $f$ admits a TT representation with
  bond dimension $r_1 = 2$ and $\mathrm{range}(\Phi_1) = \mathrm{range}(f_{1:1})$, yet two distinct
  TT core tuples $G^{(1)} \ne G^{(2)}$ both satisfy `Papers.arxiv_2501_06300.SatisfiesCDE` and
  evaluate to $f$.
* **Amended statements**:
  * Existence and exact reconstruction under the paper's stated hypotheses:
    `Papers.arxiv_2501_06300.exists_satisfiesCDE` and
    `Papers.arxiv_2501_06300.eval_eq_of_satisfiesCDE`
    (`Papers/arxiv-2501.06300/CoreEquations.lean`).
  * Unique solvability under full column rank / minimal TT rank (`TensorTrain.HasTTRank`):
    `Papers.arxiv_2501_06300.existsUnique_satisfiesCDE_of_mulVec_injective`,
    `Papers.arxiv_2501_06300.mulVec_injective_of_range_eq_and_rank_eq`, and
    `Papers.arxiv_2501_06300.existsUnique_satisfiesCDE_of_hasTTRank`
    (`Papers/arxiv-2501.06300/CoreEquations.lean`), instantiated on a concrete $3$-mode rank-$(2,2)$
    tensor in `Papers.arxiv_2501_06300.exists_unique_cde_witness_fin_three`.

---

### 2. Deduplicated Prefix Indexing in the Recursive Left-Sketch Step $s_k$

* **Source location**: Section 2.2.1, eqs. (2.10)–(2.11), and Section 2.3, eqs. (2.24)–(2.26),
  `tensorization.tex` (`arXiv:2501.06300v3`).
* **Statement in the paper**: Section 1.3 (lines 232–233) defines $N_{1:k}$ as the number of
  **unique** prefix tuples in $\mathbf{x}_{1:k}$, and Section 2.2.1 (eq. (2.10), lines 359–364)
  indexes the left sketch $S_k : [N_{1:k}] \times [d_{1:k}] \to \mathbb{R}$ over
  $\beta_k \in [N_{1:k}]$. To express $S_k$ recursively from $S_{k-1}$, eq. (2.11) (lines 366–372)
  and its continuous counterpart eqs. (2.24)–(2.25) (lines 486–500) define
  $s_k : [N_{1:k}] \times [N_{1:k-1}] \times [d_k] \to \mathbb{R}$ by setting
  $s_k(\beta_k, \beta_{k-1}, x_k) = 1$ if $\beta_k = \beta_{k-1}$ and $x_k = \mathbf{x}_k^{\beta_k}$,
  and $0$ otherwise.
* **Note**: Even when the $N$ full pivots $\mathbf{x}^1, \ldots, \mathbf{x}^N$
  are pairwise distinct, two pivots can share the same $(k-1)$-prefix while differing at coordinate
  $k$, giving $N_{1:k-1} < N_{1:k}$. In that case, any deduplicated index
  $\beta_k \in \{N_{1:k-1} + 1, \ldots, N_{1:k}\}$ has no matching integer
  $\beta_{k-1} \in [N_{1:k-1}]$ satisfying $\beta_k = \beta_{k-1}$, so row $\beta_k$ of the
  product $S_{k-1} s_k$ is identically zero whereas row $\beta_k$ of $S_k$ is a standard basis
  vector. The recurrence $S_k = S_{k-1} s_k$ holds either (a) on deduplicated prefix sets when the
  condition $\beta_k = \beta_{k-1}$ is replaced by prefix compatibility
  $(\mathbf{x}_{1:k-1}^{\beta_{k-1}}, x_k) = \mathbf{x}_{1:k}^{\beta_k}$, or (b) verbatim with
  integer equality $\beta_k = \beta_{k-1} \in [N]$ prior to prefix deduplication.
* **Formal counterexample**:
  `Papers.arxiv_2501_06300.erratum2_recursive_step_dedup_counterexample`
  (`Papers/arxiv-2501.06300/TTRSSAlgorithm.lean`): for $n = 3$ modes with $d = (2, 2, 2)$ and two
  distinct pivots $\mathbf{x}^1 = (0, 0, 0)$ and $\mathbf{x}^2 = (0, 1, 1)$, we have
  $N_{1:1} = 1 < 2 = N_{1:2}$; the literal integer-equality tensor `sPaper` produces an identically
  zero second row in $S_1 s_2$, violating $S_2 = S_1 s_2$.
* **Amended statements**:
  * Prefix-matching step tensor `Papers.arxiv_2501_06300.stepSketch` on deduplicated prefix sets:
    `Papers.arxiv_2501_06300.leftSketchMat_recurrence` and
    `Papers.arxiv_2501_06300.systemMat_eq_leftSketchMat_mul`
    (`Papers/arxiv-2501.06300/TTRSSAlgorithm.lean`).
  * Verbatim index-equality step tensor `Papers.arxiv_2501_06300.stepSketchPaper` on
    un-deduplicated $[N]$ pivots: `Papers.arxiv_2501_06300.leftSketchMat_recurrence_raw`
    (`Papers/arxiv-2501.06300/TTRSSAlgorithm.lean`).

---

### 3. Positive-Exponent Typo in Slater Function Quantization (`arXiv:2501.06300v2` only; fixed in `v3`)

* **Source location**: Section 3.1.2 (*Slater Functions*), eq. (3.5) (`arXiv:2501.06300v2`;
  already corrected to $2^{-j}$ in `arXiv:2501.06300v3`).
* **Statement in the paper**: For $z \in [0, L]^m$, the `v2` preprint discretized each coordinate
  $z_i$ into $2^l$ steps via binary digits $(x_{i,1}, \ldots, x_{i,l}) \in \{0, 1\}^l$ and wrote
  $z_i = L \sum_{j=1}^l x_{i,j} 2^j$ (citing Savostyanov and Oseledets, Ref. [110], for quantized
  TT approximation on $[0, L]^m$ with $L = 10$ and $l \in \{20, 40, 100\}$). The pinned `v3`
  manuscript already writes the corrected negative-exponent formula
  $z_i = L \sum_{j=1}^l x_{i,j} 2^{-j}$, which matches `Papers.arxiv_2501_06300.slaterGrid`
  directly.
* **Note**: Because the exponents $2^j$ ($j \ge 1$) are positive rather than
  negative ($2^{-j}$), every nonzero bit vector $(x_{i,1}, \ldots, x_{i,l}) \in \{0, 1\}^l$ yields
  $z_i \ge 2L > L$ (for $L > 0$), placing all $2^l - 1$ nonzero grid points strictly outside the
  stated interval $[0, L]$. Standard quantics / dyadic binary discretization into $2^l$ steps on
  $[0, L]$ uses negative powers $z_i = L \sum_{j=1}^l x_{i,j} 2^{-j}$ (or step size $L / 2^l$).
* **Formal counterexamples**:
  `Papers.arxiv_2501_06300.erratum3_slater_quantization_exceeds_domain` and
  `Papers.arxiv_2501_06300.erratum3_slater_quantization_paper_params`
  (`Papers/arxiv-2501.06300/BenchmarksAndMetrics.lean`), showing that
  `slaterGridPaper L l x ≥ 2 * L > L` for every $L > 0$ and every nonzero bit string $x$, and in
  particular `slaterGridPaper 10 20 (1, 0, …, 0) = 20 > 10` at the benchmark parameters
  $L = 10, l = 20$.
* **Amended statements**: `Papers.arxiv_2501_06300.slaterGrid`,
  `Papers.arxiv_2501_06300.slaterGrid_nonneg`, `Papers.arxiv_2501_06300.slaterGrid_le`,
  `Papers.arxiv_2501_06300.slaterGrid_lt`, and
  `Papers.arxiv_2501_06300.slaterGrid_injective`
  (`Papers/arxiv-2501.06300/BenchmarksAndMetrics.lean`), establishing that dyadic quantization
  $L \sum_{j=1}^l x_{i,j} 2^{-j}$ maps $\{0, 1\}^l$ injectively into $[0, L)$.

---

### 4. Missing $1/2$ Factor in Spin-Ladder Matrices $\sigma_\pm$ for the AKLT Cores

* **Source location**: Section 4.2.1, eq. (4.5), eq. (4.6), and eq. (4.8), `tensorization.tex`
  (`arXiv:2501.06300v3`).
* **Statement in the paper**: Equation (4.5) defines the AKLT spin-basis cores
  $$G^- = -\sqrt{\frac{2}{3}}\,\sigma_-, \qquad G^0 = -\sqrt{\frac{1}{3}}\,\sigma_0, \qquad G^+ = \sqrt{\frac{2}{3}}\,\sigma_+,$$
  states that after a suitable change of basis they become the Pauli-basis cores
  $G^{x_k} = \frac{1}{\sqrt{3}}\,\sigma_{x_k}$ (eq. (4.6), citing Cirac, Pérez-García, Schuch, and
  Verstraete, Ref. [33], Appendix Example 1.e), and then defines in eq. (4.8)
  $$\sigma_- = \sigma_1 - i\sigma_2, \qquad \sigma_0 = \sigma_3, \qquad \sigma_+ = \sigma_1 + i\sigma_2.$$
* **Note**: When the prefactors $\pm\sqrt{2/3}$ are used in eq. (4.5),
  the spin-$1/2$ ladder operators must carry the conventional factor $1/2$, namely
  $\sigma_\pm = \frac{1}{2}(\sigma_1 \pm i\sigma_2)$ so that $\sigma_+ = |0\rangle\langle 1|$ and
  $\sigma_- = |1\rangle\langle 0|$ (equivalently, if $\sigma_\pm = \sigma_1 \pm i\sigma_2$ is kept,
  the prefactor in $G^\pm$ must be $\pm\sqrt{1/6}$). Without the factor $1/2$:
  1. $\sum_{x \in \{-, 0, +\}} (G^x)^\dagger G^x = 3 I_2 \ne I_2$, failing left-canonical
     normalization;
  2. the total squared Frobenius norm is $\sum_x \|G^x\|_F^2 = 6$, whereas the Pauli-basis cores
     in eq. (4.6) satisfy $\sum_{x=1}^3 \|\frac{1}{\sqrt{3}}\sigma_x\|_F^2 = 2$, which is
     invariant under any physical unitary basis change $U \in U(3)$ and virtual unitary conjugation
     $W \in U(2)$, so no unitary change of basis can relate the two sets of cores;
  3. the resulting $2$-site periodic state fails to lie in $\ker(P^{(2)}_{1,2})$, having nonzero
     inner product $-4 \ne 0$ with the spin-$2$, $m = 0$ state
     $\frac{1}{\sqrt{6}}(|{+-}\rangle + 2|{00}\rangle + |{-+}\rangle)$.
* **Formal counterexample**: `Papers.arxiv_2501_06300.erratum4_unscaled_ladder_cores`
  (`Papers/arxiv-2501.06300/AKLTModel.lean`), proving all three properties above for
  `Papers.arxiv_2501_06300.akltSpinCorePaper`.
* **Amended statements**: `Papers.arxiv_2501_06300.sigmaMinus`,
  `Papers.arxiv_2501_06300.sigmaPlus`, and `Papers.arxiv_2501_06300.akltSpinCore`
  (`Papers/arxiv-2501.06300/AKLTModel.lean`) with $\sigma_\pm = \frac{1}{2}(\sigma_1 \pm i\sigma_2)$,
  together with `Papers.arxiv_2501_06300.sum_akltSpinCore_conjTranspose_mul`
  ($\sum_x (G^x)^\dagger G^x = I_2$),
  `Papers.arxiv_2501_06300.akltBasisChange_smul_akltSpinCore` (exact $U(3)$ physical basis
  change to `akltPauliCore`), and
  `Papers.arxiv_2501_06300.spin2Projector_annihilates_akltPbcAmp` /
  `Papers.arxiv_2501_06300.spin2Projector_annihilates_akltObcAmp` (exact annihilation by
  $P^{(2)}_{i,i+1}$).

---

### 5. Rescaling Prefactor $4$ vs. $16$ in the Haegeman SPT Order Parameter

* **Source location**: Section 4.2.3, eqs. (4.15)–(4.18), and Figure 4.4 caption (`arXiv:2501.06300v3`).
* **Statement in the paper**: Equations (4.15)–(4.18) state that with Schmidt matrix
  $\Lambda = \sum_{i=1}^2 \lambda_i |i\rangle\langle i|$ and $\lambda_i = 1/\sqrt{2}$ for $i \in \{1, 2\}$,
  the Haegeman–Pérez-García–Cirac–Schuch order parameter (Ref. [68]) satisfies
  $$\mathcal{E}_L(\Psi) := \langle \Psi | (U_3 \otimes U_3 \otimes \mathbb{I})\,\mathbb{F}_{13}\,(U_1 \otimes U_1 \otimes \mathbb{I}) | \Psi \rangle \approx \mathrm{Tr}[V_3 V_1 V_3^\dagger V_1^\dagger \Lambda^4]\,\mathrm{Tr}[\Lambda^4] = \pm (\mathrm{Tr}[\Lambda^4])^2.$$
  Figure 4.4 and line 962 then write that $16\,\mathcal{E}_{10}(\Psi) \approx \pm 1$, taking the
  value $-1$ for the AKLT state in the Haldane phase.
* **Note**: For the two-dimensional AKLT virtual bond space with normalized
  Schmidt values $\lambda_1 = \lambda_2 = 1/\sqrt{2}$, each fourth power is $\lambda_i^4 = 1/4$, so
  $$\mathrm{Tr}[\Lambda^4] = \frac{1}{4} + \frac{1}{4} = \frac{1}{2}, \qquad (\mathrm{Tr}[\Lambda^4])^2 = \frac{1}{4}.$$
  Since $V_3 V_1 V_3^\dagger V_1^\dagger = \sigma_3 \sigma_1 \sigma_3 \sigma_1 = -I_2$, the
  asymptotic value of $\mathcal{E}_L(\Psi)$ for the AKLT state is $-(\mathrm{Tr}[\Lambda^4])^2 = -1/4$.
  Consequently, the unit-normalized order parameter attaining $\pm 1$ is $4\,\mathcal{E}_L(\Psi)$
  ($4 \times (-1/4) = -1$), whereas $16\,\mathcal{E}_L(\Psi)$ converges to $-4 \ne -1$ (the prefactor
  $16 = 2^4$ arises if $\mathrm{Tr}[\Lambda^4]$ is conflated with a single entry $\lambda_i^4 = 1/4$,
  giving $(1/4)^2 = 1/16$, or if an unnormalized state convention is mixed with $\lambda_i = 1/\sqrt{2}$).
* **Formal counterexample**:
  `Papers.arxiv_2501_06300.erratum5_haegeman_prefactor_four_vs_sixteen`
  (`Papers/arxiv-2501.06300/SPTPhaseOrder.lean`), proving that $\mathrm{Tr}[\Lambda^4] = 1/2$,
  $(\mathrm{Tr}[\Lambda^4])^2 = 1/4$, the asymptotic AKLT value satisfies
  $4\,\mathcal{E}_\infty = -1$ while $16\,\mathcal{E}_\infty = -4 \ne -1$, and at finite block size
  $L = M = 10$ ($40$ sites) the exact normalized periodic AKLT expectation value satisfies
  $\|16\,\mathcal{E}_{10,10}^{\mathrm{PBC}} - (-4)\| < 1/100$ and
  $16\,\mathcal{E}_{10,10}^{\mathrm{PBC}} \ne -1$.
* **Amended statements**:
  `Papers.arxiv_2501_06300.haegemanFixedVal_aklt_eq_neg_one_fourth`,
  `Papers.arxiv_2501_06300.haegemanFixedVal_trivial_eq_one_fourth`,
  `Papers.arxiv_2501_06300.tendsto_haegemanPbcOrder` ($\mathcal{E}_{L,L}^{\mathrm{PBC}} \to -1/4$),
  and `Papers.arxiv_2501_06300.tendsto_four_mul_haegemanPbcOrder`
  ($4\,\mathcal{E}_{L,L}^{\mathrm{PBC}} \to -1$) (`Papers/arxiv-2501.06300/SPTPhaseOrder.lean`).

## Source & Attribution

* **Title**: *Tensorization of neural networks for improved privacy and interpretability*
* **Authors**: José Ramón Pareja Monturiol, Alejandro Pozas-Kerstjens, and David Pérez-García
* **Copyright**: Copyright © 2025–2026 José Ramón Pareja Monturiol, Alejandro Pozas-Kerstjens, and
  David Pérez-García (retained under the Creative Commons Attribution 4.0 International License)
* **Source**: [https://arxiv.org/abs/2501.06300](https://arxiv.org/abs/2501.06300) (`arXiv:2501.06300v3`);
  published in *SciPost Phys. Core* **8**, 095 (2025), DOI:
  [10.21468/SciPostPhysCore.8.4.095](https://doi.org/10.21468/SciPostPhysCore.8.4.095)
* **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) —
  canonical summary [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is provided "as-is" and "as-available" without
  representations or warranties of any kind, as set forth in Section 5 (*Disclaimer of Warranties
  and Limitation of Liability*) of the CC BY 4.0 legal code
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2501.06300.lean` and
  `Papers/arxiv-2501.06300/*.lean`, together with `Papers/arxiv-2501.06300/README.md` and
  `## Formalization Notes`, are an AI-generated formalization adapted from the source
  preprint `arXiv:2501.06300v3`, translating and proving its mathematical definitions, equations,
  propositions, remarks, and theorems in Lean 4. No endorsement by, or affiliation with, the
  original authors or copyright holders is implied.

---

## Scope

* **Mathematical vs. empirical scope**: Every formalizable mathematical object, subroutine,
  identity, bound, proposition, remark, benchmark function, quantum many-body state, and asymptotic
  order-parameter limit in the compiled TeX source (`tensorization.tex`,
  `arXiv:2501.06300v3`) is formalized inside `namespace Papers.arxiv_2501_06300`. Empirical
  numerical benchmarks reported in Sections 3–5 (stochastic gradient-descent / Adam training curves
  on Bars and Stripes, MNIST, and CommonVoice audio datasets, wall-clock execution timings, and
  empirical logistic-regression attack accuracies) are experimental measurements rather than
  mathematical theorems and lie outside the formal scope; all underlying mathematical primitives
  used in those sections (`Finset.softmax`, Born-rule amplitude, hard-label indicator, polynomial
  and unit embeddings, Slater functions, regularized relative error, tensor fidelity, classification
  accuracy, Private-TT gauge transformations, $\varepsilon$-differential privacy log-ratio bounds,
  AKLT MPS states, Haegeman SPT order parameters, and BERT $768 \times 3072$ TTM storage/contraction
  counts) are formalized in full.
* **Formalization notes and statement repairs**: Four statement discrepancies in `arXiv:2501.06300v3`
  (alongside one `v2`-only quantization typo fixed in `v3`) are documented in
  `## Formalization Notes`, each accompanied by a compiling Lean 4 counterexample on intended-domain
  carriers and the corresponding sharp amended theorem.

---

## Section-to-Module Mapping

| Paper section (`arXiv:2501.06300v3`) | Mathematical content | Lean 4 module |
|:--- |:--- |:--- |
| §1.2.1 (*Privacy*) | Measure-theoretic $\varepsilon$-differential privacy, log-probability ratio characterization, KL-divergence bound, and randomized-response witness | `Papers/arxiv-2501.06300/GaugeAndPrivacy.lean` |
| §1.3 (*Notations*) | Tensor-train decompositions, prefix/suffix/interval unfolding index equivalences, pivot projections, unique-element bounds $N_{a:b} \le \min(N, \prod_{q=a}^b d_q)$, and functional tensor trains (FTT) | `Papers/arxiv-2501.06300/CoreEquations.lean`, `Papers/arxiv-2501.06300/TTRSSAlgorithm.lean` |
| §2.1 (*Main idea*, eq. (2.1), Proposition 2.1 / eqs. (2.4)–(2.5)) | Low-rank unfolding factorizations $f_{1:k} = \Phi_k \Psi_k$, Core Determining Equations (`SatisfiesCDE`), existence and exact tensor recovery, non-uniqueness under non-minimal bond dimensions, and uniqueness under minimal TT rank (`TensorTrain.HasTTRank`) | `Papers/arxiv-2501.06300/CoreEquations.lean` |
| §2.2 (*Details of subroutines*, §2.2.1–§2.2.5) | Left/right sketch matrices $S_k, T_k$, recursive left-sketch step $s_k$ (prefix-matching and raw-pivot recurrences + deduplicated counterexample), `Sketching` ($\bar{\Phi}_k, \widetilde{\Phi}_k$), `Trimming` (rank-$r_k$ factorization), `SystemForming` ($A_k$), and `Solving` (sketched CDEs, Frobenius least-squares, and exact recovery under full sketch rank) | `Papers/arxiv-2501.06300/TTRSSAlgorithm.lean` |
| §2.3 (*Continuous case*, eq. (2.17)) & §3.1 (*Non-densities*) | Continuous embedding matrix, `Fitting` subroutine (exactness under full row rank and integral formula for $L^2$-orthonormal embeddings), continuous recursive step $\check{s}_k$ and system matrix $\widecheck{A}_k$, and exact reduction to discrete TT-RSS under the trivial Kronecker-delta embedding | `Papers/arxiv-2501.06300/TTRSSAlgorithm.lean` |
| §2.4 (*Complexity*) | Subroutine operation counts (`ttrssSketchingOps`, `ttrssFittingOps`, `ttrssTrimmingOps`, `ttrssSystemFormingOps`, `ttrssSolvingOps`), total count `ttrssTotalOps` linear in $n$, and explicit $O(N^3 d n)$ cubic-in-$N$ bound when $d, r \le N$ | `Papers/arxiv-2501.06300/BenchmarksAndMetrics.lean` |
| §2.5 (*Relation with TT-CI*, eqs. (2.28)–(2.29)) | Nested prefix/suffix interpolation sets (`IsNestedPrefix`, `IsNestedSuffix`), explicit TT-CI cores (`ttciCores`), Oseledets–Tyrtyshnikov cross-fiber interpolation for general tensors, exact global reconstruction under bounded TT rank, and joint TT-RSS / TT-CI witnesses | `Papers/arxiv-2501.06300/CrossInterpolation.lean` |
| §3 (*Performance*), §3.1.1 (*Random TT*), §3.1.2 (*Slater Functions*), §3.2 (*Neural networks*), §3.3 (*Hyperparameters*) | Cumulative singular-value rank selection, regularized relative error $R(\mathbf{s})$, normalized tensor fidelity $F(f, g)$ (eq. (3.3)), orthogonal-core output bound in $[-1, 1]$, continuous and dyadic-quantized Slater functions (with `v2` positive-exponent refutation), `Finset.softmax`, Born amplitude $\hat{q} = \sqrt{\hat{p}}$, polynomial embedding equivalence with `MvPolynomial`, and classification accuracy | `Papers/arxiv-2501.06300/BenchmarksAndMetrics.lean`, `Papers/arxiv-2501.06300/GaugeAndPrivacy.lean` |
| §4.1 (*Privacy*) & §5.1 (*Initialization*) | Hard-label threshold indicator $\hat{q}_{\mathrm{NN}}$, Private-TT orthogonal/unitary virtual gauge transformation $\widetilde{G}_k = W_{k-1}^\dagger G_k W_k$, black-box evaluation invariance, core-wise Frobenius-norm invariance, and Stoudenmire–Schwab trigonometric unit embedding | `Papers/arxiv-2501.06300/GaugeAndPrivacy.lean`, `Papers/arxiv-2501.06300/BenchmarksAndMetrics.lean` |
| §4.2.1–§4.2.2 (*AKLT Model* & *Tensorization*, eqs. (4.3)–(4.12)) | Pauli matrices $\sigma_1, \sigma_2, \sigma_3$, Pauli-basis and spin-ladder AKLT cores, unitary basis change (with unscaled-ladder refutation), rank-$5$ spin-$2$ projector $P^{(2)}_{i,i+1}$ and exact ground-state annihilation $H|\Psi\rangle = 0$ on PBC and OBC, left/right canonical forms, and unitary gauge uniqueness between left-isometric minimal-rank TTs | `Papers/arxiv-2501.06300/AKLTModel.lean`, `Papers/arxiv-2501.06300/GaugeAndPrivacy.lean` |
| §4.2.3 (*Order parameter*, eqs. (4.13)–(4.18), Table 4.1, Figure 4.4) | Global $\mathbb{Z}_2 \times \mathbb{Z}_2$ symmetry, projective virtual Pauli representation and nontrivial cohomology class in $H^2(\mathbb{Z}_2 \times \mathbb{Z}_2, \mathbb{C}^\times)$, symmetry-twisted AKLT transfer matrices and $(1/3)^L$ spectral convergence, exact $3^{3L+M}$-site contraction reduction, Haegeman SPT order parameter $\mathcal{E}_{L,L}^{\mathrm{PBC}} \to -1/4$ ($4\mathcal{E}_{L,L}^{\mathrm{PBC}} \to -1$, plus $4$ vs. $16$ prefactor analysis), and exact non-TI $U(2)$ gauge invariance on PBC and OBC | `Papers/arxiv-2501.06300/AKLTModel.lean`, `Papers/arxiv-2501.06300/SPTPhaseOrder.lean` |
| §5.2 (*Compression*) | Tensor Train Matrix (`TTMDecomposition`) slice/matrix evaluation and sequential full-vector contraction equivalence, exact parameter count vs. contraction operation count, concrete BERT $768 \times 3072$ layer verification ($3{,}850 < 2{,}359{,}296 < 2{,}810{,}880$), and rank-2 / BERT-shaped `TTMDecomposition` witnesses | `Papers/arxiv-2501.06300/TTMCompression.lean` |

---

## Verification

From the repository root, build and verify the umbrella target `'Papers.arxiv_2501_06300'`:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2501_06300'
```

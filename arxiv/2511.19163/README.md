# A Double Iteratively Reweighted Algorithm for Solving Group Sparse Nonconvex Optimization Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Wanqin Nie, Kai Tu, Minglu Ye, and Shuqin Sun**, *"A double iteratively reweighted algorithm for solving group sparse nonconvex optimization models"*, `arXiv:2511.19163v1` (2025), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A double iteratively reweighted algorithm for solving group sparse nonconvex optimization models*
- **Author(s)**: Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun
- **Copyright**: Copyright © 2025 Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.19163 (`arXiv:2511.19163v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers the standing concave penalty and loss assumptions (`Assumption 1`), Bregman distance and coercivity (`Definition 1`, `Fact 1`), KKT stationarity and Mangasarian–Fromovitz constraint qualification (`Definition 2`, `Fact 2`), the outer doubly iteratively reweighted method and retraction geometry (`Algorithm 1`, `Remark 1`), the inner semi-proximal ADMM solver, spectral majorization bound $\bar{L}$, closed-form subproblem updates, and finite termination (`Algorithm 2`, `Remarks 2–3`, `Theorem 3.1`), global iterate boundedness, asymptotic regularity, multiplier boundedness, active boundary convergence, and KKT stationarity of every outer accumulation point (`Proposition 1`, `Remark 4`, `Theorem 4.1`), the concrete logarithmic, Cauchy-loss, coordinatewise, and Euclidean-ball group-sparse models `(38)–(41)` in Section 5 (together with an explicit end-to-end $m = 2, n = 4, q = 2$ instantiation), and the Appendix capped-logarithmic equivalence and proximal operator characterizations (`Lemmas 1–3`, `Remarks 5–6`).
- **Non-theorem empirical content**: The MATLAB experimental benchmarks, random Gaussian/Cauchy synthetic data generation, and runtime/recovery comparison tables in Section 5 (`Tables 1–4`) are empirical numerical experiments outside formal theorem scope.
- **Statement discrepancies**: Two statement refinements in Section 3.1 (`Remark 3` thresholding guard and `Algorithm 2` / `Theorem 3.1` semi-proximal positive semidefiniteness $\rho I - \beta A_k^T A_k \succeq 0$) are documented with machine-checked counterexamples in [Formalization Notes](#formalization-notes).

## Shared Mathematical Foundations

All definitions and theorems are stated inside `namespace Papers.arxiv_2511_19163` on shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- Euclidean spaces `EuclideanSpace ℝ (Fin n)`, group-block product spaces `PiLp 2`, sensing matrices `Matrix (Fin m) (Fin n) ℝ`, Moore–Penrose pseudoinverses `Matrix.pinv`, and Hermitian spectral bounds (`TauCeti.Analysis.Matrix.Spectrum`).
- Convex and variational subdifferentials (`TauCeti.subdifferential`, `VariationalAnalysis.innerFrechetSubdiff`, `VariationalAnalysis.innerLimitingSubdiff`, `VariationalAnalysis.convexNormalCone`, `VariationalAnalysis.charIndicator`), Moreau–Yosida resolvents (`TauCeti.moreauYosidaResolvent`), Bregman divergences (`bregmanDivergence`), and right-hand derivatives (`derivWithin · (Set.Ici 0)`).
- Block soft-thresholding (`Optimization.blockSoftThreshold`) and general Hilbert-space semi-proximal ADMM global convergence for golden-ratio dual step lengths $\tau \in (0, \frac{1+\sqrt{5}}{2})$ (`PaperLib.Optimization.FirstOrder.SemiProximalAdmm.Basic` and `PaperLib.Optimization.FirstOrder.SemiProximalAdmm.Convergence`, proving Fazel, Pong, Sun, and Tseng 2013, Theorem B.1 under standard Lean axioms).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2511_19163.lean` | Top-level umbrella re-exporting all formalization modules. |
| `Papers/arxiv_2511_19163/Defs.lean` | Disjoint group partitions, block projections `groupBlock`, group-norm map `groupNormVec`, and concave penalty/loss assumptions (`Assumption 1`). |
| `Papers/arxiv_2511_19163/Bregman.lean` | Pseudoinverse feasibility (`pinvVec`), Hadamard product, Bregman generators (`Definition 1`), set-to-point Bregman distance, and coercivity (`Fact 1`). |
| `Papers/arxiv_2511_19163/Problem.lean` | Composite group-sparse problem `(3)`, weighted group subdifferential, KKT stationarity (`Definition 2`), MFCQ, linearized ellipsoid subproblem `(11)`, and `Algorithm 1` (`IsGirRun`). |
| `Papers/arxiv_2511_19163/Stationarity.lean` | Variational subdifferential identifications, `Fact 2` (`holdsMFCQ_of_isSigmaNonDegenerate`, `isStationaryPoint_of_isLocalMinOn`), concave majorization, and retraction feasibility (`Remark 1`). |
| `Papers/arxiv_2511_19163/Subproblem.lean` | Semi-proximal ADMM splitting of `(11)`, Slater KKT existence (`exists_isSpAdmmKKT_girSubproblem_of_sigma_pos`, `exists_isSpAdmmKKT_girSubproblem`), `Algorithm 2` (`IsGirAdmmRun`), and closed-form Euclidean ball projection (`Step 4`). |
| `Papers/arxiv_2511_19163/SubproblemUpdates.lean` | Spectral bound `girBarL` and positive semidefiniteness (`Remark 2`), `Step 3` block soft-thresholding (`Remark 3`), and literal-guard counterexamples (`exists_counterexample_remark3_literal_guard`, `exists_counterexample_remark3_literal_guard_of_nonDegenerate`). |
| `Papers/arxiv_2511_19163/AdmmTermination.lean` | Finite termination of `Algorithm 2` (`Theorem 3.1`, `eventually_isGirSubproblemApprox_of_le_girSigma`), `Remark 2` specialization at $\rho = \bar{L}\beta$, non-PSD counterexamples, and global existence of `Algorithm 1` runs (`exists_isGirRun`). |
| `Papers/arxiv_2511_19163/IterateBounds.lean` | Descent, boundedness, and asymptotic regularity of outer and inner iterates (`Proposition 1`, `Remark 4`), closedness of `girOptimalitySet`, and subproblem multiplier extraction. |
| `Papers/arxiv_2511_19163/Convergence.lean` | Multiplier positivity and boundedness, active constraint boundary convergence, KKT stationarity of every outer accumulation point, and unified five-part `Theorem 4.1` (`theorem2_subsequential_convergence`). |
| `Papers/arxiv_2511_19163/Appendix.lean` | Concrete `logPenalty`, `cauchyLoss`, and `linearLoss` profiles, solution-set boundedness (`Lemma 1`), capped-logarithmic reformulation (`Remark 5`), and complete trichotomy proximal characterizations (`Lemmas 2–3`, `Remark 6`). |
| `Papers/arxiv_2511_19163/Models.lean` | Section 5 models `(38)–(41)`, `Algorithm 1` + `Theorem 4.1` convergence corollaries, squared-norm Bregman distance reduction, and concrete $m = 2, n = 4, q = 2$ intended-domain instantiations (`theorem2_modelWitness_cauchy`, `theorem2_modelWitness_linear`). |

## Formalization Notes

**Paper**: Wanqin Nie, Kai Tu, Minglu Ye, and Shuqin Sun, *"A double iteratively reweighted algorithm for solving group sparse nonconvex optimization models"*, `arXiv:2511.19163v1` (2025).

All other definitions, lemmas, propositions, theorems, and remarks in `arXiv:2511.19163v1` hold as stated under the paper's standing assumptions. Below we record two statement discrepancies in Section 3.1, each accompanied by a machine-checked counterexample on the paper's canonical Euclidean and matrix carriers satisfying all standing assumptions, together with the repaired theorem proved under standard Lean axioms.

---

### 1. Section 3.1, Remark 3 (`main.tex:618`, `arXiv:2511.19163v1`) — Thresholding Guard in the `x`-Subproblem Update

- **Compiled statement**: In Section 3.1, Remark 3 (`main.tex:609-622`), completing the square in Step 3 of Algorithm 2 around the proximal center
  $$v^{k,l} = x^{k,l} - \frac{\beta}{\rho} A_k^T\!\left(A_k x^{k,l} - b^k - u^{k,l} - \frac{z^{k,l}}{\beta}\right)$$
  reduces the `x`-subproblem to separable block soft-thresholding of $v^{k,l}$. In the unnumbered block soft-thresholding display of Remark 3 (`main.tex:617-621`, specifically `main.tex:618`), the branch condition is written with $\|x^{k,l}_{\mathcal{G}_i}\| \ge (\omega^k_{\mathcal{G}})_i / \rho$ instead of $\|v^{k,l}_{\mathcal{G}_i}\| \ge (\omega^k_{\mathcal{G}})_i / \rho$, while the nonzero branch scales $v^{k,l}_{\mathcal{G}_i}$ by $1 - \frac{(\omega^k_{\mathcal{G}})_i / \rho}{\|v^{k,l}_{\mathcal{G}_i}\|}$.
- **Counterexample under standing assumptions**: `Papers.arxiv_2511_19163.exists_counterexample_remark3_literal_guard` (and `exists_counterexample_remark3_literal_guard_of_nonDegenerate` in `Papers/arxiv_2511_19163/SubproblemUpdates.lean`) constructs an instance with $m = n = q = 1$, logarithmic penalty $\psi = \mathrm{logPenalty}(1)$, linear loss $\varphi = \mathrm{linearLoss}$, $A = I_1$, $b = x^k = 2$, $\sigma = 1$, $\beta = 1$, and $\rho = \bar{L}\beta = 1$, satisfying `IsModelAssumption`, `IsGroupPartition`, `IsSigmaNonDegenerate`, and $x^k \in \mathrm{feasibleSet}$. At the iterate $(x^{k,l}, u^{k,l}, z^{k,l}) = (0, 0, 0)$ with $u^{k,l} \in U^k$, the proximal center is $v^{k,l} = 2$ and $\omega^k = 1/3 \in (0, 2)$. Evaluating the literal guard $\|x^{k,l}\| = 0 \ge 1/3$ yields `false` and returns $0$, whereas the unique minimizer of the Step 3 objective is $5/3$.
- **Formalized statement**: `Papers.arxiv_2511_19163.isMinOn_girAdmmStepX_iff_groupBlock_ite` (`Papers/arxiv_2511_19163/SubproblemUpdates.lean`) proves that $x^{k,l+1}$ minimizes the Step 3 objective if and only if each block $x^{k,l+1}_{\mathcal{G}_i}$ is given by block soft-thresholding guarded by $\|v^{k,l}_{\mathcal{G}_i}\| \ge (\omega^k_{\mathcal{G}})_i / \rho$.

---

### 2. Section 3.1, Algorithm 2 (`main.tex:580`) and Theorem 3.1 (`main.tex:624-627`, `arXiv:2511.19163v1`) — Positive Semidefiniteness of $\rho I - \beta A_k^T A_k$

- **Compiled statement**: Algorithm 2 (`main.tex:580`) specifies the proximal weight parameter only as $\rho > 0$, and Theorem 3.1 (`main.tex:624-627`) states that any sequence $\{(x^{k,l}, u^{k,l})\}$ generated by Algorithm 2 eventually satisfies the subproblem stopping criteria Eq. (13)–(15) (`main.tex:490-494`) without explicitly including the semi-proximal positive-semidefiniteness condition $\rho I - \beta A_k^T A_k \succeq 0$ (or Remark 2's spectral choice $\rho = \bar{L}\beta$, `main.tex:600-607`, which guarantees $\rho I - \beta A_k^T A_k \succeq 0$ so that Fazel, Pong, Sun, and Tseng, *SIAM J. Matrix Anal. Appl.* 34(3):946–977, 2013, Appendix B, Theorem B.1 applies as invoked in the proof on `main.tex:631-634`).
- **Counterexample under standing assumptions**: `Papers.arxiv_2511_19163.exists_counterexample_theorem1_without_psd` (and `exists_counterexample_theorem1_without_psd_of_le_sigma` in `Papers/arxiv_2511_19163/AdmmTermination.lean`) exhibits a valid $m = n = q = 1$ problem instance ($\psi = \mathrm{logPenalty}(1)$, $\varphi = \mathrm{linearLoss}$, $A = I_1$, $b = x^k = 2$, $\sigma = 1$, Bregman generator $f(z) = \|z\|^2$, $\beta = 1$, $\gamma = 1 \in (0, \frac{1+\sqrt{5}}{2})$, $\varepsilon_k = 1/2 \le \min\{\sigma_k, \sqrt{\sigma_k}\}$, $\mu_k = 1$) satisfying `IsModelAssumption`, `IsGroupPartition`, `IsBregmanGenerator`, `IsSigmaNonDegenerate`, and $x^k \in \mathrm{feasibleSet}$, together with $\rho = 1/8 \in (0, \bar{L}\beta)$ (so $\rho I - \beta A_k^T A_k = -\frac{7}{8} I_1 \prec 0$). Starting from $(x^{k,0}, u^{k,0}, z^{k,0}) = (100, 0, -100)$, every inner subproblem in Steps 3–5 has a unique global minimizer (since the effective `x`-curvature is $\rho = 1/8 > 0$), yielding a genuine infinite Algorithm 2 run `IsGirAdmmRun` whose iterates satisfy $(-1)^l x^{k,l} \ge 100$ for all $l \in \mathbb{N}$ and therefore never satisfy the primal residual bound $\|A_k x^{k,l} - b^k - u^{k,l}\| \le \varepsilon_k$.
- **Formalized statements**: `Papers.arxiv_2511_19163.eventually_isGirSubproblemApprox_of_isGirAdmmRun` and `eventually_isGirSubproblemApprox_of_le_girSigma` (`Papers/arxiv_2511_19163/AdmmTermination.lean`) prove Theorem 3.1 under the exact semi-proximal hypothesis `0 ≤ girProxOp φ A b xk β ρ` ($\rho I - \beta A_k^T A_k \succeq 0$), and `Papers.arxiv_2511_19163.eventually_isGirSubproblemApprox_of_rho_eq_barL_mul` (together with `eventually_isGirSubproblemApprox_of_rho_eq_barL_mul_of_le_girSigma`) proves the direct specialization at Remark 2's parameter choice $\rho = \bar{L}\beta$.

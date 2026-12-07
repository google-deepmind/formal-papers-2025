# Derivative-Free Trust-Region Method for Low Order-Value Optimization (`arXiv:2511.20783v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Anderson E. Schwertner and Francisco N. C. Sobral,
*A derivative-free trust-region approach for Low Order-Value Optimization problems*
(`arXiv:2511.20783v2`, compiled source `ss2.tex`).

**Scope and Refutation Disclosure:** All formalized definitions, convergence theorems,
worst-case iteration and evaluation complexity bounds, source repairs, refutations, and
non-vacuity witnesses are verified strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`). Two key compiled convergence statements in
Section 3—**Lemma 3.8** (`\label{lema_pi_converge_zero}`, `ss2.tex:582-590`) and **Theorem 3.9(ii)**
(`\label{t:princ:ponto2}`, `ss2.tex:734-737`)—do not hold under the paper's standing assumptions
and are formally refuted rather than assumed; two further literal inequalities—**Corollary 3.3**
(`\label{corolario_Delta_min}`, `ss2.tex:448-453`) and **Lemma 4.4**
(`\label{teorema_limitante_outras_iteracoes}`, `ss2.tex:945-952`)—admit counterexamples and are
formally proved in their sharp repaired forms (see [Formalization Notes](#formalization-notes)). All remaining
mathematical theorems in Sections 1–4, including Corollaries 3.11 and 3.12 and Theorems 4.5 and 4.8,
are proved without relying on Lemma 3.8 or Theorem 3.9(ii). Section 5 (the Julia `LOWDER`
implementation and empirical data-profile plots) and Section 6 (prose conclusions) contain no formal
mathematical claims.

## Source & Attribution

- **Title**: *A derivative-free trust-region approach for Low Order-Value Optimization problems*
- **Author(s)**: Anderson E. Schwertner, Francisco N. C. Sobral
- **Copyright**: Copyright © 2026 Anderson E. Schwertner, Francisco N. C. Sobral (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20783 (`arXiv:2511.20783v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- Root export: [`Papers/arxiv-2511.20783.lean`](Papers/arxiv_2511_20783/)
- [`Papers/arxiv-2511.20783/Defs.lean`](Papers/arxiv_2511_20783/Defs.lean): LOVO objective `fmin`, active index set
  `Imin`, Euclidean projected-gradient stationarity `modelStat` (via canonical
  `Optimization.metricProj`), quadratic models (via `Optimization.quadraticModel`), Algorithm 1
  (`alg_lowder`) parameters and trace (`LowderParams`, `LowderRun`), standing assumptions
  (`LovoAssumptions`), run invariants, Section 4 iteration finsets, and criticality definitions
  (`IsStronglyCritical`, `IsWeaklyCritical`).
- [`Papers/arxiv-2511.20783/Convergence.lean`](Papers/arxiv_2511_20783/Convergence.lean): Section 3 global convergence
  analysis (`lema_hessiana_limitada`, `lema_Delta_sucesso`, repaired prefix/tail radius bounds
  `corolario_Delta_min_from` and `corolario_Delta_min_prefix`, `lema_infinitos_sucessos`,
  `lema_delta_converge_zero`, `lema_pi_sub_converge_zero`, `corolario_pi_sub_converge_zero`,
  `teorema_principal_part1`, `teorema_principal_part3`, `corollary_weak1`, and
  `corollary_weak2`).
- [`Papers/arxiv-2511.20783/Complexity.lean`](Papers/arxiv_2511_20783/Complexity.lean): Sections 4.1–4.2 worst-case
  iteration complexity (`lema_medidas_estacionaridade`, `lema_pi_lim_inferior`,
  `corolario_Delta_min_piF_prefix`, `finset_range_partition`, `teorema_limitante_bem_sucedidas`,
  sharp repaired `card_accAdjFinset_le` and `teorema_limitante_outras_iteracoes`, and explicit and
  asymptotic $O(\max\{\kappa_g, L\} \kappa_g^2 \varepsilon^{-2})$ iteration complexity
  `teorema_pior_caso_explicit` and `teorema_pior_caso`).
- [`Papers/arxiv-2511.20783/EvalComplexity.lean`](Papers/arxiv_2511_20783/EvalComplexity.lean): Section 4.3 model gradient
  accuracy bridges (`κ_g_inexact_linear`, `κ_g_inexact_quadratic_determined`, `κ_g_inexact_mfn`,
  `teorema_pior_caso_inexact_linear`, `teorema_pior_caso_inexact_quadratic_determined`,
  `teorema_pior_caso_inexact_mfn`) and function-evaluation complexity bounds (Theorem 4.8) with
  explicit varying-$L$ ($L^3$) scaling (`teorema_pior_caso_aval_funcoes_linear`,
  `teorema_pior_caso_aval_funcoes_quad_determined`,
  `teorema_pior_caso_aval_funcoes_quad_mfn_tight`, and `teorema_pior_caso_aval_funcoes_quad_mfn`).
- [`Papers/arxiv-2511.20783/Counterexamples.lean`](Papers/arxiv_2511_20783/Counterexamples.lean): concrete $C^\infty$
  standing-hypothesis witness `standing_hypotheses_nonvacuous`, formal refutations
  `lema_pi_converge_zero_refuted` and `teorema_principal_part2_refuted`, and literal
  counterexamples `corolario_Delta_min_literal_counterexample` and
  `teorema_limitante_outras_iteracoes_literal_counterexample`.
- Shared foundations in `PaperLib.Optimization.*`:
  - `PaperLib.Optimization.TrustRegion.ProjectedGradient`
  - `PaperLib.Optimization.TrustRegion.QuadraticModel`
  - `PaperLib.Optimization.DerivativeFree.Poisedness`
  - `PaperLib.Optimization.DerivativeFree.InexactInterpError` (symmetric polarization and
    Hessian-free inexact linear, determined quadratic, and underdetermined MFN quadratic gradient
    error bounds).

## Source-to-Lean Map

| Compiled source (`ss2.tex`) | Status | Lean declaration(s) |
| :--- | :--- | :--- |
| Sec. 2, Def. 2.1 (`ss2.tex:110-112`) | Formalized | `fmin`, `Imin` |
| Asms. 2.2–2.5 (`ss2.tex:116-177`) | Formalized | `LovoProblem`, `LovoAssumptions` |
| Alg. 1 (`alg_lowder`, `ss2.tex:195-262`) | Formalized | `LowderParams`, `LowderRun` |
| Lemma 3.1 (`lema_hessiana_limitada`, `ss2.tex:316-322`) | Formalized | `lema_hessiana_limitada` |
| Lemma 3.2 (`lema_Delta_sucesso`, `ss2.tex:365-371`) | Formalized | `lema_Delta_sucesso` |
| Corollary 3.3 (`corolario_Delta_min`, `ss2.tex:448-453`) | Counterexample + repaired | `corolario_Delta_min_literal_counterexample`, `corolario_Delta_min_from`, `corolario_Delta_min_prefix` |
| Lemma 3.4 (`lema_infinitos_sucessos`, `ss2.tex:460-462`) | Formalized | `lema_infinitos_sucessos` |
| Lemma 3.5 (`lema_delta_converge_zero`, `ss2.tex:483-485`) | Formalized | `lema_delta_converge_zero` |
| Lemma 3.6 (`lema_pi_sub_converge_zero`, `ss2.tex:514-516`) | Formalized | `lema_pi_sub_converge_zero`, `liminf_pi_eq_zero` |
| Corollary 3.7 (`corolario_pi_sub_converge_zero`, `ss2.tex:560-566`) | Formalized | `corolario_pi_sub_converge_zero`, `exists_indexSubseq_liminf_pi_eq_zero` |
| Lemma 3.8 (`lema_pi_converge_zero`, `ss2.tex:582-590`) | Refuted | `lema_pi_converge_zero_refuted` |
| Theorem 3.9(i) (`t:princ:ponto1`, `ss2.tex:723-733`) | Formalized | `teorema_principal_part1` |
| Theorem 3.9(ii) (`t:princ:ponto2`, `ss2.tex:734-737`) | Refuted | `teorema_principal_part2_refuted` |
| Theorem 3.9(iii) (`t:princ:ponto3`, `ss2.tex:739-741`) | Formalized | `teorema_principal_part3`, `teorema_principal_part3_subseq` |
| Definition 3.10 (`definicao_criticidade_fraca_forte`, `ss2.tex:782-791`) | Formalized | `IsStronglyCritical`, `IsWeaklyCritical` |
| Corollary 3.11 (`corollary_weak1`, `ss2.tex:793-795`) | Formalized (without 3.9(ii)) | `corollary_weak1`, `corollary_weak1_subseq` |
| Corollary 3.12 (`corollary_weak2`, `ss2.tex:806-808`) | Formalized (without 3.9(ii)) | `corollary_weak2` |
| Corollary 4.1 (`lema_medidas_estacionaridade`, `ss2.tex:860-864`) | Formalized | `lema_medidas_estacionaridade` |
| Lemma 4.2 (`lema_pi_lim_inferior`, `ss2.tex:885-887`) | Formalized | `lema_pi_lim_inferior` |
| Lemma 4.3 (`teorema_limitante_bem_sucedidas`, `ss2.tex:900-908`) | Formalized (strict `< k_ε` range) | `teorema_limitante_bem_sucedidas` |
| Lemma 4.4 (`teorema_limitante_outras_iteracoes`, `ss2.tex:945-952`) | Counterexample + repaired | `teorema_limitante_outras_iteracoes_literal_counterexample`, `card_accAdjFinset_le`, `teorema_limitante_outras_iteracoes` |
| Theorem 4.5 (`teorema_pior_caso`, `ss2.tex:1071-1073`) | Formalized | `teorema_pior_caso_explicit`, `teorema_pior_caso` |
| Theorem 4.8 (`teorema_pior_caso_aval_funcoes`, `ss2.tex:1151-1160`) | Formalized (incl. tighter MFN bound) | `teorema_pior_caso_aval_funcoes_linear`, `teorema_pior_caso_aval_funcoes_quad_determined`, `teorema_pior_caso_aval_funcoes_quad_mfn_tight`, `teorema_pior_caso_aval_funcoes_quad_mfn` |

*Note on compiled numbering and index sets:* In `ss2.tex`, `remark` environments share the
`theorem` counter within each section, so the two remarks at `ss2.tex:1138-1147` are compiled as
Remarks 4.6 and 4.7 and `\label{teorema_pior_caso_aval_funcoes}` (`ss2.tex:1151`) is compiled as
**Theorem 4.8**. The Section 4 iteration classification finsets (`critFinset`, `unsuccFinset`,
`accAdjFinset`, `accNonAdjFinset`, `succAdjFinset`, `succNonAdjFinset`) index `k < k_ε`, matching
the telescoping sums in the proofs of Lemmas 4.3–4.4 (`ss2.tex:925-929, 964`) rather than the
misprinted `k ≤ k_ε` in the prose bullet at `ss2.tex:844`. Furthermore, in Theorem 4.8(iii)
(`ss2.tex:1158`), using `Optimization.norm_grad_sub_inexact_mfn` yields the sharper evaluation bound
$O((r + p) L^3 p^6 \varepsilon^{-2})$ (`teorema_pior_caso_aval_funcoes_quad_mfn_tight`), from which
the paper's $O((r + p) L^3 n^{9/2} p^{15/2} \varepsilon^{-2})$ bound
(`teorema_pior_caso_aval_funcoes_quad_mfn`) follows directly on `1 ≤ n < p`.

## Formalization Notes

This section records mathematical discrepancies identified in Anderson E. Schwertner and
Francisco N. C. Sobral, *A derivative-free trust-region approach for Low Order-Value Optimization
problems* (`arXiv:2511.20783v2`, compiled source `ss2.tex`).
Every item below is backed by a compiling standard-Lean-axioms (`propext`, `Classical.choice`,
`Quot.sound`) counterexample or refutation theorem in [`Counterexamples.lean`](Papers/arxiv_2511_20783/Counterexamples.lean),
paired with the standing-hypothesis non-vacuity witness
`Papers.arxiv_2511_20783.standing_hypotheses_nonvacuous`.

### 1. Lemma 3.8 (`\label{lema_pi_converge_zero}`, `ss2.tex:582-590`, `arXiv:2511.20783v2`) — Refuted under standing assumptions

- **Compiled claim:** For $\eta > 0$ and any active index $i \in \mathcal{I}$ chosen infinitely
  often ($\lvert \mathcal{J}(i) \rvert = \infty$), $\lim_{k \in \mathcal{J}(i)} \pi_k = 0$.
- **Discrepancy:** The claim does not hold under the paper's standing assumptions. At
  `ss2.tex:674-675`, the proof invokes Corollary 3.3 (`\label{corolario_Delta_min}`) across the
  interval $[k, u_k)$ via $\sum_{j \in \mathcal{C}_k} \Delta_j \ge \Delta_{\min}(\varepsilon / 2)$,
  even though iterations strictly prior to $k$ may already have contracted $\Delta_k$ (and $\delta_k$)
  below $\Delta_{\min}(\varepsilon / 2)$ across earlier cycles. Thus $\Delta_j$ on $\mathcal{C}_k$
  can shrink geometrically to zero across successive blocks without preventing $\pi_k \ge 1$ on an
  infinite active subsequence $\mathcal{J}(0)$.
- **Formal refutation & non-vacuity witness:**
  - `Papers.arxiv_2511_20783.standing_hypotheses_nonvacuous` constructs a concrete 2D $C^\infty$
    LOVO instance on $\Omega = [-10, 10] \times [0, 1]$ with affine components
    $f_0(x) = x_0 - x_1$, $f_1(x) = -x_1$, exact model Hessians $H_k = 0$, strict parameters
    ($\eta = 1/4 > 0$, $\tau_1 = 1/10 < \tau_2 = 1/5 < 1 < \tau_3 = 3/2 < \tau_4 = 2$), and a
    $3$-periodic cycle visiting $x_{3m} = (0, 1 - (2/5)^m)$ with $i_{3m} = 0$,
    $\Delta_{3m} = \frac{1}{2}(2/5)^m \to 0$, and
    $\pi_{3m} = \sqrt{1 + (2/5)^{2m}} \ge 1$ for all $m \in \mathbb{N}$.
  - `Papers.arxiv_2511_20783.lema_pi_converge_zero_refuted` proves the negation of Lemma 3.8 under
    all standing assumptions strictly under standard Lean axioms.

### 2. Theorem 3.9(ii) (`\label{teorema_principal}` / `\label{t:princ:ponto2}`, `ss2.tex:734-737`, `arXiv:2511.20783v2`) — Refuted under standing assumptions

- **Compiled claim:** If $\eta > 0$ and $i \in \mathcal{I}$ is chosen infinitely often, then
  $\lim_{k \in \mathcal{J}(i)} \pi_k^f = \lim_{k \in \mathcal{J}(i)} \lVert \mathcal{P}_\Omega(x_k - \nabla f_{i_k}(x_k)) - x_k \rVert = 0$.
- **Discrepancy:** Theorem 3.9(ii) is deduced at `ss2.tex:758` from Lemma 3.8 via
  $\pi_k^f \le \pi_k + \kappa_g \delta_k$. On the same concrete 2D instance where exact component
  gradients $g_k = \nabla f_{i_k}(x_k)$ are used, $\pi_{3m}^f = \pi_{3m} \ge 1$ holds for every
  $m \in \mathbb{N}$ while $\mathcal{J}(0) = 3\mathbb{N}$ is infinite.
- **Formal refutation & downstream status:**
  - `Papers.arxiv_2511_20783.teorema_principal_part2_refuted` proves the negation of Theorem 3.9(ii)
    under all standing assumptions strictly under standard Lean axioms.
  - **Downstream impact:** All downstream results in Sections 3–4 are formalized in full without
    relying on Lemma 3.8 or Theorem 3.9(ii). In particular, **Corollary 3.11**
    (`\label{corollary_weak1}`, `ss2.tex:793-795`) and **Corollary 3.12**
    (`\label{corollary_weak2}`, `ss2.tex:806-808`) remain mathematically true without
    Theorem 3.9(ii) and are proved directly in [`Convergence.lean`](Papers/arxiv_2511_20783/Convergence.lean) using
    Theorem 3.9(i)/(iii), the stationarity-discrepancy bound `abs_pi_sub_piF_le`, and a
    finite-horizon trust-region ball-exit argument for Corollary 3.11.

### 3. Corollary 3.3 (`\label{corolario_Delta_min}`, `ss2.tex:448-453`, `arXiv:2511.20783v2`) — Pointwise statement counterexample and prefix/tail repair

- **Compiled claim:** Assuming Assumptions 2.2, 2.4, and 2.5 and $\varepsilon > 0$, if
  $\pi_k \ge \varepsilon$ at iteration $k$, then $\Delta_k \ge \Delta_{\min}(\varepsilon)$.
- **Discrepancy:** Knowing $\pi_k \ge \varepsilon$ at a single iteration $k$ does not prevent
  earlier iterations (e.g., where $\pi_j < \varepsilon$ or where the criticality phase reduces
  $\Delta_j$) from contracting $\Delta_k$ strictly below $\Delta_{\min}(\varepsilon)$.
- **Counterexample & sharp repair:**
  - `Papers.arxiv_2511_20783.corolario_Delta_min_literal_counterexample` constructs a 1D LOVO run
    on $\Omega = [-10, 2]$ satisfying all standing assumptions where at $k = 3$ and $\varepsilon = 1$,
    $\pi_3 = 1 \ge \varepsilon$ holds while $\Delta_3 = 1/50 < 1/34 = \Delta_{\min}(1)$.
  - `Papers.arxiv_2511_20783.corolario_Delta_min_from` and `corolario_Delta_min_prefix` prove the
    sharp tail and prefix forms: if $\varepsilon \le \pi_j$ for all $k_0 \le j < k$ (respectively
    all $j < k$), then $\min\{\Delta_{k_0}, \tau_1 \min\{\dots\}\} \le \Delta_k$ (respectively
    $\Delta_{\min}(\varepsilon) \le \Delta_k$), and `corolario_Delta_min_piF_prefix` establishes the
    corresponding prefix bound from $\forall j < k, \varepsilon \le \pi_j^f$ for Section 4.

### 4. Lemma 4.4 (`\label{teorema_limitante_outras_iteracoes}`, `ss2.tex:945-952`, `arXiv:2511.20783v2`) — Counterexample to literal adjustment-counter coefficient and sharp repair

- **Compiled claim:** Under the standing hypotheses of Lemma 4.3,
  $\lvert \mathcal{N}_\varepsilon \rvert \le \frac{\log(\Delta_0) - \log(\Delta_{\min})}{\lvert \log(\tau_2) \rvert} + c_3 \lvert \overline{\mathcal{S}}_\varepsilon \rvert$,
  where $c_3 = \Gamma_{\max} + (\Gamma_{\max} + 1)\frac{\log(\tau_4)}{\lvert \log(\tau_2) \rvert}$.
- **Discrepancy:** The proof at `ss2.tex:990` estimates
  $\lvert \mathcal{A}_\varepsilon^{\mathcal{R}} \rvert \le \Gamma_{\max} \lvert \overline{\mathcal{S}}_\varepsilon \rvert$,
  whereas Algorithm 1 (`ss2.tex:198, 213`) initializes $\Gamma = 0$ and tests $\Gamma \le \Gamma_{\max}$
  (rather than $\Gamma < \Gamma_{\max}$) before incrementing $\Gamma$:
  1. Up to $\Gamma_{\max} + 1$ iterations in $\mathcal{A}_\varepsilon^{\mathcal{R}}$ can occur
     before the very first iteration in $\overline{\mathcal{S}}_\varepsilon$ (even when
     $\lvert \overline{\mathcal{S}}_\varepsilon \rvert = 0$).
  2. Each successful iteration resetting $\Gamma = 0$ permits up to $\Gamma_{\max} + 1$ subsequent
     adjustments in $\mathcal{A}_\varepsilon^{\mathcal{R}}$, contributing
     $(\Gamma_{\max} + 1)$ to $\lvert \mathcal{A}_\varepsilon^{\mathcal{R}} \rvert$ and
     $(\Gamma_{\max} + 2)$ to $\lvert \mathcal{A}_\varepsilon^{\mathcal{R}} \rvert + \lvert \overline{\mathcal{S}}_\varepsilon \rvert$.
- **Counterexample & sharp repair:**
  - `Papers.arxiv_2511_20783.teorema_limitante_outras_iteracoes_literal_counterexample` constructs
    a 1D quadratic LOVO run with $\Gamma_{\max} = 1$, $\varepsilon = 1/2$, and $k_\varepsilon = 2$
    for which $\lvert \overline{\mathcal{S}}_\varepsilon \rvert = 0$ and
    $\lvert \mathcal{N}_\varepsilon \rvert = 2$, strictly exceeding the literal right-hand side
    $\frac{8}{5} + \frac{\log 2}{5 \log 10} < 2$.
  - `Papers.arxiv_2511_20783.card_accAdjFinset_le` proves the sharp count
    $\lvert \mathcal{A}_\varepsilon^{\mathcal{R}} \rvert \le (\Gamma_{\max} + 1) + (\Gamma_{\max} + 1)\lvert \overline{\mathcal{S}}_\varepsilon \rvert$,
    and `Papers.arxiv_2511_20783.teorema_limitante_outras_iteracoes` proves the sharp repaired
    bound with additive constant $(\Gamma_{\max} + 1)(1 + \log(\tau_4)/\lvert\log(\tau_2)\rvert)$
    and linear coefficient $(\Gamma_{\max} + 1) + (\Gamma_{\max} + 2)\log(\tau_4)/\lvert\log(\tau_2)\rvert$.
    All downstream worst-case complexity bounds (Theorems 4.5 and 4.8) hold unchanged under this
    sharp inequality.

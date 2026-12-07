# DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, protocol
formulations, convergence analysis, Bayes risk inequalities, and experimental communication-cost
comparisons in `arXiv:2502.05744v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Ahmet Faruk Saz, Siheng
Xiong, and Faramarz Fekri, *"DISCD: Distributed Lossy Semantic Communication for Logical Deduction
of Hypothesis"* (`arXiv:2502.05744v1`, compiled from `main.tex`).
Each entry cites the exact location in `arXiv:2502.05744v1`, describes the mathematical
discrepancy, references a compiling counterexample on canonical carriers satisfying the paper's
standing assumptions, and identifies the corresponding amended statement proved in Lean under
standard Lean axioms.

---

### 1. Section II.A, Theorem 1 (eq. (2)), Definition 4 (eq. (5)), and Theorem 2 (eq. (6)): Entailment Direction, Universal Closure, and Quantifier-Depth Constituents

- **Source location (`arXiv:2502.05744v1`)**:
  - `main.tex`, lines 97–103, Theorem 1 (eq. (2)):
    $$m \equiv \bigvee_{\substack{i \in \mathcal{I}_{\mathbf{S}_F} \\ \text{such that } m \models \mathbf{s}_i}} \mathbf{s}_i$$
  - `main.tex`, lines 127–133, Definition 4 (eq. (5)):
    $$C^w = \bigwedge_{t=1}^w \{C_t(x) : \exists x\}$$
  - `main.tex`, lines 137–143, Theorem 2 and eq. (6):
    $$m \equiv \bigvee_{\substack{j \in \mathcal{I}_{\mathcal{C}} \\ \text{such that } m \models C^j}} C^j$$
- **Mathematical note**:
  1. In Theorem 1 (eq. (2)) and Theorem 2 (eq. (6)), the subscript condition is written as
     $m \models \mathbf{s}_i$ (respectively $m \models C^j$), where $\models$ is defined on line 102
     as the logical entailment operator. Under the standard definition of logical entailment
     ($\varphi \models \psi$ iff every model of $\varphi$ satisfies $\psi$), each state description
     $\mathbf{s}_i$ (or Hintikka constituent $C^j$) specifies a single complete world state (up to
     quantifier depth $d$), and distinct states are mutually exclusive (line 172). Consequently, any
     sentence $m$ satisfied by two or more distinct world states does not logically entail any
     single state description $\mathbf{s}_i$ (nor any single constituent $C^j$), so the index set
     $\{i \mid m \models \mathbf{s}_i\}$ is empty and the literal right-hand disjunction evaluates
     to $\bot \not\equiv m$. As indicated by the prose on line 150 ("we identify all constituents
     $C^{j'}$ where $m$ holds"), the intended condition in Carnap's and Hintikka's distributive
     normal forms is $\mathbf{s}_i \models m$ (respectively $C^j \models m$).
  2. In Definition 4 (eq. (5)), the displayed equation writes only the positive existential
     conjunction $\bigwedge_{t=1}^w \{C_t(x) : \exists x\}$, whereas line 166 notes "ensuring that
     all entities are accounted for" and line 172 relies on constituents partitioning the model
     space and being mutually exclusive. Without Hintikka's universal closure clause
     $\forall x \bigvee_{t=1}^w C_t(x)$, any two positive conjunctions for strict subsets
     $C_1 \subsetneq C_2$ hold simultaneously in every structure realizing $C_2$.
  3. Moreover, the specific fixed-depth-2 constituent formulas constructed in Definitions 2–4
     (using only $Q_i(x, y)$ without equality $x = y$ or arbitrary quantifier rank $d$) cannot
     separate all first-order sentences of quantifier rank $\ge 1$, such as $\forall x\, R(x, x)$:
     in Hintikka's general theorem, a sentence $m$ of quantifier rank $d$ is equivalent to a finite
     disjunction of depth-$d$ Hintikka constituents (`FirstOrder.Language.HintikkaCode d 0`) in
     first-order logic with equality.
- **Compiling counterexamples (`Papers/arxiv_2502_05744/FiniteWorld.lean` and
  `Papers/arxiv_2502_05744/InfiniteWorld.lean`)**:
  - `Papers.arxiv_2502_05744.errata_thm1_reversed_entailment_counterexample`: On a finite world
    with $|\mathbf{P}| = 1$ binary predicate and $|\mathbf{E}| = 2$ entities ($n = 2^{1 \times 4} =
    16$ state descriptions), the atomic sentence $m = R_0(0, 0)$ holds in `allTrueState`, logically
    entails none of the $16$ state descriptions, and therefore is not equivalent to the literal
    disjunction $\bigvee_{m \models \mathbf{s}_i} \mathbf{s}_i$.
  - `Papers.arxiv_2502_05744.errata_thm2_reversed_entailment_hintikka_counterexample`: On a
    finite relational language with a single binary relation, the sentence $m = \top$ holds in two
    countably infinite structures on $\mathbb{N}$ realizing distinct depth-2 Hintikka constituents
    (`FirstOrder.Language.HintikkaCode 2 0`), so $m$ entails no single Hintikka constituent.
  - `Papers.arxiv_2502_05744.errata_thm2_positive_only_not_mutually_exclusive`: On a countably
    infinite structure ($\mathbb{N}$), two distinct positive-only constituent sentences
    `constituentPositiveSentence C₁` and `constituentPositiveSentence C₂` ($C_1 \neq C_2$) are
    satisfied simultaneously.
  - `Papers.arxiv_2502_05744.errata_thm2_reversed_entailment_counterexample`: On countably
    infinite structures over $\mathbb{N}$, the tautological sentence $m = \top$ holds in multiple
    realizable depth-2 constituents, entails no single constituent, and is not equivalent to the
    literal disjunction $\bigvee_{m \models C^j} C^j$.
  - `Papers.arxiv_2502_05744.errata_thm2_fixed_depth2_insufficient`: The reflexive diagonal
    structure `natDiagStructure` ($R(x, y) \iff x = y$) and the irreflexive off-diagonal structure
    `natNonDiagStructure` ($R(x, y) \iff x \ne y$) on $\mathbb{N}$ realize the exact same
    equality-free depth-2 constituent (`realizedConstituent`), yet `natDiagStructure` satisfies
    $\forall x\, R(x, x)$ while `natNonDiagStructure` does not satisfy it.
- **Amended statements (`Papers/arxiv_2502_05744/FiniteWorld.lean` and
  `Papers/arxiv_2502_05744/InfiniteWorld.lean`)**:
  - `Papers.arxiv_2502_05744.modelsSentence_finiteWorldDNF_iff` (Theorem 1 with
    $\mathbf{s}_i \models m$).
  - `Papers.arxiv_2502_05744.realize_infiniteWorldHintikkaDNF_iff`,
    `Papers.arxiv_2502_05744.mem_realizedHintikkaCodes_iff_entails`,
    `Papers.arxiv_2502_05744.not_realize_hintikkaConstituent_and_of_ne`, and
    `Papers.arxiv_2502_05744.existsUnique_hintikkaConstituent_realize` (unconditional Theorem 2
    at the sentence's quantifier rank $d = m.\mathrm{quantifierRank}$ with $C^j \models m$ over any
    finite relational language).
  - `Papers.arxiv_2502_05744.realize_constituentSentence_iff`,
    `Papers.arxiv_2502_05744.not_realize_constituentSentence_and_of_ne`, and
    `Papers.arxiv_2502_05744.existsUnique_constituentSpec_realize` (Definition 4 with universal
    closure partitioning all structures).

---

### 2. Section II.B, Definition 5 (eq. (10) and line 186): Simplex Normalization Across Heterogeneous Widths

- **Source location (`arXiv:2502.05744v1`)**:
  - `main.tex`, lines 178–186, Definition 5 and eq. (10):
    $$c(S_i, e) = \frac{l_{S_i} + \lambda(w_{S_i}) / w_{S_i}}{l + \lambda(w_{S_i})}, \qquad
    \sum_{i \in \mathcal{I}_{\mathcal{S}}} c(S_i, e) = 1.$$
- **Mathematical note**:
  When $\lambda(w_{S_i}) = \lambda$ is constant across all states $S_i \in \mathcal{S}$ and the
  reciprocal weights sum to unity ($\sum_{i \in \mathcal{I}_{\mathcal{S}}} 1 / w_{S_i} = 1$, such
  as uniform weights $w_{S_i} = |\mathcal{S}|$), the sum $\sum_{i \in \mathcal{I}_{\mathcal{S}}}
  c(S_i, e) = 1$ holds identically whenever $\sum_i l_{S_i} = l$. When $S_i$ ranges over
  constituents $C^w$ of heterogeneous widths $w_{S_i}$ with width-dependent prior parameters
  $\lambda(w_{S_i})$, the unnormalized expression in eq. (10) need not sum to $1$; in Section III.D
  (eq. (17) and eq. (18)), the paper instead uses eq. (10) as the single-step Dirichlet-multinomial
  predictive factor inside the Gamma likelihood and normalizes the constituent posterior explicitly
  via Bayes' rule.
- **Compiling counterexample (`Papers/arxiv_2502_05744/InductiveProbability.lean`)**:
  - `Papers.arxiv_2502_05744.errata_def5_variable_width_sum_ne_one`: On a two-constituent space
    `Fin 2` with constituent widths $w_0 = 1$ and $w_1 = 2$, prior coefficient $\lambda(w) = w > 0$,
    and confirming counts $l_0 = 1, l_1 = 1$ ($l = l_0 + l_1 = 2$), all standing assumptions of
    Definition 5 hold, and $\sum_{i=0}^1 c(S_i, e) = \frac{2}{3} + \frac{1}{2} = \frac{7}{6} \neq 1$.
- **Amended statements (`Papers/arxiv_2502_05744/InductiveProbability.lean` and
  `Papers/arxiv_2502_05744/Convergence.lean`)**:
  - `Papers.arxiv_2502_05744.sum_carnapConfirmation_eq_one`,
    `Papers.arxiv_2502_05744.sum_carnapConfirmation_weighted_eq_one`, and
    `Papers.arxiv_2502_05744.carnapPMF` (exact simplex normalization under uniform or normalized
    reciprocal weights).
  - `Papers.arxiv_2502_05744.constituentGammaLikelihood_update_succ` and
    `Papers.arxiv_2502_05744.sum_choose_mul_constituentPosterior_eq_one` (single-step Carnap
    recurrence of the Gamma likelihood and normalized constituent posterior).

---

### 3. Section III.D, Theorem 3 (eqs. (16)–(19)): Tolerance Slack, Real-$\alpha$ Domain, and Uniform-Sampling Limit

- **Source location (`arXiv:2502.05744v1`)**:
  - `main.tex`, lines 273–300, eqs. (16)–(19) and Theorem 3:
    "Given evidence $e_{j, l}^c$ of size $l$, let $l_0$ be such that $P(C^c \mid e_l^c) \ge 1 -
    \epsilon$ for some $l \ge l_0$. Then:
    $$\epsilon' \le \max_{0 \le c \le K - 1} \left\{ \sum_{i=1}^{K - c} \binom{K - c}{i}
    \left(\frac{c}{c + i}\right)^{l - \alpha} \right\},$$
    where $\epsilon' = \frac{\epsilon}{1 - \epsilon}$."
- **Mathematical note**:
  1. *Tolerance slack direction*: By Bayes' rule over the $\binom{K - c}{i}$ compatible constituents
     of width $c + i$ ($0 \le i \le K - c$), the posterior error odds ratio $\frac{1 - P(C^c \mid
     e_l^c)}{P(C^c \mid e_l^c)}$ equals $\sum_{i=1}^{K-c} \binom{K-c}{i} \frac{P(C^{c+i}) P(e_l^c
     \mid C^{c+i})}{P(C^c) P(e_l^c \mid C^c)}$ (eq. (22), line 336). Because $\epsilon \mapsto
     \frac{\epsilon}{1 - \epsilon}$ is strictly increasing on $(0, 1)$, the premise $P(C^c \mid
     e_l^c) \ge 1 - \epsilon$ is equivalent to $\epsilon' \ge \frac{1 - P(C^c \mid e_l^c)}{P(C^c
     \mid e_l^c)}$, so any slack $\epsilon > 1 - P(C^c \mid e_l^c)$ can exceed the Hintikka sum.
     Equation (19) holds as an upper bound when $\epsilon = 1 - P(C^c \mid e_l^c)$ is the exact
     posterior error, while $\sum_{i=1}^{K-c} \binom{K-c}{i} \left(\frac{c}{c+i}\right)^{l-\alpha}
     \le \epsilon'$ is the sufficient condition guaranteeing $P(C^c \mid e_l^c) \ge 1 - \epsilon$.
  2. *Exact real-$\alpha$ domain for the eq. (16) Gamma prior*: While line 273 introduces
     $\alpha$ as a count of individuals ($\alpha \in \mathbb{N}$), line 278 writes $\alpha \ge 0$.
     Since $t \mapsto \frac{\Gamma(\alpha + t)}{t^\alpha \Gamma(t)}$ is antitone on $(0, \infty)$
     for all real $\alpha \ge 1$ (and constant $1$ at $\alpha = 0$), the width-ratio bound
     $\frac{P(C^{c+i})}{P(C^c)} \le \left(\frac{c}{c+i}\right)^{-\alpha}$ and eq. (19) hold on
     the eq. (16) Gamma prior for **all** real $\alpha \in \{0\} \cup [1, \infty)$ (as well as all
     real $\alpha$ on the power prior $P(C^w) \propto (w/K)^\alpha$). Conversely, for fractional
     $0 < \alpha < 1$, $t \mapsto \frac{\Gamma(\alpha + t)}{t^\alpha \Gamma(t)}$ is strictly
     increasing, so both the prior ratio bound and eq. (19) fail on the eq. (16) Gamma prior
     (e.g., at $\alpha = 1/2, K = 2, c = 1, l = 1$, where $\epsilon' = \pi / 4 > 1 / \sqrt{2}$).
  3. *Necessity of the $\lambda \to +\infty$ uniform-sampling limit*: For any finite prior strength
     $\lambda(w) > 0$ in eq. (17), the Dirichlet-multinomial likelihood ratios strictly exceed
     $(c / (c + i))^l$, so eq. (19) requires the $\lambda \to +\infty$ uniform-sampling limit
     $P(e_l^c \mid C^w) = w^{-l}$ (`uniformSamplingLikelihood`).
- **Compiling counterexamples (`Papers/arxiv_2502_05744/Convergence.lean` and
  `Papers/arxiv_2502_05744/ConvergenceCounterexamples.lean`)**:
  - `Papers.arxiv_2502_05744.errata_thm3_slack_epsilon_counterexample`: On `constituentGammaPrior 1 2`
    ($K = 2, c = 1, \alpha = 1$), $l_0 = 2$ and $\epsilon = 3/4 \in (0, 1)$ satisfy $P(C^1 \mid
    e_l^1) \ge 1 - \epsilon$ for all $l \ge 2$, yet $\mathrm{pacBoundMax}(2, 2, 1) = 1/2 < 3 =
    \frac{\epsilon}{1 - \epsilon}$.
  - `Papers.arxiv_2502_05744.errata_thm3_fractional_alpha_gammaPrior_counterexample`: At $\alpha =
    1/2 \in (0, 1)$, $K = 2, c = 1, l = 1$ on the exact eq. (16) Gamma prior, $\frac{P(C^2)}{P(C^1)}
    = \frac{\pi}{2} > \sqrt{2}$ and $\epsilon' = \frac{\pi}{4} > \frac{1}{\sqrt{2}} =
    \mathrm{pacBoundMax}(2, 1, 1/2)$.
  - `Papers.arxiv_2502_05744.errata_thm3_finite_lambda_counterexample`: At $K = 2, c = 1, \alpha =
    1, l = 2$ with finite eq. (17) linear strength $\lambda(w) = w$, $\epsilon' = \frac{2}{3} >
    \frac{1}{2} = \mathrm{pacBoundMax}(2, 2, 1)$.
- **Amended statements (`Papers/arxiv_2502_05744/Convergence.lean`)**:
  - `Papers.arxiv_2502_05744.constituentGammaWeight_ratio_le_pow_real`,
    `Papers.arxiv_2502_05744.constituentGammaPrior_ratio_le_pow_real`, and
    `Papers.arxiv_2502_05744.exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax_real` (exact
    posterior error odds bound on the eq. (16) Gamma prior for all real $\alpha \in \{0\} \cup [1,
    \infty)$, alongside `exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax` for $\alpha \in
    \mathbb{N}$ and `posteriorErrorOdds_eq_pacBoundSum` for all real $\alpha$ on the power prior).
  - `Papers.arxiv_2502_05744.minimalConstituentPosterior_ge_one_sub_of_posteriorErrorOdds_le`,
    `Papers.arxiv_2502_05744.minimalConstituentPosterior_ge_one_sub_of_pacBoundSum_le`, and
    `Papers.arxiv_2502_05744.exists_sampleSize_minimalConstituentPosterior_ge_one_sub` (PAC
    guarantee $P(C^c \mid e_l^c) \ge 1 - \epsilon$ whenever the Hintikka sum is at most $\epsilon'$,
    and existence of a finite sample size $l_0$ achieving any target tolerance $\epsilon \in (0, 1)$).

---

### 4. Section III.E, Theorem 4 (eqs. (20)–(22)): Sentence Confirmation Maximization vs. Likelihood Discrimination

- **Source location (`arXiv:2502.05744v1`)**:
  - `main.tex`, lines 308–342, Theorem 4 and eqs. (20)–(22):
    Compares $e_{j, \mathrm{cont}}$ (the $B$ sentences with highest degree of confirmation broadcast
    by the server) against $e_{j, \mathrm{rand}}$ ($B$ sentences selected uniformly at random),
    asserting:
    (a) $c(C^c, e_{j, \mathrm{cont}}) \ge c(C^c, e_{j, \mathrm{rand}})$, and
    (b) $\epsilon'_{\mathrm{cont}} \le \epsilon'_{\mathrm{rand}}$.
- **Mathematical note**:
  In the proof of Theorem 4 (lines 328–340), the deduction of (a) and (b) relies on the hypothesis
  that $e_{j, \mathrm{cont}}$ produces more discriminative constituent likelihood ratios than
  $e_{j, \mathrm{rand}}$:
  $$\frac{P(e_{j, \mathrm{cont}} \mid C^{c+i})}{P(e_{j, \mathrm{cont}} \mid C^c)} \le
    \frac{P(e_{j, \mathrm{rand}} \mid C^{c+i})}{P(e_{j, \mathrm{rand}} \mid C^c)} \qquad
    (1 \le i \le K - c).$$
  If a message $m$ is instead chosen solely to maximize the unconditional sentence confirmation
  $c(m, E) = \sum_{C^w \models m} c(C^w, E)$ (minimizing sentence cont-information
  $\mathrm{cont}(m; E) = 1 - c(m, E)$), then weaker contingent sentences entailed by wider
  constituents attain higher prior sentence confirmation $c(m, E)$ while providing less
  discrimination between $C^c$ and $C^{c+i}$, whereas a more specific contingent sentence satisfied
  only by $C^c$ has lower prior sentence confirmation yet yields strictly higher posterior
  confirmation of $C^c$ and strictly lower posterior error odds — both pointwise and in expectation
  over uniform random selection.
- **Compiling counterexample (`Papers/arxiv_2502_05744/Effectiveness.lean`)**:
  - `Papers.arxiv_2502_05744.errata_thm4_sentence_confirmation_counterexample`: On the normalized
    eq. (16) Gamma prior `constituentGammaPrior 1 3` ($K = 3, c = 1, \alpha = 1, B = 1$) with two
    strictly contingent candidate messages — $m_{\mathrm{weak}}$ satisfied by compatible
    constituents of widths $1, 2$ (not satisfied at width $3$, sentence confirmation $5/8$) and
    $m_{\mathrm{disc}}$ satisfied only by $C^1$ (sentence confirmation $1/8$) — maximizing sentence
    confirmation selects $m_{\mathrm{weak}}$, giving $c(C^1, m_{\mathrm{weak}}) = 1/5 < 1 =
    c(C^1, m_{\mathrm{disc}})$ (and $1/5 < 3/5 = \mathbb{E}_{\mathrm{unif}}[c(C^1, m)]$) as well as
    $\epsilon'(m_{\mathrm{weak}}) = 4 > 0 = \epsilon'(m_{\mathrm{disc}})$ (and $4 > 2 =
    \mathbb{E}_{\mathrm{unif}}[\epsilon'(m)]$).
- **Amended statements (`Papers/arxiv_2502_05744/Effectiveness.lean`)**:
  - `Papers.arxiv_2502_05744.minimalConstituentPosterior_cont_ge_rand` and
    `Papers.arxiv_2502_05744.posteriorErrorOdds_cont_le_rand` (Theorem 4(a)–(b) under the
    proof's likelihood-ratio discrimination hypothesis `IsMoreDiscriminativeLikelihood`), together
    with direct inhabitation of `IsMoreDiscriminativeLikelihood` on eq. (17)
    `constituentGammaLikelihood` (`constituentGammaLikelihood_const_isMoreDiscriminative`,
    `constituentGammaLikelihood_linear_isMoreDiscriminative`).
  - `Papers.arxiv_2502_05744.minimalConstituentPosterior_power_cont_ge_rand` and
    `Papers.arxiv_2502_05744.pacBoundSum_cont_le_rand` (Theorem 4(a)–(b) under confirming
    observation count dominance $l_{\mathrm{cont}} \ge l_{\mathrm{rand}}$).
  - `Papers.arxiv_2502_05744.confirmation_max_ge_random_pointwise` and
    `Papers.arxiv_2502_05744.confirmation_max_ge_uniform_average` (Theorem 4(a)–(b) when DISCD
    maximizes posterior confirmation of $C^c$ over the candidate $B$-sentence pool, both pointwise
    and in expectation over uniform random selection).

---

### 5. Section III.F (lines 352–363): Bayes-Risk Dominance Under Non-Uniform Distance Metrics

- **Source location (`arXiv:2502.05744v1`)**:
  - `main.tex`, lines 352–363, Section III.F:
    Defines the expected loss $R_{\mathcal{P}_{I, T}^j}(h_j) = \mathbb{E}_{h_j \sim
    \mathcal{P}_{I, T}^j}[L(h_j, h_j^*)]$, where $L(h_j, h_j^*)$ "can be selected as any
    appropriate distance metric," and asserts $R_{\mathcal{P}_{I, T}^{j, \mathrm{cont}}}(h_j) \le
    R_{\mathcal{P}_{I, T}^{j, \mathrm{rand}}}(h_j)$ "as per Theorems 3 & 4."
- **Mathematical note**:
  Under Theorem 4's likelihood-ratio discrimination hypothesis `IsMoreDiscriminativeLikelihood`,
  raising $P(C^c \mid e)$ alone guarantees Bayes-risk dominance for every **uniform non-minimal
  loss** $L(c + i, c) = d_0 \ge 0$ (including the $0$-$1$ classification metric $L(x, y) =
  \mathbf{1}_{x \ne y}$), and for arbitrary non-negative losses whenever **pointwise non-target
  dominance** holds ($P_{\mathrm{cont}}(x) \le P_{\mathrm{rand}}(x)$ for all $x \ne x^*$).
  However, for general non-uniform distance metrics $L$ — even the canonical width metric
  $L(w_1, w_2) = |w_1 - w_2|$ — `IsMoreDiscriminativeLikelihood` does **not** prevent probability
  mass from shifting from a low-loss incorrect constituent ($w = 2$) to a high-loss one ($w = 3$),
  which can strictly increase the Bayes risk. Under the stronger **Monotone Likelihood Ratio
  Property (MLRP)** across widths $c \le w_1 \le w_2 \le K$ (which holds unconditionally on both
  the paper's eq. (17) linear-strength Gamma likelihood $\lambda(w) = \lambda_0 w$ and the uniform
  sampling likelihood $w^{-l}$ whenever DISCD gathers at least as many confirming observations),
  Bayes-risk dominance holds for **every** monotone non-decreasing width loss $i \mapsto L(c + i,
  c)$, including $|w - c|$.
- **Compiling counterexample (`Papers/arxiv_2502_05744/Effectiveness.lean`)**:
  - `Papers.arxiv_2502_05744.errata_sec3f_nonuniform_metric_counterexample`: On the exact
    normalized eq. (16) Gamma prior `constituentGammaPrior 1 3` ($K = 3, c = 1$) with width metric
    $L(w_1, w_2) = |w_1 - w_2|$, `likCont` eliminates $w = 2$ while preserving $w = 3$, satisfying
    `IsMoreDiscriminativeLikelihood likCont likRand 3 1` (and yielding higher minimal-constituent
    posterior $1/4 > 1/8$), yet incurring strictly higher Bayes risk ($3/2 > 5/4$).
- **Amended statements (`Papers/arxiv_2502_05744/Effectiveness.lean`)**:
  - `Papers.arxiv_2502_05744.constituentBayesRisk_cont_le_rand` (uniform non-minimal penalty $d_0
    \ge 0$ under `IsMoreDiscriminativeLikelihood`).
  - `Papers.arxiv_2502_05744.expectedLoss_cont_le_rand` (arbitrary non-negative loss under
    pointwise non-target dominance).
  - `Papers.arxiv_2502_05744.constituentBayesRisk_le_of_mlrp`,
    `Papers.arxiv_2502_05744.constituentBayesRisk_gamma_linear_cont_le_rand_of_mono`, and
    `Papers.arxiv_2502_05744.constituentBayesRisk_uniform_cont_le_rand_of_mono` (arbitrary monotone
    non-decreasing width losses, including $L(w, c) = |w - c|$, under MLRP, eq. (17) linear Gamma
    likelihood, and uniform sampling).

## Source & Attribution

- **Title**: *DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis*
- **Author(s)**: Ahmet Faruk Saz, Siheng Xiong, Faramarz Fekri
- **Copyright**: Copyright © 2025 Ahmet Faruk Saz, Siheng Xiong, Faramarz Fekri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.05744 (`arXiv:2502.05744v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, theorems, worked examples, and quantitative table comparisons from
`arXiv:2502.05744v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no external megatheorem axioms or open-conjecture hypotheses:

1. **Finite-World Representation (Section II.A, `FiniteWorld.lean`)**:
   - First-order language $\mathcal{L}(\mathbf{P}, \mathbf{E})$ (`worldLanguage`) with binary
     predicates indexed by $\mathbf{P}$ and entity constants indexed by $\mathbf{E}$ on Mathlib's
     `FirstOrder.Language` semantics.
   - Definition 1 (State Descriptions $\mathbf{s}_i$ in a finite world $\mathbf{W}_F$, eq. (1)):
     `StateDescription`, cardinality $n = 2^{|\mathbf{P}| \times |\mathbf{E}|^2}$
     (`card_stateDescription`), canonical structures (`StateDescription.toStructure`), conjunctive
     sentences (`StateDescription.stateSentence`), and partition/exclusivity theorems
     (`StateDescription.realize_stateSentence_iff`,
     `StateDescription.not_realize_stateSentence_and_of_ne`,
     `StateDescription.existsUnique_stateDescription_realize`).
   - Theorem 1 (FOL Representation in a Finite World, eq. (2)): `finiteWorldDNF` and
     `modelsSentence_finiteWorldDNF_iff`.
2. **Infinite-World Representation and Worked Example (Section II.A, `InfiniteWorld.lean`)**:
   - Unconditional Theorem 2 (Hintikka's Distributive Normal Form in Infinite / Arbitrary Worlds,
     eq. (6)): built directly on canonical `FirstOrder.Language.HintikkaCode` from
     `PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse` for any finite relational
     first-order language `L` and arbitrary `L`-structure `M` of any cardinality
     (`infiniteWorldHintikkaDNF`, `realize_infiniteWorldHintikkaDNF_iff`,
     `mem_realizedHintikkaCodes_iff_entails`, `not_realize_hintikkaConstituent_and_of_ne`,
     `existsUnique_hintikkaConstituent_realize`).
   - Definitions 2–4 (depth-2 Q-sentences $Q_i(a, b)$, attributive constituents $C_t(x)$, and
     constituents $C^w$ of width $w$ in $\mathcal{L}(\mathbf{P}, \mathbf{E})$, eqs. (3)–(5)):
     `QPattern`, `qFormula`, `qGroundedSentence`, `AttributivePattern`, `attributiveFormula`,
     `ConstituentSpec`, `constituentPositiveSentence`, `constituentSentence`, partition/exclusivity
     across arbitrary structures (`realize_qFormula_iff`, `realize_attributiveFormula_iff`,
     `realize_constituentSentence_iff`), and binomial width counting (`card_constituents_of_width`,
     `card_compatible_constituents_of_width`).
   - Worked Example $m = \forall x (\mathrm{Person}(x) \to \exists y (\mathrm{Book}(y) \land
     \mathrm{Owns}(x, y)))$ (eqs. (7)–(9)): formalized on the genuine unary/binary language
     `bookExampleLanguage` (`Person`, `Book`, `Owns`), proving quantifier rank $2$
     (`everyPersonOwnsBookSentence_quantifierRank`), unconditional depth-2 Hintikka DNF equivalence
     (`realize_everyPersonOwnsBookSentence_iff_dnf`), modified attributive constituent equivalence
     (`realize_everyPersonOwnsBookSentence_iff_modifiedAttributive`), and realization on a countably
     infinite universe $\mathbb{N}$ (`natBookStructure_models_everyPersonOwnsBook`).
3. **Inductive Logical Probabilities, Cont-Information, and the DISCD Protocol (Sections II.B–C and III.A–C, `InductiveProbability.lean`)**:
   - Definition 5 (Inductive Logical Probability, eq. (10)): `carnapConfirmation`, simplex
     normalization (`sum_carnapConfirmation_eq_one`, `sum_carnapConfirmation_weighted_eq_one`), and
     the canonical probability mass function `carnapPMF`.
   - Definition 6 (Cont-Information, eq. (11)): `contInfo`, `stateContInfo`, order reversal between
     confirmation and cont-information (`contInfo_le_contInfo_iff`), and the total uncertainty
     identity (`sum_contInfo_eq_card_sub_one`).
   - Distributed Uplink, Downlink, and Hypothesis Deduction Protocol (eqs. (12)–(14)):
     `FOLMessage`, `messageEntails`, `messageConfirmation`, `messageContInfo`,
     `admissibleUplinkPool`, `IsOptimalUplinkMessage`,
     `isOptimalUplinkMessage_iff_max_confirmation`, `bayesianUpdate`, FOL indicator likelihood
     conditioning (`messageIndicatorLikelihood`, `bayesianUpdate_messageIndicator_of_entails`,
     `bayesianUpdate_messageIndicator_comp_eq_union`), multi-round sequential-to-batch Bayesian
     update equivalence (`bayesianUpdate_list_foldl_eq_prod`), `admissibleDownlinkPool`,
     `IsOptimalDownlinkMessage`, `hypothesisConfirmation`, and `IsDeducedHypothesis`.
4. **Constituent Convergence and Hintikka PAC Bound (Section III.D, `GammaRatioAux.lean`, `Convergence.lean`, `ConvergenceCounterexamples.lean`)**:
   - Equations (15)–(18) (Gamma prior, power prior, Dirichlet-multinomial Gamma likelihood, and
     constituent posterior): `constituentGammaPrior`, `antitoneOn_gamma_add_div_rpow_mul_gamma`,
     `constituentGammaPrior_ratio_le_pow`, `constituentGammaPrior_ratio_le_pow_real` (exact upper
     bound on the eq. (16) Gamma prior ratio for all $\alpha \in \mathbb{N}$ and all real
     $\alpha \in \{0\} \cup [1, \infty)$), `constituentPowerPrior`, `constituentGammaLikelihood`,
     Pochhammer closed form (`constituentGammaLikelihood_eq_prod_div_prod`), exact $\lambda \to
     +\infty$ limit to `uniformSamplingLikelihood`
     (`tendsto_constituentGammaLikelihood_atTop_uniformSamplingLikelihood`), single-step Carnap
     confirmation recurrence (`constituentGammaLikelihood_update_succ`), `constituentPosterior`,
     `minimalConstituentPosterior`, and `sum_choose_mul_constituentPosterior_eq_one`.
   - Theorem 3 (PAC-Bound for Constituents, eq. (19)): `posteriorErrorOdds`, `errorOddsTransform`,
     `pacBoundSum`, `pacBoundMax`, `posteriorErrorOdds_eq_pacBoundSum`,
     `exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax`,
     `exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax_real`,
     `minimalConstituentPosterior_ge_one_sub_of_pacBoundSum_le`, PAC sample-complexity existence
     (`exists_sampleSize_minimalConstituentPosterior_ge_one_sub`), sample-size monotonicity
     (`pacBoundSum_anti_l`), asymptotic concentration $P(C^c \mid e_l^c) \to 1$ under both
     uniform sampling (`tendsto_minimalConstituentPosterior_atTop_one`,
     `tendsto_nonminimalConstituentPosterior_atTop_zero`) and finite-$\lambda$ eq. (16)+eq. (17)
     Gamma inference (`tendsto_minimalConstituentPosterior_gamma_linear_atTop_one`), plus
     counterexamples for tolerance slack (`errata_thm3_slack_epsilon_counterexample`), fractional
     $\alpha = 1/2$ (`errata_thm3_fractional_alpha_gammaPrior_counterexample`), and finite
     $\lambda$ (`errata_thm3_finite_lambda_counterexample`).
5. **Effectiveness of DISCD, Semantic Bayes Risk, and Table I Verification (Sections III.E–F and IV, `Effectiveness.lean`)**:
   - Theorem 4 (Effectiveness of DISCD Framework, eqs. (20)–(22)): `IsMoreDiscriminativeLikelihood`,
     direct inhabitation on eq. (17) `constituentGammaLikelihood`
     (`constituentGammaLikelihood_const_isMoreDiscriminative`,
     `constituentGammaLikelihood_linear_isMoreDiscriminative`),
     `minimalConstituentPosterior_cont_ge_rand`, `posteriorErrorOdds_cont_le_rand`,
     `minimalConstituentPosterior_power_cont_ge_rand`, `confirmation_max_ge_random_pointwise`, and
     `confirmation_max_ge_uniform_average`.
   - Section III.F (Semantic Uncertainty and Bayes Risk): `expectedLoss`, `constituentBayesRisk`,
     `expectedLoss_pmf_zeroOne_eq_contInfo` (bridging to Mathlib's `PMF`),
     `expectedLoss_zeroOne_eq_one_sub`, `expectedLoss_cont_le_rand`,
     `constituentBayesRisk_cont_le_rand`, `constituentBayesRisk_le_of_mlrp`,
     `constituentBayesRisk_gamma_linear_cont_le_rand_of_mono`,
     `constituentBayesRisk_uniform_cont_le_rand_of_mono`,
     `errata_sec3f_nonuniform_metric_counterexample`, `tendsto_constituentBayesRisk_atTop_zero`, and
     `tendsto_constituentBayesRisk_gamma_linear_atTop_zero`.
   - Section IV (Table I Experimental Communication-Cost Comparison): `table1_discd1_lt_random1`,
     `table1_discd2_lt_random2`, `table1_discd1_avg_saving`, and `table1_discd2_avg_saving`.
     (Empirical `sharpSAT-td` deduction simulation curves in Fig. 2 of Section IV are non-theorem
     empirical results outside the deductive scope; Table I's exact arithmetic savings and pairwise
     inequalities are verified formally.)

Statement discrepancies in the compiled preprint (entailment direction in Theorems 1 and 2,
universal closure in Definition 4, fixed-depth-2 insufficiency for arbitrary FOL sentences,
variable-width normalization in Definition 5, tolerance slack / real-$\alpha$ domain / uniform-sampling
limit in Theorem 3, sentence-confirmation versus likelihood-ratio discrimination in Theorem 4, and
Bayes-risk dominance under non-uniform distance metrics in Section III.F) are documented with
compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Mapping

| Source Section (`arXiv:2502.05744v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II.A, Finite World (Def 1, Thm 1, eqs. (1)–(2)) | `Papers.arxiv_2502_05744.FiniteWorld` | `worldLanguage`, `StateDescription`, `card_stateDescription`, `finiteWorldDNF`, `modelsSentence_finiteWorldDNF_iff`, `errata_thm1_reversed_entailment_counterexample` |
| Section II.A, Infinite World (Thm 2, Defs 2–4, Worked Example, eqs. (3)–(9)) | `Papers.arxiv_2502_05744.InfiniteWorld` | `infiniteWorldHintikkaDNF`, `realize_infiniteWorldHintikkaDNF_iff`, `QPattern`, `AttributivePattern`, `ConstituentSpec`, `constituentSentence`, `card_constituents_of_width`, `bookExampleLanguage`, `everyPersonOwnsBookSentence`, `realize_everyPersonOwnsBookSentence_iff_dnf`, `natBookStructure_models_everyPersonOwnsBook` |
| Sections II.B–C & III.A–C (Defs 5–6, Protocol eqs. (10)–(14)) | `Papers.arxiv_2502_05744.InductiveProbability` | `carnapConfirmation`, `sum_carnapConfirmation_eq_one`, `carnapPMF`, `contInfo`, `FOLMessage`, `messageEntails`, `messageConfirmation`, `IsOptimalUplinkMessage`, `bayesianUpdate`, `bayesianUpdate_list_foldl_eq_prod`, `IsOptimalDownlinkMessage`, `hypothesisConfirmation`, `IsDeducedHypothesis` |
| Section III.D (Gamma Ratio Monotonicity) | `Papers.arxiv_2502_05744.GammaRatioAux` | `antitoneOn_gamma_add_div_rpow_mul_gamma` |
| Section III.D (Eqs. (15)–(19), Thm 3, Convergence) | `Papers.arxiv_2502_05744.Convergence` | `constituentGammaPrior`, `constituentGammaPrior_ratio_le_pow`, `constituentGammaPrior_ratio_le_pow_real`, `constituentGammaLikelihood`, `tendsto_constituentGammaLikelihood_atTop_uniformSamplingLikelihood`, `constituentPosterior`, `minimalConstituentPosterior`, `pacBoundSum`, `pacBoundMax`, `exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax`, `exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax_real`, `exists_sampleSize_minimalConstituentPosterior_ge_one_sub`, `tendsto_minimalConstituentPosterior_gamma_linear_atTop_one` |
| Section III.D (Sharpness Counterexamples) | `Papers.arxiv_2502_05744.ConvergenceCounterexamples` | `errata_thm3_fractional_alpha_gammaPrior_counterexample`, `errata_thm3_finite_lambda_counterexample` |
| Sections III.E–F & IV (Thm 4, Eqs. (20)–(22), Bayes Risk, Table I) | `Papers.arxiv_2502_05744.Effectiveness` | `IsMoreDiscriminativeLikelihood`, `constituentGammaLikelihood_const_isMoreDiscriminative`, `constituentGammaLikelihood_linear_isMoreDiscriminative`, `minimalConstituentPosterior_cont_ge_rand`, `posteriorErrorOdds_cont_le_rand`, `expectedLoss_pmf_zeroOne_eq_contInfo`, `constituentBayesRisk_cont_le_rand`, `constituentBayesRisk_le_of_mlrp`, `constituentBayesRisk_gamma_linear_cont_le_rand_of_mono`, `constituentBayesRisk_uniform_cont_le_rand_of_mono`, `errata_sec3f_nonuniform_metric_counterexample`, `tendsto_constituentBayesRisk_gamma_linear_atTop_zero`, `table1_discd1_avg_saving`, `table1_discd2_avg_saving` |
| Cross-Section Umbrella & End-to-End Integration | `Papers.arxiv_2502_05744.Umbrella` | `constituentGammaLikelihood_update_eq_mul_carnapConfirmation`, `minimalConstituentContInfo_cont_le_rand`, `gammaPrior_gammaLikelihood_discd_dominance`, `finiteWorld_carnapPMF_hypothesisConfirmation_le_one` |

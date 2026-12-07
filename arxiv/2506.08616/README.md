# Generalizing While Preserving Monotonicity in Comparison-Based Preference Learning Models

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **`arXiv:2506.08616v3`** (2025-10-23) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five minor notation, sign, and scaling discrepancies observed while
formalizing the compiled LaTeX source of **`arXiv:2506.08616v3`** (*"Generalizing while preserving
monotonicity in comparison-based preference learning models"*, Julien Fageot, Peva Blanchard,
Gilles Bareilles, and Lê-Nguyên Hoang, 2025-10-23). None of these items affect the
validity of the paper's main monotonicity theorems (Proposition 1 and Theorems 1–3). For each item
below, both a Lean counterexample to the literal text (on genuine carriers satisfying all standing
assumptions of the paper) and the intended amended theorem are formalized in
`namespace Papers.arxiv_2506_08616`.

---

### 1. Typographical omission of pair swap in $\mathrm{exchange}_n(\mathbf{D})$

- **Source location**: `monotonicity.tex`, line 30 (`arXiv:2506.08616v3`, 2025-10-23).
- **Note**: Line 17 defines the equivalence of comparison triples by
  $(a, b, r) \simeq (b, a, -r)$, and lines 32–34 state that $\mathrm{exchange}$ replaces a
  comparison sample by its equivalent swapped representation so that reasonable preference models
  are invariant under $\mathrm{exchange}$. In the displayed equation on line 30, however, the
  updated $n$-th entry is written $(a_n, b_n, -r_n)$ rather than $(b_n, a_n, -r_n)$, negating the
  comparison value without swapping the compared alternatives. Whenever $r_n \neq 0$,
  $(a_n, b_n, -r_n) \not\simeq (a_n, b_n, r_n)$, and negating $r_n$ alone reverses the preference
  direction in the GBT loss.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_08616.not_compSampleEquiv_getElem_literalSignFlip`
    (`Papers/arxiv_2506_08616/Dataset.lean`): whenever $D_n$ has $r_n \neq 0$, replacing $D_n$ by
    $(a_n, b_n, -r_n)$ (`literalSignFlip`) produces a sample not equivalent to $D_n$ under
    `CompSampleEquiv`.
  - `Papers.arxiv_2506_08616.not_isMonotoneModel_literalSignFlip_gbt`
    (`Papers/arxiv_2506_08616/Smoothing.lean`): on $A = 2$ alternatives (`Fin 2`) with $\sigma = 1$,
    Gaussian root law $f = \mathcal{N}(0, 1)$ on $\mathcal{R} = \mathbb{R}$, and single-comparison
    dataset $\mathbf{D} = [(0, 1, 1)]$, classical GBT assigns score $+1/3$ to alternative $0$ on
    $\mathbf{D}$ and $-1/3$ on `literalSignFlip _ 0 D`, violating invariance.
- **Formalized statement**: `exchangeSample` (`Papers/arxiv_2506_08616/Dataset.lean`) maps
  $(a_n, b_n, r_n) \mapsto (b_n, a_n, -r_n)$, satisfying `compSampleEquiv_getElem_exchangeSample`
  and preserving the Linear GBT loss, minimizer, and inferred scores (`gbtLoss_exchangeSample`,
  `betaStar_exchangeSample`, `linearGBT_exchangeSample` in `Papers/arxiv_2506_08616/Smoothing.lean`).

---

### 2. Contravariant vs covariant relabeling of embeddings and Laplacians in Proposition 2

- **Source location**: `app_neutrality.tex`, lines 12–20 and 32–35 (`arXiv:2506.08616v3`,
  2025-10-23; companion proof of Proposition 2 in `learning.tex`, lines 68–73).
- **Note**: Lines 9–11 push dataset alternatives forward via
  $(\tau \cdot \mathbf{D})_n = (\tau(a_n), \tau(b_n), r_n)$ and require
  $\theta^*(\tau \cdot \mathbf{D})_{\tau(a)} = \theta^*(\mathbf{D})_a$ (equivalently
  $\tau \cdot \theta^*(\tau \cdot \mathbf{D}) = \theta^*(\mathbf{D})$ where
  $(\tau \cdot \theta)_a = \theta_{\tau(a)}$). Lines 12–20 define the permutation action on
  embeddings and Laplacians contravariantly by $(\tau \cdot x)_a = x_{\tau(a)}$ and
  $(\tau \cdot L)_{ab} = L_{\tau(a)\tau(b)}$, and line 32 writes
  $\theta_{\tau \cdot x}(\beta)_{\tau(a)} = \theta_x(\beta)_a$. Expanding the left-hand side yields
  $((\tau \cdot x)_{\tau(a)})^\top \beta = x_{\tau(\tau(a))}^\top \beta$, which agrees with
  $x_a^\top \beta$ when $\tau^2 = \mathrm{id}$ (such as transpositions) but differs whenever
  $\tau^2 \neq \mathrm{id}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_08616.permEmbedding_ne_on_threeCycleFin3`
    (`Papers/arxiv_2506_08616/Dataset.lean`): for the 3-cycle $\tau = (0\ 1\ 2)$ on `Fin 3`,
    `permEmbedding` does not match the covariant pushforward `pushEmbedding`.
  - `Papers.arxiv_2506_08616.not_permEmbedding_neutrality_fin3`
    (`Papers/arxiv_2506_08616/LinearGBT.lean`): on `Alt = Fin 3`, `Feat = Fin 1`, 3-cycle
    $\tau = (0\ 1\ 2)$, embedding $x = [[0, 1, 3]]$, $L = 0$, $\sigma = 1$, Gaussian root law, and
    $\mathbf{D} = [(0, 1, 1)]$, pairing $\tau \cdot \mathbf{D}$ with the contravariant
    `permEmbedding τ x` gives $\mathrm{GBT}_{\tau \cdot x}(\tau \cdot \mathbf{D})_{\tau^{-1}(1)} =
    3/10 \neq -1/2 = \mathrm{GBT}_x(\mathbf{D})_1$.
- **Formalized statement**: Using the covariant pushforwards
  $(\tau \bullet x)_a = x_{\tau^{-1}(a)}$ (`pushEmbedding`) and
  $(\tau \bullet L)_{ab} = L_{\tau^{-1}(a)\tau^{-1}(b)}$ (`pushLaplacian`), Proposition 2 holds for
  every permutation $\tau \in \mathfrak{S}_A$:
  $\mathrm{GBT}_{f, \sigma, \tau \bullet x, \tau \bullet L}(\tau \cdot \mathbf{D})_{\tau(a)} =
  \mathrm{GBT}_{f, \sigma, x, L}(\mathbf{D})_a$ (`linearGBT_neutral` and
  `permScore_linearGBT_push_perm` in `Papers/arxiv_2506_08616/LinearGBT.lean`).

---

### 3. Orientation sign in the $\mathrm{update}(n, r)$ derivative prefactor of Lemma 1

- **Source location**: `heat.tex`, lines 46, 86–92, and 109 (`arXiv:2506.08616v3`,
  2025-10-23).
- **Note**: In Definition 6 (`heat.tex`, line 46), the smoothened loss for
  $o = \mathrm{update}(n, r)$ is defined directly on the stored $n$-th triple
  $\mathbf{D}_n = (a_n, b_n, r_n)$ by
  $\mathcal{L}_\lambda(\beta \mid \mathbf{D}, \mathrm{update}(n, r)) = \mathcal{L}(\beta \mid
  \mathbf{D}) - \lambda (r - r_n)\theta_{a_n b_n}(\beta)$, replacing $r_n$ by $r$. Lemma 1
  (`heat.tex`, lines 86–92) then states that if $\mathbf{D}_n \simeq (a, b, s)$,
  $$\frac{d\theta^*_{\lambda a}(\mathbf{D}, o)}{d\lambda}\bigg|_{\lambda = \mu}
    = (r - s)\, e_a^\top (I + X(L + H))^{-1} X e_{ab}.$$
  When $\mathbf{D}_n$ is stored in the same orientation $(a, b, s)$, updating $r_n = s$ to $r$
  yields $(a, b, r)$ and the prefactor is indeed $r - s$. When $\mathbf{D}_n$ is stored in the
  reversed equivalent orientation $(b, a, -s) \simeq (a, b, s)$, however, $\mathrm{update}(n, r)$
  replaces $r_n = -s$ by $r$ to produce $(b, a, r) \simeq (a, b, -r)$, so
  $-(r - r_n)\theta_{b a} = (-r - s)\theta_{a b}$ and the prefactor is $(-r - s) = (r_n - r)$
  rather than $r - s$. (Note that under `UpdateFavors`, the favoring condition in the reversed
  orientation is $r \le r_n = -s$, i.e., $-r - s \ge 0$, so the derivative remains nonnegative in
  both orientations and Theorem 3 is unaffected.)
- **Lean counterexample**:
  - `Papers.arxiv_2506_08616.not_literal_update_deriv_sign_fin2`
    (`Papers/arxiv_2506_08616/Monotonicity.lean`): on `Fin 2` with $x = I$, $L = 0$, $\sigma = 1$,
    Gaussian root law, and $\mathbf{D}_0 = [(1, 0, 0)]$, we have
    $\mathbf{D}_0[0] \simeq (0, 1, 0)$ ($a = 0, b = 1, s = 0$). Updating index $0$ to $r = 1$ gives
    $r - s = 1 > 0$, for which the literal $(r - s)$ formula is nonnegative everywhere on
    $[0, \infty)$, whereas $\theta^*_1(\mathbf{D}_0, o)_0 = -1/3 < 0 =
    \theta^*_0(\mathbf{D}_0, o)_0$, providing a counterexample to the literal $(r - s)$ derivative formula on
    $[0, \infty)$.
- **Formalized statement**: `hasDerivWithinAt_thetaStarOpSmooth_update` and
  `hasDerivWithinAt_thetaStarOpSmooth_update_apply` (`Papers/arxiv_2506_08616/Monotonicity.lean`)
  establish the exact formula $(r - r_n)\, e_a^\top (I + X(L + H))^{-1} X e_{a_n b_n}$ on all of
  $[0, \infty)$, with explicit orientation specializations
  `hasDerivWithinAt_thetaStarOpSmooth_update_same` (prefactor $r - s$ when $\mathbf{D}_n = (a,b,s)$)
  and `hasDerivWithinAt_thetaStarOpSmooth_update_rev` (prefactor $-r - s$ when
  $\mathbf{D}_n = (b, a, -s)$).

---

### 4. Cosine vs Euclidean angle inequality direction in Proposition 5 ($A = 2$)

- **Source location**: `app_A2D1.tex`, lines 44–56, Proposition 5 (`arXiv:2506.08616v3`, 2025-10-23).
- **Note**: Line 49 defines $\theta(x_a, x_b) = \frac{x_a^\top x_b}{\|x_a\|_2 \|x_b\|_2}$
  (the cosine of the Euclidean angle between $x_a$ and $x_b$), while line 47 writes the goodness
  condition for nonzero columns as
  $$\theta(x_a, x_b) \le \theta_0(\|x_a\|, \|x_b\|)
    = \arccos\!\left(\min\!\left(\frac{\|x_a\|}{\|x_b\|}, \frac{\|x_b\|}{\|x_a\|}\right)\right).$$
  The algebraic equivalence derived in the proof (lines 51–55),
  $x_a^\top x_b \le \min(\|x_a\|_2^2, \|x_b\|_2^2)$, divides by $\|x_a\|_2 \|x_b\|_2 > 0$ to give
  the cosine upper bound
  $$\frac{x_a^\top x_b}{\|x_a\|_2 \|x_b\|_2}
    \le \min\!\left(\frac{\|x_a\|_2}{\|x_b\|_2}, \frac{\|x_b\|_2}{\|x_a\|_2}\right).$$
  Applying $\arccos$ — which is strictly decreasing on $[-1, 1]$ — reverses the inequality for the
  Euclidean angle: $\mathrm{angle}(x_a, x_b) \ge \theta_0(\|x_a\|_2, \|x_b\|_2)$. Comparing the
  cosine directly to $\theta_0$ mixes a cosine with an angle in radians, while keeping $\le$ on the
  Euclidean angle reverses the cone of good pairs.
- **Lean counterexamples** (`Papers/arxiv_2506_08616/GoodEmbeddings.lean`):
  - `Papers.arxiv_2506_08616.counterexample_literal_angle_equal_cols`: for $x_0 = x_1 = (1, 0)$,
    $x$ is a good embedding, yet $\frac{\langle x_0, x_1 \rangle}{\|x_0\|\|x_1\|} = 1 > 0 =
    \theta_0(1, 1)$.
  - `Papers.arxiv_2506_08616.counterexample_literal_angle_collinear_unequal`: for distinct nonzero
    collinear columns $x_0 = (1, 0)$ and $x_1 = (2, 0)$, $x$ is not good, yet both
    $\frac{\langle x_0, x_1 \rangle}{\|x_0\|\|x_1\|} = 1 \le \frac{\pi}{3} = \theta_0(1, 2)$ and
    $\mathrm{angle}(x_0, x_1) = 0 \le \frac{\pi}{3} = \theta_0(1, 2)$ hold.
  - `Papers.arxiv_2506_08616.counterexample_euclidean_angle_le_orthogonal`: for orthogonal columns
    $x_0 = (1, 0)$ and $x_1 = (0, 2)$, $x$ is good, yet
    $\mathrm{angle}(x_0, x_1) = \frac{\pi}{2} > \frac{\pi}{3} = \theta_0(1, 2)$.
- **Amended formulations** (`Papers/arxiv_2506_08616/GoodEmbeddings.lean`):
  - Exact inner-product characterization (including zero columns): `isGoodEmbedding_fin2_iff`.
  - Cosine upper bound for nonzero columns: `isGoodEmbedding_fin2_iff_cosine_le`.
  - Euclidean angle lower bound $\theta_0(\|x_0\|, \|x_1\|) \le \mathrm{angle}(x_0, x_1)$ for
    nonzero columns: `isGoodEmbedding_fin2_iff_criticalGoodAngle_le_angle`.

---

### 5. Gram-matrix exponent ($\lambda$ vs $\lambda^2$) and unbound $\sigma$ in Proposition 9

- **Source location**: `app_XproofI.tex`, lines 5–12, 22–24, and 59–60, Proposition 9 (`arXiv:2506.08616v3`, 2025-10-23).
- **Note**: Proposition 9 defines the augmented embedding $x_\lambda = [I, x / \lambda]^\top$
  and states that $x_\lambda$ is $Y$-good whenever
  $\lambda > \frac{3\sqrt{A}\,\|x^\top x\|}{\mathrm{DiagDom}(\sigma^2 Y)}$. Two minor discrepancies
  occur between the statement and its proof:
  1. The Gram matrix of $x_\lambda = [I, x / \lambda]^\top$ is
     $x_\lambda^\top x_\lambda = I + x^\top x / \lambda^2$, whereas line 22 writes
     $M(I + X/\lambda, Y)$ (corresponding to $x_{\sqrt{\lambda}} = [I, x / \sqrt{\lambda}]^\top$)
     and solves a linear threshold in $\lambda$ on lines 59–60. When $\|x^\top x\|_F$ is small so
     that the threshold lies in $(0, 1)$, $\lambda^{-2} \gg \lambda^{-1}$ and the linear bound in
     $\lambda$ is insufficient for $[I, x / \lambda]^\top$.
  2. The statement writes $\mathrm{DiagDom}(\sigma^2 Y)$ with an unbound variable $\sigma$, whereas
     $Y$-goodness (`heat.tex`, Definition 7) depends only on $(x_\lambda, Y)$ and lines 59–60 of the
     proof derive the bound with $\mathrm{DiagDom}(Y)$.
- **Lean counterexample**:
  - `Papers.arxiv_2506_08616.counterexample_literal_asymptotic_delta`
    (`Papers/arxiv_2506_08616/GoodEmbeddings.lean`): on $A = 2$ (`Fin 2`), $D = 1$ (`Fin 1`),
    $x = [[1/100, 2/100]]$, $Y = S_{01}$, $\sigma = 1$ (so $\sigma^2 Y = Y$), and
    $\lambda = 1/125$, the literal condition
    $3\sqrt{2}\,\|x^\top x\|_F / \mathrm{DiagDom}(\sigma^2 Y) = \frac{9\sqrt{2}}{2000} <
    \frac{1}{125} = \lambda$ holds, yet $[I, x / \lambda]^\top$ fails to be $Y$-good because the
    $(0, 0)$ entry $182/73$ of $(I + G Y)^{-1} G$ is strictly smaller than its $(0, 1)$ entry
    $191/73$.
- **Amended formulations** (`Papers/arxiv_2506_08616/GoodEmbeddings.lean`):
  - Gram-level perturbation theorem for $I + \frac{1}{\lambda} X$:
    `isGoodGramFor_one_add_inv_smul_of_lt`.
  - Square-root-scaled embedding $[I, x / \sqrt{\lambda}]^\top$ under the linear threshold
    $\lambda > 3\sqrt{A}\,\|x^\top x\|_F / \mathrm{DiagDom}(Y)$:
    `isGoodFor_stackEmbeddings_one_inv_sqrt_smul`.
  - Unmodified embedding $[I, x / \lambda]^\top$ under the quadratic threshold
    $\lambda^2 > 3\sqrt{A}\,\|x^\top x\|_F / \mathrm{DiagDom}(Y)$ (and Frobenius norm corollary
    $\lambda > \sqrt{3\sqrt{A} / \mathrm{DiagDom}(Y)}\,\|x\|_F$):
    `isGoodFor_stackEmbeddings_one_inv_smul_of_lt_sq` and
    `isGoodFor_stackEmbeddings_one_inv_smul_of_norm_lt`.

## Source & Attribution

- **Title**: *Generalizing while preserving monotonicity in comparison-based preference learning models*
- **Author(s)**: Julien Fageot, Peva Blanchard, Gilles Bareilles, Lê-Nguyên Hoang
- **Copyright**: Copyright © 2025 Julien Fageot, Peva Blanchard, Gilles Bareilles, Lê-Nguyên Hoang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08616 (`arXiv:2506.08616v3`, 2025-10-23; arXiv `math.ST`, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, propositions, lemmas, theorems,
counterexamples, and appendix proofs of `arXiv:2506.08616v3` (Sections 1–4 and Appendices A–G) in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproven
assumptions or external axioms:

- **Comparison datasets, monotonicity, and neutrality** (`monotonicity.tex` §§2.1–2.3,
  `app_neutrality.tex`): symmetric comparison domains $\mathcal{R} \subseteq \mathbb{R}$,
  comparison triples $(a, b, r)$ with $a \neq b$ and orientation equivalence
  $(a, b, r) \simeq (b, a, -r)$, the four basic dataset operations ($\mathrm{exchange}$,
  $\mathrm{shuffle}$, $\mathrm{append}$, $\mathrm{update}$), the alternative-favoring dataset
  preorder $\preceq_a$, scoring-model monotonicity, neutrality under alternative relabelings, and
  single-alternative reduction (Remark 1).
- **Root laws and cumulant-generating functions** (`monotonicity.tex` §2.3, `heat.tex` §4.1,
  `experiments.tex` §5.2): symmetric probability measures on $\mathcal{R}$ with finite exponential
  moments of all real orders, smoothness and convexity of $\Phi_f(\theta) = \log \int e^{\theta r}
  \, df(r)$, first and second derivatives via exponentially tilted measures, the supremum bound
  $\Phi_f'(\theta) \le \max \mathcal{R}$ (proving the cited bound from Fageot et al., AAAI 2024,
  Theorem 1 directly under standard Lean axioms), and concrete Bernoulli, uniform, Gaussian, and
  Dirac root laws.
- **Laplacian, super-Laplacian, diffusion, and good embeddings** (`learning.tex` §3, `heat.tex`
  §§4.2–4.3, `app_prooflemmasuperlaplacian.tex`, `app_theoonehot.tex`): graph Laplacians, Dirichlet
  forms, super-Laplacians, nonnegativity and strict max-diagonal dominance of $\Delta^{-1}$ via the
  sub-stochastic walk factorization $\Delta = D(I - P)$, good embeddings
  ($e_a^\top (I + X Y)^{-1} X e_{ab} \ge 0$), diffusion embeddings
  ($(x^\top x + \lambda I)^{-1}$ super-Laplacian for all $\lambda > 0$), proof that every diffusion
  embedding is good (Proposition 3), and proof that one-hot encodings $x$ and residual one-hot
  encodings $[x^\top, s I]^\top$ are diffusion embeddings (Theorem 2, part 1).
- **Linear GBT optimization, implicit-function differential analysis, and main monotonicity
  theorems** (`introduction.tex` §1, `learning.tex` §3, `heat.tex` §4, `app_differential.tex`):
  global $(1/\sigma^2)$-strong convexity and unique minimizer $\beta^*(\mathbf{D})$ of the Linear
  GBT loss, covariant neutrality (Proposition 2), operation-indexed smoothened loss
  $\mathcal{L}_\lambda(\beta \mid \mathbf{D}, o)$, $C^\infty$ smoothness of
  $\lambda \mapsto \theta^*_\lambda(\mathbf{D}, o)$ over $[0, \infty)$ via the implicit function
  theorem, Woodbury chaining and exact derivative formulas for $\mathrm{update}$ and
  $\mathrm{append}$ (Lemma 1), monotonicity for good embeddings (Theorem 3), diffusion embeddings
  (Theorem 1), classical GBT (Proposition 1), and pure/residual one-hot encodings (Theorem 2), the
  introduction's 2D feature non-monotonicity counterexample, and concrete generalization witnesses
  on both $\mathcal{R} = [-1, 1]$ (`bernoulliIccRootLaw`) and $\mathcal{R} = \mathbb{R}$
  (`gaussianRootLaw`).
- **Low-dimensional characterizations, concatenation counterexamples, and identity augmentation**
  (`app_A2D1.tex`, `app_counterexamples.tex`, `app_XproofI.tex`): complete characterizations of
  good embeddings for $A = 2$ alternatives and $D = 1$ feature, explicit $A = 3$ good embeddings
  and $A = 5$ one-hot encodings whose row concatenations fail to be good, and quantitative
  $Y$-goodness bounds for identity-augmented embeddings $[I, x / \sqrt{\lambda}]^\top$ and
  $[I, x / \lambda]^\top$.

Section 5 (`experiments.tex`) consists of empirical Monte Carlo evaluations and plots; its
statistical root law (`uniformIccRootLaw`) and evaluated GBT models are formalized, while numerical
simulation scripts are outside formal theorem scope.

## Section-to-Module Mapping

| Source section / file | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2.1–2.2 (`monotonicity.tex`), App. A (`app_neutrality.tex`) | `Papers/arxiv_2506_08616/Dataset.lean` | `IsSymmetricAroundZero`, `CompSample`, `CompSampleEquiv`, `Dataset`, `exchangeSample`, `shuffleDataset`, `appendDataset`, `updateDataset`, `AppendInfinitelyFavors`, `UpdateFavors`, `BasicDatasetOp`, `FavorsPreorder`, `IsMonotoneModel`, `IsNeutralModel`, `isMonotoneModel_of_neutral_of_single` |
| §2.3 (`monotonicity.tex`), §4.1 (`heat.tex`), §5.2 (`experiments.tex`) | `Papers/arxiv_2506_08616/RootLaw.lean` | `cgfReal`, `RootLaw`, `RootLaw.phi`, `RootLaw.phiDeriv`, `RootLaw.phiSecondDeriv`, `RootLaw.sub_phiDeriv_nonneg_of_isGreatest`, `bernoulliRootLaw`, `bernoulliIccRootLaw`, `uniformIccRootLaw`, `gaussianRootLaw` |
| §3.2–3.3 (`learning.tex`), §§4.2–4.3 (`heat.tex`), App. F (`app_prooflemmasuperlaplacian.tex`), App. G (`app_theoonehot.tex`) | `Papers/arxiv_2506_08616/Laplacian.lean` | `IsLaplacian`, `edgeLaplacian`, `IsSuperLaplacian`, `IsMaxDiagDominant`, `IsSuperLaplacian.inv_nonneg`, `IsSuperLaplacian.inv_strictlyMaxDiagDominant`, `diagDom`, `IsGoodFor`, `IsGoodEmbedding`, `IsDiffusionEmbedding`, `IsDiffusionEmbedding.isGoodEmbedding`, `oneHotMatrix`, `IsOneHotEncoding`, `appendScaledIdentity`, `isDiffusionEmbedding_appendScaledIdentity_of_isOneHotEncoding` |
| App. C (`app_A2D1.tex`), App. D (`app_counterexamples.tex`), App. E (`app_XproofI.tex`) | `Papers/arxiv_2506_08616/GoodEmbeddings.lean` | `isGoodGram_twoByTwoSymm_iff`, `isGoodEmbedding_fin2_iff`, `isGoodEmbedding_fin2_iff_cosine_le`, `isGoodEmbedding_fin2_iff_criticalGoodAngle_le_angle`, `isGoodEmbedding_dim_one_iff`, `isGoodEmbedding_dim_one_fin_iff_blockPerm`, `exists_goodEmbeddings_stack_not_good`, `exists_oneHotEncodings_stack_not_good`, `isGoodFor_stackEmbeddings_one_inv_sqrt_smul`, `isGoodFor_stackEmbeddings_one_inv_smul_of_lt_sq` |
| §2.3 (`monotonicity.tex`), §3.1 (`learning.tex`), App. A (`app_neutrality.tex`) | `Papers/arxiv_2506_08616/LinearGBT.lean` | `linearScore`, `gbtRegularizer`, `gbtLoss`, `strongConvexOn_univ_gbtLoss`, `existsUnique_isMinOn_gbtLoss`, `betaStar`, `linearGBT`, `classicalGBT`, `classicalGBT_eq_zero_of_uncompared`, `linearGBT_neutral`, `isNeutralModel_classicalGBT` |
| §4.1 (`heat.tex`), App. B (`app_differential.tex`) | `Papers/arxiv_2506_08616/Smoothing.lean` | `gbtLoss_exchangeSample`, `gbtLoss_shuffleDataset`, `gbtLoss_appendDataset`, `gbtLoss_updateDataset`, `smoothenedOpLoss`, `strongConvexOn_univ_smoothenedOpLoss`, `existsUnique_isMinOn_smoothenedOpLoss`, `betaStarOpSmooth`, `thetaStarOpSmooth`, `empiricalHessian`, `isLaplacian_empiricalHessian`, `woodbury_chaining` |
| §1 (`introduction.tex`), §2.3 (`monotonicity.tex`), §§3.2–3.3 (`learning.tex`), §§4.1–4.2 (`heat.tex`), App. B (`app_differential.tex`), App. G (`app_theoonehot.tex`) | `Papers/arxiv_2506_08616/Monotonicity.lean` | `contDiffOn_thetaStarOpSmooth`, `hasDerivWithinAt_thetaStarOpSmooth_update`, `hasDerivWithinAt_thetaStarOpSmooth_append`, `linearGBT_monotone_of_isGoodEmbedding`, `linearGBT_monotone_of_isDiffusionEmbedding`, `classicalGBT_monotone`, `linearGBT_monotone_of_isOneHotEncoding_appendScaledIdentity`, `linearGBT_monotone_of_isOneHotEncoding`, `not_isMonotoneModel_introExample`, `exists_intended_domain_icc_witness` |

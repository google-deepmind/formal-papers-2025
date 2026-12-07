# Lean 4 Formalization of `arXiv:2507.11879v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Jie Ding, Xiang Wei, and Shuai Ma, *Asymptotic Critical Radii in Random
Geometric Graphs over Higher-dimensional Regions* (`arXiv:2507.11879v1`,
`RGGHD.tex`).

## Scope & Summary

All definitions in Sections 1–5 are formalized on canonical Euclidean, measure-theoretic,
graph-theoretic, and point-process carriers, together with full proofs of the paper's sound
geometric, analytic, and graph-theoretic results:

- **Lemma 1** (`lemma:a(t)`, `RGGHD.tex:316-322`) and its Cavalieri geometric volume identity
  Eq. (12) (`RGGHD.tex:297-306`), plus the $d = 2$ and $d = 3$ constant specializations
  (`RGGHD.tex:219, 508-520`);
- **Lemma 3** (`lem:shadow-low-bound`, `RGGHD.tex:701-727`) and its Cavalieri geometric volume
  bridge (`RGGHD.tex:710`);
- **Claim 1** (`pro:Omega(0)`, `RGGHD.tex:546-548`) for the interior margin region $\Omega(0)$;
- **Assumption I** (`RGGHD.tex:165-166, 189-190, 793-798`): equivalence with the literal
  `liminf`/`sInf` formulation, proof that convex bodies with nonempty interior satisfy Assumption I,
  and an explicit compact unit-volume cusp region in $\mathbb{R}^3$ violating Assumption I;
- **Critical radii & graph properties** (`RGGHD.tex:117-126`): monotonicity,
  $\rho(\chi_n; \delta \ge m) \le \rho(\chi_n; \kappa \ge m)$, threshold equivalences,
  measurability, and isolated-vertex obstructions.

However, the paper's main higher-dimensional asymptotic claims (**Theorem 2**, **Theorem 3**,
**Proposition 1**, **Proposition 2**, **Proposition 4**, **Proposition 6**, and the **Section 3.3
squeezing inequality**) are **mathematically false** under all standing and local hypotheses for
every $d \ge 3$, $k \ge 0$, and $c > 0$ (and even on the canonical unit hypercube $[0, 1]^d$ for
every $d \ge 4$). All proofs and formal disproofs in this directory rely strictly on **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
megatheorems.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv-2507.11879.lean` | Umbrella re-exporting all modules below |
| `Papers/arxiv-2507.11879/Defs.lean` | Euclidean ball volume $V_d(r)$, Hausdorff boundary area, Assumption I, scaling equations (2)–(3) and (5)–(6), critical radius sequences, uniform point process $\chi_n$, $\rho(\chi_n; \delta \ge k)$, $\rho(\chi_n; \kappa \ge k)$, and $\psi^k_{n,r}(x)$ |
| `Papers/arxiv-2507.11879/ShadowVolumeBound.lean` | Analytic proof of Lemma 3 (`lem:shadow-low-bound`, `RGGHD.tex:701-727`) |
| `Papers/arxiv-2507.11879/SphericalSegmentAsymptotics.lean` | Lemma 1 setup, Euler beta/gamma half-ball identity, curvature ratio bound, leading-term limit, $d = 2$ specialization |
| `Papers/arxiv-2507.11879/SphericalSegmentIntegral.lean` | Full integration-by-parts proof of Lemma 1 (`lemma:a(t)`, `RGGHD.tex:316-322`) |
| `Papers/arxiv-2507.11879/CavalieriVolumes.lean` | Cavalieri Lebesgue-volume identities for Eq. (12) (`majorSphericalSegment`) and Lemma 3 (`semiBall`) |
| `Papers/arxiv-2507.11879/RegionProperties.lean` | Literal `liminf` Assumption I equivalence, convex Assumption I, cusp counterexample, Claim 1 (`pro:Omega(0)`), critical-radius equivalences, measurability, and isolated-vertex obstructions |
| `Papers/arxiv-2507.11879/CounterexampleGeometry.lean` | `prismRegion d` ($d \ge 3$) and `unitCubeRegion d` ($d \ge 4$), all regularity/Assumption I proofs, and the 12-isometry and 4-isometry edge ball-volume upper bounds |
| `Papers/arxiv-2507.11879/CounterexamplePacking.lean` | Edge tubes (`prismEdgeTube`, `cubeEdgeTube`), disjoint box packings (`prismPackBox`/`prismPackNbhd`, `cubePackBox`/`cubePackNbhd`), and Theorem 3 non-vacuity witnesses |
| `Papers/arxiv-2507.11879/RefutationIntegral.lean` | Edge-tube divergence to $+\infty$ and disproofs of Proposition 1, Eq. (4) of Theorem 2, Eq. (7) of Theorem 3, and the Section 3.3 squeezing inequality |
| `Papers/arxiv-2507.11879/RefutationProbabilistic.lean` | Second-moment packing bound, Poisson process $\mathcal{P}_n$ disjoint packing, and disproofs of Propositions 2, 4, 6 and Theorems 2–3 |

## Source & Attribution

- **Title**: *Asymptotic Critical Radii in Random Geometric Graphs over Higher-dimensional Regions*
- **Author(s)**: Jie Ding, Xiang Wei, Shuai Ma
- **Copyright**: Copyright © 2025 Jie Ding, Xiang Wei, Shuai Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11879 (`arXiv:2507.11879v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Jie Ding, Xiang Wei, and Shuai Ma, *Asymptotic Critical Radii in Random Geometric Graphs
over Higher-dimensional Regions*, `arXiv:2507.11879v1` (`RGGHD.tex`).

All standing and local hypotheses of the paper are well-posed on canonical Euclidean and
probabilistic carriers, and the paper's standalone geometric and analytic lemmas (Lemma 1,
Lemma 3, Claim 1, and the Assumption I characterization) are valid. However, the paper's main
higher-dimensional integral and probabilistic limit claims (Theorem 2, Theorem 3, Proposition 1,
Proposition 2, Proposition 4, and Proposition 6) do not hold as stated for any dimension
$d \ge 3$, degree parameter $k \ge 0$, or constant $c > 0$.

---

### 1. Counterexample Regions Satisfying All Standing and Local Hypotheses

Every hypothesis of Theorem 3 (`RGGHD.tex:198-209`, and of Theorem 2 at $d = 3$, `RGGHD.tex:168-179`)
— compactness, unit $d$-dimensional Lebesgue volume, positive finite $(d-1)$-dimensional Hausdorff
boundary area, convexity, simple connectivity, Assumption I
($\liminf_{r \to 0^+} \inf_{x \in \Omega} |B(x,r) \cap \Omega| / |B(x,r)| > 0$), and the scaling
equation Eq. (6) (and Eq. (3) at $d = 3$) — is jointly inhabited (formally verified in
`Papers.arxiv_2507_11879.exists_theorem3_hypotheses_inhabited` and
`Papers.arxiv_2507_11879.exists_theorem3_hypotheses_inhabited_unitCube`) by:

1. **Sharp right-triangular prism (`prismRegion d`, all $d \ge 3$)**:
   $$\Omega_{\mathrm{prism}}(d) = \left\{x \in \mathbb{R}^d : 0 \le x_0 \le 4,\; 0 \le x_1 \le \frac{x_0}{8},\; 0 \le x_i \le 1 \text{ for } i \ge 2\right\}.$$
   Along the $(d-2)$-dimensional sharp edge $\{x_0 = x_1 = 0\}$, twelve disjoint isometric images
   of the open wedge $\{y_0 > 0,\, 0 < y_1 < y_0 / 4\}$ fit inside $B(x', R)$, giving
   $|B(x', R) \cap \Omega_{\mathrm{prism}}(d)| \le V_d(R) / 12$
   (`Papers.arxiv_2507_11879.volume_real_ball_inter_prismRegion_le`).
2. **Canonical unit hypercube (`unitCubeRegion d`, all $d \ge 4$)**:
   $$\Omega_{\mathrm{cube}}(d) = [0, 1]^d.$$
   Along the $(d-2)$-dimensional edge $\{x_0 = x_1 = 0\}$, four sign-flip isometries give
   $|B(x', R) \cap [0, 1]^d| \le V_d(R) / 4$
   (`Papers.arxiv_2507_11879.volume_real_ball_inter_unitCubeRegion_le`).

At the paper's critical radius $r_n$ (`RGGHD.tex:204`), $n V_d(r_n) \sim \frac{2(d-1)}{d} \log n$.
Near a $(d-2)$-dimensional edge where $|B(x, r_n) \cap \Omega| \le \frac{1}{K}(1 + O(\varepsilon)) V_d(r_n)$
($K = 12$ for $\Omega_{\mathrm{prism}}(d)$, $K = 4$ for $[0,1]^d$), the edge tube of width
$\varepsilon r_n$ has volume $\Theta(r_n^2) = \Theta((\log n / n)^{2/d})$, so its contribution to
the expected degree-$k$ count scales as
$$n \cdot \Theta(r_n^2) \cdot \exp\!\left(-n \frac{1 + O(\varepsilon)}{K} V_d(r_n)\right)
  = n^{\,1 - \frac{2}{d} - \frac{2(d-1)}{K d} - O(\varepsilon) + o(1)}.$$
- For $\Omega_{\mathrm{prism}}(d)$ ($K = 12$), the exponent is
  $1 - \frac{2}{d} - \frac{d-1}{6d} = \frac{5d - 11}{6d} > 0$ for all $d \ge 3$ (at $d = 3$: $2/9$).
- For $[0, 1]^d$ ($K = 4$), the exponent is
  $1 - \frac{2}{d} - \frac{d-1}{2d} = \frac{d - 3}{2d} > 0$ for all $d \ge 4$ (at $d = 4$: $1/8$).

In dimension $d = 2$ (Theorem 1), corners are $0$-dimensional so $n \cdot \Theta(r_n^2) = \Theta(\log n)$
is killed by $e^{-\alpha \log n}$ for any $\alpha > 0$. In dimensions $d \ge 3$, codimension-2
edges have positive dimension $d - 2 \ge 1$ and dominate the $(d-1)$-dimensional face integral
whenever the dihedral angle is sufficiently small (and even at right angles $\pi/2$ for $d \ge 4$).

---

### 2. Formally Refuted Compiled Claims

1. **Proposition 1 (`pro:Explicit-Form`, `RGGHD.tex:246-254`) and Eq. (7) of Theorem 3 (`thm:Main3D`, `RGGHD.tex:198-213`)**:
   The integral $n \int_\Omega \psi^k_{n,r_n}(x)\,\mathrm{d}x$ diverges to $+\infty$ rather than
   converging to $e^{-c}$ on $\Omega_{\mathrm{prism}}(d)$ for every $d \ge 3$, $k \ge 0$, $c \in \mathbb{R}$
   (and on $[0,1]^d$ for every $d \ge 4$).
   - Formal disproofs:
     - `Papers.arxiv_2507_11879.tendsto_mul_integral_psiNodeDegree_prismRegion_atTop`
     - `Papers.arxiv_2507_11879.tendsto_mul_integral_psiNodeDegree_unitCubeRegion_atTop`
     - `Papers.arxiv_2507_11879.refute_proposition_explicit_form`
     - `Papers.arxiv_2507_11879.refute_proposition_explicit_form_literal`
     - `Papers.arxiv_2507_11879.refute_proposition_explicit_form_unitCube`

2. **Theorem 2 (`thm:old-3`, `RGGHD.tex:168-187`)**:
   In dimension $d = 3$, Eq. (4) diverges to $+\infty$ on $\Omega_{\mathrm{prism}}(3)$ and both
   $\Pr\{\rho(\chi_n; \delta \ge k+1) \le r_n\}$ and
   $\Pr\{\rho(\chi_n; \kappa \ge k+1) \le r_n\}$ converge to $0$ rather than $\exp(-e^{-c})$.
   - Formal disproofs:
     - `Papers.arxiv_2507_11879.refute_theorem2_eq4`
     - `Papers.arxiv_2507_11879.refute_theorem2`

3. **Theorem 3 (`thm:Main3D`, `RGGHD.tex:198-217`) and Proposition 2 (`pro:conclusion-1`, `RGGHD.tex:260-264`)**:
   By a second-moment packing argument along the $(d-2)$-dimensional edge, an isolated vertex
   appears with probability tending to $1$, so both
   $\Pr\{\rho(\chi_n; \delta \ge k+1) \le r_n\}$ and
   $\Pr\{\rho(\chi_n; \kappa \ge k+1) \le r_n\}$ converge to $0$ rather than $\exp(-e^{-c})$ on
   $\Omega_{\mathrm{prism}}(d)$ for all $d \ge 3$ and on $[0, 1]^d$ for all $d \ge 4$.
   - Formal disproofs:
     - `Papers.arxiv_2507_11879.tendsto_prob_minDegreeCriticalRadius_le_prismRegion_zero`
     - `Papers.arxiv_2507_11879.tendsto_prob_vertexConnectivityCriticalRadius_le_prismRegion_zero`
     - `Papers.arxiv_2507_11879.tendsto_prob_minDegreeCriticalRadius_le_unitCubeRegion_zero`
     - `Papers.arxiv_2507_11879.tendsto_prob_vertexConnectivityCriticalRadius_le_unitCubeRegion_zero`
     - `Papers.arxiv_2507_11879.refute_proposition_conclusion_1`
     - `Papers.arxiv_2507_11879.refute_theorem3`
     - `Papers.arxiv_2507_11879.refute_theorem3_unitCube`

4. **Proposition 4 (`pro:Poisson-Version`, `RGGHD.tex:681-687`)**:
   For the homogeneous Poisson point process $\mathcal{P}_n$ of intensity $n$ on
   $\Omega_{\mathrm{prism}}(d)$ ($d \ge 3$) or $[0, 1]^d$ ($d \ge 4$), disjointness of the
   packing neighborhoods yields $\Pr\{\rho(\mathcal{P}_n; \delta \ge k+1) \le r_n\} \to 0$
   rather than $\exp(-e^{-c})$.
   - Formal disproofs:
     - `Papers.arxiv_2507_11879.tendsto_prob_poisson_minDegree_prismRegion_zero`
     - `Papers.arxiv_2507_11879.tendsto_prob_poisson_minDegree_unitCubeRegion_zero`
     - `Papers.arxiv_2507_11879.refute_proposition_poisson_version`

5. **Proposition 6 (`proposition-appendix-1`, `RGGHD.tex:750-755`)**:
   Applied to Assumption-I regions at the radius $r_n$ of Theorem 3, the small-cluster event
   $E_n(K)$ satisfies $\Pr\{E_n(K)\} \to 1$ (by the $s = 2$ second-moment edge packing, producing
   an isolated pair of diameter $\le K r_n$ with zero neighbors outside the pair) rather than
   $\Pr\{E_n(K)\} \to 0$, for every $d \ge 3$, $k \ge 0$, $c \in \mathbb{R}$, and $K > 0$.
   - Formal disproofs:
     - `Papers.arxiv_2507_11879.tendsto_prob_eventEn_prismRegion_one`
     - `Papers.arxiv_2507_11879.refute_proposition_appendix_1`

Downstream results not formalized (depend on the claims above or omit definitions in `RGGHD.tex`):
Proposition 3 (`pro:conclusion-2`, `RGGHD.tex:270-276`, whose Section 5 proof relies on
Proposition 2 and Proposition 6); Proposition 5 (`proposition1`, `RGGHD.tex:692-697`, an auxiliary
step for Proposition 4); the $C^2$-boundary proof-sketch Claims 2–4 (`pro:Omega(2)`,
`pro:Omega(1,2)`, `pro:Omega(1,1)`, `RGGHD.tex:552-572`, whose curvature constant $G(\Omega)$ and
coordinate function $t(x)$ are not defined in `RGGHD.tex` and which serve only as a step toward
Proposition 1); and cited external background statements from prior literature (Theorem 1
`thm:combined-Main`, Lemma 2 `lem:Poisson-approximation`, Proposition 7 `proposition-appendix-2`,
and Lemmas 4–6 from Penrose).

---

### 3. Root Cause in the Proof of Proposition 1 (Section 3.3, `RGGHD.tex:578-606`)

The proof of Proposition 1 for general (non-$C^2$) regions in Section 3.3 (`RGGHD.tex:583-606`)
approximates $\Omega$ by smooth regions $\Omega_{\epsilon^-} \subset \Omega \subset \Omega_{\epsilon^+}$
and asserts the squeezing inequality (`RGGHD.tex:600-602`):
$$n \int_{\Omega_{\epsilon^-}} \psi^k_{n,r}(x)\,\mathrm{d}x
  \le n \int_{\Omega} \psi^k_{n,r}(x)\,\mathrm{d}x
  \le n \int_{\Omega_{\epsilon^-}} \psi^k_{n,r}(x)\,\mathrm{d}x$$
(where the right-hand limit of integration is also a typo for $\Omega_{\epsilon^+}$). Even with
$\Omega_{\epsilon^+}$ on the right-hand side, this monotonicity inequality is false:
- The integrand $\psi^k_{n,r}(x) = \frac{(n |B(x,r) \cap \Omega|)^k}{k!} e^{-n |B(x,r) \cap \Omega|}$
  depends on the region $\Omega$ itself, and $t \mapsto t^k e^{-t}$ is strictly *decreasing* for
  $t > k$. Enlarging $\Omega$ increases $|B(x,r) \cap \Omega|$ and therefore *decreases*
  $\psi^k_{n,r}(x)$. Formally refuted on nested smooth concentric closed balls
  $B(0, 1) \subset B(0, 2)$ in `Papers.arxiv_2507_11879.refute_sec33_squeezing_inequality`.
- Moreover, smooth rounding of a sharp edge at scale $\epsilon > 0$ only affects radii
  $r_n \ll \epsilon$, so $\lim_{\epsilon \to 0} \lim_{n \to \infty}$ (which sees only the smooth
  rounded boundary) does not agree with $\lim_{n \to \infty}$ for the unrounded region $\Omega$
  (where $r_n \to 0$ probes the true sharp edge).

---

### 4. Minor Typographical Errors Noted in `RGGHD.tex`

- `RGGHD.tex:601`: The upper bound integral writes $\Omega_{\epsilon^-}$ instead of
  $\Omega_{\epsilon^+}$.
- `RGGHD.tex:692-695` (Proposition 5, `proposition1`): The Poisson mean
  $n v_{y \setminus x} = n|B(y,r)\cap\Omega| - |B(x,r)\cap B(y,r)\cap\Omega|$ omits a factor of
  $n$ on the second term, and the prefactor $\frac{1}{n \pi r^3}$ is left over from dimension
  $d = 3$.
- `RGGHD.tex:400` (proof of Lemma 1): The denominator writes $E n^{1 - 1/d}$ instead of
  $E n^{1/d - 1}$ (corrected in the subsequent display at `RGGHD.tex:410`).

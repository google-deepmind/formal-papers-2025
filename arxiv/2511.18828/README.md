# Optimal Density Estimation under Wasserstein Contamination (`arXiv:2511.18828v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical statistics results in Edgar Dobriban, *Solving a Research Problem in Mathematical Statistics with AI Assistance* (`arXiv:2511.18828v3`). All theorems in this formalization—including the general `(q, r)` upper bounds for `r > 1` (via `PaperLib.MeasureTheory.gangboMcCann_powerCost_displacement_density_le` in `PaperLib.MeasureTheory.OptimalTransport.PowerCostDisplacement`), the `(q, r) = (2, 2)`, `r = 1`, and uncontaminated (`ε = 0`) specializations, all minimax lower bounds, and all dynamic Benamou–Brenier lemmas—are proved unconditionally strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Solving a Research Problem in Mathematical Statistics with AI Assistance*
- **Author(s)**: Edgar Dobriban
- **Copyright**: Copyright © 2025 Edgar Dobriban (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.18828v3 (`arXiv:2511.18828v3`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Prefactor in the 1D dynamic $W_2$ transcript extract (`GPT.tex:472, 474, 493`, `arXiv:2511.18828v3`, Lemma 3.1):**
   - In the boxed transcript extract *Refined local $W_2$ bound via the dynamic formulation* (`GPT.tex:469-496`), the upper bound on $W_2^2(q \pm g, q)$ is printed with prefactor $2 c_I$,
     $$W_2^2(q + g, q) \le 2 c_I \int_{\mathbb{R}} G(x)^2\,dx,$$
     whereas $\rho_t(x) = q(x) + t g(x) \ge c_I / 2$ on $I$ yields $1 / \rho_t(x) \le 2 / c_I$, giving the sharp dynamic action bound
     $$\int_0^1 \int_{\mathbb{R}} |v_t(x)|^2 \rho_t(x)\,dx\,dt = \int_0^1 \int_I \frac{G(x)^2}{\rho_t(x)}\,dx\,dt \le \frac{2}{c_I} \int_{\mathbb{R}} G(x)^2\,dx.$$
     For $c_I < 1$ (e.g., on any wide interval $[-M, M]$ where $c_I \le 1 / (2M)$), $2 c_I < 2 / c_I$, and the printed $2 c_I$ bound fails. Notably, the general multivariate statement in Lemma 3.2 (`GPT.tex:519`) already gives the accurate factor $\frac{2^{r-1}}{c_I^{r-1}}$, which specializes at $r = 2$ to $2 / c_I$.
   - **Disproof and repaired theorem:**
     - `Papers.arxiv_2511_18828.not_oneDim_two_mul_cI_bound`, `Papers.arxiv_2511_18828.not_oneDim_two_mul_cI_bound_Iic`, `Papers.arxiv_2511_18828.not_forall_oneDim_two_mul_cI_bound_Iic`, `Papers.arxiv_2511_18828.not_oneDim_two_mul_cI_bound_smooth`, and `Papers.arxiv_2511_18828.not_forall_oneDim_two_mul_cI_bound_smooth` (`Papers/arxiv_2511_18828/ErrataCounterexample.lean`, proved under standard Lean axioms only) exhibit both piecewise and $C^\infty$ smooth compactly supported counterexamples satisfying every assumption of `GPT.tex:470-471`, yet violating the printed $2 c_I$ bound.
     - `Papers.arxiv_2511_18828.local_wassersteinTwo_sq_le_oneDim` (`Papers/arxiv_2511_18828/DynamicWasserstein.lean`) proves the repaired sharp bound with prefactor $2 / c_I$, matching Lemma 3.2, and `Papers.arxiv_2511_18828.counterexample_satisfies_repaired_bound` verifies it on $(q, g)$.

2. **Contaminated density regularity (`GPT.tex:211`, Footnote 4, and `GPT.tex:234-247`, `arXiv:2511.18828v3`):**
   - `GPT.tex:211` notes that the perturbed densities $\tilde{f}$ are also smooth with potentially different Hölder parameters $(s', L')$, stating in Footnote 4 that the convergence rate in $(n, \varepsilon)$ does not depend on $(s', L')$. When $s' > s$, however, any sufficiently close perturbation $\tilde{f} \in H(s', L')$ constrains $f(x_0)$ locally (via smoothing at scale $\delta = n^{-1}$ and Kantorovich–Rubinstein control when $\varepsilon \le n^{-3}$, or $f = \tilde{f}$ when $\varepsilon = 0$), allowing an order-$1$ kernel estimator at bandwidth $n^{-1/5}$ to achieve MSE $O(n^{-4/5}) = o(n^{-2/3})$ for $(p, s, L, s', L', q, r) = (1, 1, 1, 2, 1, 2, 2)$, strictly faster than the $s = 1$ lower bound $\max\{n^{-2/3}, \varepsilon^{4/5}\}$.
   - **Disproof and repaired theorem (`Papers/arxiv_2511_18828/ErrataCounterexample.lean`, standard Lean axioms only):**
     - `Papers.arxiv_2511_18828.exists_isHolderWassersteinContaminated_one_two` witnesses non-emptiness of the $(1, 1, 2, 1, 2, 2, \varepsilon)$ class for all $\varepsilon \ge 0$; `Papers.arxiv_2511_18828.holderMinimaxRisk_one_two_le` proves `holderMinimaxRisk ≤ C * n ^ (-4 / 5)` for $0 \le \varepsilon \le n^{-3}$; and `Papers.arxiv_2511_18828.not_holderMinimaxRisk_lower_bound_of_lt_zero` ($\varepsilon = 0$) and `Papers.arxiv_2511_18828.not_holderMinimaxRisk_lower_bound_of_lt` ($\varepsilon \in (0, 1]$) refute any `c * minimaxRate` lower bound when $s' > s$ without $s' \le s$.
     - **Formalized scope and sharp repair:** Any $(s', L')$-Hölder smooth probability density is uniformly bounded above by `holderDensityBound p s' L'` (`Papers.arxiv_2511_18828.isHolderSmooth_density_le_holderDensityBound` in `OrderKernels.lean`). We formalize both:
       - `IsWassersteinContaminated s L M q r ε` / `minimaxRisk`, which imposes the uniform density envelope `∀ x, fTilde x ≤ M` (for every $M > 0$) and proves matching upper and lower bounds for all bounded perturbations; and
       - `IsHolderWassersteinContaminated s L s' L' q r ε` / `holderMinimaxRisk`, which directly requires `IsHolderSmooth s' L' fTilde` and proves the upper bounds for all $s' > 0, L' > 0$ (`Papers.arxiv_2511_18828.pointwise_density_estimation_holder_*`) and the sharp repaired lower bounds under $0 < s' \le s, L' > 0$ (`Papers.arxiv_2511_18828.holderMinimaxRisk_lower_bound`, `Papers.arxiv_2511_18828.holder_stat_eminimaxRisk_lower_bound`).

## Scope & Mathematical Summary

The paper establishes the minimax optimal convergence rate for pointwise estimation of an $s$-Hölder smooth probability density $f$ on $\mathbb{R}^p$ ($s > 0$, Hölder constant $L > 0$) from $n \ge 1$ i.i.d. observations drawn from a perturbed density $\tilde{f}$ satisfying $W_{q,r}(f, \tilde{f}) \le \varepsilon$ ($q \in [1, \infty]$, $r \in [1, \infty)$, $\varepsilon \in (0, 1]$):

$$\mathcal{M}(\varepsilon, s, p, q, r) \asymp \max\left\{n^{-\frac{2s}{2s+p}},\ \varepsilon^{\frac{2s}{s + 1 + p/r}}\right\},$$

achieved by kernel density estimation with bandwidth $h^\star \asymp \max\big\{n^{-\frac{1}{2s+p}}, \varepsilon^{\frac{1}{s + 1 + p/r}}\big\}$.

### What is Formalized

1. **Dynamic Benamou–Brenier local transport bounds (`DynamicWasserstein.lean`, standard Lean axioms):**
   - Unconditional proof of Lemma 3.2 (`GPT.tex:509-542`): for any probability density $\mathcal{G}$ bounded below by $c_I > 0$ on a bounded coordinate box $I = \prod_{j=1}^p [a_j, b_j] \subset \mathbb{R}^p$ and any zero-mean perturbation $g = \nabla \cdot U$ supported in $I$ with $\|g\|_\infty \le c_I / 2$,
     $$W_{q,r}^r(\mathcal{G} \pm g, \mathcal{G}) \le \frac{2^{r-1}}{c_I^{r-1}} \int_{\mathbb{R}^p} \|U(x)\|_q^r\,dx.$$
   - Repaired 1D specialization, Lemma 3.1 (`GPT.tex:469-496`), with sharp constant $2 / c_I$, plus the `2 c_I` counterexamples in `ErrataCounterexample.lean`.
2. **Contamination bias interpolation & displacement density control (`ContaminationBias.lean` & `PaperLib.MeasureTheory.OptimalTransport.PowerCostDisplacement`):**
   - Pointwise derivative identity (`GPT.tex:377-380`), integrated FTC identity (`GPT.tex:418-424`), $W_2$ Cauchy–Schwarz bound (`GPT.tex:393-402`), multivariate $\ell_q / L^r$ Hölder contamination bias bound (`GPT.tex:433-439`), and unconditional $r = 1$ Kantorovich–Rubinstein bias bound (`GPT.tex:407`) under standard Lean axioms.
   - Unconditional $(q, r) = (2, 2)$ Brenier displacement interpolation density bound $\rho_t \le \max\{\|f\|_\infty, \|\tilde{f}\|_\infty\}$ under standard Lean axioms via Monge–Ampère and Minkowski's determinant inequality (`quadratic_powerCost_displacement_density_le` and `exists_brenier_transport_bounded_interp_density`).
   - General $(q, r)$ power-cost displacement interpolation density bound (`gangboMcCann_powerCost_displacement_density_le` in `PaperLib.MeasureTheory.OptimalTransport.PowerCostDisplacement`, proved unconditionally under standard Lean axioms via smooth approximation and exhaustion in `PowerCostApproximation.lean`, accompanied by positive translation witness and $r = 1/2$ negative sharpness witness) combined with the norm-equivalence reduction $W_{2,r} \le \sqrt{p}\,W_{q,r}$ (`exists_powerCost_transport_bounded_interp_density`).
3. **Order-$l$ kernels, Hölder sup-norm bounds, and KDE upper bounds (`OrderKernels.lean` & `UpperBound.lean`):**
   - Existence of $C^\infty$ compactly supported kernels of arbitrary order $l = \lceil s \rceil - 1$ (`exists_isOrderKernel`), uniform sup-norm bound `isHolderSmooth_density_le_holderDensityBound` (`holderDensityBound p s L`), and finiteness `eminimaxRisk_ne_top`.
   - KDE variance bound $O((n h^p)^{-1})$, $s$-Hölder Taylor smoothness bias bound $O(L h^s)$, and unconditional minimax risk upper bounds for `(q, r) = (2, 2)`, `r = 1`, `ε = 0`, and general `(q, r)` at bandwidth $h^\star$.
4. **Two-hypothesis minimax lower bounds & main theorems (`SmoothPerturbations.lean`, `LowerBound.lean`, `MainTheorem.lean`):**
   - Unconditional minimax lower bound $\Omega(\max\{n^{-2s/(2s+p)}, \varepsilon^{2s/(s+1+p/r)}\})$ over all measurable estimators `{g // Measurable g}` for all $p \ge 1$, $n \ge 1$, $s > 0$, $L > 0$, $q \in [1, \infty]$, $r \in [1, \infty)$, and $\varepsilon \in (0, 1]$.
   - Two-sided minimax optimal rate theorems `pointwise_density_estimation_euclidean_quadratic`, `pointwise_density_estimation_wassersteinOne`, `pointwise_density_estimation_classical`, and `pointwise_density_estimation_general_lp` (all proved strictly under standard Lean axioms), together with `joint_nonvacuity_witness`.

## Module Map

| Module | Source Reference | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2511_18828/Defs.lean` | `GPT.tex:80-260` | `LpVec`, `IsHolderSmooth`, `IsProbDensity`, `IsWassersteinContaminated`, `eminimaxRisk`, `minimaxRisk`, `optimalBandwidth`, `minimaxRate` |
| `Papers/arxiv_2511_18828/DynamicWasserstein.lean` | `GPT.tex:469-542` (Lemmas 3.1–3.2) | Benamou–Brenier dynamic local $W_{q,r}$ and 1D $W_2$ perturbation bounds |
| `Papers/arxiv_2511_18828/ContaminationBias.lean` | `GPT.tex:371-441` | Line-interpolation derivative, Cauchy–Schwarz / Kantorovich–Rubinstein / Hölder contamination bias bounds, and displacement density bounds |
| `Papers/arxiv_2511_18828/OrderKernels.lean` | `GPT.tex:181-224` | `kdeEstimator`, `IsOrderKernel`, `exists_isOrderKernel`, `holderDensityBound`, `eminimaxRisk_ne_top` |
| `Papers/arxiv_2511_18828/UpperBound.lean` | `GPT.tex:213-260, 405-441` | Multivariate KDE variance, $s$-Hölder Taylor bias, and unconditional minimax upper bounds |
| `Papers/arxiv_2511_18828/SmoothPerturbations.lean` | `GPT.tex:234-247, 503-543` | Smooth compactly supported base densities, divergence perturbations, and $\chi^2$/KL divergence bounds |
| `Papers/arxiv_2511_18828/LowerBound.lean` | `GPT.tex:234-247, 503-543` | Unconditional `eminimaxRisk` and `minimaxRisk` two-hypothesis lower bounds over all measurable estimators |
| `Papers/arxiv_2511_18828/MainTheorem.lean` | `GPT.tex:234-260` (Theorem 2.1) | Two-sided minimax rate theorems (`(2,2)`, `r = 1`, `ε = 0`, general `(q, r)`) and non-vacuity witnesses |
| `Papers/arxiv_2511_18828/ErrataCounterexample.lean` | `GPT.tex:211, 234-247, 469-496` | Disproofs of the printed $2 c_I$ 1D prefactor (with $2/c_I$ verification) and the unrestricted $s' > s$ Hölder minimax lower bound |
| `PaperLib/MeasureTheory/OptimalTransport/PowerCostDisplacement.lean` | Gangbo–McCann (1996); Ohta (2009); Villani (2008) | Gangbo–McCann–Ohta–Villani displacement density theorem (proved under standard Lean axioms), unconditional `(2, 2)` theorem, translation witness, and `r = 1/2` sharpness witness |

# Random Restrictions of Bounded Low Degree Polynomials Are Juntas (`lipics-itcs-2025-17`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2025.17`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Unconditional Lean 4 (`v4.36.0`) formalization of **lipics-itcs-2025-17** (*Random Restrictions of Bounded Low Degree Polynomials Are Juntas*) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Random Restrictions of Bounded Low Degree Polynomials Are Juntas*
- **Author(s)**: Sreejata Kishor Bhattacharya
- **Copyright**: Copyright © Sreejata Kishor Bhattacharya (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2025-17`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2025.17; LIPIcs ITCS 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the published paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.lipics_itcs_2025_17` across concrete modules under `Papers/lipics_itcs_2025_17/`:

- [Defs.lean](Papers/lipics_itcs_2025_17/Defs.lean): Random restrictions (`restrictFun`, `liveSet`), optimal junta projection (`juntaApprox`), `(ε, l)`-junta predicate (`IsApproxJunta`), `(r, ε)`-sensitivity (`HasSensitiveBlock`), real block sensitivity (`realBlockSensitivityAt`, `realBlockSensitivity`), and core Fourier/Bernoulli restriction identities.
- [Restrictions.lean](Papers/lipics_itcs_2025_17/Restrictions.lean): Reverse Markov (Lemma 13), Chernoff Fourier tail bounds for random restrictions (Lemma 15), variance preservation (Lemma 16), and dyadic level-1 restriction (Lemma 17).
- [PartitionBlockSensitivity.lean](Papers/lipics_itcs_2025_17/PartitionBlockSensitivity.lean): Balanced partitioning of bounded nonnegative weights (Lemma 23), Markov Brothers' bound for real block sensitivity `bs(f) ≤ 4 d² ≤ 6 d²` (Lemma 24 / Theorem 12), and the deterministic `L¹` level-1 bound `∑_{j ∈ U} |ĝ_y({j})| ≤ d / 2`.
- [Anticoncentration.lean](Papers/lipics_itcs_2025_17/Anticoncentration.lean): Rademacher anticoncentration (Lemma 14), hypercontractive truncation via Bonami (Lemma 18), and biased DFKO noise anticoncentration (Lemma 19).
- [NoiseLemma.lean](Papers/lipics_itcs_2025_17/NoiseLemma.lean): Chebyshev node magnitude bound (Lemma 20) and full / subset-restricted DFKO noise lemmas (Lemma 21).
- [TailLowerBound.lean](Papers/lipics_itcs_2025_17/TailLowerBound.lean): `L²` junta approximation characterization (Remark 25), distance to bounded low-degree polynomials (Theorem 26), improved Fourier tail lower bound (Theorem 28), and the low-degree DFKO junta theorem (Theorem 9).
- [MainTheorems.lean](Papers/lipics_itcs_2025_17/MainTheorems.lean): Main random-restriction junta theorem (Theorems 29 / 1), Aaronson–Ambainis influence bound for random restrictions (Theorems 30 / 5), and the `(1, ε)`-sensitivity corollary.
- [Counterexamples.lean](Papers/lipics_itcs_2025_17/Counterexamples.lean): Compiling counterexamples documenting the signed/threshold/prefactor/restriction repairs and an intended-domain non-vacuity witness (`parity_nonvacuity_witness`).

## Formalized Results

### Core Definitions & Section 3 Identities

- `Papers.lipics_itcs_2025_17.restrictFun`, `liveSet`, `juntaApprox`, `IsApproxJunta`, `HasSensitiveBlock`, `realBlockSensitivityAt`, `realBlockSensitivity` (`paper.md:79-135, 202-209`)
- `Papers.lipics_itcs_2025_17.totalInfluence_le_mul_variance_of_mem_lowDegree` (`I[f] ≤ d · Var[f]`, `paper.md:130`)

### Section 5 Preliminary Lemmas

- **Lemma 13** (`paper.md:248`): `lemma13_reverse_markov` and `lemma13_reverse_markov_bernoulli`
- **Lemma 14** (`paper.md:260`): `lemma14_rademacher_anticoncentration`
- **Lemma 15** (`paper.md:270`): `lemma15_tail_bound_general` and `lemma15_tail_bound_log`
- **Lemma 16** (`paper.md:314`): `lemma16_expect_variance_ge`
- **Lemma 17** (`paper.md:335`): `lemma17_linear_level_restriction`
- **Lemma 18** (`paper.md:378`): `lemma18_truncation`
- **Lemma 19** (`paper.md:386`): `lemma19_dfko_noise`
- **Lemma 20** (`paper.md:398`): `lemma20_chebyshev_node_abs`
- **Lemma 21** (`paper.md:404`): `lemma21_noise_full` and `lemma21_noise_restricted`
- **Lemma 23** (`paper.md:441`): `lemma23_balanced_partition`
- **Lemma 24 / Theorem 12** (`paper.md:210, 483`): `lemma24_realBlockSensitivity_le` (`bs(f) ≤ 4 d²`) and `theorem12_realBlockSensitivity_le_six_mul_sq` (`bs(f) ≤ 6 d²`)

### Section 6 & Section 1 Main Theorems

- **Remark 25** (`paper.md:514`): `remark25_junta_approx_iff` (`Defs.lean`) and `remark25_junta_equiv` (`TailLowerBound.lean`)
- **Theorem 26 / Theorem 11** (`paper.md:198, 518`): `theorem26_distance_to_bounded_low_degree`
- **Theorem 28** (`paper.md:679`): `theorem28_fourier_tail_lower_bound`
- **Theorem 9** (`paper.md:189`): `theorem9_low_degree_dfko_junta`
- **Theorem 29 / Theorem 1** (`paper.md:27, 711`): `theorem29_random_restriction_junta` and `theorem1_main`
- **Theorem 30 / Theorem 5** (`paper.md:52, 718`): `theorem30_random_restriction_influence` and `theorem5_aaronson_ambainis_rr`
- **Corollary on `(1, ε)`-sensitivity** (`paper.md:62`): `corollary_one_eps_sensitive_fraction`
- **Joint Non-Vacuity Witness**: `parity_nonvacuity_witness`

## Formalization Notes

Several minor slips in the source statements were clarified or repaired during formalization; each corresponds to the standard intended mathematical statement, and each literal discrepancy is accompanied by a compiling counterexample under standard Lean axioms in [Counterexamples.lean](Papers/lipics_itcs_2025_17/Counterexamples.lean):

1. **Threshold in Theorem 28 (`paper.md:679`)**: The displayed statement writes $\theta = \operatorname{Var}[f]^2 / (d^C C^k)$, whereas the proof applies Theorem 26 with $\theta = \mu^2 / (d^C C^k)$. When $\mu \ll \operatorname{Var}[f]$, using $\operatorname{Var}[f]^2 / (d^C C^k)$ fails for all $C \ge 2$ and $k, d \ge 1$ on the linear function $f(x) = \frac{1}{2} + \frac{1}{4} x_0 + \sum_{i=1}^m \frac{1}{4m} x_i$ (`Papers.lipics_itcs_2025_17.theorem28_var_threshold_counterexample`), which vanishes above degree $1$ yet retains weight $1/(16m) \ge \mu$ outside $J = \{0\}$. Formalized `Papers.lipics_itcs_2025_17.theorem28_fourier_tail_lower_bound` uses $\theta = \mu^2 / (d^C C^k)$ (`θ`), matching the paper's proof, Theorem 26, and Theorem 9 (`Papers.lipics_itcs_2025_17.theorem9_low_degree_dfko_junta`).
2. **Signed bounds, restriction coefficients, and denominator constant in Lemma 20 (`paper.md:398`) and Lemma 21 (`paper.md:404-414`)**: Both statements omit absolute values on $p(\rho_j)$ and $f(z) - f(x_0)$ (and the corresponding sign of $a_1$ or $\ell(x_0)$). On $p(X) = -100 + X$, $a_1 = 1$ while $p(\rho) < 0$ on $[-1/2, 1/2]$ (`Papers.lipics_itcs_2025_17.lemma20_signed_counterexample`); similarly, on $f(x) = x_0$ at its global maximum $x_0 = (+1)$ where $\ell(x_0) = 1 > 0$, $f(z) - f(x_0) \le 0$ everywhere and $T_\rho f(x_0) - f(x_0) < 0$ for every $\rho \in [-1/2, 1/2]$ (`Papers.lipics_itcs_2025_17.lemma21_signed_counterexample`). Additionally, the subset-restricted phrasing at `paper.md:406` writes $\hat{f}(\{i\})$ rather than the restricted linear coefficient $\widehat{f_S}(\{i\})$ used in the proof's reduction (`paper.md:419`); on $f(x) = x_0 (1 - x_1)$ with $S = \{0\}$ and $x_0 = (+1, +1)$, $\hat{f}(\{0\}) = 1$ while $f(z) - f(x_0) = 0$ on every string agreeing with $x_0$ outside $S$ (`Papers.lipics_itcs_2025_17.lemma21_restricted_coeff_counterexample`). The formalized results `lemma20_chebyshev_node_abs`, `lemma21_noise_full`, and `lemma21_noise_restricted` state the symmetric lower bounds on $|p(\rho_j)|$ and $|f(z) - f(x_0)|$ using $\widehat{f_S}(\{i\})$ in `lemma21_noise_restricted` and denominator constant `6 * (k + 1)` in place of `2 * (k + 1)` (affecting only the universal constant propagated to Theorem 26).
3. **Small-$t$ prefactor in Lemma 14 (`paper.md:260`)**: The paper states the Rademacher anticoncentration bound as $\Pr[L \ge t \sigma] \ge \exp(-K t^2)$ without a leading constant or a $t \ge 1$ guard. For small $t \in (0, 1)$ (which is the regime $t = \alpha \le 1$ used in the proof of Theorem 26 at `paper.md:604`), this bound fails for every $K > 0$ since $\Pr[L \ge t \sigma] \le 1/2$ while $\exp(-K t^2) \to 1$ as $t \to 0^+$ (`Papers.lipics_itcs_2025_17.lemma14_rademacher_counterexample`). The formalization repairs this in `Papers.lipics_itcs_2025_17.lemma14_rademacher_anticoncentration` to the valid lower bound `(1 / 64) * exp(-96 * t^2)` (with `|a_i| ≤ σ / (20 t)`), proved via Paley–Zygmund for $t \le 1/2$ and exponential tilting for $t > 1/2$.
4. **Chernoff exponent in Lemma 15 (`paper.md:270`)**: The paper states a random-restriction Fourier tail bound of $\exp(-C \log(d)/8) \operatorname{Var}[f]$, which does not hold for large $C$ because the underlying binomial tail $\Pr[\operatorname{Bin}(d, \log(d)/(C d)) > \log d]$ decays polynomially as $C^{-\log d}$ rather than exponentially in $C$ (`Papers.lipics_itcs_2025_17.lemma15_exp_tail_counterexample`, refuting the literal bound at `d = 4` for all `C ≥ 200000`). The formalization repairs this to the valid Chernoff bound `exp(-r * (log C - 1)) * Var[f]` in `Papers.lipics_itcs_2025_17.lemma15_tail_bound_general` (and the corresponding `d^(-(log C - 1)) * Var[f]` bound in `Papers.lipics_itcs_2025_17.lemma15_tail_bound_log`), which suffices for the proofs of Theorems 29 and 30.
5. **Subscript in Theorem 1 / Theorem 29 (`paper.md:27, 711`)**: The final sentence writes $\operatorname{Inf}_j[f] \ge \operatorname{Var}[f]^2 d^{-C_5}$ for $j \in J$; since $J$ is the set of high-influence coordinates of the restricted function $f_\rho$, the property holds for $\operatorname{Inf}_j[f_\rho]$ (as reflected in the proofs on `paper.md:714, 748` and in `theorem29_random_restriction_junta`).
6. **Explicit constants and domain guards (Remark 7, `paper.md:156`)**: The formalization makes all universal constants and positivity/integrality guards explicit without relying on unspecified asymptotic thresholds: `lemma15_tail_bound_general` holds for all `p ∈ [0, 1]`, `r > 0`, `C ≥ 1` with `p * d ≤ r / C` (and `lemma15_tail_bound_log` specializes to `r = log d` and `p = log d / (C * d)` under `d ≥ 2`, `1 ≤ C`, and `log d / (C * d) ≤ 1`); `lemma18_truncation` uses explicit `W = 36`; and `theorem29_random_restriction_junta` / `theorem30_random_restriction_influence` / `corollary_one_eps_sensitive_fraction` are proved unconditionally for all `d ≥ 2` using the sharp `1 - (1 - p)^m` restriction variance factor (`1 / (2 C₁ d)` at `p = log d / (C₁ d)`).
7. **Intended-domain joint satisfiability**: `Papers.lipics_itcs_2025_17.parity_nonvacuity_witness` constructs a concrete `[0, 1]`-valued degree-`4` polynomial (`d = 4 ≥ 2`) on `Fin 2 → Bool` with variance `1 / 4`, confirming that all hypotheses of `theorem29_random_restriction_junta`, `theorem30_random_restriction_influence`, and `corollary_one_eps_sensitive_fraction` are jointly inhabited.

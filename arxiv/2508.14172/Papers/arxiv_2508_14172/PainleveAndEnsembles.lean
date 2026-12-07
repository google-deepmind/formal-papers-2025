module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Buijsman, "Average weighted ratio of
   consecutive level spacings for infinite-dimensional orthogonal random matrices",
   arXiv:2508.14172 (v2), https://arxiv.org/abs/2508.14172v2, DOI:
   https://doi.org/10.1103/ny3r-6cmg. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14172.CircularEnsembles
public import Papers.arxiv_2508_14172.PainleveGapProbabilities

/-!
# Painlevé V Gap Probabilities and Circular Random Matrix Ensembles

This module publicly re-exports the formalizations of Section 4 (Painlevé V $\sigma$-system,
small-$t$ boundary asymptotics, and Fredholm gap probabilities $E_2(s), E_1(s), E_4(s/2)$) and
Section 5 (algebraic and Haar/pushforward measure properties of $\mathrm{GinUE}_N$,
$\mathrm{CUE}_N$, and $\mathrm{COE}_N$) from `arXiv:2508.14172v2`:

* `PainleveGapProbabilities`: Eqs. (17)–(23), including small-$t$ asymptotics, Painlevé V
  differential identities, real exponential and hyperbolic cosine formulas for $E_1(s)$ and
  $E_4(s/2)$ when $\frac{d}{dt}(\sigma(t)/t) \le 0$, the explicit derivative of $E_1(s)$ and
  boundary slope $E_1'(0^+) = -1$, Eq. (22) branch-sign analysis, and unconditional non-vacuity
  witnesses.
* `Papers.arxiv_2508_14172.CircularEnsembles`: Section 5 (`\label{sec: finite-average}`,
  Eqs. 24–26), including probability-measure verification, left $U(N)$-invariance, and almost-sure
  invertibility for $\mathrm{GinUE}_N$, the canonical polar/SVD unitary factor
  $U(M) = U_1 U_2^\dagger$, bi-invariance and $U_1 U_2^\dagger \stackrel{d}{=} \mathrm{CUE}_N$,
  end-to-end pushforwards $\mathrm{GinUE}_N \to \mathrm{CUE}_N \to \mathrm{COE}_N$, and complex
  symmetry and unitary congruence invariance $S \mapsto V^T S V$ for $\mathrm{COE}_N$.
-/

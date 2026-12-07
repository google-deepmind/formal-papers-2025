# Non-Archimedean Neumann Problem: Weak and Strong Solutions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Non-Archimedean Neumann problem: weak and strong solutions* by
Alexandra V. Antoniouk and Anatoly N. Kochubei (`arXiv:2508.20548v1`).

## Source & Attribution

- **Title**: *Non-Archimedean Neumann problem: weak and strong solutions*
- **Author(s)**: Alexandra V. Antoniouk, Anatoly N. Kochubei
- **Copyright**: Copyright © 2025 Alexandra V. Antoniouk, Anatoly N. Kochubei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20548 (`arXiv:2508.20548v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, operator identities, propositions, and theorems of
Sections 1–7 of `arXiv:2508.20548v1` over an arbitrary non-Archimedean local field $K$, using
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (in particular
`Mathlib.NumberTheory.LocalField.Basic`, `TauCeti.Analysis.InnerProductSpace.LaxMilgram`,
`TauCeti.Analysis.Fredholm`, and `PaperLib.Analysis.HarmonicAnalysis.VladimirovTaibleson`).

All declarations in `Papers/arxiv_2508_20548/` reside in `namespace Papers.arxiv_2508_20548` and
are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero additional axioms.

Several compiled mathematical discrepancies in `arXiv:2508.20548v1` were identified during
formalization; each is documented in [Formalization Notes](#formalization-notes) together with a verified
counterexample over arbitrary non-Archimedean local fields and the corresponding sharp repaired
theorem.

## Module Structure

| Module | Paper Section(s) | Main Contents |
| --- | --- | --- |
| `Papers.arxiv_2508_20548` | All | Umbrella re-exporting all modules below |
| `Operators` | §§1–2 | $D^{\alpha, n}$, $\mathcal{N}_\alpha$, strong Neumann problem, ball/exterior/character integrals, Fourier multiplier on $\mathcal{D}(K^n)$ |
| `FractionalSobolevDefs` | §3.1 | Integration domain $(K^n \times K^n) \setminus (B_N^c \times B_N^c)$, Gagliardo energy, Sobolev norm/inner product, $H^\alpha_{B_N, \rho}$ |
| `FractionalSobolev` | §3.1 (Prop. 3.1) | Real Hilbert space structure and completeness of $H^\alpha_{B_N, \rho}$; continuous restriction to $L^2(B_N)$ |
| `SobolevMembership` | §3.1 | Membership of constants and bounded locally constant functions; equivalence $H^\alpha_{B_N, g} = H^\alpha_{B_N, 0}$ for $g = \mathcal{N}_\alpha \psi$ |
| `CompactEmbedding` | §3.2 (Prop. 3.2) | Coset-ball partition and averaging projector, oscillation estimate, total boundedness and precompactness in $L^2(B_N)$, compact restriction operator |
| `IntegrationByParts` | §4 | Antisymmetry vanishing, nonlocal divergence identity, nonlocal Green identity with exact factor $c_{n, \alpha}/2$, and §4 erratum counterexample |
| `WeakSolutions` | §5 (Props. 5.1–5.2) | Weak Neumann solutions, variational functional $\mathbf{J}$ and critical-point theorem, maximum/constancy principle, uniqueness up to constants, and §5 errata counterexamples |
| `ExistenceUniqueness` | §6 (Thm. 6.1) | Coercive Lax–Milgram lift $T_0$, compact self-adjoint operator $T$, Fredholm alternative characterization of $\mathrm{Im}(I - T)$, full homogeneous and inhomogeneous existence/uniqueness theorem, and intended-domain witness |
| `RegionalResolvent` | §7.1 | Regional operator $\Delta^\alpha_N$, ground eigenvalue $\lambda_N$, ultrametric reductions, variational bound, Kochubei resolvent kernel $r_\mu$, and two-sided/distributional inversion of $\Delta^\alpha_N + \mu I$ |
| `StrongSolutions` | §§7.1–7.3 (Thm. 7.1) | Explicit homogeneous and inhomogeneous 1D strong/distributional solution families, uniqueness, multidimensional reduction via unramified degree-$n$ extensions, and §7 errata counterexamples |

## Supporting Reusable Library Modules

Paper-independent multidimensional Vladimirov–Taibleson harmonic analysis on non-Archimedean local
fields was factored into `PaperLib.Analysis.HarmonicAnalysis.VladimirovTaibleson.{Basic,Fourier,Unramified}`
under standard Lean axioms.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source
(`Neumann_AK-10.tex`, `arXiv:2508.20548v1`) of Alexandra V.
Antoniouk and Anatoly N. Kochubei, *Non-Archimedean Neumann problem: weak and strong solutions*,
together with verified counterexamples over arbitrary non-Archimedean local fields $K$ and the
repaired statements formalized in `Papers/arxiv_2508_20548/`.

---

### 1. Missing factor $1/2$ in the nonlocal Green identity — Section 4, Eq. (4.3) (`Neumann_AK-10.tex`, L460)

- **Compiled statement:** For bounded locally constant $u, v : K^n \to \mathbb{R}$, Eq. (4.3) writes
  $$c_{n, \alpha} \iint_{(K^n \times K^n) \setminus (\Omega^c \times \Omega^c)}
    \frac{(u(x) - u(y))(v(x) - v(y))}{\|x - y\|_{K^n}^{n + \alpha}}\, dx\, dy
    = \int_\Omega v(x) (D^{\alpha, n} u)(x)\, dx + \int_{\Omega^c} v(y) (\mathcal{N}_\alpha u)(y)\, dy.$$
- **Discrepancy:** Symmetrizing the double integral produces a factor of $2$, so the left-hand side
  requires the coefficient $c_{n, \alpha}/2$ (consistent with the weak formulation in Section 5,
  L470, and with Dipierro–Ros-Oton–Valdinoci (2017), Lemma 3.3).
- **Verified counterexample:** `Papers.arxiv_2508_20548.errata_section4_unhalved_green_counterexample`
  (`IntegrationByParts.lean`): for any non-Archimedean local field $K$, $n = 1$, $N = 0$,
  $\alpha = 1$, and $u = v = \mathbf{1}_{B_0(K^1)}$, the unhalved left-hand side equals twice the
  right-hand side (which is strictly positive).
- **Repaired statement:** `section4_green_identity` and `section4_green_identity_memFractionalSobolev`
  (`IntegrationByParts.lean`), proved with the exact factor $c_{n, \alpha}/2$.

---

### 2. Linear vs. quadratic growth bound for the variational functional — Section 5, proof of Proposition 5.1 (`Neumann_AK-10.tex`, L485)

- **Compiled statement:** In the proof of Proposition 5.1, L485 writes
  $|\mathbf{J}[u]| \le C \|u\|_{H^\alpha_{\Omega, g}}$ for all $u \in H^\alpha_{\Omega, g}$.
- **Discrepancy:** Because $\mathbf{J}[u]$ contains the quadratic energy term
  $\frac{c_{n, \alpha}}{4} \mathcal{E}_\Omega(u, u)$, scaling $u \mapsto t u$ grows as $t^2$ as
  $t \to \infty$, so no global linear bound $C \|u\|$ can hold.
- **Verified counterexample:** `Papers.arxiv_2508_20548.errata_weakFunctional_not_linear_bound`
  (`WeakSolutions.lean`): for any $K$, $n = 1$, $N = 0$, $\alpha = 1$, and $f = g = 0$, testing
  $t \cdot \mathbf{1}_{B_0(K^1)}$ for large $t > 0$ refutes every candidate constant $C \in \mathbb{R}$.
- **Repaired statement:** `abs_weakFunctional_le` (`WeakSolutions.lean`), proving the quadratic-plus-linear
  bound $|\mathbf{J}[u]| \le \frac{c_{n, \alpha}}{4} \|u\|^2 + (\|f\|_{L^2(B_N)} + \|g\|_{L^1(B_N^c)}^{1/2}) \|u\|$,
  which suffices for well-definedness of $\mathbf{J}$ and for Proposition 5.1 (`prop2_critical_iff_isWeakNeumannSol`).

---

### 3. Domain typo $g \in L^1(\Omega)$ in Proposition 5.2 — Section 5 (`Neumann_AK-10.tex`, L502)

- **Compiled statement:** Proposition 5.2 (`\label{prop3}`, L502) states $g \in L^1(\Omega)$ instead
  of $g \in L^1(K^n \setminus \Omega)$, whereas the proof immediately integrates $g$ over
  $K^n \setminus \Omega$ (L505) and tests with $v \equiv 1 \in H^\alpha_{\Omega, g}$ (L504).
- **Discrepancy:** Integrability of $g$ on $\Omega = B_N$ does not imply $g \in L^1(K^n \setminus \Omega)$
  or $1 \in H^\alpha_{\Omega, g}$.
- **Verified counterexample:** `Papers.arxiv_2508_20548.errata_prop3_exterior_l1_counterexample`
  (`WeakSolutions.lean`): for any $K$, $n = 1$, $N = 0$, $g \equiv 1$ satisfies $g \ge 0$ and
  $g \in L^1(B_0)$, yet $g \notin L^1(B_0^c)$ and $1 \notin H^\alpha_{B_0, g}$.
- **Repaired statement:** `prop3_const_ae_of_isWeakNeumannSol` (`WeakSolutions.lean`), assuming
  $g \in L^1((B_N(K^n))^c)$ as used in the proof.

---

### 4. Missing factor $c_{n, \alpha}/2$ in Eq. (6.2) (and typo in $\bar{f}$) — Section 6, proof of Theorem 6.1 (`Neumann_AK-10.tex`, L531, L583)

- **Compiled statement:** Eq. (6.2) (L531) omits the factor $c_{n, \alpha}/2$ in front of the
  Gagliardo double integral while defining $T_0 h = v$, and then asserts $D^{\alpha, n}(T_0 w) + T_0 w = w$
  on $\Omega$ in L555 and L564. (Additionally, L583 writes $\bar{f} = f - D^{\alpha, n} f$ where
  L586 uses $\bar{f} = f - D^{\alpha, n} \psi$.)
- **Discrepancy:** With the unscaled bilinear form in Eq. (6.2), $v = T_0 h$ solves
  $\frac{2}{c_{n, \alpha}} D^{\alpha, n} v + v = h$ weakly rather than $D^{\alpha, n} v + v = h$
  whenever $c_{n, \alpha} \ne 2$. For $n = 1, \alpha = 1$, $c_{1, 1} = q^2 / (q + 1) \ne 2$ for every
  integer $q \ge 2$ (as $q^2 - 2q - 2 = 0$ has no integer root).
- **Verified counterexample:** `Papers.arxiv_2508_20548.errata_section6_unscaled_eq62_counterexample`
  (`ExistenceUniqueness.lean`): over every local field $K$, with $n = 1$, $N = 0$, $\alpha = 1$,
  $c_{1, 1} \ne 2$, and the unique solution of the unscaled Eq. (6.2) fails the weak equation
  $D^{1, 1} v + v = h$ for an explicit $h \in L^2(B_0)$.
- **Repaired statement:** `neumannBilinForm`, `neumannRieszLift`, and `theorem_T1`
  (`ExistenceUniqueness.lean`), using the exact weak-problem bilinear form
  $\int_{B_N} u v\, dx + \frac{c_{n, \alpha}}{2} \mathcal{E}_{B_N}(u, v)$ and
  $\bar{f} = f - D^{\alpha, n} \psi$.

---

### 5. Operator sign error in $A_N$ and resulting Fredholm equation (7.7) — Section 7.1, Theorem 7.1 (`Neumann_AK-10.tex`, L652, L663, L671)

- **Compiled statement:** L652 defines $A_N \varphi = \Delta^\alpha_N \varphi - \lambda_N \varphi$
  while citing Kochubei's (2018) resolvent formula (L655–658)
  $$((A_N + \mu I)^{-1} u)(x) = \int_{B_N} r_\mu(x - \xi) u(\xi)\, d\xi + \mu^{-1} q^{-N} \int_{B_N} u(\xi)\, d\xi,
    \quad r_\mu(x) = \int_{|\eta|_K \ge q^{-N+1}} \frac{\chi(\eta x)}{|\eta|_K^\alpha - \lambda_N + \mu}\, d\eta.$$
  Applying $(A_N + \lambda_N I)^{-1}$ under the mistaken identification $A_N = \Delta^\alpha_N - \lambda_N I$
  yields Eq. (7.7):
  $$u(x) + \lambda_N \int_{B_N} r_{\lambda_N}(x - \xi) u(\xi)\, d\xi = \int_{B_N} r_{\lambda_N}(x - \xi) f(\xi)\, d\xi.$$
- **Discrepancy:** In Kochubei (2018), $A_N = D^{\alpha, 1}_N - \lambda_N I = \Delta^\alpha_N$
  (not $\Delta^\alpha_N - \lambda_N I$): indeed $r_\mu$ has symbol $(|\eta|_K^\alpha - \lambda_N + \mu)^{-1}$
  for $|\eta|_K \ge q^{-N+1}$ and $\mu^{-1}$ on constants, matching $(\Delta^\alpha_N + \mu I)^{-1}$.
  Consequently, a solution of Eq. (7.7) satisfies $D^{\alpha, 1} u + \lambda_N u = f$ (with
  $\int_{B_N} u = 0$) rather than $D^{\alpha, 1} u = f$.
- **Verified counterexample:** `Papers.arxiv_2508_20548.errata_section7_eq77_counterexample`
  (`StrongSolutions.lean`): over every local field $K$, with $n = 1$, $N = 0$, $\alpha = 2$, rank-zero
  $\chi$, and $f(x) = \mathrm{Re}(\chi(x_0 x)) \mathbf{1}_{B_0}(x)$ ($|x_0|_K = q$, $\chi(x_0) \ne 1$),
  the function $u(x) = (q^2 + \lambda_0)^{-1} f(x)$ on $B_0$ ($0$ on $B_0^c$) satisfies Eq. (7.7) and
  Eq. (7.5), yet $(D^{2, 1} u)(0) = q^2 / (q^2 + \lambda_0) \ne 1 = f(0)$.
- **Repaired statement:** Applying $(\Delta^\alpha_N + \lambda_N I)^{-1}$ directly to Eq. (7.6)
  gives the explicit closed-form one-parameter solution family (for any $h \in \mathbb{R}$):
  $$u_h(x) = h + \int_{B_N} r_{\lambda_N}(x - \xi) f(\xi)\, d\xi \quad (x \in B_N), \qquad u_h(y) = h \quad (y \in B_N^c),$$
  proved in `theorem_T2_distributional` (distributional $L^1(B_N)$ sense for all $f \in L^1(B_N)$
  with $\int_{B_N} f = 0$), `theorem_T2_strong` (pointwise strong solution for locally constant $f$),
  and `theorem_T2_strong_unique` (`StrongSolutions.lean`).

---

### 6. Parameter range $\alpha > 0$ vs. $\alpha > 1$ in Theorem 7.1 — Section 7.1 (`Neumann_AK-10.tex`, L667)

- **Compiled statement:** Although L652 introduces the standing hypothesis $\alpha > 1$, the statement
  of Theorem 7.1 (`\label{T2}`, L667) writes $\alpha > 0$ while still using the resolvent kernel
  $r_{\lambda_N}$ defined in L658.
- **Discrepancy:** For $0 < \alpha \le 1$, the integral defining $r_\mu(0)$ diverges because each
  sphere $|\eta|_K = q^k$ ($k \ge -N + 1$) contributes $(1 - q^{-1}) q^k / (q^{k\alpha} - \lambda_N + \mu)$,
  which does not tend to $0$ as $k \to \infty$.
- **Verified counterexample:** `Papers.arxiv_2508_20548.errata_section7_alpha_le_one_diverges`
  (`StrongSolutions.lean`): over every local field $K$, for all $0 < \alpha \le 1$, $N \in \mathbb{Z}$,
  and $\mu > 0$, the integrand $(|\eta|_K^\alpha - \lambda_N + \mu)^{-1}$ is not integrable on
  $\{|\eta|_K \ge q^{-N+1}\}$.
- **Repaired statement:** `theorem_T2_distributional`, `theorem_T2_strong`, and
  `section7_2_inhomogeneous_strong` (`StrongSolutions.lean`), proved under the sharp standing
  hypothesis $\alpha > 1$ from L652.

---

### 7. Domain typo and uncancelled $|x|_K^{1 + \alpha}$ factor in the inhomogeneous reduction — Section 7.2 (`Neumann_AK-10.tex`, L691)

- **Compiled statement:** L691 states
  $$(\Delta^\alpha_N u)(x) + \lambda_N u(x) = \lambda_N h + q^{-N} \int_{|z|_K > q^N} g(z)\, dz \cdot |x|_K^{1 + \alpha} + f(x), \quad x \in K \setminus B_N.$$
- **Discrepancy:** Substituting $u(y) = h + |y|_K^{1 + \alpha} g(y) / (c_{1, \alpha} q^N)$ into Eq. (7.4)
  cancels $|y|_K^{1 + \alpha}$ inside the exterior integral, yielding the interior equation on $x \in B_N$
  without any $|x|_K^{1 + \alpha}$ factor:
  $$(\Delta^\alpha_N u)(x) + \lambda_N u(x) = \lambda_N h + q^{-N} \int_{|z|_K > q^N} g(z)\, dz + f(x), \quad x \in B_N.$$
- **Verified counterexample:** `Papers.arxiv_2508_20548.errata_section7_2_spurious_factor_counterexample`
  (`StrongSolutions.lean`): over every local field $K$, with $n = 1$, $N = 0$, $\alpha = 1$, and
  $u = \mathbf{1}_{B_0(K^1)}$, at $x = 0 \in B_0$ the literal right-hand side of L691 evaluates to
  $2 \lambda_0$, whereas the left-hand side equals $\lambda_0 \ne 2 \lambda_0$.
- **Repaired statement:** `section7_2_interior_reduction` and `section7_2_inhomogeneous_strong`
  (`StrongSolutions.lean`).

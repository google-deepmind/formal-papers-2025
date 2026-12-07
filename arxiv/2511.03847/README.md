# Zeros of Stern Polynomials in the Complex Plane (`arXiv:2511.03847v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Altizio, *"Zeros of Stern polynomials in the complex plane"*
(`arXiv:2511.03847v1`).

## Formalization Notes

Four minor statement discrepancies in `arXiv:2511.03847v1` (the $z = 0$ edge case in Theorem 5,
missing absolute-value bars around $\sin(t/2)$ in Theorem 7, typos in the center/radius of
$\mathcal{E}_c$ and $\mathcal{E}_d$ in Proposition 10, and the transposed density direction in the
first theorem of Section 6) are documented with compiling counterexamples and amended theorems below.

This document records minor statement discrepancies and proof-step notes observed while formalizing
David Altizio, *"Zeros of Stern polynomials in the complex plane"* (`arXiv:2511.03847v1`, compiled
from `roots-stern-polynomials.tex`). None of these items affect the validity of the paper's main
results (Theorem 2 on the root-freeness of $\mathcal{B} = \{|z - 2| \le 1\}$, Corollary 1 on the
irreducibility of $S_p(\lambda)$ for prime $p$, Theorem 6, Theorem 7, Theorem 8, and the unbounded
imaginary-part theorem of Section 6). For each statement discrepancy below, the Lean modules provide
both a compiling counterexample to the literal phrasing and a complete proof of the intended
statement.

---

### 1. Theorem 5 (`roots-stern-polynomials.tex`, lines 356–365)

- **Source text (`arXiv:2511.03847v1`)**: States that if $z \in \mathbb{C}$ satisfies
  $z_{a,b} \in E_{\pi/12}$ for all $(a, b) \in \mathbb{N}^2$ (where $\mathbb{N} = \{1, 2, \dots\}$
  and $z_{a,b} = \frac{z^a}{(z)_a (z)_b}$), then $z$ is not a root of any Stern polynomial.
- **Note**: At $z = 0$, every finite geometric sum $(0)_a = 1 + 0 + \dots + 0^{a-1} = 1$
  ($a \ge 1$) is nonzero, so $z_{a,b}$ is well-defined without division by zero and equals
  $0_{a,b} = 0 \in E_{\pi/12}$ for all $a, b \ge 1$; however, $S_2(\lambda) = \lambda$ vanishes at
  $z = 0$ (and more generally $S_{2k}(0) = 0$ for all $k \ge 1$). In addition, when $(z)_a = 0$ for
  some $a \ge 1$, the ratio $z_{a,b} \in \hat{\mathbb{C}}$ is $\infty \notin E_{\pi/12}$.
- **Lean counterexample**:
  `Papers.arxiv_2511_03847.sternRatio_zero_mem_sternParabola_and_eval_two_eq_zero` (`Parabola.lean`) proves
  `(∀ a ≥ 1, sternGeom ℂ 0 a = 1) ∧ (∀ a ≥ 1, ∀ b ≥ 1, sternRatio 0 a b ∈ sternParabola) ∧ Polynomial.eval 0 (sternPoly ℂ 2) = 0`.
- **Amended statements**:
  - `Papers.arxiv_2511_03847.not_mem_oddRootSet_of_sternRatio_mem_sternParabola` (`Parabola.lean`): if
    $(z)_a \neq 0$ for all $a \ge 1$ and $z_{a,b} \in E_{\pi/12}$ for all $a, b \ge 1$, then
    $z \notin \mathcal{S}$ (no odd-indexed Stern polynomial vanishes at $z$).
  - `Papers.arxiv_2511_03847.eval_sternPoly_ne_zero_of_sternRatio_mem_sternParabola` and
    `Papers.arxiv_2511_03847.eval_sternPoly_ne_zero_of_sternRatioExt_mem_sternParabola` (`Parabola.lean`):
    under the additional condition $z \neq 0$ (which holds throughout $\mathcal{B}$ since
    $|z| \ge 1$), $S_n(z) \neq 0$ for every $n \ge 1$.

---

### 2. Theorem 7 (`roots-stern-polynomials.tex`, lines 531–536 and 594–598)

- **Source text (`arXiv:2511.03847v1`)**: Line 534 writes
  $|(1 + \frac{it}{n})^n - 1| \ge |e^{it} - 1| = 2\sin\frac{t}{2}$ for every positive integer $n$
  and real number $t$.
- **Note**: The equality $|e^{it} - 1| = 2\sin(t/2)$ omits absolute-value bars around
  $\sin(t/2)$ when $\sin(t/2) < 0$ (for example at $t = -\pi$, where $|e^{-i\pi} - 1| = 2$ while
  $2\sin(-\pi/2) = -2$). Note that equation `(4.6)` (lines 544–546) inside
  Step 1 of the proof writes the intended expression $2|\sin(t/2)|$. Separately, in Step 3 of the
  proof (lines 594–598), dividing $\frac{2t^3}{3n^2} + \frac{t^5}{3n^3} \le \frac{t^2}{n}$ by
  $\frac{t^2}{n^2}$ yields $\frac{2}{3}t + \frac{t^3}{3n} \le n$ rather than
  $\frac{2}{3}t + \frac{t^3}{3n^2} \le n$, so the intermediate inequality on line 594 does not hold
  at $n = 3$, $t = 8/3$.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_03847.norm_exp_neg_pi_mul_I_sub_one_ne_two_mul_sin` (`TaoInequality.lean`) disproves
    $|e^{it} - 1| = 2\sin(t/2)$ at $t = -\pi$.
  - `Papers.arxiv_2511_03847.bernoulli_cos_bound_lt_at_three` (`TaoInequality.lean`) disproves the
    intermediate Step 3 inequality at $n = 3$, $t = 8/3$.
- **Amended statements**:
  - `Papers.arxiv_2511_03847.norm_exp_mul_I_sub_one` and
    `Papers.arxiv_2511_03847.norm_exp_sub_one_le_norm_one_add_div_pow_sub_one` (`TaoInequality.lean`) prove
    $|e^{it} - 1| = 2|\sin(t/2)|$ and $|(1 + it/n)^n - 1| \ge |e^{it} - 1|$ for all $n \ge 1$ and
    $t \in \mathbb{R}$ (handling $n = 3$ directly via $|(1 + it/3)^3 - 1|^2 = t^2 + t^4/27 + t^6/729$
    and $n \ge 4$ on $t \in [0, \pi]$ and $t > \pi$).
  - `Papers.arxiv_2511_03847.two_mul_sin_div_two_le_norm_one_add_div_pow_sub_one` (`TaoInequality.lean`)
    also proves $|(1 + it/n)^n - 1| \ge 2\sin(t/2)$ for all $n \ge 1$ and $t \in \mathbb{R}$.
- **Additional proof-algebra note (Proposition 7, lines 741–742)**: The final line of the proof of
  Proposition 7 writes $t^5(\frac{1}{8n^3} - \frac{1}{16n^4})$ where expanding the preceding line
  gives $t^5(\frac{1}{16n^3} - \frac{1}{8n^4})$. Because the difference is
  $\frac{(n+1)t^5}{16n^4} \ge 0$ for $t \ge 0$ and $n \ge 1$, the stated lower bound `Eq. (21)`
  (numbered `(4.10)` in section-relative numbering, lines 718–720) in Proposition 7 remains valid as
  written (`Papers.arxiv_2511_03847.fifth_order_le_norm_sternGeom_arc` in `DiskGeomBounds.lean`).

---

### 3. Proposition 10(c) and 10(d) (`roots-stern-polynomials.tex`, lines 908–909)

- **Source text (`arXiv:2511.03847v1`)**:
  - Part (c) defines $\mathcal{E}_c := B_{1/5}(0) + B_1(2)^+$ (and Case 3 of Section 5, line 1023,
    writes $z - 1 \in B_1(2)^+$ for $z \in \mathcal{B}^+$) and claims $\mathcal{E}_c \subseteq E$.
  - Part (d) defines $\mathcal{E}_d := \{\mathrm{Re}\,w \ge 1.15\}^{-1} = B_{0.575}(0.575)$ and
    claims $\mathcal{E}_d \subseteq E$.
- **Note**:
  - In part (c), for $z \in \mathcal{B}^+ = \overline{B}_1[2]^+$, the shifted point $z - 1$ lies in
    $\overline{B}_1[1]^+$ (centered at $1$, not $2$). The literal set $B_{1/5}(0) + B_1(2)^+$
    extends past $\mathrm{Re}\,w = 3$ and is not contained in $E_{\pi/12}$: taking
    $w_1 = -\frac{9}{50}i \in B_{1/5}(0)$ and $w_2 = \frac{29}{10} + \frac{1}{100}i \in B_1(2)^+$
    gives $w_1 + w_2 = \frac{29}{10} - \frac{17}{100}i \notin E_{\pi/12}$. Moreover, boundary points
    $z \in \partial \mathcal{B}^+$ require closed balls in Section 5.
  - In part (d), inverting the half-plane $\{\mathrm{Re}\,w \ge c\}$ ($c = \frac{23}{20} = 1.15$)
    produces a disk of diameter $\frac{1}{c} = \frac{20}{23}$ (center and radius
    $\frac{1}{2c} = \frac{10}{23} \approx 0.4348$), whereas $0.575 = \frac{c}{2} = \frac{23}{40}$.
    Consequently, $1 \in B_{0.575}(0.575) \setminus \{\mathrm{Re}\,w \ge 1.15\}^{-1}$, and
    $\frac{23}{40} - \frac{57}{100}i \in B_{0.575}(0.575) \setminus E_{\pi/12}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_03847.not_parabolaSetCLiteral_subset_sternParabola` (`SetInclusions.lean`) disproves
    $B_{1/5}(0) + B_1(2)^+ \subseteq E_{\pi/12}$.
  - `Papers.arxiv_2511_03847.one_mem_parabolaSetDBallLiteral_and_notMem_parabolaSetDHalfPlaneInv`,
    `Papers.arxiv_2511_03847.parabolaSetDHalfPlaneInv_ne_parabolaSetDBallLiteral`, and
    `Papers.arxiv_2511_03847.not_parabolaSetDBallLiteral_subset_sternParabola` (`SetInclusions.lean`)
    disprove both $\{\mathrm{Re}\,w \ge 1.15\}^{-1} = B_{0.575}(0.575)$ and
    $B_{0.575}(0.575) \subseteq E_{\pi/12}$.
- **Amended statements**:
  - `Papers.arxiv_2511_03847.parabolaSetC_subset_sternParabola` and
    `Papers.arxiv_2511_03847.closedBall_add_upperHalfSet_closedBall_subset_sternParabola`
    (`SetInclusions.lean`) prove $B_{1/5}(0) + B_1(1)^+ \subseteq
    \overline{B}_{1/5}[0] + \overline{B}_1[1]^+ \subseteq E_{\pi/12}$.
  - `Papers.arxiv_2511_03847.parabolaSetDHalfPlaneInv_eq_closedBall_diff_zero`,
    `Papers.arxiv_2511_03847.extInvSet_halfPlane_union_infty`,
    `Papers.arxiv_2511_03847.closedBall_ten_div_twentyThree_subset_sternParabola`, and
    `Papers.arxiv_2511_03847.parabolaSetDHalfPlaneInv_subset_sternParabola` (`SetInclusions.lean`) prove
    $\{\mathrm{Re}\,w \ge 23/20\}^{-1} = \overline{B}_{10/23}[10/23] \setminus \{0\} \subseteq
    \overline{B}_{10/23}[10/23] \subseteq E_{\pi/12}$ (and exact equality with
    $\overline{B}_{10/23}[10/23]$ on $\hat{\mathbb{C}}$ when $\infty$ is adjoined).

---

### 4. First Theorem of Section 6 (`roots-stern-polynomials.tex`, lines 1091–1096)

- **Source text (`arXiv:2511.03847v1`)**: After stating the root formula
  $-\frac{1}{4}\sec^2(j\pi / n)$ ($1 \le j \le \lfloor(n - 1)/2\rfloor$) for $S_{\alpha_n}(\lambda)$
  from Proposition 3.3 of Dilcher, Kidwai, and Tomkins (2017), line 1095 writes: *"Consequently,
  the interval $(-\infty, -\frac{1}{4}]$ is dense in $\mathcal{S}$."*
- **Note**: The wording transposes the dense subset and the ambient set from Corollary 3.4 of
  Dilcher, Kidwai, and Tomkins (2017) (*"Zeros of Stern polynomials are dense in the interval
  $(-\infty, -\frac{1}{4}]$"*). Literally, $-\frac{1}{4} \notin \mathcal{S}$ by Theorem 1
  ($|z| > \frac{1}{4}$ for all $z \in \mathcal{S}$), and $\mathcal{S}$ is not contained in the
  closure of $(-\infty, -\frac{1}{4}]$ in $\mathbb{C}$ because $\mathcal{S}$ contains non-real roots
  such as $-\frac{1}{2} + \frac{\sqrt{3}}{2}i$ ($S_7(\lambda) = 1 + \lambda + \lambda^2$).
- **Lean counterexamples**:
  - `Papers.arxiv_2511_03847.neg_one_fourth_notMem_oddRootSet` (`UnboundedRoots.lean`) proves
    $(-1 / 4 : \mathbb{C}) \notin \mathcal{S}$.
  - `Papers.arxiv_2511_03847.not_oddRootSet_subset_closure_neg_ray` (`UnboundedRoots.lean`) proves
    $\mathcal{S} \not\subseteq \overline{\{z \in \mathbb{C}: z.\mathrm{im} = 0 \wedge
    z.\mathrm{re} \le -1/4\}}$.
- **Amended statements**:
  - `Papers.arxiv_2511_03847.neg_ray_subset_closure_oddRootSet` and
    `Papers.arxiv_2511_03847.closure_real_oddRootSet_inter_Iic` (`UnboundedRoots.lean`) prove that
    $\mathcal{S} \cap (-\infty, -\frac{1}{4})$ is dense in $(-\infty, -\frac{1}{4}]$ (so
    $\overline{\{x \in \mathbb{R}: (x: \mathbb{C}) \in \mathcal{S}\} \cap (-\infty, -1/4]} =
    (-\infty, -1/4]$), and `Papers.arxiv_2511_03847.not_bddBelow_re_oddRootSet` deduces that
    $\{\mathrm{Re}\,w : w \in \mathcal{S}\}$ is unbounded below.

## Source & Attribution

- **Title**: *Zeros of Stern polynomials in the complex plane*
- **Author**: David Altizio
- **Copyright**: Copyright © 2025 David Altizio (retained under the source license)
- **Source**: https://arxiv.org/abs/2511.03847 (formalized version: `arXiv:2511.03847v1`, posted
  2025-11-05)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 without warranties of
  any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of
  https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2511_03847.lean` and
  `Papers/arxiv_2511_03847/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from `arXiv:2511.03847v1`, translating its definitions,
  statements, and proofs into Lean 4. No endorsement by or affiliation with the original author is
  implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The two open conjectures
  discussed in `arXiv:2511.03847v1` — the Dilcher–Kidwai–Tomkins root-location conjecture
  (`Papers.arxiv_2511_03847.DilcherRootLocationConjecture`, Conjecture 1) and the $2\pi$
  geometric-series bound on $\mathcal{B}$ (`Papers.arxiv_2511_03847.GeomSeriesTwoPiConjecture`,
  Remark 3) — are stated as `Prop` definitions and are not assumed in any theorem.

## Scope & Foundations

Every formalizable definition, proposition, lemma, theorem, and corollary in `arXiv:2511.03847v1` is
formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero external axiomatic assumptions. The two open conjectures discussed in
the paper — the Dilcher–Kidwai–Tomkins root-location conjecture (`DilcherRootLocationConjecture`,
Conjecture 1) and the $2\pi$ geometric-series bound on $\mathcal{B}$ (`GeomSeriesTwoPiConjecture`,
Remark 3) — are stated as `Prop` definitions and are never assumed in any theorem.

Even in Section 6, where the paper summarizes the proof of the unbounded-imaginary-part theorem for
$S_{t_n}(\lambda)$ by citing the author's dissertation for the closed-form identity and Rouché
asymptotics, `UnboundedRoots.lean` supplies a complete self-contained proof under standard Lean
axioms using Rouché's theorem (`TauCeti.rouche_exists_eq_zero_iff`).

## Mathematical Highlights

All declarations live in `namespace Papers.arxiv_2511_03847`:

- **Root-freeness of the closed disk $\mathcal{B} = \{|z - 2| \le 1\}$ (Theorem 2)**:
  `eval_sternPoly_ne_zero_of_mem_sternDisk`, `notMem_roots_sternPoly_of_mem_sternDisk`, and
  `disjoint_oddRootSet_sternDisk` prove that $S_n(z) \neq 0$ for every $n \ge 1$ and every
  $z \in \mathcal{B}$, so $\mathcal{S} \cap \mathcal{B} = \emptyset$.
- **Irreducibility of prime Stern polynomials (Corollary 1 & Abstract)**:
  `irreducible_sternPoly_int` and `irreducible_sternPoly_rat` prove that for every prime number $p$,
  $S_p(\lambda)$ is irreducible in both $\mathbb{Z}[\lambda]$ and $\mathbb{Q}[\lambda]$, resolving
  the conjecture of Ulas and Ulas (2011).
- **Reznick–Schinzel continued fractions & the Parabola Theorem (Sections 2–3)**:
  `eval_sternPoly_sternBracket_div_eq_finGenContFrac` and
  `ratFunc_sternPoly_sternBracket_div_eq_finGenContFrac` establish the continued-fraction
  representation of $S_{[[a_1, \dots, a_t]]}(\lambda) / S_{[[a_2, \dots, a_t]]}(\lambda)$, while
  `parabolaElementSet_eq_elementSet` proves the Lorentzen–Waadeland Parabola Theorem for all angles
  $|\alpha| < \pi/2$ and `eval_sternPoly_ne_zero_of_sternRatio_mem_sternParabola` derives the
  specialization at $\alpha = \pi/12$.
- **Complex geometric-series inequalities (Section 4)**:
  `norm_pow_pred_le_norm_sternGeom` proves Mitrinović's inequality $|(z)_a| \ge |z|^{a-1}$ for
  $\mathrm{Re}\,z \ge 1$; `norm_exp_sub_one_le_norm_one_add_div_pow_sub_one` proves the
  Beenakker–Tao inequality $|(1 + it/n)^n - 1| \ge |e^{it} - 1| = 2|\sin(t/2)|$; and
  `min_le_norm_sternGeom_of_mem_sternDisk` combines root-of-unity horizontal monotonicity, the
  explicit polynomials $P_1, \dots, P_{14}$ on $\mathrm{Re}\,w = 1$, boundary Taylor estimates, and
  the maximum modulus principle to prove $|(z)_n| \ge \min(n, 11/2)$ across $\mathcal{B}$.
- **Unbounded real and imaginary parts of $\mathcal{S}$ (Section 6)**:
  `isRoot_sternPoly_sternAlphaSeq_iff` characterizes the roots of $S_{\alpha_n}(\lambda)$ as
  $-\frac{1}{4}\sec^2(j\pi/n)$ ($1 \le j \le \lfloor(n-1)/2\rfloor$), implying
  `neg_ray_subset_closure_oddRootSet` and `not_bddBelow_re_oddRootSet`; and
  `exists_isRoot_sternPoly_sternTSeq_tendsto_im_atTop` constructs roots $z_n$ of $S_{t_n}(\lambda)$
  with $\mathrm{Im}\,z_n \to +\infty$, implying `not_bddAbove_im_oddRootSet`.

## Module Structure

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2511_03847/Defs.lean` | Sections 1–2 & shared Section 3 defs | `sternPoly`, Table 1 (`S_1`–`S_16`), `oddRootSet`, `DilcherRootLocationConjecture`, Theorem 1 (`|z| > 1/4`), `sternGeom`, `sternDisk`, `parabolaValueSet`, `parabolaElementSet`, `sternParabola`, `sternRatio`, Propositions 1–2, Corollary 2, `sternBracket`, Theorem 3, Corollary 3 |
| `Papers/arxiv_2511_03847/Parabola.lean` | Section 3 | Definitions 1–2 (`IsValueSet`, `elementSet`, extended-plane counterparts on `OnePoint ℂ`), equivalence normalization of continued fractions, example `(3.2)`, Theorem 4 (Parabola Theorem), explicit coordinates of $E_{\pi/12}$, Theorem 5 (nonvanishing criterion and $z = 0$ counterexample) |
| `Papers/arxiv_2511_03847/TaoInequality.lean` | Sections 4.1–4.2 | Propositions 3–4 (parabolic sine and quadratic Bernoulli bounds), Theorem 6 (Mitrinović's inequality), Lemma 1 (horizontal left-pushing), Table 2 polynomials $P_1, \dots, P_{14}$ (`sternImLineSqPoly`), Theorem 7 (Beenakker–Tao inequality) |
| `Papers/arxiv_2511_03847/DiskGeomBounds.lean` | Section 4.3 | Boundary parametrization `sternBoundaryArc`, Propositions 5–7, Theorem 8 ($\|(z)_n\| \ge \min(n, 11/2)$ on $\mathcal{B}$), `GeomSeriesTwoPiConjecture`, Proposition 8 ($n = 5, 6$ disk bounds) |
| `Papers/arxiv_2511_03847/SetInclusions.lean` | Section 4.4 | Proposition 9 (argument and real-part bounds on $\mathcal{B}^+$) and Proposition 10 (inclusions of $\mathcal{E}_a, \dots, \mathcal{E}_e$ and their closed-ball sharpenings into $E_{\pi/12}$) |
| `Papers/arxiv_2511_03847/MainResults.lean` | Sections 1, 3, 5 | Seven-case proof of $z_{a,b} \in E_{\pi/12}$ on $\mathcal{B}^+$, Figure 2 boundary witness, Theorem 2 (disk root-freeness), Corollary 1 (irreducibility of $S_p(\lambda)$ in $\mathbb{Z}[\lambda]$ and $\mathbb{Q}[\lambda]$) |
| `Papers/arxiv_2511_03847/UnboundedRoots.lean` | Section 6 | Jacobsthal indices $\alpha_n$, root formula for $S_{\alpha_n}(\lambda)$, density in $(-\infty, -1/4]$, closed form for $S_{t_n}(\lambda)$, and Rouché proof of unbounded imaginary parts |
| `Papers/arxiv_2511_03847.lean` | All sections | Top-level umbrella re-exporting all seven modules |

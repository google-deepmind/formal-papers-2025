# Square Root Operators and the Well-Posedness of Pseudodifferential Parabolic Models of Wave Phenomena (`arxiv-2504.21396`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2504.21396v1` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or conditional conjecture hypotheses.

## Formalization Notes

The notes below record two statement discrepancies identified during the Lean 4 formalization of
Matthias Ehrhardt, Jochen Glück, Pavel Petrov, and Stefan Tappe, *Square Root Operators and the
Well-Posedness of Pseudodifferential Parabolic Models of Wave Phenomena* (`arXiv:2504.21396v1`;
*Applied Mathematics Letters* 171, Article Number 109644, 2025), together with Hilbert-space
counterexamples and amended theorems verified under standard Lean axioms.

---

### 1. Number of Connected Components of $\mathbb{C} \setminus \overline{W(A)}$ (`arXiv:2504.21396v1`, Section 3, line 298)

#### Compiled Source Text
In Section 3 (`arXiv_preprint-2.tex`, lines 297–298 of `arXiv:2504.21396v1`), for a closed linear
operator $A \colon H \supseteq D(A) \to H$ on a complex Hilbert space $H$, the paper states:

> "The complement of its closure $\overline{W(A)}$ has either one or two connected components, and
> if one of them intersects $\rho(A)$, then this entire connected component is contained in
> $\rho(A)$ [Kato1995, Theorem V.3.2]."

#### Note
For a general closed (even densely defined) unbounded linear operator $A$ on an
infinite-dimensional complex Hilbert space $H$, the numerical range $W(A)$ can be dense in
$\mathbb{C}$, in which case $\overline{W(A)} = \mathbb{C}$ and its complement
$\mathbb{C} \setminus \overline{W(A)} = \emptyset$ has **zero** connected components rather than
one or two. (Kato, *Perturbation Theory for Linear Operators*, Section V.3.2, explicitly notes the
case where $\overline{\Theta(T)}$ fills the entire complex plane so that the exterior is empty.)

#### Verified Counterexample and Amended Theorem (`Papers/arxiv_2504_21396/Basic.lean`)
- **Counterexample (`Papers.arxiv_2504_21396.exists_dense_numericalRange`)**: Choosing a sequence
  $\Lambda : \mathbb{N} \to \mathbb{C}$ dense in $\mathbb{C}$, the diagonal multiplication operator
  $A = \mathrm{diag}(\Lambda)$ (`MeasureTheory.lpDiagonalOp Λ`) on the separable complex Hilbert
  space $\ell^2(\mathbb{N}, \mathbb{C})$ (`lp (fun _ : ℕ ↦ ℂ) 2`) is closed and densely defined,
  contains every $\Lambda_n = \langle e_n, A e_n \rangle$ in $W(A)$, and therefore satisfies
  $(\overline{W(A)})^c = \emptyset$.
- **Amended upper bound (`Papers.arxiv_2504_21396.compl_closure_convex_atMostTwo_components`)**:
  For every real-convex subset $K \subseteq \mathbb{C}$, $(\overline{K})^c$ has **at most two**
  connected components ($0$, $1$, or $2$): any three points $z_1, z_2, z_3 \in (\overline{K})^c$
  have at least two lying in the same connected component of $(\overline{K})^c$.
- **Component propagation (`Papers.arxiv_2504_21396.subset_resolventSet_of_component`)**:
  Whenever a connected component of $(\overline{W(A)})^c$ intersects $\rho(A)$, that entire
  connected component is contained in $\rho(A)$ (holding unconditionally). In Proposition 3.3 and
  Example 3.5, $\overline{W(A)}$ is contained in a proper half-plane or sector, so its complement
  is nonempty and connected (having exactly $1$ connected component), and the paper's downstream
  arguments remain unaffected.

---

### 2. Unbounded Spectral-Only Uniqueness of Operator Square Roots (`arXiv:2504.21396v1`, Proposition 3.1, lines 216–262)

#### Compiled Source Text
Proposition 3.1 (`arXiv_preprint-2.tex`, lines 216–228 of `arXiv:2504.21396v1`) states:

> **Proposition 3.1 (Uniqueness of square roots).** Let $H$ be a complex Hilbert space and let
> $A \colon H \supseteq D(A) \to H$ be a closed linear operator such that
> $(-\infty, 0] \subseteq \rho(A)$. There exists at most one closed linear operator
> $B \colon H \supseteq D(B) \to H$ with the following properties:
> (a) $B^2 = A$.
> (b) The spectrum $\sigma(B)$ is contained in the right half plane
> $\{\lambda \in \mathbb{C} \mid \operatorname{Re} \lambda \ge 0\}$.

In the proof (`arXiv_preprint-2.tex`, lines 238–249), after showing
$\sigma(B) \subseteq \mathbb{C}_+ := \{z \in \mathbb{C} \mid \operatorname{Re} z > 0\}$ and hence
$0 \in \rho(B)$, line 239 asserts:

> "In particular, $B^{-1}$ and $\tilde{B}^{-1}$ are bounded linear operators on $H$ whose square is
> equal to $A^{-1}$ and whose spectra are also contained in the open right half plane
> $\mathbb{C}_+ := \{z \in \mathbb{C} \mid \operatorname{Re}(z) > 0\}$."

The proof then applies the Dunford holomorphic functional calculus to $A^{-1}$ with the principal
branch $g(z) = z^{1/2}$ on $\mathbb{C} \setminus (-\infty, 0]$.

#### Note
For an unbounded closed operator $B$ with $0 \in \rho(B)$ and $D(B) \neq H$, the bounded inverse
$B^{-1} \in \mathcal{L}(H)$ has range $D(B) \subsetneq H$; by the open mapping / bounded inverse
theorem, $B^{-1}$ is not invertible in $\mathcal{L}(H)$, so **$0 \in \sigma(B^{-1})$ always holds**
(the extended spectral mapping identity is
$\sigma(B^{-1}) \setminus \{0\} = \{\lambda^{-1} \mid \lambda \in \sigma(B)\}$, with
$0 \in \sigma(B^{-1}) \iff D(B) \neq H$). Similarly $0 \in \sigma(A^{-1})$, which lies on the
branch cut $(-\infty, 0]$ where $z \mapsto z^{1/2}$ is not holomorphic on any neighborhood of
$\sigma(A^{-1})$.

Moreover, Proposition 3.1 itself fails for unbounded densely defined operators on a separable
Hilbert space: if $W \in \mathcal{L}(H)$ is any injective quasi-nilpotent bounded operator
($\sigma(W) = \{0\}$) with dense proper range, then $C := W^{-1}$ is an unbounded closed densely
defined operator with **empty spectrum** $\sigma(C) = \emptyset$. Hence $A := C^2 = (W^2)^{-1}$ is
closed and densely defined with $\sigma(A) = \emptyset$ (so $(-\infty, 0] \subseteq \mathbb{C} = \rho(A)$),
while $B_1 := C$ and $B_2 := -C$ are two distinct closed densely defined operators satisfying
$B_1^2 = A = B_2^2$ and $\sigma(B_1) = \sigma(B_2) = \emptyset \subseteq \{\operatorname{Re} \lambda \ge 0\}$.
(More generally, on $H \oplus H$, $\operatorname{diag}(B_0, C)$ and $\operatorname{diag}(B_0, -C)$
show non-uniqueness even when $\sigma(B) \neq \emptyset$.)

#### Verified Counterexample and Amended Theorems (`Papers/arxiv_2504_21396/Uniqueness.lean`)
- **Counterexample (`Papers.arxiv_2504_21396.exists_squareRoot_nonunique_counterexample`)**:
  On the infinite-dimensional separable complex Hilbert space $\ell^2(\mathbb{Z}, \mathbb{C})$
  (`lp (fun _ : ℤ ↦ ℂ) 2`), the bilateral weighted shift
  $(W f)_n = 2^{-\lvert n - 1 \rvert} f_{n - 1}$ is bounded, injective, and quasi-nilpotent
  ($\lVert W^{4m} \rVert \le 2^{-m^2}$). Its unbounded inverse $B_1 = W^{-1}$, its negation
  $B_2 = -W^{-1}$, and $A = B_1^2$ satisfy $A.\mathrm{IsClosed}$, $\overline{D(A)} = H$,
  $(-\infty, 0] \subseteq \rho(A)$, $\overline{D(B_1)} = \overline{D(B_2)} = H$,
  `IsOperatorSquareRoot A B₁`, `IsOperatorSquareRoot A B₂`, and $B_1 \neq B_2$.
- **Repair 1 — Bounded / everywhere-defined operators
  (`Papers.arxiv_2504_21396.operatorSquareRoot_unique_of_domain_eq_top`)**:
  When $D(A) = H$ (`A.domain = ⊤`), $D(B) = H$ holds for every square root $B$ of $A$, so $B$ is
  bounded by the closed graph theorem and $0 \notin \sigma(B^{-1})$. The paper's Dunford–Taylor
  holomorphic functional calculus proof (`ContinuousLinearMap.holoCalc` with $f(z) = z^2$ on
  $\mathbb{C}_+$ and $g(z) = z^{1/2}$ on $\mathbb{C} \setminus (-\infty, 0]$) then goes through
  verbatim on any complex Banach space and proves $B_1 = B_2$.
- **Repair 2 — Unbounded sectorial / numerical-range uniqueness
  (`Papers.arxiv_2504_21396.operatorSquareRoot_unique_of_isAccretive`,
  `Papers.arxiv_2504_21396.operatorSquareRoot_unique_of_numericalRange_subset_firstQuadrant`,
  `Papers.arxiv_2504_21396.operatorSquareRoot_unique_of_upperStrip`)**:
  As noted in the paper after Proposition 3.3 (line 334, citing Kato [Theorem V.3.35]), when an
  unbounded operator $T$ is accretive with $0 \in \rho(T)$, there is a **unique** closed accretive
  square root (`accretiveSqrt_unique`). Rotating by $e^{\mathrm{i} \pi / 4}$, under the hypotheses
  of Proposition 3.3 ($\sigma(A) \cup \overline{W(A)} \subseteq \mathbb{C}_{\operatorname{Im} \ge \delta}$
  with $\delta > 0$), the square root $A^{1/2}$ constructed in Proposition 3.3 is the **unique**
  operator square root of $A$ whose numerical range lies in the closed first quadrant
  (`firstQuadrant`), which suffices for Corollary 3.4, Example 3.5, and Remark 3.6.

## Source & Attribution

- **Title**: *Square Root Operators and the Well-Posedness of Pseudodifferential Parabolic Models of Wave Phenomena*
- **Author(s)**: Matthias Ehrhardt, Jochen Glück, Pavel Petrov, Stefan Tappe
- **Copyright**: Copyright © 2025 Matthias Ehrhardt, Jochen Glück, Pavel Petrov, Stefan Tappe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.21396 (`arXiv:2504.21396v1`); DOI: https://doi.org/10.1016/j.aml.2025.109644; Applied Mathematics Letters 171, Article Number 109644, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized Version**: `arXiv:2504.21396v1` (`arXiv_preprint-2.tex`).
- **Carriers**: All unbounded operators, numerical ranges, resolvents, semigroups, and $L^2$ multiplication operators are formulated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`LinearPMap`, `PaperLib.LinearPMap.numericalRange`, `LinearPMap.IsAccretive`, `LinearPMap.IsSectorialWithAngle`, `TauCeti.Semigroups.ContractionSemigroup`, `TauCeti.Semigroups.IsClassicalSolution`, `TauCeti.Semigroups.IsMildSolution`, `StronglyContinuousSemigroup.balakrishnanInv`, `ContinuousLinearMap.holoCalc`, and `MeasureTheory.l2MultOp` on `MeasureTheory.Lp ℂ 2`).
- **Statement Discrepancies (`## Formalization Notes`)**: Two statement discrepancies in `arXiv:2504.21396v1` are documented in `## Formalization Notes` with Hilbert-space counterexamples and amended theorems:
  1. **Connected components of $\mathbb{C} \setminus \overline{W(A)}$ (Section 3, line 298)**: when $W(A)$ is dense in $\mathbb{C}$, $(\overline{W(A)})^c = \emptyset$ has $0$ connected components (`exists_dense_numericalRange` on `lp (fun _ : ℕ ↦ ℂ) 2`); in general $(\overline{W(A)})^c$ has at most $2$ connected components (`compl_closure_convex_atMostTwo_components`), and every component intersecting $\rho(A)$ lies in $\rho(A)$ (`subset_resolventSet_of_component`).
  2. **Uniqueness of unbounded operator square roots (Proposition 3.1, lines 216–262)**: for unbounded $B$ ($D(B) \neq H$), $0 \in \sigma(B^{-1})$ always holds, blocking the holomorphic square root on $\mathbb{C} \setminus (-\infty, 0]$; moreover, spectral-only uniqueness fails for unbounded densely defined operators (`exists_squareRoot_nonunique_counterexample` on `lp (fun _ : ℤ ↦ ℂ) 2`). Uniqueness is proved both for everywhere-defined operators via the Dunford–Taylor holomorphic functional calculus (`operatorSquareRoot_unique_of_domain_eq_top`) and for general unbounded operators whose square roots are accretive or have numerical range in the first quadrant (`operatorSquareRoot_unique_of_isAccretive`, `operatorSquareRoot_unique_of_numericalRange_subset_firstQuadrant`, `operatorSquareRoot_unique_of_upperStrip`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2504_21396/Basic.lean` | Complex spectral regions (`upperStrip`, `rightHalfPlane`, `openRightHalfPlane`, `firstQuadrant`, `secondQuadrant`, `quarterSector`), `IsOperatorSquareRoot` & `HasSquareRoot` (Definition 3.2), and Kato numerical-range complement geometry (`compl_closure_convex_atMostTwo_components`, `exists_dense_numericalRange`, `subset_resolventSet_of_component`). |
| `Papers/arxiv_2504_21396/ResolventSquares.lean` | Domain, scaling, and spectral mapping identities for operator squares `B.pow 2` (`pow_two_mem_resolventSet_iff`, `spectrum_pow_two_subset_openRightHalfPlane`) and dense domain of $m$-accretive operators (`dense_domain_of_accretive`). |
| `Papers/arxiv_2504_21396/SectorPositivity.lean` | Continuous functional calculus quadratic-form positivity in `quarterSector` (`cfcHom_mem_quarterSector`) and scalar Cayley kernel cutoff positivity (`integral_cutoff_mem_quarterSector`). |
| `Papers/arxiv_2504_21396/CayleyDilation.lean` | Cayley contraction (`cayleyContraction_norm_le_one`), Cayley resolvent factorization (`resolvent_neg_eq_cayley`), and Sz.-Nagy unitary dilation of cutoff Balakrishnan integrals (`inner_integral_cutoff_resolvent_mem_quarterSector`). |
| `Papers/arxiv_2504_21396/AccretiveRoot.lean` | Kato Theorem V.3.35 existence (`exists_accretive_quarterSector_sqrt`) and uniqueness (`accretiveSqrt_unique`) of the $m$-sectorial square root of an accretive unbounded operator via Lumer–Phillips and Balakrishnan fractional powers. |
| `Papers/arxiv_2504_21396/Uniqueness.lean` | Proposition 3.1 counterexample on $\ell^2(\mathbb{Z}, \mathbb{C})$ (`exists_squareRoot_nonunique_counterexample`), everywhere-defined Dunford–Taylor uniqueness (`operatorSquareRoot_unique_of_domain_eq_top`), and unbounded numerical-range uniqueness (`operatorSquareRoot_unique_of_isAccretive`, `operatorSquareRoot_unique_of_numericalRange_subset_firstQuadrant`, `operatorSquareRoot_unique_of_upperStrip`). |
| `Papers/arxiv_2504_21396/Existence.lean` | Proposition 3.3 (`exists_squareRoot_of_upperStrip`, `hasSquareRoot_of_upperStrip`), Corollary 3.4 (`exists_contractionSemigroup_I_smul_squareRoot`), and Section 2 Cauchy-problem well-posedness (`pdpe_classicalSolution_wellPosed`, `pdpe_mildSolution_wellPosed`). |
| `Papers/arxiv_2504_21396/WaveguidePDPE.lean` | Example 3.5 (`selfAdjoint_add_l2MultOp_upperStrip`, `selfAdjoint_add_mult_domain_wellPosed`, `selfAdjoint_add_continuousOn_mult_openDomain_wellPosed`, `selfAdjoint_add_wavenumberSq_domain_wellPosed`), unbounded $L^2(\mathbb{R})$ witness (`l2_real_position_plus_absorptive_nonvacuous`), and Remark 3.6 piecewise-constant range-dependent waveguide propagation (`WaveguidePartition`, `piecewiseStageState`, `piecewiseLocalSolution`, `piecewise_pdpe_subinterval_wellPosed`, `piecewise_selfAdjoint_add_mult_waveguide_wellPosed`). |

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 2 Cauchy problem (`arXiv_preprint-2.tex:166-180`, Eq. (3)) | `Papers.arxiv_2504_21396.pdpe_classicalSolution_wellPosed`, `Papers.arxiv_2504_21396.pdpe_mildSolution_wellPosed` | Source assumes $\mathrm{i}\sqrt{A}$ generates a strongly continuous semigroup $(T_x)_{x \ge 0}$ on a complex Hilbert space $H$; Lean takes `[NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]`, `B : H →ₗ.[ℂ] H`, `S : ContractionSemigroup H`, and `S.toStronglyContinuousSemigroup.generator = (Complex.I • B).restrictScalars ℝ` with zero extra typeclasses or callbacks. | Source asserts existence, uniqueness $u(x) = T_x u_0$, and continuous dependence on $u_0$; Lean proves existence on $D(B)$ (and on all of $H$ for mild solutions), uniqueness for all $x \ge 0$, and uniform contractive stability $\lVert u(x) - v(x) \rVert \le \lVert u_0 - v_0 \rVert$. | `TauCeti.Semigroups.ContractionSemigroup`, `TauCeti.Semigroups.IsClassicalSolution`, `TauCeti.Semigroups.IsMildSolution`, `LinearPMap.restrictScalars`. | Inhabited on infinite-dimensional $L^2(\mathbb{R})$ with unbounded domain via `l2_real_position_plus_absorptive_nonvacuous`; domain $x \ge 0$ guarded explicitly. | `FAITHFUL` |
| Proposition 3.1 (`arXiv_preprint-2.tex:216-262`) | `Papers.arxiv_2504_21396.exists_squareRoot_nonunique_counterexample`, `Papers.arxiv_2504_21396.operatorSquareRoot_unique_of_domain_eq_top`, `Papers.arxiv_2504_21396.operatorSquareRoot_unique_of_isAccretive`, `Papers.arxiv_2504_21396.operatorSquareRoot_unique_of_numericalRange_subset_firstQuadrant`, `Papers.arxiv_2504_21396.operatorSquareRoot_unique_of_upperStrip` | Source assumes closed $A$ on complex Hilbert $H$ with $(-\infty, 0] \subseteq \rho(A)$ and closed $B$ with $B^2 = A$ and $\sigma(B) \subseteq \{\operatorname{Re} \lambda \ge 0\}$; Lean repairs this via either `A.domain = ⊤` (on any complex Banach space `X`) or sectorial numerical-range hypotheses (`IsAccretive` or `numericalRange ⊆ firstQuadrant` under `upperStrip δ`). | Source claims $B_1 = B_2$; Lean disproves the literal unbounded spectral-only statement on $\ell^2(\mathbb{Z}, \mathbb{C})$ (`B₁ ≠ B₂` with dense domains) and proves `B₁ = B₂` in both repaired regimes. | `IsOperatorSquareRoot`, `rightHalfPlane`, `openRightHalfPlane`, `firstQuadrant`, `ContinuousLinearMap.holoCalc`, `LinearPMap.IsAccretive`, `lp`. | Counterexample satisfies all standing Hilbert-space, closedness, dense-domain, and resolvent hypotheses; amended theorems instantiated on unbounded $L^2(\mathbb{R})$ operators. | `AMENDED (counterexample & repair in ## Formalization Notes)` |
| Definition 3.2 (`arXiv_preprint-2.tex:283-288`, square root of an operator) | `Papers.arxiv_2504_21396.IsOperatorSquareRoot`, `Papers.arxiv_2504_21396.HasSquareRoot` | Source defines square roots for closed $A$ on complex Hilbert $H$; Lean defines `IsOperatorSquareRoot A B` and `HasSquareRoot A` more generally on any complex normed space `[NormedAddCommGroup X] [NormedSpace ℂ X]`. | Source requires $B$ closed, $B^2 = A$, and $\sigma(B) \subseteq \{\operatorname{Re} \lambda \ge 0\}$; Lean matches verbatim via `B.IsClosed ∧ B.pow 2 = A ∧ B.spectrum ⊆ rightHalfPlane`. | `LinearPMap.IsClosed`, `LinearPMap.pow`, `LinearPMap.spectrum`, `rightHalfPlane`. | Paired with `_def` and `_iff` lemmas; $B^2$ uses canonical `LinearPMap.pow 2`. | `GENERALIZES` |
| Numerical-range convexity & complement components (`arXiv_preprint-2.tex:293-298`) | `PaperLib.LinearPMap.convex_numericalRange`, `Papers.arxiv_2504_21396.compl_closure_convex_atMostTwo_components`, `Papers.arxiv_2504_21396.exists_dense_numericalRange`, `Papers.arxiv_2504_21396.subset_resolventSet_of_component` | Source considers closed $A$ on complex Hilbert $H$; Lean proves component count $\le 2$ for any convex $K \subseteq \mathbb{C}$ and resolvent propagation for any `A : H →ₗ.[ℂ] H` on a complete complex inner product space without even requiring `A.IsClosed` upfront. | Source states $W(A)$ is convex, $(\overline{W(A)})^c$ has $1$ or $2$ components, and any component meeting $\rho(A)$ lies in $\rho(A)$; Lean disproves the omission of $0$ components via dense $W(A)$ on $\ell^2(\mathbb{N}, \mathbb{C})$ and proves $\le 2$ components plus full component propagation into $\rho(A)$. | `PaperLib.LinearPMap.numericalRange`, `connectedComponentIn`, `LinearPMap.resolventSet`, `MeasureTheory.lpDiagonalOp`. | Counterexample is closed and densely defined on $\ell^2(\mathbb{N}, \mathbb{C})$; unit-norm condition $\lVert f \rVert = 1$ matches source inner-product linearity convention (anti-linear in first argument, linear in second). | `AMENDED (counterexample & repair in ## Formalization Notes)` |
| Kato $m$-sectorial square root (`arXiv_preprint-2.tex:317-334`, citing Kato V.3.35) | `Papers.arxiv_2504_21396.exists_accretive_quarterSector_sqrt`, `Papers.arxiv_2504_21396.accretiveSqrt_unique` | Source applies Kato Theorem V.3.35 to $m$-accretive $-\mathrm{i} A$ on complex Hilbert $H$; Lean assumes `[NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]`, `T.IsAccretive`, and `(0 : ℂ) ∈ T.resolventSet`. | Source uses existence and accretive uniqueness of closed $C$ with $C^2 = T$, $W(C) \subseteq \{\lvert \arg z \rvert \le \pi/4\}$, and $\sigma(C) \subseteq \overline{W(C)}$; Lean proves existence of closed $C$ with `C.pow 2 = T`, `0 ∈ C.resolventSet`, `numericalRange C ⊆ quarterSector`, `C.spectrum ⊆ _root_.closure (numericalRange C)`, plus uniqueness among all closed accretive square roots. | `LinearPMap.IsAccretive`, `quarterSector`, `StronglyContinuousSemigroup.balakrishnanInv`, `OperatorDilation.szNagy_unitary_dilation`, `cfcHom`. | `quarterSector` proved equal to `{z \| \|z.arg\| ≤ π / 4}` including $z = 0$ (`mem_quarterSector_iff_abs_arg_le`), guarding `Complex.arg 0 = 0`. | `FAITHFUL` |
| Proposition 3.3 (`arXiv_preprint-2.tex:302-332`) | `Papers.arxiv_2504_21396.exists_squareRoot_of_upperStrip`, `Papers.arxiv_2504_21396.hasSquareRoot_of_upperStrip` | Source assumes $A$ closed on complex Hilbert $H$ and $\sigma(A) \cup \overline{W(A)} \subseteq \mathbb{C}_{\operatorname{Im} \ge \delta}$ for $\delta > 0$; Lean assumes `0 < δ` and `A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ` on `H` (deriving `0 ∈ A.resolventSet` and hence `A.IsClosed` automatically). | Source concludes $A$ has a square root $B$ with $\sigma(B), W(B)$ in the first quadrant and $\sigma(B) \subseteq \overline{W(B)}$; Lean proves `IsOperatorSquareRoot A B`, `B.spectrum ⊆ firstQuadrant`, `numericalRange B ⊆ firstQuadrant`, `B.spectrum ⊆ _root_.closure (numericalRange B)`, and `0 ∈ B.resolventSet`. | `upperStrip`, `firstQuadrant`, `IsOperatorSquareRoot`, `HasSquareRoot`. | Jointly inhabited on genuinely unbounded operator $A = y + (1 + \mathrm{i})$ on $L^2(\mathbb{R})$ (`l2_real_position_plus_absorptive_nonvacuous`). | `GENERALIZES` |
| Corollary 3.4 (`arXiv_preprint-2.tex:344-352`) | `Papers.arxiv_2504_21396.exists_contractionSemigroup_I_smul_squareRoot`, `Papers.arxiv_2504_21396.exists_contractionSemigroup_I_smul_of_firstQuadrant` | Source assumes the hypotheses of Proposition 3.3 on complex Hilbert $H$; Lean assumes `0 < δ` and `A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ` (and also provides the standalone theorem for any $B$ with `numericalRange B ⊆ firstQuadrant` and `0 ∈ B.resolventSet`). | Source concludes $\mathrm{i} A^{1/2}$ generates a contractive $C_0$-semigroup on $H$; Lean proves existence of `S : ContractionSemigroup H` with `IsComplexLinear` and generator `(Complex.I • B).restrictScalars ℝ` (`complexGenerator = Complex.I • B`). | `TauCeti.Semigroups.ContractionSemigroup`, `StronglyContinuousSemigroup.IsComplexLinear`, `StronglyContinuousSemigroup.complexGenerator`. | Connects directly to Proposition 3.3, `operatorSquareRoot_unique_of_upperStrip`, and Section 2 Cauchy problem theorems. | `FAITHFUL` |
| Example 3.5 (`arXiv_preprint-2.tex:355-381`) | `Papers.arxiv_2504_21396.selfAdjoint_add_l2MultOp_upperStrip`, `Papers.arxiv_2504_21396.selfAdjoint_add_mult_domain_wellPosed`, `Papers.arxiv_2504_21396.selfAdjoint_add_continuousOn_mult_openDomain_wellPosed`, `Papers.arxiv_2504_21396.selfAdjoint_add_wavenumberSq_domain_wellPosed` | Source assumes $H = L^2(\Omega)$ ($\Omega \subseteq \mathbb{R}^n$), self-adjoint $L$, bounded measurable (or continuous) $m \colon \Omega \to \mathbb{C}$ with $\operatorname{Im} m(\omega) \ge \delta > 0$ (and $m = k^2$ with positive bounded-away-from-zero real/imaginary parts); Lean proves the result on arbitrary `(α, μ)` under `AEMeasurable` and essential bounds, plus explicit specializations on `Lp ℂ 2 (volume.restrict Ω)` for measurable $m$, `ContinuousOn` $m$ on open $\Omega$, and $m = k^2$. | Source concludes $D(A) = D(L)$, $\sigma(A) \cup \overline{W(A)} \subseteq \mathbb{C}_{\operatorname{Im} \ge \delta}$, and applicability of Proposition 3.3 and Corollary 3.4; Lean proves `A.domain = L.domain`, `A.IsClosed`, `A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ`, and existence of the first-quadrant square root and contractive $C_0$-semigroup. | `IsSelfAdjoint`, `MeasureTheory.l2MultOp`, `MeasureTheory.Lp`, `EuclideanSpace`, `upperStrip`. | Verified non-vacuous on infinite-dimensional $L^2(\mathbb{R})$ with $D(A) \neq L^2(\mathbb{R})$ (`l2_real_position_plus_absorptive_nonvacuous`). | `GENERALIZES` |
| Remark 3.6 (`arXiv_preprint-2.tex:384-391`, piecewise-constant waveguide) | `Papers.arxiv_2504_21396.WaveguidePartition`, `Papers.arxiv_2504_21396.piecewiseStageState`, `Papers.arxiv_2504_21396.piecewiseLocalSolution`, `Papers.arxiv_2504_21396.piecewise_pdpe_subinterval_wellPosed`, `Papers.arxiv_2504_21396.piecewise_selfAdjoint_add_mult_waveguide_wellPosed` | Source partitions $[0, L]$ into $N$ subintervals $[x_{j-1}, x_j]$ ($x_0 = 0, x_N = L$) with stagewise medium coefficient $m_j(y) = k_j^2(y)$; Lean models `WaveguidePartition N L` (instantiated via `WaveguidePartition.uniform`) and stage potentials `m : Fin N → EuclideanSpace ℝ (Fin n) → ℂ` satisfying Example 3.5 on `Ω`. | Source states the Cauchy problem can be solved piecewise on $[x_{j-1}, x_j]$; Lean constructs interface states `piecewiseStageState` and local solutions `piecewiseLocalSolution`, proving stagewise mild/classical Cauchy existence and uniqueness, interface continuity at $x_j$, and end-to-end contractive stability $\lVert u(x_i) - v(x_i) \rVert \le \lVert u_0 - v_0 \rVert$. | `WaveguidePartition`, `TauCeti.Semigroups.ContractionSemigroup`, `TauCeti.Semigroups.IsMildSolution`, `TauCeti.Semigroups.IsClassicalSolution`. | `WaveguidePartition.uniform` guards $N > 0$ and $L \ge 0$; subinterval offsets $x - x_{j-1} \ge 0$ verified via `step_nonneg`. | `FAITHFUL` |

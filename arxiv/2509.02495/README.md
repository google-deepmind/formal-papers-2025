# Probabilistically Stable Revision and Comparative Probability: A Representation Theorem and Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2509.02495v1` in `namespace Papers.arxiv_2509_02495`. Every
formalizable mathematical definition, lemma, proposition, theorem, corollary, observation, and
concrete mathematical example in Sections 2–5 of `arXiv:2509.02495v1` is formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations
and zero custom axioms.

## Formalization Notes

The items below record places where a compiled statement in Krzysztof Mierzewski, *Probabilistically
stable revision and comparative probability: a representation theorem and applications*
(`arXiv:2509.02495v1`, `main.tex`) omits a boundary hypothesis or
requires an adjusted formulation. Each item is accompanied by a compiling finite-state
counterexample to the literal formulation and the corresponding sharp amended theorem in
`namespace Papers.arxiv_2509_02495`.

1. **Section 3.4, Proposition 14 (`main.tex:471–490`, `arXiv:2509.02495v1`) and
   Section 3.5, Proposition 17 (`main.tex:650–656`, `arXiv:2509.02495v1`) —
   Inclusion and nonemptiness conditions in the characterization of $\tau_t(\mu_A)$ and $\sigma(A)$**:
   - In Proposition 14, the equivalence $B = \tau_t(\mu_A)$ iff `(i)` and `(ii)`
     omits the subset requirement $B \subseteq A$ as well as nonemptiness $B \neq \emptyset$ and
     $X \neq \emptyset$ in `(ii)`: on `Fin 2` with regular $\mu = (1/3, 2/3)$ at $t = 1/2$, taking
     $A = \{0\}$ and $B = \{1\}$ satisfies `(i)` ($\mu(1) = 2/3 > 1/3 = \mu(A \setminus B)$) and
     `(ii)` vacuously (since $B$ has no nonempty proper subsets), whereas
     $\tau_{1/2}(\mu_A) = \{0\} \neq B$ (`counterexample_prop_stab1_not_subset` in
     [`SelectionGeometry.lean`](Papers/arxiv_2509_02495/SelectionGeometry.lean)); and taking $A = \{0\}$, $B = \emptyset$
     satisfies `(i)` and `(ii)` vacuously while $\tau_{1/2}(\mu_A) = \{0\} \neq \emptyset$
     (`counterexample_prop_stab1_empty` in [`SelectionGeometry.lean`](Papers/arxiv_2509_02495/SelectionGeometry.lean)).
     Similarly, Proposition 17 omits $A \neq \emptyset \to B \neq \emptyset$ and
     $X \neq \emptyset$ in `(ii')` (`counterexample_prop_stab2_empty`).
   - **Amended statements**: `tauRule_condProbDist_eq_iff`, `stableRevisionOp_eq_iff`, and
     `sel_apply_eq_iff_of_s1_s4` in [`SelectionGeometry.lean`](Papers/arxiv_2509_02495/SelectionGeometry.lean).

2. **Section 3.4, Summary of Fixed-Odds Region Characterization (`main.tex:531–532` vs Observation
   16 at `main.tex:504–506`, `arXiv:2509.02495v1`) — Support agreement on boundary
   distributions**:
   - While Observation 16 (`main.tex:504–506`) includes the equal-support requirement
     ($\mu(\omega) = 0 \iff \rho(\omega) = 0$), the unlabelled summary bullet at `main.tex:531–532`
     states that two distributions are revision-equivalent iff they belong to the same open region
     of the fixed-odds hyperplane arrangement without repeating the equal-support condition. On
     `Fin 3` at $t = 1/2$, $\mu = (2/3, 1/3, 0)$ and $\rho = (4/7, 2/7, 1/7)$ satisfy the same
     strict fixed-odds inequalities across all disjoint nonempty event pairs (`SameFixedOddsRegion`),
     yet have distinct supports (`¬ SameSupport μ ρ`) and distinct revision operators
     (`counterexample_sameFixedOddsRegion_not_revisionEquiv` in
     [`SelectionGeometry.lean`](Papers/arxiv_2509_02495/SelectionGeometry.lean)).
   - **Amended statements**: `revisionEquiv_iff_sameFixedOddsRegion_and_sameSupport` (and
     `revisionEquiv_iff_sameFixedOddsRegion_of_isRegularProbDist` for regular distributions) in
     [`SelectionGeometry.lean`](Papers/arxiv_2509_02495/SelectionGeometry.lean).

3. **Section 3.6, Dominance Property `(M4)` (`main.tex:737`, `arXiv:2509.02495v1`) — Disjointness
   side condition $v_2 \notin X$**:
   - Item `(M4)` states that if there exist $X \subseteq \Omega$ and $\omega \in \Omega$ with
     $\omega \not\succ_\sigma X \cup \{v_1\}$ and $\omega \succ_\sigma X \cup \{v_2\}$, then
     $v_1 \succ_\sigma \{v_2\}$. When $v_2 \in X$, $X \cup \{v_2\} = X$ absorbs $v_2$: on `Fin 3`
     with regular $\mu = (11/23, 2/23, 10/23)$ at $t = 1/2$, taking $v_1 = 1$, $v_2 = 2$,
     $X = \{2\}$, and $\omega = 0$ gives $0 \not\succ_\sigma X \cup \{1\} = \{1, 2\}$
     ($11/23 < 12/23$) and $0 \succ_\sigma X \cup \{2\} = \{2\}$ ($11/23 > 10/23$), while
     $1 \not\succ_\sigma \{2\}$ since $2/23 < 10/23$ (`counterexample_selM4Naive` in
     [`SelectionGeometry.lean`](Papers/arxiv_2509_02495/SelectionGeometry.lean)).
   - **Amended statements**: `SelM4` (including $v_2 \notin X$), `selM4_stableRevisionOp` in
     [`SelectionGeometry.lean`](Papers/arxiv_2509_02495/SelectionGeometry.lean), and `selM4_of_s1_s2_scott` in
     [`SelectionOrder.lean`](Papers/arxiv_2509_02495/SelectionOrder.lean).

4. **Section 4.3, Footnote 14 (`main.tex:1084`, `arXiv:2509.02495v1`) — Derivation of `(S5)`
   requires `(S3)` and `(S4)` in addition to `(S1)`, `(S2)`, and `(Scott)`**:
   - Footnote 14 remarks that `(S1)`, `(S2)`, and `(Scott)` on $\succcurlyeq^\ast_\sigma$ entail
     `(M1)`–`(M4)`, `(Sc)`, and `(S5)`. Whereas `(M1)`–`(M4)` and `(Sc)` depend only on singleton
     selections $\sigma(X \cup \{\omega\}) = \{\omega\}$ (`selM1_of_s1_s2_scott`–`selSc_of_s1_s2_scott`),
     `(S5)` constrains multi-element selections: on `Fin 5`, modifying the identity selection
     function (induced by the uniform distribution at $t = 1/2$) on $\{0, 1, 2, 3\} \mapsto \{0, 1\}$
     and $\{2, 3, 4\} \mapsto \{2, 3\}$ preserves `(S1)`, `(S2)`, and `SatisfiesSelScott` while
     violating `(S5)` on $A = \{0, 1\}$, $B = \{2, 3\}$, $C = \{4\}$
     (`counterexample_s1_s2_scott_not_selS5` in [`SelectionOrder.lean`](Papers/arxiv_2509_02495/SelectionOrder.lean)).
   - **Formalized statement**: `selS5_of_s1_s4_scott` in [`SelectionOrder.lean`](Papers/arxiv_2509_02495/SelectionOrder.lean).

5. **Section 4.5, Proposition 35 (`main.tex:1209–1223`, `arXiv:2509.02495v1`) —
   Arbitrary versus asymmetric relations in order minimization**:
   - Proposition 35 states that on a finite set $\Omega$, `(1)`
     $\sigma(X) \subseteq X$, `(2)` $\sigma(\bigcup_i X_i) \subseteq \bigcup_i \sigma(X_i)$, and
     `(3)` $\bigcap_i \sigma(X_i) \subseteq \sigma(\bigcup_i X_i)$ are equivalent to
     $\sigma(X) = \min_R(X)$ for an *asymmetric* binary relation $R$. Conditions `(1)`–`(3)`
     characterize $\min_R$ for an *arbitrary* binary relation $R$, whereas asymmetry of $R$
     additionally requires $\sigma(\{x, y\}) \neq \emptyset$ for all $x, y \in \Omega$: on `Fin 2`,
     $\sigma := \mathrm{minOrder}(\cdot \neq \cdot)$ satisfies `(1)`–`(3)` with
     $\sigma(\{0, 1\}) = \emptyset$ and admits no asymmetric representing relation
     (`counterexample_minimop_asymm` in [`FishburnMinimization.lean`](Papers/arxiv_2509_02495/FishburnMinimization.lean)).
   - **Amended statements**: `exists_minOrder_eq_iff` and `exists_asymm_minOrder_eq_iff` in
     [`FishburnMinimization.lean`](Papers/arxiv_2509_02495/FishburnMinimization.lean).

6. **Section 4.7, Threshold-Interval Observation (`main.tex:1528–1534`, `arXiv:2509.02495v1`) —
   Odds-ratio bounds versus threshold probabilities and zero dominated mass**:
   - With $r_\omega = \min\{\mu(X) \mid X \succeq_\sigma \{\omega\}\}$ and
     $\ell_\omega = \max\{\mu(X) \mid \omega \succ_\sigma X\}$, the expressions
     $\alpha = \max_{\omega \in \Omega} (\mu(\omega) / r_\omega)$ and
     $\beta = \min\{\mu(\omega) / \ell_\omega \mid \ell_\omega > 0\}$ bound the odds ratio
     $q / (1 - q)$ rather than the threshold probability $q \in [1/2, 1)$ directly (in particular
     $\alpha \ge 1$ always by `one_le_lowerThresholdOdds`, whereas thresholds lie in $[1/2, 1)$),
     and states with $\ell_\omega = 0$ (which dominate only $\emptyset$) impose no upper bound on
     $q / (1 - q)$. Both points are witnessed on `Fin 2` by regular $\mu = (2/3, 1/3)$ at $t = 1/2$,
     where $\ell_1 = 0$, $\alpha = 1$, $\beta = 2$, and the threshold set in $[1/2, 1)$ is
     $[1/2, 2/3)$ rather than $[\alpha, \beta)$ (`counterexample_threshold_interval_odds_vs_prob` in
     [`GeneralThreshold.lean`](Papers/arxiv_2509_02495/GeneralThreshold.lean)).
   - **Amended statements**: `representsSelection_threshold_set_eq_Ico` ($[\alpha / (\alpha + 1),
     \beta / (\beta + 1))$ when a nonempty dominated event exists) and
     `representsSelection_threshold_set_eq_Ico_one` ($[\alpha / (\alpha + 1), 1)$ otherwise) in
     [`GeneralThreshold.lean`](Papers/arxiv_2509_02495/GeneralThreshold.lean).

7. **Section 5.2, Definition of $\sigma$-Depth (`main.tex:1640–1642`, `arXiv:2509.02495v1`) —
   Stabilization step $\sigma^{n+1}(A) = \sigma^n(A)$ versus fixed point $\sigma^n(A) = A$**:
   - `main.tex:1640` writes $d(A) := \min\{n \in \mathbb{N} \mid \sigma^n(A) = A\}$ and pairs it at
     `main.tex:1642` with the typicality formula
     $\neg \mathsf{K}(\nabla^{n-1}\varphi \to \nabla^n\varphi) \wedge \mathsf{K}(\nabla^n\varphi \to
     \nabla^{n+1}\varphi)$. Because $\sigma^0(A) = A$, $\min\{n \in \mathbb{N} \mid \sigma^n(A) =
     A\} = 0$ for every $A$, and for $n \ge 1$ under `(S2)` ($\sigma(X) \subseteq X$) one has
     $\sigma^n(A) = A \iff \sigma(A) = A$ (`iterate_eq_self_iff_of_selS2` and
     `nonRationalizableDist_no_pos_iter_univ` in [`Applications.lean`](Papers/arxiv_2509_02495/Applications.lean)).
   - **Amended statements**: Defining stabilization depth as
     `sigmaDepth σ A := sInf {n : ℕ | σ^[n + 1] A = σ^[n] A}` ($\min\{n \in \mathbb{N} \mid
     \sigma^{n+1}(A) = \sigma^n(A)\}$), the descending chain stabilizes on every finite $\Omega$
     under `(S2)` (`exists_sigma_iter_eq_of_selS2`) and matches the typicality formula at
     `main.tex:1642` (`typFormula_hasDepth_iff` in [`Applications.lean`](Papers/arxiv_2509_02495/Applications.lean)).

8. **Section 5.6, Definition of `(WARP)` (`main.tex:1797–1799`, `arXiv:2509.02495v1`) —
   Antisymmetry versus asymmetry of revealed set preference $R_\sigma$**:
   - `main.tex:1798` defines `(WARP)` as asymmetry of $R_\sigma$ (where $X R_\sigma Y \iff
     \exists Z, Y \subseteq Z \wedge \sigma(Z) = X$) and states at `main.tex:1810` that `(WARP)`,
     `(RIIA)`, and set-rationalizability are equivalent. Under `(S2)` ($\sigma(Z) \subseteq Z$),
     every selected set satisfies $\sigma(Z) R_\sigma \sigma(Z)$ (`revealedSetPref_self_of_selS2`),
     so literal asymmetry fails for every selection function satisfying `(S2)`, including the
     identity choice function on `Fin 2`, which satisfies `(RIIA)` and is set-rationalizable
     (`counterexample_warp_literal_asymm` in [`ChoiceRevealedPref.lean`](Papers/arxiv_2509_02495/ChoiceRevealedPref.lean)).
   - **Formalized statement**: Formulating `(WARP)` as antisymmetry ($X \neq Y \to X R_\sigma Y \to
     \neg Y R_\sigma X$, `SatisfiesWARP`) yields the three-way equivalence `satisfiesWARP_tfae` in
     [`ChoiceRevealedPref.lean`](Papers/arxiv_2509_02495/ChoiceRevealedPref.lean).

9. **Section 5.6, Cumulative Utility Representation of Strong Set Preference $\gg_\sigma$
   (`main.tex:1837`, `arXiv:2509.02495v1`) — Failure of multi-element additive utility equivalence**:
   - `main.tex:1837` characterizes representable selection functions via `(Dominance-Stability)`
     together with an additive utility assignment satisfying
     $A \gg_\sigma B \iff \sum_{a \in A} u(a) > \frac{t}{1 - t} \sum_{b \in B} u(b)$ across subsets
     $A, B \subseteq \Omega$. For multi-element $A$, $A \gg_\sigma B$ ($\sigma(A \cup B) \subseteq
     A \setminus B$) is not upward-monotone in $A$: on `Fin 3` with regular $\mu = (3/11, 3/11,
     5/11)$ and $t = 1/2$, $A = \{0, 1\}$ and $B = \{2\}$ satisfy $\mu(A) = 6/11 > 5/11 = \mu(B)$,
     yet $\sigma_{\mu, 1/2}(A \cup B) = \{0, 1, 2\} \not\subseteq A$, and no nonnegative function
     $u : \mathrm{Fin}\,3 \to \mathbb{R}$ represents $\gg_\sigma$ across nonempty disjoint events
     (`counterexample_strongSetPref_additive_utility` in
     [`ChoiceRevealedPref.lean`](Papers/arxiv_2509_02495/ChoiceRevealedPref.lean)).
   - **Formalized statement**: Restricting the utility equivalence to singleton comparisons
     $\{\omega\} \gg_\sigma B \iff u(\omega) > \frac{t}{1 - t} \sum_{b \in B} u(b)$ ($\omega \notin
     B$, $u > 0$) together with `(S4)` and `(Dominance-Stability)` characterizes regular
     $t$-representability (`isRegularRepresentableSelection_iff_dominanceStable_singleton_util` in
     [`ChoiceRevealedPref.lean`](Papers/arxiv_2509_02495/ChoiceRevealedPref.lean)).

10. **Section 5.8, Example (`main.tex:1969–1972`, `arXiv:2509.02495v1`) — Self-exclusion and
    consistent-intersection guards in Douven's self-undermining rule**:
    - `main.tex:1971` summarizes a family $\mathcal{G} \subseteq \mathfrak{A}$ as probabilistically
      self-undermining at threshold $t$ when for all $X \in \mathcal{G}$, $\mu(X) > t$ and there
      exists $n \in \mathbb{N}$ such that $\mu(X \mid \bigcap_{i=1}^k Y_i) \le t$ for any collection
      $\{Y_i\}_{i \le k} \subseteq \mathcal{G}$ of at least $n$ propositions in $\mathcal{G}$. On a
      finite algebra $\mathcal{P}(\Omega)$, omitting existence of a positive-measure intersection of
      at least $n$ members allows $n > \lvert \mathcal{G} \rvert$ to satisfy the universal condition
      vacuously for $\mathcal{G} = \{H\}$; and writing $Y \subseteq \mathcal{G}$ rather than
      $Y \subseteq \mathcal{G} \setminus \{X\}$ (cf. Douven 2002, Defs. 4.1 & 5.1) allows $X \in Y$,
      forcing $\mu(X \mid \bigcap Y) = 1 > t$ on every positive-measure intersection for $t < 1$ and
      preventing the 3-ticket lottery family on uniform `Fin 3` ($t = 3/5$) from being
      self-undermining (`counterexample_douven_literal` in
      [`ChoiceRevealedPref.lean`](Papers/arxiv_2509_02495/ChoiceRevealedPref.lean)).
    - **Amended statements**: `IsSelfUndermining` and `douvenAccepts`, validated on tautologies
      (`douvenAccepts_univ`) and 3-ticket lottery propositions
      (`lottery3_isSelfUndermining_and_not_douvenAccepts` in
      [`ChoiceRevealedPref.lean`](Papers/arxiv_2509_02495/ChoiceRevealedPref.lean)).

11. **Section 5.6, Choice Axiom $(\gamma)$ (`main.tex:1749`, `arXiv:2509.02495v1`) — Literal
    transcription `ChoiceGamma` versus standard Sen's $(\gamma)$**:
    - `ChoiceGamma` in [`ChoiceRevealedPref.lean`](Papers/arxiv_2509_02495/ChoiceRevealedPref.lean) transcribes
      `main.tex:1749` literally as $\sigma(\bigcap_i X_i) \subseteq \sigma(\bigcup_i X_i)$, a
      condition that fails even for linear-order maximization (and fails for `stableRevisionOp`, as
      witnessed by `alphaCounterexampleDist_fails_alpha_gamma_riia`).
    - By contrast, standard Sen's $(\gamma)$, $\bigcap_i \sigma(X_i) \subseteq
      \sigma(\bigcup_i X_i)$, is formalized as `SelInterSubUnion` and holds for
      `stableRevisionOp` (`selInterSubUnion_stableRevisionOp`).

12. **Section 5.1, Boolean Scheme $\mathsf{(S[}t\mathsf{])}_n$ (`main.tex:1598–1608`, `arXiv:2509.02495v1`) —
    Irreflexivity guard in the equivalence with $\mathsf{(Scott[}k\mathsf{])}$ for general relations**:
    - `SatisfiesBooleanScottT` and `SatisfiesBooleanRatioScott` in
      [`Applications.lean`](Papers/arxiv_2509_02495/Applications.lean) match `main.tex:1598–1605`
      literally, assigning $\bowtie_0 := \not\prec$ (`SelDomWeak σ` resp. `¬ rel (B i) (A i)`)
      whenever $f(i) = 0$. For selection dominance, `SelDomStrict` is unconditionally irreflexive
      (`selDomStrict_irrefl`), so `satisfiesBooleanScottT_iff_satisfiesScottT` holds unconditionally
      (by padding any strict $f(i)=0$ entry with $(A_i, A_i)$ and $(B_i, B_i)$).
    - For a general comparative ratio relation `rel`, `SatisfiesBooleanRatioScott` unconditionally
      entails `SatisfiesRatioScott` (`SatisfiesBooleanRatioScott.satisfiesRatioScott`), and both
      hold unconditionally for any $p/q$-representable `rel` with $q > 0$
      (`satisfiesBooleanRatioScott_of_ratioRepresents`). However, the converse equivalence with
      `SatisfiesRatioScott` requires irreflexivity ($\forall X,\, \neg (X \succ X)$): on `Fin 2`
      at $p = 2, q = 1$, a relation with $\{0\} \succ \{0\}$ satisfies `SatisfiesRatioScott`
      while failing `SatisfiesBooleanRatioScott` (`counterexample_ratioScott_not_booleanRatioScott`).
    - **Amended statement**: `satisfiesBooleanRatioScott_iff_satisfiesRatioScott` (with explicit
      irreflexivity hypothesis `∀ X, ¬ rel X X`) in
      [`Applications.lean`](Papers/arxiv_2509_02495/Applications.lean).

13. **Routine domain and boundary guards relative to literal displays in `main.tex`**:
    - **Nonemptiness and strict threshold $t < 1$ in stability and Lockean consequence
      (`main.tex:135, 386`, `arXiv:2509.02495v1`)**: The literal display of $(\mu, t)$-stability
      at `main.tex:135` omits $X \neq \emptyset$ (under which $\emptyset$ would be vacuously stable,
      contradicting consistency of belief sets at `main.tex:106, 152`), and both `main.tex:135`
      and `main.tex:386` allow $t \in [0.5, 1]$ resp. $t \in [0, 1]$ despite using strict
      inequalities ($> t$). Accordingly, `IsProbStable` in [`Defs.lean`](Papers/arxiv_2509_02495/Defs.lean)
      conjoins `X.Nonempty`, and stability theorems together with `isSystemO_lockeanConseq` in
      [`NonmonotonicLogic.lean`](Papers/arxiv_2509_02495/NonmonotonicLogic.lean) assume $t < 1$.
    - **Nonemptiness $(A \cup B) \neq \emptyset$ in dominance and strong set preference
      (`main.tex:1125, 1156, 1833`, `arXiv:2509.02495v1`)**: When $A = B = \emptyset$,
      $\sigma(\emptyset) = \emptyset \subseteq \emptyset^c$ and $\sigma(\emptyset) \subseteq
      \emptyset \setminus \emptyset$ hold vacuously while $\mu(\emptyset) < \mu(\emptyset)$ fails.
      Accordingly, `eventProb_lt_of_sel_union_subset_compl`, `eventProb_lt_of_sel_union_subset_diff`,
      and `SelDominates` in [`FishburnMinimization.lean`](Papers/arxiv_2509_02495/FishburnMinimization.lean),
      as well as `StrongSetPref` in [`ChoiceRevealedPref.lean`](Papers/arxiv_2509_02495/ChoiceRevealedPref.lean),
      conjoin `(A ∪ B).Nonempty`.
    - **Subset guard $X \subseteq Z$ in set-rationalizability (`main.tex:1789` vs `1792`,
      `arXiv:2509.02495v1`)**: The displayed biconditional at `main.tex:1789` omits $X \subseteq Z$,
      which is stated explicitly in the accompanying prose at `main.tex:1792` (*"selects, from each
      set $Z$, exactly the (unique) undominated subset among those in $Z$"*); `IsSetRationalizable`
      in [`ChoiceRevealedPref.lean`](Papers/arxiv_2509_02495/ChoiceRevealedPref.lean) includes `X ⊆ Z`.
    - **Nonempty index family in `ChoiceGamma` (`main.tex:1749`, `arXiv:2509.02495v1`)**: An empty
      index set $I = \emptyset$ yields $\bigcap_{i \in \emptyset} X_i = \Omega$ and
      $\bigcup_{i \in \emptyset} X_i = \emptyset$, trivializing $(\gamma)$ to $\sigma(\Omega)
      \subseteq \sigma(\emptyset)$; `ChoiceGamma` in
      [`ChoiceRevealedPref.lean`](Papers/arxiv_2509_02495/ChoiceRevealedPref.lean) takes `[Nonempty I]`.
    - **Nonemptiness guards in `IsDominanceStable` (`main.tex:1833, 1842`, `arXiv:2509.02495v1`)**:
      Matching `main.tex:1842` (*"any nonempty subset of the selected options is strongly preferred
      to any subset of non-selected options"*), `IsDominanceStable` in
      [`ChoiceRevealedPref.lean`](Papers/arxiv_2509_02495/ChoiceRevealedPref.lean) restricts `A` to
      `A.Nonempty` and includes `X.Nonempty → S.Nonempty` (preventing `S = ∅` from being
      vacuously dominance-stable for nonempty `X`).

## Source & Attribution

- **Title**: *Probabilistically stable revision and comparative probability: a representation theorem and applications*
- **Author(s)**: Krzysztof Mierzewski
- **Copyright**: Copyright © 2025 Krzysztof Mierzewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02495 (`arXiv:2509.02495v1`); arXiv cs.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

All mathematical results in Sections 2–5 are stated on shared upstream carriers from `Mathlib` and
`PaperLib` under standard Lean axioms:

- **Finite probability distributions**: `ProbabilityTheory.IsProbDist` from
  `PaperLib.Probability.ProbabilityMassFunction.Basic` (bridged upstream to `PMF` and
  `Convexity.StdSimplex`), together with `Convex ℝ` from `Mathlib.Analysis.Convex.Basic`.
- **Linear feasibility and transposition**: Fourier–Motzkin feasibility duality
  `Matrix.exists_mulVec_le_iff_not_exists_dual` from
  `PaperLib.Optimization.IntegerProgramming.Basic`, from which Motzkin's transposition theorem is
  proved unconditionally over `ℚ` and `ℝ` (`motzkin_transposition_rat`, `motzkin_transposition`).
- **Propositional syntax and semantics**: `PropositionalLogic.PropFormula`, `truthSet`, `Entails`,
  and `SemEquiv` from `PaperLib.Logic.Propositional.Basic`.
- **Shannon entropy and Kullback–Leibler divergence**: `InformationTheory.finiteShannonEntropy`
  from `PaperLib.InformationTheory.Entropy.Tsallis`, `InformationTheory.discreteKLDiv` from
  `PaperLib.InformationTheory.Entropy.Shannon`, and extended divergence
  `InformationTheory.klDivWithTop` from `PaperLib.InformationTheory.KullbackLeibler.ExtendedDiscrete`.

Minor implicit boundary hypotheses and repaired side conditions in `arXiv:2509.02495v1` (verified
with finite-state counterexamples alongside sharp amended theorems) are documented in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`main.tex`) | Module | Key declarations (`namespace Papers.arxiv_2509_02495`) |
|:--- |:--- |:--- |
| Section 2 (`120–226`): Probabilistic stability, Leitgeb's $\tau$-rule, and tracking Bayesian conditioning | [`Defs.lean`](Papers/arxiv_2509_02495/Defs.lean) | `IsRegularProbDist`, `eventProb`, `condEventProb`, `condProbDist`, `AcceptanceRule`, `IsProbStable`, `isProbStable_iff_forall_mem_gt`, `isProbStable_subset_or_subset`, `tauRule`, `tauBeliefSet`, `sInter_tauBeliefSet`, `TracksBayesianConditioning`, `inducedRevisionPolicy`, `tracksBayesianConditioning_inducedRevisionPolicy`, `stableRevisionOp`, `tauConseq` |
| Section 3.1 (`234–315`): Ramsey test, KLM systems, $\kappa_q$-rules, and System $\mathsf{P}$ completeness | [`SystemP.lean`](Papers/arxiv_2509_02495/SystemP.lean) | `FlatConditional`, `AlphaModel`, `IsSystemC`, `IsSystemP`, `IsSystemR`, `IsSystemO`, `DerivableP`, `kappaRule`, `kappaRule_eq_min_kappaLt`, `ValidInKappaModels`, `derivableP_iff_validInKappaModels` |
| Sections 3.2–3.3 (`317–455`): $\tau$-consequence rules, failure of `(Or)`/`(Cut)`, and non-rationalizability | [`NonmonotonicLogic.lean`](Papers/arxiv_2509_02495/NonmonotonicLogic.lean) | `tauConseq_inter_of_not_compl`, `AlphaModel.klmRules_of_tauRule`, `isSystemO_lockeanConseq`, `exists_regular_not_or_exOr_wor_tauConseq`, `exists_regular_not_cut_tauConseq`, `urnDist_fails_or_exOr_wor`, `minOrder`, `not_exists_minOrder_eq_stableRevisionOp`, `RepresentsSelection`, `IsRepresentableSelection`, `IsRegularRepresentableSelection` |
| Sections 3.4–3.6 (`456–692, 729–740`): Fixed-odds hyperplane geometry, `(S1)`–`(S5)`, and `(M1)`–`(M4)` | [`SelectionGeometry.lean`](Papers/arxiv_2509_02495/SelectionGeometry.lean) | `RevisionEquiv`, `tauRule_condProbDist_eq_iff`, `stableRevisionOp_eq_iff`, `fixedOddsHyperplane`, `SameFixedOddsRegion`, `SameSupport`, `revisionEquiv_iff_sameFixedOddsRegion_and_sameSupport`, `card_fixedOddsHyperplane_index`, `SelS1`–`SelS5`, `sel_apply_eq_iff_of_s1_s4`, `SelStateDom`, `SelM1`–`SelM4` |
| Sections 3.6 & 4.1 (`709–947`): Balanced sequences, Motzkin transposition, and joint weak/regular representations | [`ComparativeProb.lean`](Papers/arxiv_2509_02495/ComparativeProb.lean) | `occCount`, `SeqDomLe`, `IsBalancedSeq`, `motzkin_transposition_rat`, `motzkin_transposition`, `SatisfiesGS`, `jointlyWeaklyRepresentable_iff_satisfiesGS`, `SatisfiesSPlusDom`, `SatisfiesSPlus`, `jointlyWeaklyRepresentable_iff_satisfiesSPlusDom`, `SatisfiesJointScott`, `jointlyRegularlyRepresentable_of_satisfiesJointScott` |
| Sections 3.6 & 4.2 (`693–708, 954–1024`): `(AR)`, Fishburn's theorem, strong agreement, and Scott's theorem | [`ComparativeCorollaries.lean`](Papers/arxiv_2509_02495/ComparativeCorollaries.lean) | `SatisfiesAR`, `satisfiesAR_tfae`, `almostRepresentable_iff_satisfiesAR`, `SatisfiesFishburn`, `partiallyRepresentable_iff_satisfiesFishburn`, `StronglyAgrees`, `StronglyRepresentable`, `stronglyRepresentable_iff`, `scott_representation_theorem` |
| Sections 3.6, 4.3 & 4.7 (`738, 1032–1117, 1379–1435`): `(Sc)`, $\succcurlyeq^\ast_\sigma$, $t = 1/2$ representation, and $t$-balancedness | [`SelectionOrder.lean`](Papers/arxiv_2509_02495/SelectionOrder.lean) | `SelSc`, `selSc_stableRevisionOp`, `SelDomStrict`, `SelDomWeak`, `SelDomStar`, `notLtOfGe_selDom`, `compA1_selDom`, `SatisfiesSelScott`, `satisfiesSelScott_stableRevisionOp`, `isRegularRepresentableSelection_half_iff`, `selS5_of_s1_s4_scott`, `IsTBalanced`, `SatisfiesScottT` |
| Sections 4.4–4.5 (`1119–1309`): Separation/dominance, Fishburn structures, minimization, and weak `Or` `(wO)` | [`FishburnMinimization.lean`](Papers/arxiv_2509_02495/FishburnMinimization.lean) | `Separates`, `SelDominates`, `SatisfiesGFA`, `IsFishburnStructure`, `partiallyRepresentable_and_isProbStable_of_isFishburnStructure`, `exists_minOrder_eq_iff`, `exists_asymm_minOrder_eq_iff`, `SelWeakOr`, `selWeakOr_stableRevisionOp`, `speciesDist`, `selS4_of_selWeakOr`, `isRegularRepresentableSelection_half_iff_weakOr` |
| Sections 4.6–4.7 (`1310–1535`): Threshold separation, general rational-threshold representation, and threshold rationality | [`GeneralThreshold.lean`](Papers/arxiv_2509_02495/GeneralThreshold.lean) | `ThresholdChainConstraints`, `exists_regularRepresentable_thresholdChainConstraints_iff`, `dense_solutions_pow_sub_nat_mul_in_Ici_one`, `exists_regularRepresentable_not_representable_of_lt`, `threeStatePowerDist_not_trans_not_scott_not_half_rep`, `satisfiesSelScott_iff_satisfiesScottT_one_one`, `isRegularRepresentableSelection_div_iff`, `isRegularRepresentableSelection_rat_iff`, `exists_rat_representsSelection`, `representsSelection_threshold_set_eq_Ico` |
| Sections 5.1–5.4 (`1539–1733`): Ratio comparative probability, modal logics $\mathcal{L}_{\mathsf{KBS}}$/$\nabla$, and voting games | [`Applications.lean`](Papers/arxiv_2509_02495/Applications.lean) | `IsRatioRepresentable`, `exists_regularRatioRepresentable_not_isRatioRepresentable`, `IsConfigBalanced`, `SatisfiesBooleanScottT`, `SatisfiesBooleanRatioScott`, `satisfiesBooleanScottT_iff_satisfiesScottT`, `satisfiesBooleanRatioScott_iff_satisfiesRatioScott`, `KBSFormula`, `kbs_valid_rm`, `kbs_valid_s4`, `kbs_valid_sm`, `TypFormula`, `sigmaDepth`, `typFormula_hasDepth_iff`, `SimpleVotingGame`, `IsQuotaRepresentable`, `blockingGame`, `exists_simultaneous_quota_blockingGame_iff_satisfiesSelScott`, `isQuotaRepresentable_blockingGame`, `IsStablyDecisive`, `collegeCouncilOp_table`, `not_isRepresentableSelection_two_thirds_collegeCouncilOp` |
| Sections 5.6–5.8 (`1738–1973`): Choice axioms, set-rationalizability, dominance-stability, convexity, and definability | [`ChoiceRevealedPref.lean`](Papers/arxiv_2509_02495/ChoiceRevealedPref.lean) | `ChoiceAlpha`, `ChoiceBeta`, `ChoiceGamma`, `ChoiceAizerman`, `choiceBeta_stableRevisionOp`, `choiceAizerman_stableRevisionOp`, `alphaCounterexampleDist_fails_alpha_gamma_riia`, `SatisfiesWARP`, `SatisfiesWIIA`, `SatisfiesRIIA`, `satisfiesWARP_tfae`, `satisfiesWARP_iff_idempotent_of_wiia`, `StrongSetPref`, `IsDominanceStable`, `isRegularRepresentableSelection_iff_dominanceStable_singleton_util`, `convex_representingMeasures`, `not_convex_unconditionalAcceptanceZone`, `strongestStablePred_prenex_iff`, `condStableStrongestPred_iff`, `lehrerAccepts`, `IsSelfUndermining`, `douvenAccepts`, `douvenAccepts_univ`, `lottery3_isSelfUndermining_and_not_douvenAccepts` |
| Section 5.5 (`1734–1737`) & Section 5.8, Voronoi/KL example (`1944–1965`): Safe stacking interpretation and Voronoi/KL acceptance rules | [`StackingVoronoi.lean`](Papers/arxiv_2509_02495/StackingVoronoi.lean) | `IsSafeBottomLayer`, `isSafeBottomLayer_iff_isProbStable_half`, `IsSafeStacking`, `stableRevisionOp_half_subset_head_of_isSafeStacking`, `exists_finestSafeStacking_head_eq_stableRevisionOp_half`, `voronoiClosestPred`, `voronoiAcceptanceZone`, `klVoronoiClosestPred_rep_self`, `IsMaxEntRepresentative`, `maxEntEventDist`, `isMaxEntRepresentative_maxEntEventDist` |

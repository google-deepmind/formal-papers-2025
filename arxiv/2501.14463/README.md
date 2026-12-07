# Formalization of `arXiv:2501.14463v2`: *The automorphism group of a strongly irreducible subshift on a group*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas,
propositions, theorems, corollaries, examples, and remarks of `arXiv:2501.14463v2`.

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2501.14463v2`)

This section records statement discrepancies and proof-level formalization notes encountered when
formalizing `main.tex` (`arXiv:2501.14463v2`). None of these items
affect the validity of the five main theorems of the paper (`thm_ryan`,
`thm_roots_of_shift_in_groups`, `thm_embedding_Z`, `thm_embedding_F2`, and `thm_markers`). Every
counterexample and repaired theorem cited below is proved in `namespace Papers.arxiv_2501_14463`
under standard Lean axioms with zero `sorry`.

---

### 1. Identity Membership in `K` in Lemma 2.10 (`main.tex:395–403`)

- **Source text**: Given nonempty finite subsets $K, F \Subset G$ with $K$ symmetric, there exists
  $U \subset F$ with $|U||K| \ge |F|$ such that $(\{g\})_{g \in U}$ is $K$-separated
  ($g K \cap (U \smallsetminus \{g\}) = \varnothing$ for all $g \in U$). The proof chooses a
  maximal $K$-separated subset $U \subset F$ and claims $F \subset U K$.
- **Observation**: If $1_G \notin K$, an element $u \in U$ need not belong to $u K$, so maximality
  of $U \subset F$ only gives $F \subset U \cup U K$ rather than $F \subset U K$.
  On $G = \mathbb{Z}/2\mathbb{Z}$ with $K = \{1\}$ (nonempty and symmetric, with $1_G = 0 \notin K$
  and $|K| = 1$) and $F = \{0, 1\}$, we have $0 + K = \{1\} \subset F \smallsetminus \{0\}$ and
  $1 + K = \{0\} \subset F \smallsetminus \{1\}$, so any $K$-separated subset $U \subset F$ has
  $|U| \le 1$, giving $|U||K| \le 1 < 2 = |F|$
  (`not_lem_separated_subset_without_one_mem` in `StronglyIrreducible.lean`).
- **Formalization**: `lem_separated_subset` (`StronglyIrreducible.lean`) adds the hypothesis
  `1 ∈ K`. In the downstream application (`prop_lang_exponential` and `prop_lang_two_pow`,
  Proposition 2.11, `main.tex:412–419`), `1 ∈ K`
  holds automatically whenever $X$ is non-trivial (`one_mem_of_isStronglyIrreducibleWith`), while
  singleton subshifts satisfy the exponential bound trivially ($1^e = 1 \le |L_F(X)|$), so
  `prop_lang_exponential` requires no extra hypothesis.

---

### 2. Boundary Sinks in the Rigid Cone Example 2.16 (`main.tex:477–592`)

- **Source text**: On $F_2 = \langle a, b \rangle$ with alphabet $A = \{a, a^{-1}, b, b^{-1}\}$,
  line 478 defines $X \subset A^{F_2}$ by the rule: for every $g \in F_2$, if $x(g) = t$, then
  $x(g s) = s^{-1}$ for every $s \in A \smallsetminus \{t\}$. The example claims that every
  configuration in $X$ has a unique sink or infinite geodesic ray toward which all arrows point,
  deducing that $X$ is minimal and $\mathrm{Aut}(X)$ is trivial.
- **Observation**: Requiring only the one-way implication ($s \neq x(g) \implies x(g s) = s^{-1}$)
  still permits $x(g) = t$ and $x(g t) = t^{-1}$ simultaneously—that is, two adjacent vertices
  pointing toward each other across their shared edge (`edgeSinkConfig t` in `Examples.lean`, where
  $x(1) = t$ and every non-identity vertex points along its geodesic back toward $1$, creating a
  2-cycle sink across $(1, t)$). Consequently, `rawConeSubshift` is neither minimal
  (`not_minimal_rawConeSubshift`) nor rigid (`nontrivial_autSubshift_rawConeSubshift`, via the
  local involution swapping inward-sink labels).
- **Formalization**: `Examples.lean` formalizes both `rawConeSubshift` (`main.tex:478`) with its
  counterexample theorems and the local radius-2 SFT `coneSubshift` (`x (g * s) = s⁻¹ ↔ s ≠ x g`),
  establishing SFT structure (`coneSubshift_isOfFiniteType`), uncountability
  (`not_countable_coneSubshift`), minimality (`minimal_coneSubshift`), and triviality of the
  automorphism group (`subsingleton_autSubshift_coneSubshift`).

---

### 3. Non-Normal Subgroups in Proposition 2.19(2) and Observation 3.15 (`main.tex:630, 638, 924–928`)

- **Source text**: Proposition 2.19(2) (`main.tex:630`) states that if
  $X \subset A^G$ is strongly irreducible with constant $K \subset H \le G$, then
  $\mathrm{Fix}(X|_H) = \mathrm{Fix}(X)$. In `main.tex:638`, assuming $(h x)(g) \neq x(g)$
  (i.e., $x(h^{-1} g) \neq x(g)$), the proof sets $y = g^{-1} x$ and claims
  $(h y)(1_G) \neq y(1_G)$, whereas $(h (g^{-1} x))(1_G) = (g^{-1} x)(h^{-1}) = x(g h^{-1})$
  tests invariance of $x$ under the conjugate $g h g^{-1}$ rather than $h$. Observation 3.15
  (`main.tex:924–928`) uses $\mathrm{Fix}(X|_H) = \mathrm{Fix}(X)$ to identify markers on $X|_H$
  with $H$-supported markers on $X$.
- **Observation**: When $H$ is not normal in $G$, $\mathrm{Fix}_H(X|_H)$ need not be normal in $G$,
  whereas $\mathrm{Fix}_G(X)$ is always normal in $G$. In fact, $\mathrm{Fix}_G(X)$ is the normal
  core of $\mathrm{Fix}_H(X|_H)$ in $G$ (`fixSubgroup_eq_normalCore_restrictSubshift`). Explicit
  counterexamples on $G = S_3$ (`not_prop_basic_SI_two_perm3` in `SubshiftRestrictions.lean`) and on
  $G = \mathbb{Z} \times S_3$ (`not_obs_markers_recovered_perm3` in `MarkersGeneral.lean`) show
  $\mathrm{Fix}_G(X) \subsetneq \mathrm{Fix}_H(X|_H)$ and failure of unqualified marker recovery.
- **Formalization**: `SubshiftRestrictions.lean` proves `fixSubgroup_eq_normalCore_restrictSubshift`,
  the exact normality criterion `map_fixSubgroup_restrictSubshift_eq_iff_normal`, and the finite
  conjugacy-witness sufficiency theorem `map_fixSubgroup_restrictSubshift_eq_of_witness` whenever
  $H$ contains `fixWitnessFinset X K`. In `MarkersGeneral.lean`, `thm_markers_locally_finite` and
  `thm_markers` include `fixWitnessFinset X K` in the finitely generated subgroup $H$, so
  $\mathrm{Fix}(X|_H) = \mathrm{Fix}(X)$ holds (`obs_markers_recovered_of_witness`) and Main Theorem
  E holds in full generality without extra hypotheses.

---

### 4. Non-Abelian Conjugacy and Boundary Radii in Section 3.2 (`main.tex:788, 844–846, 862–866, 881`)

- **Source text**: Section 3.2 splits Proposition 3.7 into long-range
  (Lemma 3.11, `main.tex:780–813`), mid-range
  (Lemma 3.12, `main.tex:817–846`), and short-range
  (Lemma 3.13, `main.tex:851–869`) lemmas, glued on `main.tex:871–882`.
- **Observations** (formalized as counterexamples in `MarkersFG.lean`):
  1. `main.tex:788` (`not_long_range_disjoint_midpoint_freeGroup`): in $F_2$, $|g| > 2 r$ does not
     imply $g^{-1} f \notin h B(r)$ for $f \in h B(r)$, because left word length is not invariant
     under conjugation by $h$.
  2. `main.tex:844` (`not_mid_range_embed_int`): choosing $|g_1| = 3 r$ places elements of
     $g_1 B(2 r)$ on the sphere of radius $r$, which is excluded from the half-open ring
     $B(r, 5 r) = B(5 r) \smallsetminus B(r)$.
  3. `main.tex:844–846` (`not_mid_range_shift_non_overlapping_freeGroup`): shifting a pattern that
     has no $g$-overlap by $g_1$ produces a pattern without $(g_1 g g_1^{-1})$-overlap rather than
     without $g$-overlap in non-abelian groups.
  4. `main.tex:862–866` (`not_short_range_proof_perm3`): for $g \notin \mathrm{Fix}(X)$ lying in
     the point-1 stabilizer $\{t \in G : \forall x \in X,\; x(t) = x(1_G)\} \smallsetminus \mathrm{Fix}(X)$,
     every pattern in $L_{K^3}(X)$ can still be $g$-overlapping if $K^3$ does not contain a
     conjugacy witness escaping that stabilizer.
  5. `main.tex:881` (`not_short_range_radius_eq`): choosing $|h| = 5 r + k + 8 k |K^3|$ allows
     $h B(8 k |K^3|) K$ to meet $B(r, 5 r)$ at the boundary sphere.
- **Formalization**: `MarkersFG.lean` and `MarkersFGRange.lean` introduce `rightFixSubgroup` and
  `exists_rightFixWitness_wordBall` alongside a direct binomial-flip overlap bound
  (`ncard_isGOverlapping_wordRing_le`) on `wordRing S r (5 * r)`, proving the abelian forms
  `lem_mid_range_markers_comm` and `lem_short_range_markers_comm` as well as the full non-abelian
  `lem_long_range_markers`, `prop_non_overlapping_multiuso`, and `thm_markers_for_G_fg` with the
  exact $(B(r), B(37 r))$ marker scale stated in the paper.

---

### 5. Initial Coefficient in Claim 3.17 (`main.tex:946–959`)

- **Source text**: For $1 \le r \le n$, $|B^{G_n}(r)| \ge 2^r |Y \cup K|$, starting from
  $|B^{G_1}(1)| \ge 2 |Y \cup K|$.
- **Observation**: In `main.tex:942`, $S_0 = (Y \cup K) \cup (Y \cup K)^{-1}$ and
  $S_1 = S_0 \cup \{g_1, g_1^{-1}\}$ (or $G_0 = \langle S_0 \rangle$ and $g_0 \notin G_0$). When
  $Y \cup K$ is already a finite subgroup of exponent $2$ and $g_1$ has order $2$,
  $B^{G_1}(1) = (Y \cup K) \cup \{g_1\}$ has cardinality $|Y \cup K| + 1 < 2 |Y \cup K|$ whenever
  $|Y \cup K| \ge 2$ (`not_claim_balls_in_Gn_two_pow_mul` in `MarkersGeneral.lean`). Because full
  coset translation $g_n B^{G_n}(r)$ adds one generator step, doubling begins from radius $1$ to
  radius $2$.
- **Formalization**: `claim_balls_in_Gn_grow_exponentially` (`MarkersGeneral.lean`) proves the sharp
  bound $2^{r - 1} |S_0| \le |B^{G_n}(r)|$ for all $1 \le r \le n + 1$. Evaluating at $r = n + 1$
  still gives $|G_n| \ge 2^n |S_0|$, from which Claim 3.18
  (`claim_group_n_sq_diam_gt`) and Proposition 3.16
  (`thm_markers_locally_finite`) follow unchanged.

---

### 6. `Fix(X)`-Invariance in Lemma 4.2 (`main.tex:1144–1161`)

- **Source text**: Given a $(Y, W)$-egg marker $\mathcal{E}$ for $X$, $x \in X$, and any map
  $\theta : \Delta_x \to \mathcal{E}$, the configuration $x_\theta$ is well-defined and belongs to
  $X$. In `main.tex:1156`, when $h w = h' w'$ with $w \in Y$ and $h^{-1} h' \in \mathrm{Fix}(X)$,
  the proof writes $\theta(h)(w) = \theta(h')(w')$ without requiring $\theta(h) = \theta(h')$ along
  $\mathrm{Fix}(X)$-cosets.
- **Observation**: If $\mathrm{Fix}(X)$ is nontrivial and $\theta(h) \neq \theta(h')$ for two
  positions $h, h' \in \Delta_x$ in the same $\mathrm{Fix}(X)$-coset, then $h \cdot 1_G = h' \cdot (h'^{-1} h)$
  represents the same group element with incompatible yolk values (`not_lem_egg_exchanges_well_defined_without_faithful`
  on $\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ in `EggMarkers.lean`).
- **Formalization**: `eggExchange_well_defined` and `eggExchange_mem` (`EggMarkers.lean`) require
  $\theta$ to be constant on left $\mathrm{Fix}(X)$-cosets (`b⁻¹ * a ∈ fixSubgroup X → θ a = θ b`),
  with `eggExchange_mem_of_isFaithful` recovering the unrestricted statement when `IsFaithful X`.
  In Lemma 4.4 (`lem_master_replacement`) and
  Corollary 4.5 (`cor_automorfismo_reemplazos_bien_definido`),
  $\theta$ is induced by a $G$-equivariant map on $\eta_{\mathcal{E}}(X)$ (or composition with a
  permutation of $\mathcal{E}$), which is automatically constant on $\mathrm{Fix}(X)$-cosets
  (`eggModelMap_eq_of_mem_fixSubgroup`), so all downstream results hold in full generality.

---

### 7. Nontrivial Alphabet Hypothesis in Proposition 2.15 and Theorem 2.18 (Section 2.4)

- **Source text**: Proposition 2.15 states that for every group $G$, $G$ embeds into
  $\mathrm{Aut}(A^G)$ via right shifts, and Theorem 2.18 deduces that $\mathrm{Aut}(A^G)$ is
  residually finite if and only if $G$ is residually finite. Neither statement explicitly requires
  $|A| \ge 2$.
- **Observation**: If $|A| \le 1$, then $A^G$ has at most one element, so $\mathrm{Aut}(A^G)$ is
  trivial and automatically residually finite regardless of $G$; in particular, no nontrivial group
  $G$ embeds into $\mathrm{Aut}(A^G)$, and the reverse implication of Theorem 2.18 fails whenever
  $G$ is not residually finite.
- **Formalization**: `prop_G_embeds_in_aut_fullShift` and `thm_residually_finite_fullShift_iff`
  (`Automorphisms.lean`) make the implicit nontrivial-alphabet assumption explicit via
  `[Nontrivial A]` (the forward residual-finiteness theorem `thm_residually_finite_aut` requires no
  nontriviality hypothesis on $A$).

---

### 8. Minor Typographical & Proof-Step Notes (`main.tex:321, 1833–1834`)

- **`main.tex:321`**: The set-builder display for $\mathrm{Fix}(X)$ writes `for every x \in A^G`
  instead of `for every x \in X`, and immediately states in prose *"that is, the normal subgroup of
  all elements in $G$ which fix every $x \in X$"*; `fixSubgroup` in `Basic.lean` uses `∀ x ∈ X`.
- **`main.tex:1833–1834` (Lemma 6.5)**: When covering $x \in A B(C_0 m)$ by an
  $m$-covering point $\delta \in \Delta$ with $d_S(\delta, x) \le m$, the triangle inequality places
  $\delta$ in $A B((C_0 + 1) m)$ rather than $A B(C_0 m)$. Taking $C = C_0 + 1$ in
  `lem_fat_nonamenable` (`EmbeddingNonamenable.lean`) yields $|A B(C_0 m)| \le |\Delta \cap A B(C m)| \cdot |B(m)|$
  and leaves the statement of Lemma 6.5 unchanged.

## Source & Attribution

- **Title**: *The automorphism group of a strongly irreducible subshift on a group*
- **Author(s)**: Sebastián Barbieri, Nicanor Carrasco-Vargas, Paola Rivera-Burgos
- **Copyright**: Copyright © 2025 Sebastián Barbieri, Nicanor Carrasco-Vargas, Paola Rivera-Burgos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14463 (`arXiv:2501.14463v2`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All declarations live in `namespace Papers.arxiv_2501_14463` across the standalone modules under
`Papers/arxiv_2501_14463/` with zero `sorry`. Every result in this package is **proved
unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with
zero external megatheorem axioms:

- **Main Theorem A (`thm_ryan`, `thm_ryan_of_isFaithful`)**: generalized Ryan's theorem
  identifying $Z(\mathrm{Aut}(X)) \cong Z(G / \mathrm{Fix}(X))$ for every nonempty strongly
  irreducible subshift $X$ on an infinite group $G$, together with the negative answer to
  Hochman's question (`cor_hochman_answer`, `not_nonempty_aut_fullShift_zm_mulEquiv_zn`).
- **Main Theorem B (`thm_roots_of_shift_in_groups`)**: for any group $G$ admitting a homomorphism
  $\psi : G \to \mathbb{Z}$ with $\psi(Z(G)) = \mathbb{Z}$ (which automatically implies $G$ is
  infinite) and any $n \ge 2$,
  $\mathrm{Aut}(\{1,\dots,n^k\}^G) \cong \mathrm{Aut}(\{1,\dots,n^\ell\}^G) \iff k = \ell$
  (including the full algebraic walk-trace proof of `lem_algebraic_roots`).
- **Main Theorem C (`thm_embedding_Z`, `thm_embedding_Z_part_one`, `thm_embedding_Z_part_two`)**:
  embeddings $\mathrm{Aut}(A^{\mathbb{Z}}) \hookrightarrow \mathrm{Aut}(X)$ when $G$ has an
  element of infinite order, and $\mathrm{Aut}(A^{F_k}) \hookrightarrow \mathrm{Aut}(X)$ when
  $F_2$ embeds into $G$, for every non-trivial strongly irreducible $G$-subshift $X$.
- **Main Theorem D, Part (1) (`thm_embedding_F2_part_one`, `thm_embeddingF2_finitely_gen_part_one`)**:
  embedding $\mathrm{Aut}(A^{\mathbb{Z}}) \hookrightarrow \mathrm{Aut}(X)$ for every non-trivial
  strongly irreducible $G$-subshift $X$ with the strong TMP on any non-locally-finite group $G$
  (using ShortLex bi-infinite geodesics and Justin's linear word-growth theorem from
  `PaperLib.GroupTheory.Growth.LinearGrowth`), together with the local-finiteness necessity
  theorems (`isOfFinOrder_aut_fullShift_of_isLocallyFinite`,
  `not_exists_aut_fullShift_Z_embed_of_isLocallyFinite`), full-shift subgroup universality on
  non-abelian free groups (`cor_embed_fullShift_freeGroup_universal`), and the Section 7
  property `(♡)` embedding (`thm_embedding_Z_of_hasPropertyHeart`).
- **Main Theorem D, Part (2) (`thm_embedding_F2_part_two`, `thm_embeddingF2_finitely_gen_part_two`,
  `thm_whyte_1999`, `lem_fat_whyte`)**: embedding
  $\mathrm{Aut}(A^{F_k}) \hookrightarrow \mathrm{Aut}(X)$ for every non-trivial strongly
  irreducible $G$-subshift $X$ with the strong TMP on any nonamenable group $G$, using Whyte's
  1999 theorem (K. Whyte, *Duke Math. J.* 99(1), 1999, 93–112, Theorem 6.1), proved
  unconditionally under standard Lean axioms as
  `Group.whyte_not_hasFoelnerSets_hasTranslationLike_freeGroup` in
  `PaperLib.GroupTheory.Amenable.TranslationLike`.
- **Main Theorem E (`thm_markers`, `thm_markers_for_G_fg`, `thm_markers_locally_finite`)**:
  every nonempty strongly irreducible subshift on an infinite group is markable, with linear
  $(B(r), B(37r))$ marker scale on finitely generated infinite groups.
- **Generalized Ward's Theorem (`prop_generalized_ward`, `cor_generalized_ward`)**: every finite
  group embeds into $\mathrm{Aut}(X)$ for any non-trivial strongly irreducible subshift $X$ on
  an infinite group $G$, including infinite locally finite groups.
- **Lemma 6.5 (`lem_fat_nonamenable`)** and Whyte's converse
  (`Group.not_hasFoelnerSets_of_hasTranslationLikeAction_freeGroup` in
  `PaperLib.GroupTheory.Amenable.TranslationLike`).

## Module Map & Source Correspondence

| Module | `main.tex` Scope | Principal Declarations |
| :--- | :--- | :--- |
| `Basic.lean` | §§2.1–2.2 (`L299–347`) | `leftShift`, `restrictLeftShift`, `cyl`, `lang`, `splice`, `IsNonTrivialSubshift`, `fixSubgroup`, `IsFaithful`, `HasStrongTMPWith`, `HasStrongTMP`, `IsOfFiniteType.hasStrongTMP` |
| `StronglyIrreducible.lean` | §2.3 (`L348–422`) | `IsKDisjoint`, `IsStronglyIrreducibleWith`, `IsStronglyIrreducible`, `lem_k_irreducible_main`, `lem_fix_subset_const`, `lem_separated_subset`, `not_lem_separated_subset_without_one_mem`, `prop_lang_exponential`, `prop_lang_two_pow` |
| `Automorphisms.lean` | §2.4 (`L444–624`) | `EndSubshift`, `thm_curtis_lyndon_hedlund`, `AutSubshift`, `countable_autSubshift`, `rightShiftHom`, `prop_G_embeds_in_aut_fullShift`, `centralRightShiftAut`, `centerQuotShiftHom`, `prop_center_quotient_embeds_in_center_aut`, `thm_residually_finite_aut`, `thm_residually_finite_fullShift_iff` |
| `SubshiftRestrictions.lean` | §2.4 (`L625–655`) | `restrictSubshift`, `prop_basic_SI_one`, `fixSubgroup_eq_normalCore_restrictSubshift`, `map_fixSubgroup_restrictSubshift_eq_of_witness`, `not_prop_basic_SI_two_perm3`, `prop_basic_SI_three`, `prop_basic_SI_four`, `prop_basic_SI_five`, `extendAutHom`, `prop_basic_SI_six` |
| `Examples.lean` | §§2.3, 2.4, 5, 7 | `torsionFixSubshift`, `rawConeSubshift`, `not_minimal_rawConeSubshift`, `nontrivial_autSubshift_rawConeSubshift`, `coneSubshift`, `not_countable_coneSubshift`, `minimal_coneSubshift`, `subsingleton_autSubshift_coneSubshift`, `finiteRyanSubshift`, `aut_finiteRyanSubshift_mulEquiv`, `center_aut_finiteRyanSubshift_mulEquiv`, `HasPropertyHeartWith`, `HasPropertyHeart`, `hasPropertyHeartWith_one_iff_exists_not_isOfFinOrder` |
| `Markers.lean` | §§3.1–3.2 (`L660–778`) | `IsGOverlapping`, `obs_monotony_of_overlappings`, `obs_patterns_with_overlappings`, `IsMarker`, `IsMarkable`, `obs_markers_can_be_completed`, `prop_alternative_notions_for_markers`, `z2VerticalSubshift`, `wordRing`, `lem_most_very_ugliest` |
| `MarkersFG.lean` | §3.2 (`L779–883`) | `rightFixSubgroup`, `IsRightFixWitness`, `exists_rightFixWitness_wordBall`, `ncard_isGOverlapping_wordRing_le`, `not_long_range_disjoint_midpoint_freeGroup`, `not_mid_range_embed_int`, `not_mid_range_shift_non_overlapping_freeGroup`, `not_short_range_proof_perm3`, `not_short_range_radius_eq` |
| `MarkersFGRange.lean` | §§3.1–3.3 (`L720–921`) | `lem_long_range_markers`, `lem_mid_range_markers_comm`, `lem_short_range_markers_comm`, `prop_non_overlapping_multiuso`, `thm_markers_for_G_fg` |
| `MarkersGeneral.lean` | §3.3 & Main Thm E (`L922–1037`) | `obs_markers_recovered_from_restrictSubshift`, `obs_markers_recovered_of_witness`, `not_obs_markers_recovered_perm3`, `claim_balls_in_Gn_grow_exponentially`, `not_claim_balls_in_Gn_two_pow_mul`, `claim_group_n_sq_diam_gt`, `thm_markers_locally_finite`, `thm_markers` |
| `EggMarkers.lean` | §4.1 (`L1055–1254`) | `IsEggMarker`, `IsEggMarkerRealizes`, `eggModelMap`, `eggModelSubshift`, `eggPositions`, `eggExchange`, `eggExchange_well_defined`, `eggExchange_mem`, `not_lem_egg_exchanges_well_defined_without_faithful`, `EggAut`, `eggAutPsi`, `lem_master_replacement`, `cor_automorfismo_reemplazos_bien_definido`, `AdmitsCompleteEggMarkers` |
| `EggExistence.lean` | §4.2 (`L1247–1301`) | `lem_existence_egg_markers_general`, `lem_existence_linear_egg_markers`, `prop_generalized_ward`, `cor_generalized_ward` |
| `Ryan.lean` | §§1, 5 (`L211–218, 1303–1377`) | `exists_centralRightShiftAut_of_admitsCompleteEggMarkers`, `prop_egg_markers_imply_ryan`, `thm_ryan`, `thm_ryan_of_isFaithful`, `cor_hochman_answer`, `cor_hochman_answer_fullShift`, `not_nonempty_aut_fullShift_zm_mulEquiv_zn` |
| `RootsOfShift.lean` | §§1, 5.1 (`L223–228, 1378–1439`) | `rootIndexSet`, `rootIndexSet_eq_of_autMulEquiv`, `lem_roots`, `lem_algebraic_roots`, `thm_roots_of_shift_in_groups` |
| `ConveyorBelt.lean` | §6 (`L1440–1693`) | `embedFullShiftAutOfGroupInj`, `obs_trivial_embedding_when_group_and_alphabet_is_same`, `conveyorEquiv`, `conveyorTape`, `conveyorPsi`, `prop_embed_Z_easy`, `prop_embed_Z_easy_fullShiftAut` |
| `EmbeddingFreeGroup.lean` | §§1, 6.1 (`L231–236, 1694–1795`) | `freeGroupEmbedFin2`, `freeGroupEmbedFin2_injective`, `lem_fat_free_group`, `EggConveyorLens`, `eggConveyorHom`, `eggConveyorHom_injective_of_witness`, `thm_embedding_Z_countable`, `thm_embedding_Z`, `thm_embedding_Z_fullShiftAut` |
| `EmbeddingNonamenable.lean` | §§1, 6.2, 7 (`L246–255, 1805–2012`) | `IsWordSeparated`, `IsWordCovering`, `lem_fat_nonamenable`, `thm_whyte_1999`, `lem_fat_whyte`, `thm_embeddingF2_finitely_gen`, `thm_embedding_F2`, `isOfFinOrder_aut_fullShift_of_isLocallyFinite`, `cor_embed_fullShift_Z_of_not_locallyFinite`, `cor_embed_fullShift_freeGroup_universal`, `thm_embedding_Z_of_hasPropertyHeart` |

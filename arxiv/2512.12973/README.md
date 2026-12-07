# Deformations of Crossed Homomorphisms on Lie Groups (`arXiv:2512.12973v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jun Jiang, *"Deformations of crossed homomorphisms on Lie groups"*,
`arXiv:2512.12973v1` (DOI: https://doi.org/10.4171/JNCG/695, *Journal of Noncommutative Geometry*).

## Formalization Notes

The notes below record statement and proof discrepancies encountered while formalizing the compiled
source `deformation-crossed-morphism.tex` of Jun Jiang,
*"Deformations of crossed homomorphisms on Lie groups"* (`arXiv:2512.12973v1`, submitted 2025-12-15),
together with the amended theorems and compiling Lean 4 counterexamples in
`namespace Papers.arxiv_2512_12973`.

---

### 1. Local Stratum Persistence Fails on $\Gamma_1$ and $\Gamma_2|_{\mu = -1}$ (Proposition 4.2, lines 1025–1155)

- **Source statement (`arXiv:2512.12973v1`, Proposition 4.2, lines 1025–1027)**:
  For any conjugation crossed homomorphism $D$ on the two-dimensional connected simply connected
  Lie group $G = \left\{\begin{pmatrix} a & b \\ 0 & a^{-1} \end{pmatrix} : a > 0,\, b \in \mathbb{R}\right\}$
  and any smooth deformation $\mathcal{D} \colon G \times \mathbb{R} \to G$ of $D$, there exists
  $\varepsilon > 0$ such that $\mathcal{D}(\cdot, s)$ and $D$ belong to the same set $\Gamma_i$
  ($i \in \{1, 2, 3\}$) for all $s \in (-\varepsilon, \varepsilon)$.
- **Note**: In lines 1064–1075 of the proof, the set of values at a fixed element
  $g_0 = \begin{pmatrix} a_0 & b_0 \\ 0 & a_0^{-1} \end{pmatrix}$ ($a_0 \neq 1$) of $\Gamma_3$,
  \[
    \left\{ \begin{pmatrix} a_0^p & q \frac{a_0^{2+p} - a_0^{-p}}{2(p+1)} - b_0 a_0^{1+p} \\ 0 & a_0^{-p} \end{pmatrix}
: p, q \in \mathbb{R},\; p \neq 0, -1 \right\},
  \]
  is treated as separated by an open neighborhood $U$ from $\mathcal{D}(g_0, 0) \in \Gamma_1$ (where
  the diagonal entry is $a_0^{-1}$, i.e. the $p \to -1$ limit) and similarly from the
  $\mu = -1$ slice of $\Gamma_2$ (where the diagonal entry is $1 = a_0^0$ and the $-b_0 a_0$ term
  matches $-b_0 a_0^{1+p}$ as $p \to 0$). In fact, as $p \to -1$,
  $\frac{a_0^{2+p} - a_0^{-p}}{2(p+1)} \to a_0 \ln a_0$ smoothly via the hyperbolic sinc function
  $\mathrm{sinch}(u) = \frac{1}{2} \int_{-1}^1 e^{t u}\,dt$: for every $q \in \mathbb{R}$, the
  smooth family
  \[
    \mathcal{B}_q\!\left(\begin{pmatrix} a & b \\ 0 & a^{-1} \end{pmatrix}, s\right)
    = \begin{pmatrix} a^{s-1} & q a \ln a\,\mathrm{sinch}(s \ln a) - b a^s \\ 0 & a^{1-s} \end{pmatrix}
  \]
  is a $C^\infty$ deformation with $\mathcal{B}_q(\cdot, 0) \in \Gamma_1$,
  $\mathcal{B}_q(\cdot, 1) \in \Gamma_2$ ($\mu = -1, \lambda = q$), and
  $\mathcal{B}_q(\cdot, s) \in \Gamma_3$ ($p = s - 1 \notin \{0, -1\}$) for every
  $s \notin \{0, 1\}$. Thus $\Gamma_1$ and $\Gamma_2|_{\mu = -1}$ lie in the topological closure of
  $\Gamma_3$.
- **Compiling counterexamples & sharp amended theorems**:
  - Counterexample for every $D \in \Gamma_1$: `aff2DBridgeDeformation` and `refute_formular_gamma1`
    (`TwoDimRigidity.lean`).
  - Counterexample for every $D \in \Gamma_2$ with $\mu = -1$: `aff2DBridgeShiftDeformation` and
    `refute_formular_gamma2_neg_one` (`TwoDimRigidity.lean`).
  - Repaired local stratum persistence on the open strata $\Gamma_2 \setminus \{\mu = -1\}$ and
    $\Gamma_3$: `aff2D_family_stays_in_gamma2_of_ne_neg_one` and `aff2D_family_stays_in_gamma3`
    (`TwoDimClassify.lean`).

---

### 2. Global Non-Rigidity of $\Gamma_1$ for $q \neq 0$ (Theorem 4.3 & Conclusion Table, lines 1156–1197, 1854–1855)

- **Source statement (`arXiv:2512.12973v1`, Case 1 / Theorem 4.3, lines 1175–1197, and Conclusion table, line 1855)**:
  Case 1 invokes Proposition 4.2 to write any deformation of
  $D_q \in \Gamma_1$ locally inside $\Gamma_1$ as $-b + f(s) a \ln a$, proves that intra-$\Gamma_1$
  deformations are trivial when $q = f(0) \neq 0$ (Theorem 4.3), and concludes in the
  summary table (line 1855) that $D_q \in \Gamma_1$ is rigid whenever $q \neq 0$.
- **Note**: Because conjugation gauge transformations
  $\tau \cdot D(g) \cdot g \cdot \tau^{-1} \cdot g^{-1}$ preserve the diagonal entry $a^{-1}$ of
  $D_q \in \Gamma_1$ (`aff2DGamma1_conjAction`), any trivial (or even pointwise-trivial) deformation
  of $D_q$ must remain inside $\Gamma_1$ near $s = 0$. The smooth bridge deformation
  $\mathcal{B}_q$ (`aff2DBridgeDeformation q`) starts at $D_q$ and has diagonal entry $a^{s-1} \neq a^{-1}$
  for all $s \neq 0$ and $a \neq 1$, so it is non-trivial for **every** $q \in \mathbb{R}$,
  including $q \neq 0$. Consequently:
  1. Theorem 4.3 holds faithfully for deformations of $D_q$ that remain inside $\Gamma_1$
     (`gamma1_isTrivial_of_ne_zero`, `gamma1_not_isTrivial_of_zero`).
  2. Globally over all smooth crossed-homomorphism deformations, every $D_q \in \Gamma_1$ (for all
     $q \in \mathbb{R}$) is **non-rigid** (`not_isRigid_aff2DGamma1`, `not_isWeaklyRigid_aff2DGamma1`),
     so the rigid locus on $G$ consists precisely of $\Gamma_2$ with $\mu \neq -1$
     (`aff2D_isRigid_iff`, `aff2D_isWeaklyRigid_iff`).
  (In addition, lines 1301 and 1311 of the proof of Theorem 4.3 carry a display sign typo
  $-b - f(s)a \ln a$ for $-b + f(s)a \ln a$; `aff2DGamma1_conjAction` proves the identity with $+$.)

---

### 3. Basepoint Condition $0 \in I$ in Case 3 (Theorem 4.6, lines 1667–1669)

- **Source statement (`arXiv:2512.12973v1`, Theorem 4.6, lines 1667–1669)**:
  For a deformation $\mathcal{D}$ of $D \in \Gamma_3$ with smooth exponent parameter
  $g \colon (-\varepsilon, \varepsilon) \to \mathbb{R} \setminus \{0, -1\}$ ($g(0) = p$), *"if there
  exists an open interval $I \subset (-\varepsilon, \varepsilon)$ such that $g'(s) = 0$ for all
  $s \in I$, then the deformation $\mathcal{D}$ is trivial. Otherwise, the deformation $\mathcal{D}$
  is nontrivial."*
- **Note**: Triviality of a deformation is a germ property at $s = 0$ (Definition 3.4
  requires an interval $(-\varepsilon', \varepsilon')$ containing $0$ on which $\tau(0) = e_H$
  conjugates $D$ to $D_s$, forcing $g(s) = g(0) = p$ near $0$). If $I \subset (-\varepsilon, \varepsilon)$
  is an open subinterval not containing $0$, $g'$ can vanish identically on $I$ while $g'(0) \neq 0$,
  making $\mathcal{D}$ non-trivial. Conversely, in the "Otherwise" branch (lines 1784–1827), if
  $g' \equiv 0$ on $(- \delta, \delta)$ around $0$ while $g'$ is nonzero away from $0$, $\mathcal{D}$
  is trivial on $(-\delta, \delta)$ even though $g'$ is not identically zero on *every* open
  subinterval $J \subset (-\varepsilon, \varepsilon)$. Requiring $0 \in I$ (i.e. $I = (-\delta, \delta)$
  around $0$) makes the dichotomy exact.
- **Compiling counterexample & amended theorem**:
  - Counterexample (`erratum3Param` in `TwoDimClassify.lean`, `erratum3Deformation` and
    `not_isTrivial_erratum3Deformation` in `TwoDimRigidity.lean`): with $\varepsilon = 1$,
    $g(s) = 1 + s\,\chi(2 - 16 s^2)$ (where $\chi$ is Mathlib's smooth transition function) is
    $C^\infty$, strictly positive everywhere ($g(s) \notin \{0, -1\}$), satisfies $g(0) = 1$ and
    $g'(s) = 0$ on the open subinterval $I = (1/2, 1) \subset (-1, 1)$, yet $g'(0) = 1 \neq 0$, so
    the resulting $\Gamma_3$ deformation is non-trivial.
  - Repaired iff theorem with $I = (-\delta, \delta)$ around $0$: `gamma3_isTrivial_of_locally_const`,
    `gamma3_not_isTrivial_of_not_locally_const`, and `gamma3_isTrivial_iff` (`TwoDimRigidity.lean`).

---

### 4. Minor Proof & Regularity Notes

1. **Uniform Moser interval in Theorem 3.6 & Proposition 3.7 (lines 673–780)**:
   Theorem 3.6 states in its converse that smooth vanishing of $[\hat{D}_s]$ on
   $\mathbb{R}$ implies *pointwise* triviality of $\mathcal{D}$, and Proposition 3.7
   then cites Theorem 3.6 directly to conclude uniform *triviality* (and hence rigidity)
   on compact Lie groups $G$. In fact, in lines 710–754 of the proof of Theorem 3.6,
   the curve $\tau \colon I \to H$ on $I = (-\varepsilon, \varepsilon)$ is constructed
   independently of $a \in G$, and for each $a \in G$ both $s \mapsto (s, D_s(a))$ and
   $s \mapsto (s, \tau(s) D(a) \Theta(a)(\tau(s)^{-1}))$ are global integral curves on the entire
   connected interval $I = (-\varepsilon, \varepsilon)$ of the same smooth autonomous vector field
   on $\mathbb{R} \times H$ with the same value at $s = 0$. By uniqueness of integral curves on
   connected open intervals, agreement holds on all of $I$ uniformly in $a \in G$. We prove both
   this strengthened uniform-interval converse (`CrossedHomDeformation.isTrivial_of_smoothlyVanishesOn`)
   and the exact paper statement (`isPointwiseTrivial_of_smoothlyVanishesOn`) in `Deformation.lean`,
   making Proposition 3.7 (`isTrivial_of_compact`, `isRigid_of_compact`) completely
   rigorous. (Lines 745–746 also omit $^{-1}$ on $\tau(s)$ in $R_{(D(a)\cdot_H \Theta(a)\tau(s))}$.)
2. **Principal square-root sign for $\mu < -1$ in Theorem 4.4 (line 1512)**:
   In the proof of Case 2 (Theorem 4.4), line 1512 writes the upper-right entry of the
   trivializing curve $\tau(s)$ as $\frac{-m(s)(k(0)+1) + m(0)(k(s)+1)}{2\sqrt{(k(0)+1)(k(s)+1)}}$.
   Solving the conjugation equation $\tau_1(s)^2 \lambda - 2\tau_1(s)\tau_2(s) = m(s)$ with
   $\tau_1(s) = \sqrt{\frac{k(s)+1}{k(0)+1}} > 0$ gives denominator
   $2(k(0)+1)\sqrt{\frac{k(s)+1}{k(0)+1}}$, which equals $2\sqrt{(k(0)+1)(k(s)+1)}$ when
   $k(0) > -1$ but equals $-2\sqrt{(k(0)+1)(k(s)+1)}$ when $k(0) < -1$
   (`gamma2_source_tau_offDiag_eq_neg_of_lt_neg_one` in `TwoDimRigidity.lean`). Using the exact
   rational-radical expression proves `gamma2_isTrivial_of_ne_neg_one` and
   `isRigid_aff2DGamma2_of_ne_neg_one` for all $\mu \neq -1$.
3. **Smoothness of the inverse in Example 2.3 (lines 430–435)**:
   Example 2.3 states that if a smooth relative Rota–Baxter operator $\mathcal{B} \colon H \to G$ is
   invertible, then $\mathcal{B}^{-1} \colon G \to H$ is a smooth crossed homomorphism. In general
   manifold settings "invertible" means $C^\infty$ diffeomorphism
   (`crossedHom_of_relRotaBaxter_diffeomorph` in `Cohomology.lean`); we additionally prove via
   Sard's theorem and group-translation of regular points (`crossedHom_of_bijective_relRotaBaxter`)
   that on equal-dimensional finite-dimensional Lie groups with Lindelöf domain, any set-theoretically
   bijective smooth relative Rota–Baxter operator automatically has a $C^\infty$ inverse.

## Source & Attribution

- **Title**: *Deformations of crossed homomorphisms on Lie groups*
- **Author(s)**: Jun Jiang
- **Copyright**: Copyright © 2025 Jun Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12973 (`arXiv:2512.12973v1`); DOI: https://doi.org/10.4171/JNCG/695; *Journal of Noncommutative Geometry* (2027)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2512.12973v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, example, remark, proposition, and theorem of Sections 2, 3, and 4 of
`arXiv:2512.12973v1` is formalized inside `namespace Papers.arxiv_2512_12973` on canonical
`Mathlib`, `TauCeti`, and `PaperLib.Geometry.Lie.Cohomology` carriers:

- **Section 2 (`Cohomology.lean`)**: smooth crossed homomorphisms, inversion
  (`inv_isSmoothCrossedHom`), relative Rota–Baxter inversion (`crossedHom_of_relRotaBaxter_diffeomorph`
  and Sard automatic-smoothness `crossedHom_of_bijective_relRotaBaxter`), the induced
  representation `Θ_D` (`twistedRep_isRepresentation`), smooth cohomology `H^k(D)`, differentiation
  and Lie's Second Theorem integration of crossed homomorphisms on connected simply connected Lie
  groups (`lieCrossedHom_of_smoothCrossedHom`, `existsUnique_smoothCrossedHom_of_lieCrossedHom`),
  `d(Θ_D)_{e_G} = θ_𝔡` (`twistedRep_tangent_eq_lieTwistedRep`), the Van Est cochain map
  (`vanEst_commutes_with_coboundary`, `vanEstCochainMap`), and van Est's cohomology isomorphism
  (Theorem 2.12, `vanEstCohomologyIso`, via `PaperLib/Geometry/Lie/Cohomology/VanEstIso.lean`).
- **Section 3 (`Deformation.lean`)**: deformations of smooth crossed homomorphisms,
  equivalence, triviality and pointwise triviality, rigidity and weak rigidity, the Leibniz rule
  for products of curves (`hasMFDerivAt_mul_curves`), smoothness and `1`-cocycle identity of
  `\hat{D}_s` (`infinitesimalCocycleFun_mul`, `infinitesimalCochain_mem_cocycles`), cohomology
  invariance (`cohomologyMk_infinitesimalCochain_eq_of_areEquivOn`), the forward and strengthened
  uniform-interval Moser trivialization theorem (`smoothlyVanishesOn_of_isTrivialOnUniv`,
  `isTrivial_of_smoothlyVanishesOn`, `isPointwiseTrivial_of_smoothlyVanishesOn`), and rigidity on
  compact Lie groups via Haar averaging (`isTrivial_of_compact`, `isRigid_of_compact`).
- **Section 4 (`TwoDimModel.lean`, `TwoDimClassify.lean`, `TwoDimRigidity.lean`)**: the
  two-dimensional connected simply connected matrix Lie group `Aff2D` and its Lie algebra
  `Aff2DLie`, complete classification into the three disjoint families `Γ₁, Γ₂, Γ₃`
  (`aff2D_crossedHom_classify`), sharp local stratum persistence on `Γ₂ \ {μ = -1}` and `Γ₃`
  together with smooth bridge counterexamples on `Γ₁` and `Γ₂|_{μ = -1}`, intra-stratum rigidity
  and non-triviality theorems for Cases 1, 2, and 3, the flat-boundary examples at `μ = -1`, and
  the complete global rigidity characterization `aff2D_isRigid_iff` and
  `aff2D_isWeaklyRigid_iff`.

Statement discrepancies and compiling counterexamples are documented in `## Formalization Notes`.

## Axioms

All declarations in `Papers/arxiv_2512_12973/` depend only on Lean's standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`) together with one peer-reviewed `PaperLib`
`@[megatheorem]`:

- `PaperLib.LieCohomology.SmoothRep.vanEstCohomologyMap_bijective`
  (`PaperLib/Geometry/Lie/Cohomology/VanEstIso.lean`): W. T. van Est's isomorphism theorem
  (1953, 1955) identifying smooth Lie group cohomology $H^k_{\mathrm{sm}}(G; V)$ with
  Chevalley–Eilenberg Lie algebra cohomology $H^k(\mathfrak{g}; V)$ in degrees $0 \le k \le n$
  when $G$ is connected and $\pi_m(G, 1_G)$ is trivial for $1 \le m \le n$. Used solely by
  `vanEstCohomologyIso` (Theorem 2.12 in `Cohomology.lean`); every other theorem across
  Sections 2, 3, and 4—including Lie's Second Theorem integration, the Van Est cochain map,
  Moser trivialization, compact rigidity, and the full 2D classification and rigidity analysis—is
  proved exclusively under standard Lean axioms.

## Reusable Library Additions (`PaperLib/Geometry/Lie/Cohomology/`)

- `CrossedHom.lean`: smooth automorphism actions `SmoothAutHom`, smooth crossed homomorphisms
  `SmoothCrossedHom`, relative Rota–Baxter inversion (diffeomorphism and Sard automatic-smoothness
  forms), and Lie algebra crossed homomorphisms `LieCrossedHom` with twisted module `TwistedModule`.
- `Semidirect.lean`: semidirect product Lie group `SemidirectLieGroup`, Lie algebra identification
  with `LieAlgebra.SemiDirectSum`, graph correspondence, `SmoothCrossedHom.twistedRep`, and a
  complete graph-foliation / covering-space proof of Lie's Second Theorem and crossed-homomorphism
  integration under standard Lean axioms.
- `SmoothCohomology.lean`: smooth linear representations `SmoothRep`, infinitesimal Lie module
  `LieModuleCarrier`, smooth group cochain complex `SmoothCochain` / `cochainComplex` / `cohomology`,
  and compact Haar averaging (`exists_primitive_of_compact`, `exists_smooth_primitive_family_of_compact`).
- `CrossedCohomology.lean`: smooth cohomology of crossed homomorphisms (`SmoothCrossedHom.cochainComplex`,
  `cohomology`) and Chevalley–Eilenberg invariance under Lie module equivalences.
- `VanEst.lean`: iterated mixed partial derivatives `iteratedPartialAtZero`, the Van Est cochain map
  `SmoothRep.vanEstCochainMap` and `SmoothCrossedHom.vanEstCochainMap`, and degree-`1` `ℝ` base-case
  and `S^1` sharpness theorems under standard Lean axioms.
- `VanEstIso.lean`: degree-`0` Van Est isomorphism under standard Lean axioms, the Van Est
  Isomorphism `megatheorem`, and `@[megatheorem_corollary]` consequences.

## File Inventory (`Papers/arxiv_2512_12973/`)

| File | Paper Section | Contents |
|:--- |:--- |:--- |
| `Cohomology.lean` | Section 2 | Subsections 2.1 & 2.2: examples, `Θ_D`, `C^*(D)`, integration, `VE`, and `vanEstCohomologyIso` |
| `Deformation.lean` | Section 3 | Deformations, `\hat{D}_s`, smooth vanishing, uniform Moser rigidity, compact rigidity |
| `TwoDimModel.lean` | Section 4 | `Aff2D`, `Aff2DLie`, `Γ₁`/`Γ₂`/`Γ₃`, differentials, conjugation actions, `aff2DBridge` |
| `TwoDimClassify.lean` | Section 4 | Proposition 4.1, sharp stratum persistence, `flatNegOneFunc`, `erratum3Param` |
| `TwoDimRigidity.lean` | Section 4 | Cases 1–3 rigidity theorems, formalization notes counterexamples, flat remark, `aff2D_isRigid_iff` |

# Green Relations over Finite Monoids of $G$-Equivariant Functions (`arXiv:2503.14511v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the definitions, theorems, propositions, lemmas, corollaries, and concrete $\mathbb{Z}_2$-set examples from Ramón H. Ruiz-Medina and Victor M. Lara-Gómez, *"Green relations over finite monoids of $G$-equivariant functions"* (`arXiv:2503.14511v2`).

## Formalization Notes

The notes below record the mathematical statement and proof discrepancies identified in the LaTeX source (`main.tex`, `arXiv:2503.14511v2`), together with their repaired Lean 4 formulations and compiling counterexamples on finite $G$-sets under `namespace Papers.arxiv_2503_14511`.

Routine formalization conventions—such as making explicit the paper's standing finiteness assumption `[Finite X]` from the abstract on results that require finiteness of the underlying $G$-set—are handled directly in the theorem signatures and are not listed below.

---

### 1. Characterization of elementary collapsings via complement injectivity and complement-orbit range

- **Source location**: Section 3, Proposition 15, `main.tex`, lines 405–412 (`arXiv:2503.14511v2`).
- **Note**: The proposition states that $\tau \in \mathrm{End}_G(X)$ is an elementary collapsing of type $(G_x, [G_y]_{N_{G_x}})$ if and only if:
  1. the restriction of $\tau$ to $X \setminus Gx$ is injective, and
  2. there exists $z \in X$ such that $\mathrm{Im}(\tau) = X \setminus Gz$ and $G_x = G_z$.

  Because $y$ is a free variable on the left-hand side and does not appear in conditions (1)–(2), the backward implication fails whenever $[G_y]_{N_{G_x}} \neq [G_{\tau(x)}]_{N_{G_x}}$. Moreover, even if $y$ is existentially quantified on the left-hand side (`∃ y, IsElementaryCollapsing τ (stabilizer G x) (stabilizer G y)`) while $x$ remains fixed, the forward implication still fails when $\tau$ collapses an orbit $Gx' \neq Gx$ whose stabilizer $G_{x'}$ coincides with $G_x$.
- **Compiling Lean counterexamples** (`Papers/arxiv_2503_14511/ExamplesAndErrata.lean`):
  - Free parameter $y$: `Papers.arxiv_2503_14511.counterexample_resulto_importante_free_y` (on the five-point $\mathbb{Z}_2$-set `Z2Fin5`, taking $\tau = [1 \mapsto 4]$, $x = 1$, and $y = 2$).
  - Existentially quantified $y$ with fixed $x$: `Papers.arxiv_2503_14511.counterexample_resulto_importante_existential_y` (on `Fin 3` with trivial `Unit` action, taking $\tau(0) = \tau(1) = 2$, $\tau(2) = 0$, $x = 2$, and witness $y = 1$).
- **Repaired Lean statements** (`Papers/arxiv_2503_14511/ElementaryCollapsing.lean`):
  - `Papers.arxiv_2503_14511.exists_witness_isElementaryCollapsing_iff`: for a fixed $x \in X$ on a finite $G$-set $X$,
    $$\bigl(\exists y \in X,\ \mathrm{IsElementaryCollapsingWitness}\ \tau\ G_x\ G_y\ x\ y\bigr) \iff \mathrm{InjOn}\ \tau\ (X \setminus Gx) \wedge \exists z \in X,\ \mathrm{range}(\tau) = X \setminus Gz \wedge G_x = G_z.$$
  - `Papers.arxiv_2503_14511.isSomeElementaryCollapsing_iff`: existentially quantifying the collapsing pair $(x, y)$ on a finite $G$-set $X$,
    $$\mathrm{IsSomeElementaryCollapsing}\ \tau \iff \exists x\, z \in X,\ \mathrm{InjOn}\ \tau\ (X \setminus Gx) \wedge \mathrm{range}(\tau) = X \setminus Gz \wedge G_x = G_z.$$

---

### 2. Right-absorption identity $[x \mapsto y'][x \mapsto y] = [x \mapsto y]$

- **Source location**: Section 3, Proposition 20, `main.tex`, lines 518–522 (`arXiv:2503.14511v2`).
- **Note**: The proposition assumes only that $[x \mapsto y]$ and $[x \mapsto y']$ exist (namely $G_x \leq G_y$ and $G_x \leq G_{y'}$), omitting the distinct-orbit assumption $Gx \neq Gy$ used in the proof when writing $[x \mapsto y'](g \cdot y) = g \cdot y$. When $Gx = Gy$ with $y = h \cdot x \neq x$, $[x \mapsto y]$ acts nontrivially on $Gx$ rather than fixing $y$, so $[x \mapsto y']([x \mapsto y](x)) = [x \mapsto y'](h \cdot x) = h \cdot y'$, which differs from $y = h \cdot x$ whenever $y' \neq x$.
- **Compiling Lean counterexample** (`Papers/arxiv_2503_14511/ExamplesAndErrata.lean`):
  - `Papers.arxiv_2503_14511.counterexample_elemTrans_mul_elemTrans` (on the four-point $\mathbb{Z}_2$-set `Z2Fin4`, taking $x = 1$, $y = 2$, and $y' = 0$).
- **Repaired Lean statement** (`Papers/arxiv_2503_14511/ElementaryCollapsing.lean`):
  - `Papers.arxiv_2503_14511.elemTrans_mul_elemTrans` (adding the explicit hypothesis `MulAction.orbit G x ≠ MulAction.orbit G y`).

---

### 3. Composition identity $[x \mapsto y][y \mapsto x] = [x \mapsto y]$

- **Source location**: Section 3, Proposition 21, `main.tex`, lines 536–541 (`arXiv:2503.14511v2`).
- **Note**: The proposition assumes only that $[x \mapsto y]$ and $[y \mapsto x]$ exist (namely $G_x = G_y$), omitting the distinct-orbit condition $Gx \neq Gy$. When $Gx = Gy$ (so $y = h \cdot x$ for some $h \in G$), $[x \mapsto y]$ and $[y \mapsto x]$ are mutually inverse $G$-equivariant bijections on $Gx$ satisfying $[x \mapsto y][y \mapsto x] = \mathrm{id}_X$, which equals $[x \mapsto y]$ only when $x = y$.
- **Compiling Lean counterexample** (`Papers/arxiv_2503_14511/ExamplesAndErrata.lean`):
  - `Papers.arxiv_2503_14511.counterexample_elemTrans_mul_symm` (on `Z2Fin4`, taking $x = 1$ and $y = 2$).
- **Repaired Lean statements** (`Papers/arxiv_2503_14511/ElementaryCollapsing.lean`):
  - `Papers.arxiv_2503_14511.elemTrans_mul_symm` (when `MulAction.orbit G x ≠ MulAction.orbit G y`).
  - `Papers.arxiv_2503_14511.elemTrans_mul_symm_of_orbit_eq` (establishing `[x ↦ y] * [y ↦ x] = 1` when `MulAction.orbit G x = MulAction.orbit G y`).

---

### 4. Right-absorption $\eta = \eta[x \mapsto y]$ for an elementary collapsing $\eta$

- **Source location**: Section 3, Proposition 22, `main.tex`, lines 555–557 (`arXiv:2503.14511v2`).
- **Note**: The proposition claims that if $\tau = [x \mapsto y]$ is a fixing elementary collapsing and $\eta$ is an elementary collapsing of type $(G_x, [G_y]_{N_{G_x}})$, then $\eta = \eta\tau$. The proof invokes $\eta(x) = \eta(y)$, which requires $(x, y)$ to be an actual collapsing pair for $\eta$ rather than merely sharing the stabilizer-conjugacy type $(G_x, [G_y]_{N_{G_x}})$ (even when $\eta$ is itself a fixing elementary collapsing).
- **Compiling Lean counterexample** (`Papers/arxiv_2503_14511/ExamplesAndErrata.lean`):
  - `Papers.arxiv_2503_14511.counterexample_mul_elemTrans_type` (on `Fin 3` with trivial `Unit` action, taking $\eta = [0 \mapsto 2]$, $x = 0$, and $y = 1$).
- **Repaired Lean statements** (`Papers/arxiv_2503_14511/ElementaryCollapsing.lean`):
  - `Papers.arxiv_2503_14511.mul_elemTrans_eq_of_apply_eq` (assuming `η x = η y`) and `Papers.arxiv_2503_14511.mul_elemTrans_eq_of_witness` (assuming `IsElementaryCollapsingWitness η H K x y`).

---

### 5. $\mathcal{R}$-equivalence of $[x \mapsto y]$ and $[x \mapsto y']$

- **Source location**: Section 4, Proposition 25, `main.tex`, lines 592–594 (`arXiv:2503.14511v2`).
- **Note**: The proposition states that $[x \mapsto y] \sim_{\mathcal{R}} [x \mapsto y']$ whenever $[x \mapsto y]$ and $[x \mapsto y']$ exist ($G_x \leq G_y$ and $G_x \leq G_{y'}$), omitting $Gx \neq Gy$ and $Gx \neq Gy'$. When $Gx = Gy$ and $Gx \neq Gy'$, $[x \mapsto y]$ is surjective whereas $\mathrm{Im}([x \mapsto y']) = X \setminus Gx \subsetneq X$, so they cannot have equal images and hence cannot be $\mathcal{R}$-related.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2503_14511.counterexample_greenR_elemTrans` in `Papers/arxiv_2503_14511/ExamplesAndErrata.lean` (on `Z2Fin4` with $x = 1$, $y = 2$, $y' = 0$).
  - `Papers.arxiv_2503_14511.exists_not_greenR_elemTrans_of_orbit_eq` in `Papers/arxiv_2503_14511/GreenCollapsing.lean` (on a two-point trivial `Unit`-set).
- **Repaired Lean statement** (`Papers/arxiv_2503_14511/GreenCollapsing.lean`):
  - `Papers.arxiv_2503_14511.greenR_elemTrans_of_orbit_ne` (adding `MulAction.orbit G x ≠ MulAction.orbit G y` and `MulAction.orbit G x ≠ MulAction.orbit G y'`).

---

### 6. $\mathcal{R}$-characterization of elementary collapsings and proof witness choice

- **Source location**: Section 4, Lemma 30 and Claims 31–32 in its proof, `main.tex`, lines 654–667 (`arXiv:2503.14511v2`).
- **Discrepancies**:
  1. *Free type parameters*: Lemma 30 asserts that $\tau \in \mathrm{End}_G(X)$ is an elementary collapsing of type $(G_x, [G_y]_{N_{G_x}})$ if and only if there exists a fixing elementary collapsing $[x' \mapsto y']$ with $\tau \sim_{\mathcal{R}} [x' \mapsto y']$. Because $\sim_{\mathcal{R}}$ preserves only the conjugacy class $[G_x]$ and imposes no constraint on $G_y$ beyond $G_x \leq G_y$, the equivalence fails when $x$ and $y$ are held free on the left-hand side.
  2. *Proof construction*: In the forward proof (line 660), the authors set $x' = z$ (where $\mathrm{Im}(\tau) = X \setminus Gz$) and $y' = y$ (where $y \in X \setminus Gx$ satisfies $\tau(y) = \tau(x)$) to form $[z \mapsto y]$. However, $y$ can belong to the missed orbit $Gz$: when $Gy = Gz$, $[z \mapsto y]$ is a bijection rather than a fixing elementary collapsing (and equals $\mathrm{id}_X$ when $y = z$). Choosing $y' = \tau(x)$ instead guarantees $y' \in \mathrm{Im}(\tau) = X \setminus Gz$, hence $Gz \neq Gy'$ and $G_z = G_x \leq G_{\tau(x)}$, so $[z \mapsto \tau(x)]$ is a valid fixing elementary collapsing $\mathcal{R}$-related to $\tau$.
- **Compiling Lean counterexamples**:
  - Free parameters $(x, y)$: `Papers.arxiv_2503_14511.counterexample_el_chido` in `Papers/arxiv_2503_14511/ExamplesAndErrata.lean` (on `Z2Fin4`) and `Papers.arxiv_2503_14511.exists_not_isElementaryCollapsing_same_type_of_greenR` in `Papers/arxiv_2503_14511/GreenCollapsing.lean` (on a four-point `Equiv.Perm (Fin 2)`-set).
  - Proof choice $y' = y$ vs. $y' = \tau(x)$: `Papers.arxiv_2503_14511.counterexample_el_chido_proof_choice` in `Papers/arxiv_2503_14511/ExamplesAndErrata.lean` (on `Fin 3` with trivial `Unit` action, showing $[z \mapsto y] = 1$ whereas $[z \mapsto \tau(x)]$ is a fixing elementary collapsing $\mathcal{R}$-related to $\tau$).
- **Repaired Lean statements** (`Papers/arxiv_2503_14511/GreenCollapsing.lean`):
  - `Papers.arxiv_2503_14511.isSomeElementaryCollapsing_iff_exists_greenR_fixing` and `Papers.arxiv_2503_14511.isSomeElementaryCollapsing_iff_exists_greenR_elemTrans` (existentially quantifying the collapsing type on a finite $G$-set $X$).

## Source & Attribution

- **Title**: *Green relations over finite monoids of $G$-equivariant functions*
- **Author(s)**: Ramón H. Ruiz-Medina, Victor M. Lara-Gómez (Centro Universitario de Ciencias Exactas e Ingenierías, Universidad de Guadalajara, Guadalajara, México)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.14511v2 (`arXiv:2503.14511v2`; arXiv math.GR, 2025-03-20)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Coverage**: All formalizable definitions, lemmas, propositions, theorems, corollaries, and concrete $\mathbb{Z}_2$-set examples across Sections 1–4 of `main.tex` (`arXiv:2503.14511v2`) are formalized under `namespace Papers.arxiv_2503_14511`.
- **Standing finiteness assumption**: The preprint's abstract specifies that $X$ is a finite $G$-set. In Lean, `[Finite X]` is stated explicitly on results that require finiteness (such as bijective extensions of injective equivariant maps on invariant subsets, the complement-injectivity and complement-orbit characterization of elementary collapsings, the $\mathcal{R}$-relation reduction to fixing elementary collapsings, and $\mathcal{D}$-class closure), while results that hold over arbitrary $G$-sets are proved without `[Finite X]`.
- **Statement discrepancies**: Six unguarded statements and one proof witness choice in Sections 3 and 4 omit side conditions (`Gx ≠ Gy`, `Gx ≠ Gy'`, or `(x, y) ∈ ker(η)`) or existential quantification over the collapsing pair `(x, y)`. Both the amended statements with sharp hypotheses and compiling finite-set counterexamples are included and documented in [Formalization Notes](#formalization-notes).
- **Diagram assets**: The concrete finite $\mathbb{Z}_2$-sets and transformations depicted in the source paper's figures (Examples 1–4) are explicitly constructed and verified in [ExamplesAndErrata.lean](Papers/arxiv_2503_14511/ExamplesAndErrata.lean).

---

## Module Structure

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2503_14511.lean](Papers/arxiv_2503_14511/) | Top-level umbrella re-exporting all formalization modules |
| [EquivariantEnd.lean](Papers/arxiv_2503_14511/EquivariantEnd.lean) | Sections 1–2: monoid $\mathrm{End}_G(X)$, units $\mathrm{Aut}_G(X)$, conjugacy classes, stabilizer strata, point-mapping criteria, constant maps, bijective extensions, and kernel/image Green relation criteria |
| [ElementaryCollapsing.lean](Papers/arxiv_2503_14511/ElementaryCollapsing.lean) | Section 3: elementary collapsings of type $(H, [K]_{N_H})$, repaired complement characterization, bijective support $\widehat{\tau}$, constant elementary collapsings, fixing elementary transformations `[x ↦ y]`, and repaired composition laws |
| [GreenCollapsing.lean](Papers/arxiv_2503_14511/GreenCollapsing.lean) | Section 4: $\mathcal{L}$-, $\mathcal{R}$-, $\mathcal{H}$-, and $\mathcal{D}$-relations on elementary collapsings and `[x ↦ y]`, stabilizer-conjugacy invariants, uniqueness of fixing elementary collapsings per $\mathcal{H}$-class, and counterexamples |
| [ExamplesAndErrata.lean](Papers/arxiv_2503_14511/ExamplesAndErrata.lean) | Explicit $\mathbb{Z}_2$-sets `Z2Fin4` and `Z2Fin5` for Examples 1–4 and compiling counterexamples for all six source statement discrepancies |

---

## Source Correspondence

### Section 1: Introduction

| Source Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2503_14511`) | Module |
|:--- |:--- |:--- |
| Monoid $\mathrm{End}_G(X)$ & group of units $\mathrm{Aut}_G(X)$ | `EquivariantEnd`, `EquivariantEnd.isUnit_iff_bijective` | `EquivariantEnd.lean` |
| Conjugacy classes $[H]$, strata $\mathcal{B}_H$, $\mathcal{B}_{[H]}$, $\ker(f)$ | `conjClass`, `stabilizerStratum`, `conjClassStratum`, `mapKernel` | `EquivariantEnd.lean` |
| Green's relations $\sim_{\mathcal{L}}, \sim_{\mathcal{R}}, \sim_{\mathcal{H}}, \sim_{\mathcal{D}}$ | `EquivariantEnd.greenL_iff`, `greenR_iff`, `greenH_iff`, `greenD_iff` | `EquivariantEnd.lean` |
| Lemma 1 (i) | `exists_equivariantEnd_apply_eq_iff` | `EquivariantEnd.lean` |
| Lemma 1 (ii) | `exists_bijective_equivariantEnd_apply_eq_iff`, `exists_unit_equivariantEnd_apply_eq_iff` | `EquivariantEnd.lean` |
| Proposition 2 (constant maps) | `const_equivariant_iff_stabilizer_eq_top` | `EquivariantEnd.lean` |
| Example 3 ($\mathbb{Z}_2$ on $\{0,1,2,3\}$) | `Z2Fin4`, `card_equivariantEnd_z2Fin4` | `ExamplesAndErrata.lean` |
| Proposition 4 ($\mathcal{L}$-stabilizer invariance) | `stabilizer_apply_eq_of_greenL` | `EquivariantEnd.lean` |

### Section 2: Preliminary Results

| Source Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2503_14511`) | Module |
|:--- |:--- |:--- |
| Lemma 5 ($\mathcal{L}$-equivalence of constant maps) | `greenL_of_const` | `EquivariantEnd.lean` |
| Lemma 6 (singleton $\mathcal{R}$-class of constant maps) | `eq_of_greenR_of_const` | `EquivariantEnd.lean` |
| Lemma 7 (bijective extension from invariant subset) | `exists_bijective_extension_of_subMulAction` | `EquivariantEnd.lean` |
| Theorem 8 ($\tau \sim_{\mathcal{L}} \eta \iff \ker(\tau) = \ker(\eta)$) | `greenL_iff_ker_eq`, `greenL_iff_mapKernel_eq` | `EquivariantEnd.lean` |
| Lemma 9 ($\tau \sim_{\mathcal{R}} \eta \implies \mathrm{Im}(\tau) = \mathrm{Im}(\eta)$) | `range_eq_of_greenR` | `EquivariantEnd.lean` |
| Remark 10 & Example 11 (equal image, not $\sim_{\mathcal{R}}$) | `exists_range_eq_and_not_greenR`, `example2_same_range_not_greenR` | `EquivariantEnd.lean`, `ExamplesAndErrata.lean` |
| Lemma 12 (kernel inclusions) | `smul_mem_mapKernel_of_apply_eq`, `smul_mem_mapKernel_of_inv_mul_mem_stabilizer` | `EquivariantEnd.lean` |

### Section 3: Elementary Collapsings

| Source Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2503_14511`) | Module |
|:--- |:--- |:--- |
| $N$-conjugacy class $[K]_N$ | `nConjugacyClass`, `mem_nConjugacyClass_iff` | `EquivariantEnd.lean` |
| Definition 13 (elementary collapsing of type $(H, [K]_{N_H})$) | `collapsingKernel`, `IsElementaryCollapsingWitness`, `IsElementaryCollapsing`, `IsSomeElementaryCollapsing` | `ElementaryCollapsing.lean` |
| Example 14 (`(3000)` on $\mathbb{Z}_2$-set) | `example14_nonfixing_isElementaryCollapsing`, `exists_nonfixing_isElementaryCollapsing` | `ExamplesAndErrata.lean`, `ElementaryCollapsing.lean` |
| Proposition 15 (repaired) | `exists_witness_isElementaryCollapsing_iff`, `isSomeElementaryCollapsing_iff` | `ElementaryCollapsing.lean` |
| Bijective support $\widehat{\tau}$ | `bijectiveSupport`, `exists_bijectiveSupport` | `ElementaryCollapsing.lean` |
| Proposition 16 (constant elementary collapsing iff $\lvert X/G \rvert = 2$) | `const_isSomeElementaryCollapsing_iff`, `const_isSomeElementaryCollapsing_iff_card_eq_two` | `ElementaryCollapsing.lean` |
| Fixing elementary collapsing & `[x ↦ y]` | `IsFixingElementaryCollapsing`, `elemTrans` | `ElementaryCollapsing.lean` |
| Lemma 17 (`[x ↦ y]` is fixing elementary collapsing for $Gx \neq Gy$) | `isElementaryCollapsingWitness_elemTrans`, `isFixingElementaryCollapsing_elemTrans` | `ElementaryCollapsing.lean` |
| Lemma 18 (every fixing elementary collapsing is `[x ↦ y]`) | `exists_eq_elemTrans_of_isFixingElementaryCollapsing` | `ElementaryCollapsing.lean` |
| Proposition 19 (`[x ↦ y] = [g • x ↦ g • y]`) | `elemTrans_smul_smul` | `ElementaryCollapsing.lean` |
| Proposition 20 (`[x ↦ y'][x ↦ y] = [x ↦ y]`, repaired) | `elemTrans_mul_elemTrans` | `ElementaryCollapsing.lean` |
| Proposition 21 (`[x ↦ y][y ↦ x] = [x ↦ y]`, repaired) | `elemTrans_mul_symm`, `elemTrans_mul_symm_of_orbit_eq` | `ElementaryCollapsing.lean` |
| Proposition 22 (`η = η[x ↦ y]`, repaired) | `mul_elemTrans_eq_of_apply_eq`, `mul_elemTrans_eq_of_witness` | `ElementaryCollapsing.lean` |

### Section 4: Green's Relations over Elementary Collapsings

| Source Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2503_14511`) | Module |
|:--- |:--- |:--- |
| Proposition 23 (`[x ↦ y] ~_L [y ↦ x]`) | `greenL_elemTrans_symm` | `GreenCollapsing.lean` |
| Lemma 24 (`[x ↦ y]` and `[y ↦ x]` not $\sim_{\mathcal{R}}$ for $Gx \neq Gy$) | `not_greenR_elemTrans_symm` | `GreenCollapsing.lean` |
| Proposition 25 (`[x ↦ y] ~_R [x ↦ y']`, repaired) | `greenR_elemTrans_of_orbit_ne` | `GreenCollapsing.lean` |
| Proposition 26 (`[x ↦ y] ~_R [x' ↦ y'] ↔ ∃ g, x' = g • x`) | `greenR_elemTrans_iff_exists_smul` | `GreenCollapsing.lean` |
| Theorem 27 ($\mathcal{L}$-preservation of elementary collapsing type) | `isElementaryCollapsing_of_greenL`, `isSomeElementaryCollapsing_of_greenL` | `GreenCollapsing.lean` |
| Example 28 (same collapsing type, not $\sim_{\mathcal{L}}$) | `example3_same_type_not_greenL` | `ExamplesAndErrata.lean` |
| Corollary 29 ($\mathcal{H}$-preservation of elementary collapsing type) | `isElementaryCollapsing_of_greenH` | `GreenCollapsing.lean` |
| Lemma 30 (repaired $\mathcal{R}$-reduction) | `isSomeElementaryCollapsing_iff_exists_greenR_fixing`, `isSomeElementaryCollapsing_iff_exists_greenR_elemTrans` | `GreenCollapsing.lean` |
| Corollary 33 ($\tau \sim_{\mathcal{R}} \eta \iff \mathrm{Im}(\tau) = \mathrm{Im}(\eta)$) | `greenR_iff_range_eq_of_isSomeElementaryCollapsing` | `GreenCollapsing.lean` |
| Corollary 34 & Lemma 35 ($\mathcal{R}$-preservation & $H \sim_G H'$) | `conj_of_greenR_of_isElementaryCollapsing`, `exists_eq_conjSubgroup_of_greenR_of_isElementaryCollapsing`, `isSomeElementaryCollapsing_and_conj_of_greenR`, `isSomeElementaryCollapsing_and_exists_eq_conjSubgroup_of_greenR` | `GreenCollapsing.lean` |
| Example 36 (5-point $\mathbb{Z}_2$-set, not $\sim_{\mathcal{H}}$ to fixing) | `Z2Fin5`, `example4_not_greenH_fixing`, `example4_32444_not_greenH_fixing`, `example4_44014_not_greenH_fixing`, `example4_44104_not_greenH_fixing` | `ExamplesAndErrata.lean` |
| Theorem 37 (uniqueness of fixing elementary collapsing per $\mathcal{H}$-class) | `eq_of_greenH_of_isFixingElementaryCollapsing` | `GreenCollapsing.lean` |
| Corollary 38 ($\mathcal{D}$-class closure of elementary collapsings) | `isSomeElementaryCollapsing_of_greenD` | `GreenCollapsing.lean` |

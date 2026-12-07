# Multiple Rota–Baxter Algebras and Multiple Rota–Baxter Modules (`arXiv:2504.16643v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jun He, Xiaosong Peng, and Yi Zhang**, *"Multiple Rota-Baxter algebra and multiple Rota-Baxter modules"*, `arXiv:2504.16643v1`.

## Formalization Notes

- **Paper**: Jun He, Xiaosong Peng, and Yi Zhang, *Multiple Rota-Baxter algebra and multiple Rota-Baxter modules*, `arXiv:2504.16643v1` (https://arxiv.org/abs/2504.16643).

### 1. Theorem 4.7 (`main.tex`, lines 1542–1563)

#### Compiled source statement
Theorem 4.7 states that for every flat right $(R, P_\Omega)$-module $(M, \mathfrak{m}_\Omega)$, there exists a natural right $R$-module isomorphism
$$M \otimes_{(R, P_\Omega)} R \cong M.$$

#### Mathematical analysis
In the proof of Theorem 4.7 (`main.tex`, line 1547), the canonical algebra inclusion $\varphi : R \hookrightarrow R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ is used as a left $(R, P_\Omega)$-module homomorphism from $(R, P_\Omega)$ to $(R_{\mathrm{MRB}}\langle Q_\Omega\rangle, \overline{P}_\Omega)$, where $\overline{P}_\omega(a) = Q_\omega a$. For $\varphi$ to intertwine $P_\omega$ and $\overline{P}_\omega$, the identity $\varphi(P_\omega(r)) = Q_\omega \varphi(r)$ would have to hold in $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ for all $\omega \in \Omega$ and $r \in R$ (in particular $P_\omega(1_R) = Q_\omega$), whereas $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ only imposes the quadratic operator relations
$$Q_\alpha r Q_\beta - P_\alpha(r) Q_\beta + Q_\beta P_\alpha(r) + \lambda_\beta Q_\alpha r + \lambda_\alpha Q_\beta r = 0.$$
More directly, in $M \otimes_{(R, P_\Omega)} R$ the operator-balancing relation $\mathfrak{m}_\omega(m) \otimes r = m \otimes P_\omega(r)$ forces $\mathfrak{m}_\omega(m) \otimes r = 0$ whenever $P_\omega = 0$, whereas $\mathfrak{m}_\omega$ need not vanish on a flat right $(R, P_\Omega)$-module.

#### Verified counterexample (`Papers/arxiv-2504.16643/FlatModule.lean`)
Take the commutative unital base ring $k = \mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`), the nonempty singleton operator index set $\Omega = \{*\}$ (`Unit`), weight $\lambda_* = 0$, the unital $k$-algebra $R = \mathbb{Z}/2\mathbb{Z}$ with $P_* = 0$, and the right $(R, P_\Omega)$-module $M = (\mathbb{Z}/2\mathbb{Z})^2$ equipped with the shift operator $\mathfrak{m}_*(a, b) = (0, a)$ (`errataFlatModOp`):
- $(R, P_\Omega)$ is a multiple Rota–Baxter algebra of pair weight $(0, 0)$ (`isMultipleRotaBaxterAlgebra_errataZero`) and an $(R, P_\Omega)$-$(R, P_\Omega)$-bimodule over itself (`isMRBBimodule_errataZero`).
- $(M, \mathfrak{m}_\Omega)$ is a right $(R, P_\Omega)$-module (`isRightMRBModule_errataFlatMod`). Moreover, in every left $(R, P_\Omega)$-module $(S, \mathfrak{s}_\Omega)$, the identity $P_*(1)\mathfrak{s}_*(s) = \mathfrak{s}_*(1 \cdot \mathfrak{s}_*(s)) + \mathfrak{s}_*(P_*(1)s)$ reduces to $\mathfrak{s}_*^2 = 0$ (`errataZero_leftOp_sq_eq_zero`), yielding a natural additive isomorphism $M \otimes_{(R, P_\Omega)} S \simeq+ S$ via $(a, b) \otimes s \mapsto a s + b \mathfrak{s}_*(s)$ with inverse $s \mapsto (1, 0) \otimes s$ (`errataFlatTensorEquiv`). Consequently $M \otimes_{(R, P_\Omega)} -$ is naturally isomorphic to the forgetful functor and preserves all short exact sequences, so $(M, \mathfrak{m}_\Omega)$ is flat (`isFlatRightMRBModule_errataFlatMod`).
- Taking $S = R$ gives $|M \otimes_{(R, P_\Omega)} R| = |\mathbb{Z}/2\mathbb{Z}| = 2$ (`errataFlatTensorSelfEquiv`), whereas $|M| = |(\mathbb{Z}/2\mathbb{Z})^2| = 4$. Thus there is no right $R$-module isomorphism (`not_nonempty_rightLinearEquiv_errataFlatTensorSelf`), no additive group isomorphism (`not_nonempty_addEquiv_errataFlatTensorSelf`), and no set bijection (`not_nonempty_equiv_errataFlatTensorSelf`) between $M \otimes_{(R, P_\Omega)} R$ and $M$.

#### Amended statements (`Papers/arxiv-2504.16643/FlatModule.lean`)
Both natural formulations suggested by the proof of Theorem 4.7 hold in full generality and are formalized in `Papers/arxiv-2504.16643/FlatModule.lean`:
1. **Operator-ring right unit isomorphism**: Replacing $(R, P_\Omega)$ by the rank-$1$ free left $(R, P_\Omega)$-module $(R_{\mathrm{MRB}}\langle Q_\Omega\rangle, \overline{P}_\Omega)$ (as in the final line of the proof of Theorem 4.7), every right $(R, P_\Omega)$-module $(M, \mathfrak{m}_\Omega)$ — and in particular every flat right $(R, P_\Omega)$-module — satisfies a canonical right $R$-module isomorphism
   $$M \otimes_{(R, P_\Omega)} R_{\mathrm{MRB}}\langle Q_\Omega\rangle \simeq_R M$$
   sending $m \otimes a \mapsto m \cdot a$ with inverse $m \mapsto m \otimes 1$ (`mrbTensorOperatorRingRightLinearEquiv`, `IsFlatRightMRBModule.tensorOperatorRingRightLinearEquiv`).
2. **Necessary and sufficient compatibility criterion for $M \otimes_{(R, P_\Omega)} R \cong M$**: An additive homomorphism $\Phi : M \otimes_{(R, P_\Omega)} R \to M$ satisfying $\Phi(m \otimes r) = m r$ exists if and only if $\mathfrak{m}_\omega(m) r = m P_\omega(r)$ for all $\omega \in \Omega$, $m \in M$, and $r \in R$ (`exists_addMonoidHom_tmul_eq_smul_iff`). Under this right module-constant compatibility condition, $m \otimes r \mapsto m r$ with inverse $m \mapsto m \otimes 1_R$ is an additive isomorphism (`mrbTensorSelfRightAddEquiv`) and, whenever $(R, P_\Omega, r_{\mathrm{op}})$ is an $(R, P_\Omega)$-$(R, P_\Omega)$-bimodule, a right $R$-module isomorphism (`mrbTensorSelfRightLinearEquiv`).

## Source & Attribution

- **Title**: *Multiple Rota-Baxter algebra and multiple Rota-Baxter modules*
- **Author(s)**: Jun He, Xiaosong Peng, Yi Zhang
- **Copyright**: Copyright © 2025 Jun He, Xiaosong Peng, Yi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16643 (`arXiv:2504.16643v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2504_16643` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture or preprint hypotheses.

Over an arbitrary commutative unital base ring $k$, operator index type $\Omega$, and (not necessarily commutative) unital associative $k$-algebra $R$, this formalization covers Sections 2–4 of `arXiv:2504.16643v1`:

1. **Multiple Rota–Baxter algebras, modules, and bimodules (Section 2.1)**: general pair-weight $(\mu_\Omega, \nu_\Omega)$ and diagonal pair-weight $(\lambda_\Omega, \lambda_\Omega)$ multiple Rota–Baxter operators, bridges to classical Rota–Baxter operators (`PaperLib.RingTheory.RotaBaxter.Basic`) and matching Rota–Baxter algebras, operator-invariant left ideals, left and right $(R, P_\Omega)$-modules, bundled morphisms and equivalences (`LeftMRBHom`, `LeftMRBEquiv`, `RightMRBHom`, `RightMRBEquiv`), quotient modules and first isomorphism theorems, stability under finitely supported $k$-linear operator combinations, and $(R, P_\Omega)$-$(R', P'_\Omega)$-bimodules.
2. **Free and restricted free multiple Rota–Baxter modules (Sections 2.2–2.3)**: universal property and explicit graded tensor-product direct-sum construction of the free left $\Omega$-operated $R$-module $M_R(X)$ with stage filtration $M_n(X)$, quotient construction $M_R(X)/I_X$ of the free left $(R, P_\Omega)$-module on $X$, quotient presentations of arbitrary and finitely generated left $(R, P_\Omega)$-modules, module constants $MC(M)$, restricted free left $(R, P_\Omega)$-modules on $X \to_0 R$, and the singleton characterization $(R, P_\Omega) \simeq \widetilde{F}(\{*\}).$
3. **Hom functors, operator ring $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$, and projective/injective modules (Sections 3.1–3.2)**: bundled preadditive categories $_{(R, P_\Omega)}\mathbf{Mod}$ and $\mathbf{Mod}_{(R, P_\Omega)}$, bimodule-induced multiple Rota–Baxter structures on $\mathrm{Hom}$ spaces, construction of the unital associative operator ring $R_{\mathrm{MRB}}\langle Q_\Omega\rangle = k\langle R, k\langle Q_\Omega\rangle\rangle / I_{R, Q_\Omega}$ via `FreeAlgebra` and `RingQuot`, additive categorical equivalences $_{(R, P_\Omega)}\mathbf{Mod} \simeq R_{\mathrm{MRB}}\langle Q_\Omega\rangle\text{-}\mathbf{Mod}$ and $\mathbf{Mod}_{(R, P_\Omega)} \simeq \mathbf{Mod}\text{-}R_{\mathrm{MRB}}\langle Q_\Omega\rangle$, free-implies-projective, Baer's criterion over left $(R, P_\Omega)$-ideals of $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$, injectivity of divisible coinduced modules $\mathrm{Hom}_{\mathbb{Z}}(R_{\mathrm{MRB}}\langle Q_\Omega\rangle, G)$, and existence of enough projective and injective objects.
4. **Tensor products, tensor–Hom adjunction, and flat multiple Rota–Baxter modules (Sections 4.1–4.2)**: $(R, P_\Omega)$-bilinear maps, explicit quotient construction $G/I$ of $M \otimes_{(R, P_\Omega)} N$ on `FreeAbelianGroup (M × N)`, equivalence with `TauCeti.BalancedTensorProduct` over $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$, additive tensor functors into $\mathbf{Ab}$, bimodule-induced structures on tensor products, the $k$-linear tensor–$\mathrm{Hom}$ isomorphism and categorical adjunction, right exactness, flat multiple Rota–Baxter modules, direct sums and tensor–direct-sum distributivity, and the flatness of free and projective left $(R, P_\Omega)$-modules.

**Note on Theorem 4.7**: As documented in `## Formalization Notes`, the unguarded self-tensor isomorphism $M \otimes_{(R, P_\Omega)} R \cong M$ stated in Theorem 4.7 does not hold in general for flat right $(R, P_\Omega)$-modules (a finite counterexample of cardinality $2 \neq 4$ over $k = R = \mathbb{Z}/2\mathbb{Z}$ is proved in `FlatModule.lean`). Both sharp amended forms — the canonical right $R$-module isomorphism $M \otimes_{(R, P_\Omega)} R_{\mathrm{MRB}}\langle Q_\Omega\rangle \simeq_R M$ over the operator ring and the exact operator-compatibility criterion $\mathfrak{m}_\omega(m) r = m P_\omega(r)$ for $M \otimes_{(R, P_\Omega)} R \simeq_R M$ — are proved in `FlatModule.lean`.

## Module Map

| Module | Contents | Source Coverage (`main.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv-2504.16643/Basic.lean` | Multiple Rota–Baxter algebras, left/right modules, submodules, quotients, linear combinations of operators, bimodules, and non-commutative multi-operator benchmarks | Section 2.1 (Def. 2.1–2.8, Rem. 2.2, Lem. 2.4, Ex. 2.5, Prop. 2.6) |
| `Papers/arxiv-2504.16643/FreeModule.lean` | Free left $\Omega$-operated modules $M_R(X)$, free left $(R, P_\Omega)$-modules $M_R(X)/I_X$, quotient presentations, module constants $MC(M)$, and restricted free modules | Sections 2.2–2.3 (Def. 2.9, 2.12, 2.15; Prop. 2.10, 2.11, 2.13; Thm. 2.14, 2.16; Cor. 2.17) |
| `Papers/arxiv-2504.16643/HomFunctor.lean` | Categories $_{(R, P_\Omega)}\mathbf{Mod}$ and $\mathbf{Mod}_{(R, P_\Omega)}$, $\mathrm{Hom}$ subgroups/$k$-submodules, and bimodule-induced structures on $\mathrm{Hom}$ spaces | Section 3.1 (Prop. 3.1–3.2) |
| `Papers/arxiv-2504.16643/OperatorRing.lean` | Operator ring $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$, rank-$1$ universal property, module equivalences, and left-ideal correspondence | Section 3.2 (Def. 3.6, Prop. 3.7) |
| `Papers/arxiv-2504.16643/ProjInj.lean` | Categorical equivalences with $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$-modules, projective/injective modules, Baer's criterion, divisible coinduced modules, enough projectives and injectives | Section 3.2 (Def. 3.3, 3.5; Prop. 3.4, 3.7–3.9; Thm. 3.10) |
| `Papers/arxiv-2504.16643/TensorProduct.lean` | $(R, P_\Omega)$-bilinear maps, $G/I$ construction of $M \otimes_{(R, P_\Omega)} N$, operator-ring tensor bridge, additive tensor functors, bimodule tensor structures, and tensor–$\mathrm{Hom}$ adjunction | Section 4.1 (Def. 4.1; Thm. 4.2, 4.5; Prop. 4.3–4.4) |
| `Papers/arxiv-2504.16643/FlatModule.lean` | Short exact sequences, right exactness of tensor products, flat right/left $(R, P_\Omega)$-modules, and Theorem 4.7 counterexample and adjusted formulations | Section 4.2 (Def. 4.6, Thm. 4.7) |
| `Papers/arxiv-2504.16643/ProjectiveFlat.lean` | Direct sums of left $(R, P_\Omega)$-modules, componentwise injectivity, tensor distributivity over direct sums, and flatness of direct sums, free modules, and projective modules | Section 4.2 (Lem. 4.8, 4.9, 4.12; Prop. 4.10; Thm. 4.11, 4.13) |
| `Papers/arxiv-2504.16643.lean` | Top-level public umbrella re-exporting all modules of the formalization | All sections |

# $\mathrm{PSL}_2$ Tropicalization and Lines on Surfaces (`arXiv:2503.10182`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mikhail Shkolnikov and Peter Petrov, *"$\mathrm{PSL}_2$ tropicalization
and lines on surfaces"* (`arXiv:2503.10182`, 2025). Every definition, lemma, and theorem in the
compiled source `GokovaShkolnikovPetrov.tex` is formalized in `namespace Papers.arxiv_2503_10182`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *$PSL_2$ tropicalization and lines on surfaces*
- **Author(s)**: Mikhail Shkolnikov, Peter Petrov
- **Copyright**: Copyright © 2025 Mikhail Shkolnikov, Peter Petrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.10182 (`arXiv:2503.10182v2`); arXiv math.AG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Classical toric tropical geometry studies subvarieties of $(\mathbb{C}^*)^n$ via coordinatewise
logarithmic and phase maps and non-Archimedean valuations over the field $\mathbb{K}$ of complex
Puiseux series. Shkolnikov and Petrov develop a non-abelian counterpart for
$\mathrm{PSL}_2(\mathbb{C}) = \mathbb{C}P^3 \setminus \mathcal{Q}$, the complement in
$\mathbb{C}P^3 = \mathbb{P}(\mathrm{Mat}_{2\times 2}(\mathbb{C}))$ of the determinant quadric
$\mathcal{Q} = \{[A] \mid \det A = 0\}$:

1. **Spherical amoeba, coamoeba, and cone compactification (§2)**: Polar decomposition on
   $\mathrm{SL}_2(\mathbb{C})$ defines the spherical amoeba
   $\mu([A]) = [A A^*] \in \mathbb{H}^3$ and spherical coamoeba
   $\Theta([A]) = [(A A^*)^{-1/2} A] \in \mathrm{PSU}_2$, together with the real matrix
   homothety $H_s([A]) = [(A A^*)^{(s-1)/2} A]$. Identifying $\mathbb{C}P^3$ with the open mapping
   cone $(\mathcal{S} \times [0, \infty)) / \!\sim \;\sqcup\; \mathcal{Q}$ over the circle bundle
   $\mathcal{S} = \{([B], [U]) \in \mathcal{Q} \times \mathrm{PSU}_2 \mid B U^* + \operatorname{adj}(B U^*)^T = 0\}$
   gives a canonical geometric target `ConePoint` (`coneEquivCP3`).
2. **Non-Archimedean valuation and phase-limit correspondence (§3)**: For Puiseux matrices
   $[A] \in \mathbb{K}P^3$, normalizing to $\det A = 1$ (or $\det A = 0$) and extracting the
   leading asymptotic term $A(t) = B\,t^{-r} + o(t^{-r})$ produces the valuation map
   $\mathrm{VAL} : \mathbb{K}P^3 \to \mathrm{ConePoint}$, which agrees with the $t \to 0^+$ limit
   of $H_{-1/\log\lvert t\rvert}([A(t)])$.
3. **Tropicalization of projective lines (§4)**: Depending on whether a projective line
   $L \subset \mathbb{K}P^3$ meets the quadric $\mathcal{Q}_{\mathbb{K}}$ tangentially,
   transversally in two distinct points, or lies entirely inside $\mathcal{Q}_{\mathbb{K}}$, its
   valuation image $\mathrm{VAL}(L)$ is computed explicitly as a piecewise-cylindrical complex in
   `ConePoint` (Theorems 1 and 2, plus the quadric-ruling case and exhaustive trichotomy).
4. **Tropicalization of surfaces and absence of lines for $d > 3$ (§§5–6)**: For degenerating
   surfaces $S_d \subset \mathbb{K}P^3$ of degree $d = 2n$ or $d = 2n + 1$ defined by
   $\sum_{j=0}^n t^j (\det X)^{n-j} f_{2j+\delta}(X) = 0$, $\mathrm{VAL}(S_d)$ is bounded inside
   an explicit stratified subset of cylinders over the quadric curves $C_j = \mathcal{Q} \cap \{f_{2j+\delta} = 0\}$
   and critical-height sections (Theorems 3 and 4). Using Segre ruling geometry on
   $\mathcal{Q} \cong \mathbb{P}^1 \times \mathbb{P}^1$ and Zariski-open discriminant/resultant
   genericity on the polynomial coefficients, no projective line can have its $\mathrm{VAL}$-image
   contained in $\mathrm{VAL}(S_d)$ when $d > 3$; consequently, generic surfaces of degree $d > 3$
   in $\mathbb{K}P^3$ contain no projective lines (Theorem 5).

## Module Guide

All modules live under `Papers/arxiv_2503_10182/` inside `namespace Papers.arxiv_2503_10182`
and are re-exported by `Papers/arxiv_2503_10182.lean`:

| Module | Lines | Contents |
|:--- | ---: |:--- |
| `Defs.lean` | 753 | Ambient matrix/projective spaces (`CP3`, `KP3`), quadric `QuadricC`, `PSL2C`, quaternionic involution `realInvolution`, `PSU2`, hyperbolic locus `Hyp3`, and polar decomposition (`polarHerm`, `polarUnit`). |
| `ConeVal.lean` | 778 | Spherical amoeba `amoebaMap`, coamoeba `coamoebaMap`, homothety `homothety`/`homothetyLift`, circle bundle `CircleBundle`, cone model `ConePoint`, and bijection `coneEquivCP3`. |
| `PuiseuxVal.lean` | 607 | Puiseux leading-term extraction (`matMinOrder`, `matTopExp`, `matLead`) and non-Archimedean valuation `VAL : KP3 → ConePoint`. |
| `ResultantCorank.lean` | 762 | Sylvester matrix corank-2 factor theorem, homogeneous binary-form discriminants and resultants (`binFormRes`, `binFormDisc`, `binFormRoots`). |
| `SegreQuadric.lean` | 855 | Projective lines `IsProjLine`, Segre isomorphism $\mathbb{P}^1 \times \mathbb{P}^1 \cong \mathcal{Q}$ (`segreEquiv`), the two ruling families (`rulingLine1`, `rulingLine2`), and bihomogeneous pullbacks (`pullbackBihomog`). |
| `PencilWitness.lean` | 954 | Fiber resultants and discriminants (`bihomogVRes`, `bihomogVDisc`) controlling shared roots and simple-root counts along quadric rulings. |
| `PhaseLimit.lean` | 1,160 | **Lemma 1** (`coamoebaMap_eq_mk_add_realInvolutionMat`) and **Lemma 2** (`asymptotic_det_one_dichotomy`, `tendsto_homothetyLift_inv_log_of_det_one`, `tendsto_homothetyLift_inv_log_of_det_zero`). |
| `Lines.lean` | 1,126 | Cone-image shapes for tangent, secant, and quadric lines, and **Theorem 1** (`val_image_tangent_line`). |
| `SecantLines.lean` | 1,465 | **Theorem 2** (`val_image_secant_line`) in both positive-order ($r > 0$) and zero-order ($r = 0$) regimes. |
| `QuadricLines.lean` | 700 | Quadric-line valuation image (`val_image_quadric_line`), line–quadric intersection trichotomy (`projLine_quadric_trichotomy`), and full classification (`val_image_projLine_classification`). |
| `Surfaces.lean` | 853 | Degenerating surface families `surfaceLocus`, tropical strata (`sigmaInf`, `sigmaRegEven`, `sigmaRegOdd`, `sigmaCrit`, `sigmaZero`), **Theorem 3** (`val_image_evenSurface_subset`), and **Theorem 4** (`val_image_oddSurface_subset`). |
| `GenericWitnesses.lean` | 1,411 | Concrete polynomial witnesses and universal discriminant polynomial `genericDiscPoly` (`genericDiscPoly_ne_zero`) certifying nonvanishing of all ruling discriminants and resultants. |
| `LinesOnSurfaces.lean` | 946 | Zariski-open dense parameter set `genericSurfaceCoeffs`, gap-argument exclusion across all five line-image types, **Theorem 5** (`no_line_val_subset_genericSurface`, `no_line_val_subset_surface`, `no_line_subset_surface`), and joint non-vacuity (`exists_generic_surface_and_line`). |

## Source-to-Lean Correspondence

| Paper item (`GokovaShkolnikovPetrov.tex`) | Lean declaration(s) in `Papers.arxiv_2503_10182` | Module |
|:--- |:--- |:--- |
| §2 Definitions: $\mathcal{Q}$, $\mathrm{PSL}_2(\mathbb{C})$, $J$, $\mathrm{PSU}_2$, $\mathbb{H}^3$ | `QuadricC`, `PSL2C`, `realInvolution`, `PSU2`, `Hyp3` | `Defs.lean` |
| §2 Equations `(1)`–`(3)`: $\mu$, $\Theta$, $H_s$, $\mathcal{S}$, cone $\simeq \mathbb{C}P^3$ | `amoebaMap`, `coamoebaMap`, `homothety`, `CircleBundle`, `ConePoint`, `coneEquivCP3` | `ConeVal.lean` |
| §2 **Lemma 1** (`\label{lem_sphcoam}`, line 117) | `coamoebaMap_eq_mk_add_realInvolutionMat` | `PhaseLimit.lean` |
| §3 Valuation $\mathrm{VAL} : \mathbb{K}P^3 \to \mathbb{C}P^3$ (eq. `(5)`) | `VAL`, `VAL_mk_of_det_zero`, `VAL_mk_of_det_one_zero`, `VAL_mk_of_det_one_pos` | `PuiseuxVal.lean` |
| §3 **Lemma 2** (`\label{lem_tropofpoint}`, line 169) | `asymptotic_det_one_dichotomy`, `tendsto_homothetyLift_inv_log_of_det_one`, `tendsto_homothetyLift_inv_log_of_det_zero` | `PhaseLimit.lean` |
| §4 **Theorem 1** (`\label{thm_tangentlines}`, line 206; eqs. `(6)`–`(7)`) | `tangentLineConePos`, `tangentLineConeZero`, `val_image_tangent_line` | `Lines.lean` |
| §4 **Theorem 2** (`\label{thm_generalline}`, line 246; eqs. `(8)`–`(9)`) | `secantLineConePos`, `secantLineConeZero`, `val_image_secant_line` | `Lines.lean`, `SecantLines.lean` |
| §4 Lines in $\mathcal{Q}_{\mathbb{K}}$ & exhaustive line classification (lines 198–204) | `quadricLineCone`, `val_image_quadric_line`, `projLine_quadric_trichotomy`, `val_image_projLine_classification` | `QuadricLines.lean` |
| §5 **Theorem 3** (`\label{thm_evendegree}`, line 302) | `val_image_evenSurface_subset` | `Surfaces.lean` |
| §5 **Theorem 4** (`\label{thm_odddegree}`, line 341) | `val_image_oddSurface_subset` | `Surfaces.lean` |
| §6 **Theorem 5** (`\label{thm_noline}`, line 354) & Zariski-open dense genericity | `genericSurfaceCoeffs`, `isClosed_compl_genericSurfaceCoeffs`, `zariskiClosure_genericSurfaceCoeffs`, `no_line_val_subset_genericSurface`, `no_line_val_subset_surface`, `no_line_subset_surface`, `exists_generic_surface_and_line` | `LinesOnSurfaces.lean` |

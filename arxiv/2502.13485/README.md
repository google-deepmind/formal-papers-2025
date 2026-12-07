# Infinitely many accumulation points of codegree Turán densities (`arXiv:2502.13485v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the paper *Infinitely many accumulation points of codegree Turán densities* by Heng Li, Weichan Liu, Bjarne Schülke, and Wanting Sun (`arXiv:2502.13485v3`, 2026-02-03).

All formalizations are proved completely with zero `sorry`s and solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized pillars. A minor statement discrepancy in the source paper's Lemma 2.5 (`main.tex:698-700`), which states `\delta(\mathbb{F}_p^{(k)}(n)) = n/p` instead of the exact value `n/p - (k - 2)` for `k \ge 3`, is disproved, repaired sharply, and documented in `## Formalization Notes`; all downstream theorems in Section 3 hold unconditionally using the sharp bound.

## Formalization Notes

The notes below record statement discrepancies discovered during the formalization of *Infinitely many accumulation points of codegree Turán densities* by Heng Li, Weichan Liu, Bjarne Schülke, and Wanting Sun (`arXiv:2502.13485v3`, 2026-02-03, `main.tex`). All formalizations and counterexamples below are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Minimum codegree of `\mathbb{F}_p^{(k)}(n)` in Lemma 2.5 (`main.tex:698-700`)

#### Source statement (`arXiv:2502.13485v3`, `main.tex:698-700`)

In Definition 2.4 (`main.tex:683-694`), for integers `n, p, k` with `p` prime, `k \ge 2`, and `p \mid n`, the `n`-vertex `k`-uniform hypergraph `\mathbb{F}_p^{(k)}(n)` (`Papers.arxiv_2502_13485.fpHypergraph k p n`) partitions the vertex set into `p` balanced parts `V_0, \dots, V_{p-1}` of size `n / p`, with `k`-edges defined by:
1. `\mathfrak{f}(v_1) + \dots + \mathfrak{f}(v_k) \equiv 0 \pmod p` and at least one `\mathfrak{f}(v_i) \neq 0`, or
2. `k - 1` vertices lie in `V_0` and the remaining vertex lies in `V_1`.

Lemma 2.5 (`main.tex:698-700`, citing Lemma 2.4 and Display (2.4) in Piga–Schülke [PS:23]) then states:
> For every integer `k \ge 3` and every `\ell \in \mathbb{N}`, there is some `p_0` such that for every prime `p \ge p_0` and every `n \in \mathbb{N}` with `p \mid n`, we have `Z_\ell^{(k)} \not\subseteq \mathbb{F}_p^{(k)}(n)` and `\delta(\mathbb{F}_p^{(k)}(n)) = \frac{n}{p}`.

#### Exact mathematical discrepancy

Consider any `(k - 1)`-subset `S = S_0 \cup \{v_0\}` formed by taking `k - 2` vertices `S_0 \subseteq V_1` (which exists whenever `n / p \ge k - 2`, i.e., `(k - 2) p \le n`) and one vertex `v_0 \in V_{p - (k - 1)}` (`\mathfrak{f}(v_0) \equiv -(k - 1) \pmod p`). When `p > k \ge 3`:
- We have `-(k - 1) \not\equiv 0 \pmod p` and `-(k - 1) \not\equiv 1 \pmod p`, so `v_0 \notin V_0 \cup V_1`.
- In particular, no Type 2 edge can contain `S`, since every Type 2 edge lies entirely inside `V_0 \cup V_1`.
- The label sum over `S` is `(k - 2) \cdot 1 - (k - 1) = -1 \pmod p`, so any Type 1 extension `w` of `S` must satisfy `\mathfrak{f}(w) \equiv 1 \pmod p`, i.e., `w \in V_1`.
- Since `w \notin S` and `S_0 \subseteq V_1` already has size `k - 2`, every neighbor of `S` lies in `V_1 \setminus S_0`, giving `d(S) \le |V_1 \setminus S_0| = n / p - (k - 2)`.

Conversely, for every `(k - 1)`-subset `S`, `d(S)` is at least `n / p - (k - 2)` because any target residue class `V_c` determined by `c \equiv -\sum_{x \in S} \mathfrak{f}(x) \pmod p` (or `V_1` for `S \subseteq V_0`) contains at most `k - 2` vertices of `S` unless `S` is monochromatic—and when `S \subseteq V_a` is monochromatic, the target residue `-(k - 1)a \pmod p` is distinct from `a` whenever `p > k` (except `a = 0`, where Type 2 targets `V_1`, which is also disjoint from `V_0`).

Hence, whenever `k \ge 3`, prime `p > k`, `p \mid n`, and `(k - 2) p \le n`, the exact minimum codegree is
$$\delta(\mathbb{F}_p^{(k)}(n)) = \frac{n}{p} - (k - 2) < \frac{n}{p}\,.$$
In particular, at `n = (k - 2) p`, `\delta(\mathbb{F}_p^{(k)}(n)) = 0 \neq k - 2 = n / p`. (For `k = 3, p = 5, n = 5`, `\delta(\mathbb{F}_5^{(3)}(5)) = 0 \neq 1`.)

#### Formal disproof, concrete witness, and adjusted formulation (`Papers.arxiv_2502_13485.AlgebraicGraph`)

1. **General disproof** (`Papers.arxiv_2502_13485.lem_Fpprop_codegree_disproof`): for every `k \ge 3`, there is no threshold `p_0` such that `\delta(\mathbb{F}_p^{(k)}(n)) = n / p` holds for all primes `p \ge p_0` and positive multiples `n` of `p`.
2. **Concrete witness** (`Papers.arxiv_2502_13485.lem_Fpprop_concrete_counterexample`): for `k = 3`, `p = 5`, and `n = 5`, `minCodegree (fpHypergraph 3 5 5) = 0 ≠ 5 / 5`.
3. **Sharp lower bound and exact formula** (`Papers.arxiv_2502_13485.le_minCodegree_fpHypergraph`, `Papers.arxiv_2502_13485.minCodegree_fpHypergraph_eq`): for `k \ge 3`, prime `p > k`, and `p \mid n`, `n / p - (k - 2) \le minCodegree (fpHypergraph k p n)`, with equality whenever `(k - 2) p \le n`.
4. **Amended Lemma** (`Papers.arxiv_2502_13485.lem_Fpprop`): retains `Z_\ell^{(k)} \not\subseteq \mathbb{F}_p^{(k)}(n)` and replaces `\delta(\mathbb{F}_p^{(k)}(n)) = n / p` by the sharp `n / p - (k - 2) \le \delta(\mathbb{F}_p^{(k)}(n))` (and exact equality for `(k - 2) p \le n`).

#### Downstream impact

The discrepancy is purely local and repairable. In Section 3 (`main.tex:726-727`), `\delta(H^r_{\mathbb{F}_p}(\eta, n))` is estimated on `V_r` for sufficiently large `n` satisfying `r, \ell, k, p \ll 1/\eta \ll n`. Using the explicit parameter choice `\eta = 1 / (4 r p)` and `n = 4 r^2 p^2 s` with `s \ge k`, subtracting `k - 2` inside `V_r` leaves ample margin above `((r - 1)/r + \eta/r) n`: `Papers.arxiv_2502_13485.minCodegree_hrFpHypergraph_ge` (`HrHypergraph.lean`) establishes the full Section 3 minimum-codegree lower bound unconditionally using `le_minCodegree_fpHypergraph`, so `thm_main`, `accPt_thm_main`, and `infinitely_many_accPts_codegreeDensitySet` follow in full.

## Source & Attribution

- **Title**: *Infinitely many accumulation points of codegree Turán densities*
- **Author(s)**: Heng Li, Weichan Liu, Bjarne Schülke, Wanting Sun
- **Copyright**: Copyright © 2026 Heng Li, Weichan Liu, Bjarne Schülke, Wanting Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.13485v3 (`arXiv:2502.13485v3`, submitted 2026-02-03); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Results

For every `k \ge 3` and every integer `r \ge 1` (matching the paper's positive-integer convention `\mathbb{N} = \{1, 2, \dots\}`), the Turán fraction `(r - 1)/r` is an accumulation point from above of the single-hypergraph codegree Turán density set `\Gamma^{(k)}`:

- **`Papers.arxiv_2502_13485.thm_main`** and **`Papers.arxiv_2502_13485.accPt_thm_main`** (Theorem 1.2, `main.tex:634-637`): for every `k \ge 3`, `r \ge 1`, and `\varepsilon > 0`, there exists `x \in \Gamma^{(k)}` with `(r - 1)/r < x \le (r - 1)/r + \varepsilon`, and equivalently `AccPt (((r : ℝ) - 1) / (r : ℝ)) (𝓟 (codegreeDensitySet k))`.
- **`Papers.arxiv_2502_13485.infinitely_many_accPts_codegreeDensitySet`**: `{a : ℝ | AccPt a (𝓟 (codegreeDensitySet k))}` is infinite for every `k \ge 3`.
- **`Papers.arxiv_2502_13485.thm_zero`** and **`Papers.arxiv_2502_13485.accPt_zero`** (Theorem 1.1, `main.tex:629-631`): `0` is an accumulation point from above of `\Gamma^{(k)}` for every `k \ge 3`.

All constructions operate on the canonical shared `TauCeti.UniformHypergraph` carrier imported from `PaperLib.Combinatorics.Hypergraph.Uniform` and `PaperLib.Combinatorics.Hypergraph.TuranDensity`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2502_13485`](Papers/arxiv_2502_13485/) | Root re-export module for the paper formalization |
| [`Defs.lean`](Papers/arxiv_2502_13485/Defs.lean) | Coneighborhoods, `minCodegree`, `restrictToFinset`, `blowup`, `zycle`, `zycle_embeds_blowup_mul`, `fpHypergraph` |
| [`Sampling.lean`](Papers/arxiv_2502_13485/Sampling.lean) | Mubayi–Zhao subset-sampling concentration (`exists_powersetCard_induce_codegree_ge`) |
| [`CodegreeTuran.lean`](Papers/arxiv_2502_13485/CodegreeTuran.lean) | `codegreeTuranNumber`, `codegreeTuranDensity`, limit existence, `\gamma(F) \le \pi(F)`, density spectra `\Gamma^{(k)} \subseteq \Gamma^{(k)}_{\mathrm{fin}} \subseteq \Gamma^{(k)}_\infty \subseteq [0, 1)` |
| [`AlgebraicGraph.lean`](Papers/arxiv_2502_13485/AlgebraicGraph.lean) | Zycle non-embedding in `\mathbb{F}_p^{(k)}(n)`, sharp minimum codegree `n/p - (k - 2)`, disproof of literal `n/p` equality (`lem_Fpprop_codegree_disproof`), `\gamma(Z_\ell^{(k)}) > 0` |
| [`Supersaturation.lean`](Papers/arxiv_2502_13485/Supersaturation.lean) | Codegree supersaturation (`prop_supersaturation`, `prop_supersaturation_single`), blow-up invariance `\gamma(F(t)) = \gamma(F)`, homomorphism monotonicity |
| [`ZycleBounds.lean`](Papers/arxiv_2502_13485/ZycleBounds.lean) | Digraph cycle extraction (`exists_zycle_isHom_of_minCodegree_ge`), `lem_zyclesupper`, multiple-length monotonicity `\gamma(Z_{m\ell}^{(k)}) \le \gamma(Z_\ell^{(k)})` |
| [`HrHypergraph.lean`](Papers/arxiv_2502_13485/HrHypergraph.lean) | Partition hypergraphs `H^r(\eta, n)` (`hrHypergraph`) and `H^r_{\mathbb{F}_p}(\eta, n)` (`hrFpHypergraph`), part-deletion & final-part isomorphisms, sharp minimum codegree lower bound (`minCodegree_hrFpHypergraph_ge`) |
| [`MainConstruction.lean`](Papers/arxiv_2502_13485/MainConstruction.lean) | Inductive hypergraphs `G_\ell^r` (`GVert`, `gGraph`), Property (1) (`gGraph_density_le`), and Property (2) (`gGraph_not_embeds_hrFp`) |
| [`MainTheorem.lean`](Papers/arxiv_2502_13485/MainTheorem.lean) | `thm_zero`, `accPt_zero`, `thm_main`, `accPt_thm_main`, `infinitely_many_accPts_codegreeDensitySet`, `exists_strictly_between_main`, `accPt_zero_of_thm_main` |

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Formalized Lean declaration(s) |
|:--- |:--- |
| Definition of `d(S)`, `\delta(H)` (`main.tex:602-603`) | `UniformHypergraph.codegree`, `minCodegree` (`Defs.lean`) |
| `\mathrm{ex}_{\mathrm{co}}(n, \mathcal{F})`, `\gamma(\mathcal{F})`, limit existence, `\gamma(F) \le \pi(F)` (`main.tex:604-608`) | `codegreeTuranNumber`, `codegreeTuranDensity`, `tendsto_codegreeTuranNumber_div_codegreeTuranDensity`, `singleCodegreeTuranDensity_le_singleTuranDensity` (`CodegreeTuran.lean`) |
| `\Gamma^{(k)} \subseteq \Gamma^{(k)}_{\mathrm{fin}} \subseteq \Gamma^{(k)}_\infty \subseteq [0, 1)` (`main.tex:612-617`) | `codegreeDensitySet`, `finFamilyCodegreeDensitySet`, `familyCodegreeDensitySet`, `codegreeDensitySet_subset_finFamily`, `finFamilyCodegreeDensitySet_subset_family`, `familyCodegreeDensitySet_subset_Ico` (`CodegreeTuran.lean`) |
| Theorem 1.1 (`main.tex:629-631`) | `thm_zero`, `accPt_zero` (`MainTheorem.lean`) |
| Theorem 1.2 (`main.tex:634-637, 641`) | `thm_main`, `accPt_thm_main`, `infinitely_many_accPts_codegreeDensitySet` (`MainTheorem.lean`) |
| `N(S)`, `F(t)`, Proposition 2.1, homomorphism monotonicity (`main.tex:644-659`) | `coneighborhood`, `blowup`, `prop_supersaturation`, `prop_supersaturation_single`, `singleCodegreeTuranDensity_le_of_isHom` (`Defs.lean`, `Supersaturation.lean`) |
| Definition 2.2 (`main.tex:663-670`) | `zycle`, `zycleEdge`, `zycleSucc` (`Defs.lean`) |
| Lemma 2.3 (`main.tex:675-679`) | `exists_zycle_isHom_of_minCodegree_ge`, `lem_zyclesupper` (`ZycleBounds.lean`) |
| Definition 2.4 (`main.tex:683-694`) | `fpLabel`, `fpPart`, `fpHypergraph` (`Defs.lean`) |
| Lemma 2.5 (`main.tex:698-700`) | `lem_Fpprop_codegree_disproof`, `lem_Fpprop_concrete_counterexample`, `lem_Fpprop` (adjusted formulation; see `## Formalization Notes`) (`AlgebraicGraph.lean`) |
| `H^r(\eta, n)`, `H^r_{\mathbb{F}_p}(\eta, n)`, codegree bound & isomorphisms (`main.tex:706-708, 722-727, 983-989`) | `hrHypergraph`, `hrFpHypergraph`, `hrFpHypergraph_one`, `restrict_last_hrFpHypergraph_isIso`, `delete_part_hrFpHypergraph_isIso`, `minCodegree_hrFpHypergraph_ge` (`HrHypergraph.lean`) |
| `G_\ell^r`, Properties (1) & (2), Figure 3.1 (`main.tex:710-714, 730-990`) | `GVert`, `gGraph`, `zycle_embeds_gGraph`, `gGraph_density_le`, `gGraph_not_embeds_hrFp` (`MainConstruction.lean`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2502_13485
lake exe axioms --module Papers.arxiv_2502_13485
```

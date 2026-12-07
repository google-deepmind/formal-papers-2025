# Formalization of `arXiv:2512.13373v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jagna Wiśniewska, *Two-boost problem for the Newtonian potential at the infinity* (`arXiv:2512.13373v2`).

## Formalization Notes

The notes below record factual mathematical discrepancies identified in the compiled LaTeX source (`main2.tex`) of Jagna Wiśniewska, *Two-boost problem for the Newtonian potential at the infinity* (`arXiv:2512.13373v2`, arXiv `math.SG`, 2026) during formalization.

### 1. Energy Threshold Exponent in Proposition 2.1 (`main2.tex:177`) and Lemma 2.2 Proof Steps (`main2.tex:198, 207, 260`)

- **Source location**: `main2.tex`, Section 2.1 (*Energy and angular momentum*), Proposition 2.1 (line 177), Lemma 2.2 (statement at line 184; proof steps at lines 198, 207), and the proof of Proposition 2.1 (line 260).
- **Statement in source**: Both Proposition 2.1 (`main2.tex:177`) and Lemma 2.2 (`main2.tex:184`) state the energy threshold as
  $$c > \sqrt{2aR_1^2},$$
  whereas the remainder of the paper — including Theorem 1.1 (Equation (1.7), line 119), the proofs of Lemma 2.2 (lines 192, 198, 200, 203, 207) and Proposition 2.1 (line 260), and Proposition 1.2 (`main2.tex:131`, proof line 504) — uses the dimensionally consistent threshold
  $$c > \sqrt{2aR_1}.$$
- **Note**:
  1. In Lemma 2.2 (`main2.tex:184–187`), the stated conclusion for $x \in H^{-1}(c)$ with $|q| \in [R_1, \frac{c^2}{2a})$ actually holds under $c > \sqrt{2aR_1^2}$ (since non-emptiness of $[R_1, \frac{c^2}{2a})$ forces $R_1 < \frac{c^2}{2a}$, formalized verbatim as `lem_energy_source_threshold`). However, when $0 < R_1 < 1$ and $\sqrt{2aR_1^2} < c \le \sqrt{2aR_1}$, one has $\frac{c^2}{2a} \le R_1$, so $[R_1, \frac{c^2}{2a}) = \emptyset$ and the proof step $r < \frac{c^2}{2a} \implies e > 0$ (`main2.tex:198`) and the non-empty interval claim (`main2.tex:207`) fail for $r \ge R_1$.
  2. In Proposition 2.1 (`main2.tex:177`), the stated theorem is **false** for $0 < R_1 < 1$ and $\sqrt{2aR_1^2} < c < \sqrt{2aR_1}$. Specifically, take $R_1 = \frac{1}{2}$, $a = 1$, and $c = \frac{138}{169}$ (so $\sqrt{2aR_1^2} = \frac{1}{\sqrt{2}} < c < 1 = \sqrt{2aR_1}$), and let $V$ be a smooth non-negative rotationally invariant admissible potential equal to $V(q) = \frac{1}{2|q|^2}$ on $\{|q| \ge \frac{1}{8}\}$ (cut off smoothly to $0$ near $q = 0$, so $V \le \frac{1}{|q|}$ and $\partial_r V + \frac{2}{|q|}V = 0$ on $|q| > \frac{1}{2}$). Fixing angular momentum $p_\theta = \frac{12}{13}$ and chord period $\eta = \frac{26}{9}$, the smooth Reeb chord with $r(t)^2 = \frac{25}{36} - \frac{16}{9}(t - \frac{1}{2})^2$, $r(t)p_r(t) = -\frac{8}{13}(t - \frac{1}{2})$, and $\theta'(t) = -\eta(\frac{p_\theta}{r(t)^2} + 1)$ satisfies all hypotheses of Proposition 2.1 (`main2.tex:177`) with endpoints $|q(0)| = |q(1)| = \frac{1}{2} = R_1$, yet exits $T^*B(\frac{1}{2})$ to $|q(\frac{1}{2})| = \frac{5}{6} > \frac{1}{2}$.
- **Lean counterexample**: Verified on the canonical carriers `IsAdmissiblePotential`, `angDeriv`, `IsCotangentReebChord`, `totalHam`, and `cotangentBall` via `Papers.arxiv_2512_13373.prop_rotBound_source_threshold_counterexample` (`Papers/arxiv_2512_13373/HamiltonianDynamics.lean`):
  ```lean
  import Papers.arxiv_2512_13373.HamiltonianDynamics

  open Papers.arxiv_2512_13373

  /-- Counterexample to the literal `c > √(2 a R₁²)` threshold of Proposition 2.1 (`main2.tex:177`)
  at `R₁ = 1 / 2`, `a = 1`, `c = 138 / 169`: a smooth admissible rotationally invariant Reeb chord
  with endpoints on `∂B(1 / 2)` reaches `‖v(1 / 2).1‖ = 5 / 6 > 1 / 2`. -/
  example :
      ∃ (V : Plane → ℝ) (R₁ a c : ℝ) (q₀ q₁ : Plane)
        (v : RabinowitzFloer.CotangentW12Path Plane) (η : ℝ),
        0 < R₁ ∧ IsAdmissiblePotential V R₁ a ∧
        (∀ q : Plane, R₁ ≤ ‖q‖ → angDeriv V q = 0) ∧
        Real.sqrt (2 * a * R₁ ^ 2) < c ∧
        ‖q₀‖ ≤ R₁ ∧ ‖q₁‖ ≤ R₁ ∧
        RabinowitzFloer.IsCotangentReebChord (totalHam V) c q₀ q₁ v η ∧
        ∃ t ∈ Set.Icc (0 : ℝ) 1, v t ∉ cotangentBall R₁ :=
    prop_rotBound_source_threshold_counterexample
  ```
- **Formalization resolution**: In [`Papers/arxiv_2512_13373/HamiltonianDynamics.lean`](Papers/arxiv_2512_13373/HamiltonianDynamics.lean), `prop_rotBound` (Proposition 2.1) and `lem_energy` (Lemma 2.2) use the sharp threshold `Real.sqrt (2 * a * R₁) < c` (`c > √(2 a R₁)`) matching `main2.tex:119, 131, 198, 260, 504`, `lem_energy_source_threshold` formalizes Lemma 2.2's literal `Real.sqrt (2 * a * R₁ ^ 2) < c` statement on `‖x.1‖ ∈ [R₁, c² / (2 a))`, and `prop_rotBound_source_threshold_counterexample` exhibits the compiling counterexample to Proposition 2.1 under `c > √(2 a R₁²)` solely under standard Lean axioms.

### 2. Missing Distinct-Endpoint Condition `q₀ ≠ q₁` for Positive-Action Critical Points (`main2.tex:124`)

- **Source location**: `main2.tex`, Section 1 (*Introduction*), line 124 (discussion immediately following Theorem 1.1).
- **Statement in source**: Following Theorem 1.1 (which applies to any fixed $q_0, q_1 \in \mathbb{R}^2$ with $|q_0|, |q_1| \le R_1$), `main2.tex:124` states that for $h \in \mathcal{H}$ (Equation (1.3)), Theorem 1.2 of Cieliebak–Frauenfelder–Miranda–Wiśniewska (*Ergodic Theory Dynam. Systems* 46 (2026), no. 8, 1877–1935, `DOI: 10.1017/etds.2026.10281`) yields $\mathrm{LRFH}_*^+(\mathcal{A}^{H_0 - h}_{q_0, q_1}) \neq 0$ and immediately gives $\mathrm{Crit}^+(\mathcal{A}^{H_0 - h}_{q_0, q_1}) \neq \emptyset$.
- **Note**: When $q_0 = q_1$, the positive-action critical point set $\mathrm{Crit}^+(\mathcal{A}^{H_0 - h}_{q_0, q_0})$ can be empty for valid perturbations $h \in \mathcal{H}$. Specifically, take $q_0 = q_1 = 0$ and the positive constant perturbation $h \equiv 1 \in \mathcal{H}$ ($dh \equiv 0$, $h > 0$, $h - dh(p\,\partial_p) = 1 > 0$). In the rotating frame $R(\theta)$, every Hamiltonian Reeb chord $(v, \eta)$ of $(H_0 - 1, 0)$ satisfies $R(\eta)\, q(1) = q(0) + \eta\, p^\sharp(0)$. Setting $q(0) = q(1) = 0$ yields $\eta\, p^\sharp(0) = 0$. If $\eta = 0$, the Rabinowitz action vanishes ($\mathcal{A}^{H_0 - 1}_{0, 0}(v, 0) = 0 \ngtr 0$); if $\eta \neq 0$, then $p(0) = 0$ and $H_0(0, p(0)) - 1 = -1 \neq 0$, contradicting $v(0) \in (H_0 - 1)^{-1}(0)$. Thus $\mathrm{Crit}^+(\mathcal{A}^{H_0 - 1}_{0, 0}) = \emptyset$.
- **Lean counterexample**: Verified directly via `RabinowitzFloer.const_mem_planarMagneticPerturbations` and `RabinowitzFloer.cotangentRabinowitzPosCrit_planarCoriolis_sub_const_self_zero` (`PaperLib/Geometry/SymplecticFloer/LagrangianRabinowitz.lean`):
  ```lean
  import PaperLib.Geometry.SymplecticFloer.LagrangianRabinowitz

  open RabinowitzFloer

  /-- Counterexample at `q₀ = q₁ = 0` and `h ≡ 1 ∈ ℋ`: `Crit⁺(𝒜^{H₀ - 1}_{0, 0}) = ∅`. -/
  example :
      let h : EuclideanSpace ℝ (Fin 2) × StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ :=
        fun _ ↦ 1
      h ∈ planarMagneticPerturbations ∧
      cotangentRabinowitzPosCrit (fun x ↦ planarCoriolisHam x - h x) 0 0 0 = ∅ :=
    ⟨const_mem_planarMagneticPerturbations zero_lt_one,
      cotangentRabinowitzPosCrit_planarCoriolis_sub_const_self_zero zero_lt_one⟩
  ```
- **Formalization resolution**: The external non-emptiness theorem for $\mathrm{Crit}^+(\mathcal{A}^{H_0 - h}_{q_0, q_1})$ is proved unconditionally in `PaperLib` as `RabinowitzFloer.exists_posCrit_planarCoriolis_sub_of_ne` under the exact hypothesis $q_0 \neq q_1$. Both Theorem 1.1 (`thm_existenceOfChords`) and Theorem 1.3 (`thm_chords3BD`) remain unconditionally valid for all $q_0, q_1 \in \mathbb{R}^2$ (with $|q_0|, |q_1| \le R_1$ in Theorem 1.1): when $q_0 \neq q_1$ the proof invokes `RabinowitzFloer.exists_posCrit_planarCoriolis_sub_of_ne`, and when $q_0 = q_1$ the proof constructs an explicit constant zero-time Reeb chord $(\mathrm{const}(q_0, p_0), 0)$ inside $H^{-1}(c) \cap T^*_{q_0}\mathbb{R}^2 \subseteq T^*B(R_1)$ via the intermediate value theorem (`RabinowitzFloer.isCotangentReebChord_const_zero`), which is a critical point of action $0$.

### 3. Explicit Positivity of the Ball Radius $R_1$ (`main2.tex:112, 176, 192`)

- **Source location**: `main2.tex`, Theorem 1.1 (line 112), Proposition 1.2 (line 128), Proposition 2.1 (line 176), Lemma 2.2 (lines 184, 192), and Lemma 2.3 (line 218).
- **Note**: The source paper denotes by $B(R_1)$ a ball in $\mathbb{R}^2$ of radius $R_1$ centered at the origin and divides by $r \ge R_1$ in exterior polar-coordinate estimates (`main2.tex:192`), implicitly assuming $R_1 > 0$. In Lean, `lem_energy`, `lem_energy_source_threshold`, `lem_empty`, `prop_rotBound`, `lem_noMax`, `prop_chords`, and `thm_existenceOfChords` record this implicit ball-radius positivity assumption explicitly as `(hR₁ : 0 < R₁)` (and `thm_chords3BD` discharges it from $R_1 \ge 2(1 - \mu) \ge 1$).

## Source & Attribution

- **Title**: *Two-boost problem for the Newtonian potential at the infinity*
- **Author(s)**: Jagna Wiśniewska
- **Copyright**: Copyright © 2026 Jagna Wiśniewska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.13373 (`arXiv:2512.13373v2`); arXiv math.SG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, and theorems in `Papers.arxiv_2512_13373` are formalized on the canonical cotangent Rabinowitz Floer carriers from `PaperLib.Geometry.SymplecticFloer.CotangentRabinowitz` (`RabinowitzFloer.CotangentW12Path`, `RabinowitzFloer.CotangentPathSpace`, `RabinowitzFloer.cotangentRabinowitzAction`, `RabinowitzFloer.cotangentRabinowitzCrit`, `RabinowitzFloer.cotangentRabinowitzPosCrit`, `RabinowitzFloer.IsCotangentReebChord`, `RabinowitzFloer.planarCoriolisHam`, and `RabinowitzFloer.planarMagneticPerturbations`).

Every declaration in `Papers.arxiv_2512_13373`—including all internal lemmas and propositions (`lem_energy`, `lem_energy_source_threshold`, `lem_empty`, `prop_rotBound`, `prop_rotBound_source_threshold_counterexample`, `rem_relHvsH1`, `rem_equality`, `perturbedPotential_mem_HSet`, `lem_emptySet`, `lem_noMax`, `prop_chords`, `threeBodyPotential_le_div`, `threeBodyPotential_virial`, `isAdmissiblePotential_of_eqOn_threeBodyPotential`, `regularizedThreeBodyPotential_admissible`) as well as the main chord-existence theorems (`thm_existenceOfChords`, `thm_chords3BD`, and the non-vacuity check `thm_chords3BD_nonvacuous`)—is proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no inline `Prop` hypothesis and no megatheorem axioms:
- When $q_0 \neq q_1$, `thm_existenceOfChords` and `thm_chords3BD` invoke `RabinowitzFloer.exists_posCrit_planarCoriolis_sub_of_ne` (`PaperLib/Geometry/SymplecticFloer/LagrangianRabinowitz.lean`), which proves the finite-dimensional/Floer-theoretic existence result of K. Cieliebak, U. Frauenfelder, E. Miranda, and J. Wiśniewska (*Ergodic Theory Dynam. Systems* 46 (2026), no. 8, 1877–1935, Theorem 1.2, `DOI: 10.1017/etds.2026.10281`) under standard Lean axioms (`0` megatheorem axioms).
- When $q_0 = q_1$, `thm_existenceOfChords` and `thm_chords3BD` construct an explicit constant zero-time Reeb chord $(\mathrm{const}(q_0, p_0), 0)$ on $H^{-1}(c) \cap T^*_{q_0}\mathbb{R}^2 \subseteq T^*B(R_1)$ via the intermediate value theorem.

## Module Overview

| Module | Source Reference (`main2.tex`) | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2512_13373/Defs.lean` | Section 1 (Equations (1.1)–(1.3), (1.5)–(1.7)) | `Plane`, `PhaseSpace`, `mkPlane`, `radialDeriv`, `angDeriv`, `polarPt`, `polarPhasePt`, `IsAdmissiblePotential`, `totalHam`, `HighEnergyCond`, `cotangentBall`, `w12Path_iff_coord_w1p` (reusing `RabinowitzFloer.*` carriers from `CotangentRabinowitz`) |
| `Papers/arxiv_2512_13373/HamiltonianDynamics.lean` | Section 1 (Equation (1.1)) & Section 2.1 (Proposition 2.1, Lemma 2.2, Lemma 2.3) | `hamVecField_totalHam`, `poissonBracket_planarCoriolisHam_norm`, `poissonBracket_totalHam_norm`, `poissonBracket_totalHam_twice_norm`, `poissonBracket_totalHam_angMom`, `lem_energy`, `lem_energy_source_threshold`, `lem_empty`, `prop_rotBound`, `prop_rotBound_source_threshold_counterexample` |
| `Papers/arxiv_2512_13373/CutoffPerturbation.lean` | Section 2.2 (Equations (2.2)–(2.5), Remark 2.4, Remark 2.5, Lemma 2.6) | `stdCutoff`, `cutoffChi0`, `cutoffChi1`, `perturbedPotential`, `perturbedHam`, `rem_relHvsH1`, `fderiv_perturbedHam_eq_totalHam`, `cotangentHamVecField_perturbedHam_eq_totalHam`, `rem_equality`, `perturbedPotential_mem_HSet` |
| `Papers/arxiv_2512_13373/CompactPerturbation.lean` | Section 2.2 (Equation (2.6), Lemma 2.7) | `poissonBracket_perturbedHam_norm`, `poissonBracket_perturbedHam_twice_norm`, `poissonBracket_perturbedHam_angMom`, `lem_emptySet` |
| `Papers/arxiv_2512_13373/ChordExistence.lean` | Section 2.2 (Lemma 2.8) & Section 1 (Proposition 1.2, Theorem 1.1) | `lem_noMax`, `prop_chords`, `thm_existenceOfChords` |
| `Papers/arxiv_2512_13373/ThreeBodyProblem.lean` | Section 1 (Equations (1.4), (1.8), Theorem 1.3) & Section 2.3 | `threeBodyPotential`, `threeBodyPotential_polarPt`, `threeBodyRadius`, `threeBodyDecayConst`, `threeBodyPotential_le_div`, `threeBodyPotential_virial`, `thm_chords3BD`, `regularizedThreeBodyPotential`, `regularizedThreeBodyPotential_admissible`, `thm_chords3BD_nonvacuous` |

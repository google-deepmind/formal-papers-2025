# Formalization of *A Note on Internality of Certain Differential Systems* (`arXiv:2509.02439`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor discrepancies and hypothesis simplifications encountered while formalizing `PKVRS_IC.tex` (`arXiv:2509.02439`, staged source dated 2026-02-09).

### 1. Condition `(ii)` of Theorem 5 (`PKVRS_IC.tex:188`): Missing `m ≠ 0` Hypothesis

- **Source text (`PKVRS_IC.tex:188`)**: Condition `(ii)` of Theorem 5 is stated as:
  > $\frac{b+mg(x)}{f(x)}=\frac{1}{v}\frac{\partial v}{\partial x}$ for some integer $m\in \mathbb Z,$ $b\in C$ and $v\in C(x).$
- **Note**: Without requiring $m \neq 0$ (as well as $v \neq 0$ so that $1/v$ is defined in $C(x)$), the converse direction of Theorem 5 fails. Specifically, taking $m = 0$, $b = 0$, and $v = 1 \in C(x) \setminus \{0\}$ makes both sides of `(ii)` equal to $0$ for every nonzero $f, g \in C(x)$, whereas in the converse proof ($t = y^m / v$) the element $t$ must lie in $C(x,y) \setminus C(x)$ (`PKVRS_IC.tex:209`), which requires $m \neq 0$ (and the forward proof explicitly obtains $m > 0$ from Magid (1994) / Theorem 4 in the $C_F \neq C$ case, or from Kolchin–Ostrowski with $y^m \zeta^n \in C(x)$ in the $C_F = C$ case; note that in the latter case one could otherwise take $(m, n) = (0, 0)$ if $m \neq 0$ is not enforced).
- **Counterexample**: `Papers.arxiv_2509_02439.unrepaired_condition_ii_counterexample_m_zero` (`Papers/arxiv_2509_02439/AutonomousSystem.lean`) proves over $C = \overline{\mathbb{Q}}$ with universal differential extension $(U, D_U)$ and $f(X) = X$, $g(X) = X$ ($f \neq 0$, $g \neq 0$) that:
  1. Condition `(i)` holds via $c = 1 \neq 0$, $u = X \neq 0$;
  2. Condition `(ii)` without `m ≠ 0` holds via $m = 0$, $b = 0$, $v = 1 \neq 0$;
  3. The system $x' = x,\; y' = x y$ (`skewExpSystem RatFunc.X RatFunc.X`) is **not** almost internal to the constants (any solution with $m \neq 0$, $b \in C$, $v \in C(X) \setminus \{0\}$ would give $(b + m X) P Q = X (P' Q - P Q')$ with $v = P/Q$, forcing degree $1 + \deg P + \deg Q \le \deg P + \deg Q$).
- **Formalization resolution**: `Papers.arxiv_2509_02439.autonomous_skewExp_almostInternal_iff` repairs Condition `(ii)` by including `m ≠ 0` and `v ≠ 0`.

### 2. Typographical Sign and Symbol Note in the Converse Proof of Theorem 5 (`PKVRS_IC.tex:209`)

- **Source text (`PKVRS_IC.tex:209`)**: In the converse proof of Theorem 5, the text states that from Condition `(ii)` "there is an element $t \in C(x,y) \setminus C(x)$ such that $t' = b t$ for some $d \in C$. Note that $s = u$ and $t = y^m / v$."
- **Note**: Two minor typographical slips appear here: $d \in C$ refers to $b \in C$, and differentiating $t = y^m / v$ using $y' = g(x) y$ and $f(x) \frac{\partial v}{\partial x} / v = b + m g(x)$ gives
  \[
    t' = \frac{m y^m g(x)}{v} - \frac{y^m f(x) \frac{\partial v}{\partial x}}{v^2} = -b \frac{y^m}{v} = -b t
  \]
  rather than $+b t$. Because the remainder of the proof only uses that $t' / t \in C$ so that $c_2 := t / \phi(t)$ satisfies $c_2' = 0$, the argument works identically with $t' = -b t$, which is what `autonomous_skewExp_converse` establishes.

### 3. Redundant Nonzero Hypotheses Omitted (Generalizations)

- **Theorem 4 (`PKVRS_IC.tex:157`)**: The source statement assumes that $f \in K(x)$ is nonzero. This hypothesis is mathematically redundant: the right-hand side already exhibits $f(X) = a_2 X^2 + a_1 X + a_0$ with $a_2 \in \mathbb{Q} \setminus \{0\}$, and the forward proof deduces $a_2 = n / (p - q) \neq 0$ without using $f \neq 0$. Thus `nonautonomous_almostInternal_and_internal_iff` omits `f ≠ 0`.
- **Theorem 5 (`PKVRS_IC.tex:178`)**: The source statement assumes $f, g \in C(x)$ are both nonzero. While $f \neq 0$ is genuinely required (for $1/f$ in `(i)` and `(ii)`), $g \neq 0$ is redundant: when $g = 0$, Condition `(ii)` holds automatically with $m = 1$, $b = 0$, $v = 1$, and $y' = 0$ implies $y \in C_U$. Accordingly, `autonomous_skewExp_almostInternal_iff` keeps `f ≠ 0` and omits `g ≠ 0`.

## Source & Attribution

- **Title**: *A note on internality of certain differential systems*
- **Author(s)**: Partha Kumbhakar, Varadharaj Ravi Srinivasan
- **Copyright**: Copyright © 2026 Partha Kumbhakar, Varadharaj Ravi Srinivasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02439 (`arXiv:2509.02439v2`); DOI: https://doi.org/10.4153/S0008439526101787; Canadian Mathematical Society (Canad. J. Math. / Canad. Math. Bull.)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete Lean 4 formalization of every definition, proposition, theorem, remark, and specialization in `PKVRS_IC.tex` (`arXiv:2509.02439`, staged source dated 2026-02-09).

- **Statement adjustments and formalization notes**: Condition `(ii)` of Theorem 5 (`PKVRS_IC.tex:188`) requires `m ≠ 0` (and `v ≠ 0` for `1/v` to be defined); omitting `m ≠ 0` renders the converse false, as witnessed by `unrepaired_condition_ii_counterexample_m_zero`. Additionally, the redundant hypothesis `f ≠ 0` in Theorem 4 and the redundant hypothesis `g ≠ 0` in Theorem 5 are omitted, slightly strengthening both equivalences. See `## Formalization Notes` for full details.
- **Joint non-vacuity checks**:
  - `Papers.arxiv_2509_02439.nonautonomous_riccati_nonvacuity_witness` constructs a concrete non-constant base differential field `K = RatFunc ℚ` with `D_K = RatFunc.deriv` (`D_K RatFunc.X = 1 ≠ 0`), a universal extension `(U, D_U)`, and the nonautonomous quadratic Riccati function `f = RatFunc.X ^ 2 + RatFunc.C (RatFunc.X : K)`, satisfying both `IsAlmostInternalToConstants D_U (skewExpSystem f RatFunc.X)` and `IsInternalToConstants D_U (ode1System f)`.
  - `Papers.arxiv_2509_02439.autonomous_skewExp_nonvacuity_witness` witnesses all hypotheses and both sides of Theorem 5 over `C = AlgebraicClosure ℚ` with `f = RatFunc.X` and `g = 1`.

## Module Structure

- Umbrella module: `Papers/arxiv_2509_02439.lean` (`Papers.arxiv_2509_02439`)
- Paper modules (all declarations scoped inside `namespace Papers.arxiv_2509_02439`):
  - `Papers/arxiv_2509_02439/Defs.lean`: rational ODE systems (`ratFuncToMv`, `mapODESystem`, `ode1System`, `skewExpSystem`), generic solutions (`IsGenericSolution`), transcendence-degree characterization (`algebraicIndependent_iff_trdeg_adjoin_eq`), existence of generic solutions over finitely generated differential subfields (`exists_genericSolution_over`), and `(IsAlmostInternalToConstants, IsInternalToConstants)`.
  - `Papers/arxiv_2509_02439/AlmostInternalConstants.lean`: Proposition 1 and its underlying constant-extraction lemmas.
  - `Papers/arxiv_2509_02439/RiccatiInternality.lean`: Theorem 2 and Remark 3 (`riccati_of_ratFunc_eq_adjoin_simple`).
  - `Papers/arxiv_2509_02439/NonautonomousSystem.lean`: Theorem 4 and `nonautonomous_riccati_nonvacuity_witness`.
  - `Papers/arxiv_2509_02439/AutonomousSystem.lean`: Theorem 5, Jin–Moosa Theorem B specialization (`jin_moosa_thmB_specialization`), the `m = 0` counterexample (`unrepaired_condition_ii_counterexample_m_zero`), and `autonomous_skewExp_nonvacuity_witness`.
- Shared reusable `PaperLib` foundations built on `Mathlib` and `TauCeti`:
  - `PaperLib.FieldTheory.FunctionField.GenusZeroDescent`: genus-zero rationality of algebraic-closure / constant-compositum function fields.
  - `PaperLib.FieldTheory.DifferentialGalois.ConstantRelations`: algebraic independence of constants over base fields, constant-polynomial extraction, and algebraic closedness of `D.constantSubfield`.
  - `PaperLib.FieldTheory.DifferentialGalois.UniversalExtension`: differential finite generation, Kolchin's existence theorem (`Derivation.exists_isUniversalDiffExtension`), algebraic closedness of universal extensions, and existence of generic rational-ODE solutions.
  - `PaperLib.FieldTheory.DifferentialGalois.AutonomousDerivation`: `RatFunc.mapFieldHom`, `Derivation.autonRatFuncDeriv`, `Derivation.evalTranscendentalHom`, logarithmic derivative identities, and genus-zero constant-subfield rationality.
  - `PaperLib.FieldTheory.DifferentialGalois.RationalDifferential`: Möbius relations, Riccati differential equations, and the cross-ratio constant for 4-solution Riccati equations.
  - `PaperLib.FieldTheory.DifferentialGalois.AutonomousConstant`: Rosenlicht's one-variable autonomous constant criterion (`Derivation.exists_inv_eq_deriv_or_logDeriv_of_mem_constantSubfield`) and characteristic-zero/characteristic-two sharpness witnesses.
  - `PaperLib.FieldTheory.DifferentialGalois.SkewExponentialDescent`: logarithmic-derivative descent for autonomous skew-exponential extensions (`Derivation.exists_ratFunc_logDeriv_of_deriv_eq_nsmul_mul`).

## Paper-to-Lean Correspondence

| Source item (`PKVRS_IC.tex`) | Lean declaration | Notes |
|:--- |:--- |:--- |
| Generic solution (`lines 75–82`) | `IsGenericSolution`, `isGenericSolution_iff_trdeg_adjoin_eq` | Multivariate rational ODE systems over `K` in universal `U` |
| Almost internal / internal (`lines 84–85`) | `IsAlmostInternalToConstants`, `IsInternalToConstants` | Finitely many generic solutions + constants |
| Generic solution existence (`line 110 fn.`) | `exists_genericSolution_over` | Proven via Kolchin's universal extension |
| Proposition 1 (`lines 100–117`) | `prop_ddaac_almostInternal_twoVar` | Exact match |
| Theorem 2 (`lines 121–137`) | `f_is_riccati` | Exact match under `CharZero K` |
| Remark 3 (`lines 141–144`) | `riccati_of_ratFunc_eq_adjoin_simple` | Möbius pullback conclusion for `K(x) = K(y)` |
| Theorem 4 (`lines 157–171`) | `nonautonomous_almostInternal_and_internal_iff` | Generalizes by omitting redundant `f ≠ 0` |
| Theorem 5 (`lines 177–210`) | `autonomous_skewExp_almostInternal_iff` | Repairs `m ≠ 0` (`v ≠ 0`) in `(ii)` and omits redundant `g ≠ 0` |
| Observation (`line 212`) | `jin_moosa_thmB_specialization` | Recovers Jin–Moosa Theorem B (`g = RatFunc.X`) |

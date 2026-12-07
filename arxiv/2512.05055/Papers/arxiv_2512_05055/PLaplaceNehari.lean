module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "A Nehari
   manifold method for nonvariational problems", arXiv:2512.05055,
   https://arxiv.org/abs/2512.05055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05055.NehariFixedPoint
public import Papers.arxiv_2512_05055.PLaplaceNemytskii
public import Papers.arxiv_2512_05055.VariationalRecovery

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Section 3.1: Nonvariational $p$-Laplace Nehari Theorem, Dual Minimum Remark, and Example 1

This module completes Section 3.1 of Radu Precup and Andrei Stan, *A Nehari manifold method for
nonvariational problems* (`arXiv:2512.05055v2`), proved under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

We formalize the endpoint growth condition `(H2)` (`\eqref{conditie r}`), the radial strict
monotonicity condition `(H3)`, the weak-solution equivalence for the nonvariational Dirichlet
problem `\eqref{pa}`, the radial potential $\mathcal{F}(u, v, w) = \langle J_p v - J_p u, w\rangle$,
the verification of `(h1)`, `(h2)`, and `(h3)` leading to the main $p$-Laplace Nehari existence and
ray-maximization theorem (`\label{pa1}`), the reversed-inequality dual ray-minimization remark
(`\label{capete2}`), and Example 1 ($f(x, y) = x^p (1 + (1 + |y|)^{-1})$).

## Source correspondence

- `sn-article.tex`, lines 882–908, 989–997 (`\eqref{pa}`):
  `pLaplaceNehariOp_eq_self_iff_forall_pairing`.
- `sn-article.tex`, lines 961–987 (`(H2)`, `(H3)`, `\mathcal{F}`):
  `HasNemytskiiH2`, `HasNemytskiiH3`, `pLaplacePotential`,
  `pLaplacePotential_pLaplaceNehariOp_smul`.
- `sn-article.tex`, lines 1216–1327 (`\label{pa1}`):
  `hasUniqueRadialMax_pLaplaceNehariOp`, `hasPositiveManifoldInf_pLaplaceNehariOp`,
  `hasRayZeroEqOne_pLaplacePotential`, `pLaplace_nehari_existence`.
- `sn-article.tex`, lines 1328–1347 (`\label{capete2}`):
  `HasNemytskiiH2Dual`, `HasNemytskiiH3Dual`, `hasUniqueRadialMin_pLaplaceNehariOp`,
  `pLaplace_nehari_dual_min_existence`.
- `sn-article.tex`, lines 1348–1366 (Example 1):
  `example1Kernel`, `hasNemytskiiH1_example1Kernel`, `example1Kernel_f0`,
  `tendsto_example1Kernel_atTop`, `not_example1_f0_eq_paper`,
  `hasNemytskiiH3_example1Kernel`, `exists_bounds_hasNemytskiiH2_example1Kernel`,
  `exists_example1_pLaplace_nehari_sol`.

## Formalization notes

In Example 1 (line 1353 of `arXiv:2512.05055v2`), for $f(x, y) = x^p(1 + \frac{1}{1 + |y|})$, the
formulas for $f_0(x) = f(x, 0)$ and $f_\infty(x) = \lim_{y \to \infty} f(x, y)$ are transposed as
$f_0(x) = |x|^p$ and $f_\infty(x) = 2|x|^p$; their true values for $x \ge 0$ are $f_0(x) = 2x^p$
and $f_\infty(x) = x^p$ (`example1Kernel_f0`, `tendsto_example1Kernel_atTop`,
`not_example1_f0_eq_paper`). Both asymptotic limits at $0$ and $\infty$ and the existence of
$(r, R)$ satisfying `(H1)`–`(H3)` remain valid (`exists_bounds_hasNemytskiiH2_example1Kernel`,
`exists_example1_pLaplace_nehari_sol`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_05055

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

private instance instIsFiniteMeasurePLaplaceIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### 1. Weak-Solution Equivalence, Hypotheses `(H2)`–`(H3)`, and the $p$-Laplace Potential -/

/-- Fixed points of `pLaplaceNehariOp` in the cone $K$ coincide with weak solutions of the
Dirichlet problem `\eqref{pa}` tested against all $v \in W_0^{1,p}(0, 1)$. -/
theorem pLaplaceNehariOp_eq_self_iff_forall_pairing (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (f : ℝ → ℝ → ℝ) (hf : HasNemytskiiH1 f) {u : W1p0UnitInterval p}
    (hu : u ∈ pLaplaceCone p hp) :
    pLaplaceNehariOp p q hp hq hpq f hf u = u ↔
      ∀ v : W1p0UnitInterval p,
        ∫ t in Ioo (0 : ℝ) 1,
          |(u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t| ^ (p - 2) *
            (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t *
            (v : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t =
          ∫ t in Ioo (0 : ℝ) 1,
            f (contRepr p hp u (projIcc 0 1 zero_le_one t)) (u.1 t) *
              contRepr p hp v (projIcc 0 1 zero_le_one t) := by
  rw [← (pLaplaceHomeomorph p hp).injective.eq_iff, ContinuousLinearMap.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [pLaplaceHomeomorph_pLaplaceNehariOp_apply p q hp hq hpq hf hu v, pLaplaceHomeomorph_apply,
    eq_comm]

/-- Endpoint growth assumption `(H2)` (`\eqref{conditie r}`) on $f$ for $0 < r < R < \infty$:
there exist a limit profile $f_\infty(x) = \lim_{y \to \infty} f(x, y)$ ($x \ge 0$) and a
parameter $\beta \in (0, 1/2)$ such that $f(r, 0) < r^{p - 1} / c_p$ and
$R^{p - 1} / (2 \int_\beta^{1/2} \phi(s)\,ds) < f_\infty(R \phi(\beta))$. -/
def HasNemytskiiH2 (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (f : ℝ → ℝ → ℝ)
    (r R : ℝ) : Prop :=
  0 < r ∧ r < R ∧
    ∃ (fInf : ℝ → ℝ) (β : ℝ),
      β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      (∀ x ≥ (0 : ℝ), Tendsto (f x) atTop (𝓝 (fInf x))) ∧
      f r 0 < r ^ (p - 1) / sobolevConst1D p hp ∧
      R ^ (p - 1) / (2 * ∫ s in β..(1 / 2 : ℝ), harnackWeight p s) <
        fInf (R * harnackWeight p β)

/-- Definitional unfolding of `HasNemytskiiH2`. -/
lemma hasNemytskiiH2_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (f : ℝ → ℝ → ℝ)
    (r R : ℝ) :
    HasNemytskiiH2 p hp f r R =
      (0 < r ∧ r < R ∧
        ∃ (fInf : ℝ → ℝ) (β : ℝ),
          β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
          (∀ x ≥ (0 : ℝ), Tendsto (f x) atTop (𝓝 (fInf x))) ∧
          f r 0 < r ^ (p - 1) / sobolevConst1D p hp ∧
          R ^ (p - 1) / (2 * ∫ s in β..(1 / 2 : ℝ), harnackWeight p s) <
            fInf (R * harnackWeight p β)) := by
  rfl

/-- Characterization of `HasNemytskiiH2`. -/
@[simp, grind =]
lemma hasNemytskiiH2_iff (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] {hp : 1 < p} {f : ℝ → ℝ → ℝ}
    {r R : ℝ} :
    HasNemytskiiH2 p hp f r R ↔
      0 < r ∧ r < R ∧
        ∃ (fInf : ℝ → ℝ) (β : ℝ),
          β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
          (∀ x ≥ (0 : ℝ), Tendsto (f x) atTop (𝓝 (fInf x))) ∧
          f r 0 < r ^ (p - 1) / sobolevConst1D p hp ∧
          R ^ (p - 1) / (2 * ∫ s in β..(1 / 2 : ℝ), harnackWeight p s) <
            fInf (R * harnackWeight p β) := by
  rfl

/-- Strict radial monotonicity assumption `(H3)` on $(0, R]$: for every $x > 0$ and
$y \in \mathbb{R}$, $t \mapsto f(tx, ty) / t^{p - 1}$ is strictly increasing on $(0, R]$. -/
def HasNemytskiiH3 (p : ℝ) (f : ℝ → ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y : ℝ,
    StrictMonoOn (fun t : ℝ ↦ f (t * x) (t * y) / t ^ (p - 1)) (Set.Ioc 0 R)

/-- Definitional unfolding of `HasNemytskiiH3`. -/
lemma hasNemytskiiH3_def (p : ℝ) (f : ℝ → ℝ → ℝ) (R : ℝ) :
    HasNemytskiiH3 p f R =
      (∀ x ∈ Set.Ioi (0 : ℝ), ∀ y : ℝ,
        StrictMonoOn (fun t : ℝ ↦ f (t * x) (t * y) / t ^ (p - 1)) (Set.Ioc 0 R)) := by
  rfl

/-- Characterization of `HasNemytskiiH3`. -/
@[simp, grind =]
lemma hasNemytskiiH3_iff {p : ℝ} {f : ℝ → ℝ → ℝ} {R : ℝ} :
    HasNemytskiiH3 p f R ↔
      ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y : ℝ,
        StrictMonoOn (fun t : ℝ ↦ f (t * x) (t * y) / t ^ (p - 1)) (Set.Ioc 0 R) := by
  rfl

/-- Radial potential $\mathcal{F}(u, v, w) = \langle J_p v - J_p u, w\rangle$ associated with the
$p$-Laplace duality mapping $J_p$. -/
def pLaplacePotential (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    W1p0UnitInterval p → W1p0UnitInterval p → W1p0UnitInterval p → ℝ :=
  variationalPotential (pLaplaceHomeomorph p hp)

/-- Definitional unfolding of `pLaplacePotential`. -/
lemma pLaplacePotential_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    pLaplacePotential p hp = variationalPotential (pLaplaceHomeomorph p hp) := by
  rfl

/-- Pointwise evaluation of `pLaplacePotential`. -/
@[simp, grind =]
lemma pLaplacePotential_apply (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u v w : W1p0UnitInterval p) :
    pLaplacePotential p hp u v w = (pLaplaceHomeomorph p hp v - pLaplaceHomeomorph p hp u) w := by
  change variationalPotential (pLaplaceHomeomorph p hp) u v w = _
  rw [variationalPotential_apply]

/-- Continuity of `pLaplacePotential`. -/
lemma continuous_pLaplacePotential (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    Continuous (fun q : W1p0UnitInterval p × W1p0UnitInterval p × W1p0UnitInterval p ↦
      pLaplacePotential p hp q.1 q.2.1 q.2.2) :=
  continuous_variationalPotential (pLaplaceHomeomorph p hp)

/-- Explicit formula for the radial energy derivative $\mathcal{F}(T(tv), tv, v)$ along any cone
direction $v \in K$ for $t \ge 0$. -/
theorem pLaplacePotential_pLaplaceNehariOp_smul (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {v : W1p0UnitInterval p} (hv : v ∈ pLaplaceCone p hp)
    {t : ℝ} (ht : 0 ≤ t) :
    pLaplacePotential p hp (pLaplaceNehariOp p q hp hq hpq f hf (t • v)) (t • v) v =
      t ^ (p - 1) * ‖v‖ ^ p -
        ∫ s in Ioo (0 : ℝ) 1,
          f (t * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t * v.1 s) *
            contRepr p hp v (projIcc 0 1 zero_le_one s) := by
  have htv : t • v ∈ pLaplaceCone p hp := (isNondegenerateCone_pLaplaceCone p hp).smul_mem ht hv
  rw [pLaplacePotential_apply, sub_apply, pLaplaceHomeomorph_smul_of_nonneg p hp ht v, smul_apply,
    smul_eq_mul, pLaplaceHomeomorph_self p hp v,
    pLaplaceHomeomorph_pLaplaceNehariOp_apply p q hp hq hpq hf htv v]
  congr 1
  refine integral_congr_ae ?_
  have hae : ((t • v : W1p0UnitInterval p).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun s ↦ t * v.1 s := Lp.coeFn_smul t v.1
  filter_upwards [hae] with s hs
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hs]

/-! ### 2. Verification of `(h2)` and `(h3)` -/

/-- Condition `(h3)` (`HasRayZeroEqOne`) for `pLaplacePotential` on `pLaplaceCone p hp`. -/
theorem hasRayZeroEqOne_pLaplacePotential (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    HasRayZeroEqOne (pLaplaceCone p hp) (pLaplacePotential p hp) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [hasRayZeroEqOne_iff]
  intro u _ hu0 t ht hpot
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hup_pos : 0 < ‖u‖ ^ p := Real.rpow_pos_of_pos hu_pos p
  rw [pLaplacePotential_apply, sub_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    pLaplaceHomeomorph_smul_of_nonneg p hp ht.le u, smul_apply, smul_eq_mul,
    pLaplaceHomeomorph_self p hp u] at hpot
  have hsub : (1 - t ^ (p - 1)) * (‖u‖⁻¹ * ‖u‖ ^ p) = 0 := by linear_combination hpot
  have htpow : t ^ (p - 1) = 1 := by
    have h1 := (mul_eq_zero.mp hsub).resolve_right
      (mul_ne_zero (inv_ne_zero hu_pos.ne') hup_pos.ne')
    linarith
  exact (Real.strictMonoOn_rpow_Ici_of_exponent_pos hp1).injOn ht.le zero_le_one
    (htpow.trans (Real.one_rpow (p - 1)).symm)

private lemma norm_le_pLaplaceNehariOp_of_potential_eq_zero {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f)
    {u : W1p0UnitInterval p} (hu0 : u ≠ 0)
    (hpot : pLaplacePotential p hp (pLaplaceNehariOp p q hp hq hpq f hf u) u (‖u‖⁻¹ • u) = 0) :
    ‖u‖ ≤ ‖pLaplaceNehariOp p q hp hq hpq f hf u‖ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let w := pLaplaceNehariOp p q hp hq hpq f hf u
  rw [pLaplacePotential_apply, sub_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    pLaplaceHomeomorph_self p hp u] at hpot
  have hJwu : (pLaplaceHomeomorph p hp w) u = ‖u‖ ^ p := by
    have hmul : ‖u‖⁻¹ * (‖u‖ ^ p - (pLaplaceHomeomorph p hp w) u) = 0 := by linear_combination hpot
    linarith [(mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hu_pos.ne')]
  have hle_op : ‖u‖ ^ (p - 1) * ‖u‖ ≤ ‖w‖ ^ (p - 1) * ‖u‖ := by
    calc ‖u‖ ^ (p - 1) * ‖u‖ = ‖u‖ ^ p := by
          rw [← Real.rpow_add_one hu_pos.ne']; ring_nf
      _ = (pLaplaceHomeomorph p hp w) u := hJwu.symm
      _ ≤ |(pLaplaceHomeomorph p hp w) u| := le_abs_self _
      _ ≤ ‖pLaplaceHomeomorph p hp w‖ * ‖u‖ := (pLaplaceHomeomorph p hp w).le_opNorm u
      _ = ‖w‖ ^ (p - 1) * ‖u‖ := by rw [norm_pLaplaceHomeomorph p hp w]
  have hrpow : ‖u‖ ^ (p - 1) ≤ ‖w‖ ^ (p - 1) := le_of_mul_le_mul_right hle_op hu_pos
  exact ((Real.strictMonoOn_rpow_Ici_of_exponent_pos hp1).le_iff_le hu_pos.le
    (norm_nonneg w)).mp hrpow

/-- Expansion bound $\|u\|_{1,p} \le \|T u\|_{1,p}$ on `nehariManifold` (`Check of (h2)`, lines
1305–1321). -/
theorem norm_le_pLaplaceNehariOp_of_mem_nehariManifold (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {r : ℝ} {R : EReal}
    (h1 : HasUniqueRadialMax (pLaplaceCone p hp) (pLaplacePotential p hp)
      (pLaplaceNehariOp p q hp hq hpq f hf) r R)
    {u : W1p0UnitInterval p}
    (hu : u ∈ nehariManifold (pLaplaceCone p hp) (pLaplacePotential p hp)
      (pLaplaceNehariOp p q hp hq hpq f hf) r R) :
    ‖u‖ ≤ ‖pLaplaceNehariOp p q hp hq hpq f hf u‖ := by
  have hK := isNondegenerateCone_pLaplaceCone p hp
  have hTK := mapsTo_pLaplaceNehariOp_pLaplaceCone p q hp hq hpq hf
  have hT := isCompletelyContinuousOn_pLaplaceNehariOp p q hp hq hpq hf
  obtain ⟨_, hu0, _⟩ := (mem_nehariManifold_iff_norm hK h1).mp hu
  exact norm_le_pLaplaceNehariOp_of_potential_eq_zero hp hq hpq hf hu0
    (potential_eq_zero_of_mem_nehariManifold hK hTK hT.continuousOn
      (continuous_pLaplacePotential p hp).continuousOn h1 hu)

/-- Condition `(h2)` (`HasPositiveManifoldInf`) for `pLaplaceNehariOp` (`Check of (h2)`). -/
theorem hasPositiveManifoldInf_pLaplaceNehariOp (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {r : ℝ} {R : EReal}
    (h1 : HasUniqueRadialMax (pLaplaceCone p hp) (pLaplacePotential p hp)
      (pLaplaceNehariOp p q hp hq hpq f hf) r R) :
    HasPositiveManifoldInf (pLaplaceCone p hp) (pLaplacePotential p hp)
      (pLaplaceNehariOp p q hp hq hpq f hf) r R := by
  have hK := isNondegenerateCone_pLaplaceCone p hp
  rw [hasPositiveManifoldInf_iff_exists_pos_le hK]
  obtain ⟨r₀, _, hr₀_pos, _, _, _, hspec⟩ := h1.exists_bounds
  refine ⟨r₀, hr₀_pos, fun u hu ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_nehariManifold_iff.mp hu
  have htv := (hspec v hv).1
  have hnorm : ‖radialMaxPoint (pLaplaceCone p hp) (pLaplacePotential p hp)
      (pLaplaceNehariOp p q hp hq hpq f hf) r R v • v‖ =
      radialMaxPoint (pLaplaceCone p hp) (pLaplacePotential p hp)
        (pLaplaceNehariOp p q hp hq hpq f hf) r R v := by
    rw [norm_smul, Real.norm_of_nonneg (hr₀_pos.trans htv).le,
      (mem_coneSphere_iff.mp hv).2, mul_one]
  exact (hnorm.symm ▸ htv.le).trans
    (norm_le_pLaplaceNehariOp_of_mem_nehariManifold p q hp hq hpq hf h1 hu)

/-! ### 3. Verification of `(h1)` and Theorem 7 (`\label{pa1}`) -/

private lemma contRepr_pos_of_mem_coneSphere {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {v : W1p0UnitInterval p} (hv : v ∈ coneSphere (pLaplaceCone p hp) 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < contRepr p hp v (projIcc 0 1 zero_le_one s) := by
  obtain ⟨hvK, hv_norm⟩ := mem_coneSphere_iff.mp hv
  have hharn := ((mem_pLaplaceCone_iff p hp).mp hvK).2.2.2
  rcases le_or_gt s (1 / 2) with hle | hgt
  · have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have h1 := hharn ⟨s, hs.1.le, hle⟩
    rw [hv_norm, mul_one] at h1
    rw [projIcc_of_mem zero_le_one hs1]
    exact lt_of_lt_of_le (harnackWeight_pos hp hs.1 hle) h1
  · have h1s_pos : 0 < 1 - s := by linarith [hs.2]
    have h1s_half : 1 - s ≤ 1 / 2 := by linarith
    have h1s_Icc : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨h1s_pos.le, by linarith [hs.1]⟩
    have h1 := hharn ⟨1 - s, h1s_pos.le, h1s_half⟩
    rw [hv_norm, mul_one] at h1
    rw [← symm_contRepr_projIcc_of_mem_pLaplaceCone p hp hvK s,
      projIcc_of_mem zero_le_one h1s_Icc]
    exact lt_of_lt_of_le (harnackWeight_pos hp h1s_pos h1s_half) h1

private lemma integral_contRepr_le_sobolevConst1D {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {v : W1p0UnitInterval p} (hv : v ∈ pLaplaceCone p hp) :
    ∫ s in Ioo (0 : ℝ) 1, contRepr p hp v (projIcc 0 1 zero_le_one s) ≤
      sobolevConst1D p hp * ‖v‖ := by
  have hv_nn := ((mem_pLaplaceCone_iff p hp).mp hv).1
  have hcongr : ∫ s in Ioo (0 : ℝ) 1, contRepr p hp v (projIcc 0 1 zero_le_one s) =
      ∫ s in Ioo (0 : ℝ) 1, ‖(valueLpL p hp v : ℝ → ℝ) s‖ := by
    refine integral_congr_ae ?_
    filter_upwards [valueLpL_ae_eq_contRepr p hp v] with s hs
    rw [hs, Real.norm_of_nonneg (hv_nn _)]
  have hvol : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
  have hlp := MeasureTheory.Lp.integral_norm_le_mul_norm (valueLpL p hp v)
  rw [hvol, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] at hlp
  exact (hcongr ▸ hlp).trans (norm_valueLpL_le_sobolevConst1D p hp v)

private lemma integral_contRepr_pos_of_mem_coneSphere {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {v : W1p0UnitInterval p} (hv : v ∈ coneSphere (pLaplaceCone p hp) 1) :
    0 < ∫ s in Ioo (0 : ℝ) 1, contRepr p hp v (projIcc 0 1 zero_le_one s) := by
  obtain ⟨hvK, _⟩ := mem_coneSphere_iff.mp hv
  have hcont : Continuous (fun s : ℝ ↦ contRepr p hp v (projIcc 0 1 zero_le_one s)) :=
    (contRepr p hp v).continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1))
  have hint : IntegrableOn (fun s : ℝ ↦ contRepr p hp v (projIcc 0 1 zero_le_one s))
      (Ioo (0 : ℝ) 1) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).mpr ?_
  · exact Eventually.of_forall fun s ↦ ((mem_pLaplaceCone_iff p hp).mp hvK).1 _
  · have hsup : Ioo (0 : ℝ) 1 ⊆
        Function.support (fun s : ℝ ↦ contRepr p hp v (projIcc 0 1 zero_le_one s)) ∩ Ioo 0 1 :=
      fun s hs ↦ ⟨(contRepr_pos_of_mem_coneSphere hp hv hs).ne', hs⟩
    have hmeas : volume (Ioo (0 : ℝ) 1) = 1 := by rw [Real.volume_Ioo]; norm_num
    exact lt_of_lt_of_le (by rw [hmeas]; exact zero_lt_one) (measure_mono hsup)

private lemma integrableOn_ray_pairing {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {v : W1p0UnitInterval p} (hv : v ∈ pLaplaceCone p hp)
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦
      f (t * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t * v.1 s) *
        contRepr p hp v (projIcc 0 1 zero_le_one s)) (Ioo (0 : ℝ) 1) volume := by
  have hv_nn := ((mem_pLaplaceCone_iff p hp).mp hv).1
  have hcont_ext : Continuous (fun z : ℝ × ℝ ↦ f (max z.1 0) z.2) :=
    hf.continuousOn.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
      fun z ↦ ⟨le_max_right z.1 0, trivial⟩
  have hcont_v : Continuous (fun s : ℝ ↦ contRepr p hp v (projIcc 0 1 zero_le_one s)) :=
    (contRepr p hp v).continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1))
  have haesm_f : AEStronglyMeasurable
      (fun s : ℝ ↦ f (t * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t * v.1 s))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hpair : AEStronglyMeasurable
        (fun s : ℝ ↦ (t * contRepr p hp v (projIcc 0 1 zero_le_one s), t * (v.1 : ℝ → ℝ) s))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ((continuous_const.mul hcont_v).measurable.aestronglyMeasurable).prodMk
        ((Lp.aestronglyMeasurable v.1).const_mul t)
    refine (hcont_ext.comp_aestronglyMeasurable hpair).congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_def]
    rw [max_eq_left (mul_nonneg ht (hv_nn _))]
  have haesm : AEStronglyMeasurable
      (fun s : ℝ ↦ f (t * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t * v.1 s) *
        contRepr p hp v (projIcc 0 1 zero_le_one s))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    haesm_f.mul hcont_v.measurable.aestronglyMeasurable
  refine Integrable.of_bound haesm (f (t * ‖v‖) 0 * ‖v‖) (Eventually.of_forall fun s ↦ ?_)
  have hvs_nn : 0 ≤ contRepr p hp v (projIcc 0 1 zero_le_one s) := hv_nn _
  have hvs_le : contRepr p hp v (projIcc 0 1 zero_le_one s) ≤ ‖v‖ :=
    (le_abs_self _).trans (abs_contRepr_le_norm p hp v _)
  have htv_nn : 0 ≤ t * contRepr p hp v (projIcc 0 1 zero_le_one s) := mul_nonneg ht hvs_nn
  have htv_le : t * contRepr p hp v (projIcc 0 1 zero_le_one s) ≤ t * ‖v‖ :=
    mul_le_mul_of_nonneg_left hvs_le ht
  have hf_le : f (t * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t * v.1 s) ≤ f (t * ‖v‖) 0 :=
    (hf.le_zero htv_nn _).trans (hf.mono_fst 0 htv_nn (mul_nonneg ht (norm_nonneg v)) htv_le)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.nonneg htv_nn _) hvs_nn)]
  exact mul_le_mul hf_le hvs_le hvs_nn (hf.nonneg (mul_nonneg ht (norm_nonneg v)) 0)

private lemma upper_ray_pairing_at_r {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {r : ℝ} (hr : 0 < r)
    (hfr : f r 0 < r ^ (p - 1) / sobolevConst1D p hp) {v : W1p0UnitInterval p}
    (hv : v ∈ coneSphere (pLaplaceCone p hp) 1) :
    ∫ s in Ioo (0 : ℝ) 1,
      f (r * contRepr p hp v (projIcc 0 1 zero_le_one s)) (r * v.1 s) *
        contRepr p hp v (projIcc 0 1 zero_le_one s) < r ^ (p - 1) := by
  obtain ⟨hvK, hv_norm⟩ := mem_coneSphere_iff.mp hv
  have hv_nn := ((mem_pLaplaceCone_iff p hp).mp hvK).1
  have hcont_v : Continuous (fun s : ℝ ↦ contRepr p hp v (projIcc 0 1 zero_le_one s)) :=
    (contRepr p hp v).continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1))
  have hint_v : IntegrableOn (fun s : ℝ ↦ contRepr p hp v (projIcc 0 1 zero_le_one s))
      (Ioo (0 : ℝ) 1) volume :=
    hcont_v.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpt : ∀ s : ℝ,
      f (r * contRepr p hp v (projIcc 0 1 zero_le_one s)) (r * v.1 s) *
        contRepr p hp v (projIcc 0 1 zero_le_one s) ≤
      f r 0 * contRepr p hp v (projIcc 0 1 zero_le_one s) := fun s ↦ by
    have hvs_nn : 0 ≤ contRepr p hp v (projIcc 0 1 zero_le_one s) := hv_nn _
    have hvs_le : contRepr p hp v (projIcc 0 1 zero_le_one s) ≤ 1 := by
      have h1 := abs_contRepr_le_norm p hp v (projIcc 0 1 zero_le_one s)
      rw [hv_norm] at h1
      exact (le_abs_self _).trans h1
    have hrv_nn : 0 ≤ r * contRepr p hp v (projIcc 0 1 zero_le_one s) := mul_nonneg hr.le hvs_nn
    have hrv_le : r * contRepr p hp v (projIcc 0 1 zero_le_one s) ≤ r := by nlinarith
    have hf_le : f (r * contRepr p hp v (projIcc 0 1 zero_le_one s)) (r * v.1 s) ≤ f r 0 :=
      (hf.le_zero hrv_nn _).trans (hf.mono_fst 0 hrv_nn hr.le hrv_le)
    exact mul_le_mul_of_nonneg_right hf_le hvs_nn
  calc ∫ s in Ioo (0 : ℝ) 1,
        f (r * contRepr p hp v (projIcc 0 1 zero_le_one s)) (r * v.1 s) *
          contRepr p hp v (projIcc 0 1 zero_le_one s)
      ≤ ∫ s in Ioo (0 : ℝ) 1, f r 0 * contRepr p hp v (projIcc 0 1 zero_le_one s) :=
        integral_mono (integrableOn_ray_pairing hp hf hvK hr.le) (hint_v.const_mul _) hpt
    _ = f r 0 * ∫ s in Ioo (0 : ℝ) 1, contRepr p hp v (projIcc 0 1 zero_le_one s) :=
        integral_const_mul _ _
    _ < (r ^ (p - 1) / sobolevConst1D p hp) *
          ∫ s in Ioo (0 : ℝ) 1, contRepr p hp v (projIcc 0 1 zero_le_one s) :=
        mul_lt_mul_of_pos_right hfr (integral_contRepr_pos_of_mem_coneSphere hp hv)
    _ ≤ (r ^ (p - 1) / sobolevConst1D p hp) * (sobolevConst1D p hp * ‖v‖) :=
        mul_le_mul_of_nonneg_left (integral_contRepr_le_sobolevConst1D hp hvK)
          (div_nonneg (Real.rpow_nonneg hr.le _) (sobolevConst1D_pos p hp).le)
    _ = r ^ (p - 1) := by
        rw [hv_norm, mul_one, div_mul_cancel₀ _ (sobolevConst1D_pos p hp).ne']

private lemma fInf_le_of_tendsto {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {fInf : ℝ → ℝ}
    (hfInf : ∀ x ≥ (0 : ℝ), Tendsto (f x) atTop (𝓝 (fInf x))) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    fInf x ≤ f x y := by
  rw [← hf.apply_abs hx y]
  exact le_of_tendsto (hfInf x hx) <| eventually_atTop.mpr ⟨|y|, fun z hz ↦
    hf.anti_snd_nonneg hx (abs_nonneg y) ((abs_nonneg y).trans hz) hz⟩

private lemma fInf_mono {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {fInf : ℝ → ℝ}
    (hfInf : ∀ x ≥ (0 : ℝ), Tendsto (f x) atTop (𝓝 (fInf x))) :
    MonotoneOn fInf (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hx12
  exact le_of_tendsto_of_tendsto (hfInf x₁ hx₁) (hfInf x₂ hx₂) <|
    Eventually.of_forall fun y ↦ hf.mono_fst y hx₁ hx₂ hx12

private lemma continuousOn_harnackWeight {p : ℝ} (hp : 1 < p) :
    ContinuousOn (harnackWeight p) (Icc (0 : ℝ) (1 / 2)) := by
  have hp1 : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
  let g : ℝ → ℝ := fun s ↦ max (1 - 2 * s) 0 ^ (1 / (p - 1))
  have hg : Continuous g :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const).rpow_const
      fun _ ↦ Or.inr hp1.le
  have hprim : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0
  refine hprim.continuousOn.congr fun t ht ↦ ?_
  rw [harnackWeight_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hs12 : 0 ≤ 1 - 2 * s := by linarith [hs.2, ht.2]
  dsimp [g]
  rw [max_eq_left hs12]

private lemma integral_harnackWeight_pos {p : ℝ} (hp : 1 < p) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < ∫ s in β..(1 / 2 : ℝ), harnackWeight p s := by
  have hsub : Icc β (1 / 2) ⊆ Icc (0 : ℝ) (1 / 2) := Icc_subset_Icc hβ.1.le le_rfl
  have hcont : ContinuousOn (harnackWeight p) (Icc β (1 / 2)) :=
    (continuousOn_harnackWeight hp).mono hsub
  calc (0 : ℝ) < (1 / 2 - β) * harnackWeight p β :=
        mul_pos (sub_pos.mpr hβ.2) (harnackWeight_pos hp hβ.1 hβ.2.le)
    _ = ∫ _ in β..(1 / 2 : ℝ), harnackWeight p β := by simp [smul_eq_mul]
    _ ≤ ∫ s in β..(1 / 2 : ℝ), harnackWeight p s :=
        intervalIntegral.integral_mono_on hβ.2.le intervalIntegrable_const
          (hcont.intervalIntegrable_of_Icc hβ.2.le) fun s hs ↦
            monotoneOn_harnackWeight hp ⟨hβ.1.le, hβ.2.le⟩ ⟨hβ.1.le.trans hs.1, hs.2⟩ hs.1

private lemma ray_pairing_eq_two_mul_half {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {v : W1p0UnitInterval p} (hv : v ∈ pLaplaceCone p hp)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioo (0 : ℝ) 1,
      f (t * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t * v.1 s) *
        contRepr p hp v (projIcc 0 1 zero_le_one s) =
      2 * ∫ s in Ioo (0 : ℝ) (1 / 2),
        f (t * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t * v.1 s) *
          contRepr p hp v (projIcc 0 1 zero_le_one s) := by
  let g : ℝ → ℝ := fun s ↦
    f (t * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t * v.1 s) *
      contRepr p hp v (projIcc 0 1 zero_le_one s)
  have hint : IntegrableOn g (Ioo (0 : ℝ) 1) volume := integrableOn_ray_pairing hp hf hv ht
  have hv_nn := ((mem_pLaplaceCone_iff p hp).mp hv).1
  have h1 : ∫ s in Ioo (0 : ℝ) 1, g s = ∫ s in (0 : ℝ)..1, g s := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hi_left : IntervalIntegrable g volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact hint.mono_set (Ioo_subset_Ioo_right (by norm_num))
  have hi_right : IntervalIntegrable g volume (1 / 2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact hint.mono_set (Ioo_subset_Ioo_left (by norm_num))
  have hsplit : ∫ s in (0 : ℝ)..1, g s =
      (∫ s in (0 : ℝ)..(1 / 2), g s) + ∫ s in (1 / 2 : ℝ)..1, g s :=
    (intervalIntegral.integral_add_adjacent_intervals hi_left hi_right).symm
  have hrefl : ∫ s in (1 / 2 : ℝ)..1, g s = ∫ s in (0 : ℝ)..(1 / 2), g s := by
    have hsub := intervalIntegral.integral_comp_sub_left (f := g) (a := (0 : ℝ))
      (b := (1 / 2 : ℝ)) (1 : ℝ)
    have hnum : (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [sub_zero, hnum] at hsub
    rw [← hsub, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_deriv_antisymm_of_mem_pLaplaceCone p hp hv)] with s hs hsIoo
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hsIoo.1, hsIoo.2.trans (by norm_num)⟩
    dsimp [g]
    rw [symm_contRepr_projIcc_of_mem_pLaplaceCone p hp hv s, hs hs1, mul_neg,
      hf.even (mul_nonneg ht (hv_nn _))]
  rw [h1, hsplit, hrefl, ← two_mul, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]

private lemma lower_ray_pairing_at_R {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {R : ℝ} (hR : 0 < R) {fInf : ℝ → ℝ} {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hfInf : ∀ x ≥ (0 : ℝ), Tendsto (f x) atTop (𝓝 (fInf x)))
    (hfR : R ^ (p - 1) / (2 * ∫ s in β..(1 / 2 : ℝ), harnackWeight p s) <
      fInf (R * harnackWeight p β))
    {v : W1p0UnitInterval p} (hv : v ∈ coneSphere (pLaplaceCone p hp) 1) :
    R ^ (p - 1) <
      ∫ s in Ioo (0 : ℝ) 1,
        f (R * contRepr p hp v (projIcc 0 1 zero_le_one s)) (R * v.1 s) *
          contRepr p hp v (projIcc 0 1 zero_le_one s) := by
  obtain ⟨hvK, hv_norm⟩ := mem_coneSphere_iff.mp hv
  have hv_nn := ((mem_pLaplaceCone_iff p hp).mp hvK).1
  have hharn := ((mem_pLaplaceCone_iff p hp).mp hvK).2.2.2
  have hΦ_pos := integral_harnackWeight_pos hp hβ
  have htwoΦ_pos : 0 < 2 * ∫ s in β..(1 / 2 : ℝ), harnackWeight p s := by linarith
  have hgt : R ^ (p - 1) <
      2 * (fInf (R * harnackWeight p β) * ∫ s in β..(1 / 2 : ℝ), harnackWeight p s) := by
    have h1 := (div_lt_iff₀ htwoΦ_pos).mp hfR
    linarith
  rw [ray_pairing_eq_two_mul_half hp hf hvK hR.le]
  refine hgt.trans_le (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let g : ℝ → ℝ := fun s ↦
    f (R * contRepr p hp v (projIcc 0 1 zero_le_one s)) (R * v.1 s) *
      contRepr p hp v (projIcc 0 1 zero_le_one s)
  have hint_half : IntegrableOn g (Ioo (0 : ℝ) (1 / 2)) volume :=
    (integrableOn_ray_pairing hp hf hvK hR.le).mono_set (Ioo_subset_Ioo_right (by norm_num))
  have hgnn : ∀ s : ℝ, 0 ≤ g s := fun s ↦
    mul_nonneg (hf.nonneg (mul_nonneg hR.le (hv_nn _)) _) (hv_nn _)
  have hsub_int : ∫ s in Ioo β (1 / 2), g s ≤ ∫ s in Ioo (0 : ℝ) (1 / 2), g s :=
    setIntegral_mono_set hint_half (Eventually.of_forall hgnn)
      (Eventually.of_forall fun s hs ↦ ⟨hβ.1.trans hs.1, hs.2⟩)
  have hint_φ : IntegrableOn (fun s : ℝ ↦ fInf (R * harnackWeight p β) * harnackWeight p s)
      (Ioo β (1 / 2)) volume := by
    have hc : ContinuousOn (harnackWeight p) (Icc β (1 / 2)) :=
      (continuousOn_harnackWeight hp).mono (Icc_subset_Icc hβ.1.le le_rfl)
    exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
  have hpt : ∀ s ∈ Ioo β (1 / 2),
      fInf (R * harnackWeight p β) * harnackWeight p s ≤ g s := fun s hs ↦ by
    have hs_half : s ∈ Icc (0 : ℝ) (1 / 2) := ⟨(hβ.1.trans hs.1).le, hs.2.le⟩
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs_half.1, hs_half.2.trans (by norm_num)⟩
    have hφs_le : harnackWeight p s ≤ contRepr p hp v (projIcc 0 1 zero_le_one s) := by
      have h1 := hharn ⟨s, hs_half⟩
      rw [hv_norm, mul_one] at h1
      rwa [projIcc_of_mem zero_le_one hs1]
    have hφβ_nn : 0 ≤ harnackWeight p β := harnackWeight_nonneg hβ.1.le hβ.2.le
    have hφs_nn : 0 ≤ harnackWeight p s := harnackWeight_nonneg hs_half.1 hs_half.2
    have hφβ_le_s : harnackWeight p β ≤ harnackWeight p s :=
      monotoneOn_harnackWeight hp ⟨hβ.1.le, hβ.2.le⟩ hs_half hs.1.le
    have hRφ_le : R * harnackWeight p β ≤ R * contRepr p hp v (projIcc 0 1 zero_le_one s) :=
      mul_le_mul_of_nonneg_left (hφβ_le_s.trans hφs_le) hR.le
    have hf_ge : fInf (R * harnackWeight p β) ≤
        f (R * contRepr p hp v (projIcc 0 1 zero_le_one s)) (R * v.1 s) :=
      (fInf_mono hf hfInf (mul_nonneg hR.le hφβ_nn)
        (mul_nonneg hR.le (hv_nn _)) hRφ_le).trans
        (fInf_le_of_tendsto hf hfInf (mul_nonneg hR.le (hv_nn _)) _)
    exact mul_le_mul hf_ge hφs_le hφs_nn (hf.nonneg (mul_nonneg hR.le (hv_nn _)) _)
  calc fInf (R * harnackWeight p β) * ∫ s in β..(1 / 2 : ℝ), harnackWeight p s
      = fInf (R * harnackWeight p β) * ∫ s in Ioo β (1 / 2), harnackWeight p s := by
        rw [intervalIntegral.integral_of_le hβ.2.le, integral_Ioc_eq_integral_Ioo]
    _ = ∫ s in Ioo β (1 / 2), fInf (R * harnackWeight p β) * harnackWeight p s :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ s in Ioo β (1 / 2), g s :=
        setIntegral_mono_on hint_φ (hint_half.mono_set (Ioo_subset_Ioo_left hβ.1.le))
          measurableSet_Ioo hpt
    _ ≤ ∫ s in Ioo (0 : ℝ) (1 / 2), g s := hsub_int

private def normalizedRaySlope {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f : ℝ → ℝ → ℝ) (v : W1p0UnitInterval p) (t : ℝ) : ℝ :=
  1 - ∫ s in Ioo (0 : ℝ) 1,
    (f (t * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t * v.1 s) / t ^ (p - 1)) *
      contRepr p hp v (projIcc 0 1 zero_le_one s)

private lemma pLaplacePotential_eq_mul_normalizedRaySlope {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {v : W1p0UnitInterval p}
    (hv : v ∈ coneSphere (pLaplaceCone p hp) 1) {t : ℝ} (ht : 0 < t) :
    pLaplacePotential p hp (pLaplaceNehariOp p q hp hq hpq f hf (t • v)) (t • v) v =
      t ^ (p - 1) * normalizedRaySlope hp f v t := by
  obtain ⟨hvK, hv_norm⟩ := mem_coneSphere_iff.mp hv
  have htp_pos : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht _
  rw [pLaplacePotential_pLaplaceNehariOp_smul p q hp hq hpq hf hvK ht.le, hv_norm,
    Real.one_rpow, mul_one, normalizedRaySlope, mul_sub, mul_one, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  field_simp [htp_pos.ne']

private lemma continuousOn_pLaplacePotential {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ContinuousOn (fun q : W1p0UnitInterval p × W1p0UnitInterval p × W1p0UnitInterval p ↦
      pLaplacePotential p hp q.1 q.2.1 q.2.2)
      (pLaplaceCone p hp ×ˢ (pLaplaceCone p hp ×ˢ coneSphere (pLaplaceCone p hp) 1)) :=
  (continuous_pLaplacePotential p hp).continuousOn

private lemma normalizedRaySlope_eq_div_of_pos {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f : ℝ → ℝ → ℝ) (v : W1p0UnitInterval p) {t : ℝ} :
    normalizedRaySlope hp f v t =
      1 - (∫ s in Ioo (0 : ℝ) 1,
        f (t * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t * v.1 s) *
          contRepr p hp v (projIcc 0 1 zero_le_one s)) / t ^ (p - 1) := by
  dsimp [normalizedRaySlope]
  rw [← integral_div]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  ring

private lemma continuousOn_normalizedRaySlope {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {v : W1p0UnitInterval p}
    (hv : v ∈ coneSphere (pLaplaceCone p hp) 1) :
    ContinuousOn (normalizedRaySlope hp f v) (Set.Ioi 0) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hK := isNondegenerateCone_pLaplaceCone p hp
  have hTK := mapsTo_pLaplaceNehariOp_pLaplaceCone p q hp hq hpq hf
  have hT_cont := (isCompletelyContinuousOn_pLaplaceNehariOp p q hp hq hpq hf).continuousOn
  have hF_cont := continuousOn_pLaplacePotential hp
  have hvK := (mem_coneSphere_iff.mp hv).1
  have hray_cont : ContinuousOn
      (fun t : ℝ ↦ pLaplacePotential p hp (pLaplaceNehariOp p q hp hq hpq f hf (t • v)) (t • v) v)
      (Set.Ioi 0) := by
    have hsmul : ContinuousOn (fun t : ℝ ↦ t • v) (Set.Ioi 0) :=
      (continuous_id.smul continuous_const).continuousOn
    have hmaps : MapsTo (fun t : ℝ ↦ t • v) (Set.Ioi 0) (pLaplaceCone p hp) :=
      fun t ht ↦ hK.smul_mem ht.le hvK
    refine hF_cont.comp ((hT_cont.comp hsmul hmaps).prodMk
      (hsmul.prodMk continuousOn_const)) fun t ht ↦ ⟨hTK (hmaps ht), hmaps ht, hv⟩
  have hpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (p - 1)) (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp1.le
  refine (hray_cont.div hpow_cont fun t ht ↦
    (Real.rpow_pos_of_pos ht (p - 1)).ne').congr fun t ht ↦ ?_
  dsimp only [Pi.div_apply]
  rw [pLaplacePotential_eq_mul_normalizedRaySlope hp hq hpq hf hv ht,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht (p - 1)).ne']

private lemma strictAntiOn_normalizedRaySlope {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {R : ℝ} (hf3 : HasNemytskiiH3 p f R)
    {v : W1p0UnitInterval p} (hv : v ∈ coneSphere (pLaplaceCone p hp) 1) :
    StrictAntiOn (normalizedRaySlope hp f v) (Set.Ioc 0 R) := by
  intro t₁ ht₁ t₂ ht₂ ht12
  have hvK := (mem_coneSphere_iff.mp hv).1
  let g₁ : ℝ → ℝ := fun s ↦
    (f (t₁ * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t₁ * v.1 s) / t₁ ^ (p - 1)) *
      contRepr p hp v (projIcc 0 1 zero_le_one s)
  let g₂ : ℝ → ℝ := fun s ↦
    (f (t₂ * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t₂ * v.1 s) / t₂ ^ (p - 1)) *
      contRepr p hp v (projIcc 0 1 zero_le_one s)
  have hint₁ : IntegrableOn g₁ (Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_ray_pairing hp hf hvK ht₁.1.le).div_const (t₁ ^ (p - 1))).congr
      (Eventually.of_forall fun s ↦ by dsimp [g₁]; ring)
  have hint₂ : IntegrableOn g₂ (Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_ray_pairing hp hf hvK ht₂.1.le).div_const (t₂ ^ (p - 1))).congr
      (Eventually.of_forall fun s ↦ by dsimp [g₂]; ring)
  have hlt_pt : ∀ s ∈ Ioo (0 : ℝ) 1, g₁ s < g₂ s := fun s hs ↦ by
    have hvs := contRepr_pos_of_mem_coneSphere hp hv hs
    exact mul_lt_mul_of_pos_right (hf3 _ hvs (v.1 s) ht₁ ht₂ ht12) hvs
  have hdiff_pos : 0 < ∫ s in Ioo (0 : ℝ) 1, (g₂ s - g₁ s) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint₂.sub hint₁)).mpr ?_
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs ↦ ?_)
      exact sub_nonneg.mpr (hlt_pt s hs).le
    · have hsup : Ioo (0 : ℝ) 1 ⊆ Function.support (fun s ↦ g₂ s - g₁ s) ∩ Ioo 0 1 :=
        fun s hs ↦ ⟨sub_ne_zero.mpr (hlt_pt s hs).ne', hs⟩
      have hmeas : volume (Ioo (0 : ℝ) 1) = 1 := by rw [Real.volume_Ioo]; norm_num
      exact lt_of_lt_of_le (by rw [hmeas]; exact zero_lt_one) (measure_mono hsup)
  rw [integral_sub hint₂ hint₁, sub_pos] at hdiff_pos
  dsimp [normalizedRaySlope]
  linarith

/-- Condition `(h1)` (`HasUniqueRadialMax`) for `pLaplaceNehariOp` under `(H1)`–`(H3)` (`Check of
(h1)`, lines 1227–1302). -/
theorem hasUniqueRadialMax_pLaplaceNehariOp (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf1 : HasNemytskiiH1 f) {r R : ℝ} (hf2 : HasNemytskiiH2 p hp f r R)
    (hf3 : HasNemytskiiH3 p f R) :
    HasUniqueRadialMax (pLaplaceCone p hp) (pLaplacePotential p hp)
      (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal) := by
  obtain ⟨hr, hrR, fInf, β, hβ, hfInf, hfr, hfR⟩ := hf2
  have hK := isNondegenerateCone_pLaplaceCone p hp
  have hTK := mapsTo_pLaplaceNehariOp_pLaplaceCone p q hp hq hpq hf1
  have hT_cont := (isCompletelyContinuousOn_pLaplaceNehariOp p q hp hq hpq hf1).continuousOn
  have hF_cont := continuousOn_pLaplacePotential hp
  refine HasUniqueRadialMax.of_coe hr hrR fun v hv ↦ ?_
  have hΨ_cont : ContinuousOn (normalizedRaySlope hp f v) (Set.Icc r R) :=
    (continuousOn_normalizedRaySlope hp hq hpq hf1 hv).mono fun t ht ↦ hr.trans_le ht.1
  have hΨ_anti : StrictAntiOn (normalizedRaySlope hp f v) (Set.Ioc 0 R) :=
    strictAntiOn_normalizedRaySlope hp hf1 hf3 hv
  have hΨ_r : 0 < normalizedRaySlope hp f v r := by
    rw [normalizedRaySlope_eq_div_of_pos, sub_pos,
      div_lt_one (Real.rpow_pos_of_pos hr (p - 1))]
    exact upper_ray_pairing_at_r hp hf1 hr hfr hv
  have hR_pos : 0 < R := hr.trans hrR
  have hΨ_R : normalizedRaySlope hp f v R < 0 := by
    rw [normalizedRaySlope_eq_div_of_pos, sub_neg,
      one_lt_div (Real.rpow_pos_of_pos hR_pos (p - 1))]
    exact lower_ray_pairing_at_R hp hf1 hR_pos hβ hfInf hfR hv
  obtain ⟨t_v, htv_Icc, htv_zero⟩ :=
    intermediate_value_Icc' hrR.le hΨ_cont ⟨hΨ_R.le, hΨ_r.le⟩
  have htv_ne_r : t_v ≠ r := fun h ↦ by rw [h] at htv_zero; linarith
  have htv_ne_R : t_v ≠ R := fun h ↦ by rw [h] at htv_zero; linarith
  have htv_Ioo : t_v ∈ Set.Ioo r R :=
    ⟨lt_of_le_of_ne htv_Icc.1 htv_ne_r.symm, lt_of_le_of_ne htv_Icc.2 htv_ne_R⟩
  let E := radialEnergy (pLaplacePotential p hp) (pLaplaceNehariOp p q hp hq hpq f hf1) v
  have hE_cont : ContinuousOn E (Set.Icc r R) :=
    (continuousOn_radialEnergy hK hTK hT_cont hF_cont).comp
      (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hv, (hr.trans_le ht.1).le⟩
  have hE_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), deriv E t = t ^ (p - 1) * normalizedRaySlope hp f v t :=
    fun t ht ↦ by
      rw [(hasDerivAt_radialEnergy hK hTK hT_cont hF_cont hv ht).deriv,
        pLaplacePotential_eq_mul_normalizedRaySlope hp hq hpq hf1 hv ht]
  have hmono_left : StrictMonoOn E (Set.Icc r t_v) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r t_v)
      (hE_cont.mono (Icc_subset_Icc_right htv_Ioo.2.le)) fun t ht ↦ ?_
    rw [interior_Icc, mem_Ioo] at ht
    have ht_pos : 0 < t := hr.trans ht.1
    rw [hE_deriv t ht_pos]
    have hΨ_pos : 0 < normalizedRaySlope hp f v t := by
      rw [← htv_zero]
      exact hΨ_anti ⟨ht_pos, ht.2.le.trans htv_Ioo.2.le⟩
        ⟨hr.trans htv_Ioo.1, htv_Ioo.2.le⟩ ht.2
    exact mul_pos (Real.rpow_pos_of_pos ht_pos _) hΨ_pos
  have hanti_right : StrictAntiOn E (Set.Icc t_v R) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t_v R)
      (hE_cont.mono (Icc_subset_Icc_left htv_Ioo.1.le)) fun t ht ↦ ?_
    rw [interior_Icc, mem_Ioo] at ht
    have ht_pos : 0 < t := (hr.trans htv_Ioo.1).trans ht.1
    rw [hE_deriv t ht_pos]
    have hΨ_neg : normalizedRaySlope hp f v t < 0 := by
      rw [← htv_zero]
      exact hΨ_anti ⟨hr.trans htv_Ioo.1, htv_Ioo.2.le⟩ ⟨ht_pos, ht.2.le⟩ ht.1
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht_pos _) hΨ_neg
  have hstrict_max : ∀ t ∈ Set.Icc r R, t ≠ t_v → E t < E t_v := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono_left ⟨ht.1, hlt.le⟩ ⟨htv_Ioo.1.le, le_rfl⟩ hlt
    · exact hanti_right ⟨le_rfl, htv_Ioo.2.le⟩ ⟨hgt.le, ht.2⟩ hgt
  refine ⟨t_v, htv_Ioo, fun t ht ↦ ?_, fun t ht hmax ↦ by_contra fun hne ↦ ?_⟩
  · rcases eq_or_ne t t_v with rfl | hne
    · exact le_rfl
    · exact (hstrict_max t ht hne).le
  · linarith [hstrict_max t ht hne, show E t_v ≤ E t from hmax htv_Icc]

/-- **Theorem 7 (`\label{pa1}`)**: Under conditions `(H1)`–`(H3)`, the nonvariational $p$-Laplace
Dirichlet problem `\eqref{pa}` admits a nontrivial solution $u \in U_b \subseteq K$ with
$r < \|u\|_{1,p} < R$ that maximizes the radial energy functional $\mathcal{E}(u / \|u\|_{1,p})$ on
$[r, R]$ and $(r, R)$. -/
theorem pLaplace_nehari_existence (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf1 : HasNemytskiiH1 f) {r R : ℝ} (hf2 : HasNemytskiiH2 p hp f r R)
    (hf3 : HasNemytskiiH3 p f R) :
    ∃ u ∈ nehariManifold (pLaplaceCone p hp) (pLaplacePotential p hp)
        (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal),
      u ∈ pLaplaceCone p hp ∧
      r < ‖u‖ ∧ ‖u‖ < R ∧
      pLaplaceNehariOp p q hp hq hpq f hf1 u = u ∧
      (∀ v : W1p0UnitInterval p,
        ∫ t in Ioo (0 : ℝ) 1,
          |(u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t| ^ (p - 2) *
            (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t *
            (v : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t =
          ∫ t in Ioo (0 : ℝ) 1,
            f (contRepr p hp u (projIcc 0 1 zero_le_one t)) (u.1 t) *
              contRepr p hp v (projIcc 0 1 zero_le_one t)) ∧
      IsMaxOn (radialEnergy (pLaplacePotential p hp) (pLaplaceNehariOp p q hp hq hpq f hf1)
        (‖u‖⁻¹ • u)) (Set.Icc r R) ‖u‖ ∧
      IsMaxOn (radialEnergy (pLaplacePotential p hp) (pLaplaceNehariOp p q hp hq hpq f hf1)
        (‖u‖⁻¹ • u)) (Set.Ioo r R) ‖u‖ := by
  have hK := isNondegenerateCone_pLaplaceCone p hp
  have h1 := hasUniqueRadialMax_pLaplaceNehariOp p q hp hq hpq hf1 hf2 hf3
  obtain ⟨u, hu, hfix, hmax_cl, hmax_op⟩ :=
    nehari_fixedPt_in_manifold_of_pointed hK (pLaplaceCone_pointed p hp)
      (mapsTo_pLaplaceNehariOp_pLaplaceCone p q hp hq hpq hf1)
      (isCompletelyContinuousOn_pLaplaceNehariOp p q hp hq hpq hf1)
      (continuousOn_pLaplacePotential hp) h1
      (hasNehariFixedPointConditions_iff.mpr
        (Or.inl ⟨hasPositiveManifoldInf_pLaplaceNehariOp p q hp hq hpq hf1 h1,
          hasRayZeroEqOne_pLaplacePotential p hp⟩))
  obtain ⟨huK, _, _⟩ := (mem_nehariManifold_iff_norm hK h1).mp hu
  have hnorm_mem := norm_mem_openAnnularInterval_of_mem_nehariManifold h1 hu
  rw [openAnnularInterval_coe] at hnorm_mem
  rw [annularInterval_coe] at hmax_cl
  rw [openAnnularInterval_coe] at hmax_op
  exact ⟨u, hu, huK, hnorm_mem.1, hnorm_mem.2, hfix,
    (pLaplaceNehariOp_eq_self_iff_forall_pairing p q hp hq hpq f hf1 huK).mp hfix,
    hmax_cl, hmax_op⟩

/-! ### 4. Remark 5 (`\label{capete2}`): Dual Reversed-Inequality Radial Minimum Existence -/

/-- Dual endpoint growth condition (`\label{capete2}`, lines 1340–1345): the endpoint inequalities
of `(H2)` are reversed so that $r^{p - 1} / (2 \int_\beta^{1/2} \phi(s)\,ds) <
f_\infty(r \phi(\beta))$ and $f(R, 0) < R^{p - 1} / c_p$. -/
def HasNemytskiiH2Dual (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (f : ℝ → ℝ → ℝ)
    (r R : ℝ) : Prop :=
  0 < r ∧ r < R ∧
    ∃ (fInf : ℝ → ℝ) (β : ℝ),
      β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      (∀ x ≥ (0 : ℝ), Tendsto (f x) atTop (𝓝 (fInf x))) ∧
      r ^ (p - 1) / (2 * ∫ s in β..(1 / 2 : ℝ), harnackWeight p s) <
        fInf (r * harnackWeight p β) ∧
      f R 0 < R ^ (p - 1) / sobolevConst1D p hp

/-- Definitional unfolding of `HasNemytskiiH2Dual`. -/
lemma hasNemytskiiH2Dual_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (f : ℝ → ℝ → ℝ)
    (r R : ℝ) :
    HasNemytskiiH2Dual p hp f r R =
      (0 < r ∧ r < R ∧
        ∃ (fInf : ℝ → ℝ) (β : ℝ),
          β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
          (∀ x ≥ (0 : ℝ), Tendsto (f x) atTop (𝓝 (fInf x))) ∧
          r ^ (p - 1) / (2 * ∫ s in β..(1 / 2 : ℝ), harnackWeight p s) <
            fInf (r * harnackWeight p β) ∧
          f R 0 < R ^ (p - 1) / sobolevConst1D p hp) := by
  rfl

/-- Characterization of `HasNemytskiiH2Dual`. -/
@[simp, grind =]
lemma hasNemytskiiH2Dual_iff (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] {hp : 1 < p} {f : ℝ → ℝ → ℝ}
    {r R : ℝ} :
    HasNemytskiiH2Dual p hp f r R ↔
      0 < r ∧ r < R ∧
        ∃ (fInf : ℝ → ℝ) (β : ℝ),
          β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
          (∀ x ≥ (0 : ℝ), Tendsto (f x) atTop (𝓝 (fInf x))) ∧
          r ^ (p - 1) / (2 * ∫ s in β..(1 / 2 : ℝ), harnackWeight p s) <
            fInf (r * harnackWeight p β) ∧
          f R 0 < R ^ (p - 1) / sobolevConst1D p hp := by
  rfl

/-- Dual strict radial antitonicity on $(0, R]$: for every $x > 0$ and $y \in \mathbb{R}$,
$t \mapsto f(tx, ty) / t^{p - 1}$ is strictly decreasing on $(0, R]$. -/
def HasNemytskiiH3Dual (p : ℝ) (f : ℝ → ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y : ℝ,
    StrictAntiOn (fun t : ℝ ↦ f (t * x) (t * y) / t ^ (p - 1)) (Set.Ioc 0 R)

/-- Definitional unfolding of `HasNemytskiiH3Dual`. -/
lemma hasNemytskiiH3Dual_def (p : ℝ) (f : ℝ → ℝ → ℝ) (R : ℝ) :
    HasNemytskiiH3Dual p f R =
      (∀ x ∈ Set.Ioi (0 : ℝ), ∀ y : ℝ,
        StrictAntiOn (fun t : ℝ ↦ f (t * x) (t * y) / t ^ (p - 1)) (Set.Ioc 0 R)) := by
  rfl

/-- Characterization of `HasNemytskiiH3Dual`. -/
@[simp, grind =]
lemma hasNemytskiiH3Dual_iff {p : ℝ} {f : ℝ → ℝ → ℝ} {R : ℝ} :
    HasNemytskiiH3Dual p f R ↔
      ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y : ℝ,
        StrictAntiOn (fun t : ℝ ↦ f (t * x) (t * y) / t ^ (p - 1)) (Set.Ioc 0 R) := by
  rfl

private lemma strictMonoOn_normalizedRaySlope_of_dual {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {R : ℝ} (hf3 : HasNemytskiiH3Dual p f R)
    {v : W1p0UnitInterval p} (hv : v ∈ coneSphere (pLaplaceCone p hp) 1) :
    StrictMonoOn (normalizedRaySlope hp f v) (Set.Ioc 0 R) := by
  intro t₁ ht₁ t₂ ht₂ ht12
  have hvK := (mem_coneSphere_iff.mp hv).1
  let g₁ : ℝ → ℝ := fun s ↦
    (f (t₁ * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t₁ * v.1 s) / t₁ ^ (p - 1)) *
      contRepr p hp v (projIcc 0 1 zero_le_one s)
  let g₂ : ℝ → ℝ := fun s ↦
    (f (t₂ * contRepr p hp v (projIcc 0 1 zero_le_one s)) (t₂ * v.1 s) / t₂ ^ (p - 1)) *
      contRepr p hp v (projIcc 0 1 zero_le_one s)
  have hint₁ : IntegrableOn g₁ (Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_ray_pairing hp hf hvK ht₁.1.le).div_const (t₁ ^ (p - 1))).congr
      (Eventually.of_forall fun s ↦ by dsimp [g₁]; ring)
  have hint₂ : IntegrableOn g₂ (Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_ray_pairing hp hf hvK ht₂.1.le).div_const (t₂ ^ (p - 1))).congr
      (Eventually.of_forall fun s ↦ by dsimp [g₂]; ring)
  have hlt_pt : ∀ s ∈ Ioo (0 : ℝ) 1, g₂ s < g₁ s := fun s hs ↦ by
    have hvs := contRepr_pos_of_mem_coneSphere hp hv hs
    exact mul_lt_mul_of_pos_right (hf3 _ hvs (v.1 s) ht₁ ht₂ ht12) hvs
  have hdiff_pos : 0 < ∫ s in Ioo (0 : ℝ) 1, (g₁ s - g₂ s) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint₁.sub hint₂)).mpr ?_
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs ↦ ?_)
      exact sub_nonneg.mpr (hlt_pt s hs).le
    · have hsup : Ioo (0 : ℝ) 1 ⊆ Function.support (fun s ↦ g₁ s - g₂ s) ∩ Ioo 0 1 :=
        fun s hs ↦ ⟨sub_ne_zero.mpr (hlt_pt s hs).ne', hs⟩
      have hmeas : volume (Ioo (0 : ℝ) 1) = 1 := by rw [Real.volume_Ioo]; norm_num
      exact lt_of_lt_of_le (by rw [hmeas]; exact zero_lt_one) (measure_mono hsup)
  rw [integral_sub hint₁ hint₂, sub_pos] at hdiff_pos
  dsimp [normalizedRaySlope]
  linarith

/-- Condition `(h1*)` (`HasUniqueRadialMin`) for `pLaplaceNehariOp` under reversed endpoint and
radial monotonicity inequalities (`\label{capete2}`). -/
theorem hasUniqueRadialMin_pLaplaceNehariOp (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf1 : HasNemytskiiH1 f) {r R : ℝ} (hf2 : HasNemytskiiH2Dual p hp f r R)
    (hf3 : HasNemytskiiH3Dual p f R) :
    HasUniqueRadialMin (pLaplaceCone p hp) (pLaplacePotential p hp)
      (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal) := by
  obtain ⟨hr, hrR, fInf, β, hβ, hfInf, hfr_low, hfR_high⟩ := hf2
  have hK := isNondegenerateCone_pLaplaceCone p hp
  have hTK := mapsTo_pLaplaceNehariOp_pLaplaceCone p q hp hq hpq hf1
  have hT_cont := (isCompletelyContinuousOn_pLaplaceNehariOp p q hp hq hpq hf1).continuousOn
  have hF_cont := continuousOn_pLaplacePotential hp
  rw [← hasUniqueRadialMax_neg_iff]
  refine HasUniqueRadialMax.of_coe hr hrR fun v hv ↦ ?_
  have hΨ_cont : ContinuousOn (normalizedRaySlope hp f v) (Set.Icc r R) :=
    (continuousOn_normalizedRaySlope hp hq hpq hf1 hv).mono fun t ht ↦ hr.trans_le ht.1
  have hΨ_mono : StrictMonoOn (normalizedRaySlope hp f v) (Set.Ioc 0 R) :=
    strictMonoOn_normalizedRaySlope_of_dual hp hf1 hf3 hv
  have hΨ_r : normalizedRaySlope hp f v r < 0 := by
    rw [normalizedRaySlope_eq_div_of_pos, sub_neg,
      one_lt_div (Real.rpow_pos_of_pos hr (p - 1))]
    exact lower_ray_pairing_at_R hp hf1 hr hβ hfInf hfr_low hv
  have hR_pos : 0 < R := hr.trans hrR
  have hΨ_R : 0 < normalizedRaySlope hp f v R := by
    rw [normalizedRaySlope_eq_div_of_pos, sub_pos,
      div_lt_one (Real.rpow_pos_of_pos hR_pos (p - 1))]
    exact upper_ray_pairing_at_r hp hf1 hR_pos hfR_high hv
  obtain ⟨t_v, htv_Icc, htv_zero⟩ :=
    intermediate_value_Icc hrR.le hΨ_cont ⟨hΨ_r.le, hΨ_R.le⟩
  have htv_ne_r : t_v ≠ r := fun h ↦ by rw [h] at htv_zero; linarith
  have htv_ne_R : t_v ≠ R := fun h ↦ by rw [h] at htv_zero; linarith
  have htv_Ioo : t_v ∈ Set.Ioo r R :=
    ⟨lt_of_le_of_ne htv_Icc.1 htv_ne_r.symm, lt_of_le_of_ne htv_Icc.2 htv_ne_R⟩
  let E := radialEnergy (pLaplacePotential p hp) (pLaplaceNehariOp p q hp hq hpq f hf1) v
  have hE_cont : ContinuousOn E (Set.Icc r R) :=
    (continuousOn_radialEnergy hK hTK hT_cont hF_cont).comp
      (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hv, (hr.trans_le ht.1).le⟩
  have hE_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), deriv E t = t ^ (p - 1) * normalizedRaySlope hp f v t :=
    fun t ht ↦ by
      rw [(hasDerivAt_radialEnergy hK hTK hT_cont hF_cont hv ht).deriv,
        pLaplacePotential_eq_mul_normalizedRaySlope hp hq hpq hf1 hv ht]
  have hanti_left : StrictAntiOn E (Set.Icc r t_v) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc r t_v)
      (hE_cont.mono (Icc_subset_Icc_right htv_Ioo.2.le)) fun t ht ↦ ?_
    rw [interior_Icc, mem_Ioo] at ht
    have ht_pos : 0 < t := hr.trans ht.1
    rw [hE_deriv t ht_pos]
    have hΨ_neg : normalizedRaySlope hp f v t < 0 := by
      rw [← htv_zero]
      exact hΨ_mono ⟨ht_pos, ht.2.le.trans htv_Ioo.2.le⟩
        ⟨hr.trans htv_Ioo.1, htv_Ioo.2.le⟩ ht.2
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht_pos _) hΨ_neg
  have hmono_right : StrictMonoOn E (Set.Icc t_v R) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t_v R)
      (hE_cont.mono (Icc_subset_Icc_left htv_Ioo.1.le)) fun t ht ↦ ?_
    rw [interior_Icc, mem_Ioo] at ht
    have ht_pos : 0 < t := (hr.trans htv_Ioo.1).trans ht.1
    rw [hE_deriv t ht_pos]
    have hΨ_pos : 0 < normalizedRaySlope hp f v t := by
      rw [← htv_zero]
      exact hΨ_mono ⟨hr.trans htv_Ioo.1, htv_Ioo.2.le⟩ ⟨ht_pos, ht.2.le⟩ ht.1
    exact mul_pos (Real.rpow_pos_of_pos ht_pos _) hΨ_pos
  have hstrict_min : ∀ t ∈ Set.Icc r R, t ≠ t_v → E t_v < E t := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti_left ⟨ht.1, hlt.le⟩ ⟨htv_Ioo.1.le, le_rfl⟩ hlt
    · exact hmono_right ⟨le_rfl, htv_Ioo.2.le⟩ ⟨hgt.le, ht.2⟩ hgt
  refine ⟨t_v, htv_Ioo, fun t ht ↦ ?_, fun t ht hmax ↦ by_contra fun hne ↦ ?_⟩
  · simp only [radialEnergy_neg, neg_le_neg_iff]
    rcases eq_or_ne t t_v with rfl | hne
    · exact le_rfl
    · exact (hstrict_min t ht hne).le
  · have hle :
        radialEnergy (-pLaplacePotential p hp) (pLaplaceNehariOp p q hp hq hpq f hf1) v t_v ≤
        radialEnergy (-pLaplacePotential p hp) (pLaplaceNehariOp p q hp hq hpq f hf1) v t :=
      hmax htv_Icc
    simp only [radialEnergy_neg, neg_le_neg_iff] at hle
    linarith [hstrict_min t ht hne]

/-- **Remark 5 (`\label{capete2}`)**: Under the reversed growth and radial monotonicity
conditions `HasNemytskiiH2Dual` and `HasNemytskiiH3Dual`, the nonvariational $p$-Laplace Dirichlet
problem `\eqref{pa}` admits a solution $u \in K$ with $r < \|u\|_{1,p} < R$ that minimizes the
radial energy functional $\mathcal{E}(u / \|u\|_{1,p})$ on $[r, R]$ and $(r, R)$. -/
theorem pLaplace_nehari_dual_min_existence (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf1 : HasNemytskiiH1 f) {r R : ℝ} (hf2 : HasNemytskiiH2Dual p hp f r R)
    (hf3 : HasNemytskiiH3Dual p f R) :
    ∃ u ∈ nehariMinManifold (pLaplaceCone p hp) (pLaplacePotential p hp)
        (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal),
      u ∈ pLaplaceCone p hp ∧
      r < ‖u‖ ∧ ‖u‖ < R ∧
      pLaplaceNehariOp p q hp hq hpq f hf1 u = u ∧
      (∀ v : W1p0UnitInterval p,
        ∫ t in Ioo (0 : ℝ) 1,
          |(u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t| ^ (p - 2) *
            (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t *
            (v : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t =
          ∫ t in Ioo (0 : ℝ) 1,
            f (contRepr p hp u (projIcc 0 1 zero_le_one t)) (u.1 t) *
              contRepr p hp v (projIcc 0 1 zero_le_one t)) ∧
      IsMinOn (radialEnergy (pLaplacePotential p hp) (pLaplaceNehariOp p q hp hq hpq f hf1)
        (‖u‖⁻¹ • u)) (Set.Icc r R) ‖u‖ ∧
      IsMinOn (radialEnergy (pLaplacePotential p hp) (pLaplaceNehariOp p q hp hq hpq f hf1)
        (‖u‖⁻¹ • u)) (Set.Ioo r R) ‖u‖ := by
  have hK := isNondegenerateCone_pLaplaceCone p hp
  have hTK := mapsTo_pLaplaceNehariOp_pLaplaceCone p q hp hq hpq hf1
  have hT_cont := (isCompletelyContinuousOn_pLaplaceNehariOp p q hp hq hpq hf1).continuousOn
  have hF_cont := continuousOn_pLaplacePotential hp
  have h1_min := hasUniqueRadialMin_pLaplaceNehariOp p q hp hq hpq hf1 hf2 hf3
  have h1_neg : HasUniqueRadialMax (pLaplaceCone p hp) (-pLaplacePotential p hp)
      (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal) :=
    hasUniqueRadialMax_neg_iff.mpr h1_min
  have hinf_min : 0 < sInf ((fun u ↦ ‖pLaplaceNehariOp p q hp hq hpq f hf1 u‖) ''
      nehariMinManifold (pLaplaceCone p hp) (pLaplacePotential p hp)
        (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal)) := by
    rw [← nehariManifold_neg, ← hasPositiveManifoldInf_iff,
      hasPositiveManifoldInf_iff_exists_pos_le hK]
    obtain ⟨r₀, _, hr₀_pos, _, _, _, hspec⟩ := h1_neg.exists_bounds
    refine ⟨r₀, hr₀_pos, fun u hu ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_nehariManifold_iff.mp hu
    have htv := (hspec v hv).1
    have hnorm : ‖radialMaxPoint (pLaplaceCone p hp) (-pLaplacePotential p hp)
        (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal) v • v‖ =
        radialMaxPoint (pLaplaceCone p hp) (-pLaplacePotential p hp)
          (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal) v := by
      rw [norm_smul, Real.norm_of_nonneg (hr₀_pos.trans htv).le,
        (mem_coneSphere_iff.mp hv).2, mul_one]
    have hpot_neg := potential_eq_zero_of_mem_nehariManifold hK hTK hT_cont hF_cont.neg h1_neg hu
    have hpot : pLaplacePotential p hp
        (pLaplaceNehariOp p q hp hq hpq f hf1
          (radialMaxPoint (pLaplaceCone p hp) (-pLaplacePotential p hp)
            (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal) v • v))
        (radialMaxPoint (pLaplaceCone p hp) (-pLaplacePotential p hp)
          (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal) v • v)
        (‖radialMaxPoint (pLaplaceCone p hp) (-pLaplacePotential p hp)
          (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal) v • v‖⁻¹ •
          (radialMaxPoint (pLaplaceCone p hp) (-pLaplacePotential p hp)
            (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal) v • v)) = 0 := by
      simpa using neg_eq_zero.mp hpot_neg
    have hu0 : radialMaxPoint (pLaplaceCone p hp) (-pLaplacePotential p hp)
        (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal) v • v ≠ 0 := by
      rw [← norm_ne_zero_iff, hnorm]
      exact (hr₀_pos.trans htv).ne'
    exact (hnorm.symm ▸ htv.le).trans
      (norm_le_pLaplaceNehariOp_of_potential_eq_zero hp hq hpq hf1 hu0 hpot)
  obtain ⟨u, hu, hfix, hmin_cl, hmin_op⟩ :=
    nehari_min_fixedPt_in_manifold_of_pointed hK (pLaplaceCone_pointed p hp) hTK
      (isCompletelyContinuousOn_pLaplaceNehariOp p q hp hq hpq hf1) hF_cont h1_min
      (hasNehariMinFixedPointConditions_iff.mpr
        (Or.inl ⟨hinf_min, hasRayZeroEqOne_pLaplacePotential p hp⟩))
  have hu_neg : u ∈ nehariManifold (pLaplaceCone p hp) (-pLaplacePotential p hp)
      (pLaplaceNehariOp p q hp hq hpq f hf1) r (R : EReal) := by
    rwa [nehariManifold_neg]
  obtain ⟨huK, _, _⟩ := (mem_nehariManifold_iff_norm hK h1_neg).mp hu_neg
  have hnorm_mem := norm_mem_openAnnularInterval_of_mem_nehariManifold h1_neg hu_neg
  rw [openAnnularInterval_coe] at hnorm_mem
  rw [annularInterval_coe] at hmin_cl
  rw [openAnnularInterval_coe] at hmin_op
  exact ⟨u, hu, huK, hnorm_mem.1, hnorm_mem.2, hfix,
    (pLaplaceNehariOp_eq_self_iff_forall_pairing p q hp hq hpq f hf1 huK).mp hfix,
    hmin_cl, hmin_op⟩

/-! ### 5. Example 1 (`f(x, y) = x^p (1 + 1 / (1 + |y|))`) -/

/-- Nonlinearity $f(x, y) = x^p \bigl(1 + \frac{1}{1 + |y|}\bigr)$ of Example 1 (lines
1348–1366). -/
def example1Kernel (p x y : ℝ) : ℝ :=
  x ^ p * (1 + 1 / (1 + |y|))

/-- Definitional unfolding of `example1Kernel`. -/
lemma example1Kernel_def (p x y : ℝ) :
    example1Kernel p x y = x ^ p * (1 + 1 / (1 + |y|)) := by
  rfl

/-- Evaluation of `example1Kernel`. -/
@[simp, grind =]
lemma example1Kernel_apply (p x y : ℝ) :
    example1Kernel p x y = x ^ p * (1 + 1 / (1 + |y|)) := by
  rfl

/-- Example 1 satisfies structural assumption `(H1)` for every $p > 1$. -/
theorem hasNemytskiiH1_example1Kernel {p : ℝ} (hp : 1 < p) :
    HasNemytskiiH1 (example1Kernel p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [hasNemytskiiH1_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hp_cont : ContinuousOn (fun z : ℝ × ℝ ↦ z.1 ^ p) (Set.Ici 0 ×ˢ Set.univ) :=
      continuous_fst.continuousOn.rpow_const fun _ _ ↦ Or.inr hp0.le
    have hy_cont : ContinuousOn (fun z : ℝ × ℝ ↦ 1 + 1 / (1 + |z.2|))
        (Set.Ici 0 ×ˢ Set.univ) :=
      continuousOn_const.add (continuousOn_const.div
        (continuousOn_const.add continuous_snd.abs.continuousOn)
        fun z _ ↦ by positivity)
    exact (hp_cont.mul hy_cont).congr fun _ _ ↦ rfl
  · intro x hx y
    rw [example1Kernel_apply]
    exact mul_nonneg (Real.rpow_nonneg hx p) (by positivity)
  · intro x hx y₁ hy₁ y₂ hy₂ hy12
    have hy₁_nn : 0 ≤ y₁ := mem_Ici.mp hy₁
    have hy₂_nn : 0 ≤ y₂ := mem_Ici.mp hy₂
    rw [example1Kernel_apply, example1Kernel_apply]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) (Real.rpow_nonneg hx p)
    rw [abs_of_nonneg hy₁_nn, abs_of_nonneg hy₂_nn]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · intro y x₁ hx₁ x₂ _ hx12
    dsimp only
    rw [example1Kernel_apply, example1Kernel_apply]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mem_Ici.mp hx₁) hx12 hp0.le)
      (by positivity)
  · intro x _ y
    simp

/-- Exact evaluation $f_0(x) = f(x, 0) = 2x^p$ for Example 1. -/
theorem example1Kernel_f0 (p x : ℝ) :
    example1Kernel p x 0 = 2 * x ^ p := by
  simp
  ring

/-- Exact asymptotic limit $f_\infty(x) = \lim_{y \to \infty} f(x, y) = x^p$ for Example 1. -/
theorem tendsto_example1Kernel_atTop (p x : ℝ) :
    Tendsto (example1Kernel p x) atTop (𝓝 (x ^ p)) := by
  have habs : Tendsto (fun y : ℝ ↦ 1 + |y|) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_abs_atTop_atTop
  have hdiv : Tendsto (fun y : ℝ ↦ 1 / (1 + |y|)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop habs
  have hsum : Tendsto (fun y : ℝ ↦ 1 + 1 / (1 + |y|)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiv
  have hmul : Tendsto (fun y : ℝ ↦ x ^ p * (1 + 1 / (1 + |y|))) atTop (𝓝 (x ^ p * 1)) :=
    tendsto_const_nhds.mul hsum
  rw [mul_one] at hmul
  exact hmul.congr fun y ↦ (example1Kernel_apply p x y).symm

/-- Erratum witness for Example 1 (line 1353 of `arXiv:2512.05055v2`): the source writes
$f_0(x) = |x|^p$ and $f_\infty(x) = 2|x|^p$, whereas for $p = 2, x = 1$ we have $f_0(1) = 2 \ne 1$
and $\lim_{y \to \infty} f(1, y) = 1 \ne 2$. -/
theorem not_example1_f0_eq_paper :
    example1Kernel 2 1 0 ≠ |(1 : ℝ)| ^ (2 : ℝ) ∧
      ¬ Tendsto (example1Kernel 2 1) atTop (𝓝 (2 * |(1 : ℝ)| ^ (2 : ℝ))) := by
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have h1 : Tendsto (example1Kernel 2 1) atTop (𝓝 1) := by
    simpa using tendsto_example1Kernel_atTop 2 1
  have heq := tendsto_nhds_unique h h1
  norm_num at heq

/-- Example 1 satisfies `(H3)` for every $p, R \in \mathbb{R}$. -/
theorem hasNemytskiiH3_example1Kernel {p : ℝ} (R : ℝ) :
    HasNemytskiiH3 p (example1Kernel p) R := by
  rw [hasNemytskiiH3_iff]
  intro x hx y t₁ ht₁ t₂ ht₂ ht12
  have hx_pos : 0 < x := mem_Ioi.mp hx
  have ht₁_pos : 0 < t₁ := ht₁.1
  have ht₂_pos : 0 < t₂ := ht₂.1
  have hterm : ∀ t > (0 : ℝ),
      example1Kernel p (t * x) (t * y) / t ^ (p - 1) =
        x ^ p * (t * (1 + 1 / (1 + t * |y|))) := fun t ht ↦ by
    rw [example1Kernel_apply, Real.mul_rpow ht.le hx_pos.le, abs_mul, abs_of_pos ht]
    have hpow : t ^ p / t ^ (p - 1) = t := by
      rw [← Real.rpow_sub ht]
      ring_nf
      exact Real.rpow_one t
    calc t ^ p * x ^ p * (1 + 1 / (1 + t * |y|)) / t ^ (p - 1)
        = (t ^ p / t ^ (p - 1)) * (x ^ p * (1 + 1 / (1 + t * |y|))) := by ring
      _ = x ^ p * (t * (1 + 1 / (1 + t * |y|))) := by rw [hpow]; ring
  dsimp only
  rw [hterm t₁ ht₁_pos, hterm t₂ ht₂_pos]
  refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos hx_pos p)
  have hd₁ : 0 < 1 + t₁ * |y| := by positivity
  have hd₂ : 0 < 1 + t₂ * |y| := by positivity
  have hfrac : t₁ / (1 + t₁ * |y|) < t₂ / (1 + t₂ * |y|) := by
    rw [div_lt_div_iff₀ hd₁ hd₂]
    nlinarith [abs_nonneg y]
  linarith [show t₁ * (1 + 1 / (1 + t₁ * |y|)) = t₁ + t₁ / (1 + t₁ * |y|) by ring,
    show t₂ * (1 + 1 / (1 + t₂ * |y|)) = t₂ + t₂ / (1 + t₂ * |y|) by ring]

/-- Existence of radii $0 < r < R$ satisfying `(H2)` for Example 1 (`\eqref{conditie r}`). -/
theorem exists_bounds_hasNemytskiiH2_example1Kernel (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) :
    ∃ r R : ℝ, HasNemytskiiH2 p hp (example1Kernel p) r R := by
  have hcp := sobolevConst1D_pos p hp
  let β : ℝ := 1 / 4
  have hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hφβ : 0 < harnackWeight p β := harnackWeight_pos hp hβ.1 hβ.2.le
  have hΦ : 0 < ∫ s in β..(1 / 2 : ℝ), harnackWeight p s := integral_harnackWeight_pos hp hβ
  let r : ℝ := min (1 / 2) (1 / (4 * sobolevConst1D p hp))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_lt_one : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_bound : 2 * r * sobolevConst1D p hp < 1 := by
    have h1 : r ≤ 1 / (4 * sobolevConst1D p hp) := min_le_right _ _
    have h2 : 4 * sobolevConst1D p hp * r ≤ 1 := (le_div_iff₀' (by positivity)).mp h1
    linarith
  let C : ℝ := 2 * (∫ s in β..(1 / 2 : ℝ), harnackWeight p s) * harnackWeight p β ^ p
  have hC_pos : 0 < C := by positivity
  let R : ℝ := max 2 (2 / C)
  have hR_ge_two : 2 ≤ R := le_max_left _ _
  have hrR : r < R := hr_lt_one.trans_le (by linarith)
  have hR_pos : 0 < R := hr_pos.trans hrR
  have hR_bound : 1 < R * C := by
    have h1 : 2 / C ≤ R := le_max_right _ _
    have h2 : 2 ≤ R * C := (div_le_iff₀ hC_pos).mp h1
    linarith
  refine ⟨r, R, (hasNemytskiiH2_iff p).mpr ⟨hr_pos, hrR, fun x ↦ x ^ p, β, hβ,
    fun x _ ↦ tendsto_example1Kernel_atTop p x, ?_, ?_⟩⟩
  · rw [example1Kernel_f0, lt_div_iff₀ hcp]
    have hrp : r ^ p = r ^ (p - 1) * r := by
      rw [← Real.rpow_add_one hr_pos.ne']; ring_nf
    rw [hrp]
    have hrp1 : 0 < r ^ (p - 1) := Real.rpow_pos_of_pos hr_pos _
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    have hRp : R ^ p = R ^ (p - 1) * R := by
      rw [← Real.rpow_add_one hR_pos.ne']; ring_nf
    dsimp only
    rw [Real.mul_rpow hR_pos.le hφβ.le, hRp]
    have hRp1 : 0 < R ^ (p - 1) := Real.rpow_pos_of_pos hR_pos _
    dsimp [C] at hR_bound
    nlinarith

/-- Complete existence and localization of a nontrivial nonnegative weak solution $u \in K$ for
Example 1 (lines 1348–1366). -/
theorem exists_example1_pLaplace_nehari_sol (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    ∃ u : W1p0UnitInterval p,
      u ∈ pLaplaceCone p hp ∧
      u ≠ 0 ∧
      pLaplaceNehariOp p q hp hq hpq (example1Kernel p) (hasNemytskiiH1_example1Kernel hp) u = u ∧
      ∀ v : W1p0UnitInterval p,
        ∫ t in Ioo (0 : ℝ) 1,
          |(u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t| ^ (p - 2) *
            (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t *
            (v : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t =
          ∫ t in Ioo (0 : ℝ) 1,
            example1Kernel p (contRepr p hp u (projIcc 0 1 zero_le_one t)) (u.1 t) *
              contRepr p hp v (projIcc 0 1 zero_le_one t) := by
  obtain ⟨r, R, hf2⟩ := exists_bounds_hasNemytskiiH2_example1Kernel p hp
  obtain ⟨u, _, huK, hr_lt, _, hfix, hweak, _, _⟩ :=
    pLaplace_nehari_existence p q hp hq hpq (hasNemytskiiH1_example1Kernel hp) hf2
      (hasNemytskiiH3_example1Kernel R)
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hr_lt
    linarith [hf2.1]
  exact ⟨u, huK, hu0, hfix, hweak⟩

end Papers.arxiv_2512_05055

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Herrera, U. A. Rozikov, M. V. Velasco,
   "Ising Models with Hidden Markov Structure: Applications to Probabilistic Inference in
   Machine Learning", arXiv:2504.13927 (v2), https://arxiv.org/abs/2504.13927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13927.AsymmetricChannels

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariant Planes and Fixed-Point Bifurcation for Uniform Emission Channels ($a = b = c = 1$)

This module formalizes Subsection 4.1 of F. Herrera, U. A. Rozikov, and M. V. Velasco, *Ising
Models with Hidden Markov Structure: Applications to Probabilistic Inference in Machine Learning*
(`arXiv:2504.13927v2`):

1. **Three-dimensional recursion operator and invariant planes (`tiRecursionOp`, `invariantPlane1`,
   `invariantPlane2`, `invariantPlane3`, `mapsTo_invariantPlane1`, `mapsTo_invariantPlane2`,
   `mapsTo_invariantPlane3`)**: the nonlinear recursion map $F : \mathbb{R}_+^3 \to \mathbb{R}_+^3$
   for $a = b = c = 1$ and invariance of the three two-dimensional subspaces
   $I_1 = \{u = 1, v = w\}$, $I_2 = \{u = w, v = 1\}$, and $I_3 = \{u = v, w = 1\}$ (Lemma 1).
2. **One-dimensional bifurcation analysis (`oneDimRecursionMap`,
   `oneDimRecursionMap_unique_sol_of_le`, `oneDimRecursionMap_three_sols_of_gt`)**: exact
   classification of positive fixed points of $x = \left(\frac{1 + \gamma x}{\gamma + x}\right)^k$
   for $k \ge 2$ at the critical threshold $\gamma_c = \frac{k + 1}{k - 1}$, proving uniqueness of
   $x = 1$ for $0 < \gamma \le \gamma_c$ and existence of exactly three positive fixed points
   $0 < z_* < 1 < z^*$ for $\gamma > \gamma_c$ (Lemma 2).
3. **Closed-form $k = 2$ branches and fixed-point regimes (`k2BranchMinus`, `k2BranchPlus`,
   `fixedPoints_invariantPlane1`, `fixedPoints_invariantPlane2`, `fixedPoints_invariantPlane3`,
   `exists_tiFixedPoint_regimes`)**: explicit radical formulas for $k = 2, \theta > 3$ and the
   multiplicity of positive fixed points in $I_1 \cup I_2 \cup I_3$ across the parameter regimes
   $\theta \in (\frac{k-1}{k+1}, \frac{k+1}{k-1})$ and
   $\theta \in (0, \frac{k-1}{k+1}) \cup (\frac{k+1}{k-1}, \infty)$ (Results 1–3 and Theorem 2).

## Main declarations

* `Papers.arxiv_2504_13927.tiRecursionOp`, `Papers.arxiv_2504_13927.invariantPlane1`,
  `Papers.arxiv_2504_13927.invariantPlane2`, `Papers.arxiv_2504_13927.invariantPlane3`,
  `Papers.arxiv_2504_13927.mapsTo_invariantPlane1`,
  `Papers.arxiv_2504_13927.mapsTo_invariantPlane2`,
  `Papers.arxiv_2504_13927.mapsTo_invariantPlane3`.
* `Papers.arxiv_2504_13927.oneDimRecursionMap`,
  `Papers.arxiv_2504_13927.oneDimRecursionMap_unique_sol_of_le`,
  `Papers.arxiv_2504_13927.oneDimRecursionMap_three_sols_of_gt`.
* `Papers.arxiv_2504_13927.k2BranchMinus`, `Papers.arxiv_2504_13927.k2BranchPlus`,
  `Papers.arxiv_2504_13927.k2BranchMinus_fixedPoint`,
  `Papers.arxiv_2504_13927.k2BranchPlus_fixedPoint`,
  `Papers.arxiv_2504_13927.fixedPoints_invariantPlane1`,
  `Papers.arxiv_2504_13927.fixedPoints_invariantPlane2`,
  `Papers.arxiv_2504_13927.fixedPoints_invariantPlane3`,
  `Papers.arxiv_2504_13927.exists_tiFixedPoint_regimes`.

## Source correspondence

Compiled source `HRV-GibbsML-revised.tex` (`arXiv:2504.13927v2`,
Subsection 4.1):
* `\label{F}` and Lemma 1 (line 372): `tiRecursionOp`, `invariantPlane1`, `invariantPlane2`,
  `invariantPlane3`, `mapsTo_invariantPlane1`, `mapsTo_invariantPlane2`,
  `mapsTo_invariantPlane3`.
* `\label{kap}` and Lemma 2 (`\label{m0}`, line 380): `oneDimRecursionMap`,
  `oneDimRecursionMap_unique_sol_of_le`, `oneDimRecursionMap_three_sols_of_gt`.
* `\label{I1}`, Result 1 (line 415), `\label{k23}` (line 418), Result 2 (line 430), Result 3
  (line 437), and Theorem 2 (line 440): `k2BranchMinus`,
  `k2BranchPlus`, `fixedPoints_invariantPlane1`, `fixedPoints_invariantPlane2`,
  `fixedPoints_invariantPlane3`, `exists_tiFixedPoint_regimes`.

## Formalization Notes

In Theorem 2 (line 440), the paper writes closed endpoints
$\theta \in (0, \frac{k-1}{k+1}] \cup [\frac{k+1}{k-1}, +\infty)$ for the three-measure regime;
as shown by Results 1–2 and `fixedPoints_invariantPlane1` / `fixedPoints_invariantPlane2`, at
the boundary points $\theta = \frac{k-1}{k+1}$ and $\theta = \frac{k+1}{k-1}$ the union
$I_1 \cup I_2 \cup I_3$ contains only the single fixed point $(1, 1, 1)$, so three distinct
fixed points occur on the open union $(0, \frac{k-1}{k+1}) \cup (\frac{k+1}{k-1}, +\infty)$.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13927

section InvariantPlanes

/-- Positive orthant $\mathbb{R}_+^3 = \{(u, v, w) \in \mathbb{R}^3 \mid u > 0, v > 0, w > 0\}$. -/
def posOrthant3 : Set (ℝ × ℝ × ℝ) :=
  {t | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2}

/-- Three-dimensional tree recursion operator $F : \mathbb{R}_+^3 \to \mathbb{R}_+^3$
for uniform emission channels ($a = b = c = 1$). -/
noncomputable def tiRecursionOp (k : ℕ) (θ : ℝ) (t : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (((θ + t.1 + t.2.1 + θ⁻¹ * t.2.2) / tiDenom θ t.1 t.2.1 t.2.2) ^ k,
    ((θ⁻¹ + t.1 + t.2.1 + θ * t.2.2) / tiDenom θ t.1 t.2.1 t.2.2) ^ k,
    ((1 + θ⁻¹ * t.1 + θ * t.2.1 + t.2.2) / tiDenom θ t.1 t.2.1 t.2.2) ^ k)

/-- Fixed points of `tiRecursionOp k θ` in `posOrthant3` coincide with positive solutions of
`IsTIFixedPoint k θ 1 1 1`. -/
theorem tiRecursionOp_eq_self_iff {k : ℕ} {θ : ℝ} {t : ℝ × ℝ × ℝ} :
    tiRecursionOp k θ t = t ↔ IsTIFixedPoint k θ 1 1 1 t.1 t.2.1 t.2.2 := by
  rw [isTIFixedPoint_def]
  simp only [tiRecursionOp, one_mul]
  exact ⟨fun h ↦ ⟨(congrArg Prod.fst h).symm, (congrArg (fun p ↦ p.2.1) h).symm,
      (congrArg (fun p ↦ p.2.2) h).symm⟩,
    fun ⟨h1, h2, h3⟩ ↦ Prod.ext h1.symm (Prod.ext h2.symm h3.symm)⟩

/-- `tiRecursionOp k θ` maps `posOrthant3` into `posOrthant3` whenever $\theta > 0$. -/
theorem mapsTo_posOrthant3 {k : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    Set.MapsTo (tiRecursionOp k θ) posOrthant3 posOrthant3 := by
  rintro ⟨u, v, w⟩ ⟨hu, hv, hw⟩
  have hD : 0 < tiDenom θ u v w := tiDenom_pos hθ hu hv hw
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [tiRecursionOp] <;> positivity

/-- First invariant set $I_1 = \{(u, v, w) \in \mathbb{R}_+^3 \mid u = 1,\, v = w\}$. -/
def invariantPlane1 : Set (ℝ × ℝ × ℝ) :=
  {t ∈ posOrthant3 | t.1 = 1 ∧ t.2.1 = t.2.2}

/-- Second invariant set $I_2 = \{(u, v, w) \in \mathbb{R}_+^3 \mid u = w,\, v = 1\}$. -/
def invariantPlane2 : Set (ℝ × ℝ × ℝ) :=
  {t ∈ posOrthant3 | t.1 = t.2.2 ∧ t.2.1 = 1}

/-- Third invariant set $I_3 = \{(u, v, w) \in \mathbb{R}_+^3 \mid u = v,\, w = 1\}$. -/
def invariantPlane3 : Set (ℝ × ℝ × ℝ) :=
  {t ∈ posOrthant3 | t.1 = t.2.1 ∧ t.2.2 = 1}

/-- **Lemma 1 (`I_1`)**: $F(I_1) \subseteq I_1$ and $F(1, v, v) =
\bigl(1, (\frac{1 + \theta v}{\theta + v})^k, (\frac{1 + \theta v}{\theta + v})^k\bigr)$. -/
theorem tiRecursionOp_on_invariantPlane1 (k : ℕ) {θ v : ℝ} (hθ : 0 < θ) (hv : 0 < v) :
    tiRecursionOp k θ (1, v, v) =
      (1, ((1 + θ * v) / (θ + v)) ^ k, ((1 + θ * v) / (θ + v)) ^ k) := by
  have hD : 0 < tiDenom θ 1 v v := tiDenom_pos hθ zero_lt_one hv hv
  have h1 : (θ + 1 + v + θ⁻¹ * v) / tiDenom θ 1 v v = 1 := by
    rw [div_eq_one_iff_eq hD.ne', tiDenom_def]
    ring
  have h2 : (θ⁻¹ + 1 + v + θ * v) / tiDenom θ 1 v v = (1 + θ * v) / (θ + v) := by
    have hden2 : 0 < θ + v := by positivity
    rw [tiDenom_def]
    field_simp [hD.ne', hden2.ne', hθ.ne']
    ring
  have h3 : (1 + θ⁻¹ * 1 + θ * v + v) / tiDenom θ 1 v v = (1 + θ * v) / (θ + v) := by
    rw [← h2]
    congr 1
    ring
  simp only [tiRecursionOp, h1, one_pow, h2, h3]

/-- **Lemma 1 (`I_1`)**: $F(I_1) \subseteq I_1$ for all $k \in \mathbb{N}$ and $\theta > 0$. -/
theorem mapsTo_invariantPlane1 {k : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    Set.MapsTo (tiRecursionOp k θ) invariantPlane1 invariantPlane1 := by
  rintro ⟨u, v, w⟩ ⟨hpos, hu1, hvw⟩
  dsimp only at hu1 hvw
  subst hu1
  subst hvw
  refine ⟨mapsTo_posOrthant3 hθ hpos, ?_, ?_⟩
  · rw [tiRecursionOp_on_invariantPlane1 k hθ hpos.2.1]
  · rw [tiRecursionOp_on_invariantPlane1 k hθ hpos.2.1]

/-- **Lemma 1 (`I_2`)**: $F(I_2) \subseteq I_2$ and
$F(u, 1, u) = \bigl((\frac{1 + \theta^{-1} u}{\theta^{-1} + u})^k, 1,
(\frac{1 + \theta^{-1} u}{\theta^{-1} + u})^k\bigr)$. -/
theorem tiRecursionOp_on_invariantPlane2 (k : ℕ) {θ u : ℝ} (hθ : 0 < θ) (hu : 0 < u) :
    tiRecursionOp k θ (u, 1, u) =
      (((1 + θ⁻¹ * u) / (θ⁻¹ + u)) ^ k, 1, ((1 + θ⁻¹ * u) / (θ⁻¹ + u)) ^ k) := by
  have hD : 0 < tiDenom θ u 1 u := tiDenom_pos hθ hu zero_lt_one hu
  have h2 : (θ⁻¹ + u + 1 + θ * u) / tiDenom θ u 1 u = 1 := by
    rw [div_eq_one_iff_eq hD.ne', tiDenom_def]
    ring
  have h1 : (θ + u + 1 + θ⁻¹ * u) / tiDenom θ u 1 u = (1 + θ⁻¹ * u) / (θ⁻¹ + u) := by
    have hden2 : 0 < θ⁻¹ + u := by positivity
    rw [tiDenom_def]
    field_simp [hD.ne', hden2.ne', hθ.ne']
    ring
  have h3 : (1 + θ⁻¹ * u + θ * 1 + u) / tiDenom θ u 1 u = (1 + θ⁻¹ * u) / (θ⁻¹ + u) := by
    rw [← h1]
    congr 1
    ring
  simp only [tiRecursionOp, h1, h2, one_pow, h3]

/-- **Lemma 1 (`I_2`)**: $F(I_2) \subseteq I_2$ for all $k \in \mathbb{N}$ and $\theta > 0$. -/
theorem mapsTo_invariantPlane2 {k : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    Set.MapsTo (tiRecursionOp k θ) invariantPlane2 invariantPlane2 := by
  rintro ⟨u, v, w⟩ ⟨hpos, huw, hv1⟩
  dsimp only at huw hv1
  subst huw
  subst hv1
  refine ⟨mapsTo_posOrthant3 hθ hpos, ?_, ?_⟩
  · rw [tiRecursionOp_on_invariantPlane2 k hθ hpos.1]
  · rw [tiRecursionOp_on_invariantPlane2 k hθ hpos.1]

/-- **Lemma 1 (`I_3`)**: $F(I_3) \subseteq I_3$ and $F(u, u, 1) =
\bigl((\frac{1 + \Theta u}{\Theta + u})^k, (\frac{1 + \Theta u}{\Theta + u})^k, 1\bigr)$ with
$\Theta = \frac{2}{\theta + \theta^{-1}}$. -/
theorem tiRecursionOp_on_invariantPlane3 (k : ℕ) {θ u : ℝ} (hθ : 0 < θ) (hu : 0 < u) :
    tiRecursionOp k θ (u, u, 1) =
      (((1 + thetaSymm θ * u) / (thetaSymm θ + u)) ^ k,
        ((1 + thetaSymm θ * u) / (thetaSymm θ + u)) ^ k, 1) := by
  have hD : 0 < tiDenom θ u u 1 := tiDenom_pos hθ hu hu zero_lt_one
  have hsum_pos : 0 < θ + θ⁻¹ := by positivity
  have hΘ_pos : 0 < thetaSymm θ := thetaSymm_pos hθ
  have hden2 : 0 < thetaSymm θ + u := by positivity
  have h3 : (1 + θ⁻¹ * u + θ * u + 1) / tiDenom θ u u 1 = 1 := by
    rw [div_eq_one_iff_eq hD.ne', tiDenom_def]
    ring
  have h1 :
      (θ + u + u + θ⁻¹ * 1) / tiDenom θ u u 1 =
        (1 + thetaSymm θ * u) / (thetaSymm θ + u) := by
    rw [div_eq_div_iff hD.ne' hden2.ne', tiDenom_def, thetaSymm_def]
    have hth : (θ + θ⁻¹) * (2 / (θ + θ⁻¹)) = 2 := mul_div_cancel₀ 2 hsum_pos.ne'
    have hmul :
        (θ + θ⁻¹) * ((θ + u + u + θ⁻¹ * 1) * (2 / (θ + θ⁻¹) + u)) =
          (θ + θ⁻¹) * ((1 + 2 / (θ + θ⁻¹) * u) * (1 + θ * u + θ⁻¹ * u + 1)) := by
      calc
        (θ + θ⁻¹) * ((θ + u + u + θ⁻¹ * 1) * (2 / (θ + θ⁻¹) + u))
          = (θ + u + u + θ⁻¹ * 1) * ((θ + θ⁻¹) * (2 / (θ + θ⁻¹)) + (θ + θ⁻¹) * u) := by ring
        _ = (θ + u + u + θ⁻¹ * 1) * (2 + (θ + θ⁻¹) * u) := by rw [hth]
        _ = ((θ + θ⁻¹) + 2 * u) * (1 + θ * u + θ⁻¹ * u + 1) := by ring
        _ = ((θ + θ⁻¹) + ((θ + θ⁻¹) * (2 / (θ + θ⁻¹))) * u) *
              (1 + θ * u + θ⁻¹ * u + 1) := by rw [hth]
        _ = (θ + θ⁻¹) * ((1 + 2 / (θ + θ⁻¹) * u) * (1 + θ * u + θ⁻¹ * u + 1)) := by ring
    exact mul_left_cancel₀ hsum_pos.ne' hmul
  have h2 :
      (θ⁻¹ + u + u + θ * 1) / tiDenom θ u u 1 =
        (1 + thetaSymm θ * u) / (thetaSymm θ + u) := by
    rw [← h1]
    congr 1
    ring
  simp only [tiRecursionOp, h1, h2, h3, one_pow]

/-- **Lemma 1 (`I_3`)**: $F(I_3) \subseteq I_3$ for all $k \in \mathbb{N}$ and $\theta > 0$. -/
theorem mapsTo_invariantPlane3 {k : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    Set.MapsTo (tiRecursionOp k θ) invariantPlane3 invariantPlane3 := by
  rintro ⟨u, v, w⟩ ⟨hpos, huv, hw1⟩
  dsimp only at huv hw1
  subst huv
  subst hw1
  refine ⟨mapsTo_posOrthant3 hθ hpos, ?_, ?_⟩
  · rw [tiRecursionOp_on_invariantPlane3 k hθ hpos.1]
  · rw [tiRecursionOp_on_invariantPlane3 k hθ hpos.1]

end InvariantPlanes

section OneDimBifurcation

/-- One-dimensional recursion map $f(x, \gamma) = \left(\frac{1 + \gamma x}{\gamma +
x}\right)^k$. -/
noncomputable def oneDimRecursionMap (k : ℕ) (γ x : ℝ) : ℝ :=
  ((1 + γ * x) / (γ + x)) ^ k

/-- Definitional unfolding of `oneDimRecursionMap`. -/
theorem oneDimRecursionMap_def (k : ℕ) (γ x : ℝ) :
    oneDimRecursionMap k γ x = ((1 + γ * x) / (γ + x)) ^ k :=
  rfl

/-- $x = 1$ is always a fixed point of `oneDimRecursionMap k γ`. -/
@[simp]
theorem oneDimRecursionMap_one (k : ℕ) {γ : ℝ} (hγ : γ ≠ -1) :
    oneDimRecursionMap k γ 1 = 1 := by
  unfold oneDimRecursionMap
  have hden : γ + 1 ≠ 0 := by
    intro h
    exact hγ (eq_neg_of_add_eq_zero_left h)
  rw [mul_one, add_comm 1 γ, div_self hden, one_pow]

/-- Inversion symmetry $f(x^{-1}, \gamma) = f(x, \gamma)^{-1}$ for $x > 0, \gamma > 0$. -/
theorem oneDimRecursionMap_inv (k : ℕ) {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    oneDimRecursionMap k γ x⁻¹ = (oneDimRecursionMap k γ x)⁻¹ := by
  unfold oneDimRecursionMap
  rw [← inv_pow]
  congr 1
  have h1 : 0 < γ + x := by positivity
  have h2 : 0 < 1 + γ * x := by positivity
  have h3 : 0 < γ + x⁻¹ := by positivity
  rw [inv_div]
  field_simp [h1.ne', h2.ne', h3.ne', hx.ne']
  ring

private noncomputable def logRecursionDiff (k : ℕ) (γ t : ℝ) : ℝ :=
  (k : ℝ) * Real.log ((1 + γ * Real.exp t) / (γ + Real.exp t)) - t

private lemma logRecursionDiff_zero (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    logRecursionDiff k γ 0 = 0 := by
  unfold logRecursionDiff
  have hden : γ + 1 ≠ 0 := by linarith
  rw [Real.exp_zero, mul_one, add_comm 1 γ, div_self hden, Real.log_one, mul_zero, sub_zero]

private lemma logRecursionDiff_neg (k : ℕ) {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    logRecursionDiff k γ (-t) = -logRecursionDiff k γ t := by
  unfold logRecursionDiff
  have hexp : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  have hpos1 : 0 < 1 + γ * Real.exp t := by positivity
  have hpos2 : 0 < γ + Real.exp t := by positivity
  have hpos3 : 0 < γ + (Real.exp t)⁻¹ := by positivity
  have hinv :
      (1 + γ * Real.exp (-t)) / (γ + Real.exp (-t)) =
        ((1 + γ * Real.exp t) / (γ + Real.exp t))⁻¹ := by
    rw [hexp, inv_div]
    field_simp [hpos1.ne', hpos2.ne', hpos3.ne', (Real.exp_pos t).ne']
    ring
  rw [hinv, Real.log_inv]
  ring

private noncomputable def logRecursionDeriv (k : ℕ) (γ t : ℝ) : ℝ :=
  (k : ℝ) * ((γ ^ 2 - 1) * Real.exp t / ((1 + γ * Real.exp t) * (γ + Real.exp t))) - 1

private lemma hasDerivAt_logRecursionDiff (k : ℕ) {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    HasDerivAt (logRecursionDiff k γ) (logRecursionDeriv k γ t) t := by
  have hA_pos : 0 < 1 + γ * Real.exp t := by positivity
  have hB_pos : 0 < γ + Real.exp t := by positivity
  have hA : HasDerivAt (fun s ↦ 1 + γ * Real.exp s) (γ * Real.exp t) t := by
    simpa using ((Real.hasDerivAt_exp t).const_mul γ).const_add 1
  have hB : HasDerivAt (fun s ↦ γ + Real.exp s) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add γ
  have hdiv :
      HasDerivAt (fun s ↦ (1 + γ * Real.exp s) / (γ + Real.exp s))
        (((γ * Real.exp t) * (γ + Real.exp t) - (1 + γ * Real.exp t) * Real.exp t) /
          (γ + Real.exp t) ^ 2) t :=
    hA.div hB hB_pos.ne'
  have hlog :
      HasDerivAt (fun s ↦ Real.log ((1 + γ * Real.exp s) / (γ + Real.exp s)))
        ((((γ * Real.exp t) * (γ + Real.exp t) - (1 + γ * Real.exp t) * Real.exp t) /
            (γ + Real.exp t) ^ 2) /
          ((1 + γ * Real.exp t) / (γ + Real.exp t))) t :=
    hdiv.log (div_pos hA_pos hB_pos).ne'
  have hfull :
      HasDerivAt (logRecursionDiff k γ)
        ((k : ℝ) * ((((γ * Real.exp t) * (γ + Real.exp t) - (1 + γ * Real.exp t) * Real.exp t) /
            (γ + Real.exp t) ^ 2) /
          ((1 + γ * Real.exp t) / (γ + Real.exp t))) - 1) t :=
    (hlog.const_mul (k : ℝ)).sub (hasDerivAt_id t)
  convert hfull using 1
  unfold logRecursionDeriv
  field_simp [hA_pos.ne', hB_pos.ne']
  ring

private lemma logRecursionDeriv_zero (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    logRecursionDeriv k γ 0 = (k : ℝ) * ((γ - 1) / (γ + 1)) - 1 := by
  simp only [logRecursionDeriv, Real.exp_zero, mul_one]
  have hden : γ + 1 ≠ 0 := by linarith
  have hfac : γ ^ 2 - 1 = (γ - 1) * (γ + 1) := by ring
  rw [hfac]
  field_simp [hden]
  ring

private lemma strictAntiOn_logRecursionDeriv (k : ℕ) (hk : 1 ≤ k) {γ : ℝ} (hγ : 1 < γ) :
    StrictAntiOn (logRecursionDeriv k γ) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hγ2 : 0 < γ ^ 2 - 1 := by nlinarith
  have hA₁ : 0 < 1 + γ * Real.exp t₁ := by positivity
  have hB₁ : 0 < γ + Real.exp t₁ := by positivity
  have hA₂ : 0 < 1 + γ * Real.exp t₂ := by positivity
  have hB₂ : 0 < γ + Real.exp t₂ := by positivity
  unfold logRecursionDeriv
  have hfrac_lt :
      (γ ^ 2 - 1) * Real.exp t₂ / ((1 + γ * Real.exp t₂) * (γ + Real.exp t₂)) <
        (γ ^ 2 - 1) * Real.exp t₁ / ((1 + γ * Real.exp t₁) * (γ + Real.exp t₁)) := by
    rw [div_lt_div_iff₀ (mul_pos hA₂ hB₂) (mul_pos hA₁ hB₁)]
    have hdiff :
        (γ ^ 2 - 1) * Real.exp t₁ * ((1 + γ * Real.exp t₂) * (γ + Real.exp t₂)) -
          (γ ^ 2 - 1) * Real.exp t₂ * ((1 + γ * Real.exp t₁) * (γ + Real.exp t₁)) =
          (γ ^ 2 - 1) * γ * (Real.exp t₂ - Real.exp t₁) *
            (Real.exp t₁ * Real.exp t₂ - 1) := by ring
    have hexp_lt : Real.exp t₁ < Real.exp t₂ := Real.exp_lt_exp.mpr hlt
    have hsum_pos : 0 < t₁ + t₂ := by linarith [show 0 ≤ t₁ from ht₁]
    have hprod_gt : 1 < Real.exp t₁ * Real.exp t₂ := by
      rw [← Real.exp_add]
      exact Real.one_lt_exp_iff.mpr hsum_pos
    have hpos :
        0 < (γ ^ 2 - 1) * γ * (Real.exp t₂ - Real.exp t₁) *
          (Real.exp t₁ * Real.exp t₂ - 1) := by
      refine mul_pos (mul_pos (mul_pos hγ2 (by linarith)) (sub_pos.mpr hexp_lt))
        (sub_pos.mpr hprod_gt)
    linarith
  nlinarith

private lemma oneDimRecursionMap_eq_iff_logRecursionDiff_eq_zero (k : ℕ)
    {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    oneDimRecursionMap k γ x = x ↔ logRecursionDiff k γ (Real.log x) = 0 := by
  have hrat_pos : 0 < (1 + γ * x) / (γ + x) := by positivity
  have hpow_pos : 0 < ((1 + γ * x) / (γ + x)) ^ k := pow_pos hrat_pos k
  unfold oneDimRecursionMap logRecursionDiff
  rw [Real.exp_log hx, ← Real.log_pow]
  constructor
  · intro h
    rw [h, sub_self]
  · intro h
    exact Real.log_injOn_pos hpow_pos hx (sub_eq_zero.mp h)

/-- **Lemma 2 (`\label{m0}`, uniqueness regime)**: For $k \ge 2$ and
$0 < \gamma \le \frac{k + 1}{k - 1}$, $x = 1$ is the unique positive fixed point of
$x = \left(\frac{1 + \gamma x}{\gamma + x}\right)^k$. -/
theorem oneDimRecursionMap_unique_sol_of_le {k : ℕ} (hk : 2 ≤ k) {γ x : ℝ}
    (hγ : 0 < γ) (hγ_le : γ ≤ ((k : ℝ) + 1) / ((k : ℝ) - 1)) (hx : 0 < x) :
    oneDimRecursionMap k γ x = x ↔ x = 1 := by
  refine ⟨fun hfix ↦ ?_, fun hx1 ↦ by rw [hx1, oneDimRecursionMap_one k (by linarith)]⟩
  rcases lt_trichotomy γ 1 with hγ_lt | rfl | hγ_gt
  · rcases lt_trichotomy x 1 with hx_lt | rfl | hx_gt
    · exfalso
      have hden₁ : 0 < γ + x := by positivity
      have hrat_gt : 1 < (1 + γ * x) / (γ + x) := by
        rw [one_lt_div hden₁]
        nlinarith
      have hpow_gt : 1 < oneDimRecursionMap k γ x :=
        one_lt_pow₀ hrat_gt (by omega)
      linarith
    · rfl
    · exfalso
      have hden₁ : 0 < γ + x := by positivity
      have hrat_lt : (1 + γ * x) / (γ + x) < 1 := by
        rw [div_lt_one hden₁]
        nlinarith
      have hpow_lt : oneDimRecursionMap k γ x < 1 :=
        pow_lt_one₀ (by positivity) hrat_lt (by omega)
      linarith
  · unfold oneDimRecursionMap at hfix
    have hden₁ : (1 : ℝ) + x ≠ 0 := by positivity
    rw [one_mul, div_self hden₁, one_pow] at hfix
    exact hfix.symm
  · have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hd0 : logRecursionDeriv k γ 0 ≤ 0 := by
      rw [logRecursionDeriv_zero k hγ]
      have hmul : γ * ((k : ℝ) - 1) ≤ (k : ℝ) + 1 := (le_div_iff₀ hk1).mp hγ_le
      have hquot : (k : ℝ) * ((γ - 1) / (γ + 1)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one (by linarith)]
        linarith
      linarith
    have hcont : ContinuousOn (logRecursionDiff k γ) (Set.Ici 0) :=
      fun t _ ↦ (hasDerivAt_logRecursionDiff k hγ t).continuousAt.continuousWithinAt
    have hanti_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), deriv (logRecursionDiff k γ) t < 0 := by
      intro t ht
      rw [interior_Ici] at ht
      rw [(hasDerivAt_logRecursionDiff k hγ t).deriv]
      exact lt_of_lt_of_le (strictAntiOn_logRecursionDeriv k (by omega) hγ_gt
        (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt ht) ht) hd0
    have hanti : StrictAntiOn (logRecursionDiff k γ) (Set.Ici 0) :=
      strictAntiOn_of_deriv_neg (convex_Ici 0) hcont hanti_deriv
    have hlog_eq : logRecursionDiff k γ (Real.log x) = 0 :=
      (oneDimRecursionMap_eq_iff_logRecursionDiff_eq_zero k hγ hx).mp hfix
    rcases lt_trichotomy (Real.log x) 0 with ht_neg | ht_zero | ht_pos
    · exfalso
      have hpos_neg : 0 < -Real.log x := neg_pos.mpr ht_neg
      have hlt0 : logRecursionDiff k γ (-Real.log x) < logRecursionDiff k γ 0 :=
        hanti (le_rfl : (0 : ℝ) ≤ 0) hpos_neg.le hpos_neg
      rw [logRecursionDiff_neg k hγ, logRecursionDiff_zero k hγ, hlog_eq, neg_zero] at hlt0
      exact lt_irrefl 0 hlt0
    · exact Real.log_eq_zero.mp ht_zero |>.resolve_left hx.ne' |>.resolve_right (by linarith)
    · exfalso
      have hlt0 : logRecursionDiff k γ (Real.log x) < logRecursionDiff k γ 0 :=
        hanti (le_rfl : (0 : ℝ) ≤ 0) ht_pos.le ht_pos
      rw [logRecursionDiff_zero k hγ, hlog_eq] at hlt0
      exact lt_irrefl 0 hlt0

/-- **Lemma 2 (`\label{m0}`, phase-coexistence regime)**: For $k \ge 2$ and
$\gamma > \frac{k + 1}{k - 1}$, the equation $x = \left(\frac{1 + \gamma x}{\gamma + x}\right)^k$
has two nontrivial positive fixed points $z_* \in (0, 1)$ and $z^* > 1$ (with $z_* = (z^*)^{-1}$)
in addition to $x = 1$. -/
theorem oneDimRecursionMap_three_sols_of_gt {k : ℕ} (hk : 2 ≤ k) {γ : ℝ}
    (hγ_gt : ((k : ℝ) + 1) / ((k : ℝ) - 1) < γ) :
    ∃ z₁ z₂ : ℝ, 0 < z₁ ∧ z₁ < 1 ∧ 1 < z₂ ∧ z₁ * z₂ = 1 ∧
      oneDimRecursionMap k γ z₁ = z₁ ∧ oneDimRecursionMap k γ z₂ = z₂ ∧
      ∀ x : ℝ, 0 < x → oneDimRecursionMap k γ x = x → x = z₁ ∨ x = 1 ∨ x = z₂ := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hγ_one : 1 < γ := by
    have h1 : (1 : ℝ) < ((k : ℝ) + 1) / ((k : ℝ) - 1) := by
      rw [one_lt_div hk1]
      linarith
    linarith
  have hγ_pos : 0 < γ := by linarith
  have hd0 : 0 < logRecursionDeriv k γ 0 := by
    rw [logRecursionDeriv_zero k hγ_pos]
    have hmul : (k : ℝ) + 1 < γ * ((k : ℝ) - 1) := (div_lt_iff₀ hk1).mp hγ_gt
    have hquot : 1 < (k : ℝ) * ((γ - 1) / (γ + 1)) := by
      rw [← mul_div_assoc, one_lt_div (by linarith)]
      linarith
    linarith
  let T₀ : ℝ := Real.log ((k : ℝ) * (γ ^ 2 - 1) / γ + 1)
  have hT₀_pos : 0 < T₀ := by
    apply Real.log_pos
    have : 0 < (k : ℝ) * (γ ^ 2 - 1) / γ := by
      have : 0 < γ ^ 2 - 1 := by nlinarith
      positivity
    linarith
  have hdT₀ : logRecursionDeriv k γ T₀ < 0 := by
    unfold logRecursionDeriv
    have hexpT₀ : Real.exp T₀ = (k : ℝ) * (γ ^ 2 - 1) / γ + 1 :=
      Real.exp_log (by
        have : 0 < γ ^ 2 - 1 := by nlinarith
        positivity)
    have hA : 0 < 1 + γ * Real.exp T₀ := by positivity
    have hB : 0 < γ + Real.exp T₀ := by positivity
    have hden_gt : (k : ℝ) * ((γ ^ 2 - 1) * Real.exp T₀) <
        (1 + γ * Real.exp T₀) * (γ + Real.exp T₀) := by
      have h1 : γ * Real.exp T₀ = (k : ℝ) * (γ ^ 2 - 1) + γ := by
        rw [hexpT₀]
        field_simp [hγ_pos.ne']
      nlinarith [show 0 < Real.exp T₀ from Real.exp_pos T₀,
        show 0 < γ * Real.exp T₀ ^ 2 from by positivity]
    have hdiv_lt :
        (k : ℝ) * ((γ ^ 2 - 1) * Real.exp T₀ /
          ((1 + γ * Real.exp T₀) * (γ + Real.exp T₀))) < 1 := by
      rw [← mul_div_assoc, div_lt_one (mul_pos hA hB)]
      exact hden_gt
    linarith
  have hd_cont : Continuous (logRecursionDeriv k γ) := by
    unfold logRecursionDeriv
    refine (continuous_const.mul (Continuous.div
      (continuous_const.mul Real.continuous_exp)
      ((continuous_const.add (continuous_const.mul Real.continuous_exp)).mul
        (continuous_const.add Real.continuous_exp))
      fun t ↦ by
        have h1 : 0 < 1 + γ * Real.exp t := by positivity
        have h2 : 0 < γ + Real.exp t := by positivity
        exact (mul_pos h1 h2).ne')).sub continuous_const
  obtain ⟨t₀, ht₀_icc, ht₀_eq⟩ := intermediate_value_Icc' hT₀_pos.le hd_cont.continuousOn
    ⟨hdT₀.le, hd0.le⟩
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_icc.1 with rfl | hgt
    · linarith
    · exact hgt
  have hanti_d := strictAntiOn_logRecursionDeriv k (by omega) hγ_one
  have hg_cont : Continuous (logRecursionDiff k γ) := by
    unfold logRecursionDiff
    refine (continuous_const.mul (Continuous.log
      (Continuous.div
        (continuous_const.add (continuous_const.mul Real.continuous_exp))
        (continuous_const.add Real.continuous_exp)
        fun t ↦ by
          have h2 : 0 < γ + Real.exp t := by positivity
          exact h2.ne')
      fun t ↦ by
        have h1 : 0 < 1 + γ * Real.exp t := by positivity
        have h2 : 0 < γ + Real.exp t := by positivity
        exact (div_pos h1 h2).ne')).sub continuous_id
  have hg_mono : StrictMonoOn (logRecursionDiff k γ) (Set.Icc 0 t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t₀) hg_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_logRecursionDiff k hγ_pos t).deriv, ← ht₀_eq]
    exact hanti_d ht.1.le (le_of_lt ht₀_pos) ht.2
  have hg_anti : StrictAntiOn (logRecursionDiff k γ) (Set.Ici t₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici t₀) hg_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hasDerivAt_logRecursionDiff k hγ_pos t).deriv, ← ht₀_eq]
    exact hanti_d (le_of_lt ht₀_pos) ((le_of_lt ht₀_pos).trans ht.le) ht
  have hgt₀_pos : 0 < logRecursionDiff k γ t₀ := by
    have hlt := hg_mono (Set.left_mem_Icc.mpr ht₀_pos.le)
      (Set.right_mem_Icc.mpr ht₀_pos.le) ht₀_pos
    rwa [logRecursionDiff_zero k hγ_pos] at hlt
  let T₁ : ℝ := max (t₀ + 1) ((k : ℝ) * Real.log γ + 1)
  have ht₀_lt_T₁ : t₀ < T₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hgT₁_neg : logRecursionDiff k γ T₁ < 0 := by
    unfold logRecursionDiff
    have hrat_pos : 0 < (1 + γ * Real.exp T₁) / (γ + Real.exp T₁) := by positivity
    have hγ2 : 0 < γ ^ 2 - 1 := by nlinarith
    have hrat_lt : (1 + γ * Real.exp T₁) / (γ + Real.exp T₁) < γ := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hlog_lt : Real.log ((1 + γ * Real.exp T₁) / (γ + Real.exp T₁)) < Real.log γ :=
      Real.log_lt_log hrat_pos hrat_lt
    have hk_pos : (0 : ℝ) < k := by linarith
    have hle_T₁ : (k : ℝ) * Real.log γ + 1 ≤ T₁ := le_max_right _ _
    nlinarith
  obtain ⟨t₂, ht₂_icc, ht₂_eq⟩ := intermediate_value_Icc' ht₀_lt_T₁.le hg_cont.continuousOn
    ⟨hgT₁_neg.le, hgt₀_pos.le⟩
  have ht₂_gt_t₀ : t₀ < t₂ := by
    rcases eq_or_lt_of_le ht₂_icc.1 with rfl | hgt
    · linarith
    · exact hgt
  have ht₂_pos : 0 < t₂ := ht₀_pos.trans ht₂_gt_t₀
  let z₂ : ℝ := Real.exp t₂
  let z₁ : ℝ := z₂⁻¹
  have hz₂_gt_one : 1 < z₂ := Real.one_lt_exp_iff.mpr ht₂_pos
  have hz₁_pos : 0 < z₁ := inv_pos.mpr (by linarith)
  have hz₁_lt_one : z₁ < 1 := inv_lt_one_of_one_lt₀ hz₂_gt_one
  have hz₂_fix : oneDimRecursionMap k γ z₂ = z₂ := by
    rw [oneDimRecursionMap_eq_iff_logRecursionDiff_eq_zero k hγ_pos (by linarith)]
    simpa [z₂] using ht₂_eq
  have hz₁_fix : oneDimRecursionMap k γ z₁ = z₁ := by
    dsimp [z₁]
    rw [oneDimRecursionMap_inv k hγ_pos (by linarith), hz₂_fix]
  refine ⟨z₁, z₂, hz₁_pos, hz₁_lt_one, hz₂_gt_one, inv_mul_cancel₀ (by linarith),
    hz₁_fix, hz₂_fix, ?_⟩
  intro x hx hfix
  have hlog_x : logRecursionDiff k γ (Real.log x) = 0 :=
    (oneDimRecursionMap_eq_iff_logRecursionDiff_eq_zero k hγ_pos hx).mp hfix
  have hpos_root_unique : ∀ t : ℝ, 0 < t → logRecursionDiff k γ t = 0 → t = t₂ := by
    intro t ht hgt
    rcases le_or_gt t t₀ with hle | hgt0
    · exfalso
      have hlt := hg_mono (Set.left_mem_Icc.mpr ht₀_pos.le) ⟨ht.le, hle⟩ ht
      rw [logRecursionDiff_zero k hγ_pos, hgt] at hlt
      exact lt_irrefl 0 hlt
    · exact hg_anti.injOn hgt0.le ht₂_gt_t₀.le (hgt.trans ht₂_eq.symm)
  rcases lt_trichotomy (Real.log x) 0 with ht_neg | ht_zero | ht_pos
  · left
    have hneg_eq : -Real.log x = t₂ := by
      refine hpos_root_unique (-Real.log x) (neg_pos.mpr ht_neg) ?_
      rw [logRecursionDiff_neg k hγ_pos, hlog_x, neg_zero]
    have hx_eq : x = (Real.exp t₂)⁻¹ := by
      calc
        x = Real.exp (Real.log x) := (Real.exp_log hx).symm
        _ = Real.exp (-t₂) := by rw [← hneg_eq, neg_neg]
        _ = (Real.exp t₂)⁻¹ := Real.exp_neg t₂
    exact hx_eq
  · right; left
    exact Real.log_eq_zero.mp ht_zero |>.resolve_left hx.ne' |>.resolve_right (by linarith)
  · right; right
    have hpos_eq : Real.log x = t₂ := hpos_root_unique (Real.log x) ht_pos hlog_x
    calc
      x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ = Real.exp t₂ := by rw [hpos_eq]

end OneDimBifurcation

section K2FormulasAndRegimes

/-- Explicit lower nontrivial root $v_1(\theta) = \frac{1}{2}\bigl(\theta^2 - 2\theta - 1 -
(\theta - 1)\sqrt{(\theta + 1)(\theta - 3)}\bigr)$ for $k = 2$, $\theta > 3$. -/
noncomputable def k2BranchMinus (θ : ℝ) : ℝ :=
  (θ ^ 2 - 2 * θ - 1 - (θ - 1) * Real.sqrt ((θ + 1) * (θ - 3))) / 2

/-- Explicit upper nontrivial root $v_2(\theta) = \frac{1}{2}\bigl(\theta^2 - 2\theta - 1 +
(\theta - 1)\sqrt{(\theta + 1)(\theta - 3)}\bigr)$ for $k = 2$, $\theta > 3$. -/
noncomputable def k2BranchPlus (θ : ℝ) : ℝ :=
  (θ ^ 2 - 2 * θ - 1 + (θ - 1) * Real.sqrt ((θ + 1) * (θ - 3))) / 2

private lemma k2Branch_quad_identity {θ : ℝ} (hθ : 3 < θ) :
    ((θ - 1) * Real.sqrt ((θ + 1) * (θ - 3))) ^ 2 = (θ ^ 2 - 2 * θ - 1) ^ 2 - 4 := by
  have hnonneg : 0 ≤ (θ + 1) * (θ - 3) := by nlinarith
  calc
    ((θ - 1) * Real.sqrt ((θ + 1) * (θ - 3))) ^ 2
      = (θ - 1) ^ 2 * Real.sqrt ((θ + 1) * (θ - 3)) ^ 2 := by ring
    _ = (θ - 1) ^ 2 * ((θ + 1) * (θ - 3)) := by rw [Real.sq_sqrt hnonneg]
    _ = (θ ^ 2 - 2 * θ - 1) ^ 2 - 4 := by ring

/-- Order and positivity $0 < v_1(\theta) < 1 < v_2(\theta)$ and $v_1(\theta) v_2(\theta) = 1$ for
$\theta > 3$. -/
theorem k2Branch_bounds {θ : ℝ} (hθ : 3 < θ) :
    0 < k2BranchMinus θ ∧ k2BranchMinus θ < 1 ∧ 1 < k2BranchPlus θ ∧
      k2BranchMinus θ * k2BranchPlus θ = 1 := by
  have hsq := k2Branch_quad_identity hθ
  have hprod : k2BranchMinus θ * k2BranchPlus θ = 1 := by
    unfold k2BranchMinus k2BranchPlus
    calc
      ((θ ^ 2 - 2 * θ - 1 - (θ - 1) * Real.sqrt ((θ + 1) * (θ - 3))) / 2) *
          ((θ ^ 2 - 2 * θ - 1 + (θ - 1) * Real.sqrt ((θ + 1) * (θ - 3))) / 2)
        = ((θ ^ 2 - 2 * θ - 1) ^ 2 - ((θ - 1) * Real.sqrt ((θ + 1) * (θ - 3))) ^ 2) / 4 := by
          ring
      _ = ((θ ^ 2 - 2 * θ - 1) ^ 2 - ((θ ^ 2 - 2 * θ - 1) ^ 2 - 4)) / 4 := by rw [hsq]
      _ = 1 := by ring
  have hrad_pos : 0 < (θ - 1) * Real.sqrt ((θ + 1) * (θ - 3)) := by
    have h1 : 0 < θ - 1 := by linarith
    have h2 : 0 < (θ + 1) * (θ - 3) := by nlinarith
    exact mul_pos h1 (Real.sqrt_pos.mpr h2)
  have hsum_gt : 2 < θ ^ 2 - 2 * θ - 1 := by nlinarith
  have hplus_gt : 1 < k2BranchPlus θ := by
    unfold k2BranchPlus
    linarith
  have hminus_pos : 0 < k2BranchMinus θ := by
    have : 0 < k2BranchMinus θ * k2BranchPlus θ := by linarith
    exact pos_of_mul_pos_left this (by linarith)
  have hminus_lt : k2BranchMinus θ < 1 := by
    nlinarith
  exact ⟨hminus_pos, hminus_lt, hplus_gt, hprod⟩

/-- $v_1(\theta)$ is a fixed point of `oneDimRecursionMap 2 θ` for $\theta > 3$. -/
theorem k2BranchMinus_fixedPoint {θ : ℝ} (hθ : 3 < θ) :
    oneDimRecursionMap 2 θ (k2BranchMinus θ) = k2BranchMinus θ := by
  obtain ⟨hv_pos, _, _, _⟩ := k2Branch_bounds hθ
  have hsq := k2Branch_quad_identity hθ
  have hquad : k2BranchMinus θ ^ 2 - (θ ^ 2 - 2 * θ - 1) * k2BranchMinus θ + 1 = 0 := by
    unfold k2BranchMinus
    set R : ℝ := (θ - 1) * Real.sqrt ((θ + 1) * (θ - 3))
    calc
      ((θ ^ 2 - 2 * θ - 1 - R) / 2) ^ 2 -
          (θ ^ 2 - 2 * θ - 1) * ((θ ^ 2 - 2 * θ - 1 - R) / 2) + 1
        = (R ^ 2 - ((θ ^ 2 - 2 * θ - 1) ^ 2 - 4)) / 4 := by ring
      _ = 0 := by rw [hsq]; ring
  unfold oneDimRecursionMap
  have hden : θ + k2BranchMinus θ ≠ 0 := by linarith
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)]
  have hpoly : (1 + θ * k2BranchMinus θ) ^ 2 = k2BranchMinus θ * (θ + k2BranchMinus θ) ^ 2 := by
    have hdiff :
        k2BranchMinus θ * (θ + k2BranchMinus θ) ^ 2 - (1 + θ * k2BranchMinus θ) ^ 2 =
          (k2BranchMinus θ - 1) *
            (k2BranchMinus θ ^ 2 - (θ ^ 2 - 2 * θ - 1) * k2BranchMinus θ + 1) := by ring
    rw [hquad, mul_zero] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  exact hpoly

/-- $v_2(\theta)$ is a fixed point of `oneDimRecursionMap 2 θ` for $\theta > 3$. -/
theorem k2BranchPlus_fixedPoint {θ : ℝ} (hθ : 3 < θ) :
    oneDimRecursionMap 2 θ (k2BranchPlus θ) = k2BranchPlus θ := by
  obtain ⟨_, _, hv_gt, _⟩ := k2Branch_bounds hθ
  have hsq := k2Branch_quad_identity hθ
  have hquad : k2BranchPlus θ ^ 2 - (θ ^ 2 - 2 * θ - 1) * k2BranchPlus θ + 1 = 0 := by
    unfold k2BranchPlus
    set R : ℝ := (θ - 1) * Real.sqrt ((θ + 1) * (θ - 3))
    calc
      ((θ ^ 2 - 2 * θ - 1 + R) / 2) ^ 2 -
          (θ ^ 2 - 2 * θ - 1) * ((θ ^ 2 - 2 * θ - 1 + R) / 2) + 1
        = (R ^ 2 - ((θ ^ 2 - 2 * θ - 1) ^ 2 - 4)) / 4 := by ring
      _ = 0 := by rw [hsq]; ring
  unfold oneDimRecursionMap
  have hden : θ + k2BranchPlus θ ≠ 0 := by linarith
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)]
  have hpoly : (1 + θ * k2BranchPlus θ) ^ 2 = k2BranchPlus θ * (θ + k2BranchPlus θ) ^ 2 := by
    have hdiff :
        k2BranchPlus θ * (θ + k2BranchPlus θ) ^ 2 - (1 + θ * k2BranchPlus θ) ^ 2 =
          (k2BranchPlus θ - 1) *
            (k2BranchPlus θ ^ 2 - (θ ^ 2 - 2 * θ - 1) * k2BranchPlus θ + 1) := by ring
    rw [hquad, mul_zero] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  exact hpoly

/-- **Result 1 (Subsection 4.1)**: Classification of fixed points of $F$ on $I_1$ for $k \ge 2$. -/
theorem fixedPoints_invariantPlane1 {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    (θ ≤ ((k : ℝ) + 1) / ((k : ℝ) - 1) →
      ∀ t ∈ invariantPlane1, tiRecursionOp k θ t = t ↔ t = (1, 1, 1)) ∧
    (((k : ℝ) + 1) / ((k : ℝ) - 1) < θ →
      ∃ v₁ v₂ : ℝ, 0 < v₁ ∧ v₁ < 1 ∧ 1 < v₂ ∧
        (1, v₁, v₁) ∈ invariantPlane1 ∧ (1, v₂, v₂) ∈ invariantPlane1 ∧
        tiRecursionOp k θ (1, v₁, v₁) = (1, v₁, v₁) ∧
        tiRecursionOp k θ (1, v₂, v₂) = (1, v₂, v₂)) := by
  refine ⟨?_, ?_⟩
  · intro hθ_le t ht
    rcases t with ⟨u, v, w⟩
    rcases ht with ⟨⟨hu, hv, hw⟩, hu1, hvw⟩
    dsimp only at hu1 hvw
    subst hu1
    subst hvw
    rw [tiRecursionOp_on_invariantPlane1 k hθ hv]
    simp only [Prod.mk.injEq, true_and, and_self]
    exact oneDimRecursionMap_unique_sol_of_le hk hθ hθ_le hv
  · intro hθ_gt
    obtain ⟨v₁, v₂, hv₁, hv₁1, hv₂1, _, hf₁, hf₂, _⟩ :=
      oneDimRecursionMap_three_sols_of_gt hk hθ_gt
    refine ⟨v₁, v₂, hv₁, hv₁1, hv₂1,
      ⟨⟨zero_lt_one, hv₁, hv₁⟩, rfl, rfl⟩,
      ⟨⟨zero_lt_one, zero_lt_one.trans hv₂1, zero_lt_one.trans hv₂1⟩, rfl, rfl⟩,
      ?_, ?_⟩
    · rw [tiRecursionOp_on_invariantPlane1 k hθ hv₁]
      simp [oneDimRecursionMap] at hf₁
      simp [hf₁]
    · rw [tiRecursionOp_on_invariantPlane1 k hθ (zero_lt_one.trans hv₂1)]
      simp [oneDimRecursionMap] at hf₂
      simp [hf₂]

/-- **Result 2 (Subsection 4.1)**: Classification of fixed points of $F$ on $I_2$ for $k \ge 2$. -/
theorem fixedPoints_invariantPlane2 {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    (((k : ℝ) - 1) / ((k : ℝ) + 1) ≤ θ →
      ∀ t ∈ invariantPlane2, tiRecursionOp k θ t = t ↔ t = (1, 1, 1)) ∧
    (θ < ((k : ℝ) - 1) / ((k : ℝ) + 1) →
      ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ u₁ < 1 ∧ 1 < u₂ ∧
        (u₁, 1, u₁) ∈ invariantPlane2 ∧ (u₂, 1, u₂) ∈ invariantPlane2 ∧
        tiRecursionOp k θ (u₁, 1, u₁) = (u₁, 1, u₁) ∧
        tiRecursionOp k θ (u₂, 1, u₂) = (u₂, 1, u₂)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkp1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  refine ⟨?_, ?_⟩
  · intro hθ_ge t ht
    rcases t with ⟨u, v, w⟩
    rcases ht with ⟨⟨hu, hv, hw⟩, huw, hv1⟩
    dsimp only at huw hv1
    subst huw
    subst hv1
    rw [tiRecursionOp_on_invariantPlane2 k hθ hu]
    simp only [Prod.mk.injEq, true_and, and_self]
    have hinv_le : θ⁻¹ ≤ ((k : ℝ) + 1) / ((k : ℝ) - 1) := by
      have h1 : (((k : ℝ) - 1) / ((k : ℝ) + 1))⁻¹ = ((k : ℝ) + 1) / ((k : ℝ) - 1) :=
        inv_div _ _
      rw [← h1]
      exact inv_anti₀ (div_pos hk1 hkp1) hθ_ge
    simpa only [oneDimRecursionMap] using
      oneDimRecursionMap_unique_sol_of_le hk (inv_pos.mpr hθ) hinv_le hu
  · intro hθ_lt
    have hinv_gt : ((k : ℝ) + 1) / ((k : ℝ) - 1) < θ⁻¹ := by
      have h1 : (((k : ℝ) - 1) / ((k : ℝ) + 1))⁻¹ = ((k : ℝ) + 1) / ((k : ℝ) - 1) :=
        inv_div _ _
      rw [← h1]
      exact inv_strictAnti₀ hθ hθ_lt
    obtain ⟨u₁, u₂, hu₁, hu₁1, hu₂1, _, hf₁, hf₂, _⟩ :=
      oneDimRecursionMap_three_sols_of_gt hk hinv_gt
    refine ⟨u₁, u₂, hu₁, hu₁1, hu₂1,
      ⟨⟨hu₁, zero_lt_one, hu₁⟩, rfl, rfl⟩,
      ⟨⟨zero_lt_one.trans hu₂1, zero_lt_one, zero_lt_one.trans hu₂1⟩, rfl, rfl⟩,
      ?_, ?_⟩
    · rw [tiRecursionOp_on_invariantPlane2 k hθ hu₁]
      simp [oneDimRecursionMap] at hf₁
      simp [hf₁]
    · rw [tiRecursionOp_on_invariantPlane2 k hθ (zero_lt_one.trans hu₂1)]
      simp [oneDimRecursionMap] at hf₂
      simp [hf₂]

/-- **Result 3 (Subsection 4.1)**: For all $k \ge 2$ and $\theta > 0$, $(1, 1, 1)$ is the unique
fixed point of $F$ on $I_3$. -/
theorem fixedPoints_invariantPlane3 {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    {t : ℝ × ℝ × ℝ} (ht : t ∈ invariantPlane3) :
    tiRecursionOp k θ t = t ↔ t = (1, 1, 1) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rcases t with ⟨u, v, w⟩
  rcases ht with ⟨⟨hu, hv, hw⟩, huv, hw1⟩
  dsimp only at huv hw1
  subst huv
  subst hw1
  rw [tiRecursionOp_on_invariantPlane3 k hθ hu]
  simp only [Prod.mk.injEq, and_true, and_self]
  have hΘ_le : thetaSymm θ ≤ ((k : ℝ) + 1) / ((k : ℝ) - 1) := by
    have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) / ((k : ℝ) - 1) := by
      rw [le_div_iff₀ hk1]
      linarith
    exact (thetaSymm_le_one hθ).trans h1
  simpa only [oneDimRecursionMap] using
    oneDimRecursionMap_unique_sol_of_le hk (thetaSymm_pos hθ) hΘ_le hu

/-- Fixed-point multiplicity regimes in $I_1 \cup I_2 \cup I_3$ for $k \ge 2$, $a = b = c = 1$:
at least one positive solution $(1, 1, 1)$ exists for all $\theta > 0$, and at least three
distinct positive solutions exist whenever $\theta \in (0, \frac{k-1}{k+1}) \cup
(\frac{k+1}{k-1}, \infty)$. -/
theorem exists_tiFixedPoint_regimes {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    IsTIFixedPoint k θ 1 1 1 1 1 1 ∧
      ((θ < ((k : ℝ) - 1) / ((k : ℝ) + 1) ∨ ((k : ℝ) + 1) / ((k : ℝ) - 1) < θ) →
        ∃ t₁ t₂ t₃ : ℝ × ℝ × ℝ,
          t₁ ∈ posOrthant3 ∧ t₂ ∈ posOrthant3 ∧ t₃ ∈ posOrthant3 ∧
          t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
          IsTIFixedPoint k θ 1 1 1 t₁.1 t₁.2.1 t₁.2.2 ∧
          IsTIFixedPoint k θ 1 1 1 t₂.1 t₂.2.1 t₂.2.2 ∧
          IsTIFixedPoint k θ 1 1 1 t₃.1 t₃.2.1 t₃.2.2) := by
  have hone_fix : IsTIFixedPoint k θ 1 1 1 1 1 1 := by
    have h := tiRecursionOp_on_invariantPlane1 k hθ zero_lt_one
    have h1 : ((1 + θ * 1) / (θ + 1)) ^ k = 1 := oneDimRecursionMap_one k (by linarith)
    rw [h1] at h
    exact tiRecursionOp_eq_self_iff.mp h
  refine ⟨hone_fix, ?_⟩
  rintro (hlow | hhigh)
  · obtain ⟨u₁, u₂, hu₁, hu₁1, hu₂1, ht₁, ht₂, hf₁, hf₂⟩ :=
      (fixedPoints_invariantPlane2 hk hθ).2 hlow
    refine ⟨(1, 1, 1), (u₁, 1, u₁), (u₂, 1, u₂),
      ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩, ht₁.1, ht₂.1,
      ?_, ?_, ?_,
      hone_fix, tiRecursionOp_eq_self_iff.mp hf₁, tiRecursionOp_eq_self_iff.mp hf₂⟩
    · intro h
      have := congrArg Prod.fst h
      linarith
    · intro h
      have := congrArg Prod.fst h
      linarith
    · intro h
      have := congrArg Prod.fst h
      linarith
  · obtain ⟨v₁, v₂, hv₁, hv₁1, hv₂1, ht₁, ht₂, hf₁, hf₂⟩ :=
      (fixedPoints_invariantPlane1 hk hθ).2 hhigh
    refine ⟨(1, 1, 1), (1, v₁, v₁), (1, v₂, v₂),
      ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩, ht₁.1, ht₂.1,
      ?_, ?_, ?_,
      hone_fix, tiRecursionOp_eq_self_iff.mp hf₁, tiRecursionOp_eq_self_iff.mp hf₂⟩
    · intro h
      have := congrArg (fun p ↦ p.2.1) h
      linarith
    · intro h
      have := congrArg (fun p ↦ p.2.1) h
      linarith
    · intro h
      have := congrArg (fun p ↦ p.2.1) h
      linarith

end K2FormulasAndRegimes

end Papers.arxiv_2504_13927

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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2512_05055.HammersteinCubic
public import Papers.arxiv_2512_05055.NehariFixedPoint
public import Papers.arxiv_2512_05055.NehariGeometry

/-!
# Section 3.2: Hammerstein Integral Equation with Two Radial Critical Points

This module completes the formalization of Section 3.2 of Radu Precup and Andrei Stan,
*A Nehari manifold method for nonvariational problems* (`arXiv:2512.05055v2`), proved under
standard Lean axioms. For every unit cone direction $v \in K_1 \subseteq C([0, 1], \mathbb{R})$,
the radial energy functional $\mathcal{E}(v)(t)$ associated with `hammersteinOp` and
`hammersteinPotential` coincides with the cubic profile $g(t)$ from `HammersteinCubic.lean` and
possesses exactly two positive critical points: a strict local minimum point
`hammersteinLocalMinPoint v` with negative radial energy and a unique global maximum point
`hammersteinGlobalMaxPoint v` in $(10, 10^7)$ with positive radial energy. Verifying conditions
`(h1)`–`(h3)` on $(r, R) = (0, \infty)$ and applying `nehari_fixedPt_in_manifold_of_pointed` yields
a nontrivial nonnegative solution $u \in U_b \subseteq K$ of the quadratic Hammerstein integral
equation with $10 < \|u\| < 10^7$.

## Main declarations

- `Papers.«arxiv-2512.05055».radialEnergy_hammerstein_eq_cubicProfile`,
  `Papers.«arxiv-2512.05055».hammersteinLocalMinPoint`,
  `Papers.«arxiv-2512.05055».hammersteinGlobalMaxPoint`: exact cubic radial energy representation
  and directional critical points on $C([0, 1], \mathbb{R})$.
- `Papers.«arxiv-2512.05055».positiveCriticalPoints_radialEnergy_hammerstein`,
  `Papers.«arxiv-2512.05055».ncard_positiveCriticalPoints_radialEnergy_hammerstein`: every cone
  direction $v \in K_1$ admits exactly two distinct positive critical points of $\mathcal{E}(v)$.
- `Papers.«arxiv-2512.05055».hasUniqueRadialMax_hammerstein`,
  `Papers.«arxiv-2512.05055».hasPositiveManifoldInf_hammerstein`,
  `Papers.«arxiv-2512.05055».hasRayZeroEqOne_hammerstein`,
  `Papers.«arxiv-2512.05055».hasNehariFixedPointConditions_hammerstein`: verification of `(h1)`,
  `(h2)`, and `(h3)` on $(0, \infty)$.
- `Papers.«arxiv-2512.05055».exists_hammerstein_nehari_fixedPt`: existence and norm/energy
  localization of a fixed point $u \in U_b$ solving `\eqref{problem aplicatie concreta}`.

## Source correspondence (`sn-article.tex`)

- Lines 1369–1374, 1432–1554: `radialEnergy_hammerstein_eq_cubicProfile`,
  `hammersteinLocalMinPoint`, `hammersteinGlobalMaxPoint`,
  `positiveCriticalPoints_radialEnergy_hammerstein`,
  `ncard_positiveCriticalPoints_radialEnergy_hammerstein`,
  `isLocalMin_radialEnergy_hammersteinLocalMinPoint`, `radialEnergy_hammerstein_critical_values`,
  `isMaxOn_radialEnergy_hammerstein_Ici`, `isMaxOn_radialEnergy_hammerstein_Ici_iff`.
- Lines 1438–1577 (`Check of (h1)`–`Check of (h3)`): `hasUniqueRadialMax_hammerstein`,
  `radialMaxPoint_hammerstein_eq`, `one_eighth_le_sInf_norm_hammersteinOp_nehariManifold`,
  `hasPositiveManifoldInf_hammerstein`, `hasRayZeroEqOne_hammerstein`,
  `hasNehariFixedPointConditions_hammerstein`.
- Lines 1380–1383 (`\label{problem aplicatie concreta}`), 1578:
  `mem_nehariManifold_hammerstein_iff`, `exists_hammerstein_nehari_fixedPt`.

## Formalization notes

In `arXiv:2512.05055v2`, line 1450 evaluates $\int_{1/4}^{3/4} \int_{1/4}^{3/4} k(t, s)\,ds\,dt$ as
$\frac{1}{32}$ (exact value $\frac{1}{24} > \frac{1}{32}$) and lines 1560–1565 evaluate
$a_0 \max_{t \in [0, 1]} \frac{t(1 - t)}{2}$ as $\frac{a_0}{4}$ (exact value $\frac{a_0}{8} =
\frac{1}{8} > 0$, see `HammersteinCubic.lean`). Neither arithmetic slip affects conditions
`(h1)`–`(h3)`, and the existence conclusion on line 1578 for `\eqref{problem aplicatie concreta}`
holds verbatim (`exists_hammerstein_nehari_fixedPt`).
-/

public section

namespace Papers.arxiv_2512_05055

open Filter MeasureTheory Set Topology

/-! ### 1. Cubic Radial Energy Bridge and Two Positive Critical Points per Direction -/

/-- Exact identification of the Hammerstein radial energy functional $\mathcal{E}(v)(t)$ with the
model cubic profile $g(t)$ along every direction $v \in C([0, 1], \mathbb{R})$. -/
theorem radialEnergy_hammerstein_eq_cubicProfile (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) :
    radialEnergy hammersteinPotential hammersteinOp v t =
      cubicProfile ((1 / 100 : ℝ) * kernelMoment v 2)
        ((∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
          (1 / 400 : ℝ) * kernelMoment v 1)
        (kernelMoment v 0) t := by
  rw [radialEnergy_def, integral_hammersteinPotential_hammersteinOp_smul, cubicProfile_def]; ring

private lemma radialEnergy_hammerstein_eq_fun (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    radialEnergy hammersteinPotential hammersteinOp v =
      cubicProfile ((1 / 100 : ℝ) * kernelMoment v 2)
        ((∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
          (1 / 400 : ℝ) * kernelMoment v 1)
        (kernelMoment v 0) :=
  funext (radialEnergy_hammerstein_eq_cubicProfile v)

/-- Smaller positive critical point $t_-(v)$ (local minimum point) of the Hammerstein radial energy
along direction $v$. -/
noncomputable def hammersteinLocalMinPoint (v : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  cubicMinRoot ((1 / 100 : ℝ) * kernelMoment v 2)
    ((∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
      (1 / 400 : ℝ) * kernelMoment v 1)
    (kernelMoment v 0)

/-- Definitional unfolding of `hammersteinLocalMinPoint`. -/
lemma hammersteinLocalMinPoint_def (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    hammersteinLocalMinPoint v =
      cubicMinRoot ((1 / 100 : ℝ) * kernelMoment v 2)
        ((∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
          (1 / 400 : ℝ) * kernelMoment v 1)
        (kernelMoment v 0) := by rfl

/-- Larger positive critical point $t_+(v)$ (unique global maximum point on $[0, \infty)$) of the
Hammerstein radial energy along direction $v$. -/
noncomputable def hammersteinGlobalMaxPoint (v : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  cubicMaxRoot ((1 / 100 : ℝ) * kernelMoment v 2)
    ((∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
      (1 / 400 : ℝ) * kernelMoment v 1)
    (kernelMoment v 0)

/-- Definitional unfolding of `hammersteinGlobalMaxPoint`. -/
lemma hammersteinGlobalMaxPoint_def (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    hammersteinGlobalMaxPoint v =
      cubicMaxRoot ((1 / 100 : ℝ) * kernelMoment v 2)
        ((∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
          (1 / 400 : ℝ) * kernelMoment v 1)
        (kernelMoment v 0) := by rfl

section ConeDirection

variable {v : C(Set.Icc (0 : ℝ) 1, ℝ)} (hv : v ∈ coneSphere hammersteinCone 1)
include hv

private lemma coeff_bounds_of_coneSphere :
    ((488 / 10 ^ 8 : ℝ) ≤ (1 / 100) * kernelMoment v 2 ∧
        (1 / 100 : ℝ) * kernelMoment v 2 ≤ 834 / 10 ^ 6) ∧
      ((3 / 100 : ℝ) ≤
          (∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
            (1 / 400) * kernelMoment v 1 ∧
        (∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
          (1 / 400) * kernelMoment v 1 ≤ 1) ∧
      ((781 / 10 ^ 5 : ℝ) ≤ kernelMoment v 0 ∧ kernelMoment v 0 ≤ 834 / 10 ^ 4) :=
  cubic_coeff_bounds_of_mem_hammersteinCone (mem_coneSphere_iff.mp hv).1
    (mem_coneSphere_iff.mp hv).2

/-- Strict positivity and ordering $0 < t_-(v) < t_+(v)$ for every $v \in K_1$. -/
theorem hammersteinLocalMinPoint_pos_and_lt_globalMaxPoint :
    0 < hammersteinLocalMinPoint v ∧ hammersteinLocalMinPoint v < hammersteinGlobalMaxPoint v := by
  obtain ⟨hb₂, hb₁, hb₀⟩ := coeff_bounds_of_coneSphere hv
  exact cubicMinRoot_pos_and_lt_cubicMaxRoot hb₂ hb₁ hb₀

/-- Uniform localization bounds $10 < t_+(v) < 10^7$ across all $v \in K_1$. -/
theorem hammersteinGlobalMaxPoint_bounds :
    10 < hammersteinGlobalMaxPoint v ∧ hammersteinGlobalMaxPoint v < 10 ^ 7 := by
  obtain ⟨hb₂, hb₁, hb₀⟩ := coeff_bounds_of_coneSphere hv
  exact cubicMaxRoot_bounds hb₂ hb₁ hb₀

/-- Exact two-element set of positive critical points of $\mathcal{E}(v)$ for $v \in K_1$. -/
theorem positiveCriticalPoints_radialEnergy_hammerstein :
    {t : ℝ | 0 < t ∧ deriv (radialEnergy hammersteinPotential hammersteinOp v) t = 0} =
      {hammersteinLocalMinPoint v, hammersteinGlobalMaxPoint v} := by
  obtain ⟨hb₂, hb₁, hb₀⟩ := coeff_bounds_of_coneSphere hv
  rw [radialEnergy_hammerstein_eq_fun v, hammersteinLocalMinPoint_def,
    hammersteinGlobalMaxPoint_def]
  exact positiveCriticalPoints_cubicProfile hb₂ hb₁ hb₀

/-- For every $v \in K_1$, the radial energy $\mathcal{E}(v)$ has cardinality-two set of positive
critical points, witnessing that unique-critical-point Nehari theorems do not apply. -/
theorem ncard_positiveCriticalPoints_radialEnergy_hammerstein :
    Set.ncard {t : ℝ | 0 < t ∧ deriv (radialEnergy hammersteinPotential hammersteinOp v) t = 0} =
      2 := by
  rw [positiveCriticalPoints_radialEnergy_hammerstein hv]
  exact Set.ncard_pair (hammersteinLocalMinPoint_pos_and_lt_globalMaxPoint hv).2.ne

/-- `hammersteinLocalMinPoint v` is a local minimum point of $\mathcal{E}(v)$ for $v \in K_1$. -/
theorem isLocalMin_radialEnergy_hammersteinLocalMinPoint :
    IsLocalMin (radialEnergy hammersteinPotential hammersteinOp v)
      (hammersteinLocalMinPoint v) := by
  obtain ⟨hb₂, hb₁, hb₀⟩ := coeff_bounds_of_coneSphere hv
  rw [radialEnergy_hammerstein_eq_fun v, hammersteinLocalMinPoint_def]
  exact isLocalMin_cubicProfile_cubicMinRoot hb₂ hb₁ hb₀

/-- Opposite-sign critical values $\mathcal{E}(v)(t_-(v)) < 0 < \mathcal{E}(v)(t_+(v))$ for every
$v \in K_1$. -/
theorem radialEnergy_hammerstein_critical_values :
    radialEnergy hammersteinPotential hammersteinOp v (hammersteinLocalMinPoint v) < 0 ∧
      0 < radialEnergy hammersteinPotential hammersteinOp v (hammersteinGlobalMaxPoint v) := by
  obtain ⟨hb₂, hb₁, hb₀⟩ := coeff_bounds_of_coneSphere hv
  rw [radialEnergy_hammerstein_eq_cubicProfile, radialEnergy_hammerstein_eq_cubicProfile,
    hammersteinLocalMinPoint_def, hammersteinGlobalMaxPoint_def]
  exact ⟨cubicProfile_cubicMinRoot_neg hb₂ hb₁ hb₀, cubicProfile_cubicMaxRoot_pos hb₂ hb₁ hb₀⟩

/-- Strict global-maximum inequality $\mathcal{E}(v)(t) < \mathcal{E}(v)(t_+(v))$ for all $t \ge 0$
with $t \ne t_+(v)$. -/
theorem radialEnergy_hammerstein_lt_globalMaxPoint_of_ne {t : ℝ} (ht : 0 ≤ t)
    (hne : t ≠ hammersteinGlobalMaxPoint v) :
    radialEnergy hammersteinPotential hammersteinOp v t <
      radialEnergy hammersteinPotential hammersteinOp v (hammersteinGlobalMaxPoint v) := by
  obtain ⟨hb₂, hb₁, hb₀⟩ := coeff_bounds_of_coneSphere hv
  rw [radialEnergy_hammerstein_eq_cubicProfile, radialEnergy_hammerstein_eq_cubicProfile,
    hammersteinGlobalMaxPoint_def]
  exact cubicProfile_lt_cubicMaxRoot_of_ne hb₂ hb₁ hb₀ ht hne

/-- `hammersteinGlobalMaxPoint v` maximizes $\mathcal{E}(v)$ globally on $[0, \infty)$. -/
theorem isMaxOn_radialEnergy_hammerstein_Ici :
    IsMaxOn (radialEnergy hammersteinPotential hammersteinOp v) (Set.Ici 0)
      (hammersteinGlobalMaxPoint v) := by
  obtain ⟨hb₂, hb₁, hb₀⟩ := coeff_bounds_of_coneSphere hv
  rw [radialEnergy_hammerstein_eq_fun v, hammersteinGlobalMaxPoint_def]
  exact isMaxOn_cubicProfile_Ici hb₂ hb₁ hb₀

/-- Uniqueness of `hammersteinGlobalMaxPoint v` maximizing $\mathcal{E}(v)$ on $[0, \infty)$. -/
theorem isMaxOn_radialEnergy_hammerstein_Ici_iff {t : ℝ} :
    t ∈ Set.Ici (0 : ℝ) ∧
        IsMaxOn (radialEnergy hammersteinPotential hammersteinOp v) (Set.Ici 0) t ↔
      t = hammersteinGlobalMaxPoint v := by
  obtain ⟨hb₂, hb₁, hb₀⟩ := coeff_bounds_of_coneSphere hv
  rw [radialEnergy_hammerstein_eq_fun v, hammersteinGlobalMaxPoint_def]
  exact isMaxOn_cubicProfile_Ici_iff hb₂ hb₁ hb₀

/-- `hammersteinGlobalMaxPoint v` maximizes $\mathcal{E}(v)$ globally on $(0, \infty)$. -/
theorem isMaxOn_radialEnergy_hammerstein_Ioi :
    IsMaxOn (radialEnergy hammersteinPotential hammersteinOp v) (Set.Ioi 0)
      (hammersteinGlobalMaxPoint v) := by
  obtain ⟨hb₂, hb₁, hb₀⟩ := coeff_bounds_of_coneSphere hv
  rw [radialEnergy_hammerstein_eq_fun v, hammersteinGlobalMaxPoint_def]
  exact isMaxOn_cubicProfile_Ioi hb₂ hb₁ hb₀

/-- Uniqueness of `hammersteinGlobalMaxPoint v` maximizing $\mathcal{E}(v)$ on $(0, \infty)$. -/
theorem isMaxOn_radialEnergy_hammerstein_Ioi_iff {t : ℝ} :
    t ∈ Set.Ioi (0 : ℝ) ∧
        IsMaxOn (radialEnergy hammersteinPotential hammersteinOp v) (Set.Ioi 0) t ↔
      t = hammersteinGlobalMaxPoint v := by
  obtain ⟨hb₂, hb₁, hb₀⟩ := coeff_bounds_of_coneSphere hv
  rw [radialEnergy_hammerstein_eq_fun v, hammersteinGlobalMaxPoint_def]
  exact isMaxOn_cubicProfile_Ioi_iff hb₂ hb₁ hb₀

end ConeDirection

/-! ### 2. Verification of Abstract Nehari Hypotheses `(h1)`–`(h3)` on $(0, \infty)$ -/

/-- Condition `(h1)`: `hammersteinOp` and `hammersteinPotential` satisfy `HasUniqueRadialMax` on
`hammersteinCone` with $(r, R) = (0, \infty)$ and explicit localization bounds $r_0 = 10$,
$R_0 = 10^7$. -/
theorem hasUniqueRadialMax_hammerstein :
    HasUniqueRadialMax hammersteinCone hammersteinPotential hammersteinOp 0 ⊤ := by
  rw [hasUniqueRadialMax_iff]
  refine ⟨le_rfl, 10, 10 ^ 7, by norm_num, by norm_num, by norm_num, le_top, fun v hv ↦
    ⟨hammersteinGlobalMaxPoint v, hammersteinGlobalMaxPoint_bounds hv, ?_, fun t ht hmax ↦ ?_⟩⟩
  · rw [annularInterval_top]
    exact isMaxOn_radialEnergy_hammerstein_Ici hv
  · rw [annularInterval_top] at ht hmax
    exact (isMaxOn_radialEnergy_hammerstein_Ici_iff hv).mp ⟨ht, hmax⟩

/-- For every unit cone direction $v \in K_1$, the abstract Nehari maximizer `radialMaxPoint`
coincides with `hammersteinGlobalMaxPoint v`. -/
theorem radialMaxPoint_hammerstein_eq {v : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hv : v ∈ coneSphere hammersteinCone 1) :
    radialMaxPoint hammersteinCone hammersteinPotential hammersteinOp 0 ⊤ v =
      hammersteinGlobalMaxPoint v := by
  symm
  refine radialMaxPoint_unique hasUniqueRadialMax_hammerstein hv ?_ ?_
  · rw [annularInterval_top]
    exact ((hammersteinLocalMinPoint_pos_and_lt_globalMaxPoint hv).1.trans
      (hammersteinLocalMinPoint_pos_and_lt_globalMaxPoint hv).2).le
  · rw [annularInterval_top]
    exact isMaxOn_radialEnergy_hammerstein_Ici hv

/-- Characterization of the Hammerstein Nehari manifold $U_b$: $u \in U_b$ iff $u \in K \setminus
\{0\}$ and $\|u\| = t_+(u / \|u\|)$. -/
theorem mem_nehariManifold_hammerstein_iff {u : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    u ∈ nehariManifold hammersteinCone hammersteinPotential hammersteinOp 0 ⊤ ↔
      u ∈ hammersteinCone ∧ u ≠ 0 ∧ ‖u‖ = hammersteinGlobalMaxPoint (‖u‖⁻¹ • u) := by
  rw [mem_nehariManifold_iff_norm isNondegenerateCone_hammersteinCone
    hasUniqueRadialMax_hammerstein]
  exact and_congr_right fun huK ↦ and_congr_right fun hu0 ↦ by
    rw [radialMaxPoint_hammerstein_eq
      (norm_inv_smul_mem_coneSphere isNondegenerateCone_hammersteinCone huK hu0)]

/-- Uniform positive lower bound $\frac{1}{8} \le \inf_{u \in U_b} \|T(u)\|$ on the Hammerstein
Nehari manifold. -/
theorem one_eighth_le_sInf_norm_hammersteinOp_nehariManifold :
    (1 / 8 : ℝ) ≤ sInf ((fun u ↦ ‖hammersteinOp u‖) ''
      nehariManifold hammersteinCone hammersteinPotential hammersteinOp 0 ⊤) := by
  refine le_csInf
    ((nehariManifold_nonempty isNondegenerateCone_hammersteinCone
      hammersteinPotential hammersteinOp 0 ⊤).image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have huK : u ∈ hammersteinCone := (mem_nehariManifold_hammerstein_iff.mp hu).1
  exact one_eighth_le_norm_hammersteinOp (mem_hammersteinCone_iff.mp huK).1

/-- Condition `(h2)`: strictly positive operator-norm infimum on the Hammerstein Nehari manifold. -/
theorem hasPositiveManifoldInf_hammerstein :
    HasPositiveManifoldInf hammersteinCone hammersteinPotential hammersteinOp 0 ⊤ :=
  hasPositiveManifoldInf_iff.mpr <|
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8)
      one_eighth_le_sInf_norm_hammersteinOp_nehariManifold

/-- Condition `(h3)`: exact ray-zero property `HasRayZeroEqOne` for `hammersteinPotential` on
`hammersteinCone`. -/
theorem hasRayZeroEqOne_hammerstein :
    HasRayZeroEqOne hammersteinCone hammersteinPotential :=
  hasRayZeroEqOne_iff.mpr fun _ hu hu0 t ht hF ↦ hammersteinPotential_ray_eq_one hu hu0 t ht hF

/-- Combined Nehari boundary conditions `HasNehariFixedPointConditions` for `hammersteinOp` and
`hammersteinPotential` on $(0, \infty)$. -/
theorem hasNehariFixedPointConditions_hammerstein :
    HasNehariFixedPointConditions hammersteinCone hammersteinPotential hammersteinOp 0 ⊤ :=
  hasNehariFixedPointConditions_iff.mpr
    (Or.inl ⟨hasPositiveManifoldInf_hammerstein, hasRayZeroEqOne_hammerstein⟩)

/-! ### 3. Main Existence and Localization Theorem for the Hammerstein Integral Equation -/

/-- **Main Theorem of Section 3.2**: the quadratic Hammerstein integral operator `hammersteinOp`
admits a fixed point $u$ in the Nehari manifold $U_b \subseteq K$ solving
$u(t) = \int_0^1 k(t, s) f(u(s))\,ds$ for all $t \in [0, 1]$, localized in $10 < \|u\| < 10^7$, and
attaining the unique global maximum of the radial energy along $v = u / \|u\|$ while a second
positive critical point $0 < t_-(v) < \|u\|$ is a local minimum with negative radial energy. -/
theorem exists_hammerstein_nehari_fixedPt :
    ∃ u ∈ nehariManifold hammersteinCone hammersteinPotential hammersteinOp 0 ⊤,
      u ∈ hammersteinCone ∧
      (10 < ‖u‖ ∧ ‖u‖ < 10 ^ 7) ∧
      hammersteinOp u = u ∧
      (∀ t : Set.Icc (0 : ℝ) 1, u t = ∫ s in (0 : ℝ)..1,
        greenKernel t.1 s * hammersteinQuad (u (Set.projIcc 0 1 zero_le_one s))) ∧
      IsMaxOn (radialEnergy hammersteinPotential hammersteinOp (‖u‖⁻¹ • u)) (Set.Ici 0) ‖u‖ ∧
      IsMaxOn (radialEnergy hammersteinPotential hammersteinOp (‖u‖⁻¹ • u)) (Set.Ioi 0) ‖u‖ ∧
      (0 < hammersteinLocalMinPoint (‖u‖⁻¹ • u) ∧ hammersteinLocalMinPoint (‖u‖⁻¹ • u) < ‖u‖) ∧
      IsLocalMin (radialEnergy hammersteinPotential hammersteinOp (‖u‖⁻¹ • u))
        (hammersteinLocalMinPoint (‖u‖⁻¹ • u)) ∧
      radialEnergy hammersteinPotential hammersteinOp (‖u‖⁻¹ • u)
        (hammersteinLocalMinPoint (‖u‖⁻¹ • u)) < 0 ∧
      0 < radialEnergy hammersteinPotential hammersteinOp (‖u‖⁻¹ • u) ‖u‖ := by
  obtain ⟨u, hu_mem, hfix, hmax_cl, hmax_op⟩ := nehari_fixedPt_in_manifold_of_pointed
    isNondegenerateCone_hammersteinCone hammersteinCone_pointed
    mapsTo_hammersteinOp_hammersteinCone
    (isCompletelyContinuousOn_hammersteinOp.mono (Set.subset_univ _))
    continuous_hammersteinPotential.continuousOn
    hasUniqueRadialMax_hammerstein hasNehariFixedPointConditions_hammerstein
  obtain ⟨huK, hu0, hnorm_eq⟩ := mem_nehariManifold_hammerstein_iff.mp hu_mem
  let v : C(Set.Icc (0 : ℝ) 1, ℝ) := ‖u‖⁻¹ • u
  have hv : v ∈ coneSphere hammersteinCone 1 :=
    norm_inv_smul_mem_coneSphere isNondegenerateCone_hammersteinCone huK hu0
  have hv_norm : ‖u‖ = hammersteinGlobalMaxPoint v := hnorm_eq
  rw [annularInterval_top] at hmax_cl
  rw [openAnnularInterval_top] at hmax_op
  have hbounds : 10 < ‖u‖ ∧ ‖u‖ < 10 ^ 7 := by
    rw [hv_norm]; exact hammersteinGlobalMaxPoint_bounds hv
  have hord : 0 < hammersteinLocalMinPoint v ∧ hammersteinLocalMinPoint v < ‖u‖ := by
    rw [hv_norm]; exact hammersteinLocalMinPoint_pos_and_lt_globalMaxPoint hv
  have hcrit := radialEnergy_hammerstein_critical_values hv
  have hpos : 0 < radialEnergy hammersteinPotential hammersteinOp v ‖u‖ := by
    rw [hv_norm]; exact hcrit.2
  refine ⟨u, hu_mem, huK, hbounds, hfix, fun t ↦ ?_, hmax_cl, hmax_op, hord,
    isLocalMin_radialEnergy_hammersteinLocalMinPoint hv, hcrit.1, hpos⟩
  simpa [hammersteinOp_apply] using (congr_arg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g t) hfix).symm

end Papers.arxiv_2512_05055

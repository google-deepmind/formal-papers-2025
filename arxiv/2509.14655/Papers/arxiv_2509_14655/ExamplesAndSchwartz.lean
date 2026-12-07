module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Preeti Kumari, P. Muthukumar, Jaydeb
   Sarkar, "New norm estimate for composition operators", arXiv:2509.14655 (v2),
   https://arxiv.org/abs/2509.14655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14655.ExactNorms
public import Papers.arxiv_2509_14655.OperatorProperties
public import Papers.arxiv_2509_14655.RKHSComposition
public import Papers.arxiv_2509_14655.SharperEstimates

/-!
# Examples of Sharper Norm Estimates, Lower Bounds, and H. Schwartz's Estimates

Formalizes Section 5 ("Examples") and Section 6 ("H. Schwartz's estimates") of
`arXiv:2509.14655v2`:
- **Example 5.1 (`bddCO.tex:712-747`)**: the lunar domain
  $\Omega = \{z \in \mathbb{D} : |z - 1| > 1/2\}$, unconditional Riemann-mapping existence
  (`example_5_1_riemannMap`) of a biholomorphic $\varphi : \mathbb{D} \to \Omega$ with
  $\varphi(0) = 1/4$, $\|\varphi\|_\infty = 1$, non-innerness, unimodular radial boundary values
  on positive measure, non-compactness of $C_\varphi$, and
  $\text{newNormEstimate}(\varphi) < \text{classicalNormEstimate}(\varphi)$, together with an
  auxiliary affine witness `lunarWitnessMap` (which has $\|\varphi\|_\infty = 3/8 < 1$).
- **Example 5.2 (`bddCO.tex:753-767`)**: the inscribed square domain
  $\Omega = \{z \in \mathbb{C} : |\mathrm{Re} z| < 1/\sqrt{2},\,
  |\mathrm{Im} z| < 1/\sqrt{2}\}$, unconditional Riemann-mapping existence
  (`example_5_2_riemannMap`) with $\varphi(0) = 1/4$, $\|\varphi\|_\infty = 1$, polygonal
  compactness of $C_\varphi$, and strict sharpening
  $\text{newNormEstimate}(\varphi) < \text{classicalNormEstimate}(\varphi)$.
- **Example 5.3 (`bddCO.tex:772-791`)**: Deddens's affine symbol
  $\varphi(z) = \frac{1}{3}(1 + z)$, with $\|\varphi\|_\infty = 2/3$, pointwise denominator
  lower bound $|1 - \overline{\varphi(0)}\varphi(z)| \ge 7/9$, and
  $\|C_\varphi\| \le \text{newNormEstimate}(\varphi) = \frac{6\sqrt{2}}{7} < \sqrt{2} =
  \text{classicalNormEstimate}(\varphi)$.
- **Example 5.4 (`bddCO.tex:797-810`)**: unconditional Riemann-mapping existence
  (`example_5_4_riemannMap`) of a biholomorphic map $\varphi : \mathbb{D} \to \Omega$ into the
  inscribed square domain with $\varphi(0) = \frac{1 + i}{4}$, $\|\varphi\|_\infty = 1$, compact
  $C_\varphi$, $\varphi(0) / |\varphi(0)| = \frac{1 + i}{\sqrt{2}} \in \partial \overline{\Omega}$,
  and $\text{newNormEstimate}(\varphi) = \text{classicalNormEstimate}(\varphi)$.
- **Example 5.5 (`bddCO.tex:815-829`)**: Deddens's boundary-touching symbol
  $\varphi(z) = \frac{1 + z}{2}$, with $\|\varphi\|_\infty = 1$, non-compactness of $C_\varphi$,
  $1 \in \partial(\varphi(\mathbb{D}))$, and
  $\text{newNormEstimate}(\varphi) = \text{classicalNormEstimate}(\varphi) = \sqrt{3}$.
- **Remark 5.6 (`bddCO.tex:842-864`)**: general lower bound
  $(1 - |\varphi(0)|^2)^{-1/2} \le \|C_\varphi\|$, exact norm $\|C_\varphi\| = 1$ when
  $\varphi(0) = 0$, attainment $\|C_c\| = \text{newNormEstimate}(c) = (1 - |c|^2)^{-1/2}$ for
  constant self-maps, Nordgren's inner-function attainment
  $\|C_\varphi\| = \text{newNormEstimate}(\varphi) = \text{classicalNormEstimate}(\varphi)$, and
  Cowen–MacCluer Theorem 9.4 exact norm $\|C_\varphi\| = \sqrt{6 / (3 + \sqrt{5})}$ with the
  strict gap $\|C_\varphi\| < \frac{6\sqrt{2}}{7} < \sqrt{2}$ for Example 5.3.
- **Section 6 (Proposition 6.1, `bddCO.tex:870-907`)**: maximum-modulus characterization
  of $\|\varphi(0)\| < \|\varphi\|_\infty$, Proposition 6.1 comparing the classical Littlewood
  estimate with H. Schwartz's 1969 thesis estimate, and the full inequality chain
  $\|C_\varphi\| \le \text{newNormEstimate}(\varphi) < \text{classicalNormEstimate}(\varphi) <
  \text{schwartzNormEstimate}(\varphi)$ for $\|\varphi\|_\infty < 1$ and $\varphi(0) \ne 0$.

## Source correspondence

- `bddCO.tex:712-747`: Example 5.1.
- `bddCO.tex:753-767`: Example 5.2.
- `bddCO.tex:772-791`: Example 5.3.
- `bddCO.tex:797-810`: Example 5.4.
- `bddCO.tex:815-829`: Example 5.5.
- `bddCO.tex:842-864`: Remark 5.6.
- `bddCO.tex:879-903`: Proposition 6.1 and the four-term chain.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2509_14655

/-! ### General Helpers for Section 5 Examples -/

/-- If the closure of $\varphi(\mathbb{D})$ contains a point $u \in \partial \mathbb{D}$ with
$\|u\| = 1$, then any self-map $\varphi$ of $\mathbb{D}$ satisfies $\|\varphi\|_\infty = 1$
(`bddCO.tex:725, 759`). -/
theorem discSupNorm_eq_one_of_exists_norm_eq_one_mem_closure
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) {u : ℂ} (hu : ‖u‖ = 1)
    (hmem : u ∈ closure (φ '' ball (0 : ℂ) 1)) :
    discSupNorm φ = 1 := by
  refine le_antisymm hφ.discSupNorm_le_one ?_
  by_contra hlt
  push Not at hlt
  have hε : 0 < 1 - discSupNorm φ := sub_pos.mpr hlt
  rcases Metric.mem_closure_iff.mp hmem (1 - discSupNorm φ) hε with ⟨_, ⟨z, hz, rfl⟩, hdist⟩
  rw [dist_eq_norm] at hdist
  have hz_le : ‖φ z‖ ≤ discSupNorm φ := hφ.norm_le_discSupNorm hz
  have hu_le : ‖u‖ ≤ ‖φ z‖ + ‖u - φ z‖ := norm_le_insert' u (φ z)
  linarith

/-- For any $w \in \mathbb{C}$ with $w = 1 / 4$, the unit direction $w / \|w\|$ equals $1$
(`bddCO.tex:727, 761`). -/
theorem div_norm_eq_one_of_eq_one_fourth {w : ℂ} (hw : w = 1 / 4) :
    w / (‖w‖ : ℂ) = 1 := by
  rw [hw]
  have hnorm : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  rw [hnorm]
  norm_num

/-! ### Section 5.1: Example 5.1 (The Lunar Domain) -/

/-- The boundary point $1 \in \partial \mathbb{D}$ does not lie in the closure of the lunar
domain (`bddCO.tex:733`). -/
theorem one_notMem_closure_lunarDomain : (1 : ℂ) ∉ closure lunarDomain := by
  intro hmem
  have hle := half_le_norm_sub_one_of_mem_closure_lunarDomain hmem
  rw [sub_self, norm_zero] at hle
  linarith

/-- The boundary point $1$ does not lie in $\partial \overline{\Omega}$ for the lunar domain
(`bddCO.tex:733`). -/
theorem one_notMem_frontier_closure_lunarDomain :
    (1 : ℂ) ∉ frontier (closure lunarDomain) := by
  intro hmem
  have hcl : (1 : ℂ) ∈ closure lunarDomain := by
    rw [← closure_closure]
    exact frontier_subset_closure hmem
  exact one_notMem_closure_lunarDomain hcl

/-- The point $-1 \in \partial \mathbb{D}$ belongs to the closure of the lunar domain
(`bddCO.tex:718, 725`). -/
theorem neg_one_mem_closure_lunarDomain : (-1 : ℂ) ∈ closure lunarDomain := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r : ℝ := 1 - min (ε / 2) (1 / 2)
  have hr_ge : (1 / 2 : ℝ) ≤ r := by
    dsimp [r]
    have : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  have hr_lt : r < 1 := by
    dsimp [r]
    have : 0 < min (ε / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
    linarith
  refine ⟨-(r : ℂ), ?_, ?_⟩
  · rw [mem_lunarDomain_iff, mem_ball_zero_iff, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    refine ⟨hr_lt, ?_⟩
    have hrew : -(r : ℂ) - 1 = -((r + 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hrew, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [dist_eq_norm]
    have hrew : (-1 : ℂ) - -(r : ℂ) = -((1 - r : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hrew, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hmin : 1 - r ≤ ε / 2 := by
      dsimp [r]
      linarith [min_le_left (ε / 2) (1 / 2)]
    linarith

/-- For any map $\varphi$ sending $\mathbb{D}$ into `lunarDomain`,
$1 \notin \overline{\varphi(\mathbb{D})}$ (`bddCO.tex:733`). -/
theorem one_notMem_closure_image_of_mapsTo_lunarDomain
    {φ : ℂ → ℂ} (hφ_lunar : MapsTo φ (ball (0 : ℂ) 1) lunarDomain) :
    (1 : ℂ) ∉ closure (φ '' ball (0 : ℂ) 1) :=
  fun hmem ↦ one_notMem_closure_lunarDomain (closure_mono hφ_lunar.image_subset hmem)

/-- Example 5.1 (`bddCO.tex:712-737`): if $\varphi$ is analytic on $\mathbb{D}$,
maps $\mathbb{D}$ into `lunarDomain`, and satisfies $\varphi(0) = 1/4$, then
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  < \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$ -/
theorem newNormEstimate_lt_classicalNormEstimate_of_mapsTo_lunarDomain
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_lunar : MapsTo φ (ball (0 : ℂ) 1) lunarDomain) (hφ0 : φ 0 = 1 / 4) :
    newNormEstimate φ < classicalNormEstimate φ := by
  have hφ : IsDiscSelfMap φ := isDiscSelfMap_of_mapsTo_lunarDomain hφ_diff hφ_lunar
  rw [newNormEstimate_lt_classicalNormEstimate_iff_not_mem_closure hφ]
  refine ⟨by rw [hφ0]; norm_num, ?_⟩
  rw [div_norm_eq_one_of_eq_one_fourth hφ0]
  exact one_notMem_closure_image_of_mapsTo_lunarDomain hφ_lunar

/-- Example 5.1 supremum norm (`bddCO.tex:725, 731`): if $\varphi$ is an analytic self-map of
$\mathbb{D}$ into `lunarDomain` with $\overline{\varphi(\mathbb{D})} = \overline{\Omega}$, then
$\|\varphi\|_\infty = 1$. -/
theorem discSupNorm_eq_one_of_closure_image_eq_closure_lunarDomain
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_lunar : MapsTo φ (ball (0 : ℂ) 1) lunarDomain)
    (hclos : closure (φ '' ball (0 : ℂ) 1) = closure lunarDomain) :
    discSupNorm φ = 1 := by
  have hφ : IsDiscSelfMap φ := isDiscSelfMap_of_mapsTo_lunarDomain hφ_diff hφ_lunar
  refine discSupNorm_eq_one_of_exists_norm_eq_one_mem_closure hφ (u := -1) (by simp) ?_
  rw [hclos]
  exact neg_one_mem_closure_lunarDomain

/-- Explicit non-constant analytic witness $\varphi(z) = \frac{1}{4} + \frac{1}{8} z$ mapping
$\mathbb{D}$ into both `lunarDomain` and `inscribedSquareDomain` with $\varphi(0) = 1/4$. -/
noncomputable def lunarWitnessMap (z : ℂ) : ℂ :=
  (1 / 4 : ℂ) + (1 / 8 : ℂ) * z

/-- Definitional equation for `lunarWitnessMap`. -/
theorem lunarWitnessMap_def (z : ℂ) :
    lunarWitnessMap z = (1 / 4 : ℂ) + (1 / 8 : ℂ) * z := by
  rfl

/-- Evaluation of `lunarWitnessMap` at $0$. -/
@[simp, grind =]
theorem lunarWitnessMap_zero : lunarWitnessMap 0 = 1 / 4 := by
  simp [lunarWitnessMap_def]

/-- `lunarWitnessMap` is analytic on $\mathbb{D}$. -/
theorem differentiableOn_lunarWitnessMap :
    DifferentiableOn ℂ lunarWitnessMap (ball (0 : ℂ) 1) := by
  have hfun : lunarWitnessMap = fun z : ℂ ↦ (1 / 4 : ℂ) + (1 / 8 : ℂ) * z := by
    ext z
    exact lunarWitnessMap_def z
  rw [hfun]
  fun_prop

/-- `lunarWitnessMap` maps $\mathbb{D}$ into `lunarDomain`. -/
theorem mapsTo_lunarWitnessMap_lunarDomain :
    MapsTo lunarWitnessMap (ball (0 : ℂ) 1) lunarDomain := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnorm8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  have hnorm4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  rw [mem_lunarDomain_iff, mem_ball_zero_iff, lunarWitnessMap_def]
  refine ⟨?_, ?_⟩
  · calc ‖(1 / 4 : ℂ) + (1 / 8 : ℂ) * z‖
        ≤ ‖(1 / 4 : ℂ)‖ + ‖(1 / 8 : ℂ) * z‖ := norm_add_le _ _
      _ = 1 / 4 + 1 / 8 * ‖z‖ := by rw [norm_mul, hnorm4, hnorm8]
      _ < 1 / 4 + 1 / 8 * 1 := by linarith
      _ < 1 := by norm_num
  · have hrew : (1 / 4 : ℂ) + (1 / 8 : ℂ) * z - 1 = -((3 / 4 : ℂ) - (1 / 8 : ℂ) * z) := by ring
    have hnorm34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by
      rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    rw [hrew, norm_neg]
    have htri := norm_sub_norm_le (3 / 4 : ℂ) ((1 / 8 : ℂ) * z)
    rw [hnorm34, norm_mul, hnorm8] at htri
    linarith

/-- Concrete non-vacuity instance of Example 5.1 for `lunarWitnessMap` (note that this auxiliary
affine map has $\|\varphi\|_\infty = 3/8 < 1$, unlike the Riemann map `example_5_1_riemannMap`). -/
theorem newNormEstimate_lunarWitnessMap_lt_classicalNormEstimate :
    newNormEstimate lunarWitnessMap < classicalNormEstimate lunarWitnessMap :=
  newNormEstimate_lt_classicalNormEstimate_of_mapsTo_lunarDomain
    differentiableOn_lunarWitnessMap mapsTo_lunarWitnessMap_lunarDomain lunarWitnessMap_zero

/-- Exact supremum norm of the auxiliary affine witness `lunarWitnessMap`:
`discSupNorm lunarWitnessMap = 3 / 8`. -/
theorem discSupNorm_lunarWitnessMap : discSupNorm lunarWitnessMap = 3 / 8 := by
  have hfun : lunarWitnessMap = monomialPlusConst 1 (1 / 8) (1 / 4) := by
    ext z
    simp [lunarWitnessMap_def, monomialPlusConst_apply]
    ring
  rw [hfun, discSupNorm_monomialPlusConst Nat.zero_lt_one]
  have h8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
  have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h8, h4]
  norm_num

/-- Unconditional **Example 5.1 (`bddCO.tex:712-747`)**: there exists a
biholomorphic map $\varphi : \mathbb{D} \to \Omega$ onto `lunarDomain` with $\varphi(0) = 1/4$ such
that $\overline{\varphi(\mathbb{D})} = \overline{\Omega}$, $\|\varphi\|_\infty = 1$, $\varphi$ is
not an inner function, $|\varphi(e^{it})| = 1$ on a subset of $\mathbb{T}$ of positive Lebesgue
measure, $C_\varphi$ is non-compact on $H^2(\mathbb{D})$, and
$\text{newNormEstimate}(\varphi) < \text{classicalNormEstimate}(\varphi)$. -/
theorem example_5_1_riemannMap :
    ∃ φ : ℂ → ℂ, ∃ hφ : IsDiscSelfMap φ,
      BijOn φ (ball (0 : ℂ) 1) lunarDomain ∧
      DifferentiableOn ℂ (Function.invFunOn φ (ball (0 : ℂ) 1)) lunarDomain ∧
      φ 0 = 1 / 4 ∧
      closure (φ '' ball (0 : ℂ) 1) = closure lunarDomain ∧
      discSupNorm φ = 1 ∧
      ¬ Complex.IsInnerFunction φ ∧
      0 < Complex.unitCircleMeasure {ξ : ℂ | ‖Complex.innerRadialMap φ ξ‖ = 1} ∧
      ¬ IsCompactOperator (discCompositionOp φ hφ) ∧
      newNormEstimate φ < classicalNormEstimate φ := by
  obtain ⟨φ, hφ_diff, hφ_bij, hinv_diff, hφ0⟩ :=
    exists_riemannMap_lunarDomain one_fourth_mem_lunarDomain
  let hφ : IsDiscSelfMap φ := isDiscSelfMap_of_mapsTo_lunarDomain hφ_diff hφ_bij.mapsTo
  have hclos : closure (φ '' ball (0 : ℂ) 1) = closure lunarDomain := by
    rw [hφ_bij.image_eq]
  refine ⟨φ, hφ, hφ_bij, hinv_diff, hφ0, hclos,
    discSupNorm_eq_one_of_closure_image_eq_closure_lunarDomain hφ_diff hφ_bij.mapsTo hclos,
    not_isInnerFunction_of_bijOn_lunarDomain hφ_bij,
    unitCircleMeasure_norm_innerRadialMap_eq_one_pos_of_bijOn_lunarDomain hφ_diff hφ_bij,
    not_isCompactOperator_discCompositionOp_of_bijOn_lunarDomain hφ_diff hφ_bij,
    newNormEstimate_lt_classicalNormEstimate_of_mapsTo_lunarDomain hφ_diff hφ_bij.mapsTo hφ0⟩

/-! ### Section 5.2 & 5.4: Examples 5.2 and 5.4 (The Inscribed Square Domain) -/

/-- The closure of `inscribedSquareDomain` is the closed square
$\{z \in \mathbb{C} : |\mathrm{Re} z| \le 1/\sqrt{2},\,
|\mathrm{Im} z| \le 1/\sqrt{2}\}$ (`bddCO.tex:754, 804`). -/
theorem closure_inscribedSquareDomain :
    closure inscribedSquareDomain =
      {z : ℂ | |z.re| ≤ 1 / Real.sqrt 2 ∧ |z.im| ≤ 1 / Real.sqrt 2} := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal
      (fun z hz ↦ ⟨(mem_inscribedSquareDomain_iff.mp hz).1.le,
        (mem_inscribedSquareDomain_iff.mp hz).2.le⟩) ?_
    exact (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (2 * (‖z‖ + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let t : ℝ := 1 - δ
    have ht_pos : 0 < t := sub_pos.mpr hδ_lt_one
    have ht_lt_one : t < 1 := sub_lt_self 1 hδ_pos
    have hinv_pos : 0 < 1 / Real.sqrt 2 := by positivity
    refine ⟨(t : ℂ) * z, ?_, ?_⟩
    · rw [mem_inscribedSquareDomain_iff]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_im, add_zero, abs_mul, abs_of_pos ht_pos]
      refine ⟨?_, ?_⟩
      · calc t * |z.re| ≤ t * (1 / Real.sqrt 2) :=
              mul_le_mul_of_nonneg_left hz.1 ht_pos.le
          _ < 1 * (1 / Real.sqrt 2) :=
              mul_lt_mul_of_pos_right ht_lt_one hinv_pos
          _ = 1 / Real.sqrt 2 := one_mul _
      · calc t * |z.im| ≤ t * (1 / Real.sqrt 2) :=
              mul_le_mul_of_nonneg_left hz.2 ht_pos.le
          _ < 1 * (1 / Real.sqrt 2) :=
              mul_lt_mul_of_pos_right ht_lt_one hinv_pos
          _ = 1 / Real.sqrt 2 := one_mul _
    · rw [dist_eq_norm]
      have hdiff : z - (t : ℂ) * z = (δ : ℂ) * z := by
        dsimp [t]
        push_cast
        ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have hδ_le : δ ≤ ε / (2 * (‖z‖ + 1)) := min_le_right _ _
      have h1 : δ * ‖z‖ ≤ (ε / (2 * (‖z‖ + 1))) * ‖z‖ :=
        mul_le_mul_of_nonneg_right hδ_le (norm_nonneg z)
      have h2 : (ε / (2 * (‖z‖ + 1))) * ‖z‖ < (ε / (2 * (‖z‖ + 1))) * (2 * (‖z‖ + 1)) := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        linarith [norm_nonneg z]
      have h3 : (ε / (2 * (‖z‖ + 1))) * (2 * (‖z‖ + 1)) = ε :=
        div_mul_cancel₀ ε (by positivity)
      linarith

/-- The point $1 \in \partial \mathbb{D}$ does not belong to the closure of
`inscribedSquareDomain` (`bddCO.tex:761`). -/
theorem one_notMem_closure_inscribedSquareDomain :
    (1 : ℂ) ∉ closure inscribedSquareDomain := by
  rw [closure_inscribedSquareDomain]
  rintro ⟨hre, _⟩
  simp only [Complex.one_re, abs_one] at hre
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hsqrt
  linarith

/-- The upper-right vertex $\frac{1 + i}{\sqrt{2}}$ of the inscribed square (`bddCO.tex:754,
804`). -/
noncomputable def inscribedSquareVertex : ℂ :=
  (1 + Complex.I) / (Real.sqrt 2 : ℂ)

/-- Definitional equation for `inscribedSquareVertex`. -/
theorem inscribedSquareVertex_def :
    inscribedSquareVertex = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rfl

/-- Real part of `inscribedSquareVertex`. -/
@[simp, grind =]
theorem inscribedSquareVertex_re : inscribedSquareVertex.re = 1 / Real.sqrt 2 := by
  suffices Real.sqrt 2 * 2⁻¹ = (Real.sqrt 2)⁻¹ by
    simpa [inscribedSquareVertex_def, div_eq_mul_inv]
  apply mul_right_cancel₀ (by positivity : Real.sqrt 2 ≠ 0)
  rw [inv_mul_cancel₀ (by positivity), mul_right_comm, Real.mul_self_sqrt (by norm_num),
    mul_inv_cancel₀ (by norm_num)]

/-- Imaginary part of `inscribedSquareVertex`. -/
@[simp, grind =]
theorem inscribedSquareVertex_im : inscribedSquareVertex.im = 1 / Real.sqrt 2 := by
  suffices Real.sqrt 2 * 2⁻¹ = (Real.sqrt 2)⁻¹ by
    simpa [inscribedSquareVertex_def, div_eq_mul_inv]
  apply mul_right_cancel₀ (by positivity : Real.sqrt 2 ≠ 0)
  rw [inv_mul_cancel₀ (by positivity), mul_right_comm, Real.mul_self_sqrt (by norm_num),
    mul_inv_cancel₀ (by norm_num)]

/-- The vertex $\frac{1 + i}{\sqrt{2}}$ lies on the unit circle $\partial \mathbb{D}$. -/
theorem norm_inscribedSquareVertex : ‖inscribedSquareVertex‖ = 1 := by
  have hsq : ‖inscribedSquareVertex‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, inscribedSquareVertex_re,
      inscribedSquareVertex_im]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 1 / Real.sqrt 2 * (1 / Real.sqrt 2)
        = 2 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 := by rw [h2]; norm_num
  nlinarith [norm_nonneg inscribedSquareVertex]

/-- The vertex $\frac{1 + i}{\sqrt{2}}$ belongs to the closure of `inscribedSquareDomain`
(`bddCO.tex:754, 804`). -/
theorem inscribedSquareVertex_mem_closure :
    inscribedSquareVertex ∈ closure inscribedSquareDomain := by
  rw [closure_inscribedSquareDomain]
  refine ⟨?_, ?_⟩
  · rw [inscribedSquareVertex_re, abs_of_pos (by positivity)]
  · rw [inscribedSquareVertex_im, abs_of_pos (by positivity)]

/-- The vertex $\frac{1 + i}{\sqrt{2}}$ belongs to $\partial \overline{\Omega}$ for
$\Omega = \text{inscribedSquareDomain}$ (`bddCO.tex:804`). -/
theorem inscribedSquareVertex_mem_frontier_closure :
    inscribedSquareVertex ∈ frontier (closure inscribedSquareDomain) := by
  rw [frontier, closure_closure, Set.mem_sdiff]
  refine ⟨inscribedSquareVertex_mem_closure, fun hint ↦ ?_⟩
  have hsub : closure inscribedSquareDomain ⊆ closedBall (0 : ℂ) 1 := by
    refine closure_minimal ?_ isClosed_closedBall
    intro z hz
    exact ball_subset_closedBall (inscribedSquareDomain_subset_ball hz)
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨ε, hε, hball⟩
  let w : ℂ := ((1 + ε / 2 : ℝ) : ℂ) * inscribedSquareVertex
  have hw_ball : w ∈ ball inscribedSquareVertex ε := by
    rw [mem_ball, dist_eq_norm]
    have hdiff : w - inscribedSquareVertex = ((ε / 2 : ℝ) : ℂ) * inscribedSquareVertex := by
      dsimp [w]
      push_cast
      ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_inscribedSquareVertex, mul_one]
    linarith
  have hw_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hsub (hball hw_ball))
  have hw_norm : ‖w‖ = 1 + ε / 2 := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_inscribedSquareVertex, mul_one]
  linarith

/-- For any map $\varphi$ sending $\mathbb{D}$ into `inscribedSquareDomain`,
$1 \notin \overline{\varphi(\mathbb{D})}$ (`bddCO.tex:761`). -/
theorem one_notMem_closure_image_of_mapsTo_inscribedSquareDomain
    {φ : ℂ → ℂ} (hφ_sq : MapsTo φ (ball (0 : ℂ) 1) inscribedSquareDomain) :
    (1 : ℂ) ∉ closure (φ '' ball (0 : ℂ) 1) :=
  fun hmem ↦ one_notMem_closure_inscribedSquareDomain (closure_mono hφ_sq.image_subset hmem)

/-- Example 5.2 (`bddCO.tex:753-767`): if $\varphi$ is analytic on
$\mathbb{D}$, maps $\mathbb{D}$ into `inscribedSquareDomain`, and satisfies
$\varphi(0) = 1/4$, then
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  < \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$ -/
theorem newNormEstimate_lt_classicalNormEstimate_of_mapsTo_inscribedSquareDomain
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_sq : MapsTo φ (ball (0 : ℂ) 1) inscribedSquareDomain) (hφ0 : φ 0 = 1 / 4) :
    newNormEstimate φ < classicalNormEstimate φ := by
  have hφ : IsDiscSelfMap φ := isDiscSelfMap_of_mapsTo_inscribedSquareDomain hφ_diff hφ_sq
  rw [newNormEstimate_lt_classicalNormEstimate_iff_not_mem_closure hφ]
  refine ⟨by rw [hφ0]; norm_num, ?_⟩
  rw [div_norm_eq_one_of_eq_one_fourth hφ0]
  exact one_notMem_closure_image_of_mapsTo_inscribedSquareDomain hφ_sq

/-- Example 5.2 supremum norm (`bddCO.tex:759`): if $\varphi$ is an analytic self-map of
$\mathbb{D}$ into `inscribedSquareDomain` with
$\overline{\varphi(\mathbb{D})} = \overline{\Omega}$, then $\|\varphi\|_\infty = 1$. -/
theorem discSupNorm_eq_one_of_closure_image_eq_closure_inscribedSquareDomain
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_sq : MapsTo φ (ball (0 : ℂ) 1) inscribedSquareDomain)
    (hclos : closure (φ '' ball (0 : ℂ) 1) = closure inscribedSquareDomain) :
    discSupNorm φ = 1 := by
  have hφ : IsDiscSelfMap φ := isDiscSelfMap_of_mapsTo_inscribedSquareDomain hφ_diff hφ_sq
  refine discSupNorm_eq_one_of_exists_norm_eq_one_mem_closure hφ
    norm_inscribedSquareVertex ?_
  rw [hclos]
  exact inscribedSquareVertex_mem_closure

/-- `lunarWitnessMap` also maps $\mathbb{D}$ into `inscribedSquareDomain`, providing a concrete
non-vacuous witness for Example 5.2. -/
theorem mapsTo_lunarWitnessMap_inscribedSquareDomain :
    MapsTo lunarWitnessMap (ball (0 : ℂ) 1) inscribedSquareDomain := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnorm8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  have hnorm4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  have hw_lt : ‖lunarWitnessMap z‖ < 1 / 2 := by
    rw [lunarWitnessMap_def]
    calc ‖(1 / 4 : ℂ) + (1 / 8 : ℂ) * z‖
        ≤ ‖(1 / 4 : ℂ)‖ + ‖(1 / 8 : ℂ) * z‖ := norm_add_le _ _
      _ = 1 / 4 + 1 / 8 * ‖z‖ := by rw [norm_mul, hnorm4, hnorm8]
      _ < 1 / 4 + 1 / 8 * 1 := by linarith
      _ < 1 / 2 := by norm_num
  have hhalf_lt : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [mem_inscribedSquareDomain_iff]
  exact ⟨(Complex.abs_re_le_norm _).trans_lt (hw_lt.trans hhalf_lt),
    (Complex.abs_im_le_norm _).trans_lt (hw_lt.trans hhalf_lt)⟩

/-- Unconditional **Example 5.2 (`bddCO.tex:753-767`)**: there exists a
biholomorphic map $\varphi : \mathbb{D} \to \Omega$ onto `inscribedSquareDomain` with
$\varphi(0) = 1/4$ such that $\overline{\varphi(\mathbb{D})} = \overline{\Omega}$,
$\|\varphi\|_\infty = 1$, $C_\varphi$ is compact on $H^2(\mathbb{D})$, and
$\text{newNormEstimate}(\varphi) < \text{classicalNormEstimate}(\varphi)$. -/
theorem example_5_2_riemannMap :
    ∃ φ : ℂ → ℂ, ∃ hφ : IsDiscSelfMap φ,
      BijOn φ (ball (0 : ℂ) 1) inscribedSquareDomain ∧
      DifferentiableOn ℂ (Function.invFunOn φ (ball (0 : ℂ) 1)) inscribedSquareDomain ∧
      φ 0 = 1 / 4 ∧
      closure (φ '' ball (0 : ℂ) 1) = closure inscribedSquareDomain ∧
      discSupNorm φ = 1 ∧
      IsCompactOperator (discCompositionOp φ hφ) ∧
      newNormEstimate φ < classicalNormEstimate φ := by
  obtain ⟨φ, hφ_diff, hφ_bij, hinv_diff, hφ0⟩ :=
    exists_riemannMap_inscribedSquareDomain one_fourth_mem_inscribedSquareDomain
  let hφ : IsDiscSelfMap φ := isDiscSelfMap_of_mapsTo_inscribedSquareDomain hφ_diff hφ_bij.mapsTo
  have hclos : closure (φ '' ball (0 : ℂ) 1) = closure inscribedSquareDomain := by
    rw [hφ_bij.image_eq]
  exact ⟨φ, hφ, hφ_bij, hinv_diff, hφ0, hclos,
    discSupNorm_eq_one_of_closure_image_eq_closure_inscribedSquareDomain hφ_diff hφ_bij.mapsTo
      hclos,
    isCompactOperator_discCompositionOp_of_mapsTo_inscribedSquareDomain hφ_diff hφ_bij.mapsTo,
    newNormEstimate_lt_classicalNormEstimate_of_mapsTo_inscribedSquareDomain hφ_diff hφ_bij.mapsTo
      hφ0⟩

/-- For $w = \frac{1 + i}{4}$, the unit direction $w / \|w\|$ equals the vertex
$\frac{1 + i}{\sqrt{2}}$ (`bddCO.tex:800, 804`). -/
theorem div_norm_eq_inscribedSquareVertex_of_eq_one_add_I_div_four
    {w : ℂ} (hw : w = (1 + Complex.I) / 4) :
    w / (‖w‖ : ℂ) = inscribedSquareVertex := by
  rw [hw]
  have hnorm_num : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  have hnorm : ‖(1 + Complex.I) / (4 : ℂ)‖ = Real.sqrt 2 / 4 := by
    rw [norm_div, hnorm_num, Complex.norm_ofNat]
  rw [hnorm, inscribedSquareVertex_def]
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast
  field_simp [hsqrt_ne]

/-- Example 5.4 (`bddCO.tex:797-810`): if $\varphi$ is an analytic map from $\mathbb{D}$ into
`inscribedSquareDomain` with $\overline{\varphi(\mathbb{D})} = \overline{\Omega}$ and
$\varphi(0) = \frac{1 + i}{4}$, then
$\frac{\varphi(0)}{|\varphi(0)|} = \frac{1 + i}{\sqrt{2}} \in \partial \overline{\Omega}$ and
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  = \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$ -/
theorem newNormEstimate_eq_classicalNormEstimate_of_mapsTo_inscribedSquareDomain_diag
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_sq : MapsTo φ (ball (0 : ℂ) 1) inscribedSquareDomain)
    (hclos : closure (φ '' ball (0 : ℂ) 1) = closure inscribedSquareDomain)
    (hφ0 : φ 0 = (1 + Complex.I) / 4) :
    newNormEstimate φ = classicalNormEstimate φ := by
  have hφ : IsDiscSelfMap φ := isDiscSelfMap_of_mapsTo_inscribedSquareDomain hφ_diff hφ_sq
  rw [newNormEstimate_eq_classicalNormEstimate_iff_frontier_closure hφ]
  refine Or.inr ?_
  rw [hclos, div_norm_eq_inscribedSquareVertex_of_eq_one_add_I_div_four hφ0]
  exact inscribedSquareVertex_mem_frontier_closure

/-- Unconditional **Example 5.4 (`bddCO.tex:797-810`)**: there exists a biholomorphic map
$\varphi : \mathbb{D} \to \Omega$ onto `inscribedSquareDomain` with
$\varphi(0) = \frac{1 + i}{4}$ such that $\overline{\varphi(\mathbb{D})} = \overline{\Omega}$,
$\|\varphi\|_\infty = 1$, $C_\varphi$ is compact on $H^2(\mathbb{D})$, and
$\text{newNormEstimate}(\varphi) = \text{classicalNormEstimate}(\varphi)$. -/
theorem example_5_4_riemannMap :
    ∃ φ : ℂ → ℂ, ∃ hφ : IsDiscSelfMap φ,
      BijOn φ (ball (0 : ℂ) 1) inscribedSquareDomain ∧
      DifferentiableOn ℂ (Function.invFunOn φ (ball (0 : ℂ) 1)) inscribedSquareDomain ∧
      φ 0 = (1 + Complex.I) / 4 ∧
      closure (φ '' ball (0 : ℂ) 1) = closure inscribedSquareDomain ∧
      discSupNorm φ = 1 ∧
      IsCompactOperator (discCompositionOp φ hφ) ∧
      newNormEstimate φ = classicalNormEstimate φ := by
  obtain ⟨φ, hφ_diff, hφ_bij, hinv_diff, hφ0⟩ :=
    exists_riemannMap_inscribedSquareDomain one_add_I_div_four_mem_inscribedSquareDomain
  let hφ : IsDiscSelfMap φ := isDiscSelfMap_of_mapsTo_inscribedSquareDomain hφ_diff hφ_bij.mapsTo
  have hclos : closure (φ '' ball (0 : ℂ) 1) = closure inscribedSquareDomain := by
    rw [hφ_bij.image_eq]
  exact ⟨φ, hφ, hφ_bij, hinv_diff, hφ0, hclos,
    discSupNorm_eq_one_of_closure_image_eq_closure_inscribedSquareDomain hφ_diff hφ_bij.mapsTo
      hclos,
    isCompactOperator_discCompositionOp_of_mapsTo_inscribedSquareDomain hφ_diff hφ_bij.mapsTo,
    newNormEstimate_eq_classicalNormEstimate_of_mapsTo_inscribedSquareDomain_diag hφ_diff
      hφ_bij.mapsTo hclos hφ0⟩

/-! ### Section 5.3 & 5.5: Examples 5.3 and 5.5 (Deddens's Affine Self-Maps) -/

/-- Deddens's symbol $\varphi(z) = \frac{1}{3}(1 + z)$ of Example 5.3 agrees with
`monomialPlusConst 1 (1 / 3) (1 / 3)` (`bddCO.tex:775`). -/
theorem deddensThirdMap_eq_monomialPlusConst :
    deddensThirdMap = monomialPlusConst 1 (1 / 3) (1 / 3) := by
  ext z
  simp [deddensThirdMap_apply, monomialPlusConst_apply]
  ring

/-- Value of `deddensThirdMap` at $0$. -/
@[grind =]
theorem deddensThirdMap_zero : deddensThirdMap 0 = 1 / 3 := by
  simp [deddensThirdMap_apply]

private theorem norm_one_third_complex : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]

/-- Supremum norm of `deddensThirdMap` on $\mathbb{D}$:
$\|\varphi\|_\infty = 2/3$ (`bddCO.tex:777`). -/
theorem discSupNorm_deddensThirdMap : discSupNorm deddensThirdMap = 2 / 3 := by
  rw [deddensThirdMap_eq_monomialPlusConst, discSupNorm_monomialPlusConst Nat.zero_lt_one,
    norm_one_third_complex]
  norm_num

/-- Pointwise denominator lower bound in Example 5.3 (`bddCO.tex:779`): for all
$z \in \mathbb{D}$,
$$|1 - \overline{\varphi(0)}\varphi(z)| \ge \frac{7}{9}.$$ -/
theorem seven_ninths_le_norm_one_sub_conj_mul_deddensThirdMap
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (7 / 9 : ℝ) ≤ ‖1 - starRingEnd ℂ (deddensThirdMap 0) * deddensThirdMap z‖ := by
  have h := isDiscSelfMap_deddensThirdMap.one_sub_norm_zero_mul_discSupNorm_le_norm_one_sub_conj_mul
    hz
  have h1 : 1 - ‖deddensThirdMap 0‖ * discSupNorm deddensThirdMap = 7 / 9 := by
    rw [deddensThirdMap_zero, norm_one_third_complex, discSupNorm_deddensThirdMap]
    norm_num
  linarith

/-- Exact value of the new norm estimate for `deddensThirdMap` (`bddCO.tex:783`):
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  = \frac{6\sqrt{2}}{7}.$$ -/
theorem newNormEstimate_deddensThirdMap :
    newNormEstimate deddensThirdMap = 6 * Real.sqrt 2 / 7 := by
  have hself : IsDiscSelfMap (monomialPlusConst 1 (1 / 3) (1 / 3)) := by
    rw [← deddensThirdMap_eq_monomialPlusConst]
    exact isDiscSelfMap_deddensThirdMap
  rw [deddensThirdMap_eq_monomialPlusConst,
    newNormEstimate_monomialPlusConst Nat.zero_lt_one hself]
  have hmul : ‖(1 / 3 : ℂ) * (1 / 3 : ℂ)‖ = 1 / 9 := by
    rw [norm_mul, norm_one_third_complex]
    norm_num
  rw [norm_one_third_complex, hmul]
  have hnum : (1 : ℝ) - (1 / 3) ^ 2 = (2 / 3) ^ 2 * 2 := by ring
  rw [hnum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring

/-- Exact value of the classical Littlewood estimate for `deddensThirdMap` (`bddCO.tex:788`):
$$\sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}} = \sqrt{2}.$$ -/
theorem classicalNormEstimate_deddensThirdMap :
    classicalNormEstimate deddensThirdMap = Real.sqrt 2 := by
  rw [classicalNormEstimate_def, deddensThirdMap_zero, norm_one_third_complex]
  norm_num

/-- Operator norm bound in Example 5.3 (`bddCO.tex:787`):
$$\|C_\varphi\| \le \frac{6\sqrt{2}}{7}.$$ -/
theorem norm_discCompositionOp_deddensThirdMap_le :
    ‖discCompositionOp deddensThirdMap isDiscSelfMap_deddensThirdMap‖ ≤
      6 * Real.sqrt 2 / 7 := by
  rw [← newNormEstimate_deddensThirdMap]
  exact norm_discCompositionOp_le_newNormEstimate isDiscSelfMap_deddensThirdMap

/-- Numerical comparison in Example 5.3 (`bddCO.tex:788`):
$$\frac{6\sqrt{2}}{7} < \sqrt{2}.$$ -/
theorem six_mul_sqrt_two_div_seven_lt_sqrt_two :
    6 * Real.sqrt 2 / 7 < Real.sqrt 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Strict sharpening in Example 5.3 (`bddCO.tex:788`):
$$\text{newNormEstimate}(\text{deddensThirdMap}) <
  \text{classicalNormEstimate}(\text{deddensThirdMap}).$$ -/
theorem newNormEstimate_deddensThirdMap_lt_classicalNormEstimate :
    newNormEstimate deddensThirdMap < classicalNormEstimate deddensThirdMap := by
  rw [newNormEstimate_deddensThirdMap, classicalNormEstimate_deddensThirdMap]
  exact six_mul_sqrt_two_div_seven_lt_sqrt_two

/-- Deddens's symbol $\varphi(z) = \frac{1 + z}{2}$ of Example 5.5 agrees with
`monomialPlusConst 1 (1 / 2) (1 / 2)` (`bddCO.tex:818`). -/
theorem deddensHalfMap_eq_monomialPlusConst :
    deddensHalfMap = monomialPlusConst 1 (1 / 2) (1 / 2) := by
  ext z
  simp [deddensHalfMap_apply, monomialPlusConst_apply]
  ring

/-- Value of `deddensHalfMap` at $0$. -/
@[grind =]
theorem deddensHalfMap_zero : deddensHalfMap 0 = 1 / 2 := by
  simp [deddensHalfMap_apply]

private theorem norm_one_half_complex : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]

/-- Supremum norm of `deddensHalfMap` on $\mathbb{D}$:
$\|\varphi\|_\infty = 1$ (`bddCO.tex:818`). -/
theorem discSupNorm_deddensHalfMap : discSupNorm deddensHalfMap = 1 := by
  rw [deddensHalfMap_eq_monomialPlusConst, discSupNorm_monomialPlusConst Nat.zero_lt_one,
    norm_one_half_complex]
  norm_num

/-- In Example 5.5, $\frac{\varphi(0)}{|\varphi(0)|} = 1 \in \partial(\varphi(\mathbb{D}))$
(`bddCO.tex:822`). -/
theorem one_mem_frontier_image_deddensHalfMap :
    (1 : ℂ) ∈ frontier (deddensHalfMap '' ball (0 : ℂ) 1) := by
  rw [deddensHalfMap_eq_monomialPlusConst,
    frontier_image_monomialPlusConst_ball Nat.zero_lt_one (by norm_num) (1 / 2),
    mem_sphere, dist_eq_norm, norm_one_half_complex]
  have hsub : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
  rw [hsub, norm_one_half_complex]

/-- Example 5.5 (`bddCO.tex:815-829`): for $\varphi(z) = \frac{1 + z}{2}$, the new and classical
norm estimates coincide. -/
theorem newNormEstimate_deddensHalfMap_eq_classicalNormEstimate :
    newNormEstimate deddensHalfMap = classicalNormEstimate deddensHalfMap := by
  rw [newNormEstimate_eq_classicalNormEstimate_iff_frontier isDiscSelfMap_deddensHalfMap]
  refine Or.inr ?_
  have hdiv : deddensHalfMap 0 / (‖deddensHalfMap 0‖ : ℂ) = 1 := by
    rw [deddensHalfMap_zero, norm_one_half_complex]
    norm_num
  rw [hdiv]
  exact one_mem_frontier_image_deddensHalfMap

/-- Exact value of the classical Littlewood estimate for `deddensHalfMap`:
$$\sqrt{\frac{1 + 1/2}{1 - 1/2}} = \sqrt{3}.$$ -/
theorem classicalNormEstimate_deddensHalfMap :
    classicalNormEstimate deddensHalfMap = Real.sqrt 3 := by
  rw [classicalNormEstimate_def, deddensHalfMap_zero, norm_one_half_complex]
  norm_num

/-- Exact value of the new norm estimate for `deddensHalfMap`:
$$\text{newNormEstimate}(\text{deddensHalfMap}) = \sqrt{3}.$$ -/
theorem newNormEstimate_deddensHalfMap :
    newNormEstimate deddensHalfMap = Real.sqrt 3 := by
  rw [newNormEstimate_deddensHalfMap_eq_classicalNormEstimate,
    classicalNormEstimate_deddensHalfMap]

/-! ### Section 5.6: Remark 5.6, General Lower Bound, and Constant Self-Maps -/

/-- General reproducing-kernel lower bound on $\|C_\varphi\|$ (Cowen–MacCluer Corollary 3.7,
`bddCO.tex:845`): for every analytic self-map $\varphi$ of $\mathbb{D}$,
$$\frac{1}{\sqrt{1 - |\varphi(0)|^2}} \le \|C_\varphi\|.$$ -/
theorem inv_sqrt_one_sub_norm_zero_sq_le_norm_discCompositionOp
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    (Real.sqrt (1 - ‖φ 0‖ ^ 2))⁻¹ ≤ ‖discCompositionOp φ hφ‖ := by
  let w0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hk0_norm : ‖TauCeti.HardySpace.reproducingKernel w0‖ = 1 := by
    rw [TauCeti.HardySpace.norm_reproducingKernel]
    simp [w0]
  have hadj := adjoint_discCompositionOp_reproducingKernel hφ w0
  have hle :
      ‖(discCompositionOp φ hφ).adjoint (TauCeti.HardySpace.reproducingKernel w0)‖ ≤
        ‖(discCompositionOp φ hφ).adjoint‖ * ‖TauCeti.HardySpace.reproducingKernel w0‖ :=
    ContinuousLinearMap.le_opNorm (discCompositionOp φ hφ).adjoint
      (TauCeti.HardySpace.reproducingKernel w0)
  rw [hadj, TauCeti.HardySpace.norm_reproducingKernel, ContinuousLinearMap.adjoint.norm_map,
    hk0_norm, mul_one] at hle
  exact hle

/-- Full sandwich inequality combining Remark 5.6 and Theorem 2.1 (`bddCO.tex:267, 845`):
$$\frac{1}{\sqrt{1 - |\varphi(0)|^2}} \le \|C_\varphi\| \le
  \left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  \le \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$ -/
theorem inv_sqrt_le_norm_discCompositionOp_le_classicalNormEstimate
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    (Real.sqrt (1 - ‖φ 0‖ ^ 2))⁻¹ ≤ ‖discCompositionOp φ hφ‖ ∧
      ‖discCompositionOp φ hφ‖ ≤ newNormEstimate φ ∧
      newNormEstimate φ ≤ classicalNormEstimate φ :=
  ⟨inv_sqrt_one_sub_norm_zero_sq_le_norm_discCompositionOp hφ,
    norm_discCompositionOp_le_newNormEstimate hφ,
    hφ.newNormEstimate_le_classicalNormEstimate⟩

/-- If $\varphi$ is an analytic self-map of $\mathbb{D}$ fixing the origin ($\varphi(0) = 0$),
then $\|C_\varphi\| = 1$ (`bddCO.tex:155`). -/
theorem norm_discCompositionOp_eq_one_of_map_zero
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 = 0) :
    ‖discCompositionOp φ hφ‖ = 1 := by
  have hupper : ‖discCompositionOp φ hφ‖ ≤ 1 := by
    calc ‖discCompositionOp φ hφ‖ ≤ newNormEstimate φ :=
          norm_discCompositionOp_le_newNormEstimate hφ
      _ = 1 := newNormEstimate_eq_one_of_map_zero hφ hφ0
  have hlower : 1 ≤ ‖discCompositionOp φ hφ‖ := by
    have h := inv_sqrt_one_sub_norm_zero_sq_le_norm_discCompositionOp hφ
    simpa [hφ0] using h
  exact le_antisymm hupper hlower

/-- A constant map $\varphi(z) = c$ with $\|c\| < 1$ is an analytic self-map of $\mathbb{D}$
(`bddCO.tex:851`). -/
theorem isDiscSelfMap_const {c : ℂ} (hc : ‖c‖ < 1) :
    IsDiscSelfMap (fun _ : ℂ ↦ c) :=
  isDiscSelfMap_iff.mpr ⟨differentiableOn_const c, fun _ _ ↦ mem_ball_zero_iff.mpr hc⟩

/-- Remark 5.6 (`bddCO.tex:851-854`): for a constant self-map
$\varphi(z) = c$ with $\|c\| < 1$, the new norm estimate equals
$(1 - \|c\|^2)^{-1/2}$. -/
theorem newNormEstimate_const_eq {c : ℂ} (hc : ‖c‖ < 1) :
    newNormEstimate (fun _ : ℂ ↦ c) = (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ := by
  have hφ : IsDiscSelfMap (monomialPlusConst 1 0 c) := by
    rw [isDiscSelfMap_monomialPlusConst_iff Nat.zero_lt_one]
    simp [hc, hc.le]
  have hfun : (fun _ : ℂ ↦ c) = monomialPlusConst 1 0 c := by
    ext z
    simp [monomialPlusConst_apply]
  rw [hfun, newNormEstimate_monomialPlusConst Nat.zero_lt_one hφ]
  simp only [zero_mul, norm_zero, sub_zero]
  have hpos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hsq : 1 - ‖c‖ ^ 2 = Real.sqrt (1 - ‖c‖ ^ 2) * Real.sqrt (1 - ‖c‖ ^ 2) :=
    (Real.mul_self_sqrt hpos.le).symm
  calc Real.sqrt (1 - ‖c‖ ^ 2) / (1 - ‖c‖ ^ 2)
      = (Real.sqrt (1 - ‖c‖ ^ 2) * 1) /
          (Real.sqrt (1 - ‖c‖ ^ 2) * Real.sqrt (1 - ‖c‖ ^ 2)) := by
        nth_rw 2 [hsq]
        ring
    _ = 1 / Real.sqrt (1 - ‖c‖ ^ 2) :=
        mul_div_mul_left 1 (Real.sqrt (1 - ‖c‖ ^ 2)) (Real.sqrt_pos.mpr hpos).ne'
    _ = (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ := one_div _

/-- Remark 5.6 (`bddCO.tex:851-854`): for a constant self-map
$\varphi(z) = c$ with $\|c\| < 1$, the operator norm $\|C_\varphi\|$ attains the lower bound
$(1 - \|c\|^2)^{-1/2}$ and coincides with the new norm estimate. -/
theorem norm_discCompositionOp_const_eq {c : ℂ} (hc : ‖c‖ < 1) :
    ‖discCompositionOp (fun _ : ℂ ↦ c) (isDiscSelfMap_const hc)‖ =
      (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ := by
  have hupper :
      ‖discCompositionOp (fun _ : ℂ ↦ c) (isDiscSelfMap_const hc)‖ ≤
        (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ := by
    rw [← newNormEstimate_const_eq hc]
    exact norm_discCompositionOp_le_newNormEstimate (isDiscSelfMap_const hc)
  have hlower :
      (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ ≤
        ‖discCompositionOp (fun _ : ℂ ↦ c) (isDiscSelfMap_const hc)‖ :=
    inv_sqrt_one_sub_norm_zero_sq_le_norm_discCompositionOp (isDiscSelfMap_const hc)
  exact le_antisymm hupper hlower

/-- Remark 5.6 comparison inequality (`bddCO.tex:859-863`): the exact operator norm value
$\sqrt{\frac{6}{3 + \sqrt{5}}}$ for $\varphi(z) = \frac{1}{3}(1 + z)$ (Cowen–MacCluer
Theorem 9.4) is strictly smaller than the new norm estimate $\frac{6\sqrt{2}}{7}$. -/
theorem sqrt_six_div_three_add_sqrt_five_lt_six_mul_sqrt_two_div_seven :
    Real.sqrt (6 / (3 + Real.sqrt 5)) < 6 * Real.sqrt 2 / 7 := by
  have h5_gt : (2 : ℝ) < Real.sqrt 5 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden_pos : (0 : ℝ) < 3 + Real.sqrt 5 := by linarith
  have hdiv_lt : 6 / (3 + Real.sqrt 5) < 72 / 49 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    linarith
  have hrhs : 6 * Real.sqrt 2 / 7 = Real.sqrt (72 / 49) := by
    have hrew : (72 / 49 : ℝ) = (6 / 7) ^ 2 * 2 := by norm_num
    rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  rw [hrhs]
  exact Real.sqrt_lt_sqrt (by positivity) hdiv_lt

/-- Remark 5.6 comparison with `newNormEstimate deddensThirdMap` (`bddCO.tex:859-863`):
$$\sqrt{\frac{6}{3 + \sqrt{5}}} < \text{newNormEstimate}(\text{deddensThirdMap}).$$ -/
theorem sqrt_six_div_three_add_sqrt_five_lt_newNormEstimate_deddensThirdMap :
    Real.sqrt (6 / (3 + Real.sqrt 5)) < newNormEstimate deddensThirdMap := by
  rw [newNormEstimate_deddensThirdMap]
  exact sqrt_six_div_three_add_sqrt_five_lt_six_mul_sqrt_two_div_seven

/-- Auxiliary numerical inequality $\sqrt{\frac{6}{3 + \sqrt{5}}} < \sqrt{5}$. -/
theorem sqrt_six_div_three_add_sqrt_five_lt_sqrt_five :
    Real.sqrt (6 / (3 + Real.sqrt 5)) < Real.sqrt 5 :=
  (sqrt_six_div_three_add_sqrt_five_lt_six_mul_sqrt_two_div_seven.trans
    six_mul_sqrt_two_div_seven_lt_sqrt_two).trans
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

/-- Remark 5.6 (`bddCO.tex:847-850`): for any inner function $\varphi$
on $\mathbb{D}$, Nordgren's attainment theorem yields the three-way equality
$$\|C_\varphi\| =
  \left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty =
  \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$ -/
theorem norm_discCompositionOp_eq_newNormEstimate_eq_classicalNormEstimate_of_isInnerFunction
    {φ : ℂ → ℂ} (hφ : Complex.IsInnerFunction φ) :
    let hself : IsDiscSelfMap φ := isDiscSelfMap_iff.mpr ⟨hφ.differentiableOn, hφ.mapsTo⟩
    ‖discCompositionOp φ hself‖ = newNormEstimate φ ∧
      newNormEstimate φ = classicalNormEstimate φ := by
  intro hself
  have h1 : ‖discCompositionOp φ hself‖ ≤ newNormEstimate φ :=
    norm_discCompositionOp_le_newNormEstimate hself
  have h2 : newNormEstimate φ ≤ classicalNormEstimate φ :=
    hself.newNormEstimate_le_classicalNormEstimate
  have h3 : ‖discCompositionOp φ hself‖ = classicalNormEstimate φ :=
    norm_discCompositionOp_eq_classicalNormEstimate_of_isInnerFunction hφ
  exact ⟨by linarith, by linarith⟩

/-- Remark 5.6 strict gap (`bddCO.tex:855-863`): combining
Cowen–MacCluer Theorem 9.4 (`norm_discCompositionOp_deddensThirdMap`) with the numerical bound,
the exact operator norm $\|C_\varphi\|$ for `deddensThirdMap z = (1 + z) / 3` is strictly smaller
than `newNormEstimate deddensThirdMap`. -/
theorem norm_discCompositionOp_deddensThirdMap_lt_newNormEstimate :
    ‖discCompositionOp deddensThirdMap isDiscSelfMap_deddensThirdMap‖ <
      newNormEstimate deddensThirdMap := by
  rw [norm_discCompositionOp_deddensThirdMap]
  exact sqrt_six_div_three_add_sqrt_five_lt_newNormEstimate_deddensThirdMap

/-- Remark 5.6 strict inequality against the classical estimate for `deddensThirdMap`. -/
theorem norm_discCompositionOp_deddensThirdMap_lt_classicalNormEstimate :
    ‖discCompositionOp deddensThirdMap isDiscSelfMap_deddensThirdMap‖ <
      classicalNormEstimate deddensThirdMap :=
  norm_discCompositionOp_deddensThirdMap_lt_newNormEstimate.trans
    newNormEstimate_deddensThirdMap_lt_classicalNormEstimate

/-! ### Section 6: H. Schwartz's Estimates -/

/-- Maximum-modulus characterization of $\|\varphi(0)\| < \|\varphi\|_\infty$ for an analytic
self-map $\varphi$ of $\mathbb{D}$: the strict inequality $\|\varphi(0)\| < \|\varphi\|_\infty$
holds if and only if $\varphi$ is non-constant on $\mathbb{D}$ (`bddCO.tex:880, 894`). -/
theorem norm_zero_lt_discSupNorm_iff_exists_ne
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    ‖φ 0‖ < discSupNorm φ ↔ ∃ z ∈ ball (0 : ℂ) 1, φ z ≠ φ 0 := by
  constructor
  · intro hlt
    by_contra hconst
    push Not at hconst
    have hle : discSupNorm φ ≤ ‖φ 0‖ :=
      discSupNorm_le_of_forall_le fun z hz ↦ by rw [hconst z hz]
    linarith
  · rintro ⟨z, hz, hne⟩
    refine lt_of_le_of_ne hφ.norm_zero_le_discSupNorm fun heq ↦ hne ?_
    have hmax : IsMaxOn (norm ∘ φ) (ball (0 : ℂ) 1) 0 := by
      intro w hw
      simp only [Function.comp_apply]
      rw [heq]
      exact hφ.norm_le_discSupNorm hw
    have heqOn := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hφ.differentiableOn
      (mem_ball_self zero_lt_one) hmax
    exact heqOn hz

/-- Algebraic difference identity between H. Schwartz's ratio and the classical Littlewood
ratio (`bddCO.tex:886-894`):
$$\frac{r + a}{r - a} - \frac{1 + a}{1 - a} = \frac{2 a (1 - r)}{(r - a)(1 - a)}.$$ -/
private theorem schwartzRatio_sub_classicalRatio
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hnonconst : ‖φ 0‖ < discSupNorm φ) :
    schwartzRatio φ - (1 + ‖φ 0‖) / (1 - ‖φ 0‖) =
      2 * ‖φ 0‖ * (1 - discSupNorm φ) /
        ((discSupNorm φ - ‖φ 0‖) * (1 - ‖φ 0‖)) := by
  rw [schwartzRatio_def]
  have h1 : discSupNorm φ - ‖φ 0‖ ≠ 0 := (sub_pos.mpr hnonconst).ne'
  have h2 : 1 - ‖φ 0‖ ≠ 0 := hφ.one_sub_norm_zero_pos.ne'
  field_simp [h1, h2]
  ring

/-- Proposition 6.1 (`bddCO.tex:879-895`): for an analytic self-map
$\varphi$ of $\mathbb{D}$ with $\varphi(0) \ne 0$, $\|\varphi(0)\| < \|\varphi\|_\infty$, and
$\|\varphi\|_\infty < 1$,
$$\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|} <
  \frac{\|\varphi\|_\infty + |\varphi(0)|}{\|\varphi\|_\infty - |\varphi(0)|}.$$ -/
theorem classicalRatio_lt_schwartzRatio_of_discSupNorm_lt_one
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 ≠ 0)
    (hnonconst : ‖φ 0‖ < discSupNorm φ) (hsup : discSupNorm φ < 1) :
    (1 + ‖φ 0‖) / (1 - ‖φ 0‖) < schwartzRatio φ := by
  rw [← sub_pos, schwartzRatio_sub_classicalRatio hφ hnonconst]
  have ha : 0 < ‖φ 0‖ := norm_pos_iff.mpr hφ0
  have hr : 0 < 1 - discSupNorm φ := sub_pos.mpr hsup
  have hden1 : 0 < discSupNorm φ - ‖φ 0‖ := sub_pos.mpr hnonconst
  have hden2 : 0 < 1 - ‖φ 0‖ := hφ.one_sub_norm_zero_pos
  positivity

/-- For any non-constant analytic self-map $\varphi$ of $\mathbb{D}$
($\|\varphi(0)\| < \|\varphi\|_\infty$), the classical Littlewood estimate is at most
H. Schwartz's estimate (`bddCO.tex:880-895`). -/
theorem classicalNormEstimate_le_schwartzNormEstimate
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hnonconst : ‖φ 0‖ < discSupNorm φ) :
    classicalNormEstimate φ ≤ schwartzNormEstimate φ := by
  rw [classicalNormEstimate_def, schwartzNormEstimate_def]
  refine Real.sqrt_le_sqrt ?_
  rw [← sub_nonneg, schwartzRatio_sub_classicalRatio hφ hnonconst]
  have ha : 0 ≤ ‖φ 0‖ := norm_nonneg (φ 0)
  have hr : 0 ≤ 1 - discSupNorm φ := sub_nonneg.mpr hφ.discSupNorm_le_one
  have hden1 : 0 < discSupNorm φ - ‖φ 0‖ := sub_pos.mpr hnonconst
  have hden2 : 0 < 1 - ‖φ 0‖ := hφ.one_sub_norm_zero_pos
  positivity

/-- Square-root form of Proposition 6.1 (`bddCO.tex:879-901`): for an
analytic self-map $\varphi$ of $\mathbb{D}$ with $\varphi(0) \ne 0$,
$\|\varphi(0)\| < \|\varphi\|_\infty$, and $\|\varphi\|_\infty < 1$,
$$\sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}} <
  \sqrt{\frac{\|\varphi\|_\infty + |\varphi(0)|}{\|\varphi\|_\infty - |\varphi(0)|}}.$$ -/
theorem classicalNormEstimate_lt_schwartzNormEstimate_of_discSupNorm_lt_one
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 ≠ 0)
    (hnonconst : ‖φ 0‖ < discSupNorm φ) (hsup : discSupNorm φ < 1) :
    classicalNormEstimate φ < schwartzNormEstimate φ := by
  rw [classicalNormEstimate_def, schwartzNormEstimate_def]
  refine Real.sqrt_lt_sqrt ?_
    (classicalRatio_lt_schwartzRatio_of_discSupNorm_lt_one hφ hφ0 hnonconst hsup)
  exact div_nonneg (by positivity) hφ.one_sub_norm_zero_pos.le

/-- General equality characterization between the classical Littlewood estimate and
H. Schwartz's estimate for a non-constant self-map $\varphi$ of $\mathbb{D}$:
$\text{classicalNormEstimate}(\varphi) = \text{schwartzNormEstimate}(\varphi)$ if and only if
$\varphi(0) = 0$ or $\|\varphi\|_\infty = 1$. -/
theorem classicalNormEstimate_eq_schwartzNormEstimate_iff_or
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hnonconst : ‖φ 0‖ < discSupNorm φ) :
    classicalNormEstimate φ = schwartzNormEstimate φ ↔
      φ 0 = 0 ∨ discSupNorm φ = 1 := by
  have hc_pos : 0 < (1 + ‖φ 0‖) / (1 - ‖φ 0‖) :=
    div_pos (by positivity) hφ.one_sub_norm_zero_pos
  have hs_pos : 0 < schwartzRatio φ := by
    rw [schwartzRatio_def]
    exact div_pos (by linarith [norm_nonneg (φ 0)]) (sub_pos.mpr hnonconst)
  rw [classicalNormEstimate_def, schwartzNormEstimate_def,
    Real.sqrt_inj hc_pos.le hs_pos.le, eq_comm, ← sub_eq_zero,
    schwartzRatio_sub_classicalRatio hφ hnonconst,
    div_eq_zero_iff]
  have hden_ne : (discSupNorm φ - ‖φ 0‖) * (1 - ‖φ 0‖) ≠ 0 :=
    mul_ne_zero (sub_pos.mpr hnonconst).ne' hφ.one_sub_norm_zero_pos.ne'
  simp only [hden_ne, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
    norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.imp_right Eq.symm, fun h ↦ h.imp_right Eq.symm⟩

/-- Equality characterization between the classical Littlewood estimate and H. Schwartz's
estimate when $\varphi(0) \ne 0$ and $\|\varphi(0)\| < \|\varphi\|_\infty$:
$$\text{classicalNormEstimate}(\varphi) = \text{schwartzNormEstimate}(\varphi) \iff
  \|\varphi\|_\infty = 1.$$ -/
theorem classicalNormEstimate_eq_schwartzNormEstimate_iff
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 ≠ 0)
    (hnonconst : ‖φ 0‖ < discSupNorm φ) :
    classicalNormEstimate φ = schwartzNormEstimate φ ↔ discSupNorm φ = 1 := by
  rw [classicalNormEstimate_eq_schwartzNormEstimate_iff_or hφ hnonconst]
  exact ⟨fun h ↦ h.resolve_left hφ0, Or.inr⟩

/-- Complete four-term inequality chain from the Introduction and Section 6
(`bddCO.tex:177, 900`): for any non-constant analytic self-map $\varphi$ of $\mathbb{D}$ with
$\varphi(0) \ne 0$ and $\|\varphi\|_\infty < 1$,
$$\|C_\varphi\| \le
  \left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  < \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}
  < \sqrt{\frac{\|\varphi\|_\infty + |\varphi(0)|}{\|\varphi\|_\infty - |\varphi(0)|}}.$$ -/
theorem norm_discCompositionOp_lt_classical_lt_schwartz
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 ≠ 0)
    (hnonconst : ‖φ 0‖ < discSupNorm φ) (hsup : discSupNorm φ < 1) :
    ‖discCompositionOp φ hφ‖ ≤ newNormEstimate φ ∧
      newNormEstimate φ < classicalNormEstimate φ ∧
      classicalNormEstimate φ < schwartzNormEstimate φ :=
  ⟨norm_discCompositionOp_le_newNormEstimate hφ,
    newNormEstimate_lt_classicalNormEstimate_of_discSupNorm_lt_one hφ hφ0 hsup,
    classicalNormEstimate_lt_schwartzNormEstimate_of_discSupNorm_lt_one hφ hφ0 hnonconst hsup⟩

/-- Concrete evaluation of H. Schwartz's ratio on `deddensThirdMap`:
`schwartzRatio deddensThirdMap = 3`. -/
theorem schwartzRatio_deddensThirdMap : schwartzRatio deddensThirdMap = 3 := by
  rw [schwartzRatio_def, discSupNorm_deddensThirdMap, deddensThirdMap_zero, norm_one_third_complex]
  norm_num

/-- Concrete nonzero evaluation of H. Schwartz's estimate on `deddensThirdMap`:
`schwartzNormEstimate deddensThirdMap = √3`. -/
theorem schwartzNormEstimate_deddensThirdMap :
    schwartzNormEstimate deddensThirdMap = Real.sqrt 3 := by
  rw [schwartzNormEstimate_def, schwartzRatio_deddensThirdMap]

/-- Concrete non-vacuity and non-collapse witness instantiating Proposition 6.1 and the four-term
chain `norm_discCompositionOp_lt_classical_lt_schwartz` on `deddensThirdMap`, together with exact
nonzero closed-form evaluations `6√2 / 7 < √2 < √3`. -/
theorem norm_discCompositionOp_lt_classical_lt_schwartz_deddensThirdMap :
    ‖discCompositionOp deddensThirdMap isDiscSelfMap_deddensThirdMap‖ ≤
        newNormEstimate deddensThirdMap ∧
      newNormEstimate deddensThirdMap < classicalNormEstimate deddensThirdMap ∧
      classicalNormEstimate deddensThirdMap < schwartzNormEstimate deddensThirdMap ∧
      newNormEstimate deddensThirdMap = 6 * Real.sqrt 2 / 7 ∧
      classicalNormEstimate deddensThirdMap = Real.sqrt 2 ∧
      schwartzNormEstimate deddensThirdMap = Real.sqrt 3 := by
  have hφ0 : deddensThirdMap 0 ≠ 0 := by
    rw [deddensThirdMap_zero]
    norm_num
  have hnonconst : ‖deddensThirdMap 0‖ < discSupNorm deddensThirdMap := by
    rw [deddensThirdMap_zero, norm_one_third_complex, discSupNorm_deddensThirdMap]
    norm_num
  have hsup : discSupNorm deddensThirdMap < 1 := by
    rw [discSupNorm_deddensThirdMap]
    norm_num
  obtain ⟨h1, h2, h3⟩ := norm_discCompositionOp_lt_classical_lt_schwartz
    isDiscSelfMap_deddensThirdMap hφ0 hnonconst hsup
  exact ⟨h1, h2, h3, newNormEstimate_deddensThirdMap, classicalNormEstimate_deddensThirdMap,
    schwartzNormEstimate_deddensThirdMap⟩

end Papers.arxiv_2509_14655

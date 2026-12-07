module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas A. Buchheit, Jonathan K. Busse,
   Torsten Keßler, Filipp N. Rybakov, "Zeta expansion for long-range interactions under
   periodic boundary conditions with applications to micromagnetics", arXiv:2509.26274,
   https://arxiv.org/abs/2509.26274, DOI: https://doi.org/10.1016/j.jcp.2026.114885. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2509_26274.CuboidMellinIntegral

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Homogeneous Cuboid in Micromagnetics: Closed-Form Fields and Potentials

Formalization under standard Lean axioms of Appendix A (`app:cuboids_classical`, potentials,
electromagnetic fields, 64-vertex interaction kernels, average magnetic field, and mutual energy)
from Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, and Filipp N. Rybakov,
*Zeta expansion for long-range interactions under periodic boundary conditions with applications to
micromagnetics* (`arXiv:2509.26274v3`).

## Main declarations

- **Auxiliary potentials $F_1, F_2, F_3$**:
  - `Papers.«arxiv-2509.26274».cuboidRadius`,
    `Papers.«arxiv-2509.26274».cuboidF1`,
    `Papers.«arxiv-2509.26274».cuboidF2`,
    `Papers.«arxiv-2509.26274».cuboidF3`: Euclidean distance $R = \sqrt{u^2 + v^2 + w^2}$ and
    the three antiderivative kernels $F_1, F_2, F_3$, together with their exact partial-derivative
    identities relating $\partial_u \partial_v \partial_w F_1 = 1/R$, $\partial_u F_2 = F_1$,
    $\partial_u^2 \partial_v^2 \partial_w^2 F_2 = \partial_v \partial_w (1/R)$, and
    $\partial_u^2 \partial_v^2 \partial_w^2 F_3 = \partial_u^2 (1/R)$.
- **Waldvogel cuboid potential and electromagnetic fields**:
  - `Papers.«arxiv-2509.26274».cuboidPotentialPhi`,
    `Papers.«arxiv-2509.26274».vacuumPermeability`,
    `Papers.«arxiv-2509.26274».hertzVector`,
    `Papers.«arxiv-2509.26274».magneticVectorPotential`,
    `Papers.«arxiv-2509.26274».magneticField`: 8-vertex alternating sum $\Phi(x,y,z)$ for the
    scalar Newtonian potential of a centered cuboid $a \times b \times c$, Hertz vector
    $\mathbf{Z}$, vector potential $\mathbf{A} = \nabla \times \mathbf{Z}$, magnetic field
    $\mathbf{B} = \nabla \times \mathbf{A}$, and the vector curl-curl identity
    $\nabla \times \nabla \times (\mathbf{M}\Phi) = \nabla(\nabla \cdot (\mathbf{M}\Phi)) -
    \Delta(\mathbf{M}\Phi)$.
- **64-vertex second-derivative potentials, average field, and mutual energy**:
  - `Papers.«arxiv-2509.26274».cuboidVertexSum64`,
    `Papers.«arxiv-2509.26274».cuboidU110`,
    `Papers.«arxiv-2509.26274».cuboidU011`,
    `Papers.«arxiv-2509.26274».cuboidU101`,
    `Papers.«arxiv-2509.26274».cuboidU200`,
    `Papers.«arxiv-2509.26274».cuboidU020`,
    `Papers.«arxiv-2509.26274».cuboidU002`,
    `Papers.«arxiv-2509.26274».iteratedIntegral3_Icc_inv_radius_eq_cuboidPotentialPhi`:
    64-vertex closed-form expressions for the second-order cuboid interaction potentials
    $U^{(\bm m)}(\mathbf{r})$ at $\nu = 1$, together with the 3-fold Fundamental Theorem of
    Calculus bridge for Waldvogel's potential $\Phi$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26274v3`),
Appendix A (`app:cuboids_classical`, lines 1281–1400). Average magnetic field, mutual energy,
demagnetizing factors, and Section 3.2 periodic cube-array asymptotics are formalized in
`Papers.«arxiv-2509.26274».CuboidDemagnetization`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Pointwise

namespace Papers.arxiv_2509_26274

/-! ### 1. Auxiliary Functions $F_1, F_2, F_3$ and Partial Derivative Identities -/

/-- Euclidean distance $R(u, v, w) = \sqrt{u^2 + v^2 + w^2}$ in three Cartesian coordinates. -/
def cuboidRadius (u v w : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2)

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidRadius`. -/
theorem cuboidRadius_def (u v w : ℝ) :
    cuboidRadius u v w = Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2) := (rfl)

@[simp]
theorem cuboidRadius_nonneg (u v w : ℝ) : 0 ≤ cuboidRadius u v w :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_cuboidRadius (u v w : ℝ) :
    cuboidRadius u v w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem cuboidRadius_pos_of_fst_ne_zero {u : ℝ} (hu : u ≠ 0) (v w : ℝ) :
    0 < cuboidRadius u v w :=
  Real.sqrt_pos.mpr (by positivity)

theorem cuboidRadius_pos_of_snd_ne_zero (u : ℝ) {v : ℝ} (hv : v ≠ 0) (w : ℝ) :
    0 < cuboidRadius u v w :=
  Real.sqrt_pos.mpr (by positivity)

theorem cuboidRadius_pos_of_trd_ne_zero (u v : ℝ) {w : ℝ} (hw : w ≠ 0) :
    0 < cuboidRadius u v w :=
  Real.sqrt_pos.mpr (by positivity)

/-- Auxiliary potential $F_1(u, v, w)$ for the 8-vertex Waldvogel cuboid potential formula. -/
def cuboidF1 (u v w : ℝ) : ℝ :=
  let R := cuboidRadius u v w;
  -(u ^ 2 / 2) * Real.arctan (v * w / (u * R)) -
    (v ^ 2 / 2) * Real.arctan (w * u / (v * R)) -
    (w ^ 2 / 2) * Real.arctan (u * v / (w * R)) +
    v * w * Real.artanh (u / R) +
    w * u * Real.artanh (v / R) +
    u * v * Real.artanh (w / R)

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidF1`. -/
theorem cuboidF1_def (u v w : ℝ) :
    cuboidF1 u v w =
      let R := cuboidRadius u v w;
      -(u ^ 2 / 2) * Real.arctan (v * w / (u * R)) -
        (v ^ 2 / 2) * Real.arctan (w * u / (v * R)) -
        (w ^ 2 / 2) * Real.arctan (u * v / (w * R)) +
        v * w * Real.artanh (u / R) +
        w * u * Real.artanh (v / R) +
        u * v * Real.artanh (w / R) := (rfl)

/-- Auxiliary potential $F_2(u, v, w)$ for the 64-vertex off-diagonal second-derivative potentials
$U^{(1,1,0)}, U^{(0,1,1)}, U^{(1,0,1)}$. -/
def cuboidF2 (u v w : ℝ) : ℝ :=
  let R := cuboidRadius u v w;
  -(v * w * R / 3) -
    (u ^ 3 / 6) * Real.arctan (v * w / (u * R)) -
    (u * v ^ 2 / 2) * Real.arctan (u * w / (v * R)) -
    (u * w ^ 2 / 2) * Real.arctan (u * v / (w * R)) +
    u * v * w * Real.artanh (u / R) +
    ((3 * u ^ 2 * w - w ^ 3) / 6) * Real.artanh (v / R) +
    ((3 * u ^ 2 * v - v ^ 3) / 6) * Real.artanh (w / R)

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidF2`. -/
theorem cuboidF2_def (u v w : ℝ) :
    cuboidF2 u v w =
      let R := cuboidRadius u v w;
      -(v * w * R / 3) -
        (u ^ 3 / 6) * Real.arctan (v * w / (u * R)) -
        (u * v ^ 2 / 2) * Real.arctan (u * w / (v * R)) -
        (u * w ^ 2 / 2) * Real.arctan (u * v / (w * R)) +
        u * v * w * Real.artanh (u / R) +
        ((3 * u ^ 2 * w - w ^ 3) / 6) * Real.artanh (v / R) +
        ((3 * u ^ 2 * v - v ^ 3) / 6) * Real.artanh (w / R) := (rfl)

/-- Auxiliary potential $F_3(u, v, w)$ for the 64-vertex diagonal second-derivative potentials
$U^{(2,0,0)}, U^{(0,2,0)}, U^{(0,0,2)}$ and demagnetizing factors. -/
def cuboidF3 (u v w : ℝ) : ℝ :=
  let R := cuboidRadius u v w;
  ((3 * u ^ 2 - R ^ 2) / 6) * R -
    u * v * w * Real.arctan (v * w / (u * R)) +
    (v * (w ^ 2 - u ^ 2) / 2) * Real.artanh (v / R) +
    (w * (v ^ 2 - u ^ 2) / 2) * Real.artanh (w / R)

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidF3`. -/
theorem cuboidF3_def (u v w : ℝ) :
    cuboidF3 u v w =
      let R := cuboidRadius u v w;
      ((3 * u ^ 2 - R ^ 2) / 6) * R -
        u * v * w * Real.arctan (v * w / (u * R)) +
        (v * (w ^ 2 - u ^ 2) / 2) * Real.artanh (v / R) +
        (w * (v ^ 2 - u ^ 2) / 2) * Real.artanh (w / R) := (rfl)

@[simp]
theorem cuboidF1_zero_fst (v w : ℝ) : cuboidF1 0 v w = 0 := by
  simp [cuboidF1_def]

@[simp]
theorem cuboidF1_zero_snd (u w : ℝ) : cuboidF1 u 0 w = 0 := by
  simp [cuboidF1_def]

@[simp]
theorem cuboidF1_zero_trd (u v : ℝ) : cuboidF1 u v 0 = 0 := by
  simp [cuboidF1_def]

@[simp]
theorem cuboidF2_zero_snd (u w : ℝ) : cuboidF2 u 0 w = 0 := by
  simp [cuboidF2_def]

@[simp]
theorem cuboidF2_zero_trd (u v : ℝ) : cuboidF2 u v 0 = 0 := by
  simp [cuboidF2_def]

@[simp]
theorem cuboidF3_zero_snd_trd (u : ℝ) : cuboidF3 u 0 0 = |u| ^ 3 / 3 := by
  simp only [cuboidF3_def, cuboidRadius_def]
  have hsq : u ^ 2 + 0 ^ 2 + 0 ^ 2 = u ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs, ← sq_abs]
  ring

@[simp]
theorem cuboidF3_zero_fst_trd (v : ℝ) : cuboidF3 0 v 0 = -(|v| ^ 3 / 6) := by
  simp only [cuboidF3_def, cuboidRadius_def]
  have hsq : (0 : ℝ) ^ 2 + v ^ 2 + 0 ^ 2 = v ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs, ← sq_abs]
  ring

@[simp]
theorem cuboidF3_zero_fst_snd (w : ℝ) : cuboidF3 0 0 w = -(|w| ^ 3 / 6) := by
  simp only [cuboidF3_def, cuboidRadius_def]
  have hsq : (0 : ℝ) ^ 2 + 0 ^ 2 + w ^ 2 = w ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs, ← sq_abs]
  ring

private lemma cuboidRadius_perm1 (u v w : ℝ) :
    cuboidRadius u w v = cuboidRadius u v w := by
  simp only [cuboidRadius_def]; congr 1; ring

private lemma cuboidRadius_perm2 (u v w : ℝ) :
    cuboidRadius v w u = cuboidRadius u v w := by
  simp only [cuboidRadius_def]; congr 1; ring

private lemma cuboidRadius_perm3 (u v w : ℝ) :
    cuboidRadius w u v = cuboidRadius u v w := by
  simp only [cuboidRadius_def]; congr 1; ring

private lemma cuboidRadius_perm4 (u v w : ℝ) :
    cuboidRadius v u w = cuboidRadius u v w := by
  simp only [cuboidRadius_def]; congr 1; ring

private lemma cuboidRadius_perm5 (u v w : ℝ) :
    cuboidRadius w v u = cuboidRadius u v w := by
  simp only [cuboidRadius_def]; congr 1; ring

private lemma cuboidRadius_neg_fst (u v w : ℝ) :
    cuboidRadius (-u) v w = cuboidRadius u v w := by
  simp only [cuboidRadius_def]; congr 1; ring

private lemma cuboidRadius_neg_snd (u v w : ℝ) :
    cuboidRadius u (-v) w = cuboidRadius u v w := by
  simp only [cuboidRadius_def]; congr 1; ring

private lemma cuboidRadius_neg_trd (u v w : ℝ) :
    cuboidRadius u v (-w) = cuboidRadius u v w := by
  simp only [cuboidRadius_def]; congr 1; ring

private lemma artanh_neg_val (x : ℝ) : Real.artanh (-x) = -Real.artanh x := by
  simp only [Real.artanh]
  by_cases hx1 : x = 1
  · subst hx1; norm_num
  · by_cases hxm1 : x = -1
    · subst hxm1; norm_num
    · have h1 : 1 + x ≠ 0 := by grind
      have h2 : 1 - x ≠ 0 := by grind
      have hfrac : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
        field_simp [h1, h2]; ring
      rw [hfrac, Real.sqrt_inv, Real.log_inv]

theorem cuboidF3_neg_fst (u v w : ℝ) : cuboidF3 (-u) v w = cuboidF3 u v w := by
  simp only [cuboidF3_def, cuboidRadius_neg_fst]
  have hat : Real.arctan (v * w / (-u * cuboidRadius u v w)) =
      -Real.arctan (v * w / (u * cuboidRadius u v w)) := by
    rw [← Real.arctan_neg]; congr 1; ring
  rw [hat]; ring

theorem cuboidF3_neg_snd (u v w : ℝ) : cuboidF3 u (-v) w = cuboidF3 u v w := by
  simp only [cuboidF3_def, cuboidRadius_neg_snd]
  have hat : Real.arctan (-v * w / (u * cuboidRadius u v w)) =
      -Real.arctan (v * w / (u * cuboidRadius u v w)) := by
    rw [← Real.arctan_neg]; congr 1; ring
  have hath : Real.artanh (-v / cuboidRadius u v w) = -Real.artanh (v / cuboidRadius u v w) := by
    rw [neg_div, artanh_neg_val]
  rw [hat, hath]; ring

theorem cuboidF3_neg_trd (u v w : ℝ) : cuboidF3 u v (-w) = cuboidF3 u v w := by
  simp only [cuboidF3_def, cuboidRadius_neg_trd]
  have hat : Real.arctan (v * -w / (u * cuboidRadius u v w)) =
      -Real.arctan (v * w / (u * cuboidRadius u v w)) := by
    rw [← Real.arctan_neg]; congr 1; ring
  have hath : Real.artanh (-w / cuboidRadius u v w) = -Real.artanh (w / cuboidRadius u v w) := by
    rw [neg_div, artanh_neg_val]
  rw [hat, hath]; ring

private lemma hasDerivAt_cuboidRadius_fst {u v w : ℝ} (hR : 0 < cuboidRadius u v w) :
    HasDerivAt (fun t ↦ cuboidRadius t v w) (u / cuboidRadius u v w) u := by
  have hsq_ne : u ^ 2 + v ^ 2 + w ^ 2 ≠ 0 := by
    have hpos : 0 < cuboidRadius u v w ^ 2 := sq_pos_of_pos hR
    rw [sq_cuboidRadius] at hpos
    exact hpos.ne'
  have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 + v ^ 2 + w ^ 2) (2 * u) u := by
    have h := ((hasDerivAt_pow 2 u).add_const (v ^ 2)).add_const (w ^ 2)
    convert h using 1; ring
  have hcomp : HasDerivAt (fun t ↦ Real.sqrt (t ^ 2 + v ^ 2 + w ^ 2))
      (1 / (2 * Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2)) * (2 * u)) u :=
    (Real.hasDerivAt_sqrt hsq_ne).comp u hinner
  change HasDerivAt (fun t ↦ cuboidRadius t v w) _ u at hcomp
  convert hcomp using 1
  rw [← cuboidRadius_def]
  field_simp [hR.ne']

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hfun : ∀ t, g t = f t) (hder : f' = g') :
    HasDerivAt g g' x :=
  (hf.congr_deriv hder).congr_of_eventuallyEq (Eventually.of_forall hfun)

private lemma hasDerivAt_cuboidRadius_snd {u v w : ℝ} (hR : 0 < cuboidRadius u v w) :
    HasDerivAt (fun t ↦ cuboidRadius u t w) (v / cuboidRadius u v w) v := by
  have hR' : 0 < cuboidRadius v u w := by rwa [cuboidRadius_perm4]
  exact hasDerivAt_congr (hasDerivAt_cuboidRadius_fst (u := v) (v := u) (w := w) hR')
    (fun t ↦ (cuboidRadius_perm4 u t w).symm) (by rw [cuboidRadius_perm4])

private lemma hasDerivAt_cuboidRadius_trd {u v w : ℝ} (hR : 0 < cuboidRadius u v w) :
    HasDerivAt (fun t ↦ cuboidRadius u v t) (w / cuboidRadius u v w) w := by
  have hR' : 0 < cuboidRadius w u v := by rwa [cuboidRadius_perm3]
  exact hasDerivAt_congr (hasDerivAt_cuboidRadius_fst (u := w) (v := u) (w := v) hR')
    (fun t ↦ (cuboidRadius_perm3 u v t).symm) (by rw [cuboidRadius_perm3])

private lemma hasDerivAt_arctan_cuboid_fst {u v w : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t ↦ Real.arctan (v * w / (t * cuboidRadius t v w)))
      (-(v * w * (cuboidRadius u v w ^ 2 + u ^ 2)) /
        ((u ^ 2 + v ^ 2) * (u ^ 2 + w ^ 2) * cuboidRadius u v w)) u := by
  have hR : 0 < cuboidRadius u v w := cuboidRadius_pos_of_fst_ne_zero hu v w
  have hden_ne : u * cuboidRadius u v w ≠ 0 := mul_ne_zero hu hR.ne'
  have huv : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  have huw : u ^ 2 + w ^ 2 ≠ 0 := by positivity
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
  have hden : HasDerivAt (fun t : ℝ ↦ t * cuboidRadius t v w)
      (1 * cuboidRadius u v w + u * (u / cuboidRadius u v w)) u :=
    hid.mul (hasDerivAt_cuboidRadius_fst hR)
  have hquot : HasDerivAt (fun t : ℝ ↦ v * w / (t * cuboidRadius t v w))
      ((0 * (u * cuboidRadius u v w) - v * w *
          (1 * cuboidRadius u v w + u * (u / cuboidRadius u v w))) /
        (u * cuboidRadius u v w) ^ 2) u :=
    (hasDerivAt_const u (v * w)).div hden hden_ne
  refine ((Real.hasDerivAt_arctan (v * w / (u * cuboidRadius u v w))).comp u hquot).congr_deriv ?_
  have hR2 : cuboidRadius u v w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := sq_cuboidRadius u v w
  have h1 : 1 + (v * w / (u * cuboidRadius u v w)) ^ 2 =
      ((u ^ 2 + v ^ 2) * (u ^ 2 + w ^ 2)) / (u * cuboidRadius u v w) ^ 2 := by
    field_simp [hden_ne]
    rw [hR2]; ring
  rw [h1]
  field_simp [hden_ne, huv, huw, hR.ne']
  rw [hR2]; ring

private lemma hasDerivAt_arctan_cuboid_snd {u v w : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t ↦ Real.arctan (t * w / (u * cuboidRadius u t w)))
      (u * w / ((u ^ 2 + v ^ 2) * cuboidRadius u v w)) v := by
  have hR : 0 < cuboidRadius u v w := cuboidRadius_pos_of_fst_ne_zero hu v w
  have hden_ne : u * cuboidRadius u v w ≠ 0 := mul_ne_zero hu hR.ne'
  have huv : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  have huw : u ^ 2 + w ^ 2 ≠ 0 := by positivity
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 v := hasDerivAt_id v
  have hnum : HasDerivAt (fun t : ℝ ↦ t * w) (1 * w) v := hid.mul_const w
  have hden : HasDerivAt (fun t : ℝ ↦ u * cuboidRadius u t w)
      (u * (v / cuboidRadius u v w)) v :=
    (hasDerivAt_cuboidRadius_snd hR).const_mul u
  have hquot := hnum.div hden hden_ne
  refine ((Real.hasDerivAt_arctan (v * w / (u * cuboidRadius u v w))).comp v hquot).congr_deriv ?_
  have hR2 : cuboidRadius u v w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := sq_cuboidRadius u v w
  have h1 : 1 + (v * w / (u * cuboidRadius u v w)) ^ 2 =
      ((u ^ 2 + v ^ 2) * (u ^ 2 + w ^ 2)) / (u * cuboidRadius u v w) ^ 2 := by
    field_simp [hden_ne]
    rw [hR2]; ring
  rw [h1]
  field_simp [hden_ne, huv, huw, hR.ne']
  rw [hR2]; ring

private lemma hasDerivAt_arctan_cuboid_trd {u v w : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t ↦ Real.arctan (v * t / (u * cuboidRadius u v t)))
      (u * v / ((u ^ 2 + w ^ 2) * cuboidRadius u v w)) w := by
  refine hasDerivAt_congr (hasDerivAt_arctan_cuboid_snd (u := u) (v := w) (w := v) hu)
    (fun t ↦ ?_) (by rw [cuboidRadius_perm1])
  rw [cuboidRadius_perm1]; congr 2; ring

private lemma hasDerivAt_artanh_cuboid_fst {u v w : ℝ} (hvw : v ^ 2 + w ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ Real.artanh (t / cuboidRadius t v w))
      (1 / cuboidRadius u v w) u := by
  have hvw_pos : 0 < v ^ 2 + w ^ 2 := lt_of_le_of_ne (by positivity) hvw.symm
  have hR : 0 < cuboidRadius u v w := Real.sqrt_pos.mpr (by linarith [sq_nonneg u])
  have hR2 : cuboidRadius u v w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := sq_cuboidRadius u v w
  have hmem : u / cuboidRadius u v w ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, div_lt_iff₀ hR, lt_div_iff₀ hR, one_mul, neg_one_mul]
    have hlt : |u| < cuboidRadius u v w := by
      rw [← sq_lt_sq₀ (abs_nonneg u) hR.le, sq_abs, hR2]
      linarith
    have habs := abs_lt.mp hlt
    exact ⟨habs.1, habs.2⟩
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
  have hquot := hid.div (hasDerivAt_cuboidRadius_fst hR) hR.ne'
  refine (hquot.artanh hmem).congr_deriv ?_
  have h1 : 1 - (u / cuboidRadius u v w) ^ 2 = (v ^ 2 + w ^ 2) / cuboidRadius u v w ^ 2 := by
    field_simp [hR.ne']; linarith [hR2]
  simp only [Pi.div_apply, h1]
  field_simp [hR.ne', hvw]
  linarith [hR2]

private lemma hasDerivAt_artanh_cuboid_snd {u v w : ℝ} (hvw : v ^ 2 + w ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ Real.artanh (u / cuboidRadius u t w))
      (-(u * v) / ((v ^ 2 + w ^ 2) * cuboidRadius u v w)) v := by
  have hvw_pos : 0 < v ^ 2 + w ^ 2 := lt_of_le_of_ne (by positivity) hvw.symm
  have hR : 0 < cuboidRadius u v w := Real.sqrt_pos.mpr (by linarith [sq_nonneg u])
  have hR2 : cuboidRadius u v w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := sq_cuboidRadius u v w
  have hmem : u / cuboidRadius u v w ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, div_lt_iff₀ hR, lt_div_iff₀ hR, one_mul, neg_one_mul]
    have hlt : |u| < cuboidRadius u v w := by
      rw [← sq_lt_sq₀ (abs_nonneg u) hR.le, sq_abs, hR2]
      linarith
    have habs := abs_lt.mp hlt
    exact ⟨habs.1, habs.2⟩
  have hquot := (hasDerivAt_const v u).div (hasDerivAt_cuboidRadius_snd hR) hR.ne'
  refine (hquot.artanh hmem).congr_deriv ?_
  have h1 : 1 - (u / cuboidRadius u v w) ^ 2 = (v ^ 2 + w ^ 2) / cuboidRadius u v w ^ 2 := by
    field_simp [hR.ne']; linarith [hR2]
  simp only [Pi.div_apply, h1]
  field_simp [hR.ne', hvw]
  ring

private lemma hasDerivAt_artanh_cuboid_trd {u v w : ℝ} (hvw : v ^ 2 + w ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ Real.artanh (u / cuboidRadius u v t))
      (-(u * w) / ((v ^ 2 + w ^ 2) * cuboidRadius u v w)) w := by
  have hwv : w ^ 2 + v ^ 2 ≠ 0 := by rwa [add_comm]
  refine hasDerivAt_congr (hasDerivAt_artanh_cuboid_snd (u := u) (v := w) (w := v) hwv)
    (fun t ↦ by rw [cuboidRadius_perm1]) ?_
  rw [cuboidRadius_perm1]; ring

/-! #### Exact Partial Derivatives of $F_1, F_2, F_3$ -/

/-- First partial derivative $\partial_w F_1(u, v, w)$ off the coordinate planes. -/
theorem hasDerivAt_cuboidF1_trd {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    HasDerivAt (fun t ↦ cuboidF1 u v t)
      (-w * Real.arctan (u * v / (w * cuboidRadius u v w)) +
        v * Real.artanh (u / cuboidRadius u v w) +
        u * Real.artanh (v / cuboidRadius u v w)) w := by
  have hR : 0 < cuboidRadius u v w := cuboidRadius_pos_of_fst_ne_zero hu v w
  have hR2 : cuboidRadius u v w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := sq_cuboidRadius u v w
  have huv : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  have huw : u ^ 2 + w ^ 2 ≠ 0 := by positivity
  have hwu : w ^ 2 + u ^ 2 ≠ 0 := by positivity
  have hvw : v ^ 2 + w ^ 2 ≠ 0 := by positivity
  have hwv : w ^ 2 + v ^ 2 ≠ 0 := by positivity
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 w := hasDerivAt_id w
  have ht1 := (hasDerivAt_arctan_cuboid_trd (u := u) (v := v) (w := w) hu).const_mul (-(u ^ 2 / 2))
  have ht2 := (hasDerivAt_arctan_cuboid_snd (u := v) (v := w) (w := u) hv).const_mul (-(v ^ 2 / 2))
  have hp3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (2 * w / 2) w := by
    convert (hasDerivAt_pow 2 w).div_const 2 using 1
    ring
  have ht3 := hp3.mul (hasDerivAt_arctan_cuboid_fst (u := w) (v := u) (w := v) hw)
  have ht4 := (hid.const_mul v).mul
    (hasDerivAt_artanh_cuboid_trd (u := u) (v := v) (w := w) hvw)
  have ht5 := (hid.mul_const u).mul
    (hasDerivAt_artanh_cuboid_snd (u := v) (v := w) (w := u) hwu)
  have ht6 := (hasDerivAt_artanh_cuboid_fst (u := w) (v := u) (w := v) huv).const_mul (u * v)
  have hsum := (((ht1.add ht2).sub ht3).add ht4).add ht5 |>.add ht6
  refine hasDerivAt_congr hsum (fun t ↦ ?_) ?_
  · simp only [cuboidF1_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      cuboidRadius_perm1, cuboidRadius_perm2, cuboidRadius_perm3]
    ring
  · simp only [cuboidRadius_perm1, cuboidRadius_perm2, cuboidRadius_perm3]
    rw [hR2]
    field_simp [hR.ne', huv, huw, hvw, hwu, hwv]
    ring

/-- Second mixed partial derivative $\partial_v \partial_w F_1(u, v, w) = \mathrm{artanh}(u / R)$
off the coordinate planes. -/
theorem hasDerivAt_deriv_cuboidF1_trd_snd {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ cuboidF1 u t s) w)
      (Real.artanh (u / cuboidRadius u v w)) v := by
  have hR : 0 < cuboidRadius u v w := cuboidRadius_pos_of_fst_ne_zero hu v w
  have hvw : v ^ 2 + w ^ 2 ≠ 0 := by positivity
  have hwv : w ^ 2 + v ^ 2 ≠ 0 := by positivity
  have huw : u ^ 2 + w ^ 2 ≠ 0 := by positivity
  have heq : (fun t ↦ deriv (fun s ↦ cuboidF1 u t s) w) =ᶠ[𝓝 v]
      fun t ↦ -w * Real.arctan (u * t / (w * cuboidRadius u t w)) +
        t * Real.artanh (u / cuboidRadius u t w) +
        u * Real.artanh (t / cuboidRadius u t w) := by
    filter_upwards [eventually_ne_nhds hv] with t ht
    exact (hasDerivAt_cuboidF1_trd hu ht hw).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 v := hasDerivAt_id v
  have ht1 := (hasDerivAt_arctan_cuboid_trd (u := w) (v := u) (w := v) hw).const_mul (-w)
  have ht2 := hid.mul (hasDerivAt_artanh_cuboid_snd (u := u) (v := v) (w := w) hvw)
  have ht3 := (hasDerivAt_artanh_cuboid_fst (u := v) (v := u) (w := w) huw).const_mul u
  have hsum := (ht1.add ht2).add ht3
  refine hasDerivAt_congr hsum (fun t ↦ ?_) ?_
  · simp only [Pi.add_apply, Pi.mul_apply, cuboidRadius_perm1, cuboidRadius_perm3]
  · simp only [cuboidRadius_perm1, cuboidRadius_perm3]
    field_simp [hR.ne', hvw, hwv]
    ring

/-- Third mixed partial derivative $\partial_u \partial_v \partial_w F_1(u, v, w) = 1 / R$ off
the coordinate planes. -/
theorem hasDerivAt_mixed3_cuboidF1 {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    HasDerivAt (fun t ↦ deriv (fun y ↦ deriv (fun z ↦ cuboidF1 t y z) w) v)
      (1 / cuboidRadius u v w) u := by
  have hvw : v ^ 2 + w ^ 2 ≠ 0 := by positivity
  have heq : (fun t ↦ deriv (fun y ↦ deriv (fun z ↦ cuboidF1 t y z) w) v) =ᶠ[𝓝 u]
      fun t ↦ Real.artanh (t / cuboidRadius t v w) := by
    filter_upwards [eventually_ne_nhds hu] with t ht
    exact (hasDerivAt_deriv_cuboidF1_trd_snd ht hv hw).deriv
  exact (hasDerivAt_artanh_cuboid_fst hvw).congr_of_eventuallyEq heq

/-- First partial derivative $\partial_u F_2(u, v, w) = F_1(u, v, w)$ off the coordinate planes. -/
theorem hasDerivAt_cuboidF2_fst {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    HasDerivAt (fun t ↦ cuboidF2 t v w) (cuboidF1 u v w) u := by
  have hR : 0 < cuboidRadius u v w := cuboidRadius_pos_of_fst_ne_zero hu v w
  have hR2 : cuboidRadius u v w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := sq_cuboidRadius u v w
  have huv : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  have hvu : v ^ 2 + u ^ 2 ≠ 0 := by positivity
  have huw : u ^ 2 + w ^ 2 ≠ 0 := by positivity
  have hwu : w ^ 2 + u ^ 2 ≠ 0 := by positivity
  have hvw : v ^ 2 + w ^ 2 ≠ 0 := by positivity
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
  have ht1 : HasDerivAt (fun t : ℝ ↦ -(v * w * cuboidRadius t v w / 3))
      (-(v * w * (u / cuboidRadius u v w) / 3)) u :=
    (((hasDerivAt_cuboidRadius_fst hR).const_mul (v * w)).div_const 3).neg
  have hp2 : HasDerivAt (fun t : ℝ ↦ -(t ^ 3 / 6)) (-(3 * u ^ 2 / 6)) u := by
    have h := ((hasDerivAt_pow 3 u).div_const 6).neg
    convert h using 1
  have ht2 := hp2.mul (hasDerivAt_arctan_cuboid_fst (u := u) (v := v) (w := w) hu)
  have hp3 : HasDerivAt (fun t : ℝ ↦ -(t * v ^ 2 / 2)) (-(1 * v ^ 2 / 2)) u :=
    ((hid.mul_const (v ^ 2)).div_const 2).neg
  have ht3 := hp3.mul (hasDerivAt_arctan_cuboid_snd (u := v) (v := u) (w := w) hv)
  have hp4 : HasDerivAt (fun t : ℝ ↦ -(t * w ^ 2 / 2)) (-(1 * w ^ 2 / 2)) u :=
    ((hid.mul_const (w ^ 2)).div_const 2).neg
  have ht4 := hp4.mul (hasDerivAt_arctan_cuboid_trd (u := w) (v := v) (w := u) hw)
  have hp5 : HasDerivAt (fun t : ℝ ↦ t * v * w) (1 * v * w) u :=
    (hid.mul_const v).mul_const w
  have ht5 := hp5.mul (hasDerivAt_artanh_cuboid_fst hvw)
  have hp6 : HasDerivAt (fun t : ℝ ↦ (3 * t ^ 2 * w - w ^ 3) / 6)
      ((3 * (2 * u) * w) / 6) u := by
    have h := ((((hasDerivAt_pow 2 u).const_mul 3).mul_const w).sub_const (w ^ 3)).div_const 6
    convert h using 1; ring
  have ht6 := hp6.mul (hasDerivAt_artanh_cuboid_snd (u := v) (v := u) (w := w) huw)
  have hp7 : HasDerivAt (fun t : ℝ ↦ (3 * t ^ 2 * v - v ^ 3) / 6)
      ((3 * (2 * u) * v) / 6) u := by
    have h := ((((hasDerivAt_pow 2 u).const_mul 3).mul_const v).sub_const (v ^ 3)).div_const 6
    convert h using 1; ring
  have ht7 := hp7.mul (hasDerivAt_artanh_cuboid_trd (u := w) (v := v) (w := u) hvu)
  have hsum := (((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7
  refine hasDerivAt_congr hsum (fun t ↦ ?_) ?_
  · simp only [cuboidF2_def, Pi.add_apply, Pi.mul_apply]
    rw [cuboidRadius_perm4 t v w, cuboidRadius_perm5 t v w,
      show v * t / (w * cuboidRadius t v w) = t * v / (w * cuboidRadius t v w) by ring]
    ring
  · simp only [cuboidF1_def]
    rw [cuboidRadius_perm4 u v w, cuboidRadius_perm5 u v w,
      show u * w / (v * cuboidRadius u v w) = w * u / (v * cuboidRadius u v w) by ring,
      show v * u / (w * cuboidRadius u v w) = u * v / (w * cuboidRadius u v w) by ring, hR2]
    field_simp [hR.ne', huv, hvu, huw, hwu]
    ring

/-- Sixth mixed partial derivative
$\partial_w \partial_v \partial_u \partial_v \partial_w \partial_u F_2(u, v, w) = 3 v w / R^5 =
\partial_v \partial_w (1 / R)$ off the coordinate planes. -/
theorem hasDerivAt_mixed6_cuboidF2 {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    HasDerivAt
      (fun z ↦ deriv (fun y ↦ deriv (fun x ↦ deriv (fun y' ↦ deriv (fun z' ↦
        deriv (fun x' ↦ cuboidF2 x' y' z') x) z) y) u) v)
      (3 * v * w / cuboidRadius u v w ^ 5) w := by
  have hR : 0 < cuboidRadius u v w := cuboidRadius_pos_of_fst_ne_zero hu v w
  have hR2 : cuboidRadius u v w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := sq_cuboidRadius u v w
  have hstep1 : ∀ {x y z : ℝ}, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      deriv (fun x' ↦ cuboidF2 x' y z) x = cuboidF1 x y z := fun hx hy hz ↦
    (hasDerivAt_cuboidF2_fst hx hy hz).deriv
  have hstep2 : ∀ {x y z : ℝ}, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      deriv (fun z' ↦ deriv (fun x' ↦ cuboidF2 x' y z') x) z =
        -z * Real.arctan (x * y / (z * cuboidRadius x y z)) +
          y * Real.artanh (x / cuboidRadius x y z) +
          x * Real.artanh (y / cuboidRadius x y z) := by
    intro x y z hx hy hz
    have heq : (fun z' ↦ deriv (fun x' ↦ cuboidF2 x' y z') x) =ᶠ[𝓝 z]
        fun z' ↦ cuboidF1 x y z' := by
      filter_upwards [eventually_ne_nhds hz] with z' hz'
      exact hstep1 hx hy hz'
    exact (heq.deriv_eq).trans (hasDerivAt_cuboidF1_trd hx hy hz).deriv
  have hstep3 : ∀ {x y z : ℝ}, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      deriv (fun y' ↦ deriv (fun z' ↦ deriv (fun x' ↦ cuboidF2 x' y' z') x) z) y =
        Real.artanh (x / cuboidRadius x y z) := by
    intro x y z hx hy hz
    have heq : (fun y' ↦ deriv (fun z' ↦ deriv (fun x' ↦ cuboidF2 x' y' z') x) z) =ᶠ[𝓝 y]
        fun y' ↦ deriv (fun z' ↦ cuboidF1 x y' z') z := by
      filter_upwards [eventually_ne_nhds hy] with y' hy'
      have heq' : (fun z' ↦ deriv (fun x' ↦ cuboidF2 x' y' z') x) =ᶠ[𝓝 z]
          fun z' ↦ cuboidF1 x y' z' := by
        filter_upwards [eventually_ne_nhds hz] with z' hz'
        exact hstep1 hx hy' hz'
      exact heq'.deriv_eq
    exact (heq.deriv_eq).trans (hasDerivAt_deriv_cuboidF1_trd_snd hx hy hz).deriv
  have hstep4 : ∀ {x y z : ℝ}, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      deriv (fun x ↦ deriv (fun y' ↦ deriv (fun z' ↦
        deriv (fun x' ↦ cuboidF2 x' y' z') x) z) y) x =
          1 / cuboidRadius x y z := by
    intro x y z hx hy hz
    have hyz : y ^ 2 + z ^ 2 ≠ 0 := by positivity
    have heq : (fun x' ↦ deriv (fun y' ↦ deriv (fun z' ↦
        deriv (fun x'' ↦ cuboidF2 x'' y' z') x') z) y) =ᶠ[𝓝 x]
        fun x' ↦ Real.artanh (x' / cuboidRadius x' y z) := by
      filter_upwards [eventually_ne_nhds hx] with x' hx'
      exact hstep3 hx' hy hz
    exact (heq.deriv_eq).trans (hasDerivAt_artanh_cuboid_fst hyz).deriv
  have hstep5 : ∀ {y z : ℝ}, y ≠ 0 → z ≠ 0 →
      deriv (fun y' ↦ deriv (fun x ↦ deriv (fun y'' ↦ deriv (fun z' ↦
        deriv (fun x' ↦ cuboidF2 x' y'' z') x) z) y') u) y =
          -y / cuboidRadius u y z ^ 3 := by
    intro y z hy hz
    have heq : (fun y' ↦ deriv (fun x ↦ deriv (fun y'' ↦ deriv (fun z' ↦
        deriv (fun x' ↦ cuboidF2 x' y'' z') x) z) y') u) =ᶠ[𝓝 y]
        fun y' ↦ 1 / cuboidRadius u y' z := by
      filter_upwards [eventually_ne_nhds hy] with y' hy'
      exact hstep4 hu hy' hz
    have hRy : 0 < cuboidRadius u y z := cuboidRadius_pos_of_fst_ne_zero hu y z
    have hinv : HasDerivAt (fun y' ↦ 1 / cuboidRadius u y' z)
        (-y / cuboidRadius u y z ^ 3) y := by
      have hd := (hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_cuboidRadius_snd hRy) hRy.ne'
      refine hd.congr_deriv ?_
      field_simp [hRy.ne']; ring
    exact (heq.deriv_eq).trans hinv.deriv
  have heq6 : (fun z ↦ deriv (fun y ↦ deriv (fun x ↦ deriv (fun y' ↦ deriv (fun z' ↦
      deriv (fun x' ↦ cuboidF2 x' y' z') x) z) y) u) v) =ᶠ[𝓝 w]
      fun z ↦ -v / cuboidRadius u v z ^ 3 := by
    filter_upwards [eventually_ne_nhds hw] with z hz
    exact hstep5 hv hz
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq6
  have hpow : HasDerivAt (fun z ↦ cuboidRadius u v z ^ 3)
      (3 * cuboidRadius u v w ^ 2 * (w / cuboidRadius u v w)) w := by
    have h := (hasDerivAt_cuboidRadius_trd hR).pow 3
    convert h using 1
  have hdiv := (hasDerivAt_const w (-v)).div hpow (pow_ne_zero 3 hR.ne')
  refine hdiv.congr_deriv ?_
  field_simp [hR.ne']; ring

/-- First partial derivative $\partial_u F_3(u, v, w)$ for all $u \ne 0$ and all
$v, w \in \mathbb{R}$. -/
theorem hasDerivAt_cuboidF3_fst {u : ℝ} (hu : u ≠ 0) (v w : ℝ) :
    HasDerivAt (fun t ↦ cuboidF3 t v w)
      (u * cuboidRadius u v w - v * w * Real.arctan (v * w / (u * cuboidRadius u v w)) -
        u * v * Real.artanh (v / cuboidRadius u v w) -
        u * w * Real.artanh (w / cuboidRadius u v w)) u := by
  have hR : 0 < cuboidRadius u v w := cuboidRadius_pos_of_fst_ne_zero hu v w
  have hR2 : cuboidRadius u v w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := sq_cuboidRadius u v w
  have huv : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  have hvu : v ^ 2 + u ^ 2 ≠ 0 := by positivity
  have huw : u ^ 2 + w ^ 2 ≠ 0 := by positivity
  have hwu : w ^ 2 + u ^ 2 ≠ 0 := by positivity
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
  have hp1 : HasDerivAt (fun t : ℝ ↦ (3 * t ^ 2 - cuboidRadius t v w ^ 2) / 6)
      ((3 * (2 * u) - 2 * cuboidRadius u v w * (u / cuboidRadius u v w)) / 6) u := by
    have h := (((hasDerivAt_pow 2 u).const_mul 3).sub
      ((hasDerivAt_cuboidRadius_fst hR).pow 2)).div_const 6
    convert h using 1; ring
  have ht1 : HasDerivAt
      ((fun t ↦ (3 * t ^ 2 - cuboidRadius t v w ^ 2) / 6) * fun t ↦ cuboidRadius t v w)
      ((6 * u ^ 3 + 3 * u * v ^ 2 + 3 * u * w ^ 2) / (6 * cuboidRadius u v w)) u := by
    convert hp1.mul (hasDerivAt_cuboidRadius_fst hR) using 1
    rw [show 6 * u ^ 3 + 3 * u * v ^ 2 + 3 * u * w ^ 2 =
        3 * u ^ 3 + 3 * u * cuboidRadius u v w ^ 2 by rw [hR2]; ring]
    field_simp [hR.ne']; ring
  have hp2 : HasDerivAt (fun t : ℝ ↦ -(t * v * w)) (-(1 * v * w)) u :=
    ((hid.mul_const v).mul_const w).neg
  have ht2 := hp2.mul (hasDerivAt_arctan_cuboid_fst (u := u) (v := v) (w := w) hu)
  have hp3 : HasDerivAt (fun t : ℝ ↦ v * (w ^ 2 - t ^ 2) / 2)
      (v * (0 - 2 * u) / 2) u := by
    have h := (((hasDerivAt_pow 2 u).const_sub (w ^ 2)).const_mul v).div_const 2
    convert h using 1; ring
  have ht3 := hp3.mul (hasDerivAt_artanh_cuboid_snd (u := v) (v := u) (w := w) huw)
  have hp4 : HasDerivAt (fun t : ℝ ↦ w * (v ^ 2 - t ^ 2) / 2)
      (w * (0 - 2 * u) / 2) u := by
    have h := (((hasDerivAt_pow 2 u).const_sub (v ^ 2)).const_mul w).div_const 2
    convert h using 1; ring
  have ht4 := hp4.mul (hasDerivAt_artanh_cuboid_trd (u := w) (v := v) (w := u) hvu)
  have hsum := ((ht1.add ht2).add ht3).add ht4
  refine hasDerivAt_congr hsum (fun t ↦ ?_) ?_
  · simp only [cuboidF3_def, Pi.add_apply, Pi.mul_apply]
    rw [cuboidRadius_perm4 t v w, cuboidRadius_perm5 t v w]
    ring
  · have huR : u * cuboidRadius u v w = u * (u ^ 2 + v ^ 2 + w ^ 2) / cuboidRadius u v w := by
      rw [← hR2]; field_simp [hR.ne']
    rw [cuboidRadius_perm4 u v w, cuboidRadius_perm5 u v w, hR2, huR]
    field_simp [hR.ne', huv, hvu, huw, hwu]
    ring

/-- Second mixed partial derivative $\partial_v \partial_u F_3(u, v, w)$ for all $u \ne 0$ and
$v, w \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_cuboidF3_fst_snd {u : ℝ} (hu : u ≠ 0) (v w : ℝ) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ cuboidF3 s t w) u)
      (-w * Real.arctan (v * w / (u * cuboidRadius u v w)) -
        u * Real.artanh (v / cuboidRadius u v w)) v := by
  have hR : 0 < cuboidRadius u v w := cuboidRadius_pos_of_fst_ne_zero hu v w
  have huv : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  have hvu : v ^ 2 + u ^ 2 ≠ 0 := by positivity
  have huw : u ^ 2 + w ^ 2 ≠ 0 := by positivity
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 v := hasDerivAt_id v
  have ht1 := (hasDerivAt_cuboidRadius_snd hR).const_mul u
  have ht2 := (hid.mul_const (-w)).mul (hasDerivAt_arctan_cuboid_snd (u := u) (v := v) (w := w) hu)
  have ht3 := (hid.const_mul (-u)).mul
    (hasDerivAt_artanh_cuboid_fst (u := v) (v := u) (w := w) huw)
  have ht4 := (hasDerivAt_artanh_cuboid_snd (u := w) (v := v) (w := u) hvu).const_mul (-u * w)
  have hsum := ((ht1.add ht2).add ht3).add ht4
  refine hasDerivAt_congr hsum (fun t ↦ ?_) ?_
  · rw [(hasDerivAt_cuboidF3_fst hu t w).deriv]
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [cuboidRadius_perm4 u t w, cuboidRadius_perm5 u t w]
    ring
  · rw [cuboidRadius_perm4 u v w, cuboidRadius_perm5 u v w]
    field_simp [hR.ne', huv, hvu]
    ring

/-- Third mixed partial derivative $\partial_w \partial_v \partial_u F_3(u, v, w) =
-\arctan(v w / (u R))$ for all $u \ne 0$ and $v, w \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_cuboidF3_fst_snd_trd {u : ℝ} (hu : u ≠ 0) (v w : ℝ) :
    HasDerivAt (fun t ↦ deriv (fun y ↦ deriv (fun x ↦ cuboidF3 x y t) u) v)
      (-Real.arctan (v * w / (u * cuboidRadius u v w))) w := by
  have hR : 0 < cuboidRadius u v w := cuboidRadius_pos_of_fst_ne_zero hu v w
  have huw : u ^ 2 + w ^ 2 ≠ 0 := by positivity
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 w := hasDerivAt_id w
  have ht1 := hid.neg.mul (hasDerivAt_arctan_cuboid_trd (u := u) (v := v) (w := w) hu)
  have ht2 := (hasDerivAt_artanh_cuboid_trd (u := v) (v := u) (w := w) huw).const_mul (-u)
  have hsum := ht1.add ht2
  refine hasDerivAt_congr hsum (fun t ↦ ?_) ?_
  · rw [(hasDerivAt_deriv_cuboidF3_fst_snd hu v t).deriv]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, cuboidRadius_perm4]
    ring
  · simp only [Pi.neg_apply, cuboidRadius_perm4]
    field_simp [hR.ne', huw]
    ring

/-- Sixth mixed partial derivative
$\partial_u \partial_w \partial_v \partial_w \partial_v \partial_u F_3(u, v, w) =
3 u^2 / R^5 - 1 / R^3 = \partial_u^2 (1 / R)$ for all $u \ne 0$ and $v, w \in \mathbb{R}$. -/
theorem hasDerivAt_mixed6_cuboidF3 {u : ℝ} (hu : u ≠ 0) (v w : ℝ) :
    HasDerivAt
      (fun x ↦ deriv (fun z ↦ deriv (fun y ↦ deriv (fun z' ↦ deriv (fun y' ↦
        deriv (fun x' ↦ cuboidF3 x' y' z') x) y) z) v) w)
      (3 * u ^ 2 / cuboidRadius u v w ^ 5 - 1 / cuboidRadius u v w ^ 3) u := by
  have hR : 0 < cuboidRadius u v w := cuboidRadius_pos_of_fst_ne_zero hu v w
  have hR2 : cuboidRadius u v w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := sq_cuboidRadius u v w
  have hstep4 : ∀ {x y z : ℝ}, x ≠ 0 →
      deriv (fun y' ↦ deriv (fun z' ↦ deriv (fun y'' ↦
        deriv (fun x' ↦ cuboidF3 x' y'' z') x) y') z) y =
          -(x * z / ((x ^ 2 + y ^ 2) * cuboidRadius x y z)) := by
    intro x y z hx
    have hfun : (fun y' ↦ deriv (fun z' ↦ deriv (fun y'' ↦
        deriv (fun x' ↦ cuboidF3 x' y'' z') x) y') z) =
        fun y' ↦ -Real.arctan (y' * z / (x * cuboidRadius x y' z)) :=
      funext fun y' ↦ (hasDerivAt_deriv_cuboidF3_fst_snd_trd hx y' z).deriv
    rw [hfun]
    exact (hasDerivAt_arctan_cuboid_snd (u := x) (v := y) (w := z) hx).neg.deriv
  have hstep5 : ∀ {x y z : ℝ}, x ≠ 0 →
      deriv (fun z' ↦ deriv (fun y' ↦ deriv (fun z'' ↦ deriv (fun y'' ↦
        deriv (fun x' ↦ cuboidF3 x' y'' z'') x) y') z') y) z =
          -x / cuboidRadius x y z ^ 3 := by
    intro x y z hx
    have hfun : (fun z' ↦ deriv (fun y' ↦ deriv (fun z'' ↦ deriv (fun y'' ↦
        deriv (fun x' ↦ cuboidF3 x' y'' z'') x) y') z') y) =
        fun z' ↦ -(x * z' / ((x ^ 2 + y ^ 2) * cuboidRadius x y z')) :=
      funext fun z' ↦ hstep4 hx
    rw [hfun]
    have hRx : 0 < cuboidRadius x y z := cuboidRadius_pos_of_fst_ne_zero hx y z
    have hRx2 : cuboidRadius x y z ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := sq_cuboidRadius x y z
    have hxy : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 z := hasDerivAt_id z
    have hnum : HasDerivAt (fun z' : ℝ ↦ x * z') (x * 1) z := hid.const_mul x
    have hden : HasDerivAt (fun z' : ℝ ↦ (x ^ 2 + y ^ 2) * cuboidRadius x y z')
        ((x ^ 2 + y ^ 2) * (z / cuboidRadius x y z)) z :=
      (hasDerivAt_cuboidRadius_trd hRx).const_mul (x ^ 2 + y ^ 2)
    have hdiv := (hnum.div hden (mul_ne_zero hxy hRx.ne')).neg
    have hdiv' : HasDerivAt (fun z' : ℝ ↦ -(x * z' / ((x ^ 2 + y ^ 2) * cuboidRadius x y z')))
        (-x / cuboidRadius x y z ^ 3) z := by
      refine hdiv.congr_deriv ?_
      field_simp [hRx.ne', hxy]
      rw [hRx2]; ring
    exact hdiv'.deriv
  have heq6 : (fun x ↦ deriv (fun z ↦ deriv (fun y ↦ deriv (fun z' ↦ deriv (fun y' ↦
      deriv (fun x' ↦ cuboidF3 x' y' z') x) y) z) v) w) =ᶠ[𝓝 u]
      fun x ↦ -x / cuboidRadius x v w ^ 3 := by
    filter_upwards [eventually_ne_nhds hu] with x hx
    exact hstep5 hx
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq6
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
  have hpow : HasDerivAt (fun x ↦ cuboidRadius x v w ^ 3)
      (3 * cuboidRadius u v w ^ 2 * (u / cuboidRadius u v w)) u := by
    have h := (hasDerivAt_cuboidRadius_fst hR).pow 3
    convert h using 1
  have hdiv := hid.neg.div hpow (pow_ne_zero 3 hR.ne')
  refine hdiv.congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp [hR.ne']
  rw [hR2]; ring

/-! ### 2. Waldvogel Cuboid Potential and Hertz / Maxwell Fields -/

/-- Sign index set $\{-1, 1\} \subset \mathbb{R}$ used in the 8-vertex and 64-vertex cuboid
alternating sums. -/
def pmOneSet : Finset ℝ := {-1, 1}

@[simp]
theorem mem_pmOneSet {s : ℝ} : s ∈ pmOneSet ↔ s = -1 ∨ s = 1 := by
  simp [pmOneSet]

@[simp]
theorem sum_pmOneSet (f : ℝ → ℝ) : ∑ s ∈ pmOneSet, f s = f (-1) + f 1 := by
  rw [pmOneSet, Finset.sum_insert (by norm_num), Finset.sum_singleton]

/-- Waldvogel 8-vertex scalar Newtonian potential $\Phi(x, y, z)$ of a centered cuboid of dimensions
$a \times b \times c$. -/
def cuboidPotentialPhi (a b c x y z : ℝ) : ℝ :=
  ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet,
    i * j * k * cuboidF1 (x + i * (a / 2)) (y + j * (b / 2)) (z + k * (c / 2))

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidPotentialPhi`. -/
theorem cuboidPotentialPhi_def (a b c x y z : ℝ) :
    cuboidPotentialPhi a b c x y z =
      ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet,
        i * j * k * cuboidF1 (x + i * (a / 2)) (y + j * (b / 2)) (z + k * (c / 2)) := (rfl)

/-- Vacuum magnetic permeability $\mu_0 = 4\pi \times 10^{-7}\,\mathrm{N/A}^2$. -/
def vacuumPermeability : ℝ :=
  4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ)

/-- Defining formula for `Papers.«arxiv-2509.26274».vacuumPermeability`. -/
theorem vacuumPermeability_def :
    vacuumPermeability = 4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ) := (rfl)

/-- Cartesian gradient $\nabla f = (\partial_x f, \partial_y f, \partial_z f)$ on $\mathbb{R}^3$.
-/
def vecGradient (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![coordDeriv 0 f r, coordDeriv 1 f r, coordDeriv 2 f r]

/-- Defining formula for `Papers.«arxiv-2509.26274».vecGradient`. -/
theorem vecGradient_def (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vecGradient f r = WithLp.toLp 2 ![coordDeriv 0 f r, coordDeriv 1 f r, coordDeriv 2 f r] :=
  (rfl)

@[simp]
theorem vecGradient_apply_zero (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vecGradient f r).ofLp 0 = coordDeriv 0 f r := (rfl)

@[simp]
theorem vecGradient_apply_one (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vecGradient f r).ofLp 1 = coordDeriv 1 f r := (rfl)

@[simp]
theorem vecGradient_apply_two (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vecGradient f r).ofLp 2 = coordDeriv 2 f r := (rfl)

/-- Cartesian divergence $\nabla \cdot \mathbf{F} = \partial_x F_x + \partial_y F_y +
\partial_z F_z$ on $\mathbb{R}^3$. -/
def vecDivergence (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  coordDeriv 0 (fun x ↦ (F x).ofLp 0) r +
    coordDeriv 1 (fun x ↦ (F x).ofLp 1) r +
    coordDeriv 2 (fun x ↦ (F x).ofLp 2) r

/-- Defining formula for `Papers.«arxiv-2509.26274».vecDivergence`. -/
theorem vecDivergence_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    vecDivergence F r =
      coordDeriv 0 (fun x ↦ (F x).ofLp 0) r +
        coordDeriv 1 (fun x ↦ (F x).ofLp 1) r +
        coordDeriv 2 (fun x ↦ (F x).ofLp 2) r := (rfl)

/-- Cartesian curl $\nabla \times \mathbf{F}$ on $\mathbb{R}^3$. -/
def vecCurl (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    coordDeriv 1 (fun x ↦ (F x).ofLp 2) r - coordDeriv 2 (fun x ↦ (F x).ofLp 1) r,
    coordDeriv 2 (fun x ↦ (F x).ofLp 0) r - coordDeriv 0 (fun x ↦ (F x).ofLp 2) r,
    coordDeriv 0 (fun x ↦ (F x).ofLp 1) r - coordDeriv 1 (fun x ↦ (F x).ofLp 0) r]

/-- Defining formula for `Papers.«arxiv-2509.26274».vecCurl`. -/
theorem vecCurl_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    vecCurl F r = WithLp.toLp 2 ![
      coordDeriv 1 (fun x ↦ (F x).ofLp 2) r - coordDeriv 2 (fun x ↦ (F x).ofLp 1) r,
      coordDeriv 2 (fun x ↦ (F x).ofLp 0) r - coordDeriv 0 (fun x ↦ (F x).ofLp 2) r,
      coordDeriv 0 (fun x ↦ (F x).ofLp 1) r - coordDeriv 1 (fun x ↦ (F x).ofLp 0) r] :=
  (rfl)

@[simp]
theorem vecCurl_apply_zero (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vecCurl F r).ofLp 0 =
      coordDeriv 1 (fun x ↦ (F x).ofLp 2) r - coordDeriv 2 (fun x ↦ (F x).ofLp 1) r := (rfl)

@[simp]
theorem vecCurl_apply_one (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vecCurl F r).ofLp 1 =
      coordDeriv 2 (fun x ↦ (F x).ofLp 0) r - coordDeriv 0 (fun x ↦ (F x).ofLp 2) r := (rfl)

@[simp]
theorem vecCurl_apply_two (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vecCurl F r).ofLp 2 =
      coordDeriv 0 (fun x ↦ (F x).ofLp 1) r - coordDeriv 1 (fun x ↦ (F x).ofLp 0) r := (rfl)

/-- Cartesian scalar Laplacian $\Delta f = \partial_x^2 f + \partial_y^2 f + \partial_z^2 f$
on $\mathbb{R}^3$. -/
def scalarLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  coordDeriv 0 (coordDeriv 0 f) r +
    coordDeriv 1 (coordDeriv 1 f) r +
    coordDeriv 2 (coordDeriv 2 f) r

/-- Defining formula for `Papers.«arxiv-2509.26274».scalarLaplacian`. -/
theorem scalarLaplacian_def (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    scalarLaplacian f r =
      coordDeriv 0 (coordDeriv 0 f) r +
        coordDeriv 1 (coordDeriv 1 f) r +
        coordDeriv 2 (coordDeriv 2 f) r := (rfl)

/-- Componentwise Cartesian vector Laplacian
$\Delta \mathbf{F} = (\Delta F_x, \Delta F_y, \Delta F_z)$ on $\mathbb{R}^3$. -/
def vecLaplacian (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    scalarLaplacian (fun x ↦ (F x).ofLp 0) r,
    scalarLaplacian (fun x ↦ (F x).ofLp 1) r,
    scalarLaplacian (fun x ↦ (F x).ofLp 2) r]

/-- Defining formula for `Papers.«arxiv-2509.26274».vecLaplacian`. -/
theorem vecLaplacian_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    vecLaplacian F r = WithLp.toLp 2 ![
      scalarLaplacian (fun x ↦ (F x).ofLp 0) r,
      scalarLaplacian (fun x ↦ (F x).ofLp 1) r,
      scalarLaplacian (fun x ↦ (F x).ofLp 2) r] := (rfl)

@[simp]
theorem vecLaplacian_apply_zero (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vecLaplacian F r).ofLp 0 = scalarLaplacian (fun x ↦ (F x).ofLp 0) r := (rfl)

@[simp]
theorem vecLaplacian_apply_one (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vecLaplacian F r).ofLp 1 = scalarLaplacian (fun x ↦ (F x).ofLp 1) r := (rfl)

@[simp]
theorem vecLaplacian_apply_two (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vecLaplacian F r).ofLp 2 = scalarLaplacian (fun x ↦ (F x).ofLp 2) r := (rfl)

/-- Magnetic Hertz vector
$\mathbf{Z}(\mathbf{r}) = \frac{\mu_0}{4\pi} \mathbf{M}\,\Phi(\mathbf{r})$ of a uniformly
magnetized cuboid $a \times b \times c$ with magnetization $\mathbf{M}$. -/
def hertzVector (a b c : ℝ) (M r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (vacuumPermeability / (4 * Real.pi) *
    cuboidPotentialPhi a b c (r.ofLp 0) (r.ofLp 1) (r.ofLp 2)) • M

/-- Defining formula for `Papers.«arxiv-2509.26274».hertzVector`. -/
theorem hertzVector_def (a b c : ℝ) (M r : EuclideanSpace ℝ (Fin 3)) :
    hertzVector a b c M r =
      (vacuumPermeability / (4 * Real.pi) *
        cuboidPotentialPhi a b c (r.ofLp 0) (r.ofLp 1) (r.ofLp 2)) • M := (rfl)

/-- Magnetic vector potential $\mathbf{A}(\mathbf{r}) = \nabla \times \mathbf{Z}(\mathbf{r})$. -/
def magneticVectorPotential (a b c : ℝ) (M r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vecCurl (hertzVector a b c M) r

/-- Defining formula for `Papers.«arxiv-2509.26274».magneticVectorPotential`. -/
theorem magneticVectorPotential_def (a b c : ℝ) (M r : EuclideanSpace ℝ (Fin 3)) :
    magneticVectorPotential a b c M r = vecCurl (hertzVector a b c M) r := (rfl)

/-- Magnetic flux density $\mathbf{B}(\mathbf{r}) = \nabla \times \mathbf{A}(\mathbf{r}) =
\nabla \times \nabla \times \mathbf{Z}(\mathbf{r})$. -/
def magneticField (a b c : ℝ) (M r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vecCurl (magneticVectorPotential a b c M) r

/-- Defining formula for `Papers.«arxiv-2509.26274».magneticField`. -/
theorem magneticField_def (a b c : ℝ) (M r : EuclideanSpace ℝ (Fin 3)) :
    magneticField a b c M r = vecCurl (magneticVectorPotential a b c M) r := (rfl)

private lemma coordDeriv_eq_fderiv_single {d : ℕ} (k : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g x) :
    coordDeriv k g x = fderiv ℝ g x (EuclideanSpace.single k 1) := by
  rw [coordDeriv_def]
  have hline : (fun s : ℝ ↦ g (WithLp.toLp 2 (Function.update x.ofLp k s))) =
      fun s ↦ g (x + (s - x.ofLp k) • EuclideanSpace.single k 1) := by
    ext s; congr 1; ext ℓ
    by_cases hℓ : ℓ = k
    · subst hℓ
      simp [EuclideanSpace.single]
    · simp [hℓ, EuclideanSpace.single]
  rw [hline]
  have hinner : HasDerivAt (fun s : ℝ ↦ x + (s - x.ofLp k) • EuclideanSpace.single k 1)
      ((1 : ℝ) • EuclideanSpace.single k 1) (x.ofLp k) := by
    have h := (((hasDerivAt_id (x.ofLp k)).sub_const (x.ofLp k)).smul_const
      (EuclideanSpace.single k (1 : ℝ))).const_add x
    simpa using h
  have hfg : HasFDerivAt g (fderiv ℝ g x)
      (x + (x.ofLp k - x.ofLp k) • EuclideanSpace.single k 1) := by
    simpa using hg.hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ g (x + (s - x.ofLp k) • EuclideanSpace.single k 1))
      (fderiv ℝ g x (EuclideanSpace.single k 1)) (x.ofLp k) := by
    simpa only [Function.comp_def, one_smul] using hfg.comp_hasDerivAt (x.ofLp k) hinner
  exact hcomp.deriv

private lemma hasFDerivAt_fderiv_apply {d : ℕ} (k : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ fderiv ℝ g y (EuclideanSpace.single k 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
        (fderiv ℝ (fderiv ℝ g) x)) x := by
  have hfd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).hasFDerivAt.comp x
    (hfd x).hasFDerivAt

private lemma differentiable_coordDeriv_of_contDiff {d : ℕ} (k : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g) :
    Differentiable ℝ (coordDeriv k g) := by
  have heq : coordDeriv k g = fun y ↦ fderiv ℝ g y (EuclideanSpace.single k 1) :=
    funext fun y ↦ coordDeriv_eq_fderiv_single k (hg.differentiable (by norm_num) y)
  rw [heq]
  exact fun y ↦ (hasFDerivAt_fderiv_apply k hg y).differentiableAt

private lemma coordDeriv_comm_of_contDiff {d : ℕ} (i j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 2 f) :
    coordDeriv i (coordDeriv j f) x = coordDeriv j (coordDeriv i f) x := by
  have h_eq : ∀ (k : Fin d), coordDeriv k f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1) :=
    fun k ↦ funext fun y ↦ coordDeriv_eq_fderiv_single k (hf.differentiable (by norm_num) y)
  have hcj := hasFDerivAt_fderiv_apply j hf x
  have hci := hasFDerivAt_fderiv_apply i hf x
  rw [h_eq j, coordDeriv_eq_fderiv_single i hcj.differentiableAt,
    h_eq i, coordDeriv_eq_fderiv_single j hci.differentiableAt,
    hcj.fderiv, hci.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private lemma coordDeriv_add_at {d : ℕ} (k : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv k (fun y ↦ f y + g y) x = coordDeriv k f x + coordDeriv k g x := by
  have hadd : DifferentiableAt ℝ (fun y ↦ f y + g y) x := hf.add hg
  rw [coordDeriv_eq_fderiv_single k hadd,
    coordDeriv_eq_fderiv_single k hf, coordDeriv_eq_fderiv_single k hg]
  change fderiv ℝ (f + g) x (EuclideanSpace.single k 1) = _
  rw [fderiv_add hf hg]
  rfl

private lemma coordDeriv_sub_at {d : ℕ} (k : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv k (fun y ↦ f y - g y) x = coordDeriv k f x - coordDeriv k g x := by
  have hsub : DifferentiableAt ℝ (fun y ↦ f y - g y) x := hf.sub hg
  rw [coordDeriv_eq_fderiv_single k hsub,
    coordDeriv_eq_fderiv_single k hf, coordDeriv_eq_fderiv_single k hg]
  change fderiv ℝ (f - g) x (EuclideanSpace.single k 1) = _
  rw [fderiv_sub hf hg]
  rfl

private lemma coordDeriv_const_mul_at {d : ℕ} (k : Fin d) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv k (fun y ↦ c * f y) x = c * coordDeriv k f x := by
  rw [coordDeriv_eq_fderiv_single k (hf.const_mul c),
    coordDeriv_eq_fderiv_single k hf, fderiv_const_mul hf c]
  rfl

/-- Vector calculus curl-curl identity
$\nabla \times (\nabla \times \mathbf{F}) = \nabla(\nabla \cdot \mathbf{F}) - \Delta \mathbf{F}$
for every $C^2$ vector field $\mathbf{F}$ on $\mathbb{R}^3$. -/
theorem vecCurl_vecCurl_eq_vecGradient_vecDivergence_sub_vecLaplacian
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF0 : ContDiff ℝ 2 fun x ↦ (F x).ofLp 0)
    (hF1 : ContDiff ℝ 2 fun x ↦ (F x).ofLp 1)
    (hF2 : ContDiff ℝ 2 fun x ↦ (F x).ofLp 2)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vecCurl (vecCurl F) r = vecGradient (vecDivergence F) r - vecLaplacian F r := by
  have hd1 : ∀ (k : Fin 3) {g : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ 2 g →
      Differentiable ℝ (coordDeriv k g) := fun k _ hg ↦ differentiable_coordDeriv_of_contDiff k hg
  have hdiv : vecDivergence F = fun y ↦
      (coordDeriv 0 (fun x ↦ (F x).ofLp 0) y + coordDeriv 1 (fun x ↦ (F x).ofLp 1) y) +
        coordDeriv 2 (fun x ↦ (F x).ofLp 2) y := by
    ext y; simp only [vecDivergence_def]
  ext i
  fin_cases i
  · change (vecCurl (vecCurl F) r).ofLp 0 =
      (vecGradient (vecDivergence F) r).ofLp 0 - (vecLaplacian F r).ofLp 0
    rw [vecCurl_apply_zero, vecGradient_apply_zero, vecLaplacian_apply_zero, hdiv]
    simp only [vecCurl_apply_one, vecCurl_apply_two, scalarLaplacian_def]
    rw [coordDeriv_sub_at 1 (hd1 0 hF1 r) (hd1 1 hF0 r),
      coordDeriv_sub_at 2 (hd1 2 hF0 r) (hd1 0 hF2 r),
      coordDeriv_add_at 0 ((hd1 0 hF0 r).fun_add (hd1 1 hF1 r)) (hd1 2 hF2 r),
      coordDeriv_add_at 0 (hd1 0 hF0 r) (hd1 1 hF1 r),
      coordDeriv_comm_of_contDiff 1 0 hF1,
      coordDeriv_comm_of_contDiff 2 0 hF2]
    ring
  · change (vecCurl (vecCurl F) r).ofLp 1 =
      (vecGradient (vecDivergence F) r).ofLp 1 - (vecLaplacian F r).ofLp 1
    rw [vecCurl_apply_one, vecGradient_apply_one, vecLaplacian_apply_one, hdiv]
    simp only [vecCurl_apply_zero, vecCurl_apply_two, scalarLaplacian_def]
    rw [coordDeriv_sub_at 2 (hd1 1 hF2 r) (hd1 2 hF1 r),
      coordDeriv_sub_at 0 (hd1 0 hF1 r) (hd1 1 hF0 r),
      coordDeriv_add_at 1 ((hd1 0 hF0 r).fun_add (hd1 1 hF1 r)) (hd1 2 hF2 r),
      coordDeriv_add_at 1 (hd1 0 hF0 r) (hd1 1 hF1 r),
      coordDeriv_comm_of_contDiff 2 1 hF2,
      coordDeriv_comm_of_contDiff 0 1 hF0]
    ring
  · change (vecCurl (vecCurl F) r).ofLp 2 =
      (vecGradient (vecDivergence F) r).ofLp 2 - (vecLaplacian F r).ofLp 2
    rw [vecCurl_apply_two, vecGradient_apply_two, vecLaplacian_apply_two, hdiv]
    simp only [vecCurl_apply_zero, vecCurl_apply_one, scalarLaplacian_def]
    rw [coordDeriv_sub_at 0 (hd1 2 hF0 r) (hd1 0 hF2 r),
      coordDeriv_sub_at 1 (hd1 1 hF2 r) (hd1 2 hF1 r),
      coordDeriv_add_at 2 ((hd1 0 hF0 r).fun_add (hd1 1 hF1 r)) (hd1 2 hF2 r),
      coordDeriv_add_at 2 (hd1 0 hF0 r) (hd1 1 hF1 r),
      coordDeriv_comm_of_contDiff 0 2 hF0,
      coordDeriv_comm_of_contDiff 1 2 hF1]
    ring

/-- Expansion of the cuboid magnetic field $\mathbf{B}(\mathbf{r}) =
\frac{\mu_0}{4\pi}\bigl(\nabla(\nabla \cdot (\mathbf{M}\Phi)) - \Delta(\mathbf{M}\Phi)\bigr)$
at every point where $\Phi$ is $C^2$. -/
theorem magneticField_eq_vecGradient_vecDivergence_sub_vecLaplacian
    (a b c : ℝ) (M r : EuclideanSpace ℝ (Fin 3))
    (hPhi : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 3) ↦
      cuboidPotentialPhi a b c (x.ofLp 0) (x.ofLp 1) (x.ofLp 2)) :
    magneticField a b c M r =
      (vacuumPermeability / (4 * Real.pi)) •
        (vecGradient (vecDivergence (fun x ↦
          cuboidPotentialPhi a b c (x.ofLp 0) (x.ofLp 1) (x.ofLp 2) • M)) r -
        vecLaplacian (fun x ↦
          cuboidPotentialPhi a b c (x.ofLp 0) (x.ofLp 1) (x.ofLp 2) • M) r) := by
  let κ : ℝ := vacuumPermeability / (4 * Real.pi)
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ cuboidPotentialPhi a b c (x.ofLp 0) (x.ofLp 1) (x.ofLp 2) • M
  have hG_comp : ∀ k : Fin 3, ContDiff ℝ 2 fun x ↦ (G x).ofLp k := fun k ↦ by
    simpa [G, PiLp.smul_apply, smul_eq_mul, mul_comm] using hPhi.mul contDiff_const
  have hZ : hertzVector a b c M = fun x ↦ κ • G x := by
    ext x k; simp [hertzVector_def, κ, G, mul_assoc]
  have hd1 : ∀ (k : Fin 3) {g : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ 2 g →
      Differentiable ℝ (coordDeriv k g) := fun k _ hg ↦ differentiable_coordDeriv_of_contDiff k hg
  have hZ_comp : ∀ k : Fin 3, ContDiff ℝ 2 fun x ↦ (hertzVector a b c M x).ofLp k := fun k ↦ by
    rw [hZ]; simpa [PiLp.smul_apply, smul_eq_mul] using contDiff_const.mul (hG_comp k)
  change vecCurl (vecCurl (hertzVector a b c M)) r = _
  rw [vecCurl_vecCurl_eq_vecGradient_vecDivergence_sub_vecLaplacian
    (hZ_comp 0) (hZ_comp 1) (hZ_comp 2) r, hZ]
  have hdiv_eq : vecDivergence (fun x ↦ κ • G x) = fun x ↦ κ * vecDivergence G x := by
    ext x
    simp only [vecDivergence_def, PiLp.smul_apply, smul_eq_mul]
    rw [coordDeriv_const_mul_at 0 κ ((hG_comp 0).differentiable (by norm_num) x),
      coordDeriv_const_mul_at 1 κ ((hG_comp 1).differentiable (by norm_num) x),
      coordDeriv_const_mul_at 2 κ ((hG_comp 2).differentiable (by norm_num) x)]
    ring
  have hdiv_diff : DifferentiableAt ℝ (vecDivergence G) r :=
    ((hd1 0 (hG_comp 0) r).add (hd1 1 (hG_comp 1) r)).add (hd1 2 (hG_comp 2) r)
  have hlap : ∀ j k : Fin 3,
      coordDeriv k (coordDeriv k (fun y ↦ κ * (G y).ofLp j)) r =
        κ * coordDeriv k (coordDeriv k (fun y ↦ (G y).ofLp j)) r := fun j k ↦ by
    have heq : coordDeriv k (fun y ↦ κ * (G y).ofLp j) =
        fun y ↦ κ * coordDeriv k (fun z ↦ (G z).ofLp j) y :=
      funext fun y ↦ coordDeriv_const_mul_at k κ ((hG_comp j).differentiable (by norm_num) y)
    rw [heq, coordDeriv_const_mul_at k κ (hd1 k (hG_comp j) r)]
  ext i
  fin_cases i
  · change (vecGradient (vecDivergence (fun x ↦ κ • G x)) r).ofLp 0 -
        (vecLaplacian (fun x ↦ κ • G x) r).ofLp 0 =
      κ * ((vecGradient (vecDivergence G) r).ofLp 0 - (vecLaplacian G r).ofLp 0)
    rw [vecGradient_apply_zero, vecLaplacian_apply_zero, vecGradient_apply_zero,
      vecLaplacian_apply_zero, hdiv_eq, coordDeriv_const_mul_at 0 κ hdiv_diff]
    simp only [scalarLaplacian_def, PiLp.smul_apply, smul_eq_mul]
    rw [hlap 0 0, hlap 0 1, hlap 0 2]; ring
  · change (vecGradient (vecDivergence (fun x ↦ κ • G x)) r).ofLp 1 -
        (vecLaplacian (fun x ↦ κ • G x) r).ofLp 1 =
      κ * ((vecGradient (vecDivergence G) r).ofLp 1 - (vecLaplacian G r).ofLp 1)
    rw [vecGradient_apply_one, vecLaplacian_apply_one, vecGradient_apply_one,
      vecLaplacian_apply_one, hdiv_eq, coordDeriv_const_mul_at 1 κ hdiv_diff]
    simp only [scalarLaplacian_def, PiLp.smul_apply, smul_eq_mul]
    rw [hlap 1 0, hlap 1 1, hlap 1 2]; ring
  · change (vecGradient (vecDivergence (fun x ↦ κ • G x)) r).ofLp 2 -
        (vecLaplacian (fun x ↦ κ • G x) r).ofLp 2 =
      κ * ((vecGradient (vecDivergence G) r).ofLp 2 - (vecLaplacian G r).ofLp 2)
    rw [vecGradient_apply_two, vecLaplacian_apply_two, vecGradient_apply_two,
      vecLaplacian_apply_two, hdiv_eq, coordDeriv_const_mul_at 2 κ hdiv_diff]
    simp only [scalarLaplacian_def, PiLp.smul_apply, smul_eq_mul]
    rw [hlap 2 0, hlap 2 1, hlap 2 2]; ring

/-! ### 3. 64-Vertex Second-Derivative Potentials, Average Field, and Mutual Energy -/

private lemma abs_lt_imp_add_ne_zero {a x t : ℝ} (hx : a / 2 < |x|)
    (ht : t ∈ Icc (-a / 2) (a / 2)) : x + t ≠ 0 := by
  rw [mem_Icc] at ht
  rcases lt_abs.mp hx with hx' | hx' <;> intro h0 <;> linarith

private lemma setIntegral_Icc_eq_sum_pmOne {a x : ℝ} (ha : 0 ≤ a) (G g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (x - a / 2) (x + a / 2)))
    (hG : ∀ u ∈ Icc (x - a / 2) (x + a / 2), HasDerivAt G (g u) u) :
    (∫ t in Icc (-a / 2) (a / 2), g (x + t)) =
      ∑ s ∈ pmOneSet, s * G (x + s * (a / 2)) := by
  have hle : -a / 2 ≤ a / 2 := by linarith
  have hle_x : x + (-a / 2) ≤ x + a / 2 := by linarith
  have hg_x : ContinuousOn g (Set.uIcc (x + (-a / 2)) (x + a / 2)) := by
    rwa [Set.uIcc_of_le hle_x, show x + (-a / 2) = x - a / 2 by ring]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_add_left g x,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G)
      (fun u hu ↦ by
        rw [Set.uIcc_of_le hle_x, show x + (-a / 2) = x - a / 2 by ring] at hu
        exact hG u hu)
      hg_x.intervalIntegrable,
    sum_pmOneSet,
    show x + (-a / 2) = x + (-1 : ℝ) * (a / 2) by ring,
    show x + a / 2 = x + (1 : ℝ) * (a / 2) by ring]
  ring

private lemma setIntegral_sum_pmOneSet (s : Set ℝ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ pmOneSet, IntegrableOn (f i) s) :
    (∫ t in s, ∑ i ∈ pmOneSet, f i t) = ∑ i ∈ pmOneSet, ∫ t in s, f i t := by
  simp only [sum_pmOneSet]
  exact integral_add (hf (-1) (by simp)) (hf 1 (by simp))

/-- **Waldvogel 8-vertex Newtonian cuboid potential formula**: for $a, b, c \ge 0$ and any shift
$(x, y, z)$ with $|x| > a / 2$, $|y| > b / 2$, and $|z| > c / 2$, the 3-fold iterated integral of
$1 / R(x + u, y + v, z + w)$ over $[-a/2, a/2] \times [-b/2, b/2] \times [-c/2, c/2]$ equals
`Papers.«arxiv-2509.26274».cuboidPotentialPhi`. -/
theorem iteratedIntegral3_Icc_inv_radius_eq_cuboidPotentialPhi {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : a / 2 < |x|) (hy : b / 2 < |y|) (hz : c / 2 < |z|) :
    (∫ w in Icc (-c / 2) (c / 2), ∫ v in Icc (-b / 2) (b / 2), ∫ u in Icc (-a / 2) (a / 2),
        1 / cuboidRadius (x + u) (y + v) (z + w)) =
      cuboidPotentialPhi a b c x y z := by
  have hsub_ne : ∀ {L p u : ℝ}, L / 2 < |p| → u ∈ Icc (p - L / 2) (p + L / 2) → u ≠ 0 := by
    intro L p u hp hu
    rw [mem_Icc] at hu
    rcases lt_abs.mp hp with hp' | hp' <;> intro h0 <;> linarith
  have hpm_x : ∀ i ∈ pmOneSet, x + i * (a / 2) ≠ 0 := fun i hi ↦ by
    apply abs_lt_imp_add_ne_zero hx; rw [mem_Icc]
    rcases mem_pmOneSet.mp hi with rfl | rfl <;> constructor <;> linarith
  have hpm_y : ∀ j ∈ pmOneSet, y + j * (b / 2) ≠ 0 := fun j hj ↦ by
    apply abs_lt_imp_add_ne_zero hy; rw [mem_Icc]
    rcases mem_pmOneSet.mp hj with rfl | rfl <;> constructor <;> linarith
  have hstep1 : ∀ w ∈ Icc (-c / 2) (c / 2), ∀ v ∈ Icc (-b / 2) (b / 2),
      (∫ u in Icc (-a / 2) (a / 2), 1 / cuboidRadius (x + u) (y + v) (z + w)) =
        ∑ i ∈ pmOneSet, i * Real.artanh
          ((x + i * (a / 2)) / cuboidRadius (x + i * (a / 2)) (y + v) (z + w)) := by
    intro w hw v hv
    have hyv : y + v ≠ 0 := abs_lt_imp_add_ne_zero hy hv
    have hyz : (y + v) ^ 2 + (z + w) ^ 2 ≠ 0 := by positivity
    refine setIntegral_Icc_eq_sum_pmOne ha
      (fun t ↦ Real.artanh (t / cuboidRadius t (y + v) (z + w)))
      (fun t ↦ 1 / cuboidRadius t (y + v) (z + w)) ?_
      (fun t _ ↦ hasDerivAt_artanh_cuboid_fst hyz)
    refine continuousOn_const.div ?_ (fun t _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
    exact Continuous.continuousOn (by unfold cuboidRadius; fun_prop)
  have hstep2 : ∀ w ∈ Icc (-c / 2) (c / 2),
      (∫ v in Icc (-b / 2) (b / 2), ∫ u in Icc (-a / 2) (a / 2),
          1 / cuboidRadius (x + u) (y + v) (z + w)) =
        ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet,
          i * j * (-(z + w) * Real.arctan
              ((x + i * (a / 2)) * (y + j * (b / 2)) /
                ((z + w) * cuboidRadius (x + i * (a / 2)) (y + j * (b / 2)) (z + w))) +
            (y + j * (b / 2)) * Real.artanh
              ((x + i * (a / 2)) / cuboidRadius (x + i * (a / 2)) (y + j * (b / 2)) (z + w)) +
            (x + i * (a / 2)) * Real.artanh
              ((y + j * (b / 2)) / cuboidRadius (x + i * (a / 2)) (y + j * (b / 2)) (z + w))) := by
    intro w hw
    have hzw : z + w ≠ 0 := abs_lt_imp_add_ne_zero hz hw
    have hcongr : EqOn
        (fun v ↦ ∫ u in Icc (-a / 2) (a / 2), 1 / cuboidRadius (x + u) (y + v) (z + w))
        (fun v ↦ ∑ i ∈ pmOneSet, i * Real.artanh
          ((x + i * (a / 2)) / cuboidRadius (x + i * (a / 2)) (y + v) (z + w)))
        (Icc (-b / 2) (b / 2)) := fun v hv ↦ hstep1 w hw v hv
    rw [setIntegral_congr_fun measurableSet_Icc hcongr]
    have hcont_art : ∀ i ∈ pmOneSet, ContinuousOn
        (fun t ↦ Real.artanh
          ((x + i * (a / 2)) / cuboidRadius (x + i * (a / 2)) t (z + w)))
        (Icc (y - b / 2) (y + b / 2)) := fun i _ t ht ↦ by
      have ht0 : t ≠ 0 := hsub_ne hy ht
      exact (hasDerivAt_artanh_cuboid_snd (u := x + i * (a / 2)) (v := t) (w := z + w)
        (by positivity)).continuousAt.continuousWithinAt
    have hcont_art_sh : ∀ i ∈ pmOneSet, ContinuousOn
        (fun v ↦ i * Real.artanh
          ((x + i * (a / 2)) / cuboidRadius (x + i * (a / 2)) (y + v) (z + w)))
        (Icc (-b / 2) (b / 2)) := fun i hi v hv ↦ by
      have hyv : y + v ≠ 0 := abs_lt_imp_add_ne_zero hy hv
      exact (continuousAt_const.mul ((hasDerivAt_artanh_cuboid_snd (u := x + i * (a / 2))
        (v := y + v) (w := z + w) (by positivity)).continuousAt.comp
        (continuous_const.add continuous_id).continuousAt)).continuousWithinAt
    rw [setIntegral_sum_pmOneSet (Icc (-b / 2) (b / 2))
      (fun i v ↦ i * Real.artanh
        ((x + i * (a / 2)) / cuboidRadius (x + i * (a / 2)) (y + v) (z + w)))
      (fun i hi ↦ (hcont_art_sh i hi).integrableOn_compact isCompact_Icc)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hxi : x + i * (a / 2) ≠ 0 := hpm_x i hi
    rw [integral_const_mul, setIntegral_Icc_eq_sum_pmOne hb
      (fun t ↦ deriv (fun s ↦ cuboidF1 (x + i * (a / 2)) t s) (z + w))
      (fun t ↦ Real.artanh ((x + i * (a / 2)) / cuboidRadius (x + i * (a / 2)) t (z + w)))
      (hcont_art i hi)
      (fun t ht ↦ hasDerivAt_deriv_cuboidF1_trd_snd hxi (hsub_ne hy ht) hzw),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(hasDerivAt_cuboidF1_trd hxi (hpm_y j hj) hzw).deriv]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hstep2]
  let termIJ : ℝ → ℝ → ℝ → ℝ := fun i j t ↦
    -t * Real.arctan
        ((x + i * (a / 2)) * (y + j * (b / 2)) /
          (t * cuboidRadius (x + i * (a / 2)) (y + j * (b / 2)) t)) +
      (y + j * (b / 2)) * Real.artanh
        ((x + i * (a / 2)) / cuboidRadius (x + i * (a / 2)) (y + j * (b / 2)) t) +
      (x + i * (a / 2)) * Real.artanh
        ((y + j * (b / 2)) / cuboidRadius (x + i * (a / 2)) (y + j * (b / 2)) t)
  have hcont_at : ∀ i ∈ pmOneSet, ∀ j ∈ pmOneSet, ∀ {t : ℝ}, t ≠ 0 →
      ContinuousAt (termIJ i j) t := by
    intro i hi j hj t ht0
    have hxi : x + i * (a / 2) ≠ 0 := hpm_x i hi
    have hyj : y + j * (b / 2) ≠ 0 := hpm_y j hj
    have hR : 0 < cuboidRadius (x + i * (a / 2)) (y + j * (b / 2)) t :=
      cuboidRadius_pos_of_fst_ne_zero hxi _ _
    have hc1 : ContinuousAt (fun s ↦ -s * Real.arctan
        ((x + i * (a / 2)) * (y + j * (b / 2)) /
          (s * cuboidRadius (x + i * (a / 2)) (y + j * (b / 2)) s))) t :=
      continuousAt_id.neg.mul (Real.continuous_arctan.continuousAt.comp
        (continuousAt_const.div (continuousAt_id.mul
          (by unfold cuboidRadius; fun_prop)) (mul_ne_zero ht0 hR.ne')))
    have hc2 : ContinuousAt (fun s ↦ (y + j * (b / 2)) * Real.artanh
        ((x + i * (a / 2)) / cuboidRadius (x + i * (a / 2)) (y + j * (b / 2)) s)) t :=
      continuousAt_const.mul ((hasDerivAt_artanh_cuboid_trd (u := x + i * (a / 2))
        (v := y + j * (b / 2)) (w := t) (by positivity)).continuousAt)
    have hc3 : ContinuousAt (fun s ↦ (x + i * (a / 2)) * Real.artanh
        ((y + j * (b / 2)) / cuboidRadius (x + i * (a / 2)) (y + j * (b / 2)) s)) t := by
      apply continuousAt_const.mul
      have hperm : (fun s ↦ Real.artanh
          ((y + j * (b / 2)) / cuboidRadius (x + i * (a / 2)) (y + j * (b / 2)) s)) =
          fun s ↦ Real.artanh
            ((y + j * (b / 2)) / cuboidRadius (y + j * (b / 2)) (x + i * (a / 2)) s) := by
        ext s; rw [cuboidRadius_perm4]
      rw [hperm]
      exact (hasDerivAt_artanh_cuboid_trd (u := y + j * (b / 2))
        (v := x + i * (a / 2)) (w := t) (by positivity)).continuousAt
    exact (hc1.add hc2).add hc3
  have hcont_t : ∀ i ∈ pmOneSet, ∀ j ∈ pmOneSet,
      ContinuousOn (termIJ i j) (Icc (z - c / 2) (z + c / 2)) :=
    fun i hi j hj _ ht ↦ (hcont_at i hi j hj (hsub_ne hz ht)).continuousWithinAt
  have hcont_sh : ∀ i ∈ pmOneSet, ∀ j ∈ pmOneSet,
      ContinuousOn (fun w ↦ i * j * termIJ i j (z + w)) (Icc (-c / 2) (c / 2)) :=
    fun i hi j hj _ hw ↦ (continuousAt_const.mul ((hcont_at i hi j hj
      (abs_lt_imp_add_ne_zero hz hw)).comp
      (continuous_const.add continuous_id).continuousAt)).continuousWithinAt
  have hint_outer : ∀ i ∈ pmOneSet, IntegrableOn
      (fun w ↦ ∑ j ∈ pmOneSet, i * j * termIJ i j (z + w)) (Icc (-c / 2) (c / 2)) :=
    fun i hi ↦ by
      simp only [sum_pmOneSet]
      exact ((hcont_sh i hi (-1) (by simp)).integrableOn_compact isCompact_Icc).add
        ((hcont_sh i hi 1 (by simp)).integrableOn_compact isCompact_Icc)
  change (∫ w in Icc (-c / 2) (c / 2), ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet,
    i * j * termIJ i j (z + w)) = _
  rw [setIntegral_sum_pmOneSet (Icc (-c / 2) (c / 2))
    (fun i w ↦ ∑ j ∈ pmOneSet, i * j * termIJ i j (z + w)) hint_outer, cuboidPotentialPhi_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [setIntegral_sum_pmOneSet (Icc (-c / 2) (c / 2))
    (fun j w ↦ i * j * termIJ i j (z + w))
    (fun j hj ↦ (hcont_sh i hi j hj).integrableOn_compact isCompact_Icc)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, setIntegral_Icc_eq_sum_pmOne hc
    (fun t ↦ cuboidF1 (x + i * (a / 2)) (y + j * (b / 2)) t) (termIJ i j)
    (hcont_t i hi j hj)
    (fun t ht ↦ hasDerivAt_cuboidF1_trd (hpm_x i hi) (hpm_y j hj) (hsub_ne hz ht)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- General 64-vertex second-order central difference of a three-variable kernel `F` across a
cuboid of side lengths `a × b × c` centered at displacement `(x, y, z)`. -/
def cuboidVertexSum64 (F : ℝ → ℝ → ℝ → ℝ) (a b c x y z : ℝ) : ℝ :=
  ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
    i * j * k * α * β * γ *
      F (x + (i + α) * (a / 2)) (y + (j + β) * (b / 2)) (z + (k + γ) * (c / 2))

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidVertexSum64`. -/
theorem cuboidVertexSum64_def (F : ℝ → ℝ → ℝ → ℝ) (a b c x y z : ℝ) :
    cuboidVertexSum64 F a b c x y z =
      ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet,
        ∑ γ ∈ pmOneSet, i * j * k * α * β * γ *
          F (x + (i + α) * (a / 2)) (y + (j + β) * (b / 2)) (z + (k + γ) * (c / 2)) := (rfl)

/-- 64-vertex closed-form potential $U^{(1, 1, 0)}(\mathbf{r})$ for a cuboid $a \times b \times c$
at $\nu = 1$. -/
def cuboidU110 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
    i * j * k * α * β * γ * cuboidF2 (r.ofLp 2 + (k + γ) * (c / 2))
      (r.ofLp 0 + (i + α) * (a / 2)) (r.ofLp 1 + (j + β) * (b / 2))

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidU110`. -/
theorem cuboidU110_def (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cuboidU110 a b c r =
      ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet,
        ∑ γ ∈ pmOneSet, i * j * k * α * β * γ * cuboidF2 (r.ofLp 2 + (k + γ) * (c / 2))
          (r.ofLp 0 + (i + α) * (a / 2)) (r.ofLp 1 + (j + β) * (b / 2)) := (rfl)

/-- 64-vertex closed-form potential $U^{(0, 1, 1)}(\mathbf{r})$ at $\nu = 1$. -/
def cuboidU011 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
    i * j * k * α * β * γ * cuboidF2 (r.ofLp 0 + (i + α) * (a / 2))
      (r.ofLp 1 + (j + β) * (b / 2)) (r.ofLp 2 + (k + γ) * (c / 2))

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidU011`. -/
theorem cuboidU011_def (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : cuboidU011 a b c r =
    ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
      i * j * k * α * β * γ * cuboidF2 (r.ofLp 0 + (i + α) * (a / 2))
        (r.ofLp 1 + (j + β) * (b / 2)) (r.ofLp 2 + (k + γ) * (c / 2)) := (rfl)

/-- 64-vertex closed-form potential $U^{(1, 0, 1)}(\mathbf{r})$ at $\nu = 1$. -/
def cuboidU101 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
    i * j * k * α * β * γ * cuboidF2 (r.ofLp 1 + (j + β) * (b / 2))
      (r.ofLp 2 + (k + γ) * (c / 2)) (r.ofLp 0 + (i + α) * (a / 2))

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidU101`. -/
theorem cuboidU101_def (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : cuboidU101 a b c r =
    ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
      i * j * k * α * β * γ * cuboidF2 (r.ofLp 1 + (j + β) * (b / 2))
        (r.ofLp 2 + (k + γ) * (c / 2)) (r.ofLp 0 + (i + α) * (a / 2)) := (rfl)

/-- 64-vertex closed-form potential $U^{(2, 0, 0)}(\mathbf{r})$ at $\nu = 1$. -/
def cuboidU200 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
    i * j * k * α * β * γ * cuboidF3 (r.ofLp 0 + (i + α) * (a / 2))
      (r.ofLp 1 + (j + β) * (b / 2)) (r.ofLp 2 + (k + γ) * (c / 2))

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidU200`. -/
theorem cuboidU200_def (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : cuboidU200 a b c r =
    ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
      i * j * k * α * β * γ * cuboidF3 (r.ofLp 0 + (i + α) * (a / 2))
        (r.ofLp 1 + (j + β) * (b / 2)) (r.ofLp 2 + (k + γ) * (c / 2)) := (rfl)

/-- 64-vertex closed-form potential $U^{(0, 2, 0)}(\mathbf{r})$ at $\nu = 1$. -/
def cuboidU020 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
    i * j * k * α * β * γ * cuboidF3 (r.ofLp 1 + (j + β) * (b / 2))
      (r.ofLp 2 + (k + γ) * (c / 2)) (r.ofLp 0 + (i + α) * (a / 2))

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidU020`. -/
theorem cuboidU020_def (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : cuboidU020 a b c r =
    ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
      i * j * k * α * β * γ * cuboidF3 (r.ofLp 1 + (j + β) * (b / 2))
        (r.ofLp 2 + (k + γ) * (c / 2)) (r.ofLp 0 + (i + α) * (a / 2)) := (rfl)

/-- 64-vertex closed-form potential $U^{(0, 0, 2)}(\mathbf{r})$ at $\nu = 1$. -/
def cuboidU002 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
    i * j * k * α * β * γ * cuboidF3 (r.ofLp 2 + (k + γ) * (c / 2))
      (r.ofLp 0 + (i + α) * (a / 2)) (r.ofLp 1 + (j + β) * (b / 2))

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidU002`. -/
theorem cuboidU002_def (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : cuboidU002 a b c r =
    ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet, ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
      i * j * k * α * β * γ * cuboidF3 (r.ofLp 2 + (k + γ) * (c / 2))
        (r.ofLp 0 + (i + α) * (a / 2)) (r.ofLp 1 + (j + β) * (b / 2)) := (rfl)

/-- Cyclic expression of `cuboidU011` via `cuboidVertexSum64`. -/
theorem cuboidU011_eq_cuboidVertexSum64 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cuboidU011 a b c r = cuboidVertexSum64 cuboidF2 a b c (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) := (rfl)
/-- Cyclic expression of `cuboidU110` via `cuboidVertexSum64`. -/
theorem cuboidU110_eq_cuboidVertexSum64 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cuboidU110 a b c r = cuboidVertexSum64 cuboidF2 c a b (r.ofLp 2) (r.ofLp 0) (r.ofLp 1) := by
  simp only [cuboidU110_def, cuboidVertexSum64_def, sum_pmOneSet]; ring
/-- Cyclic expression of `cuboidU101` via `cuboidVertexSum64`. -/
theorem cuboidU101_eq_cuboidVertexSum64 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cuboidU101 a b c r = cuboidVertexSum64 cuboidF2 b c a (r.ofLp 1) (r.ofLp 2) (r.ofLp 0) := by
  simp only [cuboidU101_def, cuboidVertexSum64_def, sum_pmOneSet]; ring
/-- Cyclic expression of `cuboidU200` via `cuboidVertexSum64`. -/
theorem cuboidU200_eq_cuboidVertexSum64 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cuboidU200 a b c r = cuboidVertexSum64 cuboidF3 a b c (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) := (rfl)
/-- Cyclic expression of `cuboidU020` via `cuboidVertexSum64`. -/
theorem cuboidU020_eq_cuboidVertexSum64 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cuboidU020 a b c r = cuboidVertexSum64 cuboidF3 b c a (r.ofLp 1) (r.ofLp 2) (r.ofLp 0) := by
  simp only [cuboidU020_def, cuboidVertexSum64_def, sum_pmOneSet]; ring
/-- Cyclic expression of `cuboidU002` via `cuboidVertexSum64`. -/
theorem cuboidU002_eq_cuboidVertexSum64 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cuboidU002 a b c r = cuboidVertexSum64 cuboidF3 c a b (r.ofLp 2) (r.ofLp 0) (r.ofLp 1) := by
  simp only [cuboidU002_def, cuboidVertexSum64_def, sum_pmOneSet]; ring

end Papers.arxiv_2509_26274

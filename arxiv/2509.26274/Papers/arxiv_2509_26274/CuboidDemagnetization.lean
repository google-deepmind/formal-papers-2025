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

public import PaperLib.NumberTheory.EpsteinZeta.SquareLatticeZeta
public import Papers.arxiv_2509_26274.CuboidClassical

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Cuboid Demagnetizing Factors and Planar Periodic Cube-Array Asymptotics

Formalization under standard Lean axioms of the average magnetic field, mutual magnetostatic
energy, single-cuboid demagnetizing factors, universal trace and cube identities (Appendix A,
`app:cuboids_classical`, lines 1335–1420), and planar periodic cube-array demagnetization
asymptotics (Section 3.2, lines 653–707) from Andreas A. Buchheit, Jonathan K. Busse,
Torsten Keßler, and Filipp N. Rybakov, *Zeta expansion for long-range interactions under periodic
boundary conditions with applications to micromagnetics* (`arXiv:2509.26274v3`).

## Main declarations

- **Interaction matrix, average magnetic field, and mutual energy**:
  - `Papers.«arxiv-2509.26274».demagInteractionMatrix`,
    `Papers.«arxiv-2509.26274».magneticFieldAvgIntegral`,
    `Papers.«arxiv-2509.26274».magneticFieldAvg`,
    `Papers.«arxiv-2509.26274».mutualEnergy`,
    `Papers.«arxiv-2509.26274».mutualEnergy_comm`: $3 \times 3$ cuboid interaction matrix,
    integral and closed-form volume-averaged magnetic field $\mathbf{B}_{\mathrm{avg}}(\mathbf{r})$,
    and mutual magnetostatic energy $W$ with reciprocity.
  - `Papers.«arxiv-2509.26274».iteratedIntegral3_Icc_neg_arctan_eq_sum_cuboidF3`,
    `Papers.«arxiv-2509.26274».cuboidU200_eq_sum_iteratedIntegral3`: 3-fold iterated Fundamental
    Theorem of Calculus bridge for $F_3$ and $U^{(2,0,0)}$.
- **Single-cuboid demagnetizing factors, trace identity, and cube identity**:
  - `Papers.«arxiv-2509.26274».demagFactorX`,
    `Papers.«arxiv-2509.26274».demagFactorY`,
    `Papers.«arxiv-2509.26274».demagFactorZ`,
    `Papers.«arxiv-2509.26274».demagFactorX_add_demagFactorY_add_demagFactorZ`,
    `Papers.«arxiv-2509.26274».demagFactorX_cube`,
    `Papers.«arxiv-2509.26274».demagFactorY_cube`,
    `Papers.«arxiv-2509.26274».demagFactorZ_cube`: exact closed-form demagnetizing factors
    $D_x, D_y, D_z$, universal trace identity $D_x + D_y + D_z = 1$ for all $a, b, c > 0$, and
    cube value $D_x = D_y = D_z = 1 / 3$ for $a = b = c > 0$.
- **Planar periodic cube-array demagnetization asymptotics (Section 3.2)**:
  - `Papers.«arxiv-2509.26274».demagFactorZBoxPartial`,
    `Papers.«arxiv-2509.26274».tendsto_demagFactorZBoxPartial_one`: symmetric box partial sums of
    $D_z(N)$ along $L = \mathbb{Z}^2 \times \{0\}$ and the continuum planar layer limit
    $D_z = 1$ at $N = 1$ (`Dzleft`).
  - `Papers.«arxiv-2509.26274».squareLatticeZetaOrigin`,
    `Papers.«arxiv-2509.26274».squareLatticeZetaOrigin_three_eq`,
    `Papers.«arxiv-2509.26274».demagFactorZAsym`: leading dipole asymptotic
    $D_z^{\mathrm{asym}}(N) = \frac{1}{3} + \frac{Z_{\mathbb{Z}^2, 3}(\mathbf{0})}{4\pi N^3}$ with
    $Z_{\mathbb{Z}^2, 3}(\mathbf{0}) = 4\,\mathrm{Re}\,\beta(3/2)\,\mathrm{Re}\,\zeta(3/2)$.
  - `Papers.«arxiv-2509.26274».scalarLaplacian_invNorm3_eq_zero`,
    `Papers.«arxiv-2509.26274».shapeMomentIntegral_cube_eq_zero_of_degree_one`,
    `Papers.«arxiv-2509.26274».degreeTwoCubeMoment_eq_laplacian`,
    `Papers.«arxiv-2509.26274».demagOctupoleAlpha`,
    `Papers.«arxiv-2509.26274».demagOctupoleAlpha_pos`: 3D harmonicity of $|\mathbf{r}|^{-1}$,
    identical vanishing of $|\bm\alpha| = 1$ moments and of the $|\bm\alpha| = 2$ ($O(N^{-5})$)
    Laplacian multipole term, and exact analytical formula + positivity for the $|\bm\alpha| = 4$
    ($O(N^{-7})$) octupole constant $\alpha$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26274v3`):
- Section 3.2 (lines 653–707): `tendsto_demagFactorZBoxPartial_one`, `demagFactorZAsym`,
  `squareLatticeZetaOrigin_three_eq`, `demagOctupoleAlpha`, `demagOctupoleAlpha_pos`.
- Appendix A (`app:cuboids_classical`, lines 1335–1420): `demagInteractionMatrix`,
  `magneticFieldAvgIntegral`, `magneticFieldAvg`, `mutualEnergy`, `demagFactorX`, `demagFactorY`,
  `demagFactorZ`, `demagFactorX_add_demagFactorY_add_demagFactorZ`, `demagFactorZ_cube`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2509_26274

/-! ### 1. Interaction Matrix, Average Magnetic Field, Mutual Energy, and Integral Bridges -/

/-- Symmetric $3 \times 3$ cuboid magnetostatic interaction matrix governing
$\mathbf{B}_{\mathrm{avg}}$ in Appendix A (`app:cuboids_classical`, lines 1347–1351). -/
def demagInteractionMatrix (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-cuboidU020 a b c r - cuboidU002 a b c r, cuboidU110 a b c r, cuboidU101 a b c r],
    ![cuboidU110 a b c r, -cuboidU200 a b c r - cuboidU002 a b c r, cuboidU011 a b c r],
    ![cuboidU101 a b c r, cuboidU011 a b c r, -cuboidU200 a b c r - cuboidU020 a b c r]]

/-- Defining formula for `Papers.«arxiv-2509.26274».demagInteractionMatrix`. -/
theorem demagInteractionMatrix_def (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    demagInteractionMatrix a b c r =
      ![![-cuboidU020 a b c r - cuboidU002 a b c r, cuboidU110 a b c r, cuboidU101 a b c r],
        ![cuboidU110 a b c r, -cuboidU200 a b c r - cuboidU002 a b c r, cuboidU011 a b c r],
        ![cuboidU101 a b c r, cuboidU011 a b c r, -cuboidU200 a b c r - cuboidU020 a b c r]] :=
  (rfl)

/-- The cuboid magnetostatic interaction matrix is symmetric. -/
theorem demagInteractionMatrix_transpose (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    (demagInteractionMatrix a b c r).transpose = demagInteractionMatrix a b c r := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Volume of the closed cuboid $[-a/2, a/2] \times [-b/2, b/2] \times [-c/2, c/2]$ for
$a, b, c \ge 0$. -/
theorem volume_real_closedCuboid_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    volume.real (closedCuboid (![a, b, c] : Fin 3 → ℝ)) = a * b * c := by
  have h1 : ∫ _ in closedCuboid (![a, b, c] : Fin 3 → ℝ), (1 : ℝ) = a * b * c := by
    have hprod1 : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) =
        fun _ ↦ ∏ _ : Fin 3, (1 : ℝ) := by ext; simp
    rw [hprod1, setIntegral_closedCuboid_prod (![a, b, c] : Fin 3 → ℝ) (fun _ _ ↦ (1 : ℝ)),
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by linarith : -a / 2 ≤ a / 2),
      Real.volume_real_Icc_of_le (by linarith : -b / 2 ≤ b / 2),
      Real.volume_real_Icc_of_le (by linarith : -c / 2 ≤ c / 2)]
    ring
  simpa using h1

/-- Integral definition of the volume-averaged magnetic field
$\mathbf{B}_{\mathrm{avg}}(\mathbf{r}) = \frac{1}{a b c} \int_{\Omega + \mathbf{r}}
\mathbf{B}(\mathbf{r}')\,\mathrm{d}\mathbf{r}'$ over the displaced cuboid $\Omega + \mathbf{r}$. -/
def magneticFieldAvgIntegral (a b c : ℝ) (M r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / (a * b * c)) •
    ∫ r' in (r + ·) '' closedCuboid (![a, b, c] : Fin 3 → ℝ), magneticField a b c M r'

/-- Defining formula for `Papers.«arxiv-2509.26274».magneticFieldAvgIntegral`. -/
theorem magneticFieldAvgIntegral_def (a b c : ℝ) (M r : EuclideanSpace ℝ (Fin 3)) :
    magneticFieldAvgIntegral a b c M r =
      (1 / (a * b * c)) •
        ∫ r' in (r + ·) '' closedCuboid (![a, b, c] : Fin 3 → ℝ), magneticField a b c M r' :=
  (rfl)

/-- Closed-form matrix representation of the volume-averaged magnetic field
$\mathbf{B}_{\mathrm{avg}}(\mathbf{r}) = \frac{\mu_0}{4\pi a b c}\,
(\mathbf{M} \cdot \mathcal{U}(\mathbf{r}))$ from Appendix A (`app:cuboids_classical`,
lines 1344–1352). -/
def magneticFieldAvg (a b c : ℝ) (M r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (vacuumPermeability / (4 * Real.pi * a * b * c)) •
    WithLp.toLp 2 (fun j : Fin 3 ↦ ∑ i : Fin 3, M.ofLp i * demagInteractionMatrix a b c r i j)

/-- Defining formula for `Papers.«arxiv-2509.26274».magneticFieldAvg`. -/
theorem magneticFieldAvg_def (a b c : ℝ) (M r : EuclideanSpace ℝ (Fin 3)) :
    magneticFieldAvg a b c M r =
      (vacuumPermeability / (4 * Real.pi * a * b * c)) •
        WithLp.toLp 2 (fun j : Fin 3 ↦
          ∑ i : Fin 3, M.ofLp i * demagInteractionMatrix a b c r i j) := (rfl)

/-- Mutual magnetostatic energy $W = a b c\,(\mathbf{B}_{\mathrm{avg}}(\mathbf{r}) \cdot
\mathbf{M}_{\mathrm{disp}})$ of two cuboids of size $a \times b \times c$ with magnetizations
$\mathbf{M}$ and $\mathbf{M}_{\mathrm{disp}}$ separated by $\mathbf{r}$. -/
def mutualEnergy (a b c : ℝ) (M M_disp r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a * b * c * inner ℝ (magneticFieldAvg a b c M r) M_disp

/-- Defining formula for `Papers.«arxiv-2509.26274».mutualEnergy`. -/
theorem mutualEnergy_def (a b c : ℝ) (M M_disp r : EuclideanSpace ℝ (Fin 3)) :
    mutualEnergy a b c M M_disp r =
      a * b * c * inner ℝ (magneticFieldAvg a b c M r) M_disp := (rfl)

/-- **Magnetostatic reciprocity for cuboids**: swapping $\mathbf{M}$ and
$\mathbf{M}_{\mathrm{disp}}$ leaves the mutual energy $W$ invariant at every displacement
$\mathbf{r}$. -/
theorem mutualEnergy_comm (a b c : ℝ) (M M_disp r : EuclideanSpace ℝ (Fin 3)) :
    mutualEnergy a b c M M_disp r = mutualEnergy a b c M_disp M r := by
  simp only [mutualEnergy_def, magneticFieldAvg_def, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  simp only [demagInteractionMatrix_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma setIntegral_Icc_shift_pmOne {a x : ℝ} (ha : 0 ≤ a) (G g : ℝ → ℝ)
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

private lemma setIntegral_sum_pmOne (s : Set ℝ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ pmOneSet, IntegrableOn (f i) s) :
    (∫ t in s, ∑ i ∈ pmOneSet, f i t) = ∑ i ∈ pmOneSet, ∫ t in s, f i t := by
  simp only [sum_pmOneSet]
  exact integral_add (hf (-1) (by simp)) (hf 1 (by simp))

private lemma continuous_cuboidRadius_fst (v w : ℝ) :
    Continuous (fun t ↦ cuboidRadius t v w) := by
  simp_rw [cuboidRadius_def]; fun_prop

private lemma continuous_cuboidRadius_snd (u w : ℝ) :
    Continuous (fun t ↦ cuboidRadius u t w) := by
  simp_rw [cuboidRadius_def]; fun_prop

private lemma continuous_cuboidRadius_trd (u v : ℝ) :
    Continuous (fun t ↦ cuboidRadius u v t) := by
  simp_rw [cuboidRadius_def]; fun_prop

private lemma continuousAt_artanh_div_radius_of_fst_ne {u : ℝ} (hu : u ≠ 0) (v w : ℝ) :
    ContinuousAt (fun t ↦ Real.artanh (v / cuboidRadius t v w)) u := by
  have hR : 0 < cuboidRadius u v w := cuboidRadius_pos_of_fst_ne_zero hu v w
  have hlt : |v| < cuboidRadius u v w := by
    rw [← sq_lt_sq₀ (abs_nonneg v) hR.le, sq_abs, sq_cuboidRadius]
    have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    linarith [sq_nonneg w]
  have hmem : v / cuboidRadius u v w ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, div_lt_iff₀ hR, lt_div_iff₀ hR, one_mul, neg_one_mul]
    exact abs_lt.mp hlt
  have hcont_q : ContinuousAt (fun t ↦ v / cuboidRadius t v w) u :=
    continuousAt_const.div (continuous_cuboidRadius_fst v w).continuousAt hR.ne'
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 (v / cuboidRadius u v w) :=
    hasDerivAt_id (v / cuboidRadius u v w)
  have hcont_art : ContinuousAt Real.artanh (v / cuboidRadius u v w) :=
    (hid.artanh hmem).continuousAt
  exact ContinuousAt.comp (g := Real.artanh) hcont_art hcont_q

/-- **3-fold Fundamental Theorem of Calculus for $F_3$**: whenever $a, b, c \ge 0$ and
$|x| > a / 2$, the 3-fold integral of $-\arctan((y + v)(z + w) / ((x + u) R))$ over
$[-a/2, a/2] \times [-b/2, b/2] \times [-c/2, c/2]$ equals the 8-vertex alternating sum of
`Papers.«arxiv-2509.26274».cuboidF3`. -/
theorem iteratedIntegral3_Icc_neg_arctan_eq_sum_cuboidF3 {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : a / 2 < |x|) :
    (∫ u in Icc (-a / 2) (a / 2), ∫ v in Icc (-b / 2) (b / 2), ∫ w in Icc (-c / 2) (c / 2),
        -Real.arctan ((y + v) * (z + w) /
          ((x + u) * cuboidRadius (x + u) (y + v) (z + w)))) =
      ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
        α * β * γ * cuboidF3 (x + α * (a / 2)) (y + β * (b / 2)) (z + γ * (c / 2)) := by
  have hxu_ne : ∀ u ∈ Icc (-a / 2) (a / 2), x + u ≠ 0 := fun u hu ↦ by
    rw [mem_Icc] at hu
    rcases lt_abs.mp hx with hx' | hx' <;> intro h0 <;> linarith
  have ht_ne : ∀ t ∈ Icc (x - a / 2) (x + a / 2), t ≠ 0 := fun t ht ↦ by
    rw [mem_Icc] at ht
    rcases lt_abs.mp hx with hx' | hx' <;> intro h0 <;> linarith
  have hstep1 : ∀ u ∈ Icc (-a / 2) (a / 2), ∀ v ∈ Icc (-b / 2) (b / 2),
      (∫ w in Icc (-c / 2) (c / 2),
          -Real.arctan ((y + v) * (z + w) /
            ((x + u) * cuboidRadius (x + u) (y + v) (z + w)))) =
        ∑ γ ∈ pmOneSet, γ *
          (-(z + γ * (c / 2)) * Real.arctan
              ((y + v) * (z + γ * (c / 2)) /
                ((x + u) * cuboidRadius (x + u) (y + v) (z + γ * (c / 2)))) -
            (x + u) * Real.artanh
              ((y + v) / cuboidRadius (x + u) (y + v) (z + γ * (c / 2)))) := by
    intro u hu v _
    have hxu : x + u ≠ 0 := hxu_ne u hu
    have hcont_w : ContinuousOn
        (fun s ↦ -Real.arctan ((y + v) * s / ((x + u) * cuboidRadius (x + u) (y + v) s)))
        (Icc (z - c / 2) (z + c / 2)) := fun s _ ↦ by
      have hR : 0 < cuboidRadius (x + u) (y + v) s :=
        cuboidRadius_pos_of_fst_ne_zero hxu (y + v) s
      exact (Real.continuous_arctan.continuousAt.comp
        ((continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.mul (continuous_cuboidRadius_trd (x + u) (y + v)).continuousAt)
          (mul_ne_zero hxu hR.ne'))).neg.continuousWithinAt
    rw [setIntegral_Icc_shift_pmOne hc
      (fun s ↦ deriv (fun y' ↦ deriv (fun x' ↦ cuboidF3 x' y' s) (x + u)) (y + v))
      (fun s ↦ -Real.arctan ((y + v) * s / ((x + u) * cuboidRadius (x + u) (y + v) s)))
      hcont_w (fun s _ ↦ hasDerivAt_deriv_cuboidF3_fst_snd_trd hxu (y + v) s)]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [(hasDerivAt_deriv_cuboidF3_fst_snd hxu (y + v) (z + γ * (c / 2))).deriv]
  have hstep2 : ∀ u ∈ Icc (-a / 2) (a / 2),
      (∫ v in Icc (-b / 2) (b / 2), ∫ w in Icc (-c / 2) (c / 2),
          -Real.arctan ((y + v) * (z + w) /
            ((x + u) * cuboidRadius (x + u) (y + v) (z + w)))) =
        ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet, β * γ *
          ((x + u) * cuboidRadius (x + u) (y + β * (b / 2)) (z + γ * (c / 2)) -
            (y + β * (b / 2)) * (z + γ * (c / 2)) * Real.arctan
              ((y + β * (b / 2)) * (z + γ * (c / 2)) /
                ((x + u) * cuboidRadius (x + u) (y + β * (b / 2)) (z + γ * (c / 2)))) -
            (x + u) * (y + β * (b / 2)) * Real.artanh
              ((y + β * (b / 2)) / cuboidRadius (x + u) (y + β * (b / 2)) (z + γ * (c / 2))) -
            (x + u) * (z + γ * (c / 2)) * Real.artanh
              ((z + γ * (c / 2)) / cuboidRadius (x + u) (y + β * (b / 2)) (z + γ * (c / 2)))) := by
    intro u hu
    have hxu : x + u ≠ 0 := hxu_ne u hu
    rw [setIntegral_congr_fun measurableSet_Icc (hstep1 u hu)]
    let termG : ℝ → ℝ → ℝ := fun γ s ↦
      -(z + γ * (c / 2)) * Real.arctan
          (s * (z + γ * (c / 2)) / ((x + u) * cuboidRadius (x + u) s (z + γ * (c / 2)))) -
        (x + u) * Real.artanh (s / cuboidRadius (x + u) s (z + γ * (c / 2)))
    have hcont_at_v : ∀ γ : ℝ, ∀ s : ℝ, ContinuousAt (termG γ) s := fun γ s ↦ by
      have hR : 0 < cuboidRadius (x + u) s (z + γ * (c / 2)) :=
        cuboidRadius_pos_of_fst_ne_zero hxu s (z + γ * (c / 2))
      have hc1 : ContinuousAt (fun t ↦ -(z + γ * (c / 2)) * Real.arctan
          (t * (z + γ * (c / 2)) / ((x + u) * cuboidRadius (x + u) t (z + γ * (c / 2))))) s :=
        continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
          ((continuousAt_id.mul continuousAt_const).div
            (continuousAt_const.mul
              (continuous_cuboidRadius_snd (x + u) (z + γ * (c / 2))).continuousAt)
            (mul_ne_zero hxu hR.ne')))
      have hlt : |s| < cuboidRadius (x + u) s (z + γ * (c / 2)) := by
        rw [← sq_lt_sq₀ (abs_nonneg s) hR.le, sq_abs, sq_cuboidRadius]
        have hxu2 : 0 < (x + u) ^ 2 := sq_pos_of_ne_zero hxu
        linarith [sq_nonneg (z + γ * (c / 2))]
      have hmem : s / cuboidRadius (x + u) s (z + γ * (c / 2)) ∈ Ioo (-1 : ℝ) 1 := by
        rw [mem_Ioo, div_lt_iff₀ hR, lt_div_iff₀ hR, one_mul, neg_one_mul]
        exact abs_lt.mp hlt
      have hid : HasDerivAt (fun t : ℝ ↦ t) 1
          (s / cuboidRadius (x + u) s (z + γ * (c / 2))) :=
        hasDerivAt_id _
      have hc2 : ContinuousAt
          (fun t ↦ (x + u) * Real.artanh (t / cuboidRadius (x + u) t (z + γ * (c / 2)))) s :=
        continuousAt_const.mul
          (ContinuousAt.comp (g := Real.artanh) (hid.artanh hmem).continuousAt
            (continuousAt_id.div
              (continuous_cuboidRadius_snd (x + u) (z + γ * (c / 2))).continuousAt hR.ne'))
      exact hc1.sub hc2
    change (∫ v in Icc (-b / 2) (b / 2), ∑ γ ∈ pmOneSet, γ * termG γ (y + v)) = _
    rw [setIntegral_sum_pmOne (Icc (-b / 2) (b / 2)) (fun γ v ↦ γ * termG γ (y + v))
      (fun γ _ ↦ (Continuous.continuousOn (by
        refine continuous_const.mul ?_
        rw [continuous_iff_continuousAt]
        exact fun v ↦ (hcont_at_v γ (y + v)).comp
          (continuous_const.add continuous_id).continuousAt)).integrableOn_compact isCompact_Icc)]
    have hEach : ∀ γ ∈ pmOneSet,
        (∫ v in Icc (-b / 2) (b / 2), γ * termG γ (y + v)) =
          ∑ β ∈ pmOneSet, β * γ * deriv (fun x' ↦ cuboidF3 x' (y + β * (b / 2)) (z + γ * (c / 2)))
            (x + u) := fun γ _ ↦ by
      rw [integral_const_mul, setIntegral_Icc_shift_pmOne hb
        (fun s ↦ deriv (fun x' ↦ cuboidF3 x' s (z + γ * (c / 2))) (x + u))
        (termG γ) (fun s _ ↦ (hcont_at_v γ s).continuousWithinAt)
        (fun s _ ↦ hasDerivAt_deriv_cuboidF3_fst_snd hxu s (z + γ * (c / 2))),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by ring
    rw [Finset.sum_congr rfl hEach, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [(hasDerivAt_cuboidF3_fst hxu (y + β * (b / 2)) (z + γ * (c / 2))).deriv]
  rw [setIntegral_congr_fun measurableSet_Icc hstep2]
  let termBG : ℝ → ℝ → ℝ → ℝ := fun β γ t ↦
    t * cuboidRadius t (y + β * (b / 2)) (z + γ * (c / 2)) -
      (y + β * (b / 2)) * (z + γ * (c / 2)) * Real.arctan
        ((y + β * (b / 2)) * (z + γ * (c / 2)) /
          (t * cuboidRadius t (y + β * (b / 2)) (z + γ * (c / 2)))) -
      t * (y + β * (b / 2)) * Real.artanh
        ((y + β * (b / 2)) / cuboidRadius t (y + β * (b / 2)) (z + γ * (c / 2))) -
      t * (z + γ * (c / 2)) * Real.artanh
        ((z + γ * (c / 2)) / cuboidRadius t (y + β * (b / 2)) (z + γ * (c / 2)))
  have hcont_at_u : ∀ β γ : ℝ, ∀ {t : ℝ}, t ≠ 0 → ContinuousAt (termBG β γ) t := by
    intro β γ t ht0
    have hR : 0 < cuboidRadius t (y + β * (b / 2)) (z + γ * (c / 2)) :=
      cuboidRadius_pos_of_fst_ne_zero ht0 (y + β * (b / 2)) (z + γ * (c / 2))
    have hc1 : ContinuousAt
        (fun s ↦ s * cuboidRadius s (y + β * (b / 2)) (z + γ * (c / 2))) t :=
      continuousAt_id.mul
        (continuous_cuboidRadius_fst (y + β * (b / 2)) (z + γ * (c / 2))).continuousAt
    have hc2 : ContinuousAt (fun s ↦ (y + β * (b / 2)) * (z + γ * (c / 2)) * Real.arctan
        ((y + β * (b / 2)) * (z + γ * (c / 2)) /
          (s * cuboidRadius s (y + β * (b / 2)) (z + γ * (c / 2))))) t :=
      continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
        (continuousAt_const.div (continuousAt_id.mul
          (continuous_cuboidRadius_fst (y + β * (b / 2)) (z + γ * (c / 2))).continuousAt)
          (mul_ne_zero ht0 hR.ne')))
    have hc3 : ContinuousAt (fun s ↦ s * (y + β * (b / 2)) * Real.artanh
        ((y + β * (b / 2)) / cuboidRadius s (y + β * (b / 2)) (z + γ * (c / 2)))) t :=
      (continuousAt_id.mul continuousAt_const).mul
        (continuousAt_artanh_div_radius_of_fst_ne ht0 _ _)
    have hc4 : ContinuousAt (fun s ↦ s * (z + γ * (c / 2)) * Real.artanh
        ((z + γ * (c / 2)) / cuboidRadius s (y + β * (b / 2)) (z + γ * (c / 2)))) t := by
      have hperm : (fun s ↦ Real.artanh
          ((z + γ * (c / 2)) / cuboidRadius s (y + β * (b / 2)) (z + γ * (c / 2)))) =
          fun s ↦ Real.artanh
            ((z + γ * (c / 2)) / cuboidRadius s (z + γ * (c / 2)) (y + β * (b / 2))) := by
        ext s; simp only [cuboidRadius_def]; congr 3; ring
      refine (continuousAt_id.mul continuousAt_const).mul ?_
      rw [hperm]
      exact continuousAt_artanh_div_radius_of_fst_ne ht0 _ _
    exact ((hc1.sub hc2).sub hc3).sub hc4
  have hcont_sh : ∀ β γ : ℝ,
      ContinuousOn (fun u ↦ β * γ * termBG β γ (x + u)) (Icc (-a / 2) (a / 2)) :=
    fun β γ u hu ↦ (continuousAt_const.mul ((hcont_at_u β γ (hxu_ne u hu)).comp
      (continuous_const.add continuous_id).continuousAt)).continuousWithinAt
  have hint_outer : ∀ β ∈ pmOneSet, IntegrableOn
      (fun u ↦ ∑ γ ∈ pmOneSet, β * γ * termBG β γ (x + u)) (Icc (-a / 2) (a / 2)) :=
    fun β _ ↦ by
      simp only [sum_pmOneSet]
      exact ((hcont_sh β (-1)).integrableOn_compact isCompact_Icc).add
        ((hcont_sh β 1).integrableOn_compact isCompact_Icc)
  change (∫ u in Icc (-a / 2) (a / 2), ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
    β * γ * termBG β γ (x + u)) = _
  rw [setIntegral_sum_pmOne (Icc (-a / 2) (a / 2))
    (fun β u ↦ ∑ γ ∈ pmOneSet, β * γ * termBG β γ (x + u)) hint_outer]
  have hOuter : ∀ β ∈ pmOneSet,
      (∫ u in Icc (-a / 2) (a / 2), ∑ γ ∈ pmOneSet, β * γ * termBG β γ (x + u)) =
        ∑ γ ∈ pmOneSet, ∑ α ∈ pmOneSet,
          α * β * γ * cuboidF3 (x + α * (a / 2)) (y + β * (b / 2)) (z + γ * (c / 2)) := by
    intro β _
    rw [setIntegral_sum_pmOne (Icc (-a / 2) (a / 2))
      (fun γ u ↦ β * γ * termBG β γ (x + u))
      (fun γ _ ↦ (hcont_sh β γ).integrableOn_compact isCompact_Icc)]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [integral_const_mul, setIntegral_Icc_shift_pmOne ha
      (fun s ↦ cuboidF3 s (y + β * (b / 2)) (z + γ * (c / 2)))
      (termBG β γ)
      (fun s hs ↦ (hcont_at_u β γ (ht_ne s hs)).continuousWithinAt)
      (fun s hs ↦ hasDerivAt_cuboidF3_fst (ht_ne s hs) _ _),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [Finset.sum_congr rfl hOuter]
  simp only [sum_pmOneSet]; ring

/-- Representation of `cuboidU200` for $|r_0| > a$ as the 8-vertex sum of 3-fold integrals of
$-\arctan((y + v)(z + w) / ((x + u) R))$ over $[-a/2, a/2] \times [-b/2, b/2] \times [-c/2, c/2]$.
-/
theorem cuboidU200_eq_sum_iteratedIntegral3 {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {r : EuclideanSpace ℝ (Fin 3)}
    (hr0 : a < |r.ofLp 0|) :
    cuboidU200 a b c r =
      ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet,
        i * j * k *
          (∫ u in Icc (-a / 2) (a / 2), ∫ v in Icc (-b / 2) (b / 2),
            ∫ w in Icc (-c / 2) (c / 2),
              -Real.arctan ((r.ofLp 1 + j * (b / 2) + v) * (r.ofLp 2 + k * (c / 2) + w) /
                ((r.ofLp 0 + i * (a / 2) + u) *
                  cuboidRadius (r.ofLp 0 + i * (a / 2) + u)
                    (r.ofLp 1 + j * (b / 2) + v) (r.ofLp 2 + k * (c / 2) + w)))) := by
  have hterm : ∀ i ∈ pmOneSet, ∀ j ∈ pmOneSet, ∀ k ∈ pmOneSet,
      (∫ u in Icc (-a / 2) (a / 2), ∫ v in Icc (-b / 2) (b / 2),
          ∫ w in Icc (-c / 2) (c / 2),
            -Real.arctan ((r.ofLp 1 + j * (b / 2) + v) * (r.ofLp 2 + k * (c / 2) + w) /
              ((r.ofLp 0 + i * (a / 2) + u) *
                cuboidRadius (r.ofLp 0 + i * (a / 2) + u)
                  (r.ofLp 1 + j * (b / 2) + v) (r.ofLp 2 + k * (c / 2) + w)))) =
        ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
          α * β * γ * cuboidF3 (r.ofLp 0 + (i + α) * (a / 2))
            (r.ofLp 1 + (j + β) * (b / 2)) (r.ofLp 2 + (k + γ) * (c / 2)) := by
    intro i hi j _ k _
    have hxi : a / 2 < |r.ofLp 0 + i * (a / 2)| := by
      rcases mem_pmOneSet.mp hi with rfl | rfl <;>
        rcases lt_abs.mp hr0 with h1 | h1 <;>
        [exact lt_abs.mpr (Or.inl (by linarith));
         exact lt_abs.mpr (Or.inr (by linarith));
         exact lt_abs.mpr (Or.inl (by linarith));
         exact lt_abs.mpr (Or.inr (by linarith))]
    rw [iteratedIntegral3_Icc_neg_arctan_eq_sum_cuboidF3 ha hb hc hxi]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ ?_
    congr 2 <;> ring
  rw [cuboidU200_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
    Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hterm i hi j hj k hk]
  simp only [sum_pmOneSet]; ring

/-! ### 2. Single-Cuboid Demagnetizing Factors, Trace Identity, and Cube Identity -/

/-- Closed-form demagnetizing factor $D_x(a, b, c) = 1 + \frac{U^{(0,2,0)}(0) + U^{(0,0,2)}(0)}
{4\pi a b c}$ of a uniformly magnetized cuboid $a \times b \times c$ (`demagnetizing`, line 1414).
-/
def demagFactorX (a b c : ℝ) : ℝ :=
  1 + (cuboidU020 a b c 0 + cuboidU002 a b c 0) / (4 * Real.pi * a * b * c)

/-- Defining formula for `Papers.«arxiv-2509.26274».demagFactorX`. -/
theorem demagFactorX_def (a b c : ℝ) :
    demagFactorX a b c =
      1 + (cuboidU020 a b c 0 + cuboidU002 a b c 0) / (4 * Real.pi * a * b * c) := (rfl)

/-- Closed-form demagnetizing factor $D_y(a, b, c) = 1 + \frac{U^{(2,0,0)}(0) + U^{(0,0,2)}(0)}
{4\pi a b c}$ of a uniformly magnetized cuboid $a \times b \times c$ (`demagnetizing`, line 1415).
-/
def demagFactorY (a b c : ℝ) : ℝ :=
  1 + (cuboidU200 a b c 0 + cuboidU002 a b c 0) / (4 * Real.pi * a * b * c)

/-- Defining formula for `Papers.«arxiv-2509.26274».demagFactorY`. -/
theorem demagFactorY_def (a b c : ℝ) :
    demagFactorY a b c =
      1 + (cuboidU200 a b c 0 + cuboidU002 a b c 0) / (4 * Real.pi * a * b * c) := (rfl)

/-- Closed-form demagnetizing factor $D_z(a, b, c) = 1 + \frac{U^{(2,0,0)}(0) + U^{(0,2,0)}(0)}
{4\pi a b c}$ of a uniformly magnetized cuboid $a \times b \times c$ (`demagnetizing`, line 1416).
-/
def demagFactorZ (a b c : ℝ) : ℝ :=
  1 + (cuboidU200 a b c 0 + cuboidU020 a b c 0) / (4 * Real.pi * a * b * c)

/-- Defining formula for `Papers.«arxiv-2509.26274».demagFactorZ`. -/
theorem demagFactorZ_def (a b c : ℝ) :
    demagFactorZ a b c =
      1 + (cuboidU200 a b c 0 + cuboidU020 a b c 0) / (4 * Real.pi * a * b * c) := (rfl)

/-- Cyclic cancellation of algebraic and `artanh` terms in `cuboidF3`:
$$F_3(u, v, w) + F_3(v, w, u) + F_3(w, u, v) =
-u v w \left(\arctan\frac{v w}{u R} + \arctan\frac{w u}{v R} + \arctan\frac{u v}{w R}\right).$$ -/
theorem cuboidF3_add_cyclic (u v w : ℝ) :
    cuboidF3 u v w + cuboidF3 v w u + cuboidF3 w u v =
      -u * v * w * (Real.arctan (v * w / (u * cuboidRadius u v w)) +
        Real.arctan (w * u / (v * cuboidRadius u v w)) +
        Real.arctan (u * v / (w * cuboidRadius u v w))) := by
  have h1 : cuboidRadius v w u = cuboidRadius u v w := by
    simp only [cuboidRadius_def]; congr 1; ring
  have h2 : cuboidRadius w u v = cuboidRadius u v w := by
    simp only [cuboidRadius_def]; congr 1; ring
  have hR2 : cuboidRadius u v w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := sq_cuboidRadius u v w
  simp only [cuboidF3_def, h1, h2]
  linear_combination (-(cuboidRadius u v w / 2)) * hR2

/-- Three-arctan octant identity for positive cuboid side lengths $a, b, c > 0$:
$$\arctan\frac{b c}{a R} + \arctan\frac{c a}{b R} + \arctan\frac{a b}{c R} = \frac{\pi}{2},
\qquad R = \sqrt{a^2 + b^2 + c^2}.$$ -/
theorem arctan_cuboid_sum_eq_pi_div_two {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let R := cuboidRadius a b c
    Real.arctan (b * c / (a * R)) + Real.arctan (c * a / (b * R)) +
      Real.arctan (a * b / (c * R)) = Real.pi / 2 := by
  intro R
  have hR : 0 < R := cuboidRadius_pos_of_fst_ne_zero ha.ne' b c
  have hR2 : R ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := sq_cuboidRadius a b c
  let x : ℝ := b * c / (a * R)
  let y : ℝ := c * a / (b * R)
  let z : ℝ := a * b / (c * R)
  have hz_pos : 0 < z := by positivity
  have hxy_lt : x * y < 1 := by
    have hxy : x * y = c ^ 2 / R ^ 2 := by
      dsimp [x, y]; field_simp [ha.ne', hb.ne', hR.ne']
    rw [hxy, div_lt_one (sq_pos_of_pos hR), hR2]
    linarith [sq_pos_of_pos ha, sq_pos_of_pos hb]
  have hfrac : (x + y) / (1 - x * y) = z⁻¹ := by
    dsimp [x, y, z]
    have h1 : 1 - (b * c / (a * R)) * (c * a / (b * R)) = (a ^ 2 + b ^ 2) / R ^ 2 := by
      field_simp [ha.ne', hb.ne', hR.ne']
      linarith [hR2]
    rw [h1]
    have hab_pos : 0 < a ^ 2 + b ^ 2 := by positivity
    field_simp [ha.ne', hb.ne', hc.ne', hR.ne', hab_pos.ne']
    ring
  change Real.arctan x + Real.arctan y + Real.arctan z = Real.pi / 2
  rw [Real.arctan_add hxy_lt, hfrac, Real.arctan_inv_of_pos hz_pos]
  ring

/-- Exact trace of the 64-vertex second-derivative cuboid potentials at the origin: for all
$a, b, c > 0$,
$$U^{(2,0,0)}(\mathbf{0}) + U^{(0,2,0)}(\mathbf{0}) + U^{(0,0,2)}(\mathbf{0}) = -4\pi a b c.$$ -/
theorem cuboidU200_zero_add_cuboidU020_zero_add_cuboidU002_zero {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    cuboidU200 a b c 0 + cuboidU020 a b c 0 + cuboidU002 a b c 0 =
      -4 * Real.pi * a * b * c := by
  have hsum : cuboidU200 a b c 0 + cuboidU020 a b c 0 + cuboidU002 a b c 0 =
      ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet,
        ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
          i * j * k * α * β * γ *
            (cuboidF3 ((i + α) * (a / 2)) ((j + β) * (b / 2)) ((k + γ) * (c / 2)) +
              cuboidF3 ((j + β) * (b / 2)) ((k + γ) * (c / 2)) ((i + α) * (a / 2)) +
              cuboidF3 ((k + γ) * (c / 2)) ((i + α) * (a / 2)) ((j + β) * (b / 2))) := by
    simp only [cuboidU200_def, cuboidU020_def, cuboidU002_def, PiLp.zero_apply, zero_add,
      sum_pmOneSet]
    ring
  rw [hsum]
  simp_rw [cuboidF3_add_cyclic]
  have hoct : ∀ (sa sb sc : ℝ), (sa = -1 ∨ sa = 1) → (sb = -1 ∨ sb = 1) → (sc = -1 ∨ sc = 1) →
      -(sa * a) * (sb * b) * (sc * c) *
          (Real.arctan
              ((sb * b) * (sc * c) / ((sa * a) * cuboidRadius (sa * a) (sb * b) (sc * c))) +
            Real.arctan
              ((sc * c) * (sa * a) / ((sb * b) * cuboidRadius (sa * a) (sb * b) (sc * c))) +
            Real.arctan
              ((sa * a) * (sb * b) / ((sc * c) * cuboidRadius (sa * a) (sb * b) (sc * c)))) =
        -(a * b * c * (Real.pi / 2)) := by
    intro sa sb sc hsa hsb hsc
    have hR : cuboidRadius (sa * a) (sb * b) (sc * c) = cuboidRadius a b c := by
      simp only [cuboidRadius_def]
      congr 1
      rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl <;>
        rcases hsc with rfl | rfl <;> ring
    rw [hR]
    have harc := arctan_cuboid_sum_eq_pi_div_two ha hb hc
    dsimp only at harc
    rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl <;> rcases hsc with rfl | rfl <;>
      simp only [one_mul, mul_neg, neg_mul, neg_neg, neg_div, div_neg, Real.arctan_neg] <;>
      linear_combination -(a * b * c) * harc
  simp only [sum_pmOneSet]
  have h111 := hoct 1 1 1 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  have h11m := hoct 1 1 (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  have h1m1 := hoct 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  have h1mm := hoct 1 (-1) (-1) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
  have hm11 := hoct (-1) 1 1 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
  have hm1m := hoct (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
  have hmm1 := hoct (-1) (-1) 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
  have hmmm := hoct (-1) (-1) (-1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  simp only [show (-1 + 1 : ℝ) = 0 by norm_num, show (1 + -1 : ℝ) = 0 by norm_num,
    show (-1 + -1 : ℝ) = -2 by norm_num, show (1 + 1 : ℝ) = 2 by norm_num,
    zero_mul, mul_zero, neg_zero]
  simp only [show (-2 : ℝ) * (a / 2) = (-1 : ℝ) * a by ring,
    show (2 : ℝ) * (a / 2) = (1 : ℝ) * a by ring,
    show (-2 : ℝ) * (b / 2) = (-1 : ℝ) * b by ring,
    show (2 : ℝ) * (b / 2) = (1 : ℝ) * b by ring,
    show (-2 : ℝ) * (c / 2) = (-1 : ℝ) * c by ring,
    show (2 : ℝ) * (c / 2) = (1 : ℝ) * c by ring]
  linear_combination h111 + h11m + h1m1 + h1mm + hm11 + hm1m + hmm1 + hmmm

/-- **Universal Cuboid Demagnetizing Trace Identity**: for every rectangular prism with positive
side lengths $a, b, c > 0$,
$$D_x(a, b, c) + D_y(a, b, c) + D_z(a, b, c) = 1.$$ -/
theorem demagFactorX_add_demagFactorY_add_demagFactorZ {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    demagFactorX a b c + demagFactorY a b c + demagFactorZ a b c = 1 := by
  have hden : 4 * Real.pi * a * b * c ≠ 0 := by positivity
  have hsum := cuboidU200_zero_add_cuboidU020_zero_add_cuboidU002_zero ha hb hc
  have halg : demagFactorX a b c + demagFactorY a b c + demagFactorZ a b c =
      3 + 2 * (cuboidU200 a b c 0 + cuboidU020 a b c 0 + cuboidU002 a b c 0) /
        (4 * Real.pi * a * b * c) := by
    simp only [demagFactorX_def, demagFactorY_def, demagFactorZ_def]; ring
  rw [halg, hsum]
  field_simp [hden]
  ring

/-- Cyclic permutation symmetry $D_y(a, b, c) = D_x(b, c, a)$. -/
theorem demagFactorY_eq_demagFactorX (a b c : ℝ) :
    demagFactorY a b c = demagFactorX b c a := by
  have h1 : cuboidU200 a b c 0 = cuboidU002 b c a 0 := by
    rw [cuboidU200_eq_cuboidVertexSum64, cuboidU002_eq_cuboidVertexSum64]
    simp
  have h2 : cuboidU002 a b c 0 = cuboidU020 b c a 0 := by
    rw [cuboidU002_eq_cuboidVertexSum64, cuboidU020_eq_cuboidVertexSum64]
    simp
  simp only [demagFactorY_def, demagFactorX_def, h1, h2]
  congr 1; congr 1
  · ring
  · ring

/-- Cyclic permutation symmetry $D_z(a, b, c) = D_x(c, a, b)$. -/
theorem demagFactorZ_eq_demagFactorX (a b c : ℝ) :
    demagFactorZ a b c = demagFactorX c a b := by
  have h1 : cuboidU200 a b c 0 = cuboidU020 c a b 0 := by
    rw [cuboidU200_eq_cuboidVertexSum64, cuboidU020_eq_cuboidVertexSum64]
    simp
  have h2 : cuboidU020 a b c 0 = cuboidU002 c a b 0 := by
    rw [cuboidU020_eq_cuboidVertexSum64, cuboidU002_eq_cuboidVertexSum64]
    simp
  simp only [demagFactorZ_def, demagFactorX_def, h1, h2]
  congr 2; ring

/-- **Cube Demagnetizing Factor $D_x$**: for a cube ($a = b = c > 0$), $D_x(a, a, a) = 1 / 3$
(matching the sphere value, `app:cuboids_classical`, line 1419). -/
theorem demagFactorX_cube {a : ℝ} (ha : 0 < a) :
    demagFactorX a a a = 1 / 3 := by
  have htr := demagFactorX_add_demagFactorY_add_demagFactorZ ha ha ha
  rw [demagFactorY_eq_demagFactorX, demagFactorZ_eq_demagFactorX] at htr
  linarith

/-- **Cube Demagnetizing Factor $D_y$**: for a cube ($a = b = c > 0$), $D_y(a, a, a) = 1 / 3$. -/
theorem demagFactorY_cube {a : ℝ} (ha : 0 < a) :
    demagFactorY a a a = 1 / 3 := by
  rw [demagFactorY_eq_demagFactorX, demagFactorX_cube ha]

/-- **Cube Demagnetizing Factor $D_z$**: for a cube ($a = b = c > 0$), $D_z(a, a, a) = 1 / 3$. -/
theorem demagFactorZ_cube {a : ℝ} (ha : 0 < a) :
    demagFactorZ a a a = 1 / 3 := by
  rw [demagFactorZ_eq_demagFactorX, demagFactorX_cube ha]

/-! ### 3. Planar Periodic Cube-Array Demagnetization Asymptotics (Section 3.2) -/

/-- Embedded planar lattice vector $(m, n, 0) \in L = \mathbb{Z}^2 \times \{0\} \subset
\mathbb{R}^3$. -/
def planarGridVec (m n : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(m : ℝ), (n : ℝ), 0]

/-- Defining formula for `Papers.«arxiv-2509.26274».planarGridVec`. -/
theorem planarGridVec_def (m n : ℤ) :
    planarGridVec m n = WithLp.toLp 2 ![(m : ℝ), (n : ℝ), 0] := (rfl)

/-- Symmetric $[-M, M]^2$ lattice partial sum of the $z$-axis periodic demagnetization factor
$D_z(N) = 1 + \frac{N^3}{4\pi} \sum_{(m, n) \in \mathbb{Z}^2} \bigl(U^{(2,0,0)}(m, n, 0) +
U^{(0,2,0)}(m, n, 0)\bigr)$ for cubes $\Omega_N = [-1/(2N), 1/(2N)]^3$ (`main.tex` lines 673–676).
-/
def demagFactorZBoxPartial (N : ℝ) (M : ℕ) : ℝ :=
  1 + N ^ 3 / (4 * Real.pi) *
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (cuboidU200 (1 / N) (1 / N) (1 / N) (planarGridVec m n) +
          cuboidU020 (1 / N) (1 / N) (1 / N) (planarGridVec m n))

/-- Defining formula for `Papers.«arxiv-2509.26274».demagFactorZBoxPartial`. -/
theorem demagFactorZBoxPartial_def (N : ℝ) (M : ℕ) :
    demagFactorZBoxPartial N M =
      1 + N ^ 3 / (4 * Real.pi) *
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (cuboidU200 (1 / N) (1 / N) (1 / N) (planarGridVec m n) +
              cuboidU020 (1 / N) (1 / N) (1 / N) (planarGridVec m n)) := (rfl)

private lemma cuboidF3_swap_snd_trd (u v w : ℝ) :
    cuboidF3 u w v = cuboidF3 u v w := by
  have hR : cuboidRadius u w v = cuboidRadius u v w := by
    simp only [cuboidRadius_def]; congr 1; ring
  simp only [cuboidF3_def, hR, show w * v = v * w by ring]
  ring

private lemma cuboidU020_planar_eq_cuboidU200_swap (c : ℝ) (m n : ℤ) :
    cuboidU020 c c c (planarGridVec m n) = cuboidU200 c c c (planarGridVec n m) := by
  simp only [cuboidU020_def, cuboidU200_def, planarGridVec_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  simp_rw [cuboidF3_swap_snd_trd]
  simp only [sum_pmOneSet]; ring

private lemma sum_Icc_pmOne_telescope (M : ℕ) (f : ℝ → ℝ) :
    (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ i ∈ pmOneSet, i * f ((m : ℝ) + i * (1 / 2))) =
      ∑ i ∈ pmOneSet, i * f (i * ((M : ℝ) + 1 / 2)) := by
  induction M with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, sum_pmOneSet,
      Int.cast_zero]
    have h1 : (0 : ℝ) + -1 * (1 / 2) = -1 * (0 + 1 / 2) := by ring
    have h2 : (0 : ℝ) + 1 * (1 / 2) = 1 * (0 + 1 / 2) := by ring
    rw [h1, h2]
  | succ M ih =>
    have hsplit : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ))
          (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
    simp only [sum_pmOneSet]
    push_cast
    have h1 : -((M : ℝ) + 1) + -1 * (1 / 2) = -1 * ((M : ℝ) + 1 + 1 / 2) := by ring
    have h2 : -((M : ℝ) + 1) + 1 * (1 / 2) = -1 * ((M : ℝ) + 1 / 2) := by ring
    have h3 : ((M : ℝ) + 1) + -1 * (1 / 2) = 1 * ((M : ℝ) + 1 / 2) := by ring
    have h4 : ((M : ℝ) + 1) + 1 * (1 / 2) = 1 * ((M : ℝ) + 1 + 1 / 2) := by ring
    rw [h1, h2, h3, h4]
    ring

private lemma abs_arctan_le_abs (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have hd : ∀ x ∈ Set.univ, HasDerivWithinAt Real.arctan (1 / (1 + x ^ 2)) Set.univ x :=
    fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt
  have hb : ∀ x ∈ Set.univ, ‖(1 : ℝ) / (1 + x ^ 2)‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (mem_univ 0)
    (mem_univ t)
  simpa [Real.arctan_zero, Real.norm_eq_abs] using hmvt

/-- **Continuum Planar Layer Identity at $N = 1$** (`Dzleft`, `main.tex` line 686): when $N = 1$,
the periodic array of unit cubes $\mathbb{Z}^2 \times \{0\} + [-1/2, 1/2]^3$ forms a continuous
planar layer of thickness $1$ with demagnetization factor $\lim_{M \to \infty} D_{z, M}(1) = 1$. -/
theorem tendsto_demagFactorZBoxPartial_one :
    Tendsto (demagFactorZBoxPartial 1) atTop (𝓝 1) := by
  suffices hU : Tendsto (fun M : ℕ ↦
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          cuboidU200 1 1 1 (planarGridVec m n)) atTop (𝓝 0) by
    have heq : demagFactorZBoxPartial 1 = fun M : ℕ ↦
        1 + 1 / (2 * Real.pi) *
          (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              cuboidU200 1 1 1 (planarGridVec m n)) := by
      ext M
      simp only [demagFactorZBoxPartial_def, one_div, inv_one, one_pow, Finset.sum_add_distrib,
        cuboidU020_planar_eq_cuboidU200_swap]
      rw [Finset.sum_comm (s := Finset.Icc (-(M : ℤ)) (M : ℤ))
        (t := Finset.Icc (-(M : ℤ)) (M : ℤ))
        (f := fun m n ↦ cuboidU200 1 1 1 (planarGridVec n m))]
      ring
    rw [heq]
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hU)
  refine squeeze_zero_norm'
    (a := fun M : ℕ ↦ 8 * (((M : ℝ) + 1) / (M : ℝ) ^ 2)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp hM |>.bot_lt)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have htele : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            cuboidU200 1 1 1 (planarGridVec m n)) =
        ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet,
          i * j * k *
            (∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
              α * β * γ *
                cuboidF3 (i * ((M : ℝ) + 1 / 2) + α * (1 / 2))
                  (j * ((M : ℝ) + 1 / 2) + β * (1 / 2))
                  (k * (1 / 2) + γ * (1 / 2))) := by
      have h_each : ∀ m n : ℤ, cuboidU200 1 1 1 (planarGridVec m n) =
          ∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet, ∑ k ∈ pmOneSet,
            α * β * γ * k *
              (∑ i ∈ pmOneSet, i *
                (∑ j ∈ pmOneSet, j *
                  cuboidF3 (((m : ℝ) + α * (1 / 2)) + i * (1 / 2))
                    (((n : ℝ) + β * (1 / 2)) + j * (1 / 2))
                    (k * (1 / 2) + γ * (1 / 2)))) := fun m n ↦ by
        simp only [cuboidU200_def, planarGridVec_def, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          sum_pmOneSet]
        ring_nf
      simp_rw [h_each]
      rw [Finset.sum_comm (t := pmOneSet)]
      simp_rw [Finset.sum_comm (s := Finset.Icc (-(M : ℤ)) (M : ℤ)) (t := pmOneSet)]
      have h_inner_n : ∀ (α β γ k : ℝ) (m : ℤ),
          (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            α * β * γ * k *
              ∑ i ∈ pmOneSet, i * ∑ j ∈ pmOneSet, j *
                cuboidF3 (((m : ℝ) + α * (1 / 2)) + i * (1 / 2))
                  (((n : ℝ) + β * (1 / 2)) + j * (1 / 2))
                  (k * (1 / 2) + γ * (1 / 2))) =
          α * β * γ * k * ∑ j ∈ pmOneSet, j *
            (∑ i ∈ pmOneSet, i *
              cuboidF3 (((m : ℝ) + α * (1 / 2)) + i * (1 / 2))
                (j * ((M : ℝ) + 1 / 2) + β * (1 / 2))
                (k * (1 / 2) + γ * (1 / 2))) := fun α β γ k m ↦ by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        have hn : ∀ i ∈ pmOneSet,
            (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              i * ∑ j ∈ pmOneSet, j *
                cuboidF3 (((m : ℝ) + α * (1 / 2)) + i * (1 / 2))
                  (((n : ℝ) + β * (1 / 2)) + j * (1 / 2))
                  (k * (1 / 2) + γ * (1 / 2))) =
            i * ∑ j ∈ pmOneSet, j *
              cuboidF3 (((m : ℝ) + α * (1 / 2)) + i * (1 / 2))
                (j * ((M : ℝ) + 1 / 2) + β * (1 / 2))
                (k * (1 / 2) + γ * (1 / 2)) := fun i _ ↦ by
          rw [← Finset.mul_sum]
          congr 1
          have ht := sum_Icc_pmOne_telescope M (fun y ↦
            cuboidF3 (((m : ℝ) + α * (1 / 2)) + i * (1 / 2)) (y + β * (1 / 2))
              (k * (1 / 2) + γ * (1 / 2)))
          convert ht using 2 with n
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2; ring
        rw [Finset.sum_congr rfl hn]
        simp only [sum_pmOneSet]; ring
      simp_rw [h_inner_n]
      have h_outer_m : ∀ (α β γ k : ℝ),
          (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            α * β * γ * k * ∑ j ∈ pmOneSet, j * ∑ i ∈ pmOneSet, i *
              cuboidF3 (((m : ℝ) + α * (1 / 2)) + i * (1 / 2))
                (j * ((M : ℝ) + 1 / 2) + β * (1 / 2))
                (k * (1 / 2) + γ * (1 / 2))) =
          α * β * γ * k * ∑ j ∈ pmOneSet, j * ∑ i ∈ pmOneSet, i *
            cuboidF3 (i * ((M : ℝ) + 1 / 2) + α * (1 / 2))
              (j * ((M : ℝ) + 1 / 2) + β * (1 / 2))
              (k * (1 / 2) + γ * (1 / 2)) := fun α β γ k ↦ by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        have ht := sum_Icc_pmOne_telescope M (fun x ↦
          cuboidF3 (x + α * (1 / 2)) (j * ((M : ℝ) + 1 / 2) + β * (1 / 2))
            (k * (1 / 2) + γ * (1 / 2)))
        convert ht using 2 with m
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2; ring
      simp_rw [h_outer_m]
      simp only [sum_pmOneSet]; ring
    rw [htele, Real.norm_eq_abs]
    let B : ℝ := ((M : ℝ) + 1) / (M : ℝ) ^ 2
    have hB_nn : 0 ≤ B := by positivity
    have h_bound_ijk : ∀ i ∈ pmOneSet, ∀ j ∈ pmOneSet, ∀ k ∈ pmOneSet,
        |i * j * k *
          (∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
            α * β * γ *
              cuboidF3 (i * ((M : ℝ) + 1 / 2) + α * (1 / 2))
                (j * ((M : ℝ) + 1 / 2) + β * (1 / 2))
                (k * (1 / 2) + γ * (1 / 2)))| ≤ B := by
      intro i hi j hj k hk
      have hi_abs : |i| = 1 := by rcases mem_pmOneSet.mp hi with rfl | rfl <;> norm_num
      have hj_abs : |j| = 1 := by rcases mem_pmOneSet.mp hj with rfl | rfl <;> norm_num
      have hk_abs : |k| = 1 := by rcases mem_pmOneSet.mp hk with rfl | rfl <;> norm_num
      have hxi : (1 : ℝ) / 2 < |i * ((M : ℝ) + 1 / 2)| := by
        rw [abs_mul, hi_abs, one_mul, abs_of_pos (by linarith)]; linarith
      rw [← iteratedIntegral3_Icc_neg_arctan_eq_sum_cuboidF3
          zero_le_one zero_le_one zero_le_one hxi,
        abs_mul, abs_mul, abs_mul, hi_abs, hj_abs, hk_abs, one_mul, one_mul, one_mul]
      have hvol1 : volume.real (Icc (-1 / 2 : ℝ) (1 / 2)) = 1 := by
        rw [Real.volume_real_Icc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]; norm_num
      have hpt : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          ∀ w ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          ‖-Real.arctan ((j * ((M : ℝ) + 1 / 2) + v) * (k * (1 / 2) + w) /
            ((i * ((M : ℝ) + 1 / 2) + u) *
              cuboidRadius (i * ((M : ℝ) + 1 / 2) + u)
                (j * ((M : ℝ) + 1 / 2) + v) (k * (1 / 2) + w)))‖ ≤ B := by
        intro u hu v hv w hw
        rw [norm_neg, Real.norm_eq_abs]
        refine (abs_arctan_le_abs _).trans ?_
        have hden_ge : (M : ℝ) ≤ |i * ((M : ℝ) + 1 / 2) + u| := by
          rw [mem_Icc] at hu
          rcases mem_pmOneSet.mp hi with rfl | rfl
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hR_ge : (M : ℝ) ≤ cuboidRadius (i * ((M : ℝ) + 1 / 2) + u)
            (j * ((M : ℝ) + 1 / 2) + v) (k * (1 / 2) + w) := by
          refine hden_ge.trans ?_
          rw [← Real.sqrt_sq_eq_abs, cuboidRadius_def]
          refine Real.sqrt_le_sqrt ?_
          linarith [sq_nonneg (j * ((M : ℝ) + 1 / 2) + v), sq_nonneg (k * (1 / 2) + w)]
        have hnum_v : |j * ((M : ℝ) + 1 / 2) + v| ≤ (M : ℝ) + 1 := by
          rw [mem_Icc] at hv
          rcases mem_pmOneSet.mp hj with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
        have hnum_w : |k * (1 / 2) + w| ≤ 1 := by
          rw [mem_Icc] at hw
          rcases mem_pmOneSet.mp hk with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
        rw [abs_div, abs_mul, abs_mul]
        have hR_abs : |cuboidRadius (i * ((M : ℝ) + 1 / 2) + u)
            (j * ((M : ℝ) + 1 / 2) + v) (k * (1 / 2) + w)| =
            cuboidRadius (i * ((M : ℝ) + 1 / 2) + u)
              (j * ((M : ℝ) + 1 / 2) + v) (k * (1 / 2) + w) :=
          abs_of_nonneg (cuboidRadius_nonneg _ _ _)
        rw [hR_abs]
        have hnum_le : |j * ((M : ℝ) + 1 / 2) + v| * |k * (1 / 2) + w| ≤ (M : ℝ) + 1 :=
          (mul_le_mul hnum_v hnum_w (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        have hden_le : (M : ℝ) ^ 2 ≤
            |i * ((M : ℝ) + 1 / 2) + u| *
              cuboidRadius (i * ((M : ℝ) + 1 / 2) + u)
                (j * ((M : ℝ) + 1 / 2) + v) (k * (1 / 2) + w) := by
          rw [sq]; exact mul_le_mul hden_ge hR_ge hM_pos.le (hM_pos.le.trans hden_ge)
        exact (div_le_div_of_nonneg_right hnum_le ((sq_pos_of_pos hM_pos).le.trans hden_le)).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM_pos) hden_le)
      have hb_w : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          ‖∫ w in Icc (-1 / 2 : ℝ) (1 / 2),
            -Real.arctan ((j * ((M : ℝ) + 1 / 2) + v) * (k * (1 / 2) + w) /
              ((i * ((M : ℝ) + 1 / 2) + u) *
                cuboidRadius (i * ((M : ℝ) + 1 / 2) + u)
                  (j * ((M : ℝ) + 1 / 2) + v) (k * (1 / 2) + w)))‖ ≤ B := by
        intro u hu v hv
        have h := norm_setIntegral_le_of_norm_le_const (μ := volume) isCompact_Icc.measure_lt_top
          (fun w hw ↦ hpt u hu v hv w hw)
        rw [hvol1] at h; simpa using h
      have hb_v : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          ‖∫ v in Icc (-1 / 2 : ℝ) (1 / 2), ∫ w in Icc (-1 / 2 : ℝ) (1 / 2),
            -Real.arctan ((j * ((M : ℝ) + 1 / 2) + v) * (k * (1 / 2) + w) /
              ((i * ((M : ℝ) + 1 / 2) + u) *
                cuboidRadius (i * ((M : ℝ) + 1 / 2) + u)
                  (j * ((M : ℝ) + 1 / 2) + v) (k * (1 / 2) + w)))‖ ≤ B := by
        intro u hu
        have h := norm_setIntegral_le_of_norm_le_const (μ := volume) isCompact_Icc.measure_lt_top
          (fun v hv ↦ hb_w u hu v hv)
        rw [hvol1] at h; simpa using h
      have hb_u := norm_setIntegral_le_of_norm_le_const (μ := volume)
        isCompact_Icc.measure_lt_top hb_v
      rw [← Real.norm_eq_abs]
      rw [hvol1] at hb_u; simpa using hb_u
    calc |∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet,
          i * j * k *
            (∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
              α * β * γ *
                cuboidF3 (i * ((M : ℝ) + 1 / 2) + α * (1 / 2))
                  (j * ((M : ℝ) + 1 / 2) + β * (1 / 2))
                  (k * (1 / 2) + γ * (1 / 2)))|
        ≤ ∑ i ∈ pmOneSet, ∑ j ∈ pmOneSet, ∑ k ∈ pmOneSet,
            |i * j * k *
              (∑ α ∈ pmOneSet, ∑ β ∈ pmOneSet, ∑ γ ∈ pmOneSet,
                α * β * γ *
                  cuboidF3 (i * ((M : ℝ) + 1 / 2) + α * (1 / 2))
                    (j * ((M : ℝ) + 1 / 2) + β * (1 / 2))
                    (k * (1 / 2) + γ * (1 / 2)))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
              Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ _i ∈ pmOneSet, ∑ _j ∈ pmOneSet, ∑ _k ∈ pmOneSet, B :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
            Finset.sum_le_sum fun k hk ↦ h_bound_ijk i hi j hj k hk
      _ = 8 * B := by simp only [sum_pmOneSet]; ring
  · have hinv : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun M : ℕ ↦ 8 * ((M : ℝ)⁻¹ + (M : ℝ)⁻¹ * (M : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hinv.add (hinv.mul hinv))
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM)
    field_simp [hM0]

/-- Real square-lattice Epstein zeta function at the origin
$Z_{\mathbb{Z}^2, \nu}(\mathbf{0}) = \sum_{(m, n) \neq (0, 0)} (m^2 + n^2)^{-\nu / 2}$
(`main.tex` line 695). -/
def squareLatticeZetaOrigin (ν : ℝ) : ℝ :=
  ∑' p : {p : ℤ × ℤ // p ≠ 0}, (1 : ℝ) / ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) ^ (ν / 2)

/-- Defining formula for `Papers.«arxiv-2509.26274».squareLatticeZetaOrigin`. -/
theorem squareLatticeZetaOrigin_def (ν : ℝ) :
    squareLatticeZetaOrigin ν =
      ∑' p : {p : ℤ × ℤ // p ≠ 0},
        (1 : ℝ) / ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) ^ (ν / 2) := (rfl)

/-- **Lorenz--Hardy Value $Z_{\mathbb{Z}^2, 3}(\mathbf{0}) = 4\beta(3/2)\zeta(3/2)$** (`main.tex`
lines 695–698). -/
theorem squareLatticeZetaOrigin_three_eq :
    squareLatticeZetaOrigin 3 =
      4 * (PaperLib.DirichletBeta.dirichletBeta (3 / 2)).re * (riemannZeta (3 / 2)).re := by
  rw [squareLatticeZetaOrigin_def, SquareLattice.real_epsteinZeta_origin_three_eq]
  ring

/-- Leading dipole asymptotic formula $D_z^{\mathrm{asym}}(N) = \frac{1}{3} +
\frac{Z_{\mathbb{Z}^2, 3}(\mathbf{0})}{4\pi N^3}$ (`main.tex` lines 690–692). -/
def demagFactorZAsym (N : ℝ) : ℝ :=
  1 / 3 + squareLatticeZetaOrigin 3 / (4 * Real.pi * N ^ 3)

/-- Defining formula for `Papers.«arxiv-2509.26274».demagFactorZAsym`. -/
theorem demagFactorZAsym_def (N : ℝ) :
    demagFactorZAsym N = 1 / 3 + squareLatticeZetaOrigin 3 / (4 * Real.pi * N ^ 3) := (rfl)

/-- Closed-form evaluation of `demagFactorZAsym` via $\beta(3/2)\zeta(3/2)$. -/
theorem demagFactorZAsym_eq_dirichletBeta_mul_riemannZeta {N : ℝ} (hN : N ≠ 0) :
    demagFactorZAsym N =
      1 / 3 + (PaperLib.DirichletBeta.dirichletBeta (3 / 2)).re * (riemannZeta (3 / 2)).re /
        (Real.pi * N ^ 3) := by
  rw [demagFactorZAsym_def, squareLatticeZetaOrigin_three_eq]
  field_simp [Real.pi_pos.ne', hN]

/-- Three-dimensional Coulomb kernel $\|\mathbf{r}\|^{-1}$ on $\mathbb{R}^3$. -/
def invNorm3 (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2)

/-- Defining formula for `Papers.«arxiv-2509.26274».invNorm3`. -/
theorem invNorm3_def (r : EuclideanSpace ℝ (Fin 3)) :
    invNorm3 r = 1 / cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) := (rfl)

private lemma hasDerivAt_cuboidRadius_fst_aux {u v w : ℝ} (hR : 0 < cuboidRadius u v w) :
    HasDerivAt (fun t ↦ cuboidRadius t v w) (u / cuboidRadius u v w) u := by
  have hsq_ne : u ^ 2 + v ^ 2 + w ^ 2 ≠ 0 := by
    have hpos : 0 < cuboidRadius u v w ^ 2 := sq_pos_of_pos hR
    rw [sq_cuboidRadius] at hpos; exact hpos.ne'
  have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 + v ^ 2 + w ^ 2) (2 * u) u := by
    convert (((hasDerivAt_pow 2 u).add_const (v ^ 2)).add_const (w ^ 2)) using 1; ring
  have hcomp : HasDerivAt (fun t ↦ Real.sqrt (t ^ 2 + v ^ 2 + w ^ 2))
      (1 / (2 * Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2)) * (2 * u)) u :=
    (Real.hasDerivAt_sqrt hsq_ne).comp u hinner
  simp_rw [← cuboidRadius_def] at hcomp
  exact hcomp.congr_deriv (by field_simp [hR.ne'])

private lemma coordDeriv_coordDeriv_invNorm3_zero {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    coordDeriv 0 (coordDeriv 0 invNorm3) r =
      (3 * (r.ofLp 0) ^ 2 - cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) ^ 2) /
        cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) ^ 5 := by
  have hsum_pos : 0 < (r.ofLp 0) ^ 2 + (r.ofLp 1) ^ 2 + (r.ofLp 2) ^ 2 := by
    by_contra! hle
    have h0 : r.ofLp 0 = 0 := by
      nlinarith [sq_nonneg (r.ofLp 0), sq_nonneg (r.ofLp 1), sq_nonneg (r.ofLp 2)]
    have h1 : r.ofLp 1 = 0 := by
      nlinarith [sq_nonneg (r.ofLp 0), sq_nonneg (r.ofLp 1), sq_nonneg (r.ofLp 2)]
    have h2 : r.ofLp 2 = 0 := by
      nlinarith [sq_nonneg (r.ofLp 0), sq_nonneg (r.ofLp 1), sq_nonneg (r.ofLp 2)]
    exact hr (by ext i; fin_cases i <;> assumption)
  have hopen : IsOpen {s : ℝ | 0 < s ^ 2 + (r.ofLp 1) ^ 2 + (r.ofLp 2) ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hd1 : ∀ s : ℝ, 0 < s ^ 2 + (r.ofLp 1) ^ 2 + (r.ofLp 2) ^ 2 →
      deriv (fun t ↦ invNorm3 (WithLp.toLp 2 (Function.update r.ofLp 0 t))) s =
        -s / cuboidRadius s (r.ofLp 1) (r.ofLp 2) ^ 3 := by
    intro s hs
    have hRs : 0 < cuboidRadius s (r.ofLp 1) (r.ofLp 2) := by
      rw [cuboidRadius_def]; exact Real.sqrt_pos.mpr hs
    have hd : HasDerivAt (fun t ↦ 1 / cuboidRadius t (r.ofLp 1) (r.ofLp 2))
        (-s / cuboidRadius s (r.ofLp 1) (r.ofLp 2) ^ 3) s := by
      refine ((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_cuboidRadius_fst_aux hRs)
        hRs.ne').congr_deriv ?_
      field_simp [hRs.ne']; ring
    have hfun : (fun t ↦ invNorm3 (WithLp.toLp 2 (Function.update r.ofLp 0 t))) =
        fun t ↦ 1 / cuboidRadius t (r.ofLp 1) (r.ofLp 2) := by
      ext t; simp [invNorm3_def]
    rw [hfun]; exact hd.deriv
  rw [coordDeriv_def]
  have hev : (fun s ↦ coordDeriv 0 invNorm3 (WithLp.toLp 2 (Function.update r.ofLp 0 s))) =ᶠ[
      𝓝 (r.ofLp 0)] fun s ↦ -s / cuboidRadius s (r.ofLp 1) (r.ofLp 2) ^ 3 := by
    filter_upwards [hopen.mem_nhds hsum_pos] with s hs
    simpa [coordDeriv_def, Function.update_idem] using hd1 s hs
  rw [hev.deriv_eq]
  have hR : 0 < cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) := by
    rw [cuboidRadius_def]; exact Real.sqrt_pos.mpr hsum_pos
  have hpow : HasDerivAt (fun s ↦ cuboidRadius s (r.ofLp 1) (r.ofLp 2) ^ 3)
      (3 * cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) ^ 2 *
        (r.ofLp 0 / cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2))) (r.ofLp 0) := by
    have h := (hasDerivAt_cuboidRadius_fst_aux hR).pow 3
    convert h using 1
  have hdiv := (hasDerivAt_id' (r.ofLp 0)).neg.div hpow (pow_ne_zero 3 hR.ne')
  refine (hdiv.congr_deriv ?_).deriv
  simp only [Pi.neg_apply]
  field_simp [hR.ne']; ring

private lemma coordDeriv_coordDeriv_invNorm3_one {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    coordDeriv 1 (coordDeriv 1 invNorm3) r =
      (3 * (r.ofLp 1) ^ 2 - cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) ^ 2) /
        cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) ^ 5 := by
  let r' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![r.ofLp 1, r.ofLp 0, r.ofLp 2]
  have hr' : r' ≠ 0 := fun h0 ↦ hr (by
    ext i; fin_cases i
    · simpa [r'] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) h0
    · simpa [r'] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
    · simpa [r'] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h0)
  have hswap : coordDeriv 1 (coordDeriv 1 invNorm3) r =
      coordDeriv 0 (coordDeriv 0 invNorm3) r' := by
    rw [coordDeriv_def, coordDeriv_def]
    have hin : ∀ s : ℝ, coordDeriv 1 invNorm3 (WithLp.toLp 2 (Function.update r.ofLp 1 s)) =
        coordDeriv 0 invNorm3 (WithLp.toLp 2 (Function.update r'.ofLp 0 s)) := fun s ↦ by
      simp only [coordDeriv_def, Function.update_idem]
      congr 1; ext t
      simp only [invNorm3_def, cuboidRadius_def]
      congr 2
      have u10 : Function.update r.ofLp 1 t 0 = r.ofLp 0 :=
        Function.update_of_ne (by decide) _ _
      have u11 : Function.update r.ofLp 1 t 1 = t := Function.update_self _ _ _
      have u12 : Function.update r.ofLp 1 t 2 = r.ofLp 2 :=
        Function.update_of_ne (by decide) _ _
      have v00 : Function.update r'.ofLp 0 t 0 = t := Function.update_self _ _ _
      have v01 : Function.update r'.ofLp 0 t 1 = r.ofLp 0 :=
        (Function.update_of_ne (by decide) _ _).trans rfl
      have v02 : Function.update r'.ofLp 0 t 2 = r.ofLp 2 :=
        (Function.update_of_ne (by decide) _ _).trans rfl
      rw [WithLp.ofLp_toLp, u10, u11, u12, v00, v01, v02]
      ring
    rw [funext hin]; rfl
  have hR_eq : cuboidRadius (r'.ofLp 0) (r'.ofLp 1) (r'.ofLp 2) =
      cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) := by
    simp only [cuboidRadius_def, r', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1; ring
  rw [hswap, coordDeriv_coordDeriv_invNorm3_zero hr', hR_eq]
  rfl

private lemma coordDeriv_coordDeriv_invNorm3_two {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    coordDeriv 2 (coordDeriv 2 invNorm3) r =
      (3 * (r.ofLp 2) ^ 2 - cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) ^ 2) /
        cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) ^ 5 := by
  let r' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![r.ofLp 2, r.ofLp 1, r.ofLp 0]
  have hr' : r' ≠ 0 := fun h0 ↦ hr (by
    ext i; fin_cases i
    · simpa [r'] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h0
    · simpa [r'] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) h0
    · simpa [r'] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0)
  have hswap : coordDeriv 2 (coordDeriv 2 invNorm3) r =
      coordDeriv 0 (coordDeriv 0 invNorm3) r' := by
    rw [coordDeriv_def, coordDeriv_def]
    have hin : ∀ s : ℝ, coordDeriv 2 invNorm3 (WithLp.toLp 2 (Function.update r.ofLp 2 s)) =
        coordDeriv 0 invNorm3 (WithLp.toLp 2 (Function.update r'.ofLp 0 s)) := fun s ↦ by
      simp only [coordDeriv_def, Function.update_idem]
      congr 1; ext t
      simp only [invNorm3_def, cuboidRadius_def]
      congr 2
      have u20 : Function.update r.ofLp 2 t 0 = r.ofLp 0 :=
        Function.update_of_ne (by decide) _ _
      have u21 : Function.update r.ofLp 2 t 1 = r.ofLp 1 :=
        Function.update_of_ne (by decide) _ _
      have u22 : Function.update r.ofLp 2 t 2 = t := Function.update_self _ _ _
      have v00 : Function.update r'.ofLp 0 t 0 = t := Function.update_self _ _ _
      have v01 : Function.update r'.ofLp 0 t 1 = r.ofLp 1 :=
        (Function.update_of_ne (by decide) _ _).trans rfl
      have v02 : Function.update r'.ofLp 0 t 2 = r.ofLp 0 :=
        (Function.update_of_ne (by decide) _ _).trans rfl
      rw [WithLp.ofLp_toLp, u20, u21, u22, v00, v01, v02]
      ring
    rw [funext hin]; rfl
  have hR_eq : cuboidRadius (r'.ofLp 0) (r'.ofLp 1) (r'.ofLp 2) =
      cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) := by
    simp only [cuboidRadius_def, r', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1; ring
  rw [hswap, coordDeriv_coordDeriv_invNorm3_zero hr', hR_eq]
  rfl

/-- **Harmonicity of the 3D Coulomb Potential**: $\Delta(\|\mathbf{r}\|^{-1}) = 0$ on
$\mathbb{R}^3 \setminus \{\mathbf{0}\}$. -/
theorem scalarLaplacian_invNorm3_eq_zero {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    scalarLaplacian invNorm3 r = 0 := by
  rw [scalarLaplacian_def, coordDeriv_coordDeriv_invNorm3_zero hr,
    coordDeriv_coordDeriv_invNorm3_one hr, coordDeriv_coordDeriv_invNorm3_two hr]
  have hR2 : cuboidRadius (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) ^ 2 =
      (r.ofLp 0) ^ 2 + (r.ofLp 1) ^ 2 + (r.ofLp 2) ^ 2 :=
    sq_cuboidRadius _ _ _
  rw [← add_div, ← add_div, div_eq_zero_iff]
  left; linarith

/-- At every nonzero planar lattice point $(m, n, 0) \in \mathbb{Z}^2 \times \{0\}$, the dipole
kernel $(\partial_x^2 + \partial_y^2)(\|\cdot\|^{-1})$ equals $(m^2 + n^2)^{-3/2}$, matching the
leading $Z_{\mathbb{Z}^2, 3}(\mathbf{0}) / (4\pi N^3)$ asymptotic in `demagFactorZAsym`. -/
theorem planarDipoleKernel_eq_inv_rpow_three_halves {m n : ℤ} (hmn : (m, n) ≠ (0, 0)) :
    coordDeriv 0 (coordDeriv 0 invNorm3) (planarGridVec m n) +
      coordDeriv 1 (coordDeriv 1 invNorm3) (planarGridVec m n) =
      1 / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ^ (3 / 2 : ℝ) := by
  have hpos : 0 < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
    by_contra! hle
    have hm_r : (m : ℝ) = 0 := by nlinarith [sq_nonneg (m : ℝ), sq_nonneg (n : ℝ)]
    have hn_r : (n : ℝ) = 0 := by nlinarith [sq_nonneg (m : ℝ), sq_nonneg (n : ℝ)]
    have hm : m = 0 := by exact_mod_cast hm_r
    have hn : n = 0 := by exact_mod_cast hn_r
    exact hmn (Prod.ext hm hn)
  have hr : planarGridVec m n ≠ 0 := fun h0 ↦ by
    have hm : (m : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
    have hn : (n : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) h0
    linarith [show (m : ℝ) ^ 2 + (n : ℝ) ^ 2 = 0 by rw [hm, hn]; ring]
  rw [coordDeriv_coordDeriv_invNorm3_zero hr, coordDeriv_coordDeriv_invNorm3_one hr]
  simp only [planarGridVec_def, cuboidRadius_def, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  set S : ℝ := (m : ℝ) ^ 2 + (n : ℝ) ^ 2
  have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hpos.le
  have hnum : (3 * (m : ℝ) ^ 2 - Real.sqrt S ^ 2) / Real.sqrt S ^ 5 +
      (3 * (n : ℝ) ^ 2 - Real.sqrt S ^ 2) / Real.sqrt S ^ 5 = 1 / Real.sqrt S ^ 3 := by
    have hS : 3 * (m : ℝ) ^ 2 - Real.sqrt S ^ 2 + (3 * (n : ℝ) ^ 2 - Real.sqrt S ^ 2) =
        Real.sqrt S ^ 2 := by rw [hsq]; dsimp [S]; ring
    rw [← add_div, hS]
    field_simp [hsqrt_pos.ne']
  rw [hnum, Real.sqrt_eq_rpow, ← Real.rpow_natCast (S ^ (1 / 2 : ℝ)) 3,
    ← Real.rpow_mul hpos.le]
  norm_num

/-- **Erratum 4c Witness (Degree-1 Vanishing)**: every $|\bm\alpha| = 1$ shape moment integral of
the cube $\Omega_N = [-1/(2N), 1/(2N)]^3$ vanishes identically, so the literal $|\bm\alpha| = 1$
terms in Theorem 2.3 (`thm:sem`) contribute $0$ to $D_z(N)$. -/
theorem shapeMomentIntegral_cube_eq_zero_of_degree_one (c : ℝ) {α : Fin 3 → ℕ}
    (hα : ∑ i : Fin 3, α i = 1) :
    shapeMomentIntegral α (closedCuboid ![c, c, c]) = 0 :=
  shapeMomentIntegral_eq_zero_of_odd_sum (by rw [hα]; exact odd_one) _

/-- **Harmonic Vanishing of the $|\bm\alpha| = 2$ ($O(N^{-5})$) Multipole Operator**: for a cube of
side length $c > 0$, the sum of the three even $|\bm\alpha| = 2$ factorial-normalized moments
against coordinate second derivatives equals $\frac{c^8}{12}\,\Delta f$, which vanishes identically
whenever $\Delta f(\mathbf{r}) = 0$. -/
theorem degreeTwoCubeMoment_eq_laplacian {c : ℝ} (hc : 0 < c)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    (shapeMomentIntegral ![2, 0, 0] (closedCuboid ![c, c, c]) / 2 *
        coordDeriv 0 (coordDeriv 0 f) r +
      shapeMomentIntegral ![0, 2, 0] (closedCuboid ![c, c, c]) / 2 *
        coordDeriv 1 (coordDeriv 1 f) r +
      shapeMomentIntegral ![0, 0, 2] (closedCuboid ![c, c, c]) / 2 *
        coordDeriv 2 (coordDeriv 2 f) r) =
      (c ^ 8 / 12) * scalarLaplacian f r := by
  have hc_vec : ∀ i : Fin 3, 0 < (![c, c, c] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> exact hc
  have hm1 : shapeMomentIntegral ![2, 0, 0] (closedCuboid ![c, c, c]) = c ^ 8 / 6 := by
    have h := shapeMomentIntegral_two_smul_closedCuboid ![1, 0, 0] hc_vec
    have hsm : (2 • (![1, 0, 0] : Fin 3 → ℕ)) = ![2, 0, 0] := by ext i; fin_cases i <;> rfl
    rw [hsm, Fin.prod_univ_three] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Nat.cast_zero, Nat.cast_one] at h
    linear_combination h
  have hm2 : shapeMomentIntegral ![0, 2, 0] (closedCuboid ![c, c, c]) = c ^ 8 / 6 := by
    have h := shapeMomentIntegral_two_smul_closedCuboid ![0, 1, 0] hc_vec
    have hsm : (2 • (![0, 1, 0] : Fin 3 → ℕ)) = ![0, 2, 0] := by ext i; fin_cases i <;> rfl
    rw [hsm, Fin.prod_univ_three] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Nat.cast_zero, Nat.cast_one] at h
    linear_combination h
  have hm3 : shapeMomentIntegral ![0, 0, 2] (closedCuboid ![c, c, c]) = c ^ 8 / 6 := by
    have h := shapeMomentIntegral_two_smul_closedCuboid ![0, 0, 1] hc_vec
    have hsm : (2 • (![0, 0, 1] : Fin 3 → ℕ)) = ![0, 0, 2] := by ext i; fin_cases i <;> rfl
    rw [hsm, Fin.prod_univ_three] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Nat.cast_zero, Nat.cast_one] at h
    linear_combination h
  rw [hm1, hm2, hm3, scalarLaplacian_def]; ring

/-- Summand $\frac{m^4 - m^2 n^2 + n^4}{(m^2 + n^2)^{11/2}}$ of the octupole ($|\bm\alpha| = 4$,
$O(N^{-7})$) periodic demagnetization constant $\alpha$. -/
def demagOctupoleSeriesTerm (p : {p : ℤ × ℤ // p ≠ 0}) : ℝ :=
  ((p.1.1 : ℝ) ^ 4 - (p.1.1 : ℝ) ^ 2 * (p.1.2 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 4) /
    ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) ^ (11 / 2 : ℝ)

/-- Defining formula for `Papers.«arxiv-2509.26274».demagOctupoleSeriesTerm`. -/
theorem demagOctupoleSeriesTerm_def (p : {p : ℤ × ℤ // p ≠ 0}) :
    demagOctupoleSeriesTerm p =
      ((p.1.1 : ℝ) ^ 4 - (p.1.1 : ℝ) ^ 2 * (p.1.2 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 4) /
        ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) ^ (11 / 2 : ℝ) := (rfl)

/-- Exact analytical constant
$\alpha = \frac{7}{64\pi}\sum_{(m, n) \neq (0, 0)} \frac{m^4 - m^2 n^2 + n^4}{(m^2 + n^2)^{11/2}}
\approx 0.1441459732$ governing the next-order asymptotic correction
$D_z(N) = D_z^{\mathrm{asym}}(N) - \alpha / N^7$ (`main.tex` lines 703–706). -/
def demagOctupoleAlpha : ℝ :=
  (7 / (64 * Real.pi)) * ∑' p : {p : ℤ × ℤ // p ≠ 0}, demagOctupoleSeriesTerm p

/-- Defining formula for `Papers.«arxiv-2509.26274».demagOctupoleAlpha`. -/
theorem demagOctupoleAlpha_def :
    demagOctupoleAlpha =
      (7 / (64 * Real.pi)) * ∑' p : {p : ℤ × ℤ // p ≠ 0}, demagOctupoleSeriesTerm p := (rfl)

/-- Absolute summability of `demagOctupoleSeriesTerm` over $\mathbb{Z}^2 \setminus \{(0, 0)\}$. -/
theorem summable_demagOctupoleSeriesTerm : Summable demagOctupoleSeriesTerm := by
  refine (SquareLattice.summable_real_epsteinZeta_origin (σ := 7 / 2) (by norm_num)).of_nonneg_of_le
    (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [demagOctupoleSeriesTerm_def]
    have hnum : 0 ≤ (p.1.1 : ℝ) ^ 4 - (p.1.1 : ℝ) ^ 2 * (p.1.2 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 4 := by
      nlinarith [sq_nonneg ((p.1.1 : ℝ) ^ 2 - (p.1.2 : ℝ) ^ 2),
        mul_nonneg (sq_nonneg (p.1.1 : ℝ)) (sq_nonneg (p.1.2 : ℝ))]
    have hden : 0 ≤ ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) ^ (11 / 2 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    exact div_nonneg hnum hden
  · rw [demagOctupoleSeriesTerm_def]
    have hpos : 0 < (p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 := by
      by_contra! hle
      have h1r : (p.1.1 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1.1 : ℝ), sq_nonneg (p.1.2 : ℝ)]
      have h2r : (p.1.2 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1.1 : ℝ), sq_nonneg (p.1.2 : ℝ)]
      have h1 : p.1.1 = 0 := by exact_mod_cast h1r
      have h2 : p.1.2 = 0 := by exact_mod_cast h2r
      exact p.2 (Prod.ext h1 h2)
    set S : ℝ := (p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2
    have hnum_le : (p.1.1 : ℝ) ^ 4 - (p.1.1 : ℝ) ^ 2 * (p.1.2 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 4 ≤
        S ^ 2 := by
      dsimp [S]; nlinarith [mul_nonneg (sq_nonneg (p.1.1 : ℝ)) (sq_nonneg (p.1.2 : ℝ))]
    have hrpow : S ^ 2 / S ^ (11 / 2 : ℝ) = 1 / S ^ (7 / 2 : ℝ) := by
      have hsplit : S ^ (11 / 2 : ℝ) = S ^ (2 : ℝ) * S ^ (7 / 2 : ℝ) := by
        rw [← Real.rpow_add hpos]; norm_num
      rw [hsplit, Real.rpow_two]
      field_simp [(sq_pos_of_pos hpos).ne', (Real.rpow_pos_of_pos hpos _).ne']
    exact (div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg hpos.le _)).trans_eq hrpow

/-- The exact analytical $O(N^{-7})$ periodic demagnetization coefficient `demagOctupoleAlpha` is
strictly positive. -/
theorem demagOctupoleAlpha_pos : 0 < demagOctupoleAlpha := by
  rw [demagOctupoleAlpha_def]
  refine mul_pos (by positivity) ?_
  let p₀ : {p : ℤ × ℤ // p ≠ 0} := ⟨(1, 0), by decide⟩
  refine summable_demagOctupoleSeriesTerm.tsum_pos (fun p ↦ ?_) p₀ ?_
  · rw [demagOctupoleSeriesTerm_def]
    refine div_nonneg ?_ (Real.rpow_nonneg (by positivity) _)
    nlinarith [sq_nonneg ((p.1.1 : ℝ) ^ 2 - (p.1.2 : ℝ) ^ 2),
      mul_nonneg (sq_nonneg (p.1.1 : ℝ)) (sq_nonneg (p.1.2 : ℝ))]
  · simp [demagOctupoleSeriesTerm_def, p₀]

/-- **Algebraic Reduction of the $|\bm\alpha| = 4$ Cube Multipole Operator on Harmonic Potentials**:
when $A + B + C = 0$ (representing $(\partial_x^2 + \partial_y^2 + \partial_z^2) f = 0$), applying
the cube's fourth-moment weights $\frac{1}{360}(A^2 + B^2 + C^2) + \frac{1}{144}(A B + B C + C A)$
to $(A + B)$ yields $-\frac{1}{720}(A^3 + 2 A^2 B + 2 A B^2 + B^3)$, and on the sixth-order planar
Coulomb jet at $(m, n, 0)$ with $720 m^6 - 1080 m^4 n^2 + 360 m^2 n^4 + \dots =
315 (m^2 + n^2)(m^4 - m^2 n^2 + n^4)$ produces the exact factor $-7 / (64\pi)$. -/
theorem degreeFourHarmonicCubeWeight_eq {A B C : ℝ} (hharm : A + B + C = 0) :
    ((1 / 360 : ℝ) * (A ^ 2 + B ^ 2 + C ^ 2) + (1 / 144 : ℝ) * (A * B + B * C + C * A)) *
        (A + B) =
      -(1 / 720 : ℝ) * (A ^ 3 + 2 * A ^ 2 * B + 2 * A * B ^ 2 + B ^ 3) := by
  have hC : C = -(A + B) := by linarith
  rw [hC]; ring

end Papers.arxiv_2509_26274


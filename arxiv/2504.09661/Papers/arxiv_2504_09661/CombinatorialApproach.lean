module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.LatticeIsing
public import Papers.arxiv_2504_09661.OnsagerIdentities
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

import PaperLib.Probability.ParabolicSPDE.RatioEstimator
import Papers.arxiv_2504_09661.KaufmanSpinorSpectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Combinatorial Approach: Kac–Ward, Potts–Ward, and Triangular-Lattice Ising Solutions

Formalization of Section 2 (`chapter:2`, lines 190–799) of "Ising 100: review of solutions"
(`arXiv:2504.09661v1`), covering Kaufman's $2 \times 2$ trace identity and hyperbolic–Chebyshev
conversion (`L199–314`), the square-lattice Kac–Ward turn weights, `(v)`/`(f)` cycle cancellation,
exact $4 \times 4$ and $4mn \times 4mn$ Kronecker determinants (`L317–580`), Potts–Ward's
four-determinant evaluation and Kaufman equivalence (`L581–640`), and Potts's $6 \times 6$ /
$6mn \times 6mn$ triangular-lattice determinant and thermodynamic limit (`L641–790`).

## Main declarations
- `kaufmanPairMat`, `kaufmanDiagS`, `kaufmanPairMat_eq_conj`, `trace_prod_kaufmanPairMat`,
  `trace_prod_kaufmanPairMat_eq_spinSum`, `onsagerCoshGamma`, `onsagerCoshGamma_eq_tanh`,
  `kaufman_chebyshev_prod`.
- `kwAlpha4`, `kwAlpha4Conj`, `SquareDir`, `kwCycleV_cancel`, `kwCycleF_cancel`,
  `kwSquareBlock`, `det_kwSquareBlock`, `shiftMat`, `kwSquareMatrix`, `det_kwSquareMatrix`.
- `pottsWardP`, `pottsWardP_pp`, `pottsWardP_pm`, `pottsWardP_mp`, `pottsWardP_mm`,
  `kaufmanPartition`, `kaufmanPartition_eq_pottsWard_signed`, `kaufmanPartition_eq_pottsWard`,
  `torusPartition_eq_pottsWard`.
- `kwAlpha6`, `kwAlpha6Conj`, `triBlockA1`–`triBlockA''m1`, `kwTriangularBlock`,
  `det_kwTriangularBlock`, `kwTriangularMatrix`, `det_kwTriangularMatrix`,
  `triangularIntegrandTanh`, `triangularIntegrandHyp`, `triangularIntegrandHyp_eq_tanh`,
  `tendsto_triangularFreeEnergy`, `tendsto_triangularFreeEnergy_det`.

## Formalization notes
Compiled-source discrepancies in Section 2 (swapped $x, y$ and signs at L517; all-plus
$\sqrt{P_1}$ sign in eq. 585 at high temperature $H' < H^*$; missing $y$ at `(2,4)`, missing
$\bar{\alpha}$ at `(6,3)`, and quadratic coefficients at L750–759) are repaired here and documented
with counterexamples in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_09661

open Real Complex ProbabilityTheory Filter
open scoped Matrix Kronecker Topology

/-! ### 1. Kaufman 2×2 Matrix Trick & Hyperbolic–Chebyshev Conversion -/

/-- Kaufman's $2 \times 2$ symmetric exponential matrix
$\begin{pmatrix} e^x & e^{-x} \\ e^{-x} & e^x \end{pmatrix}$ (Section 2.1, eqs. 218–228). -/
noncomputable def kaufmanPairMat (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp x, Real.exp (-x); Real.exp (-x), Real.exp x]

/-- Definitional formula for `kaufmanPairMat`. -/
theorem kaufmanPairMat_def (x : ℝ) :
    kaufmanPairMat x = !![Real.exp x, Real.exp (-x); Real.exp (-x), Real.exp x] := by rfl

/-- Similarity matrix $S = \begin{pmatrix} -1 & 1 \\ 1 & 1 \end{pmatrix}$ simultaneously
diagonalizing all `kaufmanPairMat x` (Section 2.1, eqs. 232–243). -/
def kaufmanDiagS : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), 1; 1, 1]

/-- Definitional formula for `kaufmanDiagS`. -/
theorem kaufmanDiagS_def : kaufmanDiagS = !![(-1 : ℝ), 1; 1, 1] := by rfl

/-- Explicit inverse $S^{-1} = \begin{pmatrix} -1/2 & 1/2 \\ 1/2 & 1/2 \end{pmatrix}$. -/
theorem kaufmanDiagS_inv : kaufmanDiagS⁻¹ = !![-(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kaufmanDiagS_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma kaufmanDiagS_inv_mul : kaufmanDiagS⁻¹ * kaufmanDiagS = 1 := by
  rw [kaufmanDiagS_inv, kaufmanDiagS_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Simultaneous diagonalization
$M(x) = S \mathrm{diag}(2\sinh x, 2\cosh x) S^{-1}$ (Section 2.1, eqs. 232–243). -/
theorem kaufmanPairMat_eq_conj (x : ℝ) :
    kaufmanPairMat x =
      kaufmanDiagS * Matrix.diagonal ![2 * Real.sinh x, 2 * Real.cosh x] * kaufmanDiagS⁻¹ := by
  rw [kaufmanDiagS_inv, kaufmanPairMat_def, kaufmanDiagS_def]
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Real.sinh_eq, Real.cosh_eq] <;> ring

private lemma prod_map_kaufmanPairMat (l : List ℝ) :
    (l.map kaufmanPairMat).prod =
      kaufmanDiagS *
        Matrix.diagonal ![(l.map fun x ↦ 2 * Real.sinh x).prod,
          (l.map fun x ↦ 2 * Real.cosh x).prod] * kaufmanDiagS⁻¹ := by
  induction l with
  | nil =>
    have h1 : Matrix.diagonal ![(1 : ℝ), 1] = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
    have hmul : kaufmanDiagS * kaufmanDiagS⁻¹ = 1 := by
      rw [kaufmanDiagS_inv, kaufmanDiagS_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    simp only [List.map_nil, List.prod_nil, h1, Matrix.mul_one, hmul]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih, kaufmanPairMat_eq_conj a, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kaufmanDiagS⁻¹, kaufmanDiagS_inv_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 2; ext i; fin_cases i <;> rfl

/-- Ordered matrix product $\prod_{r=0}^{n-1} M(x_r)$ of Kaufman $2 \times 2$ matrices. -/
noncomputable def kaufmanPairMatProd {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((List.finRange n).map fun r ↦ kaufmanPairMat (x r)).prod

/-- Definitional formula for `kaufmanPairMatProd`. -/
theorem kaufmanPairMatProd_def {n : ℕ} (x : Fin n → ℝ) :
    kaufmanPairMatProd x = ((List.finRange n).map fun r ↦ kaufmanPairMat (x r)).prod := by rfl

/-- Exact trace of a product of Kaufman $2 \times 2$ matrices over `Fin n` (Section 2.1, eq. 249):
$\mathrm{Tr}\!\left(\prod_{r} M(x_r)\right) = \prod_r (2\cosh x_r) + \prod_r (2\sinh x_r)$. -/
theorem trace_prod_kaufmanPairMat {n : ℕ} (x : Fin n → ℝ) :
    Matrix.trace (kaufmanPairMatProd x) =
      (∏ r : Fin n, 2 * Real.cosh (x r)) + (∏ r : Fin n, 2 * Real.sinh (x r)) := by
  have hmap : ((List.finRange n).map fun r ↦ kaufmanPairMat (x r)) =
      ((List.finRange n).map x).map kaufmanPairMat := by simp [List.map_map]
  rw [kaufmanPairMatProd_def, hmap, prod_map_kaufmanPairMat, Matrix.trace_mul_cycle,
    kaufmanDiagS_inv_mul, Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, List.map_map, Function.comp_def]
  have hprod : ∀ f : Fin n → ℝ, ((List.finRange n).map f).prod = ∏ r : Fin n, f r := fun f ↦ by
    rw [← List.prod_toFinset _ (List.nodup_finRange n)]; congr 1; ext r; simp
  rw [hprod, hprod, add_comm]

/-- Range-indexed trace of a product of Kaufman $2 \times 2$ matrices (Section 2.1, eq. 249). -/
theorem trace_prod_kaufmanPairMat_range (n : ℕ) (x : ℕ → ℝ) :
    Matrix.trace (((List.range n).map fun r ↦ kaufmanPairMat (x r)).prod) =
      (∏ r ∈ Finset.range n, 2 * Real.cosh (x r)) +
        (∏ r ∈ Finset.range n, 2 * Real.sinh (x r)) := by
  have hlist : ((List.range n).map fun r ↦ kaufmanPairMat (x r)) =
      ((List.finRange n).map fun r ↦ kaufmanPairMat (x r.val)) :=
    List.ext_getElem (by simp) fun i h₁ _ ↦ by simp
  rw [hlist, ← kaufmanPairMatProd_def, trace_prod_kaufmanPairMat,
    Fin.prod_univ_eq_prod_range (fun r ↦ 2 * Real.cosh (x r)),
    Fin.prod_univ_eq_prod_range (fun r ↦ 2 * Real.sinh (x r))]

/-- Spin-sum representation of Kaufman's $2 \times 2$ matrix trace (Section 2.1, eqs. 212–256):
$\mathrm{Tr}\!\left(\prod_r M(x_r)\right) =
  2 \sum_{\sigma \text{ even } \#\{\sigma_r = -1\}} \exp\!\left(\sum_r \sigma_r x_r\right)$. -/
theorem trace_prod_kaufmanPairMat_eq_spinSum {n : ℕ} (x : Fin n → ℝ) :
    Matrix.trace (kaufmanPairMatProd x) =
      2 * ∑ σ : Fin n → Bool,
        if Even (Finset.univ.filter fun r : Fin n ↦ σ r = false).card then
          Real.exp (∑ r : Fin n, isingSpin (σ r) * x r)
        else 0 := by
  rw [trace_prod_kaufmanPairMat]
  have hcosh : ∏ r : Fin n, 2 * Real.cosh (x r) =
      ∑ σ : Fin n → Bool, Real.exp (∑ r : Fin n, isingSpin (σ r) * x r) := by
    simp_rw [show ∀ r : Fin n, 2 * Real.cosh (x r) = ∑ b : Bool, Real.exp (isingSpin b * x r) from
      fun r ↦ by rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, Real.cosh_eq]; ring_nf,
      Fintype.prod_sum, Real.exp_sum]
  have hsinh : ∏ r : Fin n, 2 * Real.sinh (x r) =
      ∑ σ : Fin n → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun r : Fin n ↦ σ r = false).card *
        Real.exp (∑ r : Fin n, isingSpin (σ r) * x r) := by
    simp_rw [show ∀ r : Fin n, 2 * Real.sinh (x r) =
        ∑ b : Bool, isingSpin b * Real.exp (isingSpin b * x r) from
      fun r ↦ by rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, Real.sinh_eq]; ring_nf,
      Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.prod_mul_distrib, Real.exp_sum]; congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin n ↦ σ r = false),
      Finset.prod_eq_one (s := Finset.univ.filter fun r : Fin n ↦ ¬ σ r = false) (fun r hr ↦ by
        rw [Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hr).2, isingSpin_true]),
      mul_one, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2, isingSpin_false]
  rw [hcosh, hsinh, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases he : Even (Finset.univ.filter fun r : Fin n ↦ σ r = false).card
  · rw [he.neg_one_pow, ite_eq_left he]; ring
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, ite_eq_right he]; ring

/-- Onsager's hyperbolic law-of-cosines quantity
$\cosh \gamma(\theta) = \cosh(2H^*)\cosh(2H') - \sinh(2H^*)\sinh(2H')\cos\theta$
(Section 2.1, eq. 260, with $\sin 2H'$ repaired to $\sinh 2H'$ as used in eq. 284). -/
noncomputable def onsagerCoshGamma (H H' θ : ℝ) : ℝ :=
  Real.cosh (2 * dualCoupling H) * Real.cosh (2 * H') -
    Real.sinh (2 * dualCoupling H) * Real.sinh (2 * H') * Real.cos θ

/-- Definitional formula for `onsagerCoshGamma`. -/
theorem onsagerCoshGamma_def (H H' θ : ℝ) :
    onsagerCoshGamma H H' θ =
      Real.cosh (2 * dualCoupling H) * Real.cosh (2 * H') -
        Real.sinh (2 * dualCoupling H) * Real.sinh (2 * H') * Real.cos θ := by rfl

/-- For $H > 0$, $\cosh\gamma(\theta) \ge 1$ for all $H', \theta \in \mathbb{R}$, guaranteeing
real non-negative solutions $\gamma \ge 0$ to $\cosh \gamma = \mathrm{onsagerCoshGamma}\, H\, H'\,
\theta$. -/
theorem one_le_onsagerCoshGamma {H : ℝ} (hH : 0 < H) (H' θ : ℝ) :
    1 ≤ onsagerCoshGamma H H' θ := by
  rw [onsagerCoshGamma_def]
  have hsH : 0 < Real.sinh (2 * dualCoupling H) :=
    Real.sinh_pos_iff.mpr (by linarith [dualCoupling_pos hH])
  have h1 : Real.sinh (2 * H') * Real.cos θ ≤ |Real.sinh (2 * H')| := (le_abs_self _).trans <| by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
  have h2 : Real.sinh (2 * dualCoupling H) * Real.sinh (2 * H') * Real.cos θ ≤
      Real.sinh (2 * dualCoupling H) * |Real.sinh (2 * H')| := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hsH.le
  have hsq : (Real.sinh (2 * dualCoupling H) * |Real.sinh (2 * H')| + 1) ^ 2 ≤
      (Real.cosh (2 * dualCoupling H) * Real.cosh (2 * H')) ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (2 * dualCoupling H), Real.cosh_sq_sub_sinh_sq (2 * H'),
      sq_nonneg (Real.sinh (2 * dualCoupling H) - |Real.sinh (2 * H')|),
      sq_abs (Real.sinh (2 * H'))]
  have hle : Real.sinh (2 * dualCoupling H) * |Real.sinh (2 * H')| + 1 ≤
      Real.cosh (2 * dualCoupling H) * Real.cosh (2 * H') := by
    nlinarith [mul_pos (Real.cosh_pos (2 * dualCoupling H)) (Real.cosh_pos (2 * H')),
      mul_nonneg hsH.le (abs_nonneg (Real.sinh (2 * H')))]
  linarith

/-- Exact $\tanh$-parametrization of `onsagerCoshGamma` (Section 2.1, eq. 284): for $H > 0$,
$\cosh \gamma(\theta) = \frac{(1+x^2)(1+y^2) - 2y(1-x^2)\cos\theta}{2x(1-y^2)}$
($x = \tanh H, y = \tanh H'$). -/
theorem onsagerCoshGamma_eq_tanh {H : ℝ} (hH : 0 < H) (H' θ : ℝ) :
    onsagerCoshGamma H H' θ =
      ((1 + Real.tanh H ^ 2) * (1 + Real.tanh H' ^ 2) -
        2 * Real.tanh H' * (1 - Real.tanh H ^ 2) * Real.cos θ) /
      (2 * Real.tanh H * (1 - Real.tanh H' ^ 2)) := by
  rw [onsagerCoshGamma_def, cosh_two_mul_dualCoupling_eq hH, sinh_two_mul_dualCoupling_eq hH,
    cosh_two_eq_tanh H', sinh_two_eq_tanh H']
  have hx : Real.tanh H ≠ 0 := (tanh_pos_of_pos hH).ne'
  have hy : 1 - Real.tanh H' ^ 2 ≠ 0 := by have := abs_lt.mp (abs_tanh_lt_one H'); nlinarith
  field_simp [hx, hy]

/-- Direct hyperbolic bridge
$\sinh(2H)(\cosh \gamma(\theta) - \cos \varphi) = \mathrm{onsagerIntegrandHyp}(H, H', \varphi,
\theta)$ for $H > 0$. -/
theorem sinh_two_mul_onsagerCoshGamma_sub_cos {H : ℝ} (hH : 0 < H) (H' θ φ : ℝ) :
    Real.sinh (2 * H) * (onsagerCoshGamma H H' θ - Real.cos φ) =
      onsagerIntegrandHyp H H' φ θ := by
  rw [onsagerCoshGamma_def, onsagerIntegrandHyp_def]
  have hsc : Real.sinh (2 * H) * Real.cosh (2 * dualCoupling H) = Real.cosh (2 * H) := by
    rw [sinh_two_eq_tanh H, cosh_two_mul_dualCoupling_eq hH, cosh_two_eq_tanh H]
    have hx : Real.tanh H ≠ 0 := (tanh_pos_of_pos hH).ne'
    have h1x : 1 - Real.tanh H ^ 2 ≠ 0 := by have := abs_lt.mp (abs_tanh_lt_one H); nlinarith
    field_simp [hx, h1x]
  linear_combination
    Real.cosh (2 * H') * hsc - Real.sinh (2 * H') * Real.cos θ * sinh_two_mul_dualCoupling hH

/-- Hyperbolic–Chebyshev double-product conversion (Section 2.1, eqs. 298–307): for $H > 0$,
$l \ge 1$, and $\cosh \gamma_r = \mathrm{onsagerCoshGamma}(H, H', 2\pi r / n)$,
$$(2\sinh 2H)^{ln} \prod_{r=0}^{n-1} (2\cosh(l \gamma_r)) =
  (2\cosh H \cosh H')^{2ln} \prod_{r=0}^{n-1} \prod_{s=0}^{l-1}
    \mathrm{onsagerIntegrandTanh}\!\left(\tanh H, \tanh H',
      \frac{(2s+1)\pi}{2l}, \frac{2\pi r}{n}\right).$$ -/
theorem kaufman_chebyshev_prod {H : ℝ} (hH : 0 < H) (H' : ℝ) {l n : ℕ} (hl : 1 ≤ l)
    (γ : ℕ → ℝ) (hγ : ∀ r < n, Real.cosh (γ r) = onsagerCoshGamma H H' (2 * Real.pi * r / n)) :
    (2 * Real.sinh (2 * H)) ^ (l * n) * ∏ r ∈ Finset.range n, (2 * Real.cosh (l * γ r)) =
      (2 * Real.cosh H * Real.cosh H') ^ (2 * l * n) *
        ∏ r ∈ Finset.range n, ∏ s ∈ Finset.range l,
          onsagerIntegrandTanh (Real.tanh H) (Real.tanh H')
            ((2 * s + 1) * Real.pi / (2 * l)) (2 * Real.pi * r / n) := by
  rw [show (2 * Real.sinh (2 * H)) ^ (l * n) =
        ∏ _r ∈ Finset.range n, (2 * Real.sinh (2 * H)) ^ l by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul], ← Finset.prod_mul_distrib,
    show (2 * Real.cosh H * Real.cosh H') ^ (2 * l * n) =
        ∏ _r ∈ Finset.range n, ∏ _s ∈ Finset.range l, (2 * Real.cosh H * Real.cosh H') ^ 2 by
      simp only [Finset.prod_const, Finset.card_range, ← pow_mul], ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [cosh_mul_eq_prod l hl (γ r), hγ r (Finset.mem_range.mp hr), ← Finset.prod_mul_distrib]
  have hfac : (2 * Real.sinh (2 * H)) ^ l * (2 * (2 : ℝ) ^ (l - 1)) =
      ∏ _s ∈ Finset.range l, (4 * Real.sinh (2 * H)) := by
    rw [← pow_succ', Nat.sub_add_cancel hl, Finset.prod_const, Finset.card_range, ← mul_pow]
    congr 1; ring
  rw [← mul_assoc, ← mul_assoc, mul_assoc ((2 * Real.sinh (2 * H)) ^ l), hfac,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [mul_assoc, sinh_two_mul_onsagerCoshGamma_sub_cos hH, ← onsagerIntegrandHyp_eq_tanh]; ring

/-! ### 2. Square-Lattice 4×4 Kac–Ward Matrix, Turn Angles & Exact Determinant -/

/-- Square-lattice Kac–Ward counter-clockwise turn factor $\alpha = e^{i\pi/4}$ (eq. 363). -/
noncomputable def kwAlpha4 : ℂ := Complex.exp (Real.pi * Complex.I / 4)

/-- Square-lattice Kac–Ward clockwise turn factor $\bar{\alpha} = e^{-i\pi/4}$ (eq. 363). -/
noncomputable def kwAlpha4Conj : ℂ := Complex.exp (-(Real.pi * Complex.I / 4))

/-- Definitional formula for `kwAlpha4`. -/
theorem kwAlpha4_def : kwAlpha4 = Complex.exp (Real.pi * Complex.I / 4) := by rfl

/-- Definitional formula for `kwAlpha4Conj`. -/
theorem kwAlpha4Conj_def : kwAlpha4Conj = Complex.exp (-(Real.pi * Complex.I / 4)) := by rfl

/-- $\alpha \bar{\alpha} = 1$ for the square-lattice Kac–Ward turn factor. -/
theorem kwAlpha4_mul_conj : kwAlpha4 * kwAlpha4Conj = 1 := by
  rw [kwAlpha4_def, kwAlpha4Conj_def, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- $\alpha^2 = i$ for the square-lattice Kac–Ward turn factor. -/
theorem kwAlpha4_sq : kwAlpha4 ^ 2 = Complex.I := by
  rw [kwAlpha4_def, ← Complex.exp_nat_mul,
    show (2 : ℕ) * (Real.pi * Complex.I / 4) = Real.pi / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

/-- $\bar{\alpha}^2 = -i$ for the square-lattice Kac–Ward turn factor. -/
theorem kwAlpha4Conj_sq : kwAlpha4Conj ^ 2 = -Complex.I := by
  rw [kwAlpha4Conj_def, ← Complex.exp_nat_mul,
    show (2 : ℕ) * -(Real.pi * Complex.I / 4) = -(Real.pi / 2 * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

/-- $\alpha^4 = -1$ (full $2\pi$ counter-clockwise turn gives phase $-1$). -/
theorem kwAlpha4_pow_four : kwAlpha4 ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, kwAlpha4_sq, Complex.I_sq]

/-- $\bar{\alpha}^4 = -1$ (full $-2\pi$ clockwise turn gives phase $-1$). -/
theorem kwAlpha4Conj_pow_four : kwAlpha4Conj ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, kwAlpha4Conj_sq, neg_sq, Complex.I_sq]

/-- The four directed bond orientations on the square lattice: Right, Left, Down, Up. -/
inductive SquareDir
  | R | L | D | U
  deriving DecidableEq

/-- Kac–Ward turn-angle weight for transitioning from incoming bond direction `d₁` to outgoing
direction `d₂`: $1$ straight, $\alpha$ for $+\pi/2$ CCW, $\bar{\alpha}$ for $-\pi/2$ CW, and $0$
for immediate reversal (Section 2.3, L361–366). -/
noncomputable def kwTurnFactor4 : SquareDir → SquareDir → ℂ
  | .R, .R | .L, .L | .D, .D | .U, .U => 1
  | .R, .U | .U, .L | .L, .D | .D, .R => kwAlpha4
  | .R, .D | .D, .L | .L, .U | .U, .R => kwAlpha4Conj
  | .R, .L | .L, .R | .D, .U | .U, .D => 0

/-- Single-step Kac–Ward bond weight multiplying the incoming bond fugacity ($x$ for horizontal,
$y$ for vertical) by `kwTurnFactor4`. -/
noncomputable def kwStepWeight4 (x y : ℂ) (d₁ d₂ : SquareDir) : ℂ :=
  kwTurnFactor4 d₁ d₂ * match d₁ with | .R | .L => x | .D | .U => y

/-- Cyclic Kac–Ward weight of a closed directed walk given by its sequence of bond directions. -/
noncomputable def kwCycleWeight4 (x y : ℂ) : List SquareDir → ℂ
  | [] => 1
  | d :: ds => (List.zipWith (kwStepWeight4 x y) (d :: ds) (ds ++ [d])).prod

/-- First 8-bond `(v)` cycle ($\Omega = 0$, Fig. `inappropriate1`, L389). -/
def kwCycleV₁ : List SquareDir := [.R, .D, .D, .R, .U, .L, .L, .U]

/-- Second 8-bond `(v)` cycle ($\Omega = -2\pi$, Fig. `inappropriate11`, L398). -/
def kwCycleV₂ : List SquareDir := [.R, .D, .R, .D, .L, .U, .L, .U]

/-- First 10-bond `(f)` cycle ($\Omega = -2\pi$, Fig. `inappropriate2`, L409). -/
def kwCycleF₁ : List SquareDir := [.R, .D, .L, .D, .R, .D, .L, .U, .U, .U]

/-- Second 10-bond `(f)` cycle ($\Omega = 0$, Fig. `inappropriate22`, L419). -/
def kwCycleF₂ : List SquareDir := [.R, .D, .L, .D, .D, .R, .U, .L, .U, .U]

/-- Exact Kac–Ward weight of the crossing `(v)` cycle `kwCycleV₁`: $+x^4 y^4$ ($\Omega = 0$). -/
theorem kwCycleV₁_weight (x y : ℂ) : kwCycleWeight4 x y kwCycleV₁ = x ^ 4 * y ^ 4 := by
  simp only [kwCycleWeight4, kwCycleV₁, List.zipWith, List.cons_append, List.nil_append,
    List.prod_cons, List.prod_nil, kwStepWeight4, kwTurnFactor4]
  linear_combination (x ^ 4 * y ^ 4 * ((kwAlpha4 * kwAlpha4Conj) ^ 2 +
    kwAlpha4 * kwAlpha4Conj + 1)) * kwAlpha4_mul_conj

/-- Exact Kac–Ward weight of the kissing `(v)` cycle `kwCycleV₂`: $-x^4 y^4$ ($\Omega = -2\pi$). -/
theorem kwCycleV₂_weight (x y : ℂ) : kwCycleWeight4 x y kwCycleV₂ = -(x ^ 4 * y ^ 4) := by
  simp only [kwCycleWeight4, kwCycleV₂, List.zipWith, List.cons_append, List.nil_append,
    List.prod_cons, List.prod_nil, kwStepWeight4, kwTurnFactor4]
  linear_combination (x ^ 4 * y ^ 4 * kwAlpha4Conj ^ 4 * (kwAlpha4 * kwAlpha4Conj + 1)) *
    kwAlpha4_mul_conj + (x ^ 4 * y ^ 4) * kwAlpha4Conj_pow_four

/-- Exact turn-angle cancellation of the `(v)` self-intersecting cycle pair (L389–407). -/
theorem kwCycleV_cancel (x y : ℂ) :
    kwCycleWeight4 x y kwCycleV₁ + kwCycleWeight4 x y kwCycleV₂ = 0 := by
  rw [kwCycleV₁_weight, kwCycleV₂_weight, add_neg_cancel]

/-- Exact Kac–Ward weight of the first `(f)` cycle `kwCycleF₁`: $-x^4 y^6$ ($\Omega = -2\pi$). -/
theorem kwCycleF₁_weight (x y : ℂ) : kwCycleWeight4 x y kwCycleF₁ = -(x ^ 4 * y ^ 6) := by
  simp only [kwCycleWeight4, kwCycleF₁, List.zipWith, List.cons_append, List.nil_append,
    List.prod_cons, List.prod_nil, kwStepWeight4, kwTurnFactor4]
  linear_combination (x ^ 4 * y ^ 6 * kwAlpha4Conj ^ 4 * (kwAlpha4 * kwAlpha4Conj + 1)) *
    kwAlpha4_mul_conj + (x ^ 4 * y ^ 6) * kwAlpha4Conj_pow_four

/-- Exact Kac–Ward weight of the second `(f)` cycle `kwCycleF₂`: $+x^4 y^6$ ($\Omega = 0$). -/
theorem kwCycleF₂_weight (x y : ℂ) : kwCycleWeight4 x y kwCycleF₂ = x ^ 4 * y ^ 6 := by
  simp only [kwCycleWeight4, kwCycleF₂, List.zipWith, List.cons_append, List.nil_append,
    List.prod_cons, List.prod_nil, kwStepWeight4, kwTurnFactor4]
  linear_combination (x ^ 4 * y ^ 6 * ((kwAlpha4 * kwAlpha4Conj) ^ 3 +
    (kwAlpha4 * kwAlpha4Conj) ^ 2 + kwAlpha4 * kwAlpha4Conj + 1)) * kwAlpha4_mul_conj

/-- Exact turn-angle cancellation of the `(f)` self-intersecting cycle pair (L408–426). -/
theorem kwCycleF_cancel (x y : ℂ) :
    kwCycleWeight4 x y kwCycleF₁ + kwCycleWeight4 x y kwCycleF₂ = 0 := by
  rw [kwCycleF₁_weight, kwCycleF₂_weight, neg_add_cancel]

/-- The $4 \times 4$ Fourier-space Kac–Ward block matrix for the square lattice (eqs. 512–515). -/
noncomputable def kwSquareBlock (x y χ ζ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 + x * χ⁻¹,            0,                    kwAlpha4 * y * ζ⁻¹,     kwAlpha4Conj * y * ζ;
     0,                      1 + x * χ,            kwAlpha4Conj * y * ζ⁻¹, kwAlpha4 * y * ζ;
     kwAlpha4Conj * x * χ⁻¹, kwAlpha4 * x * χ,     1 + y * ζ⁻¹,            0;
     kwAlpha4 * x * χ⁻¹,     kwAlpha4Conj * x * χ, 0,                      1 + y * ζ]

/-- Definitional formula for `kwSquareBlock`. -/
theorem kwSquareBlock_def (x y χ ζ : ℂ) :
    kwSquareBlock x y χ ζ =
      !![1 + x * χ⁻¹,            0,                    kwAlpha4 * y * ζ⁻¹,     kwAlpha4Conj * y * ζ;
         0,                      1 + x * χ,            kwAlpha4Conj * y * ζ⁻¹, kwAlpha4 * y * ζ;
         kwAlpha4Conj * x * χ⁻¹, kwAlpha4 * x * χ,     1 + y * ζ⁻¹,            0;
         kwAlpha4 * x * χ⁻¹,     kwAlpha4Conj * x * χ, 0,                      1 + y * ζ] := by rfl

/-- Exact $4 \times 4$ Kac–Ward determinant identity (Section 2.4, eqs. 512–517, with the printed
swapped $x, y$ and signs at L517 corrected): for $\chi \ne 0$ and $\zeta \ne 0$,
$\det K_4(x, y, \chi, \zeta) =
  (1+x^2)(1+y^2) + x(1-y^2)(\chi + \chi^{-1}) + y(1-x^2)(\zeta + \zeta^{-1})$. -/
theorem det_kwSquareBlock (x y : ℂ) {χ ζ : ℂ} (hχ : χ ≠ 0) (hζ : ζ ≠ 0) :
    (kwSquareBlock x y χ ζ).det =
      (1 + x ^ 2) * (1 + y ^ 2) + x * (1 - y ^ 2) * (χ + χ⁻¹) + y * (1 - x ^ 2) * (ζ + ζ⁻¹) := by
  have hαc : kwAlpha4Conj = -Complex.I * kwAlpha4 := by
    linear_combination kwAlpha4Conj * Complex.I_sq + Complex.I * kwAlpha4Conj * kwAlpha4_sq -
      Complex.I * kwAlpha4 * kwAlpha4_mul_conj
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  rw [kwSquareBlock_def, Matrix.det_fin_four]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hαc]
  field_simp [hχ, hζ]; ring_nf
  simp only [kwAlpha4_sq, kwAlpha4_pow_four, Complex.I_sq, hI4]; ring_nf
  simp only [Complex.I_sq]; ring

/-- At negated couplings $(-x, -y)$ and unit-circle phases $\chi = e^{i\theta_1},
\zeta = e^{i\theta_2}$, the $4 \times 4$ Kac–Ward determinant equals `onsagerIntegrandTanh`. -/
theorem det_kwSquareBlock_neg_exp (x y θ₁ θ₂ : ℝ) :
    (kwSquareBlock (-x) (-y) (Complex.exp (θ₁ * Complex.I))
      (Complex.exp (θ₂ * Complex.I))).det =
      (onsagerIntegrandTanh x y θ₁ θ₂ : ℂ) := by
  rw [det_kwSquareBlock _ _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _),
    onsagerIntegrandTanh_def]
  have hcos : ∀ θ : ℝ,
      Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹ = 2 * (Real.cos θ : ℂ) := by
    intro θ; rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos, neg_mul]; ring
  rw [hcos θ₁, hcos θ₂]; push_cast; ring

/-- The $k \times k$ cyclic/anti-cyclic shift matrix ($R_k$ for $s = 1$ at L558, $T_k$ for
$s = -1$ at L604). -/
def shiftMat (k : ℕ) (s : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦
    if i.val + 1 = j.val then 1 else if i.val + 1 = k ∧ j.val = 0 then s else 0

/-- Entry formula for `shiftMat`. -/
@[simp, grind =]
theorem shiftMat_apply (k : ℕ) (s : ℂ) (i j : Fin k) :
    shiftMat k s i j =
      if i.val + 1 = j.val then 1 else if i.val + 1 = k ∧ j.val = 0 then s else 0 := by rfl

/-- Fourier angle for boundary sector $s \in \{1, -1\}$: $\frac{2\pi r}{k}$ for periodic ($s = 1$)
and $\frac{(2r+1)\pi}{k}$ for anti-periodic ($s = -1$). -/
noncomputable def sectorAngle (k : ℕ) (s : ℂ) (r : ℕ) : ℝ :=
  if s = 1 then 2 * Real.pi * r / k else (2 * r + 1) * Real.pi / k

/-- Definitional formula for `sectorAngle`. -/
theorem sectorAngle_def (k : ℕ) (s : ℂ) (r : ℕ) :
    sectorAngle k s r = if s = 1 then 2 * Real.pi * r / k else (2 * r + 1) * Real.pi / k := by rfl

/-- Unit-circle $k$-th root of $s \in \{1, -1\}$ corresponding to `sectorAngle k s r`. -/
noncomputable def sectorRoot (k : ℕ) (s : ℂ) (r : ℕ) : ℂ :=
  Complex.exp ((sectorAngle k s r : ℂ) * Complex.I)

/-- Definitional formula for `sectorRoot`. -/
theorem sectorRoot_def (k : ℕ) (s : ℂ) (r : ℕ) :
    sectorRoot k s r = Complex.exp ((sectorAngle k s r : ℂ) * Complex.I) := by rfl

private lemma sectorRoot_ne_zero (k : ℕ) (s : ℂ) (r : ℕ) : sectorRoot k s r ≠ 0 :=
  Complex.exp_ne_zero _

private lemma star_sectorRoot (k : ℕ) (s : ℂ) (r : ℕ) :
    star (sectorRoot k s r) = (sectorRoot k s r)⁻¹ := by
  rw [sectorRoot_def, ← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [Complex.conj_ofReal]

private lemma sectorRoot_pow {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : s = 1 ∨ s = -1) (r : ℕ) :
    sectorRoot k s r ^ k = s := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sectorRoot_def, ← Complex.exp_nat_mul, sectorAngle_def]
  rcases hs with rfl | rfl
  · rw [ite_eq_left rfl, show (k : ℂ) * (((2 * Real.pi * r / k : ℝ) : ℂ) * Complex.I) =
        (r : ℕ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hkC],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  · rw [ite_eq_right (by norm_num : (-1 : ℂ) ≠ 1),
      show (k : ℂ) * ((((2 * r + 1) * Real.pi / k : ℝ) : ℂ) * Complex.I) =
        (r : ℕ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; field_simp [hkC],
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
      Complex.exp_pi_mul_I]

private noncomputable def dftMat (k : ℕ) (s : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i r ↦ sectorRoot k s r.val ^ i.val

private lemma dftMat_inv_mul_self {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ((k : ℂ)⁻¹ • (dftMat k s)ᴴ) * dftMat k s = 1 := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (dftMat k s)ᴴ * dftMat k s = (k : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftMat, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp_rw [show ∀ i : Fin k,
        star (sectorRoot k s r₁.val ^ i.val) * sectorRoot k s r₂.val ^ i.val =
          ((sectorRoot k s r₁.val)⁻¹ * sectorRoot k s r₂.val) ^ i.val from
      fun i ↦ by rw [star_pow, star_sectorRoot, mul_pow], Fin.sum_univ_eq_sum_range]
    by_cases heq : r₁ = r₂
    · subst heq; rw [inv_mul_cancel₀ (sectorRoot_ne_zero k s r₁.val)]; simp
    · rw [ite_eq_right heq]
      set z : ℂ := (sectorRoot k s r₁.val)⁻¹ * sectorRoot k s r₂.val
      have hzk : z ^ k = 1 := by
        rw [mul_pow, inv_pow, sectorRoot_pow hk hs, sectorRoot_pow hk hs]
        rcases hs with rfl | rfl <;> norm_num
      have hz1 : z ≠ 1 := fun h1 ↦ by
        have heq_root : sectorRoot k s r₁.val = sectorRoot k s r₂.val := by
          simpa [z, mul_assoc, mul_inv_cancel_left₀ (sectorRoot_ne_zero k s r₁.val)] using
            (congrArg (sectorRoot k s r₁.val * ·) h1).symm
        have hsplit : ∀ r : ℕ, sectorRoot k s r =
            (if s = 1 then 1 else Complex.exp (Real.pi * Complex.I / k)) *
              Complex.exp (2 * Real.pi * Complex.I / k) ^ r := fun r ↦ by
          rw [sectorRoot_def, sectorAngle_def, ← Complex.exp_nat_mul]
          split_ifs
          · rw [one_mul]; congr 1; push_cast; ring
          · rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hkC]; ring
        rw [hsplit r₁.val, hsplit r₂.val] at heq_root
        have hphase : (if s = 1 then (1 : ℂ) else Complex.exp (Real.pi * Complex.I / k)) ≠ 0 := by
          split_ifs <;> [exact one_ne_zero; exact Complex.exp_ne_zero _]
        exact heq (Fin.ext ((Complex.isPrimitiveRoot_exp k (by omega)).injOn_pow
          (Finset.mem_range.mpr r₁.isLt) (Finset.mem_range.mpr r₂.isLt)
          (mul_left_cancel₀ hphase heq_root)))
      exact (mul_eq_zero.mp (by rw [mul_comm, geom_sum_mul, hzk, sub_self] :
        (z - 1) * ∑ i ∈ Finset.range k, z ^ i = 0)).resolve_left (sub_ne_zero.mpr hz1)
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ hkC, one_smul]

private lemma dftMat_inv_mul_shiftMat {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ((k : ℂ)⁻¹ • (dftMat k s)ᴴ) * shiftMat k s * dftMat k s =
      Matrix.diagonal (fun r : Fin k ↦ sectorRoot k s r.val) := by
  have hmul : shiftMat k s * dftMat k s =
      dftMat k s * Matrix.diagonal (fun r : Fin k ↦ sectorRoot k s r.val) := by
    ext i r; rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, dftMat, Matrix.of_apply, shiftMat_apply]
    by_cases hlt : i.val + 1 < k
    · refine (Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin k) (fun j _ hj ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [pow_succ])
      have h1 : i.val + 1 ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
      simp [h1, show i.val + 1 ≠ k by omega]
    · have hi : i.val + 1 = k := by omega
      have hk0 : k ≠ 0 := by omega
      refine (Finset.sum_eq_single (⟨0, by omega⟩ : Fin k) (fun j _ hj ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      · have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [show i.val + 1 ≠ j.val by omega, hj0]
      · simp only [hi, hk0, ↓reduceIte, and_self, pow_zero, mul_one]
        rw [← pow_succ, hi, sectorRoot_pow hk hs]
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, dftMat_inv_mul_self hk hs, Matrix.one_mul]

private lemma dftMat_inv_mul_shiftMat_transpose {k : ℕ} (hk : 1 ≤ k) {s : ℂ}
    (hs : s = 1 ∨ s = -1) :
    ((k : ℂ)⁻¹ • (dftMat k s)ᴴ) * (shiftMat k s)ᵀ * dftMat k s =
      Matrix.diagonal (fun r : Fin k ↦ (sectorRoot k s r.val)⁻¹) := by
  have hsh : (shiftMat k s)ᴴ = (shiftMat k s)ᵀ := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, shiftMat_apply]
    rcases hs with rfl | rfl <;> split_ifs <;> simp
  have hct := congrArg Matrix.conjTranspose (dftMat_inv_mul_shiftMat hk hs)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, hsh, star_inv₀,
    Complex.star_def, Complex.conj_natCast, Matrix.smul_mul, Matrix.mul_assoc] at hct
  rw [← Matrix.smul_mul, ← Matrix.mul_assoc] at hct
  rw [hct]; congr 1; ext r; exact star_sectorRoot k s r.val

private lemma det_kron_shift_blockDiag {n m d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (M : Matrix ((Fin n × Fin m) × Fin d) ((Fin n × Fin m) × Fin d) ℂ)
    (B : ℂ → ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hconj :
      ((((n : ℂ)⁻¹ • (dftMat n s₁)ᴴ) ⊗ₖ ((m : ℂ)⁻¹ • (dftMat m s₂)ᴴ)) ⊗ₖ
          (1 : Matrix (Fin d) (Fin d) ℂ)) * M *
        ((dftMat n s₁ ⊗ₖ dftMat m s₂) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
        (Matrix.blockDiagonal fun p : Fin n × Fin m ↦
          B (sectorRoot n s₁ p.1.val) (sectorRoot m s₂ p.2.val))) :
    M.det = ∏ r ∈ Finset.range n, ∏ s ∈ Finset.range m,
      (B (sectorRoot n s₁ r) (sectorRoot m s₂ s)).det := by
  set U := (dftMat n s₁ ⊗ₖ dftMat m s₂) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
  set Uinv := (((n : ℂ)⁻¹ • (dftMat n s₁)ᴴ) ⊗ₖ ((m : ℂ)⁻¹ • (dftMat m s₂)ᴴ)) ⊗ₖ
    (1 : Matrix (Fin d) (Fin d) ℂ)
  have hdetU : Uinv.det * U.det = 1 := by
    rw [← Matrix.det_mul, show Uinv * U = 1 by
      simp only [Uinv, U, ← Matrix.mul_kronecker_mul, dftMat_inv_mul_self hn hs₁,
        dftMat_inv_mul_self hm hs₂, Matrix.one_mul, Matrix.one_kronecker_one], Matrix.det_one]
  rw [show M.det = (Uinv * M * U).det by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul],
    hconj, Matrix.det_reindex_self, Matrix.det_blockDiagonal, Fintype.prod_prod_type]
  dsimp only
  rw [Fin.prod_univ_eq_prod_range (fun r ↦ ∏ s : Fin m, (B (sectorRoot n s₁ r)
    (sectorRoot m s₂ s.val)).det) n]
  exact Finset.prod_congr rfl fun r _ ↦
    Fin.prod_univ_eq_prod_range (fun s ↦ (B (sectorRoot n s₁ r) (sectorRoot m s₂ s)).det) m

private lemma kron_conj_triple {n m d : ℕ}
    (Fn Finv : Matrix (Fin n) (Fin n) ℂ) (Fm Fminv : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (C : Matrix (Fin d) (Fin d) ℂ) :
    ((Finv ⊗ₖ Fminv) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * ((A ⊗ₖ B) ⊗ₖ C) *
        ((Fn ⊗ₖ Fm) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ((Finv * A * Fn) ⊗ₖ (Fminv * B * Fm)) ⊗ₖ C := by
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private lemma kron_dft_inv_mul {n m d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    ((((n : ℂ)⁻¹ • (dftMat n s₁)ᴴ) ⊗ₖ ((m : ℂ)⁻¹ • (dftMat m s₂)ᴴ)) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ)) *
      ((dftMat n s₁ ⊗ₖ dftMat m s₂) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  simp only [← Matrix.mul_kronecker_mul, dftMat_inv_mul_self hn hs₁,
    dftMat_inv_mul_self hm hs₂, Matrix.one_mul]

/-- Direction block $A'(1)$ for rightward bonds in the square-lattice Kac–Ward matrix (L550). -/
noncomputable def kwBlockR : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 0, 0, 0; kwAlpha4Conj, 0, 0, 0; kwAlpha4, 0, 0, 0]

/-- Direction block $A'(-1)$ for leftward bonds in the square-lattice Kac–Ward matrix (L525). -/
noncomputable def kwBlockL : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 1, 0, 0; 0, kwAlpha4, 0, 0; 0, kwAlpha4Conj, 0, 0]

/-- Direction block $A(1)$ for downward bonds in the square-lattice Kac–Ward matrix (L541). -/
noncomputable def kwBlockD : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, kwAlpha4, 0; 0, 0, kwAlpha4Conj, 0; 0, 0, 1, 0; 0, 0, 0, 0]

/-- Direction block for upward bonds in the square-lattice Kac–Ward matrix (L512–515). -/
noncomputable def kwBlockU : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, kwAlpha4Conj; 0, 0, 0, kwAlpha4; 0, 0, 0, 0; 0, 0, 0, 1]

/-- The full $4mn \times 4mn$ Kronecker-product Kac–Ward matrix $M$ on an $n \times m$ torus with
vertical boundary sign $s_1 \in \{1, -1\}$ (on `Fin n`, coupling $y$) and horizontal boundary sign
$s_2 \in \{1, -1\}$ (on `Fin m`, coupling $x$) (Section 2.4–2.5, eqs. 574–576, 613–618). -/
noncomputable def kwSquareMatrix (m n : ℕ) (x y s₁ s₂ : ℂ) :
    Matrix ((Fin n × Fin m) × Fin 4) ((Fin n × Fin m) × Fin 4) ℂ :=
  x • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (shiftMat m s₂)ᵀ ⊗ₖ kwBlockR +
       (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ shiftMat m s₂ ⊗ₖ kwBlockL) +
  y • ((shiftMat n s₁)ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ kwBlockD +
       shiftMat n s₁ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ kwBlockU)

/-- Exact full-lattice Fourier determinant theorem for the $4mn \times 4mn$ square-lattice
Kac–Ward matrix (Section 2.4–2.5, eqs. 511, 574–619): for $m, n \ge 1$ and
$s_1, s_2 \in \{1, -1\}$,
$\det(I + M_{m,n}(x, y, s_1, s_2)) =
  \prod_{r=0}^{n-1} \prod_{s=0}^{m-1} \det K_4(x, y, \zeta_s^{(s_2)}, \chi_r^{(s_1)})$. -/
theorem det_kwSquareMatrix {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x y : ℂ)
    {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    (1 + kwSquareMatrix m n x y s₁ s₂).det =
      ∏ r ∈ Finset.range n, ∏ s ∈ Finset.range m,
        (kwSquareBlock x y (sectorRoot m s₂ s) (sectorRoot n s₁ r)).det := by
  refine det_kron_shift_blockDiag hn hm hs₁ hs₂ _ (fun ζ χ ↦ kwSquareBlock x y χ ζ) ?_
  simp only [kwSquareMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]
  simp only [kron_dft_inv_mul hn hm hs₁ hs₂, kron_conj_triple, Matrix.mul_one,
    dftMat_inv_mul_self hn hs₁, dftMat_inv_mul_self hm hs₂, dftMat_inv_mul_shiftMat hn hs₁,
    dftMat_inv_mul_shiftMat hm hs₂, dftMat_inv_mul_shiftMat_transpose hn hs₁,
    dftMat_inv_mul_shiftMat_transpose hm hs₂]
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Matrix.blockDiagonal_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq; simp only [kwSquareBlock_def, kwBlockR, kwBlockL, kwBlockD, kwBlockU]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · rcases not_and_or.mp (fun ⟨h₁, h₂⟩ ↦ hpq (Prod.ext h₁ h₂)) with h | h <;> simp [hpq, h]

/-! ### 3. Potts–Ward Exact Four-Determinant Evaluation & Kaufman Equivalence -/

/-- The four Potts–Ward determinant quantities
$P(H, H'; s_1, s_2) = (2\cosh H \cosh H')^{2mn}
  \mathrm{Re}\det(I + M_{m,n}(-\tanh H, -\tanh H', s_1, s_2))$ (eqs. 579, 585, 595, 624). -/
noncomputable def pottsWardP (m n : ℕ) (H H' : ℝ) (s₁ s₂ : ℂ) : ℝ :=
  (2 * Real.cosh H * Real.cosh H') ^ (2 * m * n) *
    ((1 + kwSquareMatrix m n (-Real.tanh H) (-Real.tanh H') s₁ s₂).det).re

/-- Definitional formula for `pottsWardP`. -/
theorem pottsWardP_def (m n : ℕ) (H H' : ℝ) (s₁ s₂ : ℂ) :
    pottsWardP m n H H' s₁ s₂ =
      (2 * Real.cosh H * Real.cosh H') ^ (2 * m * n) *
        ((1 + kwSquareMatrix m n (-Real.tanh H) (-Real.tanh H') s₁ s₂).det).re := by rfl

/-- Hyperbolic double-product evaluation of `pottsWardP` for all four boundary sectors
$(s_1, s_2) \in \{1, -1\}^2$. -/
theorem pottsWardP_eq_prod {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (H H' : ℝ)
    {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    pottsWardP m n H H' s₁ s₂ =
      ∏ r ∈ Finset.range n, ∏ s ∈ Finset.range m,
        (4 * onsagerIntegrandHyp H H' (sectorAngle m s₂ s) (sectorAngle n s₁ r)) := by
  rw [pottsWardP_def, det_kwSquareMatrix hm hn _ _ hs₁ hs₂]
  have hreal :
      ∏ r ∈ Finset.range n, ∏ s ∈ Finset.range m,
        (kwSquareBlock (-Real.tanh H) (-Real.tanh H') (sectorRoot m s₂ s)
          (sectorRoot n s₁ r)).det =
      ((∏ r ∈ Finset.range n, ∏ s ∈ Finset.range m,
          onsagerIntegrandTanh (Real.tanh H) (Real.tanh H')
            (sectorAngle m s₂ s) (sectorAngle n s₁ r) : ℝ) : ℂ) := by
    push_cast
    exact Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun s _ ↦ by
      simpa [sectorRoot_def] using det_kwSquareBlock_neg_exp (Real.tanh H) (Real.tanh H')
        (sectorAngle m s₂ s) (sectorAngle n s₁ r)
  rw [hreal, Complex.ofReal_re]
  have hpow : (2 * Real.cosh H * Real.cosh H') ^ (2 * m * n) =
      ∏ _r ∈ Finset.range n, ∏ _s ∈ Finset.range m, (2 * Real.cosh H * Real.cosh H') ^ 2 := by
    simp only [Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ ↦ by rw [← onsagerIntegrandHyp_eq_tanh]; ring

private lemma pottsWardP_eval_sector {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {H : ℝ} (hH : 0 < H)
    (H' : ℝ) {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (γ : ℕ → ℝ) (hγ : ∀ r < n, Real.cosh (γ r) = onsagerCoshGamma H H' (sectorAngle n s₁ r)) :
    pottsWardP m n H H' s₁ s₂ =
      (2 * Real.sinh (2 * H)) ^ (m * n) *
        ∏ r ∈ Finset.range n,
          ((2 : ℝ) ^ m * ∏ s ∈ Finset.range m,
            (Real.cosh (γ r) - Real.cos (sectorAngle m s₂ s))) := by
  rw [pottsWardP_eq_prod hm hn H H' hs₁ hs₂, show (2 * Real.sinh (2 * H)) ^ (m * n) =
      ∏ _r ∈ Finset.range n, (2 * Real.sinh (2 * H)) ^ m by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul], ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [← mul_assoc, ← mul_pow, show (2 * Real.sinh (2 * H) * 2) ^ m =
      ∏ _s ∈ Finset.range m, (2 * Real.sinh (2 * H) * 2) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [hγ r (Finset.mem_range.mp hr), ← sinh_two_mul_onsagerCoshGamma_sub_cos hH]; ring

/-- Potts–Ward periodic–periodic determinant $P_1(-H, -H')$ (Section 2.5, eq. 602):
$P_1(-H, -H') = (2\sinh 2H)^{mn} \prod_{r=0}^{n-1} 4\sinh^2(m \gamma_{2r} / 2)$. -/
theorem pottsWardP_pp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {H : ℝ} (hH : 0 < H) (H' : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ r < n, Real.cosh (γ r) = onsagerCoshGamma H H' (2 * Real.pi * r / n)) :
    pottsWardP m n H H' 1 1 = (2 * Real.sinh (2 * H)) ^ (m * n) *
      ∏ r ∈ Finset.range n, (4 * Real.sinh (m * γ r / 2) ^ 2) := by
  rw [pottsWardP_eval_sector hm hn hH H' (Or.inl rfl) (Or.inl rfl) γ
    (fun r hr ↦ by simpa [sectorAngle_def] using hγ r hr)]
  exact congrArg _ (Finset.prod_congr rfl fun r _ ↦ by
    simpa [sectorAngle_def] using prod_cosh_sub_cos_even m hm (γ r))

/-- Potts–Ward periodic–antiperiodic determinant $P_2(-H, -H')$ (Section 2.5, eq. 628):
$P_2(-H, -H') = (2\sinh 2H)^{mn} \prod_{r=0}^{n-1} 4\cosh^2(m \gamma_{2r} / 2)$. -/
theorem pottsWardP_pm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {H : ℝ} (hH : 0 < H) (H' : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ r < n, Real.cosh (γ r) = onsagerCoshGamma H H' (2 * Real.pi * r / n)) :
    pottsWardP m n H H' 1 (-1) = (2 * Real.sinh (2 * H)) ^ (m * n) *
      ∏ r ∈ Finset.range n, (4 * Real.cosh (m * γ r / 2) ^ 2) := by
  rw [pottsWardP_eval_sector hm hn hH H' (Or.inl rfl) (Or.inr rfl) γ
    (fun r hr ↦ by simpa [sectorAngle_def] using hγ r hr)]
  exact congrArg _ (Finset.prod_congr rfl fun r _ ↦ by
    simpa [sectorAngle_def, show (-1 : ℂ) ≠ 1 by norm_num] using prod_cosh_sub_cos_odd m hm (γ r))

/-- Potts–Ward antiperiodic–periodic determinant $P_3(-H, -H')$ (Section 2.5, eq. 632):
$P_3(-H, -H') = (2\sinh 2H)^{mn} \prod_{r=0}^{n-1} 4\sinh^2(m \gamma_{2r+1} / 2)$. -/
theorem pottsWardP_mp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {H : ℝ} (hH : 0 < H) (H' : ℝ)
    (γ : ℕ → ℝ)
    (hγ : ∀ r < n, Real.cosh (γ r) = onsagerCoshGamma H H' ((2 * r + 1) * Real.pi / n)) :
    pottsWardP m n H H' (-1) 1 = (2 * Real.sinh (2 * H)) ^ (m * n) *
      ∏ r ∈ Finset.range n, (4 * Real.sinh (m * γ r / 2) ^ 2) := by
  rw [pottsWardP_eval_sector hm hn hH H' (Or.inr rfl) (Or.inl rfl) γ
    (fun r hr ↦ by simpa [sectorAngle_def, show (-1 : ℂ) ≠ 1 by norm_num] using hγ r hr)]
  exact congrArg _ (Finset.prod_congr rfl fun r _ ↦ by
    simpa [sectorAngle_def] using prod_cosh_sub_cos_even m hm (γ r))

/-- Potts–Ward antiperiodic–antiperiodic determinant $P_4(-H, -H')$ (Section 2.5, eq. 633):
$P_4(-H, -H') = (2\sinh 2H)^{mn} \prod_{r=0}^{n-1} 4\cosh^2(m \gamma_{2r+1} / 2)$. -/
theorem pottsWardP_mm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {H : ℝ} (hH : 0 < H) (H' : ℝ)
    (γ : ℕ → ℝ)
    (hγ : ∀ r < n, Real.cosh (γ r) = onsagerCoshGamma H H' ((2 * r + 1) * Real.pi / n)) :
    pottsWardP m n H H' (-1) (-1) = (2 * Real.sinh (2 * H)) ^ (m * n) *
      ∏ r ∈ Finset.range n, (4 * Real.cosh (m * γ r / 2) ^ 2) := by
  rw [pottsWardP_eval_sector hm hn hH H' (Or.inr rfl) (Or.inr rfl) γ
    (fun r hr ↦ by simpa [sectorAngle_def, show (-1 : ℂ) ≠ 1 by norm_num] using hγ r hr)]
  exact congrArg _ (Finset.prod_congr rfl fun r _ ↦ by
    simpa [sectorAngle_def, show (-1 : ℂ) ≠ 1 by norm_num] using prod_cosh_sub_cos_odd m hm (γ r))

/-- Kaufman's exact four-product formula for the $n \times m$ toroidal Ising partition function
(Section 2.1 eq. 253 and Section 2.5 eq. 637). -/
noncomputable def kaufmanPartition (m n : ℕ) (H : ℝ) (γEven γOdd : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) *
    ((∏ r ∈ Finset.range n, 2 * Real.cosh (m * γEven r / 2)) +
     (∏ r ∈ Finset.range n, 2 * Real.sinh (m * γEven r / 2)) +
     (∏ r ∈ Finset.range n, 2 * Real.cosh (m * γOdd r / 2)) +
     (∏ r ∈ Finset.range n, 2 * Real.sinh (m * γOdd r / 2)))

/-- Definitional formula for `kaufmanPartition`. -/
theorem kaufmanPartition_def (m n : ℕ) (H : ℝ) (γEven γOdd : ℕ → ℝ) :
    kaufmanPartition m n H γEven γOdd =
      (1 / 2 : ℝ) * (2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) *
        ((∏ r ∈ Finset.range n, 2 * Real.cosh (m * γEven r / 2)) +
         (∏ r ∈ Finset.range n, 2 * Real.sinh (m * γEven r / 2)) +
         (∏ r ∈ Finset.range n, 2 * Real.cosh (m * γOdd r / 2)) +
         (∏ r ∈ Finset.range n, 2 * Real.sinh (m * γOdd r / 2))) := by rfl

/-- Bridge expressing `kaufmanPartition` via Kaufman's $2 \times 2$ matrix traces (eqs. 247–256). -/
theorem kaufmanPartition_eq_trace_kaufmanPairMat (m n : ℕ) (H : ℝ) (γEven γOdd : ℕ → ℝ) :
    kaufmanPartition m n H γEven γOdd =
      (1 / 2 : ℝ) * (2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) *
        (Matrix.trace (((List.range n).map fun r ↦ kaufmanPairMat (m * γEven r / 2)).prod) +
         Matrix.trace (((List.range n).map fun r ↦ kaufmanPairMat (m * γOdd r / 2)).prod)) := by
  rw [kaufmanPartition_def, trace_prod_kaufmanPairMat_range, trace_prod_kaufmanPairMat_range]; ring

/-- Signed-square equivalence of each of the four Kaufman product terms with the corresponding
Potts–Ward determinant (valid for all real $\gamma_{\mathrm{even}}, \gamma_{\mathrm{odd}}$
regardless of the sign of $\gamma_0$). -/
theorem pottsWardP_eq_kaufman_sq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {H : ℝ} (hH : 0 < H)
    (H' : ℝ) (γEven γOdd : ℕ → ℝ)
    (hEven : ∀ r < n, Real.cosh (γEven r) = onsagerCoshGamma H H' (2 * Real.pi * r / n))
    (hOdd : ∀ r < n, Real.cosh (γOdd r) = onsagerCoshGamma H H' ((2 * r + 1) * Real.pi / n)) :
    pottsWardP m n H H' 1 1 =
      ((2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) *
        ∏ r ∈ Finset.range n, 2 * Real.sinh (m * γEven r / 2)) ^ 2 ∧
    pottsWardP m n H H' 1 (-1) =
      ((2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) *
        ∏ r ∈ Finset.range n, 2 * Real.cosh (m * γEven r / 2)) ^ 2 ∧
    pottsWardP m n H H' (-1) 1 =
      ((2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) *
        ∏ r ∈ Finset.range n, 2 * Real.sinh (m * γOdd r / 2)) ^ 2 ∧
    pottsWardP m n H H' (-1) (-1) =
      ((2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) *
        ∏ r ∈ Finset.range n, 2 * Real.cosh (m * γOdd r / 2)) ^ 2 := by
  have hsq :
      ((2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2)) ^ 2 = (2 * Real.sinh (2 * H)) ^ (m * n) := by
    have hspos : 0 ≤ 2 * Real.sinh (2 * H) :=
      mul_nonneg (by norm_num) (Real.sinh_pos_iff.mpr (by linarith)).le
    rw [← Real.rpow_natCast, ← Real.rpow_mul hspos,
      show ((m * n : ℝ) / 2) * (2 : ℕ) = ((m * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hterm : ∀ f : ℕ → ℝ,
      (2 * Real.sinh (2 * H)) ^ (m * n) * ∏ r ∈ Finset.range n, (4 * f r ^ 2) =
        ((2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) * ∏ r ∈ Finset.range n, 2 * f r) ^ 2 :=
    fun f ↦ by
      conv_rhs => rw [mul_pow, hsq, ← Finset.prod_pow]
      congr 1; exact Finset.prod_congr rfl fun r _ ↦ by ring
  exact ⟨(pottsWardP_pp hm hn hH H' γEven hEven).trans (hterm _),
    (pottsWardP_pm hm hn hH H' γEven hEven).trans (hterm _),
    (pottsWardP_mp hm hn hH H' γOdd hOdd).trans (hterm _),
    (pottsWardP_mm hm hn hH H' γOdd hOdd).trans (hterm _)⟩

/-- Signed equivalence between Potts–Ward's four determinants and Kaufman's exact partition
function for arbitrary real excitation angles $\gamma_{\mathrm{even}}, \gamma_{\mathrm{odd}}$
(Section 2.5, eqs. 585, 637): valid on both sides of criticality without non-negativity
hypotheses on $\gamma$. -/
theorem kaufmanPartition_eq_pottsWard_signed {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {H : ℝ} (hH : 0 < H) (H' : ℝ) (γEven γOdd : ℕ → ℝ)
    (hEven : ∀ r < n, Real.cosh (γEven r) = onsagerCoshGamma H H' (2 * Real.pi * r / n))
    (hOdd : ∀ r < n, Real.cosh (γOdd r) = onsagerCoshGamma H H' ((2 * r + 1) * Real.pi / n)) :
    kaufmanPartition m n H γEven γOdd =
      (1 / 2 : ℝ) *
        ((if (∏ r ∈ Finset.range n, Real.sinh (m * γEven r / 2)) < 0 then (-1 : ℝ) else 1) *
           Real.sqrt (pottsWardP m n H H' 1 1) +
         Real.sqrt (pottsWardP m n H H' 1 (-1)) +
         (if (∏ r ∈ Finset.range n, Real.sinh (m * γOdd r / 2)) < 0 then (-1 : ℝ) else 1) *
           Real.sqrt (pottsWardP m n H H' (-1) 1) +
         Real.sqrt (pottsWardP m n H H' (-1) (-1))) := by
  obtain ⟨h1, h2, h3, h4⟩ := pottsWardP_eq_kaufman_sq hm hn hH H' γEven γOdd hEven hOdd
  have hrpow : 0 ≤ (2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) :=
    Real.rpow_nonneg (mul_nonneg (by norm_num) (Real.sinh_pos_iff.mpr (by linarith)).le) _
  have hsqrt_cosh : ∀ γ : ℕ → ℝ, Real.sqrt (((2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) *
        ∏ r ∈ Finset.range n, 2 * Real.cosh (m * γ r / 2)) ^ 2) =
      (2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) *
        ∏ r ∈ Finset.range n, 2 * Real.cosh (m * γ r / 2) :=
    fun γ ↦ Real.sqrt_sq (mul_nonneg hrpow (Finset.prod_nonneg fun r _ ↦ by positivity))
  have hsqrt_sinh : ∀ γ : ℕ → ℝ,
      (if (∏ r ∈ Finset.range n, Real.sinh (m * γ r / 2)) < 0 then (-1 : ℝ) else 1) *
        Real.sqrt (((2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) *
          ∏ r ∈ Finset.range n, 2 * Real.sinh (m * γ r / 2)) ^ 2) =
      (2 * Real.sinh (2 * H)) ^ ((m * n : ℝ) / 2) *
        ∏ r ∈ Finset.range n, 2 * Real.sinh (m * γ r / 2) := fun γ ↦ by
    set p : ℝ := ∏ r ∈ Finset.range n, Real.sinh (m * γ r / 2)
    have hprod : (∏ r ∈ Finset.range n, 2 * Real.sinh (m * γ r / 2)) = (2 : ℝ) ^ n * p := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hprod, Real.sqrt_sq_eq_abs, abs_mul, abs_mul, abs_of_nonneg hrpow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
    by_cases hp : p < 0 <;> simp only [hp, ↓reduceIte]
    · rw [abs_of_neg hp]; ring
    · rw [abs_of_nonneg (not_lt.mp hp)]; ring
  rw [h1, h2, h3, h4, hsqrt_cosh γEven, hsqrt_cosh γOdd, hsqrt_sinh γEven, hsqrt_sinh γOdd,
    kaufmanPartition_def]; ring

/-- Equivalence between Potts–Ward's four-determinant formula and Kaufman's exact partition
function (Section 2.5, eqs. 585, 637): for $H > 0$, $m, n \ge 1$, and non-negative $\gamma_j$,
$Z_{m,n} = \frac{1}{2}(\sqrt{P_1} + \sqrt{P_2} + \sqrt{P_3} + \sqrt{P_4})$. -/
theorem kaufmanPartition_eq_pottsWard {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {H : ℝ} (hH : 0 < H)
    (H' : ℝ) (γEven γOdd : ℕ → ℝ)
    (hEven : ∀ r < n, Real.cosh (γEven r) = onsagerCoshGamma H H' (2 * Real.pi * r / n))
    (hOdd : ∀ r < n, Real.cosh (γOdd r) = onsagerCoshGamma H H' ((2 * r + 1) * Real.pi / n))
    (hEven_nn : ∀ r < n, 0 ≤ γEven r) (hOdd_nn : ∀ r < n, 0 ≤ γOdd r) :
    kaufmanPartition m n H γEven γOdd =
      (1 / 2 : ℝ) *
        (Real.sqrt (pottsWardP m n H H' 1 1) + Real.sqrt (pottsWardP m n H H' 1 (-1)) +
         Real.sqrt (pottsWardP m n H H' (-1) 1) + Real.sqrt (pottsWardP m n H H' (-1) (-1))) := by
  have hnn : ∀ γ : ℕ → ℝ, (∀ r < n, 0 ≤ γ r) →
      ¬ (∏ r ∈ Finset.range n, Real.sinh (m * γ r / 2)) < 0 := fun γ hγ ↦ not_lt.mpr
    (Finset.prod_nonneg fun r hr ↦ Real.sinh_nonneg_iff.mpr
      (by have := hγ r (Finset.mem_range.mp hr); positivity))
  simpa [hnn γEven hEven_nn, hnn γOdd hOdd_nn] using
    kaufmanPartition_eq_pottsWard_signed hm hn hH H' γEven γOdd hEven hOdd

/-- **Exact Potts–Ward four-determinant partition identity on both sides of $T_c$**
(Section 2.5, eq. 585): for all $m, n \ge 1$, $H' \ge 0$, and $H > 0$,
$$Z_{m,n}(H', H) = \frac{1}{2}\Bigl(\mathrm{sgn}(H' - H^*)\sqrt{P_1} + \sqrt{P_2} +
  \sqrt{P_3} + \sqrt{P_4}\Bigr),$$
where $H^* = \mathrm{dualCoupling}(H)$ and $\mathrm{sgn}(H' - H^*) = -1$ in the
high-temperature regime $H' < H^*$ (vs. $+1$ for $H' \ge H^*$). -/
theorem torusPartition_eq_pottsWard {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {H' H : ℝ} (hH' : 0 ≤ H') (hH : 0 < H) :
    torusPartition m n H' H =
      (1 / 2 : ℝ) *
        ((if H' < dualCoupling H then (-1 : ℝ) else 1) * Real.sqrt (pottsWardP m n H H' 1 1) +
         Real.sqrt (pottsWardP m n H H' 1 (-1)) + Real.sqrt (pottsWardP m n H H' (-1) 1) +
         Real.sqrt (pottsWardP m n H H' (-1) (-1))) := by
  let γ (s : Bool) (r : ℕ) : ℝ :=
    if h : r < n then kaufmanSectorGamma n s H' (dualCoupling H) ⟨r, h⟩ else 0
  have hEven : ∀ r < n, Real.cosh (γ false r) = onsagerCoshGamma H H' (2 * Real.pi * r / n) := by
    intro r hr; by_cases hr0 : r = 0
    · subst hr0; simp only [γ, hr, ↓reduceDIte, kaufmanSectorGamma_def, Bool.false_eq_true,
        ↓reduceIte, onsagerCoshGamma_def, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
        show (2 : ℝ) * (H' - dualCoupling H) = 2 * H' - 2 * dualCoupling H by ring,
        Real.cosh_sub]; ring
    · simp only [γ, hr, ↓reduceDIte, kaufmanSectorGamma_def, Bool.false_eq_true, ↓reduceIte, hr0,
        cosh_kaufmanGammaAngle, onsagerCoshGamma_def]
      rw [show Real.cos (((2 * r : ℕ) : ℝ) * Real.pi / n) = Real.cos (2 * Real.pi * r / n) by
        congr 1; push_cast; ring]; ring
  have hOdd : ∀ r < n,
      Real.cosh (γ true r) = onsagerCoshGamma H H' ((2 * r + 1) * Real.pi / n) := by
    intro r hr; simp only [γ, hr, ↓reduceDIte, kaufmanSectorGamma_def, ↓reduceIte,
      cosh_kaufmanGammaAngle, onsagerCoshGamma_def]
    rw [show Real.cos (((2 * r + 1 : ℕ) : ℝ) * Real.pi / n) =
        Real.cos ((2 * r + 1) * Real.pi / n) by congr 1; push_cast; ring]; ring
  have hZ : torusPartition m n H' H = kaufmanPartition m n H (γ false) (γ true) := by
    rw [torusPartition_eq_kaufman hm hn hH' hH, kaufmanPartition_def]
    have hprod_eq : ∀ s : Bool, ∀ f : ℝ → ℝ,
        (∏ r : Fin n, 2 * f (((m : ℝ) / 2) * kaufmanSectorGamma n s H' (dualCoupling H) r)) =
          ∏ r ∈ Finset.range n, 2 * f (m * γ s r / 2) := fun s f ↦ by
      rw [← Fin.prod_univ_eq_prod_range (fun r ↦ 2 * f (m * γ s r / 2)) n]
      exact Finset.prod_congr rfl fun r _ ↦ by
        simp only [γ, r.isLt, ↓reduceDIte, Fin.eta]; congr 1; ring
    rw [hprod_eq true Real.cosh, hprod_eq true Real.sinh,
      hprod_eq false Real.cosh, hprod_eq false Real.sinh]
    simp only [Nat.cast_mul]; ring
  rw [hZ, kaufmanPartition_eq_pottsWard_signed hm hn hH H' (γ false) (γ true) hEven hOdd]
  have hOdd_nn : ¬ (∏ r ∈ Finset.range n, Real.sinh (m * γ true r / 2)) < 0 := not_lt.mpr <|
    Finset.prod_nonneg fun r hr ↦ Real.sinh_nonneg_iff.mpr <| by
      have hγ : 0 ≤ γ true r := by
        simp [γ, Finset.mem_range.mp hr, kaufmanSectorGamma_def, kaufmanGammaAngle_nonneg]
      positivity
  have hrest_nn : 0 ≤ ∏ r ∈ (Finset.range n).erase 0, Real.sinh (m * γ false r / 2) :=
    Finset.prod_nonneg fun r hr ↦ Real.sinh_nonneg_iff.mpr <| by
      have hγ : 0 ≤ γ false r := by
        simp [γ, Finset.mem_range.mp (Finset.mem_erase.mp hr).2, (Finset.mem_erase.mp hr).1,
          kaufmanSectorGamma_def, kaufmanGammaAngle_nonneg]
      positivity
  have hγ0 : γ false 0 = 2 * (H' - dualCoupling H) := by
    simp [γ, show (0 : ℕ) < n from hn, kaufmanSectorGamma_def]
  have hsplit : (∏ r ∈ Finset.range n, Real.sinh (m * γ false r / 2)) =
      Real.sinh (m * (2 * (H' - dualCoupling H)) / 2) *
        ∏ r ∈ (Finset.range n).erase 0, Real.sinh (m * γ false r / 2) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hn), hγ0]
  simp only [hOdd_nn, ↓reduceIte, one_mul]
  by_cases hlt : H' < dualCoupling H
  · have hsh0 : Real.sinh (m * (2 * (H' - dualCoupling H)) / 2) < 0 :=
      Real.sinh_neg_iff.mpr (by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; nlinarith)
    rcases eq_or_lt_of_le hrest_nn with hzero | hpos
    · have hP1 : pottsWardP m n H H' 1 1 = 0 := by
        rw [(pottsWardP_eq_kaufman_sq hm hn hH H' (γ false) (γ true) hEven hOdd).1,
          Finset.prod_mul_distrib, hsplit, ← hzero, mul_zero, mul_zero, mul_zero, sq, mul_zero]
      simp [hP1]
    · simp [hlt, show (∏ r ∈ Finset.range n, Real.sinh (m * γ false r / 2)) < 0 by
        rw [hsplit]; exact mul_neg_of_neg_of_pos hsh0 hpos]
  · have hsh0 : 0 ≤ Real.sinh (m * (2 * (H' - dualCoupling H)) / 2) :=
      Real.sinh_nonneg_iff.mpr
        (by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; nlinarith [not_lt.mp hlt])
    simp [hlt, show ¬ (∏ r ∈ Finset.range n, Real.sinh (m * γ false r / 2)) < 0 by
      rw [hsplit]; exact not_lt.mpr (mul_nonneg hsh0 hrest_nn)]

/-! ### 4. Triangular-Lattice 6×6 Potts Matrix, Determinant & Thermodynamic Limit -/

/-- Triangular-lattice Kac–Ward turn factor $\alpha = e^{i\pi/6}$ (Section 2.6, eq. 650). -/
noncomputable def kwAlpha6 : ℂ := Complex.exp (Real.pi * Complex.I / 6)

/-- Triangular-lattice Kac–Ward conjugate turn factor $\bar{\alpha} = e^{-i\pi/6}$ (eq. 650). -/
noncomputable def kwAlpha6Conj : ℂ := Complex.exp (-(Real.pi * Complex.I / 6))

/-- Definitional formula for `kwAlpha6`. -/
theorem kwAlpha6_def : kwAlpha6 = Complex.exp (Real.pi * Complex.I / 6) := by rfl

/-- Definitional formula for `kwAlpha6Conj`. -/
theorem kwAlpha6Conj_def : kwAlpha6Conj = Complex.exp (-(Real.pi * Complex.I / 6)) := by rfl

/-- Explicit Cartesian form $\alpha = \frac{\sqrt{3}}{2} + \frac{i}{2}$. -/
theorem kwAlpha6_eq_sqrt_three :
    kwAlpha6 = ((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [kwAlpha6_def, show Real.pi * Complex.I / 6 = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_six, Real.sin_pi_div_six]

/-- Explicit Cartesian form $\bar{\alpha} = \frac{\sqrt{3}}{2} - \frac{i}{2}$. -/
theorem kwAlpha6Conj_eq_sqrt_three :
    kwAlpha6Conj = ((Real.sqrt 3 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [kwAlpha6Conj_def,
    show -(Real.pi * Complex.I / 6) = ((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast; ring

/-- $\alpha \bar{\alpha} = 1$ for the triangular-lattice turn factor. -/
theorem kwAlpha6_mul_conj : kwAlpha6 * kwAlpha6Conj = 1 := by
  rw [kwAlpha6_def, kwAlpha6Conj_def, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- $\alpha^6 = -1$ for the triangular-lattice turn factor. -/
theorem kwAlpha6_pow_six : kwAlpha6 ^ 6 = -1 := by
  rw [kwAlpha6_def, ← Complex.exp_nat_mul,
    show (6 : ℕ) * (Real.pi * Complex.I / 6) = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

/-- Triangular-lattice direction block $A(1)$ (Section 2.6, eqs. 667–675). -/
noncomputable def triBlockA1 : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; kwAlpha6Conj, 0, 0, 0, 0, 0;
     kwAlpha6 ^ 2, 0, 0, 0, 0, 0; kwAlpha6, 0, 0, 0, 0, 0; kwAlpha6Conj ^ 2, 0, 0, 0, 0, 0]

/-- Triangular-lattice direction block $A(-1)$ (Section 2.6, eqs. 677–685). -/
noncomputable def triBlockAm1 : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, kwAlpha6 ^ 2, 0, 0, 0, 0;
     0, kwAlpha6Conj, 0, 0, 0, 0; 0, kwAlpha6Conj ^ 2, 0, 0, 0, 0; 0, kwAlpha6, 0, 0, 0, 0]

/-- Triangular-lattice direction block $A'(1)$ (Section 2.6, eqs. 689–697). -/
noncomputable def triBlockA'1 : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, 0, kwAlpha6, 0, 0, 0; 0, 0, kwAlpha6Conj ^ 2, 0, 0, 0; 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0; 0, 0, kwAlpha6 ^ 2, 0, 0, 0; 0, 0, kwAlpha6Conj, 0, 0, 0]

/-- Triangular-lattice direction block $A'(-1)$ (Section 2.6, eqs. 699–707). -/
noncomputable def triBlockA'm1 : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, 0, 0, kwAlpha6Conj ^ 2, 0, 0; 0, 0, 0, kwAlpha6, 0, 0; 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0; 0, 0, 0, kwAlpha6Conj, 0, 0; 0, 0, 0, kwAlpha6 ^ 2, 0, 0]

/-- Triangular-lattice direction block $A''(1)$ (Section 2.6, eqs. 711–719). -/
noncomputable def triBlockA''1 : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, 0, 0, 0, kwAlpha6Conj, 0; 0, 0, 0, 0, kwAlpha6 ^ 2, 0; 0, 0, 0, 0, kwAlpha6Conj ^ 2, 0;
     0, 0, 0, 0, kwAlpha6, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0]

/-- Triangular-lattice direction block $A''(-1)$ (Section 2.6, eqs. 720–728). -/
noncomputable def triBlockA''m1 : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, 0, 0, 0, 0, kwAlpha6 ^ 2; 0, 0, 0, 0, 0, kwAlpha6Conj; 0, 0, 0, 0, 0, kwAlpha6;
     0, 0, 0, 0, 0, kwAlpha6Conj ^ 2; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1]

/-- General six-parameter triangular Kac–Ward matrix $I + T \mathrm{diag}(d_0, \dots, d_5)$
with turn-angle matrix $T$ of Section 2.6. -/
noncomputable def kwTriGen (d₀ d₁ d₂ d₃ d₄ d₅ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1 + d₀, 0, kwAlpha6 * d₂, kwAlpha6Conj ^ 2 * d₃, kwAlpha6Conj * d₄, kwAlpha6 ^ 2 * d₅;
     0, 1 + d₁, kwAlpha6Conj ^ 2 * d₂, kwAlpha6 * d₃, kwAlpha6 ^ 2 * d₄, kwAlpha6Conj * d₅;
     kwAlpha6Conj * d₀, kwAlpha6 ^ 2 * d₁, 1 + d₂, 0, kwAlpha6Conj ^ 2 * d₄, kwAlpha6 * d₅;
     kwAlpha6 ^ 2 * d₀, kwAlpha6Conj * d₁, 0, 1 + d₃, kwAlpha6 * d₄, kwAlpha6Conj ^ 2 * d₅;
     kwAlpha6 * d₀, kwAlpha6Conj ^ 2 * d₁, kwAlpha6 ^ 2 * d₂, kwAlpha6Conj * d₃, 1 + d₄, 0;
     kwAlpha6Conj ^ 2 * d₀, kwAlpha6 * d₁, kwAlpha6Conj * d₂, kwAlpha6 ^ 2 * d₃, 0, 1 + d₅]

private def kwTriPoly (d₀ d₁ d₂ d₃ d₄ d₅ : ℂ) : ℂ :=
  (1 + d₀ * d₁) * (1 + d₂ * d₃) * (1 + d₄ * d₅) - 4 * d₀ * d₃ * d₅ - 4 * d₁ * d₂ * d₄ +
    (d₀ + d₁) * (1 - d₂ * d₃) * (1 - d₄ * d₅) +
    (d₂ + d₃) * (1 - d₀ * d₁) * (1 - d₄ * d₅) +
    (d₄ + d₅) * (1 - d₀ * d₁) * (1 - d₂ * d₃)

/-- The $6 \times 6$ Fourier-space Potts–Kac–Ward block matrix for the triangular lattice
(Section 2.6, eqs. 751–756 & Fig. `trirow`, with `(2,4)` repaired to $\alpha y \zeta$ and `(6,3)`
repaired to $\bar{\alpha} y \zeta^{-1}$ matching `triBlockA'm1` and `triBlockA'1`). -/
noncomputable def kwTriangularBlock (x y z χ ζ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  kwTriGen (x * χ⁻¹) (x * χ) (y * ζ⁻¹) (y * ζ) (z * ζ * χ⁻¹) (z * χ * ζ⁻¹)

private lemma det_fin_four_laplace {R : Type*} [CommRing R] (m : Matrix (Fin 4) (Fin 4) R) :
    m.det =
      (m 0 0 * m 1 1 - m 0 1 * m 1 0) * (m 2 2 * m 3 3 - m 2 3 * m 3 2) -
      (m 0 0 * m 1 2 - m 0 2 * m 1 0) * (m 2 1 * m 3 3 - m 2 3 * m 3 1) +
      (m 0 0 * m 1 3 - m 0 3 * m 1 0) * (m 2 1 * m 3 2 - m 2 2 * m 3 1) +
      (m 0 1 * m 1 2 - m 0 2 * m 1 1) * (m 2 0 * m 3 3 - m 2 3 * m 3 0) -
      (m 0 1 * m 1 3 - m 0 3 * m 1 1) * (m 2 0 * m 3 2 - m 2 2 * m 3 0) +
      (m 0 2 * m 1 3 - m 0 3 * m 1 2) * (m 2 0 * m 3 1 - m 2 1 * m 3 0) := by
  rw [Matrix.det_fin_four]; ring

private noncomputable def kwTriSchur (d₀ d₁ d₂ d₃ p q r : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![p + q * d₀, Complex.I * r * d₁, kwAlpha6 * q * d₂, kwAlpha6Conj ^ 2 * (p - r) * d₃;
     -Complex.I * r * d₀, p + q * d₁, kwAlpha6Conj ^ 2 * (p + r) * d₂, kwAlpha6 * q * d₃;
     kwAlpha6Conj * q * d₀, kwAlpha6 ^ 2 * (p + r) * d₁, p + q * d₂, Complex.I * r * d₃;
     kwAlpha6 ^ 2 * (p - r) * d₀, kwAlpha6Conj * q * d₁, -Complex.I * r * d₂, p + q * d₃]

private lemma det_kwTriSchur (d₀ d₁ d₂ d₃ p q r : ℂ) :
    (kwTriSchur d₀ d₁ d₂ d₃ p q r).det =
      p ^ 4 * (1 + d₀ * d₁ * d₂ * d₃ - d₀ * d₃ - d₁ * d₂) +
      p ^ 3 * q * ((d₀ + d₁) * (1 - d₂ * d₃) + (d₂ + d₃) * (1 - d₀ * d₁)) +
      2 * p ^ 3 * r * (d₀ * d₃ - d₁ * d₂) +
      p ^ 2 * (q ^ 2 - r ^ 2) * (d₀ * d₁ + d₂ * d₃ + d₀ * d₃ + d₁ * d₂) := by
  have hα3 : kwAlpha6 ^ 3 = Complex.I := by
    rw [kwAlpha6_def, ← Complex.exp_nat_mul,
      show (3 : ℕ) * (Real.pi * Complex.I / 6) = Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have hIα3 : -Complex.I * kwAlpha6 ^ 3 = 1 := by rw [hα3]; simp
  have hαc2 : kwAlpha6Conj ^ 2 = -Complex.I * kwAlpha6 := by
    linear_combination -kwAlpha6Conj ^ 2 * hIα3 +
      (-Complex.I * kwAlpha6 * (kwAlpha6 * kwAlpha6Conj + 1)) * kwAlpha6_mul_conj
  rw [kwTriSchur, det_fin_four_laplace]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hT1 : ((p + q * d₀) * (p + q * d₁) - Complex.I * r * d₁ * (-Complex.I * r * d₀)) *
      ((p + q * d₂) * (p + q * d₃) - Complex.I * r * d₃ * (-Complex.I * r * d₂)) =
      ((p + q * d₀) * (p + q * d₁) - r ^ 2 * d₀ * d₁) *
        ((p + q * d₂) * (p + q * d₃) - r ^ 2 * d₂ * d₃) :=
    congrArg₂ (· * ·) (by linear_combination (r ^ 2 * d₀ * d₁) * Complex.I_sq)
      (by linear_combination (r ^ 2 * d₂ * d₃) * Complex.I_sq)
  have hT2 : ((p + q * d₀) * (kwAlpha6Conj ^ 2 * (p + r) * d₂) -
      kwAlpha6 * q * d₂ * (-Complex.I * r * d₀)) *
      (kwAlpha6 ^ 2 * (p + r) * d₁ * (p + q * d₃) - Complex.I * r * d₃ * (kwAlpha6Conj * q * d₁)) =
      p ^ 2 * d₁ * d₂ * (p + r + q * d₀) * (p + r + q * d₃) := by
    rw [hαc2]
    linear_combination (p * d₁ * d₂ * (p + r + q * d₀) * (p + r) * (p + q * d₃)) * hIα3 +
      (p * d₁ * d₂ * (p + r + q * d₀) * q * r * d₃ * Complex.I ^ 2) * kwAlpha6_mul_conj +
      (p * d₁ * d₂ * (p + r + q * d₀) * q * r * d₃) * Complex.I_sq
  have hT3 : ((p + q * d₀) * (kwAlpha6 * q * d₃) -
      kwAlpha6Conj ^ 2 * (p - r) * d₃ * (-Complex.I * r * d₀)) *
      (kwAlpha6 ^ 2 * (p + r) * d₁ * (-Complex.I * r * d₂) -
        (p + q * d₂) * (kwAlpha6Conj * q * d₁)) =
      d₁ * d₃ * ((p + q * d₀) * q + r * (p - r) * d₀) * (r * (p + r) * d₂ - q * (p + q * d₂)) := by
    rw [show (p + q * d₀) * (kwAlpha6 * q * d₃) -
        kwAlpha6Conj ^ 2 * (p - r) * d₃ * (-Complex.I * r * d₀) =
        kwAlpha6 * d₃ * ((p + q * d₀) * q + r * (p - r) * d₀) by
      rw [hαc2]; linear_combination -(kwAlpha6 * r * (p - r) * d₀ * d₃) * Complex.I_sq]
    linear_combination (d₁ * d₃ * ((p + q * d₀) * q + r * (p - r) * d₀) * r * (p + r) * d₂) * hIα3 -
      (d₁ * d₃ * ((p + q * d₀) * q + r * (p - r) * d₀) * q * (p + q * d₂)) * kwAlpha6_mul_conj
  have hT4 : (Complex.I * r * d₁ * (kwAlpha6Conj ^ 2 * (p + r) * d₂) -
      kwAlpha6 * q * d₂ * (p + q * d₁)) *
      (kwAlpha6Conj * q * d₀ * (p + q * d₃) - Complex.I * r * d₃ * (kwAlpha6 ^ 2 * (p - r) * d₀)) =
      d₀ * d₂ * (r * (p + r) * d₁ - q * (p + q * d₁)) * (q * (p + q * d₃) + r * (p - r) * d₃) := by
    rw [show Complex.I * r * d₁ * (kwAlpha6Conj ^ 2 * (p + r) * d₂) -
        kwAlpha6 * q * d₂ * (p + q * d₁) =
        kwAlpha6 * d₂ * (r * (p + r) * d₁ - q * (p + q * d₁)) by
      rw [hαc2]; linear_combination -(kwAlpha6 * r * (p + r) * d₁ * d₂) * Complex.I_sq]
    linear_combination (d₀ * d₂ * (r * (p + r) * d₁ - q * (p + q * d₁)) * q * (p + q * d₃)) *
        kwAlpha6_mul_conj + (d₀ * d₂ * (r * (p + r) * d₁ - q * (p + q * d₁)) * r * (p - r) * d₃) *
        hIα3
  have hT5 : (Complex.I * r * d₁ * (kwAlpha6 * q * d₃) -
      kwAlpha6Conj ^ 2 * (p - r) * d₃ * (p + q * d₁)) *
      (kwAlpha6Conj * q * d₀ * (-Complex.I * r * d₂) -
        (p + q * d₂) * (kwAlpha6 ^ 2 * (p - r) * d₀)) =
      p ^ 2 * d₀ * d₃ * (p - r + q * d₁) * (p - r + q * d₂) := by
    rw [show Complex.I * r * d₁ * (kwAlpha6 * q * d₃) -
        kwAlpha6Conj ^ 2 * (p - r) * d₃ * (p + q * d₁) =
        Complex.I * kwAlpha6 * p * d₃ * (p - r + q * d₁) by rw [hαc2]; ring]
    linear_combination -(p * d₀ * d₃ * (p - r + q * d₁) * q * r * d₂ * Complex.I ^ 2) *
        kwAlpha6_mul_conj - (p * d₀ * d₃ * (p - r + q * d₁) * q * r * d₂) * Complex.I_sq +
        (p * d₀ * d₃ * (p - r + q * d₁) * (p - r) * (p + q * d₂)) * hIα3
  have hT6 : (kwAlpha6 * q * d₂ * (kwAlpha6 * q * d₃) -
      kwAlpha6Conj ^ 2 * (p - r) * d₃ * (kwAlpha6Conj ^ 2 * (p + r) * d₂)) *
      (kwAlpha6Conj * q * d₀ * (kwAlpha6Conj * q * d₁) -
        kwAlpha6 ^ 2 * (p + r) * d₁ * (kwAlpha6 ^ 2 * (p - r) * d₀)) =
      d₀ * d₁ * d₂ * d₃ * (q ^ 2 + p ^ 2 - r ^ 2) ^ 2 := by
    rw [show kwAlpha6 * q * d₂ * (kwAlpha6 * q * d₃) -
        kwAlpha6Conj ^ 2 * (p - r) * d₃ * (kwAlpha6Conj ^ 2 * (p + r) * d₂) =
        kwAlpha6 ^ 2 * d₂ * d₃ * (q ^ 2 + p ^ 2 - r ^ 2) by
      rw [hαc2]; linear_combination -(kwAlpha6 ^ 2 * (p ^ 2 - r ^ 2) * d₂ * d₃) * Complex.I_sq]
    linear_combination (d₀ * d₁ * d₂ * d₃ * (q ^ 2 + p ^ 2 - r ^ 2) * q ^ 2 *
        (kwAlpha6 * kwAlpha6Conj + 1)) * kwAlpha6_mul_conj -
        (d₀ * d₁ * d₂ * d₃ * (q ^ 2 + p ^ 2 - r ^ 2) * (p ^ 2 - r ^ 2)) * kwAlpha6_pow_six
  rw [hT1, hT2, hT3, hT4, hT5, hT6]; ring

private lemma det_kwTriGen_of_ne (d₀ d₁ d₂ d₃ d₄ d₅ : ℂ) (hne : (1 + d₄) * (1 + d₅) ≠ 0) :
    (kwTriGen d₀ d₁ d₂ d₃ d₄ d₅).det = kwTriPoly d₀ d₁ d₂ d₃ d₄ d₅ := by
  set s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hs2 : s3 ^ 2 = 3 := by dsimp [s3]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs2]
  have hs4 : s3 ^ 4 = 9 := by linear_combination (s3 ^ 2 + 3) * hs2
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  have hα : kwAlpha6 = s3 / 2 + Complex.I / 2 := by
    rw [kwAlpha6_eq_sqrt_three]; dsimp [s3]; push_cast; ring
  have hαc : kwAlpha6Conj = s3 / 2 - Complex.I / 2 := by
    rw [kwAlpha6Conj_eq_sqrt_three]; dsimp [s3]; push_cast; ring
  set A : Matrix (Fin 4) (Fin 4) ℂ :=
    !![1 + d₀, 0, kwAlpha6 * d₂, kwAlpha6Conj ^ 2 * d₃;
       0, 1 + d₁, kwAlpha6Conj ^ 2 * d₂, kwAlpha6 * d₃;
       kwAlpha6Conj * d₀, kwAlpha6 ^ 2 * d₁, 1 + d₂, 0;
       kwAlpha6 ^ 2 * d₀, kwAlpha6Conj * d₁, 0, 1 + d₃]
  set B : Matrix (Fin 4) (Fin 2) ℂ :=
    !![kwAlpha6Conj * d₄, kwAlpha6 ^ 2 * d₅; kwAlpha6 ^ 2 * d₄, kwAlpha6Conj * d₅;
       kwAlpha6Conj ^ 2 * d₄, kwAlpha6 * d₅; kwAlpha6 * d₄, kwAlpha6Conj ^ 2 * d₅]
  set C : Matrix (Fin 2) (Fin 4) ℂ :=
    !![kwAlpha6 * d₀, kwAlpha6Conj ^ 2 * d₁, kwAlpha6 ^ 2 * d₂, kwAlpha6Conj * d₃;
       kwAlpha6Conj ^ 2 * d₀, kwAlpha6 * d₁, kwAlpha6Conj * d₂, kwAlpha6 ^ 2 * d₃]
  set D : Matrix (Fin 2) (Fin 2) ℂ := !![1 + d₄, 0; 0, 1 + d₅]
  set adjD : Matrix (Fin 2) (Fin 2) ℂ := !![1 + d₅, 0; 0, 1 + d₄]
  set p : ℂ := (1 + d₄) * (1 + d₅); set q : ℂ := 1 - d₄ * d₅; set r : ℂ := d₄ - d₅
  rw [show kwTriGen d₀ d₁ d₂ d₃ d₄ d₅ = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A B C D) by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    Matrix.det_reindex_self]
  have hmul : Matrix.fromBlocks (p • (1 : Matrix (Fin 4) (Fin 4) ℂ)) (-(B * adjD)) 0 1 *
      Matrix.fromBlocks A B C D = Matrix.fromBlocks (p • A - B * adjD * C) 0 C D := by
    rw [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.zero_mul,
      Matrix.one_mul, zero_add, Matrix.neg_mul, Matrix.neg_mul]
    congr 1
    · simp only [Matrix.smul_mul, Matrix.one_mul, sub_eq_add_neg]
    · have hDD : adjD * D = p • 1 := by ext i j; fin_cases i <;> fin_cases j <;>
        simp [adjD, D, p, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hDD, Matrix.mul_smul, Matrix.mul_one,
        add_neg_cancel]
  have hdet_mul := congrArg Matrix.det hmul
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    show D.det = p by simp [D, p, Matrix.det_fin_two]] at hdet_mul
  have hN4 : p • A - B * adjD * C = kwTriSchur d₀ d₁ d₂ d₃ p q r := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ', Matrix.cons_val_fin_one,
      mul_zero, add_zero, zero_add, kwTriSchur, A, B, C, adjD, p, q, r, hα, hαc] <;>
      (ring_nf; simp only [hs2, hs3, hs4, Complex.I_sq, hI3, hI4]; ring)
  rw [hN4, det_kwTriSchur, show p ^ 4 * (1 + d₀ * d₁ * d₂ * d₃ - d₀ * d₃ - d₁ * d₂) +
      p ^ 3 * q * ((d₀ + d₁) * (1 - d₂ * d₃) + (d₂ + d₃) * (1 - d₀ * d₁)) +
      2 * p ^ 3 * r * (d₀ * d₃ - d₁ * d₂) +
      p ^ 2 * (q ^ 2 - r ^ 2) * (d₀ * d₁ + d₂ * d₃ + d₀ * d₃ + d₁ * d₂) =
      p ^ 3 * kwTriPoly d₀ d₁ d₂ d₃ d₄ d₅ by dsimp only [p, q, r, kwTriPoly]; ring] at hdet_mul
  exact mul_left_cancel₀ (pow_ne_zero 4 hne) (by linear_combination hdet_mul)

private lemma det_kwTriGen (d₀ d₁ d₂ d₃ d₄ d₅ : ℂ) :
    (kwTriGen d₀ d₁ d₂ d₃ d₄ d₅).det = kwTriPoly d₀ d₁ d₂ d₃ d₄ d₅ := by
  let fL : ℂ → ℂ := fun t ↦ (kwTriGen d₀ d₁ d₂ d₃ (d₄ + t) (d₅ + t)).det
  let fR : ℂ → ℂ := fun t ↦ kwTriPoly d₀ d₁ d₂ d₃ (d₄ + t) (d₅ + t)
  have hcontL : Continuous fL := Continuous.matrix_det <| continuous_pi fun i ↦
    continuous_pi fun j ↦ by fin_cases i <;> fin_cases j <;>
      (dsimp only [kwTriGen, Matrix.of_apply, Matrix.vecCons]; fun_prop)
  have hcontR : Continuous fR := by dsimp only [fR, kwTriPoly]; fun_prop
  let seq : ℕ → ℂ := fun k ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)
  have hseq : Tendsto seq atTop (𝓝 0) := by
    simpa [seq, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have havoid : ∀ w : ℂ, ∀ᶠ k : ℕ in atTop, 1 + (w + seq k) ≠ 0 := fun w ↦ by
    by_cases h : 1 + w = 0
    · exact Filter.Eventually.of_forall fun k ↦ by
        rw [← add_assoc, h, zero_add]; exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact ((tendsto_const_nhds.add hseq).eventually_ne (by simpa using h)).mono fun _ hk ↦
        by rwa [← add_assoc]
  have h0 := tendsto_nhds_unique ((hcontL.tendsto 0).comp hseq)
    (((hcontR.tendsto 0).comp hseq).congr' <| by filter_upwards [havoid d₄, havoid d₅] with k h4 h5
      using (det_kwTriGen_of_ne d₀ d₁ d₂ d₃ (d₄ + seq k) (d₅ + seq k) (mul_ne_zero h4 h5)).symm)
  dsimp only [fL, fR] at h0; rwa [add_zero, add_zero] at h0

/-- Exact $6 \times 6$ triangular-lattice Potts–Kac–Ward determinant identity (Section 2.6,
eqs. 751–759, with the printed quadratic $x^2, y^2, z^2$ coefficients repaired to linear
$x, y, z$): for $\chi \ne 0$ and $\zeta \ne 0$,
$$\det K_6(x, y, z, \chi, \zeta) =
  (1+x^2)(1+y^2)(1+z^2) - 8xyz + x(1-y^2)(1-z^2)(\chi + \chi^{-1})
  + y(1-x^2)(1-z^2)(\zeta + \zeta^{-1}) + z(1-x^2)(1-y^2)(\zeta\chi^{-1} + \chi\zeta^{-1}).$$ -/
theorem det_kwTriangularBlock (x y z : ℂ) {χ ζ : ℂ} (hχ : χ ≠ 0) (hζ : ζ ≠ 0) :
    (kwTriangularBlock x y z χ ζ).det =
      (1 + x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2) - 8 * x * y * z +
        x * (1 - y ^ 2) * (1 - z ^ 2) * (χ + χ⁻¹) +
        y * (1 - x ^ 2) * (1 - z ^ 2) * (ζ + ζ⁻¹) +
        z * (1 - x ^ 2) * (1 - y ^ 2) * (ζ * χ⁻¹ + χ * ζ⁻¹) := by
  rw [kwTriangularBlock, det_kwTriGen, kwTriPoly]
  field_simp [hχ, hζ]; ring

/-- The $\tanh$-parameterized triangular-lattice free-energy kernel (Section 2.6, eqs. 758–759). -/
noncomputable def triangularIntegrandTanh (x y z w₁ w₂ : ℝ) : ℝ :=
  (1 + x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2) + 8 * x * y * z -
    2 * x * (1 - y ^ 2) * (1 - z ^ 2) * Real.cos w₁ -
    2 * y * (1 - x ^ 2) * (1 - z ^ 2) * Real.cos w₂ -
    2 * z * (1 - x ^ 2) * (1 - y ^ 2) * Real.cos (w₁ + w₂)

/-- Definitional formula for `triangularIntegrandTanh`. -/
theorem triangularIntegrandTanh_def (x y z w₁ w₂ : ℝ) :
    triangularIntegrandTanh x y z w₁ w₂ =
      (1 + x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2) + 8 * x * y * z -
        2 * x * (1 - y ^ 2) * (1 - z ^ 2) * Real.cos w₁ -
        2 * y * (1 - x ^ 2) * (1 - z ^ 2) * Real.cos w₂ -
        2 * z * (1 - x ^ 2) * (1 - y ^ 2) * Real.cos (w₁ + w₂) := by rfl

/-- The hyperbolic triangular-lattice free-energy kernel
$\cosh 2H \cosh 2H' \cosh 2H_3 + \sinh 2H \sinh 2H' \sinh 2H_3 - \sinh 2H \cos w_1
  - \sinh 2H' \cos w_2 - \sinh 2H_3 \cos(w_1 + w_2)$ (Section 2.6, eqs. 784–787). -/
noncomputable def triangularIntegrandHyp (H H' H₃ w₁ w₂ : ℝ) : ℝ :=
  Real.cosh (2 * H) * Real.cosh (2 * H') * Real.cosh (2 * H₃) +
    Real.sinh (2 * H) * Real.sinh (2 * H') * Real.sinh (2 * H₃) -
    Real.sinh (2 * H) * Real.cos w₁ -
    Real.sinh (2 * H') * Real.cos w₂ -
    Real.sinh (2 * H₃) * Real.cos (w₁ + w₂)

/-- Definitional formula for `triangularIntegrandHyp`. -/
theorem triangularIntegrandHyp_def (H H' H₃ w₁ w₂ : ℝ) :
    triangularIntegrandHyp H H' H₃ w₁ w₂ =
      Real.cosh (2 * H) * Real.cosh (2 * H') * Real.cosh (2 * H₃) +
        Real.sinh (2 * H) * Real.sinh (2 * H') * Real.sinh (2 * H₃) -
        Real.sinh (2 * H) * Real.cos w₁ -
        Real.sinh (2 * H') * Real.cos w₂ -
        Real.sinh (2 * H₃) * Real.cos (w₁ + w₂) := by rfl

/-- Evaluating the $6 \times 6$ triangular Kac–Ward determinant at $(-x, -y, -z)$ and
$\chi = e^{i w_1}, \zeta = e^{-i w_2}$ yields `triangularIntegrandTanh x y z w₁ w₂`. -/
theorem det_kwTriangularBlock_neg_exp (x y z w₁ w₂ : ℝ) :
    (kwTriangularBlock (-x) (-y) (-z) (Complex.exp (w₁ * Complex.I))
      (Complex.exp (-(w₂ * Complex.I)))).det =
      (triangularIntegrandTanh x y z w₁ w₂ : ℂ) := by
  rw [det_kwTriangularBlock _ _ _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _),
    triangularIntegrandTanh_def]
  have hcos : ∀ θ : ℝ,
      Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹ = 2 * (Real.cos θ : ℂ) :=
    fun θ ↦ by rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos, neg_mul]; ring
  have h2 : Complex.exp (-(w₂ * Complex.I)) + (Complex.exp (-(w₂ * Complex.I)))⁻¹ =
      2 * (Real.cos w₂ : ℂ) := by
    simpa [neg_mul, Real.cos_neg] using hcos (-w₂)
  have h12 : Complex.exp (-(w₂ * Complex.I)) * (Complex.exp (w₁ * Complex.I))⁻¹ +
      Complex.exp (w₁ * Complex.I) * (Complex.exp (-(w₂ * Complex.I)))⁻¹ =
      2 * (Real.cos (w₁ + w₂) : ℂ) := by
    rw [← Complex.exp_neg, ← Complex.exp_neg, neg_neg, ← Complex.exp_add, ← Complex.exp_add,
      add_comm, show w₁ * Complex.I + w₂ * Complex.I = ((w₁ + w₂ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, show -(w₂ * Complex.I) + -(w₁ * Complex.I) =
        -(((w₁ + w₂ : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg]
    exact hcos (w₁ + w₂)
  rw [hcos w₁, h2, h12]; push_cast; ring

/-- The full $6mn \times 6mn$ Kronecker-product triangular-lattice Kac–Ward matrix
(Section 2.6, eqs. 732–735, with periodic shifts matching `kwTriangularBlock`). -/
noncomputable def kwTriangularMatrix (m n : ℕ) (x y z : ℂ) :
    Matrix ((Fin m × Fin n) × Fin 6) ((Fin m × Fin n) × Fin 6) ℂ :=
  x • ((shiftMat m 1)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ triBlockA1 +
       shiftMat m 1 ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ triBlockAm1) +
  y • ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (shiftMat n 1)ᵀ ⊗ₖ triBlockA'1 +
       (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ shiftMat n 1 ⊗ₖ triBlockA'm1) +
  z • ((shiftMat m 1)ᵀ ⊗ₖ shiftMat n 1 ⊗ₖ triBlockA''1 +
       shiftMat m 1 ⊗ₖ (shiftMat n 1)ᵀ ⊗ₖ triBlockA''m1)

/-- Full $6mn \times 6mn$ Fourier block-diagonalization theorem for the triangular-lattice
Kac–Ward matrix (Section 2.6, eqs. 732–757). -/
theorem det_kwTriangularMatrix {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x y z : ℂ) :
    (1 + kwTriangularMatrix m n x y z).det =
      ∏ k ∈ Finset.range m, ∏ l ∈ Finset.range n,
        (kwTriangularBlock x y z (sectorRoot m 1 k) (sectorRoot n 1 l)).det := by
  refine det_kron_shift_blockDiag hm hn (Or.inl rfl) (Or.inl rfl) _
    (fun χ ζ ↦ kwTriangularBlock x y z χ ζ) ?_
  simp only [kwTriangularMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]
  simp only [kron_dft_inv_mul hm hn (Or.inl rfl) (Or.inl rfl), kron_conj_triple, Matrix.mul_one,
    dftMat_inv_mul_self hm (Or.inl rfl), dftMat_inv_mul_self hn (Or.inl rfl),
    dftMat_inv_mul_shiftMat hm (Or.inl rfl), dftMat_inv_mul_shiftMat hn (Or.inl rfl),
    dftMat_inv_mul_shiftMat_transpose hm (Or.inl rfl),
    dftMat_inv_mul_shiftMat_transpose hn (Or.inl rfl)]
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Matrix.blockDiagonal_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    simp only [kwTriangularBlock, kwTriGen, triBlockA1, triBlockAm1, triBlockA'1, triBlockA'm1,
      triBlockA''1, triBlockA''m1]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · rcases not_and_or.mp (fun ⟨h₁, h₂⟩ ↦ hpq (Prod.ext h₁ h₂)) with h | h <;> simp [hpq, h]

/-- Exact algebraic equivalence between the hyperbolic and $\tanh$ triangular-lattice kernels
(Section 2.6, eqs. 764–767):
$(\cosh H \cosh H' \cosh H_3)^2\,\mathrm{triangularIntegrandTanh}(\tanh H, \tanh H', \tanh H_3,
w_1, w_2) = \mathrm{triangularIntegrandHyp}(H, H', H_3, w_1, w_2)$. -/
theorem triangularIntegrandHyp_eq_tanh (H H' H₃ w₁ w₂ : ℝ) :
    (Real.cosh H * Real.cosh H' * Real.cosh H₃) ^ 2 *
        triangularIntegrandTanh (Real.tanh H) (Real.tanh H') (Real.tanh H₃) w₁ w₂ =
      triangularIntegrandHyp H H' H₃ w₁ w₂ := by
  rw [triangularIntegrandTanh_def, triangularIntegrandHyp_def,
    cosh_two_eq_tanh H, cosh_two_eq_tanh H', cosh_two_eq_tanh H₃,
    sinh_two_eq_tanh H, sinh_two_eq_tanh H', sinh_two_eq_tanh H₃]
  have h1c : ∀ K : ℝ, 1 - Real.tanh K ^ 2 = (Real.cosh K ^ 2)⁻¹ := fun K ↦ by
    have hc : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc]; nlinarith [Real.cosh_sq_sub_sinh_sq K]
  rw [h1c H, h1c H', h1c H₃]
  field_simp [(Real.cosh_pos H).ne', (Real.cosh_pos H').ne', (Real.cosh_pos H₃).ne']; ring

/-- Exact thermodynamic limit of the triangular-lattice Ising log-partition sum
(Section 2.6, eqs. 773–787): whenever the hyperbolic kernel is strictly positive on $[0, 2\pi]^2$,
$$\lim_{m,n \to \infty} \frac{1}{2mn} \sum_{k=0}^{m-1} \sum_{l=0}^{n-1}
  \ln \mathrm{triangularIntegrandHyp}\!\left(H, H', H_3, \frac{2\pi k}{m}, \frac{2\pi l}{n}\right)
  = \frac{1}{8\pi^2} \int_0^{2\pi}\!\!\int_0^{2\pi}
    \ln \mathrm{triangularIntegrandHyp}(H, H', H_3, w_1, w_2)\,dw_2\,dw_1.$$ -/
theorem tendsto_triangularFreeEnergy {H H' H₃ : ℝ}
    (hpos : ∀ w₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ w₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < triangularIntegrandHyp H H' H₃ w₁ w₂) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        (1 / (2 * (p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ k ∈ Finset.range p.1, ∑ l ∈ Finset.range p.2,
            Real.log (triangularIntegrandHyp H H' H₃
              (2 * Real.pi * k / p.1) (2 * Real.pi * l / p.2)))
      (atTop ×ˢ atTop)
      (𝓝 ((1 / (8 * Real.pi ^ 2)) *
        ∫ w₁ in (0 : ℝ)..(2 * Real.pi), ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
          Real.log (triangularIntegrandHyp H H' H₃ w₁ w₂))) := by
  let g : ℝ × ℝ → ℝ := fun q ↦ Real.log (triangularIntegrandHyp H H' H₃ q.2 q.1)
  have hg : ContinuousOn g (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    ContinuousOn.log (by unfold triangularIntegrandHyp; fun_prop :
      Continuous fun q : ℝ × ℝ ↦ triangularIntegrandHyp H H' H₃ q.2 q.1).continuousOn
      fun q hq ↦ (hpos q.2 hq.2 q.1 hq.1).ne'
  have hR := ((ProbabilityTheory.tendsto_riemannSum_rect_of_shift (a := (0 : ℝ))
    (b := 2 * Real.pi) (c := (0 : ℝ)) (d := 2 * Real.pi) (θ₁ := 0) (θ₂ := 0)
    (by positivity) (by positivity) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ hg).comp
    (tendsto_snd.prodMk tendsto_fst)).const_mul (1 / (8 * Real.pi ^ 2))
  refine hR.congr' ?_
  filter_upwards [(Filter.eventually_ge_atTop 1).prod_mk (Filter.eventually_ge_atTop 1)] with
    p ⟨hm, hn⟩
  have hm0 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_def, sub_zero, zero_add, add_zero, g]
  rw [← mul_assoc,
    show 1 / (8 * Real.pi ^ 2) * ((2 * Real.pi / p.2) * (2 * Real.pi / p.1)) =
      1 / (2 * (p.1 : ℝ) * (p.2 : ℝ)) by field_simp [Real.pi_ne_zero, hm0, hn0]; ring]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 2 <;> ring

/-- Direct determinant form of the triangular-lattice thermodynamic limit (Section 2.6,
eqs. 764–788):
$\lim_{m,n \to \infty} \frac{1}{2mn} \ln((\cosh H \cosh H' \cosh H_3)^{2mn}
  \mathrm{Re}\det(I + A_{m,n}(-\tanh H, -\tanh H', -\tanh H_3)))$
equals Potts's double integral. -/
theorem tendsto_triangularFreeEnergy_det {H H' H₃ : ℝ}
    (hpos : ∀ w₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ w₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < triangularIntegrandHyp H H' H₃ w₁ w₂) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        (1 / (2 * (p.1 : ℝ) * (p.2 : ℝ))) *
          Real.log ((Real.cosh H * Real.cosh H' * Real.cosh H₃) ^ (2 * p.1 * p.2) *
            ((1 + kwTriangularMatrix p.1 p.2
              (-Real.tanh H) (-Real.tanh H') (-Real.tanh H₃)).det).re))
      (atTop ×ˢ atTop)
      (𝓝 ((1 / (8 * Real.pi ^ 2)) *
        ∫ w₁ in (0 : ℝ)..(2 * Real.pi), ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
          Real.log (triangularIntegrandHyp H H' H₃ w₁ w₂))) := by
  refine (tendsto_triangularFreeEnergy hpos).congr' ?_
  filter_upwards [(Filter.eventually_ge_atTop 1).prod_mk (Filter.eventually_ge_atTop 1)] with
    p ⟨hm, hn⟩
  congr 1; rw [det_kwTriangularMatrix hm hn]
  have hreal : ∏ k ∈ Finset.range p.1, ∏ l ∈ Finset.range p.2,
        (kwTriangularBlock (-Real.tanh H) (-Real.tanh H') (-Real.tanh H₃)
          (sectorRoot p.1 1 k) (sectorRoot p.2 1 l)).det =
      ((∏ k ∈ Finset.range p.1, ∏ l ∈ Finset.range p.2,
          triangularIntegrandTanh (Real.tanh H) (Real.tanh H') (Real.tanh H₃)
            (2 * Real.pi * k / p.1) (-(2 * Real.pi * l / p.2)) : ℝ) : ℂ) := by
    push_cast
    exact Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun l _ ↦ by
      simpa [sectorRoot_def, sectorAngle_def] using
        det_kwTriangularBlock_neg_exp (Real.tanh H) (Real.tanh H') (Real.tanh H₃)
          (2 * Real.pi * k / p.1) (-(2 * Real.pi * l / p.2))
  rw [hreal, Complex.ofReal_re,
    show (Real.cosh H * Real.cosh H' * Real.cosh H₃) ^ (2 * p.1 * p.2) =
      ∏ _k ∈ Finset.range p.1, ∏ _l ∈ Finset.range p.2,
        (Real.cosh H * Real.cosh H' * Real.cosh H₃) ^ 2 by
      simp only [Finset.prod_const, Finset.card_range, ← pow_mul]; congr 1; ring,
    ← Finset.prod_mul_distrib]
  have hprod_eq : ∏ k ∈ Finset.range p.1,
        ((∏ _l ∈ Finset.range p.2, (Real.cosh H * Real.cosh H' * Real.cosh H₃) ^ 2) *
          ∏ l ∈ Finset.range p.2, triangularIntegrandTanh (Real.tanh H) (Real.tanh H')
            (Real.tanh H₃) (2 * Real.pi * k / p.1) (-(2 * Real.pi * l / p.2))) =
      ∏ k ∈ Finset.range p.1, ∏ l ∈ Finset.range p.2,
        triangularIntegrandHyp H H' H₃ (2 * Real.pi * k / p.1) (2 * Real.pi * l / p.2) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    have hinv : ∀ l ∈ Finset.range p.2, (if l = 0 then 0 else p.2 - l) ∈ Finset.range p.2 :=
      fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; split_ifs <;> omega)
    refine Finset.prod_nbij' (fun l ↦ if l = 0 then 0 else p.2 - l)
      (fun l ↦ if l = 0 then 0 else p.2 - l) hinv hinv
      (fun l hl ↦ by have := Finset.mem_range.mp hl; split_ifs <;> omega)
      (fun l hl ↦ by have := Finset.mem_range.mp hl; split_ifs <;> omega) fun l hl ↦ ?_
    rw [triangularIntegrandHyp_eq_tanh]
    have hlt : l < p.2 := Finset.mem_range.mp hl
    split_ifs with h0
    · subst h0; simp [triangularIntegrandHyp_def]
    · have hang : 2 * Real.pi * ((p.2 - l : ℕ) : ℝ) / p.2 = 2 * Real.pi - 2 * Real.pi * l / p.2 :=
        by rw [Nat.cast_sub hlt.le]; field_simp [Nat.cast_ne_zero.mpr (show p.2 ≠ 0 by omega)]
      simp only [triangularIntegrandHyp_def, hang, Real.cos_two_pi_sub, Real.cos_neg,
        show 2 * Real.pi * k / p.1 + (2 * Real.pi - 2 * Real.pi * l / p.2) =
          (2 * Real.pi * k / p.1 + -(2 * Real.pi * l / p.2)) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
  have hmem : ∀ {q r : ℕ}, 1 ≤ q → r ∈ Finset.range q →
      2 * Real.pi * r / q ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := fun {q r} hq hr ↦
    ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr <| by
      have : (r : ℝ) ≤ q := Nat.cast_le.mpr (Finset.mem_range.mp hr).le
      nlinarith [Real.pi_pos]⟩
  rw [hprod_eq, Real.log_prod fun k hk ↦ (Finset.prod_pos fun l hl ↦
      hpos _ (hmem hm hk) _ (hmem hn hl)).ne']
  exact Finset.sum_congr rfl fun k hk ↦
    (Real.log_prod fun l hl ↦ (hpos _ (hmem hm hk) _ (hmem hn hl)).ne').symm

end Papers.arxiv_2504_09661

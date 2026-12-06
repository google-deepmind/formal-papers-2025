module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2511_11997.NeuralNetworkIsolation
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic Sector Constraints, Interval Propagation, and Loop Transformation

Formalizes Sections 4.C--4.D of Biazetto, Fiacchini, Prieur, and de Andrade (`arXiv:2511.11997v1`)
under standard Lean axioms: scalar and vector quadratic sector bounds, $\tanh$ secant-slope
calculus, polyhedral and hypercube state constraints, interval bound propagation, and loop
transformation normalization to $[-1, 1]$.

## Main declarations & source correspondence (`main.tex`)

* Eqs. (16), (17), Lemma 1, and polyhedral set $\mathcal{Z}$ (`main.tex` l. 637):
  `InScalarSector`, `InVectorSector`, `sectorQuadMatrix`, `tanhSectorLower`, `symmetricPolytope`,
  `hypercubeSet`, `IsolatedController.preActLower`, `IsolatedController.preActUpper`,
  `IsolatedController.preAct_mem_bounds`, `lemma_sector_condition`,
  `FeedforwardController.lemma_sector_condition`.
* Lemma 2 and Eqs. (18)--(21), (30):
  `LinearIsolatedBlock`, `NormalizedControllerBlock`, `sectorCenter`, `sectorRadius`,
  `normalizedScalarAct`, `normalizedVecAct`, `shiftedTanhSectorLower`,
  `shiftedNormalizedVecAct`, `loopTransformMap`, `normalizedSectorMatrix`, `loopTransform_equiv`,
  `normalized_sector_quadForm_nonneg`, `lemma_loop_transformation`,
  `IsolatedController.loopTransform_eval_and_sector`,
  `FeedforwardController.loopTransform_eval_and_sector`.
* **Formalization note (Eq. (16))**: Eq. (16) reverses the second factor relative to
  $(\varphi(\nu) - m\nu)(r\nu - \varphi(\nu)) \ge 0$; `counterexample_literal_local_sc_matrix` and
  `not_literalLocalSectorExpr_nonneg_of_inScalarSector_tanh` prove strict negativity at $1/2$.
-/

public section
namespace Papers.arxiv_2511_11997
open scoped Matrix

/-! ### Quadratic Sector Constraints, `tanh` Calculus, and Interval Propagation -/

/-- Scalar sector condition $(\varphi(\nu) - m \nu)(r \nu - \varphi(\nu)) \ge 0$ on $s$. -/
def InScalarSector (φ : ℝ → ℝ) (m r : ℝ) (s : Set ℝ) : Prop :=
  ∀ ν ∈ s, 0 ≤ (φ ν - m * ν) * (r * ν - φ ν)
theorem inScalarSector_def (φ : ℝ → ℝ) (m r : ℝ) (s : Set ℝ) :
    InScalarSector φ m r s = ∀ ν ∈ s, 0 ≤ (φ ν - m * ν) * (r * ν - φ ν) := by rfl
@[simp, grind =] theorem inScalarSector_iff {φ : ℝ → ℝ} {m r : ℝ} {s : Set ℝ} :
    InScalarSector φ m r s ↔ ∀ ν ∈ s, 0 ≤ (φ ν - m * ν) * (r * ν - φ ν) := by rfl
/-- Vector local sector condition $(\phi(\nu) - M_\phi \nu)^T (R_\phi \nu - \phi(\nu)) \ge 0$. -/
def InVectorSector (φ : ℝ → ℝ) {nφ : ℕ} (m r νMin νMax : Fin nφ → ℝ) : Prop :=
  ∀ ν : Fin nφ → ℝ, (∀ i, νMin i ≤ ν i ∧ ν i ≤ νMax i) →
    0 ≤ dotProduct (NeuralNetwork.multidimAct φ ν - Matrix.diagonal m *ᵥ ν)
      (Matrix.diagonal r *ᵥ ν - NeuralNetwork.multidimAct φ ν)
theorem inVectorSector_def (φ : ℝ → ℝ) {nφ : ℕ} (m r νMin νMax : Fin nφ → ℝ) :
    InVectorSector φ m r νMin νMax = ∀ ν : Fin nφ → ℝ, (∀ i, νMin i ≤ ν i ∧ ν i ≤ νMax i) →
      0 ≤ dotProduct (NeuralNetwork.multidimAct φ ν - Matrix.diagonal m *ᵥ ν)
        (Matrix.diagonal r *ᵥ ν - NeuralNetwork.multidimAct φ ν) := by rfl
@[simp, grind =] theorem inVectorSector_iff {φ : ℝ → ℝ} {nφ : ℕ} {m r νMin νMax : Fin nφ → ℝ} :
    InVectorSector φ m r νMin νMax ↔ ∀ ν : Fin nφ → ℝ, (∀ i, νMin i ≤ ν i ∧ ν i ≤ νMax i) →
      0 ≤ dotProduct (NeuralNetwork.multidimAct φ ν - Matrix.diagonal m *ᵥ ν)
        (Matrix.diagonal r *ᵥ ν - NeuralNetwork.multidimAct φ ν) := by rfl
private lemma dotProduct_sector_eq_sum {nφ : ℕ} (m r ν ω : Fin nφ → ℝ) :
    dotProduct (ω - Matrix.diagonal m *ᵥ ν) (Matrix.diagonal r *ᵥ ν - ω) =
      ∑ i : Fin nφ, (ω i - m i * ν i) * (r i * ν i - ω i) := by
  simp [dotProduct, Matrix.mulVec_diagonal]
/-- Coordinatewise scalar sector bounds imply `InVectorSector`. -/
theorem inVectorSector_of_coordwise {φ : ℝ → ℝ} {nφ : ℕ} {m r νMin νMax : Fin nφ → ℝ}
    (hcoord : ∀ i : Fin nφ, InScalarSector φ (m i) (r i) (Set.Icc (νMin i) (νMax i))) :
    InVectorSector φ m r νMin νMax := fun ν hν ↦ by
  rw [dotProduct_sector_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hcoord i (ν i) (hν i)
/-- Symmetric $2 n_\phi \times 2 n_\phi$ sector quadratic form matrix. -/
def sectorQuadMatrix {nφ : ℕ} (m r : Fin nφ → ℝ) :
    Matrix (Fin nφ ⊕ Fin nφ) (Fin nφ ⊕ Fin nφ) ℝ :=
  Matrix.fromBlocks (-(2 : ℝ) • (Matrix.diagonal m * Matrix.diagonal r))
    (Matrix.diagonal m + Matrix.diagonal r) (Matrix.diagonal r + Matrix.diagonal m)
    (-(2 : ℝ) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ))
theorem sectorQuadMatrix_def {nφ : ℕ} (m r : Fin nφ → ℝ) :
    sectorQuadMatrix m r = Matrix.fromBlocks (-(2 : ℝ) • (Matrix.diagonal m * Matrix.diagonal r))
      (Matrix.diagonal m + Matrix.diagonal r) (Matrix.diagonal r + Matrix.diagonal m)
      (-(2 : ℝ) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) := by rfl
/-- Quadratic-form identity for `sectorQuadMatrix m r` on $(\nu, \omega)$. -/
theorem sectorQuadMatrix_quadForm_eq {nφ : ℕ} (m r ν ω : Fin nφ → ℝ) :
    dotProduct (Sum.elim ν ω) (sectorQuadMatrix m r *ᵥ Sum.elim ν ω) =
      2 * dotProduct (ω - Matrix.diagonal m *ᵥ ν) (Matrix.diagonal r *ᵥ ν - ω) := by
  rw [sectorQuadMatrix_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    dotProduct_sector_eq_sum, Finset.mul_sum]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.diagonal_mul_diagonal,
    Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, dotProduct,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Opposite-sign vector product $(\phi(\nu) - M_\phi \nu)^T (\phi(\nu) - R_\phi \nu)$. -/
def literalLocalSectorExpr (φ : ℝ → ℝ) {nφ : ℕ} (m r ν : Fin nφ → ℝ) : ℝ :=
  dotProduct (NeuralNetwork.multidimAct φ ν - Matrix.diagonal m *ᵥ ν)
    (NeuralNetwork.multidimAct φ ν - Matrix.diagonal r *ᵥ ν)
theorem literalLocalSectorExpr_def (φ : ℝ → ℝ) {nφ : ℕ} (m r ν : Fin nφ → ℝ) :
    literalLocalSectorExpr φ m r ν =
      dotProduct (NeuralNetwork.multidimAct φ ν - Matrix.diagonal m *ᵥ ν)
        (NeuralNetwork.multidimAct φ ν - Matrix.diagonal r *ᵥ ν) := by rfl
/-- The hyperbolic tangent $\tanh : \mathbb{R} \to \mathbb{R}$ is globally $1$-Lipschitz. -/
theorem lipschitzWith_one_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (Real.hasDerivAt_tanh x).differentiableAt)
    fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.deriv_tanh, Real.norm_eq_abs,
    abs_of_pos (div_pos one_pos (pow_pos (Real.cosh_pos x) 2))]
  exact div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh x]) (sq_nonneg _)
/-- For every $x \in \mathbb{R}$, $|\tanh x| \le |x|$. -/
theorem abs_tanh_le_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  simpa only [Real.dist_eq, Real.tanh_zero, sub_zero, NNReal.coe_one, one_mul] using
    lipschitzWith_one_tanh.dist_le_mul x 0
/-- For every $x > 0$, $\tanh x < x$. -/
theorem tanh_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  have hderiv : ∀ t, HasDerivAt (fun s ↦ s - Real.tanh s) (1 - 1 / Real.cosh t ^ 2) t := fun t ↦
    (hasDerivAt_id t).sub (Real.hasDerivAt_tanh t)
  have hlt := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t ht ↦ by
      rw [interior_Ici, Set.mem_Ioi] at ht; rw [(hderiv t).deriv, ← Real.one_sub_tanh_sq]
      linarith [sq_pos_of_pos (by simpa only [Real.tanh_zero] using Real.tanh_strictMono ht)])
    (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx
  simp only [Real.tanh_zero, sub_zero] at hlt; linarith
/-- Cubic lower bound $1 - x^2 / 3 \le \tanh x / x$ for all $x > 0$. -/
theorem one_sub_sq_div_three_le_tanh_div {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 3 ≤ Real.tanh x / x := by
  rw [le_div_iff₀ hx]; let h : ℝ → ℝ := fun t ↦ Real.tanh t - t + t ^ 3 / 3
  have hderiv : ∀ t, HasDerivAt h (1 / Real.cosh t ^ 2 - 1 + t ^ 2) t := fun t ↦ by
    have hp0 := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul (hasDerivAt_id' t)).div_const 3
    have hfun : (fun s : ℝ ↦ s ^ 3 / 3) = fun s : ℝ ↦ s * s * s / 3 := funext fun _ ↦ by ring
    have hval : (((1 * t + t * 1) * t + t * t * 1) / 3 : ℝ) = t ^ 2 := by ring
    exact ((Real.hasDerivAt_tanh t).sub (hasDerivAt_id t)).add (hfun ▸ hval ▸ hp0)
  have h0x := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
      rw [interior_Ici, Set.mem_Ioi] at ht; rw [(hderiv t).deriv, ← Real.one_sub_tanh_sq]
      nlinarith [tanh_lt_self_of_pos ht, Real.tanh_nonneg ht.le])
    (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx.le
  simp only [h, Real.tanh_zero] at h0x; linarith
private lemma lt_sinh_mul_cosh_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x * Real.cosh x := by
  have hderiv : ∀ t, HasDerivAt (fun s ↦ Real.sinh s * Real.cosh s - s)
      (Real.cosh t * Real.cosh t + Real.sinh t * Real.sinh t - 1) t := fun t ↦
    ((Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cosh t)).sub (hasDerivAt_id t)
  have h0x := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t ht ↦ by
      rw [interior_Ici, Set.mem_Ioi] at ht; rw [(hderiv t).deriv]
      nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.sinh_pos_iff.mpr ht])
    (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx
  simp only [Real.sinh_zero, zero_mul, sub_zero] at h0x; linarith
/-- The secant slope $x \mapsto \tanh x / x$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_tanh_div_Ioi : StrictAntiOn (fun x ↦ Real.tanh x / x) (Set.Ioi 0) := by
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun t ↦ Real.tanh t / t)
      (((1 / Real.cosh x ^ 2) * x - Real.tanh x * 1) / x ^ 2) x := fun x hx ↦
    (Real.hasDerivAt_tanh x).div (hasDerivAt_id x) hx.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hderiv x hx).deriv]; have hc : 0 < Real.cosh x := Real.cosh_pos x
  have hnum : (1 / Real.cosh x ^ 2) * x - Real.tanh x * 1 =
      (x - Real.sinh x * Real.cosh x) / Real.cosh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc.ne']
  rw [hnum]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr (lt_sinh_mul_cosh_of_pos hx))
    (sq_pos_of_pos hc)) (sq_pos_of_pos hx)
/-- The secant slope $x \mapsto \tanh x / x$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_tanh_div_Ioi : AntitoneOn (fun x ↦ Real.tanh x / x) (Set.Ioi 0) :=
  strictAntiOn_tanh_div_Ioi.antitoneOn
/-- Lower sector slope for $\tanh$ on $[-M, M]$: $\tanh M / M$ for $M > 0$ and $1 / 2$ else. -/
noncomputable def tanhSectorLower (M : ℝ) : ℝ := if M ≤ 0 then 1 / 2 else Real.tanh M / M
theorem tanhSectorLower_def (M : ℝ) :
    tanhSectorLower M = if M ≤ 0 then 1 / 2 else Real.tanh M / M := by rfl
@[simp, grind =] theorem tanhSectorLower_of_nonpos {M : ℝ} (hM : M ≤ 0) :
    tanhSectorLower M = 1 / 2 := by simp [tanhSectorLower_def, hM]
@[simp, grind =] theorem tanhSectorLower_of_pos {M : ℝ} (hM : 0 < M) :
    tanhSectorLower M = Real.tanh M / M := by simp [tanhSectorLower_def, not_le.mpr hM]
/-- `tanhSectorLower M` is strictly positive for all $M \in \mathbb{R}$. -/
theorem tanhSectorLower_pos (M : ℝ) : 0 < tanhSectorLower M := by
  by_cases hM : M ≤ 0
  · rw [tanhSectorLower_of_nonpos hM]; norm_num
  · have hpos : 0 < M := not_le.mp hM; rw [tanhSectorLower_of_pos hpos]
    exact div_pos (by simpa only [Real.tanh_zero] using Real.tanh_strictMono hpos) hpos
/-- `tanhSectorLower M` is strictly less than $1$ for all $M \in \mathbb{R}$. -/
theorem tanhSectorLower_lt_one (M : ℝ) : tanhSectorLower M < 1 := by
  by_cases hM : M ≤ 0
  · rw [tanhSectorLower_of_nonpos hM]; norm_num
  · have hpos : 0 < M := not_le.mp hM
    rw [tanhSectorLower_of_pos hpos, div_lt_one hpos]; exact tanh_lt_self_of_pos hpos
/-- Quadratic gap bound $1 - \mathrm{tanhSectorLower}(M) \le M^2 / 3$ for all $M > 0$. -/
theorem one_sub_tanhSectorLower_le {M : ℝ} (hM : 0 < M) :
    1 - tanhSectorLower M ≤ M ^ 2 / 3 := by
  rw [tanhSectorLower_of_pos hM]; linarith [one_sub_sq_div_three_le_tanh_div hM]
/-- On $[-M, M]$, $\tanh$ lies in the scalar sector $[\mathrm{tanhSectorLower}(M), 1]$. -/
theorem inScalarSector_tanh_tanhSectorLower (M : ℝ) :
    InScalarSector Real.tanh (tanhSectorLower M) 1 (Set.Icc (-M) M) := by
  intro ν ⟨hν1, hν2⟩; rcases eq_or_lt_of_le (show 0 ≤ M by linarith) with rfl | hMpos
  · obtain rfl : ν = 0 := by linarith
    simp
  · rw [tanhSectorLower_of_pos hMpos]; rcases lt_trichotomy ν 0 with hneg | rfl | hpos
    · have hu_pos : 0 < -ν := neg_pos.mpr hneg
      have hlo := (le_div_iff₀ hu_pos).mp (antitoneOn_tanh_div_Ioi hu_pos hMpos (by linarith))
      have heq : (Real.tanh ν - Real.tanh M / M * ν) * (1 * ν - Real.tanh ν) =
          (Real.tanh (-ν) - Real.tanh M / M * (-ν)) * ((-ν) - Real.tanh (-ν)) := by
        rw [Real.tanh_neg]; ring
      rw [heq]; exact mul_nonneg (sub_nonneg.mpr hlo)
        (sub_nonneg.mpr (tanh_lt_self_of_pos hu_pos).le)
    · simp
    · have hlo := (le_div_iff₀ hpos).mp (antitoneOn_tanh_div_Ioi hpos hMpos hν2)
      exact mul_nonneg (sub_nonneg.mpr hlo)
        (sub_nonneg.mpr (by simpa only [one_mul] using (tanh_lt_self_of_pos hpos).le))
/-- Strict negativity of `literalLocalSectorExpr` at $\nu = 1 / 2 \in [-1, 1]$ for $m = \tanh 1$,
$r = 1$, while `InScalarSector`, `InVectorSector`, and `sectorQuadMatrix` hold strictly. -/
theorem counterexample_literal_local_sc_matrix :
    let m : Fin 1 → ℝ := fun _ ↦ Real.tanh 1; let r : Fin 1 → ℝ := fun _ ↦ 1
    let ν : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    ν 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ InScalarSector Real.tanh (m 0) (r 0) (Set.Icc (-1) 1) ∧
      InVectorSector Real.tanh m r (fun _ ↦ -1) (fun _ ↦ 1) ∧
      0 < dotProduct (Sum.elim ν (NeuralNetwork.multidimAct Real.tanh ν))
        (sectorQuadMatrix m r *ᵥ Sum.elim ν (NeuralNetwork.multidimAct Real.tanh ν)) ∧
      literalLocalSectorExpr Real.tanh m r ν < 0 := by
  dsimp only
  have hm1 : tanhSectorLower 1 = Real.tanh 1 := by rw [tanhSectorLower_of_pos one_pos, div_one]
  have hsc : InScalarSector Real.tanh (Real.tanh 1) 1 (Set.Icc (-1) 1) :=
    hm1 ▸ inScalarSector_tanh_tanhSectorLower 1
  have hanti : Real.tanh 1 / 1 < Real.tanh (1 / 2) / (1 / 2) :=
    strictAntiOn_tanh_div_Ioi (by norm_num : (0 : ℝ) < 1 / 2) one_pos (by norm_num)
  have hhi : Real.tanh (1 / 2) < 1 * (1 / 2 : ℝ) := by
    simpa only [one_mul] using tanh_lt_self_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨⟨by norm_num, by norm_num⟩, hsc, inVectorSector_of_coordwise fun _ ↦ hsc, ?_, ?_⟩
  · rw [sectorQuadMatrix_quadForm_eq, dotProduct_sector_eq_sum, Fin.sum_univ_one,
      NeuralNetwork.multidimAct_apply]
    nlinarith
  · rw [literalLocalSectorExpr_def, dotProduct, Fin.sum_univ_one]
    simp only [Pi.sub_apply, NeuralNetwork.multidimAct_apply, Matrix.mulVec_diagonal]; nlinarith
/-- For any valid scalar sector slopes $m_0 \le r_0$ of $\tanh$ on $[-1, 1]$, evaluating
`literalLocalSectorExpr` at $\nu = 1 / 2 \in [-1, 1]$ yields a strictly negative value. -/
theorem not_literalLocalSectorExpr_nonneg_of_inScalarSector_tanh {m r : Fin 1 → ℝ}
    (hmr : m 0 ≤ r 0) (hsc : InScalarSector Real.tanh (m 0) (r 0) (Set.Icc (-1) 1)) :
    let ν : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    ν 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ literalLocalSectorExpr Real.tanh m r ν < 0 := by
  dsimp only
  have h1 := (inScalarSector_iff.mp hsc) 1 ⟨by norm_num, by norm_num⟩
  have h4 := (inScalarSector_iff.mp hsc) (1 / 4) ⟨by norm_num, by norm_num⟩
  have hanti1 : Real.tanh 1 / 1 < Real.tanh (1 / 2) / (1 / 2) :=
    strictAntiOn_tanh_div_Ioi (by norm_num : (0 : ℝ) < 1 / 2) one_pos (by norm_num)
  have hanti2 : Real.tanh (1 / 2) / (1 / 2) < Real.tanh (1 / 4) / (1 / 4) :=
    strictAntiOn_tanh_div_Ioi (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
  have hm_le : m 0 ≤ Real.tanh 1 := by nlinarith
  have hr_ge : 4 * Real.tanh (1 / 4) ≤ r 0 := by nlinarith
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [literalLocalSectorExpr_def, dotProduct, Fin.sum_univ_one]
  simp only [Pi.sub_apply, NeuralNetwork.multidimAct_apply, Matrix.mulVec_diagonal]; nlinarith
/-- State hypercube $\{Z \in \mathbb{R}^{n_0} \mid \forall i, \underline{Z}_i \le Z_i \le
\overline{Z}_i\}$. -/
def hypercubeSet {n₀ : ℕ} (zMin zMax : Fin n₀ → ℝ) : Set (Fin n₀ → ℝ) :=
  {Z | ∀ i, zMin i ≤ Z i ∧ Z i ≤ zMax i}
theorem hypercubeSet_def {n₀ : ℕ} (zMin zMax : Fin n₀ → ℝ) :
    hypercubeSet zMin zMax = {Z | ∀ i, zMin i ≤ Z i ∧ Z i ≤ zMax i} := by rfl
@[simp, grind =] theorem mem_hypercubeSet_iff {n₀ : ℕ} {zMin zMax Z : Fin n₀ → ℝ} :
    Z ∈ hypercubeSet zMin zMax ↔ ∀ i, zMin i ≤ Z i ∧ Z i ≤ zMax i := by rfl
/-- Symmetric polyhedral state constraint set $\{Z \mid \forall i, -s_i \le (S Z)_i \le s_i\}$. -/
def symmetricPolytope {n_z n₀ : ℕ} (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ) :
    Set (Fin n₀ → ℝ) := {Z | ∀ i, -s i ≤ (S *ᵥ Z) i ∧ (S *ᵥ Z) i ≤ s i}
theorem symmetricPolytope_def {n_z n₀ : ℕ} (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ) :
    symmetricPolytope S s = {Z | ∀ i, -s i ≤ (S *ᵥ Z) i ∧ (S *ᵥ Z) i ≤ s i} := by rfl
@[simp, grind =] theorem mem_symmetricPolytope_iff {n_z n₀ : ℕ}
    {S : Matrix (Fin n_z) (Fin n₀) ℝ} {s : Fin n_z → ℝ} {Z : Fin n₀ → ℝ} :
    Z ∈ symmetricPolytope S s ↔ ∀ i, -s i ≤ (S *ᵥ Z) i ∧ (S *ᵥ Z) i ≤ s i := by rfl
theorem symmetricPolytope_one_eq_hypercubeSet {n₀ : ℕ} (s : Fin n₀ → ℝ) :
    symmetricPolytope (1 : Matrix (Fin n₀) (Fin n₀) ℝ) s = hypercubeSet (-s) s := by ext Z; simp
private lemma min_le_mul_and_mul_le_max {a b x : ℝ} (c : ℝ) (hx1 : a ≤ x) (hx2 : x ≤ b) :
    min (c * a) (c * b) ≤ c * x ∧ c * x ≤ max (c * a) (c * b) := by
  rcases le_total 0 c with hc | hc
  · have h1 := mul_le_mul_of_nonneg_left hx1 hc; have h2 := mul_le_mul_of_nonneg_left hx2 hc
    exact ⟨(min_eq_left (h1.trans h2)).symm ▸ h1, (max_eq_right (h1.trans h2)).symm ▸ h2⟩
  · have h1 := mul_le_mul_of_nonpos_left hx2 hc; have h2 := mul_le_mul_of_nonpos_left hx1 hc
    exact ⟨(min_eq_right (h1.trans h2)).symm ▸ h1, (max_eq_left (h1.trans h2)).symm ▸ h2⟩
private lemma max_abs_min_max_mul_le (c a b : ℝ) :
    max |min (c * a) (c * b)| |max (c * a) (c * b)| ≤ |c| * max |a| |b| := by
  have ha : |c * a| ≤ |c| * max |a| |b| :=
    (abs_mul c a).le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
  have hb : |c * b| ≤ |c| * max |a| |b| :=
    (abs_mul c b).le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
  refine max_le ?_ ?_
  · rcases min_choice (c * a) (c * b) with h | h <;> rw [h] <;> assumption
  · rcases max_choice (c * a) (c * b) with h | h <;> rw [h] <;> assumption
namespace IsolatedController
section IntervalBounds
variable {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
/-- Forward-propagated lower and upper pre-activation bounds over `hypercubeSet zMin zMax`. -/
def preActInterval (zMin zMax : Fin n₀ → ℝ) (i : Fin nφ) : ℝ × ℝ :=
  let loZ := ∑ k : Fin n₀, min (ic.Nvz i k * zMin k) (ic.Nvz i k * zMax k)
  let hiZ := ∑ k : Fin n₀, max (ic.Nvz i k * zMin k) (ic.Nvz i k * zMax k)
  let loW := ∑ j : Fin i.1, min
    (ic.Nvw i ⟨j.1, j.2.trans i.2⟩ * ic.φ (preActInterval zMin zMax ⟨j.1, j.2.trans i.2⟩).1)
    (ic.Nvw i ⟨j.1, j.2.trans i.2⟩ * ic.φ (preActInterval zMin zMax ⟨j.1, j.2.trans i.2⟩).2)
  let hiW := ∑ j : Fin i.1, max
    (ic.Nvw i ⟨j.1, j.2.trans i.2⟩ * ic.φ (preActInterval zMin zMax ⟨j.1, j.2.trans i.2⟩).1)
    (ic.Nvw i ⟨j.1, j.2.trans i.2⟩ * ic.φ (preActInterval zMin zMax ⟨j.1, j.2.trans i.2⟩).2)
  (loZ + loW + ic.Nvb i, hiZ + hiW + ic.Nvb i)
termination_by i.1
decreasing_by all_goals exact j.2
theorem preActInterval_def (zMin zMax : Fin n₀ → ℝ) (i : Fin nφ) :
    ic.preActInterval zMin zMax i =
      let loZ := ∑ k : Fin n₀, min (ic.Nvz i k * zMin k) (ic.Nvz i k * zMax k)
      let hiZ := ∑ k : Fin n₀, max (ic.Nvz i k * zMin k) (ic.Nvz i k * zMax k)
      let loW := ∑ j : Fin i.1,
        let b := ic.preActInterval zMin zMax ⟨j.1, j.2.trans i.2⟩
        min (ic.Nvw i ⟨j.1, j.2.trans i.2⟩ * ic.φ b.1) (ic.Nvw i ⟨j.1, j.2.trans i.2⟩ * ic.φ b.2)
      let hiW := ∑ j : Fin i.1,
        let b := ic.preActInterval zMin zMax ⟨j.1, j.2.trans i.2⟩
        max (ic.Nvw i ⟨j.1, j.2.trans i.2⟩ * ic.φ b.1) (ic.Nvw i ⟨j.1, j.2.trans i.2⟩ * ic.φ b.2)
      (loZ + loW + ic.Nvb i, hiZ + hiW + ic.Nvb i) := by
  exact preActInterval.eq_1 ic zMin zMax i
/-- Forward-propagated interval lower bound $\underline{\nu} \in \mathbb{R}^{n_\phi}$. -/
def preActLower (zMin zMax : Fin n₀ → ℝ) (i : Fin nφ) : ℝ := (ic.preActInterval zMin zMax i).1
theorem preActLower_def (zMin zMax : Fin n₀ → ℝ) (i : Fin nφ) :
    ic.preActLower zMin zMax i = (ic.preActInterval zMin zMax i).1 := by rfl
/-- Forward-propagated interval upper bound $\overline{\nu} \in \mathbb{R}^{n_\phi}$. -/
def preActUpper (zMin zMax : Fin n₀ → ℝ) (i : Fin nφ) : ℝ := (ic.preActInterval zMin zMax i).2
theorem preActUpper_def (zMin zMax : Fin n₀ → ℝ) (i : Fin nφ) :
    ic.preActUpper zMin zMax i = (ic.preActInterval zMin zMax i).2 := by rfl
theorem preActLower_le_preActUpper (zMin zMax : Fin n₀ → ℝ) (i : Fin nφ) :
    ic.preActLower zMin zMax i ≤ ic.preActUpper zMin zMax i := by
  rw [preActLower_def, preActUpper_def, preActInterval_def]
  exact add_le_add_left (add_le_add (Finset.sum_le_sum fun _ _ ↦ min_le_max)
    (Finset.sum_le_sum fun _ _ ↦ min_le_max)) _
/-- Forward interval arithmetic soundness over `hypercubeSet zMin zMax`. -/
theorem preAct_mem_bounds (htri : IsStrictLowerTriangular ic.Nvw) (hφ : Monotone ic.φ)
    {zMin zMax Z : Fin n₀ → ℝ} (hZ : Z ∈ hypercubeSet zMin zMax) (i : Fin nφ) :
    ic.preActLower zMin zMax i ≤ ic.preAct htri Z i ∧
      ic.preAct htri Z i ≤ ic.preActUpper zMin zMax i := by
  rw [mem_hypercubeSet_iff] at hZ
  induction hlt : i.1 using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    rw [ic.preAct_apply_eq_sum_lt htri Z i, Matrix.mulVec, dotProduct,
      preActLower_def, preActUpper_def, preActInterval_def]
    exact ⟨add_le_add_left (add_le_add
      (Finset.sum_le_sum fun k _ ↦ (min_le_mul_and_mul_le_max (ic.Nvz i k) (hZ k).1 (hZ k).2).1)
      (Finset.sum_le_sum fun j _ ↦ by
        have hj := ih j.1 (hlt ▸ j.2) ⟨j.1, j.2.trans i.2⟩ rfl
        exact (min_le_mul_and_mul_le_max _ (hφ hj.1) (hφ hj.2)).1)) _,
      add_le_add_left (add_le_add
        (Finset.sum_le_sum fun k _ ↦ (min_le_mul_and_mul_le_max (ic.Nvz i k) (hZ k).1 (hZ k).2).2)
        (Finset.sum_le_sum fun j _ ↦ by
          have hj := ih j.1 (hlt ▸ j.2) ⟨j.1, j.2.trans i.2⟩ rfl
          exact (min_le_mul_and_mul_le_max _ (hφ hj.1) (hφ hj.2)).2)) _⟩
/-- Recursive absolute-value bound on pre-activation intervals when `ic.Nvb = 0`. -/
def preActRadiusBound (zBound : Fin n₀ → ℝ) (i : Fin nφ) : ℝ :=
  (∑ k : Fin n₀, |ic.Nvz i k| * |zBound k|) +
    ∑ j : Fin i.1, |ic.Nvw i ⟨j.1, j.2.trans i.2⟩| * preActRadiusBound zBound ⟨j.1, j.2.trans i.2⟩
termination_by i.1
decreasing_by exact j.2
theorem preActRadiusBound_def (zBound : Fin n₀ → ℝ) (i : Fin nφ) :
    ic.preActRadiusBound zBound i = (∑ k : Fin n₀, |ic.Nvz i k| * |zBound k|) +
      ∑ j : Fin i.1, |ic.Nvw i ⟨j.1, j.2.trans i.2⟩| *
        ic.preActRadiusBound zBound ⟨j.1, j.2.trans i.2⟩ := by
  exact preActRadiusBound.eq_1 ic zBound i
/-- Symmetric interval radius bound when `ic.Nvb = 0` and $|\varphi(x)| \le |x|$. -/
theorem max_abs_preActBounds_le_radiusBound (hvb : ic.Nvb = 0) (hφ : ∀ x, |ic.φ x| ≤ |x|)
    (zBound : Fin n₀ → ℝ) (i : Fin nφ) :
    max |ic.preActLower (-zBound) zBound i| |ic.preActUpper (-zBound) zBound i| ≤
      ic.preActRadiusBound zBound i := by
  induction hlt : i.1 using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    have hvb_i : ic.Nvb i = 0 := by rw [hvb]; rfl
    rw [preActLower_def, preActUpper_def, preActInterval_def, preActRadiusBound_def]
    dsimp only; rw [hvb_i, add_zero, add_zero]
    have hZ : ∀ k : Fin n₀, max |min (ic.Nvz i k * ((-zBound) k)) (ic.Nvz i k * zBound k)|
        |max (ic.Nvz i k * ((-zBound) k)) (ic.Nvz i k * zBound k)| ≤ |ic.Nvz i k| * |zBound k| :=
      fun k ↦ by simpa only [Pi.neg_apply, abs_neg, max_self] using
        max_abs_min_max_mul_le (ic.Nvz i k) (-zBound k) (zBound k)
    have hW : ∀ j : Fin i.1,
        let j' : Fin nφ := ⟨j.1, j.2.trans i.2⟩; let bnd := ic.preActInterval (-zBound) zBound j'
        max |min (ic.Nvw i j' * ic.φ bnd.1) (ic.Nvw i j' * ic.φ bnd.2)|
          |max (ic.Nvw i j' * ic.φ bnd.1) (ic.Nvw i j' * ic.φ bnd.2)| ≤
          |ic.Nvw i j'| * ic.preActRadiusBound zBound j' := fun j ↦
      (max_abs_min_max_mul_le _ _ _).trans (mul_le_mul_of_nonneg_left
        ((max_le ((hφ _).trans (le_max_left _ _)) ((hφ _).trans (le_max_right _ _))).trans
          (ih j.1 (hlt ▸ j.2) ⟨j.1, j.2.trans i.2⟩ rfl)) (abs_nonneg _))
    have hsum {α : Type} (s : Finset α) (f g : α → ℝ) (hf : ∀ x ∈ s, |f x| ≤ g x) :
        |∑ x ∈ s, f x| ≤ ∑ x ∈ s, g x :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hf)
    exact max_le
      ((abs_add_le _ _).trans (add_le_add (hsum _ _ _ fun k _ ↦ (le_max_left _ _).trans (hZ k))
        (hsum _ _ _ fun j _ ↦ (le_max_left _ _).trans (hW j))))
      ((abs_add_le _ _).trans (add_le_add (hsum _ _ _ fun k _ ↦ (le_max_right _ _).trans (hZ k))
        (hsum _ _ _ fun j _ ↦ (le_max_right _ _).trans (hW j))))
/-- Linear norm bound $\max(|\underline{\nu}_i|, |\overline{\nu}_i|) \le C \|z_b\|$. -/
theorem exists_max_abs_preActBounds_le_norm (hvb : ic.Nvb = 0) (hφ : ∀ x, |ic.φ x| ≤ |x|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (zBound : Fin n₀ → ℝ) (i : Fin nφ),
      max |ic.preActLower (-zBound) zBound i| |ic.preActUpper (-zBound) zBound i| ≤
        C * ‖zBound‖ := by
  let ones : Fin n₀ → ℝ := fun _ ↦ 1
  have hscale : ∀ (zBound : Fin n₀ → ℝ) (i : Fin nφ),
      ic.preActRadiusBound zBound i ≤ ic.preActRadiusBound ones i * ‖zBound‖ := by
    intro zBound i; induction hlt : i.1 using Nat.strong_induction_on generalizing i with
    | ind m ih =>
      rw [preActRadiusBound_def, preActRadiusBound_def, add_mul, Finset.sum_mul, Finset.sum_mul]
      refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
      · simp only [ones, abs_one, mul_one]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm zBound k) (abs_nonneg _)
      · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ih j.1 (hlt ▸ j.2) _ rfl) (abs_nonneg _)
  have hnn : ∀ i : Fin nφ, 0 ≤ ic.preActRadiusBound ones i := by
    intro i; induction hlt : i.1 using Nat.strong_induction_on generalizing i with
    | ind m ih =>
      rw [preActRadiusBound_def]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (ih j.1 (hlt ▸ j.2) _ rfl))
  exact ⟨∑ i : Fin nφ, ic.preActRadiusBound ones i, Finset.sum_nonneg fun i _ ↦ hnn i,
    fun zBound i ↦ (ic.max_abs_preActBounds_le_radiusBound hvb hφ zBound i).trans
      ((hscale zBound i).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)) (norm_nonneg zBound)))⟩
end IntervalBounds
end IsolatedController
/-- Vector of lower sector slopes $m_{\phi,i}$ from pre-activation interval endpoints. -/
noncomputable def tanhSectorLowerVec {nφ : ℕ} (νMin νMax : Fin nφ → ℝ) : Fin nφ → ℝ :=
  fun i ↦ tanhSectorLower (max |νMin i| |νMax i|)
theorem tanhSectorLowerVec_def {nφ : ℕ} (νMin νMax : Fin nφ → ℝ) :
    tanhSectorLowerVec νMin νMax = fun i ↦ tanhSectorLower (max |νMin i| |νMax i|) := by rfl
@[simp, grind =] theorem tanhSectorLowerVec_apply {nφ : ℕ} (νMin νMax : Fin nφ → ℝ) (i : Fin nφ) :
    tanhSectorLowerVec νMin νMax i = tanhSectorLower (max |νMin i| |νMax i|) := by rfl
/-- Vector of upper sector slopes $r_{\phi,i} = 1$ for $\tanh$. -/
def tanhSectorUpperVec (nφ : ℕ) : Fin nφ → ℝ := fun _ ↦ 1
theorem tanhSectorUpperVec_def (nφ : ℕ) : tanhSectorUpperVec nφ = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem tanhSectorUpperVec_apply (nφ : ℕ) (i : Fin nφ) :
    tanhSectorUpperVec nφ i = 1 := by rfl
/-- Coordinatewise scalar sector inclusion of $\tanh$ on $[\nu_{\min,i}, \nu_{\max,i}]$. -/
theorem inScalarSector_tanh_coordwise {nφ : ℕ} (νMin νMax : Fin nφ → ℝ) (i : Fin nφ) :
    InScalarSector Real.tanh (tanhSectorLowerVec νMin νMax i) (tanhSectorUpperVec nφ i)
      (Set.Icc (νMin i) (νMax i)) := by
  rw [tanhSectorLowerVec_apply, tanhSectorUpperVec_apply]
  exact fun x ⟨hx1, hx2⟩ ↦ inScalarSector_tanh_tanhSectorLower (max |νMin i| |νMax i|) x
    ⟨neg_le.mp (((neg_le_neg hx1).trans (neg_le_abs _)).trans (le_max_left _ _)),
      (hx2.trans (le_abs_self _)).trans (le_max_right _ _)⟩
/-- Existence of positive local sector slopes $(m_\phi, r_\phi)$ on `hypercubeSet zMin zMax`. -/
theorem lemma_sector_condition {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (hφ : ic.φ = Real.tanh) (zMin zMax : Fin n₀ → ℝ) :
    ∃ mφ rφ : Fin nφ → ℝ,
      mφ = tanhSectorLowerVec (ic.preActLower zMin zMax) (ic.preActUpper zMin zMax) ∧
      rφ = tanhSectorUpperVec nφ ∧ (∀ i, 0 < mφ i ∧ mφ i < rφ i) ∧
      InVectorSector ic.φ mφ rφ (ic.preActLower zMin zMax) (ic.preActUpper zMin zMax) ∧
      ∀ Z ∈ hypercubeSet zMin zMax,
        (∀ i, 0 ≤ (ic.postAct htri Z i - mφ i * ic.preAct htri Z i) *
          (rφ i * ic.preAct htri Z i - ic.postAct htri Z i)) ∧
        0 ≤ dotProduct (Sum.elim (ic.preAct htri Z) (ic.postAct htri Z))
          (sectorQuadMatrix mφ rφ *ᵥ Sum.elim (ic.preAct htri Z) (ic.postAct htri Z)) := by
  let νMin := ic.preActLower zMin zMax; let νMax := ic.preActUpper zMin zMax
  let mφ := tanhSectorLowerVec νMin νMax; let rφ := tanhSectorUpperVec nφ
  have hvec : InVectorSector ic.φ mφ rφ νMin νMax := by
    rw [hφ]; exact inVectorSector_of_coordwise (inScalarSector_tanh_coordwise νMin νMax)
  refine ⟨mφ, rφ, rfl, rfl, fun _ ↦ ⟨by simp [mφ, tanhSectorLower_pos],
    by simp [mφ, rφ, tanhSectorLower_lt_one]⟩, hvec, fun Z hZ ↦ ?_⟩
  have hbnd := ic.preAct_mem_bounds htri (hφ ▸ Real.tanh_strictMono.monotone) hZ
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [ic.postAct_eq_multidimAct htri Z, NeuralNetwork.multidimAct_apply, hφ]
    exact (inScalarSector_iff.mp (inScalarSector_tanh_coordwise νMin νMax i))
      (ic.preAct htri Z i) (hbnd i)
  · rw [sectorQuadMatrix_quadForm_eq, ic.postAct_eq_multidimAct htri Z]
    exact mul_nonneg zero_le_two ((inVectorSector_iff.mp hvec) (ic.preAct htri Z) hbnd)
/-- Feedforward specialization of `lemma_sector_condition` for $\varphi = \tanh$. -/
theorem FeedforwardController.lemma_sector_condition {n₀ nᵤ ℓ : ℕ}
    (nn : FeedforwardController n₀ nᵤ ℓ) (hφ : nn.φ = Real.tanh) (zMin zMax : Fin n₀ → ℝ) :
    ∃ mφ rφ : Fin nn.totalNeurons → ℝ,
      mφ = tanhSectorLowerVec (nn.toIsolated.preActLower zMin zMax)
        (nn.toIsolated.preActUpper zMin zMax) ∧
      rφ = tanhSectorUpperVec nn.totalNeurons ∧ (∀ i, 0 < mφ i ∧ mφ i < rφ i) ∧
      InVectorSector nn.φ mφ rφ (nn.toIsolated.preActLower zMin zMax)
        (nn.toIsolated.preActUpper zMin zMax) ∧
      ∀ Z ∈ hypercubeSet zMin zMax,
        (∀ i, 0 ≤ (nn.stackedPostAct Z i - mφ i * nn.stackedPreAct Z i) *
          (rφ i * nn.stackedPreAct Z i - nn.stackedPostAct Z i)) ∧
        0 ≤ dotProduct (Sum.elim (nn.stackedPreAct Z) (nn.stackedPostAct Z))
          (sectorQuadMatrix mφ rφ *ᵥ Sum.elim (nn.stackedPreAct Z) (nn.stackedPostAct Z)) := by
  simpa only [nn.toIsolated_φ, nn.toIsolated_preAct_eq, nn.toIsolated_postAct_eq] using
    Papers.arxiv_2511_11997.lemma_sector_condition nn.toIsolated
      nn.isStrictLowerTriangular_toIsolated (nn.toIsolated_φ.trans hφ) zMin zMax

/-! ### Loop Transformation and Sector Normalization -/

/-- Linear interconnection block $N$ of a zero-bias or equilibrium-translated controller. -/
@[ext] structure LinearIsolatedBlock (n₀ nᵤ nφ : ℕ) where
  /-- Direct state-to-control matrix $N_{uz} \in \mathbb{R}^{n_u \times n_0}$. -/
  Nuz : Matrix (Fin nᵤ) (Fin n₀) ℝ
  /-- Post-activation-to-control matrix $N_{u\omega} \in \mathbb{R}^{n_u \times n_\phi}$. -/
  Nuw : Matrix (Fin nᵤ) (Fin nφ) ℝ
  /-- State-to-pre-activation matrix $N_{\nu z} \in \mathbb{R}^{n_\phi \times n_0}$. -/
  Nvz : Matrix (Fin nφ) (Fin n₀) ℝ
  /-- Post-to-pre-activation matrix $N_{\nu\omega} \in \mathbb{R}^{n_\phi \times n_\phi}$. -/
  Nvw : Matrix (Fin nφ) (Fin nφ) ℝ
namespace IsolatedController
section LinearBlock
variable {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
/-- Underlying linear interconnection block of an `IsolatedController`. -/
def linearBlock : LinearIsolatedBlock n₀ nᵤ nφ := ⟨ic.Nuz, ic.Nuw, ic.Nvz, ic.Nvw⟩
theorem linearBlock_def : ic.linearBlock = ⟨ic.Nuz, ic.Nuw, ic.Nvz, ic.Nvw⟩ := by rfl
@[simp, grind =] theorem linearBlock_Nuz : ic.linearBlock.Nuz = ic.Nuz := by rfl
@[simp, grind =] theorem linearBlock_Nuw : ic.linearBlock.Nuw = ic.Nuw := by rfl
@[simp, grind =] theorem linearBlock_Nvz : ic.linearBlock.Nvz = ic.Nvz := by rfl
@[simp, grind =] theorem linearBlock_Nvw : ic.linearBlock.Nvw = ic.Nvw := by rfl
end LinearBlock
/-- Equilibrium subtraction cancels biases, reducing `IsIsolatedResponse` to `ic.linearBlock`. -/
theorem linearBlock_sub_eq_of_isIsolatedResponse {n₀ nᵤ nφ : ℕ}
    {ic : IsolatedController n₀ nᵤ nφ} {Z ZStar : Fin n₀ → ℝ} {u uStar : Fin nᵤ → ℝ}
    {ν νStar ω ωStar : Fin nφ → ℝ}
    (h : IsIsolatedResponse ic Z u ν ω) (hStar : IsIsolatedResponse ic ZStar uStar νStar ωStar) :
    u - uStar = ic.linearBlock.Nuz *ᵥ (Z - ZStar) + ic.linearBlock.Nuw *ᵥ (ω - ωStar) ∧
      ν - νStar = ic.linearBlock.Nvz *ᵥ (Z - ZStar) + ic.linearBlock.Nvw *ᵥ (ω - ωStar) := by
  rw [isIsolatedResponse_iff_eqs] at h hStar
  rcases h, hStar with ⟨⟨hu, hν, -⟩, ⟨huS, hνS, -⟩⟩
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
    simp only [hu, huS, hν, hνS, linearBlock_Nuz, linearBlock_Nuw, linearBlock_Nvz,
      linearBlock_Nvw, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply] <;> ring
end IsolatedController
/-- Combined $(n_u + n_\phi) \times (n_0 + n_\phi)$ block matrix of a `LinearIsolatedBlock`. -/
def LinearIsolatedBlock.combinedMatrix {n₀ nᵤ nφ : ℕ} (N : LinearIsolatedBlock n₀ nᵤ nφ) :
    Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ := Matrix.fromBlocks N.Nuz N.Nuw N.Nvz N.Nvw
theorem LinearIsolatedBlock.combinedMatrix_def {n₀ nᵤ nφ : ℕ} (N : LinearIsolatedBlock n₀ nᵤ nφ) :
    N.combinedMatrix = Matrix.fromBlocks N.Nuz N.Nuw N.Nvz N.Nvw := by rfl
/-- Loop-transformed linear controller block $\tilde{N}$ coupling $(Z, x_\phi)$ to $(u, \nu)$. -/
@[ext] structure NormalizedControllerBlock (n₀ nᵤ nφ : ℕ) where
  /-- Transformed state-to-control matrix $\tilde{N}_{uz} \in \mathbb{R}^{n_u \times n_0}$. -/
  tildeNuz : Matrix (Fin nᵤ) (Fin n₀) ℝ
  /-- Transformed normalized-nonlinearity-to-control matrix $\tilde{N}_{ux}$. -/
  tildeNux : Matrix (Fin nᵤ) (Fin nφ) ℝ
  /-- Transformed state-to-pre-activation matrix $\tilde{N}_{\nu z}$. -/
  tildeNvz : Matrix (Fin nφ) (Fin n₀) ℝ
  /-- Transformed normalized-nonlinearity-to-pre-activation matrix $\tilde{N}_{\nu x}$. -/
  tildeNvx : Matrix (Fin nφ) (Fin nφ) ℝ
namespace NormalizedControllerBlock
variable {n₀ nᵤ nφ : ℕ} (B : NormalizedControllerBlock n₀ nᵤ nφ)
/-- Combined $(n_u + n_\phi) \times (n_0 + n_\phi)$ block matrix $\tilde{N}$. -/
def tildeN : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ :=
  Matrix.fromBlocks B.tildeNuz B.tildeNux B.tildeNvz B.tildeNvx
theorem tildeN_def :
    B.tildeN = Matrix.fromBlocks B.tildeNuz B.tildeNux B.tildeNvz B.tildeNvx := by rfl
@[simp, grind =] theorem tildeN_mulVec_sumElim (Z : Fin n₀ → ℝ) (x : Fin nφ → ℝ) :
    B.tildeN *ᵥ Sum.elim Z x =
      Sum.elim (B.tildeNuz *ᵥ Z + B.tildeNux *ᵥ x) (B.tildeNvz *ᵥ Z + B.tildeNvx *ᵥ x) := by
  rw [B.tildeN_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
end NormalizedControllerBlock
section SectorScaling
variable {nφ : ℕ} (m r : Fin nφ → ℝ)
/-- Diagonal sector-center matrix $\alpha = (M_\phi + R_\phi) / 2$. -/
noncomputable def sectorCenter : Matrix (Fin nφ) (Fin nφ) ℝ :=
  Matrix.diagonal fun i ↦ (m i + r i) / 2
theorem sectorCenter_def : sectorCenter m r = Matrix.diagonal fun i ↦ (m i + r i) / 2 := by rfl
@[simp, grind =] theorem sectorCenter_mulVec_apply (ν : Fin nφ → ℝ) (i : Fin nφ) :
    (sectorCenter m r *ᵥ ν) i = (m i + r i) / 2 * ν i := by
  rw [sectorCenter_def, Matrix.mulVec_diagonal]
/-- Diagonal sector-radius matrix $\beta = (R_\phi - M_\phi) / 2$. -/
noncomputable def sectorRadius : Matrix (Fin nφ) (Fin nφ) ℝ :=
  Matrix.diagonal fun i ↦ (r i - m i) / 2
theorem sectorRadius_def : sectorRadius m r = Matrix.diagonal fun i ↦ (r i - m i) / 2 := by rfl
@[simp, grind =] theorem sectorRadius_mulVec_apply (x : Fin nφ → ℝ) (i : Fin nφ) :
    (sectorRadius m r *ᵥ x) i = (r i - m i) / 2 * x i := by
  rw [sectorRadius_def, Matrix.mulVec_diagonal]
end SectorScaling
/-- Scalar normalized nonlinearity $(2\varphi(\nu) - (m + r)\nu) / (r - m)$. -/
noncomputable def normalizedScalarAct (φ : ℝ → ℝ) (m r ν : ℝ) : ℝ :=
  (2 * φ ν - (m + r) * ν) / (r - m)
theorem normalizedScalarAct_def (φ : ℝ → ℝ) (m r ν : ℝ) :
    normalizedScalarAct φ m r ν = (2 * φ ν - (m + r) * ν) / (r - m) := by rfl
/-- Coordinatewise normalized nonlinearity $\tilde{\phi}$ on $\mathbb{R}^{n_\phi}$. -/
noncomputable def normalizedVecAct (φ : ℝ → ℝ) {nφ : ℕ} (m r ν : Fin nφ → ℝ) : Fin nφ → ℝ :=
  fun i ↦ normalizedScalarAct φ (m i) (r i) (ν i)
theorem normalizedVecAct_def (φ : ℝ → ℝ) {nφ : ℕ} (m r ν : Fin nφ → ℝ) :
    normalizedVecAct φ m r ν = fun i ↦ normalizedScalarAct φ (m i) (r i) (ν i) := by rfl
@[simp, grind =] theorem normalizedVecAct_apply (φ : ℝ → ℝ) {nφ : ℕ} (m r ν : Fin nφ → ℝ)
    (i : Fin nφ) : normalizedVecAct φ m r ν i = normalizedScalarAct φ (m i) (r i) (ν i) := by rfl
section LoopTransformMap
variable {n₀ nᵤ nφ : ℕ} (N : LinearIsolatedBlock n₀ nᵤ nφ) (m r : Fin nφ → ℝ)
/-- Loop transformation mapping $\mathcal{F}(N)$ sending $(N, m, r)$ to $\tilde{N}$. -/
noncomputable def loopTransformMap : NormalizedControllerBlock n₀ nᵤ nφ where
  tildeNuz := N.Nuz + (N.Nuw * sectorCenter m r) * (1 - N.Nvw * sectorCenter m r)⁻¹ * N.Nvz
  tildeNux := N.Nuw * sectorRadius m r +
    (N.Nuw * sectorCenter m r) * (1 - N.Nvw * sectorCenter m r)⁻¹ * (N.Nvw * sectorRadius m r)
  tildeNvz := (1 - N.Nvw * sectorCenter m r)⁻¹ * N.Nvz
  tildeNvx := (1 - N.Nvw * sectorCenter m r)⁻¹ * (N.Nvw * sectorRadius m r)
theorem loopTransformMap_def : loopTransformMap N m r =
    { tildeNuz := N.Nuz + (N.Nuw * sectorCenter m r) * (1 - N.Nvw * sectorCenter m r)⁻¹ * N.Nvz
      tildeNux := N.Nuw * sectorRadius m r + (N.Nuw * sectorCenter m r) *
        (1 - N.Nvw * sectorCenter m r)⁻¹ * (N.Nvw * sectorRadius m r)
      tildeNvz := (1 - N.Nvw * sectorCenter m r)⁻¹ * N.Nvz
      tildeNvx := (1 - N.Nvw * sectorCenter m r)⁻¹ * (N.Nvw * sectorRadius m r) } := by rfl
@[simp, grind =] theorem loopTransformMap_tildeNuz : (loopTransformMap N m r).tildeNuz =
    N.Nuz + (N.Nuw * sectorCenter m r) * (1 - N.Nvw * sectorCenter m r)⁻¹ * N.Nvz := by rfl
@[simp, grind =] theorem loopTransformMap_tildeNux : (loopTransformMap N m r).tildeNux =
    N.Nuw * sectorRadius m r + (N.Nuw * sectorCenter m r) *
      (1 - N.Nvw * sectorCenter m r)⁻¹ * (N.Nvw * sectorRadius m r) := by rfl
@[simp, grind =] theorem loopTransformMap_tildeNvz : (loopTransformMap N m r).tildeNvz =
    (1 - N.Nvw * sectorCenter m r)⁻¹ * N.Nvz := by rfl
@[simp, grind =] theorem loopTransformMap_tildeNvx : (loopTransformMap N m r).tildeNvx =
    (1 - N.Nvw * sectorCenter m r)⁻¹ * (N.Nvw * sectorRadius m r) := by rfl
end LoopTransformMap
/-- When $N_{\nu\omega}$ is strictly lower triangular, $I - N_{\nu\omega}\alpha$ is invertible. -/
theorem isUnit_one_sub_C4_of_strictLowerTriangular {n₀ nᵤ nφ : ℕ}
    {N : LinearIsolatedBlock n₀ nᵤ nφ} (htri : IsStrictLowerTriangular N.Nvw)
    (m r : Fin nφ → ℝ) : IsUnit (1 - N.Nvw * sectorCenter m r) := by
  rw [sectorCenter_def]; exact (htri.mul_diagonal _).isUnit_one_sub
/-- Normalized sector multiplier matrix $Q_2(\lambda) = \mathrm{diag}(\Lambda, -\Lambda)$. -/
def normalizedSectorMatrix {nφ : ℕ} (lam : Fin nφ → ℝ) :
    Matrix (Fin nφ ⊕ Fin nφ) (Fin nφ ⊕ Fin nφ) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal lam) 0 0 (-Matrix.diagonal lam)
theorem normalizedSectorMatrix_def {nφ : ℕ} (lam : Fin nφ → ℝ) : normalizedSectorMatrix lam =
    Matrix.fromBlocks (Matrix.diagonal lam) 0 0 (-Matrix.diagonal lam) := by rfl
/-- Quadratic-form expansion of `normalizedSectorMatrix lam` on $(\nu, x)$. -/
theorem normalizedSectorMatrix_quadForm_eq {nφ : ℕ} (lam ν x : Fin nφ → ℝ) :
    dotProduct (Sum.elim ν x) (normalizedSectorMatrix lam *ᵥ Sum.elim ν x) =
      ∑ i : Fin nφ, lam i * ((ν i) ^ 2 - (x i) ^ 2) := by
  rw [normalizedSectorMatrix_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
    Matrix.neg_mulVec, Matrix.mulVec_diagonal, dotProduct, Pi.neg_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Algebraic identity for $\nu^2 - \tilde{\varphi}(\nu)^2$ when $m < r$. -/
theorem normalizedScalarAct_sector_identity (φ : ℝ → ℝ) {m r : ℝ} (hmr : m < r) (ν : ℝ) :
    ν ^ 2 - (normalizedScalarAct φ m r ν) ^ 2 =
      4 * ((φ ν - m * ν) * (r * ν - φ ν)) / (r - m) ^ 2 := by
  have hne : r - m ≠ 0 := sub_ne_zero.mpr hmr.ne'
  rw [normalizedScalarAct_def]; field_simp [hne]; ring
/-- Scalar $[-1, 1]$ bound $|\tilde{\varphi}(\nu)| \le |\nu|$ from a $[m, r]$ sector bound. -/
theorem abs_normalizedScalarAct_le_abs {φ : ℝ → ℝ} {m r ν : ℝ} (hmr : m < r)
    (hsec : 0 ≤ (φ ν - m * ν) * (r * ν - φ ν)) :
    |normalizedScalarAct φ m r ν| ≤ |ν| ∧
      0 ≤ (normalizedScalarAct φ m r ν - (-1) * ν) * (1 * ν - normalizedScalarAct φ m r ν) := by
  have hdiff : 0 ≤ ν ^ 2 - (normalizedScalarAct φ m r ν) ^ 2 := by
    rw [normalizedScalarAct_sector_identity φ hmr ν]
    exact div_nonneg (mul_nonneg (by norm_num) hsec) (sq_pos_of_pos (sub_pos.mpr hmr)).le
  exact ⟨sq_le_sq.mp (by linarith), by linarith [show (normalizedScalarAct φ m r ν - (-1) * ν) *
    (1 * ν - normalizedScalarAct φ m r ν) = ν ^ 2 - (normalizedScalarAct φ m r ν) ^ 2 by ring]⟩
/-- Vector $[-1, 1]$ sector bound and $Q_2(\lambda)$ inequality for `normalizedVecAct φ m r ν`. -/
theorem normalized_sector_quadForm_nonneg {φ : ℝ → ℝ} {nφ : ℕ} {m r ν : Fin nφ → ℝ}
    (hmr : ∀ i, m i < r i)
    (hsec : ∀ i, 0 ≤ (φ (ν i) - m i * ν i) * (r i * ν i - φ (ν i))) :
    let x := normalizedVecAct φ m r ν
    (∀ i, |x i| ≤ |ν i|) ∧ (∀ i, 0 ≤ (x i + ν i) * (ν i - x i)) ∧
      ∀ lam : Fin nφ → ℝ, (∀ i, 0 ≤ lam i) →
        0 ≤ dotProduct (Sum.elim ν x) (normalizedSectorMatrix lam *ᵥ Sum.elim ν x) := by
  dsimp only
  have hcoord : ∀ i, |normalizedVecAct φ m r ν i| ≤ |ν i| ∧
      0 ≤ (normalizedVecAct φ m r ν i + ν i) * (ν i - normalizedVecAct φ m r ν i) := fun i ↦ by
    rw [normalizedVecAct_apply]
    obtain ⟨habs, hprod⟩ := abs_normalizedScalarAct_le_abs (hmr i) (hsec i)
    exact ⟨habs, by simpa only [neg_one_mul, one_mul, sub_neg_eq_add] using hprod⟩
  refine ⟨fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2, fun lam hlam ↦ ?_⟩
  rw [normalizedSectorMatrix_quadForm_eq]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (by linarith [(hcoord i).2,
    show (ν i) ^ 2 - (normalizedVecAct φ m r ν i) ^ 2 =
      (normalizedVecAct φ m r ν i + ν i) * (ν i - normalizedVecAct φ m r ν i) by ring])
/-- Algebraic equivalence between the isolated controller and $\tilde{N} = \mathcal{F}(N)$. -/
theorem loopTransform_equiv {n₀ nᵤ nφ : ℕ} (N : LinearIsolatedBlock n₀ nᵤ nφ) (φ : ℝ → ℝ)
    {m r : Fin nφ → ℝ} (hmr : ∀ i, m i < r i) (hU : IsUnit (1 - N.Nvw * sectorCenter m r))
    (Z : Fin n₀ → ℝ) (u : Fin nᵤ → ℝ) (ν ω x : Fin nφ → ℝ) :
    ((ω = sectorRadius m r *ᵥ x + sectorCenter m r *ᵥ ν ∧ x = normalizedVecAct φ m r ν) ↔
      (ω = NeuralNetwork.multidimAct φ ν ∧ x = normalizedVecAct φ m r ν)) ∧
    (ω = sectorRadius m r *ᵥ x + sectorCenter m r *ᵥ ν →
      ((u = N.Nuz *ᵥ Z + N.Nuw *ᵥ ω ∧ ν = N.Nvz *ᵥ Z + N.Nvw *ᵥ ω) ↔
        (u = (loopTransformMap N m r).tildeNuz *ᵥ Z + (loopTransformMap N m r).tildeNux *ᵥ x ∧
          ν = (loopTransformMap N m r).tildeNvz *ᵥ Z +
            (loopTransformMap N m r).tildeNvx *ᵥ x))) := by
  have hnl_eq : sectorRadius m r *ᵥ normalizedVecAct φ m r ν + sectorCenter m r *ᵥ ν =
      NeuralNetwork.multidimAct φ ν := funext fun i ↦ by
    rw [Pi.add_apply, sectorRadius_mulVec_apply, sectorCenter_mulVec_apply,
      normalizedVecAct_apply, normalizedScalarAct_def, NeuralNetwork.multidimAct_apply]
    field_simp [sub_ne_zero.mpr (hmr i).ne']; ring
  refine ⟨⟨fun ⟨hω, hx⟩ ↦ ⟨by rw [hω, hx, hnl_eq], hx⟩,
    fun ⟨hω, hx⟩ ↦ ⟨by rw [hω, hx, hnl_eq.symm], hx⟩⟩, fun hω ↦ ?_⟩
  let A := 1 - N.Nvw * sectorCenter m r; have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hU
  have hν_equiv : ν = N.Nvz *ᵥ Z + N.Nvw *ᵥ ω ↔
      ν = (loopTransformMap N m r).tildeNvz *ᵥ Z + (loopTransformMap N m r).tildeNvx *ᵥ x := by
    have hsub : (ν = N.Nvz *ᵥ Z + N.Nvw *ᵥ ω) ↔
        A *ᵥ ν = N.Nvz *ᵥ Z + (N.Nvw * sectorRadius m r) *ᵥ x := by
      rw [hω, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp only [A, Matrix.sub_mulVec, Matrix.one_mulVec]
      constructor <;> intro h <;> ext i <;>
        have hi := congrFun h i <;> simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢ <;> linarith
    rw [hsub]; refine ⟨fun hAν ↦ ?_, fun hν_tilde ↦ ?_⟩
    · have hmul := congrArg (fun v ↦ A⁻¹ *ᵥ v) hAν
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← loopTransformMap_tildeNvz, ← loopTransformMap_tildeNvx] at hmul
    · have hmul := congrArg (fun v ↦ A *ᵥ v) hν_tilde
      rwa [loopTransformMap_tildeNvz, loopTransformMap_tildeNvx, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A hdet, Matrix.one_mul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A hdet, Matrix.one_mul] at hmul
  have hu_rhs : ∀ ν', N.Nuz *ᵥ Z + N.Nuw *ᵥ (sectorRadius m r *ᵥ x + sectorCenter m r *ᵥ ν') =
      N.Nuz *ᵥ Z + (N.Nuw * sectorRadius m r) *ᵥ x +
        (N.Nuw * sectorCenter m r) *ᵥ ν' := fun _ ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, add_assoc]
  have hu_tilde : N.Nuz *ᵥ Z + (N.Nuw * sectorRadius m r) *ᵥ x +
      (N.Nuw * sectorCenter m r) *ᵥ ((loopTransformMap N m r).tildeNvz *ᵥ Z +
        (loopTransformMap N m r).tildeNvx *ᵥ x) =
      (loopTransformMap N m r).tildeNuz *ᵥ Z + (loopTransformMap N m r).tildeNux *ᵥ x := by
    simp only [loopTransformMap_tildeNuz, loopTransformMap_tildeNux, loopTransformMap_tildeNvz,
      loopTransformMap_tildeNvx, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]; ext i; simp only [Pi.add_apply]; ring
  exact ⟨fun ⟨hu, hν⟩ ↦ ⟨by rw [hu, hω, hν_equiv.mp hν, hu_rhs, hu_tilde], hν_equiv.mp hν⟩,
    fun ⟨hu', hν'⟩ ↦ ⟨by rw [hu', hω, hν', hu_rhs, hu_tilde], hν_equiv.mpr hν'⟩⟩
/-- Loop transformation and $[-1, 1]$ sector normalization when $I - N_{\nu\omega}\alpha$ is
invertible. -/
theorem lemma_loop_transformation {n₀ nᵤ nφ : ℕ} (N : LinearIsolatedBlock n₀ nᵤ nφ)
    (φ : ℝ → ℝ) {m r : Fin nφ → ℝ} (hmr : ∀ i, m i < r i)
    (hU : IsUnit (1 - N.Nvw * sectorCenter m r)) :
    (∀ (Z : Fin n₀ → ℝ) (u : Fin nᵤ → ℝ) (ν : Fin nφ → ℝ),
      let ω := NeuralNetwork.multidimAct φ ν; let x := normalizedVecAct φ m r ν
      ω = sectorRadius m r *ᵥ x + sectorCenter m r *ᵥ ν ∧
      ((u = N.Nuz *ᵥ Z + N.Nuw *ᵥ ω ∧ ν = N.Nvz *ᵥ Z + N.Nvw *ᵥ ω) ↔
        Sum.elim u ν = (loopTransformMap N m r).tildeN *ᵥ Sum.elim Z x)) ∧
    (∀ ν : Fin nφ → ℝ, (∀ i, 0 ≤ (φ (ν i) - m i * ν i) * (r i * ν i - φ (ν i))) →
      let x := normalizedVecAct φ m r ν
      (∀ i, |x i| ≤ |ν i|) ∧ ∀ lam : Fin nφ → ℝ, (∀ i, 0 ≤ lam i) →
        0 ≤ dotProduct (Sum.elim ν x) (normalizedSectorMatrix lam *ᵥ Sum.elim ν x)) := by
  refine ⟨fun Z u ν ↦ ?_, fun ν hsec ↦
    ⟨(normalized_sector_quadForm_nonneg hmr hsec).1,
      (normalized_sector_quadForm_nonneg hmr hsec).2.2⟩⟩
  dsimp only; obtain ⟨hnl, hlin⟩ := loopTransform_equiv N φ hmr hU Z u ν
    (NeuralNetwork.multidimAct φ ν) (normalizedVecAct φ m r ν)
  have hω := (hnl.mpr ⟨rfl, rfl⟩).1; refine ⟨hω, (hlin hω).trans ?_⟩
  rw [NormalizedControllerBlock.tildeN_mulVec_sumElim]
  exact ⟨fun ⟨h1, h2⟩ ↦ congrArg₂ Sum.elim h1 h2, fun hsum ↦
    ⟨funext fun i ↦ by simpa using congrFun hsum (Sum.inl i),
      funext fun j ↦ by simpa using congrFun hsum (Sum.inr j)⟩⟩
/-- Strictly lower triangular specialization of `lemma_loop_transformation` with $m_i < r_i$. -/
theorem lemma_loop_transformation_of_strictLowerTriangular {n₀ nᵤ nφ : ℕ}
    (N : LinearIsolatedBlock n₀ nᵤ nφ) (htri : IsStrictLowerTriangular N.Nvw)
    (φ : ℝ → ℝ) {m r : Fin nφ → ℝ} (hmr : ∀ i, m i < r i) :
    (∀ (Z : Fin n₀ → ℝ) (u : Fin nᵤ → ℝ) (ν : Fin nφ → ℝ),
      let ω := NeuralNetwork.multidimAct φ ν; let x := normalizedVecAct φ m r ν
      ω = sectorRadius m r *ᵥ x + sectorCenter m r *ᵥ ν ∧
      ((u = N.Nuz *ᵥ Z + N.Nuw *ᵥ ω ∧ ν = N.Nvz *ᵥ Z + N.Nvw *ᵥ ω) ↔
        Sum.elim u ν = (loopTransformMap N m r).tildeN *ᵥ Sum.elim Z x)) ∧
    (∀ ν : Fin nφ → ℝ, (∀ i, 0 ≤ (φ (ν i) - m i * ν i) * (r i * ν i - φ (ν i))) →
      let x := normalizedVecAct φ m r ν
      (∀ i, |x i| ≤ |ν i|) ∧ ∀ lam : Fin nφ → ℝ, (∀ i, 0 ≤ lam i) →
        0 ≤ dotProduct (Sum.elim ν x) (normalizedSectorMatrix lam *ᵥ Sum.elim ν x)) :=
  lemma_loop_transformation N φ hmr (isUnit_one_sub_C4_of_strictLowerTriangular htri m r)
/-- Shifted lower sector slope for $\tanh$ around an equilibrium pre-activation $\nu^*$:
matches `tanhSectorLower (max |νMin| |νMax|)` at $\nu^* = 0$ and uses
$\min(1/2, \mathrm{sech}^2(\max(|\nu_{\min}|, |\nu_{\max}|)))$ when $\nu^* \ne 0$. -/
noncomputable def shiftedTanhSectorLower (νStar νMin νMax : ℝ) : ℝ :=
  if νStar = 0 then tanhSectorLower (max |νMin| |νMax|)
  else min (1 / 2) (1 / Real.cosh (max |νMin| |νMax|) ^ 2)
theorem shiftedTanhSectorLower_def (νStar νMin νMax : ℝ) :
    shiftedTanhSectorLower νStar νMin νMax =
      if νStar = 0 then tanhSectorLower (max |νMin| |νMax|)
      else min (1 / 2) (1 / Real.cosh (max |νMin| |νMax|) ^ 2) := by rfl
@[simp, grind =] theorem shiftedTanhSectorLower_zero (νMin νMax : ℝ) :
    shiftedTanhSectorLower 0 νMin νMax = tanhSectorLower (max |νMin| |νMax|) := by
  simp [shiftedTanhSectorLower_def]
theorem shiftedTanhSectorLower_pos (νStar νMin νMax : ℝ) :
    0 < shiftedTanhSectorLower νStar νMin νMax := by
  by_cases h0 : νStar = 0
  · subst h0; simp [tanhSectorLower_pos]
  · simp only [shiftedTanhSectorLower_def, h0, ↓reduceIte]
    exact lt_min (by norm_num) (div_pos zero_lt_one (sq_pos_of_pos (Real.cosh_pos _)))
theorem shiftedTanhSectorLower_lt_one (νStar νMin νMax : ℝ) :
    shiftedTanhSectorLower νStar νMin νMax < 1 := by
  by_cases h0 : νStar = 0
  · subst h0; simp [tanhSectorLower_lt_one]
  · simp only [shiftedTanhSectorLower_def, h0, ↓reduceIte]
    exact (min_le_left _ _).trans_lt (by norm_num)
/-- Vector of shifted lower $\tanh$ sector slopes relative to equilibrium $\nu^*$. -/
noncomputable def shiftedTanhSectorLowerVec {nφ : ℕ} (νStar νMin νMax : Fin nφ → ℝ) :
    Fin nφ → ℝ := fun i ↦ shiftedTanhSectorLower (νStar i) (νMin i) (νMax i)
theorem shiftedTanhSectorLowerVec_def {nφ : ℕ} (νStar νMin νMax : Fin nφ → ℝ) :
    shiftedTanhSectorLowerVec νStar νMin νMax =
      fun i ↦ shiftedTanhSectorLower (νStar i) (νMin i) (νMax i) := by rfl
@[simp, grind =] theorem shiftedTanhSectorLowerVec_zero {nφ : ℕ} (νMin νMax : Fin nφ → ℝ) :
    shiftedTanhSectorLowerVec (0 : Fin nφ → ℝ) νMin νMax = tanhSectorLowerVec νMin νMax := by
  ext i
  simp [shiftedTanhSectorLowerVec_def]
private lemma sech_sq_le_one (ξ : ℝ) : 1 / Real.cosh ξ ^ 2 ≤ 1 := by
  have hge : 1 ≤ Real.cosh ξ := Real.one_le_cosh ξ
  have hsq : 1 ≤ Real.cosh ξ ^ 2 := by nlinarith
  exact div_le_one_of_le₀ hsq (by positivity)
private lemma sech_sq_ge_of_abs_le {ξ M : ℝ} (hξ : |ξ| ≤ M) :
    1 / Real.cosh M ^ 2 ≤ 1 / Real.cosh ξ ^ 2 := by
  have hcξ : 0 < Real.cosh ξ := Real.cosh_pos ξ
  have hM : 0 ≤ M := (abs_nonneg ξ).trans hξ
  have hle : Real.cosh ξ ≤ Real.cosh M :=
    Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg hM] using hξ)
  have hsq : Real.cosh ξ ^ 2 ≤ Real.cosh M ^ 2 :=
    sq_le_sq' (by linarith [hcξ]) hle
  exact one_div_le_one_div_of_le (sq_pos_of_pos hcξ) hsq
/-- Equilibrium-shifted scalar sector bound for $\tanh$ around any $\nu^* \in [\nu_{\min},
\nu_{\max}]$. -/
theorem inScalarSector_shifted_tanh {νStar νMin νMax : ℝ} (hStar : νStar ∈ Set.Icc νMin νMax) :
    InScalarSector (fun t ↦ Real.tanh (νStar + t) - Real.tanh νStar)
      (shiftedTanhSectorLower νStar νMin νMax) 1 (Set.Icc (νMin - νStar) (νMax - νStar)) := by
  by_cases h0 : νStar = 0
  · subst h0
    intro t ht
    simp only [sub_zero, zero_add, Real.tanh_zero, shiftedTanhSectorLower_zero]
    let M : ℝ := max |νMin| |νMax|
    have htM : t ∈ Set.Icc (-M) M := by
      have h1 : -M ≤ νMin := by linarith [neg_le_abs νMin, le_max_left |νMin| |νMax|]
      have h2 : νMax ≤ M := (le_abs_self νMax).trans (le_max_right _ _)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (inScalarSector_iff.mp (inScalarSector_tanh_tanhSectorLower M)) t htM
  · intro t ht
    simp only [shiftedTanhSectorLower_def, h0, ↓reduceIte]
    set m : ℝ := min (1 / 2) (1 / Real.cosh (max |νMin| |νMax|) ^ 2)
    have ht_mem : νStar + t ∈ Set.Icc νMin νMax := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hslope : ∃ ξ, |ξ| ≤ max |νMin| |νMax| ∧
        Real.tanh (νStar + t) - Real.tanh νStar = (1 / Real.cosh ξ ^ 2) * t := by
      rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · have hlt : νStar + t < νStar := by linarith
        obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun x ↦ 1 / Real.cosh x ^ 2)
          hlt Real.continuous_tanh.continuousOn (fun x _ ↦ Real.hasDerivAt_tanh x)
        have hξ_eq : Real.tanh (νStar + t) - Real.tanh νStar = (1 / Real.cosh ξ ^ 2) * t := by
          have hsub : νStar - (νStar + t) ≠ 0 := by linarith
          have hmul := (eq_div_iff hsub).mp hξ
          linarith
        refine ⟨ξ, ?_, hξ_eq⟩
        have hξ_icc : ξ ∈ Set.Icc νMin νMax :=
          ⟨ht_mem.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hStar.2⟩
        exact abs_le.mpr ⟨by linarith [neg_le_abs νMin, le_max_left |νMin| |νMax|, hξ_icc.1],
          by linarith [le_abs_self νMax, le_max_right |νMin| |νMax|, hξ_icc.2]⟩
      · refine ⟨0, by simp, by simp⟩
      · have hlt : νStar < νStar + t := by linarith
        obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun x ↦ 1 / Real.cosh x ^ 2)
          hlt Real.continuous_tanh.continuousOn (fun x _ ↦ Real.hasDerivAt_tanh x)
        have hξ_eq : Real.tanh (νStar + t) - Real.tanh νStar = (1 / Real.cosh ξ ^ 2) * t := by
          have hsub : νStar + t - νStar ≠ 0 := by linarith
          have hmul := (eq_div_iff hsub).mp hξ
          linarith
        refine ⟨ξ, ?_, hξ_eq⟩
        have hξ_icc : ξ ∈ Set.Icc νMin νMax :=
          ⟨hStar.1.trans hξ_mem.1.le, hξ_mem.2.le.trans ht_mem.2⟩
        exact abs_le.mpr ⟨by linarith [neg_le_abs νMin, le_max_left |νMin| |νMax|, hξ_icc.1],
          by linarith [le_abs_self νMax, le_max_right |νMin| |νMax|, hξ_icc.2]⟩
    obtain ⟨ξ, hξ_abs, hξ_eq⟩ := hslope
    have hm_le : m ≤ 1 / Real.cosh ξ ^ 2 :=
      (min_le_right _ _).trans (sech_sq_ge_of_abs_le hξ_abs)
    have hhi : 1 / Real.cosh ξ ^ 2 ≤ 1 := sech_sq_le_one ξ
    change 0 ≤ ((Real.tanh (νStar + t) - Real.tanh νStar) - m * t) *
      (1 * t - (Real.tanh (νStar + t) - Real.tanh νStar))
    rw [hξ_eq]
    have hfac :
        ((1 / Real.cosh ξ ^ 2) * t - m * t) * (1 * t - (1 / Real.cosh ξ ^ 2) * t) =
          (1 / Real.cosh ξ ^ 2 - m) * (1 - 1 / Real.cosh ξ ^ 2) * t ^ 2 := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hm_le) (sub_nonneg.mpr hhi)) (sq_nonneg t)
/-- Coordinatewise shifted normalized nonlinearity $\tilde{\phi}_i(\nu_i - \nu_i^*)$ for the
shifted nonlinearity $t \mapsto \varphi(\nu_i^* + t) - \varphi(\nu_i^*)$. -/
noncomputable def shiftedNormalizedVecAct (φ : ℝ → ℝ) {nφ : ℕ} (νStar m r ν : Fin nφ → ℝ) :
    Fin nφ → ℝ :=
  fun i ↦ normalizedScalarAct (fun t ↦ φ (νStar i + t) - φ (νStar i)) (m i) (r i) (ν i - νStar i)
theorem shiftedNormalizedVecAct_def (φ : ℝ → ℝ) {nφ : ℕ} (νStar m r ν : Fin nφ → ℝ) :
    shiftedNormalizedVecAct φ νStar m r ν =
      fun i ↦ normalizedScalarAct (fun t ↦ φ (νStar i + t) - φ (νStar i)) (m i) (r i)
        (ν i - νStar i) := by rfl
@[simp, grind =] theorem shiftedNormalizedVecAct_apply (φ : ℝ → ℝ) {nφ : ℕ}
    (νStar m r ν : Fin nφ → ℝ) (i : Fin nφ) :
    shiftedNormalizedVecAct φ νStar m r ν i =
      normalizedScalarAct (fun t ↦ φ (νStar i + t) - φ (νStar i)) (m i) (r i)
        (ν i - νStar i) := by rfl
@[simp, grind =] theorem shiftedNormalizedVecAct_zero {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) {nφ : ℕ}
    (m r ν : Fin nφ → ℝ) :
    shiftedNormalizedVecAct φ (0 : Fin nφ → ℝ) m r ν = normalizedVecAct φ m r ν := by
  ext i
  simp [hφ0]
/-- If `ic.Nvb = 0` and `ic.φ 0 = 0`, then zero state induces `ic.preAct htri 0 = 0`. -/
theorem IsolatedController.preAct_zero_eq_zero_of_nvb_zero {n₀ nᵤ nφ : ℕ}
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (hvb : ic.Nvb = 0) (hφ0 : ic.φ 0 = 0) : ic.preAct htri 0 = 0 := by
  ext i
  induction hlt : i.1 using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    rw [ic.preAct_apply_eq_sum_lt htri 0 i, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
    have hvb_i : ic.Nvb i = 0 := by rw [hvb]; rfl
    rw [hvb_i, add_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hj := ih j.1 (hlt ▸ j.2) ⟨j.1, j.2.trans i.2⟩ rfl
      simp [hj, hφ0]
/-- If `ic.Nub = 0`, `ic.Nvb = 0`, and `ic.φ 0 = 0`, then `ic.eval htri 0 = 0`. -/
theorem IsolatedController.eval_zero_eq_zero_of_zero_biases {n₀ nᵤ nφ : ℕ}
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (hub : ic.Nub = 0) (hvb : ic.Nvb = 0) (hφ0 : ic.φ 0 = 0) : ic.eval htri 0 = 0 := by
  have hpre := ic.preAct_zero_eq_zero_of_nvb_zero htri hvb hφ0
  have hpost : ic.postAct htri 0 = 0 := by
    rw [ic.postAct_eq_multidimAct, hpre]
    exact multidimAct_zero_of_map_zero hφ0 nφ
  rw [ic.eval_eq htri 0, Matrix.mulVec_zero, hpost, Matrix.mulVec_zero, zero_add, zero_add, hub]
/-- Closed-loop evaluation and normalized sector certificate for equilibrium-shifted isolated
$\tanh$ with arbitrary biases satisfying `ic.eval htri 0 = 0`. -/
theorem IsolatedController.loopTransform_eval_and_sector {n₀ nᵤ nφ : ℕ}
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (hφ : ic.φ = Real.tanh) {zMin zMax Z : Fin n₀ → ℝ}
    (h0 : (0 : Fin n₀ → ℝ) ∈ hypercubeSet zMin zMax)
    (heq0 : ic.eval htri 0 = 0) (hZ : Z ∈ hypercubeSet zMin zMax) :
    let νStar := ic.preAct htri 0
    let mφ := shiftedTanhSectorLowerVec νStar (ic.preActLower zMin zMax)
      (ic.preActUpper zMin zMax)
    let rφ := tanhSectorUpperVec nφ
    let B := loopTransformMap ic.linearBlock mφ rφ
    let Δν := ic.preAct htri Z - νStar
    let x := shiftedNormalizedVecAct ic.φ νStar mφ rφ (ic.preAct htri Z)
    ic.eval htri Z = B.tildeNuz *ᵥ Z + B.tildeNux *ᵥ x ∧
      Δν = B.tildeNvz *ᵥ Z + B.tildeNvx *ᵥ x ∧ (∀ i, |x i| ≤ |Δν i|) ∧
      ∀ lam : Fin nφ → ℝ, (∀ i, 0 ≤ lam i) →
        0 ≤ dotProduct (Sum.elim Δν x) (normalizedSectorMatrix lam *ᵥ Sum.elim Δν x) := by
  dsimp only
  let νStar := ic.preAct htri 0
  let rφ := tanhSectorUpperVec nφ
  let mφ := shiftedTanhSectorLowerVec νStar (ic.preActLower zMin zMax) (ic.preActUpper zMin zMax)
  have hmr : ∀ i, mφ i < rφ i := fun i ↦ by
    simp [mφ, rφ, shiftedTanhSectorLowerVec_def, shiftedTanhSectorLower_lt_one]
  have hU := isUnit_one_sub_C4_of_strictLowerTriangular (N := ic.linearBlock)
    (by simpa using htri) mφ rφ
  let Δν := ic.preAct htri Z - νStar
  let Δω := ic.postAct htri Z - ic.postAct htri 0
  let x := shiftedNormalizedVecAct ic.φ νStar mφ rφ (ic.preAct htri Z)
  have hΔω_eq : Δω = sectorRadius mφ rφ *ᵥ x + sectorCenter mφ rφ *ᵥ Δν := by
    ext i
    have hΔωi : Δω i = ic.φ (νStar i + Δν i) - ic.φ (νStar i) := by
      simp [Δω, Δν, νStar, add_sub_cancel]
    have hne : rφ i - mφ i ≠ 0 := sub_ne_zero.mpr (hmr i).ne'
    have hsc : x i = (2 * Δω i - (mφ i + rφ i) * Δν i) / (rφ i - mφ i) := by
      dsimp only [x]
      rw [shiftedNormalizedVecAct_apply, normalizedScalarAct_def, hΔωi]
      rfl
    simp only [Pi.add_apply, sectorRadius_def, sectorCenter_def, Matrix.mulVec_diagonal]
    rw [hsc]
    field_simp [hne]
    ring
  obtain ⟨-, hlin⟩ := loopTransform_equiv ic.linearBlock ic.φ hmr hU Z
    (ic.eval htri Z) Δν Δω x
  have hsub := IsolatedController.linearBlock_sub_eq_of_isIsolatedResponse
    (ic.isIsolatedResponse_eval htri Z) (ic.isIsolatedResponse_eval htri 0)
  rw [heq0, sub_zero, sub_zero] at hsub
  obtain ⟨hu_tilde, hν_tilde⟩ := (hlin hΔω_eq).mp hsub
  have hbnd0 := ic.preAct_mem_bounds htri (hφ ▸ Real.tanh_strictMono.monotone) h0
  have hbndZ := ic.preAct_mem_bounds htri (hφ ▸ Real.tanh_strictMono.monotone) hZ
  have hsec : ∀ i, 0 ≤ ((ic.φ (νStar i + Δν i) - ic.φ (νStar i)) - mφ i * Δν i) *
      (rφ i * Δν i - (ic.φ (νStar i + Δν i) - ic.φ (νStar i))) := fun i ↦ by
    have hsec_i := inScalarSector_shifted_tanh (νStar := νStar i)
      (νMin := ic.preActLower zMin zMax i) (νMax := ic.preActUpper zMin zMax i) (hbnd0 i)
    rw [inScalarSector_iff] at hsec_i
    have hΔν_mem : Δν i ∈ Set.Icc (ic.preActLower zMin zMax i - νStar i)
        (ic.preActUpper zMin zMax i - νStar i) :=
      ⟨sub_le_sub_right (hbndZ i).1 _, sub_le_sub_right (hbndZ i).2 _⟩
    have hres := hsec_i (Δν i) hΔν_mem
    simpa [hφ, mφ, rφ, shiftedTanhSectorLowerVec_def] using hres
  have hcoord : ∀ i, |x i| ≤ |Δν i| ∧ 0 ≤ Δν i ^ 2 - x i ^ 2 := fun i ↦ by
    have habs := (abs_normalizedScalarAct_le_abs (φ := fun t ↦ ic.φ (νStar i + t) - ic.φ (νStar i))
      (hmr i) (hsec i)).1
    have hsq : 0 ≤ Δν i ^ 2 - x i ^ 2 := by
      have h' : x i ^ 2 ≤ Δν i ^ 2 := sq_le_sq.mpr habs
      linarith
    exact ⟨habs, hsq⟩
  refine ⟨hu_tilde, hν_tilde, fun i ↦ (hcoord i).1, fun lam hlam ↦ ?_⟩
  rw [normalizedSectorMatrix_quadForm_eq]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (hcoord i).2
/-- Feedforward equilibrium-shifted $\tanh$ specialization of `loopTransform_eval_and_sector`. -/
theorem FeedforwardController.loopTransform_eval_and_sector {n₀ nᵤ ℓ : ℕ}
    (nn : FeedforwardController n₀ nᵤ ℓ) (hφ : nn.φ = Real.tanh)
    {zMin zMax Z : Fin n₀ → ℝ} (h0 : (0 : Fin n₀ → ℝ) ∈ hypercubeSet zMin zMax)
    (heq0 : nn.eval 0 = 0) (hZ : Z ∈ hypercubeSet zMin zMax) :
    let νStar := nn.stackedPreAct 0
    let mφ := shiftedTanhSectorLowerVec νStar (nn.toIsolated.preActLower zMin zMax)
      (nn.toIsolated.preActUpper zMin zMax)
    let rφ := tanhSectorUpperVec nn.totalNeurons
    let B := loopTransformMap nn.toIsolated.linearBlock mφ rφ
    let Δν := nn.stackedPreAct Z - νStar
    let x := shiftedNormalizedVecAct nn.φ νStar mφ rφ (nn.stackedPreAct Z)
    nn.eval Z = B.tildeNuz *ᵥ Z + B.tildeNux *ᵥ x ∧
      Δν = B.tildeNvz *ᵥ Z + B.tildeNvx *ᵥ x ∧ (∀ i, |x i| ≤ |Δν i|) ∧
      ∀ lam : Fin nn.totalNeurons → ℝ, (∀ i, 0 ≤ lam i) →
        0 ≤ dotProduct (Sum.elim Δν x) (normalizedSectorMatrix lam *ᵥ Sum.elim Δν x) := by
  have heq0' : nn.toIsolated.eval nn.isStrictLowerTriangular_toIsolated 0 = 0 := by
    rw [nn.toIsolated_eval_eq]; exact heq0
  simpa only [nn.toIsolated_φ, nn.toIsolated_eval_eq, nn.toIsolated_preAct_eq] using
    nn.toIsolated.loopTransform_eval_and_sector nn.isStrictLowerTriangular_toIsolated
      (nn.toIsolated_φ.trans hφ) h0 heq0' hZ
end Papers.arxiv_2511_11997

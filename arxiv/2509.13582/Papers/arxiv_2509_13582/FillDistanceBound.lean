module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungwoo Jeong, Alex Townsend, Christopher
   Wang, "Convergence of pivoted Cholesky for Lipschitz kernels", arXiv:2509.13582 (v3),
   https://arxiv.org/abs/2509.13582. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13582.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fill-Distance Error Bounds for Pivoted Cholesky on Diagonal-Lipschitz Kernels

Formalization of Section 2 of Jeong, Townsend, and Wang
(`arXiv:2509.13582v3`):

1. **Single-step diagonal Lipschitz control (`choleskyResidual_one_diag_le`)**: after one
Cholesky step at pivot $z_0 \in \Omega$,
   $0 \le R_1(x, x) \le 4L\,\mathrm{dist}(x, z_0)$ for all $x \in \Omega$.
2. **Multi-step diagonal Lipschitz control (`choleskyResidual_diag_le_four_mul_dist`,
   `choleskyResidual_diag_le_four_mul_infDist`)**:
   after $n$ Cholesky steps with any distinct pivots $z_0, \dots, z_{n-1} \in \Omega$,
   $0 \le R_n(x, x) \le 4L\,\mathrm{infDist}(x, Z_n)$ for all $x \in \Omega$.
3. **Fill-distance supremum residual bound (`residualSupNorm_le_four_mul_fillDistance`)**:
   $\|R_n\|_\infty \le 4L\,h_{Z_n,\Omega}$.
4. **Uniform tensor-grid pivoting bound (`unitCube_grid_fillDistance_le`,
   `unitCube_grid_residualSupNorm_le`)**: explicit $\mathcal{O}(n^{-1/d})$ decay for
   tensor-product uniform grids on $[0, 1]^d$.

## Main declarations

* `Papers.arxiv_2509_13582.choleskyResidual_one_diag_le`
* `Papers.arxiv_2509_13582.choleskyResidual_diag_le_four_mul_dist`,
  `Papers.arxiv_2509_13582.choleskyResidual_diag_le_four_mul_infDist`
* `Papers.arxiv_2509_13582.residualSupNorm_le_four_mul_fillDistance`
* `Papers.arxiv_2509_13582.unitCube`, `Papers.arxiv_2509_13582.unitCubeGridPoint`,
  `Papers.arxiv_2509_13582.unitCube_grid_fillDistance_le`,
  `Papers.arxiv_2509_13582.unitCube_grid_residualSupNorm_le`

## Source correspondence

`main.tex` (`arXiv:2509.13582v3`), Section 2:
* Lemma 2.1: `choleskyResidual_one_diag_le`.
* Lemma 2.2:
  `choleskyResidual_diag_le_four_mul_dist`, `choleskyResidual_diag_le_four_mul_infDist`.
* Theorem 2.3: `residualSupNorm_le_four_mul_fillDistance`.
* Inline uniform-pivoting bound (`main.tex:238-245`): `unitCube_grid_fillDistance_le`,
  `unitCube_grid_residualSupNorm_le`.

## Formalization notes

None.
-/

public section

open Set Function

namespace Papers.arxiv_2509_13582

/-! ### 1. Single-Step and Multi-Step Diagonal Lipschitz Control -/

section DiagonalControl

variable {E : Type*} [PseudoMetricSpace E]

/-- **Lemma 2.1**: if $K$ is a strictly positive definite kernel on
$\Omega \subseteq E$ satisfying $|K(x, x) - K(x, y)| \le L\,\mathrm{dist}(x, y)$ for all
$x, y \in \Omega$ with $L > 0$, then after one Cholesky step at any pivot $z_0 \in \Omega$,
$$0 \le R_1(x, x) \le 4L\,\mathrm{dist}(x, z_0) \qquad \forall x \in \Omega.$$ -/
theorem choleskyResidual_one_diag_le {Ω : Set E} {K : E → E → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → E) (hz₀ : z 0 ∈ Ω) {x : E} (hx : x ∈ Ω) :
    0 ≤ choleskyResidual K z 1 x x ∧
      choleskyResidual K z 1 x x ≤ 4 * L * dist x (z 0) := by
  have hinj₁ : Set.InjOn z (Finset.range 1) := by
    intro a ha b hb _
    simp only [Finset.coe_range, mem_Iio, Nat.lt_one_iff] at ha hb
    omega
  have hz_one : ∀ j < 1, z j ∈ Ω := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact hz₀
  refine ⟨choleskyResidual_diag_nonneg_on hK z 1 hinj₁ hz_one hx, ?_⟩
  have hk0_pos : 0 < K (z 0) (z 0) :=
    choleskyResidual_pivot_diag_pos_on hK z 1 hinj₁ hz_one Nat.zero_lt_one
  have h1 : |K x x - K x (z 0)| ≤ L * dist x (z 0) := hLip.2 x hx (z 0) hz₀
  have h2 : |K (z 0) (z 0) - K x (z 0)| ≤ L * dist x (z 0) := by
    rw [hK.symm ⟨x, hx⟩ ⟨z 0, hz₀⟩, dist_comm]
    exact hLip.2 (z 0) hz₀ x hx
  have hdiag_diff : K x x ≤ K (z 0) (z 0) + 2 * L * dist x (z 0) := by
    have ha := (abs_le.mp h1).2
    have hb := (abs_le.mp h2).1
    linarith
  have hkxz_lower : K (z 0) (z 0) - L * dist x (z 0) ≤ K x (z 0) := by
    have hb := (abs_le.mp h2).2
    linarith
  rw [choleskyResidual_succ, choleskyResidual_zero, hK.symm ⟨z 0, hz₀⟩ ⟨x, hx⟩]
  by_cases hcase : 0 ≤ K (z 0) (z 0) - L * dist x (z 0)
  · have hsq : (K (z 0) (z 0) - L * dist x (z 0)) ^ 2 ≤ K x (z 0) ^ 2 :=
      pow_le_pow_left₀ hcase hkxz_lower 2
    have hdiv : (K (z 0) (z 0) - L * dist x (z 0)) ^ 2 / K (z 0) (z 0) ≤
        K x (z 0) * K x (z 0) / K (z 0) (z 0) := by
      rw [← sq]
      exact div_le_div_of_nonneg_right hsq hk0_pos.le
    have hident : K (z 0) (z 0) + 2 * L * dist x (z 0) -
        (K (z 0) (z 0) - L * dist x (z 0)) ^ 2 / K (z 0) (z 0) =
        4 * L * dist x (z 0) - (L * dist x (z 0)) ^ 2 / K (z 0) (z 0) := by
      field_simp
      ring
    have hrem_nonneg : 0 ≤ (L * dist x (z 0)) ^ 2 / K (z 0) (z 0) :=
      div_nonneg (sq_nonneg _) hk0_pos.le
    linarith
  · push Not at hcase
    have hdiv_nonneg : 0 ≤ K x (z 0) * K x (z 0) / K (z 0) (z 0) :=
      div_nonneg (mul_self_nonneg _) hk0_pos.le
    have hL_nonneg : 0 ≤ L * dist x (z 0) := mul_nonneg hLip.1.le dist_nonneg
    linarith

/-- **Lemma 2.2 (`\label{lem:MultiStepLipschitzControl}`, pointwise form)**:
after $n$ Cholesky steps with pairwise distinct pivots $z_0, \dots, z_{n-1} \in \Omega$,
$$0 \le R_n(x, x) \le 4L\,\mathrm{dist}(x, z_i)$$
for every $i < n$ and $x \in \Omega$. -/
theorem choleskyResidual_diag_le_four_mul_dist {Ω : Set E} {K : E → E → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → E) (n : ℕ) (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ k < n, z k ∈ Ω) {x : E} (hx : x ∈ Ω) {i : ℕ} (hi : i < n) :
    0 ≤ choleskyResidual K z n x x ∧
      choleskyResidual K z n x x ≤ 4 * L * dist x (z i) := by
  refine ⟨choleskyResidual_diag_nonneg_on hK z n hinj hz hx, ?_⟩
  let e : Fin n ≃ Fin n := Equiv.swap ⟨0, Nat.zero_lt_of_lt hi⟩ ⟨i, hi⟩
  let z' : ℕ → E := fun k ↦ if hk : k < n then z (e ⟨k, hk⟩) else z k
  have hz'0 : z' 0 = z i := by
    simp [z', Nat.zero_lt_of_lt hi, e]
  have hz' : ∀ k < n, z' k ∈ Ω := by
    intro k hk
    simp only [z', dite_eq_left hk]
    exact hz (e ⟨k, hk⟩) (e ⟨k, hk⟩).isLt
  have hinj' : Set.InjOn z' (Finset.range n) := by
    intro a ha b hb hab
    have ha' : a < n := Finset.mem_range.mp ha
    have hb' : b < n := Finset.mem_range.mp hb
    simp only [z', dite_eq_left ha', dite_eq_left hb'] at hab
    have heq := hinj (Finset.mem_range.mpr (e ⟨a, ha'⟩).isLt)
      (Finset.mem_range.mpr (e ⟨b, hb'⟩).isLt) hab
    exact congrArg Fin.val (e.injective (Fin.ext heq))
  have hperm : choleskyResidual K z' n x x = choleskyResidual K z n x x :=
    choleskyResidual_perm_invariant_on hK z' z n hinj' hz' e.symm (fun j ↦ by simp [z']) hx hx
  have hanti : choleskyResidual K z' n x x ≤ choleskyResidual K z' 1 x x :=
    choleskyResidual_diag_anti_on hK z' (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hi)) hinj' hz' hx
  have hone : choleskyResidual K z' 1 x x ≤ 4 * L * dist x (z' 0) :=
    (choleskyResidual_one_diag_le hK hLip z' (hz'0 ▸ hz i hi) hx).2
  rw [← hperm]
  calc
    choleskyResidual K z' n x x ≤ choleskyResidual K z' 1 x x := hanti
    _ ≤ 4 * L * dist x (z' 0) := hone
    _ = 4 * L * dist x (z i) := by rw [hz'0]

/-- **Lemma 2.2 (`\label{lem:MultiStepLipschitzControl}`, inf-distance form)**:
after $n \ge 1$ Cholesky steps with pairwise distinct pivots $z_0, \dots, z_{n-1} \in \Omega$,
$$0 \le R_n(x, x) \le 4L\,\mathrm{infDist}(x, \{z_0, \dots, z_{n-1}\})
  \qquad \forall x \in \Omega.$$
-/
theorem choleskyResidual_diag_le_four_mul_infDist {Ω : Set E} {K : E → E → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → E) {n : ℕ} (hn : 1 ≤ n) (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ k < n, z k ∈ Ω) {x : E} (hx : x ∈ Ω) :
    0 ≤ choleskyResidual K z n x x ∧
      choleskyResidual K z n x x ≤ 4 * L * Metric.infDist x (z '' (Finset.range n : Set ℕ)) := by
  refine ⟨choleskyResidual_diag_nonneg_on hK z n hinj hz hx, ?_⟩
  let Z : Set E := z '' (Finset.range n : Set ℕ)
  have hZ_ne : Z.Nonempty := ⟨z 0, ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), rfl⟩⟩
  obtain ⟨i, hi_mem, hi_min⟩ :=
    Finset.exists_min_image (Finset.range n) (fun j ↦ dist x (z j)) ⟨0, Finset.mem_range.mpr hn⟩
  have hi : i < n := Finset.mem_range.mp hi_mem
  have hle_inf : dist x (z i) ≤ Metric.infDist x Z := by
    refine (Metric.le_infDist hZ_ne).mpr ?_
    rintro _ ⟨j, hj_mem, rfl⟩
    exact hi_min j (Finset.mem_coe.mp hj_mem)
  exact (choleskyResidual_diag_le_four_mul_dist hK hLip z n hinj hz hx hi).2.trans
    (mul_le_mul_of_nonneg_left hle_inf (mul_nonneg (by norm_num) hLip.1.le))

end DiagonalControl

/-! ### 2. Error Bound in Terms of Fill Distance -/

section FillDistanceTheorem

variable {E : Type*} [PseudoMetricSpace E]

/-- **Theorem 2.3**: let $\Omega \subseteq E$ be bounded and
nonempty, $K$ a strictly positive definite kernel on $\Omega$ satisfying
`IsDiagonalLipschitz Ω K L`, and $z_0, \dots, z_{n-1} \in \Omega$ ($n \ge 1$) pairwise distinct
pivots. Then
$$\|R_n\|_\infty \le 4L\,h_{Z_n,\Omega},$$
where $Z_n = \{z_0, \dots, z_{n-1}\}$ and
$h_{Z_n,\Omega} = \mathrm{Metric.fillDistance}\,Z_n\,\Omega$. -/
theorem residualSupNorm_le_four_mul_fillDistance {Ω : Set E} (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : E → E → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → E) {n : ℕ} (hn : 1 ≤ n) (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ k < n, z k ∈ Ω) :
    residualSupNorm Ω (choleskyResidual K z n) ≤
      4 * L * Metric.fillDistance (z '' (Finset.range n : Set ℕ)) Ω := by
  let Z : Set E := z '' (Finset.range n : Set ℕ)
  have hfill_nonneg : 0 ≤ Metric.fillDistance Z Ω := Metric.fillDistance_nonneg Z Ω
  have hdiag_bdd : BddAbove ((fun x ↦ K x x) '' Ω) := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall x₀
    refine ⟨K x₀ x₀ + 2 * L * max R 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 := (abs_le.mp (hLip.2 x hx x₀ hx₀)).2
    have h2 : |K x₀ x₀ - K x x₀| ≤ L * dist x x₀ := by
      rw [hK.symm ⟨x, hx⟩ ⟨x₀, hx₀⟩, dist_comm]
      exact hLip.2 x₀ hx₀ x hx
    have h2' := (abs_le.mp h2).1
    have hdist : dist x x₀ ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
    have hmul : L * dist x x₀ ≤ L * max R 0 := mul_le_mul_of_nonneg_left hdist hLip.1.le
    linarith
  have hbdd := choleskyResidual_bddAbove_of_diag_bddAbove_on hK z n hinj hz hdiag_bdd
  rw [residualSupNorm_le_iff hΩ_ne hbdd]
  intro x hx y hy
  have hx_diag : choleskyResidual K z n x x ≤ 4 * L * Metric.fillDistance Z Ω :=
    (choleskyResidual_diag_le_four_mul_infDist hK hLip z hn hinj hz hx).2.trans
      (mul_le_mul_of_nonneg_left (Metric.le_fillDistance_of_mem hΩ_bdd hx)
        (mul_nonneg (by norm_num) hLip.1.le))
  have hy_diag : choleskyResidual K z n y y ≤ 4 * L * Metric.fillDistance Z Ω :=
    (choleskyResidual_diag_le_four_mul_infDist hK hLip z hn hinj hz hy).2.trans
      (mul_le_mul_of_nonneg_left (Metric.le_fillDistance_of_mem hΩ_bdd hy)
        (mul_nonneg (by norm_num) hLip.1.le))
  have hx_nonneg : 0 ≤ choleskyResidual K z n x x :=
    choleskyResidual_diag_nonneg_on hK z n hinj hz hx
  have hy_nonneg : 0 ≤ choleskyResidual K z n y y :=
    choleskyResidual_diag_nonneg_on hK z n hinj hz hy
  have hM_nonneg : 0 ≤ 4 * L * Metric.fillDistance Z Ω :=
    mul_nonneg (mul_nonneg (by norm_num) hLip.1.le) hfill_nonneg
  calc
    |choleskyResidual K z n x y|
      ≤ Real.sqrt (choleskyResidual K z n x x * choleskyResidual K z n y y) :=
        abs_choleskyResidual_le_sqrt_mul_on hK z n hinj hz hx hy
    _ ≤ Real.sqrt ((4 * L * Metric.fillDistance Z Ω) * (4 * L * Metric.fillDistance Z Ω)) :=
        Real.sqrt_le_sqrt (mul_le_mul hx_diag hy_diag hy_nonneg hM_nonneg)
    _ = 4 * L * Metric.fillDistance Z Ω := Real.sqrt_mul_self hM_nonneg

end FillDistanceTheorem

/-! ### 3. Uniform Tensor-Grid Pivoting on the Unit Cube $[0, 1]^d$ -/

section UniformGrid

/-- The unit hypercube $[0, 1]^d \subset \mathbb{R}^d$. -/
@[expose] def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1}

/-- The unit cube $[0, 1]^d$ is nonempty. -/
theorem unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- The unit cube $[0, 1]^d$ is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have hclosed : IsClosed (unitCube d) := by
    have heq : unitCube d = ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) ⁻¹'
        Set.Icc (0 : ℝ) 1 := by
      ext x
      simp [unitCube]
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_Icc.preimage ((PiLp.continuous_apply 2 _ j))
  have hbdd : Bornology.IsBounded (unitCube d) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
    refine ⟨Real.sqrt d, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc
      (∑ j : Fin d, ‖x j‖ ^ 2) ≤ ∑ _j : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj := hx j
        rw [Real.norm_of_nonneg hj.1]
        nlinarith [hj.1, hj.2]
      _ = (d : ℝ) := by simp
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Uniform tensor-product grid points in $[0, 1]^d$ with $m$ subdivisions per coordinate:
grid coordinates are $\frac{2 a_j + 1}{2 m}$ for $a \in (\mathrm{Fin}\,m)^d$. -/
@[expose] noncomputable def unitCubeGridPoint (d m : ℕ) (a : Fin d → Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ ((2 * (a j : ℝ) + 1) / (2 * (m : ℝ)))

/-- Every tensor-grid point lies in `unitCube d` for $m \ge 1$. -/
theorem unitCubeGridPoint_mem_unitCube {d m : ℕ} (hm : 1 ≤ m) (a : Fin d → Fin m) :
    unitCubeGridPoint d m a ∈ unitCube d := by
  intro j
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have ha_nonneg : (0 : ℝ) ≤ (a j : ℝ) := Nat.cast_nonneg _
  have ha_lt : (a j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (a j).isLt
  simp only [unitCubeGridPoint, mem_Icc]
  refine ⟨div_nonneg (by linarith) hm_pos.le, (div_le_one hm_pos).mpr ?_⟩
  linarith

private lemma exists_gridCoord_abs_sub_le {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a : Fin m, |t - (2 * (a : ℝ) + 1) / (2 * (m : ℝ))| ≤ 1 / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  let k : ℕ := min (Nat.floor (t * m)) (m - 1)
  have hk_lt : k < m := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm zero_lt_one)
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  have hk_lower : (k : ℝ) ≤ t * m := by
    have hfl : (Nat.floor (t * m) : ℝ) ≤ t * m :=
      Nat.floor_le (mul_nonneg ht.1 hm_pos.le)
    exact (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans hfl
  have hk_upper : t * m ≤ (k : ℝ) + 1 := by
    rcases le_total (Nat.floor (t * m)) (m - 1) with hle | hge
    · have hk_eq : (k : ℝ) = (Nat.floor (t * m) : ℝ) := by
        simp [k, Nat.min_eq_left hle]
      rw [hk_eq]
      exact (Nat.lt_floor_add_one (t * m)).le
    · have hk_eq : (k : ℝ) = ((m - 1 : ℕ) : ℝ) := by
        simp [k, Nat.min_eq_right hge]
      rw [hk_eq, Nat.cast_sub hm, Nat.cast_one]
      linarith [mul_le_of_le_one_left hm_pos.le ht.2]
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ h2m_pos
    have h1 : (2 * (m : ℝ)) * -(1 / (2 * (m : ℝ))) = -1 := by field_simp
    have h2 : (2 * (m : ℝ)) * (t - (2 * (k : ℝ) + 1) / (2 * (m : ℝ))) =
        2 * (t * (m : ℝ)) - 2 * (k : ℝ) - 1 := by
      field_simp
      ring
    change (2 * (m : ℝ)) * -(1 / (2 * (m : ℝ))) ≤
      (2 * (m : ℝ)) * (t - (2 * (k : ℝ) + 1) / (2 * (m : ℝ)))
    linarith
  · refine le_of_mul_le_mul_left ?_ h2m_pos
    have h1 : (2 * (m : ℝ)) * (1 / (2 * (m : ℝ))) = 1 := by field_simp
    have h2 : (2 * (m : ℝ)) * (t - (2 * (k : ℝ) + 1) / (2 * (m : ℝ))) =
        2 * (t * (m : ℝ)) - 2 * (k : ℝ) - 1 := by
      field_simp
      ring
    change (2 * (m : ℝ)) * (t - (2 * (k : ℝ) + 1) / (2 * (m : ℝ))) ≤
      (2 * (m : ℝ)) * (1 / (2 * (m : ℝ)))
    linarith

/-- **Fill-distance bound for uniform tensor grids on $[0, 1]^d$**:
the $m^d$-point midpoint grid has fill distance at most $\frac{\sqrt{d}}{2m}$ in $[0, 1]^d$. -/
theorem unitCube_grid_fillDistance_le {d m : ℕ} (hm : 1 ≤ m) :
    Metric.fillDistance (Set.range (unitCubeGridPoint d m)) (unitCube d) ≤
      Real.sqrt d / (2 * (m : ℝ)) := by
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rw [Metric.fillDistance_le_iff (unitCube_nonempty d) (isCompact_unitCube d).isBounded]
  intro x hx
  choose a ha using fun j : Fin d ↦ exists_gridCoord_abs_sub_le hm (hx j)
  refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self a)).trans ?_
  rw [EuclideanSpace.dist_eq]
  have hsum : (∑ j : Fin d, dist (x j) (unitCubeGridPoint d m a j) ^ 2) ≤
      (Real.sqrt d / (2 * (m : ℝ))) ^ 2 := by
    calc
      (∑ j : Fin d, dist (x j) (unitCubeGridPoint d m a j) ^ 2)
        ≤ ∑ _j : Fin d, (1 / (2 * (m : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.dist_eq]
          exact sq_le_sq.mpr (by
            simpa [abs_of_pos h2m_pos, unitCubeGridPoint] using ha j)
      _ = (d : ℝ) * (1 / (2 * (m : ℝ))) ^ 2 := by simp
      _ = (Real.sqrt d / (2 * (m : ℝ))) ^ 2 := by
          rw [div_pow (Real.sqrt d) (2 * (m : ℝ)), Real.sq_sqrt (Nat.cast_nonneg d)]
          field_simp
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg (Real.sqrt_nonneg _) h2m_pos.le, hsum⟩

/-- **Uniform-pivoting convergence rate (`main.tex:238-245`)**:
if $z_0, \dots, z_{n-1}$ ($n = m^d$, $m \ge 1$) enumerate the $m^d$-point tensor grid on $[0, 1]^d$,
then
$$\|R_n\|_\infty \le 2L\sqrt{d}\,n^{-1/d}.$$ -/
theorem unitCube_grid_residualSupNorm_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : unitCube d ↦ K a b))
    (hLip : IsDiagonalLipschitz (unitCube d) K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hinj : Set.InjOn z (Finset.range (m ^ d)))
    (hrange : z '' (Finset.range (m ^ d) : Set ℕ) = Set.range (unitCubeGridPoint d m)) :
    residualSupNorm (unitCube d) (choleskyResidual K z (m ^ d)) ≤
      2 * L * Real.sqrt d * ((m ^ d : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  have hn_pos : 1 ≤ m ^ d := Nat.one_le_pow d m hm
  have hz_mem : ∀ k < m ^ d, z k ∈ unitCube d := by
    intro k hk
    have hmem : z k ∈ z '' (Finset.range (m ^ d) : Set ℕ) :=
      ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩
    rw [hrange] at hmem
    obtain ⟨a, ha⟩ := hmem
    rw [← ha]
    exact unitCubeGridPoint_mem_unitCube hm a
  have hmain := residualSupNorm_le_four_mul_fillDistance (unitCube_nonempty d)
    (isCompact_unitCube d).isBounded hK hLip z hn_pos hinj hz_mem
  rw [hrange] at hmain
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : ((m ^ d : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) = (m : ℝ)⁻¹ := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_mul hm_pos.le]
    have hmul : (d : ℝ) * (-(1 : ℝ) / (d : ℝ)) = -1 := by
      field_simp
    rw [hmul, Real.rpow_neg_one]
  calc
    residualSupNorm (unitCube d) (choleskyResidual K z (m ^ d))
      ≤ 4 * L * Metric.fillDistance (Set.range (unitCubeGridPoint d m)) (unitCube d) := hmain
    _ ≤ 4 * L * (Real.sqrt d / (2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (unitCube_grid_fillDistance_le hm)
          (mul_nonneg (by norm_num) hLip.1.le)
    _ = 2 * L * Real.sqrt d * (m : ℝ)⁻¹ := by ring
    _ = 2 * L * Real.sqrt d * ((m ^ d : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by rw [hpow]

end UniformGrid

end Papers.arxiv_2509_13582

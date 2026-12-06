/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Gayathri Memana, "Szegő-Type Limit
   Theorem in the Drury-Arveson space", arXiv:2508.00708 (v1), https://arxiv.org/abs/2508.00708.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00708.MainTheorem

/-!
# Counterexamples and Adjusted Formulations (`arXiv:2508.00708v1`)

This module provides counterexamples together with corrected formulations for two statements in
Arya Gayathri Memana, *Szegő-Type Limit Theorem in the Drury-Arveson Space* (`arXiv:2508.00708v1`):

1. **Corollary 3.10 (Eq. (8), Section 3, p. 11)**:
   * Source claim: for any Toeplitz-like operator $T \in \mathcal{T}_d$ with continuous symbol
     $\phi$,
     $$\lim_{N \to \infty} \det(T_N)^{1/N} = \exp\left(\int_{\mathbb{T}} \log(\phi)\,dm\right).$$
   * Counterexamples (`corollary_3_10_counterexample_exponent`,
     `corollary_3_10_counterexample_nonpositive`):
     (a) For $d = 2$ and $T = (2 : \mathbb{C}) \cdot I \in \mathcal{T}_2$ (positive with constant
     symbol $\phi = 2$), $T_N = 2 I_{H_N}$ has dimension $d_N = \binom{N+2}{2} =
     \frac{(N+1)(N+2)}{2}$, so $\det(T_N)^{1/N} = 2^{\frac{(N+1)(N+2)}{2N}} \to +\infty \ne 2$;
     (b) Without uniform positivity ($T \ge c I$ for some $c > 0$), $T = 0 \in \mathcal{T}_d$
     gives $\det(T_N) = 0$ for all $N$ (and even $T = I - P_0 \in \mathcal{T}_d$, which has
     $T \ge 0$ and $\pi(T) = 1 > 0$, has $\det(T_N) = 0$ for all $N$);
     (c) The symbol domain is the unit sphere $\partial\mathbb{B}_d$ with normalized surface
     measure $\sigma$, not $\mathbb{T}$ with Lebesgue measure $m$.
   * Adjusted formulation (`corollary_3_10_repaired`): for $d \ge 1$ and any uniformly positive
     Toeplitz-like operator $T \in \mathcal{T}_d$ ($T \ge c I$ for some $c > 0$) with continuous
     symbol $\phi = \pi(T)$,
     $$\lim_{N \to \infty} (\det T_N)^{1/d_N} =
       \exp\left(\int_{\partial\mathbb{B}_d} \log(\mathrm{Re}\,\phi(z))\,d\sigma(z)\right)$$
     where $d_N = \dim H_N = \binom{N+d}{d}$.

2. **Theorem 1.1 (Section 1, p. 2)**:
   * Source claim: for a positive operator $T \in \mathcal{T}_d$ with continuous symbol $\phi$
     and $[a, b]$ the range of $\phi$, for a continuous function $f$ on $[a, b]$,
     $$\lim_{N \to \infty} \frac{1}{d_N} \sum_{i=1}^{d_N} f(\lambda_i) =
       \lim_{N \to \infty} \int_a^b f\,d\mu_T^N =
       \int_{\partial\mathbb{B}_d} f \circ \phi\,d\sigma.$$
   * Counterexample (`theorem_1_1_range_counterexample`): for $d = 1$ and the rank-one
     projection $T = P_0 \in \mathcal{T}_1$ onto $\mathbb{C} e_0$, $T$ is positive and compact so
     $\phi = \pi(T) = 0$ with range $[a, b] = [0, 0]$, yet for every $N \ge 0$ the compression
     $P_N P_0 P_N|_{H_N}$ has eigenvalue $\lambda_1 = 1 \notin [0, 0]$ with multiplicity $1$, so
     $\mu_T^N([0, 0]) = \frac{N}{N+1} < 1$ and $\mu_T^N([0, 0]^c) = \frac{1}{N+1} > 0$.
   * Adjusted formulation: take $g \in C(\mathbb{R}, \mathbb{R})$ and integrate over $\mathbb{R}$,
     as proved in `tendsto_integral_empiricalSpectralMeasure_eq_sphereIntegral`.

## Main declarations

* `Papers.arxiv_2508_00708.degreeCompression`: finite-section compression $T_N = P_N T P_N|_{H_N}$.
* `Papers.arxiv_2508_00708.corollary_3_10_counterexample_exponent`,
  `Papers.arxiv_2508_00708.corollary_3_10_counterexample_nonpositive`: counterexamples to the
  unmodified determinant statement in Corollary 3.10.
* `Papers.arxiv_2508_00708.corollary_3_10_repaired`: corrected determinant limit for
  uniformly positive Toeplitz-like operators.
* `Papers.arxiv_2508_00708.theorem_1_1_range_counterexample`: counterexample showing finite-section
  eigenvalues can lie outside the range $[a, b]$ of $\phi = \pi(T)$ in Theorem 1.1.
-/

public section

open Filter Finset MeasureTheory Metric Set Submodule Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal lp

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

namespace Papers.arxiv_2508_00708

open scoped Papers.arxiv_2508_00708

private instance instFiniteDimensionalDegreeSubspace'' (d N : ℕ) :
    FiniteDimensional ℂ (degreeSubspace d N) :=
  finiteDimensional_degreeSubspace d N

private instance instCompleteSpaceDegreeSubspace'' (d N : ℕ) :
    CompleteSpace (degreeSubspace d N) :=
  FiniteDimensional.completeSpace ℂ _

private instance instHasOrthogonalProjectionDegreeSubspace'' (d N : ℕ) :
    (degreeSubspace d N).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (degreeSubspace d N)

/-! ### 1. Corollary 3.10 (Eq. (8)) Counterexamples and Adjusted Formulation -/

/-- The finite-section compression $T_N = P_N T P_N|_{H_N} \in \mathrm{End}_{\mathbb{C}}(H_N)$ of
an operator $T \in \mathcal{B}(H_d^2)$ onto $H_N = \mathrm{span}\{e_w : |w| \le N\}$. -/
@[nolint defsWithUnderscore]
noncomputable def degreeCompression (d N : ℕ)
    (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :
    degreeSubspace d N →ₗ[ℂ] degreeSubspace d N :=
  (T.compression (degreeSubspace d N).subtypeL).toLinearMap

theorem isPositiveToeplitzLike_two_mul_one :
    IsPositiveToeplitzLike ((2 : ℂ) • (1 : DruryArvesonSpace 2 →L[ℂ] DruryArvesonSpace 2)) := by
  have hmem :
      ((2 : ℂ) • (1 : DruryArvesonSpace 2 →L[ℂ] DruryArvesonSpace 2)) ∈
        toeplitzCStarAlgebra 2 :=
    Subalgebra.smul_mem (toeplitzCStarAlgebra 2).toSubalgebra (one_mem _) (2 : ℂ)
  refine (isPositiveToeplitzLike_iff _).mpr ⟨hmem, ?_⟩
  refine isPositive_of_starSubalgebra_nonneg (toeplitzCStarAlgebra 2) (x := ⟨_, hmem⟩) ?_
  change (0 : DruryArvesonSpace 2 →L[ℂ] DruryArvesonSpace 2) ≤ (2 : ℂ) • 1
  exact smul_nonneg (by norm_num : (0 : ℂ) ≤ 2) zero_le_one

/-- **Corollary 3.10 Counterexample (Normalization Exponent)**: On the Drury–Arveson space $H_2^2$
($d = 2$), the positive Toeplitz-like operator $T = (2 : \mathbb{C}) \cdot I \in \mathcal{T}_2$
has constant positive symbol $\phi = 2$, yet $\det(T_N) = 2^{\binom{N+2}{2}}$ so
$(\det T_N)^{1/N} \to +\infty$ as $N \to \infty$ (whereas $\exp(\int_{\partial\mathbb{B}_2}
\log\phi\,d\sigma) = 2$). -/
theorem corollary_3_10_counterexample_exponent :
    let T : DruryArvesonSpace 2 →L[ℂ] DruryArvesonSpace 2 := (2 : ℂ) • 1
    IsPositiveToeplitzLike T ∧
      continuousSymbol T ((isPositiveToeplitzLike_iff T).mp isPositiveToeplitzLike_two_mul_one).1 =
        ContinuousMap.const (ComplexBallBoundary 2) (2 : ℂ) ∧
      Tendsto (fun N : ℕ =>
          ((LinearMap.det (degreeCompression 2 N T)).re) ^ ((N : ℝ)⁻¹))
        atTop atTop := by
  intro T
  have hT_mem : T ∈ toeplitzCStarAlgebra 2 := Subalgebra.smul_mem _ (one_mem _) (2 : ℂ)
  refine ⟨isPositiveToeplitzLike_two_mul_one, ?_, ?_⟩
  · rw [continuousSymbol_def]
    have hEl : (⟨T, hT_mem⟩ : toeplitzCStarAlgebra 2) = (2 : ℂ) • 1 := rfl
    rw [hEl, map_smul, map_one]
    ext z
    simp
  · have hcomp_eq :
        ∀ N : ℕ, degreeCompression 2 N T = (2 : ℂ) • LinearMap.id := by
      intro N
      unfold degreeCompression
      refine LinearMap.ext fun u => Subtype.ext ?_
      change ((T.compression (degreeSubspace 2 N).subtypeL) u : DruryArvesonSpace 2) =
        ((2 : ℂ) • u : DruryArvesonSpace 2)
      rw [ContinuousLinearMap.compression_apply, Submodule.adjoint_subtypeL]
      change (degreeSubspace 2 N).starProjection ((2 : ℂ) • (u : DruryArvesonSpace 2)) =
        (2 : ℂ) • (u : DruryArvesonSpace 2)
      rw [map_smul, (degreeSubspace 2 N).starProjection_eq_self_iff.mpr u.2]
    have hdet :
        ∀ N : ℕ,
          (LinearMap.det (degreeCompression 2 N T)).re = (2 : ℝ) ^ Nat.choose (N + 2) 2 := by
      intro N
      rw [hcomp_eq N, LinearMap.det_smul, LinearMap.det_id, mul_one,
        finrank_degreeSubspace (d := 2) N]
      norm_cast
    simp_rw [hdet]
    have hpow_rew :
        ∀ N : ℕ, 1 ≤ N →
          (((2 : ℝ) ^ Nat.choose (N + 2) 2) ^ ((N : ℝ)⁻¹)) =
            (2 : ℝ) ^ ((Nat.choose (N + 2) 2 : ℝ) / (N : ℝ)) := by
      intro N _
      rw [← Real.rpow_natCast (2 : ℝ) (Nat.choose (N + 2) 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
    have hratio_inf :
        Tendsto (fun N : ℕ => (Nat.choose (N + 2) 2 : ℝ) / (N : ℝ)) atTop atTop := by
      have hge :
          ∀ N : ℕ, 1 ≤ N → ((N + 1 : ℝ) / 2) ≤ (Nat.choose (N + 2) 2 : ℝ) / (N : ℝ) := by
        intro N hN
        have hch : Nat.choose (N + 2) 2 * 2 = (N + 2) * (N + 1) := by
          rw [Nat.choose_two_right]
          have hsub : N + 2 - 1 = N + 1 := by omega
          rw [hsub]
          exact Nat.div_two_mul_two_of_even (by
            rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
            · exact ⟨(2 * k + 3) * (k + 1), by ring⟩)
        have hchR : (Nat.choose (N + 2) 2 : ℝ) * 2 = ((N : ℝ) + 2) * ((N : ℝ) + 1) := by
          exact_mod_cast hch
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ (by norm_num) hNpos]
        nlinarith
      have hlin : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
          (by norm_num : (0 : ℝ) < 2)
      exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨1, hge⟩) hlin
    have hexp_inf :
        Tendsto (fun N : ℕ => (2 : ℝ) ^ ((Nat.choose (N + 2) 2 : ℝ) / (N : ℝ))) atTop atTop := by
      simp_rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
      exact Real.tendsto_exp_atTop.comp
        (hratio_inf.atTop_mul_const (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    refine hexp_inf.congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩] with N hN
    exact (hpow_rew N hN).symm

/-- **Corollary 3.10 Counterexample (Missing Uniform Positivity)**: Without assuming uniform
positivity ($T \ge c I$ for some $c > 0$), $T = 0 \in \mathcal{T}_d$ has continuous symbol
$\phi = 0$, yet $\det(T_N) = 0$ for every $N \ge 0$ while $\log \phi$ is undefined. -/
theorem corollary_3_10_counterexample_nonpositive (d : ℕ) [NeZero d] (N : ℕ) :
    let T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d := 0
    IsPositiveToeplitzLike T ∧ LinearMap.det (degreeCompression d N T) = 0 := by
  intro T
  refine ⟨(isPositiveToeplitzLike_iff T).mpr
    ⟨zero_mem _, isPositive_of_starSubalgebra_nonneg (toeplitzCStarAlgebra d)
      (x := ⟨T, zero_mem _⟩) le_rfl⟩, ?_⟩
  have hzero : degreeCompression d N T = 0 := by
    unfold degreeCompression
    refine LinearMap.ext fun u => Subtype.ext ?_
    change ((T.compression (degreeSubspace d N).subtypeL) u : DruryArvesonSpace d) = 0
    rw [ContinuousLinearMap.compression_apply, Submodule.adjoint_subtypeL]
    simp [T]
  rw [hzero]
  have hpos : 0 < Module.finrank ℂ (degreeSubspace d N) := by
    rw [finrank_degreeSubspace]
    exact Nat.choose_pos (Nat.le_add_left d N)
  let _ : Nonempty (Fin (Module.finrank ℂ (degreeSubspace d N))) := ⟨⟨0, hpos⟩⟩
  exact LinearMap.det_zero' (stdOrthonormalBasis ℂ (degreeSubspace d N)).toBasis

private theorem det_degreeCompression_eq_prod_eigenvalues {d : ℕ} (N : ℕ)
    {T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d} (hT_sa : IsSelfAdjoint T) :
    (LinearMap.det (degreeCompression d N T)).re =
      ∏ i : Fin (subspaceRank (degreeSubspace d) N),
        (ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa)).eigenvalues
            (n := subspaceRank (degreeSubspace d) N) rfl i := by
  let hSym := ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa)
  let e := hSym.eigenvectorBasis (n := subspaceRank (degreeSubspace d) N) rfl
  have hmat :
      LinearMap.toMatrix e.toBasis e.toBasis (degreeCompression d N T) =
        Matrix.diagonal (fun i =>
          (hSym.eigenvalues (n := subspaceRank (degreeSubspace d) N) rfl i : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, e.coe_toBasis, Matrix.diagonal_apply]
    change (e.repr ((T.compression (degreeSubspace d N).subtypeL :
      degreeSubspace d N →ₗ[ℂ] degreeSubspace d N)
        (hSym.eigenvectorBasis (n := subspaceRank (degreeSubspace d) N) rfl j))).ofLp i = _
    rw [e.repr_apply_apply,
      hSym.apply_eigenvectorBasis (n := subspaceRank (degreeSubspace d) N) rfl j,
      inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i j]
    split_ifs with hij
    · subst hij; simp
    · simp
  rw [← LinearMap.det_toMatrix e.toBasis, hmat, Matrix.det_diagonal,
    ← Complex.ofReal_prod, Complex.ofReal_re]

/-- **Adjusted Formulation of Corollary 3.10 (Eq. (8))**: Let $d \ge 1$ and let
$T \in \mathcal{T}_d$ be a uniformly positive Toeplitz-like operator ($T \ge c I$ for some
$c > 0$) with continuous symbol $\phi = \pi(T)$. Setting $d_N = \dim H_N = \binom{N+d}{d}$ and
$T_N = P_N T P_N|_{H_N}$, we have
$$\lim_{N \to \infty} (\det T_N)^{1/d_N} =
  \exp\left(\int_{\partial\mathbb{B}_d} \log(\mathrm{Re}\,\phi(z))\,d\sigma(z)\right).$$ -/
theorem corollary_3_10_repaired (d : ℕ) [NeZero d]
    (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)
    (hT_mem : T ∈ toeplitzCStarAlgebra d)
    {c : ℝ} (hc_pos : 0 < c)
    (hc_le : (c : ℂ) • (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) ≤ T) :
    Tendsto
      (fun N : ℕ =>
        ((LinearMap.det (degreeCompression d N T)).re) ^
          ((Nat.choose (N + d) d : ℝ)⁻¹))
      atTop
      (nhds (Real.exp (∫ z : ComplexBallBoundary d,
        Real.log ((continuousSymbol T hT_mem z).re) ∂(sphereMeasure d)))) := by
  have hc_nonneg : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc_pos.le
  have hT_nonneg : (0 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) ≤ T :=
    le_trans (smul_nonneg hc_nonneg zero_le_one) hc_le
  have hT : IsPositiveToeplitzLike T :=
    (isPositiveToeplitzLike_iff T).mpr
      ⟨hT_mem, isPositive_of_starSubalgebra_nonneg (toeplitzCStarAlgebra d)
        (x := ⟨T, hT_mem⟩) hT_nonneg⟩
  have hT_sa : IsSelfAdjoint T := ((isPositiveToeplitzLike_iff T).mp hT).2.isSelfAdjoint
  have hc_mem :
      (c : ℂ) • (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) ∈ toeplitzCStarAlgebra d :=
    Subalgebra.smul_mem (toeplitzCStarAlgebra d).toSubalgebra (one_mem _) (c : ℂ)
  have hsub_mem :
      T - (c : ℂ) • (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) ∈ toeplitzCStarAlgebra d :=
    sub_mem hT_mem hc_mem
  have hsub_ge :
      (0 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) ≤
        T - (c : ℂ) • (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :=
    sub_nonneg.mpr hc_le
  have hsub_pos :
      IsPositiveToeplitzLike (T - (c : ℂ) • (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)) :=
    (isPositiveToeplitzLike_iff _).mpr
      ⟨hsub_mem,
        isPositive_of_starSubalgebra_nonneg (toeplitzCStarAlgebra d)
          (x := ⟨T - (c : ℂ) • 1, hsub_mem⟩) hsub_ge⟩
  have hφ_ge_c :
      ∀ z : ComplexBallBoundary d, c ≤ (continuousSymbol T hT_mem z).re := by
    intro z
    have hnonneg := (continuousSymbol_nonneg_of_isPositive hsub_pos z).1
    have hsub_sym :
        continuousSymbol (T - (c : ℂ) • 1) ((isPositiveToeplitzLike_iff _).mp hsub_pos).1 =
          continuousSymbol T hT_mem -
            ContinuousMap.const (ComplexBallBoundary d) (c : ℂ) := by
      rw [continuousSymbol_def, continuousSymbol_def]
      have hel :
          (⟨T - (c : ℂ) • 1, ((isPositiveToeplitzLike_iff _).mp hsub_pos).1⟩ :
              toeplitzCStarAlgebra d) =
            ⟨T, hT_mem⟩ - (c : ℂ) • 1 := rfl
      rw [hel, map_sub, map_smul, map_one]
      ext w
      simp
    have hval :
        (continuousSymbol (T - (c : ℂ) • 1) ((isPositiveToeplitzLike_iff _).mp hsub_pos).1 z).re =
          (continuousSymbol T hT_mem z).re - c := by
      rw [hsub_sym]
      simp
    linarith
  have heig_ge_c :
      ∀ (N : ℕ) (i : Fin (subspaceRank (degreeSubspace d) N)),
        c ≤ (ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa)).eigenvalues
            (n := subspaceRank (degreeSubspace d) N) rfl i := by
    intro N i
    let hSym := ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa)
    let v := hSym.eigenvectorBasis (n := subspaceRank (degreeSubspace d) N) rfl i
    have hv_inner :
        (⟪(v : DruryArvesonSpace d), T (v : DruryArvesonSpace d)⟫_ℂ).re =
          hSym.eigenvalues (n := subspaceRank (degreeSubspace d) N) rfl i := by
      have h1 := ContinuousLinearMap.inner_compression_apply T (degreeSubspace d N).subtypeL v v
      change ⟪v, ((T.compression (degreeSubspace d N).subtypeL :
          degreeSubspace d N →ₗ[ℂ] degreeSubspace d N)
            (hSym.eigenvectorBasis (n := subspaceRank (degreeSubspace d) N) rfl i))⟫_ℂ =
        ⟪(v : DruryArvesonSpace d), T (v : DruryArvesonSpace d)⟫_ℂ at h1
      rw [hSym.apply_eigenvectorBasis (n := subspaceRank (degreeSubspace d) N) rfl i,
        inner_smul_right, inner_self_eq_norm_sq_to_K,
        (hSym.eigenvectorBasis
          (n := subspaceRank (degreeSubspace d) N) rfl).orthonormal.norm_eq_one] at h1
      simpa using (congr_arg Complex.re h1).symm
    have hv_inner_self :
        ⟪(v : DruryArvesonSpace d), (v : DruryArvesonSpace d)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, Submodule.norm_coe,
        (hSym.eigenvectorBasis
          (n := subspaceRank (degreeSubspace d) N) rfl).orthonormal.norm_eq_one i]
      simp
    have hsub_inner_c :
        (0 : ℂ) ≤ ⟪(v : DruryArvesonSpace d),
          (T - (c : ℂ) • (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d))
            (v : DruryArvesonSpace d)⟫_ℂ :=
      ((isPositiveToeplitzLike_iff _).mp hsub_pos).2.inner_nonneg_right (v : DruryArvesonSpace d)
    have hsub_inner :
        0 ≤ (⟪(v : DruryArvesonSpace d),
          (T - (c : ℂ) • (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d))
            (v : DruryArvesonSpace d)⟫_ℂ).re :=
      (Complex.le_def.mp hsub_inner_c).1
    rw [sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_right, inner_smul_right, hv_inner_self, mul_one, Complex.sub_re,
      Complex.ofReal_re, hv_inner] at hsub_inner
    linarith
  let g : C(ℝ, ℝ) :=
    ⟨fun x => Real.log (max x (c / 2)),
      (continuous_id.max continuous_const : Continuous fun x : ℝ => max x (c / 2)).log
        (fun x hx => by
          simp only [id_eq] at hx
          have h1 : c / 2 ≤ max x (c / 2) := le_max_right x (c / 2)
          linarith)⟩
  have hszego := tendsto_integral_empiricalSpectralMeasure_eq_sphereIntegral d T hT g
  have hrhs_eq :
      (∫ z : ComplexBallBoundary d,
          g ((continuousSymbol T ((isPositiveToeplitzLike_iff T).mp hT).1 z).re)
            ∂(sphereMeasure d)) =
        ∫ z : ComplexBallBoundary d,
          Real.log ((continuousSymbol T hT_mem z).re) ∂(sphereMeasure d) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hz : c / 2 ≤ (continuousSymbol T hT_mem z).re := by linarith [hφ_ge_c z]
    simp [g, max_eq_left hz]
  rw [hrhs_eq] at hszego
  have hexp_lim := (Real.continuous_exp.tendsto _).comp hszego
  refine hexp_lim.congr fun N => ?_
  dsimp only [Function.comp_apply]
  have hdet_eq := det_degreeCompression_eq_prod_eigenvalues N hT_sa
  have hdet_pos : 0 < (LinearMap.det (degreeCompression d N T)).re := by
    rw [hdet_eq]
    exact Finset.prod_pos fun i _ => lt_of_lt_of_le hc_pos (heig_ge_c N i)
  rw [Real.rpow_def_of_pos hdet_pos]
  congr 1
  have hsum_eq :
      (∑ i : Fin (subspaceRank (degreeSubspace d) N),
        g ((ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa)).eigenvalues
            (n := subspaceRank (degreeSubspace d) N) rfl i)) =
      ∑ i : Fin (subspaceRank (degreeSubspace d) N),
        Real.log ((ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa)).eigenvalues
            (n := subspaceRank (degreeSubspace d) N) rfl i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : c / 2 ≤ (ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa)).eigenvalues
          (n := subspaceRank (degreeSubspace d) N) rfl i := by
      linarith [heig_ge_c N i]
    simp [g, max_eq_left hi]
  have hrank_d : subspaceRank (degreeSubspace d) N = Nat.choose (N + d) d :=
    finrank_degreeSubspace N
  rw [integral_empiricalSpectralMeasure (degreeSubspace d) N
      (((isPositiveToeplitzLike_iff T).mp hT).2.isSelfAdjoint),
    hsum_eq,
    ← Real.log_prod fun i _ => (lt_of_lt_of_le hc_pos (heig_ge_c N i)).ne',
    ← hdet_eq, hrank_d]
  ring

/-! ### 2. Theorem 1.1 Essential-Range Domain Counterexample -/

/-- The rank-one orthogonal projection $P_0 \in \mathcal{B}(H_1^2)$ onto $\mathbb{C} e_0$. -/
@[nolint defsWithUnderscore]
noncomputable def rankZeroProj1 : DruryArvesonSpace 1 →L[ℂ] DruryArvesonSpace 1 :=
  degreeProj 1 0

private theorem rankZeroProj1_eq_rankOne :
    rankZeroProj1 = InnerProductSpace.rankOne ℂ (daBasis 1 0) (daBasis 1 0) := by
  apply ext_daBasis
  intro w
  by_cases hw : w = 0
  · subst hw
    have h0 : multiWeight (0 : MultiIndex 1) ≤ 0 := by simp
    unfold rankZeroProj1
    rw [degreeProj_apply_basis_of_le h0, InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K, norm_daBasis]
    simp
  · have hpos : 0 < multiWeight w := by
      by_contra hle
      have hz : multiWeight w = 0 := by omega
      apply hw
      ext i
      fin_cases i
      change w 0 = 0
      have hcoord := coord_le_multiWeight w 0
      omega
    unfold rankZeroProj1
    rw [degreeProj_apply_basis_of_gt hpos, InnerProductSpace.rankOne_apply,
      inner_daBasis_eq_ite, ite_eq_right_iff.mpr fun h => absurd h (Ne.symm hw), zero_smul]

private theorem rankZeroProj1_mem_compactTwoSidedIdeal :
    rankZeroProj1 ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace 1) := by
  rw [← SetLike.mem_coe,
    ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange]
  refine subset_closure ?_
  rw [rankZeroProj1_eq_rankOne]
  have hle :
      LinearMap.range
          ((InnerProductSpace.rankOne ℂ (daBasis 1 0) (daBasis 1 0)) :
            DruryArvesonSpace 1 →ₗ[ℂ] DruryArvesonSpace 1) ≤
        Submodule.span ℂ {daBasis 1 0} := by
    rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, Submodule.mem_span_singleton]
    exact ⟨⟪daBasis 1 0, x⟫_ℂ, rfl⟩
  let _ : FiniteDimensional ℂ (Submodule.span ℂ ({daBasis 1 0} : Set (DruryArvesonSpace 1))) :=
    (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span_singleton (daBasis 1 0))
  exact Submodule.fg_iff_finiteDimensional _ |>.mpr (Submodule.finiteDimensional_of_le hle)

theorem rankZeroProj1_isPositiveToeplitzLike :
    IsPositiveToeplitzLike rankZeroProj1 := by
  refine (isPositiveToeplitzLike_iff rankZeroProj1).mpr
    ⟨compactTwoSidedIdeal_subset_toeplitzCStarAlgebra 1
        rankZeroProj1_mem_compactTwoSidedIdeal, ?_⟩
  have hproj : rankZeroProj1 = (degreeSubspace 1 0).starProjection := by
    unfold rankZeroProj1
    exact degreeProj_def 1 0
  rw [hproj]
  refine ⟨fun u w => ?_, fun v => ?_⟩
  · change ⟪(degreeSubspace 1 0).starProjection u, w⟫_ℂ =
      ⟪u, (degreeSubspace 1 0).starProjection w⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_starProjection (degreeSubspace 1 0)).star_eq]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    have hidem : (degreeSubspace 1 0).starProjection ((degreeSubspace 1 0).starProjection v) =
        (degreeSubspace 1 0).starProjection v := by
      rw [← subspaceProj_def]
      exact congr_fun (congr_arg DFunLike.coe (subspaceProj_mul_self (degreeSubspace 1) 0)) v
    have hidem_inner :
        ⟪(degreeSubspace 1 0).starProjection v, v⟫_ℂ =
          ⟪(degreeSubspace 1 0).starProjection ((degreeSubspace 1 0).starProjection v), v⟫_ℂ := by
      rw [hidem]
    have hinner_eq :
        ⟪(degreeSubspace 1 0).starProjection ((degreeSubspace 1 0).starProjection v), v⟫_ℂ =
          ⟪(degreeSubspace 1 0).starProjection v, (degreeSubspace 1 0).starProjection v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        (isSelfAdjoint_starProjection (degreeSubspace 1 0)).star_eq]
    rw [hidem_inner, hinner_eq]
    exact inner_self_nonneg

/-- **Theorem 1.1 Counterexample (Range `[a, b]` of `\phi`)**: On the Drury–Arveson space
$H_1^2$ ($d = 1$), the rank-one orthogonal projection $T = P_0 \in \mathcal{T}_1$ onto
$\mathbb{C} e_0$ is a positive Toeplitz-like operator whose continuous symbol is identically
$\phi = \pi(P_0) = 0$ (so its range is $[a, b] = [0, 0]$), yet for every $N \ge 0$ the empirical
spectral measure $\mu_T^N$ assigns mass $\frac{N}{N+1} < 1$ to $[0, 0] = \{0\}$ (and mass
$\frac{1}{N+1} > 0$ to the eigenvalue $\lambda_1 = 1 \notin [0, 0]$). -/
theorem theorem_1_1_range_counterexample (N : ℕ) :
    IsPositiveToeplitzLike rankZeroProj1 ∧
      continuousSymbol rankZeroProj1
          ((isPositiveToeplitzLike_iff rankZeroProj1).mp rankZeroProj1_isPositiveToeplitzLike).1 =
        0 ∧
      (empiricalSpectralMeasure (degreeSubspace 1) N
          ((isPositiveToeplitzLike_iff rankZeroProj1).mp
            rankZeroProj1_isPositiveToeplitzLike).2.isSelfAdjoint).real
          (Set.Icc 0 0) =
        (N : ℝ) / ((N : ℝ) + 1) := by
  refine ⟨rankZeroProj1_isPositiveToeplitzLike,
    continuousSymbol_of_mem_compactTwoSidedIdeal rankZeroProj1_mem_compactTwoSidedIdeal, ?_⟩
  let hT_sa := ((isPositiveToeplitzLike_iff rankZeroProj1).mp
    rankZeroProj1_isPositiveToeplitzLike).2.isSelfAdjoint
  let hSym := ContinuousLinearMap.isSymmetric_compression (degreeSubspace 1 N).subtypeL
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa)
  have hrank0 : subspaceRank (degreeSubspace 1) N = Nat.choose (N + 1) 1 :=
    finrank_degreeSubspace (d := 1) N
  have hrank : subspaceRank (degreeSubspace 1) N = N + 1 := by
    simpa using hrank0
  have hcomp_idem :
      (rankZeroProj1.compression (degreeSubspace 1 N).subtypeL) *
        (rankZeroProj1.compression (degreeSubspace 1 N).subtypeL) =
      rankZeroProj1.compression (degreeSubspace 1 N).subtypeL := by
    refine ContinuousLinearMap.ext fun u => Subtype.ext ?_
    change ((rankZeroProj1.compression (degreeSubspace 1 N).subtypeL)
        ((rankZeroProj1.compression (degreeSubspace 1 N).subtypeL) u) :
          DruryArvesonSpace 1) =
      ((rankZeroProj1.compression (degreeSubspace 1 N).subtypeL) u : DruryArvesonSpace 1)
    simp only [ContinuousLinearMap.compression_apply, Submodule.adjoint_subtypeL]
    change (degreeSubspace 1 N).starProjection
        (rankZeroProj1
          ((degreeSubspace 1 N).starProjection (rankZeroProj1 (u : DruryArvesonSpace 1)))) =
      (degreeSubspace 1 N).starProjection (rankZeroProj1 (u : DruryArvesonSpace 1))
    have hmem0 : rankZeroProj1 (u : DruryArvesonSpace 1) ∈ degreeSubspace 1 N := by
      have h0_mem :
          degreeProj 1 0 (u : DruryArvesonSpace 1) ∈ degreeSubspace 1 0 :=
        degreeProj_mem_degreeSubspace 1 0 (u : DruryArvesonSpace 1)
      rw [degreeSubspace_def] at h0_mem
      refine (SetLike.ext_iff.mp (degreeSubspace_def 1 N)
        (rankZeroProj1 (u : DruryArvesonSpace 1))).mpr ?_
      refine Submodule.span_le.mpr ?_ h0_mem
      rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨⟨p.1, mem_multiIndexLeFinset.mpr
        (le_trans (mem_multiIndexLeFinset.mp p.2) (Nat.zero_le N))⟩, rfl⟩
    have hP_fix :
        (degreeSubspace 1 N).starProjection (rankZeroProj1 (u : DruryArvesonSpace 1)) =
          rankZeroProj1 (u : DruryArvesonSpace 1) :=
      (degreeSubspace 1 N).starProjection_eq_self_iff.mpr hmem0
    rw [hP_fix]
    have hP0_idem :
        rankZeroProj1 (rankZeroProj1 (u : DruryArvesonSpace 1)) =
          rankZeroProj1 (u : DruryArvesonSpace 1) := by
      unfold rankZeroProj1
      rw [degreeProj_def, ← subspaceProj_def]
      exact congr_fun (congr_arg DFunLike.coe (subspaceProj_mul_self (degreeSubspace 1) 0))
        (u : DruryArvesonSpace 1)
    rw [hP0_idem, hP_fix]
  have heig_zero_or_one :
      ∀ i : Fin (subspaceRank (degreeSubspace 1) N),
        hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i = 0 ∨
        hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i = 1 := by
    intro i
    let v := hSym.eigenvectorBasis (n := subspaceRank (degreeSubspace 1) N) rfl i
    have hv1 :
        (rankZeroProj1.compression (degreeSubspace 1 N).subtypeL) v =
          (hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i : ℂ) • v :=
      hSym.apply_eigenvectorBasis (n := subspaceRank (degreeSubspace 1) N) rfl i
    have hv2 :
        ((rankZeroProj1.compression (degreeSubspace 1 N).subtypeL) *
          (rankZeroProj1.compression (degreeSubspace 1 N).subtypeL)) v =
          ((hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i : ℂ) *
            (hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i : ℂ)) • v := by
      change (rankZeroProj1.compression (degreeSubspace 1 N).subtypeL)
        ((rankZeroProj1.compression (degreeSubspace 1 N).subtypeL) v) = _
      rw [hv1, map_smul, hv1, smul_smul]
    rw [hcomp_idem, hv1] at hv2
    have hscalar :
        ((hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i : ℂ) *
          (hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i : ℂ)) =
          (hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i : ℂ) := by
      have hsub :
          ((hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i : ℂ) *
            (hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i : ℂ) -
            (hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i : ℂ)) • v = 0 := by
        rw [sub_smul, hv2, sub_self]
      rcases smul_eq_zero.mp hsub with hs | hv0
      · exact sub_eq_zero.mp hs
      · exfalso
        dsimp only [v] at hv0
        have hn1 :=
          (hSym.eigenvectorBasis
            (n := subspaceRank (degreeSubspace 1) N) rfl).orthonormal.norm_eq_one i
        rw [hv0, norm_zero] at hn1
        exact zero_ne_one hn1
    have hsq :
        hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i *
          hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i =
        hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i := by
      exact_mod_cast hscalar
    have hmul0 :
        hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i *
          (hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i - 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul0 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum_eig :
      ∑ i : Fin (subspaceRank (degreeSubspace 1) N),
        hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i = 1 := by
    have hpow1 := congr_arg Complex.re
      (integral_pow_empiricalSpectralMeasure (degreeSubspace 1) N hT_sa 1)
    rw [integral_empiricalSpectralMeasure (degreeSubspace 1) N hT_sa (fun x => x ^ 1)] at hpow1
    simp only [pow_one, Complex.ofReal_re] at hpow1
    have htr1 :
        LinearMap.trace ℂ (degreeSubspace 1 N)
          ((rankZeroProj1.compression (degreeSubspace 1 N).subtypeL :
              degreeSubspace 1 N →L[ℂ] degreeSubspace 1 N) :
            degreeSubspace 1 N →ₗ[ℂ] degreeSubspace 1 N) = 1 := by
      let b : OrthonormalBasis (Fin (subspaceRank (degreeSubspace 1) N)) ℂ (degreeSubspace 1 N) :=
        stdOrthonormalBasis ℂ (degreeSubspace 1 N)
      have htr_b := subspaceTrace_eq_sum_orthonormalBasis (degreeSubspace 1) N b rankZeroProj1
      rw [subspaceTrace_def] at htr_b
      rw [htr_b]
      let u₀ : degreeSubspace 1 N :=
        ⟨daBasis 1 0, daBasis_mem_degreeSubspace (by simp : multiWeight (0 : MultiIndex 1) ≤ N)⟩
      have hterm :
          ∀ i : Fin (subspaceRank (degreeSubspace 1) N),
            ⟪(b i : DruryArvesonSpace 1), rankZeroProj1 (b i : DruryArvesonSpace 1)⟫_ℂ =
              (b.repr u₀).ofLp i * ⟪u₀, b i⟫_ℂ := by
        intro i
        rw [rankZeroProj1_eq_rankOne, InnerProductSpace.rankOne_apply, inner_smul_right,
          b.repr_apply_apply]
        simp only [Submodule.coe_inner]
        exact mul_comm _ _
      simp_rw [hterm]
      have hparseval := congr_arg (inner ℂ u₀) (b.sum_repr u₀)
      rw [inner_sum] at hparseval
      have hparseval_term :
          ∀ i : Fin (subspaceRank (degreeSubspace 1) N),
            ⟪u₀, (b.repr u₀).ofLp i • b i⟫_ℂ = (b.repr u₀).ofLp i * ⟪u₀, b i⟫_ℂ := by
        intro i
        rw [inner_smul_right]
      simp_rw [hparseval_term] at hparseval
      rw [hparseval]
      change ⟪daBasis 1 0, daBasis 1 0⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K, norm_daBasis]
      simp
    rw [htr1] at hpow1
    have hre : ((1 : ℂ) / (subspaceRank (degreeSubspace 1) N : ℂ)).re =
        1 / (subspaceRank (degreeSubspace 1) N : ℝ) := by
      rw [one_div, one_div, Complex.inv_re, Complex.normSq_natCast, Complex.natCast_re]
      by_cases hn : (subspaceRank (degreeSubspace 1) N : ℝ) = 0
      · simp [hn]
      · field_simp
    rw [hre] at hpow1
    have hrank_pos : (0 : ℝ) < (subspaceRank (degreeSubspace 1) N : ℝ) := by
      rw [hrank]; positivity
    field_simp [hrank_pos.ne'] at hpow1
    exact hpow1
  have hreal_Icc :
      (empiricalSpectralMeasure (degreeSubspace 1) N hT_sa).real (Set.Icc 0 0) =
        ∫ x, Set.indicator (Set.Icc (0 : ℝ) 0) (fun _ => (1 : ℝ)) x
          ∂(empiricalSpectralMeasure (degreeSubspace 1) N hT_sa) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
  rw [hreal_Icc, integral_empiricalSpectralMeasure (degreeSubspace 1) N hT_sa]
  have hsum_ind :
      ∑ i : Fin (subspaceRank (degreeSubspace 1) N),
        Set.indicator (Set.Icc (0 : ℝ) 0) (fun _ => (1 : ℝ))
          (hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i) =
      (N : ℝ) := by
    have hpt :
        ∀ i : Fin (subspaceRank (degreeSubspace 1) N),
          Set.indicator (Set.Icc (0 : ℝ) 0) (fun _ => (1 : ℝ))
              (hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i) =
            1 - hSym.eigenvalues (n := subspaceRank (degreeSubspace 1) N) rfl i := by
      intro i
      rcases heig_zero_or_one i with h0 | h1
      · simp [h0]
      · simp [h1]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hrank, nsmul_eq_mul, mul_one, hsum_eig]
    push_cast
    ring
  rw [hsum_ind, hrank]
  push_cast
  rfl

end Papers.arxiv_2508_00708

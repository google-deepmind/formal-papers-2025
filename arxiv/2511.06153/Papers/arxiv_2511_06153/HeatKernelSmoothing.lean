module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixtus Dakurah, "Topologically Invariant
   Permutation Test", arXiv:2511.06153 (v2), https://arxiv.org/abs/2511.06153v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06153.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral Heat Kernel Smoothing, Optimal Truncation, and Variance Reduction

Formalization of spectral heat kernel convolution, the Hodge heat diffusion Cauchy problem and
its uniqueness, eigenbasis invariance of the heat kernel and heat smoothing, optimal low-frequency
Hilbert space truncation, and empirical cross-network variance reduction from Section 2.3 of
Sixtus Dakurah, *Topologically Invariant Permutation Test* (`arXiv:2511.06153v2`), verified under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_06153

open AbstractSimplicialComplex
open scoped InnerProductSpace

/-- Orthonormality relation `⟪u_i, u_j⟫ = δ_{ij}` for an orthonormal eigenbasis. -/
theorem eigenbasis_inner_eq_ite {ι : Type*} (K : AbstractSimplicialComplex ι) {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (i j : Fin N) :
    ⟪u i, u j⟫_ℝ = if i = j then 1 else 0 :=
  u.inner_eq_ite i j

/-! ### 1. Spectral Heat Kernel, Diffusion Cauchy Problem, and Eigenbasis Invariance -/

section HeatKernel

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- Heat kernel smoothing maps the zero chain to zero. -/
theorem heatSmooth_zero_chain {k N : ℕ} (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t : ℝ) :
    heatSmooth K u lam t 0 = 0 := by
  simp [heatSmooth_def]

/-- Additivity of heat kernel smoothing in the input `k`-chain. -/
theorem heatSmooth_add {k N : ℕ} (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t : ℝ) (f g : K.HilbertChain k) :
    heatSmooth K u lam t (f + g) = heatSmooth K u lam t f + heatSmooth K u lam t g := by
  simp only [heatSmooth_def, inner_add_left, mul_add, add_smul, Finset.sum_add_distrib]

/-- Subtraction compatibility of heat kernel smoothing in the input `k`-chain. -/
theorem heatSmooth_sub {k N : ℕ} (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t : ℝ) (f g : K.HilbertChain k) :
    heatSmooth K u lam t (f - g) = heatSmooth K u lam t f - heatSmooth K u lam t g := by
  simp only [heatSmooth_def, inner_sub_left, mul_sub, sub_smul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of heat kernel smoothing in the input `k`-chain. -/
theorem heatSmooth_smul {k N : ℕ} (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t r : ℝ) (f : K.HilbertChain k) :
    heatSmooth K u lam t (r • f) = r • heatSmooth K u lam t f := by
  simp only [heatSmooth_def, inner_smul_left, RCLike.conj_to_real, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring_nf

/-- Convolution representation `(K_t * f)(c₁) = ∑_{c₂} K_t(c₁, c₂) f(c₂)` of heat kernel
smoothing in terms of `heatKernel`. -/
theorem heatSmooth_apply_eq_sum_heatKernel {k N : ℕ} [Fintype (K.RealizationCell k)]
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ) (t : ℝ)
    (f : K.HilbertChain k) (c₁ : K.RealizationCell k) :
    (heatSmooth K u lam t f) c₁ =
      ∑ c₂ : K.RealizationCell k, heatKernel K u lam t c₁ c₂ * f c₂ := by
  rw [heatSmooth_apply]
  have hinner : ∀ j : Fin N, ⟪f, u j⟫_ℝ = ∑ c₂ : K.RealizationCell k, f c₂ * u j c₂ := by
    intro j
    rw [lp.inner_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    simp [mul_comm]
  simp_rw [hinner, heatKernel_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- At diffusion bandwidth `t = 0`, heat kernel smoothing reduces to the identity operator. -/
theorem heatSmooth_zero {k N : ℕ} (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (f : K.HilbertChain k) :
    heatSmooth K u lam 0 f = f := by
  rw [heatSmooth_def]
  have hterm : ∀ j : Fin N,
      (Real.exp (-lam j * 0) * ⟪f, u j⟫_ℝ) • u j = ⟪u j, f⟫_ℝ • u j := by
    intro j
    rw [mul_zero, Real.exp_zero, one_mul, real_inner_comm]
  simp_rw [hterm]
  exact u.sum_repr' f

/-- Heat diffusion equation `∂_t (K_t * f) = -L_k (K_t * f)` for the spectral heat kernel
evolution associated to an eigenbasis `(u, lam)` of `K.hodgeLaplacian hw k`. -/
theorem hasDerivAt_heatSmooth [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)]
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w)
    {k N : ℕ} (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ)
    (hu : ∀ j, K.hodgeLaplacian hw k (u j) = lam j • u j)
    (f : K.HilbertChain k) (t : ℝ) :
    HasDerivAt (fun s ↦ heatSmooth K u lam s f)
      (-K.hodgeLaplacian hw k (heatSmooth K u lam t f)) t := by
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ j : Fin N, (Real.exp (-lam j * s) * ⟪f, u j⟫_ℝ) • u j)
        (∑ j : Fin N, (Real.exp (-lam j * t) * (-lam j) * ⟪f, u j⟫_ℝ) • u j) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hconst : HasDerivAt (fun _ : ℝ ↦ -lam j) 0 t := hasDerivAt_const t (-lam j)
    have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam j * s) (-lam j) t := by
      convert hconst.mul hid using 1
      ring
    exact ((hlin.exp).mul_const ⟪f, u j⟫_ℝ).smul_const (u j)
  have hderiv_eq :
      (∑ j : Fin N, (Real.exp (-lam j * t) * (-lam j) * ⟪f, u j⟫_ℝ) • u j) =
        -K.hodgeLaplacian hw k (heatSmooth K u lam t f) := by
    rw [heatSmooth_def, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hu j, smul_smul, ← neg_smul]
    congr 1
    ring
  simpa only [heatSmooth_def, hderiv_eq] using hsum

/-- Eigenbasis independence of spectral heat kernel smoothing: any two orthonormal eigenbases
`(u₁, lam₁)` and `(u₂, lam₂)` of `K.hodgeLaplacian hw k` define the exact same smoothing
operator `heatSmooth` at every diffusion time `t`. -/
theorem heatSmooth_eq_of_eigenbasis [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)]
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w)
    {k N₁ N₂ : ℕ}
    (u₁ : OrthonormalBasis (Fin N₁) ℝ (K.HilbertChain k)) (lam₁ : Fin N₁ → ℝ)
    (hu₁ : ∀ i, K.hodgeLaplacian hw k (u₁ i) = lam₁ i • u₁ i)
    (u₂ : OrthonormalBasis (Fin N₂) ℝ (K.HilbertChain k)) (lam₂ : Fin N₂ → ℝ)
    (hu₂ : ∀ j, K.hodgeLaplacian hw k (u₂ j) = lam₂ j • u₂ j)
    (t : ℝ) (f : K.HilbertChain k) :
    heatSmooth K u₁ lam₁ t f = heatSmooth K u₂ lam₂ t f := by
  have hsymm : (K.hodgeLaplacian hw k : K.HilbertChain k →ₗ[ℝ] K.HilbertChain k).IsSymmetric :=
    ((ContinuousLinearMap.isPositive_toLinearMap_iff (K.hodgeLaplacian hw k)).mpr
      (K.isPositive_hodgeLaplacian hw k)).isSymmetric
  have hexp_inner : ∀ (i : Fin N₁) (j : Fin N₂),
      Real.exp (-lam₁ i * t) * ⟪u₁ i, u₂ j⟫_ℝ = Real.exp (-lam₂ j * t) * ⟪u₁ i, u₂ j⟫_ℝ := by
    intro i j
    have hlam : lam₁ i * ⟪u₁ i, u₂ j⟫_ℝ = lam₂ j * ⟪u₁ i, u₂ j⟫_ℝ := by
      calc lam₁ i * ⟪u₁ i, u₂ j⟫_ℝ
          = ⟪lam₁ i • u₁ i, u₂ j⟫_ℝ := (real_inner_smul_left (u₁ i) (u₂ j) (lam₁ i)).symm
        _ = ⟪K.hodgeLaplacian hw k (u₁ i), u₂ j⟫_ℝ := by rw [hu₁ i]
        _ = ⟪u₁ i, K.hodgeLaplacian hw k (u₂ j)⟫_ℝ := hsymm (u₁ i) (u₂ j)
        _ = ⟪u₁ i, lam₂ j • u₂ j⟫_ℝ := by rw [hu₂ j]
        _ = lam₂ j * ⟪u₁ i, u₂ j⟫_ℝ := real_inner_smul_right (u₁ i) (u₂ j) (lam₂ j)
    by_cases h0 : ⟪u₁ i, u₂ j⟫_ℝ = 0
    · simp [h0]
    · have hlam_eq : lam₁ i = lam₂ j := mul_right_cancel₀ h0 hlam
      rw [hlam_eq]
  rw [heatSmooth_def, heatSmooth_def]
  have hu₁_expand : ∀ i : Fin N₁,
      (Real.exp (-lam₁ i * t) * ⟪f, u₁ i⟫_ℝ) • u₁ i =
        ∑ j : Fin N₂, (Real.exp (-lam₂ j * t) * (⟪f, u₁ i⟫_ℝ * ⟪u₁ i, u₂ j⟫_ℝ)) • u₂ j := by
    intro i
    nth_rw 2 [← u₂.sum_repr' (u₁ i)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, real_inner_comm (u₁ i) (u₂ j)]
    have hcoeff : Real.exp (-lam₁ i * t) * ⟪f, u₁ i⟫_ℝ * ⟪u₁ i, u₂ j⟫_ℝ =
        Real.exp (-lam₂ j * t) * (⟪f, u₁ i⟫_ℝ * ⟪u₁ i, u₂ j⟫_ℝ) := by
      calc Real.exp (-lam₁ i * t) * ⟪f, u₁ i⟫_ℝ * ⟪u₁ i, u₂ j⟫_ℝ
          = (Real.exp (-lam₁ i * t) * ⟪u₁ i, u₂ j⟫_ℝ) * ⟪f, u₁ i⟫_ℝ := by ring
        _ = (Real.exp (-lam₂ j * t) * ⟪u₁ i, u₂ j⟫_ℝ) * ⟪f, u₁ i⟫_ℝ := by rw [hexp_inner i j]
        _ = Real.exp (-lam₂ j * t) * (⟪f, u₁ i⟫_ℝ * ⟪u₁ i, u₂ j⟫_ℝ) := by ring
    rw [hcoeff]
  simp_rw [hu₁_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  congr 2
  conv_rhs => rw [← u₁.sum_repr' f]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm f (u₁ i)]

/-- Eigenbasis independence of the spectral heat kernel `K_t(c₁, c₂)`: any two orthonormal
eigenbases `(u₁, lam₁)` and `(u₂, lam₂)` of `K.hodgeLaplacian hw k` yield the same kernel value. -/
theorem heatKernel_eq_of_eigenbasis [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)]
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w)
    {k N₁ N₂ : ℕ}
    (u₁ : OrthonormalBasis (Fin N₁) ℝ (K.HilbertChain k)) (lam₁ : Fin N₁ → ℝ)
    (hu₁ : ∀ i, K.hodgeLaplacian hw k (u₁ i) = lam₁ i • u₁ i)
    (u₂ : OrthonormalBasis (Fin N₂) ℝ (K.HilbertChain k)) (lam₂ : Fin N₂ → ℝ)
    (hu₂ : ∀ j, K.hodgeLaplacian hw k (u₂ j) = lam₂ j • u₂ j)
    (t : ℝ) (c₁ c₂ : K.RealizationCell k) :
    heatKernel K u₁ lam₁ t c₁ c₂ = heatKernel K u₂ lam₂ t c₁ c₂ := by
  have hcol : ∀ {N : ℕ} (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ),
      heatKernel K u lam t c₁ c₂ = (heatSmooth K u lam t (K.hilbertBasis k c₂)) c₁ := by
    intro N u lam
    rw [heatKernel_apply, heatSmooth_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [K.inner_hilbertBasis_left]
    ring
  rw [hcol u₁ lam₁, hcol u₂ lam₂, heatSmooth_eq_of_eigenbasis K hw u₁ lam₁ hu₁ u₂ lam₂ hu₂]

/-- Uniqueness of solution to the Hodge heat diffusion Cauchy problem: any differentiable path
`y : ℝ → K.HilbertChain k` satisfying `y 0 = f` and `y'(s) = -L_k (y s)` for all `s : ℝ`
coincides with `heatSmooth K u lam t f` for all `t : ℝ`. -/
theorem eq_heatSmooth_of_hasDerivAt [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)]
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w)
    {k N : ℕ} (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ)
    (hu : ∀ j, K.hodgeLaplacian hw k (u j) = lam j • u j)
    (f : K.HilbertChain k) {y : ℝ → K.HilbertChain k}
    (hy0 : y 0 = f) (hy : ∀ s : ℝ, HasDerivAt y (-K.hodgeLaplacian hw k (y s)) s)
    (t : ℝ) :
    y t = heatSmooth K u lam t f := by
  have hsymm : (K.hodgeLaplacian hw k : K.HilbertChain k →ₗ[ℝ] K.HilbertChain k).IsSymmetric :=
    ((ContinuousLinearMap.isPositive_toLinearMap_iff (K.hodgeLaplacian hw k)).mpr
      (K.isPositive_hodgeLaplacian hw k)).isSymmetric
  have hmode : ∀ j : Fin N, ⟪y t, u j⟫_ℝ = Real.exp (-lam j * t) * ⟪f, u j⟫_ℝ := by
    intro j
    let φ : ℝ → ℝ := fun s ↦ Real.exp (lam j * s) * ⟪y s, u j⟫_ℝ
    have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := by
      intro s
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (lam j * r))
          (Real.exp (lam j * s) * lam j) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ lam j * r) (lam j) s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul (lam j)
        exact hlin.exp
      have hinner : HasDerivAt (fun r : ℝ ↦ ⟪y r, u j⟫_ℝ)
          ⟪-K.hodgeLaplacian hw k (y s), u j⟫_ℝ s := by
        simpa only [inner_zero_right, zero_add] using
          (hy s).inner ℝ (hasDerivAt_const s (u j))
      have hprod := hexp.fun_mul hinner
      have hadj : ⟪K.hodgeLaplacian hw k (y s), u j⟫_ℝ = lam j * ⟪y s, u j⟫_ℝ := by
        calc ⟪K.hodgeLaplacian hw k (y s), u j⟫_ℝ
            = ⟪y s, K.hodgeLaplacian hw k (u j)⟫_ℝ := hsymm (y s) (u j)
          _ = ⟪y s, lam j • u j⟫_ℝ := by rw [hu j]
          _ = lam j * ⟪y s, u j⟫_ℝ := real_inner_smul_right (y s) (u j) (lam j)
      have hzero :
          Real.exp (lam j * s) * lam j * ⟪y s, u j⟫_ℝ +
            Real.exp (lam j * s) * ⟪-K.hodgeLaplacian hw k (y s), u j⟫_ℝ = 0 := by
        rw [inner_neg_left, hadj]
        ring
      simpa only [φ, hzero] using hprod
    have hconst : φ t = φ 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt) (fun s ↦ (hφ s).deriv) t 0
    simp only [φ, mul_zero, Real.exp_zero, one_mul, hy0] at hconst
    calc ⟪y t, u j⟫_ℝ
        = Real.exp (-lam j * t) * (Real.exp (lam j * t) * ⟪y t, u j⟫_ℝ) := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
      _ = Real.exp (-lam j * t) * ⟪f, u j⟫_ℝ := by rw [hconst]
  rw [← u.sum_repr' (y t), heatSmooth_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, hmode j]

end HeatKernel

/-! ### 2. Optimal Hilbert Space Projection of Truncated Heat Expansion -/

section TheoremHilbert

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- The truncated heat kernel expansion `heatTrunc K u lam t S f` lies in the subspace spanned by
the selected eigenvectors `{u_j : j ∈ S}`. -/
theorem heatTrunc_mem_span {k N : ℕ} (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t : ℝ) (S : Finset (Fin N)) (f : K.HilbertChain k) :
    heatTrunc K u lam t S f ∈
      Submodule.span ℝ ((u : Fin N → K.HilbertChain k) '' (S : Set (Fin N))) := by
  rw [heatTrunc_def]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- Orthogonal projection identity: the truncated heat kernel expansion over `S` equals the
orthogonal projection (`starProjection`) of `heatSmooth K u lam t f` onto
`U = span {u_j : j ∈ S}`. -/
theorem heatTrunc_eq_starProjection [Finite (TauCeti.SetLike.Face K)] {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ) (t : ℝ)
    (S : Finset (Fin N)) (f : K.HilbertChain k) :
    heatTrunc K u lam t S f =
      (Submodule.span ℝ
        ((u : Fin N → K.HilbertChain k) '' (S : Set (Fin N)))).starProjection
        (heatSmooth K u lam t f) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (heatTrunc_mem_span K u lam t S f) fun w hw ↦ ?_
  have hdiff : heatSmooth K u lam t f - heatTrunc K u lam t S f =
      ∑ j ∈ Finset.univ \ S, (Real.exp (-lam j * t) * ⟪f, u j⟫_ℝ) • u j := by
    rw [heatSmooth_def, heatTrunc_def, Finset.sum_sdiff_eq_sub (Finset.subset_univ S)]
  rw [hdiff]
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun r x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
  rintro _ ⟨i, hiS, rfl⟩
  rw [sum_inner]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hji : j ≠ i := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hiS)
  rw [real_inner_smul_left, u.inner_eq_zero hji, mul_zero]

/-- Best approximation in subspace: among all `v ∈ U = span {u_j : j ∈ S}`, the truncated heat
kernel expansion `heatTrunc K u lam t S f` minimizes `‖heatSmooth K u lam t f - v‖ ^ 2`. -/
theorem norm_sq_heatSmooth_sub_heatTrunc_le [Finite (TauCeti.SetLike.Face K)] {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ) (t : ℝ)
    (S : Finset (Fin N)) (f : K.HilbertChain k) {v : K.HilbertChain k}
    (hv : v ∈ Submodule.span ℝ ((u : Fin N → K.HilbertChain k) '' (S : Set (Fin N)))) :
    ‖heatSmooth K u lam t f - heatTrunc K u lam t S f‖ ^ 2 ≤
      ‖heatSmooth K u lam t f - v‖ ^ 2 := by
  let U := Submodule.span ℝ ((u : Fin N → K.HilbertChain k) '' (S : Set (Fin N)))
  let y := heatSmooth K u lam t f
  let p := heatTrunc K u lam t S f
  have hp_proj : p = U.starProjection y := heatTrunc_eq_starProjection K u lam t S f
  have hp_mem : p ∈ U := heatTrunc_mem_span K u lam t S f
  have hortho : ⟪y - p, p - v⟫_ℝ = 0 := by
    have h0 := U.starProjection_inner_eq_zero y (p - v) (U.sub_mem hp_mem hv)
    rwa [← hp_proj] at h0
  have hsplit : y - v = (y - p) + (p - v) := by abel
  have hpyth : ‖y - v‖ ^ 2 = ‖y - p‖ ^ 2 + ‖p - v‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, hortho]
    ring
  change ‖y - p‖ ^ 2 ≤ ‖y - v‖ ^ 2
  linarith [sq_nonneg ‖p - v‖]

/-- Uniqueness of minimizer: equality `‖heatSmooth K u lam t f - v‖ ^ 2 =
‖heatSmooth K u lam t f - heatTrunc K u lam t S f‖ ^ 2` holds for `v ∈ U` if and only if
`v = heatTrunc K u lam t S f`. -/
theorem norm_sq_heatSmooth_sub_eq_iff [Finite (TauCeti.SetLike.Face K)] {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ) (t : ℝ)
    (S : Finset (Fin N)) (f : K.HilbertChain k) {v : K.HilbertChain k}
    (hv : v ∈ Submodule.span ℝ ((u : Fin N → K.HilbertChain k) '' (S : Set (Fin N)))) :
    ‖heatSmooth K u lam t f - v‖ ^ 2 =
      ‖heatSmooth K u lam t f - heatTrunc K u lam t S f‖ ^ 2 ↔
      v = heatTrunc K u lam t S f := by
  let U := Submodule.span ℝ ((u : Fin N → K.HilbertChain k) '' (S : Set (Fin N)))
  let y := heatSmooth K u lam t f
  let p := heatTrunc K u lam t S f
  have hp_proj : p = U.starProjection y := heatTrunc_eq_starProjection K u lam t S f
  have hp_mem : p ∈ U := heatTrunc_mem_span K u lam t S f
  have hortho : ⟪y - p, p - v⟫_ℝ = 0 := by
    have h0 := U.starProjection_inner_eq_zero y (p - v) (U.sub_mem hp_mem hv)
    rwa [← hp_proj] at h0
  have hsplit : y - v = (y - p) + (p - v) := by abel
  have hpyth : ‖y - v‖ ^ 2 = ‖y - p‖ ^ 2 + ‖p - v‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, hortho]
    ring
  change ‖y - v‖ ^ 2 = ‖y - p‖ ^ 2 ↔ v = p
  rw [hpyth]
  constructor
  · intro heq
    have hnorm0 : ‖p - v‖ = 0 := by
      have hsq0 : ‖p - v‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  · rintro rfl
    simp

/-- Degree-`d` specialization onto `U_d = span {u_0, ..., u_d}`. -/
theorem norm_sq_heatSmooth_sub_heatTrunc_Iic_le [Finite (TauCeti.SetLike.Face K)] {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ) (t : ℝ)
    (d : Fin N) (f : K.HilbertChain k) {v : K.HilbertChain k}
    (hv : v ∈ Submodule.span ℝ
      ((u : Fin N → K.HilbertChain k) '' (Finset.Iic d : Set (Fin N)))) :
    ‖heatSmooth K u lam t f - heatTrunc K u lam t (Finset.Iic d) f‖ ^ 2 ≤
      ‖heatSmooth K u lam t f - v‖ ^ 2 :=
  norm_sq_heatSmooth_sub_heatTrunc_le K u lam t (Finset.Iic d) f hv

/-- Direct diffusion-solution formulation of optimal low-frequency truncation: for any solution `y`
to the Hodge heat diffusion Cauchy problem with initial condition `y 0 = f`, the degree-`d`
truncated heat kernel expansion `heatTrunc K u lam t (Finset.Iic d) f` belongs to
`U = span {u_0, ..., u_d}`, minimizes `v ↦ ‖y t - v‖ ^ 2` over `U`, and is the unique minimizer
in `U`. -/
theorem theorem_1_heatTrunc_minimizes_diffusion [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ)
    (hu : ∀ j, K.hodgeLaplacian hw k (u j) = lam j • u j)
    (d : Fin N) (f : K.HilbertChain k) {y : ℝ → K.HilbertChain k}
    (hy0 : y 0 = f) (hy : ∀ s : ℝ, HasDerivAt y (-K.hodgeLaplacian hw k (y s)) s)
    (t : ℝ) :
    let U := Submodule.span ℝ ((u : Fin N → K.HilbertChain k) '' (Finset.Iic d : Set (Fin N)))
    heatTrunc K u lam t (Finset.Iic d) f ∈ U ∧
      IsMinOn (fun v ↦ ‖y t - v‖ ^ 2) U (heatTrunc K u lam t (Finset.Iic d) f) ∧
      ∀ v ∈ U,
        ‖y t - v‖ ^ 2 = ‖y t - heatTrunc K u lam t (Finset.Iic d) f‖ ^ 2 ↔
          v = heatTrunc K u lam t (Finset.Iic d) f := by
  intro U
  have hsol : y t = heatSmooth K u lam t f :=
    eq_heatSmooth_of_hasDerivAt K hw u lam hu f hy0 hy t
  refine ⟨heatTrunc_mem_span K u lam t (Finset.Iic d) f, ?_, ?_⟩
  · intro v hv
    rw [hsol]
    exact norm_sq_heatSmooth_sub_heatTrunc_Iic_le K u lam t d f hv
  · intro v hv
    rw [hsol]
    exact norm_sq_heatSmooth_sub_eq_iff K u lam t (Finset.Iic d) f hv

end TheoremHilbert

/-! ### 3. Empirical Cross-Network Variance Reduction -/

section VarianceReduction

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- Empirical cell variance is always nonnegative. -/
theorem cellVariance_nonneg {k M : ℕ} (f : Fin M → K.HilbertChain k) (c : K.RealizationCell k) :
    0 ≤ cellVariance K f c := by
  rw [cellVariance_apply]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun q _ ↦ sq_nonneg _)

private theorem norm_sq_heatSmooth_le {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) {t : ℝ} (ht : 0 ≤ t) (x : K.HilbertChain k) :
    ‖heatSmooth K u lam t x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hnorm_x : ‖x‖ ^ 2 = ∑ j : Fin N, ⟪x, u j⟫_ℝ ^ 2 := by
    rw [← u.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [u.repr_apply_apply, real_inner_comm]
  have hnorm_sx : ‖heatSmooth K u lam t x‖ ^ 2 =
      ∑ j : Fin N, (Real.exp (-lam j * t) * ⟪x, u j⟫_ℝ) ^ 2 := by
    rw [← u.repr.norm_map (heatSmooth K u lam t x), EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [u.repr_apply_apply, heatSmooth_def, inner_sum]
    congr 1
    rw [Finset.sum_eq_single j]
    · rw [real_inner_smul_right, u.inner_eq_one, mul_one]
    · intro i _ hij
      rw [real_inner_smul_right, u.inner_eq_zero hij.symm, mul_zero]
    · simp
  rw [hnorm_sx, hnorm_x]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_pow]
  have hexp_le : Real.exp (-lam j * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hlam j)) ht)
  have hexp_sq : Real.exp (-lam j * t) ^ 2 ≤ 1 := by
    nlinarith [Real.exp_pos (-lam j * t)]
  exact mul_le_of_le_one_left (sq_nonneg _) hexp_sq

private def sampleMeanChain {k M : ℕ} (f : Fin M → K.HilbertChain k) : K.HilbertChain k :=
  (1 / (M : ℝ)) • ∑ q : Fin M, f q

private theorem sampleMeanChain_apply {k M : ℕ} (f : Fin M → K.HilbertChain k)
    (c : K.RealizationCell k) :
    sampleMeanChain K f c = cellMean K f c := by
  rw [sampleMeanChain, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply, smul_eq_mul,
    cellMean_apply]

private theorem heatSmooth_sub_sampleMeanChain {k M N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ) (t : ℝ)
    (f : Fin M → K.HilbertChain k) (q : Fin M) (c : K.RealizationCell k) :
    (heatSmooth K u lam t (f q - sampleMeanChain K f)) c =
      (heatSmooth K u lam t (f q)) c -
        cellMean K (fun r ↦ heatSmooth K u lam t (f r)) c := by
  have hmean :
      heatSmooth K u lam t (sampleMeanChain K f) =
        sampleMeanChain K (fun r ↦ heatSmooth K u lam t (f r)) := by
    unfold sampleMeanChain
    rw [heatSmooth_smul]
    congr 1
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty => simp [heatSmooth_zero_chain]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, heatSmooth_add, ih]
  rw [heatSmooth_sub, hmean, lp.coeFn_sub, Pi.sub_apply, sampleMeanChain_apply]

/-- Total cross-cell variance reduction: for any sample `f : Fin M → ℋ_k(K)` and diffusion time
`t ≥ 0`, heat kernel smoothing decreases total empirical variance summed across all `k`-cells. -/
theorem total_cellVariance_heatSmooth_le {k M N : ℕ} [Fintype (K.RealizationCell k)]
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) {t : ℝ} (ht : 0 ≤ t) (f : Fin M → K.HilbertChain k) :
    ∑ c : K.RealizationCell k, cellVariance K (fun q ↦ heatSmooth K u lam t (f q)) c ≤
      ∑ c : K.RealizationCell k, cellVariance K f c := by
  let g : Fin M → K.HilbertChain k := fun q ↦ f q - sampleMeanChain K f
  have htot_orig :
      ∑ c : K.RealizationCell k, cellVariance K f c =
        (1 / (M : ℝ)) * ∑ q : Fin M, ‖g q‖ ^ 2 := by
    simp only [cellVariance_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [g, sampleMeanChain_apply, sq]
  have htot_smooth :
      ∑ c : K.RealizationCell k, cellVariance K (fun q ↦ heatSmooth K u lam t (f q)) c =
        (1 / (M : ℝ)) * ∑ q : Fin M, ‖heatSmooth K u lam t (g q)‖ ^ 2 := by
    simp only [cellVariance_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [heatSmooth_sub_sampleMeanChain K u lam t f q c]
    simp [sq]
  rw [htot_smooth, htot_orig]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg M))
  exact Finset.sum_le_sum fun q _ ↦ norm_sq_heatSmooth_le K u lam hlam ht (g q)

/-- Pointwise single-cell variance reduction under uncorrelated isotropic covariance: if the
empirical cross-cell covariance is diagonal with common variance `σsq`, then heat kernel smoothing
reduces empirical variance at every individual `k`-cell `c` for all `t ≥ 0`. -/
theorem cellVariance_heatSmooth_le_of_uncorrelated [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] {k M N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) {t : ℝ} (ht : 0 ≤ t) (f : Fin M → K.HilbertChain k)
    (σsq : ℝ)
    (hcov : ∀ c₁ c₂ : K.RealizationCell k,
      (1 / (M : ℝ)) * ∑ q : Fin M,
        (f q c₁ - cellMean K f c₁) * (f q c₂ - cellMean K f c₂) =
        if c₁ = c₂ then σsq else 0)
    (c : K.RealizationCell k) :
    cellVariance K (fun q ↦ heatSmooth K u lam t (f q)) c ≤ cellVariance K f c := by
  classical
  let := Fintype.ofFinite (K.RealizationCell k)
  let g : Fin M → K.HilbertChain k := fun q ↦ f q - sampleMeanChain K f
  have hvar_c : cellVariance K f c = σsq := by
    have h := hcov c c
    simp only [↓reduceIte, ← sq] at h
    simpa [cellVariance_apply] using h
  have hσ_nonneg : 0 ≤ σsq := hvar_c ▸ cellVariance_nonneg K f c
  have hg_apply : ∀ (q : Fin M) (d : K.RealizationCell k),
      g q d = f q d - cellMean K f d := by
    intro q d
    simp [g, sampleMeanChain_apply]
  have hsmooth_expand :
      cellVariance K (fun q ↦ heatSmooth K u lam t (f q)) c =
        σsq * ∑ d : K.RealizationCell k, heatKernel K u lam t c d ^ 2 := by
    rw [cellVariance_apply]
    have hterm : ∀ q : Fin M,
        ((heatSmooth K u lam t (f q)) c -
          cellMean K (fun r ↦ heatSmooth K u lam t (f r)) c) ^ 2 =
          ∑ d₁ : K.RealizationCell k, ∑ d₂ : K.RealizationCell k,
            heatKernel K u lam t c d₁ * heatKernel K u lam t c d₂ * (g q d₁ * g q d₂) := by
      intro q
      rw [← heatSmooth_sub_sampleMeanChain K u lam t f q c,
        heatSmooth_apply_eq_sum_heatKernel K u lam t (g q) c, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hswap₂ :
        (∑ d₁ : K.RealizationCell k,
          (1 / (M : ℝ)) * ∑ q : Fin M, ∑ d₂ : K.RealizationCell k,
            heatKernel K u lam t c d₁ * heatKernel K u lam t c d₂ * (g q d₁ * g q d₂)) =
          ∑ d₁ : K.RealizationCell k, ∑ d₂ : K.RealizationCell k,
            heatKernel K u lam t c d₁ * heatKernel K u lam t c d₂ *
              ((1 / (M : ℝ)) * ∑ q : Fin M, g q d₁ * g q d₂) := by
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      simp only [← Finset.mul_sum]
      ring
    rw [hswap₂]
    have hcov_g : ∀ d₁ d₂ : K.RealizationCell k,
        (1 / (M : ℝ)) * ∑ q : Fin M, g q d₁ * g q d₂ = if d₁ = d₂ then σsq else 0 := by
      intro d₁ d₂
      simp_rw [hg_apply]
      exact hcov d₁ d₂
    simp_rw [hcov_g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.sum_eq_single d₁]
    · simp [sq, mul_comm]
    · intro d₂ _ hd₂
      simp [hd₂.symm]
    · simp
  have hkernel_sum_le : ∑ d : K.RealizationCell k, heatKernel K u lam t c d ^ 2 ≤ 1 := by
    have hcol : ∀ d : K.RealizationCell k,
        heatKernel K u lam t c d = (heatSmooth K u lam t (K.hilbertBasis k c)) d := by
      intro d
      rw [heatKernel_apply, heatSmooth_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [K.inner_hilbertBasis_left]
    have hnorm_col :
        ∑ d : K.RealizationCell k, heatKernel K u lam t c d ^ 2 =
          ‖heatSmooth K u lam t (K.hilbertBasis k c)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hcol d]
      simp [sq]
    rw [hnorm_col]
    calc ‖heatSmooth K u lam t (K.hilbertBasis k c)‖ ^ 2
        ≤ ‖K.hilbertBasis k c‖ ^ 2 := norm_sq_heatSmooth_le K u lam hlam ht (K.hilbertBasis k c)
      _ = 1 := by rw [K.norm_hilbertBasis]; norm_num
  rw [hsmooth_expand, hvar_c]
  exact mul_le_of_le_one_right hσ_nonneg hkernel_sum_le

end VarianceReduction

end Papers.arxiv_2511_06153

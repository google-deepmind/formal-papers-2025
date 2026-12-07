module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yada, Ryotaro Suzuki, Yosuke
   Mitsuhashi, Nobuyuki Yoshioka, "Non-Haar random circuits form unitary designs as fast as Haar
   random circuits", arXiv:2504.07390, https://arxiv.org/abs/2504.07390, DOI:
   https://doi.org/10.1103/q172-8cmt. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07390.RelativeDesign
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
import TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition

/-!
# Brandão–Harrow–Horodecki Lemma 4 Bridge (`arXiv:2504.07390`)

This file proves the Brandão–Harrow–Horodecki (2016) Lemma 4 bridge referenced in Yada, Suzuki,
Mitsuhashi, and Yoshioka (`arXiv:2504.07390`, `main.tex` lines 161
and 288–289) unconditionally under standard Lean axioms:

* `opNormMat_choiMatrix_sub_le`: Frobenius reshuffling bound
  `\|J(\Phi_\nu^{(t)}) - J(\Phi_{\mathrm{Haar}}^{(t)})\|_{\mathrm{op}} \le`
  `q^t \|M_\nu^{(t)} - M_{\mathrm{Haar}}^{(t)}\|_{\mathrm{op}}`.
* `IsApproxUnitaryDesign.isRelativeApproxUnitaryDesign`: any `\varepsilon`-approximate unitary
  `t`-design in the moment-operator sense (Definition 1) is automatically a relative-error
  `\varepsilon`-approximate unitary `t`-design, proved from `TauCeti`'s unitary irreducible
  decomposition and Schur orthogonality (`\lambda_{\min}^+(J(\Phi_{\mathrm{Haar}}^{(t)})) \ge`
  `q^{-t}`).
* `diamondNorm_twirlChannelLM_sub_le`, `IsApproxUnitaryDesign.isAdditiveApproxUnitaryDesign`,
  and `IsRelativeApproxUnitaryDesign.traceNorm_twirlChannelAncilla_sub_le_of_posSemidef`: the
  diamond-norm (additive-error) clause of Brandão–Harrow–Horodecki (2016) Lemma 4, proving
  `\|\Phi_\nu^{(t)} - \Phi_{\mathrm{Haar}}^{(t)}\|_\diamond \le q^t \|M_\nu^{(t)} -`
  `M_{\mathrm{Haar}}^{(t)}\|_{\mathrm{op}} \le \varepsilon / q^t \le \varepsilon`, and
  `\|(\Phi_\nu^{(t)} - \Phi_{\mathrm{Haar}}^{(t)}) \otimes \mathrm{id}_\kappa(\rho)\|_1`
  `\le \varepsilon \cdot \mathrm{Re}\,\mathrm{tr}(\rho)` for every finite ancilla `\kappa` and
  positive semidefinite state `\rho`.
-/

public section

open Matrix MeasureTheory
open scoped MeasureTheory InnerProductSpace

namespace Papers.arxiv_2504_07390

section BHHBridge

/-- Frobenius (Hilbert–Schmidt) norm upper bound on the `L^2` operator norm:
`\|A\|_{\mathrm{op}}^2 \le \sum_{i, j} \|A_{i, j}\|^2`. -/
private lemma opNormMat_sq_le_frobenius {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    opNormMat A ^ 2 ≤ ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 := by
  have hle : opNormMat A ≤ Real.sqrt (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) := by
    rw [opNormMat_eq_norm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ^ 2 ≤
        (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      calc
        ∑ i : n, ‖∑ j : n, A i j * x.ofLp j‖ ^ 2
          ≤ ∑ i : n, (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖x.ofLp j‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have htri : ‖∑ j : n, A i j * x.ofLp j‖ ≤ ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ :=
              le_trans (norm_sum_le _ _) (by simp_rw [norm_mul]; rfl)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖)
            have hsq1 : ‖∑ j : n, A i j * x.ofLp j‖ ^ 2 ≤
                (∑ j : n, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
            exact le_trans hsq1 hcs
        _ = (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
            rw [← Finset.sum_mul]
    have hsqrt_sq : (Real.sqrt (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) * ‖x‖) ^ 2 =
        (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
      rw [mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A x),
      mul_nonneg (Real.sqrt_nonneg (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2)) (norm_nonneg x)]
  have hnn : 0 ≤ ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have := pow_le_pow_left₀ (opNormMat_nonneg A) hle 2
  rwa [Real.sq_sqrt hnn] at this

/-- Frobenius norm bounded by `\sqrt{|n|} \cdot \|A\|_{\mathrm{op}}`. -/
private lemma frobenius_le_card_mul_opNormMat_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 ≤ (Fintype.card n : ℝ) * opNormMat A ^ 2 := by
  have hcol : ∀ j : n, ∑ i : n, ‖A i j‖ ^ 2 ≤ opNormMat A ^ 2 := by
    intro j
    let ej : EuclideanSpace ℂ n := EuclideanSpace.single j 1
    have hej : ‖ej‖ = 1 := by simp [ej]
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) A ej =
        WithLp.toLp 2 (fun i ↦ A i j) := by
      ext i
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, ej, EuclideanSpace.single,
        PiLp.single_apply]
    have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A ej‖ ≤ opNormMat A * ‖ej‖ := by
      rw [opNormMat_eq_norm_toEuclideanCLM]
      exact ContinuousLinearMap.le_opNorm _ ej
    rw [hej, mul_one, hmul] at hnorm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [EuclideanSpace.norm_sq_eq] at hsq
  calc
    ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2
      = ∑ j : n, ∑ i : n, ‖A i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _j : n, opNormMat A ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (Fintype.card n : ℝ) * opNormMat A ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- The Choi reshuffling preserves Frobenius norm, so
`\|J(\Phi_\nu^{(t)}) - J(\Phi_{\mathrm{Haar}}^{(t)})\|_{\mathrm{op}} \le`
`q^t \|M_\nu^{(t)} - M_{\mathrm{Haar}}^{(t)}\|_{\mathrm{op}}`. -/
lemma opNormMat_choiMatrix_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    opNormMat (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) ≤
      ((Fintype.card ι : ℝ) ^ t) * opNormMat (residualOp ν t) := by
  have hfrob_eq :
      ∑ p : (Fin t → ι) × (Fin t → ι), ∑ q : (Fin t → ι) × (Fin t → ι),
        ‖(choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) p q‖ ^ 2 =
      ∑ p : (Fin t → ι) × (Fin t → ι), ∑ q : (Fin t → ι) × (Fin t → ι),
        ‖residualOp ν t p q‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, Matrix.sub_apply, choiMatrix_apply, residualOp_eq,
      haarMomentOp_eq_momentOp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
  have hcard : (Fintype.card ((Fin t → ι) × (Fin t → ι)) : ℝ) = ((Fintype.card ι : ℝ) ^ t) ^ 2 := by
    simp [Fintype.card_prod, Fintype.card_fin, sq]
  have hsq : opNormMat (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) ^ 2 ≤
      (((Fintype.card ι : ℝ) ^ t) * opNormMat (residualOp ν t)) ^ 2 := by
    calc
      opNormMat (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) ^ 2
        ≤ ∑ p, ∑ q, ‖(choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) p q‖ ^ 2 :=
          opNormMat_sq_le_frobenius _
      _ = ∑ p, ∑ q, ‖residualOp ν t p q‖ ^ 2 := hfrob_eq
      _ ≤ (Fintype.card ((Fin t → ι) × (Fin t → ι)) : ℝ) * opNormMat (residualOp ν t) ^ 2 :=
          frobenius_le_card_mul_opNormMat_sq _
      _ = (((Fintype.card ι : ℝ) ^ t) * opNormMat (residualOp ν t)) ^ 2 := by
          rw [hcard]; ring
  nlinarith [opNormMat_nonneg (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t),
    mul_nonneg (pow_nonneg (Nat.cast_nonneg (Fintype.card ι)) t)
      (opNormMat_nonneg (residualOp ν t))]

/-- Rescaling an equivalence between two finite-dimensional irreducible unitary representations
over `ℂ` produces a unitary intertwiner (`V ≃ₗᵢ[ℂ] W`). -/
private lemma exists_linearIsometryEquiv_intertwining
    {G V W : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {π : ContRepresentation ℂ G V} {ρ : ContRepresentation ℂ G W}
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary)
    (hirrπ : Representation.IsIrreducible π.toRepresentation)
    (e : ContRepresentation.Equiv π ρ) :
    ∃ U : V ≃ₗᵢ[ℂ] W, ∀ (g : G) (v : V), U (π g v) = ρ g (U v) := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let T : ContIntertwiningMap π ρ := e.toContIntertwiningMap
  let S : ContIntertwiningMap π π := (T.adjoint hπ hρ).comp T
  obtain ⟨c, hc⟩ := π.exists_eq_smul_one_of_isIrreducible hirrπ S
  have hnt : Nontrivial V := Representation.IsIrreducible.nontrivial hirrπ
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hTv₀ : T v₀ ≠ 0 := by
    intro hzero
    apply hv₀
    have hinj : Function.Injective T := e.toContinuousLinearEquiv.injective
    exact hinj (by simpa [map_zero] using hzero)
  have hinner : ∀ v : V, ⟪T v, T v⟫_ℂ = c * ⟪v, v⟫_ℂ := by
    intro v
    have h1 : ⟪T v, T v⟫_ℂ = ⟪v, S v⟫_ℂ := by
      have hSv : S v = ContinuousLinearMap.adjoint T.toContinuousLinearMap (T v) := by
        change (T.adjoint hπ hρ) (T v) = _
        exact ContIntertwiningMap.adjoint_apply T hπ hρ (T v)
      rw [hSv]
      exact (ContinuousLinearMap.adjoint_inner_right T.toContinuousLinearMap v (T v)).symm
    have h2 : S v = c • v := by
      have := congrArg (fun f : ContIntertwiningMap π π ↦ f v) hc
      simpa [ContIntertwiningMap.smul_apply, ContIntertwiningMap.one_apply] using this
    rw [h1, h2, inner_smul_right]
  have hinner_norm : ∀ v : V, ((‖T v‖ ^ 2 : ℝ) : ℂ) = c * ((‖v‖ ^ 2 : ℝ) : ℂ) := fun v ↦ by
    have h0 := hinner v
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h0
    simpa [Complex.ofReal_pow] using h0
  have hc_pos : 0 < c.re := by
    have hre := congrArg Complex.re (hinner_norm v₀)
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hv₀_pos : 0 < ‖v₀‖ ^ 2 := by positivity
    have hTv₀_pos : 0 < ‖T v₀‖ ^ 2 := by positivity
    nlinarith
  have hc_eq : (c.re : ℂ) = c := by
    have him := congrArg Complex.im (hinner_norm v₀)
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
    have hv₀_ne : ‖v₀‖ ^ 2 ≠ 0 := by positivity
    have hcim : c.im = 0 := (mul_eq_zero.mp him.symm).resolve_right hv₀_ne
    exact Complex.ext rfl hcim.symm
  set α : ℝ := (Real.sqrt c.re)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr hc_pos)
  have hα_sq : α ^ 2 * c.re = 1 := by
    dsimp only [α]
    rw [inv_pow, Real.sq_sqrt hc_pos.le, inv_mul_cancel₀ hc_pos.ne']
  have hnorm : ∀ v : V, ‖(α : ℂ) • T v‖ = ‖v‖ := by
    intro v
    have hsq : ‖(α : ℂ) • T v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, mul_pow]
      have hre := congrArg Complex.re (hinner_norm v)
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
      rw [hre, ← mul_assoc, hα_sq, one_mul]
    nlinarith [norm_nonneg ((α : ℂ) • T v), norm_nonneg v]
  let f' : V ≃ₗ[ℂ] W :=
    e.toContinuousLinearEquiv.toLinearEquiv.trans
      (LinearEquiv.smulOfNeZero ℂ W (α : ℂ) (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
  let U : V ≃ₗᵢ[ℂ] W :=
    { toLinearEquiv := f'
      norm_map' := fun v ↦ hnorm v }
  refine ⟨U, fun g v ↦ ?_⟩
  change (α : ℂ) • T (π g v) = ρ g ((α : ℂ) • T v)
  rw [T.isIntertwining, map_smul]

/-- Tensor-power unitary representation `\rho(U) = U^{\otimes t}` of `U(\iota)` on
`EuclideanSpace ℂ (Fin t → ι)`. -/
private noncomputable def tensorPowerContRep (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    ContRepresentation ℂ (Matrix.unitaryGroup ι ℂ) (EuclideanSpace ℂ (Fin t → ι)) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun U ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)))
      map_one' := by
        change Matrix.toEuclideanCLM (𝕜 := ℂ)
            (Matrix.piKronecker (fun _ : Fin t ↦ (1 : Matrix ι ι ℂ))) = 1
        rw [Matrix.piKronecker_one, map_one]
      map_mul' := fun U V ↦ by
        change Matrix.toEuclideanCLM (𝕜 := ℂ)
            (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ))) = _
        rw [← Matrix.piKronecker_mul, map_mul] }

private lemma continuous_tensorPowerContRep (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    Continuous (tensorPowerContRep ι t) := by
  have hmat : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦
      Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ))) :=
    (continuous_piKronecker_const t).comp continuous_subtype_val
  let L : Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin t → ι) →L[ℂ] EuclideanSpace ℂ (Fin t → ι)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin t → ι)).toAlgEquiv.toLinearEquiv.toLinearMap
  exact L.continuous_of_finiteDimensional.comp hmat

private lemma isUnitary_tensorPowerContRep (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    (tensorPowerContRep ι t).IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro U v
  have hunit : (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)))ᴴ *
      Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (piKronecker_const_mem_unitaryGroup U.2 t)
  have hsq : ‖tensorPowerContRep ι t U v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hinner : ⟪tensorPowerContRep ι t U v, tensorPowerContRep ι t U v⟫_ℂ = ⟪v, v⟫_ℂ := by
      have h1 : tensorPowerContRep ι t U v =
          Matrix.toEuclideanCLM (𝕜 := ℂ)
            (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ))) v := rfl
      rw [h1]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
      rw [dotProduct_comm, dotProduct_comm v.ofLp]
      have hcalc : star (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) *ᵥ v.ofLp) ⬝ᵥ
            (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) *ᵥ v.ofLp) =
          star v.ofLp ⬝ᵥ (((Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)))ᴴ *
            Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ))) *ᵥ v.ofLp) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.dotProduct_mulVec]
      rw [hcalc, hunit, Matrix.one_mulVec]
    have hre := congrArg Complex.re hinner
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
    exact_mod_cast hre
  nlinarith [norm_nonneg (tensorPowerContRep ι t U v), norm_nonneg v]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace-style basis-change invariance for inner products of linear maps:
`\sum_a \langle A (b_1 a), T (b_1 a) \rangle = \sum_x \langle A (b_2 x), T (b_2 x) \rangle`
for any two orthonormal bases `b_1`, `b_2` of a finite-dimensional complex inner product space. -/
private lemma sum_inner_map_eq_of_orthonormalBasis
    {W α β : Type*} [Fintype α] [Fintype β]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (b₁ : OrthonormalBasis α ℂ W) (b₂ : OrthonormalBasis β ℂ W)
    (A T : W →ₗ[ℂ] W) :
    ∑ a : α, ⟪A (b₁ a), T (b₁ a)⟫_ℂ = ∑ x : β, ⟪A (b₂ x), T (b₂ x)⟫_ℂ := by
  calc
    ∑ a : α, ⟪A (b₁ a), T (b₁ a)⟫_ℂ
      = ∑ a : α, ⟪A (b₁ a), T (∑ x : β, ⟪b₂ x, b₁ a⟫_ℂ • b₂ x)⟫_ℂ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [b₂.sum_repr' (b₁ a)]
    _ = ∑ a : α, ∑ x : β, ⟪b₂ x, b₁ a⟫_ℂ * ⟪A (b₁ a), T (b₂ x)⟫_ℂ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_smul, inner_smul_right]
    _ = ∑ x : β, ⟪A (∑ a : α, ⟪b₁ a, b₂ x⟫_ℂ • b₁ a), T (b₂ x)⟫_ℂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul, inner_smul_left, inner_conj_symm]
    _ = ∑ x : β, ⟪A (b₂ x), T (b₂ x)⟫_ℂ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [b₁.sum_repr' (b₂ x)]

private lemma sum_sq_norm_inner_map_eq_sum_inner
    {W γ : Type*} [Fintype γ]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (b : OrthonormalBasis γ ℂ W) (T : W →ₗ[ℂ] W) :
    (((∑ a : γ, ∑ c : γ, ‖⟪b a, T (b c)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
      ∑ c : γ, ⟪T (b c), T (b c)⟫_ℂ := by
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hparseval := b.sum_sq_norm_inner_right (T (b c))
  rw [← Complex.ofReal_inj] at hparseval
  simpa [inner_self_eq_norm_sq_to_K] using hparseval

/-- Hilbert–Schmidt norm invariance across orthonormal bases:
`\sum_{a, c} \|\langle b_1 a, T (b_1 c) \rangle\|^2 =`
`\sum_{x, y} \|\langle b_2 x, T (b_2 y) \rangle\|^2`. -/
private lemma sum_sq_norm_inner_map_eq_of_orthonormalBasis
    {W α β : Type*} [Fintype α] [Fintype β]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (b₁ : OrthonormalBasis α ℂ W) (b₂ : OrthonormalBasis β ℂ W)
    (T : W →ₗ[ℂ] W) :
    ∑ a : α, ∑ c : α, ‖⟪b₁ a, T (b₁ c)⟫_ℂ‖ ^ 2 =
      ∑ x : β, ∑ y : β, ‖⟪b₂ x, T (b₂ y)⟫_ℂ‖ ^ 2 := by
  have h1 := sum_sq_norm_inner_map_eq_sum_inner b₁ T
  have h2 := sum_sq_norm_inner_map_eq_sum_inner b₂ T
  have htr := sum_inner_map_eq_of_orthonormalBasis b₁ b₂ T T
  have heq : (((∑ a : α, ∑ c : α, ‖⟪b₁ a, T (b₁ c)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
      (((∑ x : β, ∑ y : β, ‖⟪b₂ x, T (b₂ y)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [h1, h2, htr]
  exact Complex.ofReal_injective heq

/-- Parseval identity for a finite linear combination of an orthonormal family in a complex inner
product space. -/
private lemma norm_sum_smul_sq_of_orthonormal {E κ : Type*} [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : κ → E} (hb : Orthonormal ℂ b) (c : κ → ℂ) :
    ‖∑ k : κ, c k • b k‖ ^ 2 = ∑ k : κ, ‖c k‖ ^ 2 := by
  classical
  have hinner : ⟪∑ k : κ, c k • b k, ∑ l : κ, c l • b l⟫_ℂ =
      ∑ k : κ, (((‖c k‖ : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp hb) k k]
      simp only [↓reduceIte, mul_one]
      rw [mul_comm, Complex.mul_conj']
      push_cast
      rfl
    · intro l _ hlk
      rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp hb) k l]
      simp only [hlk.symm, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [inner_self_eq_norm_sq_to_K] at hinner
  change (((‖∑ k : κ, c k • b k‖ : ℝ) : ℂ) ^ 2) =
    ∑ k : κ, (((‖c k‖ : ℝ) ^ 2 : ℝ) : ℂ) at hinner
  rw [← Complex.ofReal_pow] at hinner
  have hre := congrArg Complex.re hinner
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  simp only [Complex.ofReal_re] at hre
  exact hre

/-- Orthonormality of normalized matrix coefficients of pairwise inequivalent finite-dimensional
irreducible unitary representations, assembled directly from `TauCeti`'s Schur orthogonality
theorems (`ContRepresentation.schur_orthogonality_basis` and
`ContRepresentation.schur_orthogonality`). -/
private lemma orthonormal_matrixCoeffLp_aux {G α : Type*} {V : α → Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (π : ∀ i, ContRepresentation ℂ G (V i)) (hπ : ∀ i, Continuous (π i))
    {n : α → ℕ} (hunitary : ∀ i, (π i).IsUnitary)
    (hirr : ∀ i, Representation.IsIrreducible (π i).toRepresentation)
    (hne : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (π i) (π j)))
    (e : ∀ i, OrthonormalBasis (Fin (n i)) ℂ (V i)) :
    Orthonormal ℂ fun x : Σ i, Fin (n i) × Fin (n i) ↦
      (Real.sqrt (n x.1) : ℂ) •
        ContRepresentation.matrixCoeffLp (π x.1) (hπ x.1) (e x.1 x.2.1) (e x.1 x.2.2) := by
  classical
  have _ : ∀ i, CompleteSpace (V i) := fun i ↦ FiniteDimensional.completeSpace ℂ (V i)
  rw [orthonormal_iff_ite]
  rintro ⟨i, a, b⟩ ⟨j, c, d⟩
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rcases eq_or_ne i j with rfl | hij
  · have hn : (0 : ℝ) < n i := by exact_mod_cast Fin.pos a
    have hsq : (Real.sqrt (n i) : ℂ) * (Real.sqrt (n i) : ℂ) = (n i : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn.le, Complex.ofReal_natCast]
    rw [(π i).schur_orthogonality_basis (hπ i) (hunitary i) (hirr i) (e i) b a d c,
      ← mul_assoc, ← mul_assoc, hsq]
    have hn' : (n i : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    split_ifs <;> simp_all [Prod.ext_iff]
  · rw [(π i).schur_orthogonality (hπ i) (π j) (hπ j) (hunitary j) (hirr i) (hirr j) (hne hij)]
    have hne' : (⟨i, (a, b)⟩ : Σ i, Fin (n i) × Fin (n i)) ≠ ⟨j, (c, d)⟩ :=
      fun h ↦ hij (congrArg Sigma.fst h)
    simp [hne']

/-- Express the sum of matrix coefficients `\sum_k \langle \rho(g) b_k, T b_k \rangle` in any
orthonormal basis `bW` as the standard-basis matrix trace against `U^{*\otimes t}`. -/
private lemma fLp_ae_eq_trace_matrix {K : Type*} [Fintype K] (t : ℕ)
    (bW : OrthonormalBasis K ℂ (EuclideanSpace ℂ (Fin t → ι)))
    (T : EuclideanSpace ℂ (Fin t → ι) →ₗ[ℂ] EuclideanSpace ℂ (Fin t → ι)) :
    ((∑ k : K, ContRepresentation.matrixCoeffLp (tensorPowerContRep ι t)
        (continuous_tensorPowerContRep ι t) (bW k) (T (bW k)) :
        Lp ℂ 2 (TauCeti.haarProb (Matrix.unitaryGroup ι ℂ))) :
        Matrix.unitaryGroup ι ℂ → ℂ) =ᵐ[TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)]
      fun g ↦ ∑ p : (Fin t → ι) × (Fin t → ι),
        ⟪EuclideanSpace.basisFun (Fin t → ι) ℂ p.1,
          T (EuclideanSpace.basisFun (Fin t → ι) ℂ p.2)⟫_ℂ *
          star (Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) p.1 p.2) := by
  let G := Matrix.unitaryGroup ι ℂ
  let ρ := tensorPowerContRep ι t
  let hρ_cont := continuous_tensorPowerContRep ι t
  let eStd : OrthonormalBasis (Fin t → ι) ℂ (EuclideanSpace ℂ (Fin t → ι)) :=
    EuclideanSpace.basisFun (Fin t → ι) ℂ
  have hsum_ae :
      ((∑ k : K, ContRepresentation.matrixCoeffLp ρ hρ_cont (bW k) (T (bW k)) :
          Lp ℂ 2 (TauCeti.haarProb G)) : G → ℂ) =ᵐ[TauCeti.haarProb G]
        fun g : G ↦ ∑ k : K, ⟪ρ g (bW k), T (bW k)⟫_ℂ := by
    have h1 := MeasureTheory.Lp.coeFn_finsetSum Finset.univ
      (fun k : K ↦ ContRepresentation.matrixCoeffLp ρ hρ_cont (bW k) (T (bW k)))
    have h2 : ∀ k : K,
        (ContRepresentation.matrixCoeffLp ρ hρ_cont (bW k) (T (bW k)) : G → ℂ)
          =ᵐ[TauCeti.haarProb G] fun g : G ↦ ⟪ρ g (bW k), T (bW k)⟫_ℂ :=
      fun k ↦ ContRepresentation.coeFn_matrixCoeffLp ρ hρ_cont (bW k) (T (bW k))
    have h3 : ∀ᵐ g ∂(TauCeti.haarProb G), ∀ k : K,
        (ContRepresentation.matrixCoeffLp ρ hρ_cont (bW k) (T (bW k)) : G → ℂ) g =
          ⟪ρ g (bW k), T (bW k)⟫_ℂ :=
      ae_all_iff.mpr h2
    filter_upwards [h1, h3] with g hg1 hg3
    rw [hg1]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hg3 k
  filter_upwards [hsum_ae] with g hg
  rw [hg]
  have htr := sum_inner_map_eq_of_orthonormalBasis bW eStd (ρ g).toLinearMap T
  change ∑ k : K, ⟪(ρ g).toLinearMap (bW k), T (bW k)⟫_ℂ = _
  rw [htr, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  conv_lhs => rw [← eStd.sum_repr' (T (eStd c))]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_smul_right]
  have hcoeff : ⟪(ρ g).toLinearMap (eStd c), eStd a⟫_ℂ =
      star (Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) a c) := by
    rw [← inner_conj_symm, ← Complex.star_def]
    congr 1
    rw [EuclideanSpace.basisFun_inner]
    dsimp only [eStd, ρ, tensorPowerContRep]
    rw [EuclideanSpace.basisFun_apply]
    change (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)))
      (EuclideanSpace.single c 1)).ofLp a =
      Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) a c
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    simp [EuclideanSpace.single, PiLp.single_apply]
  rw [hcoeff]

/-- Fiber summation identity: summing `m(rep s)^{-2} ‖Y(rep s) i j‖^2` over all summands `s`
collapses to `\sum_c m(c)^{-1} ‖Y c i j‖^2` over equivalence-class representatives `c`. -/
private lemma sum_fiber_block_norm_sq {n : ℕ} (rep : Fin n → Fin n) (dRep : Fin n → ℕ)
    (hrep_idem : ∀ c ∈ Finset.univ.image rep, rep c = c)
    (Y : ∀ c : {c : Fin n // c ∈ Finset.univ.image rep},
      Fin (dRep c.1) → Fin (dRep c.1) → ℂ) :
    (∑ s : Fin n, ∑ i : Fin (dRep (rep s)), ∑ j : Fin (dRep (rep s)),
      ((Fintype.card {r : Fin n // rep r = rep s} : ℝ) ^ 2)⁻¹ *
        ‖Y ⟨rep s, Finset.mem_image_of_mem rep (Finset.mem_univ s)⟩ i j‖ ^ 2) =
    ∑ c : {c : Fin n // c ∈ Finset.univ.image rep}, ∑ j : Fin (dRep c.1), ∑ i : Fin (dRep c.1),
      (Fintype.card {r : Fin n // rep r = c.1} : ℝ)⁻¹ * ‖Y c i j‖ ^ 2 := by
  let RepIdx := {c : Fin n // c ∈ Finset.univ.image rep}
  let Fiber (c : RepIdx) := {r : Fin n // rep r = c.1}
  have hrep_mem : ∀ r, rep r ∈ Finset.univ.image rep :=
    fun r ↦ Finset.mem_image_of_mem rep (Finset.mem_univ r)
  have hFiber_pos : ∀ c : RepIdx, 0 < Fintype.card (Fiber c) := fun c ↦
    Fintype.card_pos_iff.mpr ⟨⟨c.1, hrep_idem c.1 c.2⟩⟩
  have heFib_eq : ∀ (c₁ c₂ : RepIdx) (r : Fin n) (h₁ : rep r = c₁.1) (h₂ : rep r = c₂.1),
      (⟨c₁, ⟨r, h₁⟩⟩ : Σ c : RepIdx, Fiber c) = ⟨c₂, ⟨r, h₂⟩⟩ := by
    intro c₁ c₂ r h₁ h₂
    have hc : c₁ = c₂ := Subtype.ext (h₁.symm.trans h₂)
    subst hc
    rfl
  let eFib : (Σ c : RepIdx, Fiber c) ≃ Fin n :=
    { toFun := fun p ↦ p.2.1
      invFun := fun r ↦ ⟨⟨rep r, hrep_mem r⟩, ⟨r, rfl⟩⟩
      left_inv := fun ⟨c, ⟨r, hrc⟩⟩ ↦ heFib_eq ⟨rep r, hrep_mem r⟩ c r rfl hrc
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp eFib, Fintype.sum_sigma]
  refine Finset.sum_congr ?_ fun c _ ↦ ?_
  · ext x
    simp only [Finset.mem_univ, Finset.univ_eq_attach, true_iff]
    exact Finset.mem_attach _ x
  have hfib_aux : ∀ (c' : RepIdx) (h : c' = c),
      (∑ i : Fin (dRep c'.1), ∑ j : Fin (dRep c'.1),
        ((Fintype.card (Fiber c') : ℝ) ^ 2)⁻¹ * ‖Y c' i j‖ ^ 2) =
      ∑ j : Fin (dRep c.1), ∑ i : Fin (dRep c.1),
        ((Fintype.card (Fiber c) : ℝ) ^ 2)⁻¹ * ‖Y c i j‖ ^ 2 := by
    intro c' h
    subst h
    exact Finset.sum_comm
  have hfib : ∀ r : Fiber c,
      (∑ i : Fin (dRep (rep r.1)), ∑ j : Fin (dRep (rep r.1)),
        ((Fintype.card (Fiber ⟨rep r.1, hrep_mem r.1⟩) : ℝ) ^ 2)⁻¹ *
          ‖Y ⟨rep r.1, hrep_mem r.1⟩ i j‖ ^ 2) =
      ∑ j : Fin (dRep c.1), ∑ i : Fin (dRep c.1),
        ((Fintype.card (Fiber c) : ℝ) ^ 2)⁻¹ * ‖Y c i j‖ ^ 2 :=
    fun ⟨r, hrc⟩ ↦ hfib_aux ⟨rep r, hrep_mem r⟩ (Subtype.ext hrc)
  refine (Finset.sum_congr rfl fun r _ ↦ hfib r).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : (0 : ℝ) < (Fintype.card (Fiber c) : ℝ) := by exact_mod_cast hFiber_pos c
  dsimp only [Fiber] at hpos ⊢
  field_simp [hpos.ne']

/-- Spectral-support decomposition of the Haar Choi matrix `J(\Phi_{\mathrm{Haar}}^{(t)})` via
`TauCeti`'s unitary irreducible decomposition and Schur orthogonality: every vector
`x : (Fin t → ι) × (Fin t → ι) → ℂ` splits as `x = x₀ + x_⊥` such that
(i) `x₀` is annihilated by `U^{\otimes t}` for every `U \in U(\iota)` (hence lies in
`\ker J(\Phi_\nu^{(t)})` for EVERY ensemble `\nu`), and
(ii) `\|x_\perp\|_2^2 \le q^t \langle x, J(\Phi_{\mathrm{Haar}}^{(t)}) x \rangle`. -/
private lemma exists_choi_haar_spectral_split (t : ℕ)
    (x : (Fin t → ι) × (Fin t → ι) → ℂ) :
    ∃ x₀ x_perp : (Fin t → ι) × (Fin t → ι) → ℂ,
      x = x₀ + x_perp ∧
      (∀ U : Matrix.unitaryGroup ι ℂ,
        ∑ p : (Fin t → ι) × (Fin t → ι),
          star (x₀ p) *
            Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) p.1 p.2 = 0) ∧
      (∑ p : (Fin t → ι) × (Fin t → ι), ‖x_perp p‖ ^ 2) ≤
        ((Fintype.card ι : ℝ) ^ t) * (star x ⬝ᵥ (choiMatrix (haarProbUnitary ι) t *ᵥ x)).re := by
  classical
  let G := Matrix.unitaryGroup ι ℂ
  let W := EuclideanSpace ℂ (Fin t → ι)
  let ρ := tensorPowerContRep ι t
  have hρ_cont : Continuous ρ := continuous_tensorPowerContRep ι t
  have hρ_unit : ρ.IsUnitary := isUnitary_tensorPowerContRep ι t
  -- Step 1: Decompose W into pairwise orthogonal irreducible unitary subrepresentations U_r.
  obtain ⟨n, U, hirr, horth, _, hdim_sum⟩ :=
    hρ_unit.exists_orthogonal_irreducible_decomposition
  have hUinv : ∀ (r : Fin n) (g : G) (v : W), v ∈ (U r).toSubmodule → ρ g v ∈ (U r).toSubmodule :=
    fun r g _ hv ↦ (U r).contRepresentation_apply_mem_toSubmodule g _ hv
  let πsub : ∀ r : Fin n, ContRepresentation ℂ G (U r).toSubmodule :=
    fun r ↦ ρ.subrepresentation (U r).toSubmodule (hUinv r)
  have hπsub_cont : ∀ r, Continuous (πsub r) :=
    fun r ↦ ContRepresentation.continuous_subrepresentation hρ_cont
  have hπsub_unit : ∀ r, (πsub r).IsUnitary :=
    fun r ↦ hρ_unit.subrepresentation (hUinv r)
  have hπsub_irr : ∀ r, Representation.IsIrreducible (πsub r).toRepresentation := by
    intro r
    rw [Subrepresentation.toRepresentation_subrepresentation_toSubmodule]
    exact hirr r
  -- Step 2: Partition Fin n into equivalence classes of πsub r with canonical representatives.
  let eqv : Fin n → Fin n → Prop := fun r s ↦ Nonempty (ContRepresentation.Equiv (πsub r) (πsub s))
  have heqv_refl : ∀ r, eqv r r := fun r ↦ ⟨ContRepresentation.Equiv.refl (πsub r)⟩
  have heqv_symm : ∀ {r s}, eqv r s → eqv s r := fun ⟨e⟩ ↦ ⟨e.symm⟩
  have heqv_trans : ∀ {r s u}, eqv r s → eqv s u → eqv r u :=
    fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩
  have hrep_ex : ∃ rep : Fin n → Fin n,
      (∀ r, eqv r (rep r)) ∧ (∀ r s, rep r = rep s ↔ eqv r s) := by
    let cls (r : Fin n) : Finset (Fin n) := Finset.univ.filter fun s ↦ eqv r s
    have hr_mem_cls : ∀ r, r ∈ cls r := fun r ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, heqv_refl r⟩
    let rep₀ (r : Fin n) : Fin n := (cls r).min' ⟨r, hr_mem_cls r⟩
    have hrep₀_eqv : ∀ r, eqv r (rep₀ r) := fun r ↦
      (Finset.mem_filter.mp (Finset.min'_mem (cls r) ⟨r, hr_mem_cls r⟩)).2
    refine ⟨rep₀, hrep₀_eqv, fun r s ↦ ⟨fun h ↦ ?_, fun hrs ↦ ?_⟩⟩
    · have h1 : eqv r (rep₀ r) := hrep₀_eqv r
      have h2 : eqv s (rep₀ s) := hrep₀_eqv s
      rw [h] at h1
      exact heqv_trans h1 (heqv_symm h2)
    · have hcls : cls r = cls s := by
        ext u
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hru ↦ heqv_trans (heqv_symm hrs) hru, fun hsu ↦ heqv_trans hrs hsu⟩
      simp only [rep₀, hcls]
  obtain ⟨rep, hrep_eqv, hrep_eq_iff⟩ := hrep_ex
  let reps : Finset (Fin n) := Finset.univ.image rep
  let RepIdx := {c : Fin n // c ∈ reps}
  have hrep_mem_reps : ∀ r, rep r ∈ reps := fun r ↦ Finset.mem_image_of_mem rep (Finset.mem_univ r)
  have hrep_idem : ∀ c ∈ reps, rep c = c := by
    intro c hc
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc
    exact (hrep_eq_iff (rep r) r).mpr (heqv_symm (hrep_eqv r))
  -- Unitary intertwiners V r : U (rep r) ≃ₗᵢ[ℂ] U r
  have hV_ex : ∀ r : Fin n, ∃ V : (U (rep r)).toSubmodule ≃ₗᵢ[ℂ] (U r).toSubmodule,
      ∀ (g : G) (v : (U (rep r)).toSubmodule), V (πsub (rep r) g v) = πsub r g (V v) := by
    intro r
    obtain ⟨e⟩ := heqv_symm (hrep_eqv r)
    exact exists_linearIsometryEquiv_intertwining (hπsub_unit (rep r)) (hπsub_unit r)
      (hπsub_irr (rep r)) e
  choose V hV_int using hV_ex
  -- Orthonormal basis bRep c on each U c, transported via V r to uVec r i ∈ W.
  let dRep (c : Fin n) : ℕ := Module.finrank ℂ (U c).toSubmodule
  let bRep (c : Fin n) : OrthonormalBasis (Fin (dRep c)) ℂ (U c).toSubmodule :=
    stdOrthonormalBasis ℂ (U c).toSubmodule
  let uVec (r : Fin n) (i : Fin (dRep (rep r))) : W :=
    ((V r (bRep (rep r) i) : (U r).toSubmodule) : W)
  let K := Σ r : Fin n, Fin (dRep (rep r))
  let bW_fn : K → W := fun k ↦ uVec k.1 k.2
  have hbW_orth : Orthonormal ℂ bW_fn := by
    rw [orthonormal_iff_ite]
    rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
    by_cases hr : r₁ = r₂
    · subst hr
      have h := orthonormal_iff_ite.mp (bRep (rep r₁)).orthonormal i₁ i₂
      have hv : ⟪uVec r₁ i₁, uVec r₁ i₂⟫_ℂ = ⟪bRep (rep r₁) i₁, bRep (rep r₁) i₂⟫_ℂ := by
        change ⟪V r₁ (bRep (rep r₁) i₁), V r₁ (bRep (rep r₁) i₂)⟫_ℂ = _
        exact (V r₁).inner_map_map _ _
      by_cases hi : i₁ = i₂
      · subst hi
        change ⟪uVec r₁ i₁, uVec r₁ i₁⟫_ℂ = if (⟨r₁, i₁⟩ : K) = ⟨r₁, i₁⟩ then 1 else 0
        rw [hv, h]
        simp
      · have hne : (⟨r₁, i₁⟩ : K) ≠ ⟨r₁, i₂⟩ :=
          fun h' ↦ hi (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
        change ⟪uVec r₁ i₁, uVec r₁ i₂⟫_ℂ = if (⟨r₁, i₁⟩ : K) = ⟨r₁, i₂⟩ then 1 else 0
        rw [hv, h]
        simp [hi, hne]
    · have h0 := horth hr (V r₁ (bRep (rep r₁) i₁)) (V r₂ (bRep (rep r₂) i₂))
      have hne : (⟨r₁, i₁⟩ : K) ≠ ⟨r₂, i₂⟩ := fun h ↦ hr (congrArg Sigma.fst h)
      simpa [bW_fn, uVec, hne] using h0
  have hbW_ex : ∃ bW : OrthonormalBasis K ℂ W, ∀ k : K, bW k = uVec k.1 k.2 := by
    have hcard_bW : Fintype.card K = Module.finrank ℂ W := by
      rw [Fintype.card_sigma, hdim_sum]
      simp only [Fintype.card_fin]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (V r).toLinearEquiv.finrank_eq
    have hspan_bW : ⊤ ≤ Submodule.span ℂ (Set.range bW_fn) := by
      have hli : LinearIndependent ℂ bW_fn := hbW_orth.linearIndependent
      have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range bW_fn)) = Module.finrank ℂ W := by
        rw [finrank_span_eq_card hli, hcard_bW]
      exact (Submodule.eq_top_of_finrank_eq hfin).symm.le
    exact ⟨OrthonormalBasis.mk hbW_orth hspan_bW,
      fun k ↦ congrFun (OrthonormalBasis.coe_mk hbW_orth hspan_bW) k⟩
  obtain ⟨bW, hbW_apply⟩ := hbW_ex
  -- Step 3: Matrix coefficients of ρ in basis bW vanish across distinct summands and
  -- match πsub (rep r).
  have hmc_orth : ∀ (r s : Fin n) (j : Fin (dRep (rep r))) (i : Fin (dRep (rep s))),
      r ≠ s → ContRepresentation.matrixCoeffLp ρ hρ_cont (uVec r j) (uVec s i) = 0 := by
    intro r s j i hrs
    rw [ContRepresentation.matrixCoeffLp_eq_zero_iff_forall]
    intro g
    have hmem : ρ g (uVec r j) ∈ (U r).toSubmodule := hUinv r g _ (V r (bRep (rep r) j)).2
    have h0 := horth hrs ⟨ρ g (uVec r j), hmem⟩ (V s (bRep (rep s) i))
    exact h0
  have hmc_diag : ∀ (r : Fin n) (j i : Fin (dRep (rep r))),
      ContRepresentation.matrixCoeffLp ρ hρ_cont (uVec r j) (uVec r i) =
        ContRepresentation.matrixCoeffLp (πsub (rep r)) (hπsub_cont (rep r))
          (bRep (rep r) j) (bRep (rep r) i) := by
    intro r j i
    apply Lp.ext
    filter_upwards [ContRepresentation.coeFn_matrixCoeffLp ρ hρ_cont (uVec r j) (uVec r i),
      ContRepresentation.coeFn_matrixCoeffLp (πsub (rep r)) (hπsub_cont (rep r))
        (bRep (rep r) j) (bRep (rep r) i)] with g hg1 hg2
    rw [hg1, hg2]
    have h1 : ⟪ρ g (uVec r j), uVec r i⟫_ℂ =
        ⟪πsub r g (V r (bRep (rep r) j)), V r (bRep (rep r) i)⟫_ℂ := by
      have hsub := ContRepresentation.coe_subrepresentation_apply (π := ρ) (W := (U r).toSubmodule)
        (hW := hUinv r) g (V r (bRep (rep r) j))
      change ⟪ρ g ((V r (bRep (rep r) j) : (U r).toSubmodule) : W),
          ((V r (bRep (rep r) i) : (U r).toSubmodule) : W)⟫_ℂ = _
      rw [← hsub]
      rfl
    rw [h1, ← hV_int r g (bRep (rep r) j), (V r).inner_map_map]
  -- Step 4: Fiber decomposition over isomorphism classes c : RepIdx.
  let Fiber (c : RepIdx) := {r : Fin n // rep r = c.1}
  have hFiber_pos : ∀ c : RepIdx, 0 < Fintype.card (Fiber c) := fun c ↦
    Fintype.card_pos_iff.mpr ⟨⟨c.1, hrep_idem c.1 c.2⟩⟩
  let uFib (c : RepIdx) (r : Fiber c) (i : Fin (dRep c.1)) : W := uVec r.1 (r.2.symm ▸ i)
  -- For any linear map T : W →ₗ[ℂ] W, define fLp T = ∑ k, matrixCoeffLp ρ (bW k) (T (bW k)).
  let fLp (T : W →ₗ[ℂ] W) : Lp ℂ 2 (TauCeti.haarProb G) :=
    ∑ k : K, ContRepresentation.matrixCoeffLp ρ hρ_cont (bW k) (T (bW k))
  -- Expand fLp T in the representative matrix coefficients.
  have hfLp_expand : ∀ (T : W →ₗ[ℂ] W),
      fLp T = ∑ c : RepIdx, ∑ j : Fin (dRep c.1), ∑ i : Fin (dRep c.1),
        (∑ r : Fiber c, ⟪uFib c r i, T (uFib c r j)⟫_ℂ) •
          ContRepresentation.matrixCoeffLp (πsub c.1) (hπsub_cont c.1)
            (bRep c.1 j) (bRep c.1 i) := by
    intro T
    have hstep1 : fLp T = ∑ r : Fin n, ∑ j : Fin (dRep (rep r)), ∑ i : Fin (dRep (rep r)),
        ⟪uVec r i, T (uVec r j)⟫_ℂ •
          ContRepresentation.matrixCoeffLp (πsub (rep r)) (hπsub_cont (rep r))
            (bRep (rep r) j) (bRep (rep r) i) := by
      dsimp only [fLp]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hbW_apply ⟨r, j⟩]
      conv_lhs => rw [← bW.sum_repr' (T (uVec r j))]
      rw [← ContRepresentation.matrixCoeffLpₛₗ_apply_apply, map_sum]
      simp_rw [ContRepresentation.matrixCoeffLpₛₗ_apply_apply]
      rw [Fintype.sum_sigma, Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hbW_apply ⟨r, i⟩, ContRepresentation.matrixCoeffLp_smul_right, hmc_diag r j i]
      · intro s _ hsr
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hbW_apply ⟨s, i⟩, ContRepresentation.matrixCoeffLp_smul_right,
          hmc_orth r s j i hsr.symm, smul_zero]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hstep1]
    -- Re-index the outer sum over r : Fin n by (c : RepIdx, r : Fiber c) via fiber equivalence.
    have heFib_eq : ∀ (c₁ c₂ : RepIdx) (r : Fin n) (h₁ : rep r = c₁.1) (h₂ : rep r = c₂.1),
        (⟨c₁, ⟨r, h₁⟩⟩ : Σ c : RepIdx, Fiber c) = ⟨c₂, ⟨r, h₂⟩⟩ := by
      intro c₁ c₂ r h₁ h₂
      have hc : c₁ = c₂ := Subtype.ext (h₁.symm.trans h₂)
      subst hc
      rfl
    let eFib : (Σ c : RepIdx, Fiber c) ≃ Fin n :=
      { toFun := fun p ↦ p.2.1
        invFun := fun r ↦ ⟨⟨rep r, hrep_mem_reps r⟩, ⟨r, rfl⟩⟩
        left_inv := fun ⟨c, ⟨r, hrc⟩⟩ ↦ heFib_eq ⟨rep r, hrep_mem_reps r⟩ c r rfl hrc
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp eFib, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hfib_aux : ∀ (r : Fin n) (c' : Fin n) (h : c' = c.1) (hrr : rep r = c'),
        (∑ j : Fin (dRep c'), ∑ i : Fin (dRep c'),
          ⟪uVec r (hrr.symm ▸ i), T (uVec r (hrr.symm ▸ j))⟫_ℂ •
            ContRepresentation.matrixCoeffLp (πsub c') (hπsub_cont c')
              (bRep c' j) (bRep c' i)) =
        ∑ j : Fin (dRep c.1), ∑ i : Fin (dRep c.1),
          ⟪uVec r ((hrr.trans h).symm ▸ i), T (uVec r ((hrr.trans h).symm ▸ j))⟫_ℂ •
            ContRepresentation.matrixCoeffLp (πsub c.1) (hπsub_cont c.1)
              (bRep c.1 j) (bRep c.1 i) := by
      intro r c' h hrr
      subst h
      rfl
    have hfib_term : ∀ r : Fiber c,
        (∑ j : Fin (dRep (rep r.1)), ∑ i : Fin (dRep (rep r.1)),
          ⟪uVec r.1 i, T (uVec r.1 j)⟫_ℂ •
            ContRepresentation.matrixCoeffLp (πsub (rep r.1)) (hπsub_cont (rep r.1))
              (bRep (rep r.1) j) (bRep (rep r.1) i)) =
        ∑ j : Fin (dRep c.1), ∑ i : Fin (dRep c.1),
          ⟪uFib c r i, T (uFib c r j)⟫_ℂ •
            ContRepresentation.matrixCoeffLp (πsub c.1) (hπsub_cont c.1)
              (bRep c.1 j) (bRep c.1 i) :=
      fun ⟨r, hrc⟩ ↦ hfib_aux r (rep r) hrc rfl
    refine (Finset.sum_congr rfl fun r _ ↦ hfib_term r).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_smul]
  -- Step 5: Associate x with linear map TX and construct block-averaged T_perp.
  let eStd : OrthonormalBasis (Fin t → ι) ℂ W := EuclideanSpace.basisFun (Fin t → ι) ℂ
  let Xmat : Matrix (Fin t → ι) (Fin t → ι) ℂ := Matrix.of fun a c ↦ x (a, c)
  let TX : W →ₗ[ℂ] W := (Matrix.toEuclideanCLM (𝕜 := ℂ) Xmat).toLinearMap
  have hTX_entry : ∀ a c : Fin t → ι, ⟪eStd a, TX (eStd c)⟫_ℂ = x (a, c) := by
    intro a c
    rw [EuclideanSpace.basisFun_inner]
    dsimp only [eStd, TX]
    rw [EuclideanSpace.basisFun_apply]
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) Xmat (EuclideanSpace.single c 1)).ofLp a = x (a, c)
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    simp [Xmat, EuclideanSpace.single, PiLp.single_apply]
  let Y (c : RepIdx) (i j : Fin (dRep c.1)) : ℂ :=
    ∑ r : Fiber c, ⟪uFib c r i, TX (uFib c r j)⟫_ℂ
  have hTperp_ex : ∃ Tperp : W →ₗ[ℂ] W,
      ∀ (r s : Fin n) (i : Fin (dRep (rep s))) (j : Fin (dRep (rep r))),
        ⟪uVec s i, Tperp (uVec r j)⟫_ℂ =
          if h : s = r then
            ((Fintype.card (Fiber ⟨rep r, hrep_mem_reps r⟩) : ℝ) : ℂ)⁻¹ *
              Y ⟨rep r, hrep_mem_reps r⟩ (h ▸ i) j
          else 0 := by
    let Tperp₀ : W →ₗ[ℂ] W :=
      bW.toBasis.constr ℂ fun k ↦
        let c : RepIdx := ⟨rep k.1, hrep_mem_reps k.1⟩
        ∑ i : Fin (dRep (rep k.1)),
          (((Fintype.card (Fiber c) : ℝ) : ℂ)⁻¹ * Y c i k.2) • bW ⟨k.1, i⟩
    have hTperp_apply : ∀ (r : Fin n) (j : Fin (dRep (rep r))),
        Tperp₀ (uVec r j) =
          ∑ i : Fin (dRep (rep r)),
            (((Fintype.card (Fiber ⟨rep r, hrep_mem_reps r⟩) : ℝ) : ℂ)⁻¹ *
              Y ⟨rep r, hrep_mem_reps r⟩ i j) • uVec r i := by
      intro r j
      rw [← hbW_apply ⟨r, j⟩]
      dsimp only [Tperp₀]
      rw [← OrthonormalBasis.coe_toBasis, bW.toBasis.constr_basis]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [OrthonormalBasis.coe_toBasis, hbW_apply ⟨r, i⟩]
    refine ⟨Tperp₀, fun r s i j ↦ ?_⟩
    rw [hTperp_apply, inner_sum]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right]
        have hor := orthonormal_iff_ite.mp hbW_orth ⟨s, i⟩ ⟨s, i⟩
        dsimp only [bW_fn] at hor
        rw [hor]
        simp
      · intro i' _ hi'
        rw [inner_smul_right]
        have hor := orthonormal_iff_ite.mp hbW_orth ⟨s, i⟩ ⟨s, i'⟩
        dsimp only [bW_fn] at hor
        have hne : (⟨s, i⟩ : K) ≠ ⟨s, i'⟩ :=
          fun h' ↦ hi'.symm (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
        rw [hor]
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · refine Finset.sum_eq_zero fun i' _ ↦ ?_
      rw [inner_smul_right]
      have hor := orthonormal_iff_ite.mp hbW_orth ⟨s, i⟩ ⟨r, i'⟩
      dsimp only [bW_fn] at hor
      have hne : (⟨s, i⟩ : K) ≠ ⟨r, i'⟩ := fun h' ↦ h (congrArg Sigma.fst h')
      rw [hor]
      simp [hne]
  obtain ⟨Tperp, hTperp_inner⟩ := hTperp_ex
  have hfLp_Tperp_eq : fLp Tperp = fLp TX := by
    rw [hfLp_expand Tperp, hfLp_expand TX]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hterm_aux : ∀ (r : Fin n) (c' : RepIdx) (h : c' = c) (hrr : rep r = c'.1),
        ⟪uVec r ((hrr.trans (congrArg Subtype.val h)).symm ▸ i),
          Tperp (uVec r ((hrr.trans (congrArg Subtype.val h)).symm ▸ j))⟫_ℂ =
          ((Fintype.card (Fiber c) : ℝ) : ℂ)⁻¹ * Y c i j := by
      intro r c' h hrr
      subst h
      have h1 := hTperp_inner r r (hrr.symm ▸ i) (hrr.symm ▸ j)
      simp only [↓reduceDIte] at h1
      rw [h1]
      have haux2 : ∀ (c₁ c₂ : RepIdx) (heq : c₁ = c₂)
          (i' : Fin (dRep c₂.1)) (j' : Fin (dRep c₂.1)),
          ((Fintype.card (Fiber c₁) : ℝ) : ℂ)⁻¹ *
              Y c₁ ((congrArg Subtype.val heq).symm ▸ i') ((congrArg Subtype.val heq).symm ▸ j') =
            ((Fintype.card (Fiber c₂) : ℝ) : ℂ)⁻¹ * Y c₂ i' j' := by
        intro c₁ c₂ heq i' j'; subst heq; rfl
      exact haux2 ⟨rep r, hrep_mem_reps r⟩ c' (Subtype.ext hrr) i j
    have hterm : ∀ r : Fiber c,
        ⟪uFib c r i, Tperp (uFib c r j)⟫_ℂ =
          ((Fintype.card (Fiber c) : ℝ) : ℂ)⁻¹ * Y c i j := by
      rintro ⟨r, hrc⟩
      have hsub : (⟨rep r, hrep_mem_reps r⟩ : RepIdx) = c := Subtype.ext hrc
      exact hterm_aux r ⟨rep r, hrep_mem_reps r⟩ hsub rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_ne : ((Fintype.card (Fiber c) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (hFiber_pos c).ne'
    have hmul : (Fintype.card (Fiber c) : ℂ) * ((Fintype.card (Fiber c) : ℝ) : ℂ)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ hcard_ne
    rw [← mul_assoc, hmul, one_mul]
  -- Step 6: Extract x_perp and x₀ from Tperp and TX - Tperp.
  let x_perp : (Fin t → ι) × (Fin t → ι) → ℂ := fun p ↦ ⟪eStd p.1, Tperp (eStd p.2)⟫_ℂ
  let x₀ : (Fin t → ι) × (Fin t → ι) → ℂ := x - x_perp
  refine ⟨x₀, x_perp, by ext p; simp [x₀], ?_, ?_⟩
  · -- Part (i): x₀ is annihilated by U^{⊗ t} for every U ∈ G.
    have hae_zero :
        (fun g : G ↦ ∑ p : (Fin t → ι) × (Fin t → ι),
          x₀ p * star (Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) p.1 p.2))
          =ᵐ[TauCeti.haarProb G] 0 := by
      have h1 := fLp_ae_eq_trace_matrix t bW TX
      have h2 := fLp_ae_eq_trace_matrix t bW Tperp
      change (fLp TX : G → ℂ) =ᵐ[TauCeti.haarProb G] _ at h1
      change (fLp Tperp : G → ℂ) =ᵐ[TauCeti.haarProb G] _ at h2
      rw [hfLp_Tperp_eq] at h2
      filter_upwards [h1, h2] with g hg1 hg2
      have heq : (∑ p : (Fin t → ι) × (Fin t → ι),
            ⟪eStd p.1, TX (eStd p.2)⟫_ℂ *
              star (Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) p.1 p.2)) =
          ∑ p : (Fin t → ι) × (Fin t → ι),
            ⟪eStd p.1, Tperp (eStd p.2)⟫_ℂ *
              star (Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) p.1 p.2) :=
        hg1.symm.trans hg2
      simp only [Pi.zero_apply, x₀, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, x_perp]
      have hTXp : ∀ p : (Fin t → ι) × (Fin t → ι), x p = ⟪eStd p.1, TX (eStd p.2)⟫_ℂ :=
        fun p ↦ (hTX_entry p.1 p.2).symm
      simp_rw [hTXp]
      exact sub_eq_zero.mpr heq
    have hcont : Continuous (fun g : G ↦ ∑ p : (Fin t → ι) × (Fin t → ι),
        x₀ p * star (Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) p.1 p.2)) := by
      have htp : Continuous (fun g : G ↦
          Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ))) :=
        (continuous_piKronecker_const t).comp continuous_subtype_val
      have hterm : ∀ p : (Fin t → ι) × (Fin t → ι),
          Continuous (fun g : G ↦
            x₀ p * star (Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) p.1 p.2)) :=
        fun p ↦ continuous_const.mul
          (continuous_star.comp ((continuous_apply p.2).comp ((continuous_apply p.1).comp htp)))
      fun_prop
    have hforall : ∀ g : G, ∑ p : (Fin t → ι) × (Fin t → ι),
        x₀ p * star (Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) p.1 p.2) = 0 := by
      intro g₀
      by_contra hne
      let s : Set G := {g : G | ∑ p : (Fin t → ι) × (Fin t → ι),
        x₀ p * star (Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) p.1 p.2) ≠ 0}
      have hs_open : IsOpen s := isOpen_ne_fun hcont continuous_const
      have hs_pos : 0 < TauCeti.haarProb G s := hs_open.measure_pos (TauCeti.haarProb G) ⟨g₀, hne⟩
      have hs_zero : TauCeti.haarProb G s = 0 := MeasureTheory.ae_iff.mp hae_zero
      exact hs_pos.ne' hs_zero
    intro g
    have hconj := congrArg star (hforall g)
    simpa [star_sum, star_mul'] using hconj
  · -- Part (ii): ‖x_perp‖₂² ≤ q^t · Re ⟨x, J(Φ_Haar) x⟩.
    -- First relate ‖fLp TX‖² to Re ⟨x, J(Φ_Haar) x⟩.
    have hfLp_norm_sq : ‖fLp TX‖ ^ 2 = (star x ⬝ᵥ (choiMatrix (haarProbUnitary ι) t *ᵥ x)).re := by
      have hae : (fLp TX : G → ℂ) =ᵐ[TauCeti.haarProb G]
          fun g : G ↦ ∑ p : (Fin t → ι) × (Fin t → ι),
            x p * star (Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) p.1 p.2) := by
        have h1 := fLp_ae_eq_trace_matrix t bW TX
        change (fLp TX : G → ℂ) =ᵐ[TauCeti.haarProb G] _ at h1
        filter_upwards [h1] with g hg
        rw [hg]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hTX_entry p.1 p.2]
      let _ : IsProbabilityMeasure (haarProbUnitary ι) := haarProbUnitary_isProbabilityMeasure
      rw [choiMatrix_quadForm]
      let f_quad : Matrix.unitaryGroup ι ℂ → ℝ := fun U ↦
        ‖∑ p : (Fin t → ι) × (Fin t → ι),
          star (x p) *
            Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) p.1 p.2‖ ^ 2
      have hre_quad : (∫ U : Matrix.unitaryGroup ι ℂ, (f_quad U : ℂ) ∂haarProbUnitary ι).re =
          ∫ U : Matrix.unitaryGroup ι ℂ, f_quad U ∂haarProbUnitary ι := by
        have hcast : (∫ U : Matrix.unitaryGroup ι ℂ, (f_quad U : ℂ) ∂haarProbUnitary ι) =
            ((∫ U : Matrix.unitaryGroup ι ℂ, f_quad U ∂haarProbUnitary ι : ℝ) : ℂ) :=
          integral_ofReal
        rw [hcast, Complex.ofReal_re]
      change ‖fLp TX‖ ^ 2 = (∫ U : Matrix.unitaryGroup ι ℂ, (f_quad U : ℂ) ∂haarProbUnitary ι).re
      rw [hre_quad]
      have hinner : ‖fLp TX‖ ^ 2 = ∫ g : G, ‖(fLp TX : G → ℂ) g‖ ^ 2 ∂(TauCeti.haarProb G) := by
        have h : ⟪fLp TX, fLp TX⟫_ℂ =
            ∫ g : G, ⟪(fLp TX : G → ℂ) g, (fLp TX : G → ℂ) g⟫_ℂ ∂(TauCeti.haarProb G) :=
          L2.inner_def (fLp TX) (fLp TX)
        have hre := congrArg Complex.re h
        have hlhs : (⟪fLp TX, fLp TX⟫_ℂ).re = ‖fLp TX‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]
          change (((‖fLp TX‖ : ℝ) : ℂ) ^ 2).re = ‖fLp TX‖ ^ 2
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        have hrhs :
            (∫ g : G, ⟪(fLp TX : G → ℂ) g, (fLp TX : G → ℂ) g⟫_ℂ ∂(TauCeti.haarProb G)).re =
              ∫ g : G, ‖(fLp TX : G → ℂ) g‖ ^ 2 ∂(TauCeti.haarProb G) := by
          have hpt : (fun g : G ↦ ⟪(fLp TX : G → ℂ) g, (fLp TX : G → ℂ) g⟫_ℂ) =
              fun g : G ↦ ((‖(fLp TX : G → ℂ) g‖ ^ 2 : ℝ) : ℂ) := by
            ext g
            rw [inner_self_eq_norm_sq_to_K]
            change ((‖(fLp TX : G → ℂ) g‖ : ℝ) : ℂ) ^ 2 = _
            rw [← Complex.ofReal_pow]
          rw [hpt]
          have hcast :
              (∫ g : G, ((‖(fLp TX : G → ℂ) g‖ ^ 2 : ℝ) : ℂ) ∂(TauCeti.haarProb G)) =
                ((∫ g : G, ‖(fLp TX : G → ℂ) g‖ ^ 2 ∂(TauCeti.haarProb G) : ℝ) : ℂ) :=
            integral_ofReal
          rw [hcast, Complex.ofReal_re]
        rw [hlhs, hrhs] at hre
        exact hre
      rw [hinner]
      have hprob_eq : haarProbUnitary ι = TauCeti.haarProb G := by
        let _ : (haarProbUnitary ι).IsHaarMeasure := haarProbUnitary_isHaarMeasure
        exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure (haarProbUnitary ι)
          (TauCeti.haarProb (Matrix.unitaryGroup ι ℂ))
      rw [hprob_eq]
      refine integral_congr_ae ?_
      filter_upwards [hae] with g hg
      rw [hg]
      have hstar :
          ‖∑ p : (Fin t → ι) × (Fin t → ι),
            x p * star (Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) p.1 p.2)‖ =
          ‖∑ p : (Fin t → ι) × (Fin t → ι),
            star (x p) * Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ)) p.1 p.2‖ := by
        rw [← norm_star]
        congr 1
        simp [star_sum, star_mul']
      rw [hstar]
    -- Next compute ‖fLp TX‖² using orthonormal_matrixCoeffLp_aux.
    have hne_reps : Pairwise fun c₁ c₂ : RepIdx ↦
        IsEmpty (_root_.ContRepresentation.Equiv (πsub c₁.1) (πsub c₂.1)) := by
      intro c₁ c₂ hne
      rw [isEmpty_iff]
      intro e
      apply hne
      apply Subtype.ext
      have h1 := hrep_idem c₁.1 c₁.2
      have h2 := hrep_idem c₂.1 c₂.2
      rw [← h1, ← h2]
      exact (hrep_eq_iff c₁.1 c₂.1).mpr ⟨e⟩
    have horth_mc :
        Orthonormal ℂ fun z : Σ c : RepIdx, Fin (dRep c.1) × Fin (dRep c.1) ↦
          (Real.sqrt (dRep z.1.1) : ℂ) •
            ContRepresentation.matrixCoeffLp (πsub z.1.1) (hπsub_cont z.1.1)
              (bRep z.1.1 z.2.1) (bRep z.1.1 z.2.2) :=
      orthonormal_matrixCoeffLp_aux (G := G) (α := RepIdx)
        (V := fun c : RepIdx ↦ (U c.1).toSubmodule)
        (π := fun c : RepIdx ↦ πsub c.1) (hπ := fun c : RepIdx ↦ hπsub_cont c.1)
        (n := fun c : RepIdx ↦ dRep c.1)
        (fun c ↦ hπsub_unit c.1) (fun c ↦ hπsub_irr c.1) hne_reps (fun c ↦ bRep c.1)
    have hdRep_pos : ∀ c : RepIdx, 0 < dRep c.1 := by
      intro c
      have hnt : Nontrivial (U c.1).toSubmodule :=
        Representation.IsIrreducible.nontrivial (hπsub_irr c.1)
      exact Module.finrank_pos
    have hfLp_orth_sum :
        fLp TX = ∑ z : (Σ c : RepIdx, Fin (dRep c.1) × Fin (dRep c.1)),
          (((Real.sqrt (dRep z.1.1) : ℝ) : ℂ)⁻¹ * Y z.1 z.2.2 z.2.1) •
            ((Real.sqrt (dRep z.1.1) : ℂ) •
              ContRepresentation.matrixCoeffLp (πsub z.1.1) (hπsub_cont z.1.1)
                (bRep z.1.1 z.2.1) (bRep z.1.1 z.2.2)) := by
      rw [hfLp_expand TX, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
      have hsq_pos : 0 < Real.sqrt (dRep c.1) := Real.sqrt_pos.mpr (by exact_mod_cast hdRep_pos c)
      have hcancel : (((Real.sqrt (dRep c.1) : ℝ) : ℂ)⁻¹ * Y c i j) *
          (Real.sqrt (dRep c.1) : ℂ) = Y c i j := by
        have hne : (Real.sqrt (dRep c.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
        field_simp [hne]
      rw [hcancel]
    have hnorm_fLp :
        ‖fLp TX‖ ^ 2 = ∑ c : RepIdx, ∑ j : Fin (dRep c.1), ∑ i : Fin (dRep c.1),
          (dRep c.1 : ℝ)⁻¹ * ‖Y c i j‖ ^ 2 := by
      rw [hfLp_orth_sum, norm_sum_smul_sq_of_orthonormal horth_mc, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hpos : (0 : ℝ) < (dRep c.1 : ℝ) := by exact_mod_cast hdRep_pos c
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, inv_pow, Real.sq_sqrt hpos.le]
    -- Compute ∑ p, ‖x_perp p‖² via Hilbert-Schmidt invariance across eStd and bW.
    have hxperp_norm :
        ∑ p : (Fin t → ι) × (Fin t → ι), ‖x_perp p‖ ^ 2 =
          ∑ c : RepIdx, ∑ j : Fin (dRep c.1), ∑ i : Fin (dRep c.1),
            (Fintype.card (Fiber c) : ℝ)⁻¹ * ‖Y c i j‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hhs := sum_sq_norm_inner_map_eq_of_orthonormalBasis eStd bW Tperp
      change ∑ a : Fin t → ι, ∑ c : Fin t → ι, ‖⟪eStd a, Tperp (eStd c)⟫_ℂ‖ ^ 2 = _
      rw [hhs, Fintype.sum_sigma]
      have hdiag : ∀ s : Fin n,
          (∑ i : Fin (dRep (rep s)), ∑ k : K, ‖⟪bW ⟨s, i⟩, Tperp (bW k)⟫_ℂ‖ ^ 2) =
            ∑ i : Fin (dRep (rep s)), ∑ j : Fin (dRep (rep s)),
              ((Fintype.card (Fiber ⟨rep s, hrep_mem_reps s⟩) : ℝ) ^ 2)⁻¹ *
                ‖Y ⟨rep s, hrep_mem_reps s⟩ i j‖ ^ 2 := by
        intro s
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_sigma, Finset.sum_eq_single s]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hbW_apply, hbW_apply, hTperp_inner s s i j]
          simp only [↓reduceDIte, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow, inv_pow]
        · intro r _ hrs
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [hbW_apply, hbW_apply, hTperp_inner r s i j]
          simp only [hrs.symm, ↓reduceDIte, norm_zero, zero_pow two_ne_zero]
        · intro h; exact absurd (Finset.mem_univ s) h
      refine (Finset.sum_congr rfl fun s _ ↦ hdiag s).trans ?_
      exact sum_fiber_block_norm_sq rep dRep hrep_idem Y
    -- Compare term-by-term: (Fintype.card (Fiber c))⁻¹ ≤ q^t * (dRep c.1)⁻¹.
    rw [hxperp_norm, ← hfLp_norm_sq, hnorm_fLp, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd_le_W : dRep c.1 ≤ Fintype.card ι ^ t := by
      have hle : Module.finrank ℂ (U c.1).toSubmodule ≤ Module.finrank ℂ W :=
        Submodule.finrank_le (U c.1).toSubmodule
      have hW : Module.finrank ℂ W = Fintype.card ι ^ t := by
        simp [W, finrank_euclideanSpace, Fintype.card_fin]
      exact hW ▸ hle
    have hd_pos : (0 : ℝ) < (dRep c.1 : ℝ) := by exact_mod_cast hdRep_pos c
    have hm_ge1 : (1 : ℝ) ≤ (Fintype.card (Fiber c) : ℝ) := by exact_mod_cast hFiber_pos c
    have hcoeff_le : (Fintype.card (Fiber c) : ℝ)⁻¹ ≤
        ((Fintype.card ι : ℝ) ^ t) * (dRep c.1 : ℝ)⁻¹ := by
      have h1 : (Fintype.card (Fiber c) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm_ge1
      have h2 : (1 : ℝ) ≤ ((Fintype.card ι : ℝ) ^ t) * (dRep c.1 : ℝ)⁻¹ := by
        rw [le_mul_inv_iff₀ hd_pos, one_mul]
        exact_mod_cast hd_le_W
      exact le_trans h1 h2
    calc
      (Fintype.card (Fiber c) : ℝ)⁻¹ * ‖Y c i j‖ ^ 2
        ≤ (((Fintype.card ι : ℝ) ^ t) * (dRep c.1 : ℝ)⁻¹) * ‖Y c i j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
      _ = ((Fintype.card ι : ℝ) ^ t) * ((dRep c.1 : ℝ)⁻¹ * ‖Y c i j‖ ^ 2) := by ring

/-- **Brandão–Harrow–Horodecki (2016) Lemma 4** (referenced in `main.tex` L161 and L288–289):
Any `\varepsilon`-approximate unitary `t`-design in the moment-operator sense of Definition 1
(`\|M_\nu^{(t)} - M_{\mathrm{Haar}}^{(t)}\| \le \varepsilon / q^{2t}`) is automatically a
relative-error `\varepsilon`-approximate unitary `t`-design:
`(1 - \varepsilon) J(\Phi_{\mathrm{Haar}}^{(t)}) \le J(\Phi_\nu^{(t)})` and
`J(\Phi_\nu^{(t)}) \le (1 + \varepsilon) J(\Phi_{\mathrm{Haar}}^{(t)})`. -/
theorem IsApproxUnitaryDesign.isRelativeApproxUnitaryDesign
    {ν : Measure (Matrix.unitaryGroup ι ℂ)} [IsFiniteMeasure ν] {t : ℕ} {ε : ℝ}
    (hdesign : IsApproxUnitaryDesign ν t ε) :
    IsRelativeApproxUnitaryDesign ν t ε := by
  open scoped MatrixOrder ComplexOrder in
  let _ : IsProbabilityMeasure (haarProbUnitary ι) := haarProbUnitary_isProbabilityMeasure
  rw [isApproxUnitaryDesign_iff] at hdesign
  rcases hdesign with ⟨hε, hnorm⟩
  -- Handle the empty-index degenerate case (`|ι| = 0` and `t > 0`) cleanly first.
  by_cases hempty : Fintype.card ι = 0 ∧ t ≠ 0
  · have hE : IsEmpty ((Fin t → ι) × (Fin t → ι)) := by
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hempty.1
      exact ⟨fun p ↦ IsEmpty.false (p.1 ⟨0, Nat.pos_of_ne_zero hempty.2⟩)⟩
    rw [isRelativeApproxUnitaryDesign_iff]
    refine ⟨hε, ?_, ?_⟩ <;>
      · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        exact ⟨by ext p; exact hE.elim p, fun _ ↦ by simp⟩
  · -- Main case: `(|ι| : ℝ) ^ t > 0` (covers both `|ι| > 0` and `t = 0`).
    have hqt_pos : (0 : ℝ) < (Fintype.card ι : ℝ) ^ t := by
      by_cases ht : t = 0
      · simp [ht]
      · have hq : Fintype.card ι ≠ 0 := fun h ↦ hempty ⟨h, ht⟩
        have hq_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hq
        exact pow_pos hq_pos t
    have hchoi_norm : opNormMat (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) ≤
        ε / ((Fintype.card ι : ℝ) ^ t) := by
      have h1 := opNormMat_choiMatrix_sub_le ν t
      have h2 : ((Fintype.card ι : ℝ) ^ t) * opNormMat (residualOp ν t) ≤
          ((Fintype.card ι : ℝ) ^ t) * (ε / ((Fintype.card ι : ℝ) ^ (2 * t))) :=
        mul_le_mul_of_nonneg_left hnorm hqt_pos.le
      have h3 : ((Fintype.card ι : ℝ) ^ t) * (ε / ((Fintype.card ι : ℝ) ^ (2 * t))) =
          ε / ((Fintype.card ι : ℝ) ^ t) := by
        rw [two_mul, pow_add]
        field_simp [hqt_pos.ne']
      exact le_trans h1 (h3 ▸ h2)
    -- Core quadratic-form bound: for every x, |⟨x, (J_ν - J_H) x⟩| ≤ ε · Re ⟨x, J_H x⟩.
    have hquad_bound : ∀ x : (Fin t → ι) × (Fin t → ι) → ℂ,
        ‖star x ⬝ᵥ ((choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) *ᵥ x)‖ ≤
          ε * (star x ⬝ᵥ (choiMatrix (haarProbUnitary ι) t *ᵥ x)).re := by
      intro x
      obtain ⟨x₀, x_perp, hx, hx₀, hxperp⟩ := exists_choi_haar_spectral_split t x
      have hx₀_zero : ∀ (η : Measure (Matrix.unitaryGroup ι ℂ)) [IsFiniteMeasure η],
          choiMatrix η t *ᵥ x₀ = 0 := by
        intro η _
        ext p
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have h0 : ∀ q : (Fin t → ι) × (Fin t → ι),
            choiMatrix η t p q = ∫ U : Matrix.unitaryGroup ι ℂ,
              Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) p.1 p.2 *
                star (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) q.1 q.2) ∂η :=
          fun q ↦ choiMatrix_apply_integral η t p.1 p.2 q.1 q.2
        simp_rw [h0]
        have h1 : ∑ q : (Fin t → ι) × (Fin t → ι),
            (∫ U : Matrix.unitaryGroup ι ℂ,
              Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) p.1 p.2 *
                star (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) q.1 q.2) ∂η) *
              x₀ q =
            ∫ U : Matrix.unitaryGroup ι ℂ,
              Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) p.1 p.2 *
                star (∑ q : (Fin t → ι) × (Fin t → ι),
                  star (x₀ q) *
                    Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) q.1 q.2) ∂η := by
          simp_rw [star_sum, star_mul', star_star, Finset.mul_sum]
          rw [MeasureTheory.integral_finsetSum]
          · refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← integral_mul_const]
            refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by ring)
          · intro q _
            have hcont : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦
                momentKernel (U : Matrix ι ι ℂ) t (p.1, q.1) (p.2, q.2) * x₀ q) :=
              (((continuous_apply (p.2, q.2)).comp (continuous_apply (p.1, q.1))).comp
                (continuous_momentKernel_unitary t)).mul continuous_const
            have hcont' : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦
                Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) p.1 p.2 *
                  (x₀ q *
                    star (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) q.1 q.2))) := by
              convert hcont using 1
              ext U; simp only [momentKernel_apply, Matrix.piKronecker_apply]; ring
            exact hcont'.integrable_of_hasCompactSupport (μ := η)
              (HasCompactSupport.of_compactSpace _)
        rw [h1]
        simp_rw [hx₀, star_zero, mul_zero, integral_zero]
      have hqform : ∀ (η : Measure (Matrix.unitaryGroup ι ℂ)) [IsFiniteMeasure η],
          star x ⬝ᵥ (choiMatrix η t *ᵥ x) = star x_perp ⬝ᵥ (choiMatrix η t *ᵥ x_perp) := by
        intro η _
        have hH := (choiMatrix_posSemidef η t).isHermitian
        have hx₀M : choiMatrix η t *ᵥ x₀ = 0 := hx₀_zero η
        have hstar_x₀M : star x₀ ⬝ᵥ (choiMatrix η t *ᵥ x_perp) = 0 := by
          rw [← hH.star_dotProduct_mulVec_comm x_perp x₀, hx₀M, dotProduct_zero, star_zero]
        rw [hx, star_add, Matrix.mulVec_add, hx₀M, zero_add, add_dotProduct, hstar_x₀M, zero_add]
      have hsub_qf :
          star x ⬝ᵥ ((choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) *ᵥ x) =
            star x_perp ⬝ᵥ ((choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) *ᵥ x_perp) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sub_mulVec, dotProduct_sub,
          hqform ν, hqform (haarProbUnitary ι)]
      rw [hsub_qf]
      let v : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) := WithLp.toLp 2 x_perp
      have hcs :
          ‖star x_perp ⬝ᵥ ((choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) *ᵥ x_perp)‖ ≤
            opNormMat (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) * ‖v‖ ^ 2 := by
        have hinner :
            star x_perp ⬝ᵥ ((choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) *ᵥ x_perp) =
              ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ)
                (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) v⟫_ℂ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
        rw [hinner]
        calc
          ‖⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ)
              (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) v⟫_ℂ‖
            ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
                (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) v‖ := norm_inner_le_norm _ _
          _ ≤ ‖v‖ * (opNormMat (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) * ‖v‖) := by
              gcongr
              rw [opNormMat_eq_norm_toEuclideanCLM]
              exact ContinuousLinearMap.le_opNorm _ v
          _ = opNormMat (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) * ‖v‖ ^ 2 := by ring
      have hv_sq : ‖v‖ ^ 2 = ∑ p, ‖x_perp p‖ ^ 2 := EuclideanSpace.norm_sq_eq v
      rw [hv_sq] at hcs
      calc
        ‖star x_perp ⬝ᵥ ((choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) *ᵥ x_perp)‖
          ≤ (ε / ((Fintype.card ι : ℝ) ^ t)) *
              (((Fintype.card ι : ℝ) ^ t) *
                (star x ⬝ᵥ (choiMatrix (haarProbUnitary ι) t *ᵥ x)).re) :=
            le_trans hcs (mul_le_mul hchoi_norm hxperp
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (div_nonneg hε hqt_pos.le))
        _ = ε * (star x ⬝ᵥ (choiMatrix (haarProbUnitary ι) t *ᵥ x)).re := by
            field_simp [hqt_pos.ne']
    have hHν := (choiMatrix_posSemidef ν t).isHermitian
    have hHH := (choiMatrix_posSemidef (haarProbUnitary ι) t).isHermitian
    have hsmulH : ∀ r : ℝ, ((r : ℂ) • choiMatrix (haarProbUnitary ι) t).IsHermitian := fun r ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        hHH.eq]
    rw [isRelativeApproxUnitaryDesign_iff]
    refine ⟨hε, ?_, ?_⟩
    · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      have hHerm :
          (choiMatrix ν t - ((1 - ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t).IsHermitian :=
        hHν.sub (hsmulH (1 - ε))
      refine ⟨hHerm, fun x ↦ ?_⟩
      have hre_sub :
          (star x ⬝ᵥ
              ((choiMatrix ν t - ((1 - ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t) *ᵥ x)).re =
            (star x ⬝ᵥ ((choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) *ᵥ x)).re +
              ε * (star x ⬝ᵥ (choiMatrix (haarProbUnitary ι) t *ᵥ x)).re := by
        have heq : choiMatrix ν t - ((1 - ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t =
            (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) +
              (ε : ℂ) • choiMatrix (haarProbUnitary ι) t := by
          ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast; ring
        rw [heq, Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [Complex.nonneg_iff]
      refine ⟨?_, (hHerm.im_star_dotProduct_mulVec_self x).symm⟩
      rw [hre_sub]
      have hbd := hquad_bound x
      have habs := Complex.abs_re_le_norm
        (star x ⬝ᵥ ((choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) *ᵥ x))
      linarith [neg_abs_le
        (star x ⬝ᵥ ((choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) *ᵥ x)).re]
    · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      have hHerm :
          (((1 + ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t - choiMatrix ν t).IsHermitian :=
        (hsmulH (1 + ε)).sub hHν
      refine ⟨hHerm, fun x ↦ ?_⟩
      have hre_sub :
          (star x ⬝ᵥ
              ((((1 + ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t - choiMatrix ν t) *ᵥ x)).re =
            ε * (star x ⬝ᵥ (choiMatrix (haarProbUnitary ι) t *ᵥ x)).re -
              (star x ⬝ᵥ ((choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) *ᵥ x)).re := by
        have heq : ((1 + ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t - choiMatrix ν t =
            (ε : ℂ) • choiMatrix (haarProbUnitary ι) t -
              (choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) := by
          ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
        rw [heq, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [Complex.nonneg_iff]
      refine ⟨?_, (hHerm.im_star_dotProduct_mulVec_self x).symm⟩
      rw [hre_sub]
      have hbd := hquad_bound x
      have hre_le := Complex.re_le_norm
        (star x ⬝ᵥ ((choiMatrix ν t - choiMatrix (haarProbUnitary ι) t) *ᵥ x))
      linarith

/-- Hilbert–Schmidt contraction bound for the ancilla-extended twirling difference
`((\Phi_\nu^{(t)} - \Phi_{\mathrm{Haar}}^{(t)}) \otimes \mathrm{id}_\kappa)(X)`: for every
finite ancilla index type `\kappa`,
`\|((\Phi_\nu^{(t)} - \Phi_{\mathrm{Haar}}^{(t)}) \otimes \mathrm{id}_\kappa)(X)\|_2 \le`
`\|M_\nu^{(t)} - M_{\mathrm{Haar}}^{(t)}\|_{\mathrm{op}} \|X\|_2`. -/
theorem hsNormMat_tensorId_twirlChannelLM_sub_le {κ : Type*} [Fintype κ]
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ)
    (X : Matrix (κ × (Fin t → ι)) (κ × (Fin t → ι)) ℂ) :
    hsNormMat
        (PaperLib.QuantumChannel.tensorId κ
          (twirlChannelLM ν t - twirlChannelLM (haarProbUnitary ι) t) X) ≤
      opNormMat (residualOp ν t) * hsNormMat X := by
  let Φ := twirlChannelLM ν t - twirlChannelLM (haarProbUnitary ι) t
  let e : (κ × (Fin t → ι)) ≃ ((Fin t → ι) × κ) := Equiv.prodComm κ (Fin t → ι)
  let X' : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ := X.submatrix e.symm e.symm
  let D : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ :=
    twirlChannelAncilla ν t X' - twirlChannelAncilla (haarProbUnitary ι) t X'
  have htensor : PaperLib.QuantumChannel.tensorId κ Φ X = D.submatrix e e := by
    ext ⟨r, a⟩ ⟨s, b⟩
    change PaperLib.QuantumChannel.tensorId κ
        (twirlChannelLM ν t - twirlChannelLM (haarProbUnitary ι) t) X (r, a) (s, b) = _
    rw [tensorId_sub, Matrix.sub_apply, tensorId_twirlChannelLM, tensorId_twirlChannelLM]
    simp [D, X', e]
  have hD_entry : ∀ (a b : Fin t → ι) (r s : κ),
      D (a, r) (b, s) =
        (residualOp ν t *ᵥ fun cd : (Fin t → ι) × (Fin t → ι) ↦ X' (cd.1, r) (cd.2, s)) (a, b) := by
    intro a b r s
    simp only [D, Matrix.sub_apply, twirlChannelAncilla_apply, residualOp_eq,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [choiMatrix_apply, choiMatrix_apply, ← haarMomentOp_eq_momentOp]
    dsimp only; rw [sub_mul]
  have hslice : ∀ r s : κ,
      ∑ a : Fin t → ι, ∑ b : Fin t → ι, ‖D (a, r) (b, s)‖ ^ 2 ≤
        opNormMat (residualOp ν t) ^ 2 *
          ∑ c : Fin t → ι, ∑ d : Fin t → ι, ‖X' (c, r) (d, s)‖ ^ 2 := by
    intro r s
    let x : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) :=
      WithLp.toLp 2 fun cd : (Fin t → ι) × (Fin t → ι) ↦ X' (cd.1, r) (cd.2, s)
    have hlhs : ∑ a : Fin t → ι, ∑ b : Fin t → ι, ‖D (a, r) (b, s)‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp ν t) x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hD_entry a b r s, Matrix.ofLp_toEuclideanCLM]
    have hnorm := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp ν t)) x
    rw [← opNormMat_eq_norm_toEuclideanCLM] at hnorm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow, ← hlhs, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at hsq
    exact hsq
  have hswap : ∀ (f : (Fin t → ι) × κ → (Fin t → ι) × κ → ℝ),
      (∑ ar, ∑ bs, f ar bs) =
        ∑ r : κ, ∑ s : κ, ∑ a : Fin t → ι, ∑ b : Fin t → ι, f (a, r) (b, s) := by
    intro f; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    exact Finset.sum_comm
  have hhs_sq : hsNormMat D ^ 2 ≤ (opNormMat (residualOp ν t) * hsNormMat X') ^ 2 := by
    rw [hsNormMat_sq_eq_sum, hswap, mul_pow, hsNormMat_sq_eq_sum, hswap]
    calc
      ∑ r : κ, ∑ s : κ, ∑ a : Fin t → ι, ∑ b : Fin t → ι, ‖D (a, r) (b, s)‖ ^ 2
        ≤ ∑ r : κ, ∑ s : κ, opNormMat (residualOp ν t) ^ 2 *
            ∑ c : Fin t → ι, ∑ d : Fin t → ι, ‖X' (c, r) (d, s)‖ ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hslice r s
      _ = opNormMat (residualOp ν t) ^ 2 *
            ∑ r : κ, ∑ s : κ, ∑ c : Fin t → ι, ∑ d : Fin t → ι, ‖X' (c, r) (d, s)‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
  have hD_le : hsNormMat D ≤ opNormMat (residualOp ν t) * hsNormMat X' := by
    nlinarith [hsNormMat_nonneg D,
      mul_nonneg (opNormMat_nonneg (residualOp ν t)) (hsNormMat_nonneg X')]
  rw [htensor, hsNormMat_submatrix_equiv e D]
  simpa [X', hsNormMat_submatrix_equiv e.symm X] using hD_le

/-- Diamond-norm bound in terms of the moment-operator residual (`main.tex` L161):
`\|\Phi_\nu^{(t)} - \Phi_{\mathrm{Haar}}^{(t)}\|_\diamond \le`
`q^t \|M_\nu^{(t)} - M_{\mathrm{Haar}}^{(t)}\|_{\mathrm{op}}`. -/
theorem diamondNorm_twirlChannelLM_sub_le
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    PaperLib.QuantumChannel.diamondNorm
        (twirlChannelLM ν t - twirlChannelLM (haarProbUnitary ι) t) ≤
      (Fintype.card ι : ℝ) ^ t * opNormMat (residualOp ν t) := by
  refine diamondNorm_le_bound _ fun X hX ↦ ?_
  let Φ := twirlChannelLM ν t - twirlChannelLM (haarProbUnitary ι) t
  have hsqrt : Real.sqrt (Fintype.card ((Fin t → ι) × (Fin t → ι)) : ℝ) =
      (Fintype.card ι : ℝ) ^ t := by
    have hcard :
        (Fintype.card ((Fin t → ι) × (Fin t → ι)) : ℝ) = ((Fintype.card ι : ℝ) ^ t) ^ 2 := by
      simp [Fintype.card_prod, Fintype.card_fin, sq]
    rw [hcard, Real.sqrt_sq (pow_nonneg (Nat.cast_nonneg _) t)]
  calc
    (PaperLib.QuantumChannel.tensorId (Fin t → ι) Φ X).traceNorm
      ≤ Real.sqrt (Fintype.card ((Fin t → ι) × (Fin t → ι)) : ℝ) *
          hsNormMat (PaperLib.QuantumChannel.tensorId (Fin t → ι) Φ X) :=
        traceNorm_le_sqrt_card_mul_hsNormMat _
    _ = (Fintype.card ι : ℝ) ^ t *
          hsNormMat (PaperLib.QuantumChannel.tensorId (Fin t → ι) Φ X) := by rw [hsqrt]
    _ ≤ (Fintype.card ι : ℝ) ^ t * (opNormMat (residualOp ν t) * hsNormMat X) :=
        mul_le_mul_of_nonneg_left (hsNormMat_tensorId_twirlChannelLM_sub_le ν t X)
          (pow_nonneg (Nat.cast_nonneg _) t)
    _ ≤ (Fintype.card ι : ℝ) ^ t * (opNormMat (residualOp ν t) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_trans (hsNormMat_le_traceNorm X) hX) (opNormMat_nonneg _))
          (pow_nonneg (Nat.cast_nonneg _) t)
    _ = (Fintype.card ι : ℝ) ^ t * opNormMat (residualOp ν t) := by ring

/-- **Brandão–Harrow–Horodecki (2016) Lemma 4 (diamond-norm / additive-error clause)**
(referenced in `main.tex` L161): any `\varepsilon`-approximate unitary `t`-design in the
moment-operator sense satisfies the sharpened diamond-norm bound
`\|\Phi_\nu^{(t)} - \Phi_{\mathrm{Haar}}^{(t)}\|_\diamond \le \varepsilon / q^t` whenever
`q \ge 1` or `t = 0`. -/
theorem IsApproxUnitaryDesign.isAdditiveApproxUnitaryDesign_div_pow
    {ν : Measure (Matrix.unitaryGroup ι ℂ)} {t : ℕ} {ε : ℝ}
    (hqt : 0 < Fintype.card ι ∨ t = 0)
    (hdesign : IsApproxUnitaryDesign ν t ε) :
    IsAdditiveApproxUnitaryDesign ν t (ε / (Fintype.card ι : ℝ) ^ t) := by
  rw [isApproxUnitaryDesign_iff] at hdesign
  rcases hdesign with ⟨hε, hnorm⟩
  have hqt_pos : (0 : ℝ) < (Fintype.card ι : ℝ) ^ t := by
    rcases hqt with hq | rfl
    · exact pow_pos (by exact_mod_cast hq) t
    · simp
  rw [isAdditiveApproxUnitaryDesign_iff]
  refine ⟨div_nonneg hε hqt_pos.le, le_trans (diamondNorm_twirlChannelLM_sub_le ν t) ?_⟩
  calc
    (Fintype.card ι : ℝ) ^ t * opNormMat (residualOp ν t)
      ≤ (Fintype.card ι : ℝ) ^ t * (ε / (Fintype.card ι : ℝ) ^ (2 * t)) :=
        mul_le_mul_of_nonneg_left hnorm hqt_pos.le
    _ = ε / (Fintype.card ι : ℝ) ^ t := by
        rw [two_mul, pow_add]; field_simp [hqt_pos.ne']

/-- **Brandão–Harrow–Horodecki (2016) Lemma 4 (unconditional diamond-norm / additive-error
clause)** (`main.tex` L161): any `\varepsilon`-approximate unitary `t`-design in the moment-operator
sense (Definition 1) is unconditionally an additive-error `\varepsilon`-approximate unitary
`t`-design (`\|\Phi_\nu^{(t)} - \Phi_{\mathrm{Haar}}^{(t)}\|_\diamond \le \varepsilon`). -/
theorem IsApproxUnitaryDesign.isAdditiveApproxUnitaryDesign
    {ν : Measure (Matrix.unitaryGroup ι ℂ)} {t : ℕ} {ε : ℝ}
    (hdesign : IsApproxUnitaryDesign ν t ε) :
    IsAdditiveApproxUnitaryDesign ν t ε := by
  by_cases hempty : Fintype.card ι = 0 ∧ t ≠ 0
  · rw [isApproxUnitaryDesign_iff] at hdesign
    rw [isAdditiveApproxUnitaryDesign_iff]
    refine ⟨hdesign.1, ?_⟩
    have h0 := diamondNorm_twirlChannelLM_sub_le ν t
    have hpow0 : (Fintype.card ι : ℝ) ^ t = 0 := by rw [hempty.1, Nat.cast_zero, zero_pow hempty.2]
    rw [hpow0, zero_mul] at h0
    exact le_trans h0 hdesign.1
  · have hqt : 0 < Fintype.card ι ∨ t = 0 := by
      by_cases ht : t = 0
      · exact Or.inr ht
      · exact Or.inl (Nat.pos_of_ne_zero fun hq ↦ hempty ⟨hq, ht⟩)
    have hqt_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ t := by
      rcases hqt with hq | rfl
      · exact one_le_pow₀ (by exact_mod_cast hq)
      · simp
    have hdiv := IsApproxUnitaryDesign.isAdditiveApproxUnitaryDesign_div_pow hqt hdesign
    rw [isAdditiveApproxUnitaryDesign_iff] at hdiv ⊢
    have hε0 : 0 ≤ ε := ((isApproxUnitaryDesign_iff ν t ε).mp hdesign).1
    exact ⟨hε0, le_trans hdiv.2 (div_le_self hε0 hqt_ge1)⟩

/-- **Relative-error implies additive trace-distance error on arbitrary ancilla states**: if `\nu`
is a relative-error `\varepsilon`-approximate unitary `t`-design, then for every finite ancilla
`\kappa` and every positive semidefinite operator `\rho`,
`\|((\Phi_\nu^{(t)} - \Phi_{\mathrm{Haar}}^{(t)}) \otimes \mathrm{id}_\kappa)(\rho)\|_1 \le`
`\varepsilon \cdot \mathrm{Re}\,\mathrm{tr}(\rho)`. -/
theorem IsRelativeApproxUnitaryDesign.traceNorm_twirlChannelAncilla_sub_le_of_posSemidef
    {ν : Measure (Matrix.unitaryGroup ι ℂ)} {t : ℕ} {ε : ℝ}
    (hrel : IsRelativeApproxUnitaryDesign ν t ε)
    {κ : Type*} [Fintype κ]
    (ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ)
    (hρ : open scoped ComplexOrder in ρ.PosSemidef) :
    (twirlChannelAncilla ν t ρ - twirlChannelAncilla (haarProbUnitary ι) t ρ).traceNorm ≤
      ε * ρ.trace.re := by
  open scoped MatrixOrder ComplexOrder in
  let _ : IsProbabilityMeasure (haarProbUnitary ι) := haarProbUnitary_isProbabilityMeasure
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let E : ((Fin t → ι) × κ) ≃ ((Fin t → ι) × Fin (Fintype.card κ)) :=
    Equiv.prodCongr (Equiv.refl (Fin t → ι)) e
  let ρ' := ρ.submatrix E.symm E.symm
  have hcp := ((isRelativeApproxUnitaryDesign_iff_cp ν t ε).mp hrel).2
    (Fin (Fintype.card κ)) ρ' (hρ.submatrix E.symm)
  let P : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ :=
    (ε : ℂ) • twirlChannelAncilla (haarProbUnitary ι) t ρ
  let W : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ :=
    twirlChannelAncilla ν t ρ - twirlChannelAncilla (haarProbUnitary ι) t ρ
  have hlo' : -P ≤ W := by
    have hsm := (Matrix.le_iff.mp hcp.1).submatrix E
    rw [Matrix.le_iff]
    have heq : W - -P = (twirlChannelAncilla ν t ρ' -
        ((1 - ε : ℝ) : ℂ) • twirlChannelAncilla (haarProbUnitary ι) t ρ').submatrix E E := by
      ext ⟨a, r⟩ ⟨b, s⟩
      simp [W, P, Matrix.submatrix_apply, E, twirlChannelAncilla_apply, ρ']
      ring
    rwa [heq]
  have hhi' : W ≤ P := by
    have hsm := (Matrix.le_iff.mp hcp.2).submatrix E
    rw [Matrix.le_iff]
    have heq : P - W = (((1 + ε : ℝ) : ℂ) • twirlChannelAncilla (haarProbUnitary ι) t ρ' -
        twirlChannelAncilla ν t ρ').submatrix E E := by
      ext ⟨a, r⟩ ⟨b, s⟩
      simp [W, P, Matrix.submatrix_apply, E, twirlChannelAncilla_apply, ρ']
      ring
    rwa [heq]
  have hP_tr : P.trace = (ε : ℂ) * (twirlChannelAncilla (haarProbUnitary ι) t ρ).trace := by
    dsimp [P]
    simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Complex.real_smul, ← Finset.mul_sum]
  have htr : P.trace.re = ε * ρ.trace.re := by
    rw [hP_tr, Complex.re_ofReal_mul, trace_twirlChannelAncilla_eq]
  exact htr ▸ traceNorm_le_re_trace_of_posSemidef_sandwiched hlo' hhi'

/-- **Moment-operator design implies trace-distance bound on arbitrary ancilla states**:
combining `IsApproxUnitaryDesign.isRelativeApproxUnitaryDesign` with
`traceNorm_twirlChannelAncilla_sub_le_of_posSemidef`. -/
theorem IsApproxUnitaryDesign.traceNorm_twirlChannelAncilla_sub_le_of_posSemidef
    {ν : Measure (Matrix.unitaryGroup ι ℂ)} [IsFiniteMeasure ν] {t : ℕ} {ε : ℝ}
    (hdesign : IsApproxUnitaryDesign ν t ε)
    {κ : Type*} [Fintype κ]
    (ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ)
    (hρ : open scoped ComplexOrder in ρ.PosSemidef) :
    (twirlChannelAncilla ν t ρ - twirlChannelAncilla (haarProbUnitary ι) t ρ).traceNorm ≤
      ε * ρ.trace.re :=
  hdesign.isRelativeApproxUnitaryDesign.traceNorm_twirlChannelAncilla_sub_le_of_posSemidef ρ hρ

end BHHBridge

end Papers.arxiv_2504_07390

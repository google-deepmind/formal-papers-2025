module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ObliqueProjection
public import Papers.arxiv_2502_11302.NormalStep

/-!
# Nullspace Bases, Finsler Coercivity, and Augmented-Hessian Perturbation (`arxiv-2502.11302`)

Formalizes `Lemma 4.6`, quantitative Finsler coercivity for `gammaMat`,
`Lemma 4.7`, and `Lemma 4.8` (`(38)`).

## Main declarations

- Nullspace bases & oblique projections: `exists_orthonormal_nullspace_basis`,
  `prelim_tang_1_of_basis`, `prelim_tang_1`.
- Quantitative Finsler coercivity & equivalence: `gammaMat`, `gammaMat_def`, `gammaMat_apply`,
  `gammaMat_toEuclideanLin`, `isSymm_gammaMat`, `isHermitian_gammaMat`,
  `gammaMat_sub_gammaMat`, `l2_opNorm_gammaMat_le`, `inner_gammaMat_ge_of_finsler`,
  `finsler_spectral_gammaMat`, `posDef_gammaMat_of_finsler`,
  `isPerturbedNewtonSol_iff_tangStep_gammaMat`, `tangStep_eq_neg_obliqueComplProj_of_sol`,
  `tangStep_eq_neg_obliqueComplProj`, `equiv_u_lambda`.
- Augmented-Hessian inverse difference: `l2_opNorm_inv_gammaMat_sub_le`, `gamma_diff_of_bounds`,
  `gamma_diff`.

## Source correspondence

* `body.tex`, `body.tex:517-565` (`Lemma 4.6`,
  `Lemma 4.7`, `Lemma 4.8`).

## Formalization notes

* Generalizes away unused `AssumptionSBounded` in `equiv_u_lambda` and `gamma_diff`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### 1. Nullspace Bases and Oblique Projections (`Lemma 4.6`) -/

section PrelimTang
variable {n q : ℕ}
private lemma toEuclideanLin_mul_apply {m k p : Type*} [Fintype k] [DecidableEq k] [Fintype p]
    [DecidableEq p] (A : Matrix m k ℝ) (B : Matrix k p ℝ) (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i; rw [Matrix.mulVec_mulVec]
private lemma toEuclideanLin_one_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i; change ((1 : Matrix m m ℝ) *ᵥ x.ofLp) i = x.ofLp i; rw [Matrix.one_mulVec]
private lemma inner_toEuclideanLin_transpose_left {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) (x : EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ p) : ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  rw [show Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial], LinearMap.adjoint_inner_left]
private lemma inner_toEuclideanLin_eq_transpose {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) (x : EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ m) : ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [real_inner_comm, ← inner_toEuclideanLin_transpose_left, real_inner_comm]
private lemma finrank_ker_toEuclideanLin_eq {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    (hJ : J.HasFullRowRank) : Module.finrank ℝ (LinearMap.ker J.toEuclideanLin) = n := by
  have hrange : LinearMap.range J.toEuclideanLin = ⊤ := Submodule.eq_top_iff'.mpr fun y ↦
    let ⟨x, hx⟩ := hJ.surjective_mulVec y.ofLp
    ⟨WithLp.toLp 2 x, WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply] using hx)⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker J.toEuclideanLin
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hrn; omega
/-- Constructs an orthonormal nullspace basis `Z : Matrix (Fin n ⊕ Fin q) (Fin n) ℝ` for any
full-row-rank matrix `J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ`. -/
theorem exists_orthonormal_nullspace_basis {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    (hJ : J.HasFullRowRank) : ∃ Z : Matrix (Fin n ⊕ Fin q) (Fin n) ℝ, J * Z = 0 ∧ Zᵀ * Z = 1 ∧
      ∀ u : Fin n ⊕ Fin q → ℝ, J *ᵥ u = 0 → ∃ c : Fin n → ℝ, Z *ᵥ c = u := by
  let K := LinearMap.ker J.toEuclideanLin
  let b := (stdOrthonormalBasis ℝ K).reindex (finCongr (finrank_ker_toEuclideanLin_eq hJ))
  let Z : Matrix (Fin n ⊕ Fin q) (Fin n) ℝ :=
    Matrix.of fun i j ↦ ((b j : EuclideanSpace ℝ (Fin n ⊕ Fin q))).ofLp i
  refine ⟨Z, ?_, ?_, ?_⟩
  · ext i j; exact (rfl : (J * Z) i j =
      (J.toEuclideanLin (b j : EuclideanSpace ℝ (Fin n ⊕ Fin q))).ofLp i).trans
      (congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v.ofLp i) (LinearMap.mem_ker.mp (b j).2))
  · ext i j
    have hinner : ⟪(b i : EuclideanSpace ℝ (Fin n ⊕ Fin q)),
        (b j : EuclideanSpace ℝ (Fin n ⊕ Fin q))⟫_ℝ = if i = j then (1 : ℝ) else 0 := by
      simpa only [Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
    have hmul : (Zᵀ * Z) i j = ∑ k, (b j : EuclideanSpace ℝ (Fin n ⊕ Fin q)).ofLp k *
        star ((b i : EuclideanSpace ℝ (Fin n ⊕ Fin q)).ofLp k) := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ((b i : EuclideanSpace ℝ (Fin n ⊕ Fin q)).ofLp k) *
        ((b j : EuclideanSpace ℝ (Fin n ⊕ Fin q)).ofLp k) = _; rw [star_trivial, mul_comm]
    exact hmul.trans (hinner.trans (by rw [Matrix.one_apply]))
  · intro u hu; let uEuc : EuclideanSpace ℝ (Fin n ⊕ Fin q) := WithLp.toLp 2 u
    let uK : K := ⟨uEuc, by
      rw [LinearMap.mem_ker]
      exact WithLp.ofLp_injective 2 (by simpa [uEuc, Matrix.toLpLin_apply] using hu)⟩
    refine ⟨fun j ↦ b.repr uK j, ?_⟩
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin q) ↦ v.ofLp) (show
      ∑ j : Fin n, (b.repr uK j) • (b j : EuclideanSpace ℝ (Fin n ⊕ Fin q)) = uEuc by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr uK))
    ext i; have hsum : ∀ (S : Finset (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin n ⊕ Fin q)),
        (∑ j ∈ S, f j).ofLp i = ∑ j ∈ S, (f j).ofLp i := fun S f ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    calc (Z *ᵥ fun j ↦ b.repr uK j) i
        = ∑ j : Fin n, (b.repr uK j) * ((b j : EuclideanSpace ℝ (Fin n ⊕ Fin q)).ofLp i) := by
            rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = (∑ j : Fin n, (b.repr uK j) • (b j : EuclideanSpace ℝ (Fin n ⊕ Fin q))).ofLp i := by
            rw [hsum]; rfl
      _ = u i := congrFun hi i

/-- **Oblique nullspace-basis projection properties (`Lemma 4.6`)**: given
`J.HasFullRowRank`, `Z` with `J * Z = 0` and `Zᵀ * Z = 1`, and `Γ.PosDef`. -/
theorem prelim_tang_1_of_basis {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {Z : Matrix (Fin n ⊕ Fin q) (Fin n) ℝ} {Γ : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    (hJ : J.HasFullRowRank) (hJZ : J * Z = 0) (hZZ : Zᵀ * Z = 1) (hΓ : Γ.PosDef) :
    let P := Matrix.obliqueComplProj J (Γ⁻¹ * Jᵀ)
    let Q := Matrix.obliqueRangeProj J (Γ⁻¹ * Jᵀ)
    (J * Jᵀ).PosDef ∧ IsUnit (J * (Γ⁻¹ * Jᵀ)) ∧
    (∀ u : Fin n ⊕ Fin q → ℝ, J *ᵥ u = 0 → ∃ c : Fin n → ℝ, Z *ᵥ c = u) ∧
    Z * (Zᵀ * Γ * Z)⁻¹ * Zᵀ * Γ = P ∧ P * P = P ∧ Q * Q = Q ∧
    (Γ * P).IsSymm ∧ (Γ * Q).IsSymm ∧ P = Γ⁻¹ * Pᵀ * Γ ∧ Q = Γ⁻¹ * Qᵀ * Γ ∧
    LinearMap.range P.toEuclideanLin = LinearMap.ker J.toEuclideanLin ∧
    LinearMap.range Q.toEuclideanLin = LinearMap.range (Γ⁻¹ * Jᵀ).toEuclideanLin ∧
    ∀ u v : EuclideanSpace ℝ (Fin n ⊕ Fin q),
      J.toEuclideanLin u = 0 → ⟪Q.toEuclideanLin v, Γ.toEuclideanLin u⟫_ℝ = 0 := by
  dsimp only; set P := Matrix.obliqueComplProj J (Γ⁻¹ * Jᵀ)
  set Q := Matrix.obliqueRangeProj J (Γ⁻¹ * Jᵀ); have hAA := hJ.posDef_mul_transpose
  have hUnit : IsUnit (J * (Γ⁻¹ * Jᵀ)) := by
    simpa only [Matrix.mul_assoc] using (hΓ.posDef_mul_inv_mul_transpose hAA).isUnit
  have hZ_inj : Function.Injective Z.toEuclideanLin := fun c₁ c₂ hc ↦ by
    simpa only [hZZ, toEuclideanLin_one_apply] using show
      (Zᵀ * Z).toEuclideanLin c₁ = (Zᵀ * Z).toEuclideanLin c₂ by
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hc]
  have hrk : LinearMap.range Z.toEuclideanLin = LinearMap.ker J.toEuclideanLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨c, rfl⟩; rw [LinearMap.mem_ker, ← toEuclideanLin_mul_apply, hJZ, map_zero]; rfl)
      (by rw [LinearMap.finrank_range_of_inj hZ_inj, finrank_ker_toEuclideanLin_eq hJ,
            finrank_euclideanSpace_fin])
  have hker : ∀ u : Fin n ⊕ Fin q → ℝ, J *ᵥ u = 0 → ∃ c : Fin n → ℝ, Z *ᵥ c = u := fun u hu ↦ by
    have hm : WithLp.toLp 2 u ∈ LinearMap.ker J.toEuclideanLin := by
      rw [LinearMap.mem_ker]
      exact WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply] using hu)
    rw [← hrk] at hm; obtain ⟨c, hc⟩ := hm
    exact ⟨c.ofLp, by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hc⟩
  have hbasis : Z * (Zᵀ * Γ * Z)⁻¹ * Zᵀ * Γ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓ.obliqueComplProj_eq_basis_proj_of_conjTranspose_mul_self hJZ
        (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hZZ)
        (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hAA) hker
  have hΓP : (Γ * P).IsSymm := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hΓ.isHermitian_mul_obliqueComplProj J).isSymm
  have hΓQ : (Γ * Q).IsSymm := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hΓ.isHermitian_mul_obliqueRangeProj J).isSymm
  have hΓ_symm : Γᵀ = Γ := hΓ.isHermitian.isSymm.eq
  have hΓ_det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  have mk_adj : ∀ {M : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ},
      (Γ * M).IsSymm → M = Γ⁻¹ * Mᵀ * Γ := fun {M} hGM ↦ by
    have hm : Mᵀ * Γ = Γ * M :=
      (by rw [hΓ_symm] : Mᵀ * Γ = Mᵀ * Γᵀ).trans ((Matrix.transpose_mul Γ M).symm.trans hGM.eq)
    calc M = (Γ⁻¹ * Γ) * M := by rw [Matrix.nonsing_inv_mul Γ hΓ_det, Matrix.one_mul]
      _ = Γ⁻¹ * Mᵀ * Γ := by rw [Matrix.mul_assoc, ← hm, ← Matrix.mul_assoc]
  have hQ_ker : ∀ u, J.toEuclideanLin u = 0 → Q.toEuclideanLin u = 0 := fun u hu ↦ by
    change (Matrix.obliqueRangeProj J (Γ⁻¹ * Jᵀ)).toEuclideanLin u = 0
    rw [Matrix.obliqueRangeProj_def, toEuclideanLin_mul_apply, hu, map_zero]
  have hrange_P : LinearMap.range P.toEuclideanLin = LinearMap.ker J.toEuclideanLin :=
    le_antisymm (by rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker, ← toEuclideanLin_mul_apply,
      Matrix.mul_obliqueComplProj_eq_zero hUnit, map_zero]; rfl) fun u hu ↦ ⟨u, by
      have hPQ : P + Q = 1 := by
        rw [add_comm]; exact Matrix.obliqueRangeProj_add_obliqueComplProj J (Γ⁻¹ * Jᵀ)
      have hsum : P.toEuclideanLin u + Q.toEuclideanLin u = u := by
        rw [← LinearMap.add_apply, ← map_add Matrix.toEuclideanLin P Q, hPQ]
        exact toEuclideanLin_one_apply u
      rw [hQ_ker u (LinearMap.mem_ker.mp hu), add_zero] at hsum; exact hsum⟩
  have hrange_Q : LinearMap.range Q.toEuclideanLin = LinearMap.range (Γ⁻¹ * Jᵀ).toEuclideanLin :=
    le_antisymm
      (by rintro _ ⟨v, rfl⟩; change (Matrix.obliqueRangeProj J _).toEuclideanLin v ∈ _
          rw [Matrix.obliqueRangeProj_def, Matrix.mul_assoc, toEuclideanLin_mul_apply]
          exact LinearMap.mem_range_self _ _)
      (by rintro _ ⟨w, rfl⟩; exact ⟨(Γ⁻¹ * Jᵀ).toEuclideanLin w, by
            rw [← toEuclideanLin_mul_apply, Matrix.obliqueRangeProj_mul_right hUnit]⟩)
  have horth : ∀ u v : EuclideanSpace ℝ (Fin n ⊕ Fin q),
      J.toEuclideanLin u = 0 → ⟪Q.toEuclideanLin v, Γ.toEuclideanLin u⟫_ℝ = 0 := fun u v hu ↦ by
    rw [show ⟪Q.toEuclideanLin v, Γ.toEuclideanLin u⟫_ℝ = ⟪(Γ * Q).toEuclideanLin v, u⟫_ℝ by
      rw [real_inner_comm, inner_toEuclideanLin_eq_transpose Γ, hΓ_symm, ← toEuclideanLin_mul_apply,
        real_inner_comm], inner_toEuclideanLin_eq_transpose, hΓQ.eq, toEuclideanLin_mul_apply,
      hQ_ker u hu, map_zero, inner_zero_right]
  exact ⟨hAA, hUnit, hker, hbasis, Matrix.obliqueComplProj_mul_self hUnit,
    Matrix.obliqueRangeProj_mul_self hUnit, hΓP, hΓQ, mk_adj hΓP, mk_adj hΓQ,
    hrange_P, hrange_Q, horth⟩

/-- Existential form of `Lemma 4.6`, constructing `Z` internally. -/
theorem prelim_tang_1 {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {Γ : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} (hJ : J.HasFullRowRank) (hΓ : Γ.PosDef) :
    let P := Matrix.obliqueComplProj J (Γ⁻¹ * Jᵀ); let Q := Matrix.obliqueRangeProj J (Γ⁻¹ * Jᵀ)
    (J * Jᵀ).PosDef ∧ IsUnit (J * (Γ⁻¹ * Jᵀ)) ∧ P * P = P ∧ Q * Q = Q ∧ (Γ * P).IsSymm ∧
    (Γ * Q).IsSymm ∧ P = Γ⁻¹ * Pᵀ * Γ ∧ Q = Γ⁻¹ * Qᵀ * Γ ∧
    LinearMap.range P.toEuclideanLin = LinearMap.ker J.toEuclideanLin ∧
    LinearMap.range Q.toEuclideanLin = LinearMap.range (Γ⁻¹ * Jᵀ).toEuclideanLin ∧
    (∀ u v : EuclideanSpace ℝ (Fin n ⊕ Fin q),
      J.toEuclideanLin u = 0 → ⟪Q.toEuclideanLin v, Γ.toEuclideanLin u⟫_ℝ = 0) ∧
    ∃ Z : Matrix (Fin n ⊕ Fin q) (Fin n) ℝ, J * Z = 0 ∧ Zᵀ * Z = 1 ∧
      (∀ u : Fin n ⊕ Fin q → ℝ, J *ᵥ u = 0 → ∃ c : Fin n → ℝ, Z *ᵥ c = u) ∧
      Z * (Zᵀ * Γ * Z)⁻¹ * Zᵀ * Γ = P :=
  let ⟨Z, hJZ, hZZ, _⟩ := exists_orthonormal_nullspace_basis hJ
  let ⟨hAA, hU, hk, hb, hP, hQ, hGP, hGQ, hPa, hQa, hrP, hrQ, ho⟩ :=
    prelim_tang_1_of_basis hJ hJZ hZZ hΓ
  ⟨hAA, hU, hP, hQ, hGP, hGQ, hPa, hQa, hrP, hrQ, ho, Z, hJZ, hZZ, hk, hb⟩

end PrelimTang

/-! ### 2. Quantitative Finsler Coercivity and `Lemma 4.7` -/

section GammaMatAndFinsler
variable {n q : ℕ}
/-- Augmented Hessian matrix `Γ = W + λ Jᵀ J` used in `(37)`. -/
def gammaMat (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (lam : ℝ)
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ :=
  W + lam • (Jᵀ * J)
/-- Definitional equation for `gammaMat`. -/
theorem gammaMat_def (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (lam : ℝ)
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) : gammaMat W lam J = W + lam • (Jᵀ * J) := by rfl
/-- Entrywise formula for `gammaMat`. -/
@[simp, grind =]
theorem gammaMat_apply (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (lam : ℝ)
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (i j : Fin n ⊕ Fin q) :
    gammaMat W lam J i j = W i j + lam * (Jᵀ * J) i j := by rfl
/-- Action of `(gammaMat W lam J).toEuclideanLin` on `x`. -/
theorem gammaMat_toEuclideanLin (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (lam : ℝ)
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    (gammaMat W lam J).toEuclideanLin x =
      W.toEuclideanLin x + lam • Jᵀ.toEuclideanLin (J.toEuclideanLin x) := by
  rw [gammaMat_def, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
    map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, toEuclideanLin_mul_apply]
/-- Symmetry of `gammaMat` when `W` is symmetric. -/
theorem isSymm_gammaMat {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} (hW : W.IsSymm) (lam : ℝ)
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) : (gammaMat W lam J).IsSymm := by
  rw [gammaMat_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hW.eq]
/-- Hermitian property of `gammaMat` when `W` is symmetric. -/
theorem isHermitian_gammaMat {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} (hW : W.IsSymm)
    (lam : ℝ) (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) : (gammaMat W lam J).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_gammaMat hW lam J)
/-- Difference of two `gammaMat` matrices with shared `W` and `lam`. -/
theorem gammaMat_sub_gammaMat (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (lam : ℝ)
    (J₁ J₂ : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) :
    gammaMat W lam J₁ - gammaMat W lam J₂ = lam • (J₁ᵀ * J₁ - J₂ᵀ * J₂) := by
  rw [gammaMat_def, gammaMat_def, smul_sub]; abel
/-- Spectral-norm upper bound on `gammaMat W lam J`. -/
theorem l2_opNorm_gammaMat_le (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (lam : ℝ)
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) : ‖gammaMat W lam J‖ ≤ ‖W‖ + |lam| * ‖J‖ ^ 2 := by
  rw [gammaMat_def]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left
    ((Matrix.l2_opNorm_mul _ _).trans <| by rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose, sq]) (abs_nonneg lam)

/-- **Quantitative Finsler coercivity**: `(σ_W / 2) ‖x‖^2 ≤ ⟨x, (W + λ Jᵀ J) x⟩`. -/
theorem inner_gammaMat_ge_of_finsler
    {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {κW σW γ lam : ℝ} (hW : W.IsSymm) (hW_norm : ‖W‖ ≤ κW) (hσW : 0 < σW)
    (hnull : ∀ p : EuclideanSpace ℝ (Fin n ⊕ Fin q),
      J.toEuclideanLin p = 0 → σW * ‖p‖ ^ 2 ≤ ⟪p, W.toEuclideanLin p⟫_ℝ)
    (hq : 0 < q) (hγ : 0 < γ) (hJ : γ ≤ minRowSingularValue J)
    (hlam : (σW / 2 + κW + 2 * κW ^ 2 / σW) / γ ^ 2 ≤ lam)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    (σW / 2) * ‖x‖ ^ 2 ≤ ⟪x, (gammaMat W lam J).toEuclideanLin x⟫_ℝ := by
  let R : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin q)) := LinearMap.range Jᵀ.toEuclideanLin
  let r := R.starProjection x; let p := x - r; have hr_mem : r ∈ R := R.starProjection_apply_mem x
  have hpr : ⟪p, r⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hr_mem (Submodule.sub_starProjection_mem_orthogonal x)
  have hx_eq : x = p + r := (sub_add_cancel x r).symm
  have hx_sq : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖r‖ ^ 2 := by rw [hx_eq, norm_add_sq_real, hpr]; ring
  have hJp : J.toEuclideanLin p = 0 := by
    have h0 := Submodule.inner_right_of_mem_orthogonal
      (LinearMap.mem_range_self Jᵀ.toEuclideanLin (J.toEuclideanLin p))
      (Submodule.sub_starProjection_mem_orthogonal x)
    rw [inner_toEuclideanLin_transpose_left, real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  obtain ⟨y, hy⟩ := hr_mem
  have hr_bound : γ ^ 2 * ‖r‖ ^ 2 ≤ ‖J.toEuclideanLin r‖ ^ 2 := by
    have hy_s : γ * ‖y‖ ≤ ‖r‖ := by
      rw [← hy]; exact (mul_le_mul_of_nonneg_right hJ (norm_nonneg y)).trans
        (minRowSingularValue_mul_norm_le_norm_transpose_apply hq J y)
    have hcs : ‖r‖ ^ 2 ≤ ‖y‖ * ‖J.toEuclideanLin r‖ := by
      rw [← real_inner_self_eq_norm_sq]; conv_lhs => lhs; rw [← hy]
      rw [inner_toEuclideanLin_transpose_left]
      exact (le_abs_self _).trans (abs_real_inner_le_norm y _)
    have hmul : γ * ‖r‖ ≤ ‖J.toEuclideanLin r‖ := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hstep : γ * ‖r‖ ^ 2 ≤ ‖J.toEuclideanLin r‖ * ‖r‖ := by
          calc γ * ‖r‖ ^ 2 ≤ γ * (‖y‖ * ‖J.toEuclideanLin r‖) := mul_le_mul_of_nonneg_left hcs hγ.le
            _ = (γ * ‖y‖) * ‖J.toEuclideanLin r‖ := by ring
            _ ≤ ‖r‖ * ‖J.toEuclideanLin r‖ := mul_le_mul_of_nonneg_right hy_s (norm_nonneg _)
            _ = ‖J.toEuclideanLin r‖ * ‖r‖ := mul_comm _ _
        exact le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hstep)
          (norm_pos_iff.mpr hr0)
    have hsq := pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg r)) hmul 2; rwa [mul_pow] at hsq
  have hκW_nn : 0 ≤ κW := (norm_nonneg W).trans hW_norm
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos (by positivity) (sq_pos_of_pos hγ)) hlam
  have hJ_term : lam * (γ ^ 2 * ‖r‖ ^ 2) ≤ ⟪x, lam • Jᵀ.toEuclideanLin (J.toEuclideanLin x)⟫_ℝ := by
    rw [inner_smul_right, ← inner_toEuclideanLin_eq_transpose, real_inner_self_eq_norm_sq,
      show J.toEuclideanLin x = J.toEuclideanLin r by rw [hx_eq, map_add, hJp, zero_add]]
    exact mul_le_mul_of_nonneg_left hr_bound hlam_pos.le
  have hW_expand : ⟪x, W.toEuclideanLin x⟫_ℝ =
      ⟪p, W.toEuclideanLin p⟫_ℝ + 2 * ⟪p, W.toEuclideanLin r⟫_ℝ + ⟪r, W.toEuclideanLin r⟫_ℝ := by
    have hpr_W : ⟪r, W.toEuclideanLin p⟫_ℝ = ⟪p, W.toEuclideanLin r⟫_ℝ := by
      rw [real_inner_comm, inner_toEuclideanLin_eq_transpose, hW.eq]
    conv_lhs => rw [hx_eq]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hpr_W]; ring
  have hW_bd : ∀ a b, -κW * ‖a‖ * ‖b‖ ≤ ⟪a, W.toEuclideanLin b⟫_ℝ := fun a b ↦ by
    have h1 : |⟪a, W.toEuclideanLin b⟫_ℝ| ≤ κW * ‖a‖ * ‖b‖ := (abs_real_inner_le_norm a _).trans <|
      (mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mulVec W b).trans
        (mul_le_mul_of_nonneg_right hW_norm (norm_nonneg b))) (norm_nonneg a)).trans_eq (by ring)
    linarith [(abs_le.mp h1).1]
  have hid_sq : (σW / 2) * (‖p‖ - (2 * κW / σW) * ‖r‖) ^ 2 =
      (σW / 2) * ‖p‖ ^ 2 - 2 * κW * ‖p‖ * ‖r‖ + (2 * κW ^ 2 / σW) * ‖r‖ ^ 2 := by
    field_simp [hσW.ne']; ring
  have hr_c : (σW / 2 + κW + 2 * κW ^ 2 / σW) * ‖r‖ ^ 2 ≤ lam * (γ ^ 2 * ‖r‖ ^ 2) :=
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hγ)).mp hlam) (sq_nonneg _)).trans_eq
      (by ring)
  rw [gammaMat_toEuclideanLin, inner_add_right, hW_expand, hx_sq]
  linarith [hJ_term, hnull p hJp, hW_bd p r, by simpa [sq, mul_assoc] using hW_bd r r,
    mul_nonneg (by positivity : 0 ≤ σW / 2) (sq_nonneg (‖p‖ - (2 * κW / σW) * ‖r‖)), hid_sq, hr_c]

private lemma gammaMat_spectral_of_inner_ge {Γ : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    (hΓ_symm : Γ.IsSymm) (hq : 0 < q) {σΓ : ℝ} (hσΓ : 0 < σΓ)
    (hcoer : ∀ x : EuclideanSpace ℝ (Fin n ⊕ Fin q), σΓ * ‖x‖ ^ 2 ≤ ⟪x, Γ.toEuclideanLin x⟫_ℝ) :
    have : Nonempty (Fin n ⊕ Fin q) := ⟨Sum.inr ⟨0, hq⟩⟩
    ∃ (hΓ : Γ.PosDef), σΓ ≤ hΓ.isHermitian.minEigenvalue ∧ σΓ ≤ Γ.singularValue (n + q - 1) ∧
      σΓ ≤ minRowSingularValue (Matrix.reindex finSumFinEquiv finSumFinEquiv Γ) ∧ ‖Γ⁻¹‖ ≤ σΓ⁻¹ := by
  have : Nonempty (Fin n ⊕ Fin q) := ⟨Sum.inr ⟨0, hq⟩⟩
  have hΓ : Γ.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hΓ_symm) fun x hx ↦ by
      let xe : EuclideanSpace ℝ (Fin n ⊕ Fin q) := WithLp.toLp 2 x
      exact (mul_pos hσΓ (sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
        hx (congrArg WithLp.ofLp h)))).trans_le ((hcoer xe).trans_eq (by
        simp only [xe, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial]
        exact dotProduct_comm _ _))
  have hmin : σΓ ≤ hΓ.isHermitian.minEigenvalue := by
    obtain ⟨i, hi⟩ := hΓ.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    let v := hΓ.isHermitian.eigenvectorBasis i
    have hv_n : ‖v‖ = 1 := hΓ.isHermitian.eigenvectorBasis.norm_eq_one i
    have hv_e : Γ.toEuclideanLin v = hΓ.isHermitian.minEigenvalue • v := by
      have hv := hΓ.isHermitian.mulVec_eigenvectorBasis i
      ext j; change (Γ *ᵥ v.ofLp) j = hΓ.isHermitian.minEigenvalue * v.ofLp j; rw [hv, ← hi]; rfl
    have hin : ⟪v, Γ.toEuclideanLin v⟫_ℝ = hΓ.isHermitian.minEigenvalue := by
      rw [hv_e, inner_smul_right, real_inner_self_eq_norm_sq, hv_n, one_pow, mul_one]
    simpa only [hv_n, one_pow, mul_one, hin] using hcoer v
  have hlin_ge : ∀ x, σΓ * ‖x‖ ≤ ‖Γ.toEuclideanLin x‖ := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have h1 : σΓ * ‖x‖ ^ 2 ≤ ‖Γ.toEuclideanLin x‖ * ‖x‖ := (hcoer x).trans
        ((le_abs_self _).trans ((abs_real_inner_le_norm x _).trans_eq (mul_comm _ _)))
      exact le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using h1) (norm_pos_iff.mpr hx)
  have hsing : σΓ ≤ Γ.singularValue (n + q - 1) := by
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin q))) := ⟨n + q - 1, by
      rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      exact Nat.sub_lt (by omega : 0 < n + q) Nat.one_pos⟩
    rw [Matrix.singularValue_def, ← Γ.toEuclideanLin.norm_apply_rightSingularBasis idx]
    simpa only [Γ.toEuclideanLin.rightSingularBasis.norm_eq_one idx, mul_one] using
      hlin_ge (Γ.toEuclideanLin.rightSingularBasis idx)
  have hminRow : σΓ ≤ minRowSingularValue (Matrix.reindex finSumFinEquiv finSumFinEquiv Γ) := by
    refine le_minRowSingularValue_of_forall (by omega : 0 < n + q) _ fun y ↦ ?_
    let x : EuclideanSpace ℝ (Fin n ⊕ Fin q) := WithLp.toLp 2 (y.ofLp ∘ finSumFinEquiv)
    have hx_norm : ‖x‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Equiv.sum_comp finSumFinEquiv.symm]; exact Finset.sum_congr rfl fun i _ ↦ by simp [x]
    have hsym : (Matrix.reindex finSumFinEquiv finSumFinEquiv Γ)ᵀ =
        Matrix.reindex finSumFinEquiv finSumFinEquiv Γ := by
      ext i j; simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact (hΓ_symm.apply (finSumFinEquiv.symm j) (finSumFinEquiv.symm i)).symm
    have hGx : ‖(Matrix.reindex finSumFinEquiv finSumFinEquiv Γ)ᵀ.toEuclideanLin y‖ =
        ‖Γ.toEuclideanLin x‖ := by
      rw [hsym]; refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Equiv.sum_comp finSumFinEquiv.symm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((Matrix.reindex finSumFinEquiv finSumFinEquiv Γ).toEuclideanLin y).ofLp i =
          (Γ.toEuclideanLin x).ofLp (finSumFinEquiv.symm i) := by
        change (∑ j : Fin (n + q), Γ (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) * y.ofLp j) =
          ∑ k : Fin n ⊕ Fin q, Γ (finSumFinEquiv.symm i) k * y.ofLp (finSumFinEquiv k)
        rw [← Equiv.sum_comp finSumFinEquiv.symm]; simp [Equiv.apply_symm_apply]
      simpa [Real.norm_eq_abs, sq_abs] using congrArg (fun t : ℝ ↦ t ^ 2) hi
    rw [hGx, ← hx_norm]; exact hlin_ge x
  exact ⟨hΓ, hmin, hsing, hminRow,
    by rw [hΓ.l2_opNorm_inv_eq_inv_minEigenvalue]; exact inv_anti₀ hσΓ hmin⟩

section FinslerCorollaries
variable {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
  {κW σW γ lam : ℝ}
/-- Spectral and inverse bounds on `gammaMat W lam J` from quantitative Finsler coercivity. -/
theorem finsler_spectral_gammaMat (hW : W.IsSymm) (hW_norm : ‖W‖ ≤ κW) (hσW : 0 < σW)
    (hnull : ∀ p, J.toEuclideanLin p = 0 → σW * ‖p‖ ^ 2 ≤ ⟪p, W.toEuclideanLin p⟫_ℝ)
    (hq : 0 < q) (hγ : 0 < γ) (hJ : γ ≤ minRowSingularValue J)
    (hlam : (σW / 2 + κW + 2 * κW ^ 2 / σW) / γ ^ 2 ≤ lam) :
    have : Nonempty (Fin n ⊕ Fin q) := ⟨Sum.inr ⟨0, hq⟩⟩
    ∃ (hΓ : (gammaMat W lam J).PosDef), σW / 2 ≤ hΓ.isHermitian.minEigenvalue ∧
      σW / 2 ≤ (gammaMat W lam J).singularValue (n + q - 1) ∧ σW / 2 ≤ minRowSingularValue
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (gammaMat W lam J)) ∧
      ‖(gammaMat W lam J)⁻¹‖ ≤ (σW / 2)⁻¹ :=
  gammaMat_spectral_of_inner_ge (isSymm_gammaMat hW lam J) hq (half_pos hσW)
    (inner_gammaMat_ge_of_finsler hW hW_norm hσW hnull hq hγ hJ hlam)
/-- Positive definiteness of `gammaMat W lam J` under quantitative Finsler hypotheses. -/
theorem posDef_gammaMat_of_finsler (hW : W.IsSymm) (hW_norm : ‖W‖ ≤ κW) (hσW : 0 < σW)
    (hnull : ∀ p, J.toEuclideanLin p = 0 → σW * ‖p‖ ^ 2 ≤ ⟪p, W.toEuclideanLin p⟫_ℝ)
    (hq : 0 < q) (hγ : 0 < γ) (hJ : γ ≤ minRowSingularValue J)
    (hlam : (σW / 2 + κW + 2 * κW ^ 2 / σW) / γ ^ 2 ≤ lam) : (gammaMat W lam J).PosDef :=
  (finsler_spectral_gammaMat hW hW_norm hσW hnull hq hγ hJ hlam).1
end FinslerCorollaries

/-- Saddle-point equivalence `(37)`. -/
theorem isPerturbedNewtonSol_iff_tangStep_gammaMat (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ)
    (lam : ℝ) (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ)
    (g v d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (y : EuclideanSpace ℝ (Fin q)) :
    IsPerturbedNewtonSol W J g v d y ↔
      IsPerturbedNewtonSol (gammaMat W lam J) J (g + W.toEuclideanLin v) 0 (tangStep d v) y := by
  rw [isPerturbedNewtonSol_def, isPerturbedNewtonSol_def, tangStep_def, map_zero,
    gammaMat_toEuclideanLin]
  constructor
  · rintro ⟨h1, h2⟩; have hJu : J.toEuclideanLin (d - v) = 0 := by rw [map_sub, h2, sub_self]
    refine ⟨?_, hJu⟩; rw [hJu, map_zero, smul_zero, add_zero, map_sub]
    calc W.toEuclideanLin d - W.toEuclideanLin v + Jᵀ.toEuclideanLin y
        = (W.toEuclideanLin d + Jᵀ.toEuclideanLin y) - W.toEuclideanLin v := by abel
      _ = -(g + W.toEuclideanLin v) := by rw [h1]; abel
  · rintro ⟨h1, hJu⟩; rw [hJu, map_zero, smul_zero, add_zero, map_sub] at h1
    refine ⟨?_, sub_eq_zero.mp (by rwa [← map_sub])⟩
    calc W.toEuclideanLin d + Jᵀ.toEuclideanLin y
        = (W.toEuclideanLin d - W.toEuclideanLin v + Jᵀ.toEuclideanLin y) +
            W.toEuclideanLin v := by abel
      _ = -g := by rw [h1]; abel

/-- Closed-form oblique projection formula for `(u, y)` solving the augmented saddle-point system.
-/
theorem tangStep_eq_neg_obliqueComplProj_of_sol
    {Γ : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {rhs u : EuclideanSpace ℝ (Fin n ⊕ Fin q)} {y : EuclideanSpace ℝ (Fin q)}
    (hsol : IsPerturbedNewtonSol Γ J rhs 0 u y) (hΓ : Γ.PosDef) (hJ : J.HasFullRowRank) :
    u = -(Matrix.obliqueComplProj J (Γ⁻¹ * Jᵀ)).toEuclideanLin (Γ⁻¹.toEuclideanLin rhs) ∧
      y = -((J * (Γ⁻¹ * Jᵀ))⁻¹ * J * Γ⁻¹).toEuclideanLin rhs := by
  have hΓ_det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  have hS_det := (Matrix.isUnit_iff_isUnit_det _).mp (show IsUnit (J * (Γ⁻¹ * Jᵀ)) by
    simpa only [Matrix.mul_assoc] using (hJ.posDef_mul_inv_mul_transpose hΓ).isUnit)
  rw [isPerturbedNewtonSol_def, map_zero] at hsol; rcases hsol with ⟨h1, h2⟩
  have hΓ_inv_eq : u + (Γ⁻¹ * Jᵀ).toEuclideanLin y = -(Γ⁻¹.toEuclideanLin rhs) := by
    have hstep := congrArg Γ⁻¹.toEuclideanLin h1
    rwa [map_add, map_neg, ← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul Γ hΓ_det,
      toEuclideanLin_one_apply, ← toEuclideanLin_mul_apply] at hstep
  have hSy : (J * (Γ⁻¹ * Jᵀ)).toEuclideanLin y = -((J * Γ⁻¹).toEuclideanLin rhs) := by
    have hstep := congrArg J.toEuclideanLin hΓ_inv_eq
    rwa [map_add, h2, zero_add, map_neg, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
      at hstep
  have hy_eq : y = -((J * (Γ⁻¹ * Jᵀ))⁻¹ * J * Γ⁻¹).toEuclideanLin rhs := by
    have hstep := congrArg (J * (Γ⁻¹ * Jᵀ))⁻¹.toEuclideanLin hSy
    rwa [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hS_det, toEuclideanLin_one_apply,
      map_neg, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc] at hstep
  refine ⟨?_, hy_eq⟩
  rw [eq_sub_of_add_eq hΓ_inv_eq, hy_eq, map_neg, sub_neg_eq_add, Matrix.obliqueComplProj_def,
    Matrix.obliqueRangeProj_def, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply,
    toEuclideanLin_one_apply, ← toEuclideanLin_mul_apply (Γ⁻¹ * Jᵀ),
    ← toEuclideanLin_mul_apply (Γ⁻¹ * Jᵀ * (J * (Γ⁻¹ * Jᵀ))⁻¹ * J) Γ⁻¹,
    Matrix.mul_assoc (Γ⁻¹ * Jᵀ)]
  simp only [Matrix.mul_assoc]; abel

/-- Closed-form oblique projection formula for `tangStep d v` from `IsPerturbedNewtonSol`. -/
theorem tangStep_eq_neg_obliqueComplProj
    {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {lam : ℝ} {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {g v d : EuclideanSpace ℝ (Fin n ⊕ Fin q)} {y : EuclideanSpace ℝ (Fin q)}
    (hsol : IsPerturbedNewtonSol W J g v d y) (hΓ : (gammaMat W lam J).PosDef)
    (hJ : J.HasFullRowRank) :
    let Γ := gammaMat W lam J
    tangStep d v = -(Matrix.obliqueComplProj J (Γ⁻¹ * Jᵀ)).toEuclideanLin
      (Γ⁻¹.toEuclideanLin (g + W.toEuclideanLin v)) :=
  (tangStep_eq_neg_obliqueComplProj_of_sol
    ((isPerturbedNewtonSol_iff_tangStep_gammaMat W lam J g v d y).mp hsol) hΓ hJ).1

private lemma pos_minRowSingularValue_of_posDef_mul_transpose {col : Type*}
    [Fintype col] [DecidableEq col] (hq : 0 < q) {A : Matrix (Fin q) col ℝ}
    (hG : (A * Aᵀ).PosDef) : 0 < minRowSingularValue A := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩; have hm := hG.minEigenvalue_pos
  refine lt_of_lt_of_le (Real.sqrt_pos.mpr hm) (le_minRowSingularValue_of_forall hq A fun y ↦ ?_)
  have hq1 : hG.isHermitian.minEigenvalue * ‖y‖ ^ 2 ≤ ‖Aᵀ.toEuclideanLin y‖ ^ 2 := by
    have h1 := hG.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner y; rw [RCLike.re_to_real] at h1
    have h2 : ⟪y, (A * Aᵀ).toEuclideanLin y⟫_ℝ = ‖Aᵀ.toEuclideanLin y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, toEuclideanLin_mul_apply]
      exact (inner_toEuclideanLin_transpose_left A y (Aᵀ.toEuclideanLin y)).symm
    linarith
  exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
    (by rwa [mul_pow, Real.sq_sqrt hm.le])

private lemma lt_fold_min {ι : Type*} (S : Finset ι) (b : ℝ) (f : ι → ℝ) {c : ℝ}
    (hb : c < b) (hf : ∀ x ∈ S, c < f x) : c < S.fold min b f := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact lt_min (hf a (Finset.mem_insert_self a s)) (ih fun x hx ↦
        hf x (Finset.mem_insert_of_mem hx))

private lemma fold_min_le_iff {ι : Type*} (S : Finset ι) (b : ℝ) (f : ι → ℝ) :
    S.fold min b f ≤ b ∧ ∀ x ∈ S, S.fold min b f ≤ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]; refine ⟨min_le_of_right_le ih.1, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      exacts [min_le_left _ _, min_le_of_right_le (ih.2 x hxs)]

/-- **`Lemma 4.7` (`body.tex:534-548`)**: uniform `lam ≥ 0` and `σΓ > 0`
for all `k : ℕ`. -/
theorem equiv_u_lambda {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {p : AlgoParams} {μ : ℝ} {y0 : EuclideanSpace ℝ (Fin q)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)}
    {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (lam σΓ : ℝ), 0 ≤ lam ∧ 0 < σΓ ∧ ∀ k : ℕ,
      let J := O.barrierJac (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
      let g := O.barrierGrad μ (zSeq k); let gBar := P.trueBarrierGrad μ (zSeq k)
      let Γ := gammaMat (WSeq k) lam J; let ΓBar := gammaMat (WSeq k) lam JBar
      ∃ (hΓ : Γ.PosDef) (hΓBar : ΓBar.PosDef),
        have : Nonempty (Fin n ⊕ Fin q) :=
          ⟨Sum.inr ⟨0, (sigmaJ_bounds_of_assumptionSigmaJ hErr hSig).1⟩⟩
        σΓ ≤ hΓ.isHermitian.minEigenvalue ∧ σΓ ≤ hΓBar.isHermitian.minEigenvalue ∧
        σΓ ≤ Γ.singularValue (n + q - 1) ∧ σΓ ≤ ΓBar.singularValue (n + q - 1) ∧
        σΓ ≤ minRowSingularValue (Matrix.reindex finSumFinEquiv finSumFinEquiv Γ) ∧
        σΓ ≤ minRowSingularValue (Matrix.reindex finSumFinEquiv finSumFinEquiv ΓBar) ∧
        ‖Γ⁻¹‖ ≤ σΓ⁻¹ ∧ ‖ΓBar⁻¹‖ ≤ σΓ⁻¹ ∧
        IsPerturbedNewtonSol Γ J (g + (WSeq k).toEuclideanLin (vSeq k)) 0
          (tangStep (dSeq k) (vSeq k)) (ySeq (k + 1)) ∧
        IsPerturbedNewtonSol ΓBar JBar (gBar + (WSeq k).toEuclideanLin (vBarSeq k)) 0
          (uBarSeq k) (yBarSeq (k + 1)) ∧
        tangStep (dSeq k) (vSeq k) = -(Matrix.obliqueComplProj J (Γ⁻¹ * Jᵀ)).toEuclideanLin
          (Γ⁻¹.toEuclideanLin (g + (WSeq k).toEuclideanLin (vSeq k))) ∧
        uBarSeq k = -(Matrix.obliqueComplProj JBar (ΓBar⁻¹ * JBarᵀ)).toEuclideanLin
          (ΓBar⁻¹.toEuclideanLin (gBar + (WSeq k).toEuclideanLin (vBarSeq k))) := by
  obtain ⟨hq, kJ, γ, _, _, hγ_gt, _, _, hkJ⟩ := sigmaJ_bounds_of_assumptionSigmaJ hErr hSig
  obtain ⟨σW, hσW, hnull⟩ := hBnd.posDef_null; obtain ⟨κW, _, hκW⟩ := hBnd.bdd_norm
  let γMin := (Finset.range kJ).fold min (γ - ε.epsJ) fun k ↦
    min (minRowSingularValue (O.barrierJac (zSeq k)))
      (minRowSingularValue (P.trueBarrierJac (zSeq k)))
  have hγMin_pos : 0 < γMin := lt_fold_min _ _ _ (sub_pos.mpr hγ_gt) fun k _ ↦ lt_min
    (pos_minRowSingularValue_of_posDef_mul_transpose hq (by
      rw [NoisyOracle.barrierJac_def]; exact posDef_combinedJac_mul_transpose _ (hRun.s_pos k)))
    (pos_minRowSingularValue_of_posDef_mul_transpose hq (by
      rw [NlpProblem.trueBarrierJac_def]; exact posDef_combinedJac_mul_transpose _ (hRun.s_pos k)))
  have hfold := fold_min_le_iff (Finset.range kJ) (γ - ε.epsJ) fun k ↦
    min (minRowSingularValue (O.barrierJac (zSeq k)))
      (minRowSingularValue (P.trueBarrierJac (zSeq k)))
  let lam := (σW / 2 + κW + 2 * κW ^ 2 / σW) / γMin ^ 2
  refine ⟨lam, σW / 2, div_nonneg (by positivity) (sq_nonneg _), half_pos hσW, fun k ↦ ?_⟩
  have hJ_ge : γMin ≤ minRowSingularValue (O.barrierJac (zSeq k)) :=
    if hk : k < kJ then (hfold.2 k (Finset.mem_range.mpr hk)).trans (min_le_left _ _)
    else hfold.1.trans ((sub_le_self γ hErr.pos_noise.2.2.2.le).trans (hkJ k (not_lt.mp hk)).1)
  have hJBar_ge : γMin ≤ minRowSingularValue (P.trueBarrierJac (zSeq k)) :=
    if hk : k < kJ then (hfold.2 k (Finset.mem_range.mpr hk)).trans (min_le_right _ _)
    else hfold.1.trans (hkJ k (not_lt.mp hk)).2.1
  obtain ⟨hΓ, hm, hs, hmr, hi⟩ := finsler_spectral_gammaMat (hBnd.isSymm k) (hκW k) hσW
    (fun p hp ↦ hnull k p (Or.inl hp)) hq hγMin_pos hJ_ge le_rfl
  obtain ⟨hΓB, hmB, hsB, hmrB, hiB⟩ := finsler_spectral_gammaMat (hBnd.isSymm k) (hκW k) hσW
    (fun p hp ↦ hnull k p (Or.inr hp)) hq hγMin_pos hJBar_ge le_rfl
  have hr1 : (O.barrierJac (zSeq k)).HasFullRowRank := by
    rw [NoisyOracle.barrierJac_def]; exact hasFullRowRank_combinedJac_of_pos _ (hRun.s_pos k)
  have hr2 : (P.trueBarrierJac (zSeq k)).HasFullRowRank := by
    rw [NlpProblem.trueBarrierJac_def]; exact hasFullRowRank_combinedJac_of_pos _ (hRun.s_pos k)
  have ht := (isPerturbedNewtonSol_iff_tangStep_gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k))
    (P.trueBarrierGrad μ (zSeq k)) (vBarSeq k) (dBarSeq k) (yBarSeq (k + 1))).mp
    (hRun.newton_step_true k)
  rw [← hRun.u_bar_eq k] at ht
  exact ⟨hΓ, hΓB, hm, hmB, hs, hsB, hmr, hmrB, hi, hiB,
    (isPerturbedNewtonSol_iff_tangStep_gammaMat (WSeq k) lam (O.barrierJac (zSeq k))
      (O.barrierGrad μ (zSeq k)) (vSeq k) (dSeq k) (ySeq (k + 1))).mp (hRun.newton_step k), ht,
    tangStep_eq_neg_obliqueComplProj (hRun.newton_step k) hΓ hr1,
    hRun.u_bar_eq k ▸ tangStep_eq_neg_obliqueComplProj (hRun.newton_step_true k) hΓB hr2⟩

end GammaMatAndFinsler

/-! ### 3. Augmented-Hessian Inverse Difference (`Lemma 4.8`, `Eq. (38)`) -/

section GammaDiff
variable {n q : ℕ}
private lemma norm_le_add_of_sub_le {E : Type*} [NormedAddCommGroup E] {a b : E} {M δ : ℝ}
    (hb : ‖b‖ ≤ M) (h : ‖b - a‖ ≤ δ) : ‖a‖ ≤ M + δ := by
  have h1 := norm_le_norm_sub_add a b; rw [norm_sub_rev] at h1; linarith only [h1, hb, h]
private lemma l2_opNorm_transpose_eq {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p]
    [DecidableEq p] (A : Matrix m p ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
private lemma l2_opNorm_transpose_mul_sub_le {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (A B : Matrix m p ℝ) {δ : ℝ} (hdiff : ‖B - A‖ ≤ δ) :
    ‖Aᵀ * A - Bᵀ * B‖ ≤ δ * (δ + 2 * ‖B‖) := by
  classical
  have hAB : ‖A - B‖ ≤ δ := by rwa [norm_sub_rev]
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hAB; have hAle := norm_le_add_of_sub_le le_rfl hdiff
  calc ‖Aᵀ * A - Bᵀ * B‖ = ‖Aᵀ * (A - B) + (A - B)ᵀ * B‖ := by
        rw [show Aᵀ * A - Bᵀ * B = Aᵀ * (A - B) + (A - B)ᵀ * B by
          rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul]; abel]
    _ ≤ ‖Aᵀ‖ * ‖A - B‖ + ‖(A - B)ᵀ‖ * ‖B‖ :=
        (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
    _ = ‖A‖ * ‖A - B‖ + ‖A - B‖ * ‖B‖ := by rw [l2_opNorm_transpose_eq, l2_opNorm_transpose_eq]
    _ ≤ (δ + ‖B‖) * δ + δ * ‖B‖ := by
        rw [add_comm] at hAle; exact add_le_add
          (mul_le_mul hAle hAB (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hAB (norm_nonneg _))
    _ = δ * (δ + 2 * ‖B‖) := by ring

/-- Matrix-level resolvent difference bound for `gammaMat`:
`‖(W + λ Jᵀ J)⁻¹ - (W + λ J̄ᵀ J̄)⁻¹‖ ≤ λ σΓ⁻² δ_J (δ_J + 2 ‖J̄‖)`. -/
theorem l2_opNorm_inv_gammaMat_sub_le {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    {J JBar : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ} {lam σΓ δJ : ℝ}
    (hlam : 0 ≤ lam) (hσΓ : 0 < σΓ) (hΓ : (gammaMat W lam J).PosDef)
    (hΓBar : (gammaMat W lam JBar).PosDef) (hΓ_inv : ‖(gammaMat W lam J)⁻¹‖ ≤ σΓ⁻¹)
    (hΓBar_inv : ‖(gammaMat W lam JBar)⁻¹‖ ≤ σΓ⁻¹) (hJ_diff : ‖JBar - J‖ ≤ δJ) :
    ‖(gammaMat W lam J)⁻¹ - (gammaMat W lam JBar)⁻¹‖ ≤
      lam * σΓ ^ (-2 : ℤ) * δJ * (δJ + 2 * ‖JBar‖) := by
  have hdiff : ‖gammaMat W lam JBar - gammaMat W lam J‖ ≤ lam * (δJ * (δJ + 2 * ‖JBar‖)) := by
    rw [gammaMat_sub_gammaMat, norm_smul, Real.norm_of_nonneg hlam, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (l2_opNorm_transpose_mul_sub_le J JBar hJ_diff) hlam
  have hδ_nn : 0 ≤ δJ := (norm_nonneg _).trans hJ_diff
  calc ‖(gammaMat W lam J)⁻¹ - (gammaMat W lam JBar)⁻¹‖
      ≤ ‖(gammaMat W lam J)⁻¹‖ * ‖gammaMat W lam JBar - gammaMat W lam J‖ *
          ‖(gammaMat W lam JBar)⁻¹‖ := Matrix.l2_opNorm_inv_sub_inv_le hΓBar.isUnit hΓ.isUnit
    _ ≤ σΓ⁻¹ * (lam * (δJ * (δJ + 2 * ‖JBar‖))) * σΓ⁻¹ := mul_le_mul
        (mul_le_mul hΓ_inv hdiff (norm_nonneg _) (inv_nonneg.mpr hσΓ.le))
        hΓBar_inv (norm_nonneg _) (by positivity)
    _ = lam * σΓ ^ (-2 : ℤ) * δJ * (δJ + 2 * ‖JBar‖) := by rw [_root_.zpow_neg, zpow_two]; ring

/-- Parametric version of `Lemma 4.8` (`(38)`). -/
theorem gamma_diff_of_bounds {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {X : Set (EuclideanSpace ℝ (Fin n))} {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    {lam σΓ : ℝ} (hlam : 0 ≤ lam) (hσΓ : 0 < σΓ)
    (hΓ : ∀ k, (gammaMat (WSeq k) lam (O.barrierJac (zSeq k))).PosDef)
    (hΓBar : ∀ k, (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k))).PosDef)
    (hΓ_inv : ∀ k, ‖(gammaMat (WSeq k) lam (O.barrierJac (zSeq k)))⁻¹‖ ≤ σΓ⁻¹)
    (hΓBar_inv : ∀ k, ‖(gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹‖ ≤ σΓ⁻¹) (k : ℕ) :
    ‖(gammaMat (WSeq k) lam (O.barrierJac (zSeq k)))⁻¹ -
        (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹‖ ≤
      lam * σΓ ^ (-2 : ℤ) * ε.epsJ * (ε.epsJ + 2 * ‖P.trueBarrierJac (zSeq k)‖) :=
  l2_opNorm_inv_gammaMat_sub_le hlam hσΓ (hΓ k) (hΓBar k) (hΓ_inv k) (hΓBar_inv k)
    (hErr.barrierJac_error_le (hErr.iter_mem k))

/-- **`Lemma 4.8` (`(38)`, `body.tex:550-565`)**. -/
theorem gamma_diff {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {p : AlgoParams} {μ : ℝ} {y0 : EuclideanSpace ℝ (Fin q)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)} {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (lam σΓ : ℝ), 0 ≤ lam ∧ 0 < σΓ ∧ ∀ k : ℕ,
      let J := O.barrierJac (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
      let Γ := gammaMat (WSeq k) lam J; let ΓBar := gammaMat (WSeq k) lam JBar
      Γ.PosDef ∧ ΓBar.PosDef ∧ ‖Γ⁻¹‖ ≤ σΓ⁻¹ ∧ ‖ΓBar⁻¹‖ ≤ σΓ⁻¹ ∧
        ‖Γ⁻¹ - ΓBar⁻¹‖ ≤ lam * σΓ ^ (-2 : ℤ) * ε.epsJ * (ε.epsJ + 2 * ‖JBar‖) := by
  obtain ⟨lam, σΓ, hlam, hσΓ, hEq⟩ := equiv_u_lambda hErr hBnd hSig hRun
  exact ⟨lam, σΓ, hlam, hσΓ, fun k ↦ by
    obtain ⟨h1, h2, _, _, _, _, _, _, h3, h4, _⟩ := hEq k
    exact ⟨h1, h2, h3, h4, gamma_diff_of_bounds hErr hlam hσΓ (fun j ↦ (hEq j).1)
      (fun j ↦ (hEq j).2.1) (fun j ↦ by obtain ⟨_, _, _, _, _, _, _, _, a, _⟩ := hEq j; exact a)
      (fun j ↦ by obtain ⟨_, _, _, _, _, _, _, _, _, b, _⟩ := hEq j; exact b) k⟩⟩

end GammaDiff

end

end Papers.arxiv_2502_11302

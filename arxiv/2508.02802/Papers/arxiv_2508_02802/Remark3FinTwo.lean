module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "Rescaling of
   unconditional Schauder frames in Hilbert spaces and completely bounded maps",
   arXiv:2508.02802v1, https://arxiv.org/abs/2508.02802. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.CompletelyBounded

import PaperLib.Analysis.OperatorSpace.CStarAlgebra
import PaperLib.Analysis.OperatorSpace.UniversalCStar
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.UnitaryGroup.Torus

/-!
# Exact Complete Boundedness on $\ell^\infty_2$ and the $n = 2$ Limit of Remark 3

Formalization of the exact complex $n = 2$ complete-boundedness equality
$\|\Phi\|_{\mathrm{cb}} = \|\Phi\|$ for every bounded $\mathbb{C}$-linear map
$\Phi : (\mathrm{Fin}\, 2 \to \mathbb{C}) \to B(H)$ into bounded operators on a complex inner
product space $H$, together with the resulting obstruction to the literal $\sqrt{n}\,\|\Phi\|$
lower bound of Section 2.6 Remark 3 (`unc_frames_rescaling_v8.tex:275`) at $n = 2$.

Via Halmos's $2 \times 2$ unitary dilation (`CStarAlgebra.halmosUnitaryDilation`), any contraction
pair $(A_0, A_1)$ in $M_m(\mathbb{C})$ embeds as the $(0,0)$-block of two unitaries
$W_0, W_1 \in U(2m)$. Conjugating $W_0^{-1} W_1$ into the diagonal torus of $U(2m)$
(`TauCeti.exists_conj_mem_unitaryTorus`) expresses $(W_0, W_1)$ as a unitary two-sided translate
of $(I_{2m}, \mathrm{diag}(z_1, \dots, z_{2m}))$ with $|z_i| = 1$. Unitary bimodule invariance of
`OperatorSpace.matrixNorm` then reduces the amplified norm to a diagonal matrix whose entries are
unit vectors in $\ell^\infty_2$, yielding $\|\Phi_{(m)}\| \le \|\Phi\|$ for all $m \in \mathbb{N}$
and hence $\|\Phi\|_{\mathrm{cb}} = \|\Phi\|$.

Consequently, at $n = 2$, no nonzero $\mathbb{C}$-linear map
$\Phi : \ell^\infty_2 \to B(H)$ can satisfy $\sqrt{2}\,\|\Phi\| \le \|\Phi_{(m)}\|$
(`remark3_fin_two_no_sqrt_two`), nor can any nonzero completely bounded map satisfy
$\sqrt{2}\,\|\Psi\| \le \|\Psi\|_{\mathrm{cb}}$ (`remark3_fin_two_no_sqrt_two_cb`). This explains
why the complex Clifford / CAR spin-system construction in `RemarksAndClifford.lean` yields the
optimal complex lower bound $\sqrt{n / 2}\,\|\Phi_n\| \le \|(\Phi_n)_{(2^n)}\|$ for all $n \ge 1$
(which equals $1$ at $n = 2$, in sharp contrast to the $\sqrt{n}$ lower bound in real or
self-adjoint settings cited in Remark 3).

## Main declarations

- `Papers.arxiv_2508_02802.norm_opAmplify_fin_two_le`: $\|\Phi_{(m)}\| \le \|\Phi\|$ for every
  bounded $\mathbb{C}$-linear map $\Phi : (\mathrm{Fin}\, 2 \to \mathbb{C}) \to B(H)$ and every
  $m \in \mathbb{N}$.
- `Papers.arxiv_2508_02802.thm_remark3_fin_two_cb_eq`: every bounded $\mathbb{C}$-linear map
  $\Phi : (\mathrm{Fin}\, 2 \to \mathbb{C}) \to B(H)$ is completely bounded with
  $\|\Phi\|_{\mathrm{cb}} = \|\Phi\|$.
- `Papers.arxiv_2508_02802.remark3_fin_two_no_sqrt_two`,
  `Papers.arxiv_2508_02802.remark3_fin_two_no_sqrt_two_cb`: impossibility of
  $\sqrt{2}\,\|\Phi\| \le \|\Phi_{(m)}\|$ or $\sqrt{2}\,\|\Psi\| \le \|\Psi\|_{\mathrm{cb}}$ for
  any nonzero $\mathbb{C}$-linear map $\Phi : (\mathrm{Fin}\, 2 \to \mathbb{C}) \to B(H)$.
- `Papers.arxiv_2508_02802.thm_remark3_fin_two_witness`: non-rank-one witness on
  $H = \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) satisfying $\|\Phi\| = 1$,
  $\mathrm{rank}\,\Phi(e_0) = 2$, and $\|\Phi\|_{\mathrm{cb}} = \|\Phi\|$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_02802

open Finset
open scoped BigOperators CStarAlgebra Matrix

section BlockDilation

private def flattenBlock {m : ℕ}
    (M : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin m) (Fin m) ℂ)) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.of fun p q : Fin 2 × Fin m ↦ M p.1 q.1 p.2 q.2)

private lemma flattenBlock_apply {m : ℕ}
    (M : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin m) (Fin m) ℂ))
    (i j : Fin 2) (a b : Fin m) :
    flattenBlock M (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = M i j a b := by
  simp [flattenBlock, Matrix.reindex_apply]

private lemma flattenBlock_one {m : ℕ} :
    flattenBlock (1 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin m) (Fin m) ℂ)) = 1 := by
  ext p q
  rcases finProdFinEquiv.surjective p with ⟨⟨i, a⟩, rfl⟩
  rcases finProdFinEquiv.surjective q with ⟨⟨j, b⟩, rfl⟩
  rw [flattenBlock_apply, CStarMatrix.one_apply, Matrix.one_apply]
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [hij, hab, CStarMatrix.one_apply, CStarMatrix.zero_apply]

private lemma flattenBlock_star {m : ℕ}
    (M : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin m) (Fin m) ℂ)) :
    flattenBlock (star M) = (flattenBlock M)ᴴ := by
  ext p q
  rcases finProdFinEquiv.surjective p with ⟨⟨i, a⟩, rfl⟩
  rcases finProdFinEquiv.surjective q with ⟨⟨j, b⟩, rfl⟩
  rw [flattenBlock_apply, Matrix.conjTranspose_apply, flattenBlock_apply,
    CStarMatrix.star_apply, CStarMatrix.star_apply]

private lemma cstarMatrix_sum_apply {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → CStarMatrix (Fin m) (Fin m) ℂ) (a b : Fin m) :
    (∑ k ∈ s, f k) a b = ∑ k ∈ s, f k a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, CStarMatrix.add_apply, ih]

private lemma flattenBlock_mul {m : ℕ}
    (M N : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin m) (Fin m) ℂ)) :
    flattenBlock (M * N) = flattenBlock M * flattenBlock N := by
  ext p q
  rcases finProdFinEquiv.surjective p with ⟨⟨i, a⟩, rfl⟩
  rcases finProdFinEquiv.surjective q with ⟨⟨j, b⟩, rfl⟩
  rw [flattenBlock_apply, CStarMatrix.mul_apply, cstarMatrix_sum_apply, Matrix.mul_apply]
  symm
  refine (Fintype.sum_equiv finProdFinEquiv.symm _
    (fun r : Fin 2 × Fin m ↦ M i r.1 a r.2 * N r.1 j r.2 b) fun r ↦ ?_).trans ?_
  · obtain ⟨⟨k, s⟩, rfl⟩ := finProdFinEquiv.surjective r
    simp [flattenBlock_apply]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [CStarMatrix.mul_apply]

private lemma halmos_dilation_unitary {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : Matrix.l2OpNorm A ≤ 1) :
    ∃ W : Matrix.unitaryGroup (Fin (2 * m)) ℂ,
      ∀ i j : Fin m,
        (W : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
          (finProdFinEquiv ((0 : Fin 2), i)) (finProdFinEquiv ((0 : Fin 2), j)) = A i j := by
  let _ : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
  have _ : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing ℂ
  let c : CStarMatrix (Fin m) (Fin m) ℂ := CStarMatrix.ofMatrix A
  have hc_norm : ‖c‖ = Matrix.l2OpNorm A := by
    calc ‖c‖
        = @OperatorSpace.matrixNorm ℂ ℂ _ _ _ CStarAlgebra.instOperatorSpace m m A :=
            (CStarAlgebra.matrixNorm_apply m m A).symm
      _ = OperatorSpace.matrixNorm ℂ m m A := by
            exact congrArg (fun inst ↦ @OperatorSpace.matrixNorm ℂ ℂ _ _ _ inst m m A)
              CStarAlgebra.instOperatorSpace_eq_self
      _ = Matrix.l2OpNorm A := OperatorSpace.matrixNorm_self m m A
  have hc : ‖c‖ ≤ 1 := hc_norm.le.trans hA
  let H := CStarAlgebra.halmosUnitaryDilation hc
  let Wmat : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := flattenBlock H
  have hW : Wmat ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ := by
    refine Matrix.mem_unitaryGroup_iff.mpr ?_
    change Wmat * Wmatᴴ = 1
    rw [← flattenBlock_star, ← flattenBlock_mul,
      CStarAlgebra.halmosUnitaryDilation_mul_star_self hc, flattenBlock_one]
  refine ⟨⟨Wmat, hW⟩, fun i j ↦ ?_⟩
  have h00 : H 0 0 = c := CStarAlgebra.halmosUnitaryDilation_apply_zero_zero hc
  change flattenBlock H (finProdFinEquiv ((0 : Fin 2), i)) (finProdFinEquiv ((0 : Fin 2), j)) =
    A i j
  rw [flattenBlock_apply]
  exact congrArg (fun M : CStarMatrix (Fin m) (Fin m) ℂ ↦ M i j) h00

end BlockDilation

section DiagonalBound

private lemma norm_pair_unit_circle_le_one (z : Circle) : ‖![(1 : ℂ), (z : ℂ)]‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
  fin_cases k
  · simp
  · simp [Circle.norm_coe]

private lemma matrixNorm_diag_circle_map_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Φ : (Fin 2 → ℂ) →L[ℂ] (H →L[ℂ] H)) {k : ℕ} (z : Fin k → Circle) :
    OperatorSpace.matrixNorm ℂ k k
      ((Matrix.of fun i j : Fin k ↦ if i = j then ![(1 : ℂ), (z i : ℂ)] else 0).map Φ) ≤
      ‖Φ‖ := by
  let D : Matrix (Fin k) (Fin k) (Fin 2 → ℂ) :=
    Matrix.of fun i j ↦ if i = j then ![(1 : ℂ), (z i : ℂ)] else 0
  change OperatorSpace.matrixNorm ℂ k k (D.map Φ) ≤ ‖Φ‖
  rw [ContinuousLinearMap.matrixNorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun ξ ↦ ?_
  have hsq : ‖ContinuousLinearMap.blockCLM (D.map Φ) ξ‖ ^ 2 ≤ (‖Φ‖ * ‖ξ‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcomp : ContinuousLinearMap.blockCLM (D.map Φ) ξ i = Φ ![(1 : ℂ), (z i : ℂ)] (ξ i) := by
      rw [ContinuousLinearMap.blockCLM_apply]
      rw [Finset.sum_eq_single i
        (fun j _ hj ↦ by simp [D, hj.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [D]
    have hnorm_i : ‖ContinuousLinearMap.blockCLM (D.map Φ) ξ i‖ ≤ ‖Φ‖ * ‖ξ i‖ := by
      rw [hcomp]
      calc ‖Φ ![(1 : ℂ), (z i : ℂ)] (ξ i)‖
          ≤ ‖Φ ![(1 : ℂ), (z i : ℂ)]‖ * ‖ξ i‖ := (Φ _).le_opNorm (ξ i)
        _ ≤ (‖Φ‖ * ‖![(1 : ℂ), (z i : ℂ)]‖) * ‖ξ i‖ :=
            mul_le_mul_of_nonneg_right (Φ.le_opNorm _) (norm_nonneg (ξ i))
        _ ≤ (‖Φ‖ * 1) * ‖ξ i‖ := by
            gcongr; exact norm_pair_unit_circle_le_one (z i)
        _ = ‖Φ‖ * ‖ξ i‖ := by ring
    calc ‖ContinuousLinearMap.blockCLM (D.map Φ) ξ i‖ ^ 2
        ≤ (‖Φ‖ * ‖ξ i‖) ^ 2 :=
          sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Φ) (norm_nonneg (ξ i))) |>.mpr hnorm_i
      _ = ‖Φ‖ ^ 2 * ‖ξ i‖ ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Φ) (norm_nonneg ξ))).mp hsq

private lemma matrixNorm_map_fin_two_le_of_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Φ : (Fin 2 → ℂ) →L[ℂ] (H →L[ℂ] H)) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (Fin 2 → ℂ)) (hA : OperatorSpace.matrixNorm ℂ m m A ≤ 1) :
    OperatorSpace.matrixNorm ℂ m m (A.map Φ) ≤ ‖Φ‖ := by
  have hA0 : Matrix.l2OpNorm (A.map fun f ↦ f 0) ≤ 1 := by
    rw [← OperatorSpace.matrixNorm_self]
    exact (Pi.matrixNorm_proj_le (𝕜 := ℂ) A 0).trans hA
  have hA1 : Matrix.l2OpNorm (A.map fun f ↦ f 1) ≤ 1 := by
    rw [← OperatorSpace.matrixNorm_self]
    exact (Pi.matrixNorm_proj_le (𝕜 := ℂ) A 1).trans hA
  obtain ⟨W₀, hW₀⟩ := halmos_dilation_unitary (A.map fun f ↦ f 0) hA0
  obtain ⟨W₁, hW₁⟩ := halmos_dilation_unitary (A.map fun f ↦ f 1) hA1
  obtain ⟨u, hu⟩ := TauCeti.exists_conj_mem_unitaryTorus (W₀⁻¹ * W₁)
  obtain ⟨z, hz⟩ := TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom.mp hu
  let U : Matrix.unitaryGroup (Fin (2 * m)) ℂ := W₀ * u⁻¹
  let V : Matrix.unitaryGroup (Fin (2 * m)) ℂ := u
  have hUV0 : U * V = W₀ := by simp [U, V, mul_assoc]
  have hUV1 : U * TauCeti.unitaryTorusHom (Fin (2 * m)) z * V = W₁ := by
    rw [hz]
    dsimp [U, V]
    group
  let W : Matrix (Fin (2 * m)) (Fin (2 * m)) (Fin 2 → ℂ) :=
    Matrix.of fun i j ↦ ![W₀.1 i j, W₁.1 i j]
  let D : Matrix (Fin (2 * m)) (Fin (2 * m)) (Fin 2 → ℂ) :=
    Matrix.of fun i j ↦ if i = j then ![(1 : ℂ), (z i : ℂ)] else 0
  have hW_bimod : W = Matrix.opBimodule U.1 D V.1 := by
    ext i j c
    have hsum : (Matrix.opBimodule U.1 D V.1 i j) c =
        ∑ p : Fin (2 * m), U.1 i p * V.1 p j * D p p c := by
      rw [Matrix.opBimodule_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single p
        (fun q _ hqp ↦ by simp [D, hqp.symm])
        (fun hp ↦ absurd (Finset.mem_univ p) hp)]
    rw [hsum]
    simp only [W, D, Matrix.of_apply, ite_true]
    rcases c with ⟨_ | _ | _, hc⟩
    · have h0 : U.1 * V.1 = W₀.1 := by
        simpa [Matrix.UnitaryGroup.mul_val] using congrArg Subtype.val hUV0
      change W₀.1 i j = ∑ p : Fin (2 * m), U.1 i p * V.1 p j * (1 : ℂ)
      rw [← h0, Matrix.mul_apply]
      simp only [mul_one]
    · have h1 :
          U.1 * (TauCeti.unitaryTorusHom (Fin (2 * m)) z).1 * V.1 = W₁.1 := by
        simpa [Matrix.UnitaryGroup.mul_val] using congrArg Subtype.val hUV1
      change W₁.1 i j = ∑ p : Fin (2 * m), U.1 i p * V.1 p j * (z p : ℂ)
      rw [← h1, Matrix.mul_apply]
      simp only [TauCeti.coe_unitaryTorusHom, Matrix.mul_diagonal]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    · omega
  let ι : Fin m ↪ Fin (2 * m) :=
    ⟨fun i ↦ finProdFinEquiv ((0 : Fin 2), i),
     fun i j h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩
  have hι (i : Fin m) : ι i = finProdFinEquiv ((0 : Fin 2), i) := rfl
  have hsub : W.submatrix ι ι = A := by
    ext i j c
    fin_cases c
    · simpa [W, hι] using hW₀ i j
    · simpa [W, hι] using hW₁ i j
  have hmap_sub : (W.map Φ).submatrix ι ι = A.map Φ := by
    ext i j v
    exact congrArg (fun f ↦ Φ f v) (congrFun (congrFun hsub i) j)
  have hmap_bimod : W.map Φ = Matrix.opBimodule U.1 (D.map Φ) V.1 := by
    rw [hW_bimod]
    exact Matrix.map_opBimodule Φ.toLinearMap _ _ _
  calc OperatorSpace.matrixNorm ℂ m m (A.map Φ)
      = OperatorSpace.matrixNorm ℂ m m ((W.map Φ).submatrix ι ι) := by rw [hmap_sub]
    _ ≤ OperatorSpace.matrixNorm ℂ (2 * m) (2 * m) (W.map Φ) :=
        OperatorSpace.matrixNorm_submatrix_embedding_le ι ι (W.map Φ)
    _ = OperatorSpace.matrixNorm ℂ (2 * m) (2 * m) (D.map Φ) := by
        rw [hmap_bimod]
        exact OperatorSpace.matrixNorm_opBimodule_unitary U.2 (D.map Φ) V.2
    _ ≤ ‖Φ‖ := matrixNorm_diag_circle_map_le Φ z

end DiagonalBound

section MainTheorems

/-- For every complex inner product space $H$, every bounded $\mathbb{C}$-linear map
$\Phi : (\mathrm{Fin}\, 2 \to \mathbb{C}) \to B(H)$, and every matrix dimension $m \in \mathbb{N}$,
the $m$-th matrix amplification of $\Phi$ satisfies $\|\Phi_{(m)}\| \le \|\Phi\|$. -/
theorem norm_opAmplify_fin_two_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : (Fin 2 → ℂ) →L[ℂ] (H →L[ℂ] H)) (m : ℕ) :
    ‖Φ.opAmplify m m‖ ≤ ‖Φ‖ := by
  refine (ContinuousLinearMap.norm_opAmplify_le_iff Φ (norm_nonneg Φ)).mpr fun A ↦ ?_
  set r : ℝ := OperatorSpace.matrixNorm ℂ m m A
  rcases eq_or_lt_of_le (OperatorSpace.matrixNorm_nonneg (𝕜 := ℂ) A) with hr0 | hr_pos
  · have hA0 : A = 0 := (OperatorSpace.matrixNorm_eq_zero_iff (𝕜 := ℂ) A).mp hr0.symm
    have hr_zero : r = 0 := hr0.symm
    rw [hr_zero, hA0]
    simp
  · let B : Matrix (Fin m) (Fin m) (Fin 2 → ℂ) := ((r⁻¹ : ℝ) : ℂ) • A
    have hB_norm : OperatorSpace.matrixNorm ℂ m m B = 1 := by
      rw [OperatorSpace.matrixNorm_smul (𝕜 := ℂ), Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact inv_mul_cancel₀ hr_pos.ne'
    have hB_map := matrixNorm_map_fin_two_le_of_le_one Φ B hB_norm.le
    have hAB : B.map Φ = ((r⁻¹ : ℝ) : ℂ) • (A.map Φ) :=
      Matrix.ext fun i j ↦ Φ.map_smul ((r⁻¹ : ℝ) : ℂ) (A i j)
    rw [hAB, OperatorSpace.matrixNorm_smul (𝕜 := ℂ), Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)] at hB_map
    calc OperatorSpace.matrixNorm ℂ m m (A.map Φ)
        = r * (r⁻¹ * OperatorSpace.matrixNorm ℂ m m (A.map Φ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
      _ ≤ r * ‖Φ‖ := mul_le_mul_of_nonneg_left hB_map hr_pos.le
      _ = ‖Φ‖ * r := mul_comm r ‖Φ‖

/-- Every bounded $\mathbb{C}$-linear map $\Phi : (\mathrm{Fin}\, 2 \to \mathbb{C}) \to B(H)$
into bounded operators on a complex inner product space $H$ is completely bounded with exact
completely bounded norm $\|\Phi\|_{\mathrm{cb}} = \|\Phi\|$. -/
theorem thm_remark3_fin_two_cb_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : (Fin 2 → ℂ) →L[ℂ] (H →L[ℂ] H)) :
    Φ.IsCompletelyBounded ℂ ∧
      ∃ Ψ : CompletelyBoundedMap ℂ (Fin 2 → ℂ) (H →L[ℂ] H),
        Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ = ‖Φ‖ := by
  have hmat : ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) (Fin 2 → ℂ)),
      OperatorSpace.matrixNorm ℂ n n (x.map Φ) ≤ ‖Φ‖ * OperatorSpace.matrixNorm ℂ n n x :=
    fun n ↦ (ContinuousLinearMap.norm_opAmplify_le_iff Φ (norm_nonneg Φ)).mp
      (norm_opAmplify_fin_two_le Φ n)
  have hcb : Φ.IsCompletelyBounded ℂ :=
    (ContinuousLinearMap.isCompletelyBounded_iff_exists_bound Φ).mpr ⟨‖Φ‖, norm_nonneg Φ, hmat⟩
  let Ψ : CompletelyBoundedMap ℂ (Fin 2 → ℂ) (H →L[ℂ] H) :=
    CompletelyBoundedMap.mkOfBound Φ ‖Φ‖ (norm_nonneg Φ) hmat
  refine ⟨hcb, Ψ, rfl, le_antisymm ?_ ?_⟩
  · exact CompletelyBoundedMap.norm_mkOfBound_le Φ ‖Φ‖ (norm_nonneg Φ) hmat
  · exact CompletelyBoundedMap.norm_coe_le_norm Ψ

/-- At dimension $n = 2$, no nonzero bounded $\mathbb{C}$-linear map
$\Phi : (\mathrm{Fin}\, 2 \to \mathbb{C}) \to B(H)$ into operators on a complex Hilbert space $H$
can satisfy $\sqrt{2}\,\|\Phi\| \le \|\Phi_{(m)}\|$ for any $m \in \mathbb{N}$. -/
theorem remark3_fin_two_no_sqrt_two :
    ¬ ∃ (H : Type*) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Φ : (Fin 2 → ℂ) →L[ℂ] (H →L[ℂ] H)) (m : ℕ),
      Φ ≠ 0 ∧ √(2 : ℝ) * ‖Φ‖ ≤ ‖Φ.opAmplify m m‖ := by
  rintro ⟨H, _, _, _, Φ, m, hΦ, hle⟩
  have hpos : 0 < ‖Φ‖ := norm_pos_iff.mpr hΦ
  have hamp : ‖Φ.opAmplify m m‖ ≤ ‖Φ‖ := norm_opAmplify_fin_two_le Φ m
  have hsqrt : (1 : ℝ) < √(2 : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  nlinarith

/-- At dimension $n = 2$, no nonzero completely bounded $\mathbb{C}$-linear map
$\Psi : (\mathrm{Fin}\, 2 \to \mathbb{C}) \to B(H)$ into operators on a complex Hilbert space $H$
can satisfy $\sqrt{2}\,\|\Psi\| \le \|\Psi\|_{\mathrm{cb}}$. -/
theorem remark3_fin_two_no_sqrt_two_cb :
    ¬ ∃ (H : Type*) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (Ψ : CompletelyBoundedMap ℂ (Fin 2 → ℂ) (H →L[ℂ] H)),
      Ψ.toContinuousLinearMap ≠ 0 ∧ √(2 : ℝ) * ‖Ψ.toContinuousLinearMap‖ ≤ ‖Ψ‖ := by
  rintro ⟨H, _, _, _, Ψ, hΨ, hle⟩
  obtain ⟨_, Ψ', hΨ'_eq, hΨ'_norm⟩ := thm_remark3_fin_two_cb_eq Ψ.toContinuousLinearMap
  have hΨ_eq : Ψ' = Ψ := CompletelyBoundedMap.toContinuousLinearMap_injective hΨ'_eq
  have hnorm : ‖Ψ‖ = ‖Ψ.toContinuousLinearMap‖ :=
    (congrArg norm hΨ_eq.symm).trans hΨ'_norm
  have hpos : 0 < ‖Ψ.toContinuousLinearMap‖ := norm_pos_iff.mpr hΨ
  have hsqrt : (1 : ℝ) < √(2 : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  nlinarith

/-- Non-degenerate non-rank-one witness for `thm_remark3_fin_two_cb_eq`: on $H = \mathbb{C}^2$
(`EuclideanSpace ℂ (Fin 2)`), the map $\Phi(a) = a(0)\,\mathrm{id}_H$ has $\|\Phi\| = 1$,
$\mathrm{rank}\,\Phi(e_0) = 2$ (outside the rank-$1$ regime of `thm_main_cb_two`), and is
completely bounded with exact completely bounded norm $\|\Phi\|_{\mathrm{cb}} = \|\Phi\|$. -/
theorem thm_remark3_fin_two_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let Φ : (Fin 2 → ℂ) →L[ℂ] (H →L[ℂ] H) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.proj 0) (ContinuousLinearMap.id ℂ H)
    ‖Φ‖ = 1 ∧
      Module.finrank ℂ (LinearMap.range (Φ (Pi.single 0 1)).toLinearMap) = 2 ∧
      Φ.IsCompletelyBounded ℂ ∧
      ∃ Ψ : CompletelyBoundedMap ℂ (Fin 2 → ℂ) (H →L[ℂ] H),
        Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ = ‖Φ‖ := by
  intro H Φ
  have hSingle : Φ (Pi.single 0 1) = ContinuousLinearMap.id ℂ H := by
    ext u j
    simp [Φ]
  have hRank : Module.finrank ℂ (LinearMap.range (Φ (Pi.single 0 1)).toLinearMap) = 2 := by
    rw [hSingle]
    have hrange : LinearMap.range (ContinuousLinearMap.id ℂ H).toLinearMap = ⊤ :=
      top_le_iff.mp fun u _ ↦ ⟨u, rfl⟩
    rw [hrange, finrank_top, finrank_euclideanSpace_fin]
  have hNorm : ‖Φ‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun u ↦ ?_
      change ‖a 0 • u‖ ≤ ‖a‖ * ‖u‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a 0) (norm_nonneg u)
    · let u : H := EuclideanSpace.single 0 (1 : ℂ)
      have hu_norm : ‖u‖ = 1 := by dsimp [u]; rw [PiLp.norm_single, norm_one]
      have hsingle_norm : ‖(Pi.single 0 1 : Fin 2 → ℂ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
          fin_cases k <;> simp
      calc (1 : ℝ) = ‖u‖ := hu_norm.symm
        _ = ‖Φ (Pi.single 0 1) u‖ := by rw [hSingle, ContinuousLinearMap.id_apply]
        _ ≤ ‖Φ (Pi.single 0 1)‖ * ‖u‖ := (Φ (Pi.single 0 1)).le_opNorm u
        _ ≤ (‖Φ‖ * ‖(Pi.single 0 1 : Fin 2 → ℂ)‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (Φ.le_opNorm _) (norm_nonneg u)
        _ ≤ (‖Φ‖ * 1) * 1 := by rw [hu_norm]; gcongr
        _ = ‖Φ‖ := by ring
  obtain ⟨hcb, Ψ, hΨeq, hΨnorm⟩ := thm_remark3_fin_two_cb_eq Φ
  exact ⟨hNorm, hRank, hcb, Ψ, hΨeq, hΨnorm⟩

end MainTheorems

end Papers.arxiv_2508_02802

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2506_16420.CriticalPointUHFEnergies
public import Papers.arxiv_2506_16420.LinearResponseUHFBlocks
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Response UHF (LR-UHF) Degenerate Perturbation Expansion (Section 4.2 & Appendix A.3)

Formalization under standard Lean axioms of the weakly-interacting `LR-UHF` excitation energy
expansion (`LR_Kahler_v2.tex` Section 4.2 lines 798–809 & Appendix A.3 lines 1152–1212):
* Positivity and analyticity of the `4 N_p m × 4 N_p m` block Hessian at the RHF ground state
  `(γ(η), γ(η))`.
* First-order symplectic eigenvalue expansion via `symplecticEigenvalues_degenerate_perturbation`
  and `symplecticEigenvalues_degenerate_split`, recovering Eqs.
  `eqn:first-order excitation energy UHF` and `eqn:UHF LR excitation energy first order`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.2
  (Eq. `eqn:UHF LR excitation energy first order`, lines 798–808) and Appendix A.3
  (lines 1152–1212).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

section LRUHFPerturbation

private def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q ↦ if σ q = p then 1 else 0

private lemma permMatrix_transpose_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ)ᵀ * permMatrix σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i) (fun x _ hx ↦ by simp [hx.symm])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
  by_cases hij : i = j <;> simp [hij, σ.injective.eq_iff, eq_comm]

private lemma permMatrix_conj {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ((permMatrix σ)ᵀ * M * permMatrix σ) i j = M (σ i) (σ j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j) (fun y _ hy ↦ by simp [Ne.symm hy])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _))),
    Finset.sum_eq_single (σ i) (fun x _ hx ↦ by simp [hx.symm])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
  simp

private lemma analyticAt_right_taylor_order_two {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F} (hf : AnalyticAt ℝ f 0) :
    ∃ K > 0, ∃ δ > 0, ∀ η ∈ Set.Ico (0 : ℝ) δ,
      ‖f η - (f 0 + η • deriv f 0)‖ ≤ K * η ^ 2 := by
  obtain ⟨r₁, hr₁, hball₁⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hball₂⟩ := hf.deriv.exists_ball_analyticOnNhd
  have hcont : ContinuousAt (fun t ↦ ‖deriv (deriv f) t‖) 0 := hf.deriv.deriv.continuousAt.norm
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (gt_mem_nhds (lt_add_one ‖deriv (deriv f) 0‖)))
  let K : ℝ := ‖deriv (deriv f) 0‖ + 1
  let δ : ℝ := min r₁ (min r₂ r₃)
  refine ⟨K, by positivity, δ, lt_min hr₁ (lt_min hr₂ hr₃), fun η hη ↦ ?_⟩
  have hs : ∀ t ∈ Set.Icc (0 : ℝ) η, t ∈ Metric.ball (0 : ℝ) δ := fun t ht ↦ by
    have hlt : t < δ := lt_of_le_of_lt ht.2 hη.2
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht.1] using hlt
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) η, HasDerivAt f (deriv f t) t := fun t ht ↦
    (hball₁ t (Metric.ball_subset_ball (min_le_left _ _) (hs t ht))).differentiableAt.hasDerivAt
  have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) η,
      HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t ht ↦
    (hball₂ t (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) (hs t ht))).differentiableAt.hasDerivAt
  have hbd2 : ∀ t ∈ Set.Icc (0 : ℝ) η, ‖deriv (deriv f) t‖ ≤ K := fun t ht ↦
    (hball₃ (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) (hs t ht))).le
  have hfp_mvt : ∀ t ∈ Set.Icc (0 : ℝ) η, ‖deriv f t - deriv f 0‖ ≤ K * η := fun t ht ↦ by
    have hm := (convex_Icc (0 : ℝ) η).norm_image_sub_le_of_norm_deriv_le
      (fun s hs' ↦ (hd2 s hs').differentiableAt)
      (fun s hs' ↦ by rw [(hd2 s hs').deriv]; exact hbd2 s hs')
      ⟨le_rfl, hη.1⟩ ht
    refine hm.trans ?_
    have htn : ‖t - 0‖ ≤ η := by simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
    exact mul_le_mul_of_nonneg_left htn (by positivity)
  let g : ℝ → F := fun t ↦ f t - (f 0 + t • deriv f 0)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) η, HasDerivAt g (deriv f t - deriv f 0) t := fun t ht ↦ by
    have h1 := (hasDerivAt_id t).smul_const (deriv f 0)
    rw [one_smul] at h1
    exact (hd1 t ht).sub (h1.const_add (f 0))
  have hm := (convex_Icc (0 : ℝ) η).norm_image_sub_le_of_norm_deriv_le
    (fun s hs' ↦ (hg_deriv s hs').differentiableAt)
    (fun s hs' ↦ by rw [(hg_deriv s hs').deriv]; exact hfp_mvt s hs')
    ⟨le_rfl, hη.1⟩ ⟨hη.1, le_rfl⟩
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hη.1] at hm
  simpa only [g, sq, mul_assoc] using hm

private def fromBlocksCLM (n : ℕ) :
    (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ×
      Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) →L[ℝ]
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t ↦ Matrix.fromBlocks t.1 t.2.1 t.2.2.1 t.2.2.2
      map_add' := fun a b ↦ by ext (i | i) (j | j) <;> simp
      map_smul' := fun r a ↦ by ext (i | i) (j | j) <;> simp }

private theorem analyticAt_uhfOrbitalGapMat {Np m Nb : ℕ} (hdim : Np + m = Nb)
    {ε : ℝ → Fin Nb → ℝ} (hε : AnalyticAt ℝ ε 0) :
    AnalyticAt ℝ (fun η ↦ uhfOrbitalGapMat hdim (ε η)) 0 := by
  refine analyticAt_matrix_iff.mpr fun k l ↦ ?_
  by_cases hkl : k = l
  · subst hkl
    have hsub : AnalyticAt ℝ (fun η ↦
        ε η (blockSumEquiv hdim (Sum.inr (finProdFinEquiv.symm k).2)) -
        ε η (blockSumEquiv hdim (Sum.inl (finProdFinEquiv.symm k).1))) 0 := by
      simpa only [Pi.sub_def] using
        (analyticAt_pi_iff.mp hε (blockSumEquiv hdim (Sum.inr (finProdFinEquiv.symm k).2))).sub
          (analyticAt_pi_iff.mp hε (blockSumEquiv hdim (Sum.inl (finProdFinEquiv.symm k).1)))
    simpa only [uhfOrbitalGapMat_def, Matrix.diagonal_apply_eq] using hsub
  · simpa [uhfOrbitalGapMat_def, hkl] using analyticAt_const (v := (0 : ℝ))

private theorem analyticAt_uhfCasidaBlocks {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (V : TwoElectronIntegrals Nb) {Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ}
    (hΦ : AnalyticAt ℝ Φ 0) :
    AnalyticAt ℝ (fun η ↦ uhfCasidaMPlus hdim (V.transform (Φ η))) 0 ∧
    AnalyticAt ℝ (fun η ↦ uhfCasidaMMinus hdim (V.transform (Φ η))) 0 ∧
    AnalyticAt ℝ (fun η ↦ uhfCasidaN hdim (V.transform (Φ η))) 0 := by
  have hV : ∀ x y z w, AnalyticAt ℝ (fun η ↦ V.transform (Φ η) x y z w) 0 :=
    analyticAt_V_transform V hΦ
  refine ⟨analyticAt_matrix_iff.mpr fun k l ↦ ?_,
    analyticAt_matrix_iff.mpr fun k l ↦ ?_, analyticAt_matrix_iff.mpr fun k l ↦ ?_⟩
  all_goals
    obtain ⟨⟨i, a⟩, hk⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨j, b⟩, hl⟩ := finProdFinEquiv.surjective l
    subst hk; subst hl
    let i' := blockSumEquiv hdim (Sum.inl i); let a' := blockSumEquiv hdim (Sum.inr a)
    let j' := blockSumEquiv hdim (Sum.inl j); let b' := blockSumEquiv hdim (Sum.inr b)
  · simp only [uhfCasidaMPlus_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      finProdFinEquiv.symm_apply_apply, TwoElectronIntegrals.antisym_apply]
    exact ((hV a' i' j' b').sub (hV a' b' j' i')).add ((hV a' i' b' j').sub (hV a' j' b' i'))
  · simp only [uhfCasidaMMinus_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      finProdFinEquiv.symm_apply_apply, TwoElectronIntegrals.antisym_apply]
    exact ((hV a' i' j' b').sub (hV a' b' j' i')).sub ((hV a' i' b' j').sub (hV a' j' b' i'))
  · simp only [uhfCasidaN_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      finProdFinEquiv.symm_apply_apply]
    exact (analyticAt_const (v := (2 : ℝ))).mul (hV a' i' j' b')

private theorem uhfHessianAPlus_analyticAt {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (V : TwoElectronIntegrals Nb) {ε : ℝ → Fin Nb → ℝ} {Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ}
    (hε : AnalyticAt ℝ ε 0) (hΦ : AnalyticAt ℝ Φ 0) :
    AnalyticAt ℝ (fun η ↦ uhfHessianAPlus hdim (ε η) (V.transform (Φ η)) η) 0 := by
  have hA := (analyticAt_uhfOrbitalGapMat hdim hε).add
    (analyticAt_id.smul (analyticAt_uhfCasidaBlocks hdim V hΦ).1)
  have hC := analyticAt_id.smul (analyticAt_uhfCasidaBlocks hdim V hΦ).2.2
  have heq : (fun η ↦ uhfHessianAPlus hdim (ε η) (V.transform (Φ η)) η) =
      fun η ↦ fromBlocksCLM (Np * m) (uhfOrbitalGapMat hdim (ε η) +
        η • uhfCasidaMPlus hdim (V.transform (Φ η)),
        η • uhfCasidaN hdim (V.transform (Φ η)), η • uhfCasidaN hdim (V.transform (Φ η)),
        uhfOrbitalGapMat hdim (ε η) + η • uhfCasidaMPlus hdim (V.transform (Φ η))) :=
    funext fun η ↦ uhfHessianAPlus_def hdim (ε η) (V.transform (Φ η)) η
  rw [heq]
  exact ((fromBlocksCLM (Np * m)).analyticAt _).comp (hA.prod (hC.prod (hC.prod hA)))

private theorem uhfHessianAMinus_analyticAt {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (V : TwoElectronIntegrals Nb) {ε : ℝ → Fin Nb → ℝ} {Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ}
    (hε : AnalyticAt ℝ ε 0) (hΦ : AnalyticAt ℝ Φ 0) :
    AnalyticAt ℝ (fun η ↦ uhfHessianAMinus hdim (ε η) (V.transform (Φ η)) η) 0 := by
  have hA := (analyticAt_uhfOrbitalGapMat hdim hε).add
    (analyticAt_id.smul (analyticAt_uhfCasidaBlocks hdim V hΦ).2.1)
  have heq : (fun η ↦ uhfHessianAMinus hdim (ε η) (V.transform (Φ η)) η) =
      fun η ↦ fromBlocksCLM (Np * m) (uhfOrbitalGapMat hdim (ε η) +
        η • uhfCasidaMMinus hdim (V.transform (Φ η)), 0, 0,
        uhfOrbitalGapMat hdim (ε η) + η • uhfCasidaMMinus hdim (V.transform (Φ η))) :=
    funext fun η ↦ uhfHessianAMinus_def hdim (ε η) (V.transform (Φ η)) η
  rw [heq]
  exact ((fromBlocksCLM (Np * m)).analyticAt _).comp
    (hA.prod (analyticAt_const.prod (analyticAt_const.prod hA)))

/-- Simplified form of the `LR-UHF` pair-center first-order shift (`LR_Kahler_v2.tex` Eq.
`1211`): `\varepsilon_a^{(1)} - \varepsilon_i^{(1)} + (ai||ia)` equals the sum with `j \ne i`
in the exchange block. -/
theorem lrUHF_firstOrder_center_eq {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (V : TwoElectronIntegrals Nb) (i : Fin Np) (a : Fin m) :
    let i' := blockSumEquiv hdim (Sum.inl i); let a' := blockSumEquiv hdim (Sum.inr a)
    (∑ j ∈ occBelow Np Nb, (V.antisym a' a' j j + V a' a' j j)) -
      (∑ j ∈ occBelow Np Nb, (V.antisym i' i' j j + V i' i' j j)) +
      V.antisym a' i' i' a' =
    (∑ j ∈ (occBelow Np Nb).erase i', V.antisym a' a' j j) -
      (∑ j ∈ (occBelow Np Nb).erase i', V.antisym i' i' j j) +
      (∑ j ∈ occBelow Np Nb, V a' a' j j) -
      (∑ j ∈ occBelow Np Nb, V i' i' j j) := by
  intro i' a'
  have hi_mem : i' ∈ occBelow Np Nb := by
    rw [mem_occBelow]; exact i.2
  have h1 : (∑ j ∈ occBelow Np Nb, V.antisym a' a' j j) =
      V.antisym a' a' i' i' + ∑ j ∈ (occBelow Np Nb).erase i', V.antisym a' a' j j :=
    (Finset.add_sum_erase (occBelow Np Nb) (fun j ↦ V.antisym a' a' j j) hi_mem).symm
  have h2 : (∑ j ∈ occBelow Np Nb, V.antisym i' i' j j) =
      ∑ j ∈ (occBelow Np Nb).erase i', V.antisym i' i' j j := by
    have hs := (Finset.add_sum_erase (occBelow Np Nb) (fun j ↦ V.antisym i' i' j j) hi_mem).symm
    rwa [V.antisym_self_same, zero_add] at hs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2,
    V.antisym_diag_eq_neg_exchange a' i']
  ring

/-- **General `LR-UHF` Excitation Branches and Weakly-Interacting Expansion** (`LR_Kahler_v2.tex`
Section 4.2 lines 798–809 & Appendix A.3 lines 1080–1212): for any Hermitian `h` diagonalized by
`\Phi_0 \in O(N_b)` under Assumption `(H)`:
1. The UHF Riemannian Hessian at `(γ(η), γ(η))` in the conjugated Darboux basis of complex
   dimension `2 N_p m` equals `symplecticMatrix4n A_+(\eta) A_-(\eta)`.
2. For small `\eta \ge 0`, `symplecticMatrix4n A_+(\eta) A_-(\eta)` is positive definite and each
   zero-order gap `\varepsilon_a^0 - \varepsilon_i^0` splits into two symplectic branches
   `\omega_{ia,\pm}^{\mathrm{LR-UHF}}(\eta)` with `\mathcal{O}(\eta^2)` remainders and exact
   first derivatives `\varepsilon_a^{(1)} - \varepsilon_i^{(1)} + (ai||ia) \mp |(ai|ia)|`.
3. Whenever `(ai|ia) \ne 0` for all `(i, a)`, the `2 N_p m` branches strictly split
   `\omega_{ia,-}(\eta) < \omega_{ia,+}(\eta)` for all small `\eta > 0`. -/
theorem lrUHF_excitation_branches_general {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ₀ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    (hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    let hh := isHermitian_of_orthogonalToUnitary_diag hdiag
    let V' := V.transform Φ₀.1
    let ω₀ : Fin (Np * m) → ℝ := fun idx ↦
      let p := finProdFinEquiv.symm idx
      ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1))
    let σ := Tuple.sort ω₀
    ∃ C > 0, ∃ δ > 0, ∃ (γ : ℝ → GrassmannProjector Np Nb) (ε : ℝ → Fin Nb → ℝ)
      (Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ),
      AnalyticOnNhd ℝ (fun η ↦ (γ η).1) (Metric.ball 0 δ) ∧
      AnalyticOnNhd ℝ ε (Metric.ball 0 δ) ∧
      AnalyticOnNhd ℝ Φ (Metric.ball 0 δ) ∧
      ε 0 = ε₀ ∧ Φ 0 = Φ₀.1 ∧
      (γ 0).1 = (orthogonalToUnitary Φ₀).1 * (ghfAufbauProjector hdim).1 *
        star (orthogonalToUnitary Φ₀).1 ∧
      (∀ η ∈ Metric.ball 0 δ, ∃ hΦ : Φ η ∈ Matrix.orthogonalGroup (Fin Nb) ℝ,
        ∃ hγ : (γ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
            (ghfAufbauProjector hdim).1 * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1,
        let B : Fin (2 * (Np * m)) ⊕ Fin (2 * (Np * m)) →
            grassmannTangentSpace (γ η) × grassmannTangentSpace (γ η) :=
          fun idx ↦ tangentConjProd (orthogonalToUnitary ⟨Φ η, hΦ⟩) hγ
            (uhfBaseDarboux hdim idx)
        StrictMono (ε η) ∧
        matConj (γ η).1 = (γ η).1 ∧
        rhfFockMatrix h V η (γ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
          Matrix.diagonal (fun p ↦ (ε η p : ℂ)) * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 ∧
        commutator (rhfFockMatrix h V η (γ η).1) (γ η).1 = 0 ∧
        commutator (uhfFockAlpha h V η (γ η).1 (γ η).1) (γ η).1 = 0 ∧
        commutator (uhfFockBeta h V η (γ η).1 (γ η).1) (γ η).1 = 0 ∧
        (∀ p q, uhfMetric (γ η) (B p) (B q) = if p = q then 1 else 0) ∧
        Submodule.span ℝ (Set.range B) = ⊤ ∧
        Matrix.of (fun p q ↦ uhfMetric (γ η) (B p) (uhfHessian h hh V η (γ η) (γ η) (B q))) =
          symplecticMatrix4n (uhfHessianAPlus hdim (ε η) (V.transform (Φ η)) η)
            (uhfHessianAMinus hdim (ε η) (V.transform (Φ η)) η)) ∧
      (∀ η ∈ Set.Ico 0 δ,
        ∃ hPos : (symplecticMatrix4n
            (uhfHessianAPlus hdim (ε η) (V.transform (Φ η)) η)
            (uhfHessianAMinus hdim (ε η) (V.transform (Φ η)) η)).PosDef,
          ∀ p : Fin Np × Fin m,
            let i' := blockSumEquiv hdim (Sum.inl p.1)
            let a' := blockSumEquiv hdim (Sum.inr p.2)
            let k := σ.symm (finProdFinEquiv p)
            let c₁ := (∑ j ∈ occBelow Np Nb, (V'.antisym a' a' j j + V' a' a' j j)) -
              (∑ j ∈ occBelow Np Nb, (V'.antisym i' i' j j + V' i' i' j j)) +
              V'.antisym a' i' i' a'
            |hPos.symplecticEigenvalues ⟨2 * k.1, by omega⟩ -
              (ε₀ a' - ε₀ i' + η * (c₁ - |V' a' i' i' a'|))| ≤ C * η ^ 2 ∧
            |hPos.symplecticEigenvalues ⟨2 * k.1 + 1, by omega⟩ -
              (ε₀ a' - ε₀ i' + η * (c₁ + |V' a' i' i' a'|))| ≤ C * η ^ 2) ∧
      ((∀ p : Fin Np × Fin m,
          V' (blockSumEquiv hdim (Sum.inr p.2)) (blockSumEquiv hdim (Sum.inl p.1))
            (blockSumEquiv hdim (Sum.inl p.1)) (blockSumEquiv hdim (Sum.inr p.2)) ≠ 0) →
        ∃ δ'' > 0, δ'' ≤ δ ∧ ∀ η ∈ Set.Ioo 0 δ'',
          ∀ hPos : (symplecticMatrix4n
              (uhfHessianAPlus hdim (ε η) (V.transform (Φ η)) η)
              (uhfHessianAMinus hdim (ε η) (V.transform (Φ η)) η)).PosDef,
            ∀ p : Fin Np × Fin m,
              let k := σ.symm (finProdFinEquiv p)
              hPos.symplecticEigenvalues ⟨2 * k.1, by omega⟩ <
                hPos.symplecticEigenvalues ⟨2 * k.1 + 1, by omega⟩) := by
  intro hh V' ω₀ σ
  obtain ⟨δ₀, hδ₀, γ, ε, Φ, hγ_ana, hε_ana, hΦ_ana, hε0, hΦ0, hprops, hε_deriv⟩ :=
    rhf_ground_analytic_mo_frame hdim h V Φ₀ hH hdiag
  let n := Np * m
  let Ap_raw : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fun η ↦ uhfHessianAPlus hdim (ε η) (V.transform (Φ η)) η
  let Am_raw : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fun η ↦ uhfHessianAMinus hdim (ε η) (V.transform (Φ η)) η
  let P : Matrix (Fin n) (Fin n) ℝ := permMatrix σ
  let Qσ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks P 0 0 P
  have hPT_P : Pᵀ * P = 1 := permMatrix_transpose_mul σ
  have hP_PT : P * Pᵀ = 1 := mul_eq_one_comm.mp hPT_P
  have hQ_orth : Qσᵀ * Qσ = 1 := by
    simp [Qσ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hPT_P]
  let conjCLM : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →L[ℝ]
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Qσᵀ * M * Qσ
        map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun _ _ ↦ by simp }
  let Ap_rot : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun η ↦ conjCLM (Ap_raw η)
  let Am_rot : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun η ↦ conjCLM (Am_raw η)
  have hε0_ana : AnalyticAt ℝ ε 0 := hε_ana 0 (Metric.mem_ball_self hδ₀)
  have hΦ0_ana : AnalyticAt ℝ Φ 0 := hΦ_ana 0 (Metric.mem_ball_self hδ₀)
  have hAp_raw_ana : AnalyticAt ℝ Ap_raw 0 := uhfHessianAPlus_analyticAt hdim V hε0_ana hΦ0_ana
  have hAm_raw_ana : AnalyticAt ℝ Am_raw 0 := uhfHessianAMinus_analyticAt hdim V hε0_ana hΦ0_ana
  have hAp_rot_ana : AnalyticAt ℝ Ap_rot 0 := (conjCLM.analyticAt _).comp hAp_raw_ana
  have hAm_rot_ana : AnalyticAt ℝ Am_rot 0 := (conjCLM.analyticAt _).comp hAm_raw_ana
  let Bp_raw := deriv Ap_raw 0
  let Bm_raw := deriv Am_raw 0
  let Bp_rot := deriv Ap_rot 0
  let Bm_rot := deriv Am_rot 0
  have hBp_rot_eq : Bp_rot = Qσᵀ * Bp_raw * Qσ :=
    (conjCLM.hasFDerivAt.comp_hasDerivAt 0 hAp_raw_ana.differentiableAt.hasDerivAt).deriv
  have hBm_rot_eq : Bm_rot = Qσᵀ * Bm_raw * Qσ :=
    (conjCLM.hasFDerivAt.comp_hasDerivAt 0 hAm_raw_ana.differentiableAt.hasDerivAt).deriv
  let trCLM : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →L[ℝ]
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
        map_smul' := Matrix.transpose_smul }
  have hsymm_deriv : ∀ (f : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      AnalyticAt ℝ f 0 → (∀ η, (f η)ᵀ = f η) → (deriv f 0)ᵀ = deriv f 0 :=
    fun f hf hs ↦ by
      have h1 := (trCLM.hasFDerivAt.comp_hasDerivAt 0 hf.differentiableAt.hasDerivAt).deriv
      have h2 : deriv (fun η ↦ (f η)ᵀ) 0 = deriv f 0 := congrArg (deriv · 0) (funext hs)
      exact h1.symm.trans h2
  have hAp_rot_symm : ∀ η, (Ap_rot η)ᵀ = Ap_rot η := fun η ↦ by
    dsimp only [Ap_rot, Ap_raw, conjCLM]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      uhfHessianAPlus_transpose, Matrix.mul_assoc]
  have hAm_rot_symm : ∀ η, (Am_rot η)ᵀ = Am_rot η := fun η ↦ by
    dsimp only [Am_rot, Am_raw, conjCLM]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      uhfHessianAMinus_transpose, Matrix.mul_assoc]
  have hBp_symm : Bp_rotᵀ = Bp_rot := hsymm_deriv Ap_rot hAp_rot_ana hAp_rot_symm
  have hBm_symm : Bm_rotᵀ = Bm_rot := hsymm_deriv Am_rot hAm_rot_ana hAm_rot_symm
  have hω₀_pos : ∀ idx : Fin n, 0 < ω₀ idx := fun idx ↦ by
    dsimp only [ω₀]; let p := finProdFinEquiv.symm idx
    exact hH.single_gap_pos (by change p.1.1 < Np; exact p.1.2)
      (by change Np ≤ Np + p.2.1; omega)
  have hω₀_inj : Function.Injective ω₀ := fun idx₁ idx₂ heq ↦ by
    dsimp only [ω₀] at heq; let p₁ := finProdFinEquiv.symm idx₁; let p₂ := finProdFinEquiv.symm idx₂
    have hgap := hH.single_gap_injective (Nat.le_of_add_right_le hdim.le)
      (by change p₁.1.1 < Np; exact p₁.1.2) (by change Np ≤ Np + p₁.2.1; omega)
      (by change p₂.1.1 < Np; exact p₂.1.2) (by change Np ≤ Np + p₂.2.1; omega) heq
    exact finProdFinEquiv.symm.injective (Prod.ext
      (Sum.inl.inj ((blockSumEquiv hdim).injective hgap.1))
      (Sum.inr.inj ((blockSumEquiv hdim).injective hgap.2)))
  have hω_pos' : ∀ k, 0 < (ω₀ ∘ σ) k := fun k ↦ hω₀_pos (σ k)
  have hω_mono' : StrictMono (ω₀ ∘ σ) :=
    (Tuple.monotone_sort ω₀).strictMono_of_injective (hω₀_inj.comp σ.injective)
  have hGap0 : uhfOrbitalGapMat hdim ε₀ = Matrix.diagonal ω₀ := uhfOrbitalGapMat_def hdim ε₀
  have hP_diag : Pᵀ * Matrix.diagonal ω₀ * P = Matrix.diagonal (ω₀ ∘ σ) := by
    ext i j
    rw [permMatrix_conj]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne ω₀ (fun h ↦ hij (σ.injective h)),
        Matrix.diagonal_apply_ne (ω₀ ∘ σ) hij]
  have hAp_rot0 : Ap_rot 0 = symplecticOmega0 (ω₀ ∘ σ) := by
    have h0 : Ap_raw 0 = Matrix.fromBlocks (Matrix.diagonal ω₀) 0 0 (Matrix.diagonal ω₀) := by
      simp [Ap_raw, uhfHessianAPlus_def, hε0, hGap0]
    change Qσᵀ * Ap_raw 0 * Qσ = _
    rw [h0, symplecticOmega0_def]
    dsimp only [Qσ]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hP_diag]
  have hAm_rot0 : Am_rot 0 = symplecticOmega0 (ω₀ ∘ σ) := by
    have h0 : Am_raw 0 = Matrix.fromBlocks (Matrix.diagonal ω₀) 0 0 (Matrix.diagonal ω₀) := by
      simp [Am_raw, uhfHessianAMinus_def, hε0, hGap0]
    change Qσᵀ * Am_raw 0 * Qσ = _
    rw [h0, symplecticOmega0_def]
    dsimp only [Qσ]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hP_diag]
  obtain ⟨Kp, hKp, δp, hδp, hp_est⟩ := analyticAt_right_taylor_order_two hAp_rot_ana
  obtain ⟨Km, hKm, δm, hδm, hm_est⟩ := analyticAt_right_taylor_order_two hAm_rot_ana
  let K_t := max Kp Km
  let δ_t := min δ₀ (min δp δm)
  have hKt : 0 < K_t := lt_of_lt_of_le hKp (le_max_left _ _)
  have hδt : 0 < δ_t := lt_min hδ₀ (lt_min hδp hδm)
  have hp_t : ∀ η ∈ Set.Ico 0 δ_t, ‖Ap_rot η - (symplecticOmega0 (ω₀ ∘ σ) + η • Bp_rot)‖ ≤
      K_t * η ^ 2 := fun η hη ↦ by
    rw [← hAp_rot0]
    exact (hp_est η ⟨hη.1, lt_of_lt_of_le hη.2 ((min_le_right _ _).trans (min_le_left _ _))⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg η))
  have hm_t : ∀ η ∈ Set.Ico 0 δ_t, ‖Am_rot η - (symplecticOmega0 (ω₀ ∘ σ) + η • Bm_rot)‖ ≤
      K_t * η ^ 2 := fun η hη ↦ by
    rw [← hAm_rot0]
    exact (hm_est η ⟨hη.1, lt_of_lt_of_le hη.2 ((min_le_right _ _).trans (min_le_right _ _))⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg η))
  let P₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Matrix.reindex (sum2Equiv n) (sum2Equiv n) Qσ
  let S : Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (2 * n) ⊕ Fin (2 * n)) ℝ :=
    Matrix.fromBlocks P₂ 0 0 P₂
  have hP₂T_P₂ : P₂ᵀ * P₂ = 1 := by
    dsimp only [P₂]
    rw [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hQ_orth]
    ext a b
    by_cases hab : a = b <;> simp [hab, Matrix.one_apply, (sum2Equiv n).symm.injective.eq_iff]
  have hP₂_P₂T : P₂ * P₂ᵀ = 1 := mul_eq_one_comm.mp hP₂T_P₂
  have hS_symp : S ∈ Matrix.symplecticGroup (Fin (2 * n)) ℝ := by
    rw [SymplecticGroup.fromBlocks_mem_iff]; exact ⟨by simp, by simp, by simp [hP₂T_P₂]⟩
  have hS_congr : ∀ η, Sᵀ * symplecticMatrix4n (Ap_raw η) (Am_raw η) * S =
      symplecticMatrix4n (Ap_rot η) (Am_rot η) := fun η ↦ by
    simp only [S, symplecticMatrix4n_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1 <;>
    · simp only [P₂, Ap_rot, Am_rot, conjCLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.reindex_apply, Matrix.transpose_submatrix,
        Matrix.submatrix_mul_equiv]
  have hraw_pos : ∀ η, (symplecticMatrix4n (Ap_rot η) (Am_rot η)).PosDef →
      ∃ hPos : (symplecticMatrix4n (Ap_raw η) (Am_raw η)).PosDef,
        ∀ hRot : (symplecticMatrix4n (Ap_rot η) (Am_rot η)).PosDef,
          hRot.symplecticEigenvalues = hPos.symplecticEigenvalues := fun η hRot ↦ by
    have hS_ST : S * Sᵀ = 1 := by
      simp [S, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hP₂_P₂T]
    have hMeq : symplecticMatrix4n (Ap_raw η) (Am_raw η) =
        (Sᵀ)ᴴ * symplecticMatrix4n (Ap_rot η) (Am_rot η) * Sᵀ := by
      rw [← hS_congr, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      calc symplecticMatrix4n (Ap_raw η) (Am_raw η)
          = (S * Sᵀ) * symplecticMatrix4n (Ap_raw η) (Am_raw η) * (S * Sᵀ) := by
            rw [hS_ST, Matrix.one_mul, Matrix.mul_one]
        _ = S * (Sᵀ * symplecticMatrix4n (Ap_raw η) (Am_raw η) * S) * Sᵀ := by
            simp only [Matrix.mul_assoc]
    have hPos : (symplecticMatrix4n (Ap_raw η) (Am_raw η)).PosDef := by
      rw [hMeq]
      exact hRot.mul_mul_conjTranspose_same fun x y hxy ↦ by
        have h1 := congrArg (Matrix.vecMul · Sᵀ) hxy
        rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
          hS_ST, Matrix.vecMul_one, Matrix.vecMul_one] at h1
        exact h1
    refine ⟨hPos, fun hRot' ↦ ?_⟩
    have hRotS : (Sᵀ * symplecticMatrix4n (Ap_raw η) (Am_raw η) * S).PosDef :=
      (hS_congr η).symm ▸ hRot'
    have h1 := Matrix.PosDef.symplecticEigenvalues_congr (hS_congr η).symm hRot' hRotS
    have h2 := Matrix.PosDef.symplecticEigenvalues_transpose_mul_mul hPos hS_symp hRotS
    exact h1.trans h2
  have hblk_rot : ∀ k : Fin n, pairPerturbationBlock Bp_rot Bm_rot k =
      pairPerturbationBlock Bp_raw Bm_raw (σ k) := fun k ↦ by
    ext a b
    have hQeq : ∀ M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        (Qσᵀ * M * Qσ) (pairIndex k a) (pairIndex k b) =
          M (pairIndex (σ k) a) (pairIndex (σ k) b) := fun M ↦ by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
      dsimp only [Qσ]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      have h0or1 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
      rcases h0or1 a with rfl | rfl <;> rcases h0or1 b with rfl | rfl
      · simp only [pairIndex_zero, Matrix.fromBlocks_apply₁₁]; exact permMatrix_conj σ _ k k
      · simp only [pairIndex_zero, pairIndex_one, Matrix.fromBlocks_apply₁₂]
        exact permMatrix_conj σ _ k k
      · simp only [pairIndex_zero, pairIndex_one, Matrix.fromBlocks_apply₂₁]
        exact permMatrix_conj σ _ k k
      · simp only [pairIndex_one, Matrix.fromBlocks_apply₂₂]; exact permMatrix_conj σ _ k k
    simp only [pairPerturbationBlock_apply, hBp_rot_eq, hBm_rot_eq, hQeq]
  let entryCLM (q r : Fin n ⊕ Fin n) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M q r, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hblk_val : ∀ p : Fin Np × Fin m,
      let i' := blockSumEquiv hdim (Sum.inl p.1); let a' := blockSumEquiv hdim (Sum.inr p.2)
      let c₁ := (∑ j ∈ occBelow Np Nb, (V'.antisym a' a' j j + V' a' a' j j)) -
        (∑ j ∈ occBelow Np Nb, (V'.antisym i' i' j j + V' i' i' j j)) + V'.antisym a' i' i' a'
      pairPerturbationEigMinus Bp_rot Bm_rot (σ.symm (finProdFinEquiv p)) =
        c₁ - |V' a' i' i' a'| ∧
      pairPerturbationEigPlus Bp_rot Bm_rot (σ.symm (finProdFinEquiv p)) =
        c₁ + |V' a' i' i' a'| := fun p ↦ by
    intro i' a' c₁
    let idx := finProdFinEquiv p
    let k := σ.symm idx
    have hσk : σ k = idx := σ.apply_symm_apply idx
    have hp' : finProdFinEquiv.symm idx = p := finProdFinEquiv.symm_apply_apply p
    have hV : ∀ x y z w, AnalyticAt ℝ (fun η ↦ V.transform (Φ η) x y z w) 0 :=
      analyticAt_V_transform V hΦ0_ana
    have hdAp : ∀ q r, HasDerivAt (fun η ↦ Ap_raw η q r) (Bp_raw q r) 0 := fun q r ↦
      (entryCLM q r).hasFDerivAt.comp_hasDerivAt 0 hAp_raw_ana.differentiableAt.hasDerivAt
    have hdAm : ∀ q r, HasDerivAt (fun η ↦ Am_raw η q r) (Bm_raw q r) 0 := fun q r ↦
      (entryCLM q r).hasFDerivAt.comp_hasDerivAt 0 hAm_raw_ana.differentiableAt.hasDerivAt
    have hdε_diff : HasDerivAt (fun η ↦ ε η a' - ε η i')
        ((∑ j ∈ occBelow Np Nb, (V'.antisym a' a' j j + V' a' a' j j)) -
          (∑ j ∈ occBelow Np Nb, (V'.antisym i' i' j j + V' i' i' j j))) 0 :=
      (hε_deriv a').fun_sub (hε_deriv i')
    have hdMp : HasDerivAt (fun η ↦ η * ((V.transform (Φ η)).antisym a' i' i' a' +
          (V.transform (Φ η)).antisym a' i' a' i')) (V'.antisym a' i' i' a') 0 := by
      have hana : AnalyticAt ℝ (fun η ↦ (V.transform (Φ η)).antisym a' i' i' a' +
          (V.transform (Φ η)).antisym a' i' a' i') 0 := by
        simp only [TwoElectronIntegrals.antisym_apply]
        exact ((hV a' i' i' a').sub (hV a' a' i' i')).add
          ((hV a' i' a' i').sub (hV a' i' a' i'))
      simpa [hΦ0, V', TwoElectronIntegrals.antisym_apply] using
        (hasDerivAt_id (0 : ℝ)).fun_mul hana.differentiableAt.hasDerivAt
    have hdMm : HasDerivAt (fun η ↦ η * ((V.transform (Φ η)).antisym a' i' i' a' -
          (V.transform (Φ η)).antisym a' i' a' i')) (V'.antisym a' i' i' a') 0 := by
      have hana : AnalyticAt ℝ (fun η ↦ (V.transform (Φ η)).antisym a' i' i' a' -
          (V.transform (Φ η)).antisym a' i' a' i') 0 := by
        simp only [TwoElectronIntegrals.antisym_apply]
        exact ((hV a' i' i' a').sub (hV a' a' i' i')).sub
          ((hV a' i' a' i').sub (hV a' i' a' i'))
      simpa [hΦ0, V', TwoElectronIntegrals.antisym_apply] using
        (hasDerivAt_id (0 : ℝ)).fun_mul hana.differentiableAt.hasDerivAt
    have hdN : HasDerivAt (fun η ↦ η * (2 * V.transform (Φ η) a' i' i' a'))
        (2 * V' a' i' i' a') 0 := by
      have hm := (hasDerivAt_id (0 : ℝ)).fun_mul ((analyticAt_const (v := (2 : ℝ))).mul
        (hV a' i' i' a')).differentiableAt.hasDerivAt
      simpa [hΦ0, V'] using hm
    have hp1 : idx.divNat = p.1 := congrArg Prod.fst hp'
    have hp2 : idx.modNat = p.2 := congrArg Prod.snd hp'
    have hBp_diag : ∀ q : Fin n ⊕ Fin n, q = Sum.inl idx ∨ q = Sum.inr idx →
        Bp_raw q q = c₁ := fun q hq ↦ by
      have h2 : HasDerivAt (fun η ↦ Ap_raw η q q) c₁ 0 := by
        have heq : (fun η ↦ Ap_raw η q q) = fun η ↦
            (ε η a' - ε η i') + η * ((V.transform (Φ η)).antisym a' i' i' a' +
              (V.transform (Φ η)).antisym a' i' a' i') := by
          ext η
          rcases hq with rfl | rfl <;>
            simp [Ap_raw, uhfHessianAPlus_def, uhfOrbitalGapMat_def, uhfCasidaMPlus_def, hp',
              hp1, hp2, a', i']
        rw [heq]; exact hdε_diff.fun_add hdMp
      exact (hdAp q q).unique h2
    have hBm_diag : ∀ q : Fin n ⊕ Fin n, q = Sum.inl idx ∨ q = Sum.inr idx →
        Bm_raw q q = c₁ := fun q hq ↦ by
      have h2 : HasDerivAt (fun η ↦ Am_raw η q q) c₁ 0 := by
        have heq : (fun η ↦ Am_raw η q q) = fun η ↦
            (ε η a' - ε η i') + η * ((V.transform (Φ η)).antisym a' i' i' a' -
              (V.transform (Φ η)).antisym a' i' a' i') := by
          ext η
          rcases hq with rfl | rfl <;>
            simp [Am_raw, uhfHessianAMinus_def, uhfOrbitalGapMat_def, uhfCasidaMMinus_def, hp',
              hp1, hp2, a', i']
        rw [heq]; exact hdε_diff.fun_add hdMm
      exact (hdAm q q).unique h2
    have hBp11 := hBp_diag (Sum.inl idx) (Or.inl rfl)
    have hBp22 := hBp_diag (Sum.inr idx) (Or.inr rfl)
    have hBm11 := hBm_diag (Sum.inl idx) (Or.inl rfl)
    have hBm22 := hBm_diag (Sum.inr idx) (Or.inr rfl)
    have hBp12 : Bp_raw (Sum.inl idx) (Sum.inr idx) = 2 * V' a' i' i' a' := by
      have h2 : HasDerivAt (fun η ↦ Ap_raw η (Sum.inl idx) (Sum.inr idx))
          (2 * V' a' i' i' a') 0 := by
        have heq : (fun η ↦ Ap_raw η (Sum.inl idx) (Sum.inr idx)) = fun η ↦
            η * (2 * V.transform (Φ η) a' i' i' a') := by
          ext η; simp [Ap_raw, uhfHessianAPlus_def, uhfCasidaN_def, hp', a', i']
        rw [heq]; exact hdN
      exact (hdAp _ _).unique h2
    have hBm12 : Bm_raw (Sum.inl idx) (Sum.inr idx) = 0 := by
      have h1 := hdAm (Sum.inl idx) (Sum.inr idx)
      have heq : (fun η ↦ Am_raw η (Sum.inl idx) (Sum.inr idx)) = fun _ ↦ 0 := by
        ext η; simp [Am_raw, uhfHessianAMinus_def]
      rw [heq] at h1; exact h1.unique (hasDerivAt_const 0 0)
    have h00 : pairPerturbationBlock Bp_rot Bm_rot k 0 0 = c₁ := by
      rw [hblk_rot k, hσk, pairPerturbationBlock_apply, pairIndex_zero, hBp11, hBm11]; ring
    have h11 : pairPerturbationBlock Bp_rot Bm_rot k 1 1 = c₁ := by
      rw [hblk_rot k, hσk, pairPerturbationBlock_apply, pairIndex_one, hBp22, hBm22]; ring
    have h01 : pairPerturbationBlock Bp_rot Bm_rot k 0 1 = V' a' i' i' a' := by
      rw [hblk_rot k, hσk, pairPerturbationBlock_apply, pairIndex_zero, pairIndex_one, hBp12, hBm12]
      ring
    rw [pairPerturbationEigMinus_def, pairPerturbationEigPlus_def, h00, h11, h01]
    have hsq : Real.sqrt ((c₁ - c₁) ^ 2 + 4 * V' a' i' i' a' ^ 2) = 2 * |V' a' i' i' a'| := by
      rw [sub_self, zero_pow two_ne_zero, zero_add,
        show 4 * V' a' i' i' a' ^ 2 = (2 * V' a' i' i' a') ^ 2 by ring, Real.sqrt_sq_eq_abs,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    rw [hsq]; constructor <;> ring
  obtain ⟨C, hC_pos, δ', hδ', hδ'_le, hpert⟩ :=
    symplecticEigenvalues_degenerate_perturbation hω_pos' hω_mono' Ap_rot Am_rot Bp_rot Bm_rot
      hBp_symm hBm_symm hKt hδt (fun η _ ↦ hAp_rot_symm η) (fun η _ ↦ hAm_rot_symm η) hp_t hm_t
  have hsub : Metric.ball (0 : ℝ) δ' ⊆ Metric.ball 0 δ₀ :=
    Metric.ball_subset_ball (hδ'_le.trans (min_le_left _ _))
  have hstar0 : (orthogonalToUnitary Φ₀).1 = Φ₀.1.map Complex.ofReal ∧
      star (orthogonalToUnitary Φ₀).1 = Φ₀.1ᵀ.map Complex.ofReal := by
    refine ⟨coe_orthogonalToUnitary Φ₀, ?_⟩
    ext r s; simp [coe_orthogonalToUnitary, Matrix.star_apply, Complex.conj_ofReal]
  have hγ0 : (γ 0).1 = (orthogonalToUnitary Φ₀).1 * (ghfAufbauProjector hdim).1 *
      star (orthogonalToUnitary Φ₀).1 := by
    rw [hstar0.2, hstar0.1, coe_ghfAufbauProjector, ← hΦ0]
    exact (hprops 0 (Metric.mem_ball_self hδ₀)).2.2.2.1
  refine ⟨C, hC_pos, δ', hδ', γ, ε, Φ, hγ_ana.mono hsub, hε_ana.mono hsub, hΦ_ana.mono hsub,
    hε0, hΦ0, hγ0, fun η hη ↦ ?_, fun η hη ↦ ?_, fun hnz ↦ ?_⟩
  · obtain ⟨hPo, hε_mono, hγ_real, hγeq, hFock, hCommRHF, hCommA, hCommB⟩ := hprops η (hsub hη)
    have hΦ_mem : Φ η ∈ Matrix.orthogonalGroup (Fin Nb) ℝ :=
      (Matrix.mem_orthogonalGroup_iff (Fin Nb) ℝ).mpr hPo
    let Φg : Matrix.orthogonalGroup (Fin Nb) ℝ := ⟨Φ η, hΦ_mem⟩
    have hstar : (orthogonalToUnitary Φg).1 = (Φ η).map Complex.ofReal ∧
        star (orthogonalToUnitary Φg).1 = (Φ η)ᵀ.map Complex.ofReal := by
      refine ⟨coe_orthogonalToUnitary Φg, ?_⟩
      ext r s; simp [Φg, coe_orthogonalToUnitary, Matrix.star_apply, Complex.conj_ofReal]
    have hγ' : (γ η).1 = (orthogonalToUnitary Φg).1 * (ghfAufbauProjector hdim).1 *
        star (orthogonalToUnitary Φg).1 := by
      rw [hstar.2, hstar.1, coe_ghfAufbauProjector]; exact hγeq
    have hFock' : rhfFockMatrix h V η (γ η).1 = (orthogonalToUnitary Φg).1 *
        Matrix.diagonal (fun q ↦ (ε η q : ℂ)) * star (orthogonalToUnitary Φg).1 := by
      rw [hstar.2, hstar.1]; exact hFock
    let e := tangentConjProd (orthogonalToUnitary Φg) hγ'
    refine ⟨hΦ_mem, hγ', hε_mono, hγ_real, hFock', hCommRHF, hCommA, hCommB, fun p q ↦ ?_, ?_,
      uhfMetric_uhfHessian_eq_symplecticMatrix4n hdim h hh V η Φg (ε η) (γ η) hγ' hFock'⟩
    · rw [uhfMetric_tangentConjProd, uhfMetric_uhfBaseDarboux]
    · have hrng : Set.range (fun idx ↦ e (uhfBaseDarboux hdim idx)) =
          (e : _ →ₗ[ℝ] _) '' Set.range (uhfBaseDarboux hdim) := by
        ext y; simp only [Set.mem_image, Set.mem_range]
        exact ⟨fun ⟨idx, h⟩ ↦ ⟨_, ⟨idx, rfl⟩, h⟩, fun ⟨_, ⟨idx, rfl⟩, h⟩ ↦ ⟨idx, h⟩⟩
      rw [hrng, ← Submodule.map_span, span_uhfBaseDarboux, Submodule.map_top, LinearEquiv.range]
  · obtain ⟨hRot, hRot_est⟩ := hpert η hη
    obtain ⟨hRaw, heig_eq⟩ := hraw_pos η hRot
    refine ⟨hRaw, fun p ↦ ?_⟩
    obtain ⟨hm, hp⟩ := hRot_est (σ.symm (finProdFinEquiv p))
    obtain ⟨hbm, hbp⟩ := hblk_val p
    have hωk : (ω₀ ∘ σ) (σ.symm (finProdFinEquiv p)) =
        ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1)) := by
      dsimp only [ω₀]
      rw [Function.comp_apply, σ.apply_symm_apply, finProdFinEquiv.symm_apply_apply]
    rw [heig_eq hRot, hbm, hωk] at hm
    rw [heig_eq hRot, hbp, hωk] at hp
    exact ⟨hm, hp⟩
  · have hdist : ∀ k : Fin n,
        pairPerturbationEigMinus Bp_rot Bm_rot k ≠ pairPerturbationEigPlus Bp_rot Bm_rot k := by
      intro k
      obtain ⟨p, hp⟩ := finProdFinEquiv.surjective (σ k)
      have hk : k = σ.symm (finProdFinEquiv p) := by rw [hp, σ.symm_apply_apply]
      rw [hk, (hblk_val p).1, (hblk_val p).2]
      have hne := hnz p
      intro heq
      have h0 : |V' (blockSumEquiv hdim (Sum.inr p.2)) (blockSumEquiv hdim (Sum.inl p.1))
          (blockSumEquiv hdim (Sum.inl p.1)) (blockSumEquiv hdim (Sum.inr p.2))| = 0 := by linarith
      exact hne (abs_eq_zero.mp h0)
    obtain ⟨δ'', hδ'', _, hsplit⟩ :=
      symplecticEigenvalues_degenerate_split hω_pos' hω_mono' Ap_rot Am_rot Bp_rot Bm_rot
        hBp_symm hBm_symm hKt hδt (fun η _ ↦ hAp_rot_symm η) (fun η _ ↦ hAm_rot_symm η) hp_t hm_t
        hdist
    refine ⟨min δ' δ'', lt_min hδ' hδ'', min_le_left _ _, fun η hη hPos p ↦ ?_⟩
    obtain ⟨hRot, hRot_split⟩ := hsplit η ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_right _ _)⟩
    obtain ⟨hRaw, heig_eq⟩ := hraw_pos η hRot
    have heq : hPos.symplecticEigenvalues = hRot.symplecticEigenvalues :=
      (Matrix.PosDef.symplecticEigenvalues_congr rfl hPos hRaw).trans (heig_eq hRot).symm
    rw [heq]
    exact hRot_split (σ.symm (finProdFinEquiv p))

end LRUHFPerturbation

end Papers.arxiv_2506_16420

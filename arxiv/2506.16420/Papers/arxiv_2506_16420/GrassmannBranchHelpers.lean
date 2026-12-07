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
public import Papers.arxiv_2506_16420.CasidaResponseGHF
public import Papers.arxiv_2506_16420.FockSpinSector
public import Papers.arxiv_2506_16420.GrassmannChart
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.Inverse

/-!
# Real-Analytic Grassmann Critical Branches and Envelope Derivatives

Shared Grassmannian critical-point branch construction (`analyticAt_grassmann_branch`) around
diagonal subset projectors `subsetProjector S` for real-linear Hermiticity- and
reality-preserving perturbations `h_0 + \eta G(\gamma)` via the analytic implicit function
theorem on `GrassmannProjector r Nb`, together with the first-order Hellmann–Feynman /
envelope derivative lemma `hasDerivAt_re_trace_diag_mul_grassmann_zero`
(`arXiv:2506.16420v2`, Section 4.2 lines 749–810 and Appendix A.2 lines 1055–1079) under
standard Lean axioms.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.2
  (lines 749–810) and Appendix A.2 (lines 1055–1079).

## Formalization Notes

None.
-/

public section
open Complex Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Papers.arxiv_2506_16420

/-- Rank-`r` diagonal Grassmann projector onto the spatial orbitals in `S`. -/
def subsetProjector {r Nb : ℕ} (S : { s : Finset (Fin Nb) // s.card = r }) :
    GrassmannProjector r Nb :=
  ⟨Matrix.diagonal (fun p ↦ if p ∈ S.1 then (1 : ℂ) else 0), by
    refine ⟨?_, ?_, ?_⟩
    · ext p q; by_cases hpq : p = q
      · subst hpq; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte,
          RCLike.star_def]; split_ifs <;> simp
      · simp [Matrix.conjTranspose_apply, hpq, Ne.symm hpq]
    · rw [Matrix.diagonal_mul_diagonal]; congr 1; ext p; split_ifs <;> simp
    · simp [Matrix.trace_diagonal, S.2]⟩

theorem subsetProjector_def {r Nb : ℕ} (S : { s : Finset (Fin Nb) // s.card = r }) :
    (subsetProjector S).1 = Matrix.diagonal (fun p ↦ if p ∈ S.1 then (1 : ℂ) else 0) := by rfl

@[simp, grind =]
theorem coe_subsetProjector {r Nb : ℕ} (S : { s : Finset (Fin Nb) // s.card = r }) :
    (subsetProjector S).1 = Matrix.diagonal (fun p ↦ if p ∈ S.1 then (1 : ℂ) else 0) := by rfl

theorem subsetProjector_occBelow {r m Nb : ℕ} (hdim : r + m = Nb) :
    subsetProjector ⟨occBelow r Nb, card_occBelow (by omega)⟩ = ghfAufbauProjector hdim := by
  ext1; rw [coe_subsetProjector, coe_ghfAufbauProjector]
  ext p q
  obtain ⟨sp, rfl⟩ := (blockSumEquiv hdim).surjective p
  obtain ⟨sq, rfl⟩ := (blockSumEquiv hdim).surjective q
  simp only [Matrix.diagonal_apply, blockProj_def, blockMatrix_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, (blockSumEquiv hdim).injective.eq_iff]
  rcases sp with i | a <;> rcases sq with j | b
  · have hi : (blockSumEquiv hdim (Sum.inl i)).1 < r := by
      change i.1 < r; exact i.2
    by_cases hij : i = j
    · subst hij; simp [mem_occBelow, hi]
    · simp [hij]
  · simp
  · simp
  · have ha : ¬(blockSumEquiv hdim (Sum.inr a)).1 < r := by
      change ¬(r + a.1 < r); omega
    by_cases hab : a = b
    · subst hab; simp [mem_occBelow, ha]
    · simp [hab]

private def permEquivS {r m Nb : ℕ} (hdim : r + m = Nb)
    (S : { s : Finset (Fin Nb) // s.card = r }) : Fin Nb ≃ Fin Nb :=
  let hcard1 : Fintype.card { p : Fin Nb // p ∈ S.1 } = r := by
    rw [Fintype.card_coe]; exact S.2
  let hcard0 : Fintype.card { p : Fin Nb // ¬ p ∈ S.1 } = m := by
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun p ↦ p ∈ S.1)
    rw [Finset.card_univ, Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter,
      S.2] at hadd
    rw [Fintype.card_subtype]; omega
  let e1 : Fin r ≃ { p : Fin Nb // p ∈ S.1 } := (Fintype.equivFinOfCardEq hcard1).symm
  let e2 : Fin m ≃ { p : Fin Nb // ¬ p ∈ S.1 } := (Fintype.equivFinOfCardEq hcard0).symm
  (blockSumEquiv hdim).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl _))

private def permUnitaryS {r m Nb : ℕ} (hdim : r + m = Nb)
    (S : { s : Finset (Fin Nb) // s.card = r }) : Matrix.unitaryGroup (Fin Nb) ℂ :=
  let τ := permEquivS hdim S
  ⟨Matrix.of (fun i j ↦ if τ j = i then (1 : ℂ) else 0), by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, RCLike.star_def,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (τ.symm j)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : τ (τ.symm j) ≠ i := by rw [τ.apply_symm_apply]; exact Ne.symm hij
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), zero_mul]
    · intro k _ hk
      have hne : τ k ≠ j := fun h ↦ hk (τ.symm_apply_eq.mpr h.symm).symm
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))⟩

private theorem diagProjector_permUnitaryS {r m Nb : ℕ} (hdim : r + m = Nb)
    (S : { s : Finset (Fin Nb) // s.card = r }) :
    diagProjector hdim (permUnitaryS hdim S) = subsetProjector S := by
  ext1; rw [coe_diagProjector, coe_subsetProjector]
  have hstar_mul : ∀ f : Fin Nb → ℂ,
      (permUnitaryS hdim S).1 * Matrix.diagonal f * star (permUnitaryS hdim S).1 =
        Matrix.diagonal (fun i ↦ f ((permEquivS hdim S).symm i)) := fun f ↦ by
    ext i j
    simp only [permUnitaryS, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      Matrix.of_apply, RCLike.star_def]
    rw [Finset.sum_eq_single ((permEquivS hdim S).symm i)]
    · rw [Finset.sum_eq_single ((permEquivS hdim S).symm i)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro k _ hk; simp [hk]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro x _ hx
      have hne : (permEquivS hdim S) x ≠ i := fun h ↦
        hx ((permEquivS hdim S).symm_apply_eq.mpr h.symm).symm
      rw [Finset.sum_eq_zero fun y _ ↦ ?_, zero_mul]
      by_cases hyx : y = x
      · subst hyx; simp [hne]
      · simp [hyx]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hbp : blockProj r m hdim = Matrix.diagonal (fun k ↦
      if ((blockSumEquiv hdim).symm k).isLeft then (1 : ℂ) else 0) := by
    ext p q
    obtain ⟨sp, rfl⟩ := (blockSumEquiv hdim).surjective p
    obtain ⟨sq, rfl⟩ := (blockSumEquiv hdim).surjective q
    simp only [blockProj_def, blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.diagonal_apply, (blockSumEquiv hdim).injective.eq_iff]
    rcases sp with i | a <;> rcases sq with j | b
    · by_cases hij : i = j <;> simp [hij]
    · simp
    · simp
    · by_cases hab : a = b <;> simp [hab]
  rw [hbp, hstar_mul]
  congr 1; ext i
  have hiff : ((blockSumEquiv hdim).symm ((permEquivS hdim S).symm i)).isLeft = true ↔
      i ∈ S.1 := by
    by_cases hi : i ∈ S.1
    · have hc : (Equiv.sumCompl (fun p ↦ p ∈ S.1)).symm i = Sum.inl ⟨i, hi⟩ :=
        (Equiv.sumCompl _).symm_apply_eq.mpr rfl
      simp [permEquivS, hc, hi]
    · have hc : (Equiv.sumCompl (fun p ↦ p ∈ S.1)).symm i = Sum.inr ⟨i, hi⟩ :=
        (Equiv.sumCompl _).symm_apply_eq.mpr rfl
      simp [permEquivS, hc, hi]
  by_cases hi : i ∈ S.1 <;> simp [hiff, hi]

private theorem star_permUnitaryS_mul_diagonal {r m Nb : ℕ} (hdim : r + m = Nb)
    (S : { s : Finset (Fin Nb) // s.card = r }) (ε₀ : Fin Nb → ℝ) :
    (permUnitaryS hdim S).1ᴴ * Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) * (permUnitaryS hdim S).1 =
      Matrix.diagonal (fun k ↦ (ε₀ (permEquivS hdim S k) : ℂ)) := by
  ext i j
  simp only [permUnitaryS, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, RCLike.star_def]
  rw [Finset.sum_eq_single (permEquivS hdim S i)]
  · rw [Finset.sum_eq_single (permEquivS hdim S i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : permEquivS hdim S j ≠ permEquivS hdim S i := by
          intro h; exact hij ((permEquivS hdim S).injective h).symm
        simp [hij, hne]
    · intro k _ hk; simp [hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro x _ hx
    rw [Finset.sum_eq_zero fun y _ ↦ ?_, zero_mul]
    by_cases hyx : y = x
    · subst hyx; simp [Ne.symm hx]
    · simp [hyx]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private def entryMatCLM (r m : ℕ) (i : Fin r) (j : Fin m) :
    Matrix (Fin r) (Fin m) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def matOfCLM (r m : ℕ) : (Fin r → Fin m → ℂ) →L[ℝ] Matrix (Fin r) (Fin m) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem analyticAt_cmat_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r m : ℕ} {M : E → Matrix (Fin r) (Fin m) ℂ} {x₀ : E} :
    AnalyticAt ℝ M x₀ ↔ ∀ i j, AnalyticAt ℝ (fun x ↦ M x i j) x₀ := by
  constructor
  · intro hM i j
    change AnalyticAt ℝ (fun x ↦ entryMatCLM r m i j (M x)) x₀
    exact ((entryMatCLM r m i j).analyticAt _).comp hM
  · intro hE
    have hpi : AnalyticAt ℝ (fun x i j ↦ M x i j) x₀ :=
      analyticAt_pi_iff.mpr fun i ↦ analyticAt_pi_iff.mpr fun j ↦ hE i j
    change AnalyticAt ℝ (fun x ↦ matOfCLM r m (fun i j ↦ M x i j)) x₀
    exact ((matOfCLM r m).analyticAt _).comp hpi

/-- Entrywise complex conjugation of a complex square matrix. -/
def matConj {Nb : ℕ} (M : Matrix (Fin Nb) (Fin Nb) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  M.map (starRingEnd ℂ)

theorem matConj_def {Nb : ℕ} (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    matConj M = M.map (starRingEnd ℂ) := by rfl

private def matConjCLM {Nb : ℕ} :
    Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := matConj
      map_add' := fun A B ↦ by ext i j; simp [matConj]
      map_smul' := fun c A ↦ by ext i j; simp [matConj, Complex.real_smul] }

theorem matConj_mul {Nb : ℕ} (A B : Matrix (Fin Nb) (Fin Nb) ℂ) :
    matConj (A * B) = matConj A * matConj B := by
  ext i j; simp [matConj, Matrix.mul_apply]

theorem matConj_commutator {Nb : ℕ} (A B : Matrix (Fin Nb) (Fin Nb) ℂ) :
    matConj (commutator A B) = commutator (matConj A) (matConj B) := by
  rw [commutator_def, commutator_def]
  ext i j; simp [matConj, Matrix.mul_apply]

theorem matConj_isHermitian {Nb : ℕ} {M : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hM : M.IsHermitian) : (matConj M).IsHermitian := by
  ext i j
  have hji : star (M i j) = M j i := congrFun (congrFun hM j) i
  simp only [Matrix.conjTranspose_apply, matConj, Matrix.map_apply, RCLike.star_def,
    Complex.conj_conj]
  exact hji.symm

theorem matConj_trace {Nb : ℕ} (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (matConj M).trace = starRingEnd ℂ M.trace := by
  simp [matConj, Matrix.trace, Matrix.diag]

private theorem analyticAt_grassmann_branch_unitary {r m Nb : ℕ} (hdim : r + m = Nb)
    (ε₀ : Fin Nb → ℝ) (U : Matrix.unitaryGroup (Fin Nb) ℂ)
    (εt : Fin Nb → ℝ) (hεt : Function.Injective εt)
    (hdiag : U.1ᴴ * Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) * U.1 =
      Matrix.diagonal (fun k ↦ (εt k : ℂ)))
    (G : Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ)
    (hGherm : ∀ M, M.IsHermitian → (G M).IsHermitian) :
    ∃ γ : ℝ → GrassmannProjector r Nb,
      AnalyticAt ℝ (fun η ↦ (γ η).1) 0 ∧
      γ 0 = diagProjector hdim U ∧
      (∀ᶠ η : ℝ in 𝓝 0,
        commutator (Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) + (η : ℂ) • G (γ η).1) (γ η).1 = 0) ∧
      (∀ γ' : ℝ → GrassmannProjector r Nb,
        ContinuousAt (fun η ↦ (γ' η).1) 0 → γ' 0 = diagProjector hdim U →
        (∀ᶠ η : ℝ in 𝓝 0,
          commutator (Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) + (η : ℂ) • G (γ' η).1)
            (γ' η).1 = 0) →
        ∀ᶠ η : ℝ in 𝓝 0, γ' η = γ η) := by
  let h₀ : Matrix (Fin Nb) (Fin Nb) ℂ := Matrix.diagonal (fun p ↦ (ε₀ p : ℂ))
  let Φ : ℝ × Matrix (Fin r) (Fin m) ℂ → Matrix (Fin r) (Fin m) ℂ :=
    fun p ↦ blockOffDiag hdim U
      (commutator (h₀ + (p.1 : ℂ) • G (grassmannChartMat hdim U p.2))
        (grassmannChartMat hdim U p.2))
  have hchart_ana :
      AnalyticAt ℝ (fun p : ℝ × Matrix (Fin r) (Fin m) ℂ ↦ grassmannChartMat hdim U p.2)
        (0, 0) :=
    (analyticAt_grassmannChartMat_zero hdim U).comp_of_eq analyticAt_snd rfl
  have hG_ana :
      AnalyticAt ℝ (fun p : ℝ × Matrix (Fin r) (Fin m) ℂ ↦ G (grassmannChartMat hdim U p.2))
        (0, 0) :=
    (G.analyticAt _).comp hchart_ana
  have hH_ana : AnalyticAt ℝ
      (fun p : ℝ × Matrix (Fin r) (Fin m) ℂ ↦
        h₀ + (p.1 : ℂ) • G (grassmannChartMat hdim U p.2)) (0, 0) := by
    refine analyticAt_const.add ?_
    have hsm :
        (fun p : ℝ × Matrix (Fin r) (Fin m) ℂ ↦
          (p.1 : ℂ) • G (grassmannChartMat hdim U p.2)) =
        fun p ↦ p.1 • G (grassmannChartMat hdim U p.2) := by
      ext p i j; simp [Complex.real_smul]
    rw [hsm]
    exact analyticAt_fst.smul hG_ana
  have hcomm_ana : AnalyticAt ℝ
      (fun p : ℝ × Matrix (Fin r) (Fin m) ℂ ↦
        commutator (h₀ + (p.1 : ℂ) • G (grassmannChartMat hdim U p.2))
          (grassmannChartMat hdim U p.2)) (0, 0) := by
    refine analyticAt_cmat_iff.mpr fun i j ↦ ?_
    simp only [commutator_def, Matrix.sub_apply, Matrix.mul_apply]
    exact (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦
      (analyticAt_cmat_iff.mp hH_ana i k).fun_mul (analyticAt_cmat_iff.mp hchart_ana k j)).sub
      (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦
        (analyticAt_cmat_iff.mp hchart_ana i k).fun_mul (analyticAt_cmat_iff.mp hH_ana k j))
  have hΦ_ana : AnalyticAt ℝ Φ (0, 0) :=
    ((blockOffDiag hdim U).analyticAt _).comp hcomm_ana
  let dgap : Fin r → Fin m → ℝ := fun i a ↦
    εt (blockSumEquiv hdim (Sum.inl i)) - εt (blockSumEquiv hdim (Sum.inr a))
  have hdgap_ne : ∀ i a, dgap i a ≠ 0 := fun i a ↦ sub_ne_zero.mpr (hεt.ne (by simp))
  let L₂ : Matrix (Fin r) (Fin m) ℂ →L[ℝ] Matrix (Fin r) (Fin m) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ Matrix.of fun i a ↦ (dgap i a : ℂ) * X i a
        map_add' := fun X Y ↦ by ext i a; simp [mul_add]
        map_smul' := fun c X ↦ by ext i a; simp [Complex.real_smul]; ring }
  let L₂_inv : Matrix (Fin r) (Fin m) ℂ →L[ℝ] Matrix (Fin r) (Fin m) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Y ↦ Matrix.of fun i a ↦ ((dgap i a)⁻¹ : ℂ) * Y i a
        map_add' := fun X Y ↦ by ext i a; simp [mul_add]
        map_smul' := fun c X ↦ by ext i a; simp [Complex.real_smul]; ring }
  let L₂_equiv : Matrix (Fin r) (Fin m) ℂ ≃L[ℝ] Matrix (Fin r) (Fin m) ℂ :=
    { toLinearEquiv :=
        { toFun := L₂
          invFun := L₂_inv
          left_inv := fun X ↦ by
            ext i a
            simp only [L₂, L₂_inv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk, Matrix.of_apply]
            have hne : (dgap i a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hdgap_ne i a)
            field_simp [hne]
          right_inv := fun Y ↦ by
            ext i a
            simp only [L₂, L₂_inv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk, Matrix.of_apply]
            have hne : (dgap i a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hdgap_ne i a)
            field_simp [hne]
          map_add' := L₂.map_add
          map_smul' := L₂.map_smul }
      continuous_toFun := L₂.continuous
      continuous_invFun := L₂_inv.continuous }
  have hΦ_slice : (fun X ↦ Φ (0, X)) =
      fun X ↦ blockOffDiag hdim U (commutator h₀ (grassmannChartMat hdim U X)) := by
    ext X i a; simp [Φ]
  let commLeftCLM : Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ commutator h₀ M
        map_add' := commutator_add_right h₀
        map_smul' := fun c M ↦ by
          rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), commutator_smul_right,
            ← RCLike.real_smul_eq_coe_smul (K := ℂ)] }
  have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  have hU1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
  have hconj_comm : ∀ M : Matrix (Fin Nb) (Fin Nb) ℂ,
      U.1ᴴ * commutator h₀ (U.1 * M * star U.1) * U.1 =
        commutator (Matrix.diagonal (fun k ↦ (εt k : ℂ))) M := fun M ↦ by
    have h0' : h₀ = U.1 * Matrix.diagonal (fun k ↦ (εt k : ℂ)) * star U.1 := by
      calc h₀ = (U.1 * star U.1) * h₀ * (U.1 * star U.1) := by
            rw [hU1, Matrix.one_mul, Matrix.mul_one]
        _ = U.1 * (U.1ᴴ * h₀ * U.1) * star U.1 := by
            simp only [Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose U.1]
        _ = U.1 * Matrix.diagonal (fun k ↦ (εt k : ℂ)) * star U.1 := by rw [hdiag]
    rw [h0', commutator_def, commutator_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose U.1]
    have hkill : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℂ,
        star U.1 * (U.1 * (A * (star U.1 * (U.1 * (B * (star U.1 * U.1)))))) = A * B := by
      intro A B; rw [hU2, Matrix.mul_one, ← Matrix.mul_assoc (star U.1) U.1 B, hU2, Matrix.one_mul,
        ← Matrix.mul_assoc (star U.1) U.1 (A * B), hU2, Matrix.one_mul]
    rw [hkill, hkill]
  have hd_slice : HasFDerivAt (fun X ↦ Φ (0, X)) L₂ 0 := by
    have hd_comp := ((blockOffDiag hdim U).comp commLeftCLM).hasFDerivAt.comp 0
      (hasFDerivAt_grassmannChartMat_zero hdim U)
    change HasFDerivAt (fun X ↦ blockOffDiag hdim U (commutator h₀ (grassmannChartMat hdim U X)))
      _ 0 at hd_comp
    rw [← hΦ_slice] at hd_comp
    refine hd_comp.congr_fderiv ?_
    ext X i a
    change blockOffDiag hdim U (commutator h₀ (grassmannChartDeriv0 hdim U X)) i a =
      (dgap i a : ℂ) * X i a
    rw [blockOffDiag_apply, grassmannChartDeriv0_apply, hconj_comm, commutator_def,
      Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, dgap, Complex.ofReal_sub]
    ring
  have hΦ_deriv := hΦ_ana.hasStrictFDerivAt
  have hcomp_deriv : fderiv ℝ Φ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (Matrix (Fin r) (Fin m) ℂ) =
      L₂ := by
    have h1 := hΦ_deriv.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right (0 : ℝ)
      (0 : Matrix (Fin r) (Fin m) ℂ))
    exact hd_slice.unique h1 |>.symm
  have hinv2 : (fderiv ℝ Φ (0, 0) ∘L
      ContinuousLinearMap.inr ℝ ℝ (Matrix (Fin r) (Fin m) ℂ)).IsInvertible :=
    ⟨L₂_equiv, hcomp_deriv.symm⟩
  let Xfn := hΦ_deriv.implicitFunctionOfProdDomain hinv2
  have hX_ana : AnalyticAt ℝ Xfn 0 := hΦ_deriv.analyticAt_implicitFunctionOfProdDomain hinv2 hΦ_ana
  have hX_tend : Tendsto Xfn (𝓝 (0 : ℝ)) (𝓝 0) :=
    hΦ_deriv.tendsto_implicitFunctionOfProdDomain hinv2
  have hX0 : Xfn 0 = 0 := eq_of_tendsto_nhds hX_tend
  have hΦ0 : Φ (0, 0) = 0 := by
    ext i a
    dsimp only [Φ]
    rw [Complex.ofReal_zero, zero_smul, add_zero, grassmannChartMat_zero, coe_diagProjector,
      blockOffDiag_apply, hconj_comm, commutator_def, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    simp [blockProj_def, blockMatrix_def]
  have hΦ_ev : ∀ᶠ η : ℝ in 𝓝 0, Φ (η, Xfn η) = 0 := by
    simpa [hΦ0] using hΦ_deriv.eventually_apply_implicitFunctionOfProdDomain hinv2
  have hproj_ev : ∀ᶠ η : ℝ in 𝓝 0,
      (grassmannChartMat hdim U (Xfn η)).IsHermitian ∧
      grassmannChartMat hdim U (Xfn η) * grassmannChartMat hdim U (Xfn η) =
        grassmannChartMat hdim U (Xfn η) ∧
      (grassmannChartMat hdim U (Xfn η)).trace = (r : ℂ) :=
    hX_tend.eventually ((eventually_grassmannChartMat_isHermitian hdim U).and
      ((eventually_grassmannChartMat_mul_self hdim U).and
        (eventually_grassmannChartMat_trace hdim U)))
  let γ : ℝ → GrassmannProjector r Nb := fun η ↦
    if h : (grassmannChartMat hdim U (Xfn η)).IsHermitian ∧
        grassmannChartMat hdim U (Xfn η) * grassmannChartMat hdim U (Xfn η) =
          grassmannChartMat hdim U (Xfn η) ∧
        (grassmannChartMat hdim U (Xfn η)).trace = (r : ℂ) then
      ⟨grassmannChartMat hdim U (Xfn η), h⟩
    else diagProjector hdim U
  have hγ_eq : ∀ᶠ η : ℝ in 𝓝 0, (γ η).1 = grassmannChartMat hdim U (Xfn η) := by
    filter_upwards [hproj_ev] with η hη
    dsimp only [γ]; split_ifs; rfl
  have hγ_ana : AnalyticAt ℝ (fun η ↦ (γ η).1) 0 :=
    ((analyticAt_grassmannChartMat_zero hdim U).comp_of_eq hX_ana hX0).congr
      (hγ_eq.mono fun _ h ↦ h.symm)
  have hγ0 : γ 0 = diagProjector hdim U := by
    ext1; exact hγ_eq.self_of_nhds.trans (by rw [hX0, grassmannChartMat_zero])
  have hA_tend : Tendsto (fun η ↦ ‖(1 : Matrix (Fin r) (Fin r) ℂ) - chartA (Xfn η)‖)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun η ↦ chartA (Xfn η)) (𝓝 (0 : ℝ)) (𝓝 1) := by
      have hc := (analyticAt_chartA_zero (r := r) (m := m)).continuousAt.tendsto.comp hX_tend
      rwa [chartA_zero] at hc
    have hca : Tendsto (fun η ↦ (1 : Matrix (Fin r) (Fin r) ℂ) - chartA (Xfn η))
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : Matrix (Fin r) (Fin r) ℂ))).sub ht
    simpa only [norm_zero] using hca.norm
  have hB_tend : Tendsto (fun η ↦ ‖chartB (Xfn η)‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hcb : Tendsto (fun η ↦ chartB (Xfn η)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hc := (analyticAt_chartB_zero (r := r) (m := m)).continuousAt.tendsto.comp hX_tend
      rwa [chartB_zero] at hc
    simpa only [norm_zero] using hcb.norm
  have hcomm_ev : ∀ᶠ η : ℝ in 𝓝 0,
      commutator (h₀ + (η : ℂ) • G (γ η).1) (γ η).1 = 0 := by
    filter_upwards [hΦ_ev, hγ_eq, hA_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hB_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with η hΦη hγη hAη hBη
    let H := h₀ + (η : ℂ) • G (γ η).1
    have hHherm : H.IsHermitian := by
      have hh0 : h₀.IsHermitian := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [h₀]
        · simp [h₀, hij, Ne.symm hij]
      have hG : ((η : ℂ) • G (γ η).1).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
          (hGherm _ (γ η).isHermitian).eq]
      exact hh0.add hG
    let Q : Matrix (Fin Nb) (Fin Nb) ℂ := Complex.I • commutator (γ η).1 H
    have hQherm : Q.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_I,
        conjTranspose_commutator, hHherm.eq, (γ η).conjTranspose_eq,
        commutator_skew H (γ η).1, smul_neg, neg_smul, neg_neg]
    have hQtang : (γ η).1 * Q + Q * (γ η).1 = Q := by
      simp only [Q, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
      congr 1
      simp only [commutator_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (γ η).1 (γ η).1 H, (γ η).mul_self]
      abel
    let rot : Matrix (Fin Nb) (Fin Nb) ℂ → Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℂ :=
      fun M ↦ Matrix.reindex (blockSumEquiv hdim).symm (blockSumEquiv hdim).symm (U.1ᴴ * M * U.1)
    let Qrot := rot Q
    let Q₁₁ := Qrot.toBlocks₁₁
    let Q₂₂ := Qrot.toBlocks₂₂
    have hQ_rot_herm : Qrot.IsHermitian := by
      dsimp only [Qrot, rot]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex]
      have hinner : (U.1ᴴ * Q * U.1)ᴴ = U.1ᴴ * Q * U.1 := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hQherm.eq, Matrix.mul_assoc]
      rw [hinner]
    have hQ12 : Qrot.toBlocks₁₂ = 0 := by
      ext i a
      have hoff : blockOffDiag hdim U Q = 0 := by
        have hneg : Q = (-Complex.I) • commutator H (γ η).1 := by
          dsimp only [Q]; rw [commutator_skew (γ η).1 H, smul_neg, neg_smul]
        rw [hneg]
        ext p q
        have h0 := congrArg (fun M : Matrix (Fin r) (Fin m) ℂ ↦ M p q) hΦη
        dsimp only [Φ] at h0
        rw [← hγη] at h0
        dsimp only [H]
        rw [blockOffDiag_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        rw [blockOffDiag_apply] at h0
        rw [h0]; simp
      have h1 := congrArg (fun M : Matrix (Fin r) (Fin m) ℂ ↦ M i a) hoff
      simpa [Qrot, rot, blockOffDiag_apply, Matrix.toBlocks₁₂, Matrix.reindex_apply,
        Matrix.submatrix_apply] using h1
    have hQ21 : Qrot.toBlocks₂₁ = 0 := by
      have h21 : Qrot.toBlocks₂₁ = Qrot.toBlocks₁₂ᴴ := by
        ext a i
        have hc := congrFun (congrFun hQ_rot_herm.eq (Sum.inr a)) (Sum.inl i)
        simpa [Matrix.conjTranspose_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using hc.symm
      rw [h21, hQ12, Matrix.conjTranspose_zero]
    have hQ_eq_blk : Qrot = Matrix.fromBlocks Q₁₁ 0 0 Q₂₂ := by
      rw [← hQ12, ← hQ21, Matrix.fromBlocks_toBlocks]
    have hγ_rot : rot (γ η).1 = Matrix.fromBlocks (chartA (Xfn η)) (Xfn η) (Xfn η)ᴴ
        (chartB (Xfn η)) := by
      dsimp only [rot]
      rw [hγη, grassmannChartMat_def]
      have hconj_blk : U.1ᴴ * (U.1 * blockMatrix hdim (chartA (Xfn η)) (Xfn η) (Xfn η)ᴴ
          (chartB (Xfn η)) * star U.1) * U.1 =
          blockMatrix hdim (chartA (Xfn η)) (Xfn η) (Xfn η)ᴴ (chartB (Xfn η)) := by
        simp only [Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose U.1]
        rw [hU2, Matrix.mul_one, ← Matrix.mul_assoc (star U.1) U.1, hU2, Matrix.one_mul]
      rw [hconj_blk, blockMatrix_def]
      ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hrot_mul : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℂ,
        rot (A * B) = rot A * rot B := fun A B ↦ by
      dsimp only [rot]
      have hinner : U.1ᴴ * (A * B) * U.1 = (U.1ᴴ * A * U.1) * (U.1ᴴ * B * U.1) := by
        simp only [Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose U.1]
        rw [← Matrix.mul_assoc U.1 (star U.1) (B * U.1), hU1, Matrix.one_mul]
      rw [hinner, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv]
    have htang_rot : rot (γ η).1 * Qrot + Qrot * rot (γ η).1 = Qrot := by
      have hlin : rot ((γ η).1 * Q + Q * (γ η).1) = rot (γ η).1 * Qrot + Qrot * rot (γ η).1 := by
        rw [← hrot_mul, ← hrot_mul]; dsimp [rot]; ext a b; simp [Matrix.mul_add, Matrix.add_mul]
      rw [← hlin, hQtang]
    rw [hγ_rot, hQ_eq_blk, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add] at htang_rot
    have h11 : chartA (Xfn η) * Q₁₁ + Q₁₁ * chartA (Xfn η) = Q₁₁ := by
      simpa using congrArg Matrix.toBlocks₁₁ htang_rot
    have h22 : chartB (Xfn η) * Q₂₂ + Q₂₂ * chartB (Xfn η) = Q₂₂ := by
      simpa using congrArg Matrix.toBlocks₂₂ htang_rot
    have hQ11_eq : Q₁₁ = (1 - chartA (Xfn η)) * Q₁₁ + Q₁₁ * (1 - chartA (Xfn η)) := by
      calc Q₁₁ = (Q₁₁ + Q₁₁) - (chartA (Xfn η) * Q₁₁ + Q₁₁ * chartA (Xfn η)) := by
            rw [h11]; abel
        _ = (1 - chartA (Xfn η)) * Q₁₁ + Q₁₁ * (1 - chartA (Xfn η)) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    have hQ11_zero : Q₁₁ = 0 := by
      have hn : ‖Q₁₁‖ ≤ 2 * ‖(1 : Matrix (Fin r) (Fin r) ℂ) - chartA (Xfn η)‖ * ‖Q₁₁‖ := by
        calc ‖Q₁₁‖ = ‖(1 - chartA (Xfn η)) * Q₁₁ + Q₁₁ * (1 - chartA (Xfn η))‖ := by
              rw [← hQ11_eq]
          _ ≤ ‖(1 - chartA (Xfn η)) * Q₁₁‖ + ‖Q₁₁ * (1 - chartA (Xfn η))‖ := norm_add_le _ _
          _ ≤ ‖1 - chartA (Xfn η)‖ * ‖Q₁₁‖ + ‖Q₁₁‖ * ‖1 - chartA (Xfn η)‖ :=
              add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
          _ = 2 * ‖1 - chartA (Xfn η)‖ * ‖Q₁₁‖ := by ring
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg Q₁₁])
    have hQ22_zero : Q₂₂ = 0 := by
      have hn : ‖Q₂₂‖ ≤ 2 * ‖chartB (Xfn η)‖ * ‖Q₂₂‖ := by
        calc ‖Q₂₂‖ = ‖chartB (Xfn η) * Q₂₂ + Q₂₂ * chartB (Xfn η)‖ := by rw [h22]
          _ ≤ ‖chartB (Xfn η) * Q₂₂‖ + ‖Q₂₂ * chartB (Xfn η)‖ := norm_add_le _ _
          _ ≤ ‖chartB (Xfn η)‖ * ‖Q₂₂‖ + ‖Q₂₂‖ * ‖chartB (Xfn η)‖ :=
              add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
          _ = 2 * ‖chartB (Xfn η)‖ * ‖Q₂₂‖ := by ring
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg Q₂₂])
    have hQrot_zero : Qrot = 0 := by
      rw [hQ_eq_blk, hQ11_zero, hQ22_zero]; ext a b
      rcases a with _ | _ <;> rcases b with _ | _ <;> simp
    have hQ_zero : Q = 0 := by
      have hinner : U.1ᴴ * Q * U.1 = 0 := by
        ext i j
        have hc := congrFun (congrFun hQrot_zero ((blockSumEquiv hdim).symm i))
          ((blockSumEquiv hdim).symm j)
        simpa [Qrot, rot, Matrix.reindex_apply, Matrix.submatrix_apply] using hc
      calc Q = (U.1 * star U.1) * Q * (U.1 * star U.1) := by
            rw [hU1, Matrix.one_mul, Matrix.mul_one]
        _ = U.1 * (U.1ᴴ * Q * U.1) * star U.1 := by
            simp only [Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose U.1]
        _ = 0 := by rw [hinner, Matrix.mul_zero, Matrix.zero_mul]
    have hI : commutator (γ η).1 H = 0 := by
      have hs := congrArg (fun M ↦ (-Complex.I) • M) hQ_zero
      simpa [Q, smul_smul, Complex.I_mul_I] using hs
    rw [commutator_skew H (γ η).1, hI, neg_zero]
  refine ⟨γ, hγ_ana, hγ0, hcomm_ev, fun γ' hγ'_cont hγ'0 hγ'_comm ↦ ?_⟩
  have hγ'_tend : Tendsto γ' (𝓝 (0 : ℝ)) (𝓝 (diagProjector hdim U)) := by
    rw [← hγ'0, tendsto_subtype_rng]
    exact hγ'_cont.tendsto
  have hinv_ev := hγ'_tend.eventually (eventually_grassmannChartMat_blockOffDiag hdim U)
  let X' : ℝ → Matrix (Fin r) (Fin m) ℂ := fun η ↦ blockOffDiag hdim U (γ' η).1
  have hX'_tend : Tendsto X' (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (blockOffDiag hdim U) (diagProjector hdim U).1 :=
      (blockOffDiag hdim U).continuous.continuousAt
    have h0 : blockOffDiag hdim U (diagProjector hdim U).1 = 0 := blockOffDiag_diagProjector hdim U
    rw [← h0]
    exact hcont.tendsto.comp (hγ'0 ▸ hγ'_cont.tendsto)
  have hpair_tend : Tendsto (fun η : ℝ ↦ (η, X' η)) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds hX'_tend
  have huniq := hpair_tend.eventually
    (hΦ_deriv.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv2)
  filter_upwards [hinv_ev, hγ'_comm, huniq, hγ_eq] with η hinvη hcommη huniqη hγη
  ext1
  have hΦη' : Φ (η, X' η) = Φ (0, 0) := by
    rw [hΦ0]
    dsimp only [Φ]
    rw [hinvη, hcommη, map_zero]
  have hX_eq : Xfn η = X' η := huniqη.mp hΦη'
  rw [hγη, hX_eq]
  exact hinvη.symm

/-- Shared real-analytic Grassmann critical branch solver around `subsetProjector S` for
`F(\eta, \gamma) = \mathrm{diag}(\varepsilon_0) + \eta G(\gamma)` (`G` Hermiticity-preserving).
When `G` commutes with entrywise complex conjugation `matConj`, the resulting branch is also
real-symmetric in a neighborhood of `\eta = 0`. -/
theorem analyticAt_grassmann_branch {r m Nb : ℕ} (hdim : r + m = Nb)
    (ε₀ : Fin Nb → ℝ) (hε_inj : Function.Injective ε₀)
    (G : Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ)
    (hGherm : ∀ M, M.IsHermitian → (G M).IsHermitian)
    (hGconj : ∀ M, G (matConj M) = matConj (G M))
    (S : { s : Finset (Fin Nb) // s.card = r }) :
    ∃ γ : ℝ → GrassmannProjector r Nb,
      AnalyticAt ℝ (fun η ↦ (γ η).1) 0 ∧
      γ 0 = subsetProjector S ∧
      (∀ᶠ η : ℝ in 𝓝 0,
        commutator (Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) + (η : ℂ) • G (γ η).1) (γ η).1 = 0) ∧
      (∀ᶠ η : ℝ in 𝓝 0, matConj (γ η).1 = (γ η).1) := by
  let U := permUnitaryS hdim S
  let εt : Fin Nb → ℝ := fun k ↦ ε₀ (permEquivS hdim S k)
  have hεt : Function.Injective εt := hε_inj.comp (permEquivS hdim S).injective
  have hdiag : U.1ᴴ * Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) * U.1 =
      Matrix.diagonal (fun k ↦ (εt k : ℂ)) :=
    star_permUnitaryS_mul_diagonal hdim S ε₀
  obtain ⟨γ, hγ_ana, hγ0, hcomm, huniq⟩ :=
    analyticAt_grassmann_branch_unitary hdim ε₀ U εt hεt hdiag G hGherm
  have hγ0' : γ 0 = subsetProjector S := hγ0.trans (diagProjector_permUnitaryS hdim S)
  let γbar : ℝ → GrassmannProjector r Nb := fun η ↦
    ⟨matConj (γ η).1, matConj_isHermitian (γ η).isHermitian,
      by rw [← matConj_mul, (γ η).mul_self], by rw [matConj_trace, (γ η).trace]; simp⟩
  have hbar_cont : ContinuousAt (fun η ↦ (γbar η).1) 0 :=
    matConjCLM.continuous.continuousAt.comp hγ_ana.continuousAt
  have hbar0 : γbar 0 = diagProjector hdim U := by
    ext1
    change matConj (γ 0).1 = (diagProjector hdim U).1
    conv_lhs => rw [hγ0', coe_subsetProjector]
    conv_rhs => rw [diagProjector_permUnitaryS hdim S, coe_subsetProjector]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [matConj, Matrix.map_apply, Matrix.diagonal_apply, ↓reduceIte]
      split_ifs <;> simp
    · simp [matConj, hij]
  have hbar_comm : ∀ᶠ η : ℝ in 𝓝 0,
      commutator (Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) + (η : ℂ) • G (γbar η).1)
        (γbar η).1 = 0 := by
    filter_upwards [hcomm] with η hη
    have hF_conj : Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) + (η : ℂ) • G (γbar η).1 =
        matConj (Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) + (η : ℂ) • G (γ η).1) := by
      change Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) + (η : ℂ) • G (matConj (γ η).1) = _
      rw [hGconj]
      ext i j; by_cases hij : i = j <;> simp [matConj, hij, Complex.conj_ofReal]
    rw [hF_conj]
    change commutator (matConj _) (matConj (γ η).1) = 0
    rw [← matConj_commutator, hη]; ext i j; simp [matConj]
  have hbar_eq := huniq γbar hbar_cont hbar0 hbar_comm
  refine ⟨γ, hγ_ana, hγ0', hcomm, ?_⟩
  filter_upwards [hbar_eq] with η hη
  exact congrArg Subtype.val hη

/-- Envelope / Hellmann–Feynman derivative identity: along any differentiable Grassmann curve
`\gamma(\eta)` passing through a diagonal projector `subsetProjector S` at `\eta = 0`,
`\frac{d}{d\eta}\big|_{\eta=0} \mathrm{Re}\,\mathrm{Tr}(\mathrm{diag}(\varepsilon_0)\gamma(\eta))
= 0`. -/
theorem hasDerivAt_re_trace_diag_mul_grassmann_zero {r Nb : ℕ}
    (ε₀ : Fin Nb → ℝ) (S : { s : Finset (Fin Nb) // s.card = r })
    (γ : ℝ → GrassmannProjector r Nb) (hγ_diff : DifferentiableAt ℝ (fun η ↦ (γ η).1) 0)
    (hγ0 : γ 0 = subsetProjector S) :
    HasDerivAt (fun η ↦ (Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) * (γ η).1).trace.re) 0 0 := by
  let D : Matrix (Fin Nb) (Fin Nb) ℂ := Matrix.diagonal (fun p ↦ (ε₀ p : ℂ))
  let trCLM :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun M ↦ (D * M).trace.re
         map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
         map_smul' := fun c A ↦ by
           rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul,
             Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
           simp [Complex.mul_re] } : Matrix (Fin Nb) (Fin Nb) ℂ →ₗ[ℝ] ℝ)
  let γ' := deriv (fun η ↦ (γ η).1) 0
  have hd : HasDerivAt (fun η ↦ (D * (γ η).1).trace.re) (D * γ').trace.re 0 :=
    trCLM.hasFDerivAt.comp_hasDerivAt 0 hγ_diff.hasDerivAt
  have hmul : HasDerivAt (fun η ↦ (γ η).1 * (γ η).1) (γ' * (γ 0).1 + (γ 0).1 * γ') 0 :=
    (hγ_diff.hasDerivAt).mul (hγ_diff.hasDerivAt)
  have hidem : (fun η ↦ (γ η).1 * (γ η).1) = fun η ↦ (γ η).1 := funext fun η ↦ (γ η).mul_self
  rw [hidem] at hmul
  have htan : γ' * (γ 0).1 + (γ 0).1 * γ' = γ' := hmul.unique hγ_diff.hasDerivAt
  have hDcomm : D * (γ 0).1 = (γ 0).1 * D := by
    rw [hγ0, coe_subsetProjector, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext p; ring
  have hP2 : (γ 0).1 * (γ 0).1 = (γ 0).1 := (γ 0).mul_self
  have hP_γ'_P : (γ 0).1 * γ' * (γ 0).1 = 0 := by
    have hL := congrArg (fun M ↦ (γ 0).1 * M) htan
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hP2] at hL
    have h0 := sub_eq_zero.mpr hL
    simpa [add_sub_cancel_right] using h0
  have hsplit : γ' = (γ 0).1 * γ' * (1 - (γ 0).1) + (1 - (γ 0).1) * γ' * (γ 0).1 := by
    calc γ' = γ' * (γ 0).1 + (γ 0).1 * γ' := htan.symm
      _ = (γ' * (γ 0).1 - (γ 0).1 * γ' * (γ 0).1) +
            ((γ 0).1 * γ' - (γ 0).1 * γ' * (γ 0).1) := by rw [hP_γ'_P]; abel
      _ = (γ 0).1 * γ' * (1 - (γ 0).1) + (1 - (γ 0).1) * γ' * (γ 0).1 := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
  have htr0 : (D * γ').trace = 0 := by
    rw [hsplit, Matrix.mul_add, Matrix.trace_add]
    have ht1 : (D * ((γ 0).1 * γ' * (1 - (γ 0).1))).trace = 0 := by
      rw [Matrix.trace_mul_comm D _, Matrix.mul_assoc ((γ 0).1 * γ') (1 - (γ 0).1) D,
        show (1 - (γ 0).1) * D = D * (1 - (γ 0).1) by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hDcomm],
        ← Matrix.mul_assoc ((γ 0).1 * γ') D (1 - (γ 0).1),
        Matrix.trace_mul_comm ((γ 0).1 * γ' * D) (1 - (γ 0).1),
        ← Matrix.mul_assoc (1 - (γ 0).1) ((γ 0).1 * γ') D,
        ← Matrix.mul_assoc (1 - (γ 0).1) (γ 0).1 γ', (γ 0).one_sub_mul, Matrix.zero_mul,
        Matrix.zero_mul, Matrix.trace_zero]
    have ht2 : (D * ((1 - (γ 0).1) * γ' * (γ 0).1)).trace = 0 := by
      rw [Matrix.trace_mul_comm D _, Matrix.mul_assoc ((1 - (γ 0).1) * γ') (γ 0).1 D,
        ← hDcomm, ← Matrix.mul_assoc ((1 - (γ 0).1) * γ') D (γ 0).1,
        Matrix.trace_mul_comm ((1 - (γ 0).1) * γ' * D) (γ 0).1,
        ← Matrix.mul_assoc (γ 0).1 ((1 - (γ 0).1) * γ') D,
        ← Matrix.mul_assoc (γ 0).1 (1 - (γ 0).1) γ', (γ 0).mul_one_sub, Matrix.zero_mul,
        Matrix.zero_mul, Matrix.trace_zero]
    rw [ht1, ht2, add_zero]
  rwa [htr0, Complex.zero_re] at hd

end Papers.arxiv_2506_16420

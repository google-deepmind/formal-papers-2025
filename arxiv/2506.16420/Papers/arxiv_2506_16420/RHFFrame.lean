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
public import Papers.arxiv_2506_16420.AnalyticEigenpair
public import Papers.arxiv_2506_16420.CasidaResponseGHF
public import Papers.arxiv_2506_16420.CriticalPointUHFBranches
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic RHF Ground-State MO Frame, Tangent Conjugation, and Trace Helpers

Formalizes the real-analytic restricted Hartree–Fock (RHF) ground-state molecular-orbital frame
`(Φ(η), ε(η))` (`LR_Kahler_v2.tex` Appendix A.3, lines 1082–1090 and 1203–1206), unitary tangent
frame conjugation `tangentConjEquiv`, the intrinsic RHF Hessian `rhfHessian`, and shared trace /
analyticity helpers for `LR-RHF`, `LR-UHF`, and spinless `LR-GHF` under standard Lean axioms.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Appendix A.3
  (lines 1082–1090, 1203–1206).
-/

public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

/-! ### 1. Matrix Analyticity / Derivative Equivalents and Analytic RHF MO Frame -/

section AnalyticRHFFrame

private def matEntryCLM {m n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) 𝕜 →L[ℝ] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm A i j

private def matOfCLM {m n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜] :
    (Fin m → Fin n → 𝕜) →L[ℝ] Matrix (Fin m) (Fin n) 𝕜 :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (m * n : ℝ)) fun f ↦ by
      change ‖Matrix.of f‖ ≤ Real.sqrt (m * n : ℝ) * ‖f‖
      rw [Matrix.frobenius_norm_def]
      have hsum : (∑ i : Fin m, ∑ j : Fin n, ‖Matrix.of f i j‖ ^ (2 : ℝ)) ≤
          ((m * n : ℝ) * ‖f‖ ^ (2 : ℝ)) := by
        have hentry : ∀ (i : Fin m) (j : Fin n),
            ‖Matrix.of f i j‖ ^ (2 : ℝ) ≤ ‖f‖ ^ (2 : ℝ) := by
          intro i j
          have hle : ‖f i j‖ ≤ ‖f‖ := (norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)
          simpa [Real.rpow_two] using pow_le_pow_left₀ (norm_nonneg _) hle 2
        calc (∑ i : Fin m, ∑ j : Fin n, ‖Matrix.of f i j‖ ^ (2 : ℝ))
            ≤ ∑ _i : Fin m, ∑ _j : Fin n, ‖f‖ ^ (2 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
          _ = (m * n : ℝ) * ‖f‖ ^ (2 : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hrpow : (∑ i : Fin m, ∑ j : Fin n, ‖Matrix.of f i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          ((m * n : ℝ) * ‖f‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _)
          hsum (by norm_num)
      refine hrpow.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _)]
      norm_num

theorem analyticAt_matrix_iff {m n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    [NormedSpace ℝ 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin m) (Fin n) 𝕜} {x₀ : E} :
    AnalyticAt ℝ M x₀ ↔ ∀ i j, AnalyticAt ℝ (fun x ↦ M x i j) x₀ := by
  constructor
  · intro hM i j
    change AnalyticAt ℝ (fun x ↦ matEntryCLM i j (M x)) x₀
    exact AnalyticAt.comp (g := ⇑(matEntryCLM i j)) (f := M)
      ((matEntryCLM i j).analyticAt (M x₀)) hM
  · intro hE
    have hpi : AnalyticAt ℝ (fun x i j ↦ M x i j) x₀ :=
      analyticAt_pi_iff.mpr fun i ↦ analyticAt_pi_iff.mpr fun j ↦ hE i j
    change AnalyticAt ℝ (fun x ↦ matOfCLM (fun i j ↦ M x i j)) x₀
    exact AnalyticAt.comp (g := ⇑(matOfCLM (m := m) (n := n) (𝕜 := 𝕜)))
      (f := fun x i j ↦ M x i j)
      ((matOfCLM (m := m) (n := n) (𝕜 := 𝕜)).analyticAt (fun i j ↦ M x₀ i j)) hpi

theorem hasDerivAt_matrix_iff {m : ℕ} {𝕜 : Type*}
    [AddCommGroup 𝕜] [Module ℝ 𝕜] [TopologicalSpace 𝕜] [ContinuousSMul ℝ 𝕜]
    {H : ℝ → Matrix (Fin m) (Fin m) 𝕜} {H' : Matrix (Fin m) (Fin m) 𝕜} {x : ℝ} :
    HasDerivAt H H' x ↔ ∀ i j : Fin m, HasDerivAt (fun η ↦ H η i j) (H' i j) x := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply]
  have step₁ : ((fun p : ℝ × ℝ ↦ H p.1 - H p.2 - (p.1 - p.2) • H') =o[ℝ; 𝓝 x ×ˢ pure x]
        fun p ↦ p.1 - p.2) ↔
      ∀ i : Fin m, (fun p : ℝ × ℝ ↦ H p.1 i - H p.2 i - (p.1 - p.2) • H' i)
        =o[ℝ; 𝓝 x ×ˢ pure x] fun p ↦ p.1 - p.2 :=
    Asymptotics.isLittleOTVS_pi (E := fun _ : Fin m ↦ Fin m → 𝕜)
  have step₂ : ∀ i : Fin m,
      ((fun p : ℝ × ℝ ↦ H p.1 i - H p.2 i - (p.1 - p.2) • H' i) =o[ℝ; 𝓝 x ×ˢ pure x]
          fun p ↦ p.1 - p.2) ↔
        ∀ j : Fin m, (fun p : ℝ × ℝ ↦ H p.1 i j - H p.2 i j - (p.1 - p.2) • H' i j)
          =o[ℝ; 𝓝 x ×ˢ pure x] fun p ↦ p.1 - p.2 := fun i ↦
    Asymptotics.isLittleOTVS_pi (E := fun _ : Fin m ↦ 𝕜)
  exact step₁.trans (forall_congr' step₂)

private theorem matConj_coulombMatrix {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    matConj (coulombMatrix V M) = coulombMatrix V (matConj M) := by
  ext p q; simp [matConj_def, coulombMatrix_apply, map_sum, Complex.conj_ofReal]

private theorem matConj_exchangeMatrix {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    matConj (exchangeMatrix V M) = exchangeMatrix V (matConj M) := by
  ext p q; simp [matConj_def, exchangeMatrix_apply, map_sum, Complex.conj_ofReal]

private theorem matConj_rhfFockMatrix {Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hhc : matConj h = h) (V : TwoElectronIntegrals Nb) (η : ℝ)
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ} (hγc : matConj γ = γ) :
    matConj (rhfFockMatrix h V η γ) = rhfFockMatrix h V η γ := by
  rw [rhfFockMatrix_def]
  have hsmul : ∀ (c : ℝ) (M : Matrix (Fin Nb) (Fin Nb) ℂ),
      matConj (c • M) = c • matConj M := fun c M ↦ by
    ext p q; simp [matConj_def, Complex.real_smul, Complex.conj_ofReal]
  have hadd : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℂ, matConj (A + B) = matConj A + matConj B :=
    fun A B ↦ by ext p q; simp [matConj_def]
  have hsub : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℂ, matConj (A - B) = matConj A - matConj B :=
    fun A B ↦ by ext p q; simp [matConj_def]
  rw [hsub, hadd, hsmul (2 * η), hsmul η, hhc, matConj_coulombMatrix, matConj_exchangeMatrix, hγc]

private theorem ofReal_re_eq_of_isHermitian_matConj {Nb : ℕ} {M : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hH : M.IsHermitian) (hc : matConj M = M) :
    ((((1 / 2 : ℂ) • (M + Mᵀ)).map Complex.re).map Complex.ofReal) = M := by
  have hT : Mᵀ = M := by
    ext p q
    have h1 := congrFun (congrFun hH.eq p) q
    have h2 := congrFun (congrFun hc q) p
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h1
    simp only [matConj_def, Matrix.map_apply] at h2
    rw [← h1, h2, Matrix.transpose_apply]
  rw [hT, ← two_smul ℂ M, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  ext p q
  have h2 := congrFun (congrFun hc p) q
  simp only [matConj_def, Matrix.map_apply] at h2
  exact Complex.conj_eq_iff_re.mp h2

private def symReCLM (Nb : ℕ) : Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ((1 / 2 : ℂ) • (M + Mᵀ)).map Complex.re
      map_add' := fun A B ↦ by
        ext p q
        simp only [Matrix.add_apply, Matrix.transpose_add, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.smul_apply, smul_eq_mul]
        have heq : (1 / 2 : ℂ) * (A p q + B p q + (A q p + B q p)) =
            (1 / 2 : ℂ) * (A p q + A q p) + (1 / 2 : ℂ) * (B p q + B q p) := by ring
        rw [heq, Complex.add_re]
      map_smul' := fun r A ↦ by
        ext p q
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_smul, Matrix.add_apply,
          RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, RingHom.id_apply]
        have h1 : (1 / 2 : ℂ) * ((r : ℂ) * A p q + (r : ℂ) * Aᵀ p q) =
            (r : ℂ) * ((1 / 2 : ℂ) * (A p q + Aᵀ p q)) := by ring
        calc ((1 / 2 : ℂ) * ((r : ℂ) * A p q + (r : ℂ) * Aᵀ p q)).re
            = ((r : ℂ) * ((1 / 2 : ℂ) * (A p q + Aᵀ p q))).re := congrArg Complex.re h1
          _ = r * ((1 / 2 : ℂ) * (A p q + Aᵀ p q)).re := Complex.re_ofReal_mul _ _ }

/-- Analytic RHF ground-state molecular-orbital frame `(Φ(η), ε(η))` (`LR_Kahler_v2.tex`
Appendix A.3 lines 1082–1089 and 1203–1206): along the RHF ground state `γ⋆(η)` from
`uhf_gs_rhf_and_real_general`, `Φ(η) ∈ O(N_b)` diagonalizes `H_{η,γ⋆(η)}` with strictly
increasing real-analytic eigenvalues `ε(η)` and `γ⋆(η) = Φ(η) I_{N_p} Φ(η)^T`, with first
derivatives `ε_p^{(1)} = ∑_{j < N_p} ((pp||jj) + (pp|jj))`. -/
theorem rhf_ground_analytic_mo_frame {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ₀ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    (hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    let V' := V.transform Φ₀.1
    ∃ δ > 0, ∃ γ : ℝ → GrassmannProjector Np Nb,
      ∃ ε : ℝ → Fin Nb → ℝ, ∃ Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ,
      AnalyticOnNhd ℝ (fun η ↦ (γ η).1) (Metric.ball 0 δ) ∧
      AnalyticOnNhd ℝ ε (Metric.ball 0 δ) ∧
      AnalyticOnNhd ℝ Φ (Metric.ball 0 δ) ∧
      ε 0 = ε₀ ∧ Φ 0 = Φ₀.1 ∧
      (∀ η ∈ Metric.ball 0 δ,
        Φ η * (Φ η)ᵀ = 1 ∧ StrictMono (ε η) ∧
        matConj (γ η).1 = (γ η).1 ∧
        (γ η).1 = (Φ η).map Complex.ofReal * blockProj Np m hdim * (Φ η)ᵀ.map Complex.ofReal ∧
        rhfFockMatrix h V η (γ η).1 =
          (Φ η).map Complex.ofReal * Matrix.diagonal (fun p ↦ (ε η p : ℂ)) *
            (Φ η)ᵀ.map Complex.ofReal ∧
        commutator (rhfFockMatrix h V η (γ η).1) (γ η).1 = 0 ∧
        commutator (uhfFockAlpha h V η (γ η).1 (γ η).1) (γ η).1 = 0 ∧
        commutator (uhfFockBeta h V η (γ η).1 (γ η).1) (γ η).1 = 0) ∧
      (∀ p : Fin Nb, HasDerivAt (fun η ↦ ε η p)
        (∑ j ∈ occBelow Np Nb, (V'.antisym p p j j + V' p p j j)) 0) := by
  intro V'
  have hNb : Np ≤ Nb := by omega
  have hε_mono : StrictMono ε₀ := ((hasNonDegenerateOrbitalSums_iff Np Nb ε₀).mp hH).1
  obtain ⟨ηc, γ, hηc, hγ_ana, hγ0, hrest⟩ :=
    uhf_gs_rhf_and_real_general hNb h V Φ₀ hε_mono.injective hdiag
  have hhc : matConj h = h := matConj_eq_self_of_orthogonalToUnitary_diag hdiag
  have hh : h.IsHermitian := isHermitian_of_orthogonalToUnitary_diag hdiag
  let Hc : ℝ → Matrix (Fin Nb) (Fin Nb) ℂ := fun η ↦ rhfFockMatrix h V η (γ η).1
  let H_real : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ := fun η ↦ symReCLM Nb (Hc η)
  have hH_symm : ∀ η, (H_real η)ᵀ = H_real η := fun η ↦ by
    ext p q
    rw [Matrix.transpose_apply]
    dsimp only [H_real, symReCLM]
    simp [Matrix.transpose_apply, add_comm]
  have hb_J : AnalyticAt ℝ (fun η ↦ coulombMatrix V (γ η).1) 0 := by
    have heq : (fun η ↦ coulombMatrix V (γ η).1) = fun η ↦ coulombCLM V (γ η).1 :=
      funext fun η ↦ (coulombCLM_apply V _).symm
    rw [heq]; exact ((coulombCLM V).analyticAt _).comp hγ_ana
  have hb_K : AnalyticAt ℝ (fun η ↦ exchangeMatrix V (γ η).1) 0 := by
    have heq : (fun η ↦ exchangeMatrix V (γ η).1) = fun η ↦ exchangeCLM V (γ η).1 :=
      funext fun η ↦ (exchangeCLM_apply V _).symm
    rw [heq]; exact ((exchangeCLM V).analyticAt _).comp hγ_ana
  have hJc_ana : AnalyticAt ℝ (fun η ↦ (2 * η) • coulombMatrix V (γ η).1) 0 :=
    (analyticAt_const.mul analyticAt_id).smul hb_J
  have hKc_ana : AnalyticAt ℝ (fun η ↦ η • exchangeMatrix V (γ η).1) 0 :=
    analyticAt_id.smul hb_K
  have hHc_ana : AnalyticAt ℝ Hc 0 := by
    have heq : Hc = fun η ↦ h + (2 * η) • coulombMatrix V (γ η).1 -
        η • exchangeMatrix V (γ η).1 := funext fun η ↦ rhfFockMatrix_def h V η (γ η).1
    rw [heq]; exact (analyticAt_const.add hJc_ana).sub hKc_ana
  have hH_ana : AnalyticAt ℝ H_real 0 := ((symReCLM Nb).analyticAt _).comp hHc_ana
  have hHc_real : ∀ η ∈ Set.Ioo (-ηc) ηc, (H_real η).map Complex.ofReal = Hc η := fun η hη ↦ by
    have hHer := uhfFockAlpha_isHermitian hh V η (γ η).isHermitian (γ η).isHermitian
    rw [uhfFockAlpha_diag_eq_rhfFockMatrix] at hHer
    exact ofReal_re_eq_of_isHermitian_matConj hHer
      (matConj_rhfFockMatrix hhc V η (hrest η hη).1)
  have hH0_complex : (H_real 0).map Complex.ofReal = h := by
    simpa [Hc, rhfFockMatrix_def] using hHc_real 0 ⟨neg_lt_zero.mpr hηc, hηc⟩
  have hH0 : Φ₀.1ᵀ * H_real 0 * Φ₀.1 = Matrix.diagonal ε₀ := by
    have hd := congrArg (fun M : Matrix (Fin Nb) (Fin Nb) ℂ ↦ M.map Complex.re) hdiag
    have hl : ((orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1).map Complex.re =
        Φ₀.1ᵀ * H_real 0 * Φ₀.1 := by
      rw [← hH0_complex]
      ext p q
      simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        coe_orthogonalToUnitary, Matrix.transpose_apply, RCLike.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [hl] at hd
    exact hd.trans (by ext p q; by_cases hpq : p = q <;> simp [hpq])
  have hΦ₀ : Φ₀.1 * Φ₀.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin Nb) ℝ).mp Φ₀.2
  obtain ⟨δb, hδb, ε, Φ, hε_ana, hΦ_ana, hε0, hΦ0, hΦ_props, hDeriv⟩ :=
    exists_analytic_realSymm_eigenbasis H_real hH_ana hH_symm Φ₀.1 hΦ₀ ε₀ hH0 hε_mono
  have hγ_near := commute_projector_eq_diag_of_near hdim H_real Φ₀.1 ε Φ
    ((hΦ_ana 0 (Metric.mem_ball_self hδb)).continuousAt) hΦ0
    (Metric.eventually_nhds_iff.mpr ⟨δb, hδb, fun η hη ↦ (hΦ_props η hη).1⟩)
    (Metric.eventually_nhds_iff.mpr ⟨δb, hδb, fun η hη ↦ (hΦ_props η hη).2.1⟩)
    (Metric.eventually_nhds_iff.mpr ⟨δb, hδb, fun η hη ↦ (hΦ_props η hη).2.2⟩)
    (fun η ↦ (γ η).1) hγ_ana.continuousAt (.of_forall fun η ↦ (γ η).mul_self)
    (by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hηc) hηc] with η hη
      have hc := (hrest η hη).2.1
      rw [commutator_def, sub_eq_zero] at hc
      rwa [hHc_real η hη])
    (by
      rw [hγ0, coe_orthogonalToUnitary, subsetProjector_occBelow hdim, coe_ghfAufbauProjector]
      congr 1
      ext p q; simp [Matrix.star_apply, RCLike.star_def])
  obtain ⟨δγ_ana, hδγ_ana, hγ_ball_ana⟩ := hγ_ana.exists_ball_analyticOnNhd
  obtain ⟨δ_near, hδ_near, hγ_ball_near⟩ := Metric.mem_nhds_iff.mp hγ_near
  let δ := min (min δb ηc) (min δγ_ana δ_near)
  have hδ : 0 < δ := lt_min (lt_min hδb hηc) (lt_min hδγ_ana hδ_near)
  let D : Matrix (Fin Nb) (Fin Nb) ℂ :=
    (2 : ℝ) • coulombMatrix V (γ 0).1 - exchangeMatrix V (γ 0).1
  have hHd_ij : ∀ p q : Fin Nb, HasDerivAt (fun η ↦ Hc η p q) (D p q) 0 := fun p q ↦ by
    have dc2 : HasDerivAt (fun η : ℝ ↦ ((2 * η : ℝ) : ℂ)) 2 0 := by
      have d2 : HasDerivAt (fun η : ℝ ↦ 2 * η) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 d2
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using h
    have dc1 : HasDerivAt (fun η : ℝ ↦ (η : ℂ)) 1 0 := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
      rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at h
      exact h
    have dj : HasDerivAt (fun η ↦ coulombMatrix V (γ η).1 p q)
        (deriv (fun η ↦ coulombMatrix V (γ η).1 p q) 0) 0 :=
      (analyticAt_matrix_iff.mp hb_J p q).differentiableAt.hasDerivAt
    have dk : HasDerivAt (fun η ↦ exchangeMatrix V (γ η).1 p q)
        (deriv (fun η ↦ exchangeMatrix V (γ η).1 p q) 0) 0 :=
      (analyticAt_matrix_iff.mp hb_K p q).differentiableAt.hasDerivAt
    have hJd : HasDerivAt (fun η : ℝ ↦ ((2 * η : ℝ) : ℂ) * coulombMatrix V (γ η).1 p q)
        (2 * coulombMatrix V (γ 0).1 p q) 0 := by
      simpa [zero_mul] using dc2.fun_mul dj
    have hKd : HasDerivAt (fun η : ℝ ↦ (η : ℂ) * exchangeMatrix V (γ η).1 p q)
        (exchangeMatrix V (γ 0).1 p q) 0 := by
      simpa [zero_mul] using dc1.fun_mul dk
    have heq : (fun η ↦ Hc η p q) = fun η ↦ h p q +
        ((2 * η : ℝ) : ℂ) * coulombMatrix V (γ η).1 p q -
        (η : ℂ) * exchangeMatrix V (γ η).1 p q := funext fun η ↦ by
      simp [Hc, rhfFockMatrix_def, Complex.real_smul]
    rw [heq]
    have hsub := ((hasDerivAt_const 0 (h p q)).fun_add hJd).fun_sub hKd
    simpa [D, Complex.real_smul] using hsub
  let H' : Matrix (Fin Nb) (Fin Nb) ℝ := symReCLM Nb D
  have hHd_real : HasDerivAt H_real H' 0 := by
    refine hasDerivAt_matrix_iff.mpr fun p q ↦ ?_
    have hhalf := ((hHd_ij p q).fun_add (hHd_ij q p)).const_mul (1 / 2 : ℂ)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hhalf
    have h12 : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; rfl
    simpa [H_real, H', symReCLM, Function.comp_def, Complex.reCLM_apply, h12,
      Complex.re_ofReal_mul, Complex.add_re, mul_add] using hre
  refine ⟨δ, hδ, γ, ε, Φ, hγ_ball_ana.mono (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _))),
    hε_ana.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))),
    hΦ_ana.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))),
    hε0, hΦ0, fun η hη ↦ ?_, fun p ↦ ?_⟩
  · have hηb : η ∈ Metric.ball 0 δb :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hη
    have hηc' : η ∈ Set.Ioo (-ηc) ηc := by
      have hη_c := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hη
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη_c
      exact abs_lt.mp hη_c
    have hηn : η ∈ Metric.ball 0 δ_near :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hη
    obtain ⟨hPo, hPd, hEm⟩ := hΦ_props η hηb
    obtain ⟨hrc, hcr, hcα, hcβ, _⟩ := hrest η hηc'
    refine ⟨hPo, hEm, hrc, hγ_ball_near hηn, ?_, hcr, hcα, hcβ⟩
    have hPd_c : ((Φ η)ᵀ * H_real η * Φ η).map Complex.ofReal =
        Matrix.diagonal fun p ↦ (ε η p : ℂ) := by
      rw [hPd]; ext r s; by_cases hrs : r = s <;> simp [hrs]
    change Hc η = _
    rw [← hHc_real η hηc', ← hPd_c]
    ext a b
    have hmm : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℝ,
        (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := fun A B ↦ by
      ext r s; simp [Matrix.mul_apply]
    have hPhiT : (Φ η).map Complex.ofReal * (Φ η)ᵀ.map Complex.ofReal = 1 := by
      rw [← hmm, hPo]; ext r s; simp only [Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    symm
    calc ((Φ η).map Complex.ofReal * ((Φ η)ᵀ * H_real η * Φ η).map Complex.ofReal *
          (Φ η)ᵀ.map Complex.ofReal) a b
        = (((Φ η).map Complex.ofReal * (Φ η)ᵀ.map Complex.ofReal) * (H_real η).map Complex.ofReal *
            ((Φ η).map Complex.ofReal * (Φ η)ᵀ.map Complex.ofReal)) a b := by
          simp only [hmm, Matrix.mul_assoc]
      _ = ((H_real η).map Complex.ofReal) a b := by rw [hPhiT, Matrix.one_mul, Matrix.mul_one]
  · have hd := hDeriv p H' hHd_real
    have hγ0_real : matConj (γ 0).1 = (γ 0).1 :=
      (hrest 0 ⟨neg_lt_zero.mpr hηc, hηc⟩).1
    have hD_herm : D.IsHermitian :=
      (isHermitian_real_smul 2 (coulombMatrix_isHermitian V (γ 0).isHermitian)).sub
        (exchangeMatrix_isHermitian V (γ 0).isHermitian)
    have hD_conj : matConj D = D := by
      have hJc : matConj (coulombMatrix V (γ 0).1) = coulombMatrix V (γ 0).1 := by
        rw [matConj_coulombMatrix, hγ0_real]
      have hKc : matConj (exchangeMatrix V (γ 0).1) = exchangeMatrix V (γ 0).1 := by
        rw [matConj_exchangeMatrix, hγ0_real]
      ext r s
      have h1 := congrFun (congrFun hJc r) s
      have h2 := congrFun (congrFun hKc r) s
      simp only [matConj_def, Matrix.map_apply] at h1 h2 ⊢
      simp only [D, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
        map_sub, map_mul, Complex.conj_ofReal, h1, h2]
    have hH'_c : H'.map Complex.ofReal = D :=
      ofReal_re_eq_of_isHermitian_matConj hD_herm hD_conj
    have hconj : ((Φ₀.1ᵀ * H' * Φ₀.1) p p : ℂ) =
        ((orthogonalToUnitary Φ₀).1ᴴ * D * (orthogonalToUnitary Φ₀).1) p p := by
      rw [← hH'_c]; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, coe_orthogonalToUnitary]
    have h0sub : (orthogonalToUnitary Φ₀).1ᴴ * (γ 0).1 * (orthogonalToUnitary Φ₀).1 =
        (subsetProjector ⟨occBelow Np Nb, card_occBelow hNb⟩).1 := by
      rw [hγ0, coe_subsetProjector]
      have hU2 : star (orthogonalToUnitary Φ₀).1 * (orthogonalToUnitary Φ₀).1 = 1 :=
        Matrix.mem_unitaryGroup_iff'.1 (orthogonalToUnitary Φ₀).2
      rw [← Matrix.star_eq_conjTranspose (orthogonalToUnitary Φ₀).1]
      simp only [Matrix.mul_assoc]
      rw [hU2, Matrix.mul_one, ← Matrix.mul_assoc (star (orthogonalToUnitary Φ₀).1), hU2,
        Matrix.one_mul]
    have hcoul : (orthogonalToUnitary Φ₀).1ᴴ * ((2 : ℝ) • coulombMatrix V (γ 0).1 -
        exchangeMatrix V (γ 0).1) * (orthogonalToUnitary Φ₀).1 =
        (2 : ℝ) • coulombMatrix V' (subsetProjector ⟨occBelow Np Nb, card_occBelow hNb⟩).1 -
          exchangeMatrix V' (subsetProjector ⟨occBelow Np Nb, card_occBelow hNb⟩).1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        coulombMatrix_conj_orthogonal Φ₀ V (γ 0).1,
        exchangeMatrix_conj_orthogonal Φ₀ V (γ 0).1, h0sub]
    rw [hcoul] at hconj
    have hent : ((2 : ℝ) • coulombMatrix V'
          (subsetProjector ⟨occBelow Np Nb, card_occBelow hNb⟩).1 -
          exchangeMatrix V' (subsetProjector ⟨occBelow Np Nb, card_occBelow hNb⟩).1) p p =
        ((∑ j ∈ occBelow Np Nb, (V'.antisym p p j j + V' p p j j) : ℝ) : ℂ) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
        smul_eq_mul, coulombMatrix_apply, exchangeMatrix_apply, coe_subsetProjector,
        Matrix.diagonal_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter, TwoElectronIntegrals.antisym_apply]
      push_cast
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hent, Complex.ofReal_inj] at hconj
    rwa [← hconj]

end AnalyticRHFFrame

/-! ### 2. Intrinsic RHF Hessian, Tangent Conjugation, and Trace Helpers -/

section TangentFrameAndTraceHelpers

theorem unitary_conjTranspose_mul_conj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : U.1ᴴ * (U.1 * M * star U.1) * U.1 = M := by
  have h := Matrix.mem_unitaryGroup_iff'.1 U.2
  rw [← Matrix.star_eq_conjTranspose U.1]
  simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_one, ← Matrix.mul_assoc _ U.1 M, h, Matrix.one_mul]

theorem ghfAufbauProjector_eq_one_conj_one {N m Nb : ℕ} (hdim : N + m = Nb) :
    (ghfAufbauProjector hdim).1 =
      (1 : Matrix.unitaryGroup (Fin Nb) ℂ).1 * blockProj N m hdim *
        star (1 : Matrix.unitaryGroup (Fin Nb) ℂ).1 := by
  simp [coe_ghfAufbauProjector]

theorem conjTranspose_single_one_eq {N m : ℕ} (i : Fin N) (a : Fin m) :
    (Matrix.single i a (1 : ℂ))ᴴ = Matrix.single a i 1 := by
  ext r s; simp [Matrix.single_apply, and_comm]

theorem ghfBasisU_eq_tangentBlockEquiv {N m Nb : ℕ} (hdim : N + m = Nb) (p : Fin N × Fin m) :
    ghfBasisU hdim p =
      grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj_one hdim)
        ((1 / Real.sqrt 2 : ℂ) • Matrix.single p.1 p.2 1) := by
  ext1
  rw [coe_ghfBasisU, coe_grassmannTangentBlockEquiv_apply, Matrix.UnitaryGroup.one_val,
    Matrix.one_mul, star_one, Matrix.mul_one, Matrix.conjTranspose_smul, RCLike.star_def,
    show (1 / (Real.sqrt 2 : ℂ)) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) by push_cast; rfl,
    Complex.conj_ofReal, conjTranspose_single_one_eq]

/-- Intrinsic Riemannian Hessian of the RHF energy on `T_\gamma \mathrm{Gr}(N_p, N_b)`. -/
def rhfHessian {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γ : GrassmannProjector Np Nb)
    (Q : grassmannTangentSpace γ) : grassmannTangentSpace γ :=
  let H := rhfFockMatrix h V η γ.1
  let hH : H.IsHermitian := by
    simpa [H, ← uhfFockAlpha_diag_eq_rhfFockMatrix] using
      uhfFockAlpha_isHermitian hh V η γ.isHermitian γ.isHermitian
  grassmannHessian γ H hH
    (fun M ↦ η • ((2 : ℝ) • coulombMatrix V M - exchangeMatrix V M))
    (fun Q' ↦ isHermitian_real_smul η
      ((isHermitian_real_smul 2 (coulombMatrix_isHermitian V
          (grassmannTangentSpace.isHermitian Q'))).sub
        (exchangeMatrix_isHermitian V (grassmannTangentSpace.isHermitian Q')))) Q

@[simp]
theorem coe_rhfHessian {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γ : GrassmannProjector Np Nb)
    (Q : grassmannTangentSpace γ) :
    (rhfHessian h hh V η γ Q : Matrix (Fin Nb) (Fin Nb) ℂ) =
      commutator γ.1 (commutator Q.1 (rhfFockMatrix h V η γ.1)) +
        grassmannProj γ (η • ((2 : ℝ) • coulombMatrix V Q.1 - exchangeMatrix V Q.1)) := by
  rw [rhfHessian]; rfl

theorem uhfHessian_diag_eq_rhfHessian {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) (η : ℝ) (γ : GrassmannProjector Np Nb)
    (Q : grassmannTangentSpace γ) :
    uhfHessian h hh V η γ γ (Q, Q) = (rhfHessian h hh V η γ Q, rhfHessian h hh V η γ Q) := by
  ext1 <;> ext1 <;> simp only [coe_uhfHessian_fst, coe_uhfHessian_snd, coe_rhfHessian,
    uhfFockAlpha_diag_eq_rhfFockMatrix, uhfFockBeta_diag_eq_rhfFockMatrix, ← two_smul ℝ Q.1,
    coulombMatrix_real_smul]

theorem analyticAt_V_transform {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    {Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ} (hΦ : AnalyticAt ℝ Φ 0) (p q r s : Fin Nb) :
    AnalyticAt ℝ (fun η ↦ V.transform (Φ η) p q r s) 0 := by
  simp_rw [TwoElectronIntegrals.transform_apply]
  let entryCLM : Fin Nb → Fin Nb → Matrix (Fin Nb) (Fin Nb) ℝ →L[ℝ] ℝ := fun i j ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have he : ∀ i j : Fin Nb, AnalyticAt ℝ (fun η ↦ Φ η i j) 0 := fun i j ↦
    ((entryCLM i j).analyticAt _).comp hΦ
  exact Finset.analyticAt_fun_sum _ fun κ _ ↦ Finset.analyticAt_fun_sum _ fun l _ ↦
    Finset.analyticAt_fun_sum _ fun μ _ ↦ Finset.analyticAt_fun_sum _ fun ν _ ↦
      ((((he κ p).mul (he l q)).mul (he μ r)).mul (he ν s)).mul analyticAt_const

theorem single_block_eq_single_global_add {N m Nb : ℕ} (hdim : N + m = Nb)
    (c : ℂ) (i : Fin N) (a : Fin m) :
    blockMatrix hdim 0 (c • Matrix.single i a 1) (star c • Matrix.single a i 1) 0 =
      Matrix.single (blockSumEquiv hdim (Sum.inl i)) (blockSumEquiv hdim (Sum.inr a)) c +
        Matrix.single (blockSumEquiv hdim (Sum.inr a))
          (blockSumEquiv hdim (Sum.inl i)) (star c) := by
  ext p q
  obtain ⟨sp, rfl⟩ := (blockSumEquiv hdim).surjective p
  obtain ⟨sq, rfl⟩ := (blockSumEquiv hdim).surjective q
  simp only [blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.add_apply, Matrix.single_apply, (blockSumEquiv hdim).injective.eq_iff]
  rcases sp with i' | a' <;> rcases sq with j' | b'
  · simp
  · by_cases hi : i = i' <;> by_cases ha : a = b' <;> simp [hi, ha, eq_comm]
  · by_cases ha : a = a' <;> by_cases hi : i = j' <;> simp [ha, hi, eq_comm]
  · simp

private theorem trace_single_mul {Nb : ℕ} (p q : Fin Nb) (c : ℂ)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (Matrix.single p q c * M).trace = c * M q p := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single p (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Finset.sum_eq_single q (fun y _ hy ↦ by simp [hy.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

theorem trace_coulomb_single_mul_single {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (c₁ c₂ : ℂ) (i' a' j' b' : Fin Nb) :
    ((Matrix.single i' a' c₁ + Matrix.single a' i' (star c₁)) *
      coulombMatrix V (Matrix.single j' b' c₂ + Matrix.single b' j' (star c₂))).trace.re =
      4 * V a' i' j' b' * c₁.re * c₂.re := by
  have hcm : ∀ (p q : Fin Nb) (c : ℂ), coulombMatrix V (Matrix.single p q c) =
      Matrix.of fun r s ↦ (V r s q p : ℂ) * c := fun p q c ↦ by
    ext r s; simp only [coulombMatrix_apply, Matrix.of_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single q (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_single p (fun y _ hy ↦ by simp [hy.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
  rw [coulombMatrix_add, hcm, hcm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, trace_single_mul, trace_single_mul,
    trace_single_mul, trace_single_mul]
  simp only [Matrix.of_apply]
  have hv1 : V i' a' b' j' = V a' i' j' b' := by rw [V.symm_left, V.symm_right]
  have hv2 : V i' a' j' b' = V a' i' j' b' := V.symm_left i' a' j' b'
  have hv3 : V a' i' b' j' = V a' i' j' b' := V.symm_right a' i' b' j'
  rw [hv1, hv2, hv3]
  rw [show (c₁ * ((V a' i' j' b' : ℂ) * c₂) + c₁ * ((V a' i' j' b' : ℂ) * star c₂) +
      (star c₁ * ((V a' i' j' b' : ℂ) * c₂) + star c₁ * ((V a' i' j' b' : ℂ) * star c₂))).re =
      ((V a' i' j' b' : ℂ) * ((c₁ + star c₁) * (c₂ + star c₂))).re by ring_nf,
    Complex.star_def, Complex.add_conj, Complex.add_conj,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem trace_commutator_diagonal_single {N m Nb : ℕ} (hdim : N + m = Nb) (ε : Fin Nb → ℝ)
    (c₁ c₂ : ℂ) (i j : Fin N) (a b : Fin m) :
    let i' := blockSumEquiv hdim (Sum.inl i); let a' := blockSumEquiv hdim (Sum.inr a)
    let Q₁ := blockMatrix hdim 0 (c₁ • Matrix.single i a 1) (star c₁ • Matrix.single a i 1) 0
    let Q₂ := blockMatrix hdim 0 (c₂ • Matrix.single j b 1) (star c₂ • Matrix.single b j 1) 0
    (Q₁ * commutator (ghfAufbauProjector hdim).1
      (commutator Q₂ (Matrix.diagonal (fun p ↦ (ε p : ℂ))))).trace.re =
      ((ε a' - ε i') * (if i = j ∧ a = b then 1 else 0)) * (2 * (star c₁ * c₂).re) := by
  intro i' a' Q₁ Q₂
  let j' := blockSumEquiv hdim (Sum.inl j)
  let b' := blockSumEquiv hdim (Sum.inr b)
  have hD : Matrix.diagonal (fun p ↦ (ε p : ℂ)) =
      blockMatrix hdim (Matrix.diagonal fun k ↦ (ε (blockSumEquiv hdim (Sum.inl k)) : ℂ)) 0 0
        (Matrix.diagonal fun d ↦ (ε (blockSumEquiv hdim (Sum.inr d)) : ℂ)) := by
    ext p q
    obtain ⟨sp, rfl⟩ := (blockSumEquiv hdim).surjective p
    obtain ⟨sq, rfl⟩ := (blockSumEquiv hdim).surjective q
    simp only [blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.diagonal_apply, (blockSumEquiv hdim).injective.eq_iff]
    rcases sp with i₁ | a₁ <;> rcases sq with j₁ | b₁ <;> simp [Matrix.diagonal_apply]
  have hC : commutator (ghfAufbauProjector hdim).1
      (commutator Q₂ (Matrix.diagonal (fun p ↦ (ε p : ℂ)))) =
      blockMatrix hdim 0
        (((ε b' - ε j' : ℝ) : ℂ) • (c₂ • Matrix.single j b 1))
        (((ε b' - ε j' : ℝ) : ℂ) • (star c₂ • Matrix.single b j 1)) 0 := by
    rw [hD, coe_ghfAufbauProjector, blockProj_def, commutator_def, commutator_def]
    dsimp only [Q₂]
    rw [blockMatrix_mul, blockMatrix_mul, blockMatrix_sub, blockMatrix_mul, blockMatrix_mul,
      blockMatrix_sub]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, sub_zero, zero_sub,
      Matrix.one_mul, Matrix.mul_one, neg_sub]
    congr 1
    · ext x y; simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hxy : j = x ∧ b = y
      · rcases hxy with ⟨rfl, rfl⟩; simp [Complex.ofReal_sub, j', b']; ring
      · simp [hxy]
    · ext x y; simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hyx : b = x ∧ j = y
      · rcases hyx with ⟨rfl, rfl⟩; simp [Complex.ofReal_sub, j', b']; ring
      · simp [hyx]
  dsimp only [Q₁]
  rw [hC, single_block_eq_single_global_add hdim c₁ i a]
  simp only [smul_smul]
  have hstar : star (((ε b' - ε j' : ℝ) : ℂ) * c₂) = ((ε b' - ε j' : ℝ) : ℂ) * star c₂ := by
    simp [star_mul']
  rw [← hstar, single_block_eq_single_global_add hdim, Matrix.add_mul, Matrix.trace_add,
    trace_single_mul, trace_single_mul, hstar]
  simp only [Matrix.add_apply, Matrix.single_apply, (blockSumEquiv hdim).injective.eq_iff,
    reduceCtorEq, and_false, ↓reduceIte, add_zero, zero_add]
  by_cases hij : i = j <;> by_cases hab : a = b
  · subst hij; subst hab
    simp only [and_self, ↓reduceIte, mul_one]
    have hconj : c₁ * (((ε b' - ε j' : ℝ) : ℂ) * star c₂) =
        star (star c₁ * (((ε b' - ε j' : ℝ) : ℂ) * c₂)) := by
      simp [star_mul', mul_comm, mul_left_comm]
    have hre : (c₁ * (((ε b' - ε j' : ℝ) : ℂ) * star c₂) +
        star c₁ * (((ε b' - ε j' : ℝ) : ℂ) * c₂)).re =
        2 * ((ε b' - ε j') * (star c₁ * c₂).re) := by
      rw [hconj, Complex.star_def, add_comm, Complex.add_conj, Complex.ofReal_re,
        mul_left_comm (starRingEnd ℂ c₁), Complex.re_ofReal_mul]
    dsimp [a', i', b', j'] at hre ⊢; rw [hre]; ring
  · simp [hij, hab, Ne.symm hab]
  · simp [hij, hab, Ne.symm hij]
  · simp [hij, hab, Ne.symm hij]

theorem trace_ghfTwoBody_single_mul_single {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (c₁ c₂ : ℂ) (i' a' j' b' : Fin Nb) :
    ((Matrix.single i' a' c₁ + Matrix.single a' i' (star c₁)) *
      ghfTwoBodyMatrix V (Matrix.single j' b' c₂ + Matrix.single b' j' (star c₂))).trace.re =
      V.antisym a' i' j' b' * (2 * (star c₁ * c₂).re) +
        V.antisym a' i' b' j' * (2 * (c₁ * c₂).re) := by
  have hgm : ∀ (p q : Fin Nb) (c : ℂ), ghfTwoBodyMatrix V (Matrix.single p q c) =
      Matrix.of fun r s ↦ (V.antisym r s q p : ℂ) * c := fun p q c ↦ by
    ext r s; simp only [ghfTwoBodyMatrix_apply, Matrix.of_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single q (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_single p (fun y _ hy ↦ by simp [hy.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
  rw [ghfTwoBodyMatrix_add, hgm, hgm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, trace_single_mul, trace_single_mul,
    trace_single_mul, trace_single_mul]
  simp only [Matrix.of_apply, V.antisym_swap_both a' i' j' b',
    V.antisym_swap_both a' i' b' j']
  have hre1 : (c₁ * ((V.antisym a' i' j' b' : ℂ) * star c₂) +
      star c₁ * ((V.antisym a' i' j' b' : ℂ) * c₂)).re =
      V.antisym a' i' j' b' * (2 * (star c₁ * c₂).re) := by
    have hc : c₁ * ((V.antisym a' i' j' b' : ℂ) * star c₂) +
        star c₁ * ((V.antisym a' i' j' b' : ℂ) * c₂) =
        (V.antisym a' i' j' b' : ℂ) * (star c₁ * c₂ + star (star c₁ * c₂)) := by
      simp [star_mul']; ring
    rw [hc, Complex.star_def, Complex.add_conj, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hre2 : (c₁ * ((V.antisym a' i' b' j' : ℂ) * c₂) +
      star c₁ * ((V.antisym a' i' b' j' : ℂ) * star c₂)).re =
      V.antisym a' i' b' j' * (2 * (c₁ * c₂).re) := by
    have hc : c₁ * ((V.antisym a' i' b' j' : ℂ) * c₂) +
        star c₁ * ((V.antisym a' i' b' j' : ℂ) * star c₂) =
        (V.antisym a' i' b' j' : ℂ) * (c₁ * c₂ + star (c₁ * c₂)) := by
      simp [star_mul']; ring
    rw [hc, Complex.star_def, Complex.add_conj, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [show (c₁ * ((V.antisym a' i' b' j' : ℂ) * c₂) + c₁ * ((V.antisym a' i' j' b' : ℂ) * star c₂) +
      (star c₁ * ((V.antisym a' i' j' b' : ℂ) * c₂) +
        star c₁ * ((V.antisym a' i' b' j' : ℂ) * star c₂))).re =
      (c₁ * ((V.antisym a' i' j' b' : ℂ) * star c₂) +
        star c₁ * ((V.antisym a' i' j' b' : ℂ) * c₂) +
      (c₁ * ((V.antisym a' i' b' j' : ℂ) * c₂) +
        star c₁ * ((V.antisym a' i' b' j' : ℂ) * star c₂))).re by ring_nf,
    Complex.add_re, hre1, hre2]

/-- Linear-isometric conjugation of Grassmann tangent vectors by `U \in U(N_b)` sending
`ghfAufbauProjector hdim` to `γ`. -/
@[expose] def tangentConjEquiv {Np m Nb : ℕ} {hdim : Np + m = Nb}
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) {γ : GrassmannProjector Np Nb}
    (hγ : γ.1 = U.1 * (ghfAufbauProjector hdim).1 * star U.1) :
    grassmannTangentSpace (ghfAufbauProjector hdim) ≃ₗ[ℝ] grassmannTangentSpace γ where
  toFun Q := ⟨U.1 * Q.1 * star U.1, by
    have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
    have hstar : (star U.1)ᴴ = U.1 := by rw [← Matrix.star_eq_conjTranspose, star_star]
    rw [mem_grassmannTangentSpace_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hstar,
        ← Matrix.star_eq_conjTranspose U.1, grassmannTangentSpace.conjTranspose_eq Q,
        Matrix.mul_assoc]
    · have h1 : γ.1 * (U.1 * Q.1 * star U.1) =
          U.1 * ((ghfAufbauProjector hdim).1 * Q.1) * star U.1 := by
        rw [hγ]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U.1) U.1, hU2,
          Matrix.one_mul]
      have h2 : (U.1 * Q.1 * star U.1) * γ.1 =
          U.1 * (Q.1 * (ghfAufbauProjector hdim).1) * star U.1 := by
        rw [hγ]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U.1) U.1, hU2, Matrix.one_mul]
      rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add,
        grassmannTangentSpace.proj_mul_add_mul_proj Q]⟩
  map_add' Q₁ Q₂ := by ext1; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Q := by
    ext1
    change U.1 * (c • Q.1) * star U.1 = c • (U.1 * Q.1 * star U.1)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  invFun Q := ⟨star U.1 * Q.1 * U.1, by
    have hU1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
    have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
    have hstar : (star U.1)ᴴ = U.1 := by rw [← Matrix.star_eq_conjTranspose, star_star]
    rw [mem_grassmannTangentSpace_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        ← Matrix.star_eq_conjTranspose U.1, grassmannTangentSpace.conjTranspose_eq Q,
        hstar, Matrix.mul_assoc]
    · have hγ' : (ghfAufbauProjector hdim).1 = star U.1 * γ.1 * U.1 := by
        rw [hγ]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U.1) U.1, hU2,
          Matrix.one_mul, Matrix.mul_one]
      have h1 : (ghfAufbauProjector hdim).1 * (star U.1 * Q.1 * U.1) =
          star U.1 * (γ.1 * Q.1) * U.1 := by
        rw [hγ']; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U.1 (star U.1), hU1, Matrix.one_mul]
      have h2 : (star U.1 * Q.1 * U.1) * (ghfAufbauProjector hdim).1 =
          star U.1 * (Q.1 * γ.1) * U.1 := by
        rw [hγ']; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U.1 (star U.1), hU1, Matrix.one_mul]
      rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add,
        grassmannTangentSpace.proj_mul_add_mul_proj Q]⟩
  left_inv Q := by
    ext1
    have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
    change star U.1 * (U.1 * Q.1 * star U.1) * U.1 = Q.1
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star U.1) U.1, hU2, Matrix.one_mul,
      Matrix.mul_one]
  right_inv Q := by
    ext1
    have hU1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
    change U.1 * (star U.1 * Q.1 * U.1) * star U.1 = Q.1
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.1 (star U.1), hU1, Matrix.one_mul,
      Matrix.mul_one]

@[simp]
theorem coe_tangentConjEquiv {Np m Nb : ℕ} {hdim : Np + m = Nb}
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) {γ : GrassmannProjector Np Nb}
    (hγ : γ.1 = U.1 * (ghfAufbauProjector hdim).1 * star U.1)
    (Q : grassmannTangentSpace (ghfAufbauProjector hdim)) :
    (tangentConjEquiv U hγ Q : Matrix (Fin Nb) (Fin Nb) ℂ) = U.1 * Q.1 * star U.1 := by rfl

theorem grassmannMetric_tangentConjEquiv {Np m Nb : ℕ} {hdim : Np + m = Nb}
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) {γ : GrassmannProjector Np Nb}
    (hγ : γ.1 = U.1 * (ghfAufbauProjector hdim).1 * star U.1)
    (Q₁ Q₂ : grassmannTangentSpace (ghfAufbauProjector hdim)) :
    grassmannMetric γ (tangentConjEquiv U hγ Q₁) (tangentConjEquiv U hγ Q₂) =
      grassmannMetric (ghfAufbauProjector hdim) Q₁ Q₂ := by
  have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  rw [grassmannMetric_eq_trace, grassmannMetric_eq_trace, coe_tangentConjEquiv,
    coe_tangentConjEquiv]
  congr 1
  calc ((U.1 * Q₁.1 * star U.1) * (U.1 * Q₂.1 * star U.1)).trace
      = (U.1 * (Q₁.1 * (star U.1 * U.1) * Q₂.1) * star U.1).trace := by
        simp only [Matrix.mul_assoc]
    _ = (U.1 * (Q₁.1 * Q₂.1) * star U.1).trace := by rw [hU2, Matrix.mul_one]
    _ = (star U.1 * (U.1 * (Q₁.1 * Q₂.1))).trace := Matrix.trace_mul_comm _ _
    _ = (Q₁.1 * Q₂.1).trace := by rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]

end TangentFrameAndTraceHelpers

end Papers.arxiv_2506_16420

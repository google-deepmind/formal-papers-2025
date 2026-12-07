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
public import Papers.arxiv_2506_16420.CriticalPointUHFEnergies
public import Papers.arxiv_2506_16420.RHFFrame
public import Papers.arxiv_2506_16420.SpinlessFock
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Restricted FCI and Exact First-Order Equivalence with CP-RHF (Section 4.2)

Formalizes restricted full configuration interaction (`R-FCI`) built from doubly occupied Slater
determinants `configDet (S, S)` and proves that closed-shell `CP-RHF` critical branches coincide
with `R-FCI` excitation branches at both `0`-th and `1`-st order in `\eta` under Assumption `(H)`
(`LR_Kahler_v2.tex` Section 4.2, line 809) under standard Lean axioms.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.2
  (line 809).
-/

public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

/-! ### 1. Restricted FCI (R-FCI) on Doubly Occupied Slater Determinants -/

section RestrictedFCI

/-- Closed-shell doubly occupied Slater determinant `|S_\alpha S_\beta\rangle`. -/
def rDet {Np Nb : ℕ} (S : SpinlessConfig Np Nb) : FermionFockSpace Nb := configDet (S, S)

theorem rDet_def {Np Nb : ℕ} (S : SpinlessConfig Np Nb) : rDet S = configDet (S, S) := by rfl

/-- Dimension `\binom{N_b}{N_p}` of the restricted closed-shell FCI subspace. -/
abbrev rFciDim (Np Nb : ℕ) : ℕ := Fintype.card (SpinlessConfig Np Nb)

/-- Orthonormal basis of doubly occupied Slater determinants. -/
def rFciBasis (Np Nb : ℕ) (k : Fin (rFciDim Np Nb)) : FermionFockSpace Nb :=
  rDet ((spinlessConfigEquiv Np Nb).symm k)

theorem rFciBasis_def (Np Nb : ℕ) (k : Fin (rFciDim Np Nb)) :
    rFciBasis Np Nb k = rDet ((spinlessConfigEquiv Np Nb).symm k) := by rfl

@[simp]
theorem fockInner_rFciBasis (Np Nb : ℕ) (i j : Fin (rFciDim Np Nb)) :
    fockInner (rFciBasis Np Nb i) (rFciBasis Np Nb j) = if i = j then 1 else 0 := by
  rw [rFciBasis_def, rFciBasis_def, rDet_def, rDet_def, fockInner_configDet]
  refine if_congr ?_ rfl rfl
  simp only [Prod.ext_iff, and_self, (spinlessConfigEquiv Np Nb).symm.injective.eq_iff]

/-- Restricted closed-shell FCI subspace spanned by doubly occupied Slater determinants. -/
def rFciSubspace (Np Nb : ℕ) : Submodule ℂ (FermionFockSpace Nb) :=
  Submodule.span ℂ (Set.range (rFciBasis Np Nb))

theorem rFciSubspace_def (Np Nb : ℕ) :
    rFciSubspace Np Nb = Submodule.span ℂ (Set.range (rFciBasis Np Nb)) := by rfl

/-- Lift a coefficient vector in `EuclideanSpace ℂ (Fin (rFciDim Np Nb))` to `rFciSubspace`. -/
def rFciLift (Np Nb : ℕ) (v : EuclideanSpace ℂ (Fin (rFciDim Np Nb))) : FermionFockSpace Nb :=
  ∑ i, v.ofLp i • rFciBasis Np Nb i

theorem rFciLift_def (Np Nb : ℕ) (v : EuclideanSpace ℂ (Fin (rFciDim Np Nb))) :
    rFciLift Np Nb v = ∑ i, v.ofLp i • rFciBasis Np Nb i := by rfl

@[simp]
theorem rFciLift_single (Np Nb : ℕ) (i : Fin (rFciDim Np Nb)) :
    rFciLift Np Nb (EuclideanSpace.single i 1) = rFciBasis Np Nb i := by
  rw [rFciLift_def, Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

theorem rFciLift_mem (Np Nb : ℕ) (v : EuclideanSpace ℂ (Fin (rFciDim Np Nb))) :
    rFciLift Np Nb v ∈ rFciSubspace Np Nb := by
  rw [rFciLift_def, rFciSubspace_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem fockInner_rFciLift (Np Nb : ℕ) (v : EuclideanSpace ℂ (Fin (rFciDim Np Nb))) :
    fockInner (rFciLift Np Nb v) (rFciLift Np Nb v) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [rFciLift_def, fockInner_sum_left]
  simp_rw [fockInner_sum_right, fockInner_smul_left, fockInner_smul_right, fockInner_rFciBasis]
  have hrow : ∀ i : Fin (rFciDim Np Nb),
      (∑ j : Fin (rFciDim Np Nb),
        starRingEnd ℂ (v.ofLp i) * (v.ofLp j * if i = j then 1 else 0)) =
        ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
    rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [ite_true, mul_one]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
  simp_rw [hrow, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq]

/-- Matrix of the Galerkin-restricted R-FCI Hamiltonian in the `rFciBasis` basis. -/
def rFciMatrix (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) (η : ℝ) :
    Matrix (Fin (rFciDim Np Nb)) (Fin (rFciDim Np Nb)) ℂ :=
  Matrix.of fun i j ↦ fockInner (rFciBasis Np Nb i) (fockHamiltonian ε₀ V η (rFciBasis Np Nb j))

theorem rFciMatrix_def (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) : rFciMatrix Np ε₀ V η = Matrix.of fun i j ↦
      fockInner (rFciBasis Np Nb i) (fockHamiltonian ε₀ V η (rFciBasis Np Nb j)) := by rfl

@[simp]
theorem rFciMatrix_apply (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (i j : Fin (rFciDim Np Nb)) :
    rFciMatrix Np ε₀ V η i j =
      fockInner (rFciBasis Np Nb i) (fockHamiltonian ε₀ V η (rFciBasis Np Nb j)) := by rfl

theorem rFciMatrix_isHermitian (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) : (rFciMatrix Np ε₀ V η).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, rFciMatrix_apply, RCLike.star_def]
  rw [fockInner_conj_symm, fockInner_fockHamiltonian_left]

private def rAffineCLM (Np Nb : ℕ)
    (M₁ : Matrix (Fin (rFciDim Np Nb)) (Fin (rFciDim Np Nb)) ℂ) :
    ℝ →L[ℝ] Matrix (Fin (rFciDim Np Nb)) (Fin (rFciDim Np Nb)) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η ↦ (η : ℂ) • M₁
      map_add' := fun a b ↦ by push_cast; rw [add_smul]
      map_smul' := fun r a ↦ by simp [mul_smul] }

@[simp]
private theorem rAffineCLM_apply (Np Nb : ℕ)
    (M₁ : Matrix (Fin (rFciDim Np Nb)) (Fin (rFciDim Np Nb)) ℂ) (η : ℝ) :
    rAffineCLM Np Nb M₁ η = (η : ℂ) • M₁ := rfl

private theorem rFciMatrix_eq_affine (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    rFciMatrix Np ε₀ V η =
      (Matrix.of fun i j ↦ fockInner (rFciBasis Np Nb i) (fockOneBody ε₀ (rFciBasis Np Nb j))) +
        rAffineCLM Np Nb (Matrix.of fun i j ↦
          fockInner (rFciBasis Np Nb i) (fockTwoBody V (rFciBasis Np Nb j))) η := by
  ext i j
  simp only [rFciMatrix_apply, Matrix.add_apply, Matrix.of_apply, rAffineCLM_apply,
    Matrix.smul_apply, smul_eq_mul, fockHamiltonian_def, LinearMap.add_apply,
    LinearMap.smul_apply, fockInner_add_right, fockInner_smul_right]

theorem analyticAt_rFciMatrix (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) : AnalyticAt ℝ (rFciMatrix Np ε₀ V) 0 := by
  have heq : rFciMatrix Np ε₀ V = fun η ↦
      (Matrix.of fun i j ↦ fockInner (rFciBasis Np Nb i) (fockOneBody ε₀ (rFciBasis Np Nb j))) +
        rAffineCLM Np Nb (Matrix.of fun i j ↦
          fockInner (rFciBasis Np Nb i) (fockTwoBody V (rFciBasis Np Nb j))) η :=
    funext (rFciMatrix_eq_affine Np ε₀ V)
  rw [heq]; exact analyticAt_const.add ((rAffineCLM Np Nb _).analyticAt 0)

theorem hasDerivAt_rFciMatrix (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) :
    HasDerivAt (rFciMatrix Np ε₀ V)
      (Matrix.of fun i j ↦
        fockInner (rFciBasis Np Nb i) (fockTwoBody V (rFciBasis Np Nb j))) 0 := by
  let M₀ := Matrix.of fun i j ↦ fockInner (rFciBasis Np Nb i) (fockOneBody ε₀ (rFciBasis Np Nb j))
  let M₁ := Matrix.of fun i j ↦ fockInner (rFciBasis Np Nb i) (fockTwoBody V (rFciBasis Np Nb j))
  have h1 : rAffineCLM Np Nb M₁ 1 = M₁ := by change ((1 : ℝ) : ℂ) • M₁ = M₁; simp
  have hd : HasDerivAt (rAffineCLM Np Nb M₁) M₁ 0 := by
    have h := (rAffineCLM Np Nb M₁).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
    change HasDerivAt (rAffineCLM Np Nb M₁) (rAffineCLM Np Nb M₁ 1) 0 at h
    rwa [h1] at h
  have hsum := (hasDerivAt_const (0 : ℝ) M₀).fun_add hd
  rw [zero_add] at hsum
  have heq : rFciMatrix Np ε₀ V = fun η ↦ M₀ + rAffineCLM Np Nb M₁ η :=
    funext (rFciMatrix_eq_affine Np ε₀ V)
  rwa [← heq] at hsum

theorem rFciMatrix_zero (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) :
    rFciMatrix Np ε₀ V 0 = Matrix.diagonal fun i ↦
      ((2 * ∑ p ∈ ((spinlessConfigEquiv Np Nb).symm i).1, ε₀ p : ℝ) : ℂ) := by
  ext i j
  rw [rFciMatrix_apply, fockHamiltonian_def, LinearMap.add_apply, Complex.ofReal_zero, zero_smul,
    LinearMap.zero_apply, add_zero]
  simp_rw [rFciBasis_def, rDet_def]
  rw [fockOneBody_configDet, fockInner_smul_right]
  simp_rw [← rDet_def, ← rFciBasis_def]
  rw [fockInner_rFciBasis, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

theorem rFci_galerkin_of_eigenvector {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) (ε₀ : Fin Nb → ℝ)
    (η : ℝ) (E : ℂ) (v : EuclideanSpace ℂ (Fin (rFciDim Np Nb)))
    (hOrth : Φ * Φᵀ = 1)
    (hDiag : (Φᵀ.map Complex.ofReal) * h * (Φ.map Complex.ofReal) =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ))
    (heig : Matrix.toEuclideanLin (rFciMatrix Np ε₀ (V.transform Φ) η) v = E • v) :
    let Ψ := fockOrbitalTransform Φ (rFciLift Np Nb v)
    Ψ ∈ Submodule.map (fockOrbitalTransform Φ) (rFciSubspace Np Nb) ∧
      fockInner Ψ Ψ = ((‖v‖ ^ 2 : ℝ) : ℂ) ∧
      ∀ w ∈ Submodule.map (fockOrbitalTransform Φ) (rFciSubspace Np Nb),
        fockInner w (fockGeneralHamiltonian h V η Ψ) = E * fockInner w Ψ := by
  intro Ψ
  refine ⟨Submodule.mem_map_of_mem (rFciLift_mem Np Nb v), ?_, ?_⟩
  · exact (fockInner_fockOrbitalTransform Φ hOrth _ _).trans (fockInner_rFciLift Np Nb v)
  · intro w hw
    rw [Submodule.mem_map] at hw; obtain ⟨w₀, hw₀, rfl⟩ := hw
    have hcomm := LinearMap.congr_fun
      (fockGeneralHamiltonian_comp_orbitalTransform h V Φ ε₀ η hOrth hDiag) (rFciLift Np Nb v)
    change fockInner (fockOrbitalTransform Φ w₀)
        (fockGeneralHamiltonian h V η (fockOrbitalTransform Φ (rFciLift Np Nb v))) =
      E * fockInner (fockOrbitalTransform Φ w₀) (fockOrbitalTransform Φ (rFciLift Np Nb v))
    rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
      fockInner_fockOrbitalTransform Φ hOrth, fockInner_fockOrbitalTransform Φ hOrth]
    rw [rFciSubspace_def] at hw₀
    induction hw₀ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [rFciLift_def, map_sum, fockInner_sum_right, fockInner_sum_right]
      simp_rw [map_smul, fockInner_smul_right, fockInner_rFciBasis]
      have hL : (∑ x : Fin (rFciDim Np Nb),
          v.ofLp x * fockInner (rFciBasis Np Nb i)
            (fockHamiltonian ε₀ (V.transform Φ) η (rFciBasis Np Nb x))) = E * v.ofLp i := by
        simpa [Matrix.mulVec, dotProduct, mul_comm] using
          congrArg (fun z : EuclideanSpace ℂ (Fin (rFciDim Np Nb)) ↦ z.ofLp i) heig
      have hR : (∑ x : Fin (rFciDim Np Nb),
          v.ofLp x * (if i = x then (1 : ℂ) else 0)) = v.ofLp i := by
        rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj.symm])
          (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]; simp
      rw [hL, hR]
    | zero => simp [fockInner_zero_left]
    | add _ _ _ _ ih1 ih2 =>
      rw [fockInner_add_left, fockInner_add_left, ih1, ih2, mul_add]
    | smul c x _ ih =>
      rw [fockInner_smul_left, fockInner_smul_left, ih]; ring

/-- Analytic R-FCI excitation branches under Assumption `(H)` for every doubly occupied
configuration `S : SpinlessConfig Np Nb`. -/
theorem rFci_excitation_branches_general {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hNb : Np ≤ Nb) (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    (hdiag : (orthogonalToUnitary Φ).1ᴴ * h * (orthogonalToUnitary Φ).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    let V' := V.transform Φ.1
    ∃ δ > 0, ∃ E : SpinlessConfig Np Nb → ℝ → ℝ,
      ∃ c : SpinlessConfig Np Nb → ℝ → EuclideanSpace ℂ (Fin (rFciDim Np Nb)),
      ∃ Ψ : SpinlessConfig Np Nb → ℝ → FermionFockSpace Nb,
        (∀ S, AnalyticOnNhd ℝ (E S) (Metric.ball 0 δ) ∧
          AnalyticOnNhd ℝ (c S) (Metric.ball 0 δ)) ∧
        (∀ S η, Ψ S η = fockOrbitalTransform Φ.1 (rFciLift Np Nb (c S η))) ∧
        (∀ S, E S 0 = 2 * ∑ p ∈ S.1, ε₀ p) ∧
        (∀ S, Ψ S 0 = fockOrbitalTransform Φ.1 (rDet S)) ∧
        (∀ S, ∀ η ∈ Metric.ball 0 δ,
          Ψ S η ∈ Submodule.map (fockOrbitalTransform Φ.1) (rFciSubspace Np Nb) ∧
          fockInner (Ψ S η) (Ψ S η) = 1 ∧
          ∀ w ∈ Submodule.map (fockOrbitalTransform Φ.1) (rFciSubspace Np Nb),
            fockInner w (fockGeneralHamiltonian h V η (Ψ S η)) =
              (E S η : ℂ) * fockInner w (Ψ S η)) ∧
        (∀ S, HasDerivAt (fun η ↦ E S η - E ⟨occBelow Np Nb, card_occBelow hNb⟩ η)
          (cpUHFFirstOrderEnergy V' (S, S) -
            cpUHFFirstOrderEnergy V' (gsConfig hNb)) 0) := by
  classical
  intro V'
  have hOrth : Φ.1 * Φ.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin Nb) ℝ).mp Φ.2
  have hU_conj : (orthogonalToUnitary Φ).1ᴴ = Φ.1ᵀ.map Complex.ofReal := by
    ext p q; simp [coe_orthogonalToUnitary, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  have hDiag' : (Φ.1ᵀ.map Complex.ofReal) * h * (Φ.1.map Complex.ofReal) =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ) := by
    rw [hU_conj, coe_orthogonalToUnitary] at hdiag; exact hdiag
  let lam₀ : Fin (rFciDim Np Nb) → ℝ := fun k ↦
    2 * ∑ p ∈ ((spinlessConfigEquiv Np Nb).symm k).1, ε₀ p
  have hlam₀_inj : Function.Injective lam₀ := fun k₁ k₂ heq ↦ by
    dsimp only [lam₀] at heq
    have hsum : (∑ p ∈ ((spinlessConfigEquiv Np Nb).symm k₁).1, ε₀ p) =
        ∑ p ∈ ((spinlessConfigEquiv Np Nb).symm k₂).1, ε₀ p := by linarith
    have hsub := ((hasNonDegenerateOrbitalSums_iff Np Nb ε₀).mp hH).2
      ((spinlessConfigEquiv Np Nb).symm k₁).2 ((spinlessConfigEquiv Np Nb).symm k₂).2 hsum
    exact (spinlessConfigEquiv Np Nb).symm.injective (Subtype.ext hsub)
  have hbr : ∀ k : Fin (rFciDim Np Nb), ∃ δk > 0, ∃ Ek : ℝ → ℝ,
      ∃ ck : ℝ → EuclideanSpace ℂ (Fin (rFciDim Np Nb)),
      AnalyticOnNhd ℝ Ek (Metric.ball 0 δk) ∧ AnalyticOnNhd ℝ ck (Metric.ball 0 δk) ∧
      Ek 0 = lam₀ k ∧ ck 0 = EuclideanSpace.single k 1 ∧
      (∀ η ∈ Metric.ball 0 δk, ‖ck η‖ = 1 ∧
        Matrix.toEuclideanLin (rFciMatrix Np ε₀ V' η) (ck η) = (Ek η : ℂ) • ck η) ∧
      ∀ H' : Matrix (Fin (rFciDim Np Nb)) (Fin (rFciDim Np Nb)) ℂ,
        HasDerivAt (rFciMatrix Np ε₀ V') H' 0 → HasDerivAt Ek (H' k k).re 0 := fun k ↦
    exists_analytic_simple_eigenpair (rFciMatrix Np ε₀ V') (analyticAt_rFciMatrix Np ε₀ V')
      (rFciMatrix_isHermitian Np ε₀ V') lam₀ (rFciMatrix_zero Np ε₀ V') k
      (fun j hj ↦ hlam₀_inj.ne hj)
  choose δk hδk_pos Ek ck hEk_ana hck_ana hEk0 hck0 hEigk hDerivk using hbr
  rcases Nat.eq_zero_or_pos (rFciDim Np Nb) with hdim0 | hdim_pos
  · have hne_cfg : Nonempty (SpinlessConfig Np Nb) := ⟨⟨occBelow Np Nb, card_occBelow hNb⟩⟩
    have hpos : 0 < rFciDim Np Nb := @Fintype.card_pos (SpinlessConfig Np Nb) _ hne_cfg
    exact False.elim (Nat.not_lt_zero _ (hdim0 ▸ hpos))
  · have hne : (Finset.univ : Finset (Fin (rFciDim Np Nb))).Nonempty :=
      ⟨⟨0, hdim_pos⟩, Finset.mem_univ _⟩
    let δ := Finset.univ.inf' hne δk
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hδk_pos k
    have hδ_le : ∀ k, δ ≤ δk k := fun k ↦ Finset.inf'_le δk (Finset.mem_univ k)
    let E : SpinlessConfig Np Nb → ℝ → ℝ := fun S ↦ Ek (spinlessConfigEquiv Np Nb S)
    let c : SpinlessConfig Np Nb → ℝ → EuclideanSpace ℂ (Fin (rFciDim Np Nb)) := fun S ↦
      ck (spinlessConfigEquiv Np Nb S)
    let Ψ : SpinlessConfig Np Nb → ℝ → FermionFockSpace Nb := fun S η ↦
      fockOrbitalTransform Φ.1 (rFciLift Np Nb (c S η))
    have hd_val : ∀ S : SpinlessConfig Np Nb,
        HasDerivAt (E S) (cpUHFFirstOrderEnergy V' (S, S)) 0 := fun S ↦ by
      let k := spinlessConfigEquiv Np Nb S
      have hd := hDerivk k _ (hasDerivAt_rFciMatrix Np ε₀ V')
      simp only [Matrix.of_apply, k, rFciBasis_def, Equiv.symm_apply_apply, rDet_def] at hd
      rw [fockInner_configDet_fockTwoBody_self V' (S, S), Complex.ofReal_re] at hd
      simpa only [cpUHFFirstOrderEnergy_def] using hd
    refine ⟨δ, hδ, E, c, Ψ, fun S ↦ ⟨?_, ?_⟩, fun _ _ ↦ rfl, fun S ↦ ?_, fun S ↦ ?_,
      fun S η hη ↦ ?_, fun S ↦ ?_⟩
    · exact (hEk_ana _).mono (Metric.ball_subset_ball (hδ_le _))
    · exact (hck_ana _).mono (Metric.ball_subset_ball (hδ_le _))
    · simp [E, hEk0, lam₀]
    · simp [Ψ, c, hck0, rFciBasis_def]
    · obtain ⟨hn, he⟩ := hEigk (spinlessConfigEquiv Np Nb S) η
        (Metric.ball_subset_ball (hδ_le _) hη)
      obtain ⟨hmem, hnorm, hgal⟩ := rFci_galerkin_of_eigenvector h V Φ.1 ε₀ η (E S η : ℂ)
        (c S η) hOrth hDiag' he
      exact ⟨hmem, by rw [hnorm, hn]; norm_num, hgal⟩
    · have hgs := hd_val ⟨occBelow Np Nb, card_occBelow hNb⟩
      rw [← gsConfig_def hNb] at hgs
      exact (hd_val S).fun_sub hgs

end RestrictedFCI

/-! ### 2. CP-RHF Critical Points and Exact First-Order Equivalence with R-FCI -/

section CPRestrictedHF

/-- Restricted Hartree–Fock energy functional `E^{\mathrm{RHF}}_\eta(\gamma) =
E^{\mathrm{UHF}}_\eta(\gamma, \gamma)`. -/
def rhfEnergy {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb) (η : ℝ)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) : ℝ :=
  uhfEnergy h V η γ γ

theorem rhfEnergy_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    rhfEnergy h V η γ = uhfEnergy h V η γ γ := by rfl

theorem rhf_critical_iff_commutator_zero {Np Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) (η : ℝ) (γ : GrassmannProjector Np Nb) :
    commutator (rhfFockMatrix h V η γ.1) γ.1 = 0 ↔
      ∀ Q : grassmannTangentSpace γ, fderiv ℝ (rhfEnergy h V η) γ.1 Q.1 = 0 := by
  let diagCLM : Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ]
      Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ :=
    ContinuousLinearMap.prod (.id ℝ _) (.id ℝ _)
  have hfderiv : ∀ Q : grassmannTangentSpace γ,
      fderiv ℝ (rhfEnergy h V η) γ.1 Q.1 = 2 * (rhfFockMatrix h V η γ.1 * Q.1).trace.re := by
    intro Q
    have hdiag : HasFDerivAt (fun x : Matrix (Fin Nb) (Fin Nb) ℂ ↦ (x, x)) diagCLM γ.1 :=
      diagCLM.hasFDerivAt
    have h1 := (HasFDerivAt.comp
      (g := fun p : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
        uhfEnergy h V η p.1 p.2)
      (f := fun x : Matrix (Fin Nb) (Fin Nb) ℂ ↦ (x, x)) γ.1
      (hasFDerivAt_uhfEnergy h V η γ.1 γ.1) hdiag).fderiv
    have h2 := congrArg (fun L : Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] ℝ ↦ L Q.1) h1
    change fderiv ℝ (rhfEnergy h V η) γ.1 Q.1 =
      uhfEnergyDerivCLM h V η γ.1 γ.1 (Q.1, Q.1) at h2
    rw [h2, uhfEnergyDerivCLM_apply, uhfFockAlpha_diag_eq_rhfFockMatrix,
      uhfFockBeta_diag_eq_rhfFockMatrix]; ring
  let Hr := rhfFockMatrix h V η γ.1
  have hHr : Hr.IsHermitian := by
    simpa [Hr, ← uhfFockAlpha_diag_eq_rhfFockMatrix] using
      uhfFockAlpha_isHermitian hh V η γ.isHermitian γ.isHermitian
  let g := grassmannGrad γ Hr hHr
  have hg : ∀ Q : grassmannTangentSpace γ, grassmannMetric γ g Q = (Hr * Q.1).trace.re :=
    fun Q ↦ by
      rw [grassmannMetric_eq_trace, coe_grassmannGrad]
      have ho := grassmannProj_orthogonal γ Hr Q
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_eq_zero] at ho; exact ho.symm
  constructor
  · intro hc Q
    have hz : g = 0 := Subtype.ext (by
      rw [Submodule.coe_zero, coe_grassmannGrad, grassmann_critical_iff_commutator_zero]; exact hc)
    rw [hfderiv Q, ← hg Q, hz]; simp [grassmannMetric_def, grassmannHermitian_def]
  · intro hz
    have hg0 : g = 0 := by
      rw [← grassmannMetric_self_eq_zero_iff γ g, hg g]
      linarith [hfderiv g, hz g]
    rw [← grassmann_critical_iff_commutator_zero γ Hr]
    exact congrArg Subtype.val hg0

/-- Closed-shell CP-RHF branches match R-FCI at `0`-th and `1`-st order for every `S`. -/
theorem cpRHF_coincides_with_rFCI_general {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hNb : Np ≤ Nb) (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    (hdiag : (orthogonalToUnitary Φ).1ᴴ * h * (orthogonalToUnitary Φ).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    let U := orthogonalToUnitary Φ
    let V' := V.transform Φ.1
    ∃ (ηc : ℝ) (γ : SpinlessConfig Np Nb → ℝ → GrassmannProjector Np Nb)
      (δ : ℝ) (E_rFCI : SpinlessConfig Np Nb → ℝ → ℝ)
      (Ψ_rFCI : SpinlessConfig Np Nb → ℝ → FermionFockSpace Nb),
      0 < ηc ∧ 0 < δ ∧
      (∀ S, AnalyticAt ℝ (fun η ↦ (γ S η).1) 0) ∧
      (∀ S, γ S 0 = unitaryConjProj U (subsetProjector S)) ∧
      (∀ S, ∀ η ∈ Set.Ioo (-ηc) ηc,
        matConj (γ S η).1 = (γ S η).1 ∧
        commutator (rhfFockMatrix h V η (γ S η).1) (γ S η).1 = 0) ∧
      (∀ S, AnalyticAt ℝ (fun η ↦
          rhfEnergy h V η (γ S η).1 -
            rhfEnergy h V η (γ ⟨occBelow Np Nb, card_occBelow hNb⟩ η).1) 0) ∧
      (∀ S, AnalyticOnNhd ℝ (E_rFCI S) (Metric.ball 0 δ)) ∧
      (∀ S, Ψ_rFCI S 0 = fockOrbitalTransform Φ.1 (rDet S)) ∧
      (∀ S, ∀ η ∈ Metric.ball 0 δ,
        Ψ_rFCI S η ∈ Submodule.map (fockOrbitalTransform Φ.1) (rFciSubspace Np Nb) ∧
        fockInner (Ψ_rFCI S η) (Ψ_rFCI S η) = 1 ∧
        ∀ w ∈ Submodule.map (fockOrbitalTransform Φ.1) (rFciSubspace Np Nb),
          fockInner w (fockGeneralHamiltonian h V η (Ψ_rFCI S η)) =
            (E_rFCI S η : ℂ) * fockInner w (Ψ_rFCI S η)) ∧
      (∀ S, E_rFCI S 0 = 2 * ∑ p ∈ S.1, ε₀ p) ∧
      (∀ S, rhfEnergy h V 0 (γ S 0).1 = 2 * ∑ p ∈ S.1, ε₀ p) ∧
      (∀ S, HasDerivAt (fun η ↦ E_rFCI S η - E_rFCI ⟨occBelow Np Nb, card_occBelow hNb⟩ η)
          (cpUHFFirstOrderEnergy V' (S, S) - cpUHFFirstOrderEnergy V' (gsConfig hNb)) 0) ∧
      (∀ S, (rhfEnergy h V 0 (γ S 0).1 -
          rhfEnergy h V 0 (γ ⟨occBelow Np Nb, card_occBelow hNb⟩ 0).1) =
          E_rFCI S 0 - E_rFCI ⟨occBelow Np Nb, card_occBelow hNb⟩ 0) ∧
      (∀ S, HasDerivAt (fun η ↦ rhfEnergy h V η (γ S η).1 -
          rhfEnergy h V η (γ ⟨occBelow Np Nb, card_occBelow hNb⟩ η).1)
          (deriv (fun η ↦ E_rFCI S η - E_rFCI ⟨occBelow Np Nb, card_occBelow hNb⟩ η) 0) 0) := by
  intro U V'
  obtain ⟨ηc, γα, γβ, hηc, hana, h0, hreal, hrhf, hrest⟩ :=
    uhf_critical_branches_complete_general h V Φ
      ((hasNonDegenerateOrbitalSums_iff Np Nb ε₀).mp hH).1.injective hdiag
  obtain ⟨δ, hδ, E_rFCI, _, Ψ_rFCI, hE_ana, _, hE0, hΨ0, hΨ_gal, hd_rFCI⟩ :=
    rFci_excitation_branches_general h V Φ hNb hH hdiag
  let conjBack : Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ U.1ᴴ * M * U.1
        map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A ↦ by
          rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul,
            Matrix.smul_mul, ← RCLike.real_smul_eq_coe_smul (K := ℂ)] }
  let γ : SpinlessConfig Np Nb → ℝ → GrassmannProjector Np Nb := fun S η ↦ γα (S, S) η
  let S₀ : SpinlessConfig Np Nb := ⟨occBelow Np Nb, card_occBelow hNb⟩
  let γ₀ : SpinlessConfig Np Nb → ℝ → GrassmannProjector Np Nb := fun S η ↦
    unitaryConjProj U⁻¹ (γ S η)
  have hval : ∀ S η, (γ₀ S η).1 = conjBack (γ S η).1 := fun S η ↦ by
    dsimp only [γ₀, conjBack]; rw [coe_unitaryConjProj]
    change star U.1 * (γ S η).1 * star (star U.1) = U.1ᴴ * (γ S η).1 * U.1
    rw [star_star, ← Matrix.star_eq_conjTranspose]
  have h0₀ : ∀ S, (γ₀ S 0, γ₀ S 0) = uhfConfigProjector (S, S) := fun S ↦ by
    dsimp only [γ₀, γ]
    rw [show γα (S, S) 0 = unitaryConjProj U (subsetProjector S) from congrArg Prod.fst (h0 (S, S)),
      unitaryConjProj_cancel_inv, uhfConfigProjector_def]
  let D : Matrix (Fin Nb) (Fin Nb) ℂ := Matrix.diagonal fun p ↦ (ε₀ p : ℂ)
  have hE_eq : ∀ S η, rhfEnergy h V η (γ S η).1 =
      uhfEnergy D V' η (γ₀ S η).1 (γ₀ S η).1 := fun S η ↦ by
    have hconj : U.1ᴴ * (γ S η).1 * U.1 = (γ₀ S η).1 := (hval S η).symm
    rw [rhfEnergy_def, uhfEnergy_conj_orthogonal Φ h V η, hdiag, hconj]
  have hE_ana_rhf : ∀ S, AnalyticAt ℝ (fun η ↦ rhfEnergy h V η (γ S η).1) 0 := fun S ↦ by
    let F : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ → ℝ :=
      fun p ↦ uhfEnergy h V p.1 p.2.1 p.2.2
    let gp : ℝ → ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ :=
      fun η ↦ (η, (γ S η).1, (γ S η).1)
    have hF : AnalyticAt ℝ F (gp 0) := analyticAt_uhfEnergy_prod h V (gp 0)
    have hg : AnalyticAt ℝ gp 0 := analyticAt_id.prod ((hana (S, S)).1.prod (hana (S, S)).1)
    exact hF.comp hg
  have hE_deriv : ∀ S, HasDerivAt (fun η ↦ rhfEnergy h V η (γ S η).1)
      (cpUHFFirstOrderEnergy V' (S, S)) 0 := fun S ↦ by
    simp_rw [hE_eq]
    have hdiff₀ : DifferentiableAt ℝ (fun η ↦ (γ₀ S η).1) 0 := by
      rw [show (fun η ↦ (γ₀ S η).1) = fun η ↦ conjBack (γ S η).1 from funext (hval S)]
      exact ((conjBack.analyticAt _).comp (hana (S, S)).1).differentiableAt
    exact hasDerivAt_uhfEnergy_diag_branch ε₀ V' (S, S) (γ₀ S) (γ₀ S)
      hdiff₀ hdiff₀ (h0₀ S)
  have h0' : ∀ S, rhfEnergy h V 0 (γ S 0).1 = 2 * ∑ p ∈ S.1, ε₀ p := fun S ↦ by
    have hS0 := congrArg Prod.fst (h0₀ S)
    rw [hE_eq S 0, show γ₀ S 0 = (uhfConfigProjector (S, S)).1 from hS0,
      uhfConfigProjector_fst, uhfEnergy_zero_subsetProjector]; ring
  refine ⟨ηc, γ, δ, E_rFCI, Ψ_rFCI, hηc, hδ, fun S ↦ (hana (S, S)).1,
    fun S ↦ congrArg Prod.fst (h0 (S, S)), fun S η hη ↦ ?_,
    fun S ↦ (hE_ana_rhf S).sub (hE_ana_rhf S₀), fun S ↦ (hE_ana S).1, hΨ0, hΨ_gal,
    hE0, h0', hd_rFCI, fun S ↦ ?_, fun S ↦ ?_⟩
  · have hcrit := (hrest η hη).1 (S, S)
    have hαβ : γα (S, S) η = γβ (S, S) η := hrhf (S, S) rfl η hη
    refine ⟨(hreal (S, S) η hη).1, ?_⟩
    rw [← uhfFockAlpha_diag_eq_rhfFockMatrix]
    simpa [γ, hαβ] using hcrit.1
  · rw [h0' S, h0' S₀, hE0 S, hE0 S₀]
  · have hd := (hd_rFCI S).deriv
    rw [gsConfig_def hNb] at hd
    rw [hd]
    exact (hE_deriv S).fun_sub (hE_deriv S₀)

end CPRestrictedHF

end Papers.arxiv_2506_16420

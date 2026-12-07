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
public import Papers.arxiv_2506_16420.RHFFrame
public import Papers.arxiv_2506_16420.SymplecticBlockPerturbation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Response UHF Hessian `4 × 4` Block Diagonalization (Appendix A.3)

Formalization under standard Lean axioms of the canonical `4 N_p m × 4 N_p m` UHF Riemannian
Hessian block decomposition `symplecticMatrix4n (uhfHessianAPlus ...) (uhfHessianAMinus ...)`
in the orthonormal Darboux product basis `(E^{+α}, E^{+β}, E^{-α}, E^{-β})` at a real-analytic
RHF ground-state frame `(Φ, ε, γ)` (`LR_Kahler_v2.tex` Appendix A.3, lines 1080–1150).

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Appendix A.3
  (Eq. `eqn:matrix rep of Riemannian Hessian UHF`, lines 1080–1150).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix

section UHFHessianBlocks

/-- Product Riemannian metric on `T_γ Gr(Np, Nb) × T_γ Gr(Np, Nb)`. -/
def uhfMetric {Np Nb : ℕ} (γ : GrassmannProjector Np Nb)
    (u v : grassmannTangentSpace γ × grassmannTangentSpace γ) : ℝ :=
  grassmannMetric γ u.1 v.1 + grassmannMetric γ u.2 v.2

theorem uhfMetric_def {Np Nb : ℕ} (γ : GrassmannProjector Np Nb)
    (u v : grassmannTangentSpace γ × grassmannTangentSpace γ) :
    uhfMetric γ u v = grassmannMetric γ u.1 v.1 + grassmannMetric γ u.2 v.2 := by rfl

/-- Product symplectic form on `T_γ Gr(Np, Nb) × T_γ Gr(Np, Nb)`. -/
def uhfSymplectic {Np Nb : ℕ} (γ : GrassmannProjector Np Nb)
    (u v : grassmannTangentSpace γ × grassmannTangentSpace γ) : ℝ :=
  grassmannSymplectic γ u.1 v.1 + grassmannSymplectic γ u.2 v.2

theorem uhfSymplectic_def {Np Nb : ℕ} (γ : GrassmannProjector Np Nb)
    (u v : grassmannTangentSpace γ × grassmannTangentSpace γ) :
    uhfSymplectic γ u v = grassmannSymplectic γ u.1 v.1 + grassmannSymplectic γ u.2 v.2 := by rfl

/-- Diagonal occupied–virtual orbital energy gap matrix
`[E(ε)]_{ia,jb} = (ε_a - ε_i) δ_{ij} δ_{ab}`. -/
def uhfOrbitalGapMat {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ) :
    Matrix (Fin (Np * m)) (Fin (Np * m)) ℝ :=
  Matrix.diagonal fun k ↦
    let p := finProdFinEquiv.symm k
    ε (blockSumEquiv hdim (Sum.inr p.2)) - ε (blockSumEquiv hdim (Sum.inl p.1))

theorem uhfOrbitalGapMat_def {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ) :
    uhfOrbitalGapMat hdim ε = Matrix.diagonal fun k ↦
      let p := finProdFinEquiv.symm k
      ε (blockSumEquiv hdim (Sum.inr p.2)) - ε (blockSumEquiv hdim (Sum.inl p.1)) := by rfl

/-- `M_+` block (`[M_+]_{ia,jb} = (ai||jb) + (ia||jb)`). -/
def uhfCasidaMPlus {Np m Nb : ℕ} (hdim : Np + m = Nb) (V : TwoElectronIntegrals Nb) :
    Matrix (Fin (Np * m)) (Fin (Np * m)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv <| Matrix.of fun p q : Fin Np × Fin m ↦
    let i' := blockSumEquiv hdim (Sum.inl p.1)
    let a' := blockSumEquiv hdim (Sum.inr p.2)
    let j' := blockSumEquiv hdim (Sum.inl q.1)
    let b' := blockSumEquiv hdim (Sum.inr q.2)
    V.antisym a' i' j' b' + V.antisym a' i' b' j'

theorem uhfCasidaMPlus_def {Np m Nb : ℕ} (hdim : Np + m = Nb) (V : TwoElectronIntegrals Nb) :
    uhfCasidaMPlus hdim V =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.of fun p q : Fin Np × Fin m ↦
        let i' := blockSumEquiv hdim (Sum.inl p.1)
        let a' := blockSumEquiv hdim (Sum.inr p.2)
        let j' := blockSumEquiv hdim (Sum.inl q.1)
        let b' := blockSumEquiv hdim (Sum.inr q.2)
        V.antisym a' i' j' b' + V.antisym a' i' b' j') := by rfl

/-- `M_-` block (`[M_-]_{ia,jb} = (ai||jb) - (ia||jb)`). -/
def uhfCasidaMMinus {Np m Nb : ℕ} (hdim : Np + m = Nb) (V : TwoElectronIntegrals Nb) :
    Matrix (Fin (Np * m)) (Fin (Np * m)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv <| Matrix.of fun p q : Fin Np × Fin m ↦
    let i' := blockSumEquiv hdim (Sum.inl p.1)
    let a' := blockSumEquiv hdim (Sum.inr p.2)
    let j' := blockSumEquiv hdim (Sum.inl q.1)
    let b' := blockSumEquiv hdim (Sum.inr q.2)
    V.antisym a' i' j' b' - V.antisym a' i' b' j'

theorem uhfCasidaMMinus_def {Np m Nb : ℕ} (hdim : Np + m = Nb) (V : TwoElectronIntegrals Nb) :
    uhfCasidaMMinus hdim V =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.of fun p q : Fin Np × Fin m ↦
        let i' := blockSumEquiv hdim (Sum.inl p.1)
        let a' := blockSumEquiv hdim (Sum.inr p.2)
        let j' := blockSumEquiv hdim (Sum.inl q.1)
        let b' := blockSumEquiv hdim (Sum.inr q.2)
        V.antisym a' i' j' b' - V.antisym a' i' b' j') := by rfl

/-- Cross-spin Coulomb block `N` (`[N]_{ia,jb} = (ai|jb) + (ia|jb) = 2 (ai|jb)`). -/
def uhfCasidaN {Np m Nb : ℕ} (hdim : Np + m = Nb) (V : TwoElectronIntegrals Nb) :
    Matrix (Fin (Np * m)) (Fin (Np * m)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv <| Matrix.of fun p q : Fin Np × Fin m ↦
    let i' := blockSumEquiv hdim (Sum.inl p.1)
    let a' := blockSumEquiv hdim (Sum.inr p.2)
    let j' := blockSumEquiv hdim (Sum.inl q.1)
    let b' := blockSumEquiv hdim (Sum.inr q.2)
    2 * V a' i' j' b'

theorem uhfCasidaN_def {Np m Nb : ℕ} (hdim : Np + m = Nb) (V : TwoElectronIntegrals Nb) :
    uhfCasidaN hdim V =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.of fun p q : Fin Np × Fin m ↦
        let i' := blockSumEquiv hdim (Sum.inl p.1)
        let a' := blockSumEquiv hdim (Sum.inr p.2)
        let j' := blockSumEquiv hdim (Sum.inl q.1)
        let b' := blockSumEquiv hdim (Sum.inr q.2)
        2 * V a' i' j' b') := by rfl

/-- Upper `2 N_p m × 2 N_p m` real block `A_+^{\mathrm{UHF}}(\eta)` of the LR-UHF Hessian. -/
def uhfHessianAPlus {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    Matrix (Fin (Np * m) ⊕ Fin (Np * m)) (Fin (Np * m) ⊕ Fin (Np * m)) ℝ :=
  let A := uhfOrbitalGapMat hdim ε + η • uhfCasidaMPlus hdim V
  let C := η • uhfCasidaN hdim V
  Matrix.fromBlocks A C C A

theorem uhfHessianAPlus_def {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    uhfHessianAPlus hdim ε V η =
      Matrix.fromBlocks (uhfOrbitalGapMat hdim ε + η • uhfCasidaMPlus hdim V)
        (η • uhfCasidaN hdim V) (η • uhfCasidaN hdim V)
        (uhfOrbitalGapMat hdim ε + η • uhfCasidaMPlus hdim V) := by rfl

/-- Lower `2 N_p m × 2 N_p m` imaginary block `A_-^{\mathrm{UHF}}(\eta)` of the LR-UHF Hessian. -/
def uhfHessianAMinus {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    Matrix (Fin (Np * m) ⊕ Fin (Np * m)) (Fin (Np * m) ⊕ Fin (Np * m)) ℝ :=
  let A := uhfOrbitalGapMat hdim ε + η • uhfCasidaMMinus hdim V
  Matrix.fromBlocks A 0 0 A

theorem uhfHessianAMinus_def {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    uhfHessianAMinus hdim ε V η =
      Matrix.fromBlocks (uhfOrbitalGapMat hdim ε + η • uhfCasidaMMinus hdim V) 0 0
        (uhfOrbitalGapMat hdim ε + η • uhfCasidaMMinus hdim V) := by rfl

theorem uhfCasidaMPlus_transpose {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (V : TwoElectronIntegrals Nb) : (uhfCasidaMPlus hdim V)ᵀ = uhfCasidaMPlus hdim V := by
  ext k l
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective l
  simp only [Matrix.transpose_apply, uhfCasidaMPlus_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply]
  exact congrArg₂ (· + ·) ((V.antisym_swap_both _ _ _ _).trans (V.antisym_swap_pair _ _ _ _))
    (V.antisym_swap_pair _ _ _ _)

theorem uhfCasidaMMinus_transpose {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (V : TwoElectronIntegrals Nb) : (uhfCasidaMMinus hdim V)ᵀ = uhfCasidaMMinus hdim V := by
  ext k l
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective l
  simp only [Matrix.transpose_apply, uhfCasidaMMinus_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply]
  exact congrArg₂ (· - ·) ((V.antisym_swap_both _ _ _ _).trans (V.antisym_swap_pair _ _ _ _))
    (V.antisym_swap_pair _ _ _ _)

theorem uhfCasidaN_transpose {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (V : TwoElectronIntegrals Nb) : (uhfCasidaN hdim V)ᵀ = uhfCasidaN hdim V := by
  ext k l
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective l
  simp only [Matrix.transpose_apply, uhfCasidaN_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.of_apply]
  rw [V.symm_pair, V.symm_left, V.symm_right]

theorem uhfHessianAPlus_transpose {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    (uhfHessianAPlus hdim ε V η)ᵀ = uhfHessianAPlus hdim ε V η := by
  rw [uhfHessianAPlus_def, Matrix.fromBlocks_transpose, Matrix.transpose_add,
    uhfOrbitalGapMat_def, Matrix.diagonal_transpose]
  simp_rw [Matrix.transpose_smul, uhfCasidaMPlus_transpose, uhfCasidaN_transpose]

theorem uhfHessianAMinus_transpose {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    (uhfHessianAMinus hdim ε V η)ᵀ = uhfHessianAMinus hdim ε V η := by
  rw [uhfHessianAMinus_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_add, uhfOrbitalGapMat_def, Matrix.diagonal_transpose]
  simp_rw [Matrix.transpose_smul, uhfCasidaMMinus_transpose]

private def uhfPairVec {Np m Nb : ℕ} (hdim : Np + m = Nb) (isImag : Bool)
    (s : Fin (Np * m) ⊕ Fin (Np * m)) :
    grassmannTangentSpace (ghfAufbauProjector hdim) ×
      grassmannTangentSpace (ghfAufbauProjector hdim) :=
  let v := fun j ↦ ghfDarbouxVectors hdim (if isImag then Sum.inr j else Sum.inl j)
  match s with
  | Sum.inl j => (v j, 0)
  | Sum.inr j => (0, v j)

/-- Canonical Darboux product basis `(E^{+α}, E^{+β}, E^{-α}, E^{-β})` at the Aufbau projector
`ghfAufbauProjector hdim` (`LR_Kahler_v2.tex` Appendix A.3, lines 1117–1121). -/
def uhfBaseDarboux {Np m Nb : ℕ} (hdim : Np + m = Nb) :
    Fin (2 * (Np * m)) ⊕ Fin (2 * (Np * m)) →
      grassmannTangentSpace (ghfAufbauProjector hdim) ×
        grassmannTangentSpace (ghfAufbauProjector hdim)
  | Sum.inl k => uhfPairVec hdim false ((sum2Equiv (Np * m)).symm k)
  | Sum.inr k => uhfPairVec hdim true ((sum2Equiv (Np * m)).symm k)

/-- Linear-isometric product conjugation on `T_{\gamma_\star}\mathrm{Gr} \times
T_{\gamma_\star}\mathrm{Gr}` by `U \in U(N_b)`. -/
@[expose] def tangentConjProd {Np m Nb : ℕ} {hdim : Np + m = Nb}
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) {γ : GrassmannProjector Np Nb}
    (hγ : γ.1 = U.1 * (ghfAufbauProjector hdim).1 * star U.1) :
    (grassmannTangentSpace (ghfAufbauProjector hdim) ×
      grassmannTangentSpace (ghfAufbauProjector hdim)) ≃ₗ[ℝ]
      (grassmannTangentSpace γ × grassmannTangentSpace γ) :=
  LinearEquiv.prodCongr (tangentConjEquiv U hγ) (tangentConjEquiv U hγ)

theorem uhfMetric_tangentConjProd {Np m Nb : ℕ} {hdim : Np + m = Nb}
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) {γ : GrassmannProjector Np Nb}
    (hγ : γ.1 = U.1 * (ghfAufbauProjector hdim).1 * star U.1)
    (u v : grassmannTangentSpace (ghfAufbauProjector hdim) ×
      grassmannTangentSpace (ghfAufbauProjector hdim)) :
    uhfMetric γ (tangentConjProd U hγ u) (tangentConjProd U hγ v) =
      uhfMetric (ghfAufbauProjector hdim) u v := by
  simp only [uhfMetric_def, tangentConjProd, LinearEquiv.prodCongr_apply,
    grassmannMetric_tangentConjEquiv]

private theorem grassmannMetric_zero_left {Np Nb : ℕ} (γ : GrassmannProjector Np Nb)
    (v : grassmannTangentSpace γ) : grassmannMetric γ 0 v = 0 := by
  simp [grassmannMetric_eq_trace]

private theorem grassmannMetric_zero_right {Np Nb : ℕ} (γ : GrassmannProjector Np Nb)
    (u : grassmannTangentSpace γ) : grassmannMetric γ u 0 = 0 := by
  simp [grassmannMetric_eq_trace]

private theorem grassmannSymplectic_zero_left {Np Nb : ℕ} (γ : GrassmannProjector Np Nb)
    (v : grassmannTangentSpace γ) : grassmannSymplectic γ 0 v = 0 := by
  simp [grassmannSymplectic_eq_trace]

private theorem grassmannSymplectic_zero_right {Np Nb : ℕ} (γ : GrassmannProjector Np Nb)
    (u : grassmannTangentSpace γ) : grassmannSymplectic γ u 0 = 0 := by
  simp [grassmannSymplectic_eq_trace]

private theorem grassmannSymplectic_neg_left {Np Nb : ℕ} (γ : GrassmannProjector Np Nb)
    (u v : grassmannTangentSpace γ) :
    grassmannSymplectic γ (-u) v = -grassmannSymplectic γ u v := by
  simp only [grassmannSymplectic_eq_trace, Submodule.coe_neg, Matrix.neg_mul,
    Matrix.trace_neg, mul_neg, Complex.neg_re]

private theorem grassmannSymplectic_neg_right {Np Nb : ℕ} (γ : GrassmannProjector Np Nb)
    (u v : grassmannTangentSpace γ) :
    grassmannSymplectic γ u (-v) = -grassmannSymplectic γ u v := by
  simp only [grassmannSymplectic_eq_trace, Submodule.coe_neg, Matrix.trace_neg,
    mul_neg, Complex.neg_re]

theorem uhfMetric_uhfBaseDarboux {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (p q : Fin (2 * (Np * m)) ⊕ Fin (2 * (Np * m))) :
    uhfMetric (ghfAufbauProjector hdim) (uhfBaseDarboux hdim p) (uhfBaseDarboux hdim q) =
      if p = q then 1 else 0 := by
  have ho := orthonormal_iff_ite.mp (orthonormal_ghfDarbouxVectors hdim)
  have h1 : ∀ a b : Fin (Np * m) ⊕ Fin (Np * m),
      grassmannMetric (ghfAufbauProjector hdim) (ghfDarbouxVectors hdim a)
        (ghfDarbouxVectors hdim b) = if a = b then 1 else 0 := fun a b ↦ by
    simpa only [inner_grassmannTangentSpace_eq] using ho a b
  have hpair : ∀ (b₁ b₂ : Bool) (s₁ s₂ : Fin (Np * m) ⊕ Fin (Np * m)),
      uhfMetric (ghfAufbauProjector hdim) (uhfPairVec hdim b₁ s₁) (uhfPairVec hdim b₂ s₂) =
        if b₁ = b₂ ∧ s₁ = s₂ then 1 else 0 := fun b₁ b₂ s₁ s₂ ↦ by
    cases s₁ with
    | inl j₁ =>
      cases s₂ with
      | inl j₂ =>
        simp only [uhfPairVec, uhfMetric_def, grassmannMetric_zero_left, add_zero, h1]
        cases b₁ <;> cases b₂ <;> simp
      | inr j₂ =>
        simp only [uhfPairVec, uhfMetric_def, grassmannMetric_zero_left,
          grassmannMetric_zero_right, add_zero, reduceCtorEq, and_false, ↓reduceIte]
    | inr j₁ =>
      cases s₂ with
      | inl j₂ =>
        simp only [uhfPairVec, uhfMetric_def, grassmannMetric_zero_left,
          grassmannMetric_zero_right, add_zero, reduceCtorEq, and_false, ↓reduceIte]
      | inr j₂ =>
        simp only [uhfPairVec, uhfMetric_def, grassmannMetric_zero_left, zero_add, h1]
        cases b₁ <;> cases b₂ <;> simp
  rcases p with k | k <;> rcases q with l | l <;>
    simp [uhfBaseDarboux, hpair, (sum2Equiv (Np * m)).symm.injective.eq_iff]

theorem uhfSymplectic_uhfBaseDarboux {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (p q : Fin (2 * (Np * m)) ⊕ Fin (2 * (Np * m))) :
    uhfSymplectic (ghfAufbauProjector hdim) (uhfBaseDarboux hdim p) (uhfBaseDarboux hdim q) =
      -(stdJ (2 * (Np * m)) p q) := by
  have ho := orthonormal_iff_ite.mp (orthonormal_ghfDarbouxVectors hdim)
  have h1 : ∀ a b : Fin (Np * m) ⊕ Fin (Np * m),
      grassmannMetric (ghfAufbauProjector hdim) (ghfDarbouxVectors hdim a)
        (ghfDarbouxVectors hdim b) = if a = b then 1 else 0 := fun a b ↦ by
    simpa only [inner_grassmannTangentSpace_eq] using ho a b
  have him : ∀ a b : Fin Np × Fin m,
      grassmannSymplectic (ghfAufbauProjector hdim) (ghfBasisU hdim a) (ghfBasisU hdim b) = 0 :=
    fun a b ↦ by rw [grassmannSymplectic_def, kahlerHermitian_ghfBasisU]; split_ifs <;> simp
  have hω : ∀ (b₁ b₂ : Bool) (j₁ j₂ : Fin (Np * m)),
      grassmannSymplectic (ghfAufbauProjector hdim)
        (ghfDarbouxVectors hdim (if b₁ then Sum.inr j₁ else Sum.inl j₁))
        (ghfDarbouxVectors hdim (if b₂ then Sum.inr j₂ else Sum.inl j₂)) =
        if b₁ = b₂ then 0 else if b₁ then (if j₁ = j₂ then 1 else 0)
        else -(if j₁ = j₂ then 1 else 0) := fun b₁ b₂ j₁ j₂ ↦ by
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, ghfDarbouxVectors_inl,
      ghfDarbouxVectors_inr]
    · exact him _ _
    · rw [grassmannSymplectic_neg_right, ← grassmannMetric_eq_grassmannSymplectic_J,
        ← ghfDarbouxVectors_inl hdim j₁, ← ghfDarbouxVectors_inl hdim j₂, h1]
      simp
    · rw [grassmannSymplectic_neg_left, grassmannSymplectic_antisymm, neg_neg,
        ← grassmannMetric_eq_grassmannSymplectic_J,
        ← ghfDarbouxVectors_inl hdim j₂, ← ghfDarbouxVectors_inl hdim j₁, h1]
      simp [eq_comm]
    · rw [grassmannSymplectic_neg_left, grassmannSymplectic_neg_right, neg_neg,
        grassmannSymplectic_J_J]
      exact him _ _
  have hpair : ∀ (b₁ b₂ : Bool) (s₁ s₂ : Fin (Np * m) ⊕ Fin (Np * m)),
      uhfSymplectic (ghfAufbauProjector hdim) (uhfPairVec hdim b₁ s₁) (uhfPairVec hdim b₂ s₂) =
        if b₁ = b₂ then 0 else if b₁ then (if s₁ = s₂ then 1 else 0)
        else -(if s₁ = s₂ then 1 else 0) := fun b₁ b₂ s₁ s₂ ↦ by
    cases s₁ <;> cases s₂ <;> simp [uhfPairVec, uhfSymplectic_def, hω,
      grassmannSymplectic_zero_left, grassmannSymplectic_zero_right]
  rcases p with k | k <;> rcases q with l | l <;>
    simp [uhfBaseDarboux, hpair, stdJ_def, Matrix.one_apply,
      (sum2Equiv (Np * m)).symm.injective.eq_iff]

theorem span_uhfBaseDarboux {Np m Nb : ℕ} (hdim : Np + m = Nb) :
    Submodule.span ℝ (Set.range (uhfBaseDarboux hdim)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨Qα, Qβ⟩ _
  have hα : Qα ∈ Submodule.span ℝ (Set.range (ghfDarbouxVectors hdim)) := by
    rw [span_ghfDarbouxVectors]; trivial
  have hβ : Qβ ∈ Submodule.span ℝ (Set.range (ghfDarbouxVectors hdim)) := by
    rw [span_ghfDarbouxVectors]; trivial
  have hL : (Qα, (0 : grassmannTangentSpace (ghfAufbauProjector hdim))) ∈
      Submodule.span ℝ (Set.range (uhfBaseDarboux hdim)) := by
    let f : grassmannTangentSpace (ghfAufbauProjector hdim) →ₗ[ℝ]
        grassmannTangentSpace (ghfAufbauProjector hdim) ×
          grassmannTangentSpace (ghfAufbauProjector hdim) := LinearMap.inl ℝ _ _
    have hmem : (Qα, (0 : grassmannTangentSpace (ghfAufbauProjector hdim))) ∈
        Submodule.map f (Submodule.span ℝ (Set.range (ghfDarbouxVectors hdim))) :=
      Submodule.mem_map.mpr ⟨Qα, hα, rfl⟩
    rw [Submodule.map_span] at hmem
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨_, ⟨a | a, rfl⟩, rfl⟩
    · refine Submodule.subset_span ⟨Sum.inl (sum2Equiv (Np * m) (Sum.inl a)), ?_⟩
      simp [f, uhfBaseDarboux, uhfPairVec]
    · refine Submodule.subset_span ⟨Sum.inr (sum2Equiv (Np * m) (Sum.inl a)), ?_⟩
      simp [f, uhfBaseDarboux, uhfPairVec]
  have hR : ((0 : grassmannTangentSpace (ghfAufbauProjector hdim)), Qβ) ∈
      Submodule.span ℝ (Set.range (uhfBaseDarboux hdim)) := by
    let f : grassmannTangentSpace (ghfAufbauProjector hdim) →ₗ[ℝ]
        grassmannTangentSpace (ghfAufbauProjector hdim) ×
          grassmannTangentSpace (ghfAufbauProjector hdim) := LinearMap.inr ℝ _ _
    have hmem : ((0 : grassmannTangentSpace (ghfAufbauProjector hdim)), Qβ) ∈
        Submodule.map f (Submodule.span ℝ (Set.range (ghfDarbouxVectors hdim))) :=
      Submodule.mem_map.mpr ⟨Qβ, hβ, rfl⟩
    rw [Submodule.map_span] at hmem
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨_, ⟨a | a, rfl⟩, rfl⟩
    · refine Submodule.subset_span ⟨Sum.inl (sum2Equiv (Np * m) (Sum.inr a)), ?_⟩
      simp [f, uhfBaseDarboux, uhfPairVec]
    · refine Submodule.subset_span ⟨Sum.inr (sum2Equiv (Np * m) (Sum.inr a)), ?_⟩
      simp [f, uhfBaseDarboux, uhfPairVec]
  simpa using Submodule.add_mem _ hL hR

private theorem uhfMetric_uhfHessian_single {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (ε : Fin Nb → ℝ)
    (γ : GrassmannProjector Np Nb)
    (hγ : γ.1 = (orthogonalToUnitary Φ).1 * (ghfAufbauProjector hdim).1 *
      star (orthogonalToUnitary Φ).1)
    (hFock : rhfFockMatrix h V η γ.1 = (orthogonalToUnitary Φ).1 *
      Matrix.diagonal (fun p ↦ (ε p : ℂ)) * star (orthogonalToUnitary Φ).1)
    (c₁α c₁β c₂α c₂β : ℂ) (i j : Fin Np) (a b : Fin m) :
    let U := orthogonalToUnitary Φ
    let e := tangentConjEquiv U hγ
    let mkQ := fun (c : ℂ) (k : Fin Np) (d : Fin m) ↦
      grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj_one hdim)
        (c • Matrix.single k d 1)
    uhfMetric γ (e (mkQ c₁α i a), e (mkQ c₁β i a))
      (uhfHessian h hh V η γ γ (e (mkQ c₂α j b), e (mkQ c₂β j b))) =
      let i' := blockSumEquiv hdim (Sum.inl i); let a' := blockSumEquiv hdim (Sum.inr a)
      ((ε a' - ε i') * (if i = j ∧ a = b then 1 else 0) +
        η * (V.transform Φ.1).antisym a' i' (blockSumEquiv hdim (Sum.inl j))
          (blockSumEquiv hdim (Sum.inr b))) *
          (2 * (star c₁α * c₂α).re + 2 * (star c₁β * c₂β).re) +
      η * (V.transform Φ.1).antisym a' i' (blockSumEquiv hdim (Sum.inr b))
          (blockSumEquiv hdim (Sum.inl j)) *
          (2 * (c₁α * c₂α).re + 2 * (c₁β * c₂β).re) +
      η * (4 * (V.transform Φ.1) a' i' (blockSumEquiv hdim (Sum.inl j))
          (blockSumEquiv hdim (Sum.inr b)) * (c₁α.re * c₂β.re + c₁β.re * c₂α.re)) := by
  intro U e mkQ
  dsimp only
  let i' := blockSumEquiv hdim (Sum.inl i); let a' := blockSumEquiv hdim (Sum.inr a)
  let j' := blockSumEquiv hdim (Sum.inl j); let b' := blockSumEquiv hdim (Sum.inr b)
  have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  have hcomp : ∀ (x₁ x₂ y₂ : ℂ),
      grassmannMetric γ (e (mkQ x₁ i a)) (grassmannHessian γ (rhfFockMatrix h V η γ.1)
        (by simpa [← uhfFockAlpha_diag_eq_rhfFockMatrix] using
          uhfFockAlpha_isHermitian hh V η γ.isHermitian γ.isHermitian)
        (fun _ ↦ η • (coulombMatrix V ((e (mkQ x₂ j b)).1 + (e (mkQ y₂ j b)).1) -
          exchangeMatrix V (e (mkQ x₂ j b)).1)) (fun _ ↦ isHermitian_real_smul η
            ((coulombMatrix_isHermitian V ((grassmannTangentSpace.isHermitian _).add
              (grassmannTangentSpace.isHermitian _))).sub
              (exchangeMatrix_isHermitian V (grassmannTangentSpace.isHermitian _))))
        (e (mkQ x₂ j b))) =
        ((ε a' - ε i') * (if i = j ∧ a = b then 1 else 0) +
          η * (V.transform Φ.1).antisym a' i' j' b') * (2 * (star x₁ * x₂).re) +
        η * (V.transform Φ.1).antisym a' i' b' j' * (2 * (x₁ * x₂).re) +
        η * (4 * (V.transform Φ.1) a' i' j' b' * x₁.re * y₂.re) := by
    intro x₁ x₂ y₂
    let P₁ := mkQ x₁ i a; let P₂ := mkQ x₂ j b; let Q₂ := mkQ y₂ j b
    rw [grassmannMetric_eq_trace, coe_grassmannHessian, Matrix.mul_add, Matrix.trace_add,
      Complex.add_re]
    have horth := grassmannProj_orthogonal γ
      (η • (coulombMatrix V ((e P₂).1 + (e Q₂).1) - exchangeMatrix V (e P₂).1)) (e P₁)
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_eq_zero, Matrix.trace_mul_comm _ _,
      Matrix.trace_mul_comm (grassmannProj γ _) _] at horth
    rw [← horth]
    have hsplit : coulombMatrix V ((e P₂).1 + (e Q₂).1) - exchangeMatrix V (e P₂).1 =
        ghfTwoBodyMatrix V (e P₂).1 + coulombMatrix V (e Q₂).1 := by
      rw [coulombMatrix_add, ghfTwoBodyMatrix_def]; abel
    have htr_conj : ∀ M : Matrix (Fin Nb) (Fin Nb) ℂ,
        ((e P₁).1 * M).trace = (P₁.1 * (U.1ᴴ * M * U.1)).trace := fun M ↦ by
      rw [coe_tangentConjEquiv]
      calc ((U.1 * P₁.1 * star U.1) * M).trace
          = (U.1 * P₁.1 * (star U.1 * M)).trace := by simp only [Matrix.mul_assoc]
        _ = ((star U.1 * M) * (U.1 * P₁.1)).trace := Matrix.trace_mul_comm _ _
        _ = ((star U.1 * M * U.1) * P₁.1).trace := by simp only [Matrix.mul_assoc]
        _ = (P₁.1 * (U.1ᴴ * M * U.1)).trace := by
            rw [Matrix.trace_mul_comm, Matrix.star_eq_conjTranspose]
    rw [hsplit, smul_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
      htr_conj, htr_conj, htr_conj]
    have hc1 : U.1ᴴ * commutator γ.1 (commutator (e P₂).1 (rhfFockMatrix h V η γ.1)) * U.1 =
        commutator (ghfAufbauProjector hdim).1
          (commutator P₂.1 (Matrix.diagonal fun p ↦ (ε p : ℂ))) := by
      have hUconj_mul : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℂ,
          (U.1 * A * star U.1) * (U.1 * B * star U.1) = U.1 * (A * B) * star U.1 := fun A B ↦ by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star U.1) U.1, hU2, Matrix.one_mul]
      have hcomm_conj : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℂ,
          commutator (U.1 * A * star U.1) (U.1 * B * star U.1) =
            U.1 * commutator A B * star U.1 := fun A B ↦ by
        simp only [commutator_def, hUconj_mul, Matrix.mul_sub, Matrix.sub_mul]
      rw [hFock, hγ, coe_tangentConjEquiv, hcomm_conj, hcomm_conj, unitary_conjTranspose_mul_conj]
    have hc2 : U.1ᴴ * (η • ghfTwoBodyMatrix V (e P₂).1) * U.1 =
        η • ghfTwoBodyMatrix (V.transform Φ.1) P₂.1 := by
      rw [coe_tangentConjEquiv, Matrix.mul_smul, Matrix.smul_mul, ghfTwoBodyMatrix_def,
        ghfTwoBodyMatrix_def, Matrix.mul_sub, Matrix.sub_mul, coulombMatrix_conj_orthogonal Φ V,
        exchangeMatrix_conj_orthogonal Φ V, unitary_conjTranspose_mul_conj U P₂.1]
    have hc3 : U.1ᴴ * (η • coulombMatrix V (e Q₂).1) * U.1 =
        η • coulombMatrix (V.transform Φ.1) Q₂.1 := by
      rw [coe_tangentConjEquiv, Matrix.mul_smul, Matrix.smul_mul,
        coulombMatrix_conj_orthogonal Φ V, unitary_conjTranspose_mul_conj U Q₂.1]
    have hP₁ : P₁.1 = blockMatrix hdim 0 (x₁ • Matrix.single i a 1)
        (star x₁ • Matrix.single a i 1) 0 := by dsimp [P₁, mkQ]; simp
    have hP₂ : P₂.1 = blockMatrix hdim 0 (x₂ • Matrix.single j b 1)
        (star x₂ • Matrix.single b j 1) 0 := by dsimp [P₂, mkQ]; simp
    have hQ₂ : Q₂.1 = blockMatrix hdim 0 (y₂ • Matrix.single j b 1)
        (star y₂ • Matrix.single b j 1) 0 := by dsimp [Q₂, mkQ]; simp
    rw [hc1, hc2, hc3, hP₁, hP₂, hQ₂, trace_commutator_diagonal_single hdim ε x₁ x₂ i j a b]
    rw [single_block_eq_single_global_add hdim x₁ i a,
      single_block_eq_single_global_add hdim x₂ j b,
      single_block_eq_single_global_add hdim y₂ j b, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, trace_ghfTwoBody_single_mul_single,
      trace_coulomb_single_mul_single]
    ring
  rw [uhfMetric_def]
  have h1 : grassmannMetric γ (e (mkQ c₁α i a))
      (uhfHessian h hh V η γ γ (e (mkQ c₂α j b), e (mkQ c₂β j b))).1 =
      ((ε a' - ε i') * (if i = j ∧ a = b then 1 else 0) +
        η * (V.transform Φ.1).antisym a' i' j' b') * (2 * (star c₁α * c₂α).re) +
      η * (V.transform Φ.1).antisym a' i' b' j' * (2 * (c₁α * c₂α).re) +
      η * (4 * (V.transform Φ.1) a' i' j' b' * c₁α.re * c₂β.re) := by
    have heq := hcomp c₁α c₂α c₂β
    simpa only [coe_uhfHessian_fst, uhfFockAlpha_diag_eq_rhfFockMatrix, grassmannMetric_eq_trace,
      coe_grassmannHessian] using heq
  have h2 : grassmannMetric γ (e (mkQ c₁β i a))
      (uhfHessian h hh V η γ γ (e (mkQ c₂α j b), e (mkQ c₂β j b))).2 =
      ((ε a' - ε i') * (if i = j ∧ a = b then 1 else 0) +
        η * (V.transform Φ.1).antisym a' i' j' b') * (2 * (star c₁β * c₂β).re) +
      η * (V.transform Φ.1).antisym a' i' b' j' * (2 * (c₁β * c₂β).re) +
      η * (4 * (V.transform Φ.1) a' i' j' b' * c₁β.re * c₂α.re) := by
    have heq := hcomp c₁β c₂β c₂α
    rw [grassmannMetric_eq_trace, coe_grassmannHessian] at heq
    rw [grassmannMetric_eq_trace, coe_uhfHessian_snd, uhfFockBeta_diag_eq_rhfFockMatrix,
      add_comm (e (mkQ c₂α j b)).1 (e (mkQ c₂β j b)).1]
    exact heq
  rw [h1, h2]; ring

/-- Block diagonalization of the UHF Riemannian Hessian at the RHF ground state
(`LR_Kahler_v2.tex` Eq. `eqn:matrix rep of Riemannian Hessian UHF`, lines 1132–1145):
the metric matrix of `uhfHessian h hh V η (γ η) (γ η)` in the conjugated Darboux basis equals
`symplecticMatrix4n (uhfHessianAPlus ...) (uhfHessianAMinus ...)`. -/
theorem uhfMetric_uhfHessian_eq_symplecticMatrix4n {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (ε : Fin Nb → ℝ)
    (γ : GrassmannProjector Np Nb)
    (hγ : γ.1 = (orthogonalToUnitary Φ).1 * (ghfAufbauProjector hdim).1 *
      star (orthogonalToUnitary Φ).1)
    (hFock : rhfFockMatrix h V η γ.1 = (orthogonalToUnitary Φ).1 *
      Matrix.diagonal (fun p ↦ (ε p : ℂ)) * star (orthogonalToUnitary Φ).1) :
    let U := orthogonalToUnitary Φ
    let B : Fin (2 * (Np * m)) ⊕ Fin (2 * (Np * m)) →
        grassmannTangentSpace γ × grassmannTangentSpace γ :=
      fun idx ↦ tangentConjProd U hγ (uhfBaseDarboux hdim idx)
    Matrix.of (fun p q ↦ uhfMetric γ (B p) (uhfHessian h hh V η γ γ (B q))) =
      symplecticMatrix4n (uhfHessianAPlus hdim ε (V.transform Φ.1) η)
        (uhfHessianAMinus hdim ε (V.transform Φ.1) η) := by
  intro U B
  let r : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hrr : r * r = (2⁻¹ : ℂ) := by
    dsimp [r]
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
    push_cast; norm_num
  have hsr : star r = r := by simp [r]
  have hrr_re : (star r * r).re = 1 / 2 := by rw [hsr, hrr]; norm_num
  have hrr'_re : (r * r).re = 1 / 2 := by rw [hrr]; norm_num
  have hr_re : r.re = 1 / Real.sqrt 2 := Complex.ofReal_re _
  have hir_re : ((-Complex.I) * r).re = 0 := by dsimp [r]; simp
  have h2ri : 2 * (star r * ((-Complex.I) * r)).re = 0 := by
    rw [hsr, show r * (-Complex.I * r) = -Complex.I * (r * r) by ring, hrr]; simp
  have h2ri' : 2 * (r * ((-Complex.I) * r)).re = 0 := by
    rw [show r * (-Complex.I * r) = -Complex.I * (r * r) by ring, hrr]; simp
  have hstar_neg_Ir : star ((-Complex.I) * r) = Complex.I * r := by
    rw [star_mul', hsr, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
  have h2ir : 2 * (star ((-Complex.I) * r) * r).re = 0 := by
    rw [hstar_neg_Ir, show Complex.I * r * r = Complex.I * (r * r) by ring, hrr]; simp
  have h2ir' : 2 * (((-Complex.I) * r) * r).re = 0 := by
    rw [show (-Complex.I * r) * r = -Complex.I * (r * r) by ring, hrr]; simp
  have h2ii : 2 * (star ((-Complex.I) * r) * ((-Complex.I) * r)).re = 1 := by
    rw [hstar_neg_Ir, show Complex.I * r * (-Complex.I * r) = -(Complex.I * Complex.I) * (r * r)
      by ring, Complex.I_mul_I, neg_neg, one_mul, hrr]; norm_num
  have h2ii' : 2 * (((-Complex.I) * r) * ((-Complex.I) * r)).re = -1 := by
    rw [show (-Complex.I * r) * (-Complex.I * r) = Complex.I * Complex.I * (r * r) by ring,
      Complex.I_mul_I, hrr]; norm_num
  have hr_re2 : r.re * r.re = 1 / 2 := by
    rw [hr_re, div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
  let mkQ := fun (c : ℂ) (k : Fin Np) (d : Fin m) ↦
    grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj_one hdim)
      (c • Matrix.single k d 1)
  have hmk0 : ∀ k d, mkQ 0 k d = 0 := fun k d ↦ by simp [mkQ]
  have hU_eq : ∀ p : Fin Np × Fin m, ghfBasisU hdim p = mkQ r p.1 p.2 := fun p ↦ by
    rw [ghfBasisU_eq_tangentBlockEquiv hdim p]
    congr 1; simp [r]
  have hJ_eq : ∀ p : Fin Np × Fin m,
      -grassmannJ (ghfAufbauProjector hdim) (ghfBasisU hdim p) =
        mkQ ((-Complex.I) * r) p.1 p.2 := fun p ↦ by
    rw [hU_eq p]; dsimp [mkQ]
    rw [grassmannJ_block, ← map_neg, ← neg_smul, smul_smul]
  let coeff (isImag isBeta : Bool) : ℂ × ℂ :=
    let c := if isImag then (-Complex.I) * r else r
    if isBeta then (0, c) else (c, 0)
  have hB_inl : ∀ k : Fin (2 * (Np * m)),
      B (Sum.inl k) =
        let s := (sum2Equiv (Np * m)).symm k
        let p := finProdFinEquiv.symm (s.elim id id)
        (tangentConjEquiv U hγ (mkQ (coeff false s.isRight).1 p.1 p.2),
         tangentConjEquiv U hγ (mkQ (coeff false s.isRight).2 p.1 p.2)) := fun k ↦ by
    cases hs : (sum2Equiv (Np * m)).symm k <;>
      simp [B, uhfBaseDarboux, uhfPairVec, hs, hU_eq, hmk0, coeff, tangentConjProd]
  have hB_inr : ∀ k : Fin (2 * (Np * m)),
      B (Sum.inr k) =
        let s := (sum2Equiv (Np * m)).symm k
        let p := finProdFinEquiv.symm (s.elim id id)
        (tangentConjEquiv U hγ (mkQ (coeff true s.isRight).1 p.1 p.2),
         tangentConjEquiv U hγ (mkQ (coeff true s.isRight).2 p.1 p.2)) := fun k ↦ by
    cases hs : (sum2Equiv (Np * m)).symm k <;>
      simp [B, uhfBaseDarboux, uhfPairVec, hs, hJ_eq, hmk0, coeff, tangentConjProd]
  have hentry : ∀ (b₁ b₂ s₁ s₂ : Bool) (j₁ j₂ : Fin (Np * m)),
      uhfMetric γ
        (tangentConjEquiv U hγ (mkQ (coeff b₁ s₁).1
          (finProdFinEquiv.symm j₁).1 (finProdFinEquiv.symm j₁).2),
         tangentConjEquiv U hγ (mkQ (coeff b₁ s₁).2
          (finProdFinEquiv.symm j₁).1 (finProdFinEquiv.symm j₁).2))
        (uhfHessian h hh V η γ γ
          (tangentConjEquiv U hγ (mkQ (coeff b₂ s₂).1
            (finProdFinEquiv.symm j₂).1 (finProdFinEquiv.symm j₂).2),
           tangentConjEquiv U hγ (mkQ (coeff b₂ s₂).2
            (finProdFinEquiv.symm j₂).1 (finProdFinEquiv.symm j₂).2))) =
        (if b₁ = b₂ then
          if b₁ then uhfHessianAMinus hdim ε (V.transform Φ.1) η
            (if s₁ then Sum.inr j₁ else Sum.inl j₁) (if s₂ then Sum.inr j₂ else Sum.inl j₂)
          else uhfHessianAPlus hdim ε (V.transform Φ.1) η
            (if s₁ then Sum.inr j₁ else Sum.inl j₁) (if s₂ then Sum.inr j₂ else Sum.inl j₂)
        else 0) := by
    intro b₁ b₂ s₁ s₂ j₁ j₂
    obtain ⟨⟨i, a⟩, hj₁⟩ := finProdFinEquiv.surjective j₁
    obtain ⟨⟨j, b⟩, hj₂⟩ := finProdFinEquiv.surjective j₂
    subst hj₁; subst hj₂
    rw [uhfMetric_uhfHessian_single hdim h hh V η Φ ε γ hγ hFock]
    simp only [finProdFinEquiv.symm_apply_apply]
    cases b₁ <;> cases b₂ <;> cases s₁ <;> cases s₂ <;>
      simp only [coeff, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, star_zero, mul_zero,
        zero_mul, add_zero, zero_add, Complex.zero_re, uhfHessianAPlus_def, uhfHessianAMinus_def,
        uhfOrbitalGapMat_def, uhfCasidaMPlus_def, uhfCasidaMMinus_def, uhfCasidaN_def,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply, Matrix.of_apply,
        smul_eq_mul, finProdFinEquiv.symm_apply_apply, finProdFinEquiv.injective.eq_iff,
        Prod.mk.injEq, hrr_re, hrr'_re, hir_re, h2ri, h2ri', h2ir, h2ir', h2ii, h2ii']
    all_goals try (rw [hr_re2]; ring)
    all_goals
      by_cases hpair : i = j ∧ a = b
      · rw [ite_eq_left hpair, ite_eq_left hpair]; ring
      · rw [ite_eq_right hpair, ite_eq_right hpair]; ring
  ext p q
  rcases p with k | k <;> rcases q with l | l <;>
    simp only [Matrix.of_apply, symplecticMatrix4n_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
  · rw [hB_inl k, hB_inl l]
    rcases hs₁ : (sum2Equiv (Np * m)).symm k with j₁ | j₁ <;>
      rcases hs₂ : (sum2Equiv (Np * m)).symm l with j₂ | j₂
    · simpa [hs₁, hs₂] using hentry false false false false j₁ j₂
    · simpa [hs₁, hs₂] using hentry false false false true j₁ j₂
    · simpa [hs₁, hs₂] using hentry false false true false j₁ j₂
    · simpa [hs₁, hs₂] using hentry false false true true j₁ j₂
  · rw [hB_inl k, hB_inr l]
    rcases hs₁ : (sum2Equiv (Np * m)).symm k with j₁ | j₁ <;>
      rcases hs₂ : (sum2Equiv (Np * m)).symm l with j₂ | j₂
    · simpa [hs₁, hs₂] using hentry false true false false j₁ j₂
    · simpa [hs₁, hs₂] using hentry false true false true j₁ j₂
    · simpa [hs₁, hs₂] using hentry false true true false j₁ j₂
    · simpa [hs₁, hs₂] using hentry false true true true j₁ j₂
  · rw [hB_inr k, hB_inl l]
    rcases hs₁ : (sum2Equiv (Np * m)).symm k with j₁ | j₁ <;>
      rcases hs₂ : (sum2Equiv (Np * m)).symm l with j₂ | j₂
    · simpa [hs₁, hs₂] using hentry true false false false j₁ j₂
    · simpa [hs₁, hs₂] using hentry true false false true j₁ j₂
    · simpa [hs₁, hs₂] using hentry true false true false j₁ j₂
    · simpa [hs₁, hs₂] using hentry true false true true j₁ j₂
  · rw [hB_inr k, hB_inr l]
    rcases hs₁ : (sum2Equiv (Np * m)).symm k with j₁ | j₁ <;>
      rcases hs₂ : (sum2Equiv (Np * m)).symm l with j₂ | j₂
    · simpa [hs₁, hs₂] using hentry true true false false j₁ j₂
    · simpa [hs₁, hs₂] using hentry true true false true j₁ j₂
    · simpa [hs₁, hs₂] using hentry true true true false j₁ j₂
    · simpa [hs₁, hs₂] using hentry true true true true j₁ j₂

end UHFHessianBlocks

end Papers.arxiv_2506_16420

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Sardón, X. Zhao, "(Quasi) Hamiltonian
   Systems and Non-Decomposable Poisson Geometry", arXiv:2510.08307 (v1),
   https://arxiv.org/abs/2510.08307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08307.SymmetryConstruction

import Papers.arxiv_2510_08307.NambuStructures

/-!
# Quasi-Hamiltonian Contractions and Rescaled Generalized Hamiltonian Structure

Formalization of the contraction formulas, multiplier conservation, quasi-generalized Hamiltonian
characterization, open-dense pointwise rescaling, and global smooth rescaling `𝒥` in Theorem 3.1
(`main.tex:362-370`, `419-482`) from Section 3 of C. Sardón and
X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry* (`arXiv:2510.08307v1`),
proved under standard Lean axioms.

## Main declarations

- `invSymmetryMultiplier`, `rescaledSymmetryMultivector`.
- `bracket_symmetryMultivector_cons`, `bracket_symmetryMultivector_snoc`,
  `hamiltonianVectorFieldOf_symmetryMultivector`,
  `isQuasiGeneralizedHamiltonian_symmetryMultivector`, `isConstantOfMotion_symmetryMultiplier`,
  `isOpen_and_dense_symmetryMultiplier_ne_zero`, `hamiltonianVectorFieldOf_rescaledOnOpenDense`.
- `isConstantOfMotion_invSymmetryMultiplier`, `isGeneralizedPoisson_rescaledSymmetryMultivector`,
  `hamiltonianVectorFieldOf_rescaledSymmetryMultivector`,
  `isGeneralizedHamiltonian_rescaledSymmetryMultivector`,
  `not_isDecomposable_and_not_isNambuPoisson_rescaledSymmetryMultivector`.

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 3, Theorem 3.1 `main.tex:358-371`, `419-482`).
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

open SmoothMultivector (IsConstantOfMotion)

noncomputable section

private lemma not_mem_range_ιMulti_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} [NeZero m] {c : K} (hc : c ≠ 0) {θ : ⋀[K]^m V}
    (hθ : θ ∉ Set.range (exteriorPower.ιMulti K m)) :
    c • θ ∉ Set.range (exteriorPower.ιMulti K m) := by
  rintro ⟨w, hw⟩; apply hθ; refine ⟨Function.update w 0 (c⁻¹ • w 0), ?_⟩
  rw [(exteriorPower.ιMulti K m).map_update_smul, Function.update_eq_self, hw, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

section SymmetryRescaling

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Definitions
variable [IsManifold I ∞ M]

/-- Smooth reciprocal multiplier `(-1)^{k+3} (symmetryMultiplier X h)⁻¹ ∈ C^∞(M)` when
`symmetryMultiplier X h` is nowhere vanishing on `M`. -/
def invSymmetryMultiplier {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯)
    (hne : ∀ x : M, symmetryMultiplier X h x ≠ 0) : C^∞⟮I, M; ℝ⟯ :=
  ((-1 : ℝ) ^ (k + 3)) • ⟨fun x ↦ (symmetryMultiplier X h x)⁻¹, fun x ↦
    (contDiffAt_inv ℝ (hne x)).comp_contMDiffAt (symmetryMultiplier X h).contMDiff.contMDiffAt⟩

/-- Definitional formula for `invSymmetryMultiplier`. -/
theorem invSymmetryMultiplier_def {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯)
    (hne : ∀ x : M, symmetryMultiplier X h x ≠ 0) :
    invSymmetryMultiplier X h hne =
      ((-1 : ℝ) ^ (k + 3)) • ⟨fun x ↦ (symmetryMultiplier X h x)⁻¹, fun x ↦
        (contDiffAt_inv ℝ (hne x)).comp_contMDiffAt
          (symmetryMultiplier X h).contMDiff.contMDiffAt⟩ := by rfl

/-- Pointwise evaluation formula for `invSymmetryMultiplier`. -/
@[simp, grind =]
theorem invSymmetryMultiplier_apply {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯)
    (hne : ∀ x : M, symmetryMultiplier X h x ≠ 0) (x : M) :
    invSymmetryMultiplier X h hne x = (-1 : ℝ) ^ (k + 3) * (symmetryMultiplier X h x)⁻¹ := by rfl

/-- The rescaled `(s - 1)`-multivector field `𝒥 = (-1)^{s-2} h̃⁻¹ • 𝒩` (`main.tex:370, 480`) on `M`
when `symmetryMultiplier X h` is nowhere vanishing. -/
def rescaledSymmetryMultivector {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯)
    (hne : ∀ x : M, symmetryMultiplier X h x ≠ 0) : SmoothMultivector I M (k + 4) :=
  invSymmetryMultiplier X h hne • symmetryMultivector Γ X

/-- Definitional formula for `rescaledSymmetryMultivector`. -/
theorem rescaledSymmetryMultivector_def {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯)
    (hne : ∀ x : M, symmetryMultiplier X h x ≠ 0) :
    rescaledSymmetryMultivector Γ X h hne =
      invSymmetryMultiplier X h hne • symmetryMultivector Γ X := by rfl

/-- Pointwise evaluation formula for `rescaledSymmetryMultivector`. -/
@[simp, grind =]
theorem rescaledSymmetryMultivector_apply {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯)
    (hne : ∀ x : M, symmetryMultiplier X h x ≠ 0) (x : M) :
    rescaledSymmetryMultivector Γ X h hne x =
      ((-1 : ℝ) ^ (k + 3) * (symmetryMultiplier X h x)⁻¹) • symmetryMultivector Γ X x := by rfl

end Definitions

section ContractionsAndRescaling
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma bracket_wedgeVectorFields_cons_of_constants {r : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (U : Fin r → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {h : Fin r → C^∞⟮I, M; ℝ⟯} (hh : ∀ j : Fin r, IsConstantOfMotion Γ (h j)) (f : C^∞⟮I, M; ℝ⟯) :
    (SmoothMultivector.wedgeVectorFields (Fin.cons Γ U)).bracket (Fin.cons f h) =
      (SmoothMultivector.wedgeVectorFields U).bracket h * vectorFieldDerivation Γ f := by
  ext x; rw [SmoothMultivector.bracket_wedgeVectorFields_apply, Matrix.det_succ_column_zero,
    Fin.sum_univ_succ]; simp only [Matrix.of_apply]
  have hrest : ∑ j : Fin r, (-1 : ℝ) ^ (j.succ : ℕ) *
      vectorFieldDerivation ((Fin.cons Γ U : Fin (r + 1) → _) 0)
        ((Fin.cons f h : Fin (r + 1) → _) j.succ) x *
      ((Matrix.of fun a b : Fin (r + 1) ↦ vectorFieldDerivation ((Fin.cons Γ U : Fin (r + 1) → _) b)
        ((Fin.cons f h : Fin (r + 1) → _) a) x).submatrix j.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hjx : vectorFieldDerivation Γ (h j) x = 0 := by
        simpa using DFunLike.congr_fun (show vectorFieldDerivation Γ (h j) = 0 from hh j) x
      simp [hjx]
  rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.cons_zero,
    ContMDiffMap.coe_mul, Pi.mul_apply, SmoothMultivector.bracket_wedgeVectorFields_apply]
  have hsub : ((Matrix.of fun a b : Fin (r + 1) ↦
        vectorFieldDerivation ((Fin.cons Γ U : Fin (r + 1) → _) b)
          ((Fin.cons f h : Fin (r + 1) → _) a) x).submatrix
        (0 : Fin (r + 1)).succAbove Fin.succ) =
      Matrix.of fun a b : Fin r ↦ vectorFieldDerivation (U b) (h a) x := by ext a b; rfl
  rw [hsub, mul_comm]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma bracket_wedgeVectorFields_snoc_of_constants {r : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (U : Fin r → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {h : Fin r → C^∞⟮I, M; ℝ⟯} (hh : ∀ j : Fin r, IsConstantOfMotion Γ (h j)) (f : C^∞⟮I, M; ℝ⟯) :
    (SmoothMultivector.wedgeVectorFields (Fin.cons Γ U)).bracket (Fin.snoc h f) =
      ((-1 : ℝ) ^ r) •
        ((SmoothMultivector.wedgeVectorFields U).bracket h * vectorFieldDerivation Γ f) := by
  ext x; rw [SmoothMultivector.bracket_wedgeVectorFields_apply, Matrix.det_succ_column_zero,
    Fin.sum_univ_castSucc]; simp only [Matrix.of_apply]
  have hinit : ∑ j : Fin r, (-1 : ℝ) ^ (j.castSucc : ℕ) *
      vectorFieldDerivation ((Fin.cons Γ U : Fin (r + 1) → _) 0)
        ((Fin.snoc h f : Fin (r + 1) → _) j.castSucc) x *
      ((Matrix.of fun a b : Fin (r + 1) ↦ vectorFieldDerivation ((Fin.cons Γ U : Fin (r + 1) → _) b)
        ((Fin.snoc h f : Fin (r + 1) → _) a) x).submatrix j.castSucc.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hjx : vectorFieldDerivation Γ (h j) x = 0 := by
        simpa using DFunLike.congr_fun (show vectorFieldDerivation Γ (h j) = 0 from hh j) x
      simp [hjx]
  rw [hinit, zero_add, Fin.val_last, Fin.cons_zero, Fin.snoc_last, ContMDiffMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply,
    SmoothMultivector.bracket_wedgeVectorFields_apply]
  have hsub : ((Matrix.of fun a b : Fin (r + 1) ↦
        vectorFieldDerivation ((Fin.cons Γ U : Fin (r + 1) → _) b)
          ((Fin.snoc h f : Fin (r + 1) → _) a) x).submatrix
        (Fin.last r).succAbove Fin.succ) =
      Matrix.of fun a b : Fin r ↦ vectorFieldDerivation (U b) (h a) x := by
    ext a b; simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.cons_succ,
      Fin.snoc_castSucc]
  rw [hsub]; ring

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- **Contraction identity (`main.tex:420-422, 844`)**: if `h₁, …, h_{s-2}` are
constants of motion of `Γ`, then `𝒩(df, dh₁, …, dh_{s-2}) = h̃ · Γ(f)`. -/
theorem bracket_symmetryMultivector_cons {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 3), IsConstantOfMotion Γ (h r))
    (f : C^∞⟮I, M; ℝ⟯) :
    (symmetryMultivector Γ X).bracket (Fin.cons f h) =
      symmetryMultiplier X h * vectorFieldDerivation Γ f := by
  rw [symmetryMultivector_def, SmoothMultivector.bracket_add,
    bracket_wedgeVectorFields_cons_of_constants Γ _ hh f,
    bracket_wedgeVectorFields_cons_of_constants Γ _ hh f, ← add_mul,
    ← SmoothMultivector.bracket_add, ← symmetryReducedMultivector_def, ← symmetryMultiplier_def]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- Rearranged contraction identity `𝒩(dh₁, …, dh_{s-2}, df) = (-1)^{s-2} h̃ · Γ(f)`
(`main.tex:779`), matching `SmoothMultivector.hamiltonianVectorFieldOf`. -/
theorem bracket_symmetryMultivector_snoc {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 3), IsConstantOfMotion Γ (h r))
    (f : C^∞⟮I, M; ℝ⟯) :
    (symmetryMultivector Γ X).bracket (Fin.snoc h f) =
      ((-1 : ℝ) ^ (k + 3)) • (symmetryMultiplier X h * vectorFieldDerivation Γ f) := by
  rw [symmetryMultivector_def, SmoothMultivector.bracket_add,
    bracket_wedgeVectorFields_snoc_of_constants Γ _ hh f,
    bracket_wedgeVectorFields_snoc_of_constants Γ _ hh f, ← smul_add, ← add_mul,
    ← SmoothMultivector.bracket_add, ← symmetryReducedMultivector_def, ← symmetryMultiplier_def]

/-- **Hamiltonian vector field formula (`main.tex:420-442`)**: for constants of
motion `h` of `Γ`, the Hamiltonian vector field of `h` with respect to `symmetryMultivector Γ X` is
`((-1)^{k+3} h̃) • Γ`. -/
theorem hamiltonianVectorFieldOf_symmetryMultivector {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 3), IsConstantOfMotion Γ (h r)) :
    (symmetryMultivector Γ X).hamiltonianVectorFieldOf h =
      (((-1 : ℝ) ^ (k + 3)) • symmetryMultiplier X h) • Γ := by
  apply (derivationEquivSmoothVectorField (I := I) (E := E) (M := M)).symm.injective
  rw [ContMDiffSection.derivationEquivSmoothVectorField_symm_apply,
    ContMDiffSection.derivationEquivSmoothVectorField_symm_apply]; ext f x
  rw [SmoothMultivector.vectorFieldDerivation_hamiltonianVectorFieldOf,
    bracket_symmetryMultivector_snoc Γ X hh f, ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.smul_apply, map_smul, ← ContMDiffSection.vectorFieldDerivation_apply_apply]
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.smul_apply, Pi.mul_apply,
    smul_eq_mul]; ring

/-- **Theorem 3.1, quasi-generalized Hamiltonian property (`main.tex:362, 368`)**:
if `h₁, …, h_{s-2}` are constants of motion of `Γ` and `symmetryMultiplier X h` is nonvanishing on
an open dense subset of the nonempty manifold `M` (Condition 3 of Theorem 3.1), then `Γ` is
quasi-generalized Hamiltonian with respect to `symmetryMultivector Γ X`. -/
theorem isQuasiGeneralizedHamiltonian_symmetryMultivector [Nonempty M] {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 3), IsConstantOfMotion Γ (h r))
    (hdense : Dense {x : M | symmetryMultiplier X h x ≠ 0}) :
    (symmetryMultivector Γ X).IsQuasiGeneralizedHamiltonian Γ := by
  have hdense' : Dense {x : M | (((-1 : ℝ) ^ (k + 3)) • symmetryMultiplier X h) x ≠ 0} := by
    have hset : {x : M | (((-1 : ℝ) ^ (k + 3)) • symmetryMultiplier X h) x ≠ 0} =
        {x : M | symmetryMultiplier X h x ≠ 0} := by
      ext x; have hpow : (-1 : ℝ) ^ (k + 3) ≠ 0 := pow_ne_zero _ (by norm_num)
      simp [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, hpow]
    rw [hset]; exact hdense
  have hne : ((-1 : ℝ) ^ (k + 3)) • symmetryMultiplier X h ≠ 0 := by
    intro h0
    obtain ⟨x₀, hx₀⟩ := hdense'.nonempty
    have hx := DFunLike.congr_fun h0 x₀
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply] at hx
    exact hx₀ hx
  exact ⟨((-1 : ℝ) ^ (k + 3)) • symmetryMultiplier X h, h, hne, hdense', hh,
    (hamiltonianVectorFieldOf_symmetryMultivector Γ X hh).symm⟩

/-- **Theorem 3.1, conservation of the multiplier (`main.tex:368, 444-452`)**: if
`[X_i, Γ] = 0` for all `i` and `h₁, …, h_{s-2}` are constants of motion of `Γ`, then
`symmetryMultiplier X h` is also a constant of motion of `Γ` (`L_Γ h̃ = 0`). -/
theorem isConstantOfMotion_symmetryMultiplier {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓ : ∀ i : Fin (k + 5), VectorField.mlieBracket I (X i) Γ = 0)
    {h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 3), IsConstantOfMotion Γ (h r)) :
    IsConstantOfMotion Γ (symmetryMultiplier X h) := by
  rw [symmetryMultiplier_def]
  change vectorFieldDerivation Γ ((symmetryReducedMultivector X).bracket h) = 0
  have hlie := congrArg (fun P ↦ P.bracket h) (lieDeriv_symmetryReducedMultivector hΓ)
  rw [SmoothMultivector.bracket_lieDeriv, SmoothMultivector.bracket_zero] at hlie
  have hsum : ∑ r : Fin (k + 3), (symmetryReducedMultivector X).bracket
      (Function.update h r (vectorFieldDerivation Γ (h r))) = 0 := Finset.sum_eq_zero fun r _ ↦ by
    have hr0 : vectorFieldDerivation Γ (h r) = (0 : ℝ) • h r := by rw [zero_smul]; exact hh r
    rw [hr0, SmoothMultivector.bracket_update_smul, zero_smul]
  rw [hsum, sub_zero] at hlie; exact hlie

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- Under Condition 3 of Theorem 3.1 (`Dense {x : M | symmetryMultiplier X h x ≠ 0}`), the
nonvanishing locus of the signed quasi-Hamiltonian multiplier is open and dense in `M`. -/
theorem isOpen_and_dense_symmetryMultiplier_ne_zero {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯)
    (hdense : Dense {x : M | symmetryMultiplier X h x ≠ 0}) :
    IsOpen {x : M | (((-1 : ℝ) ^ (k + 3)) • symmetryMultiplier X h) x ≠ 0} ∧
      Dense {x : M | (((-1 : ℝ) ^ (k + 3)) • symmetryMultiplier X h) x ≠ 0} := by
  have hset : {x : M | (((-1 : ℝ) ^ (k + 3)) • symmetryMultiplier X h) x ≠ 0} =
      {x : M | symmetryMultiplier X h x ≠ 0} := by
    ext x; have hpow : (-1 : ℝ) ^ (k + 3) ≠ 0 := pow_ne_zero _ (by norm_num)
    simp [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, hpow]
  rw [hset]; exact ⟨isOpen_ne.preimage (symmetryMultiplier X h).contMDiff.continuous, hdense⟩

/-- Pointwise rescaling on the open dense nonvanishing locus under Condition 3 of Theorem 3.1: at
every point `x` where `symmetryMultiplier X h x ≠ 0`, scaling `symmetryMultivector Γ X` by
`(-1)^{k+3} (h̃(x))⁻¹` recovers `Γ(x)` as the Hamiltonian vector at `x`. -/
theorem hamiltonianVectorFieldOf_rescaledOnOpenDense {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 3), IsConstantOfMotion Γ (h r))
    {x : M} (hx : symmetryMultiplier X h x ≠ 0) :
    ((((-1 : ℝ) ^ (k + 3) * (symmetryMultiplier X h x)⁻¹) •
      symmetryMultivector Γ X).hamiltonianVectorFieldOf h) x = Γ x := by
  have hlin : ∀ (c : ℝ) (P : SmoothMultivector I M (k + 4)),
      (c • P).hamiltonianVectorFieldOf h = c • P.hamiltonianVectorFieldOf h := fun c P ↦ by
    apply (derivationEquivSmoothVectorField (I := I) (E := E) (M := M)).symm.injective
    rw [ContMDiffSection.derivationEquivSmoothVectorField_symm_apply,
      ContMDiffSection.derivationEquivSmoothVectorField_symm_apply]; ext f y
    rw [SmoothMultivector.vectorFieldDerivation_hamiltonianVectorFieldOf,
      SmoothMultivector.bracket_smul_real, ContMDiffSection.vectorFieldDerivation_apply_apply,
      show (c • P.hamiltonianVectorFieldOf h) y = c • P.hamiltonianVectorFieldOf h y from
        congrFun (ContMDiffSection.coe_smul c _) y,
      map_smul, ← ContMDiffSection.vectorFieldDerivation_apply_apply,
      SmoothMultivector.vectorFieldDerivation_hamiltonianVectorFieldOf]; rfl
  rw [hlin, hamiltonianVectorFieldOf_symmetryMultivector Γ X hh]
  change ((-1 : ℝ) ^ (k + 3) * (symmetryMultiplier X h x)⁻¹) •
      ((((-1 : ℝ) ^ (k + 3) • symmetryMultiplier X h) • Γ) x) = Γ x
  rw [ContMDiffSection.smul_apply, smul_smul]
  have hsq : (-1 : ℝ) ^ (k + 3) * (-1 : ℝ) ^ (k + 3) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hone : ((-1 : ℝ) ^ (k + 3) * (symmetryMultiplier X h x)⁻¹) *
      (((-1 : ℝ) ^ (k + 3) • symmetryMultiplier X h) x) = 1 := by
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, ← mul_assoc (symmetryMultiplier X h x)⁻¹, mul_comm (symmetryMultiplier X h x)⁻¹,
      mul_assoc, ← mul_assoc ((-1 : ℝ) ^ (k + 3)), hsq, one_mul, inv_mul_cancel₀ hx]
  rw [hone, one_smul]

/-! ### Global rescaled generalized Hamiltonian structure `𝒥` (`main.tex:370, 480`) -/

/-- `invSymmetryMultiplier X h hne` is a constant of motion of `Γ`. -/
theorem isConstantOfMotion_invSymmetryMultiplier {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓ : ∀ i : Fin (k + 5), VectorField.mlieBracket I (X i) Γ = 0)
    {h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 3), IsConstantOfMotion Γ (h r))
    (hne : ∀ x : M, symmetryMultiplier X h x ≠ 0) :
    IsConstantOfMotion Γ (invSymmetryMultiplier X h hne) := by
  change vectorFieldDerivation Γ (invSymmetryMultiplier X h hne) = 0
  have hmul : symmetryMultiplier X h * invSymmetryMultiplier X h hne =
      ((-1 : ℝ) ^ (k + 3)) • (1 : C^∞⟮I, M; ℝ⟯) := by
    ext x; simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, ContMDiffMap.coe_one,
      Pi.mul_apply, Pi.smul_apply, Pi.one_apply, invSymmetryMultiplier_apply, smul_eq_mul]
    rw [mul_left_comm, mul_inv_cancel₀ (hne x), mul_one]
  have hder := congrArg (vectorFieldDerivation Γ) hmul
  rw [Derivation.leibniz, Derivation.map_smul_of_tower, Derivation.map_one_eq_zero, smul_zero,
    isConstantOfMotion_symmetryMultiplier hΓ hh, smul_zero, add_zero] at hder
  ext x; have hx := DFunLike.congr_fun hder x
  simp only [ContMDiffMap.coe_zero, Pi.zero_apply, smul_eq_mul] at hx ⊢
  exact (mul_eq_zero.mp hx).resolve_left (hne x)

/-- **Theorem 3.1, rescaled generalized Poisson structure (`main.tex:370, 480`)**:
whenever `symmetryMultiplier X h` is nowhere vanishing (holding for all dimensions without needing
`2s > n + 4`), `rescaledSymmetryMultivector Γ X h hne` defines a generalized `(k + 4)`-Poisson
structure on `M`. -/
theorem isGeneralizedPoisson_rescaledSymmetryMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hrel : IsRelaxedSymmetryFamily Γ X)
    {h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 3), IsConstantOfMotion Γ (h r))
    (hne : ∀ x : M, symmetryMultiplier X h x ≠ 0) :
    (rescaledSymmetryMultivector Γ X h hne).IsGeneralizedPoisson := by
  rw [rescaledSymmetryMultivector_def]
  exact (isGeneralizedPoisson_symmetryMultivector hrel).smul_of_eq_ofVectorField_wedge Γ
    (symmetryReducedMultivector X) (coe_symmetryMultivector_eq_wedge Γ X)
    (isConstantOfMotion_invSymmetryMultiplier
      ((isRelaxedSymmetryFamily_iff Γ X).mp hrel).1 hh hne)

/-- Under `rescaledSymmetryMultivector Γ X h hne`, `Γ` is the exact generalized Hamiltonian vector
field associated with `h = (h₁, …, h_{s-2})` (`main.tex:370, 480`). -/
theorem hamiltonianVectorFieldOf_rescaledSymmetryMultivector {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 3), IsConstantOfMotion Γ (h r))
    (hne : ∀ x : M, symmetryMultiplier X h x ≠ 0) :
    (rescaledSymmetryMultivector Γ X h hne).hamiltonianVectorFieldOf h = Γ := by
  apply (derivationEquivSmoothVectorField (I := I) (E := E) (M := M)).symm.injective
  rw [ContMDiffSection.derivationEquivSmoothVectorField_symm_apply,
    ContMDiffSection.derivationEquivSmoothVectorField_symm_apply]; ext f x
  rw [SmoothMultivector.vectorFieldDerivation_hamiltonianVectorFieldOf,
    rescaledSymmetryMultivector_def, SmoothMultivector.bracket_smul_smooth,
    bracket_symmetryMultivector_snoc Γ X hh f]
  simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, Pi.mul_apply, Pi.smul_apply,
    invSymmetryMultiplier_apply, smul_eq_mul]
  have hsq : (-1 : ℝ) ^ (k + 3) * (-1 : ℝ) ^ (k + 3) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ (k + 3) * (symmetryMultiplier X h x)⁻¹ *
        ((-1 : ℝ) ^ (k + 3) * (symmetryMultiplier X h x * vectorFieldDerivation Γ f x))
      = ((-1 : ℝ) ^ (k + 3) * (-1 : ℝ) ^ (k + 3)) *
          ((symmetryMultiplier X h x)⁻¹ * symmetryMultiplier X h x) *
          vectorFieldDerivation Γ f x := by ring
    _ = vectorFieldDerivation Γ f x := by rw [hsq, inv_mul_cancel₀ (hne x)]; ring

/-- `Γ` is generalized Hamiltonian with respect to `rescaledSymmetryMultivector Γ X h hne`. -/
theorem isGeneralizedHamiltonian_rescaledSymmetryMultivector {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 3), IsConstantOfMotion Γ (h r))
    (hne : ∀ x : M, symmetryMultiplier X h x ≠ 0) :
    (rescaledSymmetryMultivector Γ X h hne).IsGeneralizedHamiltonian Γ :=
  ⟨h, hh, (hamiltonianVectorFieldOf_rescaledSymmetryMultivector Γ X hh hne).symm⟩

/-- `rescaledSymmetryMultivector Γ X h hne` remains non-decomposable and not Nambu–Poisson whenever
`Γ ∧ X₁ ∧ ⋯ ∧ X_s ≢ 0`. -/
theorem not_isDecomposable_and_not_isNambuPoisson_rescaledSymmetryMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯}
    (hne : ∀ x : M, symmetryMultiplier X h x ≠ 0)
    (hlin : ∃ x₀ : M, (SmoothMultivector.wedgeVectorFields (Fin.cons Γ X)) x₀ ≠ 0) :
    ¬ (rescaledSymmetryMultivector Γ X h hne).IsDecomposable ∧
      ¬ (rescaledSymmetryMultivector Γ X h hne).IsNambuPoisson := by
  obtain ⟨x₀, hx₀⟩ := hlin; have : NeZero (k + 4) := ⟨by omega⟩
  have hc : (-1 : ℝ) ^ (k + 3) * (symmetryMultiplier X h x₀)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero (hne x₀))
  have hnot_pt : ¬ (rescaledSymmetryMultivector Γ X h hne).IsPointwiseDecomposableAt x₀ := by
    change rescaledSymmetryMultivector Γ X h hne x₀ ∉ Set.range (exteriorPower.ιMulti ℝ (k + 4))
    rw [rescaledSymmetryMultivector_apply]
    exact not_mem_range_ιMulti_smul hc (not_isPointwiseDecomposableAt_symmetryMultivector hx₀)
  exact ⟨SmoothMultivector.not_isDecomposable_of_not_isPointwiseDecomposableAt hnot_pt,
    fun hN ↦ hnot_pt
      (SmoothMultivector.IsNambuPoisson.isPointwiseDecomposableAt (by omega : 2 ≤ k + 3) hN x₀)⟩

end ContractionsAndRescaling
end SymmetryRescaling
end
end Papers.arxiv_2510_08307

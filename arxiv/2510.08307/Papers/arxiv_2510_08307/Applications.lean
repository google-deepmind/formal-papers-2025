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

public import Papers.arxiv_2510_08307.OddOrderCriteria
public import Papers.arxiv_2510_08307.SchoutenGradedIdentities
public import Papers.arxiv_2510_08307.CoordinateSpace

import PaperLib.LinearAlgebra.ExteriorPower.WeitzenbockDecomposability
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Applications of Non-Decomposable Generalized Poisson Geometry to Dynamical Systems

Complete formalization of Section 4 of C. Sardón and X. Zhao, *(Quasi) Hamiltonian Systems and
Non-Decomposable Poisson Geometry* (`arXiv:2510.08307v1`, `main.tex:695-1052`), realized on the
standard finite-dimensional smooth manifolds `Fin d → ℝ` (`𝓘(ℝ, Fin d → ℝ)`):

1. **Synchronized six-plane rotations on `ℝ¹²`** (`main.tex:696-788`): dynamical vector field
   `example41Gamma`, three conserved bilinear invariants `example41H`, five commuting cross-plane
   symmetries `example41Y`, `3 × 3` determinant `example41Det` with open-dense nonvanishing locus,
   non-decomposable generalized `4`-Poisson tensor `example41Tensor`, and quasi-generalized
   Hamiltonian recovery of `example41Gamma` under both argument-ordering sign conventions.
2. **Translational drift on `ℝ⁷` and reduced `4`-Poisson structures** (`main.tex:791-878`):
   non-decomposable generalized `5`-Poisson tensor `example42Tensor` that fails Takhtajan's
   Nambu–Poisson Fundamental Identity, unit rescaling multiplier `h̃ = 1`, generalized Hamiltonian
   recovery of `example42Gamma`, and reduced non-decomposable generalized `4`-Poisson tensors
   `example42Reduced₁` and `example42Reduced₂`.
3. **One-angle integrable system with five actions on `ℝ⁶`** (`main.tex:881-953`): constant
   nonzero drift `integrableConstTensor` and smooth action-dependent frequency family
   `integrableFreqTensor` whose `7`-vector self-Schouten bracket vanishes identically by dimension
   (`6 < 7`), yielding non-decomposable generalized `4`-Poisson structures and generalized
   Hamiltonian drift conserving all five actions.

## Main declarations

- Synchronized rotations on `ℝ¹²`: `example41Gamma`, `example41H`, `example41Y`,
  `example41Matrix`, `example41Det`, `example41DetFun`, `example41Tensor`,
  `isOpen_example41Det_ne_zero`, `dense_example41Det_ne_zero`, `example41Det_zero_at_nonzero`,
  `isGeneralizedPoisson_example41Tensor`, `not_isDecomposable_example41Tensor`,
  `bracket_example41Tensor_cons`, `bracket_example41Tensor_snoc`,
  `isQuasiGeneralizedHamiltonian_example41Tensor`.
- Translational `5`-Poisson and reduced `4`-Poisson structures on `ℝ⁷`: `example42Gamma`,
  `example42X`, `example42H`, `example42Tensor`, `isGeneralizedPoisson_example42Tensor`,
  `not_isDecomposable_example42Tensor`, `not_isNambuPoisson_example42Tensor`,
  `isGeneralizedHamiltonian_example42Tensor`, `example42Reduced₁`, `example42Reduced₂`.
- One-angle integrable drift on `ℝ⁶`: `integrableDriftGamma`, `integrableActions`,
  `integrableConstTensor`, `integrableFreqTensor`, `isGeneralizedPoisson_integrableFreqTensor`,
  `not_isDecomposable_integrableFreqTensor`, `isGeneralizedHamiltonian_integrableFreqTensor`.

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 4):
  - Example 4.1 (`main.tex:696-788`),
  - Example 4.2 (`main.tex:791-878`),
  - Subsection 4.1 & Remarks 4.1–4.2 (`main.tex:881-953`).
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

open SmoothMultivector

noncomputable section

/-! ### Internal coordinate-derivation, Lie-bracket, and decomposability helpers -/

section PrivateHelpers

private abbrev SmoothFun (d : ℕ) := C^∞⟮𝓘(ℝ, Fin d → ℝ), Fin d → ℝ; ℝ⟯

private abbrev SmoothVec (d : ℕ) :=
  Cₛ^∞⟮𝓘(ℝ, Fin d → ℝ); Fin d → ℝ, (TangentSpace 𝓘(ℝ, Fin d → ℝ) : (Fin d → ℝ) → Type _)⟯

@[simp]
private lemma vfd_smul_smooth {d : ℕ} (φ : SmoothFun d) (X : SmoothVec d) (f : SmoothFun d) :
    vectorFieldDerivation (φ • X) f = φ * vectorFieldDerivation X f := by
  ext x
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffSection.smul_apply, map_smul,
    smul_eq_mul, ← ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply]

private lemma vfd_add_vf {d : ℕ} (X Y : SmoothVec d) (f : SmoothFun d) :
    vectorFieldDerivation (X + Y) f =
      vectorFieldDerivation X f + vectorFieldDerivation Y f := by
  rw [map_add, add_apply]

private lemma vfd_sub_vf {d : ℕ} (X Y : SmoothVec d) (f : SmoothFun d) :
    vectorFieldDerivation (X - Y) f =
      vectorFieldDerivation X f - vectorFieldDerivation Y f := by
  rw [map_sub, sub_apply]

private lemma vfd_neg_vf {d : ℕ} (X : SmoothVec d) (f : SmoothFun d) :
    vectorFieldDerivation (-X) f = -vectorFieldDerivation X f := by
  rw [map_neg, neg_apply]

private lemma vfd_zero_vf {d : ℕ} (f : SmoothFun d) :
    vectorFieldDerivation (0 : SmoothVec d) f = 0 := by
  rw [map_zero, zero_apply]

private lemma vfd_sum_vf {ι : Type*} {d : ℕ} (s : Finset ι) (X : ι → SmoothVec d)
    (f : SmoothFun d) :
    vectorFieldDerivation (∑ i ∈ s, X i) f = ∑ i ∈ s, vectorFieldDerivation (X i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vfd_add_vf, ih]

@[simp]
private lemma vfd_fun_add {d : ℕ} (X : SmoothVec d) (f g : SmoothFun d) :
    vectorFieldDerivation X (f + g) = vectorFieldDerivation X f + vectorFieldDerivation X g :=
  map_add (vectorFieldDerivation X) f g

@[simp]
private lemma vfd_fun_sub {d : ℕ} (X : SmoothVec d) (f g : SmoothFun d) :
    vectorFieldDerivation X (f - g) = vectorFieldDerivation X f - vectorFieldDerivation X g :=
  map_sub (vectorFieldDerivation X) f g

private lemma vfd_fun_mul {d : ℕ} (X : SmoothVec d) (f g : SmoothFun d) :
    vectorFieldDerivation X (f * g) =
      f * vectorFieldDerivation X g + g * vectorFieldDerivation X f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

@[simp]
private lemma vfd_fun_neg {d : ℕ} (X : SmoothVec d) (f : SmoothFun d) :
    vectorFieldDerivation X (-f) = -vectorFieldDerivation X f :=
  map_neg (vectorFieldDerivation X) f

private lemma vfd_fun_smul {d : ℕ} (X : SmoothVec d) (c : ℝ) (f : SmoothFun d) :
    vectorFieldDerivation X (c • f) = c • vectorFieldDerivation X f :=
  (vectorFieldDerivation X).map_smul c f

private lemma vfd_coordVec_coordFun_eval {d : ℕ} (i j : Fin d) (x : Fin d → ℝ) :
    vectorFieldDerivation (coordVec d i) (coordFun d j) x = if j = i then 1 else 0 := by
  rw [vectorFieldDerivation_coordVec_coordFun]
  split_ifs <;> rfl

private lemma mlieBracket_symm_zero {d : ℕ} {U V : SmoothVec d}
    (h : VectorField.mlieBracket 𝓘(ℝ, Fin d → ℝ) U V = 0) :
    VectorField.mlieBracket 𝓘(ℝ, Fin d → ℝ) V U = 0 := by
  rw [mlieBracket_eq_zero_iff_forall_coordFun] at h ⊢
  intro j
  exact (h j).symm

private lemma linearIndependent_at_of_coordFun {d m : ℕ} (V : Fin m → SmoothVec d)
    (x₀ : Fin d → ℝ)
    (h : LinearIndependent ℝ
      (fun r : Fin m ↦ fun i : Fin d ↦ vectorFieldDerivation (V r) (coordFun d i) x₀)) :
    LinearIndependent ℝ (fun r : Fin m ↦ V r x₀) := by
  refine LinearIndependent.of_comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).toLinearEquiv.toLinearMap ?_
  convert h using 1
  ext r i
  exact (vectorFieldDerivation_coordFun_apply (V r) i x₀).symm

private lemma not_isPointwiseDecomposableAt_four_of_linIndep {d : ℕ}
    (V : Fin 6 → SmoothVec d) (x₀ : Fin d → ℝ)
    (hli : LinearIndependent ℝ (fun r : Fin 6 ↦ V r x₀)) :
    ¬ (wedgeVectorFields ![V 0, V 1, V 2, V 3] +
        wedgeVectorFields ![V 0, V 1, V 4, V 5]).IsPointwiseDecomposableAt x₀ := by
  change (wedgeVectorFields ![V 0, V 1, V 2, V 3] +
      wedgeVectorFields ![V 0, V 1, V 4, V 5]) x₀ ∉
    Set.range (exteriorPower.ιMulti ℝ 4)
  rw [SmoothMultivector.coe_add, wedgeVectorFields_apply, wedgeVectorFields_apply]
  let v : Fin (2 + 4) → TangentSpace 𝓘(ℝ, Fin d → ℝ) x₀ := fun r ↦ V r x₀
  have hli' : LinearIndependent ℝ v := hli
  have h1 : (fun j : Fin 4 ↦ (![V 0, V 1, V 2, V 3] : Fin 4 → SmoothVec d) j x₀) =
      Fin.append (fun i : Fin 2 ↦ v (Fin.castAdd 4 i))
        ![v (Fin.natAdd 2 0), v (Fin.natAdd 2 1)] := by
    ext j; fin_cases j <;> rfl
  have h2 : (fun j : Fin 4 ↦ (![V 0, V 1, V 4, V 5] : Fin 4 → SmoothVec d) j x₀) =
      Fin.append (fun i : Fin 2 ↦ v (Fin.castAdd 4 i))
        ![v (Fin.natAdd 2 2), v (Fin.natAdd 2 3)] := by
    ext j; fin_cases j <;> rfl
  rw [h1, h2]
  exact exteriorPower.common_prefix_two_plane_sum_not_mem_range_ιMulti (k := 2) hli'

private lemma not_isPointwiseDecomposableAt_five_of_linIndep {d : ℕ}
    (V : Fin 7 → SmoothVec d) (x₀ : Fin d → ℝ)
    (hli : LinearIndependent ℝ (fun r : Fin 7 ↦ V r x₀)) :
    ¬ (wedgeVectorFields ![V 0, V 1, V 2, V 3, V 4] +
        wedgeVectorFields ![V 0, V 1, V 2, V 5, V 6]).IsPointwiseDecomposableAt x₀ := by
  change (wedgeVectorFields ![V 0, V 1, V 2, V 3, V 4] +
      wedgeVectorFields ![V 0, V 1, V 2, V 5, V 6]) x₀ ∉
    Set.range (exteriorPower.ιMulti ℝ 5)
  rw [SmoothMultivector.coe_add, wedgeVectorFields_apply, wedgeVectorFields_apply]
  let v : Fin (3 + 4) → TangentSpace 𝓘(ℝ, Fin d → ℝ) x₀ := fun r ↦ V r x₀
  have hli' : LinearIndependent ℝ v := hli
  have h1 : (fun j : Fin 5 ↦ (![V 0, V 1, V 2, V 3, V 4] : Fin 5 → SmoothVec d) j x₀) =
      Fin.append (fun i : Fin 3 ↦ v (Fin.castAdd 4 i))
        ![v (Fin.natAdd 3 0), v (Fin.natAdd 3 1)] := by
    ext j; fin_cases j <;> rfl
  have h2 : (fun j : Fin 5 ↦ (![V 0, V 1, V 2, V 5, V 6] : Fin 5 → SmoothVec d) j x₀) =
      Fin.append (fun i : Fin 3 ↦ v (Fin.castAdd 4 i))
        ![v (Fin.natAdd 3 2), v (Fin.natAdd 3 3)] := by
    ext j; fin_cases j <;> rfl
  rw [h1, h2]
  exact exteriorPower.common_prefix_two_plane_sum_not_mem_range_ιMulti (k := 3) hli'

private lemma bracket_wedge_cons_of_isConstantOfMotion {d r : ℕ}
    (V₀ : SmoothVec d) (V : Fin r → SmoothVec d) (h : Fin r → SmoothFun d)
    (hconst : ∀ i : Fin r, IsConstantOfMotion V₀ (h i)) (f : SmoothFun d) :
    (wedgeVectorFields (Fin.cons V₀ V : Fin (r + 1) → SmoothVec d)).bracket
        (Fin.cons f h : Fin (r + 1) → SmoothFun d) =
      (wedgeVectorFields V).bracket h * vectorFieldDerivation V₀ f := by
  let V' : Fin (r + 1) → SmoothVec d := Fin.cons V₀ V
  let h' : Fin (r + 1) → SmoothFun d := Fin.cons f h
  change (wedgeVectorFields V').bracket h' = _
  ext x
  rw [bracket_wedgeVectorFields_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    bracket_wedgeVectorFields_apply, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have htail : ∑ k : Fin r, (-1 : ℝ) ^ (k.succ : ℕ) *
      (Matrix.of fun i j : Fin (r + 1) ↦ vectorFieldDerivation (V' j) (h' i) x) k.succ 0 *
      ((Matrix.of fun i j : Fin (r + 1) ↦
        vectorFieldDerivation (V' j) (h' i) x).submatrix k.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : vectorFieldDerivation V₀ (h k) x = 0 := by
      have hc : vectorFieldDerivation V₀ (h k) = 0 := hconst k
      simpa using DFunLike.congr_fun hc x
    have hmat : (Matrix.of fun i j : Fin (r + 1) ↦
        vectorFieldDerivation (V' j) (h' i) x) k.succ 0 = 0 := by
      simpa [V', h'] using hk0
    rw [hmat, mul_zero, zero_mul]
  rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul]
  simp only [V', h', Matrix.of_apply, Fin.cons_zero, Fin.succAbove_zero]
  exact mul_comm _ _

private lemma bracket_snoc_eq_neg_one_pow_cons {d r : ℕ}
    (𝒩 : SmoothMultivector 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) (r + 1))
    (h : Fin r → SmoothFun d) (f : SmoothFun d) :
    𝒩.bracket (Fin.snoc h f) = (-1 : ℝ) ^ r • 𝒩.bracket (Fin.cons f h) := by
  have hcomp : (Fin.cons f h : Fin (r + 1) → SmoothFun d) =
      (Fin.snoc h f : Fin (r + 1) → SmoothFun d) ∘ ⇑(Fin.last r).cycleRange.symm := by
    funext k
    cases k using Fin.cases with
    | zero =>
      rw [Function.comp_apply, Fin.cycleRange_symm_zero, Fin.snoc_last, Fin.cons_zero]
    | succ j =>
      rw [Function.comp_apply, Fin.cycleRange_symm_succ, Fin.succAbove_last, Fin.snoc_castSucc,
        Fin.cons_succ]
  have hp := 𝒩.bracket_comp_perm (Fin.snoc h f) (Fin.last r).cycleRange.symm
  rw [← hcomp, Equiv.Perm.sign_symm, Fin.sign_cycleRange, Fin.val_last] at hp
  have hcast : ((((-1 : ℤˣ) ^ r : ℤˣ) : ℤ) : ℝ) = (-1 : ℝ) ^ r := by push_cast; rfl
  change 𝒩.bracket (Fin.cons f h) = ((((-1 : ℤˣ) ^ r : ℤˣ) : ℤ) : ℝ) • 𝒩.bracket (Fin.snoc h f)
    at hp
  rw [hcast] at hp
  have hsq : ((-1 : ℝ) ^ r) * ((-1 : ℝ) ^ r) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hp, smul_smul, hsq, one_smul]

private lemma isPointwiseDecomposableAt_of_isNambuPoisson
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
    {r : ℕ} (hr : 2 ≤ r) {N : SmoothMultivector I M (r + 1)} (hN : N.IsNambuPoisson)
    (x₀ : M) : N.IsPointwiseDecomposableAt x₀ := by
  have hne : NeZero r := ⟨by omega⟩
  refine exteriorPower.mem_range_ιMulti_of_contract_wedge_interiorDual_add_eq_zero hr ?_
  intro α δ i
  have hint (β : Dual ℝ (TangentSpace I x₀)) :
      exteriorPower.interiorDual ℝ r β (N x₀) = interiorCovector β (N x₀) :=
    Subtype.ext
      ((exteriorPower.coe_interiorDual β (N x₀)).trans (coe_interiorCovector β (N x₀)).symm)
  rw [hint α, hint (δ i)]
  let σ : Equiv.Perm (Fin r) := Equiv.swap 0 i
  let s : ℝ := (Equiv.Perm.sign σ : ℝ)
  have hs_ne : s ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [s, h1]
  let δ' : Fin r → Dual ℝ (TangentSpace I x₀) := δ ∘ σ
  have hδ0 : δ' 0 = δ i := by simp [δ', σ]
  have hupd : Function.update δ' 0 α = (Function.update δ i α) ∘ σ := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp [δ', σ]
    · have hσk : σ k ≠ i := fun h ↦ hk (σ.injective (by simpa [σ] using h))
      simp [δ', hk, hσk]
  have hperm1 : exteriorPower.ιMulti ℝ r δ' = s • exteriorPower.ιMulti ℝ r δ := by
    rw [show δ' = δ ∘ σ from rfl, (exteriorPower.ιMulti ℝ r).map_perm, Units.smul_def,
      ← Int.cast_smul_eq_zsmul ℝ]
  have hperm2 : exteriorPower.ιMulti ℝ r (Function.update δ' 0 α) =
      s • exteriorPower.ιMulti ℝ r (Function.update δ i α) := by
    rw [hupd, (exteriorPower.ιMulti ℝ r).map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  have h0 := IsNambuPoisson.contract_wedge_interiorCovector_add_eq_zero hN x₀ α δ'
  rw [hδ0, hperm1, hperm2] at h0
  simp only [map_smul, LinearMap.smul_apply, ← smul_add] at h0
  exact (smul_eq_zero.mp h0).resolve_left hs_ne

end PrivateHelpers

/-! ### Synchronized six-plane rotations on `ℝ¹²` -/

section Example41

/-- Dynamical vector field generating simultaneous rotations in the six coordinate planes of
`ℝ¹²`: `Γ = ∑_{i=0}^5 (x_{2i+1} ∂_{2i} - x_{2i} ∂_{2i+1})`. -/
def example41Gamma :
    Cₛ^∞⟮𝓘(ℝ, Fin 12 → ℝ); Fin 12 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 12 → ℝ) : (Fin 12 → ℝ) → Type _)⟯ :=
  ∑ i : Fin 6,
    (coordFun 12 ⟨2 * i.1 + 1, by omega⟩ • coordVec 12 ⟨2 * i.1, by omega⟩ -
      coordFun 12 ⟨2 * i.1, by omega⟩ • coordVec 12 ⟨2 * i.1 + 1, by omega⟩)

/-- Definitional expansion of `example41Gamma`. -/
theorem example41Gamma_def :
    example41Gamma =
      ∑ i : Fin 6,
        (coordFun 12 ⟨2 * i.1 + 1, by omega⟩ • coordVec 12 ⟨2 * i.1, by omega⟩ -
          coordFun 12 ⟨2 * i.1, by omega⟩ • coordVec 12 ⟨2 * i.1 + 1, by omega⟩) := by
  rfl

/-- Three quadratic first integrals `(h₁, h₂, h₃)` of `example41Gamma` on `ℝ¹²`. -/
def example41H : Fin 3 → C^∞⟮𝓘(ℝ, Fin 12 → ℝ), Fin 12 → ℝ; ℝ⟯ :=
  ![coordFun 12 0 * coordFun 12 2 + coordFun 12 1 * coordFun 12 3,
    coordFun 12 0 * coordFun 12 3 - coordFun 12 1 * coordFun 12 2,
    coordFun 12 4 * coordFun 12 6 + coordFun 12 5 * coordFun 12 7]

@[simp]
theorem example41H_zero :
    example41H 0 = coordFun 12 0 * coordFun 12 2 + coordFun 12 1 * coordFun 12 3 := by rfl

@[simp]
theorem example41H_one :
    example41H 1 = coordFun 12 0 * coordFun 12 3 - coordFun 12 1 * coordFun 12 2 := by rfl

@[simp]
theorem example41H_two :
    example41H 2 = coordFun 12 4 * coordFun 12 6 + coordFun 12 5 * coordFun 12 7 := by rfl

/-- Five commuting cross-plane symmetry vector fields `Y₁, …, Y₅` on `ℝ¹²`. -/
def example41Y :
    Fin 5 → Cₛ^∞⟮𝓘(ℝ, Fin 12 → ℝ); Fin 12 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 12 → ℝ) : (Fin 12 → ℝ) → Type _)⟯ :=
  ![coordFun 12 0 • coordVec 12 2 + coordFun 12 1 • coordVec 12 3,
    coordFun 12 0 • coordVec 12 3 - coordFun 12 1 • coordVec 12 2,
    coordFun 12 4 • coordVec 12 6 + coordFun 12 5 • coordVec 12 7,
    coordFun 12 4 • coordVec 12 7 - coordFun 12 5 • coordVec 12 6,
    coordFun 12 8 • coordVec 12 10 + coordFun 12 9 • coordVec 12 11]

@[simp]
theorem example41Y_zero :
    example41Y 0 = coordFun 12 0 • coordVec 12 2 + coordFun 12 1 • coordVec 12 3 := by rfl

@[simp]
theorem example41Y_one :
    example41Y 1 = coordFun 12 0 • coordVec 12 3 - coordFun 12 1 • coordVec 12 2 := by rfl

@[simp]
theorem example41Y_two :
    example41Y 2 = coordFun 12 4 • coordVec 12 6 + coordFun 12 5 • coordVec 12 7 := by rfl

@[simp]
theorem example41Y_three :
    example41Y 3 = coordFun 12 4 • coordVec 12 7 - coordFun 12 5 • coordVec 12 6 := by rfl

@[simp]
theorem example41Y_four :
    example41Y 4 = coordFun 12 8 • coordVec 12 10 + coordFun 12 9 • coordVec 12 11 := by rfl

/-- Non-decomposable generalized `4`-Poisson multivector field
`𝒩 = Γ ∧ Y₁ ∧ Y₂ ∧ Y₃ + Γ ∧ Y₁ ∧ Y₄ ∧ Y₅` on `ℝ¹²`. -/
def example41Tensor : SmoothMultivector 𝓘(ℝ, Fin 12 → ℝ) (Fin 12 → ℝ) 4 :=
  wedgeVectorFields ![example41Gamma, example41Y 0, example41Y 1, example41Y 2] +
    wedgeVectorFields ![example41Gamma, example41Y 0, example41Y 3, example41Y 4]

/-- Definitional expansion of `example41Tensor`. -/
theorem example41Tensor_def :
    example41Tensor =
      wedgeVectorFields ![example41Gamma, example41Y 0, example41Y 1, example41Y 2] +
        wedgeVectorFields ![example41Gamma, example41Y 0, example41Y 3, example41Y 4] := by
  rfl

private lemma vfd_rotPlane (a b k : Fin 12) :
    vectorFieldDerivation (coordFun 12 b • coordVec 12 a - coordFun 12 a • coordVec 12 b)
        (coordFun 12 k) =
      (if k = a then coordFun 12 b else 0) - (if k = b then coordFun 12 a else 0) := by
  rw [vfd_sub_vf, vfd_smul_smooth, vfd_smul_smooth, vectorFieldDerivation_coordVec_coordFun,
    vectorFieldDerivation_coordVec_coordFun]
  split_ifs <;> simp

private lemma vfd_example41Gamma_coordFun (k : Fin 12) :
    vectorFieldDerivation example41Gamma (coordFun 12 k) =
      ∑ i : Fin 6,
        ((if k = ⟨2 * i.1, by omega⟩ then coordFun 12 ⟨2 * i.1 + 1, by omega⟩ else 0) -
          (if k = ⟨2 * i.1 + 1, by omega⟩ then coordFun 12 ⟨2 * i.1, by omega⟩ else 0)) := by
  rw [example41Gamma_def, vfd_sum_vf]
  exact Finset.sum_congr rfl fun i _ ↦ vfd_rotPlane _ _ k

@[simp]
private lemma vfd_example41Gamma_coordFun_eval (k : Fin 12) :
    vectorFieldDerivation example41Gamma (coordFun 12 k) =
      ![coordFun 12 1, -coordFun 12 0, coordFun 12 3, -coordFun 12 2,
        coordFun 12 5, -coordFun 12 4, coordFun 12 7, -coordFun 12 6,
        coordFun 12 9, -coordFun 12 8, coordFun 12 11, -coordFun 12 10] k := by
  fin_cases k <;>
    · rw [vfd_example41Gamma_coordFun, Fin.sum_univ_six]
      ext x
      simp [Fin.ext_iff]

/-- Each invariant `example41H j` (`j = 0, 1, 2`) is a constant of motion of `example41Gamma`. -/
theorem isConstantOfMotion_example41Gamma_example41H (j : Fin 3) :
    IsConstantOfMotion example41Gamma (example41H j) := by
  change vectorFieldDerivation example41Gamma (example41H j) = 0
  fin_cases j
  · change vectorFieldDerivation example41Gamma (example41H 0) = 0
    rw [example41H_zero]
    ext x
    simp
    ring
  · change vectorFieldDerivation example41Gamma (example41H 1) = 0
    rw [example41H_one]
    ext x
    simp
    ring
  · change vectorFieldDerivation example41Gamma (example41H 2) = 0
    rw [example41H_two]
    ext x
    simp
    ring

private lemma vfd_example41Y_evenPair (i : Fin 5) :
    vectorFieldDerivation (example41Y i) (coordFun 12 0) = 0 ∧
      vectorFieldDerivation (example41Y i) (coordFun 12 1) = 0 ∧
      vectorFieldDerivation (example41Y i) (coordFun 12 4) = 0 ∧
      vectorFieldDerivation (example41Y i) (coordFun 12 5) = 0 ∧
      vectorFieldDerivation (example41Y i) (coordFun 12 8) = 0 ∧
      vectorFieldDerivation (example41Y i) (coordFun 12 9) = 0 := by
  fin_cases i <;> simp

private lemma vfd_example41Y_example41Y_coordFun (i j : Fin 5) (k : Fin 12) :
    vectorFieldDerivation (example41Y i) (vectorFieldDerivation (example41Y j) (coordFun 12 k)) =
      0 := by
  obtain ⟨h0, h1, h4, h5, h8, h9⟩ := vfd_example41Y_evenPair i
  fin_cases j
  · change vectorFieldDerivation (example41Y i)
      (vectorFieldDerivation (example41Y 0) (coordFun 12 k)) = 0
    rw [example41Y_zero, vfd_add_vf, vfd_smul_smooth, vfd_smul_smooth,
      vectorFieldDerivation_coordVec_coordFun, vectorFieldDerivation_coordVec_coordFun]
    split_ifs <;> simp [h0, h1]
  · change vectorFieldDerivation (example41Y i)
      (vectorFieldDerivation (example41Y 1) (coordFun 12 k)) = 0
    rw [example41Y_one, vfd_sub_vf, vfd_smul_smooth, vfd_smul_smooth,
      vectorFieldDerivation_coordVec_coordFun, vectorFieldDerivation_coordVec_coordFun]
    split_ifs <;> simp [h0, h1]
  · change vectorFieldDerivation (example41Y i)
      (vectorFieldDerivation (example41Y 2) (coordFun 12 k)) = 0
    rw [example41Y_two, vfd_add_vf, vfd_smul_smooth, vfd_smul_smooth,
      vectorFieldDerivation_coordVec_coordFun, vectorFieldDerivation_coordVec_coordFun]
    split_ifs <;> simp [h4, h5]
  · change vectorFieldDerivation (example41Y i)
      (vectorFieldDerivation (example41Y 3) (coordFun 12 k)) = 0
    rw [example41Y_three, vfd_sub_vf, vfd_smul_smooth, vfd_smul_smooth,
      vectorFieldDerivation_coordVec_coordFun, vectorFieldDerivation_coordVec_coordFun]
    split_ifs <;> simp [h4, h5]
  · change vectorFieldDerivation (example41Y i)
      (vectorFieldDerivation (example41Y 4) (coordFun 12 k)) = 0
    rw [example41Y_four, vfd_add_vf, vfd_smul_smooth, vfd_smul_smooth,
      vectorFieldDerivation_coordVec_coordFun, vectorFieldDerivation_coordVec_coordFun]
    split_ifs <;> simp [h8, h9]

/-- The cross-plane vector fields `example41Y` pairwise commute: `[Y_i, Y_j] = 0`. -/
theorem mlieBracket_example41Y (i j : Fin 5) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 12 → ℝ) (example41Y i) (example41Y j) = 0 := by
  rw [mlieBracket_eq_zero_iff_forall_coordFun]
  intro k
  rw [vfd_example41Y_example41Y_coordFun, vfd_example41Y_example41Y_coordFun]

/-- Every cross-plane symmetry `example41Y i` commutes with the dynamical generator
`example41Gamma`: `[Y_i, Γ] = 0`. -/
theorem mlieBracket_example41Y_example41Gamma (i : Fin 5) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 12 → ℝ) (example41Y i) example41Gamma = 0 := by
  rw [mlieBracket_eq_zero_iff_forall_coordFun]
  intro k
  fin_cases i <;> fin_cases k <;> simp

private def example41WitnessPt : Fin 12 → ℝ :=
  ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]

private lemma linearIndependent_example41_at_witness :
    LinearIndependent ℝ
      (fun r : Fin 6 ↦ (Fin.cons example41Gamma example41Y : Fin 6 → SmoothVec 12) r
        example41WitnessPt) := by
  refine linearIndependent_at_of_coordFun _ example41WitnessPt ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  have hcoord (k : Fin 12) :
      g 0 * vectorFieldDerivation example41Gamma (coordFun 12 k) example41WitnessPt +
        g 1 * vectorFieldDerivation (example41Y 0) (coordFun 12 k) example41WitnessPt +
        g 2 * vectorFieldDerivation (example41Y 1) (coordFun 12 k) example41WitnessPt +
        g 3 * vectorFieldDerivation (example41Y 2) (coordFun 12 k) example41WitnessPt +
        g 4 * vectorFieldDerivation (example41Y 3) (coordFun 12 k) example41WitnessPt +
        g 5 * vectorFieldDerivation (example41Y 4) (coordFun 12 k) example41WitnessPt = 0 := by
    have h0 := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six, Pi.zero_apply] at h0
    have c0 : (Fin.cons example41Gamma example41Y : Fin 6 → SmoothVec 12) 0 = example41Gamma := rfl
    have c1 : (Fin.cons example41Gamma example41Y : Fin 6 → SmoothVec 12) 1 = example41Y 0 := rfl
    have c2 : (Fin.cons example41Gamma example41Y : Fin 6 → SmoothVec 12) 2 = example41Y 1 := rfl
    have c3 : (Fin.cons example41Gamma example41Y : Fin 6 → SmoothVec 12) 3 = example41Y 2 := rfl
    have c4 : (Fin.cons example41Gamma example41Y : Fin 6 → SmoothVec 12) 4 = example41Y 3 := rfl
    have c5 : (Fin.cons example41Gamma example41Y : Fin 6 → SmoothVec 12) 5 = example41Y 4 := rfl
    rw [c0, c1, c2, c3, c4, c5] at h0
    linarith
  have h1 := hcoord 1
  have h2 := hcoord 2
  have h3 := hcoord 3
  have h6 := hcoord 6
  have h7 := hcoord 7
  have h10 := hcoord 10
  simp only [Fin.isValue, vfd_example41Gamma_coordFun_eval, Nat.succ_eq_add_one, Nat.reduceAdd,
    cons_val_one, cons_val_zero, example41WitnessPt, ContMDiffMap.coe_neg, Pi.neg_apply,
    coordFun_apply, mul_neg, mul_one, example41Y_zero, map_add, add_apply, vfd_smul_smooth,
    vectorFieldDerivation_coordVec_coordFun, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero,
    ContMDiffMap.coe_zero, Pi.zero_apply, example41Y_one, map_sub, sub_apply, sub_self,
    example41Y_two, example41Y_three, example41Y_four, neg_eq_zero, cons_val, zero_add, zero_sub,
    neg_zero, sub_zero] at h1 h2 h3 h6 h7 h10
  fin_cases r
  · exact h1
  · exact h2
  · exact h3
  · exact h6
  · exact h7
  · exact h10

/-- There exists a point in `ℝ¹²` at which `Γ ∧ Y₁ ∧ Y₂ ∧ Y₃ ∧ Y₄ ∧ Y₅` is nonzero. -/
theorem exists_wedgeVectorFields_example41_ne_zero :
    ∃ x₀ : Fin 12 → ℝ,
      (wedgeVectorFields (Fin.cons example41Gamma example41Y)) x₀ ≠ 0 :=
  ⟨example41WitnessPt, by
    rw [wedgeVectorFields_apply, exteriorPower.ιMulti_ne_zero_iff]
    exact linearIndependent_example41_at_witness⟩

/-- The `3 × 3` Jacobian pairing matrix of `(Y₁, Y₂ + Y₄, Y₃ + Y₅)` against `(h₁, h₂, h₃)` at
`x : Fin 12 → ℝ`. -/
def example41Matrix (x : Fin 12 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    vectorFieldDerivation
      (![example41Y 0, example41Y 1 + example41Y 3, example41Y 2 + example41Y 4] i)
      (example41H j) x

/-- Definitional expansion of `example41Matrix`. -/
theorem example41Matrix_def (x : Fin 12 → ℝ) :
    example41Matrix x =
      Matrix.of fun i j : Fin 3 ↦
        vectorFieldDerivation
          (![example41Y 0, example41Y 1 + example41Y 3, example41Y 2 + example41Y 4] i)
          (example41H j) x := by
  rfl

/-- Explicit diagonal form `diag(x₀² + x₁², x₀² + x₁², x₄² + x₅²)` of `example41Matrix x`. -/
theorem example41Matrix_eq_diagonal (x : Fin 12 → ℝ) :
    example41Matrix x =
      Matrix.diagonal ![(x 0) ^ 2 + (x 1) ^ 2, (x 0) ^ 2 + (x 1) ^ 2, (x 4) ^ 2 + (x 5) ^ 2] := by
  ext i j
  rw [example41Matrix_def, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> ring

/-- Determinant `det(ℳ(x))` of `example41Matrix x`. -/
def example41Det (x : Fin 12 → ℝ) : ℝ :=
  (example41Matrix x).det

/-- Definitional expansion of `example41Det`. -/
theorem example41Det_def (x : Fin 12 → ℝ) :
    example41Det x = (example41Matrix x).det := by
  rfl

/-- Closed-form polynomial expression `((x 0)² + (x 1)²)² * ((x 4)² + (x 5)²)` for
`example41Det x`. -/
theorem example41Det_eq (x : Fin 12 → ℝ) :
    example41Det x = ((x 0) ^ 2 + (x 1) ^ 2) ^ 2 * ((x 4) ^ 2 + (x 5) ^ 2) := by
  rw [example41Det_def, example41Matrix_eq_diagonal, Matrix.det_diagonal, Fin.prod_univ_three]
  simp [sq]

/-- Smooth scalar multiplier function `det(ℳ) ∈ C^∞(ℝ¹²)` for `example41Tensor`. -/
def example41DetFun : C^∞⟮𝓘(ℝ, Fin 12 → ℝ), Fin 12 → ℝ; ℝ⟯ :=
  ((coordFun 12 0) ^ 2 + (coordFun 12 1) ^ 2) ^ 2 *
    ((coordFun 12 4) ^ 2 + (coordFun 12 5) ^ 2)

/-- Definitional expansion of `example41DetFun`. -/
theorem example41DetFun_def :
    example41DetFun =
      ((coordFun 12 0) ^ 2 + (coordFun 12 1) ^ 2) ^ 2 *
        ((coordFun 12 4) ^ 2 + (coordFun 12 5) ^ 2) := by
  rfl

@[simp]
theorem example41DetFun_apply (x : Fin 12 → ℝ) :
    example41DetFun x = example41Det x := by
  rw [example41DetFun_def, example41Det_eq]
  simp

/-- The nonvanishing locus `{x : Fin 12 → ℝ | example41Det x ≠ 0}` is open in `ℝ¹²`. -/
theorem isOpen_example41Det_ne_zero :
    IsOpen {x : Fin 12 → ℝ | example41Det x ≠ 0} := by
  have heq : {x : Fin 12 → ℝ | example41Det x ≠ 0} = example41DetFun ⁻¹' {(0 : ℝ)}ᶜ := by
    ext x; simp
  rw [heq]
  exact isOpen_compl_singleton.preimage example41DetFun.contMDiff.continuous

/-- The nonvanishing locus `{x : Fin 12 → ℝ | example41Det x ≠ 0}` is dense in `ℝ¹²`. -/
theorem dense_example41Det_ne_zero :
    Dense {x : Fin 12 → ℝ | example41Det x ≠ 0} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  let perturb (t : ℝ) : ℝ := if t = 0 then ε / 2 else t
  have hp_ne (t : ℝ) : perturb t ≠ 0 := by
    dsimp only [perturb]
    split_ifs with ht
    · linarith
    · exact ht
  have hp_dist (t : ℝ) : dist (perturb t) t < ε := by
    dsimp only [perturb]
    split_ifs with ht
    · subst ht; rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    · simpa using hε
  let y : Fin 12 → ℝ :=
    Function.update (Function.update x 0 (perturb (x 0))) 4 (perturb (x 4))
  refine ⟨y, ?_, ?_⟩
  · change example41Det y ≠ 0
    rw [example41Det_eq]
    have hy0 : y 0 = perturb (x 0) := by simp [y]
    have hy4 : y 4 = perturb (x 4) := by simp [y]
    have h01 : 0 < (y 0) ^ 2 + (y 1) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hy0 ▸ hp_ne (x 0))) (sq_nonneg _)
    have h45 : 0 < (y 4) ^ 2 + (y 5) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hy4 ▸ hp_ne (x 4))) (sq_nonneg _)
    exact ne_of_gt (mul_pos (sq_pos_of_pos h01) h45)
  · rw [dist_comm, dist_pi_lt_iff hε]
    intro i
    by_cases hi4 : i = 4
    · subst hi4; simpa [y] using hp_dist (x 4)
    · by_cases hi0 : i = 0
      · subst hi0; simpa [y, hi4] using hp_dist (x 0)
      · simp [y, hi4, hi0, hε]

/-- Nonzero vector `e₂ ∈ ℝ¹²` at which `example41Det` vanishes, witnessing that the zero locus of
`example41Det` is `{x₀ = x₁ = 0} ∪ {x₄ = x₅ = 0}` rather than `{0}`. -/
theorem example41Det_zero_at_nonzero :
    Pi.single (2 : Fin 12) (1 : ℝ) ≠ (0 : Fin 12 → ℝ) ∧
      example41Det (Pi.single (2 : Fin 12) (1 : ℝ)) = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h2 := congrFun h 2
    simp at h2
  · rw [example41Det_eq]
    simp

/-- The self-Schouten–Nijenhuis bracket `[𝒩, 𝒩]_S` of `example41Tensor` vanishes identically. -/
theorem schoutenBracket_example41Tensor_self :
    example41Tensor.schoutenBracket example41Tensor = 0 := by
  rw [example41Tensor_def, schoutenBracket_add_left, schoutenBracket_add_right,
    schoutenBracket_add_right]
  have hcomm_all : ∀ (U V : Fin 4 → SmoothVec 12),
      (∀ r, U r = example41Gamma ∨ ∃ i, U r = example41Y i) →
      (∀ s, V s = example41Gamma ∨ ∃ j, V s = example41Y j) →
      (wedgeVectorFields U).schoutenBracket (wedgeVectorFields V) = 0 := by
    intro U V hU hV
    refine schoutenBracket_wedgeVectorFields_eq_zero U V fun a b ↦ ?_
    rcases hU a with hUa | ⟨i, hUa⟩ <;> rcases hV b with hVb | ⟨j, hVb⟩
    · rw [hUa, hVb]; exact VectorField.mlieBracket_self
    · rw [hUa, hVb]; exact mlieBracket_symm_zero (mlieBracket_example41Y_example41Gamma j)
    · rw [hUa, hVb]; exact mlieBracket_example41Y_example41Gamma i
    · rw [hUa, hVb]; exact mlieBracket_example41Y i j
  have hA : ∀ r : Fin 4, (![example41Gamma, example41Y 0, example41Y 1, example41Y 2] r =
      example41Gamma) ∨ ∃ i, ![example41Gamma, example41Y 0, example41Y 1, example41Y 2] r =
        example41Y i := by
    intro r; fin_cases r
    · exact Or.inl rfl
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inr ⟨2, rfl⟩
  have hB : ∀ r : Fin 4, (![example41Gamma, example41Y 0, example41Y 3, example41Y 4] r =
      example41Gamma) ∨ ∃ i, ![example41Gamma, example41Y 0, example41Y 3, example41Y 4] r =
        example41Y i := by
    intro r; fin_cases r
    · exact Or.inl rfl
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨3, rfl⟩
    · exact Or.inr ⟨4, rfl⟩
  rw [hcomm_all _ _ hA hA, hcomm_all _ _ hA hB, hcomm_all _ _ hB hA, hcomm_all _ _ hB hB]
  simp

/-- `example41Tensor` defines a generalized `4`-Poisson structure on `ℝ¹²`. -/
theorem isGeneralizedPoisson_example41Tensor :
    example41Tensor.IsGeneralizedPoisson :=
  (isGeneralizedPoisson_iff_schoutenBracket_eq_zero (by decide : Odd 3)
    example41Tensor).mpr schoutenBracket_example41Tensor_self

/-- `example41Tensor` is non-decomposable on `ℝ¹²`. -/
theorem not_isDecomposable_example41Tensor :
    ¬ example41Tensor.IsDecomposable := by
  refine not_isDecomposable_of_not_isPointwiseDecomposableAt (x := example41WitnessPt) ?_
  rw [example41Tensor_def]
  let V : Fin 6 → SmoothVec 12 :=
    ![example41Gamma, example41Y 0, example41Y 1, example41Y 2, example41Y 3, example41Y 4]
  have hcons : (Fin.cons example41Gamma example41Y : Fin 6 → SmoothVec 12) = V := by
    ext r; fin_cases r <;> rfl
  exact not_isPointwiseDecomposableAt_four_of_linIndep V example41WitnessPt
    (hcons ▸ linearIndependent_example41_at_witness)

/-- Contraction of `example41Tensor` with `(df, dh₁, dh₂, dh₃)` recovers
`+det(ℳ) Γ(f)` for every smooth function `f ∈ C^∞(ℝ¹²)`. -/
theorem bracket_example41Tensor_cons (f : C^∞⟮𝓘(ℝ, Fin 12 → ℝ), Fin 12 → ℝ; ℝ⟯) :
    example41Tensor.bracket ![f, example41H 0, example41H 1, example41H 2] =
      example41DetFun * vectorFieldDerivation example41Gamma f := by
  have hcons : (![f, example41H 0, example41H 1, example41H 2] : Fin 4 → SmoothFun 12) =
      Fin.cons f example41H := by
    ext i; fin_cases i <;> rfl
  have hA : (![example41Gamma, example41Y 0, example41Y 1, example41Y 2] : Fin 4 → SmoothVec 12) =
      Fin.cons example41Gamma ![example41Y 0, example41Y 1, example41Y 2] := by
    ext i; fin_cases i <;> rfl
  have hB : (![example41Gamma, example41Y 0, example41Y 3, example41Y 4] : Fin 4 → SmoothVec 12) =
      Fin.cons example41Gamma ![example41Y 0, example41Y 3, example41Y 4] := by
    ext i; fin_cases i <;> rfl
  rw [example41Tensor_def, bracket_add, hcons, hA, hB,
    bracket_wedge_cons_of_isConstantOfMotion _ _ _ isConstantOfMotion_example41Gamma_example41H,
    bracket_wedge_cons_of_isConstantOfMotion _ _ _ isConstantOfMotion_example41Gamma_example41H,
    ← add_mul]
  congr 1
  ext x
  rw [ContMDiffMap.coe_add, Pi.add_apply, bracket_wedgeVectorFields_apply,
    bracket_wedgeVectorFields_apply, example41DetFun_apply, example41Det_eq]
  have hdet2 : (Matrix.of fun i j : Fin 3 ↦
      vectorFieldDerivation (![example41Y 0, example41Y 3, example41Y 4] j) (example41H i) x).det =
      0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero 1 fun j ↦ ?_
    change vectorFieldDerivation (![example41Y 0, example41Y 3, example41Y 4] j)
      (example41H 1) x = 0
    rw [example41H_one]
    fin_cases j
    · simp; ring
    · simp
    · simp
  have hmat1 : (Matrix.of fun i j : Fin 3 ↦
      vectorFieldDerivation (![example41Y 0, example41Y 1, example41Y 2] j) (example41H i) x) =
      Matrix.diagonal ![(x 0) ^ 2 + (x 1) ^ 2, (x 0) ^ 2 + (x 1) ^ 2,
        (x 4) ^ 2 + (x 5) ^ 2] := by
    ext i j
    rw [Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> ring
  rw [hdet2, add_zero, hmat1, Matrix.det_diagonal, Fin.prod_univ_three]
  simp [sq]

/-- Contraction of `example41Tensor` with `(dh₁, dh₂, dh₃, df)` yields
`-det(ℳ) Γ(f)` for every smooth function `f ∈ C^∞(ℝ¹²)`. -/
theorem bracket_example41Tensor_snoc (f : C^∞⟮𝓘(ℝ, Fin 12 → ℝ), Fin 12 → ℝ; ℝ⟯) :
    example41Tensor.bracket ![example41H 0, example41H 1, example41H 2, f] =
      -(example41DetFun * vectorFieldDerivation example41Gamma f) := by
  have hsnoc : (![example41H 0, example41H 1, example41H 2, f] : Fin 4 → SmoothFun 12) =
      Fin.snoc example41H f := by
    ext i; fin_cases i <;> rfl
  have hcons : Fin.cons f example41H = ![f, example41H 0, example41H 1, example41H 2] := by
    ext i; fin_cases i <;> rfl
  rw [hsnoc, bracket_snoc_eq_neg_one_pow_cons, hcons, bracket_example41Tensor_cons]
  ext x
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  norm_num

/-- Pointwise witness confirming that `𝒩(dh₁, dh₂, dh₃, df)` and `+det(ℳ) Γ(f)` have opposite
nonzero signs on `ℝ¹²`. -/
theorem bracket_example41Tensor_snoc_ne_pos :
    ∃ (f : C^∞⟮𝓘(ℝ, Fin 12 → ℝ), Fin 12 → ℝ; ℝ⟯) (x : Fin 12 → ℝ),
      example41Tensor.bracket ![example41H 0, example41H 1, example41H 2, f] x ≠
        (example41DetFun * vectorFieldDerivation example41Gamma f) x := by
  refine ⟨coordFun 12 1, example41WitnessPt, ?_⟩
  rw [bracket_example41Tensor_snoc]
  simp [example41Det_eq, example41WitnessPt]
  norm_num

/-- Hamiltonian vector field of `(h₁, h₂, h₃)` with respect to `example41Tensor`:
`X_{h₁, h₂, h₃} = (-det(ℳ)) • Γ`. -/
theorem hamiltonianVectorFieldOf_example41Tensor :
    example41Tensor.hamiltonianVectorFieldOf example41H =
      (-example41DetFun) • example41Gamma := by
  refine smoothVec_ext_coordFun fun k ↦ ?_
  have hsnoc : Fin.snoc example41H (coordFun 12 k) =
      ![example41H 0, example41H 1, example41H 2, coordFun 12 k] := by
    ext i; fin_cases i <;> rfl
  rw [vectorFieldDerivation_hamiltonianVectorFieldOf, hsnoc,
    bracket_example41Tensor_snoc, vfd_smul_smooth, neg_mul]

/-- The six-plane rotation generator `example41Gamma` is a quasi-generalized Hamiltonian vector
field with respect to `example41Tensor`. -/
theorem isQuasiGeneralizedHamiltonian_example41Tensor :
    example41Tensor.IsQuasiGeneralizedHamiltonian example41Gamma := by
  have hdense : Dense {x : Fin 12 → ℝ | (-example41DetFun) x ≠ 0} := by
    simpa only [ContMDiffMap.coe_neg, Pi.neg_apply, neg_ne_zero, example41DetFun_apply] using
      dense_example41Det_ne_zero
  have hne : -example41DetFun ≠ 0 := by
    intro h0
    obtain ⟨x₀, hx₀⟩ := hdense.nonempty
    have hx := DFunLike.congr_fun h0 x₀
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply] at hx
    exact hx₀ hx
  exact ⟨-example41DetFun, example41H, hne, hdense, isConstantOfMotion_example41Gamma_example41H,
    hamiltonianVectorFieldOf_example41Tensor.symm⟩

end Example41

/-! ### Translational `5`-Poisson structure and reduced `4`-Poisson structures on `ℝ⁷` -/

section Example42

/-- Translational dynamical generator `Γ = ∂/∂x₇` (`coordVec 7 6`) on `ℝ⁷`. -/
def example42Gamma :
    Cₛ^∞⟮𝓘(ℝ, Fin 7 → ℝ); Fin 7 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 7 → ℝ) : (Fin 7 → ℝ) → Type _)⟯ :=
  coordVec 7 6

/-- Definitional expansion of `example42Gamma`. -/
theorem example42Gamma_def : example42Gamma = coordVec 7 6 := by rfl

/-- Six commuting coordinate symmetries `X_i = ∂/∂x_i` (`i = 0, …, 5`) on `ℝ⁷`. -/
def example42X (i : Fin 6) :
    Cₛ^∞⟮𝓘(ℝ, Fin 7 → ℝ); Fin 7 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 7 → ℝ) : (Fin 7 → ℝ) → Type _)⟯ :=
  coordVec 7 i.castSucc

@[simp]
theorem example42X_apply (i : Fin 6) : example42X i = coordVec 7 i.castSucc := by rfl

/-- Four coordinate first integrals `h_j = x_j` (`j = 0, 1, 2, 3`) of `example42Gamma` on `ℝ⁷`. -/
def example42H (j : Fin 4) : C^∞⟮𝓘(ℝ, Fin 7 → ℝ), Fin 7 → ℝ; ℝ⟯ :=
  coordFun 7 (Fin.castAdd 3 j)

@[simp]
theorem example42H_apply (j : Fin 4) : example42H j = coordFun 7 (Fin.castAdd 3 j) := by rfl

/-- Non-decomposable generalized `5`-Poisson tensor
`𝒩 = Γ ∧ X₁ ∧ X₂ ∧ X₃ ∧ X₄ + Γ ∧ X₁ ∧ X₂ ∧ X₅ ∧ X₆` on `ℝ⁷`. -/
def example42Tensor : SmoothMultivector 𝓘(ℝ, Fin 7 → ℝ) (Fin 7 → ℝ) 5 :=
  wedgeVectorFields ![example42Gamma, example42X 0, example42X 1, example42X 2, example42X 3] +
    wedgeVectorFields ![example42Gamma, example42X 0, example42X 1, example42X 4, example42X 5]

/-- Definitional expansion of `example42Tensor`. -/
theorem example42Tensor_def :
    example42Tensor =
      wedgeVectorFields ![example42Gamma, example42X 0, example42X 1, example42X 2, example42X 3] +
        wedgeVectorFields
          ![example42Gamma, example42X 0, example42X 1, example42X 4, example42X 5] := by
  rfl

/-- Commutation `[X_i, X_j] = 0` of the symmetry vector fields on `ℝ⁷`. -/
theorem mlieBracket_example42X (i j : Fin 6) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 7 → ℝ) (example42X i) (example42X j) = 0 := by
  simp

/-- Commutation `[X_i, Γ] = 0` of each symmetry with `example42Gamma` on `ℝ⁷`. -/
theorem mlieBracket_example42X_example42Gamma (i : Fin 6) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 7 → ℝ) (example42X i) example42Gamma = 0 := by
  rw [example42X_apply, example42Gamma_def, mlieBracket_coordVec]

/-- Each `example42H j` (`j = 0, 1, 2, 3`) is a constant of motion of `example42Gamma`. -/
theorem isConstantOfMotion_example42Gamma_example42H (j : Fin 4) :
    IsConstantOfMotion example42Gamma (example42H j) := by
  change vectorFieldDerivation example42Gamma (example42H j) = 0
  rw [example42Gamma_def, example42H_apply, vectorFieldDerivation_coordVec_coordFun]
  have hne : Fin.castAdd 3 j ≠ (6 : Fin 7) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [hne]

/-- The `4 × 4` Jacobian matrix `(X_ℓ(h_s))_{0 ≤ ℓ, s < 4}` equals the identity matrix `I₄`. -/
theorem example42SymmetryMatrix_eq_one (x : Fin 7 → ℝ) :
    (Matrix.of fun s l : Fin 4 ↦
      vectorFieldDerivation (example42X (Fin.castAdd 2 l)) (example42H s) x) = 1 := by
  ext s l
  rw [Matrix.of_apply, example42X_apply, example42H_apply,
    vectorFieldDerivation_coordVec_coordFun]
  by_cases hsl : s = l
  · subst hsl
    have heq : Fin.castAdd 3 s = (Fin.castAdd 2 s).castSucc := Fin.ext rfl
    simp [heq]
  · have hne : Fin.castAdd 3 s ≠ (Fin.castAdd 2 l).castSucc := by
      intro h; apply hsl; exact Fin.ext (by simpa using congrArg Fin.val h)
    simp [hsl, hne]

/-- Pairing `X₁ ∧ X₂ ∧ X₃ ∧ X₄ + X₁ ∧ X₂ ∧ X₅ ∧ X₆` with `(dh₁, dh₂, dh₃, dh₄)` yields the unit
multiplier `det(ℳ) = 1`. -/
theorem example42SymmetryBracket_eq_one :
    (wedgeVectorFields ![example42X 0, example42X 1, example42X 2, example42X 3] +
      wedgeVectorFields ![example42X 0, example42X 1, example42X 4, example42X 5]).bracket
        example42H = 1 := by
  ext x
  rw [bracket_add, ContMDiffMap.coe_add, ContMDiffMap.coe_one, Pi.add_apply, Pi.one_apply,
    bracket_wedgeVectorFields_apply, bracket_wedgeVectorFields_apply]
  have h1 : (Matrix.of fun i j : Fin 4 ↦
      vectorFieldDerivation (![example42X 0, example42X 1, example42X 2, example42X 3] j)
        (example42H i) x) = 1 := by
    convert example42SymmetryMatrix_eq_one x using 2
    ext i j; fin_cases j <;> rfl
  have h2 : (Matrix.of fun i j : Fin 4 ↦
      vectorFieldDerivation (![example42X 0, example42X 1, example42X 4, example42X 5] j)
        (example42H i) x).det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero 2 fun j ↦ ?_
    change vectorFieldDerivation (![example42X 0, example42X 1, example42X 4, example42X 5] j)
      (example42H 2) x = 0
    rw [example42H_apply]
    fin_cases j <;> simp
  rw [h1, Matrix.det_one, h2, add_zero]

/-- `example42Tensor` defines a generalized `5`-Poisson structure on `ℝ⁷`. -/
theorem isGeneralizedPoisson_example42Tensor :
    example42Tensor.IsGeneralizedPoisson := by
  rw [isGeneralizedPoisson_iff_plucker_and_coordLieDeriv (by decide : Even 4)]
  have hdim8 : ∀ x : Fin 7 → ℝ, Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 7 → ℝ) x) < 4 + 4 := by
    intro x; change Module.finrank ℝ (Fin 7 → ℝ) < 8; simp
  have hdim9 : ∀ x : Fin 7 → ℝ,
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 7 → ℝ) x) < 4 + (4 + 1) := by
    intro x; change Module.finrank ℝ (Fin 7 → ℝ) < 9; simp
  refine ⟨fun x α β ↦ exteriorPower.eq_zero_of_finrank_lt (4 + 4) (hdim8 x) _, fun x₀ ↦ ?_⟩
  have hdec0 : (0 : SmoothMultivector 𝓘(ℝ, Fin 7 → ℝ) (Fin 7 → ℝ) (4 + 1)).IsDecomposable :=
    ⟨fun _ ↦ (0 : SmoothVec 7), by
      ext y
      rw [SmoothMultivector.coe_zero_apply, wedgeVectorFields_apply]
      exact (congrArg Subtype.val ((exteriorPower.ιMulti ℝ 5).map_coord_zero 0 rfl)).symm⟩
  obtain ⟨X, coord, hX, hcoord, -⟩ :=
    SatisfiesCoordLieDerivCondition.of_isDecomposable (by decide : 2 ≤ 4) hdec0 x₀
  exact ⟨X, coord, hX, hcoord, exteriorPower.eq_zero_of_finrank_lt (4 + (4 + 1)) (hdim9 x₀) _⟩

private lemma not_isPointwiseDecomposableAt_example42Tensor_zero :
    ¬ example42Tensor.IsPointwiseDecomposableAt 0 := by
  rw [example42Tensor_def]
  let idx : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
  have hinj : Function.Injective idx := by decide
  let V : Fin 7 → SmoothVec 7 := ![example42Gamma, example42X 0, example42X 1, example42X 2,
    example42X 3, example42X 4, example42X 5]
  have hli : LinearIndependent ℝ (fun r : Fin 7 ↦ V r 0) := by
    convert (linearIndependent_coordVec 7 0).comp idx hinj using 1
    ext r; fin_cases r <;> simp [V, idx, example42Gamma_def]
  exact not_isPointwiseDecomposableAt_five_of_linIndep V 0 hli

/-- `example42Tensor` is non-decomposable on `ℝ⁷`. -/
theorem not_isDecomposable_example42Tensor :
    ¬ example42Tensor.IsDecomposable :=
  not_isDecomposable_of_not_isPointwiseDecomposableAt
    not_isPointwiseDecomposableAt_example42Tensor_zero

/-- `example42Tensor` is **not** a Nambu–Poisson tensor on `ℝ⁷` (it violates Takhtajan's
Fundamental Identity, even though it is a generalized `5`-Poisson tensor). -/
theorem not_isNambuPoisson_example42Tensor :
    ¬ example42Tensor.IsNambuPoisson :=
  fun hN ↦ not_isPointwiseDecomposableAt_example42Tensor_zero
    (isPointwiseDecomposableAt_of_isNambuPoisson (by decide : 2 ≤ 4) hN 0)

/-- Contraction of `example42Tensor` with `(df, dh₁, dh₂, dh₃, dh₄)` recovers `Γ(f)` for every
smooth function `f ∈ C^∞(ℝ⁷)`. -/
theorem bracket_example42Tensor_cons (f : C^∞⟮𝓘(ℝ, Fin 7 → ℝ), Fin 7 → ℝ; ℝ⟯) :
    example42Tensor.bracket (Fin.cons f example42H) =
      vectorFieldDerivation example42Gamma f := by
  have hA : (![example42Gamma, example42X 0, example42X 1, example42X 2, example42X 3] :
      Fin 5 → SmoothVec 7) =
      Fin.cons example42Gamma ![example42X 0, example42X 1, example42X 2, example42X 3] := by
    ext i; fin_cases i <;> rfl
  have hB : (![example42Gamma, example42X 0, example42X 1, example42X 4, example42X 5] :
      Fin 5 → SmoothVec 7) =
      Fin.cons example42Gamma ![example42X 0, example42X 1, example42X 4, example42X 5] := by
    ext i; fin_cases i <;> rfl
  rw [example42Tensor_def, bracket_add, hA, hB,
    bracket_wedge_cons_of_isConstantOfMotion _ _ _ isConstantOfMotion_example42Gamma_example42H,
    bracket_wedge_cons_of_isConstantOfMotion _ _ _ isConstantOfMotion_example42Gamma_example42H,
    ← add_mul, ← bracket_add, example42SymmetryBracket_eq_one, one_mul]

/-- The dynamical vector field `example42Gamma` equals the Hamiltonian vector field of
`example42H` under `example42Tensor` (with unit rescaling factor `h̃ = 1`, so `𝒥 = 𝒩`). -/
theorem hamiltonianVectorFieldOf_example42Tensor :
    example42Gamma = example42Tensor.hamiltonianVectorFieldOf example42H := by
  refine smoothVec_ext_coordFun fun k ↦ ?_
  rw [vectorFieldDerivation_hamiltonianVectorFieldOf,
    bracket_snoc_eq_neg_one_pow_cons, bracket_example42Tensor_cons]
  norm_num

/-- `example42Gamma` is a generalized Hamiltonian vector field with respect to `example42Tensor`. -/
theorem isGeneralizedHamiltonian_example42Tensor :
    example42Tensor.IsGeneralizedHamiltonian example42Gamma :=
  ⟨example42H, isConstantOfMotion_example42Gamma_example42H,
    hamiltonianVectorFieldOf_example42Tensor⟩

/-- A pure `4`-wedge on `ℝ⁷` with `∂/∂x₆` (`coordVec 7 5`) repeated at slots `0` and `3` vanishes
identically. -/
theorem wedgeVectorFields_example42_repeated_coordVec_eq_zero (j : Fin 7) :
    wedgeVectorFields ![coordVec 7 5, coordVec 7 j, coordVec 7 4, coordVec 7 5] = 0 := by
  ext x
  rw [wedgeVectorFields_apply, SmoothMultivector.coe_zero_apply]
  exact congrArg Subtype.val
    ((exteriorPower.ιMulti ℝ 4).map_eq_zero_of_eq _ (i := 0) (j := 3) rfl (by decide))

/-- First reduced non-decomposable generalized `4`-Poisson tensor on `ℝ⁷`:
`𝒩₁ = ∂₇ ∧ ∂₂ ∧ ∂₃ ∧ ∂₄ + ∂₇ ∧ ∂₂ ∧ ∂₅ ∧ ∂₆`. -/
def example42Reduced₁ : SmoothMultivector 𝓘(ℝ, Fin 7 → ℝ) (Fin 7 → ℝ) 4 :=
  wedgeVectorFields ![coordVec 7 6, coordVec 7 1, coordVec 7 2, coordVec 7 3] +
    wedgeVectorFields ![coordVec 7 6, coordVec 7 1, coordVec 7 4, coordVec 7 5]

/-- Definitional expansion of `example42Reduced₁`. -/
theorem example42Reduced₁_def :
    example42Reduced₁ =
      wedgeVectorFields ![coordVec 7 6, coordVec 7 1, coordVec 7 2, coordVec 7 3] +
        wedgeVectorFields ![coordVec 7 6, coordVec 7 1, coordVec 7 4, coordVec 7 5] := by
  rfl

/-- Second reduced non-decomposable generalized `4`-Poisson tensor on `ℝ⁷`:
`𝒩₂ = ∂₇ ∧ ∂₁ ∧ ∂₃ ∧ ∂₄ + ∂₇ ∧ ∂₁ ∧ ∂₅ ∧ ∂₆`. -/
def example42Reduced₂ : SmoothMultivector 𝓘(ℝ, Fin 7 → ℝ) (Fin 7 → ℝ) 4 :=
  wedgeVectorFields ![coordVec 7 6, coordVec 7 0, coordVec 7 2, coordVec 7 3] +
    wedgeVectorFields ![coordVec 7 6, coordVec 7 0, coordVec 7 4, coordVec 7 5]

/-- Definitional expansion of `example42Reduced₂`. -/
theorem example42Reduced₂_def :
    example42Reduced₂ =
      wedgeVectorFields ![coordVec 7 6, coordVec 7 0, coordVec 7 2, coordVec 7 3] +
        wedgeVectorFields ![coordVec 7 6, coordVec 7 0, coordVec 7 4, coordVec 7 5] := by
  rfl

private lemma isGeneralizedPoisson_coordVec_four_sum {d : ℕ} (a b : Fin 4 → Fin d) :
    (wedgeVectorFields (fun r ↦ coordVec d (a r)) +
      wedgeVectorFields (fun r ↦ coordVec d (b r))).IsGeneralizedPoisson := by
  rw [isGeneralizedPoisson_iff_schoutenBracket_eq_zero (by decide : Odd 3),
    schoutenBracket_add_left, schoutenBracket_add_right, schoutenBracket_add_right]
  repeat rw [schoutenBracket_wedgeVectorFields_eq_zero _ _
    (fun _ _ ↦ mlieBracket_coordVec d _ _)]
  simp

/-- `example42Reduced₁` defines a generalized `4`-Poisson structure on `ℝ⁷`. -/
theorem isGeneralizedPoisson_example42Reduced₁ :
    example42Reduced₁.IsGeneralizedPoisson := by
  rw [example42Reduced₁_def]
  have h1 : (![coordVec 7 6, coordVec 7 1, coordVec 7 2, coordVec 7 3] : Fin 4 → SmoothVec 7) =
      fun r ↦ coordVec 7 (![6, 1, 2, 3] r) := by funext r; fin_cases r <;> rfl
  have h2 : (![coordVec 7 6, coordVec 7 1, coordVec 7 4, coordVec 7 5] : Fin 4 → SmoothVec 7) =
      fun r ↦ coordVec 7 (![6, 1, 4, 5] r) := by funext r; fin_cases r <;> rfl
  rw [h1, h2]
  exact isGeneralizedPoisson_coordVec_four_sum _ _

/-- `example42Reduced₂` defines a generalized `4`-Poisson structure on `ℝ⁷`. -/
theorem isGeneralizedPoisson_example42Reduced₂ :
    example42Reduced₂.IsGeneralizedPoisson := by
  rw [example42Reduced₂_def]
  have h1 : (![coordVec 7 6, coordVec 7 0, coordVec 7 2, coordVec 7 3] : Fin 4 → SmoothVec 7) =
      fun r ↦ coordVec 7 (![6, 0, 2, 3] r) := by funext r; fin_cases r <;> rfl
  have h2 : (![coordVec 7 6, coordVec 7 0, coordVec 7 4, coordVec 7 5] : Fin 4 → SmoothVec 7) =
      fun r ↦ coordVec 7 (![6, 0, 4, 5] r) := by funext r; fin_cases r <;> rfl
  rw [h1, h2]
  exact isGeneralizedPoisson_coordVec_four_sum _ _

/-- `example42Reduced₁` is non-decomposable on `ℝ⁷`. -/
theorem not_isDecomposable_example42Reduced₁ :
    ¬ example42Reduced₁.IsDecomposable := by
  refine not_isDecomposable_of_not_isPointwiseDecomposableAt (x := 0) ?_
  rw [example42Reduced₁_def]
  let idx : Fin 6 → Fin 7 := ![6, 1, 2, 3, 4, 5]
  have hinj : Function.Injective idx := by decide
  let V : Fin 6 → SmoothVec 7 :=
    ![coordVec 7 6, coordVec 7 1, coordVec 7 2, coordVec 7 3, coordVec 7 4, coordVec 7 5]
  have hli : LinearIndependent ℝ (fun r : Fin 6 ↦ V r 0) := by
    convert (linearIndependent_coordVec 7 0).comp idx hinj using 1
    ext r; fin_cases r <;> rfl
  exact not_isPointwiseDecomposableAt_four_of_linIndep V 0 hli

/-- `example42Reduced₂` is non-decomposable on `ℝ⁷`. -/
theorem not_isDecomposable_example42Reduced₂ :
    ¬ example42Reduced₂.IsDecomposable := by
  refine not_isDecomposable_of_not_isPointwiseDecomposableAt (x := 0) ?_
  rw [example42Reduced₂_def]
  let idx : Fin 6 → Fin 7 := ![6, 0, 2, 3, 4, 5]
  have hinj : Function.Injective idx := by decide
  let V : Fin 6 → SmoothVec 7 :=
    ![coordVec 7 6, coordVec 7 0, coordVec 7 2, coordVec 7 3, coordVec 7 4, coordVec 7 5]
  have hli : LinearIndependent ℝ (fun r : Fin 6 ↦ V r 0) := by
    convert (linearIndependent_coordVec 7 0).comp idx hinj using 1
    ext r; fin_cases r <;> rfl
  exact not_isPointwiseDecomposableAt_four_of_linIndep V 0 hli

/-- Contraction `𝒩₁(df, dx₂, dx₃, dx₄) = ∂f/∂x₇` (`example42Gamma`). -/
theorem bracket_example42Reduced₁ (f : C^∞⟮𝓘(ℝ, Fin 7 → ℝ), Fin 7 → ℝ; ℝ⟯) :
    example42Reduced₁.bracket ![f, coordFun 7 1, coordFun 7 2, coordFun 7 3] =
      vectorFieldDerivation example42Gamma f := by
  have hc : ∀ i : Fin 3,
      IsConstantOfMotion (coordVec 7 6) (![coordFun 7 1, coordFun 7 2, coordFun 7 3] i) := by
    intro i; change vectorFieldDerivation (coordVec 7 6) _ = 0; fin_cases i <;> simp
  have hcons : (![f, coordFun 7 1, coordFun 7 2, coordFun 7 3] : Fin 4 → SmoothFun 7) =
      Fin.cons f ![coordFun 7 1, coordFun 7 2, coordFun 7 3] := by ext i; fin_cases i <;> rfl
  have hA : (![coordVec 7 6, coordVec 7 1, coordVec 7 2, coordVec 7 3] : Fin 4 → SmoothVec 7) =
      Fin.cons (coordVec 7 6) ![coordVec 7 1, coordVec 7 2, coordVec 7 3] := by
    ext i; fin_cases i <;> rfl
  have hB : (![coordVec 7 6, coordVec 7 1, coordVec 7 4, coordVec 7 5] : Fin 4 → SmoothVec 7) =
      Fin.cons (coordVec 7 6) ![coordVec 7 1, coordVec 7 4, coordVec 7 5] := by
    ext i; fin_cases i <;> rfl
  rw [example42Reduced₁_def, example42Gamma_def, bracket_add, hcons, hA, hB,
    bracket_wedge_cons_of_isConstantOfMotion _ _ _ hc,
    bracket_wedge_cons_of_isConstantOfMotion _ _ _ hc, ← add_mul]
  suffices h1 :
      (wedgeVectorFields ![coordVec 7 1, coordVec 7 2, coordVec 7 3]).bracket
          ![coordFun 7 1, coordFun 7 2, coordFun 7 3] +
        (wedgeVectorFields ![coordVec 7 1, coordVec 7 4, coordVec 7 5]).bracket
          ![coordFun 7 1, coordFun 7 2, coordFun 7 3] = 1 by
    rw [h1, one_mul]
  ext x
  rw [ContMDiffMap.coe_add, ContMDiffMap.coe_one, Pi.add_apply, Pi.one_apply,
    bracket_wedgeVectorFields_apply, bracket_wedgeVectorFields_apply, Matrix.det_fin_three,
    Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, vfd_coordVec_coordFun_eval]
  norm_num

/-- Contraction `𝒩₂(df, dx₁, dx₃, dx₄) = ∂f/∂x₇` (`example42Gamma`). -/
theorem bracket_example42Reduced₂ (f : C^∞⟮𝓘(ℝ, Fin 7 → ℝ), Fin 7 → ℝ; ℝ⟯) :
    example42Reduced₂.bracket ![f, coordFun 7 0, coordFun 7 2, coordFun 7 3] =
      vectorFieldDerivation example42Gamma f := by
  have hc : ∀ i : Fin 3,
      IsConstantOfMotion (coordVec 7 6) (![coordFun 7 0, coordFun 7 2, coordFun 7 3] i) := by
    intro i; change vectorFieldDerivation (coordVec 7 6) _ = 0; fin_cases i <;> simp
  have hcons : (![f, coordFun 7 0, coordFun 7 2, coordFun 7 3] : Fin 4 → SmoothFun 7) =
      Fin.cons f ![coordFun 7 0, coordFun 7 2, coordFun 7 3] := by ext i; fin_cases i <;> rfl
  have hA : (![coordVec 7 6, coordVec 7 0, coordVec 7 2, coordVec 7 3] : Fin 4 → SmoothVec 7) =
      Fin.cons (coordVec 7 6) ![coordVec 7 0, coordVec 7 2, coordVec 7 3] := by
    ext i; fin_cases i <;> rfl
  have hB : (![coordVec 7 6, coordVec 7 0, coordVec 7 4, coordVec 7 5] : Fin 4 → SmoothVec 7) =
      Fin.cons (coordVec 7 6) ![coordVec 7 0, coordVec 7 4, coordVec 7 5] := by
    ext i; fin_cases i <;> rfl
  rw [example42Reduced₂_def, example42Gamma_def, bracket_add, hcons, hA, hB,
    bracket_wedge_cons_of_isConstantOfMotion _ _ _ hc,
    bracket_wedge_cons_of_isConstantOfMotion _ _ _ hc, ← add_mul]
  suffices h1 :
      (wedgeVectorFields ![coordVec 7 0, coordVec 7 2, coordVec 7 3]).bracket
          ![coordFun 7 0, coordFun 7 2, coordFun 7 3] +
        (wedgeVectorFields ![coordVec 7 0, coordVec 7 4, coordVec 7 5]).bracket
          ![coordFun 7 0, coordFun 7 2, coordFun 7 3] = 1 by
    rw [h1, one_mul]
  ext x
  rw [ContMDiffMap.coe_add, ContMDiffMap.coe_one, Pi.add_apply, Pi.one_apply,
    bracket_wedgeVectorFields_apply, bracket_wedgeVectorFields_apply, Matrix.det_fin_three,
    Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, vfd_coordVec_coordFun_eval]
  norm_num

/-- `example42Gamma` is generalized Hamiltonian with respect to `example42Reduced₁`. -/
theorem isGeneralizedHamiltonian_example42Reduced₁ :
    example42Reduced₁.IsGeneralizedHamiltonian example42Gamma := by
  refine ⟨![coordFun 7 2, coordFun 7 1, coordFun 7 3], fun i ↦ ?_, ?_⟩
  · change vectorFieldDerivation (coordVec 7 6) _ = 0; fin_cases i <;> simp
  · refine smoothVec_ext_coordFun fun k ↦ ?_
    rw [vectorFieldDerivation_hamiltonianVectorFieldOf, bracket_snoc_eq_neg_one_pow_cons]
    have hperm : Fin.cons (coordFun 7 k) ![coordFun 7 2, coordFun 7 1, coordFun 7 3] =
        (![coordFun 7 k, coordFun 7 1, coordFun 7 2, coordFun 7 3] : Fin 4 → SmoothFun 7) ∘
          Equiv.swap 1 2 := by
      ext i; fin_cases i <;> rfl
    rw [hperm, bracket_comp_perm, Equiv.Perm.sign_swap (by decide), bracket_example42Reduced₁]
    ext x; simp; norm_num

/-- `example42Gamma` is generalized Hamiltonian with respect to `example42Reduced₂`. -/
theorem isGeneralizedHamiltonian_example42Reduced₂ :
    example42Reduced₂.IsGeneralizedHamiltonian example42Gamma := by
  refine ⟨![coordFun 7 2, coordFun 7 0, coordFun 7 3], fun i ↦ ?_, ?_⟩
  · change vectorFieldDerivation (coordVec 7 6) _ = 0; fin_cases i <;> simp
  · refine smoothVec_ext_coordFun fun k ↦ ?_
    rw [vectorFieldDerivation_hamiltonianVectorFieldOf, bracket_snoc_eq_neg_one_pow_cons]
    have hperm : Fin.cons (coordFun 7 k) ![coordFun 7 2, coordFun 7 0, coordFun 7 3] =
        (![coordFun 7 k, coordFun 7 0, coordFun 7 2, coordFun 7 3] : Fin 4 → SmoothFun 7) ∘
          Equiv.swap 1 2 := by
      ext i; fin_cases i <;> rfl
    rw [hperm, bracket_comp_perm, Equiv.Perm.sign_swap (by decide), bracket_example42Reduced₂]
    ext x; simp; norm_num

end Example42

/-! ### One-angle integrable system with five actions on `ℝ⁶` -/

section Subsection41

/-- Constant-frequency angular drift vector field `Γ = ω₀ ∂/∂x₆` on `ℝ⁶`. -/
def integrableDriftGamma (ω₀ : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, Fin 6 → ℝ); Fin 6 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 6 → ℝ) : (Fin 6 → ℝ) → Type _)⟯ :=
  ω₀ • coordVec 6 5

/-- Definitional expansion of `integrableDriftGamma`. -/
theorem integrableDriftGamma_def (ω₀ : ℝ) :
    integrableDriftGamma ω₀ = ω₀ • coordVec 6 5 := by rfl

/-- Three selected action coordinates `h_j = x_j` (`j = 0, 1, 2`) on `ℝ⁶`. -/
def integrableActions (j : Fin 3) : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯ :=
  coordFun 6 (Fin.castAdd 3 j)

@[simp]
theorem integrableActions_apply (j : Fin 3) :
    integrableActions j = coordFun 6 (Fin.castAdd 3 j) := by rfl

/-- Generalized `4`-Poisson tensor `𝒩 = Γ ∧ ∂₁ ∧ ∂₂ ∧ ∂₃ + Γ ∧ ∂₁ ∧ ∂₄ ∧ ∂₅` for the
constant-frequency integrable drift on `ℝ⁶`. -/
def integrableConstTensor (ω₀ : ℝ) :
    SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) 4 :=
  wedgeVectorFields ![integrableDriftGamma ω₀, coordVec 6 0, coordVec 6 1, coordVec 6 2] +
    wedgeVectorFields ![integrableDriftGamma ω₀, coordVec 6 0, coordVec 6 3, coordVec 6 4]

/-- Definitional expansion of `integrableConstTensor`. -/
theorem integrableConstTensor_def (ω₀ : ℝ) :
    integrableConstTensor ω₀ =
      wedgeVectorFields ![integrableDriftGamma ω₀, coordVec 6 0, coordVec 6 1, coordVec 6 2] +
        wedgeVectorFields
          ![integrableDriftGamma ω₀, coordVec 6 0, coordVec 6 3, coordVec 6 4] := by
  rfl

/-- Variable-frequency generalized `4`-Poisson tensor
`𝒩_ρ = ρ • (∂₆ ∧ ∂₁ ∧ ∂₂ ∧ ∂₃ + ∂₆ ∧ ∂₁ ∧ ∂₄ ∧ ∂₅)` on `ℝ⁶`. -/
def integrableFreqTensor (ρ : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) :
    SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) 4 :=
  ρ •
    (wedgeVectorFields ![coordVec 6 5, coordVec 6 0, coordVec 6 1, coordVec 6 2] +
      wedgeVectorFields ![coordVec 6 5, coordVec 6 0, coordVec 6 3, coordVec 6 4])

/-- Definitional expansion of `integrableFreqTensor`. -/
theorem integrableFreqTensor_def (ρ : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) :
    integrableFreqTensor ρ =
      ρ •
        (wedgeVectorFields ![coordVec 6 5, coordVec 6 0, coordVec 6 1, coordVec 6 2] +
          wedgeVectorFields ![coordVec 6 5, coordVec 6 0, coordVec 6 3, coordVec 6 4]) := by
  rfl

/-- A pure `4`-wedge on `ℝ⁶` with `∂/∂x₅` (`coordVec 6 4`) repeated at slots `0` and `3` vanishes
identically (documenting the repeated-index typography in Remarks 4.1–4.2, `main.tex:917, 943`). -/
theorem wedgeVectorFields_integrable_repeated_coordVec_eq_zero (j : Fin 6) :
    wedgeVectorFields ![coordVec 6 4, coordVec 6 0, coordVec 6 j, coordVec 6 4] = 0 := by
  ext x
  rw [wedgeVectorFields_apply, SmoothMultivector.coe_zero_apply]
  exact congrArg Subtype.val
    ((exteriorPower.ιMulti ℝ 4).map_eq_zero_of_eq _ (i := 0) (j := 3) rfl (by decide))

/-- For every smooth frequency `ρ : C^∞(ℝ⁶)`, the `7`-vector self-Schouten bracket
`[𝒩_ρ, 𝒩_ρ]_S` vanishes identically because `dim ℝ⁶ = 6 < 7`. -/
theorem schoutenBracket_integrableFreqTensor_self
    (ρ : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) :
    (integrableFreqTensor ρ).schoutenBracket (integrableFreqTensor ρ) = 0 := by
  ext x
  exact congrArg Subtype.val
    (exteriorPower.eq_zero_of_finrank_lt (3 + 3 + 1)
      (by change Module.finrank ℝ (Fin 6 → ℝ) < 7; simp) _)

/-- For every smooth frequency `ρ : C^∞(ℝ⁶)`, `integrableFreqTensor ρ` is a generalized
`4`-Poisson tensor on `ℝ⁶`. -/
theorem isGeneralizedPoisson_integrableFreqTensor
    (ρ : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) :
    (integrableFreqTensor ρ).IsGeneralizedPoisson :=
  isGeneralizedPoisson_of_odd_of_finrank_lt (by decide : Odd 3)
    (by change Module.finrank ℝ (Fin 6 → ℝ) < 7; simp) (integrableFreqTensor ρ)

/-- If `ρ x₀ ≠ 0` at some point `x₀ : ℝ⁶`, then `integrableFreqTensor ρ` is non-decomposable. -/
theorem not_isDecomposable_integrableFreqTensor
    {ρ : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯} (hρ : ∃ x₀ : Fin 6 → ℝ, ρ x₀ ≠ 0) :
    ¬ (integrableFreqTensor ρ).IsDecomposable := by
  obtain ⟨x₀, hx₀⟩ := hρ
  refine not_isDecomposable_of_not_isPointwiseDecomposableAt (x := x₀) ?_
  intro hpt
  let base4 : SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) 4 :=
    wedgeVectorFields ![coordVec 6 5, coordVec 6 0, coordVec 6 1, coordVec 6 2] +
      wedgeVectorFields ![coordVec 6 5, coordVec 6 0, coordVec 6 3, coordVec 6 4]
  have hdec0 : base4.IsPointwiseDecomposableAt x₀ := by
    obtain ⟨w, hw⟩ := hpt
    have hsm : ((integrableFreqTensor ρ) x₀) = ρ x₀ • base4 x₀ := by
      rw [integrableFreqTensor_def, coe_smul_smooth]
    have hinv : (ρ x₀)⁻¹ • ((integrableFreqTensor ρ) x₀) = base4 x₀ := by
      rw [hsm, smul_smul, inv_mul_cancel₀ hx₀, one_smul]
    change base4 x₀ ∈ Set.range (exteriorPower.ιMulti ℝ 4)
    rw [← hinv, ← hw]
    exact ⟨Function.update w 0 ((ρ x₀)⁻¹ • w 0), by
      rw [(exteriorPower.ιMulti ℝ 4).map_update_smul, Function.update_eq_self]⟩
  let idx : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]
  have hinj : Function.Injective idx := by decide
  let V : Fin 6 → SmoothVec 6 :=
    ![coordVec 6 5, coordVec 6 0, coordVec 6 1, coordVec 6 2, coordVec 6 3, coordVec 6 4]
  have hli : LinearIndependent ℝ (fun r : Fin 6 ↦ V r x₀) := by
    convert (linearIndependent_coordVec 6 x₀).comp idx hinj using 1
    ext r; fin_cases r <;> rfl
  exact not_isPointwiseDecomposableAt_four_of_linIndep V x₀ hli hdec0

/-- Contraction of `integrableFreqTensor ρ` with `(df, dh₁, dh₂, dh₃)` yields
`(ρ • ∂/∂x₆)(f)` for every smooth function `f ∈ C^∞(ℝ⁶)`. -/
theorem bracket_integrableFreqTensor_cons
    (ρ f : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) :
    (integrableFreqTensor ρ).bracket ![f, integrableActions 0, integrableActions 1,
        integrableActions 2] =
      vectorFieldDerivation (ρ • coordVec 6 5) f := by
  have hc : ∀ i : Fin 3, IsConstantOfMotion (coordVec 6 5) (integrableActions i) := by
    intro i; change vectorFieldDerivation (coordVec 6 5) _ = 0; fin_cases i <;> simp
  have hcons : (![f, integrableActions 0, integrableActions 1, integrableActions 2] :
      Fin 4 → SmoothFun 6) = Fin.cons f integrableActions := by ext i; fin_cases i <;> rfl
  have hA : (![coordVec 6 5, coordVec 6 0, coordVec 6 1, coordVec 6 2] : Fin 4 → SmoothVec 6) =
      Fin.cons (coordVec 6 5) ![coordVec 6 0, coordVec 6 1, coordVec 6 2] := by
    ext i; fin_cases i <;> rfl
  have hB : (![coordVec 6 5, coordVec 6 0, coordVec 6 3, coordVec 6 4] : Fin 4 → SmoothVec 6) =
      Fin.cons (coordVec 6 5) ![coordVec 6 0, coordVec 6 3, coordVec 6 4] := by
    ext i; fin_cases i <;> rfl
  rw [integrableFreqTensor_def, bracket_smul_smooth, bracket_add, hcons, hA, hB,
    bracket_wedge_cons_of_isConstantOfMotion _ _ _ hc,
    bracket_wedge_cons_of_isConstantOfMotion _ _ _ hc, ← add_mul]
  suffices h1 :
      (wedgeVectorFields ![coordVec 6 0, coordVec 6 1, coordVec 6 2]).bracket integrableActions +
        (wedgeVectorFields ![coordVec 6 0, coordVec 6 3, coordVec 6 4]).bracket
          integrableActions = 1 by
    rw [h1, one_mul, vfd_smul_smooth]
  ext x
  rw [ContMDiffMap.coe_add, ContMDiffMap.coe_one, Pi.add_apply, Pi.one_apply,
    bracket_wedgeVectorFields_apply, bracket_wedgeVectorFields_apply, Matrix.det_fin_three,
    Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, integrableActions_apply, vfd_coordVec_coordFun_eval]
  norm_num

/-- All five actions `x₀, …, x₄` are conserved along the drift `ρ • ∂/∂x₆`. -/
theorem isConstantOfMotion_integrableFreq_actions
    (ρ : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) (j : Fin 5) :
    IsConstantOfMotion (ρ • coordVec 6 5) (coordFun 6 j.castSucc) := by
  change vectorFieldDerivation (ρ • coordVec 6 5) (coordFun 6 j.castSucc) = 0
  rw [vfd_smul_smooth, vectorFieldDerivation_coordVec_coordFun]
  have hne : j.castSucc ≠ (5 : Fin 6) := Fin.castSucc_lt_last j |>.ne
  simp [hne]

/-- The drift vector field `ρ • ∂/∂x₆` is generalized Hamiltonian with respect to
`integrableFreqTensor ρ`. -/
theorem isGeneralizedHamiltonian_integrableFreqTensor
    (ρ : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) :
    (integrableFreqTensor ρ).IsGeneralizedHamiltonian (ρ • coordVec 6 5) := by
  refine ⟨![integrableActions 1, integrableActions 0, integrableActions 2], fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact isConstantOfMotion_integrableFreq_actions ρ 1
    · exact isConstantOfMotion_integrableFreq_actions ρ 0
    · exact isConstantOfMotion_integrableFreq_actions ρ 2
  · refine smoothVec_ext_coordFun fun k ↦ ?_
    rw [vectorFieldDerivation_hamiltonianVectorFieldOf, bracket_snoc_eq_neg_one_pow_cons]
    have hperm : Fin.cons (coordFun 6 k)
          ![integrableActions 1, integrableActions 0, integrableActions 2] =
        (![coordFun 6 k, integrableActions 0, integrableActions 1, integrableActions 2] :
          Fin 4 → SmoothFun 6) ∘ Equiv.swap 1 2 := by
      ext i; fin_cases i <;> rfl
    rw [hperm, bracket_comp_perm, Equiv.Perm.sign_swap (by decide),
      bracket_integrableFreqTensor_cons]
    ext x; simp; norm_num

/-- Every constant nonzero frequency `ω₀ ≠ 0` defines a non-decomposable generalized `4`-Poisson
tensor `integrableConstTensor ω₀` under which `integrableDriftGamma ω₀` is generalized
Hamiltonian and conserves all five actions. -/
theorem integrableConstTensor_properties {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) :
    (integrableConstTensor ω₀).IsGeneralizedPoisson ∧
      ¬ (integrableConstTensor ω₀).IsDecomposable ∧
      (∀ f : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯,
        (integrableConstTensor ω₀).bracket
            ![f, integrableActions 0, integrableActions 1, integrableActions 2] =
          vectorFieldDerivation (integrableDriftGamma ω₀) f) ∧
      (integrableConstTensor ω₀).IsGeneralizedHamiltonian (integrableDriftGamma ω₀) ∧
      (∀ j : Fin 5, IsConstantOfMotion (integrableDriftGamma ω₀) (coordFun 6 j.castSucc)) := by
  let ωc : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯ :=
    ⟨fun _ ↦ ω₀, contMDiff_const⟩
  have heq_vf : integrableDriftGamma ω₀ = ωc • coordVec 6 5 := by
    ext x
    rw [integrableDriftGamma_def, ContMDiffSection.smul_apply, ContMDiffSection.coe_smul]
    rfl
  have heq_mv : integrableConstTensor ω₀ = integrableFreqTensor ωc := by
    rw [integrableConstTensor_def, integrableFreqTensor_def]
    have hs (U : Fin 4 → SmoothVec 6) (hU : U 0 = integrableDriftGamma ω₀) :
        wedgeVectorFields U =
          ωc • wedgeVectorFields (Function.update U 0 (coordVec 6 5)) := by
      rw [smul_smooth_wedgeVectorFields, Function.update_idem, Function.update_self]
      congr 1; ext j; cases j using Fin.cases with
      | zero => rw [Function.update_self, hU, heq_vf]
      | succ k => rw [Function.update_of_ne (Fin.succ_ne_zero k)]
    rw [hs ![integrableDriftGamma ω₀, coordVec 6 0, coordVec 6 1, coordVec 6 2] rfl,
      hs ![integrableDriftGamma ω₀, coordVec 6 0, coordVec 6 3, coordVec 6 4] rfl, ← smul_add]
    have hfa : Function.update ![integrableDriftGamma ω₀, coordVec 6 0, coordVec 6 1, coordVec 6 2]
        0 (coordVec 6 5) = ![coordVec 6 5, coordVec 6 0, coordVec 6 1, coordVec 6 2] := by
      ext j; fin_cases j <;> rfl
    have hfb : Function.update ![integrableDriftGamma ω₀, coordVec 6 0, coordVec 6 3, coordVec 6 4]
        0 (coordVec 6 5) = ![coordVec 6 5, coordVec 6 0, coordVec 6 3, coordVec 6 4] := by
      ext j; fin_cases j <;> rfl
    rw [hfa, hfb]
  rw [heq_mv, heq_vf]
  exact ⟨isGeneralizedPoisson_integrableFreqTensor ωc,
    not_isDecomposable_integrableFreqTensor ⟨0, hω₀⟩,
    fun f ↦ bracket_integrableFreqTensor_cons ωc f,
    isGeneralizedHamiltonian_integrableFreqTensor ωc,
    isConstantOfMotion_integrableFreq_actions ωc⟩

end Subsection41

end

end Papers.arxiv_2510_08307

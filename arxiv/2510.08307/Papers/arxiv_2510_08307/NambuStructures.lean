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
public import PaperLib.LinearAlgebra.ExteriorPower.WeitzenbockDecomposability

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Nambu–Poisson Decomposability, Generalized Poisson Inclusion, and Low-Degree Constructions

Formalization of Gautheron–Weitzenböck decomposability of Nambu–Poisson tensors (`main.tex:270`,
`633-635`), Remark 2.4 (`main.tex:266-269`), Proposition 2.2 (`main.tex:271-274`), non-invariance
and non-closure of constants of motion for generalized Poisson tensors (`main.tex:298`, `316`),
Remark 3.2 (`main.tex:498-565`), and Theorem 3.2 (`main.tex:566-629`) from Sections 2 and 3 of
C. Sardón and X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry*
(`arXiv:2510.08307v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_08307.interiorCovector_eq_interiorDual`
- `Papers.arxiv_2510_08307.SmoothMultivector.IsNambuPoisson.isPointwiseDecomposableAt`,
  `Papers.arxiv_2510_08307.SmoothMultivector.not_isNambuPoisson_of_not_isPointwiseDecomposableAt`,
  `Papers.arxiv_2510_08307.SmoothMultivector.IsNambuPoisson.exists_eventuallyEq_wedgeVectorFields`
- `Papers.arxiv_2510_08307.SmoothMultivector.halfSchouten_congr_eventuallyEq`,
  `Papers.arxiv_2510_08307.SmoothMultivector.isNambuPoisson_two_iff_isGeneralizedPoisson`,
  `Papers.arxiv_2510_08307.SmoothMultivector.IsNambuPoisson.isGeneralizedPoisson`
- `Papers.arxiv_2510_08307.exists_even_isGeneralizedPoisson_not_isNambuPoisson`,
  `Papers.arxiv_2510_08307.exists_odd_isGeneralizedPoisson_not_isNambuPoisson`,
  `Papers.arxiv_2510_08307.exists_isGeneralizedPoisson_not_isConstantOfMotion_bracket`
- `SmoothMultivector.satisfiesPluckerCondition_three_iff_forall_isPointwiseDecomposableAt`,
  `SmoothMultivector.IsGeneralizedPoisson.isPointwiseDecomposableAt_three`,
  `Papers.arxiv_2510_08307.remark32Trivector`,
  `Papers.arxiv_2510_08307.SmoothMultivector.wedgeVectorFields_two_add_right`
- `Papers.arxiv_2510_08307.theorem32Bivector`,
  `Papers.arxiv_2510_08307.schoutenBracket_theorem32Bivector_self`,
  `Papers.arxiv_2510_08307.isGeneralizedPoisson_theorem32Bivector`,
  `Papers.arxiv_2510_08307.not_isDecomposable_theorem32Bivector`,
  `Papers.arxiv_2510_08307.isQuasiGeneralizedHamiltonian_theorem32Bivector`,
  `Papers.arxiv_2510_08307.theorem32`,
  `Papers.arxiv_2510_08307.theorem32_zero_X3_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 2 `main.tex:265-276`,
  `298`, `316` and Section 3 `main.tex:498-635`).
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

noncomputable section

/-! ### 1. Interior contraction bridge to `exteriorPower.interiorDual` -/

/-- Pointwise covector contraction `interiorCovector` agrees with
`exteriorPower.interiorDual`. -/
theorem interiorCovector_eq_interiorDual {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {r : ℕ} (α : Dual R V) (θ : ⋀[R]^(r + 1) V) :
    interiorCovector α θ = exteriorPower.interiorDual R r α θ := by
  apply Subtype.ext
  rw [coe_interiorCovector, exteriorPower.coe_interiorDual]

/-! ### 2. Gautheron–Weitzenböck decomposability of Nambu–Poisson tensors -/

private def invNearOne (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 2) * t⁻¹

private lemma contDiff_invNearOne : ContDiff ℝ ∞ invNearOne := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < 1 / 2
  · have hev : invNearOne =ᶠ[𝓝 t] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s (hs : s < 1 / 2)
      dsimp only [invNearOne, Pi.zero_apply]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · have hne : t ≠ 0 := by linarith
    have htr : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.smoothTransition (4 * s - 2)) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact htr.contDiffAt.mul (contDiffAt_inv ℝ hne)

private lemma invNearOne_mul_self {t : ℝ} (ht : 3 / 4 < t) : invNearOne t * t = 1 := by
  have hne : t ≠ 0 := by linarith
  dsimp only [invNearOne]
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, inv_mul_cancel₀ hne]

namespace SmoothMultivector

section GautheronWeitzenbock

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- Arbitrary-slot Weitzenböck quadratic exchange identity at `x₀ : M` for a Nambu–Poisson
`(r + 1)`-multivector field `N`. -/
theorem IsNambuPoisson.contract_wedge_interiorDual_add_eq_zero {r : ℕ}
    {N : SmoothMultivector I M (r + 1)} (hN : N.IsNambuPoisson) (x₀ : M)
    (α : Dual ℝ (TangentSpace I x₀)) (δ : Fin r → Dual ℝ (TangentSpace I x₀)) (i : Fin r) :
    exteriorPower.wedge ℝ (TangentSpace I x₀) 1 r
        ((exteriorPower.oneEquiv ℝ (TangentSpace I x₀)).symm
          (exteriorPower.contract ℝ (TangentSpace I x₀) r (exteriorPower.ιMulti ℝ r δ) (N x₀)))
        (exteriorPower.interiorDual ℝ r α (N x₀)) +
      exteriorPower.wedge ℝ (TangentSpace I x₀) 1 r
        ((exteriorPower.oneEquiv ℝ (TangentSpace I x₀)).symm
          (exteriorPower.contract ℝ (TangentSpace I x₀) r
            (exteriorPower.ιMulti ℝ r (Function.update δ i α)) (N x₀)))
        (exteriorPower.interiorDual ℝ r (δ i) (N x₀)) = 0 := by
  have : NeZero r := ⟨Nat.ne_of_gt i.pos⟩
  by_cases hi : i = 0
  · subst hi
    simpa only [interiorCovector_eq_interiorDual] using
      hN.contract_wedge_interiorCovector_add_eq_zero x₀ α δ
  · let σ : Equiv.Perm (Fin r) := Equiv.swap 0 i
    let δ' : Fin r → Dual ℝ (TangentSpace I x₀) := δ ∘ σ
    have hδ0 : δ' 0 = δ i := by simp [δ', σ]
    have hδ_comp : δ' ∘ σ = δ := by ext j; simp [δ', σ]
    have hupd_comp : Function.update δ' 0 α ∘ σ = Function.update δ i α := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [σ]
      · by_cases hj0 : j = 0
        · subst hj0; simp [δ', σ, hi, hji, Equiv.swap_apply_left]
        · have hσj : σ j = j := Equiv.swap_apply_of_ne_of_ne hj0 hji
          simp [δ', hσj, hj0, hji]
    have hsign : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (Ne.symm hi)
    have hι1 : exteriorPower.ιMulti ℝ r δ = -exteriorPower.ιMulti ℝ r δ' := by
      conv_lhs => rw [← hδ_comp]
      rw [(exteriorPower.ιMulti ℝ r).map_perm, hsign]; simp
    have hι2 : exteriorPower.ιMulti ℝ r (Function.update δ i α) =
        -exteriorPower.ιMulti ℝ r (Function.update δ' 0 α) := by
      conv_lhs => rw [← hupd_comp]
      rw [(exteriorPower.ιMulti ℝ r).map_perm, hsign]; simp
    have h0 := hN.contract_wedge_interiorCovector_add_eq_zero x₀ α δ'
    rw [interiorCovector_eq_interiorDual, interiorCovector_eq_interiorDual, hδ0] at h0
    rw [hι1, hι2, map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, map_neg,
      map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, ← neg_add, h0, neg_zero]

/-- **Gautheron–Weitzenböck pointwise decomposability**: every Nambu–Poisson multivector field of
order `r + 1 ≥ 3` (`2 ≤ r`) is pointwise decomposable at every point `x : M`. -/
theorem IsNambuPoisson.isPointwiseDecomposableAt {r : ℕ} (hr : 2 ≤ r)
    {N : SmoothMultivector I M (r + 1)} (hN : N.IsNambuPoisson) (x : M) :
    N.IsPointwiseDecomposableAt x := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  exact exteriorPower.mem_range_ιMulti_of_contract_wedge_interiorDual_add_eq_zero hr
    (hN.contract_wedge_interiorDual_add_eq_zero x)

/-- Contrapositive of Gautheron–Weitzenböck decomposability (`main.tex:270`, `633-635`): if an
`(r + 1)`-multivector field (`2 ≤ r`) fails to be pointwise decomposable at some point `x : M`,
then it is not a Nambu–Poisson tensor. -/
theorem not_isNambuPoisson_of_not_isPointwiseDecomposableAt {r : ℕ} (hr : 2 ≤ r)
    {𝒩 : SmoothMultivector I M (r + 1)} {x : M} (hx : ¬ 𝒩.IsPointwiseDecomposableAt x) :
    ¬ 𝒩.IsNambuPoisson :=
  fun hN ↦ hx (hN.isPointwiseDecomposableAt hr x)

omit [BoundarylessManifold I M] in
private lemma exists_bracket_apply_eq_one_of_ne_zero {m : ℕ}
    {N : SmoothMultivector I M (m + 1)} {x₀ : M} (hx₀ : N x₀ ≠ 0) :
    ∃ g : Fin (m + 1) → C^∞⟮I, M; ℝ⟯, N.bracket g x₀ = 1 := by
  let bx : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x₀) := Module.finBasis ℝ E
  have hex_γ : ∃ γ : Fin (m + 1) → Dual ℝ (TangentSpace I x₀),
      multivectorEval (m + 1) (N x₀) γ ≠ 0 := by
    by_contra! hall; apply hx₀; apply (bx.exteriorPower (m + 1)).repr.injective; ext s
    rw [map_zero, Finsupp.zero_apply,
      ← Module.Basis.dualBasis_apply (bx.exteriorPower (m + 1)) s (N x₀),
      ← exteriorPower.pairingDual_apply_dualBasis_exteriorPower,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family, ← multivectorEval_def]
    exact hall _
  obtain ⟨γ, hγ⟩ := hex_γ
  have hex_g : ∀ i : Fin (m + 1), ∃ gi : C^∞⟮I, M; ℝ⟯, covectorOfFunction gi x₀ = γ i := fun i ↦ by
    let L : E →L[ℝ] ℝ := (γ i : E →ₗ[ℝ] ℝ).toContinuousLinearMap
    obtain ⟨gi, -, hgi⟩ := TauCeti.exists_contMDiffMap_mvfderiv_eq (I := I) x₀ (0 : ℝ) L
    exact ⟨gi, LinearMap.ext fun v ↦ by
      simpa [covectorOfFunction_apply, L] using DFunLike.congr_fun hgi v⟩
  choose g₀ hg₀ using hex_g; set c : ℝ := N.bracket g₀ x₀
  have hc : c ≠ 0 := by simpa only [c, bracket_apply, hg₀] using hγ
  refine ⟨Function.update g₀ 0 (c⁻¹ • g₀ 0), ?_⟩
  have hupd := DFunLike.congr_fun (N.bracket_update_smul g₀ 0 c⁻¹ (g₀ 0)) x₀
  rw [Function.update_eq_self 0 g₀, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul] at hupd
  rw [hupd, inv_mul_cancel₀ hc]

/-- **Local smooth decomposability of Nambu–Poisson tensors**: around any non-singular point
`x₀ : M` (`N x₀ ≠ 0`), a Nambu–Poisson `(r + 1)`-multivector field (`2 ≤ r`) coincides on a
neighborhood of `x₀` with the exterior wedge product `X₀ ∧ ⋯ ∧ X_r` of `r + 1` smooth vector
fields. -/
theorem IsNambuPoisson.exists_eventuallyEq_wedgeVectorFields {r : ℕ} (hr : 2 ≤ r)
    {N : SmoothMultivector I M (r + 1)} (hN : N.IsNambuPoisson) {x₀ : M} (hx₀ : N x₀ ≠ 0) :
    ∃ X : Fin (r + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ∀ᶠ x in 𝓝 x₀, N x = (wedgeVectorFields X) x := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨g, hg1⟩ := exists_bracket_apply_eq_one_of_ne_zero hx₀
  let ψ : C^∞⟮I, M; ℝ⟯ :=
    ⟨invNearOne ∘ N.bracket g, contDiff_invNearOne.contMDiff.comp (N.bracket g).contMDiff⟩
  let X : Fin (r + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    Fin.cases (((-1 : ℝ) ^ r) • N.hamiltonianVectorFieldOf ((0 : Fin (r + 1)).removeNth g))
      (fun m : Fin r ↦
        ((((-1 : ℝ) ^ ((m.succ : ℕ) + r)) • ψ) • N.hamiltonianVectorFieldOf (m.succ.removeNth g)))
  refine ⟨X, ?_⟩
  have hgt : ∀ᶠ x in 𝓝 x₀, 3 / 4 < N.bracket g x :=
    (N.bracket g).contMDiff.continuous.continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by rw [hg1]; norm_num))
  filter_upwards [hgt] with x hx
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have hψx : ψ x * N.bracket g x = 1 := invNearOne_mul_self hx
  let β₀ : Fin (r + 1) → Dual ℝ (TangentSpace I x) := fun j ↦ covectorOfFunction (g j) x
  let β : Fin (r + 1) → Dual ℝ (TangentSpace I x) := Function.update β₀ 0 (ψ x • β₀ 0)
  have hβ : exteriorPower.pairingDual ℝ (TangentSpace I x) (r + 1)
      (exteriorPower.ιMulti ℝ (r + 1) β) (N x) = 1 := by
    dsimp only [β]
    rw [(exteriorPower.ιMulti ℝ (r + 1)).map_update_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Function.update_eq_self, ← multivectorEval_def, ← bracket_apply, hψx]
  rw [exteriorPower.eq_ιMulti_of_contract_wedge_interiorDual_add_eq_zero hr hβ
    (hN.contract_wedge_interiorDual_add_eq_zero x), wedgeVectorFields_apply]
  congr 1; ext k; cases k using Fin.cases with
  | zero =>
    have hrem0 : (0 : Fin (r + 1)).removeNth β =
        fun j : Fin r ↦ covectorOfFunction ((0 : Fin (r + 1)).removeNth g j) x := by
      funext j; dsimp only [β, β₀]; rw [Fin.removeNth, Fin.removeNth, Fin.succAbove_zero]
      exact Function.update_of_ne (Fin.succ_ne_zero j) _ _
    simp only [X, Fin.cases_zero, Fin.val_zero, zero_add, hrem0,
      ← hamiltonianVectorFieldOf_apply_eq_contract]; rfl
  | succ m =>
    have hrem_m : m.succ.removeNth β =
        Function.update (fun j : Fin r ↦ covectorOfFunction (m.succ.removeNth g j) x) 0
          (ψ x • covectorOfFunction (m.succ.removeNth g 0) x) := by
      funext j; dsimp only [β, β₀]
      have h0s : m.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos m)
      by_cases hj : j = 0
      · subst hj; rw [Fin.removeNth, Fin.removeNth, h0s, Function.update_self, Function.update_self]
      · have hne0 : m.succ.succAbove j ≠ 0 :=
          fun h0 ↦ hj (Fin.succAbove_right_injective (h0.trans h0s.symm))
        rw [Function.update_of_ne hj, Fin.removeNth, Function.update_of_ne hne0, Fin.removeNth]
    rw [hrem_m, (exteriorPower.ιMulti ℝ r).map_update_smul, Function.update_eq_self, map_smul,
      LinearMap.smul_apply, ← hamiltonianVectorFieldOf_apply_eq_contract]
    simp only [X, Fin.cases_succ, ContMDiffSection.smul_apply, ContMDiffMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, smul_smul, mul_comm ((-1 : ℝ) ^ ((m.succ : ℕ) + r)) (ψ x)]

end GautheronWeitzenbock

/-! ### 3. Remark 2.4 and Proposition 2.2: Nambu–Poisson vs. generalized Poisson -/

section NambuInclusionAndCounterexamples

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Pointwise locality of the unshuffle half-bracket `halfSchouten`: if `P₁ =ᶠ[𝓝 x₀] P₂` and
`Q₁ =ᶠ[𝓝 x₀] Q₂`, then `(P₁.halfSchouten Q₁ f) x₀ = (P₂.halfSchouten Q₂ f) x₀`. -/
theorem halfSchouten_congr_eventuallyEq {p q : ℕ}
    {P₁ P₂ : SmoothMultivector I M (p + 1)} {Q₁ Q₂ : SmoothMultivector I M (q + 1)} {x₀ : M}
    (hP : ∀ᶠ x in 𝓝 x₀, P₁ x = P₂ x) (hQ : ∀ᶠ x in 𝓝 x₀, Q₁ x = Q₂ x)
    (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) :
    (P₁.halfSchouten Q₁ f) x₀ = (P₂.halfSchouten Q₂ f) x₀ := by
  rw [halfSchouten_def, halfSchouten_def, ContMDiffMap.coe_sum, ContMDiffMap.coe_sum,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [halfSchoutenSummand_def, halfSchoutenSummand_def, ContMDiffMap.coe_smul,
    ContMDiffMap.coe_smul, Pi.smul_apply, Pi.smul_apply]
  congr 1; rw [bracket_apply, bracket_apply, hQ.self_of_nhds]; congr 1
  ext i v; cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, covectorOfFunction_apply]
    have hev :
        (P₁.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) : M → ℝ) =ᶠ[𝓝 x₀]
        (P₂.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) : M → ℝ) := by
      filter_upwards [hP] with x hx; simp only [bracket_apply, hx]
    exact congr($(hev.mvfderiv_eq) v)
  | succ _ => rfl

/-- In degree `m = 2`, Takhtajan's binary Fundamental Identity (`IsNambuPoisson`) is equivalent to
the generalized `2`-Poisson Jacobi identity (`IsGeneralizedPoisson`). -/
theorem isNambuPoisson_two_iff_isGeneralizedPoisson (N : SmoothMultivector I M 2) :
    N.IsNambuPoisson ↔ N.IsGeneralizedPoisson := by
  rw [isGeneralizedPoisson_two_iff, LinearMap.isPoissonBracket_iff_isAlternatingBiderivation]
  have halt := N.isAlternatingBiderivation_toBiderivation
  have hskew (a b : C^∞⟮I, M; ℝ⟯) : N.bracket ![b, a] = -N.bracket ![a, b] := by
    simpa only [toBiderivation_apply] using halt.skew b a
  refine ⟨fun hNP ↦ ⟨halt, fun a b c ↦ ?_⟩, fun ⟨_, hJac⟩ f g ↦ ?_⟩
  · have hfi := hNP ![a] ![b, c]
    have h1 : Fin.snoc ![a] (N.bracket ![b, c]) = ![a, N.bracket ![b, c]] := by
      ext i; fin_cases i <;> rfl
    have h2 : Fin.snoc ![a] b = ![a, b] := by ext i; fin_cases i <;> rfl
    have h3 : Fin.snoc ![a] c = ![a, c] := by ext i; fin_cases i <;> rfl
    have h4 : Function.update ![b, c] 0 (N.bracket ![a, b]) = ![N.bracket ![a, b], c] := by
      ext i; fin_cases i <;> rfl
    have h5 : Function.update ![b, c] 1 (N.bracket ![a, c]) = ![b, N.bracket ![a, c]] := by
      ext i; fin_cases i <;> rfl
    rw [Fin.sum_univ_two] at hfi
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      h1, h2, h3, h4, h5, toBiderivation_apply] at hfi ⊢
    rw [hfi, hskew c (N.bracket ![a, b]), hskew c a,
      show N.bracket ![b, -N.bracket ![c, a]] = -N.bracket ![b, N.bracket ![c, a]] from by
        simpa only [toBiderivation_apply] using map_neg (N.toBiderivation b) (N.bracket ![c, a])]
    abel
  · have hg : g = ![g 0, g 1] := by ext i; fin_cases i <;> rfl
    have h1 : Fin.snoc f (N.bracket g) = ![f 0, N.bracket ![g 0, g 1]] := by
      rw [← hg]; ext i; fin_cases i <;> rfl
    have h2 : Fin.snoc f (g 0) = ![f 0, g 0] := by ext i; fin_cases i <;> rfl
    have h3 : Fin.snoc f (g 1) = ![f 0, g 1] := by ext i; fin_cases i <;> rfl
    have h4 : Function.update g 0 (N.bracket ![f 0, g 0]) = ![N.bracket ![f 0, g 0], g 1] := by
      ext i; fin_cases i <;> rfl
    have h5 : Function.update g 1 (N.bracket ![f 0, g 1]) = ![g 0, N.bracket ![f 0, g 1]] := by
      ext i; fin_cases i <;> rfl
    rw [Fin.sum_univ_two, h1, h2, h3, h4, h5]
    have hj := hJac (f 0) (g 0) (g 1); simp only [toBiderivation_apply] at hj
    rw [hskew (g 1) (N.bracket ![f 0, g 0]), hskew (g 1) (f 0),
      show N.bracket ![g 0, -N.bracket ![g 1, f 0]] = -N.bracket ![g 0, N.bracket ![g 1, f 0]]
        from by
          simpa only [toBiderivation_apply] using
            map_neg (N.toBiderivation (g 0)) (N.bracket ![g 1, f 0])]
    ext x; have hjx := DFunLike.congr_fun hj x
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_zero,
      Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hjx ⊢; linarith

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- **Remark 2.4 and Proposition 2.2** (`main.tex:266-274`): every Nambu–Poisson multivector field
of order `m = r + 1 ≥ 2` (`1 ≤ r`) is a generalized `m`-Poisson tensor. -/
theorem IsNambuPoisson.isGeneralizedPoisson {r : ℕ} (hr : 1 ≤ r)
    {N : SmoothMultivector I M (r + 1)} (hN : N.IsNambuPoisson) :
    N.IsGeneralizedPoisson := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact (isNambuPoisson_two_iff_isGeneralizedPoisson N).mp hN
  · rw [isGeneralizedPoisson_iff_halfSchouten_self_eq_zero]
    funext f; ext x₀; simp only [Pi.zero_apply, ContMDiffMap.coe_zero]; by_contra hφ
    let φ : C^∞⟮I, M; ℝ⟯ := N.halfSchouten N f
    let V : Set M := {x : M | φ x ≠ 0}
    have hV_open : IsOpen V := isOpen_compl_singleton.preimage φ.contMDiff.continuous
    by_cases hex : ∃ y ∈ V, N y ≠ 0
    · obtain ⟨y, hyV, hNy⟩ := hex
      obtain ⟨X, hNX⟩ := hN.exists_eventuallyEq_wedgeVectorFields (by omega : 2 ≤ r) hNy
      have hW0 : (wedgeVectorFields X).halfSchouten (wedgeVectorFields X) f = 0 :=
        congrFun ((isGeneralizedPoisson_iff_halfSchouten_self_eq_zero _).mp
          (IsGeneralizedPoisson.of_isDecomposable (by omega : 2 ≤ r) ⟨X, rfl⟩)) f
      exact hyV (by
        dsimp only [φ]
        rw [halfSchouten_congr_eventuallyEq hNX hNX f, hW0, ContMDiffMap.coe_zero, Pi.zero_apply])
    · push Not at hex
      have hN0 : ∀ᶠ x in 𝓝 x₀, N x = (0 : SmoothMultivector I M (r + 1)) x := by
        filter_upwards [hV_open.mem_nhds hφ] with x hxV using hex x hxV
      have h0_hs : (0 : SmoothMultivector I M (r + 1)).halfSchouten 0 f x₀ = 0 := by
        rw [halfSchouten_def, ContMDiffMap.coe_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun s _ ↦ by
          rw [halfSchoutenSummand_def, bracket_zero, ContMDiffMap.coe_smul, Pi.smul_apply,
            ContMDiffMap.coe_zero, Pi.zero_apply, smul_zero]
      exact hφ ((halfSchouten_congr_eventuallyEq hN0 hN0 f).trans h0_hs)

/-- **Remark 2.4** (`main.tex:266-269`): every Nambu–Poisson tensor of even order
`m = r + 1` (`Odd r`) is a generalized Poisson tensor. -/
theorem IsNambuPoisson.isGeneralizedPoisson_of_odd {r : ℕ} (hr : Odd r)
    {N : SmoothMultivector I M (r + 1)} (hN : N.IsNambuPoisson) : N.IsGeneralizedPoisson :=
  hN.isGeneralizedPoisson (by obtain ⟨k, rfl⟩ := hr; omega)

/-- Every odd-order multivector field `P ∈ 𝔛^{p+1}(M)` (`Even p`) with `dim M < 2p` defines a
generalized `(p + 1)`-Poisson structure, since both the `(2p)`-vector Plücker obstruction and the
`(2p + 1)`-vector Lie-derivative obstruction vanish for dimension reasons. -/
theorem isGeneralizedPoisson_of_even_of_finrank_lt {p : ℕ} (hp : Even p)
    (hdim : Module.finrank ℝ E < p + p) (P : SmoothMultivector I M (p + 1)) :
    P.IsGeneralizedPoisson := by
  rw [isGeneralizedPoisson_iff_plucker_and_coordLieDeriv hp]
  refine ⟨fun x α β ↦ ?_, fun x₀ ↦ ?_⟩
  · let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
    exact exteriorPower.eq_zero_of_finrank_lt (p + p)
      (show Module.finrank ℝ (TangentSpace I x) < p + p from hdim) _
  · let b := Module.finBasis ℝ E; let e := trivializationAt E (TangentSpace I) x₀
    obtain ⟨F, hF⟩ := TauCeti.exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x₀
    obtain ⟨V, hV_smooth, hV_eq⟩ :=
      e.exists_contMDiff_eventuallyEq_localFrame (I := I) b (mem_baseSet_trivializationAt _ _ x₀)
    let Vsec (u : Fin (Module.finrank ℝ E)) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨V u, hV_smooth u⟩
    let coord (u : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
      ⟨(b.coord u).toContinuousLinearMap ∘ F,
        (b.coord u).toContinuousLinearMap.contMDiff.comp F.contMDiff⟩
    refine ⟨Vsec, coord, ?_, ?_, ?_⟩
    · filter_upwards [Filter.eventually_all.mpr hV_eq] with x hx u using hx u
    · filter_upwards [hF.eventuallyEq_nhds] with x hx u v
      have hFd : MDiffAt F x := F.contMDiff.mdifferentiable (by simp) x
      rw [covectorOfFunction_apply,
        show (coord u : M → ℝ) = (b.coord u).toContinuousLinearMap ∘ F from rfl, ← hx.mvfderiv_eq,
        mvfderiv_comp x (b.coord u).toContinuousLinearMap.mdifferentiableAt hFd,
        ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
        (b.coord u).toContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', mvfderiv_apply_eq_mfderiv_apply,
        ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply]
    · let _ : FiniteDimensional ℝ (TangentSpace I x₀) := ‹FiniteDimensional ℝ E›
      exact exteriorPower.eq_zero_of_finrank_lt (p + (p + 1))
        (by change Module.finrank ℝ E < p + (p + 1); omega) _

end NambuInclusionAndCounterexamples
end SmoothMultivector

private noncomputable def coordCommonPrefixSum (k : ℕ) :
    SmoothMultivector 𝓘(ℝ, Fin (k + 4) → ℝ) (Fin (k + 4) → ℝ) (k + 2) :=
  SmoothMultivector.wedgeVectorFields (Fin.append (fun i : Fin k ↦
      coordVec (k + 4) (Fin.castAdd 4 i))
    ![coordVec (k + 4) (Fin.natAdd k 0), coordVec (k + 4) (Fin.natAdd k 1)]) +
    SmoothMultivector.wedgeVectorFields (Fin.append (fun i : Fin k ↦
        coordVec (k + 4) (Fin.castAdd 4 i))
      ![coordVec (k + 4) (Fin.natAdd k 2), coordVec (k + 4) (Fin.natAdd k 3)])

private lemma not_isPointwiseDecomposableAt_coordCommonPrefixSum (k : ℕ) :
    ¬ (coordCommonPrefixSum k).IsPointwiseDecomposableAt (0 : Fin (k + 4) → ℝ) := by
  let v : Fin (k + 4) → TangentSpace 𝓘(ℝ, Fin (k + 4) → ℝ) (0 : Fin (k + 4) → ℝ) :=
    fun i ↦ coordVec (k + 4) i 0
  have hpair (a b : Fin 4) : (fun j : Fin (k + 2) ↦ (Fin.append (fun i : Fin k ↦
          coordVec (k + 4) (Fin.castAdd 4 i))
        ![coordVec (k + 4) (Fin.natAdd k a), coordVec (k + 4) (Fin.natAdd k b)] j) 0) =
      Fin.append (fun i : Fin k ↦ v (Fin.castAdd 4 i))
        ![v (Fin.natAdd k a), v (Fin.natAdd k b)] := by
    ext j; cases j using Fin.addCases with
    | left _ => simp [v]
    | right r => fin_cases r <;> simp [v]
  change coordCommonPrefixSum k 0 ∉ Set.range (exteriorPower.ιMulti ℝ (k + 2))
  simp only [coordCommonPrefixSum, SmoothMultivector.coe_add,
    SmoothMultivector.wedgeVectorFields_apply, hpair 0 1, hpair 2 3]
  exact exteriorPower.common_prefix_two_plane_sum_not_mem_range_ιMulti (k := k)
    (linearIndependent_coordVec (k + 4) 0)

/-- **Remark 2.4 non-converse (`m = 4`, even order)** (`main.tex:267-269`, `271-274`): on `ℝ⁶`,
`∂₀ ∧ ∂₁ ∧ ∂₂ ∧ ∂₃ + ∂₀ ∧ ∂₁ ∧ ∂₄ ∧ ∂₅` is an even-order generalized `4`-Poisson tensor that is
neither a Nambu–Poisson tensor nor decomposable. -/
theorem exists_even_isGeneralizedPoisson_not_isNambuPoisson :
    ∃ 𝒩 : SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) 4,
      𝒩.IsGeneralizedPoisson ∧ ¬ 𝒩.IsNambuPoisson ∧ ¬ 𝒩.IsDecomposable :=
  ⟨coordCommonPrefixSum 2,
    SmoothMultivector.isGeneralizedPoisson_of_odd_of_finrank_lt (by decide : Odd 3)
      (by simp : Module.finrank ℝ (Fin 6 → ℝ) < 3 + 3 + 1) _,
    SmoothMultivector.not_isNambuPoisson_of_not_isPointwiseDecomposableAt (by omega : 2 ≤ 3)
      (not_isPointwiseDecomposableAt_coordCommonPrefixSum 2),
    SmoothMultivector.not_isDecomposable_of_not_isPointwiseDecomposableAt
      (not_isPointwiseDecomposableAt_coordCommonPrefixSum 2)⟩

/-- **Proposition 2.2 non-converse (`m = 5`, odd order)** (`main.tex:271-274`): on `ℝ⁷`,
`∂₀ ∧ ∂₁ ∧ ∂₂ ∧ ∂₃ ∧ ∂₄ + ∂₀ ∧ ∂₁ ∧ ∂₂ ∧ ∂₅ ∧ ∂₆` is an odd-order generalized `5`-Poisson tensor
that is neither a Nambu–Poisson tensor nor decomposable. -/
theorem exists_odd_isGeneralizedPoisson_not_isNambuPoisson :
    ∃ 𝒩 : SmoothMultivector 𝓘(ℝ, Fin 7 → ℝ) (Fin 7 → ℝ) 5,
      𝒩.IsGeneralizedPoisson ∧ ¬ 𝒩.IsNambuPoisson ∧ ¬ 𝒩.IsDecomposable :=
  ⟨coordCommonPrefixSum 3,
    SmoothMultivector.isGeneralizedPoisson_of_even_of_finrank_lt (by decide : Even 4)
      (by simp : Module.finrank ℝ (Fin 7 → ℝ) < 4 + 4) _,
    SmoothMultivector.not_isNambuPoisson_of_not_isPointwiseDecomposableAt (by omega : 2 ≤ 4)
      (not_isPointwiseDecomposableAt_coordCommonPrefixSum 3),
    SmoothMultivector.not_isDecomposable_of_not_isPointwiseDecomposableAt
      (not_isPointwiseDecomposableAt_coordCommonPrefixSum 3)⟩

/-- **Non-invariance and non-closure of constants of motion for generalized Poisson tensors**
(`main.tex:298`, `316`): on `ℝ⁶`, `𝒩 = ∂₀ ∧ ∂₁ ∧ ∂₂ ∧ ∂₃ + x₂ • ∂₀ ∧ ∂₁ ∧ ∂₄ ∧ ∂₅` defines a
generalized `4`-Poisson tensor, yet for `f = (x₀, x₁, x₃)` the Hamiltonian vector field
`X_f = 𝒩.hamiltonianVectorFieldOf f` does not preserve `𝒩` (`𝒩.lieDeriv X_f ≠ 0`), and the
four constants of motion `g = (x₀, x₁, x₄, x₅)` of `X_f` have bracket `𝒩.bracket g = x₂`, which is
**not** a constant of motion of `X_f`. -/
theorem exists_isGeneralizedPoisson_not_isConstantOfMotion_bracket :
    ∃ (𝒩 : SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) 4)
      (f : Fin 3 → C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯)
      (g : Fin 4 → C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯),
      𝒩.IsGeneralizedPoisson ∧
      (∀ j : Fin 4, SmoothMultivector.IsConstantOfMotion (𝒩.hamiltonianVectorFieldOf f) (g j)) ∧
      ¬ SmoothMultivector.IsConstantOfMotion (𝒩.hamiltonianVectorFieldOf f) (𝒩.bracket g) ∧
      𝒩.lieDeriv (𝒩.hamiltonianVectorFieldOf f) ≠ 0 := by
  let 𝒩 : SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) 4 :=
    SmoothMultivector.wedgeVectorFields ![coordVec 6 0, coordVec 6 1, coordVec 6 2, coordVec 6 3] +
      (coordFun 6 2) •
        SmoothMultivector.wedgeVectorFields
          ![coordVec 6 0, coordVec 6 1, coordVec 6 4, coordVec 6 5]
  let f : Fin 3 → C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯ :=
    ![coordFun 6 0, coordFun 6 1, coordFun 6 3]
  let g : Fin 4 → C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯ :=
    ![coordFun 6 0, coordFun 6 1, coordFun 6 4, coordFun 6 5]
  have hGP : 𝒩.IsGeneralizedPoisson :=
    SmoothMultivector.isGeneralizedPoisson_of_odd_of_finrank_lt (by decide : Odd 3)
      (by simp : Module.finrank ℝ (Fin 6 → ℝ) < 3 + 3 + 1) 𝒩
  have hvfd_ham (u : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) :
      vectorFieldDerivation (𝒩.hamiltonianVectorFieldOf f) u =
        -vectorFieldDerivation (coordVec 6 2) u := by
    rw [SmoothMultivector.vectorFieldDerivation_hamiltonianVectorFieldOf]
    ext x
    rw [SmoothMultivector.bracket_add, SmoothMultivector.bracket_smul_smooth,
      ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_neg, Pi.add_apply,
      Pi.mul_apply, Pi.neg_apply, SmoothMultivector.bracket_wedgeVectorFields_apply,
      SmoothMultivector.bracket_wedgeVectorFields_apply]
    have hdet2 :
        (Matrix.of fun i j : Fin 4 ↦ vectorFieldDerivation
          (![coordVec 6 0, coordVec 6 1, coordVec 6 4, coordVec 6 5] j)
          ((Fin.snoc f u : Fin 4 → C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) i) x).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero 2 fun j ↦ ?_
      change vectorFieldDerivation
        (![coordVec 6 0, coordVec 6 1, coordVec 6 4, coordVec 6 5] j) (f 2) x = 0
      fin_cases j <;> simp [f]
    have hM : (Matrix.of fun i j : Fin 4 ↦ vectorFieldDerivation
        (![coordVec 6 0, coordVec 6 1, coordVec 6 2, coordVec 6 3] j)
        ((Fin.snoc f u : Fin 4 → C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) i) x) =
        !![1, 0, 0, 0;
           0, 1, 0, 0;
           0, 0, 0, 1;
           vectorFieldDerivation (coordVec 6 0) u x, vectorFieldDerivation (coordVec 6 1) u x,
           vectorFieldDerivation (coordVec 6 2) u x, vectorFieldDerivation (coordVec 6 3) u x] := by
      ext i j; rw [Matrix.of_apply]
      fin_cases i
      · change vectorFieldDerivation
          (![coordVec 6 0, coordVec 6 1, coordVec 6 2, coordVec 6 3] j) (f 0) x = _
        fin_cases j <;> simp [f]
      · change vectorFieldDerivation
          (![coordVec 6 0, coordVec 6 1, coordVec 6 2, coordVec 6 3] j) (f 1) x = _
        fin_cases j <;> simp [f]
      · change vectorFieldDerivation
          (![coordVec 6 0, coordVec 6 1, coordVec 6 2, coordVec 6 3] j) (f 2) x = _
        fin_cases j <;> simp [f]
      · change vectorFieldDerivation
          (![coordVec 6 0, coordVec 6 1, coordVec 6 2, coordVec 6 3] j) u x = _
        fin_cases j <;> rfl
    have hdet1 :
        (Matrix.of fun i j : Fin 4 ↦ vectorFieldDerivation
          (![coordVec 6 0, coordVec 6 1, coordVec 6 2, coordVec 6 3] j)
          ((Fin.snoc f u : Fin 4 → C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) i) x).det =
        -(vectorFieldDerivation (coordVec 6 2) u x) := by
      rw [hM, Matrix.det_fin_four]; simp
    rw [hdet1, hdet2, mul_zero, add_zero, ContMDiffSection.vectorFieldDerivation_apply_apply]
  have hg_const :
      ∀ j : Fin 4, SmoothMultivector.IsConstantOfMotion (𝒩.hamiltonianVectorFieldOf f) (g j) := by
    intro j
    change vectorFieldDerivation (𝒩.hamiltonianVectorFieldOf f) (g j) = 0
    rw [hvfd_ham]
    dsimp only [g]
    fin_cases j <;> simp
  have hbr_g : 𝒩.bracket g = coordFun 6 2 := by
    ext x
    rw [SmoothMultivector.bracket_add, SmoothMultivector.bracket_smul_smooth,
      ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
      SmoothMultivector.bracket_wedgeVectorFields_apply,
      SmoothMultivector.bracket_wedgeVectorFields_apply]
    have hdet1 :
        (Matrix.of fun i j : Fin 4 ↦ vectorFieldDerivation
          (![coordVec 6 0, coordVec 6 1, coordVec 6 2, coordVec 6 3] j) (g i) x).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero 2 fun i ↦ ?_
      dsimp only [g]
      fin_cases i <;> rw [Matrix.of_apply] <;> simp
    have hdet2 :
        (Matrix.of fun i j : Fin 4 ↦ vectorFieldDerivation
          (![coordVec 6 0, coordVec 6 1, coordVec 6 4, coordVec 6 5] j) (g i) x) = 1 := by
      ext i j; rw [Matrix.of_apply]; dsimp only [g]; fin_cases i <;> fin_cases j <;> simp
    rw [hdet1, hdet2, Matrix.det_one, zero_add, mul_one]
  have hnot_const :
      ¬ SmoothMultivector.IsConstantOfMotion (𝒩.hamiltonianVectorFieldOf f) (𝒩.bracket g) := by
    intro hconst
    have h0 := DFunLike.congr_fun
      (show vectorFieldDerivation (𝒩.hamiltonianVectorFieldOf f) (𝒩.bracket g) = 0 from hconst)
      0
    rw [hvfd_ham, hbr_g] at h0
    simp at h0
  refine ⟨𝒩, f, g, hGP, hg_const, hnot_const, fun hlie ↦ hnot_const ?_⟩
  change vectorFieldDerivation (𝒩.hamiltonianVectorFieldOf f) (𝒩.bracket g) = 0
  rw [(𝒩.lieDeriv_hamiltonianVectorFieldOf_eq_zero_iff_derivation f).mp hlie g]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hgj : vectorFieldDerivation (𝒩.hamiltonianVectorFieldOf f) (g j) = (0 : ℝ) • g j := by
    rw [zero_smul]; exact hg_const j
  rw [hgj, 𝒩.bracket_update_smul, zero_smul]

/-! ### 4. Remark 3.2 (`main.tex:498-565`): low-degree decomposability in degrees 3 and 2 -/

namespace SmoothMultivector
section Remark32General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

omit [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
/-- **Remark 3.2 (Degree 3 Plücker equivalence, `main.tex:511-515`)**: a smooth trivector field
`𝒩 ∈ 𝔛³(M)` satisfies the Plücker condition `(i(α) 𝒩) ∧ (i(β) 𝒩) = 0` if and only if it is
pointwise decomposable at every point `x : M`. -/
theorem satisfiesPluckerCondition_three_iff_forall_isPointwiseDecomposableAt
    (𝒩 : SmoothMultivector I M 3) :
    𝒩.SatisfiesPluckerCondition ↔ ∀ x : M, 𝒩.IsPointwiseDecomposableAt x := by
  refine ⟨fun h x ↦ ?_, fun h x α β ↦ ?_⟩
  · let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
    refine (exteriorPower.mem_range_ιMulti_three_iff_forall_wedge_interiorDual_eq_zero (𝒩 x)).mpr
      fun α β ↦ ?_
    simpa only [← interiorCovector_eq_interiorDual] using h x α β
  · let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
    simpa only [interiorCovector_eq_interiorDual] using
      (exteriorPower.mem_range_ιMulti_three_iff_forall_wedge_interiorDual_eq_zero (𝒩 x)).mp
        (h x) α β

/-- **Remark 3.2 & Remark 3.3 (Degree 3 generalized Poisson decomposability, `main.tex:511-515`,
`630-632`)**: every generalized `3`-Poisson trivector field `𝒩 ∈ 𝔛³(M)` is pointwise decomposable
at every point `x : M`. -/
theorem IsGeneralizedPoisson.isPointwiseDecomposableAt_three
    {𝒩 : SmoothMultivector I M 3} (h𝒩 : 𝒩.IsGeneralizedPoisson) (x : M) :
    𝒩.IsPointwiseDecomposableAt x :=
  (satisfiesPluckerCondition_three_iff_forall_isPointwiseDecomposableAt 𝒩).mp
    ((isGeneralizedPoisson_iff_plucker_and_coordLieDeriv (by decide : Even 2) 𝒩).mp h𝒩).1 x

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- **Remark 3.2 (Degree 2 sum factorization, `main.tex:558-562`)**:
`Γ ∧ X₁ + Γ ∧ X₂ = Γ ∧ (X₁ + X₂)`. -/
theorem wedgeVectorFields_two_add_right (Γ X₁ X₂ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    wedgeVectorFields ![Γ, X₁] + wedgeVectorFields ![Γ, X₂] = wedgeVectorFields ![Γ, X₁ + X₂] := by
  ext x; simp only [coe_add, wedgeVectorFields_apply]
  have h1 : (fun j : Fin 2 ↦ (![Γ, X₁] : Fin 2 → _) j x) =
      Function.update (![Γ x, X₁ x] : Fin 2 → TangentSpace I x) 1 (X₁ x) := by
    ext j; fin_cases j <;> rfl
  have h2 : (fun j : Fin 2 ↦ (![Γ, X₂] : Fin 2 → _) j x) =
      Function.update (![Γ x, X₁ x] : Fin 2 → TangentSpace I x) 1 (X₂ x) := by
    ext j; fin_cases j <;> rfl
  have h12 : (fun j : Fin 2 ↦ (![Γ, X₁ + X₂] : Fin 2 → _) j x) =
      Function.update (![Γ x, X₁ x] : Fin 2 → TangentSpace I x) 1 (X₁ x + X₂ x) := by
    ext j; fin_cases j <;> simp
  rw [h1, h2, h12, ← (exteriorPower.ιMulti ℝ 2).map_update_add]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- **Remark 3.2 (Degree 2 decomposability, `main.tex:558-562`)**: the two-term bivector
`Γ ∧ X₁ + Γ ∧ X₂` is always globally decomposable. -/
theorem isDecomposable_wedgeVectorFields_two_add_right
    (Γ X₁ X₂ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (wedgeVectorFields ![Γ, X₁] + wedgeVectorFields ![Γ, X₂]).IsDecomposable :=
  ⟨![Γ, X₁ + X₂], wedgeVectorFields_two_add_right Γ X₁ X₂⟩

end Remark32General
end SmoothMultivector

/-- Concrete `ℝ⁶` trivector `∂₀ ∧ ∂₁ ∧ ∂₂ + ∂₃ ∧ ∂₄ ∧ ∂₅` of Remark 3.2 (`main.tex:516-520`). -/
def remark32Trivector : SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) 3 :=
  SmoothMultivector.wedgeVectorFields ![coordVec 6 0, coordVec 6 1, coordVec 6 2] +
    SmoothMultivector.wedgeVectorFields ![coordVec 6 3, coordVec 6 4, coordVec 6 5]

/-- Definitional unfolding of `remark32Trivector`. -/
theorem remark32Trivector_def :
    remark32Trivector =
      SmoothMultivector.wedgeVectorFields ![coordVec 6 0, coordVec 6 1, coordVec 6 2] +
        SmoothMultivector.wedgeVectorFields ![coordVec 6 3, coordVec 6 4, coordVec 6 5] := by rfl

@[simp]
theorem remark32Trivector_apply (x : Fin 6 → ℝ) :
    remark32Trivector x =
      exteriorPower.ιMulti ℝ 3 ![coordVec 6 0 x, coordVec 6 1 x, coordVec 6 2 x] +
        exteriorPower.ιMulti ℝ 3 ![coordVec 6 3 x, coordVec 6 4 x, coordVec 6 5 x] := by
  have heq (a b c : Fin 6) :
      (fun j : Fin 3 ↦ (![coordVec 6 a, coordVec 6 b, coordVec 6 c] : Fin 3 → _) j x) =
        ![coordVec 6 a x, coordVec 6 b x, coordVec 6 c x] := by ext j; fin_cases j <;> rfl
  rw [remark32Trivector_def, SmoothMultivector.coe_add, SmoothMultivector.wedgeVectorFields_apply,
    SmoothMultivector.wedgeVectorFields_apply, heq 0 1 2, heq 3 4 5]

private lemma interiorFunction_add_apply {r : ℕ}
    (P Q : SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) (r + 1))
    (f : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) :
    (P + Q).interiorFunction f = P.interiorFunction f + Q.interiorFunction f := by
  refine SmoothMultivector.ext (funext fun x ↦ ?_)
  simp only [SmoothMultivector.interiorFunction_apply, SmoothMultivector.coe_add,
    interiorCovector_eq_interiorDual, map_add]

private lemma interiorFunction_coordTriple (a b c k : Fin 6) :
    ((SmoothMultivector.wedgeVectorFields
      ![coordVec 6 a, coordVec 6 b, coordVec 6 c]).interiorFunction (coordFun 6 k)) =
      (if k = a then (1 : ℝ) else 0) •
          SmoothMultivector.wedgeVectorFields ![coordVec 6 b, coordVec 6 c] -
        (if k = b then (1 : ℝ) else 0) •
          SmoothMultivector.wedgeVectorFields ![coordVec 6 a, coordVec 6 c] +
        (if k = c then (1 : ℝ) else 0) •
          SmoothMultivector.wedgeVectorFields ![coordVec 6 a, coordVec 6 b] := by
  rw [SmoothMultivector.interiorFunction_wedgeVectorFields, Fin.sum_univ_three]
  have hr0 : (0 : Fin 3).removeNth ![coordVec 6 a, coordVec 6 b, coordVec 6 c] =
      ![coordVec 6 b, coordVec 6 c] := by ext i; fin_cases i <;> rfl
  have hr1 : (1 : Fin 3).removeNth ![coordVec 6 a, coordVec 6 b, coordVec 6 c] =
      ![coordVec 6 a, coordVec 6 c] := by ext i; fin_cases i <;> rfl
  have hr2 : (2 : Fin 3).removeNth ![coordVec 6 a, coordVec 6 b, coordVec 6 c] =
      ![coordVec 6 a, coordVec 6 b] := by ext i; fin_cases i <;> rfl
  have hv0 : (![coordVec 6 a, coordVec 6 b, coordVec 6 c] : Fin 3 → _) 0 = coordVec 6 a := rfl
  have hv1 : (![coordVec 6 a, coordVec 6 b, coordVec 6 c] : Fin 3 → _) 1 = coordVec 6 b := rfl
  have hv2 : (![coordVec 6 a, coordVec 6 b, coordVec 6 c] : Fin 3 → _) 2 = coordVec 6 c := rfl
  rw [hr0, hr1, hr2, hv0, hv1, hv2, vectorFieldDerivation_coordVec_coordFun,
    vectorFieldDerivation_coordVec_coordFun, vectorFieldDerivation_coordVec_coordFun]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul, neg_one_smul]
  have hterm (p : Prop) [Decidable p] (W : SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) 2) :
      ((if p then (1 : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) else 0) • W) =
        (if p then (1 : ℝ) else 0) • W := by by_cases hp : p <;> simp [hp]
  have hterm_neg (p : Prop) [Decidable p]
      (W : SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) 2) :
      ((-if p then (1 : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) else 0) • W) =
        -((if p then (1 : ℝ) else 0) • W) := by by_cases hp : p <;> simp [hp]
  rw [hterm, hterm_neg, hterm]; abel

private lemma interiorFunction_remark32Trivector_eval (k : Fin 6) :
    remark32Trivector.interiorFunction (coordFun 6 k) =
      ((if k = 0 then (1 : ℝ) else 0) •
          SmoothMultivector.wedgeVectorFields ![coordVec 6 1, coordVec 6 2] -
        (if k = 1 then (1 : ℝ) else 0) •
          SmoothMultivector.wedgeVectorFields ![coordVec 6 0, coordVec 6 2] +
        (if k = 2 then (1 : ℝ) else 0) •
          SmoothMultivector.wedgeVectorFields ![coordVec 6 0, coordVec 6 1]) +
      ((if k = 3 then (1 : ℝ) else 0) •
          SmoothMultivector.wedgeVectorFields ![coordVec 6 4, coordVec 6 5] -
        (if k = 4 then (1 : ℝ) else 0) •
          SmoothMultivector.wedgeVectorFields ![coordVec 6 3, coordVec 6 5] +
        (if k = 5 then (1 : ℝ) else 0) •
          SmoothMultivector.wedgeVectorFields ![coordVec 6 3, coordVec 6 4]) := by
  rw [remark32Trivector_def, interiorFunction_add_apply, interiorFunction_coordTriple,
    interiorFunction_coordTriple]

/-- Contraction `i(dx₁) 𝒩 = ∂_{x₂} ∧ ∂_{x₃}` (`main.tex:527`). -/
theorem interiorFunction_remark32Trivector_zero :
    remark32Trivector.interiorFunction (coordFun 6 0) =
      SmoothMultivector.wedgeVectorFields ![coordVec 6 1, coordVec 6 2] := by
  simp [interiorFunction_remark32Trivector_eval]

/-- Contraction `i(dx₂) 𝒩 = -∂_{x₁} ∧ ∂_{x₃}` (`main.tex:528`). -/
theorem interiorFunction_remark32Trivector_one :
    remark32Trivector.interiorFunction (coordFun 6 1) =
      -SmoothMultivector.wedgeVectorFields ![coordVec 6 0, coordVec 6 2] := by
  simp [interiorFunction_remark32Trivector_eval]

/-- Contraction `i(dx₃) 𝒩 = ∂_{x₁} ∧ ∂_{x₂}` (`main.tex:529`). -/
theorem interiorFunction_remark32Trivector_two :
    remark32Trivector.interiorFunction (coordFun 6 2) =
      SmoothMultivector.wedgeVectorFields ![coordVec 6 0, coordVec 6 1] := by
  simp [interiorFunction_remark32Trivector_eval]

/-- Contraction `i(dx₄) 𝒩 = ∂_{x₅} ∧ ∂_{x₆}` (`main.tex:534`). -/
theorem interiorFunction_remark32Trivector_three :
    remark32Trivector.interiorFunction (coordFun 6 3) =
      SmoothMultivector.wedgeVectorFields ![coordVec 6 4, coordVec 6 5] := by
  simp [interiorFunction_remark32Trivector_eval]

/-- Contraction `i(dx₅) 𝒩 = -∂_{x₄} ∧ ∂_{x₆}` (`main.tex:535`). -/
theorem interiorFunction_remark32Trivector_four :
    remark32Trivector.interiorFunction (coordFun 6 4) =
      -SmoothMultivector.wedgeVectorFields ![coordVec 6 3, coordVec 6 5] := by
  simp [interiorFunction_remark32Trivector_eval]

/-- Contraction `i(dx₆) 𝒩 = ∂_{x₄} ∧ ∂_{x₅}` (`main.tex:536`). -/
theorem interiorFunction_remark32Trivector_five :
    remark32Trivector.interiorFunction (coordFun 6 5) =
      SmoothMultivector.wedgeVectorFields ![coordVec 6 3, coordVec 6 4] := by
  simp [interiorFunction_remark32Trivector_eval]

/-- Same-block interior contractions of `remark32Trivector` wedge to zero (`main.tex:544`):
`(i(dx₁) 𝒩) ∧ (i(dx₂) 𝒩) = 0`. -/
theorem wedge_interiorFunction_remark32Trivector_same_block :
    (remark32Trivector.interiorFunction (coordFun 6 0)).wedge
        (remark32Trivector.interiorFunction (coordFun 6 1)) = 0 := by
  rw [interiorFunction_remark32Trivector_zero, interiorFunction_remark32Trivector_one]
  refine SmoothMultivector.ext (funext fun x ↦ ?_)
  rw [SmoothMultivector.wedge_apply, SmoothMultivector.coe_neg, SmoothMultivector.coe_zero_apply,
    map_neg, SmoothMultivector.wedgeVectorFields_apply, SmoothMultivector.wedgeVectorFields_apply,
    exteriorPower.wedge_ιMulti, neg_eq_zero]
  exact (exteriorPower.ιMulti ℝ 4).map_eq_zero_of_eq _ (rfl : Fin.append _ _ 1 = Fin.append _ _ 3)
    (by decide : (1 : Fin 4) ≠ 3)

/-- Cross-block interior contractions of `remark32Trivector` (`main.tex:550-553`):
`(i(dx₁) 𝒩) ∧ (i(dx₄) 𝒩) = ∂_{x₂} ∧ ∂_{x₃} ∧ ∂_{x₅} ∧ ∂_{x₆}`. -/
theorem wedge_interiorFunction_remark32Trivector_cross_block :
    (remark32Trivector.interiorFunction (coordFun 6 0)).wedge
        (remark32Trivector.interiorFunction (coordFun 6 3)) =
      SmoothMultivector.wedgeVectorFields
        ![coordVec 6 1, coordVec 6 2, coordVec 6 4, coordVec 6 5] := by
  rw [interiorFunction_remark32Trivector_zero, interiorFunction_remark32Trivector_three]
  refine SmoothMultivector.ext (funext fun x ↦ ?_)
  rw [SmoothMultivector.wedge_apply, SmoothMultivector.wedgeVectorFields_apply,
    SmoothMultivector.wedgeVectorFields_apply, SmoothMultivector.wedgeVectorFields_apply,
    exteriorPower.wedge_ιMulti]
  congr 1; ext j; fin_cases j <;> rfl

/-- Nonvanishing of `(i(dx₁) 𝒩) ∧ (i(dx₄) 𝒩)` (`main.tex:550-553`). -/
theorem wedge_interiorFunction_remark32Trivector_cross_block_ne_zero :
    (remark32Trivector.interiorFunction (coordFun 6 0)).wedge
        (remark32Trivector.interiorFunction (coordFun 6 3)) ≠ 0 := by
  rw [wedge_interiorFunction_remark32Trivector_cross_block]; intro h0
  have hx := congrArg (fun P ↦ P (0 : Fin 6 → ℝ)) h0
  have heq : (![coordVec 6 1, coordVec 6 2, coordVec 6 4, coordVec 6 5] : Fin 4 → _) =
      fun r : Fin 4 ↦ coordVec 6 (![1, 2, 4, 5] r) := by ext r; fin_cases r <;> rfl
  rw [heq] at hx
  exact wedgeVectorFields_coordVec_comp_ne_zero (e := (![1, 2, 4, 5] : Fin 4 → Fin 6)) (by decide)
    0 hx

/-- `remark32Trivector` violates the Plücker condition (`main.tex:554`). -/
theorem not_satisfiesPluckerCondition_remark32Trivector :
    ¬ remark32Trivector.SatisfiesPluckerCondition := by
  intro hpl; apply wedge_interiorFunction_remark32Trivector_cross_block_ne_zero; ext x
  simpa only [SmoothMultivector.wedge_apply, SmoothMultivector.interiorFunction_apply,
    SmoothMultivector.coe_zero_apply] using
    congrArg Subtype.val (hpl x (covectorOfFunction (coordFun 6 0) x)
      (covectorOfFunction (coordFun 6 3) x))

/-- `remark32Trivector` is not a generalized `3`-Poisson tensor (`main.tex:554`). -/
theorem not_isGeneralizedPoisson_remark32Trivector :
    ¬ remark32Trivector.IsGeneralizedPoisson := fun hgp ↦
  not_satisfiesPluckerCondition_remark32Trivector
    ((SmoothMultivector.isGeneralizedPoisson_iff_plucker_and_coordLieDeriv
      (by decide : Even 2) remark32Trivector).mp hgp).1

/-- `remark32Trivector` is non-decomposable (`main.tex:521`). -/
theorem not_isDecomposable_remark32Trivector :
    ¬ remark32Trivector.IsDecomposable := fun hdec ↦
  not_satisfiesPluckerCondition_remark32Trivector
    (SmoothMultivector.SatisfiesPluckerCondition.of_isDecomposable (by omega : 2 ≤ 2) hdec)

/-! ### 5. Theorem 3.2 (`main.tex:566-629`): non-decomposable `2`-Poisson construction -/

section Theorem32

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The three-term bivector field `𝒩 = Γ ∧ X₁ + Γ ∧ X₃ + X₁ ∧ X₂` of Theorem 3.2
(`main.tex:580`). -/
def theorem32Bivector (Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothMultivector I M 2 :=
  SmoothMultivector.wedgeVectorFields ![Γ, X₁] +
    SmoothMultivector.wedgeVectorFields ![Γ, X₃] +
    SmoothMultivector.wedgeVectorFields ![X₁, X₂]

/-- Definitional unfolding of `theorem32Bivector`. -/
theorem theorem32Bivector_def (Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    theorem32Bivector Γ X₁ X₂ X₃ =
      SmoothMultivector.wedgeVectorFields ![Γ, X₁] +
        SmoothMultivector.wedgeVectorFields ![Γ, X₃] +
        SmoothMultivector.wedgeVectorFields ![X₁, X₂] := by rfl

@[simp]
theorem theorem32Bivector_apply (Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    theorem32Bivector Γ X₁ X₂ X₃ x =
      exteriorPower.ιMulti ℝ 2 ![Γ x, X₁ x] +
        exteriorPower.ιMulti ℝ 2 ![Γ x, X₃ x] +
        exteriorPower.ιMulti ℝ 2 ![X₁ x, X₂ x] := by
  have heq (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (fun j : Fin 2 ↦ (![U, V] : Fin 2 → _) j x) = ![U x, V x] := by ext j; fin_cases j <;> rfl
  rw [theorem32Bivector_def, SmoothMultivector.coe_add, SmoothMultivector.coe_add,
    SmoothMultivector.wedgeVectorFields_apply, SmoothMultivector.wedgeVectorFields_apply,
    SmoothMultivector.wedgeVectorFields_apply, heq Γ X₁, heq Γ X₃, heq X₁ X₂]

/-- **Theorem 3.2 non-decomposability** (`main.tex:582`): if `(Γ ∧ X₁ ∧ X₂ ∧ X₃)(x₀) ≠ 0` at some
point `x₀ : M`, then `theorem32Bivector Γ X₁ X₂ X₃` is non-decomposable. -/
theorem not_isDecomposable_theorem32Bivector
    {Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hlin : ∃ x₀ : M, (SmoothMultivector.wedgeVectorFields ![Γ, X₁, X₂, X₃]) x₀ ≠ 0) :
    ¬ (theorem32Bivector Γ X₁ X₂ X₃).IsDecomposable := by
  obtain ⟨x₀, hx₀⟩ := hlin; intro hdec
  have hpt : (theorem32Bivector Γ X₁ X₂ X₃).IsPointwiseDecomposableAt x₀ :=
    hdec.isPointwiseDecomposableAt x₀
  let v : Fin 4 → TangentSpace I x₀ := ![Γ x₀, X₁ x₀, X₂ x₀, X₃ x₀]
  have hv : LinearIndependent ℝ v := (exteriorPower.ιMulti_ne_zero_iff v).mp
    (by
      rw [show v = fun j : Fin 4 ↦ (![Γ, X₁, X₂, X₃] : Fin 4 → _) j x₀ by
        ext j; fin_cases j <;> rfl, ← SmoothMultivector.wedgeVectorFields_apply]
      exact hx₀)
  have hmem :
      exteriorPower.ιMulti ℝ 2 ![v 0, v 1] + exteriorPower.ιMulti ℝ 2 ![v 0, v 3] +
          exteriorPower.ιMulti ℝ 2 ![v 1, v 2] ∈ Set.range (exteriorPower.ιMulti ℝ 2) := by
    have h01 : (![v 0, v 1] : Fin 2 → TangentSpace I x₀) = ![Γ x₀, X₁ x₀] := by
      ext j; fin_cases j <;> rfl
    have h03 : (![v 0, v 3] : Fin 2 → TangentSpace I x₀) = ![Γ x₀, X₃ x₀] := by
      ext j; fin_cases j <;> rfl
    have h12 : (![v 1, v 2] : Fin 2 → TangentSpace I x₀) = ![X₁ x₀, X₂ x₀] := by
      ext j; fin_cases j <;> rfl
    rw [h01, h03, h12, ← theorem32Bivector_apply]; exact hpt
  exact exteriorPower.bivector_three_term_not_mem_range_ιMulti hv hmem

/-- **Theorem 3.2 bracket evaluation** (`main.tex:626`): if `h` is a constant of motion of `Γ`,
`X₁`, and `X₂`, then `{f, h}_{𝒩} = X₃(h) Γ(f)` for every smooth function `f`. -/
theorem bracket_theorem32Bivector_pair
    {Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {h : C^∞⟮I, M; ℝ⟯}
    (hΓ : SmoothMultivector.IsConstantOfMotion Γ h)
    (hX₁ : SmoothMultivector.IsConstantOfMotion X₁ h)
    (hX₂ : SmoothMultivector.IsConstantOfMotion X₂ h) (f : C^∞⟮I, M; ℝ⟯) :
    (theorem32Bivector Γ X₁ X₂ X₃).bracket ![f, h] =
      vectorFieldDerivation X₃ h * vectorFieldDerivation Γ f := by
  have hpair (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (SmoothMultivector.wedgeVectorFields ![U, V]).bracket ![f, h] =
        vectorFieldDerivation U f * vectorFieldDerivation V h -
          vectorFieldDerivation V f * vectorFieldDerivation U h := by
    ext x; rw [SmoothMultivector.bracket_wedgeVectorFields_apply, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply]
  rw [theorem32Bivector_def, SmoothMultivector.bracket_add, SmoothMultivector.bracket_add,
    hpair Γ X₁, hpair Γ X₃, hpair X₁ X₂]
  change (vectorFieldDerivation Γ f * vectorFieldDerivation X₁ h -
      vectorFieldDerivation X₁ f * vectorFieldDerivation Γ h) +
    (vectorFieldDerivation Γ f * vectorFieldDerivation X₃ h -
      vectorFieldDerivation X₃ f * vectorFieldDerivation Γ h) +
    (vectorFieldDerivation X₁ f * vectorFieldDerivation X₂ h -
      vectorFieldDerivation X₂ f * vectorFieldDerivation X₁ h) = _
  rw [show vectorFieldDerivation Γ h = 0 from hΓ, show vectorFieldDerivation X₁ h = 0 from hX₁,
    show vectorFieldDerivation X₂ h = 0 from hX₂]
  ring

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

private lemma mlieBracket_symm_eq_zero {U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (h : VectorField.mlieBracket I U V = 0) : VectorField.mlieBracket I V U = 0 := by
  let Z0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := 0
  have hUV : VectorField.mlieBracket I U V = ⇑Z0 := h
  suffices VectorField.mlieBracket I V U = ⇑Z0 from this
  rw [mlieBracket_eq_iff_forall_derivation] at hUV ⊢; intro f; have hf := hUV f
  simp only [Z0, map_zero, zero_apply, sub_eq_zero] at hf ⊢; exact hf.symm

private lemma mlieBracket_theorem32_family {Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓX : ∀ i : Fin 3, VectorField.mlieBracket I (![X₁, X₂, X₃] i) Γ = 0)
    (hXX : ∀ i j : Fin 3, VectorField.mlieBracket I (![X₁, X₂, X₃] i) (![X₁, X₂, X₃] j) = 0)
    (a b : Fin 4) : VectorField.mlieBracket I (![Γ, X₁, X₂, X₃] a) (![Γ, X₁, X₂, X₃] b) = 0 := by
  have hs (k : Fin 3) : (![Γ, X₁, X₂, X₃] : Fin 4 → _) k.succ = (![X₁, X₂, X₃] : Fin 3 → _) k := by
    fin_cases k <;> rfl
  cases a using Fin.cases with
  | zero => cases b using Fin.cases with
    | zero => exact VectorField.mlieBracket_self
    | succ j => rw [Matrix.cons_val_zero, hs j]; exact mlieBracket_symm_eq_zero (hΓX j)
  | succ i => cases b using Fin.cases with
    | zero => rw [hs i, Matrix.cons_val_zero]; exact hΓX i
    | succ j => rw [hs i, hs j]; exact hXX i j

/-- **Theorem 3.2 Schouten self-bracket vanishing** (`main.tex:592-624`): if `X₁, X₂, X₃` commute
with `Γ` and pairwise commute, then `[𝒩, 𝒩]_S = 0` for `𝒩 = theorem32Bivector Γ X₁ X₂ X₃`. -/
theorem schoutenBracket_theorem32Bivector_self
    {Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓX : ∀ i : Fin 3, VectorField.mlieBracket I (![X₁, X₂, X₃] i) Γ = 0)
    (hXX : ∀ i j : Fin 3, VectorField.mlieBracket I (![X₁, X₂, X₃] i) (![X₁, X₂, X₃] j) = 0) :
    (theorem32Bivector Γ X₁ X₂ X₃).schoutenBracket (theorem32Bivector Γ X₁ X₂ X₃) = 0 := by
  have hall := mlieBracket_theorem32_family hΓX hXX
  have hpair (u v : Fin 2 → Fin 4) :
      ((SmoothMultivector.wedgeVectorFields (fun k ↦ (![Γ, X₁, X₂, X₃] : Fin 4 → _) (u k)))
        |>.schoutenBracket
          (SmoothMultivector.wedgeVectorFields (fun l ↦ (![Γ, X₁, X₂, X₃] : Fin 4 → _) (v l)))) =
      0 :=
    SmoothMultivector.schoutenBracket_wedgeVectorFields_eq_zero _ _ fun k l ↦ hall (u k) (v l)
  have hA : (![Γ, X₁] : Fin 2 → _) = fun k ↦ (![Γ, X₁, X₂, X₃] : Fin 4 → _) (![0, 1] k) := by
    ext k; fin_cases k <;> rfl
  have hB : (![Γ, X₃] : Fin 2 → _) = fun k ↦ (![Γ, X₁, X₂, X₃] : Fin 4 → _) (![0, 3] k) := by
    ext k; fin_cases k <;> rfl
  have hC : (![X₁, X₂] : Fin 2 → _) = fun k ↦ (![Γ, X₁, X₂, X₃] : Fin 4 → _) (![1, 2] k) := by
    ext k; fin_cases k <;> rfl
  rw [theorem32Bivector_def, hA, hB, hC]
  simp only [SmoothMultivector.schoutenBracket_add_left,
    SmoothMultivector.schoutenBracket_add_right, hpair, add_zero]

/-- **Theorem 3.2 generalized `2`-Poisson property** (`main.tex:625`):
`theorem32Bivector Γ X₁ X₂ X₃` defines a generalized `2`-Poisson structure whenever `X₁, X₂, X₃`
commute with `Γ` and pairwise commute. -/
theorem isGeneralizedPoisson_theorem32Bivector
    {Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓX : ∀ i : Fin 3, VectorField.mlieBracket I (![X₁, X₂, X₃] i) Γ = 0)
    (hXX : ∀ i j : Fin 3, VectorField.mlieBracket I (![X₁, X₂, X₃] i) (![X₁, X₂, X₃] j) = 0) :
    (theorem32Bivector Γ X₁ X₂ X₃).IsGeneralizedPoisson :=
  (SmoothMultivector.isGeneralizedPoisson_iff_schoutenBracket_eq_zero (by decide : Odd 1) _).mpr
    (schoutenBracket_theorem32Bivector_self hΓX hXX)

/-- In degree `m = 2`, `theorem32Bivector Γ X₁ X₂ X₃` also satisfies the binary Nambu–Poisson
Fundamental Identity whenever `X₁, X₂, X₃` commute with `Γ` and pairwise commute. -/
theorem isNambuPoisson_theorem32Bivector
    {Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓX : ∀ i : Fin 3, VectorField.mlieBracket I (![X₁, X₂, X₃] i) Γ = 0)
    (hXX : ∀ i j : Fin 3, VectorField.mlieBracket I (![X₁, X₂, X₃] i) (![X₁, X₂, X₃] j) = 0) :
    (theorem32Bivector Γ X₁ X₂ X₃).IsNambuPoisson :=
  (SmoothMultivector.isNambuPoisson_two_iff_isGeneralizedPoisson _).mpr
    (isGeneralizedPoisson_theorem32Bivector hΓX hXX)

/-- **Theorem 3.2 Hamiltonian vector field identity** (`main.tex:626`): if `h` is a constant of
motion of `Γ`, `X₁`, and `X₂`, then `(-X₃(h)) • Γ = X_h` with respect to
`theorem32Bivector Γ X₁ X₂ X₃`. -/
theorem hamiltonianVectorFieldOf_theorem32Bivector
    {Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {h : C^∞⟮I, M; ℝ⟯}
    (hΓ : SmoothMultivector.IsConstantOfMotion Γ h)
    (hX₁ : SmoothMultivector.IsConstantOfMotion X₁ h)
    (hX₂ : SmoothMultivector.IsConstantOfMotion X₂ h) :
    (-vectorFieldDerivation X₃ h) • Γ =
      (theorem32Bivector Γ X₁ X₂ X₃).hamiltonianVectorFieldOf ![h] := by
  apply (derivationEquivSmoothVectorField (I := I) (E := E) (M := M)).symm.injective
  rw [ContMDiffSection.derivationEquivSmoothVectorField_symm_apply,
    ContMDiffSection.derivationEquivSmoothVectorField_symm_apply]
  ext f x
  have hsnoc : Fin.snoc ![h] f = ![f, h] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> rfl
  rw [SmoothMultivector.vectorFieldDerivation_hamiltonianVectorFieldOf, hsnoc,
    SmoothMultivector.bracket_comp_perm, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    bracket_theorem32Bivector_pair hΓ hX₁ hX₂ f]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
    ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffSection.smul_apply,
    map_smul, smul_eq_mul, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.neg_apply, Pi.mul_apply,
    neg_mul]

/-- **Theorem 3.2 quasi-generalized Hamiltonian property** (`main.tex:582`, `626-627`): if `h` is a
constant of motion of `Γ`, `X₁`, and `X₂` and `X₃(h)` is nonvanishing on an open dense subset of
the nonempty manifold `M`, then `Γ` is quasi-generalized Hamiltonian with respect to
`theorem32Bivector Γ X₁ X₂ X₃`. -/
theorem isQuasiGeneralizedHamiltonian_theorem32Bivector [Nonempty M]
    {Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {h : C^∞⟮I, M; ℝ⟯}
    (hΓ : SmoothMultivector.IsConstantOfMotion Γ h)
    (hX₁ : SmoothMultivector.IsConstantOfMotion X₁ h)
    (hX₂ : SmoothMultivector.IsConstantOfMotion X₂ h)
    (hdense : Dense {x : M | vectorFieldDerivation X₃ h x ≠ 0}) :
    (theorem32Bivector Γ X₁ X₂ X₃).IsQuasiGeneralizedHamiltonian Γ := by
  have hdense' : Dense {x : M | (-vectorFieldDerivation X₃ h) x ≠ 0} := by
    simpa only [ContMDiffMap.coe_neg, Pi.neg_apply, neg_ne_zero] using hdense
  have hne : -vectorFieldDerivation X₃ h ≠ 0 := by
    intro h0
    obtain ⟨x₀, hx₀⟩ := hdense'.nonempty
    have hx := DFunLike.congr_fun h0 x₀
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply] at hx
    exact hx₀ hx
  refine ⟨-vectorFieldDerivation X₃ h, ![h], hne, hdense', fun i ↦ ?_,
    hamiltonianVectorFieldOf_theorem32Bivector hΓ hX₁ hX₂⟩
  fin_cases i; exact hΓ

/-- **Theorem 3.2 conservation of the multiplier** (`main.tex:628`): if `[X₃, Γ] = 0` and `h` is a
constant of motion of `Γ`, then `X₃(h)` (and hence `-X₃(h)`) is a constant of motion of `Γ`. -/
theorem isConstantOfMotion_multiplier_theorem32Bivector
    {Γ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX₃Γ : VectorField.mlieBracket I X₃ Γ = 0)
    {h : C^∞⟮I, M; ℝ⟯} (hΓ : SmoothMultivector.IsConstantOfMotion Γ h) :
    SmoothMultivector.IsConstantOfMotion Γ (vectorFieldDerivation X₃ h) := by
  let Z0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := 0
  have hcomm := (mlieBracket_eq_iff_forall_derivation X₃ Γ Z0).mp hX₃Γ h
  simp only [Z0, map_zero, zero_apply] at hcomm
  change vectorFieldDerivation Γ (vectorFieldDerivation X₃ h) = 0
  rw [show vectorFieldDerivation Γ h = 0 from hΓ, map_zero, zero_sub, neg_eq_zero] at hcomm
  exact hcomm

/-- **Theorem 3.2 (`main.tex:566-629`)**: given a dynamical vector field `Γ` and three
commuting symmetry vector fields `X₁, X₂, X₃` with `Γ ∧ X₁ ∧ X₂ ∧ X₃ ≢ 0` and a first integral `h`
satisfying `Γ(h) = X₁(h) = X₂(h) = 0` with `X₃(h)` nonvanishing on an open dense subset of `M`,
the bivector `𝒩 = Γ ∧ X₁ + Γ ∧ X₃ + X₁ ∧ X₂` is a non-decomposable generalized `2`-Poisson tensor
under which `Γ` is quasi-generalized Hamiltonian with multiplier `-X₃(h)` conserved along `Γ`. -/
theorem theorem32
    {Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hlin : ∃ x₀ : M, (SmoothMultivector.wedgeVectorFields ![Γ, X₁, X₂, X₃]) x₀ ≠ 0)
    (hΓX : ∀ i : Fin 3, VectorField.mlieBracket I (![X₁, X₂, X₃] i) Γ = 0)
    (hXX : ∀ i j : Fin 3, VectorField.mlieBracket I (![X₁, X₂, X₃] i) (![X₁, X₂, X₃] j) = 0)
    {h : C^∞⟮I, M; ℝ⟯}
    (hΓ : SmoothMultivector.IsConstantOfMotion Γ h)
    (hX₁ : SmoothMultivector.IsConstantOfMotion X₁ h)
    (hX₂ : SmoothMultivector.IsConstantOfMotion X₂ h)
    (hdense : Dense {x : M | vectorFieldDerivation X₃ h x ≠ 0}) :
    (theorem32Bivector Γ X₁ X₂ X₃).IsGeneralizedPoisson ∧
      ¬ (theorem32Bivector Γ X₁ X₂ X₃).IsDecomposable ∧
      (theorem32Bivector Γ X₁ X₂ X₃).IsQuasiGeneralizedHamiltonian Γ ∧
      (-vectorFieldDerivation X₃ h) • Γ =
        (theorem32Bivector Γ X₁ X₂ X₃).hamiltonianVectorFieldOf ![h] ∧
      SmoothMultivector.IsConstantOfMotion Γ (-vectorFieldDerivation X₃ h) := by
  have : Nonempty M := ⟨hlin.choose⟩
  refine ⟨isGeneralizedPoisson_theorem32Bivector hΓX hXX, not_isDecomposable_theorem32Bivector hlin,
    isQuasiGeneralizedHamiltonian_theorem32Bivector hΓ hX₁ hX₂ hdense,
    hamiltonianVectorFieldOf_theorem32Bivector hΓ hX₁ hX₂, ?_⟩
  change vectorFieldDerivation Γ (-vectorFieldDerivation X₃ h) = 0
  rw [map_neg, neg_eq_zero]; exact isConstantOfMotion_multiplier_theorem32Bivector (hΓX 2) hΓ

/-- If `h` additionally satisfies `X₃(h) = 0` (as printed at `main.tex:575`), then the Hamiltonian
vector field of `h` with respect to `theorem32Bivector Γ X₁ X₂ X₃` vanishes identically. -/
theorem hamiltonianVectorFieldOf_theorem32Bivector_eq_zero_of_isConstantOfMotion
    {Γ X₁ X₂ X₃ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {h : C^∞⟮I, M; ℝ⟯}
    (hΓ : SmoothMultivector.IsConstantOfMotion Γ h)
    (hX₁ : SmoothMultivector.IsConstantOfMotion X₁ h)
    (hX₂ : SmoothMultivector.IsConstantOfMotion X₂ h)
    (hX₃ : SmoothMultivector.IsConstantOfMotion X₃ h) :
    (theorem32Bivector Γ X₁ X₂ X₃).hamiltonianVectorFieldOf ![h] = 0 := by
  rw [← hamiltonianVectorFieldOf_theorem32Bivector hΓ hX₁ hX₂,
    show vectorFieldDerivation X₃ h = 0 from hX₃, neg_zero, zero_smul]

end Theorem32

section Theorem32Witnesses

/-- **Theorem 3.2 zero-multiplier witness (`main.tex:575`)**: on `ℝ⁵` with
`Γ = ∂/∂x₁`, `X₁ = ∂/∂x₂`, `X₂ = ∂/∂x₃`, `X₃ = ∂/∂x₄`, and the nonconstant first integral
`h = x₅` (`∂h/∂x₅ = 1`), all hypotheses printed at `main.tex:569-576` hold—including
`Γ ∧ X₁ ∧ X₂ ∧ X₃ ≠ 0`, `[X_i, Γ] = [X_i, X_j] = 0`, and `Γ(h) = X₁(h) = X₂(h) = X₃(h) = 0`—yet
the Hamiltonian vector field `X_h = 𝒩(·, dh)` vanishes identically and every smooth multiplier `g`
satisfying `g • Γ = X_h` must be identically zero. -/
theorem theorem32_zero_X3_counterexample :
    let Γ := coordVec 5 0
    let X₁ := coordVec 5 1
    let X₂ := coordVec 5 2
    let X₃ := coordVec 5 3
    let h := coordFun 5 4
    (SmoothMultivector.wedgeVectorFields ![Γ, X₁, X₂, X₃]) 0 ≠ 0 ∧
      (∀ i : Fin 3, VectorField.mlieBracket 𝓘(ℝ, Fin 5 → ℝ) (![X₁, X₂, X₃] i) Γ = 0) ∧
      (∀ i j : Fin 3,
        VectorField.mlieBracket 𝓘(ℝ, Fin 5 → ℝ) (![X₁, X₂, X₃] i) (![X₁, X₂, X₃] j) = 0) ∧
      vectorFieldDerivation (coordVec 5 4) h = 1 ∧
      SmoothMultivector.IsConstantOfMotion Γ h ∧
      SmoothMultivector.IsConstantOfMotion X₁ h ∧
      SmoothMultivector.IsConstantOfMotion X₂ h ∧
      SmoothMultivector.IsConstantOfMotion X₃ h ∧
      (theorem32Bivector Γ X₁ X₂ X₃).hamiltonianVectorFieldOf ![h] = 0 ∧
      ∀ g : C^∞⟮𝓘(ℝ, Fin 5 → ℝ), Fin 5 → ℝ; ℝ⟯,
        g • Γ = (theorem32Bivector Γ X₁ X₂ X₃).hamiltonianVectorFieldOf ![h] → g = 0 := by
  dsimp only
  have hwedge : (SmoothMultivector.wedgeVectorFields
      ![coordVec 5 0, coordVec 5 1, coordVec 5 2, coordVec 5 3]) 0 ≠ 0 := by
    have hfun : (![coordVec 5 0, coordVec 5 1, coordVec 5 2, coordVec 5 3] : Fin 4 → _) =
        fun i : Fin 4 ↦ coordVec 5 i.castSucc := by
      ext i; fin_cases i <;> rfl
    rw [hfun]
    exact wedgeVectorFields_coordVec_comp_ne_zero (Fin.castSucc_injective 4) 0
  have hΓX : ∀ i : Fin 3, VectorField.mlieBracket 𝓘(ℝ, Fin 5 → ℝ)
      (![coordVec 5 1, coordVec 5 2, coordVec 5 3] i) (coordVec 5 0) = 0 := fun i ↦ by
    fin_cases i <;> exact mlieBracket_coordVec 5 _ 0
  have hXX : ∀ i j : Fin 3, VectorField.mlieBracket 𝓘(ℝ, Fin 5 → ℝ)
      (![coordVec 5 1, coordVec 5 2, coordVec 5 3] i)
      (![coordVec 5 1, coordVec 5 2, coordVec 5 3] j) = 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> exact mlieBracket_coordVec 5 _ _
  have hdh : vectorFieldDerivation (coordVec 5 4) (coordFun 5 4) = 1 := by
    rw [vectorFieldDerivation_coordVec_coordFun]; simp
  have hΓ : SmoothMultivector.IsConstantOfMotion (coordVec 5 0) (coordFun 5 4) := by
    change vectorFieldDerivation (coordVec 5 0) (coordFun 5 4) = 0
    rw [vectorFieldDerivation_coordVec_coordFun]; simp
  have hX₁ : SmoothMultivector.IsConstantOfMotion (coordVec 5 1) (coordFun 5 4) := by
    change vectorFieldDerivation (coordVec 5 1) (coordFun 5 4) = 0
    rw [vectorFieldDerivation_coordVec_coordFun]; simp
  have hX₂ : SmoothMultivector.IsConstantOfMotion (coordVec 5 2) (coordFun 5 4) := by
    change vectorFieldDerivation (coordVec 5 2) (coordFun 5 4) = 0
    rw [vectorFieldDerivation_coordVec_coordFun]; simp
  have hX₃ : SmoothMultivector.IsConstantOfMotion (coordVec 5 3) (coordFun 5 4) := by
    change vectorFieldDerivation (coordVec 5 3) (coordFun 5 4) = 0
    rw [vectorFieldDerivation_coordVec_coordFun]; simp
  have hham : (theorem32Bivector (coordVec 5 0) (coordVec 5 1) (coordVec 5 2)
      (coordVec 5 3)).hamiltonianVectorFieldOf ![coordFun 5 4] = 0 :=
    hamiltonianVectorFieldOf_theorem32Bivector_eq_zero_of_isConstantOfMotion hΓ hX₁ hX₂ hX₃
  refine ⟨hwedge, hΓX, hXX, hdh, hΓ, hX₁, hX₂, hX₃, hham, fun g hg ↦ ?_⟩
  have h0 : g • coordVec 5 0 = 0 := hg.trans hham
  have h1 := congrArg (fun V ↦ vectorFieldDerivation V (coordFun 5 0)) h0
  ext x
  have hx := DFunLike.congr_fun h1 x
  simp only [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffSection.smul_apply,
    map_smul, smul_eq_mul, map_zero] at hx
  rw [← ContMDiffSection.vectorFieldDerivation_apply_apply,
    vectorFieldDerivation_coordVec_coordFun] at hx
  simpa using hx

/-- Unconditional joint-hypothesis non-vacuity witness instantiating `theorem32` on `ℝ⁴`. -/
private theorem theorem32_nonvacuity_witness :
    let Γ := coordVec 4 0
    let X₁ := coordVec 4 1
    let X₂ := coordVec 4 2
    let X₃ := coordVec 4 3
    let h := coordFun 4 3
    (theorem32Bivector Γ X₁ X₂ X₃).IsGeneralizedPoisson ∧
      ¬ (theorem32Bivector Γ X₁ X₂ X₃).IsDecomposable ∧
      (theorem32Bivector Γ X₁ X₂ X₃).IsQuasiGeneralizedHamiltonian Γ ∧
      (-vectorFieldDerivation X₃ h) • Γ =
        (theorem32Bivector Γ X₁ X₂ X₃).hamiltonianVectorFieldOf ![h] ∧
      SmoothMultivector.IsConstantOfMotion Γ (-vectorFieldDerivation X₃ h) := by
  dsimp only
  refine theorem32 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨0, ?_⟩
    have hfun : (![coordVec 4 0, coordVec 4 1, coordVec 4 2, coordVec 4 3] : Fin 4 → _) =
        coordVec 4 := by
      ext i; fin_cases i <;> rfl
    rw [hfun]
    exact wedgeVectorFields_coordVec_ne_zero 4 0
  · intro i; fin_cases i <;> exact mlieBracket_coordVec 4 _ 0
  · intro i j; fin_cases i <;> fin_cases j <;> exact mlieBracket_coordVec 4 _ _
  · change vectorFieldDerivation (coordVec 4 0) (coordFun 4 3) = 0
    rw [vectorFieldDerivation_coordVec_coordFun]; simp
  · change vectorFieldDerivation (coordVec 4 1) (coordFun 4 3) = 0
    rw [vectorFieldDerivation_coordVec_coordFun]; simp
  · change vectorFieldDerivation (coordVec 4 2) (coordFun 4 3) = 0
    rw [vectorFieldDerivation_coordVec_coordFun]; simp
  · rw [vectorFieldDerivation_coordVec_coordFun]
    simpa only [↓reduceIte, ContMDiffMap.coe_one, Pi.one_apply, ne_eq, one_ne_zero,
      not_false_eq_true, Set.ofPred_true] using dense_univ

end Theorem32Witnesses
end
end Papers.arxiv_2510_08307

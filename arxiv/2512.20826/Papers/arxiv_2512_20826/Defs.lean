module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Algorithms for
   Nonlinear Estimation with Convex Models", arXiv:2512.20826 (v1),
   https://arxiv.org/abs/2512.20826.
   Original paper copyright (c) 2025 Simon Foucart (retained under CC BY 4.0), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the legalcode). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Core Definitions for Optimal Nonlinear Estimation (`arxiv-2512.20826`)

Core definitions and definitional/simp characterizations for worst-case and intrinsic estimation
errors (`Papers.«arxiv-2512.20826».worstCaseError`, `Papers.«arxiv-2512.20826».intrinsicError`,
`Papers.«arxiv-2512.20826».IsConsistent`), support functions and affine/linear functional forms
(`Papers.«arxiv-2512.20826».supportFun`, `Papers.«arxiv-2512.20826».supAffineFun`,
`Papers.«arxiv-2512.20826».IsSupLinear`), and inaccurate observations on `ℓ_p^m` balls
(`Papers.«arxiv-2512.20826».inexactObs`, `Papers.«arxiv-2512.20826».lpUnitBall`,
`Papers.«arxiv-2512.20826».lpBall`).
-/

public section

namespace Papers.arxiv_2512_20826

open Filter Set Topology
open scoped BigOperators ENNReal NNReal

section SectionOne

variable {F α X : Type*} [PseudoMetricSpace X]

/-- Worst-case estimation error `e(Δ) = sup_{f ∈ K} dist (Γ f) (Δ (Λ f))`. -/
noncomputable def worstCaseError (K : Set F) (Λ : F → α) (Γ : F → X) (Δ : α → X) : ℝ :=
  sSup ((fun f ↦ dist (Γ f) (Δ (Λ f))) '' K)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».worstCaseError`. -/
theorem worstCaseError_def (K : Set F) (Λ : F → α) (Γ : F → X) (Δ : α → X) :
    worstCaseError K Λ Γ Δ = sSup ((fun f ↦ dist (Γ f) (Δ (Λ f))) '' K) := by rfl

/-- Fiber-identical pairs `{(f', f'') ∈ K × K | Λ f' = Λ f''}` for the intrinsic error. -/
def sameObsPairs (K : Set F) (Λ : F → α) : Set (F × F) := {p ∈ K ×ˢ K | Λ p.1 = Λ p.2}

/-- Definitional expansion of `Papers.«arxiv-2512.20826».sameObsPairs`. -/
theorem sameObsPairs_def (K : Set F) (Λ : F → α) :
    sameObsPairs K Λ = {p ∈ K ×ˢ K | Λ p.1 = Λ p.2} := by rfl

/-- Membership characterization for `Papers.«arxiv-2512.20826».sameObsPairs`. -/
@[simp, grind =]
theorem mem_sameObsPairs_iff {K : Set F} {Λ : F → α} {p : F × F} :
    p ∈ sameObsPairs K Λ ↔ p.1 ∈ K ∧ p.2 ∈ K ∧ Λ p.1 = Λ p.2 := by
  rw [sameObsPairs_def]; simp [and_assoc]

/-- Intrinsic optimal-recovery lower bound
`e_♭ = sup { dist (Γ f') (Γ f'') / 2 | f', f'' ∈ K, Λ f' = Λ f'' }`. -/
noncomputable def intrinsicError (K : Set F) (Λ : F → α) (Γ : F → X) : ℝ :=
  sSup ((fun p : F × F ↦ dist (Γ p.1) (Γ p.2) / 2) '' sameObsPairs K Λ)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».intrinsicError`. -/
theorem intrinsicError_def (K : Set F) (Λ : F → α) (Γ : F → X) :
    intrinsicError K Λ Γ =
      sSup ((fun p : F × F ↦ dist (Γ p.1) (Γ p.2) / 2) '' sameObsPairs K Λ) := by rfl

/-- Data- and model-consistent recovery map predicate on `(K, Λ)`. -/
def IsConsistent (K : Set F) (Λ : F → α) (Δcons : α → F) : Prop :=
  ∀ y ∈ Λ '' K, Λ (Δcons y) = y ∧ Δcons y ∈ K

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsConsistent`. -/
theorem isConsistent_def (K : Set F) (Λ : F → α) (Δcons : α → F) :
    IsConsistent K Λ Δcons ↔ ∀ y ∈ Λ '' K, Λ (Δcons y) = y ∧ Δcons y ∈ K := Iff.rfl

/-- Characterization of `IsConsistent` directly in terms of elements `f ∈ K`. -/
@[simp, grind =]
theorem isConsistent_iff {K : Set F} {Λ : F → α} {Δcons : α → F} :
    IsConsistent K Λ Δcons ↔ ∀ f ∈ K, Λ (Δcons (Λ f)) = Λ f ∧ Δcons (Λ f) ∈ K := by
  rw [isConsistent_def]; simp

/-- Extended-real worst-case estimation error `⨆ f ∈ K, (dist (Γ f) (Δ (Λ f)) : EReal)`. -/
noncomputable def eWorstCaseError (K : Set F) (Λ : F → α) (Γ : F → X) (Δ : α → X) : EReal :=
  ⨆ f ∈ K, (dist (Γ f) (Δ (Λ f)) : EReal)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».eWorstCaseError`. -/
theorem eWorstCaseError_def (K : Set F) (Λ : F → α) (Γ : F → X) (Δ : α → X) :
    eWorstCaseError K Λ Γ Δ = ⨆ f ∈ K, (dist (Γ f) (Δ (Λ f)) : EReal) := by rfl

/-- Extended-real intrinsic error
`⨆ p ∈ sameObsPairs K Λ, ((dist (Γ p.1) (Γ p.2) / 2 : ℝ) : EReal)`. -/
noncomputable def eIntrinsicError (K : Set F) (Λ : F → α) (Γ : F → X) : EReal :=
  ⨆ p ∈ sameObsPairs K Λ, ((dist (Γ p.1) (Γ p.2) / 2 : ℝ) : EReal)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».eIntrinsicError`. -/
theorem eIntrinsicError_def (K : Set F) (Λ : F → α) (Γ : F → X) :
    eIntrinsicError K Λ Γ =
      ⨆ p ∈ sameObsPairs K Λ, ((dist (Γ p.1) (Γ p.2) / 2 : ℝ) : EReal) := by rfl

end SectionOne

section SupportAndForms

variable {F : Type*} {m : ℕ} {ι A B : Type*}

/-- Real-valued support function `\tn{η}_K = sup_{f ∈ K} η(f)` of a set `K : Set F`. -/
noncomputable def supportFun (K : Set F) (η : F → ℝ) : ℝ := sSup (η '' K)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».supportFun`. -/
theorem supportFun_def (K : Set F) (η : F → ℝ) : supportFun K η = sSup (η '' K) := by rfl

/-- Extended-real support function `⨆ f ∈ K, (η f : EReal)`. -/
noncomputable def esupportFun (K : Set F) (η : F → ℝ) : EReal := ⨆ f ∈ K, (η f : EReal)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».esupportFun`. -/
theorem esupportFun_def (K : Set F) (η : F → ℝ) :
    esupportFun K η = ⨆ f ∈ K, (η f : EReal) := by rfl

/-- Upper-bound equivalence for `esupportFun` at a real threshold `κ`. -/
@[simp, grind =]
theorem esupportFun_le_coe_iff {K : Set F} {η : F → ℝ} {κ : ℝ} :
    esupportFun K η ≤ (κ : EReal) ↔ ∀ f ∈ K, η f ≤ κ := by
  simp [esupportFun_def, EReal.coe_le_coe_iff]

/-- Generic sup-affine functional `δ(y) = sup_{i : ι} (c₀ i + ∑ k, c i k * y k)` on `ℝ^m`. -/
noncomputable def supAffineFun (c₀ : ι → ℝ) (c : ι → Fin m → ℝ) (y : Fin m → ℝ) : ℝ :=
  ⨆ i : ι, (c₀ i + ∑ k : Fin m, c i k * y k)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».supAffineFun`. -/
theorem supAffineFun_def (c₀ : ι → ℝ) (c : ι → Fin m → ℝ) (y : Fin m → ℝ) :
    supAffineFun c₀ c y = ⨆ i : ι, (c₀ i + ∑ k : Fin m, c i k * y k) := by rfl

/-- Generic inf-affine functional `δ(y) = inf_{i : ι} (c₀ i + ∑ k, c i k * y k)` on `ℝ^m`. -/
noncomputable def infAffineFun (c₀ : ι → ℝ) (c : ι → Fin m → ℝ) (y : Fin m → ℝ) : ℝ :=
  ⨅ i : ι, (c₀ i + ∑ k : Fin m, c i k * y k)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».infAffineFun`. -/
theorem infAffineFun_def (c₀ : ι → ℝ) (c : ι → Fin m → ℝ) (y : Fin m → ℝ) :
    infAffineFun c₀ c y = ⨅ i : ι, (c₀ i + ∑ k : Fin m, c i k * y k) := by rfl

/-- Generic mixed sup-inf-affine functional on `ℝ^m`. -/
noncomputable def supInfAffineFun (c₀ : A → B → ℝ) (c : A → B → Fin m → ℝ) (y : Fin m → ℝ) : ℝ :=
  ⨆ a : A, ⨅ b : B, (c₀ a b + ∑ k : Fin m, c a b k * y k)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».supInfAffineFun`. -/
theorem supInfAffineFun_def (c₀ : A → B → ℝ) (c : A → B → Fin m → ℝ) (y : Fin m → ℝ) :
    supInfAffineFun c₀ c y = ⨆ a : A, ⨅ b : B, (c₀ a b + ∑ k : Fin m, c a b k * y k) := by rfl

section LinearForms
variable [AddCommGroup F] [Module ℝ F]

/-- Predicate asserting `γ(f) = sup_{i : ι} γ_i f` for a family of linear functionals `γ_i`. -/
def IsSupLinear (γ : F → ℝ) (γᵢ : ι → F →ₗ[ℝ] ℝ) : Prop := ∀ f : F, γ f = ⨆ i : ι, γᵢ i f

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsSupLinear`. -/
theorem isSupLinear_def (γ : F → ℝ) (γᵢ : ι → F →ₗ[ℝ] ℝ) :
    IsSupLinear γ γᵢ ↔ ∀ f : F, γ f = ⨆ i : ι, γᵢ i f := Iff.rfl

/-- Simp characterization of `Papers.«arxiv-2512.20826».IsSupLinear`. -/
@[simp, grind =]
theorem isSupLinear_iff {γ : F → ℝ} {γᵢ : ι → F →ₗ[ℝ] ℝ} :
    IsSupLinear γ γᵢ ↔ ∀ f : F, γ f = ⨆ i : ι, γᵢ i f := Iff.rfl

/-- Predicate asserting `γ(f) = inf_{i : ι} γ_i f` for a family of linear functionals `γ_i`. -/
def IsInfLinear (γ : F → ℝ) (γᵢ : ι → F →ₗ[ℝ] ℝ) : Prop := ∀ f : F, γ f = ⨅ i : ι, γᵢ i f

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsInfLinear`. -/
theorem isInfLinear_def (γ : F → ℝ) (γᵢ : ι → F →ₗ[ℝ] ℝ) :
    IsInfLinear γ γᵢ ↔ ∀ f : F, γ f = ⨅ i : ι, γᵢ i f := Iff.rfl

/-- Simp characterization of `Papers.«arxiv-2512.20826».IsInfLinear`. -/
@[simp, grind =]
theorem isInfLinear_iff {γ : F → ℝ} {γᵢ : ι → F →ₗ[ℝ] ℝ} :
    IsInfLinear γ γᵢ ↔ ∀ f : F, γ f = ⨅ i : ι, γᵢ i f := Iff.rfl

/-- Predicate asserting `γ(f) = sup_{a : A} inf_{i ∈ I_a} γ_i f` via subtype infima. -/
def IsSupInfLinear (γ : F → ℝ) (I_ : A → Set ι) (γᵢ : ι → F →ₗ[ℝ] ℝ) : Prop :=
  ∀ f : F, γ f = ⨆ a : A, ⨅ i : I_ a, γᵢ i.1 f

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsSupInfLinear`. -/
theorem isSupInfLinear_def (γ : F → ℝ) (I_ : A → Set ι) (γᵢ : ι → F →ₗ[ℝ] ℝ) :
    IsSupInfLinear γ I_ γᵢ ↔ ∀ f : F, γ f = ⨆ a : A, ⨅ i : I_ a, γᵢ i.1 f := Iff.rfl

/-- Simp characterization of `Papers.«arxiv-2512.20826».IsSupInfLinear`. -/
@[simp, grind =]
theorem isSupInfLinear_iff {γ : F → ℝ} {I_ : A → Set ι} {γᵢ : ι → F →ₗ[ℝ] ℝ} :
    IsSupInfLinear γ I_ γᵢ ↔ ∀ f : F, γ f = ⨆ a : A, ⨅ i : I_ a, γᵢ i.1 f := Iff.rfl

/-- Predicate asserting `γ(f) = inf_{b : B} sup_{j ∈ J_b} γ_j f` via subtype suprema. -/
def IsInfSupLinear (γ : F → ℝ) (J_ : B → Set ι) (γⱼ : ι → F →ₗ[ℝ] ℝ) : Prop :=
  ∀ f : F, γ f = ⨅ b : B, ⨆ j : J_ b, γⱼ j.1 f

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsInfSupLinear`. -/
theorem isInfSupLinear_def (γ : F → ℝ) (J_ : B → Set ι) (γⱼ : ι → F →ₗ[ℝ] ℝ) :
    IsInfSupLinear γ J_ γⱼ ↔ ∀ f : F, γ f = ⨅ b : B, ⨆ j : J_ b, γⱼ j.1 f := Iff.rfl

/-- Simp characterization of `Papers.«arxiv-2512.20826».IsInfSupLinear`. -/
@[simp, grind =]
theorem isInfSupLinear_iff {γ : F → ℝ} {J_ : B → Set ι} {γⱼ : ι → F →ₗ[ℝ] ℝ} :
    IsInfSupLinear γ J_ γⱼ ↔ ∀ f : F, γ f = ⨅ b : B, ⨆ j : J_ b, γⱼ j.1 f := Iff.rfl

end LinearForms

end SupportAndForms

section InaccurateObservations

/-- Compound linear observation map `\tilde{Λ}(f, e) = Λ f + e` on `F × ℝ^m`. -/
def inexactObs {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}
    (Λ : F →ₗ[ℝ] (Fin m → ℝ)) : (F × (Fin m → ℝ)) →ₗ[ℝ] (Fin m → ℝ) :=
  Λ.comp (LinearMap.fst ℝ F (Fin m → ℝ)) + LinearMap.snd ℝ F (Fin m → ℝ)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».inexactObs`. -/
theorem inexactObs_def {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}
    (Λ : F →ₗ[ℝ] (Fin m → ℝ)) :
    inexactObs Λ = Λ.comp (LinearMap.fst ℝ F (Fin m → ℝ)) + LinearMap.snd ℝ F (Fin m → ℝ) := by rfl

/-- Evaluation of `Papers.«arxiv-2512.20826».inexactObs` on a pair `(f, e)`. -/
@[simp, grind =]
theorem inexactObs_apply {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}
    (Λ : F →ₗ[ℝ] (Fin m → ℝ)) (p : F × (Fin m → ℝ)) : inexactObs Λ p = Λ p.1 + p.2 := by rfl

/-- Closed unit ball `B_p^m = { e : PiLp p (Fin m → ℝ) | ‖e‖ ≤ 1 }` in `ℓ_p^m`. -/
def lpUnitBall (m : ℕ) (p : ℝ≥0∞) : Set (Fin m → ℝ) := {e | ‖WithLp.toLp p e‖ ≤ 1}

/-- Definitional expansion of `Papers.«arxiv-2512.20826».lpUnitBall`. -/
theorem lpUnitBall_def (m : ℕ) (p : ℝ≥0∞) :
    lpUnitBall m p = {e | ‖WithLp.toLp p e‖ ≤ 1} := by rfl

/-- Membership characterization for `Papers.«arxiv-2512.20826».lpUnitBall`. -/
@[simp, grind =]
theorem mem_lpUnitBall_iff {m : ℕ} {p : ℝ≥0∞} {e : Fin m → ℝ} :
    e ∈ lpUnitBall m p ↔ ‖WithLp.toLp p e‖ ≤ 1 := Iff.rfl

/-- Closed `ℓ_p^m` ball of radius `ε`: `ε B_p^m = { e : PiLp p (Fin m → ℝ) | ‖e‖ ≤ ε }`. -/
def lpBall (m : ℕ) (p : ℝ≥0∞) (ε : ℝ) : Set (Fin m → ℝ) := {e | ‖WithLp.toLp p e‖ ≤ ε}

/-- Definitional expansion of `Papers.«arxiv-2512.20826».lpBall`. -/
theorem lpBall_def (m : ℕ) (p : ℝ≥0∞) (ε : ℝ) :
    lpBall m p ε = {e | ‖WithLp.toLp p e‖ ≤ ε} := by rfl

/-- Membership characterization for `Papers.«arxiv-2512.20826».lpBall`. -/
@[simp, grind =]
theorem mem_lpBall_iff {m : ℕ} {p : ℝ≥0∞} {ε : ℝ} {e : Fin m → ℝ} :
    e ∈ lpBall m p ε ↔ ‖WithLp.toLp p e‖ ≤ ε := Iff.rfl

/-- Specialization of `Papers.«arxiv-2512.20826».lpBall` at radius `ε = 1` to `lpUnitBall`. -/
@[simp]
theorem lpBall_one_eq_lpUnitBall (m : ℕ) (p : ℝ≥0∞) : lpBall m p 1 = lpUnitBall m p := by rfl

/-- Origin membership in `Papers.«arxiv-2512.20826».lpBall` for `0 ≤ ε`. -/
theorem zero_mem_lpBall {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε : ℝ} (hε : 0 ≤ ε) :
    (0 : Fin m → ℝ) ∈ lpBall m p ε := by
  simpa [mem_lpBall_iff] using hε

end InaccurateObservations

end Papers.arxiv_2512_20826

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Marangon, Antonio Ponno, Lorenzo
   Zanelli, "From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach",
   arXiv:2504.20576 (v2), https://arxiv.org/abs/2504.20576, DOI:
   https://doi.org/10.1088/1751-8121/ae31c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20576.VariationalCalculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Multilinear Integral Variational Differentiation Rules

This module proves formal adjoint rules for real-linear Schwartz field extractors on
`BirkhoffPhaseSpace E` together with explicit variational gradient formulas for quadratic, cubic,
quartic, and gradient-dot-product Schwartz integrals under standard Lean axioms. These rules drive
the explicit functional derivative and Poisson bracket calculations for the Klein--Gordon--Wave
perturbation theory (`arXiv:2504.20576v2`, Marangon, Ponno, and Zanelli).

## Main declarations

- `Papers.«arxiv-2504.20576».HasBirkhoffAdjoint`, `Papers.«arxiv-2504.20576».birkhoffPsiLM`,
  `Papers.«arxiv-2504.20576».birkhoffPsiConjLM`, `Papers.«arxiv-2504.20576».birkhoffPhiLM`,
  `Papers.«arxiv-2504.20576».birkhoffPPhiLM`
- `Papers.«arxiv-2504.20576».hasVarGradAt_integral_mul₂`,
  `Papers.«arxiv-2504.20576».hasVarGradAt_integral_mul₃`,
  `Papers.«arxiv-2504.20576».hasVarGradAt_integral_mul₄`,
  `Papers.«arxiv-2504.20576».hasVarGradAt_integral_gradDot`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`):
- Subsections 3.1--3.2 (`\label{sec:firstHamEq}`, `\label{sec:secondHamEq}`), Section 4
  (`\label{sec:normalFormComputation}`), and Appendix B (`\label{sec:app_LG1PoissonBrackets}`):
  functional differentiation of polynomial local field integrals and Laplacian integration by parts.

-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter
open scoped SchwartzMap LineDeriv Laplacian

section MultilinearCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section AdjointRules
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Formal variational adjoint rule for a real-linear Schwartz field extractor
`L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)`: for every weight `f : 𝓢(E, ℂ)`,
`∫ f * L δw = varGradPair (adj f) δw`. -/
def HasBirkhoffAdjoint (L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
    (adj : 𝓢(E, ℂ) → VarGrad E) : Prop :=
  ∀ (f : 𝓢(E, ℂ)) (δw : BirkhoffPhaseSpace E), ∫ x, f x * L δw x = varGradPair (adj f) δw

theorem hasBirkhoffAdjoint_def (L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
    (adj : 𝓢(E, ℂ) → VarGrad E) :
    HasBirkhoffAdjoint L adj ↔
      ∀ (f : 𝓢(E, ℂ)) (δw : BirkhoffPhaseSpace E),
        ∫ x, f x * L δw x = varGradPair (adj f) δw := by rfl

theorem HasBirkhoffAdjoint.add {L₁ L₂ : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)}
    {adj₁ adj₂ : 𝓢(E, ℂ) → VarGrad E} (h₁ : HasBirkhoffAdjoint L₁ adj₁)
    (h₂ : HasBirkhoffAdjoint L₂ adj₂) :
    HasBirkhoffAdjoint (L₁ + L₂) (fun f ↦ adj₁ f + adj₂ f) := fun f δw ↦ by
  simp only [LinearMap.add_apply, add_apply, mul_add, varGradPair_add_left]
  have hint := integral_add (μ := volume) (schwartzMul f (L₁ δw)).integrable
    (schwartzMul f (L₂ δw)).integrable
  simp only [schwartzMul_apply] at hint
  rw [hint, h₁ f δw, h₂ f δw]

theorem HasBirkhoffAdjoint.neg {L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)}
    {adj : 𝓢(E, ℂ) → VarGrad E} (h : HasBirkhoffAdjoint L adj) :
    HasBirkhoffAdjoint (-L) (fun f ↦ -adj f) := fun f δw ↦ by
  simp only [LinearMap.neg_apply, neg_apply, mul_neg, varGradPair_neg_left]
  rw [integral_neg, h f δw]

theorem HasBirkhoffAdjoint.sub {L₁ L₂ : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)}
    {adj₁ adj₂ : 𝓢(E, ℂ) → VarGrad E} (h₁ : HasBirkhoffAdjoint L₁ adj₁)
    (h₂ : HasBirkhoffAdjoint L₂ adj₂) :
    HasBirkhoffAdjoint (L₁ - L₂) (fun f ↦ adj₁ f - adj₂ f) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

end AdjointRules

/-- Directional derivative `∂_{v}` as a real-linear map on `𝓢(E, ℂ)`. -/
def schwartzLineDerivLM (v : E) : 𝓢(E, ℂ) →ₗ[ℝ] 𝓢(E, ℂ) where
  toFun f := ∂_{v} f
  map_add' := LineDeriv.lineDerivOp_add v
  map_smul' := LineDeriv.lineDerivOp_smul v

@[simp] theorem schwartzLineDerivLM_apply (v : E) (f : 𝓢(E, ℂ)) :
    schwartzLineDerivLM v f = ∂_{v} f := by rfl

/-- Laplacian `Δ` as a real-linear map on `𝓢(E, ℂ)`. -/
def schwartzLaplacianLM [FiniteDimensional ℝ E] : 𝓢(E, ℂ) →ₗ[ℝ] 𝓢(E, ℂ) :=
  (LineDeriv.laplacianCLM ℝ E 𝓢(E, ℂ)).toLinearMap

@[simp] theorem schwartzLaplacianLM_apply [FiniteDimensional ℝ E] (f : 𝓢(E, ℂ)) :
    schwartzLaplacianLM f = Δ f := by rfl

theorem HasBirkhoffAdjoint.lineDeriv [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) {L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)}
    {adj : 𝓢(E, ℂ) → VarGrad E} (h : HasBirkhoffAdjoint L adj) :
    HasBirkhoffAdjoint ((schwartzLineDerivLM v).comp L) (fun f ↦ -adj (∂_{v} f)) := fun f δw ↦ by
  simp only [LinearMap.comp_apply, schwartzLineDerivLM_apply, varGradPair_neg_left]
  rw [SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) f (L δw) v, h]

theorem HasBirkhoffAdjoint.laplacian [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)}
    {adj : 𝓢(E, ℂ) → VarGrad E} (h : HasBirkhoffAdjoint L adj) :
    HasBirkhoffAdjoint (schwartzLaplacianLM.comp L) (fun f ↦ adj (Δ f)) := fun f δw ↦ by
  simp only [LinearMap.comp_apply, schwartzLaplacianLM_apply]
  rw [SchwartzMap.integral_mul_laplacian_right_eq_left (μ := volume) f (L δw), h]

/-- Linear extractor `w ↦ ψ` on `BirkhoffPhaseSpace E`. -/
def birkhoffPsiLM : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ) :=
  ⟨⟨fun w ↦ w.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear extractor `w ↦ ψ*` on `BirkhoffPhaseSpace E`. -/
def birkhoffPsiConjLM : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ) :=
  ⟨⟨fun w ↦ conjSchwartz w.1, fun f g ↦ conjSchwartz_add f.1 g.1⟩,
    fun r f ↦ conjSchwartz_real_smul r f.1⟩
/-- Linear extractor `w ↦ (ϕ : 𝓢(E, ℂ))` on `BirkhoffPhaseSpace E`. -/
def birkhoffPhiLM : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ) :=
  ⟨⟨fun w ↦ ofRealSchwartz w.2.1, fun f g ↦ ofRealSchwartz_add f.2.1 g.2.1⟩,
    fun r f ↦ ofRealSchwartz_smul r f.2.1⟩
/-- Linear extractor `w ↦ (p_ϕ : 𝓢(E, ℂ))` on `BirkhoffPhaseSpace E`. -/
def birkhoffPPhiLM : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ) :=
  ⟨⟨fun w ↦ ofRealSchwartz w.2.2, fun f g ↦ ofRealSchwartz_add f.2.2 g.2.2⟩,
    fun r f ↦ ofRealSchwartz_smul r f.2.2⟩

@[simp] theorem birkhoffPsiLM_apply (w : BirkhoffPhaseSpace E) : birkhoffPsiLM w = w.1 := by rfl
@[simp] theorem birkhoffPsiConjLM_apply (w : BirkhoffPhaseSpace E) :
    birkhoffPsiConjLM w = conjSchwartz w.1 := by rfl
@[simp] theorem birkhoffPhiLM_apply (w : BirkhoffPhaseSpace E) :
    birkhoffPhiLM w = ofRealSchwartz w.2.1 := by rfl
@[simp] theorem birkhoffPPhiLM_apply (w : BirkhoffPhaseSpace E) :
    birkhoffPPhiLM w = ofRealSchwartz w.2.2 := by rfl

section AdjointInstances
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem hasBirkhoffAdjoint_birkhoffPsiLM :
    HasBirkhoffAdjoint (birkhoffPsiLM (E := E)) (fun f ↦ ⟨f, 0, 0, 0⟩) :=
  fun _ _ ↦ by simp [varGradPair_def]
theorem hasBirkhoffAdjoint_birkhoffPsiConjLM :
    HasBirkhoffAdjoint (birkhoffPsiConjLM (E := E)) (fun f ↦ ⟨0, f, 0, 0⟩) :=
  fun _ _ ↦ by simp [varGradPair_def]
theorem hasBirkhoffAdjoint_birkhoffPhiLM :
    HasBirkhoffAdjoint (birkhoffPhiLM (E := E)) (fun f ↦ ⟨0, 0, f, 0⟩) :=
  fun _ _ ↦ by simp [varGradPair_def]
theorem hasBirkhoffAdjoint_birkhoffPPhiLM :
    HasBirkhoffAdjoint (birkhoffPPhiLM (E := E)) (fun f ↦ ⟨0, 0, 0, f⟩) :=
  fun _ _ ↦ by simp [varGradPair_def]

end AdjointInstances

private def HasSchwartzFDerivAt0 {n : ℕ} (Φ : (Fin n → ℝ) → 𝓢(E, ℂ))
    (f₀ : 𝓢(E, ℂ)) (df : Fin n → 𝓢(E, ℂ)) : Prop :=
  Φ 0 = f₀ ∧ ∃ (m : ℕ) (c : Fin m → (Fin n → ℝ) → ℂ)
    (dc : Fin m → (Fin n → ℝ) →L[ℝ] ℂ) (g : Fin m → 𝓢(E, ℂ)),
    (∀ a, HasFDerivAt (c a) (dc a) 0) ∧ (∀ p, Φ p = ∑ a, c a p • g a) ∧
    (∀ j x, ∑ a, dc a (Pi.single j 1) * g a x = df j x)

private theorem hasSchwartzFDerivAt0_linear {n : ℕ} (L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
    (w : BirkhoffPhaseSpace E) (δw : Fin n → BirkhoffPhaseSpace E) :
    HasSchwartzFDerivAt0 (fun p : Fin n → ℝ ↦ L (w + ∑ i, p i • δw i))
      (L w) (fun j ↦ L (δw j)) := by
  refine ⟨by simp, n + 1, Fin.cases (fun _ ↦ 1) (fun i p ↦ (p i : ℂ)),
    Fin.cases 0 (fun i ↦ Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)),
    Fin.cases (L w) (fun i ↦ L (δw i)), ?_, ?_, ?_⟩
  · intro a
    refine Fin.cases (hasFDerivAt_const 1 (0 : Fin n → ℝ)) (fun i ↦ ?_) a
    exact Complex.ofRealCLM.hasFDerivAt.comp (0 : Fin n → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  · intro p
    dsimp only; rw [Fin.sum_univ_succ, map_add, map_sum]
    simp only [Fin.cases_zero, one_smul, Fin.cases_succ, map_smul]; rfl
  · intro j x; rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, zero_apply, zero_mul, zero_add, Fin.cases_succ,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
      Pi.single_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem HasSchwartzFDerivAt0.mul {n : ℕ} {Φ Ψ : (Fin n → ℝ) → 𝓢(E, ℂ)}
    {a₀ b₀ : 𝓢(E, ℂ)} {da db : Fin n → 𝓢(E, ℂ)}
    (hΦ : HasSchwartzFDerivAt0 Φ a₀ da) (hΨ : HasSchwartzFDerivAt0 Ψ b₀ db) :
    HasSchwartzFDerivAt0 (fun p ↦ schwartzMul (Φ p) (Ψ p))
      (schwartzMul a₀ b₀) (fun j ↦ schwartzMul a₀ (db j) + schwartzMul (da j) b₀) := by
  rcases hΦ with ⟨hΦ0, m₁, c₁, dc₁, g₁, hc₁, hΦeq, hda⟩
  rcases hΨ with ⟨hΨ0, m₂, c₂, dc₂, g₂, hc₂, hΨeq, hdb⟩
  let eqv := finProdFinEquiv (m := m₁) (n := m₂)
  refine ⟨by simp [hΦ0, hΨ0], m₁ * m₂, fun k p ↦ c₁ (eqv.symm k).1 p * c₂ (eqv.symm k).2 p,
    fun k ↦ c₁ (eqv.symm k).1 0 • dc₂ (eqv.symm k).2 + c₂ (eqv.symm k).2 0 • dc₁ (eqv.symm k).1,
    fun k ↦ schwartzMul (g₁ (eqv.symm k).1) (g₂ (eqv.symm k).2),
    fun k ↦ (hc₁ _).fun_mul (hc₂ _), ?_, ?_⟩
  · intro p; ext x; rw [← eqv.sum_comp]
    simp only [schwartzMul_apply, hΦeq p, hΨeq p, sum_apply, smul_apply,
      smul_eq_mul, eqv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
  · intro j x
    have ha0 : ∑ a, c₁ a 0 * g₁ a x = a₀ x := by
      have h := congrArg (· x) (hΦeq 0)
      simpa [hΦ0, sum_apply, smul_apply] using h.symm
    have hb0 : ∑ b, c₂ b 0 * g₂ b x = b₀ x := by
      have h := congrArg (· x) (hΨeq 0)
      simpa [hΨ0, sum_apply, smul_apply] using h.symm
    rw [← eqv.sum_comp]
    simp only [eqv.symm_apply_apply, Fintype.sum_prod_type, add_apply,
      smul_apply, smul_eq_mul, schwartzMul_apply]
    have hsplit : (∑ a, ∑ b, (c₁ a 0 * dc₂ b (Pi.single j 1) + c₂ b 0 * dc₁ a (Pi.single j 1)) *
        (g₁ a x * g₂ b x)) = (∑ a, c₁ a 0 * g₁ a x) * (∑ b, dc₂ b (Pi.single j 1) * g₂ b x) +
        (∑ a, dc₁ a (Pi.single j 1) * g₁ a x) * (∑ b, c₂ b 0 * g₂ b x) := by
      simp_rw [Finset.sum_mul]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
    rw [hsplit, ha0, hb0, hda j x, hdb j x]

section MultilinearIntegrals
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem HasSchwartzFDerivAt0.hasFDerivAt_integral {n : ℕ}
    {Φ : (Fin n → ℝ) → 𝓢(E, ℂ)} {f₀ : 𝓢(E, ℂ)} {df : Fin n → 𝓢(E, ℂ)}
    (hΦ : HasSchwartzFDerivAt0 Φ f₀ df) :
    HasFDerivAt (fun p : Fin n → ℝ ↦ ∫ x, Φ p x)
      (∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).smulRight
        (∫ x, df j x)) 0 := by
  rcases hΦ with ⟨_, m, c, dc, g, hc, hΦeq, hdf⟩
  have hint : ∀ p : Fin n → ℝ, ∫ x, Φ p x = ∑ a, c a p * ∫ x, g a x := fun p ↦ by
    rw [hΦeq p]; simp_rw [sum_apply, smul_apply, smul_eq_mul]
    have hsum_int := integral_finsetSum (μ := volume) (Finset.univ : Finset (Fin m))
      fun a _ ↦ (c a p • g a).integrable
    simp only [smul_apply, smul_eq_mul] at hsum_int
    rw [hsum_int]; exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul (c a p) _
  have hsum : HasFDerivAt (fun p : Fin n → ℝ ↦ ∑ a : Fin m, c a p * ∫ x, g a x)
      (∑ a : Fin m, (∫ x, g a x) • dc a) 0 := by
    convert HasFDerivAt.sum (u := Finset.univ) fun a _ ↦ (hc a).mul_const (∫ x, g a x)
    simp [Finset.sum_apply]
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hint)).congr_fderiv ?_
  ext p
  have hp : p = ∑ j : Fin n, p j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hp, map_sum]
  simp only [ContinuousLinearMap.map_smul, sum_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Complex.real_smul, ← mul_assoc, mul_comm _ (p j : ℂ), mul_assoc, ← Finset.mul_sum]
  congr 1
  calc
    ∑ a : Fin m, (∫ x, g a x) * dc a (Pi.single j 1)
      = ∑ a : Fin m, ∫ x, dc a (Pi.single j 1) * g a x :=
          Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm, ← integral_const_mul]
    _ = ∫ x, ∑ a : Fin m, dc a (Pi.single j 1) * g a x :=
          (integral_finsetSum (μ := volume) _ fun a _ ↦
            (dc a (Pi.single j 1) • g a).integrable).symm
    _ = ∫ x, df j x := by simp_rw [hdf j]

/-- Variational gradient of a quadratic Schwartz integral `∫ (L₁ w)(L₂ w)`. -/
theorem hasVarGradAt_integral_mul₂ {L₁ L₂ : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)}
    {adj₁ adj₂ : 𝓢(E, ℂ) → VarGrad E} (h₁ : HasBirkhoffAdjoint L₁ adj₁)
    (h₂ : HasBirkhoffAdjoint L₂ adj₂) (w : BirkhoffPhaseSpace E) :
    HasVarGradAt (fun u ↦ ∫ x, L₁ u x * L₂ u x) (adj₁ (L₂ w) + adj₂ (L₁ w)) w := by
  rw [hasVarGradAt_def]
  intro n δw
  refine (((hasSchwartzFDerivAt0_linear L₁ w δw).mul
    (hasSchwartzFDerivAt0_linear L₂ w δw)).hasFDerivAt_integral.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by simp)).congr_fderiv ?_
  ext p
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  simp_rw [add_apply, schwartzMul_apply]
  have hint := integral_add (μ := volume) (schwartzMul (L₁ w) (L₂ (δw j))).integrable
    (schwartzMul (L₁ (δw j)) (L₂ w)).integrable
  simp only [schwartzMul_apply] at hint
  rw [hint, add_comm]; simp_rw [mul_comm (L₁ (δw j) _) (L₂ w _)]
  rw [h₁ (L₂ w) (δw j), h₂ (L₁ w) (δw j), varGradPair_add_left]

/-- Variational gradient of a cubic Schwartz integral `∫ (L₁ w)(L₂ w)(L₃ w)`. -/
theorem hasVarGradAt_integral_mul₃ {L₁ L₂ L₃ : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)}
    {adj₁ adj₂ adj₃ : 𝓢(E, ℂ) → VarGrad E} (h₁ : HasBirkhoffAdjoint L₁ adj₁)
    (h₂ : HasBirkhoffAdjoint L₂ adj₂) (h₃ : HasBirkhoffAdjoint L₃ adj₃)
    (w : BirkhoffPhaseSpace E) :
    HasVarGradAt (fun u ↦ ∫ x, L₁ u x * L₂ u x * L₃ u x)
      (adj₁ (schwartzMul (L₂ w) (L₃ w)) + adj₂ (schwartzMul (L₁ w) (L₃ w)) +
        adj₃ (schwartzMul (L₁ w) (L₂ w))) w := by
  rw [hasVarGradAt_def]
  intro n δw
  refine ((((hasSchwartzFDerivAt0_linear L₁ w δw).mul (hasSchwartzFDerivAt0_linear L₂ w δw)).mul
    (hasSchwartzFDerivAt0_linear L₃ w δw)).hasFDerivAt_integral.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by simp)).congr_fderiv ?_
  ext p
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  set f₁ := schwartzMul (schwartzMul (L₂ w) (L₃ w)) (L₁ (δw j))
  set f₂ := schwartzMul (schwartzMul (L₁ w) (L₃ w)) (L₂ (δw j))
  set f₃ := schwartzMul (schwartzMul (L₁ w) (L₂ w)) (L₃ (δw j))
  have heq : (fun x ↦ (schwartzMul (schwartzMul (L₁ w) (L₂ w)) (L₃ (δw j)) +
      schwartzMul (schwartzMul (L₁ w) (L₂ (δw j)) + schwartzMul (L₁ (δw j)) (L₂ w)) (L₃ w)) x) =
      fun x ↦ (f₁ + f₂ + f₃) x := funext fun x ↦ by
    simp only [f₁, f₂, f₃, add_apply, schwartzMul_apply]; ring
  rw [heq]
  have hint3 := integral_add (μ := volume) (f₁ + f₂).integrable f₃.integrable
  have hint2 := integral_add (μ := volume) f₁.integrable f₂.integrable
  rw [show (fun x ↦ (f₁ + f₂ + f₃) x) = fun x ↦ (f₁ + f₂) x + f₃ x from rfl, hint3,
    show (fun x ↦ (f₁ + f₂) x) = fun x ↦ f₁ x + f₂ x from rfl, hint2]
  have hint_eq : (∫ x, f₁ x) + (∫ x, f₂ x) + ∫ x, f₃ x =
      (∫ x, schwartzMul (L₂ w) (L₃ w) x * L₁ (δw j) x) +
      (∫ x, schwartzMul (L₁ w) (L₃ w) x * L₂ (δw j) x) +
      (∫ x, schwartzMul (L₁ w) (L₂ w) x * L₃ (δw j) x) := by
    simp only [f₁, f₂, f₃, schwartzMul_apply]
  rw [hint_eq, h₁ (schwartzMul (L₂ w) (L₃ w)) (δw j), h₂ (schwartzMul (L₁ w) (L₃ w)) (δw j),
    h₃ (schwartzMul (L₁ w) (L₂ w)) (δw j), varGradPair_add_left, varGradPair_add_left]

/-- Variational gradient of a quartic Schwartz integral `∫ (L₁ w)(L₂ w)(L₃ w)(L₄ w)`. -/
theorem hasVarGradAt_integral_mul₄ {L₁ L₂ L₃ L₄ : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)}
    {adj₁ adj₂ adj₃ adj₄ : 𝓢(E, ℂ) → VarGrad E}
    (h₁ : HasBirkhoffAdjoint L₁ adj₁) (h₂ : HasBirkhoffAdjoint L₂ adj₂)
    (h₃ : HasBirkhoffAdjoint L₃ adj₃) (h₄ : HasBirkhoffAdjoint L₄ adj₄)
    (w : BirkhoffPhaseSpace E) :
    HasVarGradAt (fun u ↦ ∫ x, L₁ u x * L₂ u x * L₃ u x * L₄ u x)
      (adj₁ (schwartzMul (schwartzMul (L₂ w) (L₃ w)) (L₄ w)) +
        adj₂ (schwartzMul (schwartzMul (L₁ w) (L₃ w)) (L₄ w)) +
        adj₃ (schwartzMul (schwartzMul (L₁ w) (L₂ w)) (L₄ w)) +
        adj₄ (schwartzMul (schwartzMul (L₁ w) (L₂ w)) (L₃ w))) w := by
  rw [hasVarGradAt_def]
  intro n δw
  refine (((((hasSchwartzFDerivAt0_linear L₁ w δw).mul (hasSchwartzFDerivAt0_linear L₂ w δw)).mul
    (hasSchwartzFDerivAt0_linear L₃ w δw)).mul
    (hasSchwartzFDerivAt0_linear L₄ w δw)).hasFDerivAt_integral.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by simp)).congr_fderiv ?_
  ext p
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  set f₁ := schwartzMul (schwartzMul (schwartzMul (L₂ w) (L₃ w)) (L₄ w)) (L₁ (δw j))
  set f₂ := schwartzMul (schwartzMul (schwartzMul (L₁ w) (L₃ w)) (L₄ w)) (L₂ (δw j))
  set f₃ := schwartzMul (schwartzMul (schwartzMul (L₁ w) (L₂ w)) (L₄ w)) (L₃ (δw j))
  set f₄ := schwartzMul (schwartzMul (schwartzMul (L₁ w) (L₂ w)) (L₃ w)) (L₄ (δw j))
  have heq : (fun x ↦ (schwartzMul (schwartzMul (schwartzMul (L₁ w) (L₂ w)) (L₃ w)) (L₄ (δw j)) +
      schwartzMul (schwartzMul (schwartzMul (L₁ w) (L₂ w)) (L₃ (δw j)) +
        schwartzMul (schwartzMul (L₁ w) (L₂ (δw j)) + schwartzMul (L₁ (δw j)) (L₂ w)) (L₃ w))
        (L₄ w)) x) = fun x ↦ (f₁ + f₂ + f₃ + f₄) x := funext fun x ↦ by
    simp only [f₁, f₂, f₃, f₄, add_apply, schwartzMul_apply]; ring
  rw [heq]
  have hint4 := integral_add (μ := volume) (f₁ + f₂ + f₃).integrable f₄.integrable
  have hint3 := integral_add (μ := volume) (f₁ + f₂).integrable f₃.integrable
  have hint2 := integral_add (μ := volume) f₁.integrable f₂.integrable
  rw [show (fun x ↦ (f₁ + f₂ + f₃ + f₄) x) = fun x ↦ (f₁ + f₂ + f₃) x + f₄ x from rfl, hint4,
    show (fun x ↦ (f₁ + f₂ + f₃) x) = fun x ↦ (f₁ + f₂) x + f₃ x from rfl, hint3,
    show (fun x ↦ (f₁ + f₂) x) = fun x ↦ f₁ x + f₂ x from rfl, hint2]
  have hint_eq : (∫ x, f₁ x) + (∫ x, f₂ x) + (∫ x, f₃ x) + ∫ x, f₄ x =
      (∫ x, schwartzMul (schwartzMul (L₂ w) (L₃ w)) (L₄ w) x * L₁ (δw j) x) +
      (∫ x, schwartzMul (schwartzMul (L₁ w) (L₃ w)) (L₄ w) x * L₂ (δw j) x) +
      (∫ x, schwartzMul (schwartzMul (L₁ w) (L₂ w)) (L₄ w) x * L₃ (δw j) x) +
      (∫ x, schwartzMul (schwartzMul (L₁ w) (L₂ w)) (L₃ w) x * L₄ (δw j) x) := by
    simp only [f₁, f₂, f₃, f₄, schwartzMul_apply]
  rw [hint_eq, h₁ (schwartzMul (schwartzMul (L₂ w) (L₃ w)) (L₄ w)) (δw j),
    h₂ (schwartzMul (schwartzMul (L₁ w) (L₃ w)) (L₄ w)) (δw j),
    h₃ (schwartzMul (schwartzMul (L₁ w) (L₂ w)) (L₄ w)) (δw j),
    h₄ (schwartzMul (schwartzMul (L₁ w) (L₂ w)) (L₃ w)) (δw j),
    varGradPair_add_left, varGradPair_add_left, varGradPair_add_left]

/-- Variational gradient of `∫ gradDot (L₁ w) (L₂ w)` via Green's identity. -/
theorem hasVarGradAt_integral_gradDot {L₁ L₂ : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)}
    {adj₁ adj₂ : 𝓢(E, ℂ) → VarGrad E} (h₁ : HasBirkhoffAdjoint L₁ adj₁)
    (h₂ : HasBirkhoffAdjoint L₂ adj₂) (w : BirkhoffPhaseSpace E) :
    HasVarGradAt (fun u ↦ ∫ x, gradDot (L₁ u) (L₂ u) x)
      (-(adj₁ (Δ (L₂ w)) + adj₂ (Δ (L₁ w)))) w :=
  ((hasVarGradAt_integral_mul₂ h₁ h₂.laplacian w).neg).congr fun u ↦ by
    simpa using (integral_gradDot_eq_neg_integral_mul_laplacian (L₁ u) (L₂ u)).symm

end MultilinearIntegrals

end MultilinearCalculus

end Papers.arxiv_2504_20576

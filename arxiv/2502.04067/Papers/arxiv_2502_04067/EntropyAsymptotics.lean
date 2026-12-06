module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew J. Penn, Neil Scheidwasser, Mark P.
   Khurana, Christl A. Donnelly, David A. Duchêne, Samir Bhatt, "Generalised Bayesian
   distance-based phylogenetics for the genomics era", arXiv:2502.04067 (v1),
   https://arxiv.org/abs/2502.04067. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04067.Defs
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import TauCeti.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Large-Time and Small-Time Asymptotics of Branch Shannon Entropy

Formalization of Appendix Lemmas `lem:largeSdd` and `lem:Better0` of Penn, Scheidwasser,
Khurana, Donnelly, Duchêne, and Bhatt (`arXiv:2502.04067v1`) under standard Lean axioms, together
with global bounds on `(0, ∞)` and Erratum 3 sign disproofs.
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix ContDiff

namespace Papers.arxiv_2502_04067

open ReversibleSubstitutionCTMC

/-! ### 1. Symmetrized generator, CTMC mixing, and vanishing higher derivatives -/

section SpectralAndMixing
variable {α : Type*} [Fintype α]

/-- Symmetrized generator `Q̃_{ab} = √(π_a) Q_{ab} / √(π_b)` (`Appendix.tex:377`). -/
noncomputable def symmetrizedGenerator (M : ReversibleSubstitutionCTMC α) : Matrix α α ℝ :=
  Matrix.symmetrizedMarkov M.Q M.π
/-- Definitional expansion of `symmetrizedGenerator`. -/
theorem symmetrizedGenerator_def (M : ReversibleSubstitutionCTMC α) :
    symmetrizedGenerator M = Matrix.symmetrizedMarkov M.Q M.π := by rfl
/-- Entrywise formula for `symmetrizedGenerator`. -/
@[simp] theorem symmetrizedGenerator_apply (M : ReversibleSubstitutionCTMC α) (a b : α) :
    symmetrizedGenerator M a b = √(M.π a) * M.Q a b / √(M.π b) := by rfl
/-- By detailed balance, `symmetrizedGenerator M` is symmetric (`Appendix.tex:373-379`). -/
theorem isSymm_symmetrizedGenerator (M : ReversibleSubstitutionCTMC α) :
    (symmetrizedGenerator M).IsSymm :=
  Matrix.isSymm_symmetrizedMarkov M.detailed_balance M.stationary_pos
/-- `symmetrizedGenerator M` is Hermitian over `ℝ`. -/
theorem isHermitian_symmetrizedGenerator (M : ReversibleSubstitutionCTMC α) :
    (symmetrizedGenerator M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmetrizedGenerator M)
private lemma diag_sqrt_inv_cancel [DecidableEq α] (M : ReversibleSubstitutionCTMC α) :
    Matrix.diagonal (fun x ↦ √(M.π x)) * Matrix.diagonal (fun x ↦ (√(M.π x))⁻¹) = 1 ∧
      Matrix.diagonal (fun x ↦ (√(M.π x))⁻¹) * Matrix.diagonal (fun x ↦ √(M.π x)) = 1 := by
  have hs (x : α) : √(M.π x) ≠ 0 := (Real.sqrt_pos.mpr (M.stationary_pos x)).ne'
  simp only [Matrix.diagonal_mul_diagonal]
  exact ⟨by rw [show (fun x ↦ √(M.π x) * (√(M.π x))⁻¹) = fun _ ↦ 1 from
      funext fun x ↦ mul_inv_cancel₀ (hs x), Matrix.diagonal_one],
    by rw [show (fun x ↦ (√(M.π x))⁻¹ * √(M.π x)) = fun _ ↦ 1 from
      funext fun x ↦ inv_mul_cancel₀ (hs x), Matrix.diagonal_one]⟩
/-- Spectral similarity of the transition semigroup (`Appendix.tex:381-385`). -/
theorem transitionMatrix_eq_conj_symmetrizedGenerator [DecidableEq α]
    (M : ReversibleSubstitutionCTMC α) (t : ℝ) :
    M.transitionMatrix t =
      Matrix.diagonal (fun x ↦ (√(M.π x))⁻¹) *
        NormedSpace.exp (t • symmetrizedGenerator M) *
        Matrix.diagonal (fun x ↦ √(M.π x)) := by
  let D := Matrix.diagonal fun x ↦ √(M.π x)
  let Dinv := Matrix.diagonal fun x ↦ (√(M.π x))⁻¹
  let U : (Matrix α α ℝ)ˣ := ⟨D, Dinv, (diag_sqrt_inv_cancel M).1, (diag_sqrt_inv_cancel M).2⟩
  have h1 : Dinv * D = 1 := (diag_sqrt_inv_cancel M).2
  have hconj : t • symmetrizedGenerator M = D * (t • M.Q) * Dinv := by
    rw [symmetrizedGenerator_def, Matrix.symmetrizedMarkov_eq_diagonal_mul_diagonal]
    simp only [D, Dinv, Matrix.smul_mul, Matrix.mul_smul]
  have hexp : NormedSpace.exp (t • symmetrizedGenerator M) = D * NormedSpace.exp (t • M.Q) * Dinv :=
    hconj ▸ Matrix.exp_units_conj U (t • M.Q)
  symm; calc Dinv * NormedSpace.exp (t • symmetrizedGenerator M) * D
      = Dinv * (D * NormedSpace.exp (t • M.Q) * Dinv) * D := by rw [hexp]
    _ = (Dinv * D) * NormedSpace.exp (t • M.Q) * (Dinv * D) := by simp only [Matrix.mul_assoc]
    _ = M.transitionMatrix t := by rw [h1, one_mul, mul_one, M.transitionMatrix_def]
/-- Quadratic form of `symmetrizedGenerator M` as a negated Dirichlet energy. -/
theorem quadraticForm_symmetrizedGenerator_eq (M : ReversibleSubstitutionCTMC α) (x : α → ℝ) :
    dotProduct x (symmetrizedGenerator M *ᵥ x) =
      -(1 / 2 : ℝ) * ∑ a : α, ∑ b : α,
        M.π a * M.Q a b * (x a / √(M.π a) - x b / √(M.π b)) ^ 2 := by
  let u : α → ℝ := fun a ↦ x a / √(M.π a)
  have hlhs : dotProduct x (symmetrizedGenerator M *ᵥ x) =
      ∑ a : α, ∑ b : α, M.π a * M.Q a b * (u a * u b) := by
    simp only [dotProduct, Matrix.mulVec, symmetrizedGenerator_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hsa := (Real.sqrt_pos.mpr (M.stationary_pos a)).ne'
    have hsb := (Real.sqrt_pos.mpr (M.stationary_pos b)).ne'
    dsimp only [u]; field_simp [hsa, hsb]; rw [Real.sq_sqrt (M.stationary_nonneg a)]; ring
  have h1 : ∑ a : α, ∑ b : α, M.π a * M.Q a b * u a ^ 2 = 0 := Finset.sum_eq_zero fun a _ ↦ by
    rw [show (∑ b : α, M.π a * M.Q a b * u a ^ 2) = (M.π a * u a ^ 2) * ∑ b : α, M.Q a b from
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      M.isMarkovGenerator.row_sum a, mul_zero]
  have h2 : ∑ a : α, ∑ b : α, M.π a * M.Q a b * u b ^ 2 = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun b _ ↦ by
      rw [show (∑ a : α, M.π a * M.Q a b * u b ^ 2) = u b ^ 2 * ∑ a : α, M.π a * M.Q a b from
        by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        M.sum_stationary_mul_rate b, mul_zero]
  have hsp : ∑ a : α, ∑ b : α, M.π a * M.Q a b * (u a - u b) ^ 2 =
      (∑ a : α, ∑ b : α, M.π a * M.Q a b * u a ^ 2) -
        2 * (∑ a : α, ∑ b : α, M.π a * M.Q a b * (u a * u b)) +
        (∑ a : α, ∑ b : α, M.π a * M.Q a b * u b ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hsp, h1, h2]; ring
/-- The symmetrized generator is negative semidefinite. -/
theorem quadraticForm_symmetrizedGenerator_nonpos (M : ReversibleSubstitutionCTMC α) (x : α → ℝ) :
    dotProduct x (symmetrizedGenerator M *ᵥ x) ≤ 0 := by
  rw [quadraticForm_symmetrizedGenerator_eq]
  refine mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ ?_)
  by_cases hab : a = b
  · subst hab; simp
  · exact mul_nonneg (mul_nonneg (M.stationary_nonneg a) (M.isMarkovGenerator.offDiag hab))
      (sq_nonneg _)
/-- Every eigenvalue of `symmetrizedGenerator M` is nonpositive (`Appendix.tex:389-391`). -/
theorem eigenvalues_symmetrizedGenerator_nonpos [DecidableEq α]
    (M : ReversibleSubstitutionCTMC α) (i : α) :
    (isHermitian_symmetrizedGenerator M).eigenvalues i ≤ 0 := by
  have heig := (isHermitian_symmetrizedGenerator M).eigenvalues_eq i
  simp only [RCLike.re_to_real, star_trivial] at heig
  exact heig ▸ quadraticForm_symmetrizedGenerator_nonpos M _
/-- Under `HasPositiveRates`, the uniformized chain at `maxDepartureRate Q + 1` is primitive. -/
theorem isPrimitive_uniformizedChain [DecidableEq α] [Nonempty α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) :
    (Matrix.uniformizedChain M.Q (Matrix.maxDepartureRate M.Q + 1)).IsPrimitive := by
  set Λ := Matrix.maxDepartureRate M.Q + 1
  have hΛ : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg M.isMarkovGenerator.isMetzler]
  have hpos : ∀ a b : α, 0 < Matrix.uniformizedChain M.Q Λ a b := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rw [Matrix.uniformizedChain_diag, M.isMarkovGenerator.diag_eq_neg_departureRate a]
      have hdiv : Matrix.departureRate M.Q a / Λ < 1 :=
        (div_lt_one hΛ).mpr (by linarith [Matrix.departureRate_le_maxDepartureRate M.Q a])
      linarith [show Λ⁻¹ * -Matrix.departureRate M.Q a = -(Matrix.departureRate M.Q a / Λ) by ring]
    · rw [Matrix.uniformizedChain_of_ne M.Q Λ hab]
      exact mul_pos (inv_pos.mpr hΛ) (hasPositiveRates_iff.mp hM a b hab)
  exact ⟨fun a b ↦ (hpos a b).le, 1, Nat.one_pos, fun a b ↦ by simpa using hpos a b⟩
/-- Ergodic mixing of the reversible CTMC (`Appendix.tex:389`): `P_{ab}(t) → π_b` as `t → ∞`. -/
theorem tendsto_transitionProb_atTop {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates)
    (a b : α) : Tendsto (fun t : ℝ ↦ M.transitionProb t a b) atTop (𝓝 (M.π b)) := by
  classical
  have : Nonempty α := M.nonempty
  set Λ := Matrix.maxDepartureRate M.Q + 1
  have hΛ : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg M.isMarkovGenerator.isMetzler]
  have hmix := Matrix.tendsto_ctmcMaxTvDist_of_isPrimitive M.isMarkovGenerator hΛ
    (fun i ↦ by linarith [Matrix.departureRate_le_maxDepartureRate M.Q i])
    (isPrimitive_uniformizedChain hM) M.vecMul_stationary M.isProbDist
  have hle (t : ℝ) : |M.transitionProb t a b - M.π b| ≤ 2 * M.Q.ctmcMaxTvDist M.π t := by
    have hrow : M.transitionProb t a = Pi.single a (1 : ℝ) ᵥ* NormedSpace.exp (t • M.Q) := by
      ext y; simp only [transitionProb_eq_exp_apply, Matrix.vecMul, dotProduct, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have htv := Matrix.tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist M.Q M.π t
      (ProbabilityTheory.isProbDist_pi_single a)
    rw [← hrow, ProbabilityTheory.tvDistVec_apply] at htv
    linarith [Finset.single_le_sum (f := fun y ↦ |M.transitionProb t a y - M.π y|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ by simpa [Real.norm_eq_abs] using hle t)
    (by simpa using hmix.const_mul (2 : ℝ))
/-- Entrywise smoothness of `t ↦ M.transitionProb t a b` to all finite orders. -/
theorem contDiff_transitionProb (M : ReversibleSubstitutionCTMC α) (a b : α) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ ↦ M.transitionProb t a b) := by
  induction n generalizing a b with
  | zero => exact contDiff_zero.mpr (M.continuous_transitionProb a b)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (M.hasDerivAt_transitionProb_left t a b).differentiableAt,
      fun htop ↦ absurd htop WithTop.coe_ne_top, ?_⟩
    rw [show deriv (fun u : ℝ ↦ M.transitionProb u a b) =
        fun t ↦ ∑ c : α, M.Q a c * M.transitionProb t c b from
      funext fun t ↦ (M.hasDerivAt_transitionProb_left t a b).deriv]
    exact ContDiff.sum fun c _ ↦ contDiff_const.mul (ih c b)
/-- First derivative of `t ↦ M.transitionProb t a b` via backward Kolmogorov equation. -/
theorem deriv_transitionProb_eq (M : ReversibleSubstitutionCTMC α) (t : ℝ) (a b : α) :
    deriv (fun u : ℝ ↦ M.transitionProb u a b) t = ∑ c : α, M.Q a c * M.transitionProb t c b :=
  (M.hasDerivAt_transitionProb_left t a b).deriv
/-- Row sum of first transition-probability derivatives vanishes for all `t : ℝ`. -/
theorem sum_deriv_transitionProb (M : ReversibleSubstitutionCTMC α) (t : ℝ) (a : α) :
    ∑ b : α, deriv (fun u : ℝ ↦ M.transitionProb u a b) t = 0 := by
  simp_rw [deriv_transitionProb_eq]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.sum_transitionProb_eq_one, mul_one, M.isMarkovGenerator.row_sum]
/-- Derivative of `t ↦ deriv (fun u ↦ M.transitionProb u a b) t`. -/
theorem hasDerivAt_deriv_transitionProb (M : ReversibleSubstitutionCTMC α) (t : ℝ) (a b : α) :
    HasDerivAt (fun u : ℝ ↦ deriv (fun s : ℝ ↦ M.transitionProb s a b) u)
      (∑ c : α, M.Q a c * deriv (fun s : ℝ ↦ M.transitionProb s c b) t) t := by
  rw [show (fun u : ℝ ↦ deriv (fun s : ℝ ↦ M.transitionProb s a b) u) =
      fun u : ℝ ↦ ∑ c : α, M.Q a c * M.transitionProb u c b from
    funext fun u ↦ deriv_transitionProb_eq M u a b]
  simpa only [deriv_transitionProb_eq] using HasDerivAt.fun_sum (u := Finset.univ) fun c _ ↦
    (M.hasDerivAt_transitionProb_left t c b).const_mul (M.Q a c)
/-- Second derivative of `t ↦ M.transitionProb t a b`. -/
theorem deriv2_transitionProb_eq (M : ReversibleSubstitutionCTMC α) (t : ℝ) (a b : α) :
    deriv (deriv (fun u : ℝ ↦ M.transitionProb u a b)) t =
      ∑ c : α, M.Q a c * deriv (fun s : ℝ ↦ M.transitionProb s c b) t :=
  (hasDerivAt_deriv_transitionProb M t a b).deriv
/-- `k`-th iterated derivative of `t ↦ M.transitionProb t a b` equals `(Q^k * P(t))_{ab}`. -/
theorem iteratedDeriv_transitionProb_eq [DecidableEq α] (M : ReversibleSubstitutionCTMC α)
    (k : ℕ) (t : ℝ) (a b : α) :
    iteratedDeriv k (fun u : ℝ ↦ M.transitionProb u a b) t =
      (M.Q ^ k * M.transitionMatrix t) a b := by
  induction k generalizing t a b with
  | zero => simp [iteratedDeriv_zero, M.transitionProb_eq_transitionMatrix_apply]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun u : ℝ ↦ M.transitionProb u a b) =
        fun u : ℝ ↦ ∑ c : α, (M.Q ^ k) a c * M.transitionProb u c b := by
      ext u; rw [ih u a b, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [M.transitionProb_eq_transitionMatrix_apply]
    have hderiv := HasDerivAt.fun_sum (u := Finset.univ) fun c _ ↦
      (M.hasDerivAt_transitionProb_left t c b).const_mul ((M.Q ^ k) a c)
    rw [heq, hderiv.deriv, pow_succ, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ ↦ congrArg _ (by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [M.transitionProb_eq_transitionMatrix_apply])
/-- First derivative of transition probabilities vanishes as `t → ∞`. -/
theorem tendsto_deriv_transitionProb_atTop {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) (a b : α) :
    Tendsto (fun t : ℝ ↦ deriv (fun u : ℝ ↦ M.transitionProb u a b) t) atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ deriv (fun u : ℝ ↦ M.transitionProb u a b) t) =
      fun t : ℝ ↦ ∑ c : α, M.Q a c * (M.transitionProb t c b - M.π b) := by
    ext t; rw [deriv_transitionProb_eq]
    have h0 : ∑ c : α, M.Q a c * M.π b = 0 := by
      rw [← Finset.sum_mul, M.isMarkovGenerator.row_sum a, zero_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
  rw [heq]; simpa using tendsto_finsetSum Finset.univ fun c _ ↦
    (tendsto_const_nhds (x := M.Q a c)).mul
      ((tendsto_transitionProb_atTop hM c b).sub (tendsto_const_nhds (x := M.π b)))
/-- Second derivative of transition probabilities vanishes as `t → ∞`. -/
theorem tendsto_deriv2_transitionProb_atTop {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) (a b : α) :
    Tendsto (fun t : ℝ ↦ deriv (deriv (fun u : ℝ ↦ M.transitionProb u a b)) t) atTop (𝓝 0) := by
  simp_rw [deriv2_transitionProb_eq]
  simpa using tendsto_finsetSum Finset.univ fun c _ ↦
    (tendsto_const_nhds (x := M.Q a c)).mul (tendsto_deriv_transitionProb_atTop hM c b)
/-- Every `k`-th derivative (`k ≥ 1`) of `M.transitionProb t a b` vanishes as `t → ∞`. -/
theorem tendsto_iteratedDeriv_transitionProb_atTop {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {k : ℕ} (hk : 1 ≤ k) (a b : α) :
    Tendsto (fun t : ℝ ↦ iteratedDeriv k (fun u : ℝ ↦ M.transitionProb u a b) t) atTop (𝓝 0) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m generalizing a b with
  | zero => simpa [iteratedDeriv_one] using tendsto_deriv_transitionProb_atTop hM a b
  | succ m ih =>
    have heq : (fun t : ℝ ↦ iteratedDeriv (m + 1 + 1) (fun u ↦ M.transitionProb u a b) t) =
        fun t : ℝ ↦ ∑ c : α, M.Q a c *
          iteratedDeriv (m + 1) (fun u ↦ M.transitionProb u c b) t := by
      ext t; rw [iteratedDeriv_transitionProb_eq, pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [iteratedDeriv_transitionProb_eq]
    rw [heq]; simpa using tendsto_finsetSum Finset.univ fun c _ ↦
      (tendsto_const_nhds (x := M.Q a c)).mul (ih c b)

end SpectralAndMixing

/-! ### 2. Derivatives and large-time limits of `branchEntropy` (`lem:largeSdd`) -/

section LargeTime
variable {α : Type*} [Fintype α]

/-- Explicit first derivative formula for `M.branchEntropy` on `(0, ∞)`. -/
noncomputable def branchEntropyDeriv1 (M : ReversibleSubstitutionCTMC α) (t : ℝ) : ℝ :=
  -∑ a : α, ∑ b : α,
    M.π a * deriv (fun u : ℝ ↦ M.transitionProb u a b) t * Real.log (M.transitionProb t a b)
/-- Definitional expansion of `branchEntropyDeriv1`. -/
theorem branchEntropyDeriv1_def (M : ReversibleSubstitutionCTMC α) :
    branchEntropyDeriv1 M = fun t ↦ -∑ a : α, ∑ b : α,
      M.π a * deriv (fun u : ℝ ↦ M.transitionProb u a b) t * Real.log (M.transitionProb t a b) := by
  rfl
/-- Applied evaluation of `branchEntropyDeriv1`. -/
theorem branchEntropyDeriv1_apply (M : ReversibleSubstitutionCTMC α) (t : ℝ) :
    branchEntropyDeriv1 M t = -∑ a : α, ∑ b : α,
      M.π a * deriv (fun u : ℝ ↦ M.transitionProb u a b) t * Real.log (M.transitionProb t a b) := by
  rfl
/-- Explicit second derivative formula for `M.branchEntropy` on `(0, ∞)`. -/
noncomputable def branchEntropyDeriv2 (M : ReversibleSubstitutionCTMC α) (t : ℝ) : ℝ :=
  -∑ a : α, ∑ b : α, M.π a *
    (deriv (deriv (fun u : ℝ ↦ M.transitionProb u a b)) t * Real.log (M.transitionProb t a b) +
      deriv (fun u : ℝ ↦ M.transitionProb u a b) t ^ 2 / M.transitionProb t a b)
/-- Definitional expansion of `branchEntropyDeriv2`. -/
theorem branchEntropyDeriv2_def (M : ReversibleSubstitutionCTMC α) :
    branchEntropyDeriv2 M = fun t ↦ -∑ a : α, ∑ b : α, M.π a *
      (deriv (deriv (fun u : ℝ ↦ M.transitionProb u a b)) t * Real.log (M.transitionProb t a b) +
        deriv (fun u : ℝ ↦ M.transitionProb u a b) t ^ 2 / M.transitionProb t a b) := by
  rfl
/-- Applied evaluation of `branchEntropyDeriv2`. -/
theorem branchEntropyDeriv2_apply (M : ReversibleSubstitutionCTMC α) (t : ℝ) :
    branchEntropyDeriv2 M t = -∑ a : α, ∑ b : α, M.π a *
      (deriv (deriv (fun u : ℝ ↦ M.transitionProb u a b)) t * Real.log (M.transitionProb t a b) +
        deriv (fun u : ℝ ↦ M.transitionProb u a b) t ^ 2 / M.transitionProb t a b) := by
  rfl
/-- Derivative of `M.branchEntropy` at any `t > 0` under `HasPositiveRates`. -/
theorem hasDerivAt_branchEntropy {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {t : ℝ} (ht : 0 < t) :
    HasDerivAt M.branchEntropy (branchEntropyDeriv1 M t) t := by
  have hterm (a b : α) : HasDerivAt
      (fun u : ℝ ↦ M.π a * M.transitionProb u a b * Real.log (M.transitionProb u a b))
      (M.π a * (deriv (fun u : ℝ ↦ M.transitionProb u a b) t * Real.log (M.transitionProb t a b) +
        deriv (fun u : ℝ ↦ M.transitionProb u a b) t)) t := by
    have hp := (M.hasDerivAt_transitionProb_left t a b).congr_deriv
      (deriv_transitionProb_eq M t a b).symm
    have hne := (hM.transitionProb_pos ht a b).ne'
    refine ((hp.const_mul (M.π a)).mul (hp.log hne)).congr_deriv ?_; field_simp [hne]
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦ hterm a b).neg
  rw [show (-fun u : ℝ ↦ ∑ a : α, ∑ b : α,
      M.π a * M.transitionProb u a b * Real.log (M.transitionProb u a b)) = M.branchEntropy from
    funext fun u ↦ (M.branchEntropy_def u).symm] at hsum
  refine hsum.congr_deriv ?_; rw [branchEntropyDeriv1_apply]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hrow : ∑ b : α, M.π a * deriv (fun u : ℝ ↦ M.transitionProb u a b) t = 0 := by
    rw [← Finset.mul_sum, sum_deriv_transitionProb, mul_zero]
  simp only [mul_add, Finset.sum_add_distrib, hrow, add_zero]
  exact Finset.sum_congr rfl fun b _ ↦ by ring
/-- On `(0, ∞)`, `deriv M.branchEntropy t = branchEntropyDeriv1 M t`. -/
theorem deriv_branchEntropy_eq_of_pos {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {t : ℝ} (ht : 0 < t) :
    deriv M.branchEntropy t = branchEntropyDeriv1 M t :=
  (hasDerivAt_branchEntropy hM ht).deriv
/-- Derivative of `deriv M.branchEntropy` at `t > 0` equals `branchEntropyDeriv2 M t`. -/
theorem hasDerivAt_deriv_branchEntropy {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv M.branchEntropy) (branchEntropyDeriv2 M t) t := by
  have hterm (a b : α) : HasDerivAt
      (fun u : ℝ ↦ M.π a * deriv (fun s : ℝ ↦ M.transitionProb s a b) u *
        Real.log (M.transitionProb u a b))
      (M.π a * (deriv (deriv (fun s : ℝ ↦ M.transitionProb s a b)) t *
          Real.log (M.transitionProb t a b) +
        deriv (fun s : ℝ ↦ M.transitionProb s a b) t ^ 2 / M.transitionProb t a b)) t := by
    have hd1 := (M.hasDerivAt_transitionProb_left t a b).congr_deriv
      (deriv_transitionProb_eq M t a b).symm
    have hd2 := (hasDerivAt_deriv_transitionProb M t a b).congr_deriv
      (deriv2_transitionProb_eq M t a b).symm
    exact ((hd2.const_mul (M.π a)).mul (hd1.log (hM.transitionProb_pos ht a b).ne')).congr_deriv
      (by ring)
  exact ((HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦ hterm a b).neg).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds ht) fun _ hu ↦ deriv_branchEntropy_eq_of_pos hM hu)
/-- On `(0, ∞)`, `deriv (deriv M.branchEntropy) t = branchEntropyDeriv2 M t`. -/
theorem deriv2_branchEntropy_eq_of_pos {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {t : ℝ} (ht : 0 < t) :
    deriv (deriv M.branchEntropy) t = branchEntropyDeriv2 M t :=
  (hasDerivAt_deriv_branchEntropy hM ht).deriv
/-- `M.branchEntropy` is `C^n` on `(0, ∞)` for every `n : ℕ`. -/
theorem contDiffOn_branchEntropy {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) (n : ℕ) : ContDiffOn ℝ n M.branchEntropy (Set.Ioi 0) := by
  rw [show M.branchEntropy = fun t ↦ -∑ a : α, ∑ b : α,
      M.π a * M.transitionProb t a b * Real.log (M.transitionProb t a b) from
    funext M.branchEntropy_def]
  exact (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦
    (contDiff_const.contDiffOn.mul (contDiff_transitionProb M a b n).contDiffOn).mul
      ((contDiff_transitionProb M a b n).contDiffOn.log
        fun _ ht ↦ (hM.transitionProb_pos ht a b).ne')).neg
/-- Large-time limit of branch entropy: `S(t) → H(π)` as `t → ∞`. -/
theorem tendsto_branchEntropy_atTop {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) :
    Tendsto M.branchEntropy atTop (𝓝 M.stationaryEntropy) := by
  have hlim : M.stationaryEntropy = ∑ a : α, ∑ b : α, M.π a * Real.negMulLog (M.π b) := by
    rw [M.stationaryEntropy_def, ← Finset.sum_neg_distrib]
    simp_rw [show ∀ b, -(M.π b * Real.log (M.π b)) = Real.negMulLog (M.π b) from
      fun b ↦ by simp [Real.negMulLog]]
    rw [← one_mul (∑ b, _), ← M.sum_stationary, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [funext M.branchEntropy_eq_sum_negMulLog, hlim]
  exact tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_finsetSum Finset.univ fun b _ ↦
    tendsto_const_nhds.mul
      (Real.continuous_negMulLog.continuousAt.tendsto.comp (tendsto_transitionProb_atTop hM a b))
/-- Large-time limit of `S'(t)`: `deriv M.branchEntropy t → 0` as `t → ∞`. -/
theorem tendsto_deriv_branchEntropy_atTop {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) : Tendsto (deriv M.branchEntropy) atTop (𝓝 0) := by
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun _ ht ↦
    (deriv_branchEntropy_eq_of_pos hM (lt_of_lt_of_le zero_lt_one ht)).symm⟩) ?_
  rw [branchEntropyDeriv1_def]
  simpa using (tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_finsetSum Finset.univ fun b _ ↦
    (tendsto_const_nhds.mul (tendsto_deriv_transitionProb_atTop hM a b)).mul
      ((Real.continuousAt_log (M.stationary_pos b).ne').tendsto.comp
        (tendsto_transitionProb_atTop hM a b))).neg
/-- **Lemma `lem:largeSdd` (`Appendix.tex:364-403`)**: `S''(t) → 0` as `t → ∞`. -/
theorem tendsto_deriv_deriv_branchEntropy_atTop {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) :
    Tendsto (fun t : ℝ ↦ deriv (deriv M.branchEntropy) t) atTop (𝓝 0) := by
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun _ ht ↦
    (deriv2_branchEntropy_eq_of_pos hM (lt_of_lt_of_le zero_lt_one ht)).symm⟩) ?_
  rw [branchEntropyDeriv2_def]
  simpa using (tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_finsetSum Finset.univ fun b _ ↦
    (tendsto_const_nhds (x := M.π a)).mul
      (((tendsto_deriv2_transitionProb_atTop hM a b).mul
        ((Real.continuousAt_log (M.stationary_pos b).ne').tendsto.comp
          (tendsto_transitionProb_atTop hM a b))).add
        (((tendsto_deriv_transitionProb_atTop hM a b).pow 2).div
          (tendsto_transitionProb_atTop hM a b) (M.stationary_pos b).ne'))).neg

end LargeTime

/-! ### 3. Small-time asymptotics (`lem:Better0`), scaling, global bounds, and Erratum 3 -/

section SmallTimeAndBounds
variable {α : Type*} [Fintype α]

private noncomputable def rowAbsSum (Q : Matrix α α ℝ) (a : α) : ℝ := ∑ c : α, |Q a c|
private noncomputable def rowAbsSqSum (Q : Matrix α α ℝ) (a : α) : ℝ :=
  ∑ c : α, |Q a c| * rowAbsSum Q c
private lemma rowAbsSum_nonneg (Q : Matrix α α ℝ) (a : α) : 0 ≤ rowAbsSum Q a :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
private lemma rowAbsSqSum_nonneg (Q : Matrix α α ℝ) (a : α) : 0 ≤ rowAbsSqSum Q a :=
  Finset.sum_nonneg fun c _ ↦ mul_nonneg (abs_nonneg _) (rowAbsSum_nonneg Q c)
private lemma abs_deriv_transitionProb_le (M : ReversibleSubstitutionCTMC α) {t : ℝ}
    (ht : 0 ≤ t) (a b : α) : |deriv (fun u : ℝ ↦ M.transitionProb u a b) t| ≤ rowAbsSum M.Q a := by
  rw [deriv_transitionProb_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (M.transitionProb_nonneg ht c b)]
  exact mul_le_of_le_one_right (abs_nonneg _) (M.transitionProb_le_one ht c b)
private lemma abs_deriv2_transitionProb_le (M : ReversibleSubstitutionCTMC α) {t : ℝ}
    (ht : 0 ≤ t) (a b : α) :
    |deriv (deriv (fun u : ℝ ↦ M.transitionProb u a b)) t| ≤ rowAbsSqSum M.Q a := by
  rw [deriv2_transitionProb_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_deriv_transitionProb_le M ht c b) (abs_nonneg _)
private lemma continuous_deriv_transitionProb (M : ReversibleSubstitutionCTMC α) (a b : α) :
    Continuous (fun t : ℝ ↦ deriv (fun u : ℝ ↦ M.transitionProb u a b) t) := by
  rw [show (fun t : ℝ ↦ deriv (fun u : ℝ ↦ M.transitionProb u a b) t) =
      fun t : ℝ ↦ ∑ c : α, M.Q a c * M.transitionProb t c b from
    funext fun t ↦ deriv_transitionProb_eq M t a b]
  exact continuous_finsetSum Finset.univ fun c _ ↦
    continuous_const.mul (M.continuous_transitionProb c b)
private lemma continuous_deriv2_transitionProb (M : ReversibleSubstitutionCTMC α) (a b : α) :
    Continuous (fun t : ℝ ↦ deriv (deriv (fun u : ℝ ↦ M.transitionProb u a b)) t) := by
  rw [show (fun t : ℝ ↦ deriv (deriv (fun u : ℝ ↦ M.transitionProb u a b)) t) =
      fun t : ℝ ↦ ∑ c : α, M.Q a c * deriv (fun u : ℝ ↦ M.transitionProb u c b) t from
    funext fun t ↦ deriv2_transitionProb_eq M t a b]
  exact continuous_finsetSum Finset.univ fun c _ ↦
    continuous_const.mul (continuous_deriv_transitionProb M c b)
private lemma abs_sub_zero_le_mul_of_deriv_le {f f' : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t)
    (hf : ∀ u ∈ Set.Icc 0 t, HasDerivAt f (f' u) u) (hc : Continuous f')
    (hbd : ∀ u ∈ Set.Icc 0 t, |f' u| ≤ C) : |f t - f 0| ≤ C * t := by
  have hftc : (∫ u in (0 : ℝ)..t, f' u) = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hf u (by rwa [Set.uIcc_of_le ht] at hu)) (hc.intervalIntegrable 0 t)
  rw [← hftc]
  have hnorm : |∫ u in (0 : ℝ)..t, f' u| ≤ ∫ u in (0 : ℝ)..t, |f' u| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm ht (f := f')
  have hmono : (∫ u in (0 : ℝ)..t, |f' u|) ≤ ∫ _ in (0 : ℝ)..t, C :=
    intervalIntegral.integral_mono_on ht (hc.abs.intervalIntegrable 0 t)
      intervalIntegrable_const fun u hu ↦ hbd u hu
  exact hnorm.trans (by simpa [mul_comm] using hmono)
private lemma abs_deriv_transitionProb_sub_le (M : ReversibleSubstitutionCTMC α) {t : ℝ}
    (ht : 0 ≤ t) (a b : α) :
    |deriv (fun u : ℝ ↦ M.transitionProb u a b) t - M.Q a b| ≤ rowAbsSqSum M.Q a * t := by
  have hd0 : deriv (fun u : ℝ ↦ M.transitionProb u a b) 0 = M.Q a b := by
    classical rw [deriv_transitionProb_eq]; simp [M.transitionProb_zero]
  rw [← hd0]
  exact abs_sub_zero_le_mul_of_deriv_le ht
    (fun u _ ↦ (hasDerivAt_deriv_transitionProb M u a b).congr_deriv
      (deriv2_transitionProb_eq M u a b).symm)
    (continuous_deriv2_transitionProb M a b) fun u hu ↦ abs_deriv2_transitionProb_le M hu.1 a b
private lemma abs_transitionProb_sub_linear_le [DecidableEq α]
    (M : ReversibleSubstitutionCTMC α) {t : ℝ} (ht : 0 ≤ t) (a b : α) :
    |M.transitionProb t a b - ((if a = b then 1 else 0) + t * M.Q a b)| ≤
      rowAbsSqSum M.Q a * t ^ 2 := by
  set g : ℝ → ℝ := fun s ↦ M.transitionProb s a b - ((if a = b then 1 else 0) + s * M.Q a b)
  have hg0 : g 0 = 0 := by simp [g, M.transitionProb_zero]
  have hle := abs_sub_zero_le_mul_of_deriv_le ht (f := g)
    (f' := fun u ↦ deriv (fun s : ℝ ↦ M.transitionProb s a b) u - M.Q a b)
    (C := rowAbsSqSum M.Q a * t)
    (fun u _ ↦ ((M.hasDerivAt_transitionProb_left u a b).congr_deriv
      (deriv_transitionProb_eq M u a b).symm).sub
      ((((hasDerivAt_id u).mul_const (M.Q a b)).const_add
        (if a = b then (1 : ℝ) else 0)).congr_deriv (one_mul _)))
    ((continuous_deriv_transitionProb M a b).sub continuous_const)
    fun u hu ↦ (abs_deriv_transitionProb_sub_le M hu.1 a b).trans
      (mul_le_mul_of_nonneg_left hu.2 (rowAbsSqSum_nonneg M.Q a))
  rw [hg0, sub_zero] at hle; simpa [g, pow_two, mul_assoc] using hle
/-- Off-diagonal Taylor remainder `P_{ab}(t) - t Q_{ab} = O(t^2)` as `t → 0⁺`. -/
theorem transitionProb_offDiag_isBigO (M : ReversibleSubstitutionCTMC α) {a b : α}
    (hab : a ≠ b) :
    (fun t : ℝ ↦ M.transitionProb t a b - t * M.Q a b) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ 2) := by
  classical
  refine Asymptotics.IsBigO.of_bound (rowAbsSqSum M.Q a) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa [hab, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using
    abs_transitionProb_sub_linear_le M ht.le a b
/-- Diagonal Taylor remainder `P_{aa}(t) - (1 + t Q_{aa}) = O(t^2)` as `t → 0⁺`
(clarifying the `1 - Q_{aa} t` typo in `Appendix.tex:433`). -/
theorem transitionProb_diag_sub_one_add_mul_isBigO (M : ReversibleSubstitutionCTMC α) (a : α) :
    (fun t : ℝ ↦ M.transitionProb t a a - (1 + t * M.Q a a)) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ 2) := by
  classical
  refine Asymptotics.IsBigO.of_bound (rowAbsSqSum M.Q a) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using
    abs_transitionProb_sub_linear_le M ht.le a a
private lemma transitionProb_diag_ge_exp [DecidableEq α] [Nonempty α]
    (M : ReversibleSubstitutionCTMC α) {t : ℝ} (ht : 0 ≤ t) (a : α) :
    Real.exp (-((Matrix.maxDepartureRate M.Q + 1) * t)) ≤ M.transitionProb t a a := by
  set Λ := Matrix.maxDepartureRate M.Q + 1
  have hΛ : 0 ≤ Λ := by linarith [Matrix.maxDepartureRate_nonneg M.isMarkovGenerator.isMetzler]
  simpa [Λ, M.transitionProb_eq_exp_apply] using Matrix.exp_smul_ge_exp_neg_mul_one
    M.isMarkovGenerator hΛ (fun i ↦ by linarith [Matrix.departureRate_le_maxDepartureRate M.Q i])
    ht a a
private lemma transitionProb_offDiag_ge_mul_exp [DecidableEq α] [Nonempty α]
    (M : ReversibleSubstitutionCTMC α) {t : ℝ} (ht : 0 ≤ t) {a b : α} (hab : a ≠ b) :
    Real.exp (-((Matrix.maxDepartureRate M.Q + 1) * t)) * M.Q a b * t ≤
      M.transitionProb t a b := by
  set Λ := Matrix.maxDepartureRate M.Q + 1
  have hΛ : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg M.isMarkovGenerator.isMetzler]
  have hle := le_hasSum (Matrix.hasSum_exp_smul_uniformizedChain_apply M.Q hΛ.ne' t a b) 1
    fun n _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg
      (mul_nonneg hΛ.le ht) n) (Nat.cast_nonneg _)))
      ((Matrix.isStochasticMatrix_uniformizedChain_pow M.isMarkovGenerator hΛ
        (fun i ↦ by linarith [Matrix.departureRate_le_maxDepartureRate M.Q i]) n).nonneg a b)
  rw [← M.transitionProb_eq_exp_apply, pow_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one,
    Matrix.uniformizedChain_of_ne M.Q Λ hab] at hle
  rwa [show Real.exp (-(Λ * t)) * (Λ * t) * (Λ⁻¹ * M.Q a b) =
    Real.exp (-(Λ * t)) * M.Q a b * t by field_simp [hΛ.ne']] at hle
private lemma abs_log_le_two_mul_abs_sub_one {y : ℝ} (hy : 1 / 2 ≤ y) :
    |Real.log y| ≤ 2 * |y - 1| := by
  have hy_pos : 0 < y := by linarith
  rcases le_or_gt 1 y with hy1 | hy1
  · rw [abs_of_nonneg (Real.log_nonneg hy1), abs_of_nonneg (sub_nonneg.mpr hy1)]
    linarith [Real.log_le_sub_one_of_pos hy_pos]
  · rw [abs_of_nonpos (Real.log_nonpos hy_pos.le hy1.le), abs_of_neg (sub_neg.mpr hy1),
      ← Real.log_inv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos)
    have hinv : y⁻¹ - 1 = (1 - y) / y := by field_simp [hy_pos.ne']
    have hdiv : (1 - y) / y ≤ (1 - y) / (1 / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hy
    linarith
private lemma mul_abs_log_le_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : t * |Real.log t| ≤ 1 := by
  rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1), ← Real.log_inv]
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)) ht0.le).trans ?_
  rw [mul_sub, mul_inv_cancel₀ ht0.ne', mul_one]; linarith
private lemma abs_log_transitionProb_le_of_pos [Nonempty α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {T : ℝ} (hT : 0 < T) (a b : α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, |Real.log (M.transitionProb t a b)| ≤ |Real.log t| + B := by
  classical
  set Λ := Matrix.maxDepartureRate M.Q + 1
  have hΛ : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg M.isMarkovGenerator.isMetzler]
  by_cases hab : a = b
  · subst hab; refine ⟨Λ * T, mul_nonneg hΛ.le hT.le, fun t ht ↦ ?_⟩
    have hexp : Real.exp (-(Λ * T)) ≤ Real.exp (-(Λ * t)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2, hΛ])
    have hlow := hexp.trans (transitionProb_diag_ge_exp M ht.1.le a)
    rw [abs_of_nonpos (Real.log_nonpos (M.transitionProb_diag_pos ht.1.le a).le
      (M.transitionProb_le_one ht.1.le a a))]
    have hlog := Real.log_le_log (Real.exp_pos _) hlow; rw [Real.log_exp] at hlog
    linarith [abs_nonneg (Real.log t)]
  · refine ⟨Λ * T + |Real.log (M.Q a b)|, add_nonneg (mul_nonneg hΛ.le hT.le) (abs_nonneg _),
      fun t ht ↦ ?_⟩
    have hq : 0 < M.Q a b := hasPositiveRates_iff.mp hM a b hab
    have hexp : Real.exp (-(Λ * T)) ≤ Real.exp (-(Λ * t)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2, hΛ])
    have hlow : Real.exp (-(Λ * T)) * M.Q a b * t ≤ M.transitionProb t a b :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hq.le) ht.1.le).trans
        (transitionProb_offDiag_ge_mul_exp M ht.1.le hab)
    have hpos := lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos _) hq) ht.1) hlow
    rw [abs_of_nonpos (Real.log_nonpos hpos.le (M.transitionProb_le_one ht.1.le a b))]
    have hlog := Real.log_le_log (mul_pos (mul_pos (Real.exp_pos _) hq) ht.1) hlow
    rw [Real.log_mul (mul_pos (Real.exp_pos _) hq).ne' ht.1.ne',
      Real.log_mul (Real.exp_pos _).ne' hq.ne', Real.log_exp] at hlog
    linarith [neg_le_abs (Real.log (M.Q a b)), neg_le_abs (Real.log t)]
private lemma abs_log_transitionProb_diag_small (M : ReversibleSubstitutionCTMC α) (a : α) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ,
      t ≤ 1 ∧ |Real.log (M.transitionProb t a a)| ≤ C * t := by
  classical
  set C2 := rowAbsSqSum M.Q a; set D := |M.Q a a| + C2
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (rowAbsSqSum_nonneg M.Q a)
  refine ⟨2 * D, 1 / (2 * (D + 1)), mul_nonneg zero_le_two hD, by positivity, fun t ht ↦ ?_⟩
  have ht1 : t ≤ 1 := (ht.2.trans_le (div_le_one_of_le₀ (by linarith) (by positivity))).le
  have hlin := abs_transitionProb_sub_linear_le M ht.1.le a a; simp only [↓reduceIte] at hlin
  have hsq : C2 * t ^ 2 ≤ C2 * t :=
    mul_le_mul_of_nonneg_left (by nlinarith [ht.1]) (rowAbsSqSum_nonneg M.Q a)
  have hdiff : |M.transitionProb t a a - 1| ≤ D * t := by
    have htri := abs_add_le (M.transitionProb t a a - (1 + t * M.Q a a)) (t * M.Q a a)
    rw [show M.transitionProb t a a - (1 + t * M.Q a a) + t * M.Q a a = M.transitionProb t a a - 1
      by ring, abs_mul, abs_of_pos ht.1] at htri; linarith
  have h2 : t * (2 * (D + 1)) < 1 := (lt_div_iff₀ (by positivity : 0 < 2 * (D + 1))).mp ht.2
  have hhalf : 1 / 2 ≤ M.transitionProb t a a :=
    by linarith [(abs_le.mp (hdiff.trans (by nlinarith : D * t ≤ 1 / 2))).1]
  exact ⟨ht1, (abs_log_le_two_mul_abs_sub_one hhalf).trans (by nlinarith)⟩
private lemma offDiag_log_small_bounds {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {a b : α} (hab : a ≠ b) :
    ∃ C_log C_rat δ : ℝ, 0 ≤ C_log ∧ 0 ≤ C_rat ∧ 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ,
      t ≤ 1 ∧ 0 < M.transitionProb t a b ∧
      |Real.log (M.transitionProb t a b)| ≤ |Real.log t| + C_log ∧
      |Real.log (M.transitionProb t a b / (M.Q a b * t))| ≤ C_rat * t := by
  classical
  set q := M.Q a b; have hq : 0 < q := hasPositiveRates_iff.mp hM a b hab
  set C2 := rowAbsSqSum M.Q a; set C_log := |Real.log (q / 2)| + |Real.log (3 * q / 2)|
  set C_rat := 2 * (C2 / q); have hC2 : 0 ≤ C2 := rowAbsSqSum_nonneg M.Q a
  refine ⟨C_log, C_rat, min 1 (q / (2 * (C2 + 1))), by positivity, by positivity,
    lt_min zero_lt_one (div_pos hq (by positivity)), fun t ht ↦ ?_⟩
  have ht0 := ht.1; have ht1 : t ≤ 1 := (ht.2.trans_le (min_le_left _ _)).le
  have h1 : t * (2 * (C2 + 1)) < q :=
    (lt_div_iff₀ (by positivity : 0 < 2 * (C2 + 1))).mp (ht.2.trans_le (min_le_right _ _))
  have hC2t : C2 * t ≤ q / 2 := by nlinarith
  have hrem : |M.transitionProb t a b - t * q| ≤ C2 * t ^ 2 := by
    simpa [hab, q, C2] using abs_transitionProb_sub_linear_le M ht0.le a b
  have hqt : 0 < q * t := mul_pos hq ht0
  have hratio : |M.transitionProb t a b / (q * t) - 1| ≤ (C2 / q) * t := by
    rw [show M.transitionProb t a b / (q * t) - 1 = (M.transitionProb t a b - t * q) / (q * t) by
      field_simp [hqt.ne'], abs_div, abs_of_pos hqt]
    exact (div_le_div_of_nonneg_right hrem hqt.le).trans_eq (by field_simp [hq.ne', ht0.ne'])
  have hle_half : (C2 / q) * t ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hq zero_lt_two]; linarith
  have hr_half : 1 / 2 ≤ M.transitionProb t a b / (q * t) := by
    linarith [(abs_le.mp (hratio.trans hle_half)).1]
  have hp_low : q * t / 2 ≤ M.transitionProb t a b := by
    have h := mul_le_mul_of_nonneg_right hr_half hqt.le
    rw [div_mul_cancel₀ _ hqt.ne'] at h; linarith
  have hp_high : M.transitionProb t a b ≤ 3 * q * t / 2 := by
    have h := mul_le_mul_of_nonneg_right (abs_le.mp (hratio.trans hle_half)).2 hqt.le
    rw [sub_mul, div_mul_cancel₀ _ hqt.ne'] at h; linarith
  have hp_pos : 0 < M.transitionProb t a b := lt_of_lt_of_le (by positivity) hp_low
  have hlog_p : |Real.log (M.transitionProb t a b)| ≤ |Real.log t| + C_log := by
    have hl1 : Real.log (q / 2) + Real.log t ≤ Real.log (M.transitionProb t a b) := by
      rw [← Real.log_mul (by positivity) ht0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    have hl2 : Real.log (M.transitionProb t a b) ≤ Real.log (3 * q / 2) + Real.log t := by
      rw [← Real.log_mul (by positivity) ht0.ne']; exact Real.log_le_log hp_pos (by linarith)
    have hlo : -(|Real.log t| + C_log) ≤ Real.log (M.transitionProb t a b) := by
      linarith [neg_le_abs (Real.log t), neg_le_abs (Real.log (q / 2)),
        abs_nonneg (Real.log (3 * q / 2))]
    have hhi : Real.log (M.transitionProb t a b) ≤ |Real.log t| + C_log := by
      linarith [le_abs_self (Real.log t), le_abs_self (Real.log (3 * q / 2)),
        abs_nonneg (Real.log (q / 2))]
    exact abs_le.mpr ⟨hlo, hhi⟩
  refine ⟨ht1, hp_pos, hlog_p, (abs_log_le_two_mul_abs_sub_one hr_half).trans ?_⟩
  simpa only [C_rat, mul_assoc] using mul_le_mul_of_nonneg_left hratio zero_le_two
private lemma offDiag_mul_log_sub_isBigO [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {a b : α} (hab : a ≠ b) (A B : ℝ → ℝ) {C_rem : ℝ}
    (hC : 0 ≤ C_rem) (hB_nn : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ B t)
    (hrem : ∀ᶠ t : ℝ in 𝓝[>] 0, |A t - M.Q a b * B t| ≤ C_rem * t * B t) :
    (fun t : ℝ ↦ M.π a * A t * Real.log (M.transitionProb t a b) -
        M.π a * M.Q a b * B t * Real.log (M.substitutionRate * t)) =O[𝓝[>] 0] B := by
  set q := M.Q a b; set K := M.substitutionRate
  have hq : 0 < q := hasPositiveRates_iff.mp hM a b hab; have hK : 0 < K := hM.substitutionRate_pos
  obtain ⟨C_log, C_rat, δ, _, hC_rat, hδ, hbd⟩ := offDiag_log_small_bounds hM hab
  refine Asymptotics.IsBigO.of_bound
    (M.π a * (C_rem * (1 + C_log) + q * C_rat + q * |Real.log (q / K)|)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ, hB_nn, hrem] with t ht hBt hrt
  obtain ⟨ht1, hp_pos, hlog_p, hlog_ratio⟩ := hbd t ht
  have hsplit : M.π a * A t * Real.log (M.transitionProb t a b) -
      M.π a * q * B t * Real.log (K * t) =
      M.π a * ((A t - q * B t) * Real.log (M.transitionProb t a b) +
        q * B t * Real.log (M.transitionProb t a b / (q * t)) + q * B t * Real.log (q / K)) := by
    rw [Real.log_div hp_pos.ne' (mul_pos hq ht.1).ne', Real.log_div hq.ne' hK.ne',
      Real.log_mul hq.ne' ht.1.ne', Real.log_mul hK.ne' ht.1.ne']; ring
  have hp1 : |(A t - q * B t) * Real.log (M.transitionProb t a b)| ≤
      C_rem * (1 + C_log) * B t := by
    rw [abs_mul]
    calc |A t - q * B t| * |Real.log (M.transitionProb t a b)|
        ≤ (C_rem * t * B t) * (|Real.log t| + C_log) :=
          mul_le_mul hrt hlog_p (abs_nonneg _) (mul_nonneg (mul_nonneg hC ht.1.le) hBt)
      _ = C_rem * (t * |Real.log t| + t * C_log) * B t := by ring
      _ ≤ C_rem * (1 + 1 * C_log) * B t := by gcongr; exact mul_abs_log_le_one ht.1 ht1
      _ = C_rem * (1 + C_log) * B t := by ring
  have hp2 : |q * B t * Real.log (M.transitionProb t a b / (q * t))| ≤ q * C_rat * B t := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hq.le hBt)]
    exact (mul_le_mul_of_nonneg_left (hlog_ratio.trans (mul_le_mul_of_nonneg_left ht1 hC_rat))
      (mul_nonneg hq.le hBt)).trans_eq (by ring)
  have hp3 : |q * B t * Real.log (q / K)| = q * |Real.log (q / K)| * B t := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hq.le hBt)]; ring
  rw [hsplit]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (M.stationary_pos a), abs_of_nonneg hBt]
  exact (mul_le_mul_of_nonneg_left (((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)).trans (add_le_add (add_le_add hp1 hp2) hp3.le))
    (M.stationary_nonneg a)).trans_eq (by ring)
private lemma neg_sum_sub_rate_mul [DecidableEq α] (M : ReversibleSubstitutionCTMC α)
    (f : α → α → ℝ) (c : ℝ) :
    (-∑ a : α, ∑ b : α, M.π a * f a b) + M.substitutionRate * c =
      -(∑ a : α, M.π a * f a a) -
        ∑ a : α, ∑ b ∈ Finset.univ.erase a, (M.π a * f a b - M.π a * M.Q a b * c) := by
  have hK : M.substitutionRate * c = ∑ a : α, ∑ b ∈ Finset.univ.erase a, M.π a * M.Q a b * c := by
    rw [M.substitutionRate_eq_sum_offDiag, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
  have hsplit (a : α) : ∑ b : α, M.π a * f a b =
      M.π a * f a a + ∑ b ∈ Finset.univ.erase a, M.π a * f a b :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  rw [hK]; simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
private lemma neg_sum_sub_rate_mul_isBigO (M : ReversibleSubstitutionCTMC α)
    (f : ℝ → α → α → ℝ) (c B : ℝ → ℝ) {l : Filter ℝ}
    (hdiag : ∀ a : α, (fun t ↦ M.π a * f t a a) =O[l] B)
    (hoff : ∀ a b : α, a ≠ b → (fun t ↦ M.π a * f t a b - M.π a * M.Q a b * c t) =O[l] B) :
    (fun t ↦ (-∑ a : α, ∑ b : α, M.π a * f t a b) + M.substitutionRate * c t) =O[l] B := by
  classical
  have hs1 := (Asymptotics.IsBigO.sum (s := Finset.univ) fun a _ ↦ hdiag a).neg_left
  have hs2 := Asymptotics.IsBigO.sum (s := Finset.univ) fun a _ ↦
    Asymptotics.IsBigO.sum (s := Finset.univ.erase a) fun b hb ↦
      hoff a b (Finset.ne_of_mem_erase hb).symm
  refine (hs1.sub hs2).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  simp only [Finset.sum_apply]; exact (neg_sum_sub_rate_mul M (f t) (c t)).symm
/-- **Lemma `lem:Better0` (i)** (`Appendix.tex:413` with positive `S(t)` sign):
`S(t) + K t log(K t) = O(K t)` as `t → 0⁺`. -/
theorem branchEntropy_small_time [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) :
    (fun t : ℝ ↦ M.branchEntropy t +
        M.substitutionRate * t * Real.log (M.substitutionRate * t)) =O[𝓝[>] 0]
      (fun t : ℝ ↦ M.substitutionRate * t) := by
  classical
  have hdiag (a : α) : (fun t : ℝ ↦ M.π a * (M.transitionProb t a a *
      Real.log (M.transitionProb t a a))) =O[𝓝[>] 0] (fun t : ℝ ↦ t) := by
    obtain ⟨C, δ, _, hδ, hbd⟩ := abs_log_transitionProb_diag_small M a
    refine Asymptotics.IsBigO.of_bound (M.π a * C) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (M.stationary_pos a),
      abs_of_nonneg (M.transitionProb_nonneg ht.1.le a a), abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (M.transitionProb_le_one ht.1.le a a)
      (hbd t ht).2 (abs_nonneg _) zero_le_one) (M.stationary_nonneg a)).trans_eq (by ring)
  have hoff (a b : α) (hab : a ≠ b) : (fun t : ℝ ↦ M.π a * (M.transitionProb t a b *
      Real.log (M.transitionProb t a b)) -
        M.π a * M.Q a b * (t * Real.log (M.substitutionRate * t))) =O[𝓝[>] 0]
      (fun t : ℝ ↦ t) := by
    simpa only [mul_assoc] using offDiag_mul_log_sub_isBigO hM hab
      (fun t ↦ M.transitionProb t a b) (fun t ↦ t) (rowAbsSqSum_nonneg M.Q a)
      (eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ ht.le)
      (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        simpa [hab, mul_comm t (M.Q a b), pow_two, mul_assoc] using
          abs_transitionProb_sub_linear_le M ht.le a b)
  have hsum := neg_sum_sub_rate_mul_isBigO M
    (fun t a b ↦ M.transitionProb t a b * Real.log (M.transitionProb t a b))
    (fun t ↦ t * Real.log (M.substitutionRate * t)) (fun t ↦ t) hdiag hoff
  refine (hsum.trans ((Asymptotics.isBigO_refl (fun t : ℝ ↦ t) (𝓝[>] 0)).const_mul_right
    hM.substitutionRate_pos.ne')).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  simp only [M.branchEntropy_def t, mul_assoc]
/-- Negative-entropy version of `lem:Better0` (i) matching `Appendix.tex:413` on
`M.expectedLogTransition t = -M.branchEntropy t`. -/
theorem expectedLogTransition_small_time [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) :
    (fun t : ℝ ↦ M.expectedLogTransition t -
        M.substitutionRate * t * Real.log (M.substitutionRate * t)) =O[𝓝[>] 0]
      (fun t : ℝ ↦ M.substitutionRate * t) := by
  rw [show (fun t : ℝ ↦ M.expectedLogTransition t -
      M.substitutionRate * t * Real.log (M.substitutionRate * t)) =
      fun t : ℝ ↦ -(M.branchEntropy t +
        M.substitutionRate * t * Real.log (M.substitutionRate * t)) from funext fun t ↦ by
    rw [M.expectedLogTransition_eq_neg_branchEntropy]; ring]
  exact (branchEntropy_small_time hM).neg_left
/-- Strong `O(1)` bound for the first derivative remainder in `lem:Better0` (ii). -/
theorem deriv_branchEntropy_add_mul_log_isBigO [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) :
    (fun t : ℝ ↦ deriv M.branchEntropy t +
        M.substitutionRate * Real.log (M.substitutionRate * t)) =O[𝓝[>] 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  classical
  have hdiag (a : α) : (fun t : ℝ ↦ M.π a * (deriv (fun u : ℝ ↦ M.transitionProb u a a) t *
      Real.log (M.transitionProb t a a))) =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    obtain ⟨C, δ, hC, hδ, hbd⟩ := abs_log_transitionProb_diag_small M a
    refine Asymptotics.IsBigO.of_bound (M.π a * rowAbsSum M.Q a * C) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    obtain ⟨ht1, hlog⟩ := hbd t ht
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_mul, abs_mul, abs_of_pos (M.stationary_pos a)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_deriv_transitionProb_le M ht.1.le a a)
      (hlog.trans (mul_le_mul_of_nonneg_left ht1 hC)) (abs_nonneg _)
      (rowAbsSum_nonneg M.Q a)) (M.stationary_nonneg a)).trans_eq (by ring)
  have hoff (a b : α) (hab : a ≠ b) : (fun t : ℝ ↦ M.π a *
      (deriv (fun u : ℝ ↦ M.transitionProb u a b) t * Real.log (M.transitionProb t a b)) -
      M.π a * M.Q a b * Real.log (M.substitutionRate * t)) =O[𝓝[>] 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [mul_one, mul_assoc] using offDiag_mul_log_sub_isBigO hM hab
      (fun t ↦ deriv (fun u : ℝ ↦ M.transitionProb u a b) t) (fun _ ↦ 1)
      (rowAbsSqSum_nonneg M.Q a) (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
      (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        simpa only [mul_one] using abs_deriv_transitionProb_sub_le M ht.le a b)
  have hsum := neg_sum_sub_rate_mul_isBigO M
    (fun t a b ↦ deriv (fun u : ℝ ↦ M.transitionProb u a b) t * Real.log (M.transitionProb t a b))
    (fun t ↦ Real.log (M.substitutionRate * t)) (fun _ ↦ (1 : ℝ)) hdiag hoff
  refine hsum.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [deriv_branchEntropy_eq_of_pos hM ht, branchEntropyDeriv1_apply]
  simp only [mul_assoc]
private lemma tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [mul_zero] at h0
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
    (eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ mul_pos hc ht)
/-- **Lemma `lem:Better0` (ii)** (`Appendix.tex:416` with positive `S(t)` sign):
`S'(t) + K log(K t) = o(K log(K t))` as `t → 0⁺`. -/
theorem deriv_branchEntropy_small_time [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) :
    (fun t : ℝ ↦ deriv M.branchEntropy t +
        M.substitutionRate * Real.log (M.substitutionRate * t)) =o[𝓝[>] 0]
      (fun t : ℝ ↦ M.substitutionRate * Real.log (M.substitutionRate * t)) := by
  have hK := hM.substitutionRate_pos
  have hlog_abs : Tendsto (fun t : ℝ ↦ M.substitutionRate * |Real.log (M.substitutionRate * t)|)
      (𝓝[>] 0) atTop :=
    ((tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp
      (tendsto_const_mul_nhdsGT_zero hK)).const_mul_atTop hK
  have ho : (fun _ : ℝ ↦ (1 : ℝ)) =o[𝓝[>] 0]
      (fun t : ℝ ↦ M.substitutionRate * Real.log (M.substitutionRate * t)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have hinv : Tendsto (fun t : ℝ ↦
          (M.substitutionRate * |Real.log (M.substitutionRate * t)|)⁻¹) (𝓝[>] 0) (𝓝 0) :=
        hlog_abs.inv_tendsto_atTop
      simpa only [Real.norm_eq_abs, one_div, abs_inv, abs_mul, abs_of_pos hK] using hinv
    · filter_upwards [hlog_abs.eventually_gt_atTop 0] with t ht h0
      rcases mul_eq_zero.mp h0 with hK0 | hlog0
      · exact absurd hK0 hK.ne'
      · simp [hlog0] at ht
  exact (deriv_branchEntropy_add_mul_log_isBigO hM).trans_isLittleO ho
private lemma abs_sum_mul_log_le (M : ReversibleSubstitutionCTMC α) {t : ℝ} (g : α → α → ℝ)
    (C : α → ℝ) (B : α → α → ℝ) (hC : ∀ a, 0 ≤ C a) (hg : ∀ a b, |g a b| ≤ C a)
    (hB : ∀ a b, |Real.log (M.transitionProb t a b)| ≤ |Real.log t| + B a b) :
    |-∑ a : α, ∑ b : α, M.π a * g a b * Real.log (M.transitionProb t a b)| ≤
      (∑ a : α, ∑ _b : α, M.π a * C a) * |Real.log t| +
        ∑ a : α, ∑ b : α, M.π a * C a * B a b := by
  rw [abs_neg]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : α, |∑ b : α, M.π a * g a b * Real.log (M.transitionProb t a b)|
      ≤ ∑ a : α, ∑ b : α, |M.π a * g a b * Real.log (M.transitionProb t a b)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : α, ∑ b : α, M.π a * C a * (|Real.log t| + B a b) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_pos (M.stationary_pos a)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hg a b) (M.stationary_nonneg a)) (hB a b)
          (abs_nonneg _) (mul_nonneg (M.stationary_nonneg a) (hC a))
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
/-- Explicit bound on `(0, T]` for `|S'(t)| ≤ A * |log t| + B` (used by `BMEApproximation`). -/
theorem abs_deriv_branchEntropy_le_of_pos {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {T : ℝ} (hT : 0 < T) :
    ∃ A B : ℝ, ∀ t ∈ Set.Ioc 0 T, |deriv M.branchEntropy t| ≤ A * |Real.log t| + B := by
  classical
  have : Nonempty α := M.nonempty
  choose B_ab _ hB_ab using fun a b : α ↦ abs_log_transitionProb_le_of_pos hM hT a b
  refine ⟨∑ a : α, ∑ _b : α, M.π a * rowAbsSum M.Q a,
    ∑ a : α, ∑ b : α, M.π a * rowAbsSum M.Q a * B_ab a b, fun t ht ↦ ?_⟩
  rw [deriv_branchEntropy_eq_of_pos hM ht.1, branchEntropyDeriv1_apply]
  exact abs_sum_mul_log_le M (fun a b ↦ deriv (fun u : ℝ ↦ M.transitionProb u a b) t)
    (rowAbsSum M.Q) B_ab (rowAbsSum_nonneg M.Q)
    (fun _ _ ↦ abs_deriv_transitionProb_le M ht.1.le _ _) (fun a b ↦ hB_ab a b t ht)
/-- `deriv M.branchEntropy` is interval-integrable on `[0, T]` for all `T ≥ 0`. -/
theorem intervalIntegrable_deriv_branchEntropy {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (deriv M.branchEntropy) volume 0 T := by
  rcases hT.eq_or_lt with rfl | hTpos
  · exact IntervalIntegrable.refl
  obtain ⟨A, B, hAB⟩ := abs_deriv_branchEntropy_le_of_pos hM hTpos
  have hint_bd : IntervalIntegrable (fun t : ℝ ↦ A * |Real.log t| + B) volume 0 T :=
    (intervalIntegral.intervalIntegrable_log'.abs.const_mul A).add intervalIntegrable_const
  have hcont : ContinuousOn (deriv M.branchEntropy) (Set.Ioc 0 T) := by
    refine ContinuousOn.congr ?_ (fun t ht ↦ deriv_branchEntropy_eq_of_pos hM ht.1)
    rw [branchEntropyDeriv1_def]
    exact (continuousOn_finsetSum Finset.univ fun a _ ↦
      continuousOn_finsetSum Finset.univ fun b _ ↦
        (continuousOn_const.mul (continuous_deriv_transitionProb M a b).continuousOn).mul
          (Real.continuousOn_log.comp (M.continuous_transitionProb a b).continuousOn
            (s := Set.Ioc 0 T) fun t ht ↦ (hM.transitionProb_pos ht.1 a b).ne')).neg
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hint_bd ⊢
  exact hint_bd.mono' (hcont.aestronglyMeasurable measurableSet_Ioc)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        simpa [Real.norm_eq_abs] using hAB t ht)
private lemma abs_offDiag_deriv_sq_div_sub_le [DecidableEq α] [Nonempty α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {T : ℝ} (hT : 0 < T)
    {a b : α} (hab : a ≠ b) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    |deriv (fun u : ℝ ↦ M.transitionProb u a b) t ^ 2 / M.transitionProb t a b - M.Q a b / t| ≤
      (3 * M.Q a b * rowAbsSqSum M.Q a + rowAbsSqSum M.Q a ^ 2 * T) /
        (Real.exp (-((Matrix.maxDepartureRate M.Q + 1) * T)) * M.Q a b) := by
  set Λ := Matrix.maxDepartureRate M.Q + 1
  have hq : 0 < M.Q a b := hasPositiveRates_iff.mp hM a b hab
  have hp_pos := hM.transitionProb_pos ht0 a b
  have hlow : Real.exp (-(Λ * T)) * M.Q a b * t ≤ M.transitionProb t a b :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      nlinarith [Matrix.maxDepartureRate_nonneg M.isMarkovGenerator.isMetzler])) hq.le)
      ht0.le).trans (transitionProb_offDiag_ge_mul_exp M ht0.le hab)
  have hd_sub := abs_deriv_transitionProb_sub_le M ht0.le a b
  have hp_sub : |M.transitionProb t a b - t * M.Q a b| ≤ rowAbsSqSum M.Q a * t ^ 2 := by
    simpa [hab] using abs_transitionProb_sub_linear_le M ht0.le a b
  set δ1 := deriv (fun u : ℝ ↦ M.transitionProb u a b) t - M.Q a b
  set δ2 := M.transitionProb t a b - t * M.Q a b
  have hnum_le : |t * deriv (fun u : ℝ ↦ M.transitionProb u a b) t ^ 2 -
      M.Q a b * M.transitionProb t a b| ≤
      (3 * M.Q a b * rowAbsSqSum M.Q a + rowAbsSqSum M.Q a ^ 2 * T) * t ^ 2 := by
    rw [show t * deriv (fun u : ℝ ↦ M.transitionProb u a b) t ^ 2 -
        M.Q a b * M.transitionProb t a b =
      2 * M.Q a b * t * δ1 + t * δ1 ^ 2 - M.Q a b * δ2 by dsimp only [δ1, δ2]; ring]
    have h1 : |2 * M.Q a b * t * δ1| ≤ 2 * M.Q a b * rowAbsSqSum M.Q a * t ^ 2 := by
      rw [abs_mul, abs_of_pos (mul_pos (mul_pos zero_lt_two hq) ht0)]
      nlinarith [hd_sub, mul_pos hq ht0]
    have h2 : |t * δ1 ^ 2| ≤ rowAbsSqSum M.Q a ^ 2 * T * t ^ 2 := by
      rw [abs_mul, abs_of_pos ht0, abs_sq, ← sq_abs δ1]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hd_sub 2
      nlinarith [sq_nonneg (rowAbsSqSum M.Q a), sq_nonneg t]
    have h3 : |M.Q a b * δ2| ≤ M.Q a b * rowAbsSqSum M.Q a * t ^ 2 := by
      rw [abs_mul, abs_of_pos hq]; exact (mul_le_mul_of_nonneg_left hp_sub hq.le).trans_eq (by ring)
    exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  rw [show deriv (fun u : ℝ ↦ M.transitionProb u a b) t ^ 2 / M.transitionProb t a b -
      M.Q a b / t =
      (t * deriv (fun u : ℝ ↦ M.transitionProb u a b) t ^ 2 -
        M.Q a b * M.transitionProb t a b) / (M.transitionProb t a b * t) by
      field_simp [hp_pos.ne', ht0.ne'], abs_div, abs_of_pos (mul_pos hp_pos ht0)]
  have hC2_nn := rowAbsSqSum_nonneg M.Q a
  exact (div_le_div₀ (by positivity) hnum_le
    (mul_pos (mul_pos (Real.exp_pos _) hq) (sq_pos_of_pos ht0)) (by nlinarith)).trans_eq
    (by field_simp [ht0.ne'])
/-- Explicit bound on `(0, T]` for `|S''(t) + K / t| ≤ A * |log t| + B` (`BMEApproximation`). -/
theorem abs_deriv2_branchEntropy_add_div_le {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {T : ℝ} (hT : 0 < T) :
    ∃ A B : ℝ, ∀ t ∈ Set.Ioc 0 T,
      |deriv (deriv M.branchEntropy) t + M.substitutionRate / t| ≤ A * |Real.log t| + B := by
  classical
  have : Nonempty α := M.nonempty; set Λ := Matrix.maxDepartureRate M.Q + 1
  have hΛnn : 0 ≤ Λ := by linarith [Matrix.maxDepartureRate_nonneg M.isMarkovGenerator.isMetzler]
  choose B_ab _ hB_ab using fun a b : α ↦ abs_log_transitionProb_le_of_pos hM hT a b
  let Bdiag (a : α) := rowAbsSum M.Q a ^ 2 * Real.exp (Λ * T)
  let Boff (a b : α) :=
    (3 * M.Q a b * rowAbsSqSum M.Q a + rowAbsSqSum M.Q a ^ 2 * T) / (Real.exp (-(Λ * T)) * M.Q a b)
  set A := ∑ a : α, ∑ _b : α, M.π a * rowAbsSqSum M.Q a
  refine ⟨A, (∑ a : α, ∑ b : α, M.π a * rowAbsSqSum M.Q a * B_ab a b) +
    (∑ a : α, M.π a * Bdiag a) + ∑ a : α, ∑ b ∈ Finset.univ.erase a, M.π a * Boff a b,
    fun t ht ↦ ?_⟩
  rw [deriv2_branchEntropy_eq_of_pos hM ht.1]
  have hsplit_eq : branchEntropyDeriv2 M t + M.substitutionRate / t =
      (-∑ a : α, ∑ b : α, M.π a * deriv (deriv (fun u : ℝ ↦ M.transitionProb u a b)) t *
          Real.log (M.transitionProb t a b)) -
        (∑ a : α, M.π a * (deriv (fun u : ℝ ↦ M.transitionProb u a a) t ^ 2 /
          M.transitionProb t a a)) -
        ∑ a : α, ∑ b ∈ Finset.univ.erase a, M.π a *
          (deriv (fun u : ℝ ↦ M.transitionProb u a b) t ^ 2 / M.transitionProb t a b -
            M.Q a b / t) := by
    have hneg := neg_sum_sub_rate_mul M
      (fun a b ↦ deriv (fun u : ℝ ↦ M.transitionProb u a b) t ^ 2 / M.transitionProb t a b) t⁻¹
    rw [branchEntropyDeriv2_apply]
    simp only [mul_add, mul_assoc, div_eq_mul_inv, Finset.sum_add_distrib, neg_add] at hneg ⊢
    have herr : ∑ a : α, ∑ b ∈ Finset.univ.erase a, (M.π a * (deriv (fun u : ℝ ↦
        M.transitionProb u a b) t ^ 2 * (M.transitionProb t a b)⁻¹) - M.π a * (M.Q a b * t⁻¹)) =
        ∑ a : α, ∑ b ∈ Finset.univ.erase a, M.π a *
          (deriv (fun u : ℝ ↦ M.transitionProb u a b) t ^ 2 * (M.transitionProb t a b)⁻¹ -
            M.Q a b * t⁻¹) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← herr]; linarith
  rw [hsplit_eq]
  have hpart1 := abs_sum_mul_log_le M
    (fun a b ↦ deriv (deriv (fun u : ℝ ↦ M.transitionProb u a b)) t) (rowAbsSqSum M.Q) B_ab
    (rowAbsSqSum_nonneg M.Q) (fun _ _ ↦ abs_deriv2_transitionProb_le M ht.1.le _ _)
    (fun a b ↦ hB_ab a b t ht)
  have hpart2 : |∑ a : α, M.π a * (deriv (fun u : ℝ ↦ M.transitionProb u a a) t ^ 2 /
      M.transitionProb t a a)| ≤ ∑ a : α, M.π a * Bdiag a := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    have hexp : Real.exp (-(Λ * T)) ≤ Real.exp (-(Λ * t)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2, hΛnn])
    have hlow := hexp.trans (transitionProb_diag_ge_exp M ht.1.le a)
    rw [abs_mul, abs_div, abs_pow, abs_of_pos (M.stationary_pos a),
      abs_of_pos (M.transitionProb_diag_pos ht.1.le a)]
    refine mul_le_mul_of_nonneg_left ((div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _)
      (abs_deriv_transitionProb_le M ht.1.le a a) 2) (Real.exp_pos _) hlow).trans_eq ?_)
      (M.stationary_nonneg a)
    dsimp only [Bdiag]; rw [Real.exp_neg, div_inv_eq_mul]
  have hpart3 : |∑ a : α, ∑ b ∈ Finset.univ.erase a, M.π a *
      (deriv (fun u : ℝ ↦ M.transitionProb u a b) t ^ 2 / M.transitionProb t a b - M.Q a b / t)| ≤
      ∑ a : α, ∑ b ∈ Finset.univ.erase a, M.π a * Boff a b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_))
    rw [abs_mul, abs_of_pos (M.stationary_pos a)]
    exact mul_le_mul_of_nonneg_left
      (abs_offDiag_deriv_sq_div_sub_le hM hT (Finset.ne_of_mem_erase hb).symm ht.1 ht.2)
      (M.stationary_nonneg a)
  exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hpart1 hpart2))
    hpart3)).trans (by linarith)
/-- `O(|log t| + 1)` remainder bound for `S''(t) + K / t` as `t → 0⁺`. -/
theorem deriv_deriv_branchEntropy_add_div_isBigO
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) :
    (fun t : ℝ ↦ deriv (deriv M.branchEntropy) t + M.substitutionRate / t) =O[𝓝[>] 0]
      (fun t : ℝ ↦ |Real.log t| + 1) := by
  obtain ⟨A, B, hAB⟩ := abs_deriv2_branchEntropy_add_div_le hM zero_lt_one
  refine Asymptotics.IsBigO.of_bound (max A B) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  simp only [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < |Real.log t| + 1)]
  calc |deriv (deriv M.branchEntropy) t + M.substitutionRate / t|
      ≤ A * |Real.log t| + B := hAB t ⟨ht.1, ht.2.le⟩
    _ ≤ max A B * |Real.log t| + max A B :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left A B) (abs_nonneg _)) (le_max_right A B)
    _ = max A B * (|Real.log t| + 1) := by ring
/-- **Lemma `lem:Better0` (iii)** (`Appendix.tex:420` with positive `S(t)` sign):
`S''(t) + K / t = o(K / t)` as `t → 0⁺`. -/
theorem deriv_deriv_branchEntropy_small_time [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) :
    (fun t : ℝ ↦ deriv (deriv M.branchEntropy) t + M.substitutionRate / t) =o[𝓝[>] 0]
      (fun t : ℝ ↦ M.substitutionRate / t) := by
  have hK := hM.substitutionRate_pos
  have habs : Tendsto (fun t : ℝ ↦ |t * Real.log t|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).abs.tendsto.mono_left
      nhdsWithin_le_nhds
  have hmul_log : Tendsto (fun t : ℝ ↦ t * |Real.log t|) (𝓝[>] 0) (𝓝 0) :=
    habs.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by rw [abs_mul, abs_of_pos ht])
  have htend : Tendsto (fun t : ℝ ↦ (|Real.log t| + 1) / (M.substitutionRate / t)) (𝓝[>] 0)
      (𝓝 0) := by
    rw [show (fun t : ℝ ↦ (|Real.log t| + 1) / (M.substitutionRate / t)) =
        fun t : ℝ ↦ (t * |Real.log t| + t) / M.substitutionRate from funext fun _ ↦ by field_simp]
    simpa using (hmul_log.add
      (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).div_const
      M.substitutionRate
  have ho : (fun t : ℝ ↦ |Real.log t| + 1) =o[𝓝[>] 0] (fun t : ℝ ↦ M.substitutionRate / t) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · simpa [Real.norm_eq_abs] using htend
    · filter_upwards [self_mem_nhdsWithin] with t ht h0; exact absurd h0 (div_pos hK ht).ne'
  exact (deriv_deriv_branchEntropy_add_div_isBigO hM).trans_isLittleO ho
/-- Uniform global bound on `|S''(t)|` for `t ≥ k₀ > 0` (`Appendix.tex:80`, used in `th:bme`). -/
theorem abs_deriv2_branchEntropy_le_of_ge {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ∃ B₀ : ℝ, ∀ t : ℝ, k₀ ≤ t → |deriv (deriv M.branchEntropy) t| ≤ B₀ := by
  obtain ⟨T, hT⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_deriv_deriv_branchEntropy_atTop hM)) 1 zero_lt_one
  have hcont : ContinuousOn (branchEntropyDeriv2 M) (Set.Icc k₀ (max k₀ T)) := by
    rw [branchEntropyDeriv2_def]
    refine (continuousOn_finsetSum Finset.univ fun a _ ↦
      continuousOn_finsetSum Finset.univ fun b _ ↦ ?_).neg
    have hpos : ∀ t ∈ Set.Icc k₀ (max k₀ T), M.transitionProb t a b ≠ 0 :=
      fun _ ht ↦ (hM.transitionProb_pos (lt_of_lt_of_le hk₀ ht.1) a b).ne'
    exact continuousOn_const.mul
      (((continuous_deriv2_transitionProb M a b).continuousOn.mul
        (Real.continuousOn_log.comp (M.continuous_transitionProb a b).continuousOn hpos)).add
        (((continuous_deriv_transitionProb M a b).pow 2).continuousOn.div
          (M.continuous_transitionProb a b).continuousOn hpos))
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max B₁ 1, fun t ht ↦ ?_⟩
  rcases le_total t (max k₀ T) with hle | hge
  · rw [deriv2_branchEntropy_eq_of_pos hM (lt_of_lt_of_le hk₀ ht)]
    exact (by simpa [Real.norm_eq_abs] using hB₁ t ⟨ht, hle⟩ :
      |branchEntropyDeriv2 M t| ≤ B₁).trans (le_max_left _ _)
  · exact (by simpa [Real.dist_eq] using hT t ((le_max_right k₀ T).trans hge) :
      |deriv (deriv M.branchEntropy) t| < 1).le.trans (le_max_right _ _)
/-- First derivative scaling identity: `(M.scale c hc).branchEntropy' t = c * S'(c * t)`. -/
theorem deriv_branchEntropy_scale (M : ReversibleSubstitutionCTMC α) {c : ℝ} (hc : 0 < c)
    (t : ℝ) : deriv (M.scale c hc.le).branchEntropy t = c * deriv M.branchEntropy (c * t) := by
  rw [show (M.scale c hc.le).branchEntropy = fun u : ℝ ↦ M.branchEntropy (c * u) from
    funext (M.branchEntropy_scale c hc.le)]
  simpa [smul_eq_mul] using deriv_comp_mul_left c M.branchEntropy t
/-- Second derivative scaling identity: `(M.scale c hc).branchEntropy'' t = c^2 * S''(c * t)`. -/
theorem deriv2_branchEntropy_scale (M : ReversibleSubstitutionCTMC α) {c : ℝ} (hc : 0 < c)
    (t : ℝ) :
    deriv (deriv (M.scale c hc.le).branchEntropy) t =
      c ^ 2 * deriv (deriv M.branchEntropy) (c * t) := by
  rw [show (M.scale c hc.le).branchEntropy = fun u : ℝ ↦ M.branchEntropy (c * u) from
    funext (M.branchEntropy_scale c hc.le)]
  simpa [smul_eq_mul] using TauCeti.deriv_deriv_comp_mul_left c M.branchEntropy t
/-- Scaled `lem:Better0` (i) along any filter where `c * τ / θ → 0⁺` (`Appendix.tex:411-413`). -/
theorem branchEntropy_scale_small_time [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {ι : Type*} {l : Filter ι} {c θ τ : ι → ℝ}
    (hc : ∀ x, 0 ≤ c x) (hu : Tendsto (fun x : ι ↦ c x * τ x / θ x) l (𝓝[>] 0)) :
    (fun x : ι ↦ (M.scale (c x) (hc x)).branchEntropy (τ x / θ x) +
        (M.scale (c x) (hc x)).substitutionRate * (τ x / θ x) *
          Real.log ((M.scale (c x) (hc x)).substitutionRate * (τ x / θ x))) =O[l]
      (fun x : ι ↦ (M.scale (c x) (hc x)).substitutionRate * (τ x / θ x)) := by
  refine ((branchEntropy_small_time hM).comp_tendsto hu).congr'
    (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · simp only [Function.comp_apply, M.branchEntropy_scale, M.scale_substitutionRate]
    rw [show c x * (τ x / θ x) = c x * τ x / θ x by ring,
      show M.substitutionRate * (c x * τ x / θ x) = c x * M.substitutionRate * (τ x / θ x) by ring]
  · simp only [Function.comp_apply, M.scale_substitutionRate]; ring
/-- Scaled `lem:Better0` (ii) along any filter where `c * τ / θ → 0⁺` (`Appendix.tex:411-416`). -/
theorem deriv_branchEntropy_scale_small_time [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {ι : Type*} {l : Filter ι} {c θ τ : ι → ℝ}
    (hc : ∀ x, 0 ≤ c x) (hc_pos : ∀ᶠ x in l, 0 < c x)
    (hu : Tendsto (fun x : ι ↦ c x * τ x / θ x) l (𝓝[>] 0)) :
    (fun x : ι ↦ deriv (M.scale (c x) (hc x)).branchEntropy (τ x / θ x) +
        (M.scale (c x) (hc x)).substitutionRate *
          Real.log ((M.scale (c x) (hc x)).substitutionRate * (τ x / θ x))) =o[l]
      (fun x : ι ↦ (M.scale (c x) (hc x)).substitutionRate *
        Real.log ((M.scale (c x) (hc x)).substitutionRate * (τ x / θ x))) := by
  refine ((Asymptotics.isBigO_refl c l).mul_isLittleO
    ((deriv_branchEntropy_small_time hM).comp_tendsto hu)).congr' ?_
    (Eventually.of_forall fun x ↦ ?_)
  · filter_upwards [hc_pos] with x hcx
    simp only [Function.comp_apply, deriv_branchEntropy_scale M hcx, M.scale_substitutionRate]
    rw [show M.substitutionRate * (c x * τ x / θ x) =
      c x * M.substitutionRate * (τ x / θ x) by ring,
      show c x * (τ x / θ x) = c x * τ x / θ x by ring]; ring
  · simp only [Function.comp_apply, M.scale_substitutionRate]
    rw [show M.substitutionRate * (c x * τ x / θ x) =
      c x * M.substitutionRate * (τ x / θ x) by ring]; ring
/-- Scaled `lem:Better0` (iii) along any filter where `c * τ / θ → 0⁺` (`Appendix.tex:411-420`). -/
theorem deriv2_branchEntropy_scale_small_time [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {ι : Type*} {l : Filter ι} {c θ τ : ι → ℝ}
    (hc : ∀ x, 0 ≤ c x) (hc_pos : ∀ᶠ x in l, 0 < c x)
    (hu : Tendsto (fun x : ι ↦ c x * τ x / θ x) l (𝓝[>] 0)) :
    (fun x : ι ↦ deriv (deriv (M.scale (c x) (hc x)).branchEntropy) (τ x / θ x) +
        (M.scale (c x) (hc x)).substitutionRate / (τ x / θ x)) =o[l]
      (fun x : ι ↦ (M.scale (c x) (hc x)).substitutionRate / (τ x / θ x)) := by
  refine ((Asymptotics.isBigO_refl (fun x : ι ↦ c x ^ 2) l).mul_isLittleO
    ((deriv_deriv_branchEntropy_small_time hM).comp_tendsto hu)).congr' ?_ ?_
  · filter_upwards [hc_pos] with x hcx
    simp only [Function.comp_apply, deriv2_branchEntropy_scale M hcx, M.scale_substitutionRate]
    rw [show c x * (τ x / θ x) = c x * τ x / θ x by ring]; field_simp [hcx.ne']
  · filter_upwards [hc_pos] with x hcx
    simp only [Function.comp_apply, M.scale_substitutionRate]; field_simp [hcx.ne']
/-- Pointwise sign opposition explaining Erratum 3: for `0 < t` with `K * t < 1`,
`0 < M.branchEntropy t` whereas `K * t * Real.log (K * t) < 0`. -/
theorem branchEntropy_pos_and_mul_log_neg [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {t : ℝ} (ht : 0 < t) (hKt : M.substitutionRate * t < 1) :
    0 < M.branchEntropy t ∧ M.substitutionRate * t * Real.log (M.substitutionRate * t) < 0 := by
  have hpos := mul_pos hM.substitutionRate_pos ht
  exact ⟨hM.branchEntropy_pos ht, mul_neg_of_pos_of_neg hpos (Real.log_neg hpos hKt)⟩
/-- **Erratum 3 Sign Disproof (`Appendix.tex:413, 437`)**: under the positive branch-entropy
convention `S(t) = M.branchEntropy t ≥ 0`, `S(t)` cannot satisfy `S(t) = K*t*log(K*t) + O(K*t)`
without the minus sign. -/
theorem lemBetter0_appendix_sign_disproof [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) :
    ¬ ((fun t : ℝ ↦ M.branchEntropy t -
        M.substitutionRate * t * Real.log (M.substitutionRate * t)) =O[𝓝[>] 0]
      (fun t : ℝ ↦ M.substitutionRate * t)) := by
  intro hO; have hK := hM.substitutionRate_pos; obtain ⟨C, hC⟩ := hO.bound
  have hev_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, M.substitutionRate * t < 1 :=
    eventually_of_mem (Ioo_mem_nhdsGT (div_pos zero_lt_one hK)) fun _ ht ↦
      by linarith [(lt_div_iff₀' hK).mp ht.2]
  have hev_log : ∀ᶠ t : ℝ in 𝓝[>] 0, |Real.log (M.substitutionRate * t)| > C :=
    ((tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp
      (tendsto_const_mul_nhdsGT_zero hK)).eventually (eventually_gt_atTop C)
  obtain ⟨t, ht_pos, ht1, ht_C, hbd⟩ := ((eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ ht).and
    (hev_lt.and (hev_log.and hC))).exists
  obtain ⟨hS_pos, hlog_neg⟩ := branchEntropy_pos_and_mul_log_neg hM ht_pos ht1
  have hKt_pos := mul_pos hK ht_pos
  have hlow : M.substitutionRate * t * |Real.log (M.substitutionRate * t)| <
      ‖M.branchEntropy t - M.substitutionRate * t * Real.log (M.substitutionRate * t)‖ := by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (lt_trans hlog_neg hS_pos)),
      abs_of_neg (Real.log_neg hKt_pos ht1)]; linarith
  have hup : ‖M.branchEntropy t - M.substitutionRate * t * Real.log (M.substitutionRate * t)‖ ≤
      C * (M.substitutionRate * t) := by
    simpa [Real.norm_eq_abs, abs_of_pos hK, abs_of_pos ht_pos] using hbd
  nlinarith [hKt_pos]
/-- Non-vacuity witness: the 2-state Jukes–Cantor model (`μ = 1`) has strictly positive rates. -/
theorem jukesCantorBool_hasPositiveRates :
    (jukesCantorModel Bool 1 zero_le_one).HasPositiveRates :=
  jukesCantorModel_hasPositiveRates Bool zero_lt_one
/-- Pointwise diagonal sign witness (`Appendix.tex:433`): on `jukesCantorModel Bool 1`,
`P_{aa}(t) < 1 - Q_{aa} t` for all `t > 0` (since `Q_{aa} = -1 < 0`). -/
theorem jukesCantor_transitionProb_diag_lt_one_sub_mul {t : ℝ} (ht : 0 < t) :
    (jukesCantorModel Bool 1 zero_le_one).transitionProb t true true <
      1 - (jukesCantorModel Bool 1 zero_le_one).Q true true * t := by
  have hp := (jukesCantorModel Bool 1 zero_le_one).transitionProb_le_one ht.le true true
  have hq : (jukesCantorModel Bool 1 zero_le_one).Q true true = -1 := by
    simp [jukesCantorModel_Q_diag]; norm_num
  rw [hq]; linarith
/-- **Erratum 3 Diagonal Sign Disproof (`Appendix.tex:433`)**: on `jukesCantorModel Bool 1`,
`P_{aa}(t) - (1 - Q_{aa} t) ≠ O(t^2)` as `t → 0⁺` (the true expansion is `1 + Q_{aa} t + O(t^2)`).
-/
theorem transitionProb_diag_sub_one_sub_mul_not_isBigO_jukesCantor :
    ¬ ((fun t : ℝ ↦ (jukesCantorModel Bool 1 zero_le_one).transitionProb t true true -
        (1 - (jukesCantorModel Bool 1 zero_le_one).Q true true * t)) =O[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ 2)) := by
  intro hO; set M := jukesCantorModel Bool 1 zero_le_one
  have hsub := (transitionProb_diag_sub_one_add_mul_isBigO M true).sub hO
  have hq : M.Q true true = -1 := by simp [M, jukesCantorModel_Q_diag]; norm_num
  rw [show (fun t : ℝ ↦ (M.transitionProb t true true - (1 + t * M.Q true true)) -
      (M.transitionProb t true true - (1 - M.Q true true * t))) = fun t : ℝ ↦ 2 * t from
    funext fun t ↦ by rw [hq]; ring] at hsub
  obtain ⟨C, hC⟩ := hsub.bound
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 / (|C| + 1) :=
    eventually_of_mem (Ioo_mem_nhdsGT (by positivity)) fun _ ht ↦ ht.2
  obtain ⟨t, ht0, htC, hbd⟩ := ((eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ ht).and
    (hev.and hC)).exists
  have htpos : 0 < t := ht0
  have h1 : 2 * t ≤ C * t ^ 2 := by
    simpa [Real.norm_eq_abs, abs_of_pos htpos, abs_of_nonneg (sq_nonneg t)] using hbd
  have h2 : 2 ≤ C * t := by nlinarith [htpos]
  have h3 : C * t ≤ |C| * (1 / (|C| + 1)) :=
    mul_le_mul (le_abs_self C) htC.le htpos.le (abs_nonneg C)
  have h4 : |C| * (1 / (|C| + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]; linarith [abs_nonneg C]
  linarith

end SmallTimeAndBounds

end Papers.arxiv_2502_04067

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón, "Reciprocal
   relationship between detectability and observability in a non-uniform setting",
   arXiv:2512.13589v1, https://arxiv.org/abs/2512.13589. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13589.Uniform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Uniform Controllability, Observability, and Kalman Condition

Formalization of Section 3 of Ignacio Huerta and Pablo Monzón, *"Reciprocal relationship between
detectability and observability in a non-uniform setting"* (`arXiv:2512.13589v1`,
`JDE-observability.tex`), proved under standard Lean axioms:

* Motivating linear system: `motivatingA` has
  non-uniform bounded growth (`K₀ = e^2, a = 1, η = 2`) and is NUCO, while failing the uniform
  Kalman condition and UCO.
* Remark on the non-uniform Kalman condition and two-sided vs. literal
  exponent counterexample (`A = 0` fails literal `HasLiteralNonUniformKalman`).
* Non-uniform adjoint duality: `IsNUCO A C ↔ IsNUCC A^a C^a`.
* Non-uniform dual counterexample on `Fin 1` with `rampOutput` and sharp
  bounded-horizon repair `IsBoundedNUCO A C ↔ IsBoundedNUCCAbs A^d C^d`.
* Non-uniform controllability and observability triads: unconditional Kalman-to-Gramian
  implications, unbounded-horizon counterexamples
  `(A(t) = -t, C(t) = e^{t^2/2})` and `(A(t) = t, B(t) = -e^{t^2/2})`, and sharp bounded-horizon
  Gramian-to-Kalman repairs.

## Main declarations

* `hasNonUniformKalman_of_hasNonUniformBoundedGrowth`, `hasNonUniformKalman_adjoint`,
  `hasNonUniformKalman_dual`: non-uniform Kalman implications and invariances.
* `not_hasLiteralNonUniformKalman_zero_of_nonempty`,
  `exists_hasNonUniformBoundedGrowth_not_hasLiteralNonUniformKalman_fin_one`: literal Kalman
  counterexamples.
* `motivatingA`, `transitionMatrix_motivatingA`, `hasNonUniformBoundedGrowthWith_motivatingA`,
  `hasNonUniformBoundedGrowth_motivatingA`, `not_hasKalmanCondition_motivatingA`,
  `not_isUCO_motivatingA`, `isNUCO_motivatingA`: motivating system properties.
* `hasNUCOBoundM_iff_adjoint_hasNUCCBoundW`, `hasNUCOBoundN_iff_adjoint_hasNUCCBoundK`,
  `isNUCO_iff_adjoint_isNUCC`: non-uniform adjoint duality.
* `rampOutput`, `isNUCO_zero_rampOutput`, `not_isCompletelyControllable_dual_zero_rampOutput`,
  `not_isNUCC_dual_zero_rampOutput`, `not_isNUCC_dual_zero_rampOutput_abs`,
  `HasBoundedNUCCAbsBoundW`, `HasBoundedNUCCAbsBoundK`, `IsBoundedNUCO`, `IsBoundedNUCCAbs`,
  `hasBoundedNUCOBoundM_iff_dual_hasBoundedNUCCAbsBoundK`,
  `hasBoundedNUCOBoundN_iff_dual_hasBoundedNUCCAbsBoundW`,
  `isBoundedNUCO_iff_dual_isBoundedNUCCAbs`, `not_isBoundedNUCCAbs_dual_zero_rampOutput`:
  non-uniform dual counterexample and bounded repair.
* `hasNUCCBoundK_of_hasNonUniformKalman_of_hasNUCCBoundW`,
  `hasNUCCBoundW_of_hasNonUniformKalman_of_hasNUCCBoundK`,
  `hasNonUniformKalman_of_hasBoundedNUCCAbsBoundW_of_hasBoundedNUCCAbsBoundK`,
  `hasNonUniformKalman_of_hasBoundedNUCCBoundW_of_hasBoundedNUCCBoundK`,
  `hasNUCOBoundN_of_hasNonUniformKalman_of_hasNUCOBoundM`,
  `hasNUCOBoundM_of_hasNonUniformKalman_of_hasNUCOBoundN`,
  `hasNonUniformKalman_of_hasBoundedNUCOBoundM_of_hasBoundedNUCOBoundN`,
  `hasNonUniformKalman_of_isBoundedNUCO`, `isNUCO_negId_expHalfSq`,
  `not_hasNonUniformKalman_negId`, `isNUCC_id_negExpHalfSq`, `not_hasNonUniformKalman_id`:
  non-uniform controllability and observability triads.
-/

public section
namespace Papers.arxiv_2512_13589
open Set MeasureTheory intervalIntegral Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Real RealInnerProductSpace

local notation "Mat[" m "," n "]" => Matrix m n ℝ
local notation "EucS[" n "]" => EuclideanSpace ℝ n
local notation "R2R" => ℝ → ℝ
local notation "Iₙ" => (1 : Matrix _ _ ℝ)
local notation "Euc[" M "]" => Matrix.toEuclideanCLM (𝕜 := ℝ) M
local notation "Loew[" lo "," G "," hi "]" => ((lo) • Iₙ ≤ (G) ∧ (G) ≤ (hi) • Iₙ)
local notation "LE[" c "," f "," t "," s "," G "," d "," g "]" =>
  Loew[Real.exp (-2 * (c) * (t)) * (f) (s), G, Real.exp (2 * (d) * (t)) * (g) (s)]
local notation "Φ[" A "," t "," s "]" => transitionMatrix A t s
local notation "W[" A "," B "," a "," b "]" => controllabilityGramianW A B a b
local notation "K[" A "," B "," a "," b "]" => controllabilityGramianK A B a b
local notation "M[" A "," C "," a "," b "]" => observabilityGramianM A C a b
local notation "N[" A "," C "," a "," b "]" => observabilityGramianN A C a b

section Helpers

private theorem smul_one_le_smul_one {n : Type*} [Finite n] [DecidableEq n] {a b : ℝ}
    (hab : a ≤ b) : a • (1 : Mat[n,n]) ≤ b • (1 : Mat[n,n]) := by
  let _ : Fintype n := Fintype.ofFinite n
  rw [smul_one_le_iff_forall_inner (Matrix.isSymm_one.smul b)]
  intro v
  have hb : Euc[b • (1 : Mat[n,n])] v = b • v := by ext i; simp
  rw [hb, inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hab (sq_nonneg _)

private theorem loewner_trans {n : Type*} [Finite n] [DecidableEq n] {lo₁ lo₂ hi₁ hi₂ : ℝ}
    {G : Mat[n,n]} (hlo : lo₁ ≤ lo₂) (hhi : hi₂ ≤ hi₁) (hG : Loew[lo₂,G,hi₂]) :
    Loew[lo₁,G,hi₁] :=
  ⟨(smul_one_le_smul_one hlo).trans hG.1, hG.2.trans (smul_one_le_smul_one hhi)⟩

private theorem norm_one_eq_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ‖(1 : Mat[n,n])‖ = 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := n) (𝕜 := ℝ) 1]
  have hid : Euc[(1 : Mat[n,n])] = ContinuousLinearMap.id ℝ EucS[n] := by ext v i; simp
  rw [hid, ContinuousLinearMap.norm_id]

private theorem finOne_v0_sq {v : EucS[Fin 1]} (hv : ‖v‖ = 1) : (v 0) ^ 2 = 1 := by
  have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  rw [← hsq, hv, one_pow]

private theorem norm_eucApply_finOne_sq (M : Mat[Fin 1,Fin 1]) {v : EucS[Fin 1]} (hv : ‖v‖ = 1) :
    ‖eucApply M v‖ ^ 2 = (M 0 0) ^ 2 := by
  have h1 : ‖eucApply M v‖ ^ 2 = (M 0 0 * v 0) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      eucApply_apply, Real.norm_eq_abs, sq_abs]
  rw [h1, mul_pow, finOne_v0_sq hv, mul_one]

private theorem transitionMatrix_zero_const {n : Type*} [Fintype n] [DecidableEq n] (t s : ℝ) :
    Φ[(fun _ : ℝ ↦ (0 : Mat[n,n])),t,s] = 1 := by
  have hd : ∀ τ, HasDerivAt (fun _ : ℝ ↦ (1 : Mat[n,n])) ((0 : Mat[n,n]) * 1) τ := fun τ ↦ by
    simpa only [zero_mul] using hasDerivAt_const τ (1 : Mat[n,n])
  simpa only [mul_one] using (eq_transitionMatrix_mul continuous_const hd t s).symm

private theorem gramianW_int {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : ℝ → Mat[n,n]} (hA : Continuous A) {B : ℝ → Mat[n,p]} (hB : Continuous B) (c a b : ℝ) :
    IntervalIntegrable (fun s ↦ Φ[A,c,s] * B s * (B s)ᵀ * Φ[A,c,s]ᵀ) volume a b :=
  have hΦ : Continuous (fun s ↦ Φ[A,c,s]) :=
    (continuous_transitionMatrix hA).comp (continuous_const.prodMk continuous_id)
  (((hΦ.matrix_mul hB).matrix_mul hB.matrix_transpose).matrix_mul
    hΦ.matrix_transpose).intervalIntegrable a b

private theorem isSymm_conj_mul {n : Type*} [Fintype n] {P M : Mat[n,n]} (hM : M.IsSymm) :
    (P * M * Pᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

private theorem inner_conj_mul {n : Type*} [Fintype n] [DecidableEq n] (P M : Mat[n,n])
    (v : EucS[n]) : ⟪v, Euc[P * M * Pᵀ] v⟫ = ⟪eucApply Pᵀ v, Euc[M] (eucApply Pᵀ v)⟫ := by
  rw [toEuclideanCLM_apply_eq_eucApply, Matrix.mul_assoc, eucApply_mul, real_inner_comm,
    inner_eucApply_transpose, real_inner_comm, eucApply_mul, toEuclideanCLM_apply_eq_eucApply]

private theorem smul_one_le_conj_of_bound {n : Type*} [Fintype n] [DecidableEq n]
    {P Q M : Mat[n,n]} (hM : M.IsSymm) {c K₀ : ℝ} (hc : 0 ≤ c) (hK : 0 < K₀)
    (hlo : c • Iₙ ≤ M) (hPQ : P * Q = 1) (hQn : ‖Q‖ ≤ K₀) : (c / K₀ ^ 2) • Iₙ ≤ P * M * Pᵀ := by
  rw [smul_one_le_iff_forall_inner (isSymm_conj_mul hM)]; intro v
  have hv_le : ‖v‖ ≤ K₀ * ‖eucApply Pᵀ v‖ := by
    calc ‖v‖ = ‖eucApply Qᵀ (eucApply Pᵀ v)‖ := by
          rw [← eucApply_mul, ← Matrix.transpose_mul, hPQ, Matrix.transpose_one, eucApply_one]
      _ ≤ ‖Q‖ * ‖eucApply Pᵀ v‖ := (norm_eucApply_le Qᵀ _).trans_eq (by rw [norm_transpose])
      _ ≤ K₀ * ‖eucApply Pᵀ v‖ := mul_le_mul_of_nonneg_right hQn (norm_nonneg _)
  have hdiv : ‖v‖ ^ 2 / K₀ ^ 2 ≤ ‖eucApply Pᵀ v‖ ^ 2 := (div_le_iff₀' (pow_pos hK 2)).mpr <|
    (pow_le_pow_left₀ (norm_nonneg _) hv_le 2).trans_eq (mul_pow _ _ _)
  rw [inner_conj_mul]
  calc c / K₀ ^ 2 * ‖v‖ ^ 2 = c * (‖v‖ ^ 2 / K₀ ^ 2) := by ring
    _ ≤ c * ‖eucApply Pᵀ v‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hc
    _ ≤ ⟪eucApply Pᵀ v, Euc[M] (eucApply Pᵀ v)⟫ :=
        (smul_one_le_iff_forall_inner hM c).mp hlo (eucApply Pᵀ v)

private theorem conj_le_smul_one_of_bound {n : Type*} [Fintype n] [DecidableEq n]
    {P M : Mat[n,n]} (hM : M.IsSymm) {d K₀ : ℝ} (hd : 0 ≤ d) (hhi : M ≤ d • Iₙ)
    (hPn : ‖P‖ ≤ K₀) : P * M * Pᵀ ≤ (d * K₀ ^ 2) • Iₙ := by
  rw [le_smul_one_iff_forall_inner (isSymm_conj_mul hM)]; intro v
  have hPT : ‖eucApply Pᵀ v‖ ≤ K₀ * ‖v‖ := (norm_eucApply_le Pᵀ v).trans
    ((norm_transpose P).symm ▸ mul_le_mul_of_nonneg_right hPn (norm_nonneg _))
  have hsq : ‖eucApply Pᵀ v‖ ^ 2 ≤ K₀ ^ 2 * ‖v‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hPT 2).trans_eq (mul_pow _ _ _)
  rw [inner_conj_mul]
  calc ⟪eucApply Pᵀ v, Euc[M] (eucApply Pᵀ v)⟫ ≤ d * ‖eucApply Pᵀ v‖ ^ 2 :=
        (le_smul_one_iff_forall_inner hM d).mp hhi (eucApply Pᵀ v)
    _ ≤ d * K₀ ^ 2 * ‖v‖ ^ 2 := (mul_le_mul_of_nonneg_left hsq hd).trans_eq (by ring)

private theorem norm_le_sqrt_div_of_conj_loewner {n : Type*} [Fintype n] [DecidableEq n]
    {P M N : Mat[n,n]} (hM : M.IsSymm) (hN : N.IsSymm) {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hconj : P * M * Pᵀ = N) (hlo : c • Iₙ ≤ M) (hhi : N ≤ d • Iₙ) : ‖P‖ ≤ sqrt (d / c) := by
  rw [← norm_transpose P, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _) fun v ↦ ?_
  have h1 := (smul_one_le_iff_forall_inner hM c).mp hlo (eucApply Pᵀ v)
  have h2 := (le_smul_one_iff_forall_inner hN d).mp hhi v
  rw [← inner_conj_mul, hconj] at h1
  have hsq : ‖eucApply Pᵀ v‖ ^ 2 ≤ (d / c) * ‖v‖ ^ 2 :=
    ((le_div_iff₀' hc).mpr (h1.trans h2)).trans_eq (by ring)
  have hrt : ‖eucApply Pᵀ v‖ ≤ sqrt (d / c) * ‖v‖ :=
    (sqrt_sq (norm_nonneg _)).symm.trans_le <| (sqrt_le_sqrt hsq).trans_eq <| by
      rw [sqrt_mul (div_nonneg hd hc.le), sqrt_sq (norm_nonneg _)]
  simpa [toEuclideanCLM_apply_eq_eucApply] using hrt

private theorem conj_W_eq_K_add_W {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : ℝ → Mat[n,n]} (hA : Continuous A) {B : ℝ → Mat[n,p]} (hB : Continuous B)
    (t τ S : ℝ) : Φ[A,τ,t] * W[A,B,t,t + S] * Φ[A,τ,t]ᵀ = K[A,B,t,τ] + W[A,B,τ,t + S] := by
  rw [mul_controllabilityGramianW_mul_transpose hA hB τ t (t + S),
    ← integral_add_adjacent_intervals (gramianW_int hA hB τ t τ)
      (gramianW_int hA hB τ τ (t + S)),
    controllabilityGramianK_def, controllabilityGramianW_def]

private theorem conj_K_eq_K_add_W {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : ℝ → Mat[n,n]} (hA : Continuous A) {B : ℝ → Mat[n,p]} (hB : Continuous B)
    (t τ S : ℝ) :
    Φ[A,t,τ] * K[A,B,τ - S,τ] * Φ[A,t,τ]ᵀ = K[A,B,τ - S,t] + W[A,B,t,τ] := by
  rw [controllabilityGramianK_eq_mul_W hA hB (τ - S) τ]
  have hmul : Φ[A,t,τ] * (Φ[A,τ,τ - S] * W[A,B,τ - S,τ] * Φ[A,τ,τ - S]ᵀ) * Φ[A,t,τ]ᵀ =
      Φ[A,t,τ - S] * W[A,B,τ - S,τ] * Φ[A,t,τ - S]ᵀ := by
    calc Φ[A,t,τ] * (Φ[A,τ,τ - S] * W[A,B,τ - S,τ] * Φ[A,τ,τ - S]ᵀ) * Φ[A,t,τ]ᵀ
        = (Φ[A,t,τ] * Φ[A,τ,τ - S]) * W[A,B,τ - S,τ] * (Φ[A,t,τ] * Φ[A,τ,τ - S])ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Φ[A,t,τ - S] * W[A,B,τ - S,τ] * Φ[A,t,τ - S]ᵀ := by
          rw [transitionMatrix_mul_transitionMatrix hA t τ (τ - S)]
  rw [hmul, mul_controllabilityGramianW_mul_transpose hA hB t (τ - S) τ,
    ← integral_add_adjacent_intervals (gramianW_int hA hB t (τ - S) t)
      (gramianW_int hA hB t t τ),
    controllabilityGramianK_def, controllabilityGramianW_def]

private theorem nu_abs_iff_bare {n : Type*} [Finite n] [DecidableEq n] (G : ℝ → ℝ → Mat[n,n]) :
    (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
      ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,|r|,s,G r (r + s),d,g]) ↔
    (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
      ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,r,s,G r (r + s),d,g]) := by
  refine ⟨fun ⟨c, d, _, _, f, g, hf, hg, hb⟩ ↦ ?_,
      fun ⟨c, d, hc, hd, f, g, hf, hg, hb⟩ ↦ ?_⟩
  · refine ⟨0, 0, le_rfl, le_rfl, fun s ↦ exp (-2 * c * s) * f s, fun s ↦ exp (2 * d * s) * g s,
      fun s hs ↦ mul_pos (exp_pos _) (hf s hs), fun s hs ↦ mul_pos (exp_pos _) (hg s hs),
      fun r ↦ ?_⟩
    obtain ⟨q, hq, hqb⟩ := hb r
    refine ⟨max q |r|, lt_max_of_lt_left hq, fun s hs ↦ ?_⟩
    have hrs : |r| ≤ s := (le_max_right q |r|).trans hs
    have hs0 : 0 ≤ s := (abs_nonneg r).trans hrs
    refine loewner_trans ?_ ?_ (hqb s ((le_max_left q |r|).trans hs))
    · rw [show (-2 * (0 : ℝ) * r) = 0 by ring, exp_zero, one_mul]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (hf s hs0).le
    · rw [show (2 * (0 : ℝ) * r) = 0 by ring, exp_zero, one_mul]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (hg s hs0).le
  · refine ⟨c, d, hc, hd, f, g, hf, hg, fun r ↦ ?_⟩
    obtain ⟨q, hq, hqb⟩ := hb r
    refine ⟨q, hq, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := hq.le.trans hs
    refine loewner_trans ?_ ?_ (hqb s hs)
    · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [le_abs_self r]))
        (hf s hs0).le
    · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [le_abs_self r]))
        (hg s hs0).le

private theorem bounded_dual_abs_iff {n : Type*} [Finite n] [DecidableEq n]
    (G₁ G₂ : ℝ → ℝ → Mat[n,n]) (hG : ∀ t s, G₁ t (t + s) = G₂ (-t - s) (-t))
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) :
    (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
      ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,G₁ r (r + s),d,g]) ↔
    (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
      ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,G₂ r (r + s),d,g]) := by
  have step : ∀ (H₁ H₂ : ℝ → ℝ → Mat[n,n]), (∀ r s, H₂ r (r + s) = H₁ (-r - s) (-r)) →
      (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
        ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,H₁ r (r + s),d,g]) →
      (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
        ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,H₂ r (r + s),d,g]) := by
    rintro H₁ H₂ hH ⟨c, d, hc, hd, f, g, hf, hg, hb⟩
    refine ⟨c, d, hc, hd, fun s ↦ exp (-2 * c * s) * f s, fun s ↦ exp (2 * d * s) * g s,
      fun s hs ↦ mul_pos (exp_pos _) (hf s hs), fun s hs ↦ mul_pos (exp_pos _) (hg s hs),
      fun r s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := hd₀.trans hs
    have h1 := hb (-r - s) s hs
    rw [show -r - s + s = -r by ring, ← hH r s] at h1
    have habs : |-r - s| ≤ |r| + s := by
      rw [show -r - s = -(r + s) by ring, abs_neg]
      exact (abs_add_le r s).trans_eq (by rw [abs_of_nonneg hs0])
    refine loewner_trans ?_ ?_ h1
    · rw [← mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (hf s hs0).le
    · rw [← mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (hg s hs0).le
  refine ⟨step G₁ G₂ (fun r s ↦ ?_), step G₂ G₁ (fun t s ↦ hG t s)⟩
  have h := (hG (-r - s) s).symm
  rwa [show -(-r - s) - s = r by ring, show -(-r - s) = r + s by ring,
    show -r - s + s = -r by ring] at h

end Helpers

section MotivatingAndKalman

/-- Non-uniform bounded growth implies the two-sided non-uniform Kalman condition. -/
theorem hasNonUniformKalman_of_hasNonUniformBoundedGrowth {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Mat[n,n]} (hBG : HasNonUniformBoundedGrowth A) : HasNonUniformKalman A := by
  rw [hasNonUniformBoundedGrowth_iff] at hBG
  rw [hasNonUniformKalman_iff]
  obtain ⟨K₀, a, η, hBGW⟩ := hBG
  rw [hasNonUniformBoundedGrowthWith_iff] at hBGW
  obtain ⟨hK₀, ha, hη, hbound⟩ := hBGW
  refine ⟨η, hη, fun r ↦ K₀ * exp (a * r), fun _ _ ↦ mul_pos hK₀ (exp_pos _), ?_, fun r τ ↦ ?_⟩
  · rw [mapsBoundedToBounded_iff]
    refine fun R _ ↦ ⟨K₀ * exp (a * R), fun r hr ↦ ?_⟩
    rw [abs_of_pos (mul_pos hK₀ (exp_pos _))]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 ha.le)) hK₀.le
  · exact (hbound r τ).trans_eq (by ring)

/-- The non-uniform Kalman condition is invariant under passing to the adjoint system. -/
theorem hasNonUniformKalman_adjoint {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Mat[n,n]} (hA : Continuous A) :
    HasNonUniformKalman (adjointMatrix A) ↔ HasNonUniformKalman A := by
  rw [hasNonUniformKalman_iff, hasNonUniformKalman_iff]
  have aux : ∀ {X : ℝ → Mat[n,n]} (hX : Continuous X) {ν : ℝ} {α : R2R},
      (∀ r ≥ 0, 0 < α r) → MapsBoundedToBounded α →
      (∀ r τ, ‖Φ[X,r,τ]‖ ≤ exp (ν * |τ|) * α |r - τ|) →
      0 < ν → ∃ ν' > 0, ∃ α' : R2R, (∀ r ≥ 0, 0 < α' r) ∧ MapsBoundedToBounded α' ∧
        ∀ r τ, ‖Φ[adjointMatrix X,r,τ]‖ ≤ exp (ν' * |τ|) * α' |r - τ| := by
    intro X hX ν α hpos hMBB hb hν
    refine ⟨ν, hν, fun r ↦ exp (ν * r) * α r, fun r hr ↦ mul_pos (exp_pos _) (hpos r hr), ?_,
      fun r τ ↦ ?_⟩
    · rw [mapsBoundedToBounded_iff] at hMBB ⊢
      intro R hR; obtain ⟨M₁, hM₁⟩ := hMBB R hR
      refine ⟨exp (ν * R) * M₁, fun r hr ↦ ?_⟩
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hν.le)) (hM₁ r hr)
        (abs_nonneg _) (exp_pos _).le
    · rw [transitionMatrix_adjointMatrix hX r τ, norm_transpose, abs_sub_comm]
      have hle : |r| ≤ |τ| + |τ - r| := by
        calc |r| = |τ - (τ - r)| := by ring_nf
          _ ≤ |τ| + |τ - r| := abs_sub _ _
      calc ‖Φ[X,τ,r]‖ ≤ exp (ν * |r|) * α |τ - r| := hb τ r
        _ ≤ exp (ν * (|τ| + |τ - r|)) * α |τ - r| :=
            mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hν.le))
              (hpos _ (abs_nonneg _)).le
        _ = exp (ν * |τ|) * (exp (ν * |τ - r|) * α |τ - r|) := by
            rw [mul_add, exp_add]; ring
  refine ⟨fun ⟨ν, hν, α, hpos, hMBB, hb⟩ ↦ ?_, fun ⟨ν, hν, α, hpos, hMBB, hb⟩ ↦
      aux hA hpos hMBB hb hν⟩
  have h := aux (continuous_adjointMatrix hA) hpos hMBB hb hν
  rwa [adjointMatrix_adjointMatrix] at h

/-- The non-uniform Kalman condition is invariant under passing to the dual system. -/
theorem hasNonUniformKalman_dual {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Mat[n,n]} (hA : Continuous A) :
    HasNonUniformKalman (dualMatrix A) ↔ HasNonUniformKalman A := by
  rw [hasNonUniformKalman_iff, hasNonUniformKalman_iff]
  have aux : ∀ {X : ℝ → Mat[n,n]} (hX : Continuous X) {ν : ℝ} {α : R2R},
      (∀ r ≥ 0, 0 < α r) → MapsBoundedToBounded α →
      (∀ r τ, ‖Φ[X,r,τ]‖ ≤ exp (ν * |τ|) * α |r - τ|) →
      0 < ν → ∃ ν' > 0, ∃ α' : R2R, (∀ r ≥ 0, 0 < α' r) ∧ MapsBoundedToBounded α' ∧
        ∀ r τ, ‖Φ[dualMatrix X,r,τ]‖ ≤ exp (ν' * |τ|) * α' |r - τ| := by
    intro X hX ν α hpos hMBB hb hν
    refine ⟨ν, hν, fun r ↦ exp (ν * r) * α r, fun r hr ↦ mul_pos (exp_pos _) (hpos r hr), ?_,
      fun r τ ↦ ?_⟩
    · rw [mapsBoundedToBounded_iff] at hMBB ⊢
      intro R hR; obtain ⟨M₁, hM₁⟩ := hMBB R hR
      refine ⟨exp (ν * R) * M₁, fun r hr ↦ ?_⟩
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hν.le)) (hM₁ r hr)
        (abs_nonneg _) (exp_pos _).le
    · rw [transitionMatrix_dualMatrix hX r τ, norm_transpose]
      have hle : |-r| ≤ |τ| + |r - τ| := by
        rw [abs_neg]
        calc |r| = |τ + (r - τ)| := by ring_nf
          _ ≤ |τ| + |r - τ| := abs_add_le _ _
      calc ‖Φ[X,-τ,-r]‖ ≤ exp (ν * |-r|) * α |-τ - -r| := hb (-τ) (-r)
        _ = exp (ν * |-r|) * α |r - τ| := by rw [show (-τ : ℝ) - -r = r - τ by ring]
        _ ≤ exp (ν * (|τ| + |r - τ|)) * α |r - τ| :=
            mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hν.le))
              (hpos _ (abs_nonneg _)).le
        _ = exp (ν * |τ|) * (exp (ν * |r - τ|) * α |r - τ|) := by
            rw [mul_add, exp_add]; ring
  refine ⟨fun ⟨ν, hν, α, hpos, hMBB, hb⟩ ↦ ?_, fun ⟨ν, hν, α, hpos, hMBB, hb⟩ ↦
      aux hA hpos hMBB hb hν⟩
  have h := aux (continuous_dualMatrix hA) hpos hMBB hb hν
  rwa [dualMatrix_dualMatrix] at h

/-- On any nonempty state space, the zero system fails the literal non-uniform Kalman condition
with bare exponent $\tau$. -/
theorem not_hasLiteralNonUniformKalman_zero_of_nonempty {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] : ¬ HasLiteralNonUniformKalman (fun _ : ℝ ↦ (0 : Mat[n,n])) := by
  rw [hasLiteralNonUniformKalman_iff]
  rintro ⟨ν, hν, α, _, _, hbound⟩
  let τ : ℝ := -(α 0) / ν
  have h1 := hbound τ τ
  rw [transitionMatrix_zero_const τ τ, norm_one_eq_one, sub_self, abs_zero] at h1
  have h2 : exp (-(ν * τ)) ≤ α 0 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (exp_pos (-(ν * τ))).le
    rwa [mul_one, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at hmul
  have h3 : -(ν * τ) = α 0 := by dsimp [τ]; field_simp [hν.ne']
  have h4 : α 0 + 1 ≤ exp (-(ν * τ)) := h3 ▸ Real.add_one_le_exp (α 0)
  linarith

/-- The 1D zero plant has non-uniform bounded growth yet fails the literal non-uniform Kalman
condition. -/
theorem exists_hasNonUniformBoundedGrowth_not_hasLiteralNonUniformKalman_fin_one :
    ∃ A : ℝ → Mat[Fin 1,Fin 1],
      Continuous A ∧ HasNonUniformBoundedGrowth A ∧ ¬ HasLiteralNonUniformKalman A := by
  refine ⟨fun _ ↦ 0, continuous_const, ?_, not_hasLiteralNonUniformKalman_zero_of_nonempty⟩
  rw [hasNonUniformBoundedGrowth_iff]
  refine ⟨1, 1, 1, ?_⟩
  rw [hasNonUniformBoundedGrowthWith_iff]
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun r τ ↦ ?_⟩
  rw [transitionMatrix_zero_const r τ, norm_one_eq_one, one_mul]
  exact one_le_mul_of_one_le_of_one_le (one_le_exp (mul_nonneg zero_le_one (abs_nonneg _)))
    (one_le_exp (mul_nonneg zero_le_one (abs_nonneg _)))

/-- Motivating 1D time-varying plant matrix $A(t) = [-t \sin t]$. -/
@[nolint defsWithUnderscore]
noncomputable def motivatingA (t : ℝ) : Mat[Fin 1,Fin 1] := Matrix.of fun _ _ ↦ -t * Real.sin t

/-- Definitional expansion of `motivatingA`. -/
theorem motivatingA_def :
    motivatingA = fun t ↦ Matrix.of fun _ _ : Fin 1 ↦ -t * Real.sin t := by rfl

/-- Entrywise evaluation of `motivatingA`. -/
@[simp] theorem motivatingA_apply (t : ℝ) (i j : Fin 1) :
    motivatingA t i j = -t * Real.sin t := by rfl

/-- Continuity of `motivatingA`. -/
theorem continuous_motivatingA : Continuous motivatingA := by
  rw [motivatingA_def]
  exact continuous_matrix fun _ _ ↦ continuous_id.neg.mul Real.continuous_sin

/-- Closed-form transition matrix of `motivatingA`. -/
theorem transitionMatrix_motivatingA (t s : ℝ) :
    Φ[motivatingA,t,s] =
      exp (t * cos t - s * cos s + sin s - sin t) • (1 : Mat[Fin 1,Fin 1]) := by
  let f : ℝ → ℝ := fun r ↦ r * cos r - sin r
  have hf : ∀ r, HasDerivAt f (-r * sin r) r := fun r ↦
    (((hasDerivAt_id r).mul (Real.hasDerivAt_cos r)).sub (Real.hasDerivAt_sin r)).congr_deriv
      (by simp)
  let Y : ℝ → Mat[Fin 1,Fin 1] := fun r ↦ exp (f r) • (1 : Mat[Fin 1,Fin 1])
  have hY : ∀ r, HasDerivAt Y (motivatingA r * Y r) r := fun r ↦ by
    have h1 := ((Real.hasDerivAt_exp (f r)).comp r (hf r)).smul_const (1 : Mat[Fin 1,Fin 1])
    refine h1.congr_deriv ?_
    ext i j; fin_cases i; fin_cases j; simp [Y]
  have heq := eq_transitionMatrix_mul continuous_motivatingA hY t s
  have hmul := congrArg (· * (exp (-f s) • (1 : Mat[Fin 1,Fin 1]))) heq
  dsimp [Y] at hmul
  rw [smul_mul_smul, one_mul, ← exp_add, show f t + -f s = t * cos t - s * cos s + sin s - sin t
    by dsimp [f]; ring, Matrix.mul_assoc, smul_mul_smul, one_mul, ← exp_add, add_neg_cancel,
    exp_zero, one_smul, Matrix.mul_one] at hmul
  exact hmul.symm

private theorem abs_motivatingExp_le (r τ : ℝ) :
    |r * cos r - τ * cos τ + sin τ - sin r| ≤ 2 + 2 * |τ| + |r - τ| := by
  have heq : r * cos r - τ * cos τ + sin τ - sin r =
      (r - τ) * cos r + τ * (cos r - cos τ) + (sin τ - sin r) := by ring
  have h1 : |(r - τ) * cos r| ≤ |r - τ| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one r)
  have h2 : |τ * (cos r - cos τ)| ≤ 2 * |τ| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [Real.abs_cos_le_one r, Real.abs_cos_le_one τ]))
      (abs_nonneg _)
  have h3 : |sin τ - sin r| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one τ, Real.abs_sin_le_one r])
  rw [heq]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) h3)).trans (by linarith)

/-- `motivatingA` satisfies non-uniform bounded growth with parameters $(e^2, 1, 2)$. -/
theorem hasNonUniformBoundedGrowthWith_motivatingA :
    HasNonUniformBoundedGrowthWith motivatingA (exp 2) 1 2 := by
  rw [hasNonUniformBoundedGrowthWith_iff]
  refine ⟨exp_pos 2, zero_lt_one, two_pos, fun r τ ↦ ?_⟩
  rw [transitionMatrix_motivatingA r τ, norm_smul, Real.norm_eq_abs,
    abs_of_pos (exp_pos _), norm_one_eq_one, mul_one]
  have hexp : r * cos r - τ * cos τ + sin τ - sin r ≤ 2 + 2 * |τ| + 1 * |r - τ| :=
    (le_abs_self _).trans ((abs_motivatingExp_le r τ).trans_eq (by ring))
  calc exp (r * cos r - τ * cos τ + sin τ - sin r)
      ≤ exp (2 + 2 * |τ| + 1 * |r - τ|) := exp_le_exp.mpr hexp
    _ = exp 2 * exp (2 * |τ|) * exp (1 * |r - τ|) := by rw [exp_add, exp_add]

/-- `motivatingA` has non-uniform bounded growth on $\mathbb{R}$. -/
theorem hasNonUniformBoundedGrowth_motivatingA : HasNonUniformBoundedGrowth motivatingA := by
  rw [hasNonUniformBoundedGrowth_iff]
  exact ⟨exp 2, 1, 2, hasNonUniformBoundedGrowthWith_motivatingA⟩

/-- `motivatingA` fails the uniform Kalman condition. -/
theorem not_hasKalmanCondition_motivatingA : ¬ HasKalmanCondition motivatingA := by
  rw [hasKalmanCondition_iff]
  rintro ⟨α, _, _, hbound⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (α (π / 2) / (2 * π))
  let t : ℝ := 2 * ((n + 1 : ℕ) : ℝ) * π
  let s : ℝ := 3 * π / 2 + 2 * (n : ℝ) * π
  have hts : |t - s| = π / 2 := by
    rw [show t - s = π / 2 by dsimp [t, s]; push_cast; ring, abs_of_pos (half_pos Real.pi_pos)]
  have hct : cos t = 1 := by
    rw [show t = ((n + 1 : ℕ) : ℝ) * (2 * π) by dsimp [t]; ring,
      Real.cos_periodic.nat_mul_eq, Real.cos_zero]
  have hst : sin t = 0 := by
    rw [show t = ((n + 1 : ℕ) : ℝ) * (2 * π) by dsimp [t]; ring,
      Real.sin_periodic.nat_mul_eq, Real.sin_zero]
  have hcs : cos s = 0 := by
    have hper := (Real.cos_periodic.nat_mul n) (3 * π / 2)
    rw [show s = 3 * π / 2 + (n : ℕ) * (2 * π) by dsimp [s]; ring, hper,
      show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hss : sin s = -1 := by
    have hper := (Real.sin_periodic.nat_mul n) (3 * π / 2)
    rw [show s = 3 * π / 2 + (n : ℕ) * (2 * π) by dsimp [s]; ring, hper,
      show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hnorm : ‖Φ[motivatingA,t,s]‖ = exp (2 * ((n + 1 : ℕ) : ℝ) * π - 1) := by
    rw [transitionMatrix_motivatingA, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _),
      norm_one_eq_one, mul_one, hct, hst, hcs, hss]
    congr 1; dsimp [t]; ring
  have hle := hbound t s
  rw [hts, hnorm] at hle
  have hlin : 2 * ((n + 1 : ℕ) : ℝ) * π ≤ α (π / 2) :=
    (Real.add_one_le_exp (2 * ((n + 1 : ℕ) : ℝ) * π - 1)).trans_eq' (by ring) |>.trans hle
  have hgt : α (π / 2) < 2 * ((n + 1 : ℕ) : ℝ) * π := by
    have hlt : α (π / 2) < 2 * π * (n : ℝ) := (div_lt_iff₀' Real.two_pi_pos).mp hn
    have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
    push_cast; nlinarith
  linarith

/-- The 1D system with plant `motivatingA` and identity output fails UCO. -/
theorem not_isUCO_motivatingA : ¬ IsUCO motivatingA (fun _ ↦ (1 : Mat[Fin 1,Fin 1])) := by
  rw [isUCO_iff]
  rintro ⟨σ, hσ, hM, hN⟩
  exact not_hasKalmanCondition_motivatingA
    (hasKalmanCondition_of_hasUCOBoundM_of_hasUCOBoundN continuous_motivatingA continuous_const
      hσ hM hN)

/-- The 1D system with plant `motivatingA` and identity output is NUCO. -/
theorem isNUCO_motivatingA : IsNUCO motivatingA (fun _ ↦ (1 : Mat[Fin 1,Fin 1])) := by
  rw [isNUCO_iff]
  have hC : Continuous (fun _ : ℝ ↦ (1 : Mat[Fin 1,Fin 1])) := continuous_const
  refine ⟨2, 2, 2, 2, zero_le_two, zero_le_two, zero_le_two, zero_le_two,
    fun s ↦ exp (-4 - 2 * s), fun s ↦ exp (-4 - 6 * s),
    fun s ↦ (s + 1) * exp (4 + 2 * s), fun s ↦ (s + 1) * exp (4 + 6 * s),
    fun _ _ ↦ exp_pos _, fun _ _ ↦ exp_pos _,
    fun s hs ↦ mul_pos (by linarith) (exp_pos _),
    fun s hs ↦ mul_pos (by linarith) (exp_pos _),
    fun r ↦ ⟨1, zero_lt_one, fun σ hσ ↦ ?_⟩⟩
  have hσ_pos : 0 < σ := by linarith
  have hΦ_cont : Continuous (fun s ↦ Φ[motivatingA,s,r]) :=
    (continuous_transitionMatrix continuous_motivatingA).comp
      (continuous_id.prodMk continuous_const)
  have hΦ'_cont : Continuous (fun s ↦ Φ[motivatingA,s,r + σ]) :=
    (continuous_transitionMatrix continuous_motivatingA).comp
      (continuous_id.prodMk continuous_const)
  have hIntM : ∀ s ∈ Icc r (r + σ),
      exp (-4 - 2 * σ) * exp (-4 * |r|) ≤ (Φ[motivatingA,s,r] 0 0) ^ 2 ∧
      (Φ[motivatingA,s,r] 0 0) ^ 2 ≤ exp (4 + 2 * σ) * exp (4 * |r|) := fun s hs ↦ by
    have hsr : |s - r| ≤ σ := by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
    have habs : |s * cos s - r * cos r + sin r - sin s| ≤ 2 + 2 * |r| + σ :=
      (abs_motivatingExp_le s r).trans (by linarith)
    have hlo := (abs_le.mp habs).1
    have hhi := (abs_le.mp habs).2
    rw [transitionMatrix_motivatingA s r]; simp only [Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, ← exp_nat_mul, ← exp_add]
    exact ⟨exp_le_exp.mpr (by push_cast; linarith), exp_le_exp.mpr (by push_cast; linarith)⟩
  have hIntN : ∀ s ∈ Icc r (r + σ),
      exp (-4 - 6 * σ) * exp (-4 * |r|) ≤ (Φ[motivatingA,s,r + σ] 0 0) ^ 2 ∧
      (Φ[motivatingA,s,r + σ] 0 0) ^ 2 ≤ exp (4 + 6 * σ) * exp (4 * |r|) := fun s hs ↦ by
    have hsr : |s - (r + σ)| ≤ σ := by
      rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1]
    have hrt : |r + σ| ≤ |r| + σ := (abs_add_le r σ).trans_eq (by rw [abs_of_pos hσ_pos])
    have habs : |s * cos s - (r + σ) * cos (r + σ) + sin (r + σ) - sin s| ≤
        2 + 2 * |r| + 3 * σ := (abs_motivatingExp_le s (r + σ)).trans (by linarith)
    have hlo := (abs_le.mp habs).1
    have hhi := (abs_le.mp habs).2
    rw [transitionMatrix_motivatingA s (r + σ)]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ← exp_nat_mul,
      ← exp_add]
    exact ⟨exp_le_exp.mpr (by push_cast; linarith), exp_le_exp.mpr (by push_cast; linarith)⟩
  have hsymmM := isSymm_observabilityGramianM continuous_motivatingA hC r (r + σ)
  have hsymmN := isSymm_observabilityGramianN continuous_motivatingA hC r (r + σ)
  have hfM_int : IntervalIntegrable (fun s ↦ (Φ[motivatingA,s,r] 0 0) ^ 2) volume r (r + σ) :=
    ((continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).comp hΦ_cont).pow 2
      |>.intervalIntegrable r (r + σ)
  have hfN_int :
      IntervalIntegrable (fun s ↦ (Φ[motivatingA,s,r + σ] 0 0) ^ 2) volume r (r + σ) :=
    ((continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).comp hΦ'_cont).pow 2
      |>.intervalIntegrable r (r + σ)
  have hSqueeze : ∀ {f : ℝ → ℝ} (k : ℝ), IntervalIntegrable f volume r (r + σ) →
      (∀ s ∈ Icc r (r + σ), exp (-4 - k * σ) * exp (-4 * |r|) ≤ f s ∧
        f s ≤ exp (4 + k * σ) * exp (4 * |r|)) →
      exp (-2 * 2 * |r|) * exp (-4 - k * σ) ≤ (∫ s in r..(r + σ), f s) ∧
      (∫ s in r..(r + σ), f s) ≤ exp (2 * 2 * |r|) * ((σ + 1) * exp (4 + k * σ)) := by
    intro f k hf_int hB
    have hlo_int := intervalIntegral.integral_mono_on (μ := volume) (by linarith : r ≤ r + σ)
      (continuous_const.intervalIntegrable r (r + σ)) hf_int fun s hs ↦ (hB s hs).1
    have hhi_int := intervalIntegral.integral_mono_on (μ := volume) (by linarith : r ≤ r + σ)
      hf_int (continuous_const.intervalIntegrable r (r + σ)) fun s hs ↦ (hB s hs).2
    have hconst_lo : ∫ _ in r..(r + σ), exp (-4 - k * σ) * exp (-4 * |r|) =
        σ * (exp (-4 - k * σ) * exp (-4 * |r|)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    have hconst_hi : ∫ _ in r..(r + σ), exp (4 + k * σ) * exp (4 * |r|) =
        σ * (exp (4 + k * σ) * exp (4 * |r|)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    have h1 : exp (-2 * 2 * |r|) * exp (-4 - k * σ) ≤
        σ * (exp (-4 - k * σ) * exp (-4 * |r|)) := by
      have hmul := mul_le_mul_of_nonneg_right hσ
        (mul_pos (exp_pos (-4 - k * σ)) (exp_pos (-4 * |r|))).le
      linarith [show exp (-2 * 2 * |r|) * exp (-4 - k * σ) =
        1 * (exp (-4 - k * σ) * exp (-4 * |r|)) by
          rw [mul_comm, show (-2 * 2 * |r| : ℝ) = -4 * |r| by ring, one_mul]]
    have h2 : σ * (exp (4 + k * σ) * exp (4 * |r|)) ≤
        exp (2 * 2 * |r|) * ((σ + 1) * exp (4 + k * σ)) := by
      have hmul := mul_le_mul_of_nonneg_right (by linarith : σ ≤ σ + 1)
        (mul_pos (exp_pos (4 + k * σ)) (exp_pos (4 * |r|))).le
      linarith [show exp (2 * 2 * |r|) * ((σ + 1) * exp (4 + k * σ)) =
        (σ + 1) * (exp (4 + k * σ) * exp (4 * |r|)) by
          rw [show (2 * 2 * |r| : ℝ) = 4 * |r| by ring]; ring]
    exact ⟨h1.trans (hconst_lo ▸ hlo_int), hhi_int.trans (hconst_hi ▸ h2)⟩
  have hM := hSqueeze 2 hfM_int hIntM
  have hN := hSqueeze 6 hfN_int hIntN
  refine ⟨⟨(smul_one_le_iff_forall_norm_eq_one hsymmM _).mpr fun v hv ↦ ?_,
      (le_smul_one_iff_forall_norm_eq_one hsymmM _).mpr fun v hv ↦ ?_⟩,
    ⟨(smul_one_le_iff_forall_norm_eq_one hsymmN _).mpr fun v hv ↦ ?_,
      (le_smul_one_iff_forall_norm_eq_one hsymmN _).mpr fun v hv ↦ ?_⟩⟩
  · rw [inner_observabilityGramianM continuous_motivatingA hC r (r + σ) v]
    exact hM.1.trans_eq (integral_congr fun s _ ↦ by
      rw [Matrix.one_mul, norm_eucApply_finOne_sq _ hv])
  · rw [inner_observabilityGramianM continuous_motivatingA hC r (r + σ) v]
    exact (integral_congr fun s _ ↦ by
      rw [Matrix.one_mul, norm_eucApply_finOne_sq _ hv]).symm.trans_le hM.2
  · rw [inner_observabilityGramianN continuous_motivatingA hC r (r + σ) v]
    exact hN.1.trans_eq (integral_congr fun s _ ↦ by
      rw [Matrix.one_mul, norm_eucApply_finOne_sq _ hv])
  · rw [inner_observabilityGramianN continuous_motivatingA hC r (r + σ) v]
    exact (integral_congr fun s _ ↦ by
      rw [Matrix.one_mul, norm_eucApply_finOne_sq _ hv]).symm.trans_le hN.2

end MotivatingAndKalman

section AdjointAndDualNU

section AdjointNU
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
variable {A : ℝ → Mat[n,n]} (hA : Continuous A) (C : ℝ → Mat[m,n])
include hA

/-- Non-uniform $M$-observability bounds on $(A, C)$ are equivalent to non-uniform
$W$-controllability bounds on the adjoint system $(A^a, C^a)$. -/
theorem hasNUCOBoundM_iff_adjoint_hasNUCCBoundW :
    HasNUCOBoundM A C ↔ HasNUCCBoundW (adjointMatrix A) (adjointMatrix C) := by
  rw [hasNUCOBoundM_iff, hasNUCCBoundW_iff]
  simpa only [observabilityGramianM_eq_adjoint_W hA C] using
    nu_abs_iff_bare (fun a b ↦ M[A,C,a,b])

/-- Non-uniform $N$-observability bounds on $(A, C)$ are equivalent to non-uniform
$K$-controllability bounds on the adjoint system $(A^a, C^a)$. -/
theorem hasNUCOBoundN_iff_adjoint_hasNUCCBoundK :
    HasNUCOBoundN A C ↔ HasNUCCBoundK (adjointMatrix A) (adjointMatrix C) := by
  rw [hasNUCOBoundN_iff, hasNUCCBoundK_iff]
  simpa only [observabilityGramianN_eq_adjoint_K hA C] using
    nu_abs_iff_bare (fun a b ↦ N[A,C,a,b])

/-- A control system $(A, C)$ is NUCO iff its adjoint system $(A^a, C^a)$ is NUCC. -/
theorem isNUCO_iff_adjoint_isNUCC : IsNUCO A C ↔ IsNUCC (adjointMatrix A) (adjointMatrix C) := by
  rw [isNUCO_iff_hasNUCOBoundM_and_hasNUCOBoundN, isNUCC_iff_hasNUCCBoundW_and_hasNUCCBoundK,
    hasNUCOBoundM_iff_adjoint_hasNUCCBoundW hA C, hasNUCOBoundN_iff_adjoint_hasNUCCBoundK hA C]

end AdjointNU

section DualCounterexample

/-- One-dimensional continuous ramp output $C(t) = [\min(1, \max(0, t + 1))]$. -/
@[nolint defsWithUnderscore]
noncomputable def rampOutput (t : ℝ) : Mat[Fin 1,Fin 1] :=
  Matrix.of fun _ _ ↦ min 1 (max 0 (t + 1))

/-- Definitional expansion of `rampOutput`. -/
theorem rampOutput_def :
    rampOutput = fun t ↦ Matrix.of fun _ _ : Fin 1 ↦ min 1 (max 0 (t + 1)) := by rfl

/-- Entrywise evaluation of `rampOutput`. -/
@[simp] theorem rampOutput_apply (t : ℝ) (i j : Fin 1) :
    rampOutput t i j = min 1 (max 0 (t + 1)) := by rfl

/-- Continuity of `rampOutput`. -/
theorem continuous_rampOutput : Continuous rampOutput := by
  rw [rampOutput_def]
  exact continuous_matrix fun _ _ ↦
    continuous_const.min (continuous_const.max (continuous_id.add continuous_const))

/-- The 1D zero-plant system with output `rampOutput` is NUCO. -/
theorem isNUCO_zero_rampOutput :
    IsNUCO (fun _ : ℝ ↦ (0 : Mat[Fin 1,Fin 1])) rampOutput := by
  let A₀ : ℝ → Mat[Fin 1,Fin 1] := fun _ ↦ 0
  have hA₀ : Continuous A₀ := continuous_const
  have hC₀ : Continuous rampOutput := continuous_rampOutput
  let f : ℝ → ℝ := fun s ↦ (min 1 (max 0 (s + 1))) ^ 2
  have hf_cont : Continuous f :=
    (continuous_const.min (continuous_const.max (continuous_id.add continuous_const))).pow 2
  have hf_ge : ∀ s, 0 ≤ f s := fun s ↦ sq_nonneg _
  have hf_le : ∀ s, f s ≤ 1 := fun s ↦ by
    have h0 : 0 ≤ min 1 (max 0 (s + 1)) := le_min zero_le_one (le_max_left _ _)
    have h1 : min 1 (max 0 (s + 1)) ≤ 1 := min_le_left _ _
    simpa [f, sq] using mul_le_mul h1 h1 h0 zero_le_one
  have hf_one : ∀ s, 0 ≤ s → f s = 1 := fun s hs ↦ by
    have hmax : max 0 (s + 1) = s + 1 := max_eq_right (by linarith)
    have hmin : min 1 (s + 1) = 1 := min_eq_left (by linarith)
    simp [f, hmax, hmin]
  rw [isNUCO_iff]
  refine ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl,
    fun _ ↦ 1, fun _ ↦ 1, fun s ↦ s + 1, fun s ↦ s + 1,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
    fun s hs ↦ by linarith, fun s hs ↦ by linarith,
    fun r ↦ ⟨|r| + 1, by positivity, fun σ hσ ↦ ?_⟩⟩
  have hσ_ge1 : 1 ≤ σ := (by linarith [abs_nonneg r] : (1 : ℝ) ≤ |r| + 1).trans hσ
  have hM_eq : ∀ v : EucS[Fin 1], ‖v‖ = 1 →
      ⟪v, Euc[M[A₀,rampOutput,r,r + σ]] v⟫ = ∫ s in r..(r + σ), f s := fun v hv ↦ by
    rw [inner_observabilityGramianM hA₀ hC₀ r (r + σ) v]
    refine integral_congr fun s _ ↦ ?_
    rw [transitionMatrix_zero_const s r, Matrix.mul_one, norm_eucApply_finOne_sq _ hv]
    simp [f]
  have hN_eq : N[A₀,rampOutput,r,r + σ] = M[A₀,rampOutput,r,r + σ] := by
    rw [observabilityGramianN_eq_mul_M hA₀ hC₀, transitionMatrix_zero_const,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hInt_ge : 1 ≤ ∫ s in r..(r + σ), f s := by
    by_cases hr : 0 ≤ r
    · have heq : ∫ s in r..(r + σ), f s = ∫ _ in r..(r + σ), (1 : ℝ) :=
        integral_congr fun s hs ↦ by
          rw [uIcc_of_le (by linarith)] at hs; exact hf_one s (hr.trans hs.1)
      rw [heq]; simp [hσ_ge1]
    · have hr0 : r ≤ 0 := (not_le.mp hr).le
      have hr1 : 1 ≤ r + σ := by have hab : |r| = -r := abs_of_nonpos hr0; linarith
      have hi1 : IntervalIntegrable f volume r 0 := hf_cont.intervalIntegrable _ _
      have hi2 : IntervalIntegrable f volume 0 1 := hf_cont.intervalIntegrable _ _
      have hi3 : IntervalIntegrable f volume 1 (r + σ) := hf_cont.intervalIntegrable _ _
      have hsplit : ∫ s in r..(r + σ), f s =
          (∫ s in r..0, f s) + (∫ s in (0 : ℝ)..1, f s) + ∫ s in 1..(r + σ), f s := by
        rw [← integral_add_adjacent_intervals (hi1.trans hi2) hi3,
          ← integral_add_adjacent_intervals hi1 hi2]
      have hp1 : 0 ≤ ∫ s in r..0, f s := integral_nonneg hr0 fun s _ ↦ hf_ge s
      have hp3 : 0 ≤ ∫ s in 1..(r + σ), f s := integral_nonneg hr1 fun s _ ↦ hf_ge s
      have hp2 : ∫ s in (0 : ℝ)..1, f s = 1 :=
        (integral_congr fun s hs ↦
          hf_one s (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs).1).trans (by simp)
      linarith
  have hInt_le : ∫ s in r..(r + σ), f s ≤ σ + 1 := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) (by linarith : r ≤ r + σ)
      (hf_cont.intervalIntegrable r (r + σ)) (continuous_const.intervalIntegrable r (r + σ))
      fun s _ ↦ hf_le s
    have hconst : ∫ _ in r..(r + σ), (1 : ℝ) = σ := by simp
    exact (hle.trans_eq hconst).trans (by linarith)
  have hsymm := isSymm_observabilityGramianM hA₀ hC₀ r (r + σ)
  have hM_bound : LE[0,(fun _ ↦ (1 : ℝ)),|r|,σ,M[A₀,rampOutput,r,r + σ],0,(fun s ↦ s + 1)] := by
    rw [show (-2 * (0 : ℝ) * |r|) = 0 by ring, show (2 * (0 : ℝ) * |r|) = 0 by ring,
      exp_zero, one_mul, one_mul]
    exact ⟨(smul_one_le_iff_forall_norm_eq_one hsymm 1).mpr fun v hv ↦ by rwa [hM_eq v hv],
      (le_smul_one_iff_forall_norm_eq_one hsymm (σ + 1)).mpr fun v hv ↦ by rwa [hM_eq v hv]⟩
  exact ⟨hM_bound, hN_eq ▸ hM_bound⟩

private theorem dual_zero_rampOutput_W_eq_zero {b : ℝ} (hb : 1 ≤ b) :
    W[dualMatrix (fun _ : ℝ ↦ (0 : Mat[Fin 1,Fin 1])),dualMatrix rampOutput,1,b] = 0 := by
  rw [controllabilityGramianW_def]
  refine (integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le hb] at hs
  have hC0 : dualMatrix rampOutput s = 0 := by
    ext i j; simp [dualMatrix_apply, max_eq_left (by linarith [hs.1] : -s + 1 ≤ 0)]
  rw [hC0]; simp

/-- The dual of the 1D zero-plant ramp-output system is not completely controllable. -/
theorem not_isCompletelyControllable_dual_zero_rampOutput :
    ¬ IsCompletelyControllable
      (dualMatrix (fun _ : ℝ ↦ (0 : Mat[Fin 1,Fin 1]))) (dualMatrix rampOutput) := by
  rw [isCompletelyControllable_iff_forall_exists_posDef_W (continuous_dualMatrix continuous_const)
    (continuous_dualMatrix continuous_rampOutput)]
  push Not
  refine ⟨1, fun t_f htf ↦ ?_⟩
  rw [dual_zero_rampOutput_W_eq_zero htf.le]
  intro hpos
  have h0 := (posDef_iff_forall_inner_pos Matrix.isSymm_zero).mp hpos (EuclideanSpace.single 0 1)
    (by intro h; have := congrFun (congrArg WithLp.ofLp h) 0; simp at this)
  simp at h0

/-- The dual of the 1D zero-plant ramp-output system fails literal NUCC. -/
theorem not_isNUCC_dual_zero_rampOutput :
    ¬ IsNUCC (dualMatrix (fun _ : ℝ ↦ (0 : Mat[Fin 1,Fin 1]))) (dualMatrix rampOutput) := by
  rw [isNUCC_iff_hasNUCCBoundW_and_hasNUCCBoundK, hasNUCCBoundW_iff]
  rintro ⟨⟨c, _, _, _, f, _, hf, _, hb⟩, _⟩
  obtain ⟨q, hq, hqb⟩ := hb 1
  have hle := (hqb q le_rfl).1
  rw [dual_zero_rampOutput_W_eq_zero (by linarith)] at hle
  have hv := (smul_one_le_iff_forall_norm_eq_one Matrix.isSymm_zero _).mp hle
    (EuclideanSpace.single 0 1) (by simp)
  have hpos : 0 < exp (-2 * c * 1) * f q := mul_pos (exp_pos _) (hf q hq.le)
  simp only [map_zero, zero_apply, inner_zero_right] at hv
  linarith

/-- The dual of the 1D zero-plant ramp-output system still fails the two-sided $|t|$-exponent
variant of NUCC. -/
theorem not_isNUCC_dual_zero_rampOutput_abs :
    ¬ ∃ c d e k : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ k ∧ ∃ f g u v : R2R,
      IsPosOnNonneg f ∧ IsPosOnNonneg g ∧ IsPosOnNonneg u ∧ IsPosOnNonneg v ∧
      ∀ r, ∃ q > 0, ∀ s ≥ q,
        LE[c,f,|r|,s,W[dualMatrix (fun _ : ℝ ↦ (0 : Mat[Fin 1,Fin 1])),
          dualMatrix rampOutput,r,r + s],d,u] ∧
        LE[e,g,|r|,s,K[dualMatrix (fun _ : ℝ ↦ (0 : Mat[Fin 1,Fin 1])),
          dualMatrix rampOutput,r,r + s],k,v] := by
  rintro ⟨c, _, _, _, _, _, _, _, f, _, _, _, hf, _, _, _, h⟩
  obtain ⟨q, hq, hqb⟩ := h 1
  have hle := (hqb q le_rfl).1.1
  rw [dual_zero_rampOutput_W_eq_zero (by linarith)] at hle
  have hv := (smul_one_le_iff_forall_norm_eq_one Matrix.isSymm_zero _).mp hle
    (EuclideanSpace.single 0 1) (by simp)
  have hpos : 0 < exp (-2 * c * |(1 : ℝ)|) * f q := mul_pos (exp_pos _) (hf q hq.le)
  simp only [map_zero, zero_apply, inner_zero_right] at hv
  linarith

end DualCounterexample

section BoundedDualRepair
variable {n p m : Type*} [Fintype n] [DecidableEq n]

/-- Uniform-horizon two-sided $|t|$-exponent non-uniform Loewner bounds on $W(t, t + \sigma)$. -/
@[nolint defsWithUnderscore]
def HasBoundedNUCCAbsBoundW [Fintype p] (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) (d₀ : ℝ) : Prop :=
  ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
    ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,W[A,B,r,r + s],d,g]

/-- Definitional expansion of `HasBoundedNUCCAbsBoundW`. -/
theorem hasBoundedNUCCAbsBoundW_def [Fintype p] (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) (d₀ : ℝ) :
    HasBoundedNUCCAbsBoundW A B d₀ = (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
      IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
      ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,W[A,B,r,r + s],d,g]) := by rfl

/-- Characterization of `HasBoundedNUCCAbsBoundW`. -/
@[simp] theorem hasBoundedNUCCAbsBoundW_iff [Fintype p] (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p])
    (d₀ : ℝ) :
    HasBoundedNUCCAbsBoundW A B d₀ ↔ (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
      IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
      ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,W[A,B,r,r + s],d,g]) := by rfl

/-- Uniform-horizon two-sided $|t|$-exponent non-uniform Loewner bounds on $K(t, t + \sigma)$. -/
@[nolint defsWithUnderscore]
def HasBoundedNUCCAbsBoundK [Fintype p] (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) (d₀ : ℝ) : Prop :=
  ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
    ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,K[A,B,r,r + s],d,g]

/-- Definitional expansion of `HasBoundedNUCCAbsBoundK`. -/
theorem hasBoundedNUCCAbsBoundK_def [Fintype p] (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) (d₀ : ℝ) :
    HasBoundedNUCCAbsBoundK A B d₀ = (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
      IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
      ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,K[A,B,r,r + s],d,g]) := by rfl

/-- Characterization of `HasBoundedNUCCAbsBoundK`. -/
@[simp] theorem hasBoundedNUCCAbsBoundK_iff [Fintype p] (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p])
    (d₀ : ℝ) :
    HasBoundedNUCCAbsBoundK A B d₀ ↔ (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
      IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
      ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,K[A,B,r,r + s],d,g]) := by rfl

/-- Uniform-horizon non-uniform complete observability on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsBoundedNUCO [Fintype m] (A : ℝ → Mat[n,n]) (C : ℝ → Mat[m,n]) : Prop :=
  ∃ d₀ > 0, HasBoundedNUCOBoundM A C d₀ ∧ HasBoundedNUCOBoundN A C d₀

/-- Definitional expansion of `IsBoundedNUCO`. -/
theorem isBoundedNUCO_def [Fintype m] (A : ℝ → Mat[n,n]) (C : ℝ → Mat[m,n]) :
    IsBoundedNUCO A C = (∃ d₀ > 0, HasBoundedNUCOBoundM A C d₀ ∧ HasBoundedNUCOBoundN A C d₀) :=
  by rfl

/-- Characterization of `IsBoundedNUCO`. -/
@[simp] theorem isBoundedNUCO_iff [Fintype m] (A : ℝ → Mat[n,n]) (C : ℝ → Mat[m,n]) :
    IsBoundedNUCO A C ↔ ∃ d₀ > 0, HasBoundedNUCOBoundM A C d₀ ∧ HasBoundedNUCOBoundN A C d₀ :=
  by rfl

/-- Uniform-horizon two-sided $|t|$-exponent non-uniform complete controllability on
$\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsBoundedNUCCAbs [Fintype p] (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) : Prop :=
  ∃ d₀ > 0, HasBoundedNUCCAbsBoundW A B d₀ ∧ HasBoundedNUCCAbsBoundK A B d₀

/-- Definitional expansion of `IsBoundedNUCCAbs`. -/
theorem isBoundedNUCCAbs_def [Fintype p] (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) :
    IsBoundedNUCCAbs A B =
      (∃ d₀ > 0, HasBoundedNUCCAbsBoundW A B d₀ ∧ HasBoundedNUCCAbsBoundK A B d₀) := by rfl

/-- Characterization of `IsBoundedNUCCAbs`. -/
@[simp] theorem isBoundedNUCCAbs_iff [Fintype p] (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) :
    IsBoundedNUCCAbs A B ↔
      ∃ d₀ > 0, HasBoundedNUCCAbsBoundW A B d₀ ∧ HasBoundedNUCCAbsBoundK A B d₀ := by rfl

variable [Fintype m] {A : ℝ → Mat[n,n]} (hA : Continuous A) (C : ℝ → Mat[m,n])
include hA

/-- Uniform-horizon $M$-observability bounds on $(A, C)$ equal uniform-horizon
$|t|$-exponent $K$-controllability bounds on $(A^d, C^d)$. -/
theorem hasBoundedNUCOBoundM_iff_dual_hasBoundedNUCCAbsBoundK {d₀ : ℝ} (hd₀ : 0 ≤ d₀) :
    HasBoundedNUCOBoundM A C d₀ ↔
      HasBoundedNUCCAbsBoundK (dualMatrix A) (dualMatrix C) d₀ := by
  rw [hasBoundedNUCOBoundM_iff, hasBoundedNUCCAbsBoundK_iff]
  exact bounded_dual_abs_iff (fun a b ↦ M[A,C,a,b])
    (fun a b ↦ K[dualMatrix A,dualMatrix C,a,b]) (observabilityGramianM_eq_dual_K hA C) hd₀

/-- Uniform-horizon $N$-observability bounds on $(A, C)$ equal uniform-horizon
$|t|$-exponent $W$-controllability bounds on $(A^d, C^d)$. -/
theorem hasBoundedNUCOBoundN_iff_dual_hasBoundedNUCCAbsBoundW {d₀ : ℝ} (hd₀ : 0 ≤ d₀) :
    HasBoundedNUCOBoundN A C d₀ ↔
      HasBoundedNUCCAbsBoundW (dualMatrix A) (dualMatrix C) d₀ := by
  rw [hasBoundedNUCOBoundN_iff, hasBoundedNUCCAbsBoundW_iff]
  exact bounded_dual_abs_iff (fun a b ↦ N[A,C,a,b])
    (fun a b ↦ W[dualMatrix A,dualMatrix C,a,b]) (observabilityGramianN_eq_dual_W hA C) hd₀

/-- Uniform-horizon NUCO for $(A, C)$ holds iff the dual system $(A^d, C^d)$ is
uniform-horizon $|t|$-exponent NUCC. -/
theorem isBoundedNUCO_iff_dual_isBoundedNUCCAbs :
    IsBoundedNUCO A C ↔ IsBoundedNUCCAbs (dualMatrix A) (dualMatrix C) := by
  rw [isBoundedNUCO_iff, isBoundedNUCCAbs_iff]
  refine exists_congr fun d₀ ↦ and_congr_right fun hd₀ ↦ ?_
  rw [hasBoundedNUCOBoundM_iff_dual_hasBoundedNUCCAbsBoundK hA C hd₀.le,
    hasBoundedNUCOBoundN_iff_dual_hasBoundedNUCCAbsBoundW hA C hd₀.le, and_comm]

end BoundedDualRepair

/-- The dual of the 1D zero-plant ramp-output system fails uniform-horizon $|t|$-exponent
NUCC. -/
theorem not_isBoundedNUCCAbs_dual_zero_rampOutput :
    ¬ IsBoundedNUCCAbs (dualMatrix (fun _ : ℝ ↦ (0 : Mat[Fin 1,Fin 1])))
      (dualMatrix rampOutput) := by
  rw [isBoundedNUCCAbs_iff]
  rintro ⟨d₀, hd₀, hW, _⟩
  rw [hasBoundedNUCCAbsBoundW_iff] at hW
  obtain ⟨c, _, _, _, f, _, hf, _, hb⟩ := hW
  have hle := (hb 1 d₀ le_rfl).1
  rw [dual_zero_rampOutput_W_eq_zero (by linarith)] at hle
  have hv := (smul_one_le_iff_forall_norm_eq_one Matrix.isSymm_zero _).mp hle
    (EuclideanSpace.single 0 1) (by simp)
  have hpos : 0 < exp (-2 * c * |(1 : ℝ)|) * f d₀ := mul_pos (exp_pos _) (hf d₀ hd₀.le)
  simp only [map_zero, zero_apply, inner_zero_right] at hv
  linarith

end AdjointAndDualNU

section NonUniformTriads

section NonUniformCC
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
variable {A : ℝ → Mat[n,n]} (hA : Continuous A) {B : ℝ → Mat[n,p]} (hB : Continuous B)
include hA hB

/-- The non-uniform Kalman condition and non-uniform $W$-bounds imply non-uniform
$K$-bounds. -/
theorem hasNUCCBoundK_of_hasNonUniformKalman_of_hasNUCCBoundW
    (hKal : HasNonUniformKalman A) (hW : HasNUCCBoundW A B) : HasNUCCBoundK A B := by
  rw [hasNonUniformKalman_iff] at hKal
  rw [hasNUCCBoundW_iff] at hW
  rw [hasNUCCBoundK_iff]
  obtain ⟨ν, hν, α, hα_pos, _, hα⟩ := hKal
  obtain ⟨μ₀, μ₁, _, _, α₀, α₁, hα₀, hα₁, hb⟩ := hW
  refine ⟨0, 0, le_rfl, le_rfl,
    fun s ↦ exp (-2 * (μ₀ + ν) * s) * (α₀ s / (exp (ν * s) * α s) ^ 2),
    fun s ↦ exp (2 * (μ₁ + ν) * s) * (α₁ s * (α s) ^ 2),
    fun s hs ↦ mul_pos (exp_pos _)
      (div_pos (hα₀ s hs) (pow_pos (mul_pos (exp_pos _) (hα_pos s hs)) 2)),
    fun s hs ↦ mul_pos (exp_pos _)
      (mul_pos (hα₁ s hs) (pow_pos (hα_pos s hs) 2)),
    fun r ↦ ?_⟩
  obtain ⟨q, hq, hqb⟩ := hb r
  refine ⟨max q |r|, lt_max_of_lt_left hq, fun s hs ↦ ?_⟩
  have hrs : |r| ≤ s := (le_max_right q |r|).trans hs
  have hs0 : 0 ≤ s := (abs_nonneg r).trans hrs
  have hW_b := hqb s ((le_max_left q |r|).trans hs)
  have hsymm := isSymm_controllabilityGramianW hA hB r (r + s)
  have hQ_pos : 0 < exp (ν * |r|) * (exp (ν * s) * α s) :=
    mul_pos (exp_pos _) (mul_pos (exp_pos _) (hα_pos s hs0))
  have hQ_norm : ‖Φ[A,r,r + s]‖ ≤ exp (ν * |r|) * (exp (ν * s) * α s) := by
    have h1 := hα r (r + s)
    rw [show r - (r + s) = -s by ring, abs_neg, abs_of_nonneg hs0] at h1
    have habs : |r + s| ≤ |r| + s := (abs_add_le r s).trans_eq (by rw [abs_of_nonneg hs0])
    calc ‖Φ[A,r,r + s]‖ ≤ exp (ν * |r + s|) * α s := h1
      _ ≤ exp (ν * (|r| + s)) * α s :=
          mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hν.le))
            (hα_pos s hs0).le
      _ = exp (ν * |r|) * (exp (ν * s) * α s) := by rw [mul_add, exp_add, mul_assoc]
  have hP_norm : ‖Φ[A,r + s,r]‖ ≤ exp (ν * |r|) * α s := by
    simpa [add_sub_cancel_left, abs_of_nonneg hs0] using hα (r + s) r
  rw [controllabilityGramianK_eq_mul_W hA hB r (r + s)]
  refine ⟨(smul_one_le_smul_one ?_).trans (smul_one_le_conj_of_bound hsymm
      (mul_pos (exp_pos _) (hα₀ s hs0)).le hQ_pos hW_b.1
      (transitionMatrix_mul_swap hA (r + s) r) hQ_norm),
    (conj_le_smul_one_of_bound hsymm (mul_pos (exp_pos _) (hα₁ s hs0)).le hW_b.2
      hP_norm).trans (smul_one_le_smul_one ?_)⟩
  · rw [show (-2 * (0 : ℝ) * r) = 0 by ring, exp_zero, one_mul]
    have hD_pos : 0 < (exp (ν * s) * α s) ^ 2 := pow_pos (mul_pos (exp_pos _) (hα_pos s hs0)) 2
    have hsq : (exp (ν * |r|) * (exp (ν * s) * α s)) ^ 2 =
        exp (2 * ν * |r|) * (exp (ν * s) * α s) ^ 2 := by
      rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat, mul_assoc]
    rw [hsq]
    refine (le_div_iff₀ (mul_pos (exp_pos _) hD_pos)).mpr ?_
    have hexp : exp (-2 * (μ₀ + ν) * s) * exp (2 * ν * |r|) ≤ exp (-2 * μ₀ * r) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith [le_abs_self r])
    calc exp (-2 * (μ₀ + ν) * s) * (α₀ s / (exp (ν * s) * α s) ^ 2) *
          (exp (2 * ν * |r|) * (exp (ν * s) * α s) ^ 2)
        = (exp (-2 * (μ₀ + ν) * s) * exp (2 * ν * |r|)) * α₀ s := by
            field_simp [hD_pos.ne', (hα_pos s hs0).ne']
      _ ≤ exp (-2 * μ₀ * r) * α₀ s := mul_le_mul_of_nonneg_right hexp (hα₀ s hs0).le
  · rw [show (2 * (0 : ℝ) * r) = 0 by ring, exp_zero, one_mul]
    have hsq : (exp (ν * |r|) * α s) ^ 2 = exp (2 * ν * |r|) * α s ^ 2 := by
      rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat, mul_assoc]
    rw [hsq]
    have hexp : exp (2 * μ₁ * r) * exp (2 * ν * |r|) ≤ exp (2 * (μ₁ + ν) * s) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith [le_abs_self r])
    calc exp (2 * μ₁ * r) * α₁ s * (exp (2 * ν * |r|) * α s ^ 2)
        = (exp (2 * μ₁ * r) * exp (2 * ν * |r|)) * (α₁ s * α s ^ 2) := by ring
      _ ≤ exp (2 * (μ₁ + ν) * s) * (α₁ s * α s ^ 2) :=
          mul_le_mul_of_nonneg_right hexp (mul_pos (hα₁ s hs0) (pow_pos (hα_pos s hs0) 2)).le

/-- The non-uniform Kalman condition and non-uniform $K$-bounds imply non-uniform
$W$-bounds. -/
theorem hasNUCCBoundW_of_hasNonUniformKalman_of_hasNUCCBoundK
    (hKal : HasNonUniformKalman A) (hK : HasNUCCBoundK A B) : HasNUCCBoundW A B := by
  rw [hasNonUniformKalman_iff] at hKal
  rw [hasNUCCBoundK_iff] at hK
  rw [hasNUCCBoundW_iff]
  obtain ⟨ν, hν, α, hα_pos, _, hα⟩ := hKal
  obtain ⟨k₀, k₁, _, _, β₀, β₁, hβ₀, hβ₁, hb⟩ := hK
  refine ⟨0, 0, le_rfl, le_rfl,
    fun s ↦ exp (-2 * (k₀ + ν) * s) * (β₀ s / (α s) ^ 2),
    fun s ↦ exp (2 * (k₁ + ν) * s) * (β₁ s * (exp (ν * s) * α s) ^ 2),
    fun s hs ↦ mul_pos (exp_pos _) (div_pos (hβ₀ s hs) (pow_pos (hα_pos s hs) 2)),
    fun s hs ↦ mul_pos (exp_pos _)
      (mul_pos (hβ₁ s hs) (pow_pos (mul_pos (exp_pos _) (hα_pos s hs)) 2)),
    fun r ↦ ?_⟩
  obtain ⟨q, hq, hqb⟩ := hb r
  refine ⟨max q |r|, lt_max_of_lt_left hq, fun s hs ↦ ?_⟩
  have hrs : |r| ≤ s := (le_max_right q |r|).trans hs
  have hs0 : 0 ≤ s := (abs_nonneg r).trans hrs
  have hK_b := hqb s ((le_max_left q |r|).trans hs)
  have hsymm := isSymm_controllabilityGramianK hA hB r (r + s)
  have hQ_pos : 0 < exp (ν * |r|) * α s := mul_pos (exp_pos _) (hα_pos s hs0)
  have hQ_norm : ‖Φ[A,r + s,r]‖ ≤ exp (ν * |r|) * α s := by
    simpa [add_sub_cancel_left, abs_of_nonneg hs0] using hα (r + s) r
  have hP_norm : ‖Φ[A,r,r + s]‖ ≤ exp (ν * |r|) * (exp (ν * s) * α s) := by
    have h1 := hα r (r + s)
    rw [show r - (r + s) = -s by ring, abs_neg, abs_of_nonneg hs0] at h1
    have habs : |r + s| ≤ |r| + s := (abs_add_le r s).trans_eq (by rw [abs_of_nonneg hs0])
    calc ‖Φ[A,r,r + s]‖ ≤ exp (ν * |r + s|) * α s := h1
      _ ≤ exp (ν * (|r| + s)) * α s :=
          mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hν.le))
            (hα_pos s hs0).le
      _ = exp (ν * |r|) * (exp (ν * s) * α s) := by rw [mul_add, exp_add, mul_assoc]
  rw [controllabilityGramianW_eq_mul_K hA hB r (r + s)]
  refine ⟨(smul_one_le_smul_one ?_).trans (smul_one_le_conj_of_bound hsymm
      (mul_pos (exp_pos _) (hβ₀ s hs0)).le hQ_pos hK_b.1
      (transitionMatrix_mul_swap hA r (r + s)) hQ_norm),
    (conj_le_smul_one_of_bound hsymm (mul_pos (exp_pos _) (hβ₁ s hs0)).le hK_b.2
      hP_norm).trans (smul_one_le_smul_one ?_)⟩
  · rw [show (-2 * (0 : ℝ) * r) = 0 by ring, exp_zero, one_mul]
    have hD_pos : 0 < α s ^ 2 := pow_pos (hα_pos s hs0) 2
    have hsq : (exp (ν * |r|) * α s) ^ 2 = exp (2 * ν * |r|) * α s ^ 2 := by
      rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat, mul_assoc]
    rw [hsq]
    refine (le_div_iff₀ (mul_pos (exp_pos _) hD_pos)).mpr ?_
    have hexp : exp (-2 * (k₀ + ν) * s) * exp (2 * ν * |r|) ≤ exp (-2 * k₀ * r) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith [le_abs_self r])
    calc exp (-2 * (k₀ + ν) * s) * (β₀ s / α s ^ 2) * (exp (2 * ν * |r|) * α s ^ 2)
        = (exp (-2 * (k₀ + ν) * s) * exp (2 * ν * |r|)) * β₀ s := by
            field_simp [hD_pos.ne', (hα_pos s hs0).ne']
      _ ≤ exp (-2 * k₀ * r) * β₀ s := mul_le_mul_of_nonneg_right hexp (hβ₀ s hs0).le
  · rw [show (2 * (0 : ℝ) * r) = 0 by ring, exp_zero, one_mul]
    have hsq : (exp (ν * |r|) * (exp (ν * s) * α s)) ^ 2 =
        exp (2 * ν * |r|) * (exp (ν * s) * α s) ^ 2 := by
      rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat, mul_assoc]
    rw [hsq]
    have hexp : exp (2 * k₁ * r) * exp (2 * ν * |r|) ≤ exp (2 * (k₁ + ν) * s) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith [le_abs_self r])
    calc exp (2 * k₁ * r) * β₁ s * (exp (2 * ν * |r|) * (exp (ν * s) * α s) ^ 2)
        = (exp (2 * k₁ * r) * exp (2 * ν * |r|)) * (β₁ s * (exp (ν * s) * α s) ^ 2) := by ring
      _ ≤ exp (2 * (k₁ + ν) * s) * (β₁ s * (exp (ν * s) * α s) ^ 2) :=
          mul_le_mul_of_nonneg_right hexp
            (mul_pos (hβ₁ s hs0) (pow_pos (mul_pos (exp_pos _) (hα_pos s hs0)) 2)).le

/-- Uniform-horizon two-sided $|t|$-exponent non-uniform bounds on $W$ and $K$ ($d_0 > 0$)
imply the two-sided non-uniform Kalman condition, without regularity assumptions on the
bounding functions. -/
theorem hasNonUniformKalman_of_hasBoundedNUCCAbsBoundW_of_hasBoundedNUCCAbsBoundK {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hW : HasBoundedNUCCAbsBoundW A B d₀) (hK : HasBoundedNUCCAbsBoundK A B d₀) :
    HasNonUniformKalman A := by
  rw [hasBoundedNUCCAbsBoundW_iff] at hW
  rw [hasBoundedNUCCAbsBoundK_iff] at hK
  rw [hasNonUniformKalman_iff]
  obtain ⟨μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, hWb⟩ := hW
  obtain ⟨k₀, k₁, hk₀, hk₁, β₀, β₁, hβ₀, hβ₁, hKb⟩ := hK
  let μ : ℝ := max μ₀ (max μ₁ (max k₀ k₁))
  have hμ_nonneg : 0 ≤ μ := hμ₀.trans (le_max_left _ _)
  have hμ₀_le : μ₀ ≤ μ := le_max_left _ _
  have hμ₁_le : μ₁ ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hk₀_le : k₀ ≤ μ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hk₁_le : k₁ ≤ μ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let S : ℕ → ℝ := fun k ↦ (max 1 k : ℝ) * d₀
  have hS_ge : ∀ k, d₀ ≤ S k := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ (max 1 k : ℕ) := by exact_mod_cast le_max_left 1 k
    simpa [S] using mul_le_mul_of_nonneg_right hk1 hd₀.le
  have hS_pos : ∀ k, 0 < S k := fun k ↦ hd₀.trans_le (hS_ge k)
  let coeff : ℕ → ℝ := fun k ↦
    exp (3 * μ * S k) * max (sqrt ((β₁ (S k) + α₁ (S k)) / α₀ (S k)))
      (sqrt ((β₁ (S k) + α₁ (S k)) / β₀ (S k)))
  have hcoeff_pos : ∀ k, 0 < coeff k := fun k ↦ by
    have ha₀ := hα₀ (S k) (hS_pos k).le
    have ha₁ := hα₁ (S k) (hS_pos k).le
    have hb₀ := hβ₀ (S k) (hS_pos k).le
    have hb₁ := hβ₁ (S k) (hS_pos k).le
    exact mul_pos (exp_pos _)
      (lt_max_of_lt_left (sqrt_pos.mpr (div_pos (add_pos hb₁ ha₁) ha₀)))
  have combine_sqrt : ∀ {E₀ E₁ F₀ a₀ a₁ b₁ v S₀ : ℝ}, 0 < a₀ → 0 ≤ a₁ → 0 ≤ b₁ →
      E₀ / F₀ ≤ exp (4 * μ * v + 6 * μ * S₀) →
      E₁ / F₀ ≤ exp (4 * μ * v + 6 * μ * S₀) → 0 < F₀ →
      sqrt ((E₀ * b₁ + E₁ * a₁) / (F₀ * a₀)) ≤
        exp (2 * μ * v) * (exp (3 * μ * S₀) * sqrt ((b₁ + a₁) / a₀)) := by
    intro E₀ E₁ F₀ a₀ a₁ b₁ v S₀ ha₀ ha₁ hb₁ h1 h2 hF₀
    have hdiv : (E₀ * b₁ + E₁ * a₁) / (F₀ * a₀) ≤
        exp (4 * μ * v + 6 * μ * S₀) * ((b₁ + a₁) / a₀) := by
      have heq : (E₀ * b₁ + E₁ * a₁) / (F₀ * a₀) = ((E₀ / F₀) * b₁ + (E₁ / F₀) * a₁) / a₀ := by
        field_simp [ha₀.ne', hF₀.ne']
      rw [heq]
      refine (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right h1 hb₁)
        (mul_le_mul_of_nonneg_right h2 ha₁)) ha₀.le).trans_eq ?_
      ring
    refine (sqrt_le_sqrt hdiv).trans_eq ?_
    rw [sqrt_mul (exp_pos _).le,
      show (4 * μ * v + 6 * μ * S₀ : ℝ) = (2 * μ * v + 3 * μ * S₀) + (2 * μ * v + 3 * μ * S₀)
        by ring,
      exp_add, sqrt_mul_self (exp_pos _).le, exp_add, mul_assoc]
  have hsub_K : ∀ (k : ℕ) (t τ : ℝ), t ≤ τ → τ ≤ t + S k →
      ‖Φ[A,τ,t]‖ ≤ exp (2 * μ * |t|) * coeff k := fun k t τ htτ hτS ↦ by
    have ha₀ := hα₀ (S k) (hS_pos k).le
    have ha₁ := hα₁ (S k) (hS_pos k).le
    have hb₁ := hβ₁ (S k) (hS_pos k).le
    have hW_lo := (hWb t (S k) (hS_ge k)).1
    have hK_hi := (controllabilityGramianK_mono_left hA hB (by linarith : τ - S k ≤ t) τ).trans
      (by simpa only [sub_add_cancel] using (hKb (τ - S k) (S k) (hS_ge k)).2)
    have hW_hi := (controllabilityGramianW_mono_right hA hB τ
      (by linarith : t + S k ≤ τ + S k)).trans (hWb τ (S k) (hS_ge k)).2
    have hsum_le : K[A,B,t,τ] + W[A,B,τ,t + S k] ≤
        (exp (2 * k₁ * |τ - S k|) * β₁ (S k) + exp (2 * μ₁ * |τ|) * α₁ (S k)) • Iₙ := by
      simpa [add_smul] using add_le_add hK_hi hW_hi
    have hnorm := norm_le_sqrt_div_of_conj_loewner
      (isSymm_controllabilityGramianW hA hB t (t + S k))
      ((isSymm_controllabilityGramianK hA hB t τ).add
        (isSymm_controllabilityGramianW hA hB τ (t + S k)))
      (mul_pos (exp_pos _) ha₀) (by positivity) (conj_W_eq_K_add_W hA hB t τ (S k)) hW_lo hsum_le
    have hτt : |τ| ≤ |t| + S k := by
      have h1 : |τ - t| ≤ S k := by rw [abs_of_nonneg (sub_nonneg.mpr htτ)]; linarith
      calc |τ| = |t + (τ - t)| := by ring_nf
        _ ≤ |t| + |τ - t| := abs_add_le _ _
        _ ≤ |t| + S k := by linarith
    have hτSt : |τ - S k| ≤ |t| + S k := by
      have h1 : |τ - S k - t| ≤ S k := by rw [abs_of_nonpos (by linarith)]; linarith
      calc |τ - S k| = |t + (τ - S k - t)| := by ring_nf
        _ ≤ |t| + |τ - S k - t| := abs_add_le _ _
        _ ≤ |t| + S k := by linarith
    have hsqrt := combine_sqrt (E₀ := exp (2 * k₁ * |τ - S k|))
      (E₁ := exp (2 * μ₁ * |τ|)) (F₀ := exp (-2 * μ₀ * |t|)) (v := |t|) (S₀ := S k)
      ha₀ ha₁.le hb₁.le
      (by rw [← exp_sub]; exact exp_le_exp.mpr (by nlinarith [abs_nonneg t, hS_pos k]))
      (by rw [← exp_sub]; exact exp_le_exp.mpr (by nlinarith [abs_nonneg t, hS_pos k]))
      (exp_pos _)
    exact hnorm.trans (hsqrt.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le) (exp_pos _).le))
  have hsub_W : ∀ (k : ℕ) (t τ : ℝ), t ≤ τ → τ ≤ t + S k →
      ‖Φ[A,t,τ]‖ ≤ exp (2 * μ * |τ|) * coeff k := fun k t τ htτ hτS ↦ by
    have ha₁ := hα₁ (S k) (hS_pos k).le
    have hb₀ := hβ₀ (S k) (hS_pos k).le
    have hb₁ := hβ₁ (S k) (hS_pos k).le
    have hK_lo : (exp (-2 * k₀ * |τ - S k|) * β₀ (S k)) • Iₙ ≤ K[A,B,τ - S k,τ] := by
      simpa only [sub_add_cancel] using (hKb (τ - S k) (S k) (hS_ge k)).1
    have hK_hi := (controllabilityGramianK_mono_left hA hB
      (by linarith : t - S k ≤ τ - S k) t).trans
      (by simpa only [sub_add_cancel] using (hKb (t - S k) (S k) (hS_ge k)).2)
    have hW_hi := (controllabilityGramianW_mono_right hA hB t hτS).trans (hWb t (S k) (hS_ge k)).2
    have hsum_le : K[A,B,τ - S k,t] + W[A,B,t,τ] ≤
        (exp (2 * k₁ * |t - S k|) * β₁ (S k) + exp (2 * μ₁ * |t|) * α₁ (S k)) • Iₙ := by
      simpa [add_smul] using add_le_add hK_hi hW_hi
    have hnorm := norm_le_sqrt_div_of_conj_loewner
      (isSymm_controllabilityGramianK hA hB (τ - S k) τ)
      ((isSymm_controllabilityGramianK hA hB (τ - S k) t).add
        (isSymm_controllabilityGramianW hA hB t τ))
      (mul_pos (exp_pos _) hb₀) (by positivity) (conj_K_eq_K_add_W hA hB t τ (S k)) hK_lo hsum_le
    have htτ_abs : |t| ≤ |τ| + S k := by
      have h1 : |t - τ| ≤ S k := by rw [abs_of_nonpos (sub_nonpos.mpr htτ)]; linarith
      calc |t| = |τ + (t - τ)| := by ring_nf
        _ ≤ |τ| + |t - τ| := abs_add_le _ _
        _ ≤ |τ| + S k := by linarith
    have hτS_abs : |τ - S k| ≤ |τ| + S k :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hS_pos k).le])
    have htS_abs : |t - S k| ≤ |τ| + 2 * S k := by
      have h1 : |t - S k - τ| ≤ 2 * S k := by rw [abs_of_nonpos (by linarith)]; linarith
      calc |t - S k| = |τ + (t - S k - τ)| := by ring_nf
        _ ≤ |τ| + |t - S k - τ| := abs_add_le _ _
        _ ≤ |τ| + 2 * S k := by linarith
    have hsqrt := combine_sqrt (E₀ := exp (2 * k₁ * |t - S k|))
      (E₁ := exp (2 * μ₁ * |t|)) (F₀ := exp (-2 * k₀ * |τ - S k|)) (v := |τ|) (S₀ := S k)
      hb₀ ha₁.le hb₁.le
      (by rw [← exp_sub]; exact exp_le_exp.mpr (by nlinarith [abs_nonneg τ, hS_pos k]))
      (by rw [← exp_sub]; exact exp_le_exp.mpr (by nlinarith [abs_nonneg τ, hS_pos k]))
      (exp_pos _)
    exact hnorm.trans (hsqrt.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le) (exp_pos _).le))
  refine ⟨2 * μ + 1, by linarith, fun r ↦ coeff ⌈r / d₀⌉₊,
    fun r _ ↦ hcoeff_pos _, ?_, fun r τ ↦ ?_⟩
  · rw [mapsBoundedToBounded_iff]
    intro R _
    let K : ℕ := ⌈R / d₀⌉₊
    refine ⟨(Finset.Icc 0 K).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le K⟩⟩ coeff,
      fun r hr ↦ ?_⟩
    rw [abs_of_pos (hcoeff_pos _)]
    exact Finset.le_sup' coeff (Finset.mem_Icc.mpr
      ⟨Nat.zero_le _, Nat.ceil_mono (div_le_div_of_nonneg_right hr.2 hd₀.le)⟩)
  · let k : ℕ := ⌈|r - τ| / d₀⌉₊
    have hceil : |r - τ| ≤ S k := by
      have h1 : |r - τ| / d₀ ≤ (k : ℝ) := Nat.le_ceil _
      have h2 : (k : ℝ) ≤ (max 1 k : ℕ) := by exact_mod_cast le_max_right 1 k
      exact ((div_le_iff₀ hd₀).mp (h1.trans h2)).trans_eq (by dsimp [S]; push_cast; rfl)
    have hexp_le : exp (2 * μ * |τ|) ≤ exp ((2 * μ + 1) * |τ|) :=
      exp_le_exp.mpr (by nlinarith [abs_nonneg τ])
    by_cases hτr : τ ≤ r
    · exact (hsub_K k τ r hτr (by linarith [(le_abs_self _).trans hceil])).trans
        (mul_le_mul_of_nonneg_right hexp_le (hcoeff_pos k).le)
    · have hrτ : r ≤ τ := (not_le.mp hτr).le
      have h1 : τ - r ≤ S k := by
        rw [← abs_of_nonneg (sub_nonneg.mpr hrτ), abs_sub_comm]; exact hceil
      exact (hsub_W k r τ hrτ (by linarith)).trans
        (mul_le_mul_of_nonneg_right hexp_le (hcoeff_pos k).le)

/-- Uniform-horizon non-uniform bounds on $W$ and $K$ ($d_0 > 0$) imply the two-sided
non-uniform Kalman condition. -/
theorem hasNonUniformKalman_of_hasBoundedNUCCBoundW_of_hasBoundedNUCCBoundK {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hW : HasBoundedNUCCBoundW A B d₀) (hK : HasBoundedNUCCBoundK A B d₀) :
    HasNonUniformKalman A := by
  have toAbs : ∀ (G : ℝ → ℝ → Mat[n,n]),
      (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
        ∀ r, ∀ s ≥ d₀, LE[c,f,r,s,G r (r + s),d,g]) →
      (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, IsPosOnNonneg f ∧ IsPosOnNonneg g ∧
        ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,G r (r + s),d,g]) := by
    rintro G ⟨c, d, hc, hd, f, g, hf, hg, hb⟩
    refine ⟨c, d, hc, hd, f, g, hf, hg, fun r s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := hd₀.le.trans hs
    refine loewner_trans ?_ ?_ (hb r s hs)
    · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [le_abs_self r]))
        (hf s hs0).le
    · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [le_abs_self r]))
        (hg s hs0).le
  rw [hasBoundedNUCCBoundW_iff] at hW
  rw [hasBoundedNUCCBoundK_iff] at hK
  exact hasNonUniformKalman_of_hasBoundedNUCCAbsBoundW_of_hasBoundedNUCCAbsBoundK hA hB hd₀
    ((hasBoundedNUCCAbsBoundW_iff A B d₀).mpr (toAbs (fun a b ↦ W[A,B,a,b]) hW))
    ((hasBoundedNUCCAbsBoundK_iff A B d₀).mpr (toAbs (fun a b ↦ K[A,B,a,b]) hK))

end NonUniformCC

section NonUniformCO
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
variable {A : ℝ → Mat[n,n]} (hA : Continuous A) {C : ℝ → Mat[m,n]} (hC : Continuous C)
include hA hC

/-- The non-uniform Kalman condition and non-uniform $M$-bounds imply non-uniform
$N$-bounds. -/
theorem hasNUCOBoundN_of_hasNonUniformKalman_of_hasNUCOBoundM
    (hKal : HasNonUniformKalman A) (hM : HasNUCOBoundM A C) : HasNUCOBoundN A C := by
  rw [hasNUCOBoundN_iff_adjoint_hasNUCCBoundK hA C]
  exact hasNUCCBoundK_of_hasNonUniformKalman_of_hasNUCCBoundW (continuous_adjointMatrix hA)
    (continuous_adjointMatrix hC) ((hasNonUniformKalman_adjoint hA).mpr hKal)
    ((hasNUCOBoundM_iff_adjoint_hasNUCCBoundW hA C).mp hM)

/-- The non-uniform Kalman condition and non-uniform $N$-bounds imply non-uniform
$M$-bounds. -/
theorem hasNUCOBoundM_of_hasNonUniformKalman_of_hasNUCOBoundN
    (hKal : HasNonUniformKalman A) (hN : HasNUCOBoundN A C) : HasNUCOBoundM A C := by
  rw [hasNUCOBoundM_iff_adjoint_hasNUCCBoundW hA C]
  exact hasNUCCBoundW_of_hasNonUniformKalman_of_hasNUCCBoundK (continuous_adjointMatrix hA)
    (continuous_adjointMatrix hC) ((hasNonUniformKalman_adjoint hA).mpr hKal)
    ((hasNUCOBoundN_iff_adjoint_hasNUCCBoundK hA C).mp hN)

/-- Uniform-horizon non-uniform bounds on $M$ and $N$ ($d_0 > 0$) imply the two-sided
non-uniform Kalman condition, without regularity assumptions on the bounding functions. -/
theorem hasNonUniformKalman_of_hasBoundedNUCOBoundM_of_hasBoundedNUCOBoundN {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hM : HasBoundedNUCOBoundM A C d₀) (hN : HasBoundedNUCOBoundN A C d₀) :
    HasNonUniformKalman A := by
  rw [← hasNonUniformKalman_adjoint hA]
  have hWa : HasBoundedNUCCAbsBoundW (adjointMatrix A) (adjointMatrix C) d₀ := by
    rw [hasBoundedNUCOBoundM_iff] at hM
    rw [hasBoundedNUCCAbsBoundW_iff]
    obtain ⟨c, d, hc, hd, f, g, hf, hg, hb⟩ := hM
    exact ⟨c, d, hc, hd, f, g, hf, hg, fun r s hs ↦ by
      simpa only [← observabilityGramianM_eq_adjoint_W hA C r (r + s)] using hb r s hs⟩
  have hKa : HasBoundedNUCCAbsBoundK (adjointMatrix A) (adjointMatrix C) d₀ := by
    rw [hasBoundedNUCOBoundN_iff] at hN
    rw [hasBoundedNUCCAbsBoundK_iff]
    obtain ⟨c, d, hc, hd, f, g, hf, hg, hb⟩ := hN
    exact ⟨c, d, hc, hd, f, g, hf, hg, fun r s hs ↦ by
      simpa only [← observabilityGramianN_eq_adjoint_K hA C r (r + s)] using hb r s hs⟩
  exact hasNonUniformKalman_of_hasBoundedNUCCAbsBoundW_of_hasBoundedNUCCAbsBoundK
    (continuous_adjointMatrix hA) (continuous_adjointMatrix hC) hd₀ hWa hKa

/-- Uniform-horizon NUCO implies the two-sided non-uniform Kalman condition. -/
theorem hasNonUniformKalman_of_isBoundedNUCO (hB : IsBoundedNUCO A C) :
    HasNonUniformKalman A := by
  rw [isBoundedNUCO_iff] at hB
  obtain ⟨d₀, hd₀, hM, hN⟩ := hB
  exact hasNonUniformKalman_of_hasBoundedNUCOBoundM_of_hasBoundedNUCOBoundN hA hC hd₀ hM hN

end NonUniformCO

section UnboundedHorizonCounterexamples

private theorem transitionMatrix_negId (t s : ℝ) :
    Φ[(fun r : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ -r),t,s] =
      exp ((s ^ 2 - t ^ 2) / 2) • (1 : Mat[Fin 1,Fin 1]) := by
  let A : ℝ → Mat[Fin 1,Fin 1] := fun r ↦ Matrix.of fun _ _ ↦ -r
  have hA : Continuous A := continuous_matrix fun _ _ ↦ continuous_id.neg
  have hf : ∀ r, HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-r) r := fun r ↦
    (((hasDerivAt_pow 2 r).neg).div_const 2).congr_deriv (by ring)
  let Y : ℝ → Mat[Fin 1,Fin 1] := fun r ↦ exp (-r ^ 2 / 2) • (1 : Mat[Fin 1,Fin 1])
  have hY : ∀ r, HasDerivAt Y (A r * Y r) r := fun r ↦ by
    have h1 :=
      ((Real.hasDerivAt_exp (-r ^ 2 / 2)).comp r (hf r)).smul_const (1 : Mat[Fin 1,Fin 1])
    refine h1.congr_deriv ?_
    ext i j; fin_cases i; fin_cases j; simp [Y, A]
  have heq := eq_transitionMatrix_mul hA hY t s
  have hmul := congrArg (· * (exp (s ^ 2 / 2) • (1 : Mat[Fin 1,Fin 1]))) heq
  dsimp [Y] at hmul
  rw [smul_mul_smul, one_mul, ← exp_add,
    show -t ^ 2 / 2 + s ^ 2 / 2 = (s ^ 2 - t ^ 2) / 2 by ring,
    Matrix.mul_assoc, smul_mul_smul, one_mul, ← exp_add,
    show -s ^ 2 / 2 + s ^ 2 / 2 = 0 by ring, exp_zero, one_smul, Matrix.mul_one] at hmul
  exact hmul.symm

/-- The 1D unbounded-horizon system $(A(t) = -t, C(t) = e^{t^2/2})$ is NUCO (with
$\sigma_0(t) = |t| + 1$). -/
theorem isNUCO_negId_expHalfSq :
    IsNUCO (fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ -t)
      (fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ exp (t ^ 2 / 2)) := by
  let A : ℝ → Mat[Fin 1,Fin 1] := fun t ↦ Matrix.of fun _ _ ↦ -t
  let C : ℝ → Mat[Fin 1,Fin 1] := fun t ↦ Matrix.of fun _ _ ↦ exp (t ^ 2 / 2)
  have hA : Continuous A := continuous_matrix fun _ _ ↦ continuous_id.neg
  have hC : Continuous C := continuous_matrix fun _ _ ↦
    Real.continuous_exp.comp (((continuous_id' (X := ℝ)).pow 2).div_const 2)
  rw [isNUCO_iff]
  refine ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl,
    fun _ ↦ 1, fun _ ↦ 1, fun s ↦ s * exp (s ^ 2) + 1, fun s ↦ s * exp (4 * s ^ 2) + 1,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
    fun s hs ↦ add_pos_of_nonneg_of_pos (mul_nonneg hs (exp_pos _).le) zero_lt_one,
    fun s hs ↦ add_pos_of_nonneg_of_pos (mul_nonneg hs (exp_pos _).le) zero_lt_one,
    fun r ↦ ⟨|r| + 1, by positivity, fun σ hσ ↦ ?_⟩⟩
  have hσ_ge1 : 1 ≤ σ := (by linarith [abs_nonneg r] : (1 : ℝ) ≤ |r| + 1).trans hσ
  have hσ_pos : 0 < σ := by linarith
  have hM_eq : ∀ v : EucS[Fin 1], ‖v‖ = 1 →
      ⟪v, Euc[M[A,C,r,r + σ]] v⟫ = σ * exp (r ^ 2) := fun v hv ↦ by
    rw [inner_observabilityGramianM hA hC r (r + σ) v]
    have hint : ∀ s, ‖eucApply (C s * Φ[A,s,r]) v‖ ^ 2 = exp (r ^ 2) := fun s ↦ by
      rw [norm_eucApply_finOne_sq _ hv, transitionMatrix_negId s r]
      have hent : (C s * (exp ((r ^ 2 - s ^ 2) / 2) • (1 : Mat[Fin 1,Fin 1]))) 0 0 =
          exp (r ^ 2 / 2) := by
        simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, C,
          Matrix.of_apply, ← exp_add]
        congr 1; ring
      rw [hent, ← exp_nat_mul]; congr 1; push_cast; ring
    simp [hint]
  have hN_eq : ∀ v : EucS[Fin 1], ‖v‖ = 1 →
      ⟪v, Euc[N[A,C,r,r + σ]] v⟫ = σ * exp ((r + σ) ^ 2) := fun v hv ↦ by
    rw [inner_observabilityGramianN hA hC r (r + σ) v]
    have hint : ∀ s, ‖eucApply (C s * Φ[A,s,r + σ]) v‖ ^ 2 = exp ((r + σ) ^ 2) := fun s ↦ by
      rw [norm_eucApply_finOne_sq _ hv, transitionMatrix_negId s (r + σ)]
      have hent : (C s * (exp (((r + σ) ^ 2 - s ^ 2) / 2) • (1 : Mat[Fin 1,Fin 1]))) 0 0 =
          exp ((r + σ) ^ 2 / 2) := by
        simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, C,
          Matrix.of_apply, ← exp_add]
        congr 1; ring
      rw [hent, ← exp_nat_mul]; congr 1; push_cast; ring
    simp [hint]
  have hr_sq : r ^ 2 ≤ σ ^ 2 := by
    rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) (by linarith) 2
  have hrs_sq : (r + σ) ^ 2 ≤ 4 * σ ^ 2 := by
    rw [← sq_abs (r + σ)]
    have hle : |r + σ| ≤ 2 * σ :=
      (abs_add_le r σ).trans (by rw [abs_of_pos hσ_pos]; linarith)
    exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans_eq (by ring)
  have hM_lo : 1 ≤ σ * exp (r ^ 2) :=
    one_le_mul_of_one_le_of_one_le hσ_ge1 (one_le_exp (sq_nonneg r))
  have hM_hi : σ * exp (r ^ 2) ≤ σ * exp (σ ^ 2) + 1 :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hr_sq) hσ_pos.le).trans (by linarith)
  have hN_lo : 1 ≤ σ * exp ((r + σ) ^ 2) :=
    one_le_mul_of_one_le_of_one_le hσ_ge1 (one_le_exp (sq_nonneg _))
  have hN_hi : σ * exp ((r + σ) ^ 2) ≤ σ * exp (4 * σ ^ 2) + 1 :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hrs_sq) hσ_pos.le).trans (by linarith)
  have hsymmM := isSymm_observabilityGramianM hA hC r (r + σ)
  have hsymmN := isSymm_observabilityGramianN hA hC r (r + σ)
  simp only [zero_mul, mul_zero, exp_zero, one_mul]
  exact ⟨⟨(smul_one_le_iff_forall_norm_eq_one hsymmM _).mpr fun v hv ↦ by rwa [hM_eq v hv],
      (le_smul_one_iff_forall_norm_eq_one hsymmM _).mpr fun v hv ↦ by rwa [hM_eq v hv]⟩,
    ⟨(smul_one_le_iff_forall_norm_eq_one hsymmN _).mpr fun v hv ↦ by rwa [hN_eq v hv],
      (le_smul_one_iff_forall_norm_eq_one hsymmN _).mpr fun v hv ↦ by rwa [hN_eq v hv]⟩⟩

/-- The 1D system $A(t) = -t$ fails the two-sided non-uniform Kalman condition. -/
theorem not_hasNonUniformKalman_negId :
    ¬ HasNonUniformKalman (fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ -t) := by
  rw [hasNonUniformKalman_iff]
  rintro ⟨ν, hν, α, _, _, hbound⟩
  let τ : ℝ := max (3 * ν) ((α (3 * ν) + 9 * ν ^ 2 / 2) / (2 * ν))
  let t : ℝ := τ - 3 * ν
  have hτ_pos : 0 ≤ τ := (mul_pos (by norm_num) hν).le.trans (le_max_left _ _)
  have htτ : |t - τ| = 3 * ν := by
    rw [show t - τ = -(3 * ν) by dsimp [t]; ring, abs_neg, abs_of_pos (mul_pos (by norm_num) hν)]
  have hle := hbound t τ
  rw [transitionMatrix_negId t τ, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    norm_one_eq_one, mul_one, htτ, abs_of_nonneg hτ_pos] at hle
  have h1 : exp (2 * ν * τ - 9 * ν ^ 2 / 2) ≤ α (3 * ν) := by
    have hmul := mul_le_mul_of_nonneg_left hle (exp_pos (-(ν * τ))).le
    rw [← exp_add, ← mul_assoc, ← exp_add, show -(ν * τ) + ν * τ = 0 by ring,
      exp_zero, one_mul] at hmul
    convert hmul using 2
    dsimp [t]; ring
  have h2 : α (3 * ν) ≤ 2 * ν * τ - 9 * ν ^ 2 / 2 := by
    have hτ_ge : (α (3 * ν) + 9 * ν ^ 2 / 2) / (2 * ν) ≤ τ := le_max_right _ _
    have hmul : α (3 * ν) + 9 * ν ^ 2 / 2 ≤ 2 * ν * τ := by
      simpa [mul_comm] using (div_le_iff₀ (mul_pos two_pos hν)).mp hτ_ge
    linarith
  have h3 : α (3 * ν) + 1 ≤ exp (2 * ν * τ - 9 * ν ^ 2 / 2) :=
    (by linarith : α (3 * ν) + 1 ≤ 2 * ν * τ - 9 * ν ^ 2 / 2 + 1).trans (Real.add_one_le_exp _)
  linarith

/-- The 1D adjoint unbounded-horizon system $(A(t) = t, B(t) = -e^{t^2/2})$ is NUCC (with
$\sigma_0(t) = |t| + 1$). -/
theorem isNUCC_id_negExpHalfSq :
    IsNUCC (fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ t)
      (fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ -exp (t ^ 2 / 2)) := by
  have hA : Continuous (fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ -t) :=
    continuous_matrix fun _ _ ↦ continuous_id.neg
  have hAdjA : adjointMatrix (fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ -t) =
      fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ t := by ext t i j; simp [adjointMatrix_apply]
  have hAdjC : adjointMatrix (fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ exp (t ^ 2 / 2)) =
      fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ -exp (t ^ 2 / 2) := by
    ext t i j; simp [adjointMatrix_apply]
  rw [← hAdjA, ← hAdjC, ← isNUCO_iff_adjoint_isNUCC hA _]
  exact isNUCO_negId_expHalfSq

/-- The 1D system $A(t) = t$ fails the two-sided non-uniform Kalman condition. -/
theorem not_hasNonUniformKalman_id :
    ¬ HasNonUniformKalman (fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ t) := by
  have hA : Continuous (fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ -t) :=
    continuous_matrix fun _ _ ↦ continuous_id.neg
  have hAdjA : adjointMatrix (fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ -t) =
      fun t : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ t := by ext t i j; simp [adjointMatrix_apply]
  rw [← hAdjA, hasNonUniformKalman_adjoint hA]
  exact not_hasNonUniformKalman_negId

end UnboundedHorizonCounterexamples

end NonUniformTriads

end Papers.arxiv_2512_13589

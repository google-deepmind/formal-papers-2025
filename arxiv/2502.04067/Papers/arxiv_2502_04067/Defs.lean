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

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

/-!
# Reversible Substitution CTMCs, Felsenstein's Likelihood, and Phylogenetic Tree Entropy

Foundational carriers, likelihoods, entropies, and Jukes–Cantor closed-form benchmarks for
reversible continuous-time Markov chain (CTMC) substitution models on phylogenetic trees,
formalizing Section 2.1–2.3 and Table 1 of Penn, Scheidwasser, Khurana, Donnelly, Duchêne, and
Bhatt (`arXiv:2502.04067v1`) under standard Lean axioms.
-/

public section

open Matrix SimpleGraph ProbabilityTheory InformationTheory

namespace Papers.arxiv_2502_04067

/-! ### 1. Reversible substitution CTMCs and transition semigroup -/

/-- Reversible finite-state substitution CTMC with generator `Q` and positive stationary `π`. -/
@[ext]
structure ReversibleSubstitutionCTMC (α : Type*) [Fintype α] where
  /-- Infinitesimal transition rate matrix (Q-matrix) of the substitution CTMC. -/
  Q : Matrix α α ℝ
  /-- Stationary distribution over character states. -/
  π : α → ℝ
  /-- `Q` has nonnegative off-diagonal rates and zero row sums. -/
  isMarkovGenerator : Q.IsMarkovGenerator
  /-- `π` is a probability distribution on `α`. -/
  isProbDist : ProbabilityTheory.IsProbDist π
  /-- Every stationary state probability is strictly positive. -/
  stationary_pos : ∀ a : α, 0 < π a
  /-- Detailed balance (time-reversibility) `π_a Q_{ab} = π_b Q_{ba}`. -/
  detailed_balance : ∀ a b : α, π a * Q a b = π b * Q b a

namespace ReversibleSubstitutionCTMC
variable {α : Type*} [Fintype α]
/-- The state space of a `ReversibleSubstitutionCTMC` is nonempty. -/
theorem nonempty (M : ReversibleSubstitutionCTMC α) : Nonempty α := M.isProbDist.nonempty
/-- Stationary probabilities are nonnegative. -/
theorem stationary_nonneg (M : ReversibleSubstitutionCTMC α) (a : α) : 0 ≤ M.π a :=
  M.isProbDist.nonneg a
/-- The stationary probabilities sum to `1`. -/
@[simp] theorem sum_stationary (M : ReversibleSubstitutionCTMC α) : ∑ a : α, M.π a = 1 :=
  M.isProbDist.sum_eq_one
/-- Detailed balance and zero row sums imply infinitesimal stationarity `∑ a, π a * Q a b = 0`. -/
@[simp] theorem sum_stationary_mul_rate (M : ReversibleSubstitutionCTMC α) (b : α) :
    ∑ a : α, M.π a * M.Q a b = 0 := by
  calc ∑ a : α, M.π a * M.Q a b
      = ∑ a : α, M.π b * M.Q b a := Finset.sum_congr rfl fun a _ ↦ M.detailed_balance a b
    _ = M.π b * ∑ a : α, M.Q b a := (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [M.isMarkovGenerator.row_sum b, mul_zero]
/-- Infinitesimal stationarity `π ᵥ* Q = 0` of `M.π` for `M.Q`. -/
theorem vecMul_stationary (M : ReversibleSubstitutionCTMC α) : M.π ᵥ* M.Q = 0 :=
  funext M.sum_stationary_mul_rate
/-- Strict off-diagonal rate positivity `Q a b > 0` for all `a ≠ b`. -/
def HasPositiveRates (M : ReversibleSubstitutionCTMC α) : Prop := ∀ a b : α, a ≠ b → 0 < M.Q a b
/-- Definitional expansion of `ReversibleSubstitutionCTMC.HasPositiveRates`. -/
theorem hasPositiveRates_def (M : ReversibleSubstitutionCTMC α) :
    M.HasPositiveRates = (∀ a b : α, a ≠ b → 0 < M.Q a b) := by rfl
/-- Characterization of `ReversibleSubstitutionCTMC.HasPositiveRates`. -/
@[simp] theorem hasPositiveRates_iff {M : ReversibleSubstitutionCTMC α} :
    M.HasPositiveRates ↔ ∀ a b : α, a ≠ b → 0 < M.Q a b := by rfl
/-- Under `HasPositiveRates` on a nontrivial alphabet, every diagonal rate `Q a a` is negative. -/
theorem HasPositiveRates.rate_diag_neg [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) (a : α) : M.Q a a < 0 := by
  classical
  obtain ⟨b, hba⟩ := exists_ne a
  have hsum : M.Q a a + ∑ c ∈ Finset.univ.erase a, M.Q a c = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ a)]; exact M.isMarkovGenerator.row_sum a
  linarith [Finset.sum_pos' (fun c hc ↦ M.isMarkovGenerator.offDiag
    (Finset.ne_of_mem_erase hc).symm) ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩,
    hM a b hba.symm⟩]
/-- Transition probability matrix `P(t) = exp(t • Q)` of the substitution CTMC. -/
noncomputable def transitionMatrix (M : ReversibleSubstitutionCTMC α) (t : ℝ) : Matrix α α ℝ := by
  classical exact NormedSpace.exp (t • M.Q)
/-- Transition probability `P_{ab}(t)` from character state `a` to `b` in time `t`. -/
noncomputable def transitionProb (M : ReversibleSubstitutionCTMC α) (t : ℝ) (a b : α) : ℝ :=
  M.transitionMatrix t a b
/-- Definitional expansion of `ReversibleSubstitutionCTMC.transitionMatrix`. -/
theorem transitionMatrix_def [inst : DecidableEq α] (M : ReversibleSubstitutionCTMC α) (t : ℝ) :
    M.transitionMatrix t = NormedSpace.exp (t • M.Q) := by
  cases Subsingleton.elim inst (Classical.decEq α); rfl
/-- Definitional expansion of `ReversibleSubstitutionCTMC.transitionProb`. -/
theorem transitionProb_def (M : ReversibleSubstitutionCTMC α) (t : ℝ) :
    M.transitionProb t = fun a b ↦ M.transitionMatrix t a b := by rfl
/-- Entrywise bridge between `transitionProb` and `transitionMatrix`. -/
theorem transitionProb_eq_transitionMatrix_apply (M : ReversibleSubstitutionCTMC α) (t : ℝ)
    (a b : α) : M.transitionProb t a b = M.transitionMatrix t a b := by rfl
/-- Entrywise representation of `transitionProb` as `(exp (t • Q)) a b`. -/
theorem transitionProb_eq_exp_apply [DecidableEq α] (M : ReversibleSubstitutionCTMC α) (t : ℝ)
    (a b : α) : M.transitionProb t a b = NormedSpace.exp (t • M.Q) a b := by
  rw [transitionProb_eq_transitionMatrix_apply, transitionMatrix_def]
/-- At time `0`, the transition matrix is the identity matrix. -/
@[simp] theorem transitionMatrix_zero [DecidableEq α] (M : ReversibleSubstitutionCTMC α) :
    M.transitionMatrix 0 = 1 := by rw [transitionMatrix_def, zero_smul, NormedSpace.exp_zero]
/-- At time `0`, transition probabilities equal `if a = b then 1 else 0`. -/
@[simp] theorem transitionProb_zero [DecidableEq α] (M : ReversibleSubstitutionCTMC α)
    (a b : α) : M.transitionProb 0 a b = if a = b then 1 else 0 := by
  rw [transitionProb_eq_transitionMatrix_apply, transitionMatrix_zero, Matrix.one_apply]
/-- Semigroup property `P(s + t) = P(s) * P(t)` of `transitionMatrix`. -/
theorem transitionMatrix_add (M : ReversibleSubstitutionCTMC α) (s t : ℝ) :
    M.transitionMatrix (s + t) = M.transitionMatrix s * M.transitionMatrix t := by
  classical simp only [transitionMatrix_def, Matrix.exp_add_smul]
/-- Chapman–Kolmogorov equation `P_{ab}(s + t) = ∑ c, P_{ac}(s) P_{cb}(t)`. -/
theorem transitionProb_add (M : ReversibleSubstitutionCTMC α) (s t : ℝ) (a b : α) :
    M.transitionProb (s + t) a b = ∑ c : α, M.transitionProb s a c * M.transitionProb t c b := by
  simp only [transitionProb_eq_transitionMatrix_apply, transitionMatrix_add, Matrix.mul_apply]
/-- Forward Kolmogorov matrix derivative `P'(t) = P(t) * Q`. -/
theorem hasDerivAt_transitionMatrix (M : ReversibleSubstitutionCTMC α) (t : ℝ) :
    HasDerivAt M.transitionMatrix (M.transitionMatrix t * M.Q) t := by
  classical simpa only [funext M.transitionMatrix_def, M.transitionMatrix_def] using
    Matrix.hasDerivAt_exp_smul M.Q t
/-- Backward Kolmogorov matrix derivative `P'(t) = Q * P(t)`. -/
theorem hasDerivAt_transitionMatrix_left (M : ReversibleSubstitutionCTMC α) (t : ℝ) :
    HasDerivAt M.transitionMatrix (M.Q * M.transitionMatrix t) t := by
  classical simpa only [funext M.transitionMatrix_def, M.transitionMatrix_def] using
    Matrix.hasDerivAt_exp_smul_left M.Q t
/-- Entrywise forward Kolmogorov derivative `d/dt P_{ab}(t) = ∑ c, P_{ac}(t) Q_{cb}`. -/
theorem hasDerivAt_transitionProb (M : ReversibleSubstitutionCTMC α) (t : ℝ) (a b : α) :
    HasDerivAt (fun u : ℝ ↦ M.transitionProb u a b)
      (∑ c : α, M.transitionProb t a c * M.Q c b) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ M.transitionMatrix u a b) ((M.transitionMatrix t * M.Q) a b)
      t := HasFDerivAtFilter.of_isLittleOTVS
    (((M.hasDerivAt_transitionMatrix t).isLittleOTVS.proj a).proj b)
  simpa only [transitionProb_eq_transitionMatrix_apply, Matrix.mul_apply] using hd
/-- Continuity of `t ↦ M.transitionProb t a b`. -/
theorem continuous_transitionProb (M : ReversibleSubstitutionCTMC α) (a b : α) :
    Continuous (fun t : ℝ ↦ M.transitionProb t a b) := by
  exact continuous_iff_continuousAt.mpr fun t ↦ (M.hasDerivAt_transitionProb t a b).continuousAt
/-- Entrywise backward Kolmogorov derivative `d/dt P_{ab}(t) = ∑ c, Q_{ac} P_{cb}(t)`. -/
theorem hasDerivAt_transitionProb_left (M : ReversibleSubstitutionCTMC α) (t : ℝ) (a b : α) :
    HasDerivAt (fun u : ℝ ↦ M.transitionProb u a b)
      (∑ c : α, M.Q a c * M.transitionProb t c b) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ M.transitionMatrix u a b) ((M.Q * M.transitionMatrix t) a b)
      t := HasFDerivAtFilter.of_isLittleOTVS
    (((M.hasDerivAt_transitionMatrix_left t).isLittleOTVS.proj a).proj b)
  simpa only [transitionProb_eq_transitionMatrix_apply, Matrix.mul_apply] using hd
/-- For `0 ≤ t`, `M.transitionMatrix t` is a row-stochastic matrix. -/
theorem isStochasticMatrix_transitionMatrix (M : ReversibleSubstitutionCTMC α) {t : ℝ}
    (ht : 0 ≤ t) : ProbabilityTheory.IsStochasticMatrix (M.transitionMatrix t) := by
  classical
  rw [transitionMatrix_def]
  exact Matrix.isStochasticMatrix_exp_smul M.isMarkovGenerator ht
/-- Transition probabilities are nonnegative for `0 ≤ t`. -/
theorem transitionProb_nonneg (M : ReversibleSubstitutionCTMC α) {t : ℝ} (ht : 0 ≤ t) (a b : α) :
    0 ≤ M.transitionProb t a b := (M.isStochasticMatrix_transitionMatrix ht).nonneg a b
/-- Every row of `transitionProb t` sums to `1` for all `t : ℝ`. -/
@[simp] theorem sum_transitionProb_eq_one (M : ReversibleSubstitutionCTMC α) (t : ℝ) (a : α) :
    ∑ b : α, M.transitionProb t a b = 1 := by
  classical
  simp only [transitionProb_eq_exp_apply]
  exact Matrix.sum_exp_smul_row_eq_one M.isMarkovGenerator.row_sum t a
/-- For `0 ≤ t`, each row `M.transitionProb t a` is a probability distribution on `α`. -/
theorem isProbDist_transitionProb (M : ReversibleSubstitutionCTMC α) {t : ℝ} (ht : 0 ≤ t)
    (a : α) : ProbabilityTheory.IsProbDist (M.transitionProb t a) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨M.transitionProb_nonneg ht a, M.sum_transitionProb_eq_one t a⟩
/-- Transition probabilities are at most `1` for `0 ≤ t`. -/
theorem transitionProb_le_one (M : ReversibleSubstitutionCTMC α) {t : ℝ} (ht : 0 ≤ t) (a b : α) :
    M.transitionProb t a b ≤ 1 := (M.isProbDist_transitionProb ht a).le_one b
private lemma detailedBalance_pow [DecidableEq α] {P : Matrix α α ℝ} {π : α → ℝ}
    (hP : ∀ x y, π x * P x y = π y * P y x) (n : ℕ) (x y : α) :
    π x * (P ^ n) x y = π y * (P ^ n) y x := by
  induction n generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm]
  | succ k ih =>
    have hlhs : (P ^ (k + 1)) x y = (P ^ k * P) x y := by rw [pow_succ]
    have hrhs : (P ^ (k + 1)) y x = (P * P ^ k) y x := by rw [pow_succ']
    rw [hlhs, hrhs, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      have h1 := ih x z; have h2 := hP z y; linear_combination P z y * h1 + (P ^ k) z x * h2
/-- Semigroup detailed balance `π_a P_{ab}(t) = π_b P_{ba}(t)` for all `t : ℝ`. -/
theorem stationary_mul_transitionProb (M : ReversibleSubstitutionCTMC α) (t : ℝ) (a b : α) :
    M.π a * M.transitionProb t a b = M.π b * M.transitionProb t b a := by
  classical
  have hdb := (Matrix.detailedBalance_uniformizedChain_iff M.Q one_ne_zero M.π).mpr
    M.detailed_balance
  have hs1 := (Matrix.hasSum_exp_smul_uniformizedChain_apply M.Q one_ne_zero t a b).mul_left (M.π a)
  have hs2 := (Matrix.hasSum_exp_smul_uniformizedChain_apply M.Q one_ne_zero t b a).mul_left (M.π b)
  rw [transitionProb_eq_exp_apply, transitionProb_eq_exp_apply]
  refine hs1.unique (hs2.congr_fun fun n ↦ ?_)
  have hn := detailedBalance_pow hdb n a b
  linear_combination Real.exp (-(1 * t)) * ((1 * t) ^ n / (n.factorial : ℝ)) * hn
/-- Semigroup stationarity `∑ a, π_a P_{ab}(t) = π_b` for all `t : ℝ`. -/
@[simp] theorem sum_stationary_mul_transitionProb (M : ReversibleSubstitutionCTMC α) (t : ℝ)
    (b : α) : ∑ a : α, M.π a * M.transitionProb t a b = M.π b := by
  calc ∑ a : α, M.π a * M.transitionProb t a b
      = ∑ a : α, M.π b * M.transitionProb t b a :=
        Finset.sum_congr rfl fun a _ ↦ M.stationary_mul_transitionProb t a b
    _ = M.π b * ∑ a : α, M.transitionProb t b a := (Finset.mul_sum _ _ _).symm
    _ = M.π b := by rw [M.sum_transitionProb_eq_one t b, mul_one]
/-- Diagonal transition probabilities are strictly positive for all `0 ≤ t`. -/
theorem transitionProb_diag_pos (M : ReversibleSubstitutionCTMC α) {t : ℝ} (ht : 0 ≤ t) (a : α) :
    0 < M.transitionProb t a a := by
  classical
  have : Nonempty α := M.nonempty
  have hle := Matrix.exp_smul_ge_exp_neg_mul_one M.isMarkovGenerator
    (Matrix.maxDepartureRate_nonneg M.isMarkovGenerator.isMetzler)
    (Matrix.departureRate_le_maxDepartureRate M.Q) ht a a
  rw [Matrix.one_apply_eq, mul_one, ← transitionProb_eq_exp_apply] at hle
  exact (Real.exp_pos _).trans_le hle
/-- Under `HasPositiveRates`, every transition probability `P_{ab}(t)` is positive for `t > 0`. -/
theorem HasPositiveRates.transitionProb_pos {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {t : ℝ} (ht : 0 < t) (a b : α) :
    0 < M.transitionProb t a b := by
  by_cases hab : a = b
  · subst hab; exact M.transitionProb_diag_pos ht.le a
  · classical
    have : Nonempty α := M.nonempty
    set Λ : ℝ := Matrix.maxDepartureRate M.Q + 1
    have hΛpos : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg M.isMarkovGenerator.isMetzler]
    have hbound : ∀ i, Matrix.departureRate M.Q i ≤ Λ := fun i ↦ by
      linarith [Matrix.departureRate_le_maxDepartureRate M.Q i]
    have hsum := Matrix.hasSum_exp_smul_uniformizedChain_apply M.Q hΛpos.ne' t a b
    have hnn : ∀ n : ℕ, 0 ≤ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) *
        (Matrix.uniformizedChain M.Q Λ ^ n) a b := fun n ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (div_nonneg (pow_nonneg (mul_nonneg hΛpos.le ht.le) n) (Nat.cast_nonneg _)))
        ((Matrix.isStochasticMatrix_uniformizedChain_pow M.isMarkovGenerator hΛpos hbound n).nonneg
          a b)
    have h1_pos : 0 < Real.exp (-(Λ * t)) * ((Λ * t) ^ 1 / ((1 : ℕ).factorial : ℝ)) *
        (Matrix.uniformizedChain M.Q Λ ^ 1) a b := by
      rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one,
        Matrix.uniformizedChain_of_ne M.Q Λ hab]
      exact mul_pos (mul_pos (Real.exp_pos _) (mul_pos hΛpos ht))
        (mul_pos (inv_pos.mpr hΛpos) (hM a b hab))
    rw [transitionProb_eq_exp_apply]
    exact h1_pos.trans_le (le_hasSum hsum 1 fun n _ ↦ hnn n)

/-! ### 2. Instantaneous substitution rate, scaling, and branch Shannon entropy -/

/-- Expected instantaneous substitution rate `K = - ∑ a, π_a Q_{aa} = ∑_{a ≠ b} π_a Q_{ab}`. -/
noncomputable def substitutionRate (M : ReversibleSubstitutionCTMC α) : ℝ :=
  -∑ a : α, M.π a * M.Q a a
/-- Definitional expansion of `ReversibleSubstitutionCTMC.substitutionRate`. -/
theorem substitutionRate_def (M : ReversibleSubstitutionCTMC α) :
    M.substitutionRate = -∑ a : α, M.π a * M.Q a a := by rfl
/-- Off-diagonal sum representation `K = ∑ a, ∑ b ∈ univ.erase a, π_a Q_{ab}`. -/
theorem substitutionRate_eq_sum_offDiag [DecidableEq α] (M : ReversibleSubstitutionCTMC α) :
    M.substitutionRate = ∑ a : α, ∑ b ∈ Finset.univ.erase a, M.π a * M.Q a b := by
  rw [substitutionRate_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hrow : M.Q a a + ∑ b ∈ Finset.univ.erase a, M.Q a b = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ a)]; exact M.isMarkovGenerator.row_sum a
  have hdiag : -M.Q a a = ∑ b ∈ Finset.univ.erase a, M.Q a b := by linarith
  rw [show -(M.π a * M.Q a a) = M.π a * (-M.Q a a) by ring, hdiag, Finset.mul_sum]
/-- The expected instantaneous substitution rate `K` is nonnegative. -/
theorem substitutionRate_nonneg (M : ReversibleSubstitutionCTMC α) : 0 ≤ M.substitutionRate := by
  rw [substitutionRate_def, Left.nonneg_neg_iff]
  exact Finset.sum_nonpos fun a _ ↦
    mul_nonpos_of_nonneg_of_nonpos (M.stationary_nonneg a) (M.isMarkovGenerator.diag_nonpos a)
/-- Under `HasPositiveRates` on a nontrivial alphabet, `0 < M.substitutionRate`. -/
theorem HasPositiveRates.substitutionRate_pos [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) : 0 < M.substitutionRate := by
  obtain ⟨a₀⟩ := M.nonempty; rw [substitutionRate_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_pos' (fun a _ ↦ neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (M.stationary_nonneg a) (M.isMarkovGenerator.diag_nonpos a)))
    ⟨a₀, Finset.mem_univ a₀, neg_pos.mpr
      (mul_neg_of_pos_of_neg (M.stationary_pos a₀) (hM.rate_diag_neg a₀))⟩
/-- Rate-scaled reversible substitution CTMC with generator `c • M.Q` (`0 ≤ c`). -/
def scale (M : ReversibleSubstitutionCTMC α) (c : ℝ) (hc : 0 ≤ c) :
    ReversibleSubstitutionCTMC α where
  Q := c • M.Q
  π := M.π
  isMarkovGenerator := M.isMarkovGenerator.smul hc
  isProbDist := M.isProbDist
  stationary_pos := M.stationary_pos
  detailed_balance a b := by
    simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination c * M.detailed_balance a b
/-- Generator of `M.scale c hc`. -/
@[simp] theorem scale_Q (M : ReversibleSubstitutionCTMC α) (c : ℝ) (hc : 0 ≤ c) :
    (M.scale c hc).Q = c • M.Q := by rfl
/-- Stationary distribution of `M.scale c hc`. -/
@[simp] theorem scale_π (M : ReversibleSubstitutionCTMC α) (c : ℝ) (hc : 0 ≤ c) :
    (M.scale c hc).π = M.π := by rfl
/-- Transition matrix of `M.scale c hc` at time `t` equals `M.transitionMatrix (c * t)`. -/
@[simp] theorem scale_transitionMatrix (M : ReversibleSubstitutionCTMC α) (c : ℝ) (hc : 0 ≤ c)
    (t : ℝ) : (M.scale c hc).transitionMatrix t = M.transitionMatrix (c * t) := by
  classical simp only [transitionMatrix_def, scale_Q, smul_smul, mul_comm t c]
/-- Transition probability of `M.scale c hc` at time `t` equals `M.transitionProb (c * t) a b`. -/
@[simp] theorem scale_transitionProb (M : ReversibleSubstitutionCTMC α) (c : ℝ) (hc : 0 ≤ c)
    (t : ℝ) (a b : α) : (M.scale c hc).transitionProb t a b = M.transitionProb (c * t) a b := by
  simp only [transitionProb_eq_transitionMatrix_apply, scale_transitionMatrix]
/-- Substitution rate of `M.scale c hc` equals `c * M.substitutionRate`. -/
@[simp] theorem scale_substitutionRate (M : ReversibleSubstitutionCTMC α) (c : ℝ) (hc : 0 ≤ c) :
    (M.scale c hc).substitutionRate = c * M.substitutionRate := by
  simp only [substitutionRate_def, scale_Q, scale_π, Matrix.smul_apply, smul_eq_mul]
  have hsum : (∑ a : α, M.π a * (c * M.Q a a)) = c * ∑ a : α, M.π a * M.Q a a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  linarith
/-- Scaling by `c > 0` preserves `HasPositiveRates`. -/
theorem HasPositiveRates.scale {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates)
    {c : ℝ} (hc : 0 < c) : (M.scale c hc.le).HasPositiveRates :=
  fun a b hab ↦ mul_pos hc (hM a b hab)
/-- Expected log-transition probability `∑ a, ∑ b, π_a P_{ab}(t) log P_{ab}(t)`. -/
noncomputable def expectedLogTransition (M : ReversibleSubstitutionCTMC α) (t : ℝ) : ℝ :=
  ∑ a : α, ∑ b : α, M.π a * M.transitionProb t a b * Real.log (M.transitionProb t a b)
/-- Single-branch Shannon conditional entropy `S(t) = - ∑ a, ∑ b, π_a P_{ab}(t) log P_{ab}(t)`. -/
noncomputable def branchEntropy (M : ReversibleSubstitutionCTMC α) (t : ℝ) : ℝ :=
  -∑ a : α, ∑ b : α, M.π a * M.transitionProb t a b * Real.log (M.transitionProb t a b)
/-- Shannon entropy `- ∑ a, π_a log π_a` of the stationary distribution. -/
noncomputable def stationaryEntropy (M : ReversibleSubstitutionCTMC α) : ℝ :=
  -∑ a : α, M.π a * Real.log (M.π a)
/-- Definitional expansion of `ReversibleSubstitutionCTMC.expectedLogTransition`. -/
theorem expectedLogTransition_def (M : ReversibleSubstitutionCTMC α) (t : ℝ) :
    M.expectedLogTransition t =
      ∑ a : α, ∑ b : α, M.π a * M.transitionProb t a b * Real.log (M.transitionProb t a b) := by
  rfl
/-- Definitional expansion of `ReversibleSubstitutionCTMC.branchEntropy`. -/
theorem branchEntropy_def (M : ReversibleSubstitutionCTMC α) (t : ℝ) :
    M.branchEntropy t =
      -∑ a : α, ∑ b : α, M.π a * M.transitionProb t a b * Real.log (M.transitionProb t a b) := by
  rfl
/-- Definitional expansion of `ReversibleSubstitutionCTMC.stationaryEntropy`. -/
theorem stationaryEntropy_def (M : ReversibleSubstitutionCTMC α) :
    M.stationaryEntropy = -∑ a : α, M.π a * Real.log (M.π a) := by rfl
/-- `expectedLogTransition` equals `-branchEntropy`. -/
theorem expectedLogTransition_eq_neg_branchEntropy (M : ReversibleSubstitutionCTMC α) (t : ℝ) :
    M.expectedLogTransition t = -M.branchEntropy t := by
  rw [branchEntropy_def, expectedLogTransition_def, neg_neg]
/-- Representation of `branchEntropy` via `Real.negMulLog`. -/
theorem branchEntropy_eq_sum_negMulLog (M : ReversibleSubstitutionCTMC α) (t : ℝ) :
    M.branchEntropy t = ∑ a : α, ∑ b : α, M.π a * Real.negMulLog (M.transitionProb t a b) := by
  rw [branchEntropy_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [Real.negMulLog]; ring
/-- Representation of `branchEntropy` for `0 ≤ t` via `pmfShannonEntropyReal`. -/
theorem branchEntropy_eq_sum_pmfShannonEntropyReal (M : ReversibleSubstitutionCTMC α) {t : ℝ}
    (ht : 0 ≤ t) :
    M.branchEntropy t = ∑ a : α, M.π a *
      InformationTheory.pmfShannonEntropyReal (M.isProbDist_transitionProb ht a).toPMF := by
  rw [branchEntropy_eq_sum_negMulLog]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [InformationTheory.pmfShannonEntropyReal_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
/-- At `t = 0`, the single-branch conditional entropy `S(0)` vanishes. -/
@[simp] theorem branchEntropy_zero (M : ReversibleSubstitutionCTMC α) : M.branchEntropy 0 = 0 := by
  classical
  rw [branchEntropy_def, Finset.sum_eq_zero (fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
    rw [transitionProb_zero]; split_ifs <;> simp), neg_zero]
/-- For `0 ≤ t`, single-branch conditional entropy `S(t)` is nonnegative. -/
theorem branchEntropy_nonneg (M : ReversibleSubstitutionCTMC α) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ M.branchEntropy t := by
  rw [M.branchEntropy_eq_sum_pmfShannonEntropyReal ht]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (M.stationary_nonneg a) (InformationTheory.pmfShannonEntropyReal_nonneg _)
/-- Under `HasPositiveRates` on a nontrivial alphabet, `0 < M.branchEntropy t` for `t > 0`. -/
theorem HasPositiveRates.branchEntropy_pos [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {t : ℝ} (ht : 0 < t) : 0 < M.branchEntropy t := by
  classical
  obtain ⟨a₀⟩ := M.nonempty; obtain ⟨b₀, hb₀⟩ := exists_ne a₀
  rw [branchEntropy_eq_sum_negMulLog]
  have hnn : ∀ a b, 0 ≤ M.π a * Real.negMulLog (M.transitionProb t a b) := fun a b ↦
    mul_nonneg (M.stationary_nonneg a) (Real.negMulLog_nonneg
      (M.transitionProb_nonneg ht.le a b) (M.transitionProb_le_one ht.le a b))
  have hp1 : M.transitionProb t a₀ b₀ < 1 := by
    have hsub : ({a₀, b₀} : Finset α).sum (M.transitionProb t a₀) ≤
        ∑ c : α, M.transitionProb t a₀ c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ ↦
        M.transitionProb_nonneg ht.le a₀ c
    rw [Finset.sum_pair hb₀.symm, M.sum_transitionProb_eq_one t a₀] at hsub
    linarith [M.transitionProb_diag_pos ht.le a₀]
  have hpos : 0 < M.π a₀ * Real.negMulLog (M.transitionProb t a₀ b₀) :=
    mul_pos (M.stationary_pos a₀) (by
      rw [Real.negMulLog, neg_mul, Left.neg_pos_iff]
      exact mul_neg_of_pos_of_neg (hM.transitionProb_pos ht a₀ b₀)
        (Real.log_neg (hM.transitionProb_pos ht a₀ b₀) hp1))
  exact Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b) ⟨a₀, Finset.mem_univ a₀,
    Finset.sum_pos' (fun b _ ↦ hnn a₀ b) ⟨b₀, Finset.mem_univ b₀, hpos⟩⟩
/-- For `0 ≤ t`, `M.branchEntropy t ≤ Real.log (Fintype.card α)`. -/
theorem branchEntropy_le_log_card (M : ReversibleSubstitutionCTMC α) {t : ℝ} (ht : 0 ≤ t) :
    M.branchEntropy t ≤ Real.log (Fintype.card α) := by
  rw [M.branchEntropy_eq_sum_pmfShannonEntropyReal ht]
  calc ∑ a : α, M.π a *
        InformationTheory.pmfShannonEntropyReal (M.isProbDist_transitionProb ht a).toPMF
      ≤ ∑ a : α, M.π a * Real.log (Fintype.card α) := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (InformationTheory.pmfShannonEntropyReal_le_log_card _)
          (M.stationary_nonneg a)
    _ = Real.log (Fintype.card α) := by rw [← Finset.sum_mul, M.sum_stationary, one_mul]
/-- Branch entropy under rate scaling. -/
@[simp] theorem branchEntropy_scale (M : ReversibleSubstitutionCTMC α) (c : ℝ) (hc : 0 ≤ c)
    (t : ℝ) : (M.scale c hc).branchEntropy t = M.branchEntropy (c * t) := by
  simp only [branchEntropy_def, scale_π, scale_transitionProb]
/-- Representation of `stationaryEntropy` via `InformationTheory.pmfShannonEntropyReal`. -/
theorem stationaryEntropy_eq_pmfShannonEntropyReal (M : ReversibleSubstitutionCTMC α) :
    M.stationaryEntropy = InformationTheory.pmfShannonEntropyReal M.isProbDist.toPMF := by
  rw [stationaryEntropy_def, InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply, Real.negMulLog, neg_mul]
/-- The stationary entropy is nonnegative. -/
theorem stationaryEntropy_nonneg (M : ReversibleSubstitutionCTMC α) : 0 ≤ M.stationaryEntropy := by
  rw [M.stationaryEntropy_eq_pmfShannonEntropyReal]
  exact InformationTheory.pmfShannonEntropyReal_nonneg _
/-- The stationary entropy is at most `Real.log (Fintype.card α)`. -/
theorem stationaryEntropy_le_log_card (M : ReversibleSubstitutionCTMC α) :
    M.stationaryEntropy ≤ Real.log (Fintype.card α) := by
  rw [M.stationaryEntropy_eq_pmfShannonEntropyReal]
  exact InformationTheory.pmfShannonEntropyReal_le_log_card _
end ReversibleSubstitutionCTMC

/-! ### 3. Jukes–Cantor substitution model and closed-form transition probabilities -/

/-- Symmetric `|α|`-state Jukes–Cantor substitution CTMC with off-diagonal rate `μ ≥ 0`. -/
noncomputable def jukesCantorModel (α : Type*) [Fintype α] [Nontrivial α] (μ : ℝ) (hμ : 0 ≤ μ) :
    ReversibleSubstitutionCTMC α where
  Q a b := by classical exact if a = b then -(((Fintype.card α : ℝ) - 1) * μ) else μ
  π _ := 1 / (Fintype.card α : ℝ)
  isMarkovGenerator := by
    classical
    refine ⟨Matrix.isMetzler_iff.mpr fun a b hab ↦ by simp [hab, hμ], fun a ↦ ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]; dsimp only; simp only [↓reduceIte]
    rw [Finset.sum_congr rfl fun b hb ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h.symm (Finset.ne_of_mem_erase hb), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring
  isProbDist := ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ by positivity, by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)⟩
  stationary_pos _ := one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  detailed_balance a b := by
    classical
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm]
/-- Stationary probability of `jukesCantorModel α μ hμ`. -/
@[simp] theorem jukesCantorModel_π (α : Type*) [Fintype α] [Nontrivial α] (μ : ℝ) (hμ : 0 ≤ μ)
    (a : α) : (jukesCantorModel α μ hμ).π a = 1 / (Fintype.card α : ℝ) := by rfl
/-- Entrywise generator formula for `jukesCantorModel α μ hμ`. -/
theorem jukesCantorModel_Q_apply (α : Type*) [Fintype α] [Nontrivial α] [inst : DecidableEq α]
    (μ : ℝ) (hμ : 0 ≤ μ) (a b : α) :
    (jukesCantorModel α μ hμ).Q a b =
      if a = b then -(((Fintype.card α : ℝ) - 1) * μ) else μ := by
  cases Subsingleton.elim inst (Classical.decEq α); rfl
/-- Diagonal rate of `jukesCantorModel α μ hμ`. -/
@[simp] theorem jukesCantorModel_Q_diag (α : Type*) [Fintype α] [Nontrivial α] (μ : ℝ)
    (hμ : 0 ≤ μ) (a : α) :
    (jukesCantorModel α μ hμ).Q a a = -(((Fintype.card α : ℝ) - 1) * μ) := by
  classical simp [jukesCantorModel_Q_apply]
/-- Off-diagonal rate of `jukesCantorModel α μ hμ`. -/
theorem jukesCantorModel_Q_of_ne (α : Type*) [Fintype α] [Nontrivial α] (μ : ℝ) (hμ : 0 ≤ μ)
    {a b : α} (hab : a ≠ b) : (jukesCantorModel α μ hμ).Q a b = μ := by
  classical rw [jukesCantorModel_Q_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hab]
/-- For `μ > 0`, `jukesCantorModel α μ hμ.le` has strictly positive off-diagonal rates. -/
theorem jukesCantorModel_hasPositiveRates (α : Type*) [Fintype α] [Nontrivial α] {μ : ℝ}
    (hμ : 0 < μ) : (jukesCantorModel α μ hμ.le).HasPositiveRates := fun a b hab ↦ by
  rw [jukesCantorModel_Q_of_ne α μ hμ.le hab]; exact hμ
/-- Expected instantaneous substitution rate of `jukesCantorModel α μ hμ`. -/
@[simp] theorem jukesCantorModel_substitutionRate (α : Type*) [Fintype α] [Nontrivial α] (μ : ℝ)
    (hμ : 0 ≤ μ) :
    (jukesCantorModel α μ hμ).substitutionRate = ((Fintype.card α : ℝ) - 1) * μ := by
  rw [ReversibleSubstitutionCTMC.substitutionRate_def]
  simp only [jukesCantorModel_π, jukesCantorModel_Q_diag, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]
private lemma hasSum_poisson_weights (x : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-x) * (x ^ n / (n.factorial : ℝ))) 1 := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).mul_left (Real.exp (-x))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h.congr_fun fun n ↦ by simp only [smul_eq_mul]; ring
private lemma uniformizedChain_jukesCantor_pow_succ {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] {μ : ℝ} (hμ : 0 < μ) (n : ℕ) (a b : α) :
    (Matrix.uniformizedChain (jukesCantorModel α μ hμ.le).Q
      ((Fintype.card α : ℝ) * μ) ^ (n + 1)) a b = 1 / (Fintype.card α : ℝ) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∀ x y : α, Matrix.uniformizedChain (jukesCantorModel α μ hμ.le).Q
      ((Fintype.card α : ℝ) * μ) x y = 1 / (Fintype.card α : ℝ) := fun x y ↦ by
    have hμ0 : μ ≠ 0 := hμ.ne'
    by_cases hxy : x = y
    · subst hxy; rw [Matrix.uniformizedChain_diag, jukesCantorModel_Q_diag]
      field_simp [hcard, hμ0]; ring
    · rw [Matrix.uniformizedChain_of_ne _ _ hxy, jukesCantorModel_Q_of_ne α μ hμ.le hxy]
      field_simp [hcard, hμ0]
  induction n generalizing a b with
  | zero => simp [pow_one, h1]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih a, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard]
/-- Closed-form transition probability of the `|α|`-state Jukes–Cantor model for all `t : ℝ`. -/
theorem jukesCantorModel_transitionProb (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α]
    (μ : ℝ) (hμ : 0 ≤ μ) (t : ℝ) (a b : α) :
    (jukesCantorModel α μ hμ).transitionProb t a b =
      if a = b then
        (1 + ((Fintype.card α : ℝ) - 1) * Real.exp (-(Fintype.card α : ℝ) * μ * t)) /
          (Fintype.card α : ℝ)
      else (1 - Real.exp (-(Fintype.card α : ℝ) * μ * t)) / (Fintype.card α : ℝ) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases hμ.eq_or_lt with rfl | hμpos
  · have hQ0 : (jukesCantorModel α 0 hμ).Q = 0 := by
      ext x y; rw [jukesCantorModel_Q_apply]; split_ifs <;> simp
    rw [ReversibleSubstitutionCTMC.transitionProb_eq_exp_apply, hQ0, smul_zero,
      NormedSpace.exp_zero, Matrix.one_apply, mul_zero, zero_mul, Real.exp_zero, mul_one]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]; field_simp [hcard]; ring
    · simp only [hab, ↓reduceIte]; field_simp [hcard]; ring
  · set k : ℝ := (Fintype.card α : ℝ); set Λ : ℝ := k * μ
    have hΛ : Λ ≠ 0 := mul_ne_zero hcard hμpos.ne'
    set w : ℕ → ℝ := fun n ↦ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))
    have hsum := Matrix.hasSum_exp_smul_uniformizedChain_apply
      (jukesCantorModel α μ hμpos.le).Q hΛ t a b
    have hunif : HasSum (fun n : ℕ ↦ w n * (1 / k)) (1 / k) := by
      simpa [one_mul] using (hasSum_poisson_weights (Λ * t)).mul_right (1 / k)
    have hdiff := hasSum_ite_eq (0 : ℕ) (w 0 * ((if a = b then (1 : ℝ) else 0) - 1 / k))
    have heq_fn : (fun n ↦ w n * (Matrix.uniformizedChain
        (jukesCantorModel α μ hμpos.le).Q Λ ^ n) a b) = fun n ↦ w n * (1 / k) +
          if n = 0 then w 0 * ((if a = b then (1 : ℝ) else 0) - 1 / k) else 0 := by
      funext n; cases n with
      | zero => simp only [pow_zero, ↓reduceIte, Matrix.one_apply]; ring
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
        rw [uniformizedChain_jukesCantor_pow_succ hμpos m a b]
    rw [ReversibleSubstitutionCTMC.transitionProb_eq_exp_apply,
      hsum.unique (heq_fn ▸ hunif.add hdiff),
      show w 0 = Real.exp (-k * μ * t) by dsimp only [w, Λ]; simp [neg_mul, mul_assoc]]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]; field_simp [hcard]
    · simp only [hab, ↓reduceIte]; field_simp [hcard]; ring
/-- Diagonal closed-form transition probability of `jukesCantorModel α μ hμ`. -/
@[simp] theorem jukesCantorModel_transitionProb_diag (α : Type*) [Fintype α] [Nontrivial α]
    (μ : ℝ) (hμ : 0 ≤ μ) (t : ℝ) (a : α) :
    (jukesCantorModel α μ hμ).transitionProb t a a =
      (1 + ((Fintype.card α : ℝ) - 1) * Real.exp (-(Fintype.card α : ℝ) * μ * t)) /
        (Fintype.card α : ℝ) := by classical simp [jukesCantorModel_transitionProb]
/-- Off-diagonal closed-form transition probability of `jukesCantorModel α μ hμ`. -/
theorem jukesCantorModel_transitionProb_of_ne (α : Type*) [Fintype α] [Nontrivial α] (μ : ℝ)
    (hμ : 0 ≤ μ) (t : ℝ) {a b : α} (hab : a ≠ b) :
    (jukesCantorModel α μ hμ).transitionProb t a b =
      (1 - Real.exp (-(Fintype.card α : ℝ) * μ * t)) / (Fintype.card α : ℝ) := by
  classical rw [jukesCantorModel_transitionProb, ite_eq_right_iff.mpr fun h ↦ absurd h hab]

/-! ### 4. Tree site-pattern probability, Felsenstein's likelihood, and tree entropy -/

section GeneralTree
variable {α V : Type*}
/-- Restriction `l(g) : G.leafSet → α` of a full-tree site pattern `g : V → α` to leaves of `G`. -/
def leafRestrict (G : SimpleGraph V) (g : V → α) : G.leafSet → α := fun v ↦ g v.1
/-- Definitional expansion of `leafRestrict`. -/
theorem leafRestrict_def (G : SimpleGraph V) :
    leafRestrict (α := α) G = fun g v ↦ g v.1 := by rfl
/-- Evaluation of `leafRestrict` at a leaf `v : G.leafSet`. -/
@[simp] theorem leafRestrict_apply (G : SimpleGraph V) (g : V → α) (v : G.leafSet) :
    leafRestrict G g v = g v.1 := by rfl
/-- Evolutionary distance `d_{uv}` along the unique path between `u` and `v` in a tree `G`. -/
noncomputable def treeEvolutionaryDist {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ)
    (u v : V) : ℝ := (hG.uniquePath u v).weight b
/-- Definitional expansion of `treeEvolutionaryDist`. -/
theorem treeEvolutionaryDist_def {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) :
    treeEvolutionaryDist hG b = fun u v ↦ (hG.uniquePath u v).weight b := by rfl
/-- Applied expansion of `treeEvolutionaryDist`. -/
@[simp] theorem treeEvolutionaryDist_apply {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ)
    (u v : V) : treeEvolutionaryDist hG b u v = (hG.uniquePath u v).weight b := by rfl
/-- Exact single-site entropic distance `d^S_{uv}` along the unique path between `u` and `v`. -/
noncomputable def treeEntropicDist [Fintype α] (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (u v : V) : ℝ :=
  (hG.uniquePath u v).weight (fun x y ↦ M.branchEntropy (b x y))
/-- Definitional expansion of `treeEntropicDist`. -/
theorem treeEntropicDist_def [Fintype α] (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) (b : V → V → ℝ) :
    treeEntropicDist M hG b =
      fun u v ↦ (hG.uniquePath u v).weight (fun x y ↦ M.branchEntropy (b x y)) := by rfl
/-- Applied expansion of `treeEntropicDist`. -/
@[simp] theorem treeEntropicDist_apply [Fintype α] (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (u v : V) :
    treeEntropicDist M hG b u v =
      (hG.uniquePath u v).weight (fun x y ↦ M.branchEntropy (b x y)) := by rfl
end GeneralTree

section FiniteTreeModels
variable {α V : Type*} [Fintype α] [Fintype V]
/-- Probability `p(g, U, b)` of observing a full character assignment `g : V → α` across `G`. -/
noncomputable def sitePatternProb (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) (b : V → V → ℝ) (r : V) (g : V → α) : ℝ := by
  classical exact M.π (g r) * ∏ v ∈ Finset.univ.erase r,
    M.transitionProb (b (hG.treeParent r v) v) (g (hG.treeParent r v)) (g v)
/-- Definitional expansion of `sitePatternProb` over `Finset.univ.erase r`. -/
theorem sitePatternProb_def [inst : DecidableEq V] (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V) :
    sitePatternProb M hG b r = fun g ↦ M.π (g r) * ∏ v ∈ Finset.univ.erase r,
      M.transitionProb (b (hG.treeParent r v) v) (g (hG.treeParent r v)) (g v) := by
  cases Subsingleton.elim inst (Classical.decEq V); rfl
/-- Applied expansion of `sitePatternProb` over `Finset.univ.erase r`. -/
theorem sitePatternProb_apply [DecidableEq V] (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V) (g : V → α) :
    sitePatternProb M hG b r g = M.π (g r) * ∏ v ∈ Finset.univ.erase r,
      M.transitionProb (b (hG.treeParent r v) v) (g (hG.treeParent r v)) (g v) :=
  congrFun (sitePatternProb_def M hG b r) g
/-- Applied expansion of `sitePatternProb` over `Finset.univ.filter (· ≠ r)`. -/
theorem sitePatternProb_eq_mul_prod_filter (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) (b : V → V → ℝ) (r : V) [DecidablePred (· ≠ r)] (g : V → α) :
    sitePatternProb M hG b r g = M.π (g r) * ∏ v ∈ Finset.univ.filter (· ≠ r),
      M.transitionProb (b (hG.treeParent r v) v) (g (hG.treeParent r v)) (g v) := by
  classical rw [sitePatternProb_apply]; congr 2; ext v; simp
/-- When edge lengths are nonnegative on edges of `G`, `sitePatternProb` is nonnegative. -/
theorem sitePatternProb_nonneg (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) (g : V → α) :
    0 ≤ sitePatternProb M hG b r g := by
  classical
  rw [sitePatternProb_apply]
  exact mul_nonneg (M.stationary_nonneg (g r)) (Finset.prod_nonneg fun v hv ↦
    M.transitionProb_nonneg (hb _ _ (hG.adj_treeParent (Finset.ne_of_mem_erase hv))) _ _)
/-- Under `HasPositiveRates` and strictly positive edge lengths, `sitePatternProb` is positive. -/
theorem sitePatternProb_pos {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates)
    {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 < b u v)
    (r : V) (g : V → α) : 0 < sitePatternProb M hG b r g := by
  classical
  rw [sitePatternProb_apply]
  exact mul_pos (M.stationary_pos (g r)) (Finset.prod_pos fun v hv ↦
    hM.transitionProb_pos (hb _ _ (hG.adj_treeParent (Finset.ne_of_mem_erase hv))) _ _)
private lemma sum_sitePatternProb_aux [DecidableEq α] [DecidableEq V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ)
    (r : V) (a₀ : α) : ∀ (n : ℕ) (t : Finset V), t.card = n → r ∉ t →
      ∑ g ∈ Finset.univ.filter (fun g : V → α ↦ ∀ v, v ∉ insert r t → g v = a₀),
        M.π (g r) * (∏ v ∈ t,
          M.transitionProb (b (hG.treeParent r v) v) (g (hG.treeParent r v)) (g v)) = 1
  | 0, t, hcard, _ => by
    rw [Finset.card_eq_zero.mp hcard]
    have hbij : (∑ g ∈ Finset.univ.filter (fun g : V → α ↦ ∀ v, v ∉ insert r (∅ : Finset V) →
        g v = a₀), M.π (g r) * 1) = ∑ a : α, M.π a := by
      refine Finset.sum_bij (fun g _ ↦ g r) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ fun _ _ ↦ by ring
      · intro g₁ hg₁ g₂ hg₂ hgr; ext v; by_cases hvr : v = r
        · exact hvr ▸ hgr
        · exact ((Finset.mem_filter.mp hg₁).2 v (by simp [hvr])).trans
            ((Finset.mem_filter.mp hg₂).2 v (by simp [hvr])).symm
      · intro a _; refine ⟨Function.update (fun _ ↦ a₀) r a, ?_, by simp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ by
          have hvr : v ≠ r := by simpa using hv
          simp [hvr]⟩
    simpa using hbij.trans M.sum_stationary
  | n + 1, t, hcard, hr => by
    obtain ⟨v₀, hv₀, hmax⟩ := t.exists_max_image (G.vertexLength r) (Finset.card_pos.mp (by omega))
    let t' : Finset V := t.erase v₀
    have hv₀_ne_r : v₀ ≠ r := fun h ↦ hr (h ▸ hv₀)
    have hr' : r ∉ t' := fun h ↦ hr (Finset.mem_of_mem_erase h)
    have hcard' : t'.card = n := by
      have hc : t'.card + 1 = t.card := Finset.card_erase_add_one hv₀; omega
    have hpar_v₀ : hG.treeParent r v₀ ≠ v₀ := by
      intro heq; have hlen := hG.vertexLength_treeParent_add_one hv₀_ne_r; rw [heq] at hlen; omega
    have ht'_par : ∀ v ∈ t', hG.treeParent r v ≠ v₀ := fun v hv heq ↦ by
      have hvt := Finset.mem_of_mem_erase hv
      have hlen := hG.vertexLength_treeParent_add_one (fun h : v = r ↦ hr (h ▸ hvt))
      have hle := hmax v hvt; rw [heq] at hlen; omega
    let dom := Finset.univ.filter (fun g : V → α ↦ ∀ v, v ∉ insert r t → g v = a₀)
    let dom' := Finset.univ.filter (fun g : V → α ↦ ∀ v, v ∉ insert r t' → g v = a₀)
    have hv₀_not_dom' : v₀ ∉ insert r t' := by simp [t', hv₀_ne_r]
    have hpeel : ∑ g ∈ dom, M.π (g r) * (∏ v ∈ t,
        M.transitionProb (b (hG.treeParent r v) v) (g (hG.treeParent r v)) (g v)) =
        ∑ p ∈ dom' ×ˢ (Finset.univ : Finset α), (M.π (p.1 r) * ∏ v ∈ t',
          M.transitionProb (b (hG.treeParent r v) v) (p.1 (hG.treeParent r v)) (p.1 v)) *
          M.transitionProb (b (hG.treeParent r v₀) v₀) (p.1 (hG.treeParent r v₀)) p.2 := by
      symm; refine Finset.sum_bij (fun p _ ↦ Function.update p.1 v₀ p.2) ?_ ?_ ?_ ?_
      · intro p hp; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩
        rw [Function.update_of_ne (fun h : w = v₀ ↦ by
          subst h; exact hw (Finset.mem_insert_of_mem hv₀))]
        refine (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 w fun h ↦ hw ?_
        rcases Finset.mem_insert.mp h with hwr | hwt'
        · subst w; exact Finset.mem_insert_self r t
        · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hwt')
      · intro p₁ hp₁ p₂ hp₂ heq
        refine Prod.ext (funext fun w ↦ ?_) (by simpa using congrFun heq v₀)
        by_cases hw : w = v₀
        · subst hw
          exact ((Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2 w hv₀_not_dom').trans
            ((Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2 w hv₀_not_dom').symm
        · simpa [hw] using congrFun heq w
      · intro g hg; refine ⟨(Function.update g v₀ a₀, g v₀), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩, Finset.mem_univ _⟩, by simp⟩
        dsimp only; by_cases hwv : w = v₀
        · subst hwv; simp
        · rw [Function.update_of_ne hwv]
          refine (Finset.mem_filter.mp hg).2 w fun hwt ↦ hw ?_
          rcases Finset.mem_insert.mp hwt with hwr | hwt
          · subst w; exact Finset.mem_insert_self r t'
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwv, hwt⟩)
      · intro p _; rw [← Finset.mul_prod_erase t _ hv₀]
        have hprod_eq : (∏ v ∈ t', M.transitionProb (b (hG.treeParent r v) v)
            (Function.update p.1 v₀ p.2 (hG.treeParent r v)) (Function.update p.1 v₀ p.2 v)) =
            ∏ v ∈ t', M.transitionProb (b (hG.treeParent r v) v)
              (p.1 (hG.treeParent r v)) (p.1 v) :=
          Finset.prod_congr rfl fun v hv ↦ by
            rw [Function.update_of_ne (ht'_par v hv),
              Function.update_of_ne (Finset.ne_of_mem_erase hv)]
        rw [Function.update_of_ne hv₀_ne_r.symm, Function.update_of_ne hpar_v₀,
          Function.update_self, hprod_eq]; ring
    have hinner : (∑ p ∈ dom' ×ˢ (Finset.univ : Finset α),
        (M.π (p.1 r) * ∏ v ∈ t',
          M.transitionProb (b (hG.treeParent r v) v) (p.1 (hG.treeParent r v)) (p.1 v)) *
          M.transitionProb (b (hG.treeParent r v₀) v₀) (p.1 (hG.treeParent r v₀)) p.2) =
        ∑ g' ∈ dom', M.π (g' r) * ∏ v ∈ t',
          M.transitionProb (b (hG.treeParent r v) v) (g' (hG.treeParent r v)) (g' v) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun g' _ ↦ ?_
      dsimp only
      rw [← Finset.mul_sum, M.sum_transitionProb_eq_one, mul_one]
    change ∑ g ∈ dom, _ = 1
    rw [hpeel, hinner]
    exact sum_sitePatternProb_aux M hG b r a₀ n t' hcard' hr'
/-- The full-tree site-pattern probabilities `sitePatternProb M hG b r g` sum to `1`. -/
@[simp] theorem sum_sitePatternProb_eq_one [instF : Fintype (V → α)]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ)
    (r : V) : ∑ g : V → α, sitePatternProb M hG b r g = 1 := by
  classical
  cases Subsingleton.elim instF Pi.instFintype; obtain ⟨a₀⟩ := M.nonempty
  have haux := sum_sitePatternProb_aux M hG b r a₀ (Finset.univ.erase r).card
    (Finset.univ.erase r) rfl (by simp)
  have hdom : Finset.univ.filter
      (fun g : V → α ↦ ∀ v, v ∉ insert r (Finset.univ.erase r) → g v = a₀) = Finset.univ := by
    rw [Finset.insert_erase (Finset.mem_univ r)]; ext g; simp
  rw [hdom] at haux; simpa only [sitePatternProb_apply] using haux
/-- When edge lengths are nonnegative, `sitePatternProb M hG b r` is a probability distribution. -/
theorem isProbDist_sitePatternProb [Fintype (V → α)] (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v)
    (r : V) : ProbabilityTheory.IsProbDist (sitePatternProb M hG b r) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨sitePatternProb_nonneg M hG hb r, sum_sitePatternProb_eq_one M hG b r⟩
/-- Felsenstein's single-site marginal likelihood `λ_F(l₀, U, b) = ∑_{h : l(h) = l₀} p(h, U, b)`. -/
noncomputable def felsensteinSiteLikelihood (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V) (l₀ : G.leafSet → α) : ℝ := by
  classical exact ∑ h ∈ Finset.univ.filter (fun h : V → α ↦ leafRestrict G h = l₀),
    sitePatternProb M hG b r h
/-- Definitional expansion of `felsensteinSiteLikelihood`. -/
theorem felsensteinSiteLikelihood_def [Fintype (V → α)] [DecidableEq α]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} [Fintype G.leafSet] (hG : G.IsTree)
    (b : V → V → ℝ) (r : V) : felsensteinSiteLikelihood M hG b r = fun l₀ ↦
      ∑ h ∈ Finset.univ.filter (fun h : V → α ↦ leafRestrict G h = l₀),
        sitePatternProb M hG b r h := by
  funext l₀; dsimp only [felsensteinSiteLikelihood]
  exact Finset.sum_congr (by ext h; simp) fun _ _ ↦ rfl
/-- Applied expansion of `felsensteinSiteLikelihood`. -/
theorem felsensteinSiteLikelihood_apply [Fintype (V → α)] (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V) (l₀ : G.leafSet → α)
    [DecidablePred (fun h : V → α ↦ leafRestrict G h = l₀)] :
    felsensteinSiteLikelihood M hG b r l₀ =
      ∑ h ∈ Finset.univ.filter (fun h : V → α ↦ leafRestrict G h = l₀),
        sitePatternProb M hG b r h := by
  dsimp only [felsensteinSiteLikelihood]; exact Finset.sum_congr (by ext h; simp) fun _ _ ↦ rfl
/-- Nonnegativity of `felsensteinSiteLikelihood` under nonnegative edge lengths. -/
theorem felsensteinSiteLikelihood_nonneg (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V)
    (l₀ : G.leafSet → α) : 0 ≤ felsensteinSiteLikelihood M hG b r l₀ := by
  classical
  rw [felsensteinSiteLikelihood_apply]
  exact Finset.sum_nonneg fun h _ ↦ sitePatternProb_nonneg M hG hb r h
/-- Felsenstein's single-site marginal likelihood sums to `1` over all `l₀ : G.leafSet → α`. -/
@[simp] theorem sum_felsensteinSiteLikelihood_eq_one (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} [Fintype (G.leafSet → α)] (hG : G.IsTree) (b : V → V → ℝ) (r : V) :
    ∑ l₀ : G.leafSet → α, felsensteinSiteLikelihood M hG b r l₀ = 1 := by
  classical
  simp only [felsensteinSiteLikelihood_apply]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), sum_sitePatternProb_eq_one]
/-- When edge lengths are nonnegative, `felsensteinSiteLikelihood` is a probability distribution. -/
theorem isProbDist_felsensteinSiteLikelihood (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} [Fintype (G.leafSet → α)] (hG : G.IsTree) {b : V → V → ℝ}
    (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) :
    ProbabilityTheory.IsProbDist (felsensteinSiteLikelihood M hG b r) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨felsensteinSiteLikelihood_nonneg M hG hb r, sum_felsensteinSiteLikelihood_eq_one M hG b r⟩
/-- Multi-site Felsenstein likelihood `ℓ_F = ∏ m : Fin N, λ_F(obs m, U, b)`. -/
noncomputable def felsensteinLikelihood {N : ℕ} (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V)
    (obs : Fin N → G.leafSet → α) : ℝ :=
  ∏ m : Fin N, felsensteinSiteLikelihood M hG b r (obs m)
/-- Definitional expansion of `felsensteinLikelihood`. -/
theorem felsensteinLikelihood_def {N : ℕ} (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V) :
    felsensteinLikelihood (N := N) M hG b r =
      fun obs ↦ ∏ m : Fin N, felsensteinSiteLikelihood M hG b r (obs m) := by rfl
/-- Applied expansion of `felsensteinLikelihood`. -/
@[simp] theorem felsensteinLikelihood_apply {N : ℕ} (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V)
    (obs : Fin N → G.leafSet → α) :
    felsensteinLikelihood M hG b r obs =
      ∏ m : Fin N, felsensteinSiteLikelihood M hG b r (obs m) := by rfl
/-- Nonnegativity of `felsensteinLikelihood` under nonnegative edge lengths. -/
theorem felsensteinLikelihood_nonneg {N : ℕ} (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v)
    (r : V) (obs : Fin N → G.leafSet → α) : 0 ≤ felsensteinLikelihood M hG b r obs :=
  Finset.prod_nonneg fun m _ ↦ felsensteinSiteLikelihood_nonneg M hG hb r (obs m)
/-- Single-site full-tree expected log-likelihood `E(U, b) = ∑ g, p(g, U, b) log p(g, U, b)`. -/
noncomputable def treeExpectedLogLikelihood (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V) : ℝ := by
  classical exact ∑ g : V → α, sitePatternProb M hG b r g * Real.log (sitePatternProb M hG b r g)
/-- Definitional expansion of `treeExpectedLogLikelihood`. -/
theorem treeExpectedLogLikelihood_def [Fintype (V → α)] (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V) :
    treeExpectedLogLikelihood M hG b r =
      ∑ g : V → α, sitePatternProb M hG b r g * Real.log (sitePatternProb M hG b r g) := by
  dsimp only [treeExpectedLogLikelihood]; exact Finset.sum_congr (by ext g; simp) fun _ _ ↦ rfl
/-- `treeExpectedLogLikelihood` equals minus the Shannon entropy of `sitePatternProb`. -/
theorem treeExpectedLogLikelihood_eq_neg_pmfShannonEntropyReal [Fintype (V → α)]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) :
    treeExpectedLogLikelihood M hG b r =
      -InformationTheory.pmfShannonEntropyReal (isProbDist_sitePatternProb M hG hb r).toPMF := by
  rw [treeExpectedLogLikelihood_def, InformationTheory.pmfShannonEntropyReal_def,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply, Real.negMulLog]; ring
/-- `treeExpectedLogLikelihood` is nonpositive when edge lengths are nonnegative. -/
theorem treeExpectedLogLikelihood_nonpos (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) :
    treeExpectedLogLikelihood M hG b r ≤ 0 := by
  classical
  rw [treeExpectedLogLikelihood_eq_neg_pmfShannonEntropyReal M hG hb r, Left.neg_nonpos_iff]
  exact InformationTheory.pmfShannonEntropyReal_nonneg _
/-- Multi-site full-tree expected log-likelihood `N * E(U, b)` across `N` independent sites. -/
noncomputable def multiSiteTreeExpectedLogLikelihood (N : ℕ) (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V) : ℝ :=
  (N : ℝ) * treeExpectedLogLikelihood M hG b r
/-- Definitional expansion of `multiSiteTreeExpectedLogLikelihood`. -/
theorem multiSiteTreeExpectedLogLikelihood_def (N : ℕ) (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V) :
    multiSiteTreeExpectedLogLikelihood N M hG b r =
      (N : ℝ) * treeExpectedLogLikelihood M hG b r := by rfl
/-- Evaluation of `multiSiteTreeExpectedLogLikelihood` at `N = 0`. -/
@[simp] theorem multiSiteTreeExpectedLogLikelihood_zero (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V) :
    multiSiteTreeExpectedLogLikelihood 0 M hG b r = 0 := by
  simp [multiSiteTreeExpectedLogLikelihood_def]
/-- Evaluation of `multiSiteTreeExpectedLogLikelihood` at `N = 1`. -/
@[simp] theorem multiSiteTreeExpectedLogLikelihood_one (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ) (r : V) :
    multiSiteTreeExpectedLogLikelihood 1 M hG b r = treeExpectedLogLikelihood M hG b r := by
  simp [multiSiteTreeExpectedLogLikelihood_def]
/-- Entropic likelihood `ℓ_S(U) = -N ∑_{i ≠ j ∈ leaves} 2^{-dist(i, j)} d^S_{ij}`. -/
noncomputable def entropicLikelihood (N : ℕ) (G : SimpleGraph V) (dS : V → V → ℝ) : ℝ := by
  classical exact -(N : ℝ) * ∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i,
    (2 : ℝ) ^ (-(G.dist i j : ℤ)) * dS i j
/-- Definitional expansion of `entropicLikelihood`. -/
theorem entropicLikelihood_def [inst : DecidableEq V] (N : ℕ) (G : SimpleGraph V) :
    entropicLikelihood N G = fun dS ↦ -(N : ℝ) * ∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i,
      (2 : ℝ) ^ (-(G.dist i j : ℤ)) * dS i j := by
  cases Subsingleton.elim inst (Classical.decEq V); rfl
/-- Applied expansion of `entropicLikelihood`. -/
theorem entropicLikelihood_apply [DecidableEq V] (N : ℕ) (G : SimpleGraph V) (dS : V → V → ℝ) :
    entropicLikelihood N G dS = -(N : ℝ) * ∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i,
      (2 : ℝ) ^ (-(G.dist i j : ℤ)) * dS i j :=
  congrFun (entropicLikelihood_def N G) dS
end FiniteTreeModels

end Papers.arxiv_2502_04067

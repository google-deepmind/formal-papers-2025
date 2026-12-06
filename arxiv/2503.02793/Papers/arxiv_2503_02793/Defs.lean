module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, Pierre Youssef, "Intrinsic
   regularity in the discrete log-Sobolev inequality", arXiv:2503.02793v1,
   https://arxiv.org/abs/2503.02793v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LogSobolev.Entropy
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MixingCutoff.ExpanderCutoff

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Core Operators, Approximate Log-Chain Rule, Sparsity, and Graph Metric

Foundational definitions and operator calculus for finite-state Markov chains in Lean with standard
axioms, formalizing the setup of Justin Salez and Pierre Youssef, *Intrinsic regularity in the
discrete log-Sobolev inequality* (`arXiv:2503.02793`):

1. **Irreducible reversible stationary basics**: uniqueness and strict positivity of the stationary
   law $\pi$, symmetric support $T(x, y) > 0 \implies T(y, x) > 0$, and existence of positive
   transitions.
2. **Generator, discrete iterates, and continuous-time semigroup**: rate-$1$ Markov generator
   $\mathcal{L} f$, discrete-time powers $T^n f$, continuous-time Poisson semigroup $P_t f$,
   semigroup law $P_{s+t} = P_s P_t$, Kolmogorov forward/backward derivatives, and bridges to
   `NormedSpace.exp` and `ProbabilityTheory.poissonSemigroup`.
3. **Carré du champ, expectation, Dirichlet form, and entropy**: bilinear and quadratic carré du
   champ $\Gamma(f, g)$ and $\Gamma(f)$, stationary expectation $\mathbf{E}_\pi[f]$, Dirichlet form
   $\mathcal{E}(f, g)$ and energy $\mathcal{E}(f)$, reversible self-adjointness, integration by
   parts, constancy characterizations, and functional entropy $\mathrm{Ent}_\pi(f)$ bridged to
   `MeasureTheory.Measure.entropy`.
4. **Lipschitz semi-norm, approximate log-chain rule, sparsity, and graph distance**: transition
   Lipschitz constant $\mathrm{Lip}(g)$, cost function $\phi(r) = \frac{e^{r/2}+1}{e^{r/2}-1} r$,
   exact and approximate discrete log-chain rules
   $4\Gamma(\sqrt{f}) \le \Gamma(f, \log f) \le \phi(\mathrm{Lip}(\log f))\Gamma(\sqrt{f})$,
   sparsity parameter $d = \max_{T(x,y)>0} T(x,y)^{-1}$ with the exact characterization of $d \ge 2$
   excluding singletons and the deterministic two-state swap chain, and transition graph distance
   $\mathrm{dist}(x, y)$ and diameter $\mathrm{diam}$.

## Main declarations

* `stationary_eq_stationaryDist`, `prob_pos`, `hasSymmetricSupport_of_reversible`.
* `Papers.arxiv_2503_02793.generator`, `Papers.arxiv_2503_02793.stepIter`,
  `Papers.arxiv_2503_02793.semigroup`, `Papers.arxiv_2503_02793.semigroup_add`,
  `Papers.arxiv_2503_02793.generator_semigroup_comm`,
  `Papers.arxiv_2503_02793.hasDerivAt_semigroup`.
* `Papers.arxiv_2503_02793.carreDuChampBilin`, `Papers.arxiv_2503_02793.carreDuChamp`,
  `Papers.arxiv_2503_02793.expectation`, `Papers.arxiv_2503_02793.dirichletForm`,
  `Papers.arxiv_2503_02793.genDirichletForm`, `Papers.arxiv_2503_02793.dirichletEnergy`,
  `Papers.arxiv_2503_02793.entropy`.
* `Papers.arxiv_2503_02793.lipConst`, `Papers.arxiv_2503_02793.phiCost`,
  `Papers.arxiv_2503_02793.four_mul_carreDuChamp_sqrt_le`,
  `Papers.arxiv_2503_02793.carreDuChampBilin_log_le_phiCost`,
  `Papers.arxiv_2503_02793.phiCost_fourteen_mul_log_le`.
* `Papers.arxiv_2503_02793.sparsityParam`, `Papers.arxiv_2503_02793.IsTwoStateSwap`,
  `Papers.arxiv_2503_02793.two_le_sparsityParam_iff`,
  `Papers.arxiv_2503_02793.graphDist`, `Papers.arxiv_2503_02793.graphDiam`.

## Source correspondence

* `main.tex`, Section 1 (lines 54–109): reversibility, $\mathcal{L}$,
  $(P_t)_{t \ge 0}$, $\Gamma$, $\mathcal{E}$, $\mathrm{Ent}$, $\mathrm{Lip}$, $\phi$, equation (7),
  and sparsity $d$ (equation (8)).
* `main.tex`, Section 2.1 (lines 174–180) and Section 2.2
  (lines 258–261): graph distance $\mathrm{dist}$ (equation (13)), diameter
  $\mathrm{diam}$, and numerical bound $\phi(14 \log d) \le 15 \log d$.

In particular, `two_le_sparsityParam_iff` characterizes $d \ge 2$ for irreducible reversible
chains as holding if and only if $|\mathbb{X}| \ne 1$ and $T$ is not a two-state zero-diagonal
swap chain (`IsTwoStateSwap`).
-/

public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2503_02793

/-! ### 1. Irreducible reversible stationary basics -/

section IrreducibleReversibleBasics

/-- Detailed balance with respect to a strictly positive weight implies symmetric support. -/
theorem hasSymmetricSupport_of_pos_reversible {X : Type*} {T : Matrix X X ℝ} {π : X → ℝ}
    (hpos : ∀ x : X, 0 < π x) (hrev : IsReversibleMeasure T π) : T.HasSymmetricSupport :=
  fun x y hxy ↦ pos_of_mul_pos_right (by rw [← hrev x y]; exact mul_pos (hpos x) hxy) (hpos y).le

variable {X : Type*} [Fintype X]

/-- Any reversible probability distribution `π` for irreducible row-stochastic `T` equals
`T.stationaryDist`. -/
theorem stationary_eq_stationaryDist {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) : π = T.stationaryDist :=
  Matrix.eq_stationaryDist_of_isStationaryMeasure hT hIrr (hrev.isStationaryMeasure hT) hπ

/-- Strict positivity `0 < π x` for every state of an irreducible reversible Markov chain. -/
theorem prob_pos {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) (x : X) : 0 < π x := by
  rw [stationary_eq_stationaryDist hT hIrr hπ hrev]; exact Matrix.stationaryDist_pos hIrr x

/-- Every irreducible reversible Markov chain has symmetric transition support. -/
theorem hasSymmetricSupport_of_reversible {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) : T.HasSymmetricSupport :=
  hasSymmetricSupport_of_pos_reversible (prob_pos hT hIrr hπ hrev) hrev

/-- Every row of a row-stochastic matrix has at least one strictly positive entry. -/
theorem exists_pos_entry_row {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (x : X) :
    ∃ y : X, 0 < T x y := by
  by_contra! hle
  linarith [Finset.sum_nonpos (s := Finset.univ) (fun y _ ↦ hle y), hT.row_sum x]

/-- A row-stochastic matrix on a space carrying a probability distribution has a positive entry. -/
theorem exists_pos_entry {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : IsStochasticMatrix T) (hπ : IsProbDist π) : ∃ x y : X, 0 < T x y :=
  let ⟨x⟩ := hπ.nonempty; let ⟨y, hy⟩ := exists_pos_entry_row hT x; ⟨x, y, hy⟩

private lemma exists_edge_out_of_isIrreducible {T : Matrix X X ℝ}
    (hIrr : T.IsIrreducible) (A : Finset X) (hA : A.Nonempty) (hne : A ≠ Finset.univ) :
    ∃ a ∈ A, ∃ b ∉ A, 0 < T a b := by
  classical
  by_contra hnone; push Not at hnone
  have hpow0 : ∀ n : ℕ, ∀ a ∈ A, ∀ b ∉ A, (T ^ n) a b = 0 := fun n ↦ by
    induction n with
    | zero => intro a ha b hb; simp [show a ≠ b from fun h ↦ hb (h ▸ ha)]
    | succ k ih =>
      intro a ha b hb; rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw : w ∈ A
      · rw [ih w hw b hb, mul_zero]
      · rw [le_antisymm (hnone a ha w hw) (hIrr.nonneg a w), zero_mul]
  obtain ⟨x₀, hx₀⟩ := hA
  have hlt : A.card < (Finset.univ : Finset X).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, hne⟩)
  obtain ⟨y₀, -, hy₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨n, _, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr x₀ y₀
  linarith [hpow0 n x₀ hx₀ y₀ hy₀]

end IrreducibleReversibleBasics

/-! ### 2. Generator, discrete iterates, and continuous-time semigroup -/

section GeneratorAndSemigroup
variable {X : Type*} [Fintype X]

/-- Discrete Markov generator $(\mathcal{L} f)(x) = \sum_{y \in X} T(x, y)(f(y) - f(x))$. -/
@[expose, nolint defsWithUnderscore]
def generator (T : Matrix X X ℝ) (f : X → ℝ) (x : X) : ℝ := ∑ y : X, T x y * (f y - f x)
lemma generator_def (T : Matrix X X ℝ) (f : X → ℝ) :
    generator T f = fun x ↦ ∑ y : X, T x y * (f y - f x) := rfl
@[simp, grind =] lemma generator_apply (T : Matrix X X ℝ) (f : X → ℝ) (x : X) :
    generator T f x = ∑ y : X, T x y * (f y - f x) := rfl
@[simp] lemma generator_const (T : Matrix X X ℝ) (c : ℝ) : generator T (fun _ ↦ c) = 0 := by
  ext x; simp
lemma generator_add (T : Matrix X X ℝ) (f g : X → ℝ) :
    generator T (f + g) = generator T f + generator T g := by
  ext x; simp only [generator_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma generator_smul (T : Matrix X X ℝ) (c : ℝ) (f : X → ℝ) :
    generator T (c • f) = c • generator T f := by
  ext x; simp only [generator_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma generator_sub (T : Matrix X X ℝ) (f g : X → ℝ) :
    generator T (f - g) = generator T f - generator T g := by
  ext x; simp only [generator_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For row-stochastic `T`, `(𝓛 f)(x) = (∑ y, T x y * f y) - f x`. -/
theorem generator_eq_sub {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (f : X → ℝ) (x : X) :
    generator T f x = (∑ y : X, T x y * f y) - f x := by
  simp only [generator_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hT.row_sum x,
    one_mul]

/-- Discrete-time $n$-step transition operator $(T^n f)(x)$ via function iteration. -/
@[expose, nolint defsWithUnderscore]
def stepIter (T : Matrix X X ℝ) (n : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  ((fun g z ↦ ∑ y : X, T z y * g y)^[n] f) x
lemma stepIter_def (T : Matrix X X ℝ) (n : ℕ) (f : X → ℝ) (x : X) :
    stepIter T n f x = ((fun g z ↦ ∑ y : X, T z y * g y)^[n] f) x := rfl
@[simp, grind =] lemma stepIter_zero (T : Matrix X X ℝ) (f : X → ℝ) : stepIter T 0 f = f := rfl
lemma stepIter_succ (T : Matrix X X ℝ) (n : ℕ) (f : X → ℝ) (x : X) :
    stepIter T (n + 1) f x = stepIter T n (fun z ↦ ∑ y : X, T z y * f y) x := by
  simp only [stepIter, Function.iterate_succ_apply]
lemma stepIter_succ' (T : Matrix X X ℝ) (n : ℕ) (f : X → ℝ) (x : X) :
    stepIter T (n + 1) f x = ∑ y : X, T x y * stepIter T n f y := by
  simp only [stepIter, Function.iterate_succ_apply']
lemma stepIter_add_fun (T : Matrix X X ℝ) (n : ℕ) (f g : X → ℝ) :
    stepIter T n (f + g) = stepIter T n f + stepIter T n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    ext x; simp only [stepIter_succ', ih, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma stepIter_smul (T : Matrix X X ℝ) (n : ℕ) (c : ℝ) (f : X → ℝ) :
    stepIter T n (c • f) = c • stepIter T n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    ext x; simp only [stepIter_succ', ih, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity preservation for `stepIter` under entrywise nonnegative `T`. -/
theorem stepIter_nonneg {T : Matrix X X ℝ} (hT : ∀ x y, 0 ≤ T x y) (n : ℕ) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ stepIter T n f x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ k ih => rw [stepIter_succ']; exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hT x y) (ih y)
/-- Monotonicity of `stepIter` under entrywise nonnegative `T`. -/
theorem stepIter_mono {T : Matrix X X ℝ} (hT : ∀ x y, 0 ≤ T x y) (n : ℕ) {f g : X → ℝ}
    (hfg : ∀ x, f x ≤ g x) (x : X) : stepIter T n f x ≤ stepIter T n g x := by
  have hnn : 0 ≤ stepIter T n (g + (-1 : ℝ) • f) x :=
    stepIter_nonneg hT n (fun z ↦ by dsimp; linarith [hfg z]) x
  rw [stepIter_add_fun, stepIter_smul] at hnn
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hnn; linarith
/-- Constant functions are fixed by `stepIter` for row-stochastic `T`. -/
theorem stepIter_const {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (n : ℕ) (c : ℝ) (x : X) :
    stepIter T n (fun _ ↦ c) x = c := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => rw [stepIter_succ']; simp_rw [ih, ← Finset.sum_mul, hT.row_sum x, one_mul]
/-- Uniform `L∞` contraction `|stepIter T n f x| ≤ M` for row-stochastic `T`. -/
theorem abs_stepIter_le {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (n : ℕ) {f : X → ℝ}
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x : X) : |stepIter T n f x| ≤ M := by
  induction n generalizing x with
  | zero => exact hM x
  | succ k ih =>
    rw [stepIter_succ']
    calc |∑ y : X, T x y * stepIter T k f y|
        ≤ ∑ y : X, |T x y * stepIter T k f y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : X, T x y * |stepIter T k f y| := Finset.sum_congr rfl fun y _ ↦ by
          rw [abs_mul, abs_of_nonneg (hT.nonneg x y)]
      _ ≤ ∑ y : X, T x y * M := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (ih y) (hT.nonneg x y)
      _ = M := by rw [← Finset.sum_mul, hT.row_sum x, one_mul]

/-- Bridge between `stepIter T n f` and matrix-power action `(T ^ n) *ᵥ f`. -/
theorem stepIter_eq_pow_mulVec [DecidableEq X] (T : Matrix X X ℝ) (n : ℕ) (f : X → ℝ) (x : X) :
    stepIter T n f x = ((T ^ n) *ᵥ f) x := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [stepIter_succ', pow_succ', ← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, ih]

/-- Continuous-time rate-$1$ Poisson Markov semigroup
$(P_t f)(x) = e^{-t} \sum_{n=0}^\infty \frac{t^n}{n!} (T^n f)(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def semigroup (T : Matrix X X ℝ) (t : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  Real.exp (-t) * ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * stepIter T n f x
lemma semigroup_def (T : Matrix X X ℝ) (t : ℝ) (f : X → ℝ) :
    semigroup T t f =
      fun x ↦ Real.exp (-t) * ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * stepIter T n f x := rfl
lemma semigroup_apply (T : Matrix X X ℝ) (t : ℝ) (f : X → ℝ) (x : X) :
    semigroup T t f x =
      Real.exp (-t) * ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * stepIter T n f x := rfl

private lemma hasSum_semigroup_inner [DecidableEq X] (T : Matrix X X ℝ) (t : ℝ) (f : X → ℝ)
    (x : X) : HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * stepIter T n f x)
      (Real.exp t * (NormedSpace.exp (t • (T - (1 : Matrix X X ℝ))) *ᵥ f) x) := by
  have hrow (y : X) : HasSum
      (fun n : ℕ ↦ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ((T ^ n) x y * f y))
      (NormedSpace.exp (t • (T - (1 : Matrix X X ℝ))) x y * f y) :=
    ((T.hasSum_exp_smul_sub_one_apply t x y).mul_right (f y)).congr_fun fun _ ↦ by ring
  have hsum := (hasSum_sum fun y (_ : y ∈ Finset.univ) ↦ hrow y).mul_left (Real.exp t)
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change HasSum _ (Real.exp t * ∑ y : X, NormedSpace.exp (t • (T - 1)) x y * f y)
  refine hsum.congr_fun fun n ↦ ?_
  simp only [stepIter_eq_pow_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    calc (t ^ n / (n.factorial : ℝ)) * ((T ^ n) x y * f y)
        = (Real.exp t * Real.exp (-t)) *
            ((t ^ n / (n.factorial : ℝ)) * ((T ^ n) x y * f y)) := by rw [hexp, one_mul]
      _ = Real.exp t * (Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ((T ^ n) x y * f y)) := by
          ring

/-- Summability of the power series defining `semigroup T t f x`. -/
theorem summable_semigroup_series (T : Matrix X X ℝ) (t : ℝ) (f : X → ℝ) (x : X) :
    Summable fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * stepIter T n f x := by
  classical exact (hasSum_semigroup_inner T t f x).summable
/-- Bridge identifying `semigroup T t f` with `(NormedSpace.exp (t • (T - 1))) *ᵥ f`. -/
theorem semigroup_eq_exp_sub_one_mulVec [DecidableEq X] (T : Matrix X X ℝ) (t : ℝ) (f : X → ℝ) :
    semigroup T t f = NormedSpace.exp (t • (T - (1 : Matrix X X ℝ))) *ᵥ f := by
  ext x; rw [semigroup_apply, (hasSum_semigroup_inner T t f x).tsum_eq, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]
/-- Pointwise bridge identifying `semigroup T t f x` with `(exp (t • (T - 1)) *ᵥ f) x`. -/
theorem semigroup_eq_exp_sub_one_mulVec_apply [DecidableEq X] (T : Matrix X X ℝ) (t : ℝ)
    (f : X → ℝ) (x : X) :
    semigroup T t f x = (NormedSpace.exp (t • (T - (1 : Matrix X X ℝ))) *ᵥ f) x :=
  congrFun (semigroup_eq_exp_sub_one_mulVec T t f) x
/-- Bridge identifying `semigroup T t f` with `ProbabilityTheory.poissonSemigroup hT.toKernel t f`.
-/
theorem semigroup_eq_poissonSemigroup [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (t : ℝ)
    (f : X → ℝ) : semigroup T t f = poissonSemigroup hT.toKernel t f := by
  have := hT.isMarkovKernel_toKernel
  rw [poissonSemigroup_eq_mulVec_exp, hT.rateOneGenerator_toKernel, semigroup_eq_exp_sub_one_mulVec]

@[simp] theorem semigroup_zero (T : Matrix X X ℝ) (f : X → ℝ) : semigroup T 0 f = f := by
  classical rw [semigroup_eq_exp_sub_one_mulVec, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
/-- Constant functions are preserved by `semigroup T t` for row-stochastic `T`. -/
theorem semigroup_const {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (t : ℝ) (c : ℝ) :
    semigroup T t (fun _ ↦ c) = fun _ ↦ c := by
  ext x; rw [semigroup_apply]; simp_rw [stepIter_const hT _ c x]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t).mul_right c
  rw [← Real.exp_eq_exp_ℝ] at h1
  have hexp : HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * c) (Real.exp t * c) :=
    h1.congr_fun fun n ↦ by simp only [smul_eq_mul]; ring
  rw [hexp.tsum_eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
/-- Additivity of `semigroup T t` in the observable. -/
theorem semigroup_add_fun (T : Matrix X X ℝ) (t : ℝ) (f g : X → ℝ) :
    semigroup T t (f + g) = semigroup T t f + semigroup T t g := by
  classical simp only [semigroup_eq_exp_sub_one_mulVec, Matrix.mulVec_add]
/-- Scalar homogeneity of `semigroup T t`. -/
theorem semigroup_smul (T : Matrix X X ℝ) (t : ℝ) (c : ℝ) (f : X → ℝ) :
    semigroup T t (c • f) = c • semigroup T t f := by
  classical simp only [semigroup_eq_exp_sub_one_mulVec, Matrix.mulVec_smul]
/-- Subtraction linearity of `semigroup T t`. -/
theorem semigroup_sub (T : Matrix X X ℝ) (t : ℝ) (f g : X → ℝ) :
    semigroup T t (f - g) = semigroup T t f - semigroup T t g := by
  classical simp only [semigroup_eq_exp_sub_one_mulVec, Matrix.mulVec_sub]
/-- Nonnegativity preservation for `semigroup T t` when `0 ≤ T` and `0 ≤ t`. -/
theorem semigroup_nonneg {T : Matrix X X ℝ} (hT : ∀ x y, 0 ≤ T x y) {t : ℝ} (ht : 0 ≤ t)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ semigroup T t f x :=
  mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun n ↦
    mul_nonneg (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)) (stepIter_nonneg hT n hf x))
/-- Monotonicity of `semigroup T t` when `0 ≤ T` and `0 ≤ t`. -/
theorem semigroup_mono {T : Matrix X X ℝ} (hT : ∀ x y, 0 ≤ T x y) {t : ℝ} (ht : 0 ≤ t)
    {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x) (x : X) : semigroup T t f x ≤ semigroup T t g x := by
  have h := semigroup_nonneg hT ht (f := g - f) (fun z ↦ sub_nonneg.mpr (hfg z)) x
  rwa [semigroup_sub, Pi.sub_apply, sub_nonneg] at h
/-- Zero-jump lower bound `e^{-t} f(x) ≤ (P_t f)(x)` for `0 ≤ t` and `0 ≤ f`. -/
theorem exp_neg_mul_le_semigroup {T : Matrix X X ℝ} (hT : ∀ x y, 0 ≤ T x y) {t : ℝ} (ht : 0 ≤ t)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) : Real.exp (-t) * f x ≤ semigroup T t f x := by
  rw [semigroup_apply]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  simpa using (summable_semigroup_series T t f x).le_tsum 0 fun n _ ↦
    mul_nonneg (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)) (stepIter_nonneg hT n hf x)

/-- Strict positivity preservation: if `0 ≤ t` and `∀ x, 0 < f x`, then `0 < semigroup T t f x`. -/
theorem semigroup_pos_of_pos {T : Matrix X X ℝ} (hT : ∀ x y, 0 ≤ T x y) {t : ℝ} (ht : 0 ≤ t)
    {f : X → ℝ} (hf : ∀ x, 0 < f x) (x : X) : 0 < semigroup T t f x :=
  (mul_pos (Real.exp_pos _) (hf x)).trans_le
    (exp_neg_mul_le_semigroup hT ht (fun z ↦ (hf z).le) x)

/-- Continuous-time semigroup composition law `P_{s + t} f = P_s (P_t f)` for all `s, t : ℝ`. -/
theorem semigroup_add (T : Matrix X X ℝ) (s t : ℝ) (f : X → ℝ) :
    semigroup T (s + t) f = semigroup T s (semigroup T t f) := by
  classical simp only [semigroup_eq_exp_sub_one_mulVec, Matrix.exp_add_smul, Matrix.mulVec_mulVec]

private lemma generator_eq_sub_one_mulVec [DecidableEq X] {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (g : X → ℝ) : generator T g = (T - (1 : Matrix X X ℝ)) *ᵥ g := by
  ext x; rw [generator_eq_sub hT, Matrix.sub_mulVec, Matrix.one_mulVec]; rfl

/-- Commutation `𝓛 (P_t f) = P_t (𝓛 f)` for row-stochastic `T`. -/
theorem generator_semigroup_comm {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (t : ℝ)
    (f : X → ℝ) : generator T (semigroup T t f) = semigroup T t (generator T f) := by
  classical
  rw [generator_eq_sub_one_mulVec hT, semigroup_eq_exp_sub_one_mulVec,
    semigroup_eq_exp_sub_one_mulVec, generator_eq_sub_one_mulVec hT,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.exp_smul_mul_self]

/-- Backward Kolmogorov derivative `d/ds (P_s f)(x)|_{s=t} = (𝓛 P_t f)(x)` for row-stochastic `T`.
-/
theorem hasDerivAt_semigroup {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (t : ℝ) (f : X → ℝ)
    (x : X) : HasDerivAt (fun s ↦ semigroup T s f x) (generator T (semigroup T t f) x) t := by
  classical
  let Q : Matrix X X ℝ := T - 1
  have hmat := Matrix.hasDerivAt_exp_smul_left Q t
  have hentry (y : X) : HasDerivAt (fun s ↦ NormedSpace.exp (s • Q) x y)
      ((Q * NormedSpace.exp (t • Q)) x y) t :=
    HasFDerivAtFilter.of_isLittleOTVS ((hmat.isLittleOTVS.proj x).proj y)
  have hsum := HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) ↦ (hentry y).mul_const (f y)
  have hfn : (fun s ↦ ∑ y : X, NormedSpace.exp (s • Q) x y * f y) = fun s ↦ semigroup T s f x :=
    funext fun s ↦ (semigroup_eq_exp_sub_one_mulVec_apply T s f x).symm
  have hval : (∑ y : X, (Q * NormedSpace.exp (t • Q)) x y * f y) =
      generator T (semigroup T t f) x := by
    change ((Q * NormedSpace.exp (t • Q)) *ᵥ f) x = _
    rw [← Matrix.mulVec_mulVec, ← semigroup_eq_exp_sub_one_mulVec, generator_eq_sub_one_mulVec hT]
  rwa [hfn, hval] at hsum

/-- Forward Kolmogorov derivative `d/ds (P_s f)(x)|_{s=t} = (P_t 𝓛 f)(x)` for row-stochastic `T`.
-/
theorem hasDerivAt_semigroup' {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (t : ℝ) (f : X → ℝ)
    (x : X) : HasDerivAt (fun s ↦ semigroup T s f x) (semigroup T t (generator T f) x) t := by
  rw [← generator_semigroup_comm hT t f]; exact hasDerivAt_semigroup hT t f x

end GeneratorAndSemigroup

/-! ### 3. Carré du champ, expectation, Dirichlet form, and entropy -/

section CarreDuChampDirichletEntropy
variable {X : Type*} [Fintype X]

/-- Bilinear carré du champ $\Gamma(f, g)(x) = \frac{1}{2} \sum_y T(x, y)(f(y)-f(x))(g(y)-g(x))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def carreDuChampBilin (T : Matrix X X ℝ) (f g : X → ℝ) (x : X) : ℝ :=
  (1 / 2 : ℝ) * ∑ y : X, T x y * (f y - f x) * (g y - g x)
lemma carreDuChampBilin_def (T : Matrix X X ℝ) (f g : X → ℝ) :
    carreDuChampBilin T f g =
      fun x ↦ (1 / 2 : ℝ) * ∑ y : X, T x y * (f y - f x) * (g y - g x) := rfl
@[simp, grind =] lemma carreDuChampBilin_apply (T : Matrix X X ℝ) (f g : X → ℝ) (x : X) :
    carreDuChampBilin T f g x = (1 / 2 : ℝ) * ∑ y : X, T x y * (f y - f x) * (g y - g x) := rfl

/-- Quadratic carré du champ $\Gamma(f)(x) = \Gamma(f, f)(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def carreDuChamp (T : Matrix X X ℝ) (f : X → ℝ) (x : X) : ℝ :=
  carreDuChampBilin T f f x
lemma carreDuChamp_def (T : Matrix X X ℝ) (f : X → ℝ) :
    carreDuChamp T f = carreDuChampBilin T f f := rfl
@[simp, grind =] lemma carreDuChamp_apply (T : Matrix X X ℝ) (f : X → ℝ) (x : X) :
    carreDuChamp T f x = (1 / 2 : ℝ) * ∑ y : X, T x y * (f y - f x) ^ 2 := by
  simp only [carreDuChamp, carreDuChampBilin_apply]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

lemma carreDuChampBilin_symm (T : Matrix X X ℝ) (f g : X → ℝ) :
    carreDuChampBilin T f g = carreDuChampBilin T g f := by
  ext x; simp only [carreDuChampBilin_apply]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
lemma carreDuChampBilin_add_left (T : Matrix X X ℝ) (f₁ f₂ g : X → ℝ) :
    carreDuChampBilin T (f₁ + f₂) g = carreDuChampBilin T f₁ g + carreDuChampBilin T f₂ g := by
  ext x; simp only [carreDuChampBilin_apply, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
lemma carreDuChampBilin_add_right (T : Matrix X X ℝ) (f g₁ g₂ : X → ℝ) :
    carreDuChampBilin T f (g₁ + g₂) = carreDuChampBilin T f g₁ + carreDuChampBilin T f g₂ := by
  rw [carreDuChampBilin_symm, carreDuChampBilin_add_left, carreDuChampBilin_symm T g₁,
    carreDuChampBilin_symm T g₂]
lemma carreDuChampBilin_smul_left (T : Matrix X X ℝ) (c : ℝ) (f g : X → ℝ) :
    carreDuChampBilin T (c • f) g = c • carreDuChampBilin T f g := by
  ext x; simp only [carreDuChampBilin_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∑ y : X, T x y * (c * f y - c * f x) * (g y - g x) =
      c * ∑ y : X, T x y * (f y - f x) * (g y - g x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]; ring
lemma carreDuChampBilin_smul_right (T : Matrix X X ℝ) (c : ℝ) (f g : X → ℝ) :
    carreDuChampBilin T f (c • g) = c • carreDuChampBilin T f g := by
  rw [carreDuChampBilin_symm, carreDuChampBilin_smul_left, carreDuChampBilin_symm]
lemma carreDuChampBilin_sub_left (T : Matrix X X ℝ) (f₁ f₂ g : X → ℝ) :
    carreDuChampBilin T (f₁ - f₂) g = carreDuChampBilin T f₁ g - carreDuChampBilin T f₂ g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ f₂, carreDuChampBilin_add_left,
    carreDuChampBilin_smul_left, neg_one_smul, ← sub_eq_add_neg]
lemma carreDuChampBilin_sub_right (T : Matrix X X ℝ) (f g₁ g₂ : X → ℝ) :
    carreDuChampBilin T f (g₁ - g₂) = carreDuChampBilin T f g₁ - carreDuChampBilin T f g₂ := by
  rw [carreDuChampBilin_symm, carreDuChampBilin_sub_left, carreDuChampBilin_symm T g₁,
    carreDuChampBilin_symm T g₂]
@[simp] lemma carreDuChampBilin_const_left (T : Matrix X X ℝ) (c : ℝ) (g : X → ℝ) :
    carreDuChampBilin T (fun _ ↦ c) g = 0 := by ext x; simp [carreDuChampBilin_apply]
@[simp] lemma carreDuChampBilin_const_right (T : Matrix X X ℝ) (f : X → ℝ) (c : ℝ) :
    carreDuChampBilin T f (fun _ ↦ c) = 0 := by
  rw [carreDuChampBilin_symm, carreDuChampBilin_const_left]
@[simp] lemma carreDuChamp_const (T : Matrix X X ℝ) (c : ℝ) :
    carreDuChamp T (fun _ ↦ c) = 0 := by ext x; simp [carreDuChamp_apply]

/-- Pointwise nonnegativity `0 ≤ Γ(f)(x)` when row `x` of `T` is nonnegative. -/
theorem carreDuChamp_nonneg {T : Matrix X X ℝ} {x : X} (hT : ∀ y, 0 ≤ T x y) (f : X → ℝ) :
    0 ≤ carreDuChamp T f x := by
  rw [carreDuChamp_apply]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hT y) (sq_nonneg _))

/-- Pointwise Cauchy–Schwarz $|\Gamma(f, g)(x)| \le \sqrt{\Gamma(f)(x)\,\Gamma(g)(x)}$. -/
theorem abs_carreDuChampBilin_le_sqrt {T : Matrix X X ℝ} {x : X} (hT : ∀ y, 0 ≤ T x y)
    (f g : X → ℝ) :
    |carreDuChampBilin T f g x| ≤ Real.sqrt (carreDuChamp T f x * carreDuChamp T g x) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun y ↦ Real.sqrt (T x y) * (f y - f x)) (fun y ↦ Real.sqrt (T x y) * (g y - g x))
  have hlhs : (∑ y : X, (Real.sqrt (T x y) * (f y - f x)) * (Real.sqrt (T x y) * (g y - g x))) =
      ∑ y : X, T x y * (f y - f x) * (g y - g x) :=
    Finset.sum_congr rfl fun y _ ↦ by
      calc (Real.sqrt (T x y) * (f y - f x)) * (Real.sqrt (T x y) * (g y - g x))
          = (Real.sqrt (T x y) * Real.sqrt (T x y)) * (f y - f x) * (g y - g x) := by ring
        _ = T x y * (f y - f x) * (g y - g x) := by rw [Real.mul_self_sqrt (hT y)]
  have hsq (u : X → ℝ) : (∑ y : X, (Real.sqrt (T x y) * (u y - u x)) ^ 2) =
      ∑ y : X, T x y * (u y - u x) ^ 2 :=
    Finset.sum_congr rfl fun y _ ↦ by rw [mul_pow, Real.sq_sqrt (hT y)]
  rw [hlhs, hsq f, hsq g] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs, carreDuChampBilin_apply, carreDuChamp_apply, carreDuChamp_apply]; nlinarith

/-- Pointwise Jensen bound $(\mathcal{L} f(x))^2 \le 2 \Gamma(f)(x)$ for row-stochastic `T`. -/
theorem sq_generator_le_two_mul_carreDuChamp {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (f : X → ℝ) (x : X) : (generator T f x) ^ 2 ≤ 2 * carreDuChamp T f x := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun y ↦ Real.sqrt (T x y)) (fun y ↦ Real.sqrt (T x y) * (f y - f x))
  have hlhs : (∑ y : X, Real.sqrt (T x y) * (Real.sqrt (T x y) * (f y - f x))) =
      generator T f x := by
    rw [generator_apply]; exact Finset.sum_congr rfl fun y _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hT.nonneg x y)]
  have h1 : (∑ y : X, Real.sqrt (T x y) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (hT.nonneg x _)]; exact hT.row_sum x
  have h2 : (∑ y : X, (Real.sqrt (T x y) * (f y - f x)) ^ 2) = 2 * carreDuChamp T f x := by
    rw [carreDuChamp_apply]; simp_rw [mul_pow, Real.sq_sqrt (hT.nonneg x _)]; ring
  rwa [hlhs, h1, one_mul, h2] at hcs

/-- Stationary expectation $\mathbf{E}_\pi[f] = \sum_{x \in X} \pi(x) f(x)$. -/
@[expose, nolint defsWithUnderscore]
def expectation (π : X → ℝ) (f : X → ℝ) : ℝ := ∑ x : X, π x * f x
lemma expectation_def (π : X → ℝ) : expectation π = fun f ↦ ∑ x : X, π x * f x := rfl
@[simp, grind =] lemma expectation_apply (π : X → ℝ) (f : X → ℝ) :
    expectation π f = ∑ x : X, π x * f x := rfl
lemma expectation_add (π : X → ℝ) (f g : X → ℝ) :
    expectation π (f + g) = expectation π f + expectation π g := by
  simp only [expectation_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma expectation_smul (π : X → ℝ) (c : ℝ) (f : X → ℝ) :
    expectation π (c • f) = c * expectation π f := by
  simp only [expectation_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma expectation_const_mul (π : X → ℝ) (c : ℝ) (f : X → ℝ) :
    expectation π (fun x ↦ c * f x) = c * expectation π f := expectation_smul π c f
lemma expectation_sub (π : X → ℝ) (f g : X → ℝ) :
    expectation π (f - g) = expectation π f - expectation π g := by
  simp only [expectation_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
/-- Expectation of a constant under a probability distribution equals that constant. -/
theorem expectation_const {π : X → ℝ} (hπ : IsProbDist π) (c : ℝ) :
    expectation π (fun _ ↦ c) = c := by
  rw [expectation_apply, ← Finset.sum_mul, hπ.sum_eq_one, one_mul]
/-- Nonnegativity of `expectation π f` for `π ≥ 0` and `f ≥ 0`. -/
theorem expectation_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expectation π f := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (hf x)
/-- Monotonicity of `expectation π` for `π ≥ 0`. -/
theorem expectation_mono {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x) :
    expectation π f ≤ expectation π g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) (hπ x)

/-- Cauchy–Schwarz inequality $|\mathbf{E}_\pi[f g]| \le \sqrt{\mathbf{E}_\pi[f^2]\,
\mathbf{E}_\pi[g^2]}$. -/
theorem abs_expectation_mul_le_sqrt {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) (f g : X → ℝ) :
    |expectation π (fun x ↦ f x * g x)| ≤
      Real.sqrt (expectation π (fun x ↦ f x ^ 2) * expectation π (fun x ↦ g x ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x ↦ Real.sqrt (π x) * f x) (fun x ↦ Real.sqrt (π x) * g x)
  have hlhs : (∑ x : X, (Real.sqrt (π x) * f x) * (Real.sqrt (π x) * g x)) =
      expectation π (fun x ↦ f x * g x) :=
    Finset.sum_congr rfl fun x _ ↦ by
      calc (Real.sqrt (π x) * f x) * (Real.sqrt (π x) * g x)
          = (Real.sqrt (π x) * Real.sqrt (π x)) * (f x * g x) := by ring
        _ = π x * (f x * g x) := by rw [Real.mul_self_sqrt (hπ x)]
  have hsq (u : X → ℝ) : (∑ x : X, (Real.sqrt (π x) * u x) ^ 2) =
      expectation π (fun x ↦ u x ^ 2) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [mul_pow, Real.sq_sqrt (hπ x)]
  rw [hlhs, hsq f, hsq g] at hcs; exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])
/-- Signed Cauchy–Schwarz inequality for `expectation`. -/
theorem expectation_mul_le_sqrt {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) (f g : X → ℝ) :
    expectation π (fun x ↦ f x * g x) ≤
      Real.sqrt (expectation π (fun x ↦ f x ^ 2) * expectation π (fun x ↦ g x ^ 2)) :=
  (le_abs_self _).trans (abs_expectation_mul_le_sqrt hπ f g)

/-- Self-adjointness of `generator T` in $L^2(\pi)$ under detailed balance. -/
theorem expectation_mul_generator_comm {T : Matrix X X ℝ} {π : X → ℝ}
    (hrev : IsReversibleMeasure T π) (f g : X → ℝ) :
    expectation π (fun x ↦ f x * generator T g x) =
      expectation π (fun x ↦ generator T f x * g x) := by
  have hcross : ∑ x : X, ∑ y : X, π x * T x y * (f x * g y) =
      ∑ x : X, ∑ y : X, π x * T x y * (f y * g x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      calc π y * T y x * (f y * g x) = (π y * T y x) * (f y * g x) := by ring
        _ = (π x * T x y) * (f y * g x) := by rw [hrev x y]
        _ = π x * T x y * (f y * g x) := by ring
  have hexp1 : expectation π (fun x ↦ f x * generator T g x) =
      (∑ x : X, ∑ y : X, π x * T x y * (f x * g y)) -
        ∑ x : X, ∑ y : X, π x * T x y * (f x * g x) := by
    simp only [expectation_apply, generator_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp2 : expectation π (fun x ↦ generator T f x * g x) =
      (∑ x : X, ∑ y : X, π x * T x y * (f y * g x)) -
        ∑ x : X, ∑ y : X, π x * T x y * (f x * g x) := by
    simp only [expectation_apply, generator_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp1, hexp2, hcross]

/-- Self-adjointness of `semigroup T t` in $L^2(\pi)$ under detailed balance. -/
theorem expectation_mul_semigroup_comm {T : Matrix X X ℝ} {π : X → ℝ}
    (hrev : IsReversibleMeasure T π) (t : ℝ) (f g : X → ℝ) :
    expectation π (fun x ↦ f x * semigroup T t g x) =
      expectation π (fun x ↦ semigroup T t f x * g x) := by
  classical
  have hexp_rev : IsReversibleMeasure (NormedSpace.exp (t • (T - (1 : Matrix X X ℝ)))) π :=
    fun x y ↦ ((T.hasSum_exp_smul_sub_one_apply t x y).mul_left (π x)).unique
      (((T.hasSum_exp_smul_sub_one_apply t y x).mul_left (π y)).congr_fun fun n ↦ by
        linear_combination Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * hrev.pow n x y)
  simpa only [l2Inner_def, expectation_apply, semigroup_eq_exp_sub_one_mulVec] using
    (l2Inner_mulVec_eq hexp_rev f g).symm

/-- Stationarity invariance $\mathbf{E}_\pi[P_t f] = \mathbf{E}_\pi[f]$ for $\pi$-stationary `T`. -/
theorem expectation_semigroup_of_stationary {T : Matrix X X ℝ} {π : X → ℝ}
    (hstat : IsStationaryMeasure T π) (t : ℝ) (f : X → ℝ) :
    expectation π (semigroup T t f) = expectation π f := by
  classical
  have hexp := Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hstat.vecMul_sub_one_eq_zero t
  calc expectation π (semigroup T t f)
      = π ⬝ᵥ (NormedSpace.exp (t • (T - (1 : Matrix X X ℝ))) *ᵥ f) := by
          rw [← semigroup_eq_exp_sub_one_mulVec]; rfl
    _ = (π ᵥ* NormedSpace.exp (t • (T - (1 : Matrix X X ℝ)))) ⬝ᵥ f :=
          Matrix.dotProduct_mulVec π _ f
    _ = expectation π f := by rw [hexp]; rfl
/-- Stationarity invariance $\mathbf{E}_\pi[P_t f] = \mathbf{E}_\pi[f]$ under reversibility. -/
theorem expectation_semigroup {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : IsStochasticMatrix T) (hrev : IsReversibleMeasure T π) (t : ℝ) (f : X → ℝ) :
    expectation π (semigroup T t f) = expectation π f :=
  expectation_semigroup_of_stationary (hrev.isStationaryMeasure hT) t f

/-- Bilinear Dirichlet form $\mathcal{E}(f, g) = \mathbf{E}_\pi[\Gamma(f, g)]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dirichletForm (T : Matrix X X ℝ) (π : X → ℝ) (f g : X → ℝ) : ℝ :=
  expectation π (carreDuChampBilin T f g)
lemma dirichletForm_def (T : Matrix X X ℝ) (π : X → ℝ) (f g : X → ℝ) :
    dirichletForm T π f g = expectation π (carreDuChampBilin T f g) := rfl
@[simp, grind =] lemma dirichletForm_apply (T : Matrix X X ℝ) (π : X → ℝ) (f g : X → ℝ) :
    dirichletForm T π f g =
      ∑ x : X, π x * ((1 / 2 : ℝ) * ∑ y : X, T x y * (f y - f x) * (g y - g x)) := rfl

/-- Quadratic Dirichlet energy $\mathcal{E}(f) = \mathcal{E}(f, f) = \mathbf{E}_\pi[\Gamma(f)]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dirichletEnergy (T : Matrix X X ℝ) (π : X → ℝ) (f : X → ℝ) : ℝ :=
  dirichletForm T π f f
lemma dirichletEnergy_def (T : Matrix X X ℝ) (π : X → ℝ) (f : X → ℝ) :
    dirichletEnergy T π f = dirichletForm T π f f := rfl
@[simp, grind =] lemma dirichletEnergy_apply (T : Matrix X X ℝ) (π : X → ℝ) (f : X → ℝ) :
    dirichletEnergy T π f = expectation π (carreDuChamp T f) := rfl

lemma dirichletForm_symm (T : Matrix X X ℝ) (π : X → ℝ) (f g : X → ℝ) :
    dirichletForm T π f g = dirichletForm T π g f := by
  rw [dirichletForm_def, dirichletForm_def, carreDuChampBilin_symm]
/-- Nonnegativity of `dirichletEnergy T π f` for nonnegative `T` and `π`. -/
theorem dirichletEnergy_nonneg {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : ∀ x y, 0 ≤ T x y) (hπ : ∀ x, 0 ≤ π x) (f : X → ℝ) : 0 ≤ dirichletEnergy T π f :=
  expectation_nonneg hπ fun x ↦ carreDuChamp_nonneg (hT x) f

/-- Integration by parts $\mathcal{E}(f, g) = -\mathbf{E}_\pi[f\,\mathcal{L} g]$ under detailed
balance. -/
theorem dirichletForm_eq_neg_expectation_mul_generator {T : Matrix X X ℝ} {π : X → ℝ}
    (hrev : IsReversibleMeasure T π) (f g : X → ℝ) :
    dirichletForm T π f g = -expectation π (fun x ↦ f x * generator T g x) := by
  have h1 : -expectation π (fun x ↦ f x * generator T g x) =
      ∑ x : X, ∑ y : X, π x * T x y * f x * (g x - g y) := by
    simp only [expectation_apply, generator_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ x : X, ∑ y : X, π x * T x y * f x * (g x - g y) =
      ∑ x : X, ∑ y : X, π x * T x y * (-f y) * (g x - g y) := by
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      calc π y * T y x * f y * (g y - g x) = (π y * T y x) * f y * (g y - g x) := by ring
        _ = (π x * T x y) * f y * (g y - g x) := by rw [hrev x y]
        _ = π x * T x y * (-f y) * (g x - g y) := by ring
  have hdir : dirichletForm T π f g =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, π x * T x y * (f x - f y) * (g x - g y) := by
    rw [dirichletForm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, mul_comm (π x) (1 / 2 : ℝ), mul_assoc]; congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hadd : (∑ x : X, ∑ y : X, π x * T x y * (f x - f y) * (g x - g y)) =
      (∑ x : X, ∑ y : X, π x * T x y * f x * (g x - g y)) +
        ∑ x : X, ∑ y : X, π x * T x y * (-f y) * (g x - g y) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdir, hadd, ← h2, h1]; ring

/-- Non-reversible generator Dirichlet form
$\mathcal{E}^{\mathrm{gen}}_T(f, g) = -\mathbf{E}_\pi[(\mathcal{L}_T f)\,g]$, which coincides
with $\mathbf{E}_\pi[\Gamma_T(f, g)]$ under detailed balance and gives the genuine entropy
dissipation $-\mathbf{E}_\pi[(\mathcal{L}_T f)\log f]$ for non-reversible stationary chains. -/
@[expose, nolint defsWithUnderscore]
noncomputable def genDirichletForm (T : Matrix X X ℝ) (π : X → ℝ) (f g : X → ℝ) : ℝ :=
  -expectation π (fun x ↦ generator T f x * g x)
lemma genDirichletForm_def (T : Matrix X X ℝ) (π : X → ℝ) (f g : X → ℝ) :
    genDirichletForm T π f g = -expectation π (fun x ↦ generator T f x * g x) := rfl
@[simp, grind =] lemma genDirichletForm_apply (T : Matrix X X ℝ) (π : X → ℝ) (f g : X → ℝ) :
    genDirichletForm T π f g = -∑ x : X, π x * (generator T f x * g x) := rfl

/-- Under detailed balance, `genDirichletForm T π f g = dirichletForm T π f g`. -/
theorem genDirichletForm_eq_dirichletForm_of_reversible {T : Matrix X X ℝ} {π : X → ℝ}
    (hrev : IsReversibleMeasure T π) (f g : X → ℝ) :
    genDirichletForm T π f g = dirichletForm T π f g := by
  rw [genDirichletForm_def, dirichletForm_eq_neg_expectation_mul_generator hrev,
    expectation_mul_generator_comm hrev]

/-- Bridge between `dirichletForm T π f g` and `T.dirichletForm π f g`. -/
theorem dirichletForm_eq_matrix_dirichletForm {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : IsStochasticMatrix T) (hrev : IsReversibleMeasure T π) (f g : X → ℝ) :
    dirichletForm T π f g = T.dirichletForm π f g := by
  rw [dirichletForm_eq_neg_expectation_mul_generator hrev, Matrix.dirichletForm_def, l2Inner_def,
    expectation_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [generator_eq_sub hT]; simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]; ring
/-- Bridge between `dirichletEnergy T π f` and `T.dirichletEnergy π f`. -/
theorem dirichletEnergy_eq_matrix_dirichletEnergy {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : IsStochasticMatrix T) (hrev : IsReversibleMeasure T π) (f : X → ℝ) :
    dirichletEnergy T π f = T.dirichletEnergy π f :=
  dirichletForm_eq_matrix_dirichletForm hT hrev f f
/-- Semigroup self-adjointness inside `dirichletForm`: `𝓔(P_t f, g) = 𝓔(f, P_t g)`. -/
theorem dirichletForm_semigroup_left {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : IsStochasticMatrix T) (hrev : IsReversibleMeasure T π) (t : ℝ) (f g : X → ℝ) :
    dirichletForm T π (semigroup T t f) g = dirichletForm T π f (semigroup T t g) := by
  rw [dirichletForm_eq_neg_expectation_mul_generator hrev,
    dirichletForm_eq_neg_expectation_mul_generator hrev, generator_semigroup_comm hT]; congr 1
  linarith [expectation_mul_semigroup_comm hrev t f (generator T g),
    expectation_mul_generator_comm hrev (semigroup T t f) g]

/-- For an irreducible reversible Markov chain, $\mathcal{E}(f) = 0$ iff $f$ is constant. -/
theorem dirichletEnergy_eq_zero_iff_const {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) (f : X → ℝ) :
    dirichletEnergy T π f = 0 ↔ ∃ c : ℝ, f = fun _ ↦ c := by
  have hpos := prob_pos hT hIrr hπ hrev
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ by subst hc; simp [dirichletEnergy_apply]⟩
  rw [dirichletEnergy_apply, expectation_apply] at h0
  have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_nonneg (hpos x).le (carreDuChamp_nonneg (hT.nonneg x) f)).mp h0
  have hedge : ∀ x y : X, 0 < T x y → f y = f x := fun x y hxy ↦ by
    have hcx : carreDuChamp T f x = 0 :=
      (mul_eq_zero.mp (hrow0 x (Finset.mem_univ x))).resolve_left (hpos x).ne'
    rw [carreDuChamp_apply, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ mul_nonneg (hT.nonneg x z) (sq_nonneg _)] at hcx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hcx y (Finset.mem_univ y))).resolve_left hxy.ne'))
  classical
  obtain ⟨x₀⟩ := hπ.nonempty
  let A : Finset X := Finset.univ.filter fun z ↦ f z = f x₀
  have hAu : A = Finset.univ := by
    by_contra hne
    obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_out_of_isIrreducible hIrr A
      ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, rfl⟩⟩ hne
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b,
      (hedge a b hab).trans (Finset.mem_filter.mp ha).2⟩)
  refine ⟨f x₀, funext fun y ↦ ?_⟩
  have hyA : y ∈ A := by rw [hAu]; exact Finset.mem_univ y
  exact (Finset.mem_filter.mp hyA).2

/-- Nonnegativity of $\mathcal{E}(f, \log f)$ for strictly positive `f`. -/
theorem dirichletForm_log_nonneg {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : ∀ x y, 0 ≤ T x y) (hπ : ∀ x, 0 ≤ π x) {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    0 ≤ dirichletForm T π f (fun x ↦ Real.log (f x)) := by
  refine expectation_nonneg hπ fun x ↦ mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ ↦ ?_)
  have hmul : 0 ≤ (f y - f x) * (Real.log (f y) - Real.log (f x)) := by
    rcases le_total (f x) (f y) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.log_le_log (hf x) hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.log_le_log (hf y) hle))
  calc 0 ≤ T x y * ((f y - f x) * (Real.log (f y) - Real.log (f x))) := mul_nonneg (hT x y) hmul
    _ = T x y * (f y - f x) * (Real.log (f y) - Real.log (f x)) := by ring

/-- For an irreducible reversible Markov chain and `f > 0`, $\mathcal{E}(f, \log f) = 0$ iff $f$
is constant. -/
theorem dirichletForm_log_eq_zero_iff_const {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    dirichletForm T π f (fun x ↦ Real.log (f x)) = 0 ↔ ∃ c : ℝ, f = fun _ ↦ c := by
  have hpos := prob_pos hT hIrr hπ hrev
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ by subst hc; simp⟩
  have hterm_nn (x y : X) : 0 ≤ T x y * (f y - f x) * (Real.log (f y) - Real.log (f x)) := by
    have hmul : 0 ≤ (f y - f x) * (Real.log (f y) - Real.log (f x)) := by
      rcases le_total (f x) (f y) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.log_le_log (hf x) hle))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (Real.log_le_log (hf y) hle))
    calc 0 ≤ T x y * ((f y - f x) * (Real.log (f y) - Real.log (f x))) :=
          mul_nonneg (hT.nonneg x y) hmul
      _ = T x y * (f y - f x) * (Real.log (f y) - Real.log (f x)) := by ring
  have henergy : dirichletEnergy T π f = 0 := by
    rw [dirichletForm_apply] at h0
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hpos x).le (mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ ↦
        hterm_nn x y))).mp h0
    rw [dirichletEnergy_apply, expectation_apply]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hx0 := (mul_eq_zero.mp (hrow0 x (Finset.mem_univ x))).resolve_left (hpos x).ne'
    have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn x y).mp
      ((mul_eq_zero.mp hx0).resolve_left (by norm_num))
    rw [carreDuChamp_apply]
    suffices ∑ y : X, T x y * (f y - f x) ^ 2 = 0 by rw [this, mul_zero, mul_zero]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hxy : 0 < T x y
    · rcases mul_eq_zero.mp (hsum0 y (Finset.mem_univ y)) with h1 | hlog
      · rw [(mul_eq_zero.mp h1).resolve_left hxy.ne']; ring
      · rw [(Real.log_injOn_pos (hf y) (hf x)) (sub_eq_zero.mp hlog)]; ring
    · rw [le_antisymm (not_lt.mp hxy) (hT.nonneg x y), zero_mul]
  exact (dirichletEnergy_eq_zero_iff_const hT hIrr hπ hrev f).mp henergy

/-- Functional entropy $\mathrm{Ent}_\pi(f) = \mathbf{E}_\pi[f \log f] -
\mathbf{E}_\pi[f] \log \mathbf{E}_\pi[f]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def entropy (π : X → ℝ) (f : X → ℝ) : ℝ :=
  expectation π (fun x ↦ f x * Real.log (f x)) - expectation π f * Real.log (expectation π f)
lemma entropy_def (π : X → ℝ) (f : X → ℝ) :
    entropy π f = expectation π (fun x ↦ f x * Real.log (f x)) -
      expectation π f * Real.log (expectation π f) := rfl
lemma entropy_apply (π : X → ℝ) (f : X → ℝ) :
    entropy π f = (∑ x : X, π x * (f x * Real.log (f x))) -
      (∑ x : X, π x * f x) * Real.log (∑ x : X, π x * f x) := rfl

/-- Bridge between `entropy π f` and `MeasureTheory.Measure.entropy` for `hπ.toPMF.toMeasure`. -/
theorem entropy_eq_measure_entropy [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {π : X → ℝ} (hπ : IsProbDist π) (f : X → ℝ) :
    entropy π f = hπ.toPMF.toMeasure.entropy f := by
  have hint (g : X → ℝ) : ∫ x, g x ∂hπ.toPMF.toMeasure = expectation π g := by
    rw [integral_fintype Integrable.of_finite, expectation_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ.nonneg x), smul_eq_mul]
  rw [Measure.entropy_def, hint, hint, entropy_def]

@[simp] theorem entropy_zero (π : X → ℝ) : entropy π 0 = 0 := by simp [entropy_apply]
/-- Constant functions have zero entropy under any probability distribution `π`. -/
theorem entropy_const {π : X → ℝ} (hπ : IsProbDist π) (c : ℝ) :
    entropy π (fun _ ↦ c) = 0 := by
  rw [entropy_def, expectation_const hπ, expectation_const hπ, sub_self]
/-- Nonnegative scalar homogeneity $\mathrm{Ent}_\pi(c f) = c\,\mathrm{Ent}_\pi(f)$ for `0 ≤ c`. -/
theorem entropy_const_mul (π : X → ℝ) {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) :
    entropy π (fun x ↦ c * f x) = c * entropy π f := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [entropy_apply]
  · rw [entropy_def, entropy_def, expectation_const_mul]
    have hfn : (fun x ↦ c * f x * Real.log (c * f x)) =
        (fun x ↦ c * (f x * Real.log (f x))) + fun x ↦ (c * Real.log c) * f x := by
      ext x; dsimp only [Pi.add_apply]
      rcases eq_or_ne (f x) 0 with hfx | hfx
      · simp [hfx]
      · rw [Real.log_mul hc_pos.ne' hfx]; ring
    rw [hfn, expectation_add, expectation_const_mul, expectation_const_mul]
    rcases eq_or_ne (expectation π f) 0 with hm | hm
    · rw [hm]; ring
    · rw [Real.log_mul hc_pos.ne' hm]; ring
/-- Continuity of `f ↦ entropy π f` on `X → ℝ`. -/
theorem continuous_entropy (π : X → ℝ) : Continuous (entropy π) := by
  have hexp : Continuous (expectation π) :=
    continuous_finsetSum Finset.univ fun x _ ↦ continuous_const.mul (continuous_apply x)
  have hterm : Continuous (fun f : X → ℝ ↦ expectation π (fun x ↦ f x * Real.log (f x))) :=
    continuous_finsetSum Finset.univ fun x _ ↦
      continuous_const.mul (Real.continuous_mul_log.comp (continuous_apply x))
  exact hterm.sub (Real.continuous_mul_log.comp hexp)
/-- Nonnegativity of `entropy π f` for `hπ : IsProbDist π` and `∀ x, 0 ≤ f x`. -/
theorem entropy_nonneg {π : X → ℝ} (hπ : IsProbDist π) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ entropy π f := by
  let _ : MeasurableSpace X := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure hπ.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  rw [entropy_eq_measure_entropy hπ f]
  exact Measure.entropy_nonneg (ae_of_all _ hf) Integrable.of_finite Integrable.of_finite
/-- Zero-entropy characterization: for strictly positive `π` and `f ≥ 0`, `entropy π f = 0` iff `f`
is constant. -/
theorem entropy_eq_zero_iff_const {π : X → ℝ} (hπ : IsProbDist π) (hpos : ∀ x, 0 < π x)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : entropy π f = 0 ↔ ∃ c : ℝ, f = fun _ ↦ c := by
  let _ : MeasurableSpace X := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  let μ : Measure X := hπ.toPMF.toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  rw [entropy_eq_measure_entropy hπ f,
    Measure.entropy_eq_zero_iff_ae_eq_integral (ae_of_all _ hf) Integrable.of_finite
      Integrable.of_finite]
  refine ⟨fun hae ↦ ⟨∫ y, f y ∂μ, funext fun x ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ by subst hc; exact ae_of_all _ fun _ ↦ by simp⟩
  by_contra hne
  have h0 : μ {x} = 0 := measure_mono_null
    (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact hne) hae
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), IsProbDist.toPMF_apply,
    ENNReal.ofReal_eq_zero] at h0
  linarith [hpos x]

end CarreDuChampDirichletEntropy

/-! ### 4. Lipschitz constant, cost function, log-chain rules, sparsity, and graph distance -/

section LipConstAndPhi

/-- Transition Lipschitz semi-norm $\mathrm{Lip}_T(g) = \sup\{|g(x) - g(y)| : T(x, y) > 0\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lipConst {X : Type*} (T : Matrix X X ℝ) (g : X → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : X, 0 < T x y ∧ r = |g x - g y|}
lemma lipConst_def {X : Type*} (T : Matrix X X ℝ) (g : X → ℝ) :
    lipConst T g = sSup {r : ℝ | ∃ x y : X, 0 < T x y ∧ r = |g x - g y|} := rfl

@[simp] lemma lipConst_neg {X : Type*} (T : Matrix X X ℝ) (g : X → ℝ) :
    lipConst T (-g) = lipConst T g := by
  rw [lipConst_def, lipConst_def]; congr 1; ext r
  have h (x y : X) : |(-g) x - (-g) y| = |g x - g y| := by
    change |-g x - -g y| = _; rw [neg_sub_neg, abs_sub_comm]
  simp only [Set.mem_ofPred_eq, h]

@[simp] lemma lipConst_add_const {X : Type*} (T : Matrix X X ℝ) (g : X → ℝ) (c : ℝ) :
    lipConst T (fun x ↦ g x + c) = lipConst T g := by
  rw [lipConst_def, lipConst_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, add_sub_add_right_eq_sub]

@[simp] lemma lipConst_sub_const {X : Type*} (T : Matrix X X ℝ) (g : X → ℝ) (c : ℝ) :
    lipConst T (fun x ↦ g x - c) = lipConst T g := by simp [sub_eq_add_neg]

section FiniteLip
variable {X : Type*} [Finite X]

private lemma finite_lipConst_set (T : Matrix X X ℝ) (g : X → ℝ) :
    {r : ℝ | ∃ x y : X, 0 < T x y ∧ r = |g x - g y|}.Finite :=
  ((Set.toFinite (Set.univ : Set (X × X))).image fun p : X × X ↦ |g p.1 - g p.2|).subset
    fun _ ⟨x, y, _, hr⟩ ↦ ⟨(x, y), Set.mem_univ _, hr.symm⟩

/-- Nonnegativity `0 ≤ lipConst T g`. -/
theorem lipConst_nonneg (T : Matrix X X ℝ) (g : X → ℝ) : 0 ≤ lipConst T g := by
  rw [lipConst_def]
  by_cases hne : {r : ℝ | ∃ x y : X, 0 < T x y ∧ r = |g x - g y|}.Nonempty
  · rcases hne with ⟨_, x, y, hxy, rfl⟩
    exact (abs_nonneg _).trans (le_csSup (finite_lipConst_set T g).bddAbove ⟨x, y, hxy, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
/-- Pointwise bound `|g x - g y| ≤ lipConst T g` whenever `0 < T x y`. -/
theorem abs_sub_le_lipConst {T : Matrix X X ℝ} (g : X → ℝ) {x y : X} (hxy : 0 < T x y) :
    |g x - g y| ≤ lipConst T g :=
  le_csSup (finite_lipConst_set T g).bddAbove ⟨x, y, hxy, rfl⟩
/-- Upper-bound characterization of `lipConst T g` for `0 ≤ C`. -/
theorem lipConst_le_iff {T : Matrix X X ℝ} {g : X → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    lipConst T g ≤ C ↔ ∀ x y : X, 0 < T x y → |g x - g y| ≤ C :=
  ⟨fun hle _ _ hxy ↦ (abs_sub_le_lipConst g hxy).trans hle,
    fun hbd ↦ Real.sSup_le (fun _ ⟨x, y, hxy, hr⟩ ↦ hr ▸ hbd x y hxy) hC⟩
@[simp] lemma lipConst_const (T : Matrix X X ℝ) (c : ℝ) : lipConst T (fun _ ↦ c) = 0 :=
  le_antisymm ((lipConst_le_iff le_rfl).mpr fun _ _ _ ↦ by simp) (lipConst_nonneg T _)
/-- Scalar homogeneity `lipConst T (fun x ↦ c * g x) = |c| * lipConst T g`. -/
theorem lipConst_const_mul (T : Matrix X X ℝ) (c : ℝ) (g : X → ℝ) :
    lipConst T (fun x ↦ c * g x) = |c| * lipConst T g := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm ?_ ?_
    · rw [lipConst_le_iff (mul_nonneg (abs_nonneg c) (lipConst_nonneg T g))]
      intro x y hxy; rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_lipConst g hxy) (abs_nonneg c)
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hc_pos, lipConst_le_iff (div_nonneg (lipConst_nonneg T _) hc_pos.le)]
      intro x y hxy; rw [le_div_iff₀' hc_pos, ← abs_mul, mul_sub]
      exact abs_sub_le_lipConst (fun z ↦ c * g z) hxy
/-- Attainment of `lipConst T g` whenever `T` has a positive entry. -/
theorem exists_pos_abs_sub_eq_lipConst {T : Matrix X X ℝ} (hne : ∃ x y : X, 0 < T x y)
    (g : X → ℝ) : ∃ x y : X, 0 < T x y ∧ |g x - g y| = lipConst T g := by
  rcases hne with ⟨x₀, y₀, hxy₀⟩
  have hS : {r : ℝ | ∃ x y : X, 0 < T x y ∧ r = |g x - g y|}.Nonempty :=
    ⟨|g x₀ - g y₀|, x₀, y₀, hxy₀, rfl⟩
  obtain ⟨x, y, hxy, heq⟩ := hS.csSup_mem (finite_lipConst_set T g)
  exact ⟨x, y, hxy, heq.symm⟩

/-- Signed attainment of `lipConst T g` under `T.HasSymmetricSupport`. -/
theorem exists_pos_sub_eq_lipConst {T : Matrix X X ℝ} (hsym : T.HasSymmetricSupport)
    (hne : ∃ x y : X, 0 < T x y) (g : X → ℝ) :
    ∃ x y : X, 0 < T x y ∧ g y - g x = lipConst T g := by
  obtain ⟨x, y, hxy, habs⟩ := exists_pos_abs_sub_eq_lipConst hne g
  rcases le_total (g x) (g y) with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at habs; exact ⟨x, y, hxy, habs⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at habs; exact ⟨y, x, hsym x y hxy, habs⟩

end FiniteLip

/-- Approximate chain-rule cost function $\phi(r) = 4$ at $0$ and $\frac{e^{r/2}+1}{e^{r/2}-1} r$.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def phiCost (r : ℝ) : ℝ :=
  if r = 0 then 4 else (Real.exp (r / 2) + 1) / (Real.exp (r / 2) - 1) * r
lemma phiCost_def (r : ℝ) :
    phiCost r = if r = 0 then 4 else (Real.exp (r / 2) + 1) / (Real.exp (r / 2) - 1) * r := rfl
@[simp] lemma phiCost_zero : phiCost 0 = 4 := by simp [phiCost_def]

private lemma phiCost_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    phiCost r = (Real.exp (r / 2) + 1) / (Real.exp (r / 2) - 1) * r := by
  rw [phiCost_def]; split_ifs with h
  · exact absurd h hr
  · rfl

private lemma two_mul_exp_sub_one_le_mul_exp_add_one {u : ℝ} (hu : 0 ≤ u) :
    2 * (Real.exp u - 1) ≤ u * (Real.exp u + 1) := by
  let F : ℝ → ℝ := fun t ↦ t * (Real.exp t + 1) - 2 * (Real.exp t - 1)
  have hderiv (t : ℝ) : HasDerivAt F (1 + (t - 1) * Real.exp t) t := by
    have hd1 : HasDerivAt (fun s ↦ s * (Real.exp s + 1))
        (1 * (Real.exp t + 1) + t * (Real.exp t + 0)) t :=
      (hasDerivAt_id t).mul ((Real.hasDerivAt_exp t).add (hasDerivAt_const t 1))
    have hd2 : HasDerivAt (fun s ↦ 2 * (Real.exp s - 1)) (2 * (Real.exp t - 0)) t :=
      ((Real.hasDerivAt_exp t).sub (hasDerivAt_const t 1)).const_mul 2
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hnn (t : ℝ) : 0 ≤ 1 + (t - 1) * Real.exp t := by
    have h2 : 0 ≤ Real.exp t * (Real.exp (-t) - (1 - t)) :=
      mul_nonneg (Real.exp_nonneg t) (by linarith [Real.add_one_le_exp (-t)])
    have hexp : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show Real.exp t * (Real.exp (-t) - (1 - t)) = 1 + (t - 1) * Real.exp t by
      calc Real.exp t * (Real.exp (-t) - (1 - t))
          = Real.exp t * Real.exp (-t) + (t - 1) * Real.exp t := by ring
        _ = 1 + (t - 1) * Real.exp t := by rw [hexp]]
  have hmono : Monotone F := monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt)
    fun t ↦ by rw [(hderiv t).deriv]; exact hnn t
  have h0 : F 0 ≤ F u := hmono hu
  dsimp only [F] at h0; simp only [Real.exp_zero, zero_mul, sub_self, mul_zero] at h0; linarith

/-- Lower bound `4 ≤ phiCost r` for all `0 ≤ r`. -/
theorem four_le_phiCost {r : ℝ} (hr : 0 ≤ r) : 4 ≤ phiCost r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · rw [phiCost_of_ne_zero hr_pos.ne', div_mul_eq_mul_div,
      le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))]
    linarith [two_mul_exp_sub_one_le_mul_exp_add_one (u := r / 2) (by linarith)]

private lemma two_mul_le_exp_sub_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    2 * u ≤ Real.exp u - Real.exp (-u) := by
  let G : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hderiv (t : ℝ) : HasDerivAt G (Real.exp t + Real.exp (-t) - 2) t := by
    have hd2 : HasDerivAt (fun s ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have hd3 : HasDerivAt (fun s ↦ 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
    exact (((Real.hasDerivAt_exp t).sub hd2).sub hd3).congr_deriv (by ring)
  have hnn (t : ℝ) : 0 ≤ Real.exp t + Real.exp (-t) - 2 := by
    have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
    have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hmono : Monotone G := monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt)
    fun t ↦ by rw [(hderiv t).deriv]; exact hnn t
  have h0 : G 0 ≤ G u := hmono hu
  dsimp only [G] at h0; simp only [neg_zero, Real.exp_zero, sub_self, mul_zero] at h0; linarith

/-- Monotonicity of `phiCost` on `[0, ∞)`. -/
theorem phiCost_monotoneOn : MonotoneOn phiCost (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | ha_pos
  · rw [phiCost_zero]; exact four_le_phiCost hb
  · have hb_pos : 0 < b := ha_pos.trans_le hab
    let H : ℝ → ℝ := fun u ↦ 2 * u * (Real.exp u + 1) / (Real.exp u - 1)
    have hH (r : ℝ) (hr : 0 < r) : phiCost r = H (r / 2) := by
      rw [phiCost_of_ne_zero hr.ne']; dsimp only [H]; ring
    rw [hH a ha_pos, hH b hb_pos]
    have hdiff (u : ℝ) (hu : u ∈ Set.Icc (a / 2) (b / 2)) :
        HasDerivAt H ((2 * (Real.exp (2 * u) - 1 - 2 * u * Real.exp u)) /
          (Real.exp u - 1) ^ 2) u := by
      have hden_ne : Real.exp u - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (lt_of_lt_of_le (by linarith) hu.1))).ne'
      have hnum : HasDerivAt (fun s ↦ 2 * s * (Real.exp s + 1))
          (2 * 1 * (Real.exp u + 1) + 2 * u * (Real.exp u + 0)) u :=
        ((hasDerivAt_id u).const_mul 2).mul
          ((Real.hasDerivAt_exp u).add (hasDerivAt_const u 1))
      have hden : HasDerivAt (fun s ↦ Real.exp s - 1) (Real.exp u - 0) u :=
        (Real.hasDerivAt_exp u).sub (hasDerivAt_const u 1)
      refine (hnum.div hden hden_ne).congr_deriv ?_
      rw [show 2 * u = u + u by ring, Real.exp_add]; ring
    have hmono : MonotoneOn H (Set.Icc (a / 2) (b / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (a / 2) (b / 2))
        (fun u hu ↦ (hdiff u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hdiff u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        fun u hu ↦ ?_
      have hu_mem := interior_subset hu
      rw [(hdiff u hu_mem).deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right
        (two_mul_le_exp_sub_exp_neg (u := u) (by linarith [hu_mem.1])) (Real.exp_nonneg u)
      have h2u : Real.exp u * Real.exp u = Real.exp (2 * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have hneg : Real.exp (-u) * Real.exp u = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith
    exact hmono (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
      (by linarith)
/-- Antitonicity of `r ↦ phiCost r / r` on `(0, ∞)`. -/
theorem phiCost_div_antitoneOn : AntitoneOn (fun r ↦ phiCost r / r) (Set.Ioi 0) := by
  intro a ha b hb hab; dsimp only
  have ha_pos : 0 < a := ha; have hb_pos : 0 < b := hb
  have hrew (r : ℝ) (hr : 0 < r) : phiCost r / r = 1 + 2 / (Real.exp (r / 2) - 1) := by
    have hden : Real.exp (r / 2) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))).ne'
    rw [phiCost_of_ne_zero hr.ne', mul_div_cancel_right₀ _ hr.ne']; field_simp [hden]; ring
  rw [hrew a ha_pos, hrew b hb_pos]
  have hda : 0 < Real.exp (a / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hle : Real.exp (a / 2) - 1 ≤ Real.exp (b / 2) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) 1
  linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hda hle]

/-- Numerical upper bound $\phi(14 \log d) \le 15 \log d$ for every $d \ge 2$. -/
theorem phiCost_fourteen_mul_log_le {d : ℝ} (hd : 2 ≤ d) :
    phiCost (14 * Real.log d) ≤ 15 * Real.log d := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogd : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd
  have hr2_pos : 0 < 14 * Real.log 2 := by linarith
  have hrd_pos : 0 < 14 * Real.log d := by linarith
  have hant : phiCost (14 * Real.log d) / (14 * Real.log d) ≤
      phiCost (14 * Real.log 2) / (14 * Real.log 2) :=
    phiCost_div_antitoneOn hr2_pos hrd_pos (by linarith)
  have hexp128 : Real.exp (14 * Real.log 2 / 2) = 128 := by
    have h7 : 14 * Real.log 2 / 2 = Real.log ((2 : ℝ) ^ (7 : ℕ)) := by
      rw [Real.log_pow]; push_cast; ring
    rw [h7, Real.exp_log (by positivity)]; norm_num
  have hval : phiCost (14 * Real.log 2) / (14 * Real.log 2) = 129 / 127 := by
    rw [phiCost_of_ne_zero hr2_pos.ne', mul_div_cancel_right₀ _ hr2_pos.ne', hexp128]; norm_num
  rw [hval, div_le_iff₀ hrd_pos] at hant; linarith

private lemma mul_log_sub_eq_phiCost_mul_sq_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) * (Real.log b - Real.log a) =
      phiCost |Real.log a - Real.log b| * (Real.sqrt b - Real.sqrt a) ^ 2 := by
  have haux (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) :
      (v - u) * (Real.log v - Real.log u) =
        phiCost (Real.log v - Real.log u) * (Real.sqrt v - Real.sqrt u) ^ 2 := by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · set r := Real.log v - Real.log u
      have hr_pos : 0 < r := sub_pos.mpr (Real.log_lt_log hu hlt)
      have hv_eq : v = u * Real.exp r := by
        dsimp only [r]
        rw [Real.exp_sub, Real.exp_log (hu.trans hlt), Real.exp_log hu, mul_div_cancel₀ _ hu.ne']
      have hexp2 : Real.exp r = Real.exp (r / 2) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsqrt_exp : Real.sqrt (Real.exp r) = Real.exp (r / 2) :=
        (Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg r) (Real.exp_nonneg _)).mpr hexp2
      have hsq : (Real.sqrt v - Real.sqrt u) ^ 2 = u * (Real.exp (r / 2) - 1) ^ 2 := by
        rw [hv_eq, Real.sqrt_mul hu.le, hsqrt_exp]
        calc (Real.sqrt u * Real.exp (r / 2) - Real.sqrt u) ^ 2
            = Real.sqrt u ^ 2 * (Real.exp (r / 2) - 1) ^ 2 := by ring
          _ = u * (Real.exp (r / 2) - 1) ^ 2 := by rw [Real.sq_sqrt hu.le]
      have hden : Real.exp (r / 2) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))).ne'
      rw [phiCost_of_ne_zero hr_pos.ne', hsq]
      calc (v - u) * r = u * (Real.exp (r / 2) ^ 2 - 1) * r := by rw [hv_eq, hexp2]; ring
        _ = (Real.exp (r / 2) + 1) / (Real.exp (r / 2) - 1) * r *
              (u * (Real.exp (r / 2) - 1) ^ 2) := by field_simp [hden]; ring
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab))]
    exact haux a b ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hba))]
    linarith [haux b a hb hba,
      show (b - a) * (Real.log b - Real.log a) = (a - b) * (Real.log a - Real.log b) by ring,
      show (Real.sqrt b - Real.sqrt a) ^ 2 = (Real.sqrt a - Real.sqrt b) ^ 2 by ring]

end LipConstAndPhi

section ChainRuleSparsityGraph

/-- Sparsity parameter $d = \sup\{1 / T(x, y) : T(x, y) > 0\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sparsityParam {X : Type*} (T : Matrix X X ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : X, 0 < T x y ∧ r = 1 / T x y}
lemma sparsityParam_def {X : Type*} (T : Matrix X X ℝ) :
    sparsityParam T = sSup {r : ℝ | ∃ x y : X, 0 < T x y ∧ r = 1 / T x y} := rfl

section FiniteSparsity
variable {X : Type*} [Finite X]

private lemma finite_sparsityParam_set (T : Matrix X X ℝ) :
    {r : ℝ | ∃ x y : X, 0 < T x y ∧ r = 1 / T x y}.Finite :=
  ((Set.toFinite (Set.univ : Set (X × X))).image fun p : X × X ↦ 1 / T p.1 p.2).subset
    fun _ ⟨x, y, _, hr⟩ ↦ ⟨(x, y), Set.mem_univ _, hr.symm⟩

/-- Pointwise bound `1 / T x y ≤ sparsityParam T` whenever `0 < T x y`. -/
theorem one_div_le_sparsityParam_of_pos {T : Matrix X X ℝ} {x y : X} (hxy : 0 < T x y) :
    1 / T x y ≤ sparsityParam T :=
  le_csSup (finite_sparsityParam_set T).bddAbove ⟨x, y, hxy, rfl⟩
/-- Attainment of `sparsityParam T` when `T` has a positive entry. -/
theorem exists_pos_one_div_eq_sparsityParam {T : Matrix X X ℝ} (hne : ∃ x y : X, 0 < T x y) :
    ∃ x y : X, 0 < T x y ∧ 1 / T x y = sparsityParam T := by
  rcases hne with ⟨x₀, y₀, hxy₀⟩
  have hS : {r : ℝ | ∃ x y : X, 0 < T x y ∧ r = 1 / T x y}.Nonempty :=
    ⟨1 / T x₀ y₀, x₀, y₀, hxy₀, rfl⟩
  obtain ⟨x, y, hxy, heq⟩ := hS.csSup_mem (finite_sparsityParam_set T)
  exact ⟨x, y, hxy, heq.symm⟩
/-- Lower bound `(sparsityParam T)⁻¹ ≤ T x y` for every positive entry `0 < T x y`. -/
theorem inv_sparsityParam_le_of_pos {T : Matrix X X ℝ} {x y : X} (hxy : 0 < T x y) :
    (sparsityParam T)⁻¹ ≤ T x y := by
  have hsp : 0 < sparsityParam T :=
    (div_pos zero_lt_one hxy).trans_le (one_div_le_sparsityParam_of_pos hxy)
  have h := one_div_le_sparsityParam_of_pos hxy; rw [one_div] at h
  exact (inv_le_comm₀ hsp hxy).mpr h

end FiniteSparsity

variable {X : Type*} [Fintype X]

/-- Pointwise lower discrete log-chain rule $4 \Gamma(\sqrt{f})(x) \le \Gamma(f, \log f)(x)$. -/
theorem four_mul_carreDuChamp_sqrt_le {T : Matrix X X ℝ} {x : X} (hT : ∀ y, 0 ≤ T x y)
    {f : X → ℝ} (hf : ∀ y, 0 < f y) :
    4 * carreDuChamp T (fun y ↦ Real.sqrt (f y)) x ≤
      carreDuChampBilin T f (fun y ↦ Real.log (f y)) x := by
  rw [carreDuChamp_apply, carreDuChampBilin_apply, ← mul_assoc,
    mul_comm 4 (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by norm_num)
  have hle : 4 * (Real.sqrt (f y) - Real.sqrt (f x)) ^ 2 ≤
      (f y - f x) * (Real.log (f y) - Real.log (f x)) := by
    rw [mul_log_sub_eq_phiCost_mul_sq_sqrt (hf x) (hf y)]
    exact mul_le_mul_of_nonneg_right (four_le_phiCost (abs_nonneg _)) (sq_nonneg _)
  calc 4 * (T x y * (Real.sqrt (f y) - Real.sqrt (f x)) ^ 2)
      = T x y * (4 * (Real.sqrt (f y) - Real.sqrt (f x)) ^ 2) := by ring
    _ ≤ T x y * ((f y - f x) * (Real.log (f y) - Real.log (f x))) :=
        mul_le_mul_of_nonneg_left hle (hT y)
    _ = T x y * (f y - f x) * (Real.log (f y) - Real.log (f x)) := by ring
/-- Integrated lower discrete log-chain rule $4 \mathcal{E}(\sqrt{f}) \le \mathcal{E}(f, \log f)$.
-/
theorem four_mul_dirichletEnergy_sqrt_le {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : ∀ x y, 0 ≤ T x y) (hπ : ∀ x, 0 ≤ π x) {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    4 * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) ≤
      dirichletForm T π f (fun x ↦ Real.log (f x)) := by
  rw [dirichletEnergy_apply, dirichletForm_def, ← expectation_const_mul]
  exact expectation_mono hπ fun x ↦ four_mul_carreDuChamp_sqrt_le (hT x) hf

/-- Pointwise upper approximate discrete log-chain rule
$\Gamma(f, \log f)(x) \le \phi(\mathrm{Lip}_T(\log f))\,\Gamma(\sqrt{f})(x)$. -/
theorem carreDuChampBilin_log_le_phiCost {T : Matrix X X ℝ} {x : X} (hT : ∀ y, 0 ≤ T x y)
    {f : X → ℝ} (hf : ∀ y, 0 < f y) :
    carreDuChampBilin T f (fun y ↦ Real.log (f y)) x ≤
      phiCost (lipConst T (fun y ↦ Real.log (f y))) *
        carreDuChamp T (fun y ↦ Real.sqrt (f y)) x := by
  rw [carreDuChampBilin_apply, carreDuChamp_apply, mul_left_comm (phiCost _) (1 / 2 : ℝ),
    Finset.mul_sum (a := phiCost _)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  by_cases hpos : 0 < T x y
  · have hphi : phiCost |Real.log (f x) - Real.log (f y)| ≤
        phiCost (lipConst T (fun z ↦ Real.log (f z))) :=
      phiCost_monotoneOn (Set.mem_Ici.mpr (abs_nonneg _))
        (Set.mem_Ici.mpr (lipConst_nonneg T (fun z ↦ Real.log (f z))))
        (abs_sub_le_lipConst (fun z ↦ Real.log (f z)) hpos)
    have hle : (f y - f x) * (Real.log (f y) - Real.log (f x)) ≤
        phiCost (lipConst T (fun z ↦ Real.log (f z))) *
          (Real.sqrt (f y) - Real.sqrt (f x)) ^ 2 := by
      rw [mul_log_sub_eq_phiCost_mul_sq_sqrt (hf x) (hf y)]
      exact mul_le_mul_of_nonneg_right hphi (sq_nonneg _)
    calc T x y * (f y - f x) * (Real.log (f y) - Real.log (f x))
        = T x y * ((f y - f x) * (Real.log (f y) - Real.log (f x))) := by ring
      _ ≤ T x y * (phiCost (lipConst T (fun z ↦ Real.log (f z))) *
            (Real.sqrt (f y) - Real.sqrt (f x)) ^ 2) := mul_le_mul_of_nonneg_left hle (hT y)
      _ = phiCost (lipConst T (fun z ↦ Real.log (f z))) *
            (T x y * (Real.sqrt (f y) - Real.sqrt (f x)) ^ 2) := by ring
  · rw [le_antisymm (not_lt.mp hpos) (hT y)]; simp
/-- Integrated upper approximate discrete log-chain rule
$\mathcal{E}(f, \log f) \le \phi(\mathrm{Lip}_T(\log f))\,\mathcal{E}(\sqrt{f})$. -/
theorem dirichletForm_log_le_phiCost {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : ∀ x y, 0 ≤ T x y) (hπ : ∀ x, 0 ≤ π x) {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    dirichletForm T π f (fun x ↦ Real.log (f x)) ≤
      phiCost (lipConst T (fun y ↦ Real.log (f y))) *
        dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) := by
  rw [dirichletForm_def, dirichletEnergy_apply, ← expectation_const_mul]
  exact expectation_mono hπ fun x ↦ carreDuChampBilin_log_le_phiCost (hT x) hf

/-- Bridge `sparsityParam T = (T.minPosEntry)⁻¹` whenever `T` has a positive entry. -/
theorem sparsityParam_eq_inv_minPosEntry {T : Matrix X X ℝ} (hne : ∃ x y : X, 0 < T x y) :
    sparsityParam T = (T.minPosEntry)⁻¹ := by
  have hmin_pos := Matrix.minPosEntry_pos_of_exists hne
  refine le_antisymm ?_ ?_
  · obtain ⟨x, y, hxy, heq⟩ := exists_pos_one_div_eq_sparsityParam hne
    rw [← heq, one_div]; exact inv_anti₀ hmin_pos (Matrix.minPosEntry_le_of_pos hxy)
  · obtain ⟨x, y, hxy, heq⟩ := Matrix.exists_eq_minPosEntry_of_exists hne
    rw [← heq, ← one_div]; exact one_div_le_sparsityParam_of_pos hxy
/-- Lower bound `1 ≤ sparsityParam T` for row-stochastic `T` on a nonempty state space. -/
theorem one_le_sparsityParam [Nonempty X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) :
    1 ≤ sparsityParam T := by
  obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨y, hy⟩ := exists_pos_entry_row hT x
  have hle1 : T x y ≤ 1 :=
    (Finset.single_le_sum (fun z _ ↦ hT.nonneg x z) (Finset.mem_univ y)).trans_eq (hT.row_sum x)
  exact (one_le_one_div hy hle1).trans (one_div_le_sparsityParam_of_pos hy)

/-- Predicate characterizing a two-state transition matrix with zero diagonal. -/
@[expose, nolint defsWithUnderscore]
def IsTwoStateSwap (T : Matrix X X ℝ) : Prop := Fintype.card X = 2 ∧ ∀ x : X, T x x = 0
lemma isTwoStateSwap_def (T : Matrix X X ℝ) :
    IsTwoStateSwap T = (Fintype.card X = 2 ∧ ∀ x : X, T x x = 0) := rfl
@[simp, grind =] lemma isTwoStateSwap_iff (T : Matrix X X ℝ) :
    IsTwoStateSwap T ↔ Fintype.card X = 2 ∧ ∀ x : X, T x x = 0 := Iff.rfl

/-- Exact classification of `2 ≤ sparsityParam T` for irreducible row-stochastic `T` with symmetric
support. -/
theorem two_le_sparsityParam_iff_of_hasSymmetricSupport [Nonempty X] {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) (hsym : T.HasSymmetricSupport) :
    2 ≤ sparsityParam T ↔ Fintype.card X ≠ 1 ∧ ¬ IsTwoStateSwap T := by
  classical
  refine ⟨fun h2 ↦ ⟨?_, ?_⟩, fun ⟨hcard1, hnotSwap⟩ ↦ ?_⟩
  · intro h1
    obtain ⟨x₀, hx₀⟩ := Fintype.card_eq_one_iff.mp h1
    have hT1 (x y : X) : T x y = 1 := by
      rw [hx₀ x, hx₀ y]; have hrow := hT.row_sum x₀
      rwa [show (Finset.univ : Finset X) = {x₀} by ext z; simp [hx₀ z], Finset.sum_singleton]
        at hrow
    have hex : ∃ x y : X, 0 < T x y := ⟨x₀, x₀, by rw [hT1]; exact zero_lt_one⟩
    obtain ⟨x, y, _, heq⟩ := exists_pos_one_div_eq_sparsityParam hex
    rw [hT1 x y, div_one] at heq; linarith
  · rintro ⟨hcard2, hdiag⟩
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    have huniv : (Finset.univ : Finset X) = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_univ, hcard2, Finset.card_pair hab]
    have hoff (x y : X) (hxy : x ≠ y) : T x y = 1 := by
      have hx : x = a ∨ x = b := by simpa [huniv] using Finset.mem_univ x
      have hy : y = a ∨ y = b := by simpa [huniv] using Finset.mem_univ y
      have hrow := hT.row_sum x; rw [huniv, Finset.sum_pair hab] at hrow
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · linarith [hdiag x]
      · linarith [hdiag x]
      · exact absurd rfl hxy
    have hex : ∃ x y : X, 0 < T x y := ⟨a, b, by rw [hoff a b hab]; exact zero_lt_one⟩
    obtain ⟨x, y, _, heq⟩ := exists_pos_one_div_eq_sparsityParam hex
    have hxy_ne : x ≠ y := fun h ↦ by subst h; linarith [hdiag x]
    rw [hoff x y hxy_ne, div_one] at heq; linarith
  · by_contra! hlt
    have hgt_half (x y : X) (hxy : 0 < T x y) : 1 / 2 < T x y := by
      have h := (one_div_le_sparsityParam_of_pos hxy).trans_lt hlt
      rw [div_lt_iff₀ hxy] at h; linarith
    have huniq (x y z : X) (hxy : 0 < T x y) (hxz : 0 < T x z) : y = z := by
      by_contra hyz
      have hpair : T x y + T x z ≤ ∑ w : X, T x w := by
        rw [← Finset.sum_pair hyz]; exact Finset.sum_le_univ_sum_of_nonneg (hT.nonneg x)
      linarith [hgt_half x y hxy, hgt_half x z hxz, hT.row_sum x]
    have hcard_ge2 : 2 ≤ Fintype.card X := by have := Fintype.card_pos (α := X); omega
    have hdiag0 (x : X) : T x x = 0 := by
      by_contra hne
      have hxx : 0 < T x x := lt_of_le_of_ne (hT.nonneg x x) (Ne.symm hne)
      have hxs : ({x} : Finset X) ≠ Finset.univ := fun hu ↦ by
        have hc := congrArg Finset.card hu; simp at hc; omega
      obtain ⟨u, hu, v, hv, huv⟩ := exists_edge_out_of_isIrreducible hIrr {x} ⟨x, by simp⟩ hxs
      rw [Finset.mem_singleton.mp hu] at huv
      exact hv (Finset.mem_singleton.mpr (huniq x v x huv hxx))
    have hcard_ne2 : Fintype.card X ≠ 2 := fun h2 ↦ hnotSwap ⟨h2, hdiag0⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀, hy₀_pos⟩ := exists_pos_entry_row hT x₀
    have hxy₀ : x₀ ≠ y₀ := fun h ↦ by subst h; linarith [hdiag0 x₀]
    have hyx₀_pos : 0 < T y₀ x₀ := hsym x₀ y₀ hy₀_pos
    let A : Finset X := {x₀, y₀}
    have hAne : A ≠ Finset.univ := fun hu ↦ by
      have hc := congrArg Finset.card hu
      rw [Finset.card_pair hxy₀, Finset.card_univ] at hc; omega
    obtain ⟨a, ha, b, hb, hab_pos⟩ := exists_edge_out_of_isIrreducible hIrr A ⟨x₀, by simp [A]⟩ hAne
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hb (by simp [A, huniq a b y₀ hab_pos hy₀_pos])
    · rw [Finset.mem_singleton.mp ha'] at hab_pos
      exact hb (by simp [A, huniq y₀ b x₀ hab_pos hyx₀_pos])

/-- Exact classification of `2 ≤ sparsityParam T` for an irreducible reversible Markov chain. -/
theorem two_le_sparsityParam_iff {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    2 ≤ sparsityParam T ↔ Fintype.card X ≠ 1 ∧ ¬ IsTwoStateSwap T := by
  have : Nonempty X := hπ.nonempty
  exact two_le_sparsityParam_iff_of_hasSymmetricSupport hT hIrr
    (hasSymmetricSupport_of_reversible hT hIrr hπ hrev)
/-- For an irreducible reversible Markov chain with `3 ≤ Fintype.card X`, `2 ≤ sparsityParam T`. -/
theorem two_le_sparsityParam_of_three_le_card {T : Matrix X X ℝ} {π : X → ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) (hcard : 3 ≤ Fintype.card X) :
    2 ≤ sparsityParam T :=
  (two_le_sparsityParam_iff hT hIrr hπ hrev).mpr ⟨by omega, fun ⟨h2, _⟩ ↦ by omega⟩
/-- For irreducible row-stochastic `T` with `2 ≤ |X|` and a positive diagonal entry, `2 ≤ d`. -/
theorem two_le_sparsityParam_of_diag_pos {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    (hcard : 2 ≤ Fintype.card X) (hdiag : ∃ x : X, 0 < T x x) :
    2 ≤ sparsityParam T := by
  classical
  rcases hdiag with ⟨x, hxx⟩
  have hxs : ({x} : Finset X) ≠ Finset.univ := fun hu ↦ by
    have hc := congrArg Finset.card hu; simp at hc; omega
  obtain ⟨u, hu, y, hy, hxy⟩ := exists_edge_out_of_isIrreducible hIrr {x} ⟨x, by simp⟩ hxs
  rw [Finset.mem_singleton.mp hu] at hxy
  have hyx : x ≠ y := fun h ↦ hy (by simp [h])
  have hsum : T x x + T x y ≤ 1 := by
    calc T x x + T x y = ∑ w ∈ ({x, y} : Finset X), T x w := (Finset.sum_pair hyx).symm
      _ ≤ ∑ w : X, T x w := Finset.sum_le_univ_sum_of_nonneg (hT.nonneg x)
      _ = 1 := hT.row_sum x
  rcases le_total (T x x) (T x y) with hle | hle
  · exact (show 2 ≤ 1 / T x x by rw [le_div_iff₀ hxx]; linarith).trans
      (one_div_le_sparsityParam_of_pos hxx)
  · exact (show 2 ≤ 1 / T x y by rw [le_div_iff₀ hxy]; linarith).trans
      (one_div_le_sparsityParam_of_pos hxy)

/-- Directed transition graph distance $\mathrm{dist}_T(x, y) = \inf\{n \in \mathbb{N} :
T^n(x, y) > 0\}$. -/
@[nolint defsWithUnderscore]
noncomputable def graphDist (T : Matrix X X ℝ) (x y : X) : ℕ := by
  classical exact sInf {n : ℕ | 0 < (T ^ n) x y}
lemma graphDist_def [DecidableEq X] (T : Matrix X X ℝ) (x y : X) :
    graphDist T x y = sInf {n : ℕ | 0 < (T ^ n) x y} := by
  unfold graphDist
  have hd : Classical.decEq X = ‹DecidableEq X› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  exact congrArg (fun d : DecidableEq X ↦ let _ := d; sInf {n : ℕ | 0 < (T ^ n) x y}) hd

/-- Transition graph diameter $\mathrm{diam}_T = \sup\{\mathrm{dist}_T(x, y) : x, y \in X\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def graphDiam (T : Matrix X X ℝ) : ℕ :=
  sSup {d : ℕ | ∃ x y : X, d = graphDist T x y}
lemma graphDiam_def (T : Matrix X X ℝ) :
    graphDiam T = sSup {d : ℕ | ∃ x y : X, d = graphDist T x y} := rfl

@[simp] theorem graphDist_self (T : Matrix X X ℝ) (x : X) : graphDist T x x = 0 := by
  classical rw [graphDist_def]; exact Nat.sInf_eq_zero.mpr (Or.inl (by simp))
/-- For irreducible `T`, `graphDist T x y` is the least `n` with `0 < (T ^ n) x y`. -/
theorem isLeast_graphDist [DecidableEq X] {T : Matrix X X ℝ} (hIrr : T.IsIrreducible) (x y : X) :
    IsLeast {n : ℕ | 0 < (T ^ n) x y} (graphDist T x y) := by
  rw [graphDist_def]
  have hne : {n : ℕ | 0 < (T ^ n) x y}.Nonempty := by
    by_cases hxy : x = y
    · subst hxy; exact ⟨0, by simp⟩
    · obtain ⟨n, _, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr x y
      exact ⟨n, hn⟩
  exact ⟨Nat.sInf_mem hne, fun _ hm ↦ Nat.sInf_le hm⟩
/-- `DecidableEq`-free positivity of `stepIter` at `graphDist T x y` for irreducible `T`. -/
theorem stepIter_graphDist_pos {T : Matrix X X ℝ} (hIrr : T.IsIrreducible) {f : X → ℝ}
    (hf : ∀ z, 0 ≤ f z) {y : X} (hy : 0 < f y) (x : X) :
    0 < stepIter T (graphDist T x y) f x := by
  classical
  rw [stepIter_eq_pow_mulVec, Matrix.mulVec, dotProduct]
  exact (mul_pos (isLeast_graphDist hIrr x y).1 hy).trans_le (Finset.single_le_sum
    (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hIrr.nonneg (graphDist T x y) x z) (hf z))
    (Finset.mem_univ y))
/-- Symmetry `graphDist T x y = graphDist T y x` under nonnegative entries and symmetric support. -/
theorem graphDist_symm {T : Matrix X X ℝ} (hT : ∀ x y, 0 ≤ T x y) (hsym : T.HasSymmetricSupport)
    (x y : X) : graphDist T x y = graphDist T y x := by
  classical rw [graphDist_def, graphDist_def]; congr 1; ext n; exact (hsym.pow hT n).pos_iff x y
/-- One-step edge bound `graphDist T x y ≤ 1` whenever `0 < T x y`. -/
theorem graphDist_le_one_of_pos {T : Matrix X X ℝ} {x y : X} (hxy : 0 < T x y) :
    graphDist T x y ≤ 1 := by classical rw [graphDist_def]; exact Nat.sInf_le (by simpa using hxy)
/-- Triangle inequality for `graphDist T` when `T` is irreducible. -/
theorem graphDist_triangle {T : Matrix X X ℝ} (hIrr : T.IsIrreducible) (x y z : X) :
    graphDist T x z ≤ graphDist T x y + graphDist T y z := by
  classical
  exact (isLeast_graphDist hIrr x z).2
    (Matrix.pow_apply_add_pos_of_pos hIrr.nonneg (isLeast_graphDist hIrr x y).1
      (isLeast_graphDist hIrr y z).1)

private lemma finite_graphDiam_set (T : Matrix X X ℝ) :
    {d : ℕ | ∃ x y : X, d = graphDist T x y}.Finite :=
  ((Set.finite_univ : (Set.univ : Set (X × X)).Finite).image
    fun p : X × X ↦ graphDist T p.1 p.2).subset
    fun _ ⟨x, y, hd⟩ ↦ ⟨(x, y), Set.mem_univ _, hd.symm⟩
/-- Every pairwise distance `graphDist T x y` is bounded above by `graphDiam T`. -/
theorem graphDist_le_graphDiam (T : Matrix X X ℝ) (x y : X) :
    graphDist T x y ≤ graphDiam T :=
  le_csSup (finite_graphDiam_set T).bddAbove ⟨x, y, rfl⟩
/-- Attainment of `graphDiam T` on a nonempty finite state space. -/
theorem exists_graphDist_eq_graphDiam [Nonempty X] (T : Matrix X X ℝ) :
    ∃ x y : X, graphDist T x y = graphDiam T := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : {d : ℕ | ∃ x y : X, d = graphDist T x y}.Nonempty :=
    ⟨0, x₀, x₀, (graphDist_self T x₀).symm⟩
  obtain ⟨x, y, heq⟩ := hne.csSup_mem (finite_graphDiam_set T)
  exact ⟨x, y, heq.symm⟩
/-- Distance from any basepoint `o` is $1$-Lipschitz when `T` is irreducible with symmetric
support. -/
theorem lipConst_graphDist_le_one {T : Matrix X X ℝ} (hIrr : T.IsIrreducible)
    (hsym : T.HasSymmetricSupport) (o : X) :
    lipConst T (fun z ↦ (graphDist T o z : ℝ)) ≤ 1 := by
  rw [lipConst_le_iff zero_le_one]; intro x y hxy
  have h1 : graphDist T o x ≤ graphDist T o y + 1 :=
    (graphDist_triangle hIrr o y x).trans
      (Nat.add_le_add_left (graphDist_le_one_of_pos (hsym x y hxy)) _)
  have h2 : graphDist T o y ≤ graphDist T o x + 1 :=
    (graphDist_triangle hIrr o x y).trans (Nat.add_le_add_left (graphDist_le_one_of_pos hxy) _)
  have hr1 : (graphDist T o x : ℝ) ≤ (graphDist T o y : ℝ) + 1 := by exact_mod_cast h1
  have hr2 : (graphDist T o y : ℝ) ≤ (graphDist T o x : ℝ) + 1 := by exact_mod_cast h2
  rw [abs_le]; exact ⟨by linarith, by linarith⟩
/-- Pathwise Lipschitz bound `|g x - g y| ≤ lipConst T g * graphDist T x y` for irreducible `T`. -/
theorem abs_sub_le_lipConst_mul_graphDist {T : Matrix X X ℝ} (hIrr : T.IsIrreducible)
    (g : X → ℝ) (x y : X) :
    |g x - g y| ≤ lipConst T g * (graphDist T x y : ℝ) := by
  classical
  have hstep : ∀ n : ℕ, ∀ u v : X, 0 < (T ^ n) u v → |g u - g v| ≤ lipConst T g * (n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro u v huv; by_cases h : u = v; · subst h; simp
      · simp [h] at huv
    | succ k ih =>
      intro u v huv; rw [pow_succ', Matrix.mul_apply] at huv
      obtain ⟨w, _, hw⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
        mul_nonneg (hIrr.nonneg u z) (Matrix.pow_apply_nonneg hIrr.nonneg k z v)).mp huv
      have huw : 0 < T u w := by
        by_contra! hle; simp [le_antisymm hle (hIrr.nonneg u w)] at hw
      have hwv : 0 < (T ^ k) w v := by
        by_contra! hle; simp [le_antisymm hle (Matrix.pow_apply_nonneg hIrr.nonneg k w v)] at hw
      calc |g u - g v| ≤ |g u - g w| + |g w - g v| := abs_sub_le (g u) (g w) (g v)
        _ ≤ lipConst T g + lipConst T g * (k : ℝ) :=
            add_le_add (abs_sub_le_lipConst g huw) (ih w v hwv)
        _ = lipConst T g * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  exact hstep (graphDist T x y) x y (isLeast_graphDist hIrr x y).1
/-- Diameter increment bound `g x - g y ≤ lipConst T g * graphDiam T` for irreducible `T`. -/
theorem sub_le_lipConst_mul_graphDiam {T : Matrix X X ℝ} (hIrr : T.IsIrreducible)
    (g : X → ℝ) (x y : X) :
    g x - g y ≤ lipConst T g * (graphDiam T : ℝ) :=
  (le_abs_self _).trans <| (abs_sub_le_lipConst_mul_graphDist hIrr g x y).trans <|
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (graphDist_le_graphDiam T x y)) (lipConst_nonneg T g)

end ChainRuleSparsityGraph

end Papers.arxiv_2503_02793

end

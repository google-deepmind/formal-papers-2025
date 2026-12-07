module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, "Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets", arXiv:2503.23221 (v1),
https://arxiv.org/abs/2503.23221. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

/-!
# Preliminaries: Drawdown Records, Markov Semigroups, and Regime Chains (`arXiv:2503.23221`, §2.1)

Formalizes the foundational objects and preliminaries from Section 2 of
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, *Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets* (`arXiv:2503.23221v1`).

## Main declarations

- **Discrete upper and lower records**: `isUpperRecord`, `isLowerRecord`,
  `isUpperRecord_succ_iff`, `isLowerRecord_succ_iff`.
- **Drifted Brownian motion, maximum drawdown, and record times**: `driftedBrownian`,
  `isGaussian_driftedBrownian`, `maxDrawdown`, `maxDrawdownProcess`, `drawdownRecordTime`,
  `maxDrawdown_zero`, `maxDrawdown_nonneg`, `maxDrawdown_mono`, `maxDrawdown_linear_neg`,
  `maxDrawdown_linear_nonneg`.
- **Markov semigroup, generator, and PDMP jump-kernel condition**: `markovSemigroupOp`,
  `infinitesimalGenerator`, `infinitesimalGenerator_eq_of_hasDerivWithinAt`, `IsNoSelfJumpKernel`.
- **Embedded Markov chain, regime step process, and conservative generator matrix**:
  `IsProbabilityDist`, `IsConservativeGenerator`, `jumpTime`, `regimeProcess`,
  `regimeProcess_eq_of_mem_Ico`, `regimeProcess_zero`, `regimeGenerator`,
  `isConservativeGenerator_regimeGenerator`.

## Source correspondence

- Section 2: upper and lower record inequalities; drifted Brownian motion
  `X(t) = \sigma W(t) + \mu t`; maximum drawdown `D(T; \mu, \sigma)`;
  record occurrence times `T_i`.
- Section 2.1.1: Markov semigroup `P_t f(x)` and infinitesimal generator `\mathcal{U} f(x)`
  (Remark 1); PDMP jump kernel condition `Q(\{x\}; x) = 0`; embedded
  irreducible Markov chain `(J_n)_{n \in \mathbb{N}}` with initial distribution `\pi` and
  transition matrix `Q`; continuous-time regime process
  `\nu_t = \sum_{n \ge 0} J_n \mathbf{1}_{[T_n, T_{n+1})}(t)`; stable conservative generator matrix
  `A = (a_{ij})_{i,j \in K}` (Equation (4)).
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2503_23221

/-! ### 1. Discrete Upper and Lower Records -/

section DiscreteRecords

/-- Time index `n : ℕ` is a **strict upper record** of a discrete time series `X : ℕ → ℝ` when
`X k < X n` for every earlier index `k < n` (in particular `X n > max {X 0, ..., X (n - 1)}` for
`n ≥ 1`). -/
@[expose] def isUpperRecord (X : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ k < n, X k < X n

/-- Definitional unfolding of `isUpperRecord`. -/
theorem isUpperRecord_def (X : ℕ → ℝ) (n : ℕ) :
    isUpperRecord X n = ∀ k < n, X k < X n := rfl

/-- Logical characterization of `isUpperRecord`. -/
@[simp, grind =]
theorem isUpperRecord_iff (X : ℕ → ℝ) (n : ℕ) :
    isUpperRecord X n ↔ ∀ k < n, X k < X n := Iff.rfl

/-- At index `0`, every sequence has an upper record vacuously. -/
theorem isUpperRecord_zero (X : ℕ → ℝ) : isUpperRecord X 0 :=
  fun _ hk ↦ False.elim (Nat.not_lt_zero _ hk)

/-- For `n + 1`, `X (n + 1)` is an upper record iff it strictly exceeds `max {X 0, ..., X n}`. -/
theorem isUpperRecord_succ_iff (X : ℕ → ℝ) (n : ℕ) :
    isUpperRecord X (n + 1) ↔
      (Finset.Icc 0 n).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le n)) X < X (n + 1) := by
  rw [isUpperRecord_iff, Finset.sup'_lt_iff]
  simp

/-- Time index `n : ℕ` is a **strict lower record** of `X : ℕ → ℝ` when `X n < X k` for every
earlier index `k < n` (in particular `X n < min {X 0, ..., X (n - 1)}` for `n ≥ 1`). -/
@[expose] def isLowerRecord (X : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ k < n, X n < X k

/-- Definitional unfolding of `isLowerRecord`. -/
theorem isLowerRecord_def (X : ℕ → ℝ) (n : ℕ) :
    isLowerRecord X n = ∀ k < n, X n < X k := rfl

/-- Logical characterization of `isLowerRecord`. -/
@[simp, grind =]
theorem isLowerRecord_iff (X : ℕ → ℝ) (n : ℕ) :
    isLowerRecord X n ↔ ∀ k < n, X n < X k := Iff.rfl

/-- At index `0`, every sequence has a lower record vacuously. -/
theorem isLowerRecord_zero (X : ℕ → ℝ) : isLowerRecord X 0 :=
  fun _ hk ↦ False.elim (Nat.not_lt_zero _ hk)

/-- For `n + 1`, `X (n + 1)` is a lower record iff it is strictly below `min {X 0, ..., X n}`. -/
theorem isLowerRecord_succ_iff (X : ℕ → ℝ) (n : ℕ) :
    isLowerRecord X (n + 1) ↔
      X (n + 1) < (Finset.Icc 0 n).inf' (Finset.nonempty_Icc.mpr (Nat.zero_le n)) X := by
  rw [isLowerRecord_iff, Finset.lt_inf'_iff]
  simp

end DiscreteRecords

/-! ### 2. Drifted Brownian Motion, Maximum Drawdown, and Record Occurrence Times -/

section MaximumDrawdown

/-- Drifted Brownian motion `X(t) = σ W(t) + μ t` with trend `μ : ℝ` and diffusion parameter
`σ : ℝ`. -/
@[expose] def driftedBrownian {Ω : Type*} (σ μ : ℝ) (W : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  σ * W t ω + μ * t

/-- Definitional unfolding of `driftedBrownian`. -/
theorem driftedBrownian_def {Ω : Type*} (σ μ : ℝ) (W : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    driftedBrownian σ μ W t ω = σ * W t ω + μ * t := rfl

/-- Pointwise evaluation of `driftedBrownian`. -/
@[simp, grind =]
theorem driftedBrownian_apply {Ω : Type*} (σ μ : ℝ) (W : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    driftedBrownian σ μ W t ω = σ * W t ω + μ * t := rfl

/-- On a pre-Brownian motion `W` (`ProbabilityTheory.IsPreBrownianReal W P`), for non-negative
time `t ≥ 0` the drifted Brownian motion `driftedBrownian σ μ (fun u ω ↦ W u.toNNReal ω) t ω` is
Gaussian with mean `μ * t` and variance `σ ^ 2 * t`. -/
theorem isGaussian_driftedBrownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : NNReal → Ω → ℝ} (hW : ProbabilityTheory.IsPreBrownianReal W P)
    (σ μ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ driftedBrownian σ μ (fun u ω' ↦ W u.toNNReal ω') t ω)
      (ProbabilityTheory.gaussianReal (μ * t) (⟨σ ^ 2 * t, by positivity⟩ : NNReal)) P := by
  set t₀ : NNReal := ⟨t, ht⟩
  set v : NNReal := ⟨σ ^ 2 * t, by positivity⟩
  have hlaw : ProbabilityTheory.HasLaw (W t₀) (ProbabilityTheory.gaussianReal 0 t₀) P :=
    hW.hasLaw_eval t₀
  have hmul : ProbabilityTheory.HasLaw (fun x : ℝ ↦ σ * x)
      (ProbabilityTheory.gaussianReal 0 v) (ProbabilityTheory.gaussianReal 0 t₀) := by
    refine ⟨by fun_prop, ?_⟩
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
    rfl
  have hadd : ProbabilityTheory.HasLaw (fun x : ℝ ↦ x + μ * t)
      (ProbabilityTheory.gaussianReal (μ * t) v) (ProbabilityTheory.gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [ProbabilityTheory.gaussianReal_map_add_const, zero_add]
  have hcomp := (hadd.fun_comp hmul).fun_comp hlaw
  refine hcomp.congr (ae_of_all P fun ω ↦ ?_)
  simp only [driftedBrownian_def, Real.toNNReal_of_nonneg ht]
  rfl

/-- **Maximum drawdown** over horizon `T` of a real-valued path `X : ℝ → ℝ` (Equation (1)):
`D(T) = sup_{t ∈ [0, T]} (sup_{s ∈ [0, t]} X(s) - X(t))`. -/
@[expose] noncomputable def maxDrawdown (X : ℝ → ℝ) (T : ℝ) : ℝ :=
  sSup ((fun t ↦ sSup (X '' Set.Icc 0 t) - X t) '' Set.Icc 0 T)

/-- Definitional unfolding of `maxDrawdown`. -/
theorem maxDrawdown_def (X : ℝ → ℝ) (T : ℝ) :
    maxDrawdown X T = sSup ((fun t ↦ sSup (X '' Set.Icc 0 t) - X t) '' Set.Icc 0 T) := rfl

/-- **Maximum drawdown process** `D(T; μ, σ)` of a drifted Brownian motion `σ W(t) + μ t`. -/
@[expose] noncomputable def maxDrawdownProcess {Ω : Type*} (σ μ : ℝ) (W : ℝ → Ω → ℝ) (T : ℝ)
    (ω : Ω) : ℝ :=
  maxDrawdown (fun t ↦ driftedBrownian σ μ W t ω) T

/-- Definitional unfolding of `maxDrawdownProcess`. -/
theorem maxDrawdownProcess_def {Ω : Type*} (σ μ : ℝ) (W : ℝ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    maxDrawdownProcess σ μ W T ω = maxDrawdown (fun t ↦ driftedBrownian σ μ W t ω) T := rfl

/-- Over zero horizon `T = 0`, the maximum drawdown of any path `X` equals `0`. -/
@[simp]
theorem maxDrawdown_zero (X : ℝ → ℝ) : maxDrawdown X 0 = 0 := by
  simp [maxDrawdown_def]

/-- On any bounded interval `[0, t]`, the current drawdown `sup_{s ∈ [0, t]} X(s) - X(t)` is
nonnegative. -/
theorem currentDrawdown_nonneg {X : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hbdd : BddAbove (X '' Set.Icc 0 t)) :
    0 ≤ sSup (X '' Set.Icc 0 t) - X t :=
  sub_nonneg.mpr (le_csSup hbdd (Set.mem_image_of_mem X (Set.right_mem_Icc.mpr ht)))

/-- For any horizon `0 ≤ T` on which the current drawdown is bounded above,
`0 ≤ maxDrawdown X T`. -/
theorem maxDrawdown_nonneg {X : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hbddX : BddAbove (X '' Set.Icc 0 0))
    (hbddD : BddAbove ((fun t ↦ sSup (X '' Set.Icc 0 t) - X t) '' Set.Icc 0 T)) :
    0 ≤ maxDrawdown X T := by
  rw [maxDrawdown_def]
  refine le_trans (currentDrawdown_nonneg le_rfl hbddX) ?_
  exact le_csSup hbddD (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hT))

/-- Monotonicity of `maxDrawdown X` with respect to the horizon `T`: for `0 ≤ T₁ ≤ T₂`,
`maxDrawdown X T₁ ≤ maxDrawdown X T₂` whenever the drawdown process is bounded on `[0, T₂]`. -/
theorem maxDrawdown_mono {X : ℝ → ℝ} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (h12 : T₁ ≤ T₂)
    (hbdd : BddAbove ((fun t ↦ sSup (X '' Set.Icc 0 t) - X t) '' Set.Icc 0 T₂)) :
    maxDrawdown X T₁ ≤ maxDrawdown X T₂ := by
  rw [maxDrawdown_def, maxDrawdown_def]
  refine csSup_le_csSup hbdd ?_ ?_
  · exact ⟨_, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hT₁)⟩
  · exact Set.image_mono (Set.Icc_subset_Icc le_rfl h12)

/-- Exact maximum drawdown for a deterministic downward trend `X(t) = -c * t` (`c ≥ 0`):
`maxDrawdown (fun t ↦ -c * t) T = c * T` for all `T ≥ 0`. -/
theorem maxDrawdown_linear_neg {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) :
    maxDrawdown (fun t ↦ -c * t) T = c * T := by
  rw [maxDrawdown_def]
  have hinner (t : ℝ) (ht : 0 ≤ t) :
      sSup ((fun s : ℝ ↦ -c * s) '' Set.Icc 0 t) - (-c * t) = c * t := by
    have hsup : sSup ((fun s : ℝ ↦ -c * s) '' Set.Icc 0 t) = 0 := by
      refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
        ⟨0, 0, Set.left_mem_Icc.mpr ht, by ring⟩ ?_ ?_
      · rintro y ⟨s, hs, rfl⟩
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hs.1
      · intro w hw
        exact ⟨0, ⟨0, Set.left_mem_Icc.mpr ht, by ring⟩, hw⟩
    linarith
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨c * T, T, Set.right_mem_Icc.mpr hT, hinner T hT⟩ ?_ ?_
  · rintro y ⟨t, ht, rfl⟩
    dsimp only
    rw [hinner t ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 hc
  · intro w hw
    exact ⟨c * T, ⟨T, Set.right_mem_Icc.mpr hT, hinner T hT⟩, hw⟩

/-- Exact maximum drawdown for a deterministic nondecreasing path `X(t) = c * t` (`c ≥ 0`):
`maxDrawdown (fun t ↦ c * t) T = 0` for all `T ≥ 0`. -/
theorem maxDrawdown_linear_nonneg {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) :
    maxDrawdown (fun t ↦ c * t) T = 0 := by
  rw [maxDrawdown_def]
  have hinner (t : ℝ) (ht : 0 ≤ t) :
      sSup ((fun s : ℝ ↦ c * s) '' Set.Icc 0 t) - c * t = 0 := by
    have hsup : sSup ((fun s : ℝ ↦ c * s) '' Set.Icc 0 t) = c * t := by
      refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
        ⟨c * t, t, Set.right_mem_Icc.mpr ht, rfl⟩ ?_ ?_
      · rintro y ⟨s, hs, rfl⟩
        exact mul_le_mul_of_nonneg_left hs.2 hc
      · intro w hw
        exact ⟨c * t, ⟨t, Set.right_mem_Icc.mpr ht, rfl⟩, hw⟩
    linarith
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨0, 0, Set.left_mem_Icc.mpr hT, hinner 0 le_rfl⟩ ?_ ?_
  · rintro y ⟨t, ht, rfl⟩
    dsimp only
    rw [hinner t ht.1]
  · intro w hw
    exact ⟨0, ⟨0, Set.left_mem_Icc.mpr hT, hinner 0 le_rfl⟩, hw⟩

/-- **Record occurrence times** `T_i` of a drawdown trajectory `D : ℝ → ℝ` (Equation (2)):
`T_0 = 0`, and `T_{i+1} = inf { t > 0 : D(t) > D(T_i) ∧ ∃ s > t, D(s) - D(t) = 0 }`. -/
@[expose] noncomputable def drawdownRecordTime (D : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => sInf {t : ℝ | 0 < t ∧ D (drawdownRecordTime D i) < D t ∧ ∃ s > t, D s - D t = 0}

/-- At `i = 0`, `drawdownRecordTime D 0 = 0`. -/
@[simp, grind =]
theorem drawdownRecordTime_zero (D : ℝ → ℝ) : drawdownRecordTime D 0 = 0 := rfl

/-- Recursive unfolding of `drawdownRecordTime D (i + 1)`. -/
theorem drawdownRecordTime_succ (D : ℝ → ℝ) (i : ℕ) :
    drawdownRecordTime D (i + 1) =
      sInf {t : ℝ | 0 < t ∧ D (drawdownRecordTime D i) < D t ∧ ∃ s > t, D s - D t = 0} := rfl

/-- Every record occurrence time `drawdownRecordTime D i` is nonnegative. -/
theorem drawdownRecordTime_nonneg (D : ℝ → ℝ) (i : ℕ) : 0 ≤ drawdownRecordTime D i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [drawdownRecordTime_succ]
    exact Real.sInf_nonneg fun t ht ↦ ht.1.le

/-- When `D` is nondecreasing, the record occurrence times satisfy `T_i ≤ T_{i+1}` whenever the
defining exceedance set at step `i` is nonempty. -/
theorem drawdownRecordTime_le_succ {D : ℝ → ℝ} (hmono : Monotone D) {i : ℕ}
    (hne : {t : ℝ | 0 < t ∧ D (drawdownRecordTime D i) < D t ∧
      ∃ s > t, D s - D t = 0}.Nonempty) :
    drawdownRecordTime D i ≤ drawdownRecordTime D (i + 1) := by
  rw [drawdownRecordTime_succ]
  refine le_csInf hne fun t ht ↦ ?_
  by_contra hlt
  push Not at hlt
  have hle : D t ≤ D (drawdownRecordTime D i) := hmono hlt.le
  exact (not_le_of_gt ht.2.1) hle

end MaximumDrawdown

/-! ### 3. General Markov Semigroup, Infinitesimal Generator, and Jump Kernel Condition -/

section SemigroupAndGenerator

/-- **Markov semigroup** `P_t f(x) = E[f(X_t) | X_0 = x]` induced by a family of transition laws
`P : ℝ → E → Measure E` acting on real-valued observables `f : E → ℝ` (Remark 1). -/
@[expose] noncomputable def markovSemigroupOp {E : Type*} [MeasurableSpace E]
    (P : ℝ → E → Measure E) (t : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f y ∂(P t x)

/-- Definitional unfolding of `markovSemigroupOp`. -/
theorem markovSemigroupOp_def {E : Type*} [MeasurableSpace E]
    (P : ℝ → E → Measure E) (t : ℝ) (f : E → ℝ) (x : E) :
    markovSemigroupOp P t f x = ∫ y, f y ∂(P t x) := rfl

/-- Pointwise evaluation of `markovSemigroupOp`. -/
@[simp, grind =]
theorem markovSemigroupOp_apply {E : Type*} [MeasurableSpace E]
    (P : ℝ → E → Measure E) (t : ℝ) (f : E → ℝ) (x : E) :
    markovSemigroupOp P t f x = ∫ y, f y ∂(P t x) := rfl

/-- **Infinitesimal generator** `U f(x) = lim_{t → 0⁺} (P_t f(x) - f(x)) / t` of a Markov
semigroup `(P_t)_{t ≥ 0}` (Remark 1, Eq. (3)). -/
@[expose] noncomputable def infinitesimalGenerator {E : Type*} (P : ℝ → (E → ℝ) → E → ℝ)
    (f : E → ℝ) (x : E) : ℝ :=
  Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun t ↦ (P t f x - f x) / t)

/-- Definitional unfolding of `infinitesimalGenerator`. -/
theorem infinitesimalGenerator_def {E : Type*} (P : ℝ → (E → ℝ) → E → ℝ)
    (f : E → ℝ) (x : E) :
    infinitesimalGenerator P f x =
      Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun t ↦ (P t f x - f x) / t) := rfl

/-- When `t ↦ P_t f(x)` has right-hand derivative `u` at `t = 0` with `P_0 f(x) = f(x)`, the
infinitesimal generator `(U f)(x)` equals `u`. -/
theorem infinitesimalGenerator_eq_of_hasDerivWithinAt {E : Type*}
    {P : ℝ → (E → ℝ) → E → ℝ} {f : E → ℝ} {x : E} {u : ℝ}
    (h0 : P 0 f x = f x)
    (hderiv : HasDerivWithinAt (fun t ↦ P t f x) u (Set.Ioi 0) 0) :
    infinitesimalGenerator P f x = u := by
  rw [infinitesimalGenerator_def]
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  have hdiff : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := Set.sdiff_singleton_eq_self (by simp)
  rw [hdiff] at hs
  have htend : Filter.Tendsto (fun t : ℝ ↦ (P t f x - f x) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 u) := by
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := ne_of_gt ht
    simp [slope_def_field, h0]
  exact htend.limUnder_eq

/-- PDMP transition kernel non-self-jump condition `Q({x}; x) = 0` (Section 2.1.1). -/
@[expose] def IsNoSelfJumpKernel {E : Type*} [MeasurableSpace E]
    (Q : ProbabilityTheory.Kernel E E) : Prop :=
  ∀ x : E, Q x {x} = 0

/-- Definitional unfolding of `IsNoSelfJumpKernel`. -/
theorem isNoSelfJumpKernel_def {E : Type*} [MeasurableSpace E]
    (Q : ProbabilityTheory.Kernel E E) :
    IsNoSelfJumpKernel Q = ∀ x : E, Q x {x} = 0 := rfl

/-- Logical characterization of `IsNoSelfJumpKernel`. -/
@[simp, grind =]
theorem isNoSelfJumpKernel_iff {E : Type*} [MeasurableSpace E]
    {Q : ProbabilityTheory.Kernel E E} :
    IsNoSelfJumpKernel Q ↔ ∀ x : E, Q x {x} = 0 := Iff.rfl

end SemigroupAndGenerator

/-! ### 4. Finite-State Regime Process and Generator Matrix -/

section RegimeChain

/-- A real weight vector `π : K → ℝ` on a finite state space `K` is a **probability distribution**
if `0 ≤ π i` for every `i` and `∑ i, π i = 1`. -/
@[expose] def IsProbabilityDist {K : Type*} [Fintype K] (π : K → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1

/-- Definitional unfolding of `IsProbabilityDist`. -/
theorem isProbabilityDist_def {K : Type*} [Fintype K] (π : K → ℝ) :
    IsProbabilityDist π = ((∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1) := rfl

/-- Logical characterization of `IsProbabilityDist`. -/
@[simp, grind =]
theorem isProbabilityDist_iff {K : Type*} [Fintype K] {π : K → ℝ} :
    IsProbabilityDist π ↔ (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 := Iff.rfl

/-- Componentwise nonnegativity of a probability distribution. -/
theorem IsProbabilityDist.nonneg {K : Type*} [Fintype K] {π : K → ℝ}
    (hπ : IsProbabilityDist π) (i : K) : 0 ≤ π i := hπ.1 i

/-- Total mass one of a probability distribution. -/
theorem IsProbabilityDist.sum_eq_one {K : Type*} [Fintype K] {π : K → ℝ}
    (hπ : IsProbabilityDist π) : ∑ i, π i = 1 := hπ.2

/-- Every component of a probability distribution is bounded above by `1`. -/
theorem IsProbabilityDist.le_one {K : Type*} [Fintype K] {π : K → ℝ}
    (hπ : IsProbabilityDist π) (i : K) : π i ≤ 1 := by
  rw [← hπ.sum_eq_one]
  exact Finset.single_le_sum (fun j _ ↦ hπ.nonneg j) (Finset.mem_univ i)

/-- A square real matrix `A : Matrix K K ℝ` is a **stable conservative Markov generator**
(continuous-time Q-matrix) if all off-diagonal entries `A i j` (`i ≠ j`) are nonnegative and
every row sums to `0`. -/
@[expose] def IsConservativeGenerator {K : Type*} [Fintype K] (A : Matrix K K ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 0

/-- Definitional unfolding of `IsConservativeGenerator`. -/
theorem isConservativeGenerator_def {K : Type*} [Fintype K] (A : Matrix K K ℝ) :
    IsConservativeGenerator A = ((∀ i j, i ≠ j → 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 0) := rfl

/-- Logical characterization of `IsConservativeGenerator`. -/
@[simp, grind =]
theorem isConservativeGenerator_iff {K : Type*} [Fintype K] {A : Matrix K K ℝ} :
    IsConservativeGenerator A ↔ (∀ i j, i ≠ j → 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 0 := Iff.rfl

/-- Diagonal entries of a conservative generator are nonpositive: `A i i ≤ 0`. -/
theorem IsConservativeGenerator.diag_nonpos {K : Type*} [Fintype K]
    {A : Matrix K K ℝ} (hA : IsConservativeGenerator A) (i : K) : A i i ≤ 0 := by
  classical
  have hsum : A i i + ∑ j ∈ Finset.univ.erase i, A i j = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hA.2 i
  have hoff : 0 ≤ ∑ j ∈ Finset.univ.erase i, A i j :=
    Finset.sum_nonneg fun j hj ↦ hA.1 i j (Finset.ne_of_mem_erase hj).symm
  linarith

/-- **Jump occurrence times** `T_n = ∑_{k < n} S_k` from a sequence of inter-jump waiting times
`S : ℕ → ℝ`, satisfying `T_0 = 0` and `T_{n+1} = T_n + S_n`. -/
@[expose] def jumpTime (S : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, S k

/-- Definitional unfolding of `jumpTime`. -/
theorem jumpTime_def (S : ℕ → ℝ) (n : ℕ) :
    jumpTime S n = ∑ k ∈ Finset.range n, S k := rfl

/-- At `n = 0`, `jumpTime S 0 = 0`. -/
@[simp, grind =]
theorem jumpTime_zero (S : ℕ → ℝ) : jumpTime S 0 = 0 := by simp [jumpTime]

/-- Step relation `jumpTime S (n + 1) = jumpTime S n + S n`. -/
@[simp, grind =]
theorem jumpTime_succ (S : ℕ → ℝ) (n : ℕ) :
    jumpTime S (n + 1) = jumpTime S n + S n := by
  simp [jumpTime, Finset.sum_range_succ]

/-- When all waiting times satisfy `0 ≤ S k`, `jumpTime S` is monotone nondecreasing. -/
theorem jumpTime_mono {S : ℕ → ℝ} (hS : ∀ k, 0 ≤ S k) : Monotone (jumpTime S) := by
  intro m n hmn
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp hmn
    subst hm; rfl
  | succ n ih =>
    rcases Nat.of_le_succ hmn with h | rfl
    · refine (ih h).trans ?_
      rw [jumpTime_succ]
      exact le_add_of_nonneg_right (hS n)
    · rfl

/-- **Continuous-time regime process** `ν_t = ∑_{n ≥ 0} J_n 1_{[T_n, T_{n+1})}(t)` encoded via the
unique index `n` with `T_n ≤ t < T_{n+1}` when `t` lies in a jump interval (defaulting to `J 0`
outside `[0, sup_n T_n)` so it takes genuine values in any finite state type `K`). -/
@[expose] noncomputable def regimeProcess {K : Type*} (J : ℕ → K) (T : ℕ → ℝ) (t : ℝ) : K :=
  @dite K (∃ n : ℕ, T n ≤ t ∧ t < T (n + 1)) (Classical.propDecidable _)
    (fun h ↦ J (Nat.find h)) (fun _ ↦ J 0)

/-- Definitional unfolding of `regimeProcess`. -/
theorem regimeProcess_def {K : Type*} (J : ℕ → K) (T : ℕ → ℝ) (t : ℝ) :
    regimeProcess J T t =
      @dite K (∃ n : ℕ, T n ≤ t ∧ t < T (n + 1)) (Classical.propDecidable _)
        (fun h ↦ J (Nat.find h)) (fun _ ↦ J 0) := rfl

/-- For a monotone sequence of jump times `T`, whenever `t ∈ [T n, T (n + 1))`, the regime process
`regimeProcess J T t` equals `J n` (corresponding to
`ν_t = ∑_{m ≥ 0} J_m 1_{[T_m, T_{m+1})}(t)`). -/
theorem regimeProcess_eq_of_mem_Ico {K : Type*} {J : ℕ → K} {T : ℕ → ℝ}
    (hmono : Monotone T) {n : ℕ} {t : ℝ} (hlo : T n ≤ t) (hhi : t < T (n + 1)) :
    regimeProcess J T t = J n := by
  rw [regimeProcess_def]
  split_ifs with hex
  · have hm : T (Nat.find hex) ≤ t ∧ t < T (Nat.find hex + 1) := Nat.find_spec hex
    have hmn : Nat.find hex = n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : T (Nat.find hex + 1) ≤ T n := hmono (Nat.succ_le_of_lt hlt)
        linarith
      · have hle : T (n + 1) ≤ T (Nat.find hex) := hmono (Nat.succ_le_of_lt hgt)
        linarith
    exact congrArg J hmn
  · exact False.elim (hex ⟨n, hlo, hhi⟩)

/-- Initial regime identity `ν_0 = J_0` when `T` is monotone, `T 0 = 0`, and `0 < T 1`
(Section 2.1.1: `ν_0` has the same initial law as `J_0`). -/
theorem regimeProcess_zero {K : Type*} {J : ℕ → K} {T : ℕ → ℝ}
    (hmono : Monotone T) (hT0 : T 0 = 0) (hT1 : 0 < T 1) :
    regimeProcess J T 0 = J 0 :=
  regimeProcess_eq_of_mem_Ico hmono hT0.le hT1

/-- **Generator matrix** `A = (a_{ij})_{i,j ∈ K}` of the continuous-time regime Markov process
`(ν_t)_{t ≥ 0}` (Equation (4)): `a_{ij} = λ_i q_{ij}` for `i ≠ j`, and
`a_{ii} = -λ_i (1 - q_{ii})` for `i = j`. -/
@[expose] def regimeGenerator {K : Type*} [DecidableEq K] (lam : K → ℝ) (Q : Matrix K K ℝ) :
    Matrix K K ℝ :=
  fun i j ↦ if i = j then -lam i * (1 - Q i i) else lam i * Q i j

/-- Definitional unfolding of `regimeGenerator`. -/
theorem regimeGenerator_def {K : Type*} [DecidableEq K] (lam : K → ℝ) (Q : Matrix K K ℝ) :
    regimeGenerator lam Q =
      fun i j ↦ if i = j then -lam i * (1 - Q i i) else lam i * Q i j := rfl

/-- Diagonal entry of `regimeGenerator`. -/
@[simp, grind =]
theorem regimeGenerator_diag {K : Type*} [DecidableEq K] (lam : K → ℝ) (Q : Matrix K K ℝ)
    (i : K) : regimeGenerator lam Q i i = -lam i * (1 - Q i i) := by
  simp [regimeGenerator]

/-- Off-diagonal entry of `regimeGenerator`. -/
@[simp, grind =]
theorem regimeGenerator_of_ne {K : Type*} [DecidableEq K] (lam : K → ℝ) (Q : Matrix K K ℝ)
    {i j : K} (hij : i ≠ j) : regimeGenerator lam Q i j = lam i * Q i j := by
  simp [regimeGenerator, hij]

/-- Every row of `regimeGenerator lam Q` sums to `0` whenever `Q` has row sums equal to `1`. -/
theorem sum_regimeGenerator_row {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) {Q : Matrix K K ℝ} (hrow : ∀ i, ∑ j, Q i j = 1) (i : K) :
    ∑ j, regimeGenerator lam Q i j = 0 := by
  have h1 : Q i i + ∑ j ∈ Finset.univ.erase i, Q i j = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hrow i
  have h2 : ∑ j, regimeGenerator lam Q i j =
      regimeGenerator lam Q i i + ∑ j ∈ Finset.univ.erase i, regimeGenerator lam Q i j := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [h2, regimeGenerator_diag]
  have h3 : ∑ j ∈ Finset.univ.erase i, regimeGenerator lam Q i j =
      lam i * ∑ j ∈ Finset.univ.erase i, Q i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact regimeGenerator_of_ne lam Q (Finset.ne_of_mem_erase hj).symm
  rw [h3]
  linear_combination lam i * h1

/-- **Conservative Markov generator property** (Section 2.1.1, Equation (4)): for any row-stochastic
transition matrix `Q ∈ Matrix.rowStochastic ℝ K` and nonnegative jump rates `lam`, the regime
generator matrix `A = regimeGenerator lam Q` is a stable conservative Markov generator
(`IsConservativeGenerator A`), i.e. `A i j ≥ 0` for all `i ≠ j` and `∑ j, A i j = 0` for every
`i`. -/
theorem isConservativeGenerator_regimeGenerator {K : Type*} [Fintype K] [DecidableEq K]
    {lam : K → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K) :
    IsConservativeGenerator (regimeGenerator lam Q) := by
  refine ⟨fun i j hij ↦ ?_, sum_regimeGenerator_row lam (Matrix.sum_row_of_mem_rowStochastic hQ)⟩
  rw [regimeGenerator_of_ne lam Q hij]
  exact mul_nonneg (hlam i) (Matrix.nonneg_of_mem_rowStochastic hQ)

end RegimeChain

end Papers.arxiv_2503_23221

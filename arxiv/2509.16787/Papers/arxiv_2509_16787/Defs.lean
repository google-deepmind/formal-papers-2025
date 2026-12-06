module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.PSeries

/-!
# Limit-Periodic Jacobi Matrices, Exponential Class, and Quantum Transport Definitions

Core definitions and preliminary series decomposition for Rui Han and Moises Gomez Solis,
*On the Ballistic Transport for limit-periodic Jacobi Matrices* (`arXiv:2509.16787v1`).

## Main declarations

- `isRBounded`, `isPeriodic`, `isPeriodicRBounded`: the $R$-bounded Jacobi matrix class
  $\mathcal{J}(R)$, $q$-periodicity, and $\mathcal{J}_q(R)$.
- `IsLimitPeriodic`, `IsExponentialClass`: limit-periodic Jacobi operators and the exponential
  approximation class $\mathrm{EC}(\eta)$.
- `schrodingerPropagator`, `inPositionDomain`, `positionOp`, `memℓp_one_of_inPositionDomain`,
  `toL1OfPositionDomain`: unitary Schrödinger time evolution $e^{-it\mathfrak{J}}$ and the
  unbounded position operator $X$ on $\mathfrak{D}(X) \subseteq \ell^1(\mathbb{Z})$.
- `inDiscreteSchwartz`, `positionMoment`, `upperTransportExp`, `lowerTransportExp`: the discrete
  Schwartz space $\mathcal{S}(\mathbb{Z})$, position moments $|X|^p_\phi(t)$, and upper/lower
  quantum transport exponents $\beta_\phi^\pm(p)$.
- `IsPeriodicOp`, `telescopingJacobiTerm`, `tendsto_sum_telescopingJacobiTerm`,
  `norm_telescopingJacobiTerm_le`, `isPeriodicOp_telescopingJacobiTerm`,
  `eventually_isPeriodicRBounded_two_mul`: $R$-rescaling and the periodic-difference series
  decomposition $\mathfrak{J} = \sum_k H_k$ with $H_k \in \mathcal{P}(\ell^2(\mathbb{Z}); q_k)$.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 1: `isRBounded`, `isPeriodic`, `isPeriodicRBounded`,
  `IsLimitPeriodic`, `IsExponentialClass`, `schrodingerPropagator`, `inPositionDomain`,
  `positionOp`, `memℓp_one_of_inPositionDomain`, `inDiscreteSchwartz`, `positionMoment`,
  `upperTransportExp`, `lowerTransportExp` under standard Lean axioms.
- Section 2.1:
  `eventually_isPeriodicRBounded_two_mul`, `IsPeriodicOp`, `telescopingJacobiTerm`,
  `isPeriodicOp_telescopingJacobiTerm`, `tendsto_sum_telescopingJacobiTerm`,
  `norm_telescopingJacobiTerm_le`.

## Formalization notes

None in this module; see `Papers/arxiv_2509_16787/README.md` (`## Formalization Notes`) for
paper-wide notes.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2509_16787

/-! ### Abbreviations for Sequence Spaces -/

/-- The complex Hilbert space $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
@[nolint defsWithUnderscore]
abbrev L2Z : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- The complex Banach space $\ell^1(\mathbb{Z}; \mathbb{C})$. -/
@[nolint defsWithUnderscore]
abbrev L1Z : Type := lp (fun _ : ℤ ↦ ℂ) 1

/-- The real Banach space $\ell^\infty(\mathbb{Z}; \mathbb{R})$ of bounded coefficient sequences. -/
@[nolint defsWithUnderscore]
abbrev LInftyReal : Type := lp (fun _ : ℤ ↦ ℝ) ⊤

/-! ### $R$-Bounded, Periodic, and Exponential-Class Limit-Periodic Jacobi Matrices -/

/-- A Jacobi coefficient pair `(a, b)` belongs to the $R$-bounded class $\mathcal{J}(R)$ if
$R > 0$ and $1/R \le a_n \le R$, $|b_n| \le R$ for all $n \in \mathbb{Z}$. -/
@[expose, nolint defsWithUnderscore]
def isRBounded (R : ℝ) (a b : LInftyReal) : Prop :=
  0 < R ∧ ∀ n : ℤ, 1 / R ≤ a n ∧ a n ≤ R ∧ |b n| ≤ R

@[simp, grind =]
lemma isRBounded_iff (R : ℝ) (a b : LInftyReal) :
    isRBounded R a b ↔ 0 < R ∧ ∀ n : ℤ, 1 / R ≤ a n ∧ a n ≤ R ∧ |b n| ≤ R := by rfl

/-- A Jacobi coefficient pair `(a, b)` is $q$-periodic ($q \ge 1$) if $a_{n+q} = a_n$ and
$b_{n+q} = b_n$ for all $n \in \mathbb{Z}$. -/
@[expose, nolint defsWithUnderscore]
def isPeriodic (q : ℕ) (a b : LInftyReal) : Prop :=
  0 < q ∧ ∀ n : ℤ, a (n + (q : ℤ)) = a n ∧ b (n + (q : ℤ)) = b n

@[simp, grind =]
lemma isPeriodic_iff (q : ℕ) (a b : LInftyReal) :
    isPeriodic q a b ↔ 0 < q ∧ ∀ n : ℤ, a (n + (q : ℤ)) = a n ∧ b (n + (q : ℤ)) = b n := by rfl

/-- The family $\mathcal{J}_q(R)$ of $q$-periodic $R$-bounded Jacobi coefficient pairs. -/
@[expose, nolint defsWithUnderscore]
def isPeriodicRBounded (q : ℕ) (R : ℝ) (a b : LInftyReal) : Prop :=
  isRBounded R a b ∧ isPeriodic q a b

@[simp, grind =]
lemma isPeriodicRBounded_iff (q : ℕ) (R : ℝ) (a b : LInftyReal) :
    isPeriodicRBounded q R a b ↔ isRBounded R a b ∧ isPeriodic q a b := by rfl

/-- Shifting by an integer multiple of a period preserves $q$-periodic coefficients. -/
lemma isPeriodic_add_nat_mul {q : ℕ} {a b : LInftyReal} (hp : isPeriodic q a b) (m : ℕ)
    (n : ℤ) : a (n + (m : ℤ) * (q : ℤ)) = a n ∧ b (n + (m : ℤ) * (q : ℤ)) = b n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := hp.2 (n + (m : ℤ) * (q : ℤ))
    have hidx : n + ((m + 1 : ℕ) : ℤ) * (q : ℤ) = n + (m : ℤ) * (q : ℤ) + (q : ℤ) := by
      push_cast; ring
    rw [hidx]
    exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.2⟩

/-- If $q_1 \mid q_2$ and $0 < q_2$, any $q_1$-periodic pair is also $q_2$-periodic. -/
lemma isPeriodic_of_dvd {q₁ q₂ : ℕ} {a b : LInftyReal} (hp : isPeriodic q₁ a b)
    (hdvd : q₁ ∣ q₂) (hq₂ : 0 < q₂) : isPeriodic q₂ a b := by
  rcases hdvd with ⟨m, rfl⟩
  refine ⟨hq₂, fun n ↦ ?_⟩
  have h := isPeriodic_add_nat_mul hp m n
  have hidx : n + ((q₁ * m : ℕ) : ℤ) = n + (m : ℤ) * (q₁ : ℤ) := by push_cast; ring
  rwa [hidx]

/-- A Jacobi matrix $\mathfrak{J}_{a,b}$ is limit-periodic if it is the operator-norm limit of a
sequence of $q_n$-periodic Jacobi matrices. -/
@[nolint defsWithUnderscore]
def IsLimitPeriodic (a b : LInftyReal) : Prop :=
  ∃ (q : ℕ → ℕ) (aPer bPer : ℕ → LInftyReal),
    (∀ n : ℕ, isPeriodic (q n) (aPer n) (bPer n)) ∧
      Tendsto (fun n : ℕ ↦ ‖JacobiOperator.jacobiOperator a b -
        JacobiOperator.jacobiOperator (aPer n) (bPer n)‖) atTop (𝓝 0)

@[simp]
lemma isLimitPeriodic_iff (a b : LInftyReal) :
    IsLimitPeriodic a b ↔
      ∃ (q : ℕ → ℕ) (aPer bPer : ℕ → LInftyReal),
        (∀ n : ℕ, isPeriodic (q n) (aPer n) (bPer n)) ∧
          Tendsto (fun n : ℕ ↦ ‖JacobiOperator.jacobiOperator a b -
            JacobiOperator.jacobiOperator (aPer n) (bPer n)‖) atTop (𝓝 0) := by rfl

/-- A Jacobi matrix $\mathfrak{J}_{a,b}$ belongs to the limit-periodic exponential class
$\mathrm{EC}(\eta)$ ($\eta > 0$) if there exist periods $q_n$ with $q_n \mid q_{n+1}$,
$q_n \neq q_{n+1}$, and $q_n$-periodic approximants $\mathfrak{J}_{q_n}$ satisfying
$\lim_{n \to \infty} q_{n+1}^3 e^{\eta q_n} \|\mathfrak{J}_{a,b} - \mathfrak{J}_{q_n}\| = 0$. -/
@[nolint defsWithUnderscore]
def IsExponentialClass (η : ℝ) (a b : LInftyReal) : Prop :=
  0 < η ∧ ∃ (q : ℕ → ℕ) (aPer bPer : ℕ → LInftyReal),
    (∀ n : ℕ, isPeriodic (q n) (aPer n) (bPer n) ∧ q n ∣ q (n + 1) ∧ q n ≠ q (n + 1)) ∧
      Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ) ^ 3 * Real.exp (η * (q n : ℝ)) *
        ‖JacobiOperator.jacobiOperator a b -
          JacobiOperator.jacobiOperator (aPer n) (bPer n)‖) atTop (𝓝 0)

@[simp]
lemma isExponentialClass_iff (η : ℝ) (a b : LInftyReal) :
    IsExponentialClass η a b ↔
      0 < η ∧ ∃ (q : ℕ → ℕ) (aPer bPer : ℕ → LInftyReal),
        (∀ n : ℕ, isPeriodic (q n) (aPer n) (bPer n) ∧ q n ∣ q (n + 1) ∧ q n ≠ q (n + 1)) ∧
          Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ) ^ 3 * Real.exp (η * (q n : ℝ)) *
            ‖JacobiOperator.jacobiOperator a b -
              JacobiOperator.jacobiOperator (aPer n) (bPer n)‖) atTop (𝓝 0) := by rfl

/-! ### Unitary Schrödinger Propagator and Position Operator -/

/-- The unitary Schrödinger propagator $e^{-itT}$ generated by a bounded operator $T$ on
$\ell^2(\mathbb{Z}; \mathbb{C})$. -/
@[nolint defsWithUnderscore]
def schrodingerPropagator (T : L2Z →L[ℂ] L2Z) (t : ℝ) : L2Z →L[ℂ] L2Z :=
  NormedSpace.exp (-(Complex.I * (t : ℂ)) • T)

/-- Definitional formula for `schrodingerPropagator`. -/
lemma schrodingerPropagator_def (T : L2Z →L[ℂ] L2Z) (t : ℝ) :
    schrodingerPropagator T t = NormedSpace.exp (-(Complex.I * (t : ℂ)) • T) := by rfl

/-- Domain
$\mathfrak{D}(X) = \{\phi \in \ell^2(\mathbb{Z}) \colon (n \phi_n) \in \ell^2(\mathbb{Z})\}$
of the unbounded position operator $X$. -/
@[nolint defsWithUnderscore]
def inPositionDomain (ϕ : L2Z) : Prop :=
  Memℓp (fun n : ℤ ↦ (n : ℂ) * ϕ n) 2

@[simp, grind =]
lemma inPositionDomain_iff (ϕ : L2Z) :
    inPositionDomain ϕ ↔ Memℓp (fun n : ℤ ↦ (n : ℂ) * ϕ n) 2 := by rfl

/-- Action of the position operator $(X\phi)_n = n \phi_n$ on $\mathfrak{D}(X)$. -/
@[nolint defsWithUnderscore]
def positionOp (ϕ : L2Z) (hϕ : inPositionDomain ϕ) : L2Z :=
  ⟨fun n : ℤ ↦ (n : ℂ) * ϕ n, hϕ⟩

/-- Evaluation of `positionOp ϕ hϕ` at site `n`. -/
@[simp, grind =]
lemma positionOp_apply (ϕ : L2Z) (hϕ : inPositionDomain ϕ) (n : ℤ) :
    positionOp ϕ hϕ n = (n : ℂ) * ϕ n := by rfl

/-- Every state in $\mathfrak{D}(X)$ belongs to $\ell^1(\mathbb{Z}; \mathbb{C})$. -/
theorem memℓp_one_of_inPositionDomain {ϕ : L2Z} (hϕ : inPositionDomain ϕ) :
    Memℓp (fun n : ℤ ↦ ϕ n) 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  have hX2 : Summable (fun n : ℤ ↦ ‖(n : ℂ) * ϕ n‖ ^ (2 : ℝ)) :=
    hϕ.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hinv2 : Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) := by
    have hnat : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
      have h := (Real.summable_one_div_nat_rpow (p := 2)).2 (by norm_num)
      refine h.congr fun k ↦ ?_
      simp
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat.congr fun k ↦ ?_, hnat.congr fun k ↦ ?_⟩
    · by_cases hk : k = 0 <;> simp [hk]
    · by_cases hk : k = 0 <;> simp [hk]
  have hsingle : Summable (fun n : ℤ ↦ if n = 0 then ‖ϕ 0‖ else (0 : ℝ)) :=
    (hasSum_ite_eq (0 : ℤ) ‖ϕ 0‖).summable
  have hdom : Summable (fun n : ℤ ↦ (if n = 0 then ‖ϕ 0‖ else (0 : ℝ)) +
      (1 / 2 : ℝ) * (‖(n : ℂ) * ϕ n‖ ^ (2 : ℝ) +
        if n = 0 then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹)) :=
    hsingle.add (Summable.mul_left _ (hX2.add hinv2))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
  simp only [ENNReal.toReal_one, Real.rpow_one]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, zero_add]
    have hnc : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have h1 : ‖(n : ℂ) * ϕ n‖ = |(n : ℝ)| * ‖ϕ n‖ := by simp
    have h2 : 0 ≤ (|(n : ℝ)| * ‖ϕ n‖ - |(n : ℝ)|⁻¹) ^ 2 := sq_nonneg _
    have h3 : |(n : ℝ)| * ‖ϕ n‖ * |(n : ℝ)|⁻¹ = ‖ϕ n‖ := by
      rw [mul_right_comm, mul_inv_cancel₀ (abs_ne_zero.mpr hnc), one_mul]
    have h4 : (|(n : ℝ)|⁻¹) ^ 2 = ((n : ℝ) ^ 2)⁻¹ := by
      rw [inv_pow, sq_abs]
    have h5 : ‖(n : ℂ) * ϕ n‖ ^ (2 : ℝ) = (|(n : ℝ)| * ‖ϕ n‖) ^ 2 := by
      rw [h1, Real.rpow_two]
    rw [h5]
    linarith [sq_sub_sq (|(n : ℝ)| * ‖ϕ n‖) (|(n : ℝ)|⁻¹)]

/-- Bundled $\ell^1(\mathbb{Z}; \mathbb{C})$ element associated to a state in $\mathfrak{D}(X)$. -/
@[nolint defsWithUnderscore]
def toL1OfPositionDomain (ϕ : L2Z) (hϕ : inPositionDomain ϕ) : L1Z :=
  ⟨fun n : ℤ ↦ ϕ n, memℓp_one_of_inPositionDomain hϕ⟩

@[simp]
lemma toL1OfPositionDomain_apply (ϕ : L2Z) (hϕ : inPositionDomain ϕ) (n : ℤ) :
    toL1OfPositionDomain ϕ hϕ n = ϕ n := by rfl

/-! ### Discrete Schwartz Space and Quantum Transport Exponents -/

/-- The discrete Schwartz space $\mathcal{S}(\mathbb{Z})$ of rapidly decreasing states in
$\ell^2(\mathbb{Z}; \mathbb{C})$. -/
@[nolint defsWithUnderscore]
def inDiscreteSchwartz (ϕ : L2Z) : Prop :=
  ∀ p : ℝ, 0 < p → Summable (fun n : ℤ ↦ |(n : ℝ)| ^ p * ‖ϕ n‖)

@[simp]
lemma inDiscreteSchwartz_iff (ϕ : L2Z) :
    inDiscreteSchwartz ϕ ↔ ∀ p : ℝ, 0 < p → Summable (fun n : ℤ ↦ |(n : ℝ)| ^ p * ‖ϕ n‖) := by rfl

/-- The $p$-th position moment $|X|^p_\phi(t) = \sum_{n \in \mathbb{Z}} (|n|^p + 1)
|\langle \delta_n, e^{-itT}\phi\rangle|^2$. -/
@[nolint defsWithUnderscore]
def positionMoment (T : L2Z →L[ℂ] L2Z) (p : ℝ) (ϕ : L2Z) (t : ℝ) : ℝ :=
  ∑' n : ℤ, (|(n : ℝ)| ^ p + 1) * ‖schrodingerPropagator T t ϕ n‖ ^ 2

lemma positionMoment_def (T : L2Z →L[ℂ] L2Z) (p : ℝ) (ϕ : L2Z) (t : ℝ) :
    positionMoment T p ϕ t =
      ∑' n : ℤ, (|(n : ℝ)| ^ p + 1) * ‖schrodingerPropagator T t ϕ n‖ ^ 2 := by rfl

/-- Upper quantum transport exponent $\beta_\phi^+(p) = \limsup_{t \to \infty}
\frac{\log |X|^p_\phi(t)}{p \log t}$. -/
@[nolint defsWithUnderscore]
def upperTransportExp (T : L2Z →L[ℂ] L2Z) (p : ℝ) (ϕ : L2Z) : ℝ :=
  limsup (fun t : ℝ ↦ Real.log (positionMoment T p ϕ t) / (p * Real.log t)) atTop

lemma upperTransportExp_def (T : L2Z →L[ℂ] L2Z) (p : ℝ) (ϕ : L2Z) :
    upperTransportExp T p ϕ =
      limsup (fun t : ℝ ↦ Real.log (positionMoment T p ϕ t) / (p * Real.log t)) atTop := by rfl

/-- Lower quantum transport exponent $\beta_\phi^-(p) = \liminf_{t \to \infty}
\frac{\log |X|^p_\phi(t)}{p \log t}$. -/
@[nolint defsWithUnderscore]
def lowerTransportExp (T : L2Z →L[ℂ] L2Z) (p : ℝ) (ϕ : L2Z) : ℝ :=
  liminf (fun t : ℝ ↦ Real.log (positionMoment T p ϕ t) / (p * Real.log t)) atTop

lemma lowerTransportExp_def (T : L2Z →L[ℂ] L2Z) (p : ℝ) (ϕ : L2Z) :
    lowerTransportExp T p ϕ =
      liminf (fun t : ℝ ↦ Real.log (positionMoment T p ϕ t) / (p * Real.log t)) atTop := by rfl

/-! ### Rescaling $R$ and Series Decomposition -/

/-- Entrywise coefficient difference is bounded by the $\ell^2(\mathbb{Z})$ operator norm of the
difference of Jacobi operators. -/
lemma norm_sub_coeff_le_norm_jacobiOperator_sub (a₁ b₁ a₂ b₂ : LInftyReal) (n : ℤ) :
    max |a₁ n - a₂ n| |b₁ n - b₂ n| ≤
      ‖JacobiOperator.jacobiOperator a₁ b₁ - JacobiOperator.jacobiOperator a₂ b₂‖ := by
  have hlin : JacobiOperator.jacobiOperator a₁ b₁ - JacobiOperator.jacobiOperator a₂ b₂ =
      JacobiOperator.jacobiOperator (a₁ - a₂) (b₁ - b₂) := by
    ext ψ m
    simp [JacobiOperator.jacobiOperator_apply]
    ring
  rw [hlin]
  have hmax := JacobiOperator.max_norm_le_norm_jacobiOperator (a₁ - a₂) (b₁ - b₂)
  have ha : |a₁ n - a₂ n| ≤ ‖a₁ - a₂‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (a₁ - a₂) n
  have hb : |b₁ n - b₂ n| ≤ ‖b₁ - b₂‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (b₁ - b₂) n
  exact max_le (ha.trans ((le_max_left _ _).trans hmax)) (hb.trans ((le_max_right _ _).trans hmax))

/-- If $\mathfrak{J}_{a,b} \in \mathcal{J}(R)$ and $\mathfrak{J}_{q_n} \to \mathfrak{J}_{a,b}$ in
operator norm, then eventually $\mathfrak{J}_{q_n} \in \mathcal{J}_{q_n}(2R)$. -/
theorem eventually_isPeriodicRBounded_two_mul {R : ℝ} {a b : LInftyReal}
    (hR : isRBounded R a b) {q : ℕ → ℕ} {aPer bPer : ℕ → LInftyReal}
    (hper : ∀ n : ℕ, isPeriodic (q n) (aPer n) (bPer n))
    (hconv : Tendsto (fun n : ℕ ↦ ‖JacobiOperator.jacobiOperator a b -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, isPeriodicRBounded (q n) (2 * R) (aPer n) (bPer n) := by
  have hpos : 0 < R := hR.1
  have hδ : 0 < 1 / (2 * R) := by positivity
  filter_upwards [hconv.eventually (Metric.ball_mem_nhds 0 hδ)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
  refine ⟨⟨by positivity, fun m ↦ ?_⟩, hper n⟩
  have hcoeff := (norm_sub_coeff_le_norm_jacobiOperator_sub a b (aPer n) (bPer n) m).trans hn.le
  have ha_diff : |a m - aPer n m| ≤ 1 / (2 * R) := (le_max_left _ _).trans hcoeff
  have hb_diff : |b m - bPer n m| ≤ 1 / (2 * R) := (le_max_right _ _).trans hcoeff
  obtain ⟨ha_lo, ha_hi, hb_hi⟩ := hR.2 m
  have hR1 : 1 ≤ R := by
    have h1 : 1 ≤ R * R := (div_le_iff₀ hpos).mp (ha_lo.trans ha_hi)
    nlinarith
  have ha_abs := abs_le.mp ha_diff
  have hb_abs := abs_le.mp hb_diff
  have h2R : 1 / (2 * R) ≤ R := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have hhalf : 1 / (2 * R) = 1 / R - 1 / (2 * R) := by ring
    linarith [ha_abs.2]
  · linarith [ha_abs.1]
  · have hb1 : |bPer n m| ≤ |b m| + |bPer n m - b m| := by
      simpa using abs_add_le (b m) (bPer n m - b m)
    rw [abs_sub_comm] at hb1
    linarith

private lemma bilateralShift_pow_apply (q : ℕ) (ψ : L2Z) (n : ℤ) :
    (JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap ^ q) ψ n =
      ψ (n + (q : ℤ)) := by
  induction q generalizing n with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    change JacobiOperator.bilateralShift
      ((JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap ^ q) ψ) n =
      ψ (n + ((q + 1 : ℕ) : ℤ))
    rw [JacobiOperator.bilateralShift_apply, ih (n + 1),
      show n + 1 + (q : ℤ) = n + ((q + 1 : ℕ) : ℤ) by push_cast; ring]

/-- The space $\mathcal{P}(\ell^2(\mathbb{Z}); q)$ of $q$-periodic bounded operators on
$\ell^2(\mathbb{Z}; \mathbb{C})$ ($q \ge 1$), consisting of operators commuting with the $q$-step
bilateral shift $S^q$. -/
@[nolint defsWithUnderscore]
def IsPeriodicOp (q : ℕ) (T : L2Z →L[ℂ] L2Z) : Prop :=
  0 < q ∧
    T.comp (JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap ^ q) =
      (JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap ^ q).comp T

@[simp]
lemma isPeriodicOp_iff (q : ℕ) (T : L2Z →L[ℂ] L2Z) :
    IsPeriodicOp q T ↔
      0 < q ∧
        T.comp (JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap ^ q) =
          (JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap ^ q).comp T := by
  rfl

/-- Differences of $q$-periodic operators are $q$-periodic. -/
lemma isPeriodicOp_sub {q : ℕ} {T₁ T₂ : L2Z →L[ℂ] L2Z}
    (h₁ : IsPeriodicOp q T₁) (h₂ : IsPeriodicOp q T₂) :
    IsPeriodicOp q (T₁ - T₂) := by
  refine ⟨h₁.1, ?_⟩
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, h₁.2, h₂.2]

/-- Every $q$-periodic Jacobi operator $\mathfrak{J}_{a,b}$ belongs to
$\mathcal{P}(\ell^2(\mathbb{Z}); q)$. -/
theorem isPeriodicOp_jacobiOperator {q : ℕ} {a b : LInftyReal} (hp : isPeriodic q a b) :
    IsPeriodicOp q (JacobiOperator.jacobiOperator a b) := by
  refine ⟨hp.1, ?_⟩
  ext ψ n
  simp only [ContinuousLinearMap.comp_apply, JacobiOperator.jacobiOperator_apply,
    bilateralShift_pow_apply]
  have ha1 : a (n + (q : ℤ)) = a n := (hp.2 n).1
  have hb1 : b (n + (q : ℤ)) = b n := (hp.2 n).2
  have ha0 : a (n + (q : ℤ) - 1) = a (n - 1) := by
    rw [show n + (q : ℤ) - 1 = n - 1 + (q : ℤ) by ring]
    exact (hp.2 (n - 1)).1
  rw [ha1, hb1, ha0, show n + 1 + (q : ℤ) = n + (q : ℤ) + 1 by ring,
    show n - 1 + (q : ℤ) = n + (q : ℤ) - 1 by ring]

/-- Telescoping periodic operator differences $H_0 = \mathfrak{J}_{q_0}$ and
$H_{k+1} = \mathfrak{J}_{q_{k+1}} - \mathfrak{J}_{q_k}$ in Proposition 2.1 (Eq. (15), line 354). -/
@[nolint defsWithUnderscore]
def telescopingJacobiTerm (aPer bPer : ℕ → LInftyReal) : ℕ → L2Z →L[ℂ] L2Z
  | 0 => JacobiOperator.jacobiOperator (aPer 0) (bPer 0)
  | k + 1 => JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1)) -
      JacobiOperator.jacobiOperator (aPer k) (bPer k)

@[simp]
lemma telescopingJacobiTerm_zero (aPer bPer : ℕ → LInftyReal) :
    telescopingJacobiTerm aPer bPer 0 = JacobiOperator.jacobiOperator (aPer 0) (bPer 0) := by rfl

@[simp]
lemma telescopingJacobiTerm_succ (aPer bPer : ℕ → LInftyReal) (k : ℕ) :
    telescopingJacobiTerm aPer bPer (k + 1) =
      JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1)) -
        JacobiOperator.jacobiOperator (aPer k) (bPer k) := by rfl

/-- Each telescoping difference $H_k$ belongs to $\mathcal{P}(\ell^2(\mathbb{Z}); q_k)$
(Proposition 2.1, line 352). -/
theorem isPeriodicOp_telescopingJacobiTerm {q : ℕ → ℕ} {aPer bPer : ℕ → LInftyReal}
    (hq : ∀ n : ℕ, isPeriodic (q n) (aPer n) (bPer n) ∧ q n ∣ q (n + 1)) (k : ℕ) :
    IsPeriodicOp (q k) (telescopingJacobiTerm aPer bPer k) := by
  cases k with
  | zero => exact isPeriodicOp_jacobiOperator (hq 0).1
  | succ k =>
    rw [telescopingJacobiTerm_succ]
    exact isPeriodicOp_sub (isPeriodicOp_jacobiOperator (hq (k + 1)).1)
      (isPeriodicOp_jacobiOperator (isPeriodic_of_dvd (hq k).1 (hq k).2 (hq (k + 1)).1.1))

/-- Partial sums of `telescopingJacobiTerm` telescope to $\mathfrak{J}_{q_N}$ and converge in
operator norm to $\mathfrak{J}_{a,b}$. -/
theorem tendsto_sum_telescopingJacobiTerm {a b : LInftyReal} {aPer bPer : ℕ → LInftyReal}
    (hconv : Tendsto (fun n : ℕ ↦ ‖JacobiOperator.jacobiOperator a b -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), telescopingJacobiTerm aPer bPer k)
      atTop (𝓝 (JacobiOperator.jacobiOperator a b)) := by
  have htele : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), telescopingJacobiTerm aPer bPer k =
      JacobiOperator.jacobiOperator (aPer N) (bPer N) := by
    intro N
    induction N with
    | zero => simp [telescopingJacobiTerm]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp [telescopingJacobiTerm]
  simp_rw [htele]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [norm_sub_rev] using hconv

/-- For $\mathfrak{J}_{a,b} \in \mathrm{EC}(\eta)$, the telescoping differences satisfy
$\|H_{k+1}\| \le e^{-\eta q_k} / q_{k+1}^3$ for all sufficiently large $k$. -/
theorem norm_telescopingJacobiTerm_le {η : ℝ} {a b : LInftyReal} {q : ℕ → ℕ}
    {aPer bPer : ℕ → LInftyReal} (hη : 0 < η)
    (hq : ∀ n : ℕ, isPeriodic (q n) (aPer n) (bPer n) ∧ q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hlim : Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ) ^ 3 * Real.exp (η * (q n : ℝ)) *
      ‖JacobiOperator.jacobiOperator a b -
        JacobiOperator.jacobiOperator (aPer n) (bPer n)‖) atTop (𝓝 0)) :
    ∀ᶠ k : ℕ in atTop,
      ‖telescopingJacobiTerm aPer bPer (k + 1)‖ ≤
        Real.exp (-η * (q k : ℝ)) / (q (k + 1) : ℝ) ^ 3 := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hev := hlim.eventually (Metric.ball_mem_nhds 0 hhalf)
  filter_upwards [hev, (tendsto_add_atTop_nat 1).eventually hev] with k hk hk1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk hk1
  have hq0_pos : (0 : ℝ) < (q k : ℝ) := Nat.cast_pos.mpr (hq k).1.1
  have hq1_pos : (0 : ℝ) < (q (k + 1) : ℝ) := Nat.cast_pos.mpr (hq (k + 1)).1.1
  have hq2_pos : (0 : ℝ) < (q (k + 2) : ℝ) := Nat.cast_pos.mpr (hq (k + 2)).1.1
  have hq_lt : q k < q (k + 1) :=
    lt_of_le_of_ne (Nat.le_of_dvd (hq (k + 1)).1.1 (hq k).2.1) (hq k).2.2
  have hq1_lt : q (k + 1) < q (k + 2) :=
    lt_of_le_of_ne (Nat.le_of_dvd (hq (k + 2)).1.1 (hq (k + 1)).2.1) (hq (k + 1)).2.2
  have hq1_le_q2 : (q (k + 1) : ℝ) ^ 3 ≤ (q (k + 2) : ℝ) ^ 3 := by
    gcongr
  have hexp_le : Real.exp (-η * (q (k + 1) : ℝ)) ≤ Real.exp (-η * (q k : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [show (q k : ℝ) ≤ (q (k + 1) : ℝ) from Nat.cast_le.mpr hq_lt.le]
  have hd_k : ‖JacobiOperator.jacobiOperator a b -
      JacobiOperator.jacobiOperator (aPer k) (bPer k)‖ ≤
      (1 / 2 : ℝ) * Real.exp (-η * (q k : ℝ)) / (q (k + 1) : ℝ) ^ 3 := by
    have hmul : (q (k + 1) : ℝ) ^ 3 * Real.exp (η * (q k : ℝ)) *
        ‖JacobiOperator.jacobiOperator a b -
          JacobiOperator.jacobiOperator (aPer k) (bPer k)‖ ≤ 1 / 2 := hk.le
    rw [le_div_iff₀ (by positivity)]
    have hcancel : Real.exp (-η * (q k : ℝ)) * Real.exp (η * (q k : ℝ)) = 1 := by
      rw [neg_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
    calc ‖JacobiOperator.jacobiOperator a b -
            JacobiOperator.jacobiOperator (aPer k) (bPer k)‖ * (q (k + 1) : ℝ) ^ 3
        = Real.exp (-η * (q k : ℝ)) * ((q (k + 1) : ℝ) ^ 3 * Real.exp (η * (q k : ℝ)) *
            ‖JacobiOperator.jacobiOperator a b -
              JacobiOperator.jacobiOperator (aPer k) (bPer k)‖) := by
          calc _ = 1 * (‖JacobiOperator.jacobiOperator a b -
                  JacobiOperator.jacobiOperator (aPer k) (bPer k)‖ * (q (k + 1) : ℝ) ^ 3) := by
                ring
            _ = (Real.exp (-η * (q k : ℝ)) * Real.exp (η * (q k : ℝ))) *
                (‖JacobiOperator.jacobiOperator a b -
                  JacobiOperator.jacobiOperator (aPer k) (bPer k)‖ * (q (k + 1) : ℝ) ^ 3) := by
                rw [hcancel]
            _ = _ := by ring
      _ ≤ Real.exp (-η * (q k : ℝ)) * (1 / 2 : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * Real.exp (-η * (q k : ℝ)) := mul_comm _ _
  have hd_k1 : ‖JacobiOperator.jacobiOperator a b -
      JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1))‖ ≤
      (1 / 2 : ℝ) * Real.exp (-η * (q k : ℝ)) / (q (k + 1) : ℝ) ^ 3 := by
    have hmul : (q (k + 2) : ℝ) ^ 3 * Real.exp (η * (q (k + 1) : ℝ)) *
        ‖JacobiOperator.jacobiOperator a b -
          JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1))‖ ≤ 1 / 2 := hk1.le
    have hcancel : Real.exp (-η * (q (k + 1) : ℝ)) * Real.exp (η * (q (k + 1) : ℝ)) = 1 := by
      rw [neg_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
    have hstep1 : ‖JacobiOperator.jacobiOperator a b -
        JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1))‖ ≤
        (1 / 2 : ℝ) * Real.exp (-η * (q (k + 1) : ℝ)) / (q (k + 2) : ℝ) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc ‖JacobiOperator.jacobiOperator a b -
              JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1))‖ *
            (q (k + 2) : ℝ) ^ 3
          = Real.exp (-η * (q (k + 1) : ℝ)) * ((q (k + 2) : ℝ) ^ 3 *
              Real.exp (η * (q (k + 1) : ℝ)) *
              ‖JacobiOperator.jacobiOperator a b -
                JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1))‖) := by
            calc _ = 1 * (‖JacobiOperator.jacobiOperator a b -
                    JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1))‖ *
                  (q (k + 2) : ℝ) ^ 3) := by ring
              _ = (Real.exp (-η * (q (k + 1) : ℝ)) * Real.exp (η * (q (k + 1) : ℝ))) *
                  (‖JacobiOperator.jacobiOperator a b -
                    JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1))‖ *
                  (q (k + 2) : ℝ) ^ 3) := by rw [hcancel]
              _ = _ := by ring
        _ ≤ Real.exp (-η * (q (k + 1) : ℝ)) * (1 / 2 : ℝ) := by gcongr
        _ = (1 / 2 : ℝ) * Real.exp (-η * (q (k + 1) : ℝ)) := mul_comm _ _
    calc ‖JacobiOperator.jacobiOperator a b -
            JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1))‖
        ≤ (1 / 2 : ℝ) * Real.exp (-η * (q (k + 1) : ℝ)) / (q (k + 2) : ℝ) ^ 3 := hstep1
      _ ≤ (1 / 2 : ℝ) * Real.exp (-η * (q k : ℝ)) / (q (k + 1) : ℝ) ^ 3 := by
          gcongr
  have htri : ‖telescopingJacobiTerm aPer bPer (k + 1)‖ ≤
      ‖JacobiOperator.jacobiOperator a b -
        JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1))‖ +
      ‖JacobiOperator.jacobiOperator a b -
        JacobiOperator.jacobiOperator (aPer k) (bPer k)‖ := by
    have heq : telescopingJacobiTerm aPer bPer (k + 1) =
        (JacobiOperator.jacobiOperator a b -
          JacobiOperator.jacobiOperator (aPer k) (bPer k)) -
        (JacobiOperator.jacobiOperator a b -
          JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1))) := by
      simp [telescopingJacobiTerm]
    rw [heq]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  linarith [show (1 / 2 : ℝ) * Real.exp (-η * (q k : ℝ)) / (q (k + 1) : ℝ) ^ 3 +
    (1 / 2 : ℝ) * Real.exp (-η * (q k : ℝ)) / (q (k + 1) : ℝ) ^ 3 =
    Real.exp (-η * (q k : ℝ)) / (q (k + 1) : ℝ) ^ 3 by ring]

end Papers.arxiv_2509_16787

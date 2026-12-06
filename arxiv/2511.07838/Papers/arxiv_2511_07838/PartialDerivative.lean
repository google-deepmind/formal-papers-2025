module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.NormalFormCharacters
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Derivative Expansion `partial_derivative`, Example `ex_psi`, and Counterexamples

Formalizes Section 5 Proposition `partial_derivative` and Example `ex_psi` of `arXiv:2511.07838`
under standard Lean axioms, together with explicit counterexamples to the printed typos in
Definition `def_Phi` and Proposition `partial_derivative`.

## Main declarations

- `psiRem`, `psiRemBound`, `psiRemBound_nonneg`, `psiRemBound_nil`: exact Taylor-truncation
  remainder and explicit quantitative remainder constant for the one-step time-derivative identity.
- `partial_derivative_expPoly`, `hasDerivAt_sum_psiVal`, `partial_derivative_eq_sub`,
  `norm_psiRem_le`, `continuous_psiRem`, `partial_derivative_adaptive`: repaired Proposition
  `partial_derivative` with full degree bounds $m \le r + |w|$ and $m \le r + |w| + 1$.
- `ex_psi_zero_one`, `ex_psi_one_zero`, `ex_psi_approx_bound`: Example `ex_psi` on the cubic NLS
  corolla for every `n < 6` and `r = 1`.
- `partial_derivative_printed_sum_bound_zero_dom_counterexample`,
  `partial_derivative_printed_sum_bound_nonzero_dom_counterexample`,
  `def_Phi_q_neg_one_sign_counterexample`, `def_Phi_p_equality_counterexample`: genuine-carrier
  counterexamples to the printed typos in Definition `def_Phi` and Proposition `partial_derivative`.

## Source correspondence

- Proposition `partial_derivative` (`arXiv:2511.07838`, Section 5): `psiRem`, `psiRemBound`,
  `partial_derivative_expPoly`, `hasDerivAt_sum_psiVal`, `partial_derivative_eq_sub`,
  `norm_psiRem_le`, `partial_derivative_adaptive`. Truncating the sums over $m$ at $m \le r$
  instead of $m \le r + |w|$ (LHS) and $m \le r + |w| + 1$ (RHS) fails both when
  $\mathscr{F}_{\mathrm{dom}} = 0$ and when $\mathscr{F}_{\mathrm{dom}} \ne 0$,
  $\mathscr{F}_{\mathrm{low}} \ne 0$
  (`partial_derivative_printed_sum_bound_zero_dom_counterexample`,
  `partial_derivative_printed_sum_bound_nonzero_dom_counterexample`).
- Example `ex_psi` (`arXiv:2511.07838`, Section 5): `ex_psi_zero_one`, `ex_psi_one_zero`,
  `ex_psi_approx_bound` (for every $n < 6$ with $r = 1$; for $n \ge 6$,
  $\mathscr{F}_{\mathrm{dom}}^{n,1}$ vanishes).
- Definition `def_Phi` counterexamples (`arXiv:2511.07838`, Section 5):
  1. Substituting $q_j = -1$ literally into $i^{p_j + q_j - 1}$ gives the opposite sign
     (`def_Phi_q_neg_one_sign_counterexample`).
  2. Taking $p_j = r + j - 1 - m_j$ as an equality rather than $0 \le p_j \le r + j - 1 - m_j$
     omits the $(p = 0, q = 0)$ contribution in Example `ex_psi`
     (`def_Phi_p_equality_counterexample`).
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Proposition `partial_derivative` -/

/-- Exact Taylor-truncation remainder in Proposition `partial_derivative`:
$\sum_{m=0}^{r+|w|} \Psi_m(T :: w)(t) - \sum_{m=0}^{r+|w|+1} \partial_t \Psi_{m,0}(T :: w)(t)$. -/
noncomputable def psiRem {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) (t : ℝ) : ℂ :=
  (psiState domSplit lowSplit μ r w).sum fun p c ↦
    (Complex.I * μ T.rootLabel.2 T.rootFreq) * (c / (p.1.factorial : ℂ)) *
      ((t : ℂ) ^ p.1 *
        Complex.exp (Complex.I * (t : ℂ) * (domSplit (T :: w) (p.1 :: p.2) : ℂ)) *
        (Complex.exp (Complex.I * (t : ℂ) * (lowSplit (T :: w) (p.1 :: p.2) : ℂ)) -
          expITaylor (r + w.length - p.1) (t * lowSplit (T :: w) (p.1 :: p.2))))

theorem psiRem_def {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) (t : ℝ) :
    psiRem domSplit lowSplit μ r T w t =
      (psiState domSplit lowSplit μ r w).sum fun p c ↦
        (Complex.I * μ T.rootLabel.2 T.rootFreq) * (c / (p.1.factorial : ℂ)) *
          ((t : ℂ) ^ p.1 *
            Complex.exp (Complex.I * (t : ℂ) * (domSplit (T :: w) (p.1 :: p.2) : ℂ)) *
            (Complex.exp (Complex.I * (t : ℂ) * (lowSplit (T :: w) (p.1 :: p.2) : ℂ)) -
              expITaylor (r + w.length - p.1) (t * lowSplit (T :: w) (p.1 :: p.2)))) := by rfl

/-- Quantitative remainder constant bounding `‖psiRem ... r T w t‖ / |t|^(r + w.length + 1)`. -/
noncomputable def psiRemBound {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) : ℝ :=
  (psiState domSplit lowSplit μ r w).sum fun p c ↦
    ‖μ T.rootLabel.2 T.rootFreq‖ * (‖c‖ / (p.1.factorial : ℝ)) *
      (|lowSplit (T :: w) (p.1 :: p.2)| ^ (r + w.length - p.1 + 1) /
        ((r + w.length - p.1 + 1).factorial : ℝ))

theorem psiRemBound_def {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) :
    psiRemBound domSplit lowSplit μ r T w =
      (psiState domSplit lowSplit μ r w).sum fun p c ↦
        ‖μ T.rootLabel.2 T.rootFreq‖ * (‖c‖ / (p.1.factorial : ℝ)) *
          (|lowSplit (T :: w) (p.1 :: p.2)| ^ (r + w.length - p.1 + 1) /
            ((r + w.length - p.1 + 1).factorial : ℝ)) := by rfl

theorem psiRemBound_nonneg {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) :
    0 ≤ psiRemBound domSplit lowSplit μ r T w := by
  rw [psiRemBound_def]; exact Finsupp.sum_nonneg fun _ _ ↦ by positivity

theorem psiRemBound_nil {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) :
    psiRemBound domSplit lowSplit μ r T [] =
      ‖μ T.rootLabel.2 T.rootFreq‖ *
        (|lowSplit [T] [0]| ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
  rw [psiRemBound_def, psiState_nil, Finsupp.sum_single_index (by simp)]; simp

private lemma psiStateTotalExpPoly_psiStepBasis {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    {r m : ℕ} {T : DecTree ι} {w : Word ι} (hm : m ≤ r + w.length) (ms : List ℕ) :
    psiStateTotalExpPoly domSplit (T :: w) (psiStepBasis domSplit lowSplit μ r T w m ms) =
      ∑ p ∈ Finset.range (r + w.length - m + 1),
        ((Complex.I * μ T.rootLabel.2 T.rootFreq) * Complex.I ^ p *
          (lowSplit (T :: w) (m :: ms) : ℂ) ^ p /
          ((m.factorial : ℂ) * (p.factorial : ℂ))) •
          ibpExpPoly (m + p) (domSplit (T :: w) (m :: ms)) := by
  classical
  rw [psiStepBasis_of_le domSplit lowSplit μ hm, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hnat : Nat.choose (m + p) p * (m.factorial * p.factorial) = (m + p).factorial := by
    have h0 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left p m)
    rw [Nat.add_sub_cancel] at h0; linarith
  have hchoose : ((Nat.choose (m + p) p : ℕ) : ℂ) * ((m.factorial : ℂ) * (p.factorial : ℂ)) =
      ((m + p).factorial : ℂ) := by exact_mod_cast hnat
  have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hpf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  by_cases hdom : domSplit (T :: w) (m :: ms) = 0
  · rw [ite_eq_left hdom, psiStateTotalExpPoly_single,
      psiStepFactor_of_dom_eq_zero domSplit lowSplit μ hdom, hdom, ibpExpPoly_zero, smul_smul]
    congr 1
    have hsucc : ((m + p + 1).factorial : ℂ) = ((m + p + 1 : ℕ) : ℂ) * ((m + p).factorial : ℂ) :=
      by exact_mod_cast Nat.factorial_succ (m + p)
    have hne : ((m + p + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + p)
    have hch : (Nat.choose (m + p) p : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left p m)).ne'
    rw [hsucc, ← hchoose]; field_simp [hmf, hpf, hne, hch]
  · rw [ite_eq_right hdom, map_sum, ibpExpPoly_of_ne_zero (m + p) hdom, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [psiStateTotalExpPoly_single, psiStepFactor_of_dom_ne_zero domSplit lowSplit μ hdom,
      smul_smul]
    congr 1
    have hqf : ((m + p - q).factorial : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (m + p - q)
    have hdomC : (domSplit (T :: w) (m :: ms) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdom
    have hI : Complex.I ^ ((p : ℤ) + (q : ℤ) - 1) = Complex.I ^ p * Complex.I ^ ((q : ℤ) - 1) := by
      rw [← zpow_natCast Complex.I p, ← zpow_add₀ Complex.I_ne_zero]; congr 1; omega
    rw [Int.toNat_natCast q, hI]; field_simp [hmf, hpf, hqf, hdomC]; rw [← hchoose]; ring

/-- Formal `ExpPoly` identity for Proposition `partial_derivative`: the total formal derivative
$\sum_{m=0}^{r+|w|+1} \partial_t \Psi_{m,0}(T :: w)$ equals the sum of lower-part Taylor
truncations of $\Psi_m(T :: w)$ over `(m, ms)` in the support of `psiState r w`. -/
theorem partial_derivative_expPoly {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) :
    (∑ m ∈ Finset.range (r + w.length + 2),
        derivExpPoly (psiExpPoly domSplit lowSplit μ r m false (T :: w))) =
      (psiState domSplit lowSplit μ r w).sum fun p c ↦
        ∑ k ∈ Finset.range (r + w.length - p.1 + 1),
          ((Complex.I * μ T.rootLabel.2 T.rootFreq) * c * Complex.I ^ k *
            (lowSplit (T :: w) (p.1 :: p.2) : ℂ) ^ k /
            ((p.1.factorial : ℂ) * (k.factorial : ℂ))) •
            expBasis (p.1 + k) (domSplit (T :: w) (p.1 :: p.2)) := by
  have hsum :
      (∑ m ∈ Finset.range (r + w.length + 2),
          derivExpPoly (psiExpPoly domSplit lowSplit μ r m false (T :: w))) =
        derivExpPoly (psiStateTotalExpPoly domSplit (T :: w)
          (psiState domSplit lowSplit μ r (T :: w))) := by
    rw [← map_sum, sum_psiExpPoly_eq_stateTotal domSplit lowSplit μ
      (by simp only [List.length_cons]; omega) (List.cons_ne_nil T w)]
  rw [hsum, psiState_cons, Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hle : p.1 ≤ r + w.length := (psiState_support_invariants domSplit lowSplit μ r w hp).1
  rw [map_smul, map_smul, psiStateTotalExpPoly_psiStepBasis domSplit lowSplit μ hle p.2,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, derivExpPoly_ibpExpPoly, smul_smul]; congr 1; ring

/-- Analytic differentiability of the total normal-form character sum
`s ↦ ∑ m ∈ Finset.range (r + w.length + 2), psiVal ... m false (T :: w) s`. -/
theorem hasDerivAt_sum_psiVal {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∑ m ∈ Finset.range (r + w.length + 2),
        psiVal domSplit lowSplit μ r m false (T :: w) s)
      (∑ m ∈ Finset.range (r + w.length + 2),
        evalExpPoly t (derivExpPoly (psiExpPoly domSplit lowSplit μ r m false (T :: w)))) t := by
  simpa only [psiVal_def] using HasDerivAt.fun_sum (u := Finset.range (r + w.length + 2)) fun m _ ↦
    hasDerivAt_evalExpPoly (psiExpPoly domSplit lowSplit μ r m false (T :: w)) t

/-- Repaired Proposition `partial_derivative` (exact algebraic identity):
for any phase splitting satisfying `domSplit [] [] = 0` and
`domSplit (T :: w) (m :: ms) + lowSplit (T :: w) (m :: ms) = ωLetter T + domSplit w ms`,
the difference between $\sum_{m=0}^{r+|w|} \Psi_m(T :: w)(t)$ and
$\sum_{m=0}^{r+|w|+1} \partial_t \Psi_{m,0}(T :: w)(t)$ equals
`psiRem domSplit lowSplit μ r T w t`. -/
theorem partial_derivative_eq_sub {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ)
    (hdomNil : domSplit [] [] = 0)
    (r : ℕ) (T : DecTree ι) (w : Word ι)
    (hsplit : ∀ m ms, domSplit (T :: w) (m :: ms) + lowSplit (T :: w) (m :: ms) =
      ωLetter T + domSplit w ms) (t : ℝ) :
    (∑ m ∈ Finset.range (r + w.length + 1),
        psiInterm ωLetter domSplit lowSplit μ r m (T :: w) t) -
      (∑ m ∈ Finset.range (r + w.length + 2),
        evalExpPoly t (derivExpPoly (psiExpPoly domSplit lowSplit μ r m false (T :: w)))) =
      psiRem domSplit lowSplit μ r T w t := by
  have hlhs :
      (∑ m ∈ Finset.range (r + w.length + 1),
          psiInterm ωLetter domSplit lowSplit μ r m (T :: w) t) =
        evalExpPoly t ((Complex.I * μ T.rootLabel.2 T.rootFreq) •
          (expBasis 0 (ωLetter T) *
            psiStateTotalExpPoly domSplit w (psiState domSplit lowSplit μ r w))) := by
    simp only [psiInterm_def, ← map_sum]
    rw [sum_psiIntermExpPoly_eq_stateTotal ωLetter domSplit lowSplit μ hdomNil T w le_rfl]
  have hrhs :
      (∑ m ∈ Finset.range (r + w.length + 2),
          evalExpPoly t (derivExpPoly (psiExpPoly domSplit lowSplit μ r m false (T :: w)))) =
        (psiState domSplit lowSplit μ r w).sum fun p c ↦
          (Complex.I * μ T.rootLabel.2 T.rootFreq) * (c / (p.1.factorial : ℂ)) *
            ((t : ℂ) ^ p.1 *
              Complex.exp (Complex.I * (t : ℂ) * (domSplit (T :: w) (p.1 :: p.2) : ℂ)) *
              expITaylor (r + w.length - p.1) (t * lowSplit (T :: w) (p.1 :: p.2))) := by
    rw [← map_sum, partial_derivative_expPoly, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum, expITaylor_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_smul, evalExpPoly_expBasis, smul_eq_mul, Complex.ofReal_mul]
    rw [pow_add, mul_pow, mul_pow]; ring
  have hlhs2 :
      evalExpPoly t ((Complex.I * μ T.rootLabel.2 T.rootFreq) •
          (expBasis 0 (ωLetter T) *
            psiStateTotalExpPoly domSplit w (psiState domSplit lowSplit μ r w))) =
        (psiState domSplit lowSplit μ r w).sum fun p c ↦
          (Complex.I * μ T.rootLabel.2 T.rootFreq) * (c / (p.1.factorial : ℂ)) *
            ((t : ℂ) ^ p.1 *
              Complex.exp (Complex.I * (t : ℂ) * (domSplit (T :: w) (p.1 :: p.2) : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (lowSplit (T :: w) (p.1 :: p.2) : ℂ))) := by
    have hst : psiState domSplit lowSplit μ r w =
        ∑ p ∈ (psiState domSplit lowSplit μ r w).support,
          Finsupp.single p (psiState domSplit lowSplit μ r w p) := by
      conv_lhs => rw [← Finsupp.sum_single (psiState domSplit lowSplit μ r w)]
      rfl
    conv_lhs => rw [hst]
    rw [map_sum, Finset.mul_sum, Finset.smul_sum, map_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [psiStateTotalExpPoly_single, mul_smul_comm, expBasis_mul_expBasis, zero_add, smul_smul,
      map_smul, evalExpPoly_expBasis, smul_eq_mul, ← hsplit p.1 p.2, Complex.ofReal_add, mul_add,
      Complex.exp_add]
    ring
  rw [hlhs, hlhs2, hrhs, psiRem_def, Finsupp.sum, Finsupp.sum, Finsupp.sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Sharp quantitative bound for `psiRem`:
$\|\mathrm{psiRem}(r, T, w, t)\| \le |t|^{r + |w| + 1} \cdot \mathrm{psiRemBound}(r, T, w)$. -/
theorem norm_psiRem_le {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) (t : ℝ) :
    ‖psiRem domSplit lowSplit μ r T w t‖ ≤
      |t| ^ (r + w.length + 1) * psiRemBound domSplit lowSplit μ r T w := by
  rw [psiRem_def, psiRemBound_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hle : p.1 ≤ r + w.length := (psiState_support_invariants domSplit lowSplit μ r w hp).1
  have hexp : p.1 + (r + w.length - p.1 + 1) = r + w.length + 1 := by omega
  have hrem := norm_exp_I_sub_expITaylor_le (r + w.length - p.1)
    (t * lowSplit (T :: w) (p.1 :: p.2))
  have hmul : Complex.I * (t : ℂ) * (lowSplit (T :: w) (p.1 :: p.2) : ℂ) =
      Complex.I * ((t * lowSplit (T :: w) (p.1 :: p.2) : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_div,
    Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_real,
    mul_one]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrem (by positivity))
    (by positivity)).trans_eq ?_
  rw [abs_mul, mul_pow, ← hexp, pow_add]; ring

/-- Continuity of `psiRem` in time `t : ℝ`. -/
theorem continuous_psiRem {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ)
    (hdomNil : domSplit [] [] = 0)
    (r : ℕ) (T : DecTree ι) (w : Word ι)
    (hsplit : ∀ m ms, domSplit (T :: w) (m :: ms) + lowSplit (T :: w) (m :: ms) =
      ωLetter T + domSplit w ms) :
    Continuous (psiRem domSplit lowSplit μ r T w) := by
  have heq : psiRem domSplit lowSplit μ r T w = fun t : ℝ ↦
      evalExpPoly t
        ((∑ m ∈ Finset.range (r + w.length + 1),
            psiIntermExpPoly ωLetter domSplit lowSplit μ r m (T :: w)) -
          ∑ m ∈ Finset.range (r + w.length + 2),
            derivExpPoly (psiExpPoly domSplit lowSplit μ r m false (T :: w))) := by
    ext t
    rw [map_sub, map_sum, map_sum]
    simpa only [psiInterm_def] using
      (partial_derivative_eq_sub ωLetter domSplit lowSplit μ hdomNil r T w hsplit t).symm
  rw [heq]; exact continuous_evalExpPoly _

/-- Specialized Proposition `partial_derivative` for the regularity-adaptive splitting
`(adaptiveDomEval, adaptiveLowEval)` from Definition `adaptative_splitting`. -/
theorem partial_derivative_adaptive {ι : Type*} {d : ℕ} (n r : ℕ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (T : DecTree ι) (w : Word ι) (t : ℝ) :
    ‖(∑ m ∈ Finset.range (r + w.length + 1), adaptPsiInterm n r αOrd P κ μ m (T :: w) t) -
        (∑ m ∈ Finset.range (r + w.length + 2),
          evalExpPoly t (derivExpPoly (adaptPsiExpPoly n r αOrd P κ μ m false (T :: w))))‖ ≤
      |t| ^ (r + w.length + 1) *
        psiRemBound (adaptiveDomEval n (r : ℤ) αOrd P κ)
          (adaptiveLowEval n (r : ℤ) αOrd P κ) μ r T w := by
  have heq := partial_derivative_eq_sub (fun S ↦ evalFreqPoly κ (treePhase P S))
    (adaptiveDomEval n (r : ℤ) αOrd P κ) (adaptiveLowEval n (r : ℤ) αOrd P κ) μ
    (adaptiveDomEval_nil n (r : ℤ) αOrd P κ []) r T w
    (fun m ms ↦ adaptiveDomEval_add_adaptiveLowEval n (r : ℤ) αOrd P κ T w m ms) t
  simpa only [adaptPsiInterm_def, adaptPsiExpPoly_def, heq] using
    norm_psiRem_le (adaptiveDomEval n (r : ℤ) αOrd P κ) (adaptiveLowEval n (r : ℤ) αOrd P κ)
      μ r T w t

/-! ### 2. Example `ex_psi` on the cubic NLS corolla -/

private lemma adaptWordDom_nlsCorolla_low {d : ℕ} (hd : 0 < d) {n : ℕ} {r : ℤ}
    (hnr : (n : ℤ) < 2 * (r + 2)) :
    adaptWordDom n r 0 (treePhase (dispBasePoly (nlsDispersion d)))
        [nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)] [0] =
      MvPolynomial.C 2 * symFreqPow d 2 (symVar 0) := by
  classical
  rw [adaptWordDom_cons]
  have hph : treePhase (dispBasePoly (nlsDispersion d))
      (nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)) = nlsCorollaPhase d := by
    rw [treePhase_nlsCorolla, nlsCorollaPhase_def]
  have hnot : ¬ adaptSplitCond n r 0 (treePhase (dispBasePoly (nlsDispersion d)))
      [nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)] [0] := by
    rw [adaptSplitCond_singleton_iff, hph, freqDeg_nlsCorollaPhase hd]
    have hnrR : ((n : ℤ) : ℝ) < ((2 * (r + 2) : ℤ) : ℝ) := by exact_mod_cast hnr
    push_cast at hnrR ⊢
    linarith
  rw [ite_eq_right hnot, List.tail_cons, adaptWordDom_nil, add_zero, hph,
    projDom_nlsCorollaPhase hd]

private lemma adaptiveDomEval_nlsCorolla_low {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : n < 6)
    (k₁ k₂ k₃ : Fin d → ℤ) :
    adaptiveDomEval n 1 0 (dispBasePoly (nlsDispersion d)) ![k₁, k₂, k₃]
      [nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)] [0] = nlsDomPhase k₁ := by
  rw [adaptiveDomEval_def, adaptWordDom_nlsCorolla_low hd (by omega), ← nlsCorollaDomPhase_def,
    evalFreqPoly_nlsCorollaDomPhase]

private lemma adaptiveLowEval_nlsCorolla_low {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : n < 6)
    (k₁ k₂ k₃ : Fin d → ℤ) :
    adaptiveLowEval n 1 0 (dispBasePoly (nlsDispersion d)) ![k₁, k₂, k₃]
      [nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)] [0] = nlsLowPhase k₁ k₂ k₃ := by
  have hsum := adaptiveDomEval_add_adaptiveLowEval n 1 0 (dispBasePoly (nlsDispersion d))
    ![k₁, k₂, k₃] (nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)) [] 0 []
  rw [adaptiveDomEval_nil, add_zero, adaptiveDomEval_nlsCorolla_low hd hn, treePhase_nlsCorolla,
    ← nlsCorollaPhase_def, evalFreqPoly_nlsCorollaPhase, nlsPhase_eq_dom_add_low] at hsum
  linarith

private lemma psiExpPoly_cons_false_unit {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (hdomNil : domSplit [] [] = 0)
    (r m : ℕ) (T : DecTree ι) (w : Word ι) :
    psiExpPoly domSplit lowSplit (fun _ _ ↦ 1) r m false (T :: w) =
      psiStateToExpPoly domSplit (T :: w) m false
        (psiState domSplit lowSplit (fun _ _ ↦ 1) r (T :: w)) := by
  have h := (psiIntermExpPoly_cons_cons (fun _ ↦ 0) domSplit lowSplit (fun _ _ ↦ 1) r m T T w
    ).symm.trans (psiIntermExpPoly_cons_eq (fun _ ↦ 0) domSplit lowSplit (fun _ _ ↦ 1)
      hdomNil r m T (T :: w))
  simp only [mul_one, expBasis_zero_zero, one_mul] at h
  simpa only [inv_smul_smul₀ Complex.I_ne_zero] using congrArg (Complex.I⁻¹ • ·) h

private lemma norm_integral_le_abs_pow_succ_div {f : ℝ → ℂ} {C : ℝ} {n : ℕ}
    (hf : Continuous f) (hbound : ∀ s : ℝ, ‖f s‖ ≤ |s| ^ n * C) (t : ℝ) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ |t| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * C := by
  by_cases ht : 0 ≤ t
  · have hmono : (∫ s in (0 : ℝ)..t, ‖f s‖) ≤ ∫ s in (0 : ℝ)..t, s ^ n * C :=
      intervalIntegral.integral_mono_on ht (hf.norm.intervalIntegrable 0 t)
        (((continuous_pow n).mul continuous_const).intervalIntegrable 0 t) fun s hs ↦ by
          simpa [abs_of_nonneg hs.1] using hbound s
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans (hmono.trans_eq ?_)
    rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero, abs_of_nonneg ht, Nat.cast_succ]
  · push Not at ht
    rw [intervalIntegral.integral_symm, norm_neg]
    have hmono : (∫ s in t..(0 : ℝ), ‖f s‖) ≤ ∫ s in t..(0 : ℝ), (-s) ^ n * C :=
      intervalIntegral.integral_mono_on ht.le (hf.norm.intervalIntegrable t 0)
        (((continuous_neg.pow n).mul continuous_const).intervalIntegrable t 0) fun s hs ↦ by
          simpa [abs_of_nonpos hs.2] using hbound s
    refine (intervalIntegral.norm_integral_le_integral_norm ht.le).trans (hmono.trans_eq ?_)
    have hsub : (∫ s in t..(0 : ℝ), (-s) ^ n * C) = ∫ u in (0 : ℝ)..(-t), u ^ n * C := by
      simpa using intervalIntegral.integral_comp_neg (fun u : ℝ ↦ u ^ n * C) (a := t) (b := 0)
    rw [hsub, intervalIntegral.integral_mul_const, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero, abs_of_neg ht, Nat.cast_succ]

private lemma psiState_nlsCorolla_one {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : n < 6)
    {k₁ k₂ k₃ : Fin d → ℤ} (hdom : nlsDomPhase k₁ ≠ 0) :
    psiState (adaptiveDomEval n 1 0 (dispBasePoly (nlsDispersion d)) ![k₁, k₂, k₃])
        (adaptiveLowEval n 1 0 (dispBasePoly (nlsDispersion d)) ![k₁, k₂, k₃])
        (fun _ _ ↦ 1) 1 [nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)] =
      Finsupp.single (0, [0])
          (-Complex.I * (1 / (Complex.I * (nlsDomPhase k₁ : ℂ)) -
            (Complex.I * (nlsLowPhase k₁ k₂ k₃ : ℂ)) /
              (Complex.I ^ 2 * (nlsDomPhase k₁ : ℂ) ^ 2))) +
        Finsupp.single (1, [0])
          (-Complex.I ^ 2 *
            ((nlsLowPhase k₁ k₂ k₃ : ℂ) / (Complex.I * (nlsDomPhase k₁ : ℂ)))) := by
  set T := nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)
  have hd_eq : adaptiveDomEval n 1 0 (dispBasePoly (nlsDispersion d)) ![k₁, k₂, k₃] [T] [0] =
      nlsDomPhase k₁ := adaptiveDomEval_nlsCorolla_low hd hn k₁ k₂ k₃
  have hl_eq : adaptiveLowEval n 1 0 (dispBasePoly (nlsDispersion d)) ![k₁, k₂, k₃] [T] [0] =
      nlsLowPhase k₁ k₂ k₃ := adaptiveLowEval_nlsCorolla_low hd hn k₁ k₂ k₃
  have hd_ne := hd_eq.symm ▸ hdom
  have hdomC : (nlsDomPhase k₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdom
  rw [psiState_cons, psiState_nil, Finsupp.sum_single_index (by simp),
    psiStepBasis_of_le _ _ _ (by simp : 0 ≤ 1 + ([] : Word (Fin 3)).length)]
  simp only [List.length_nil, add_zero, Nat.sub_zero, Nat.reduceAdd, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  rw [ite_eq_right hd_ne, ite_eq_right hd_ne]
  simp only [zero_add, psiStepFactor_of_dom_ne_zero _ _ _ hd_ne, hd_eq, hl_eq, smul_add,
    Finsupp.smul_single, smul_eq_mul, Nat.sub_self, Nat.choose_self, Int.toNat_zero, Int.toNat_one,
    pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, mul_one, zero_sub, zpow_neg_one, Complex.inv_I]
  have hI0 : Complex.I ^ ((1 : ℤ) + 0 - 1) = 1 := by norm_num
  have hI1 : Complex.I ^ ((1 : ℤ) + 1 - 1) = Complex.I := by norm_num
  rw [hI0, hI1, ← add_assoc, add_right_comm (Finsupp.single (0, [0]) _), ← Finsupp.single_add]
  congr 1
  · congr 1; field_simp [Complex.I_ne_zero, hdomC]; simp only [Complex.I_sq]; ring
  · congr 1; field_simp [Complex.I_ne_zero, hdomC]

private lemma treeOsc_nlsCorolla_unit {d : ℕ} (κ : Fin 3 → Fin d → ℤ) (t : ℝ) :
    treeOsc (fun o k ↦ evalFreqPoly κ (edgePoly (dispBasePoly (nlsDispersion d)) o k))
        (fun _ _ ↦ 1) (nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)) t =
      -Complex.I * ∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I * (s : ℂ) *
          (evalFreqPoly κ (treePhase (dispBasePoly (nlsDispersion d))
            (nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2))) : ℂ)) := by
  set T := nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)
  set P := dispBasePoly (nlsDispersion d)
  set ω : EdgeLabel → SymFreq (Fin 3) → ℝ := fun o k ↦ evalFreqPoly κ (edgePoly P o k)
  have hcor : rootCorolla T = T := by
    simp [T, nlsCorolla_def, rootCorolla_def, plantT2_def, leaf_def]
  have hup : upperForest T = 0 := by
    simp [T, nlsCorolla_def, upperForest_def, plantT2_def, leaf_def]
  have hrt : T.rootLabel.1 = .t2 := by simp [T, nlsCorolla_def, plantT2_def]
  have hchild : ∀ c ∈ T.children, c.rootLabel.1 = .t1 := by
    intro c hc
    simp only [T, nlsCorolla_def, plantT2_def, DecTree.children_plant, Multiset.insert_eq_cons,
      Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp [leaf_def]
  rw [treeOsc_eq_rootCorolla_integral ω (fun _ _ ↦ 1) hrt hchild, hcor, hup,
    ← evalFreqPoly_treePhase]
  simp

/-- Example `ex_psi` (first term): exact closed form of $\Psi^{n,1}_{0,1}([T])(t)$ for every
`n < 6` on the cubic NLS corolla $T$ with $|\nabla|^\alpha \equiv 1$ and
$\Phi_{\mathrm{dom}}(k_1) = 2 k_1^2 \ne 0$. -/
theorem ex_psi_zero_one {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : n < 6) {k₁ k₂ k₃ : Fin d → ℤ}
    (hdom : nlsDomPhase k₁ ≠ 0) (t : ℝ) :
    adaptPsiVal n 1 0 (dispBasePoly (nlsDispersion d)) ![k₁, k₂, k₃] (fun _ _ ↦ 1) 0 true
        [nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)] t =
      (-Complex.I * (1 / (Complex.I * (nlsDomPhase k₁ : ℂ)) -
        (Complex.I * (nlsLowPhase k₁ k₂ k₃ : ℂ)) /
          (Complex.I ^ 2 * (nlsDomPhase k₁ : ℂ) ^ 2))) *
        (Complex.exp (Complex.I * (t : ℂ) * (nlsDomPhase k₁ : ℂ)) - 1) := by
  rw [adaptPsiVal_def, Nat.cast_one, psiVal_zero_true_eq_sub, psiVal_def, psiVal_def,
    psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil n 1 0 _ _ []),
    psiState_nlsCorolla_one hd hn hdom]
  simp only [map_add, psiStateToExpPoly_single, adaptiveDomEval_nlsCorolla_low hd hn k₁ k₂ k₃,
    ite_true, ite_false, one_ne_zero, Bool.false_eq_true, false_and, sub_zero, add_zero, map_smul,
    evalExpPoly_expBasis, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, smul_eq_mul,
    one_mul, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
  ring

/-- Example `ex_psi` (second term): exact closed form of $\Psi^{n,1}_{1,0}([T])(t)$ for every
`n < 6` on the cubic NLS corolla $T$ with $|\nabla|^\alpha \equiv 1$ and
$\Phi_{\mathrm{dom}}(k_1) = 2 k_1^2 \ne 0$. -/
theorem ex_psi_one_zero {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : n < 6) {k₁ k₂ k₃ : Fin d → ℤ}
    (hdom : nlsDomPhase k₁ ≠ 0) (t : ℝ) :
    adaptPsiVal n 1 0 (dispBasePoly (nlsDispersion d)) ![k₁, k₂, k₃] (fun _ _ ↦ 1) 1 false
        [nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)] t =
      -Complex.I ^ 2 * (t : ℂ) *
        ((nlsLowPhase k₁ k₂ k₃ : ℂ) / (Complex.I * (nlsDomPhase k₁ : ℂ))) *
        Complex.exp (Complex.I * (t : ℂ) * (nlsDomPhase k₁ : ℂ)) := by
  rw [adaptPsiVal_def, Nat.cast_one, psiVal_def,
    psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil n 1 0 _ _ []),
    psiState_nlsCorolla_one hd hn hdom]
  simp only [map_add, psiStateToExpPoly_single, adaptiveDomEval_nlsCorolla_low hd hn k₁ k₂ k₃,
    ite_true, ite_false, zero_ne_one, Bool.false_eq_true, false_and, sub_zero, zero_add, map_smul,
    evalExpPoly_expBasis, pow_one, Nat.factorial_one, Nat.cast_one, div_one, smul_eq_mul]
  ring

/-- Example `ex_psi` (approximation bound) for every `n < 6`:
$\|(\Pi T)(t) - (\Psi^{n,1}_{0,1}([T])(t) + \Psi^{n,1}_{1,0}([T])(t))\|
  \le \frac{|t|^3}{3!} |\Phi_{\mathrm{low}}(\bar{k})|^2$. -/
theorem ex_psi_approx_bound {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : n < 6) {k₁ k₂ k₃ : Fin d → ℤ}
    (hdom : nlsDomPhase k₁ ≠ 0) (t : ℝ) :
    ‖treeOsc (fun o k ↦ evalFreqPoly ![k₁, k₂, k₃] (edgePoly (dispBasePoly (nlsDispersion d)) o k))
          (fun _ _ ↦ 1) (nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)) t -
        (adaptPsiVal n 1 0 (dispBasePoly (nlsDispersion d)) ![k₁, k₂, k₃] (fun _ _ ↦ 1) 0 true
            [nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)] t +
          adaptPsiVal n 1 0 (dispBasePoly (nlsDispersion d)) ![k₁, k₂, k₃] (fun _ _ ↦ 1) 1 false
            [nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)] t)‖ ≤
      |t| ^ 3 / 6 * |nlsLowPhase k₁ k₂ k₃| ^ 2 := by
  set T := nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)
  set P := dispBasePoly (nlsDispersion d)
  set κ : Fin 3 → Fin d → ℤ := ![k₁, k₂, k₃]
  set ω : EdgeLabel → SymFreq (Fin 3) → ℝ := fun o k ↦ evalFreqPoly κ (edgePoly P o k)
  have hpi := treeOsc_nlsCorolla_unit κ t
  have hlowEval := adaptiveLowEval_nlsCorolla_low hd hn k₁ k₂ k₃
  have hrem_int :
      treeOsc ω (fun _ _ ↦ 1) T t -
        (adaptPsiVal n 1 0 P κ (fun _ _ ↦ 1) 0 true [T] t +
          adaptPsiVal n 1 0 P κ (fun _ _ ↦ 1) 1 false [T] t) =
      ∫ s in (0 : ℝ)..t,
        psiRem (adaptiveDomEval n 1 0 P κ) (adaptiveLowEval n 1 0 P κ) (fun _ _ ↦ 1) 1 T [] s := by
    have hdeg2 : psiExpPoly (adaptiveDomEval n 1 0 P κ) (adaptiveLowEval n 1 0 P κ)
        (fun _ _ ↦ 1) 1 2 false [T] = 0 := by
      rw [psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil n 1 0 P κ []),
        psiState_nlsCorolla_one hd hn hdom]
      simp [psiStateToExpPoly_single]
    have hpd' : ∀ s : ℝ,
        psiRem (adaptiveDomEval n 1 0 P κ) (adaptiveLowEval n 1 0 P κ) (fun _ _ ↦ 1) 1 T [] s =
          -Complex.I * Complex.exp (Complex.I * (s : ℂ) * (evalFreqPoly κ (treePhase P T) : ℂ)) -
            (evalExpPoly s (derivExpPoly (adaptPsiExpPoly n 1 0 P κ (fun _ _ ↦ 1) 0 false [T])) +
              evalExpPoly s
                (derivExpPoly (adaptPsiExpPoly n 1 0 P κ (fun _ _ ↦ 1) 1 false [T]))) := by
      intro s
      have heq := partial_derivative_eq_sub (fun S ↦ evalFreqPoly κ (treePhase P S))
        (adaptiveDomEval n 1 0 P κ) (adaptiveLowEval n 1 0 P κ) (fun _ _ ↦ 1)
        (adaptiveDomEval_nil n 1 0 P κ []) 1 T []
        (fun m ms ↦ adaptiveDomEval_add_adaptiveLowEval n 1 0 P κ T [] m ms) s
      rw [← heq]
      simp only [List.length_nil, add_zero, Nat.reduceAdd, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, psiInterm_singleton, ite_true, mul_one,
        adaptPsiExpPoly_def, Nat.cast_one, hdeg2, map_zero]
      simp
    rw [intervalIntegral.integral_congr fun s _ ↦ hpd' s]
    have hcontE : Continuous fun s : ℝ ↦
        -Complex.I * Complex.exp (Complex.I * (s : ℂ) * (evalFreqPoly κ (treePhase P T) : ℂ)) := by
      convert continuous_evalExpPoly ((-Complex.I) • expBasis 0 (evalFreqPoly κ (treePhase P T)))
        using 1
      ext s; simp
    have hcontD : Continuous fun s : ℝ ↦
        evalExpPoly s (derivExpPoly (adaptPsiExpPoly n 1 0 P κ (fun _ _ ↦ 1) 0 false [T])) +
          evalExpPoly s (derivExpPoly (adaptPsiExpPoly n 1 0 P κ (fun _ _ ↦ 1) 1 false [T])) :=
      (continuous_evalExpPoly _).add (continuous_evalExpPoly _)
    rw [intervalIntegral.integral_sub (hcontE.intervalIntegrable 0 t)
        (hcontD.intervalIntegrable 0 t),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((continuous_evalExpPoly _).intervalIntegrable 0 t)
        ((continuous_evalExpPoly _).intervalIntegrable 0 t),
      adaptPsiExpPoly_def, adaptPsiExpPoly_def, integral_deriv_psiVal_zero,
      integral_deriv_psiVal_of_ne_zero _ _ _ _ one_ne_zero, ← adaptPsiVal_def, ← adaptPsiVal_def,
      ← hpi]
  rw [hrem_int]
  have hcont := continuous_psiRem (fun S ↦ evalFreqPoly κ (treePhase P S))
    (adaptiveDomEval n 1 0 P κ) (adaptiveLowEval n 1 0 P κ) (fun _ _ ↦ 1)
    (adaptiveDomEval_nil n 1 0 P κ []) 1 T []
    (fun m ms ↦ adaptiveDomEval_add_adaptiveLowEval n 1 0 P κ T [] m ms)
  have hbound : ∀ s : ℝ,
      ‖psiRem (adaptiveDomEval n 1 0 P κ) (adaptiveLowEval n 1 0 P κ) (fun _ _ ↦ 1) 1 T [] s‖ ≤
        |s| ^ 2 * (|nlsLowPhase k₁ k₂ k₃| ^ 2 / 2) := fun s ↦ by
    have h := norm_psiRem_le (adaptiveDomEval n 1 0 P κ) (adaptiveLowEval n 1 0 P κ)
      (fun _ _ ↦ 1) 1 T [] s
    rw [psiRemBound_nil, hlowEval] at h; simpa [Nat.factorial] using h
  refine (norm_integral_le_abs_pow_succ_div (n := 2) hcont hbound t).trans_eq ?_
  norm_num; ring

/-! ### 3. Counterexamples to the printed typos in Definition `def_Phi` and Proposition
`partial_derivative` -/

/-- Counterexample 1 to the printed sum upper bound `m ≤ r` in Proposition `partial_derivative`
(zero dominant-phase regime): for `r = 1`, `w = [T]` (`|w| = 1`), `domSplit ≡ 0`, `lowSplit ≡ 0`,
`ωLetter ≡ 0`, `μ ≡ 1`, and `t = 1`, the exact Taylor remainder vanishes identically while the
printed truncation `∑_{m=0}^1` has LHS `= 1` (from the `m = 1` term) and RHS `= 0` (since
`psiState` on `[T, T]` is supported at `m = 2`). -/
theorem partial_derivative_printed_sum_bound_zero_dom_counterexample :
    ∃ (T : DecTree (Fin 3)) (w : Word (Fin 3)) (t : ℝ),
      w.length = 1 ∧
      psiRem (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) 1 T w t = 0 ∧
      (∑ m ∈ Finset.range (1 + 1),
          psiInterm (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) 1 m (T :: w) t) ≠
        (∑ m ∈ Finset.range (1 + 1),
          evalExpPoly t (derivExpPoly
            (psiExpPoly (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) 1 m false (T :: w)))) := by
  let T : DecTree (Fin 3) := nlsCorolla (symVar 0) (symVar 1) (symVar 2)
  refine ⟨T, [T], 1, rfl, ?_, ?_⟩
  · rw [psiRem_def, Finsupp.sum]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [expITaylor_zero_arg]
  · have h1 : psiState (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (1 : ℂ)) 1 [T] =
        Finsupp.single (1, [0]) (-Complex.I) := by
      rw [psiState_cons, psiState_nil, Finsupp.sum_single_index (by simp),
        psiStepBasis_of_le _ _ _ (by simp : 0 ≤ 1 + ([] : Word (Fin 3)).length)]
      simp [Finset.sum_range_succ, psiStepFactor_of_dom_eq_zero]
    have h2 : psiState (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (1 : ℂ)) 1 [T, T] =
        Finsupp.single (2, [1, 0]) (1 : ℂ) := by
      rw [psiState_cons, h1, Finsupp.sum_single_index (by simp),
        psiStepBasis_of_le _ _ _ (by simp : 1 ≤ 1 + ([T] : Word (Fin 3)).length)]
      simp [Finset.sum_range_succ, psiStepFactor_of_dom_eq_zero]
    have hLHS : (∑ m ∈ Finset.range (1 + 1),
        psiInterm (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) 1 m [T, T] 1) = 1 := by
      simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        psiInterm_cons_of_ne_nil _ _ _ _ _ _ _ (List.cons_ne_nil T []), psiVal_def,
        psiExpPoly_cons_false_unit (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) rfl, h1,
        psiStateToExpPoly_single]
      simp
    have hRHS : (∑ m ∈ Finset.range (1 + 1), evalExpPoly 1 (derivExpPoly
        (psiExpPoly (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) 1 m false [T, T]))) = 0 := by
      simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        psiExpPoly_cons_false_unit (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) rfl, h2,
        psiStateToExpPoly_single]
      simp
    rw [hLHS, hRHS]; exact one_ne_zero

private lemma adaptWordDom_nlsCorolla_pair_r0 :
    adaptWordDom 2 0 0 (treePhase (dispBasePoly (nlsDispersion 1)))
        [nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2),
         nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)] [0, 0] =
      MvPolynomial.C 4 * symFreqPow 1 2 (symVar 0) := by
  classical
  set T := nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)
  set φ := treePhase (dispBasePoly (nlsDispersion 1))
  have hcand : φ T + adaptWordDom 2 0 0 φ [T] [0] =
      MvPolynomial.C 4 * symFreqPow 1 2 (symVar 0) + nlsCorollaLowPhase 1 := by
    have hph : φ T = nlsCorollaPhase 1 := by
      dsimp only [φ, T]; rw [treePhase_nlsCorolla, nlsCorollaPhase_def]
    rw [hph, adaptWordDom_nlsCorolla_low (by norm_num) (by norm_num : (2 : ℤ) < 2 * (0 + 2)),
      nlsCorollaPhase_eq_dom_add_low, nlsCorollaDomPhase_def]
    have h4 : (MvPolynomial.C (4 : ℝ) : FreqPoly (Fin 3) 1) =
        MvPolynomial.C 2 + MvPolynomial.C 2 := by rw [← map_add]; norm_num
    rw [h4]; ring
  have hdeg : freqDeg (φ T + adaptWordDom 2 0 0 φ [T] [0]) = 2 := by
    rw [hcand]
    have hdom : freqDeg (MvPolynomial.C 4 * symFreqPow 1 2 (symVar (0 : Fin 3))) = 2 := by
      rw [freqDeg_C_mul (by norm_num), freqDeg_symFreqPow_symVar (by norm_num) 2 0]
    rw [freqDeg_add_eq_left_of_lt (hdom.symm ▸ (freqDeg_nlsCorollaLowPhase_le 1).trans_lt
      (by norm_num)), hdom]
  have hnot : ¬ adaptSplitCond 2 0 0 φ [T, T] [0, 0] := by
    rw [adaptSplitCond_cons]; simp [hdeg, wordPrefix_def]
  have hproj : projDom (φ T + adaptWordDom 2 0 0 φ [T] [0]) =
      MvPolynomial.C 4 * symFreqPow 1 2 (symVar 0) := by
    rw [hcand]
    simpa only [Finset.sum_singleton, Int.cast_ofNat] using
      projDom_of_purePow_add_lower (ι := Fin 3) (d := 1) (p := 2) (by omega) (by norm_num)
        (a := 4) (by decide) (S := {0}) (Finset.singleton_nonempty 0)
        ((freqDeg_nlsCorollaLowPhase_le 1).trans_lt (by norm_num))
  rw [adaptWordDom_cons, ite_eq_right hnot, List.tail_cons, hproj]

/-- Counterexample 2 to the printed sum upper bound `m ≤ r` in Proposition `partial_derivative`
(nonzero dominant- and lower-phase cubic NLS regime): on the cubic NLS corolla `T` in dimension
`d = 1` with `n = 2`, `r = 0`, `α = 0`, `w = [T]`, `μ ≡ 1`, and frequencies
`(k₁, k₂, k₃) = (1, 0, 1)`, the adaptive phases satisfy `adaptiveDomEval ... [T] [0] = 2 ≠ 0`,
`adaptiveDomEval ... [T, T] [0, 0] = 4 ≠ 0`, and `adaptiveLowEval ... [T, T] [0, 0] = -2 ≠ 0`.
At `t = 0`, `psiRem` vanishes while the printed `m ≤ 0` truncation has LHS `= -i / 2` and
RHS `= -3i / 4`, leaving a nonzero discrepancy `i / 4` from the omitted `m = 1` derivative. -/
theorem partial_derivative_printed_sum_bound_nonzero_dom_counterexample :
    ∃ (κ : Fin 3 → Fin 1 → ℤ) (T : DecTree (Fin 3)) (w : Word (Fin 3)) (t : ℝ),
      w.length = 1 ∧
      adaptiveDomEval 2 0 0 (dispBasePoly (nlsDispersion 1)) κ w [0] ≠ 0 ∧
      adaptiveDomEval 2 0 0 (dispBasePoly (nlsDispersion 1)) κ (T :: w) [0, 0] ≠ 0 ∧
      adaptiveLowEval 2 0 0 (dispBasePoly (nlsDispersion 1)) κ (T :: w) [0, 0] ≠ 0 ∧
      psiRem (adaptiveDomEval 2 0 0 (dispBasePoly (nlsDispersion 1)) κ)
        (adaptiveLowEval 2 0 0 (dispBasePoly (nlsDispersion 1)) κ) (fun _ _ ↦ 1) 0 T w t = 0 ∧
      (∑ m ∈ Finset.range (0 + 1),
          adaptPsiInterm 2 0 0 (dispBasePoly (nlsDispersion 1)) κ (fun _ _ ↦ 1) m (T :: w) t) ≠
        (∑ m ∈ Finset.range (0 + 1),
          evalExpPoly t (derivExpPoly
            (adaptPsiExpPoly 2 0 0 (dispBasePoly (nlsDispersion 1)) κ
              (fun _ _ ↦ 1) m false (T :: w)))) := by
  let k₁ : Fin 1 → ℤ := fun _ ↦ 1
  let k₂ : Fin 1 → ℤ := fun _ ↦ 0
  let k₃ : Fin 1 → ℤ := fun _ ↦ 1
  let κ : Fin 3 → Fin 1 → ℤ := ![k₁, k₂, k₃]
  let P := dispBasePoly (ι := Fin 3) (nlsDispersion 1)
  let T : DecTree (Fin 3) := nlsCorolla (symVar 0) (symVar 1) (symVar 2)
  have hdom1 : adaptiveDomEval 2 0 0 P κ [T] [0] = 2 := by
    rw [adaptiveDomEval_def,
      adaptWordDom_nlsCorolla_low (by norm_num) (by norm_num : (2 : ℤ) < 2 * (0 + 2)),
      ← nlsCorollaDomPhase_def, evalFreqPoly_nlsCorollaDomPhase, nlsDomPhase_def, freqVecPow_def]
    simp [k₁]
  have hdom2 : adaptiveDomEval 2 0 0 P κ [T, T] [0, 0] = 4 := by
    rw [adaptiveDomEval_def, adaptWordDom_nlsCorolla_pair_r0, map_mul, evalFreqPoly_C,
      evalFreqPoly_symFreqPow]
    simp [κ, k₁, freqVecPow_def]
  have hlow2 : adaptiveLowEval 2 0 0 P κ [T, T] [0, 0] = -2 := by
    have hsum := adaptiveDomEval_add_adaptiveLowEval 2 0 0 P κ T [T] 0 [0]
    rw [hdom1, hdom2, treePhase_nlsCorolla, ← nlsCorollaPhase_def, evalFreqPoly_nlsCorollaPhase,
      nlsPhase_eq_dom_add_low, nlsDomPhase_def, nlsLowPhase_def] at hsum
    simp [k₁, k₂, k₃, freqVecPow_def, freqVecDot_def] at hsum; linarith
  refine ⟨κ, T, [T], 0, rfl, by rw [hdom1]; norm_num, by rw [hdom2]; norm_num,
    by rw [hlow2]; norm_num, ?_, ?_⟩
  · have hle := norm_psiRem_le (adaptiveDomEval 2 0 0 P κ) (adaptiveLowEval 2 0 0 P κ)
      (fun _ _ ↦ 1) 0 T [T] 0
    simpa [norm_le_zero_iff] using hle
  · have hdom1_ne : adaptiveDomEval 2 0 0 P κ [T] [0] ≠ 0 := by rw [hdom1]; norm_num
    have hdom2_ne : adaptiveDomEval 2 0 0 P κ [T, T] [0, 0] ≠ 0 := by rw [hdom2]; norm_num
    have hst1 : psiState (adaptiveDomEval 2 0 0 P κ) (adaptiveLowEval 2 0 0 P κ)
        (fun _ _ ↦ 1) 0 [T] = Finsupp.single (0, [0]) (-(1 / 2 : ℂ)) := by
      rw [psiState_cons, psiState_nil, Finsupp.sum_single_index (by simp),
        psiStepBasis_of_le _ _ _ (by simp : 0 ≤ 0 + ([] : Word (Fin 3)).length)]
      simp only [List.length_nil, add_zero, Nat.sub_zero, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]
      rw [ite_eq_right hdom1_ne]
      simp [psiStepFactor_of_dom_ne_zero _ _ _ hdom1_ne, hdom1]
    have hst2 : psiState (adaptiveDomEval 2 0 0 P κ) (adaptiveLowEval 2 0 0 P κ)
        (fun _ _ ↦ 1) 0 [T, T] =
        Finsupp.single (0, [0, 0]) (-(3 / 16 : ℂ)) +
          Finsupp.single (1, [0, 0]) (Complex.I / 4) := by
      rw [psiState_cons, hst1, Finsupp.sum_single_index (by simp),
        psiStepBasis_of_le _ _ _ (by simp : 0 ≤ 0 + ([T] : Word (Fin 3)).length)]
      simp only [List.length_singleton, zero_add, Nat.sub_zero, Nat.reduceAdd,
        Finset.sum_range_succ, Finset.sum_range_zero]
      rw [ite_eq_right hdom2_ne, ite_eq_right hdom2_ne]
      simp only [zero_add, psiStepFactor_of_dom_ne_zero _ _ _ hdom2_ne, hdom2, hlow2, smul_add,
        Finsupp.smul_single, smul_eq_mul, Nat.sub_self, Nat.choose_self, Int.toNat_zero,
        Int.toNat_one, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, mul_one, zero_sub,
        zpow_neg_one, Complex.inv_I]
      rw [show Complex.I ^ ((1 : ℤ) + 0 - 1) = 1 by norm_num,
        show Complex.I ^ ((1 : ℤ) + 1 - 1) = Complex.I by norm_num,
        ← add_assoc, add_right_comm (Finsupp.single (0, [0, 0]) _), ← Finsupp.single_add]
      congr 1
      · congr 1; simp; norm_num
      · congr 1; push_cast; ring
    have hLHS : (∑ m ∈ Finset.range (0 + 1),
        adaptPsiInterm 2 0 0 P κ (fun _ _ ↦ 1) m [T, T] 0) = -Complex.I / 2 := by
      simp only [Nat.reduceAdd, Finset.sum_range_one, adaptPsiInterm_def, Nat.cast_zero,
        psiInterm_cons_of_ne_nil _ _ _ _ _ _ _ (List.cons_ne_nil T []), psiVal_def,
        psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 2 0 0 P κ []), hst1,
        psiStateToExpPoly_single]
      simp; ring
    have hRHS : (∑ m ∈ Finset.range (0 + 1), evalExpPoly 0 (derivExpPoly
        (adaptPsiExpPoly 2 0 0 P κ (fun _ _ ↦ 1) m false [T, T]))) =
          -(3 / 4 : ℂ) * Complex.I := by
      simp only [Nat.reduceAdd, Finset.sum_range_one, adaptPsiExpPoly_def, Nat.cast_zero,
        psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 2 0 0 P κ []), hst2, map_add,
        psiStateToExpPoly_single, hdom2]
      simp [expBasis_def]; ring
    rw [hLHS, hRHS]
    exact fun heq ↦ Complex.I_ne_zero (by linear_combination 4 * heq)

/-- Counterexample to substituting `q_j = -1` literally into `i^(p_j + q_j - 1)` in Definition
`def_Phi` when the dominant phase vanishes: for every `p : ℕ`, `i^(p + (-1) - 1) = -i^p` has the
opposite sign to `+i^p`. Concretely, on the cubic NLS corolla `T` with `d = 1`, `n = 6`, `r = 0`,
`α = 0`, `κ ≡ 0`, and `μ ≡ 1`, `adaptiveDomEval` vanishes, the repaired character
`adaptPsiVal ... 1 false [T] t` equals the exact oscillatory integral `treeOsc ... T t`, while
substituting `q = -1` literally into `i^(p + q - 1)` produces a function whose derivative has the
opposite sign to `adaptPsiInterm ... 0 [T] t` and disagrees with `treeOsc ... T t` at `t = 1`. -/
theorem def_Phi_q_neg_one_sign_counterexample :
    (∀ p : ℕ, Complex.I ^ ((p : ℤ) + (-1 : ℤ) - 1) = -(Complex.I ^ p)) ∧
    ∃ (κ : Fin 3 → Fin 1 → ℤ) (T : DecTree (Fin 3)) (t : ℝ),
      adaptiveDomEval 6 0 0 (dispBasePoly (nlsDispersion 1)) κ [T] [0] = 0 ∧
      adaptPsiVal 6 0 0 (dispBasePoly (nlsDispersion 1)) κ (fun _ _ ↦ 1) 1 false [T] t =
        treeOsc (fun o k ↦ evalFreqPoly κ (edgePoly (dispBasePoly (nlsDispersion 1)) o k))
          (fun _ _ ↦ 1) T t ∧
      let litVal : ℝ → ℂ := fun s ↦
        -((s : ℂ) ^ 1 / (Nat.factorial 1 : ℂ)) *
          (Complex.I ^ ((0 : ℤ) + (-1 : ℤ) - 1) * (Nat.choose (0 + 0) 0 : ℂ) *
            (Complex.I * 1) *
            ((adaptiveLowEval 6 0 0 (dispBasePoly (nlsDispersion 1)) κ [T] [0] : ℂ) ^ 0 /
              (adaptiveDomEval 6 0 0 (dispBasePoly (nlsDispersion 1)) κ [T] [0] : ℂ) ^ 0) *
            Complex.exp (Complex.I * (s : ℂ) *
              (adaptiveDomEval 6 0 0 (dispBasePoly (nlsDispersion 1)) κ [T] [0] : ℂ)))
      HasDerivAt litVal
          (-adaptPsiInterm 6 0 0 (dispBasePoly (nlsDispersion 1)) κ (fun _ _ ↦ 1) 0 [T] t) t ∧
        litVal t ≠
          treeOsc (fun o k ↦ evalFreqPoly κ (edgePoly (dispBasePoly (nlsDispersion 1)) o k))
            (fun _ _ ↦ 1) T t := by
  refine ⟨fun p ↦ ?_, ?_⟩
  · rw [show (p : ℤ) + (-1 : ℤ) - 1 = (p : ℤ) + (-2 : ℤ) by omega,
      zpow_add₀ Complex.I_ne_zero, zpow_natCast, show Complex.I ^ (-2 : ℤ) = -1 by norm_num]
    ring
  · let κ : Fin 3 → Fin 1 → ℤ := fun _ _ ↦ 0
    let P := dispBasePoly (ι := Fin 3) (nlsDispersion 1)
    let T : DecTree (Fin 3) := nlsCorolla (symVar 0) (symVar 1) (symVar 2)
    have hdom0 : adaptiveDomEval 6 0 0 P κ [T] [0] = 0 := by
      classical
      rw [adaptiveDomEval_def, adaptWordDom_cons]
      have hcond : adaptSplitCond 6 0 0 (treePhase P) [T] [0] := by
        rw [adaptSplitCond_singleton_iff, treePhase_nlsCorolla, ← nlsCorollaPhase_def,
          freqDeg_nlsCorollaPhase (by norm_num)]
        norm_num
      rw [ite_eq_left hcond, map_zero]
    have hph0 : evalFreqPoly κ (treePhase P T) = 0 := by
      have hκ : κ = ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0] := by ext i j; fin_cases i <;> rfl
      rw [hκ, treePhase_nlsCorolla, ← nlsCorollaPhase_def, evalFreqPoly_nlsCorollaPhase,
        nlsPhase_def]
      simp [freqVecPow_def]
    have hosc : treeOsc (fun o k ↦ evalFreqPoly κ (edgePoly P o k)) (fun _ _ ↦ 1) T 1 =
        -Complex.I := by rw [treeOsc_nlsCorolla_unit, hph0]; simp
    have hst : psiState (adaptiveDomEval 6 0 0 P κ) (adaptiveLowEval 6 0 0 P κ)
        (fun _ _ ↦ 1) 0 [T] = Finsupp.single (1, [0]) (-Complex.I) := by
      rw [psiState_cons, psiState_nil, Finsupp.sum_single_index (by simp),
        psiStepBasis_of_le _ _ _ (by simp : 0 ≤ 0 + ([] : Word (Fin 3)).length)]
      simp only [List.length_nil, add_zero, Nat.sub_zero, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]
      rw [ite_eq_left hdom0, psiStepFactor_of_dom_eq_zero _ _ _ hdom0]; simp
    have hpsi : adaptPsiVal 6 0 0 P κ (fun _ _ ↦ 1) 1 false [T] 1 = -Complex.I := by
      rw [adaptPsiVal_def, Nat.cast_zero, psiVal_def,
        psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 6 0 0 P κ []), hst,
        psiStateToExpPoly_single]
      simp [hdom0]
    have hinterm : adaptPsiInterm 6 0 0 P κ (fun _ _ ↦ 1) 0 [T] 1 = -Complex.I := by
      rw [adaptPsiInterm_def, psiInterm_singleton]; simp [hph0]
    have hlit : ∀ s : ℝ,
        -((s : ℂ) ^ 1 / (Nat.factorial 1 : ℂ)) *
          (Complex.I ^ ((0 : ℤ) + (-1 : ℤ) - 1) * (Nat.choose (0 + 0) 0 : ℂ) *
            (Complex.I * 1) *
            ((adaptiveLowEval 6 0 0 (dispBasePoly (nlsDispersion 1)) κ [T] [0] : ℂ) ^ 0 /
              (adaptiveDomEval 6 0 0 (dispBasePoly (nlsDispersion 1)) κ [T] [0] : ℂ) ^ 0) *
            Complex.exp (Complex.I * (s : ℂ) *
              (adaptiveDomEval 6 0 0 (dispBasePoly (nlsDispersion 1)) κ [T] [0] : ℂ))) =
          Complex.I * (s : ℂ) := fun s ↦ by
      have hdom0' : adaptiveDomEval 6 0 0 (dispBasePoly (nlsDispersion 1)) κ [T] [0] = 0 := hdom0
      simp [hdom0']; ring
    refine ⟨κ, T, 1, hdom0, hpsi.trans hosc.symm, ?_, ?_⟩
    · rw [funext hlit, hinterm, neg_neg]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).const_mul Complex.I
    · change _ ≠ treeOsc (fun o k ↦ evalFreqPoly κ (edgePoly P o k)) (fun _ _ ↦ 1) T 1
      dsimp only
      rw [hlit 1, hosc, Complex.ofReal_one]
      exact fun heq ↦ Complex.I_ne_zero (by linear_combination heq / 2)

/-- Counterexample to restricting `p_j = r + j - 1 - m_j` as an equality in
`\eqref{bound_Taylor_expansion}` (Definition `def_Phi`): in Example `ex_psi` (`d = 1`, `n = 2`,
`r = 1`, `α = 0`, `w = [T]`, `μ ≡ 1`), keeping only trajectories with `p₁ = 1` retains
`([1], [1])` at `m = 0` and `([1], [0])` at `m = 1` while omitting `([0], [0])` at `m = 0`. At
`(k₁, k₂, k₃) = (1, 0, 0)` and `t = π / 2`, `nlsDomPhase k₁ = 2 ≠ 0` and `nlsLowPhase = 0`, so
the `p₁ = 1`-only formula vanishes, disagreeing with `adaptPsiVal ... 0 true [T] (π / 2) = 1` and
violating the Example `ex_psi` integral approximation bound `|t|^3 / 6 * |Φ_low|^2 = 0`. -/
theorem def_Phi_p_equality_counterexample :
    ∃ (k₁ k₂ k₃ : Fin 1 → ℤ) (t : ℝ),
      nlsDomPhase k₁ ≠ 0 ∧
      let P := dispBasePoly (ι := Fin 3) (nlsDispersion 1)
      let κ : Fin 3 → Fin 1 → ℤ := ![k₁, k₂, k₃]
      let T := nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)
      let dom := adaptiveDomEval 2 1 0 P κ
      let low := adaptiveLowEval 2 1 0 P κ
      let psiEq01 : ℂ :=
        -((t : ℂ) ^ 0 / (Nat.factorial 0 : ℂ)) *
          trajProd dom low (fun _ _ ↦ 1) [T] [1] [1] *
          (Complex.exp (Complex.I * (t : ℂ) * (dom [T] [0] : ℂ)) - 1)
      let psiEq10 : ℂ :=
        -((t : ℂ) ^ 1 / (Nat.factorial 1 : ℂ)) *
          trajProd dom low (fun _ _ ↦ 1) [T] [1] [0] *
          Complex.exp (Complex.I * (t : ℂ) * (dom [T] [0] : ℂ))
      psiEq01 ≠ adaptPsiVal 2 1 0 P κ (fun _ _ ↦ 1) 0 true [T] t ∧
      |t| ^ 3 / 6 * |nlsLowPhase k₁ k₂ k₃| ^ 2 <
        ‖treeOsc (fun o k ↦ evalFreqPoly κ (edgePoly P o k)) (fun _ _ ↦ 1) T t -
          (psiEq01 + psiEq10)‖ := by
  let k₁ : Fin 1 → ℤ := fun _ ↦ 1
  let k₂ : Fin 1 → ℤ := fun _ ↦ 0
  let k₃ : Fin 1 → ℤ := fun _ ↦ 0
  let P := dispBasePoly (ι := Fin 3) (nlsDispersion 1)
  let κ : Fin 3 → Fin 1 → ℤ := ![k₁, k₂, k₃]
  let T := nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)
  have hdomVal : nlsDomPhase k₁ = 2 := by rw [nlsDomPhase_def, freqVecPow_def]; simp [k₁]
  have hlowVal : nlsLowPhase k₁ k₂ k₃ = 0 := by
    rw [nlsLowPhase_def]; simp [k₁, k₂, k₃, freqVecDot_def]
  have hdom : nlsDomPhase k₁ ≠ 0 := by rw [hdomVal]; norm_num
  have hdomEval_ne : adaptiveDomEval 2 1 0 P κ [T] [0] ≠ 0 := by
    rw [adaptiveDomEval_nlsCorolla_low (by norm_num) (by norm_num : 2 < 6), hdomVal]; norm_num
  have hlowEval : adaptiveLowEval 2 1 0 P κ [T] [0] = 0 := by
    rw [adaptiveLowEval_nlsCorolla_low (by norm_num) (by norm_num : 2 < 6), hlowVal]
  have hexp : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2) * (2 : ℂ)) = -1 := by
    rw [show Complex.I * ((Real.pi : ℂ) / 2) * (2 : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hpsi01 : adaptPsiVal 2 1 0 P κ (fun _ _ ↦ 1) 0 true [T] (Real.pi / 2) = 1 := by
    rw [ex_psi_zero_one (by norm_num) (by norm_num : 2 < 6) hdom, hdomVal, hlowVal]
    push_cast; rw [hexp]; field_simp [Complex.I_ne_zero]; ring
  have hpsi10 : adaptPsiVal 2 1 0 P κ (fun _ _ ↦ 1) 1 false [T] (Real.pi / 2) = 0 := by
    rw [ex_psi_one_zero (by norm_num) (by norm_num : 2 < 6) hdom, hlowVal]; simp
  have hosc :
      treeOsc (fun o k ↦ evalFreqPoly κ (edgePoly P o k)) (fun _ _ ↦ 1) T (Real.pi / 2) = 1 := by
    have hbd := ex_psi_approx_bound (by norm_num : 0 < 1) (by norm_num : 2 < 6)
      (k₂ := k₂) (k₃ := k₃) hdom (Real.pi / 2)
    rw [hpsi01, hpsi10, add_zero, hlowVal] at hbd
    simpa [norm_le_zero_iff, sub_eq_zero] using hbd
  have htraj : ∀ q : ℤ, trajProd (adaptiveDomEval 2 1 0 P κ) (adaptiveLowEval 2 1 0 P κ)
      (fun _ _ ↦ 1) [T] [1] [q] = 0 := fun q ↦ by
    rw [trajProd_cons, trajProd_nil, trajEnd_nil, trajWeights_nil,
      psiStepFactor_of_dom_ne_zero _ _ _ hdomEval_ne]
    simp [hlowEval]
  refine ⟨k₁, k₂, k₃, Real.pi / 2, hdom, ?_, ?_⟩
  · rw [htraj 1, hpsi01]; simp
  · rw [htraj 1, htraj 0, hosc, hlowVal]; simp

/-- Counterexample to the printed `+i` sign in `\eqref{itermediate_psi_bis}` (Definition `def_Phi`,
`arXiv:2511.07838`, Section 5, line 3632): for a single-letter word `w = [T]` with
`T = plantT2 .pos 0 0`, zero phase `ω ≡ 0`, unit multiplier `μ ≡ 1`, `r = 0`, and `t = 0`, the
time derivative of `∑_{m=0}^1 Ψ_{m,0}([T])(t)` at `t = 0` equals `-i` (matching the corrected
`psiInterm ... 0 [T] 0 = -i`), whereas the printed `+i` formula evaluates to `+i ≠ -i`. -/
theorem def_Phi_itermediate_psi_bis_sign_counterexample :
    let T : DecTree Unit := plantT2 .pos 0 0
    let ωL : DecTree Unit → ℝ := fun _ ↦ 0
    let domSplit : Word Unit → List ℕ → ℝ := fun _ _ ↦ 0
    let lowSplit : Word Unit → List ℕ → ℝ := fun _ _ ↦ 0
    let μ : EdgeParity → SymFreq Unit → ℂ := fun _ _ ↦ 1
    let printedPlus : ℂ :=
      Complex.I * μ T.rootLabel.2 T.rootFreq * Complex.exp (Complex.I * (0 : ℂ) * (ωL T : ℂ))
    HasDerivAt (fun s : ℝ ↦ ∑ m ∈ Finset.range 2, psiVal domSplit lowSplit μ 0 m false [T] s)
        (-Complex.I) 0 ∧
      psiInterm ωL domSplit lowSplit μ 0 0 [T] 0 = -Complex.I ∧
      printedPlus ≠ psiInterm ωL domSplit lowSplit μ 0 0 [T] 0 := by
  intro T ωL domSplit lowSplit μ printedPlus
  have hhd := partial_derivative_eq_sub ωL domSplit lowSplit μ rfl 0 T []
    (fun _ _ ↦ by simp [domSplit, lowSplit, ωL]) 0
  have hrem0 : psiRem domSplit lowSplit μ 0 T [] 0 = 0 := by
    have hb := norm_psiRem_le domSplit lowSplit μ 0 T [] 0
    simpa [norm_le_zero_iff] using hb
  have hinterm : psiInterm ωL domSplit lowSplit μ 0 0 [T] 0 = -Complex.I := by
    rw [psiInterm_singleton]; simp [μ, ωL]
  have hderiv : (∑ m ∈ Finset.range 2,
      evalExpPoly 0 (derivExpPoly (psiExpPoly domSplit lowSplit μ 0 m false [T]))) =
      -Complex.I := by
    have hsum1 : (∑ m ∈ Finset.range (0 + ([] : Word Unit).length + 1),
        psiInterm ωL domSplit lowSplit μ 0 m [T] 0) = -Complex.I := by
      simpa using hinterm
    rw [hsum1, hrem0] at hhd
    simpa using (sub_eq_zero.mp hhd).symm
  refine ⟨?_, hinterm, ?_⟩
  · simpa only [hderiv, List.length_nil, zero_add] using
      hasDerivAt_sum_psiVal domSplit lowSplit μ 0 T [] 0
  · rw [hinterm]
    dsimp only [printedPlus, μ, ωL]
    simp only [mul_one, mul_zero, ne_eq]
    intro h
    have h1 := congrArg Complex.im h
    norm_num at h1

end Papers.arxiv_2511_07838

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Tanja Neder, "An adaptive
   proximal safeguarded augmented Lagrangian method for nonsmooth DC problems with convex
   constraints", arXiv:2505.15369 (arXiv:2505.15369v4), https://arxiv.org/abs/2505.15369v4, DOI:
   https://doi.org/10.46298/jnsao-2026-15731. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15369.MeritSequence

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Growth of Proximal and Penalty Parameters and Asymptotic Step Behavior

Characterization of unbounded growth versus eventual constancy of the proximal parameters `{σ_k}`
and penalty parameters `{ρ_k}`, asymptotic feasibility and step
convergence in the bounded-`σ_k` regime (`\eqref{eq: constantPenaltyProximal}`–
`\eqref{eqSys: limitFeasibility}`), and subsequence extraction for `σ_k Q_k (x^{k+1} - x^k) → 0`
in the unbounded-`σ_k` regime (`\eqref{eq: proofConvergence_LambdaSubsequence}`) for Kanzow and
Neder, *An adaptive proximal safeguarded augmented Lagrangian method for nonsmooth DC problems with
convex constraints* (`arXiv:2505.15369v4`, JNSAO Vol. 6, 2026, DOI: `10.46298/jnsao-2026-15731`),
proved under standard Lean axioms inside `namespace Papers.arxiv_2505_15369`.

## Main declarations

* `Papers.arxiv_2505_15369.PsALMDCIterates.tendsto_sigma_atTop_iff_not_bddAbove`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.tendsto_rho_atTop_iff_not_bddAbove`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.tendsto_rho_atTop_iff_tendsto_sigma_atTop`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.bddAbove_range_rho_iff_bddAbove_range_sigma` —
  divergence and boundedness equivalences for `{σ_k}` and `{ρ_k}`.
* `Papers.arxiv_2505_15369.PsALMDCIterates.bddAbove_sigma_of_finite_unsucc`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.tendsto_sigma_atTop_iff_infinite_unsucc`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.bddAbove_range_sigma_iff_finite_unsucc`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.proximal_growth` — growth characterization of
  `{σ_k}` and `{ρ_k}` in terms of unsuccessful feasibility steps.
* `Papers.arxiv_2505_15369.PsALMDCIterates.exists_forall_ge_succStep_of_bddAbove_sigma`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.tendsto_feasibility_and_step_zero_of_bddAbove_sigma` —
  eventual parameter constancy, asymptotic feasibility, and step convergence when `{σ_k}` is
  bounded above.
* `Papers.arxiv_2505_15369.PsALMDCIterates.exists_subseq_tendsto_sigma_smul_matMulVec_zero` —
  subsequence extraction along which `σ_k Q_k (x^{k+1} - x^k) → 0` when `σ_k → ∞` and
  `‖x^{k+1} - x^k‖ → 0`.

## Source correspondence

Anchored to `psALMDC_jnsao.tex` (`arXiv:2505.15369v4`):

* Proximal and penalty parameter growth (`\label{lem: proximalGrowth}`,
  `\eqref{eq: MonotonicityConstantPenalty}`, lines 618–695) —
  `PsALMDCIterates.tendsto_sigma_atTop_iff_not_bddAbove`,
  `PsALMDCIterates.tendsto_rho_atTop_iff_not_bddAbove`,
  `PsALMDCIterates.tendsto_rho_atTop_iff_tendsto_sigma_atTop`,
  `PsALMDCIterates.bddAbove_range_rho_iff_bddAbove_range_sigma`,
  `PsALMDCIterates.bddAbove_sigma_of_finite_unsucc`,
  `PsALMDCIterates.infinite_unsucc_of_tendsto_sigma_atTop`,
  `PsALMDCIterates.tendsto_sigma_atTop_iff_infinite_unsucc`,
  `PsALMDCIterates.bddAbove_range_sigma_iff_finite_unsucc`,
  `PsALMDCIterates.proximal_growth`.
* Bounded-`σ_k` regime asymptotics (`\eqref{eq: constantPenaltyProximal}`,
  `\eqref{eqSys: limitFeasibility}`, `\eqref{eq: monotonicityEllWithProx}`, lines 790–815,
  830–836) — `PsALMDCIterates.exists_forall_ge_succStep_of_bddAbove_sigma`,
  `PsALMDCIterates.tendsto_feasibility_and_step_zero_of_bddAbove_sigma`.
* Unbounded-`σ_k` Step 2 subsequence extraction
  (`\eqref{eq: proofConvergence_LambdaSubsequence}`, lines 868–890) —
  `PsALMDCIterates.exists_subseq_tendsto_sigma_smul_matMulVec_zero`.

## Formalization Notes

None in this module.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2505_15369

namespace PsALMDCIterates

variable {n m p : ℕ} {P : DCProblem n m p} {alg : PsALMDC n m p}
  (iter : PsALMDCIterates P alg)

/-! ### Monotonicity and Unboundedness Equivalences -/

/-- Since `{σ_k}` is monotone, `σ_k → ∞` if and only if `{σ_k}` is not bounded above. -/
lemma tendsto_sigma_atTop_iff_not_bddAbove :
    Tendsto iter.sigma atTop atTop ↔ ¬ BddAbove (Set.range iter.sigma) := by
  constructor
  · intro h hbdd
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨k, hk⟩ := tendsto_atTop_atTop.mp h (B + 1)
    have hle : iter.sigma k ≤ B := hB ⟨k, rfl⟩
    have hge : B + 1 ≤ iter.sigma k := hk k le_rfl
    linarith
  · intro hnot
    rw [iter.sigma_mono.tendsto_atTop_atTop_iff]
    intro b
    by_contra hlt
    push Not at hlt
    exact hnot ⟨b, Set.forall_mem_range.mpr fun k ↦ le_of_lt (hlt k)⟩

/-- Since `{ρ_k}` is monotone, `ρ_k → ∞` if and only if `{ρ_k}` is not bounded above. -/
lemma tendsto_rho_atTop_iff_not_bddAbove :
    Tendsto iter.rho atTop atTop ↔ ¬ BddAbove (Set.range iter.rho) := by
  constructor
  · intro h hbdd
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨k, hk⟩ := tendsto_atTop_atTop.mp h (B + 1)
    have hle : iter.rho k ≤ B := hB ⟨k, rfl⟩
    have hge : B + 1 ≤ iter.rho k := hk k le_rfl
    linarith
  · intro hnot
    rw [iter.rho_mono.tendsto_atTop_atTop_iff]
    intro b
    by_contra hlt
    push Not at hlt
    exact hnot ⟨b, Set.forall_mem_range.mpr fun k ↦ le_of_lt (hlt k)⟩

/-- The penalty parameters `{ρ_k}` diverge to `+∞` if and only if `{σ_k}` diverges to `+∞`. -/
theorem tendsto_rho_atTop_iff_tendsto_sigma_atTop :
    Tendsto iter.rho atTop atTop ↔ Tendsto iter.sigma atTop atTop := by
  have hrho_fun : iter.rho = fun k ↦ (iter.sigma k) ^ alg.γ :=
    funext iter.rho_eq_rpow
  rw [hrho_fun]
  constructor
  · intro h
    rw [tendsto_atTop_atTop] at h ⊢
    intro b
    by_cases hb : b ≤ 0
    · exact ⟨0, fun k _ ↦ le_trans hb (le_of_lt (iter.sigma_pos k))⟩
    · push Not at hb
      obtain ⟨N, hN⟩ := h (b ^ alg.γ)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hpow : b ^ alg.γ ≤ (iter.sigma k) ^ alg.γ := hN k hk
      by_contra hlt
      push Not at hlt
      have hstrict : (iter.sigma k) ^ alg.γ < b ^ alg.γ :=
        Real.rpow_lt_rpow (le_of_lt (iter.sigma_pos k)) hlt alg.hγ.1
      linarith
  · intro h
    exact (tendsto_rpow_atTop alg.hγ.1).comp h

/-- The penalty sequence `{ρ_k}` is bounded above if and only if `{σ_k}` is bounded above. -/
lemma bddAbove_range_rho_iff_bddAbove_range_sigma :
    BddAbove (Set.range iter.rho) ↔ BddAbove (Set.range iter.sigma) := by
  have h1 := iter.tendsto_rho_atTop_iff_not_bddAbove
  have h2 := iter.tendsto_sigma_atTop_iff_not_bddAbove
  have h3 := iter.tendsto_rho_atTop_iff_tendsto_sigma_atTop
  tauto

/-! ### Finite Unsuccessful Steps and Asymptotic Step Helpers -/

private lemma exists_forall_ge_not_mem_of_finite {S : Set ℕ} (hS : S.Finite) :
    ∃ N : ℕ, ∀ k ≥ N, k ∉ S := by
  obtain ⟨B, hB⟩ := hS.bddAbove
  refine ⟨B + 1, fun k hk hmem ↦ ?_⟩
  have hle : k ≤ B := hB hmem
  omega

/-- If the unsuccessful branch Step (S.4)(b) occurs only finitely many times, then `{σ_k}` is
eventually constant and therefore bounded above. -/
lemma bddAbove_sigma_of_finite_unsucc (hfin : {k : ℕ | ¬ iter.succStep k}.Finite) :
    BddAbove (Set.range iter.sigma) := by
  obtain ⟨N, hN⟩ := exists_forall_ge_not_mem_of_finite hfin
  have hsucc : ∀ k ≥ N, iter.succStep k := fun k hk ↦ by
    by_contra hnot
    exact hN k hk hnot
  have hconst : ∀ k ≥ N, iter.sigma k = iter.sigma N := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [iter.hsigma_succ j (hsucc j hj), ih]
  refine ⟨iter.sigma N, ?_⟩
  rintro _ ⟨k, rfl⟩
  rcases le_or_gt N k with hle | hlt
  · rw [hconst k hle]
  · exact iter.sigma_mono (le_of_lt hlt)

/-- If `{σ_k}` diverges to `+∞`, then the unsuccessful branch Step (S.4)(b) is entered infinitely
many times. -/
lemma infinite_unsucc_of_tendsto_sigma_atTop (hσ : Tendsto iter.sigma atTop atTop) :
    {k : ℕ | ¬ iter.succStep k}.Infinite := by
  intro hfin
  exact (iter.tendsto_sigma_atTop_iff_not_bddAbove.mp hσ)
    (iter.bddAbove_sigma_of_finite_unsucc hfin)

private lemma tendsto_rpow_zero_of_pos {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {q : ℝ} (hq : 0 < q) :
    Tendsto (fun k ↦ (f k) ^ q) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.zero_rpow hq.ne'] using
    (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.comp hf

private lemma tendsto_zero_of_geom_le {a : ℕ → ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (ha_nonneg : ∀ k, 0 ≤ a k) {N : ℕ} (hstep : ∀ k ≥ N, a (k + 1) ≤ θ * a k) :
    Tendsto a atTop (𝓝 0) := by
  have hpow_le : ∀ j : ℕ, a (j + N) ≤ θ ^ j * a N := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : a (j + 1 + N) ≤ θ * a (j + N) := by
        rw [Nat.add_right_comm]
        exact hstep (j + N) (Nat.le_add_left N j)
      have h2 : θ * a (j + N) ≤ θ * (θ ^ j * a N) :=
        mul_le_mul_of_nonneg_left ih hθ0
      calc
        a (j + 1 + N) ≤ θ * (θ ^ j * a N) := le_trans h1 h2
        _ = θ ^ (j + 1) * a N := by ring
  have hlim_rhs : Tendsto (fun j : ℕ ↦ θ ^ j * a N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (a N)
  have hshift : Tendsto (fun j : ℕ ↦ a (j + N)) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ ha_nonneg (j + N)) hpow_le hlim_rhs
  exact (tendsto_add_atTop_iff_nat N).mp hshift

/-- Whenever `{x^k}` is bounded and `{σ_k}` (hence `{ρ_k}`) eventually stays constant from some
index `κ`, the primal step norms satisfy `‖x^{k+1} - x^k‖ → 0`. -/
private lemma tendsto_norm_x_sub_zero_of_eventually_const_sigma_rho
    (hx : Bornology.IsBounded (Set.range iter.x))
    {κ : ℕ} (hconst : ∀ k ≥ κ, iter.sigma k = iter.sigma κ ∧ iter.rho k = iter.rho κ) :
    Tendsto (fun k ↦ ‖iter.x (k + 1) - iter.x k‖) atTop (𝓝 0) := by
  have hσ_bdd : BddAbove (Set.range iter.sigma) := by
    refine ⟨iter.sigma κ, ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases le_or_gt κ k with hle | hlt
    · rw [(hconst k hle).1]
    · exact iter.sigma_mono (le_of_lt hlt)
  let f : ℕ → ℝ := fun j ↦ iter.ellSeq (j + (κ + 1))
  have hmono_step : ∀ j : ℕ,
      f (j + 1) +
        (iter.sigma κ / 2) *
          quadForm (alg.Q (j + (κ + 1))) (iter.x (j + (κ + 1) + 1) - iter.x (j + (κ + 1))) ≤
        f j := by
    intro j
    set k := j + (κ + 1)
    have hk1 : 1 ≤ k := by omega
    have hρ_eq : iter.rho k = iter.rho (k - 1) := by
      rw [(hconst k (by omega)).2, (hconst (k - 1) (by omega)).2]
    have hnear := iter.near_monotonicity k hk1 hρ_eq
    rw [(hconst k (by omega)).1] at hnear
    have hidx : j + 1 + (κ + 1) = k + 1 := by omega
    simpa only [f, hidx] using hnear
  have hf_anti : Antitone f := by
    refine antitone_nat_of_succ_le fun j ↦ ?_
    have hqf_nonneg :
        0 ≤ quadForm (alg.Q (j + (κ + 1))) (iter.x (j + (κ + 1) + 1) - iter.x (j + (κ + 1))) :=
      le_trans (mul_nonneg (le_of_lt alg.hlamMin_pos) (sq_nonneg _))
        (lamMin_mul_norm_sq_le_quadForm (alg.hQ_herm _) (alg.hQ_eig _) _)
    have hterm_nonneg :
        0 ≤ (iter.sigma κ / 2) *
          quadForm (alg.Q (j + (κ + 1))) (iter.x (j + (κ + 1) + 1) - iter.x (j + (κ + 1))) :=
      mul_nonneg (div_nonneg (le_of_lt (iter.sigma_pos κ)) zero_le_two) hqf_nonneg
    linarith [hmono_step j]
  have hf_bdd : BddBelow (Set.range f) := by
    refine (iter.bddBelow_range_ellSeq hx hσ_bdd).mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨j + (κ + 1), rfl⟩
  have hf_lim : Tendsto f atTop (𝓝 (⨅ j, f j)) := tendsto_atTop_ciInf hf_anti hf_bdd
  have hf_succ_lim : Tendsto (fun j ↦ f (j + 1)) atTop (𝓝 (⨅ j, f j)) :=
    hf_lim.comp (tendsto_add_atTop_nat 1)
  have hdiff_zero : Tendsto (fun j ↦ f j - f (j + 1)) atTop (𝓝 0) := by
    simpa using hf_lim.sub hf_succ_lim
  set c : ℝ := (iter.sigma κ / 2) * alg.lamMin
  have hc_pos : 0 < c :=
    mul_pos (div_pos (iter.sigma_pos κ) two_pos) alg.hlamMin_pos
  have hsq_shift :
      Tendsto (fun j ↦ ‖iter.x (j + (κ + 1) + 1) - iter.x (j + (κ + 1))‖ ^ 2) atTop (𝓝 0) := by
    have hbound : ∀ j : ℕ,
        ‖iter.x (j + (κ + 1) + 1) - iter.x (j + (κ + 1))‖ ^ 2 ≤ (f j - f (j + 1)) / c := by
      intro j
      rw [le_div_iff₀ hc_pos]
      have hspec :=
        lamMin_mul_norm_sq_le_quadForm (alg.hQ_herm (j + (κ + 1))) (alg.hQ_eig (j + (κ + 1)))
          (iter.x (j + (κ + 1) + 1) - iter.x (j + (κ + 1)))
      have hmul :
          c * ‖iter.x (j + (κ + 1) + 1) - iter.x (j + (κ + 1))‖ ^ 2 ≤
            (iter.sigma κ / 2) *
              quadForm (alg.Q (j + (κ + 1))) (iter.x (j + (κ + 1) + 1) - iter.x (j + (κ + 1))) := by
        have hσ2 : 0 ≤ iter.sigma κ / 2 := div_nonneg (le_of_lt (iter.sigma_pos κ)) zero_le_two
        calc
          c * ‖iter.x (j + (κ + 1) + 1) - iter.x (j + (κ + 1))‖ ^ 2 =
              (iter.sigma κ / 2) *
                (alg.lamMin * ‖iter.x (j + (κ + 1) + 1) - iter.x (j + (κ + 1))‖ ^ 2) := by
            simp only [c]; ring
          _ ≤ (iter.sigma κ / 2) *
                quadForm (alg.Q (j + (κ + 1)))
                  (iter.x (j + (κ + 1) + 1) - iter.x (j + (κ + 1))) :=
            mul_le_mul_of_nonneg_left hspec hσ2
      linarith [hmono_step j]
    have hrhs : Tendsto (fun j ↦ (f j - f (j + 1)) / c) atTop (𝓝 0) := by
      simpa using hdiff_zero.div_const c
    exact squeeze_zero (fun _ ↦ sq_nonneg _) hbound hrhs
  have hsq : Tendsto (fun k ↦ ‖iter.x (k + 1) - iter.x k‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (κ + 1)).mp hsq_shift
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-! ### Growth Characterization of `{σ_k}` and `{ρ_k}` -/

private lemma etaBar_mul_sigma_le_of_unsucc {k : ℕ} (hun : ¬ iter.succStep k)
    (hge : iter.eps k ≤ ‖iter.x (k + 1) - iter.x k‖ ^ alg.α) :
    alg.etaBar * iter.sigma k ≤ iter.sigma (k + 1) := by
  rw [iter.hsigma_unsucc k hun, unsuccSigma_def]
  split_ifs with heq
  · exact le_rfl
  · refine le_trans ?_ (le_max_right _ _)
    rw [unsuccEta_def]
    simp [hge]

private lemma tendsto_sigma_atTop_of_infinite_etaBar_mul
    (hinf : {k : ℕ | alg.etaBar * iter.sigma k ≤ iter.sigma (k + 1)}.Infinite) :
    Tendsto iter.sigma atTop atTop := by
  rw [iter.tendsto_sigma_atTop_iff_not_bddAbove]
  intro hbdd
  have hrec : ∀ j : ℕ, ∃ k : ℕ, alg.etaBar ^ j * iter.sigma 0 ≤ iter.sigma k := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨k0, hk0⟩ := ih
      obtain ⟨k1, hk1, hk0_lt⟩ := hinf.exists_gt k0
      refine ⟨k1 + 1, ?_⟩
      have heta_nn : 0 ≤ alg.etaBar := le_trans zero_le_one (le_of_lt alg.hetaBar)
      have hstep : alg.etaBar * iter.sigma k0 ≤ iter.sigma (k1 + 1) :=
        le_trans (mul_le_mul_of_nonneg_left (iter.sigma_mono (le_of_lt hk0_lt)) heta_nn) hk1
      calc
        alg.etaBar ^ (j + 1) * iter.sigma 0 =
            alg.etaBar * (alg.etaBar ^ j * iter.sigma 0) := by ring
        _ ≤ alg.etaBar * iter.sigma k0 := mul_le_mul_of_nonneg_left hk0 heta_nn
        _ ≤ iter.sigma (k1 + 1) := hstep
  obtain ⟨B, hB⟩ := hbdd
  have hpow : Tendsto (fun j : ℕ ↦ alg.etaBar ^ j * iter.sigma 0) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt alg.hetaBar).atTop_mul_const (iter.sigma_pos 0)
  obtain ⟨j, hj⟩ := tendsto_atTop_atTop.mp hpow (B + 1)
  obtain ⟨k, hk⟩ := hrec j
  have hle : iter.sigma k ≤ B := hB ⟨k, rfl⟩
  have hge : B + 1 ≤ iter.sigma k := le_trans (hj j le_rfl) hk
  linarith

private lemma reset_of_eps_lt {k : ℕ} (hlt : iter.eps (k + 1) < iter.eps k) :
    ¬ iter.succStep k ∧
      iter.eps (k + 1) = alg.β * iter.eps k ∧
      iter.K (k + 1) = 0 ∧
      iter.I1 (k + 1) = 0 ∧
      alg.M ≤ unsuccKPre alg ‖iter.x (k + 1) - iter.x k‖ (iter.eps k) (iter.K k) ∧
      alg.N ≤ unsuccI1Pre alg (iter.x k) (iter.x (k + 1)) (iter.sigma (k + 1)) (iter.I1 k) := by
  have hun : ¬ iter.succStep k := by
    intro hs
    rw [iter.heps_succ k hs] at hlt
    exact lt_irrefl _ hlt
  have heps_u := iter.heps_unsucc k hun
  have hK_u := iter.hK_unsucc k hun
  have hI1_u := iter.hI1_unsucc k hun
  dsimp only at heps_u hK_u hI1_u
  have hcond :
      alg.M ≤ unsuccKPre alg ‖iter.x (k + 1) - iter.x k‖ (iter.eps k) (iter.K k) ∧
        alg.N ≤ unsuccI1Pre alg (iter.x k) (iter.x (k + 1)) (iter.sigma (k + 1)) (iter.I1 k) := by
    by_contra hnot
    simp only [hnot, ite_false] at heps_u
    rw [heps_u] at hlt
    exact lt_irrefl _ hlt
  simp only [hcond.1, hcond.2, and_self, ite_true] at heps_u hK_u hI1_u
  exact ⟨hun, heps_u, hK_u, hI1_u, hcond.1, hcond.2⟩

private lemma tendsto_eps_zero_of_infinite_eps_dec
    (hinf : {k : ℕ | iter.eps (k + 1) < iter.eps k}.Infinite) :
    Tendsto iter.eps atTop (𝓝 0) := by
  have hrec : ∀ j : ℕ, ∃ k : ℕ, iter.eps k ≤ alg.β ^ j * iter.eps 0 := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨k0, hk0⟩ := ih
      obtain ⟨k1, hk1, hk0_lt⟩ := hinf.exists_gt k0
      refine ⟨k1 + 1, ?_⟩
      have hres := iter.reset_of_eps_lt hk1
      have hβ_nn : 0 ≤ alg.β := le_of_lt alg.hβ.1
      calc
        iter.eps (k1 + 1) = alg.β * iter.eps k1 := hres.2.1
        _ ≤ alg.β * iter.eps k0 :=
          mul_le_mul_of_nonneg_left (iter.eps_antitone (le_of_lt hk0_lt)) hβ_nn
        _ ≤ alg.β * (alg.β ^ j * iter.eps 0) := mul_le_mul_of_nonneg_left hk0 hβ_nn
        _ = alg.β ^ (j + 1) * iter.eps 0 := by ring
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun k ↦ lt_trans hb (iter.eps_pos k),
    fun b hb ↦ ?_⟩
  have hpow0 : Tendsto (fun j : ℕ ↦ alg.β ^ j * iter.eps 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt alg.hβ.1) alg.hβ.2).mul_const
      (iter.eps 0)
  obtain ⟨j, hj⟩ := eventually_atTop.mp ((tendsto_order.mp hpow0).2 b hb)
  obtain ⟨k0, hk0⟩ := hrec j
  exact eventually_atTop.mpr ⟨k0, fun k hk ↦
    lt_of_le_of_lt (le_trans (iter.eps_antitone hk) hk0) (hj j le_rfl)⟩

private lemma infinite_inv_rpow_of_infinite_eps_dec
    (hinf : {k : ℕ | iter.eps (k + 1) < iter.eps k}.Infinite) :
    {k : ℕ | ¬ iter.succStep k ∧ iter.x (k + 1) ≠ iter.x k ∧
      iter.sigma (k + 1) = 1 / ‖iter.x (k + 1) - iter.x k‖ ^ alg.α}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨k1, hk1_dec, hk1_gt⟩ := hinf.exists_gt a
  have hr1 := iter.reset_of_eps_lt hk1_dec
  obtain ⟨k2, hk2_dec, hk2_gt⟩ := hinf.exists_gt (k1 + 1)
  have hr2 := iter.reset_of_eps_lt hk2_dec
  have hI1_ge1 : 1 ≤ unsuccI1Pre alg (iter.x k2) (iter.x (k2 + 1))
      (iter.sigma (k2 + 1)) (iter.I1 k2) :=
    le_trans alg.hN_pos hr2.2.2.2.2.2
  have hex : ∃ k, k1 + 1 ≤ k ∧ k ≤ k2 ∧
      ¬ iter.succStep k ∧ iter.x (k + 1) ≠ iter.x k ∧
      iter.sigma (k + 1) = 1 / ‖iter.x (k + 1) - iter.x k‖ ^ alg.α := by
    by_contra hnone
    push Not at hnone
    have hle0 : ∀ k, k1 + 1 ≤ k → k ≤ k2 → iter.I1 k = 0 := by
      intro k hk_lo hk_hi
      induction k, hk_lo using Nat.le_induction with
      | base => exact hr1.2.2.2.1
      | succ t ht ih =>
        have htk2 : t ≤ k2 := Nat.le_of_succ_le hk_hi
        have ht0 : iter.I1 t = 0 := ih htk2
        by_cases hst : iter.succStep t
        · rw [iter.hI1_succ t hst, ht0]
        · have hI1u := iter.hI1_unsucc t hst
          dsimp only at hI1u
          have hno : ¬ (iter.x (t + 1) ≠ iter.x t ∧
              iter.sigma (t + 1) = 1 / ‖iter.x (t + 1) - iter.x t‖ ^ alg.α) :=
            fun ⟨hne, heq⟩ ↦ hnone t ht htk2 hst hne heq
          have hpre0 : unsuccI1Pre alg (iter.x t) (iter.x (t + 1))
              (iter.sigma (t + 1)) (iter.I1 t) = 0 := by
            rw [unsuccI1Pre_def]
            split_ifs
            exact ht0
          rw [hI1u, hpre0]
          split_ifs <;> rfl
    have hk2_0 : iter.I1 k2 = 0 := hle0 k2 (le_of_lt hk2_gt) le_rfl
    have hk2_pre0 : unsuccI1Pre alg (iter.x k2) (iter.x (k2 + 1))
        (iter.sigma (k2 + 1)) (iter.I1 k2) = 0 := by
      rw [unsuccI1Pre_def]
      split_ifs with hcond
      · exact (hnone k2 (le_of_lt hk2_gt) le_rfl hr2.1 hcond.1 hcond.2).elim
      · exact hk2_0
    omega
  obtain ⟨k, hk_lo, _, hun_k, hne_k, heq_k⟩ := hex
  exact ⟨k, ⟨hun_k, hne_k, heq_k⟩, lt_of_lt_of_le hk1_gt (le_trans (Nat.le_succ k1) hk_lo)⟩

private lemma infinite_lt_eps_of_infinite_eps_dec
    (hinf : {k : ℕ | iter.eps (k + 1) < iter.eps k}.Infinite) :
    {k : ℕ | ¬ iter.succStep k ∧ ‖iter.x (k + 1) - iter.x k‖ ^ alg.α < iter.eps k}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨k1, hk1_dec, hk1_gt⟩ := hinf.exists_gt a
  have hr1 := iter.reset_of_eps_lt hk1_dec
  obtain ⟨k2, hk2_dec, hk2_gt⟩ := hinf.exists_gt (k1 + 1)
  have hr2 := iter.reset_of_eps_lt hk2_dec
  have hM_pos : 1 ≤ alg.M := Nat.lt_trans alg.hN_pos alg.hNM
  have hK_ge1 : 1 ≤ unsuccKPre alg ‖iter.x (k2 + 1) - iter.x k2‖ (iter.eps k2) (iter.K k2) :=
    le_trans hM_pos hr2.2.2.2.2.1
  have hex : ∃ k, k1 + 1 ≤ k ∧ k ≤ k2 ∧
      ¬ iter.succStep k ∧ ‖iter.x (k + 1) - iter.x k‖ ^ alg.α < iter.eps k := by
    by_contra hnone
    push Not at hnone
    have hle0 : ∀ k, k1 + 1 ≤ k → k ≤ k2 → iter.K k = 0 := by
      intro k hk_lo hk_hi
      induction k, hk_lo using Nat.le_induction with
      | base => exact hr1.2.2.1
      | succ t ht ih =>
        have htk2 : t ≤ k2 := Nat.le_of_succ_le hk_hi
        have ht0 : iter.K t = 0 := ih htk2
        by_cases hst : iter.succStep t
        · rw [iter.hK_succ t hst, ht0]
        · have hKu := iter.hK_unsucc t hst
          dsimp only at hKu
          have hno : ¬ (‖iter.x (t + 1) - iter.x t‖ ^ alg.α < iter.eps t) :=
            not_lt_of_ge (hnone t ht htk2 hst)
          have hpre0 : unsuccKPre alg ‖iter.x (t + 1) - iter.x t‖ (iter.eps t) (iter.K t) = 0 := by
            rw [unsuccKPre_def]
            simp [hno, ht0]
          rw [hKu, hpre0]
          split_ifs <;> rfl
    have hk2_0 : iter.K k2 = 0 := hle0 k2 (le_of_lt hk2_gt) le_rfl
    have hk2_pre0 :
        unsuccKPre alg ‖iter.x (k2 + 1) - iter.x k2‖ (iter.eps k2) (iter.K k2) = 0 := by
      rw [unsuccKPre_def]
      split_ifs with hcond
      · exact (not_lt_of_ge (hnone k2 (le_of_lt hk2_gt) le_rfl hr2.1) hcond).elim
      · exact hk2_0
    omega
  obtain ⟨k, hk_lo, _, hun_k, hlt_k⟩ := hex
  exact ⟨k, ⟨hun_k, hlt_k⟩, lt_of_lt_of_le hk1_gt (le_trans (Nat.le_succ k1) hk_lo)⟩

/-- Core contradiction ruling out the regime where Step (S.4)(b) occurs infinitely often, `{ε_k}`
eventually stops decreasing, and every sufficiently large unsuccessful step satisfies
`x^{k+1} ≠ x^k` and `‖x^{k+1} - x^k‖^α < ε_k`. -/
private lemma subcase_bIIb_contradiction
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hJ : {k : ℕ | ¬ iter.succStep k}.Infinite)
    {κ1 : ℕ}
    (hno_dec : ∀ k ≥ κ1, iter.eps (k + 1) = iter.eps k)
    (hun_small : ∀ k ≥ κ1, ¬ iter.succStep k →
      iter.x (k + 1) ≠ iter.x k ∧ ‖iter.x (k + 1) - iter.x k‖ ^ alg.α < iter.eps k) :
    False := by
  have hno_reset : ∀ k ≥ κ1, ¬ iter.succStep k →
      ¬ (alg.M ≤ unsuccKPre alg ‖iter.x (k + 1) - iter.x k‖ (iter.eps k) (iter.K k) ∧
        alg.N ≤ unsuccI1Pre alg (iter.x k) (iter.x (k + 1)) (iter.sigma (k + 1)) (iter.I1 k)) := by
    intro k hk hun hres
    have heps_u := iter.heps_unsucc k hun
    dsimp only at heps_u
    simp only [hres.1, hres.2, and_self, ite_true] at heps_u
    have heq := hno_dec k hk
    have hlt : alg.β * iter.eps k < iter.eps k := by
      nlinarith [alg.hβ.2, iter.eps_pos k]
    linarith
  have hK_step : ∀ k ≥ κ1,
      iter.K k ≤ iter.K (k + 1) ∧ (¬ iter.succStep k → iter.K (k + 1) = iter.K k + 1) := by
    intro k hk
    by_cases hs : iter.succStep k
    · rw [iter.hK_succ k hs]
      exact ⟨le_rfl, fun h ↦ (h hs).elim⟩
    · have hKu := iter.hK_unsucc k hs
      dsimp only at hKu
      have hnr := hno_reset k hk hs
      simp only [hnr, ite_false] at hKu
      rw [hKu, unsuccKPre_def]
      simp only [(hun_small k hk hs).2, ite_true]
      exact ⟨Nat.le_succ _, fun _ ↦ trivial⟩
  have hK_mono : ∀ {a b : ℕ}, κ1 ≤ a → a ≤ b → iter.K a ≤ iter.K b := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact le_trans ih (hK_step t (le_trans ha ht)).1
  have hK_unbdd : ∀ r : ℕ, ∃ k ≥ κ1, r ≤ iter.K k := by
    intro r
    induction r with
    | zero => exact ⟨κ1, le_rfl, Nat.zero_le _⟩
    | succ r ih =>
      obtain ⟨k0, hk0, hr⟩ := ih
      obtain ⟨k1, hk1_un, hk0_lt⟩ := hJ.exists_gt k0
      have hk1_ge : κ1 ≤ k1 := le_trans hk0 (le_of_lt hk0_lt)
      refine ⟨k1 + 1, le_trans hk1_ge (Nat.le_succ _), ?_⟩
      rw [(hK_step k1 hk1_ge).2 hk1_un]
      exact Nat.succ_le_succ (le_trans hr (hK_mono hk0 (le_of_lt hk0_lt)))
  obtain ⟨κ2, hκ2_ge, hK_geM⟩ := hK_unbdd alg.M
  have hI1_step_le : ∀ k ≥ κ1, iter.I1 k ≤ iter.I1 (k + 1) := by
    intro k hk
    by_cases hs : iter.succStep k
    · rw [iter.hI1_succ k hs]
    · have hI1u := iter.hI1_unsucc k hs
      dsimp only at hI1u
      simp only [hno_reset k hk hs, ite_false] at hI1u
      rw [hI1u, unsuccI1Pre_def]
      split_ifs
      · exact Nat.le_succ _
      · exact le_rfl
  have hI1_mono : ∀ {a b : ℕ}, κ1 ≤ a → a ≤ b → iter.I1 a ≤ iter.I1 b := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact le_trans ih (hI1_step_le t (le_trans ha ht))
  have hI1_lt_N : ∀ k ≥ κ2, iter.I1 k < alg.N := by
    intro k hk
    obtain ⟨k1, hk1_un, hk_lt⟩ := hJ.exists_gt k
    have hk1_ge1 : κ1 ≤ k1 := le_trans hκ2_ge (le_trans hk (le_of_lt hk_lt))
    have hk1_ge2 : κ2 ≤ k1 := le_trans hk (le_of_lt hk_lt)
    have hK'_geM :
        alg.M ≤ unsuccKPre alg ‖iter.x (k1 + 1) - iter.x k1‖ (iter.eps k1) (iter.K k1) := by
      rw [unsuccKPre_def]
      simp only [(hun_small k1 hk1_ge1 hk1_un).2, ite_true]
      exact le_trans (le_trans hK_geM (hK_mono hκ2_ge hk1_ge2)) (Nat.le_succ _)
    have hnr := hno_reset k1 hk1_ge1 hk1_un
    have hI1'_lt :
        unsuccI1Pre alg (iter.x k1) (iter.x (k1 + 1)) (iter.sigma (k1 + 1)) (iter.I1 k1) <
          alg.N := by
      by_contra hge
      push Not at hge
      exact hnr ⟨hK'_geM, hge⟩
    have hle_pre :
        iter.I1 k1 ≤
          unsuccI1Pre alg (iter.x k1) (iter.x (k1 + 1)) (iter.sigma (k1 + 1)) (iter.I1 k1) := by
      rw [unsuccI1Pre_def]
      split_ifs
      · exact Nat.le_succ _
      · exact le_rfl
    exact lt_of_le_of_lt
      (le_trans (hI1_mono (le_trans hκ2_ge hk) (le_of_lt hk_lt)) hle_pre) hI1'_lt
  have hex_kBar : ∃ kBar ≥ κ2, ∀ k ≥ kBar, iter.I1 (k + 1) = iter.I1 k := by
    by_contra hnot
    push Not at hnot
    have hgrow : ∀ r : ℕ, ∃ k ≥ κ2, r ≤ iter.I1 k := by
      intro r
      induction r with
      | zero => exact ⟨κ2, le_rfl, Nat.zero_le _⟩
      | succ r ih =>
        obtain ⟨k0, hk0, hr⟩ := ih
        obtain ⟨k1, hk1_ge, hk1_ne⟩ := hnot k0 hk0
        have hk1_ge1 : κ1 ≤ k1 := le_trans hκ2_ge (le_trans hk0 hk1_ge)
        have hlt_step : iter.I1 k1 < iter.I1 (k1 + 1) :=
          lt_of_le_of_ne (hI1_step_le k1 hk1_ge1) hk1_ne.symm
        refine ⟨k1 + 1, le_trans (le_trans hk0 hk1_ge) (Nat.le_succ _), ?_⟩
        exact Nat.succ_le_of_lt
          (lt_of_le_of_lt (le_trans hr (hI1_mono (le_trans hκ2_ge hk0) hk1_ge)) hlt_step)
    obtain ⟨k, hk, hgeN⟩ := hgrow alg.N
    exact absurd (hI1_lt_N k hk) (not_lt_of_ge hgeN)
  obtain ⟨kBar, hkBar_ge, hI1_const⟩ := hex_kBar
  have hsigma_step : ∀ k ≥ kBar,
      iter.sigma (k + 1) = iter.sigma k ∧
        (¬ iter.succStep k → 1 / ‖iter.x (k + 1) - iter.x k‖ ^ alg.α < iter.sigma k) := by
    intro k hk
    have hk1 : κ1 ≤ k := le_trans hκ2_ge (le_trans hkBar_ge hk)
    by_cases hs : iter.succStep k
    · exact ⟨iter.hsigma_succ k hs, fun h ↦ (h hs).elim⟩
    · obtain ⟨hne, hlt_eps⟩ := hun_small k hk1 hs
      have hI1u := iter.hI1_unsucc k hs
      dsimp only at hI1u
      simp only [hno_reset k hk1 hs, ite_false] at hI1u
      have hI1_eq := hI1_const k hk
      rw [hI1u, unsuccI1Pre_def] at hI1_eq
      have hsigma_ne : iter.sigma (k + 1) ≠ 1 / ‖iter.x (k + 1) - iter.x k‖ ^ alg.α := by
        intro heq
        split_ifs at hI1_eq with hcond
        · omega
        · exact hcond ⟨hne, heq⟩
      have hsigma_max :
          iter.sigma (k + 1) = max (1 / ‖iter.x (k + 1) - iter.x k‖ ^ alg.α) (iter.sigma k) := by
        rw [iter.hsigma_unsucc k hs, unsuccSigma_def, unsuccEta_def]
        have hnot_le : ¬ (iter.eps k ≤ ‖iter.x (k + 1) - iter.x k‖ ^ alg.α) := not_le_of_gt hlt_eps
        simp [hne, hnot_le]
      have hinv_lt : 1 / ‖iter.x (k + 1) - iter.x k‖ ^ alg.α < iter.sigma k := by
        by_contra hge
        push Not at hge
        rw [max_eq_left hge] at hsigma_max
        exact hsigma_ne hsigma_max
      rw [max_eq_right (le_of_lt hinv_lt)] at hsigma_max
      exact ⟨hsigma_max, fun _ ↦ hinv_lt⟩
  have hconst_sigma_rho : ∀ k ≥ kBar,
      iter.sigma k = iter.sigma kBar ∧ iter.rho k = iter.rho kBar := by
    intro k hk
    have hσ_eq : iter.sigma k = iter.sigma kBar := by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ j hj ih => rw [(hsigma_step j hj).1, ih]
    refine ⟨hσ_eq, ?_⟩
    rw [iter.rho_eq_rpow k, iter.rho_eq_rpow kBar, hσ_eq]
  have hstep_zero : Tendsto (fun k ↦ ‖iter.x (k + 1) - iter.x k‖) atTop (𝓝 0) :=
    iter.tendsto_norm_x_sub_zero_of_eventually_const_sigma_rho hx hconst_sigma_rho
  have hrpow_zero : Tendsto (fun k ↦ ‖iter.x (k + 1) - iter.x k‖ ^ alg.α) atTop (𝓝 0) :=
    tendsto_rpow_zero_of_pos hstep_zero alg.hα.1
  have htarget_pos : 0 < (iter.sigma kBar + 1)⁻¹ :=
    inv_pos.mpr (by linarith [iter.sigma_pos kBar])
  obtain ⟨K_fin, hK_fin⟩ :=
    eventually_atTop.mp ((tendsto_order.mp hrpow_zero).2 _ htarget_pos)
  obtain ⟨k, hk_un, hk_gt⟩ := hJ.exists_gt (max kBar K_fin)
  have hk_bar : kBar ≤ k := le_trans (le_max_left _ _) (le_of_lt hk_gt)
  have hk_fin : K_fin ≤ k := le_trans (le_max_right _ _) (le_of_lt hk_gt)
  have hk1 : κ1 ≤ k := le_trans hκ2_ge (le_trans hkBar_ge hk_bar)
  have hne : iter.x (k + 1) ≠ iter.x k := (hun_small k hk1 hk_un).1
  have hrpow_pos : 0 < ‖iter.x (k + 1) - iter.x k‖ ^ alg.α :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) alg.α
  have hrpow_lt : ‖iter.x (k + 1) - iter.x k‖ ^ alg.α < (iter.sigma kBar + 1)⁻¹ :=
    hK_fin k hk_fin
  have hinv_gt : iter.sigma kBar + 1 < 1 / ‖iter.x (k + 1) - iter.x k‖ ^ alg.α := by
    rw [one_div, lt_inv_comm₀ (by linarith [iter.sigma_pos kBar]) hrpow_pos]
    exact hrpow_lt
  have hinv_lt : 1 / ‖iter.x (k + 1) - iter.x k‖ ^ alg.α < iter.sigma kBar := by
    rw [← (hconst_sigma_rho k hk_bar).1]
    exact (hsigma_step k hk_bar).2 hk_un
  linarith

/-- For bounded primal iterates `{x^k}`, the proximal sequence `{σ_k}` diverges to `+∞` if and only
if the unsuccessful feasibility branch Step (S.4)(b) is entered infinitely many times. -/
theorem tendsto_sigma_atTop_iff_infinite_unsucc
    (hx : Bornology.IsBounded (Set.range iter.x)) :
    Tendsto iter.sigma atTop atTop ↔ {k : ℕ | ¬ iter.succStep k}.Infinite := by
  refine ⟨iter.infinite_unsucc_of_tendsto_sigma_atTop, fun hJ ↦ ?_⟩
  by_cases hA : {k : ℕ | ¬ iter.succStep k ∧ iter.x (k + 1) = iter.x k}.Infinite
  · refine iter.tendsto_sigma_atTop_of_infinite_etaBar_mul (hA.mono fun k hk ↦ ?_)
    change alg.etaBar * iter.sigma k ≤ iter.sigma (k + 1)
    rw [iter.hsigma_unsucc k hk.1, unsuccSigma_def]
    simp [hk.2]
  · have hA_fin : {k : ℕ | ¬ iter.succStep k ∧ iter.x (k + 1) = iter.x k}.Finite :=
      Set.not_infinite.mp hA
    obtain ⟨k0, hk0⟩ := exists_forall_ge_not_mem_of_finite hA_fin
    have hne_ge : ∀ k ≥ k0, ¬ iter.succStep k → iter.x (k + 1) ≠ iter.x k :=
      fun k hk hun heq ↦ hk0 k hk ⟨hun, heq⟩
    by_cases hD : {k : ℕ | iter.eps (k + 1) < iter.eps k}.Infinite
    · have heps0 : Tendsto iter.eps atTop (𝓝 0) :=
        iter.tendsto_eps_zero_of_infinite_eps_dec hD
      have hK_inf := iter.infinite_lt_eps_of_infinite_eps_dec hD
      rw [iter.tendsto_sigma_atTop_iff_not_bddAbove]
      intro ⟨B, hB⟩
      have hB_pos : 0 < max B 1 + 1 := by positivity
      obtain ⟨N, hN⟩ :=
        eventually_atTop.mp ((tendsto_order.mp heps0).2 (max B 1 + 1)⁻¹ (inv_pos.mpr hB_pos))
      obtain ⟨k, ⟨hun, hlt_eps⟩, hk_gt⟩ := hK_inf.exists_gt (max k0 N)
      have hk0_le : k0 ≤ k := le_trans (le_max_left _ _) (le_of_lt hk_gt)
      have hN_le : N ≤ k := le_trans (le_max_right _ _) (le_of_lt hk_gt)
      have hne : iter.x (k + 1) ≠ iter.x k := hne_ge k hk0_le hun
      have hrpow_pos : 0 < ‖iter.x (k + 1) - iter.x k‖ ^ alg.α :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) alg.α
      have hsigma_ge_inv : (iter.eps k)⁻¹ ≤ iter.sigma (k + 1) := by
        rw [iter.hsigma_unsucc k hun, unsuccSigma_def]
        simp only [hne, ite_false]
        refine le_trans ?_ (le_max_left _ _)
        rw [one_div]
        exact inv_anti₀ hrpow_pos (le_of_lt hlt_eps)
      have heps_lt : iter.eps k < (max B 1 + 1)⁻¹ := hN k hN_le
      have hinv_gt : max B 1 + 1 < (iter.eps k)⁻¹ :=
        (lt_inv_comm₀ (iter.eps_pos k) hB_pos).mp heps_lt
      have hsigma_le : iter.sigma (k + 1) ≤ B := hB ⟨k + 1, rfl⟩
      have hB_le : B ≤ max B 1 := le_max_left B 1
      linarith
    · have hD_fin : {k : ℕ | iter.eps (k + 1) < iter.eps k}.Finite := Set.not_infinite.mp hD
      obtain ⟨κ0, hκ0⟩ := exists_forall_ge_not_mem_of_finite hD_fin
      set κ := max k0 κ0
      have hno_dec : ∀ k ≥ κ, iter.eps (k + 1) = iter.eps k := fun k hk ↦ by
        have hle : iter.eps (k + 1) ≤ iter.eps k := iter.eps_antitone (Nat.le_succ k)
        have hnlt : ¬ (iter.eps (k + 1) < iter.eps k) := hκ0 k (le_trans (le_max_right _ _) hk)
        exact le_antisymm hle (not_lt.mp hnlt)
      by_cases hS_big :
          {k : ℕ | ¬ iter.succStep k ∧ κ ≤ k ∧
            iter.eps k ≤ ‖iter.x (k + 1) - iter.x k‖ ^ alg.α}.Infinite
      · refine iter.tendsto_sigma_atTop_of_infinite_etaBar_mul (hS_big.mono fun k hk ↦ ?_)
        exact iter.etaBar_mul_sigma_le_of_unsucc hk.1 hk.2.2
      · have hS_fin :
            {k : ℕ | ¬ iter.succStep k ∧ κ ≤ k ∧
              iter.eps k ≤ ‖iter.x (k + 1) - iter.x k‖ ^ alg.α}.Finite :=
          Set.not_infinite.mp hS_big
        obtain ⟨κ_big, hκ_big⟩ := exists_forall_ge_not_mem_of_finite hS_fin
        set κ1 := max κ κ_big
        refine (iter.subcase_bIIb_contradiction hx hJ (κ1 := κ1)
          (fun k hk ↦ hno_dec k (le_trans (le_max_left _ _) hk)) ?_).elim
        intro k hk hun
        have hk_κ : κ ≤ k := le_trans (le_max_left _ _) hk
        have hk_big : κ_big ≤ k := le_trans (le_max_right _ _) hk
        refine ⟨hne_ge k (le_trans (le_max_left _ _) hk_κ) hun, ?_⟩
        by_contra hge
        push Not at hge
        exact hκ_big k hk_big ⟨hun, hk_κ, hge⟩

/-- Equivalent boundedness form: for bounded `{x^k}`, `{σ_k}` is bounded above if and only if the
unsuccessful feasibility branch Step (S.4)(b) is entered only finitely many times. -/
theorem bddAbove_range_sigma_iff_finite_unsucc
    (hx : Bornology.IsBounded (Set.range iter.x)) :
    BddAbove (Set.range iter.sigma) ↔ {k : ℕ | ¬ iter.succStep k}.Finite := by
  have h1 := iter.tendsto_sigma_atTop_iff_not_bddAbove
  have h2 := iter.tendsto_sigma_atTop_iff_infinite_unsucc hx
  rw [Set.Infinite] at h2
  tauto

/-- Combined growth characterization of proximal and penalty parameters: when `{x^k}` stays
bounded, `σ_k → ∞` holds if and only if Step (S.4)(b) occurs infinitely many times, and in this
case `ρ_k → ∞` as well. -/
theorem proximal_growth (hx : Bornology.IsBounded (Set.range iter.x)) :
    (Tendsto iter.sigma atTop atTop ↔ {k : ℕ | ¬ iter.succStep k}.Infinite) ∧
      (Tendsto iter.sigma atTop atTop → Tendsto iter.rho atTop atTop) :=
  ⟨iter.tendsto_sigma_atTop_iff_infinite_unsucc hx,
    iter.tendsto_rho_atTop_iff_tendsto_sigma_atTop.mpr⟩

/-! ### Bounded-`σ` Asymptotic Feasibility and Step Convergence -/

/-- When `{x^k}` is bounded and `{σ_k}` is bounded above, there exists `κ ≥ 1` from which onward
every step takes the successful branch Step (S.4)(a) and both `σ_k` and `ρ_k` remain constant. -/
lemma exists_forall_ge_succStep_of_bddAbove_sigma
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hσ : BddAbove (Set.range iter.sigma)) :
    ∃ κ ≥ 1, (∀ k ≥ κ, iter.succStep k) ∧
      (∀ k ≥ κ, iter.sigma k = iter.sigma κ ∧ iter.rho k = iter.rho κ) := by
  have hfin := (iter.bddAbove_range_sigma_iff_finite_unsucc hx).mp hσ
  obtain ⟨N, hN⟩ := exists_forall_ge_not_mem_of_finite hfin
  set κ := max 1 N
  have hsucc : ∀ k ≥ κ, iter.succStep k := fun k hk ↦ by
    by_contra hun
    exact hN k (le_trans (le_max_right 1 N) hk) hun
  refine ⟨κ, le_max_left 1 N, hsucc, fun k hk ↦ ?_⟩
  have hσ_eq : iter.sigma k = iter.sigma κ := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [iter.hsigma_succ j (hsucc j hj), ih]
  refine ⟨hσ_eq, ?_⟩
  rw [iter.rho_eq_rpow k, iter.rho_eq_rpow κ, hσ_eq]

/-- When `{x^k}` is bounded and `{σ_k}` is bounded above, equality residuals `A x^k - b`,
complementarity residuals `min {-c(x^{k+1}), ρ_k⁻¹ u^k}`, step norms `‖x^{k+1} - x^k‖`, and
proximal gradient terms `σ_k Q_k (x^{k+1} - x^k)` all converge to `0`. -/
theorem tendsto_feasibility_and_step_zero_of_bddAbove_sigma
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hσ : BddAbove (Set.range iter.sigma)) :
    Tendsto (fun k ↦ P.eqMap (iter.x k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ vecMin (- P.ineqVec (iter.x (k + 1))) ((iter.rho k)⁻¹ • iter.u k))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖iter.x (k + 1) - iter.x k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ iter.sigma k • matMulVec (alg.Q k) (iter.x (k + 1) - iter.x k))
        atTop (𝓝 0) := by
  obtain ⟨κ, hκ1, hsucc, hconst⟩ := iter.exists_forall_ge_succStep_of_bddAbove_sigma hx hσ
  have heq0 : Tendsto (fun k ↦ P.eqMap (iter.x k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_zero_of_geom_le (le_of_lt alg.hθ.1) alg.hθ.2 (fun _ ↦ norm_nonneg _)
      (N := κ) fun k hk ↦ ?_
    exact ((iter.hsuccStep_iff k (le_trans hκ1 hk)).mp (hsucc k hk)).1
  have hineq0 :
      Tendsto (fun k ↦ vecMin (- P.ineqVec (iter.x (k + 1))) ((iter.rho k)⁻¹ • iter.u k))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_zero_of_geom_le (le_of_lt alg.hθ.1) alg.hθ.2 (fun _ ↦ norm_nonneg _)
      (N := κ) fun k hk ↦ ?_
    have hk_succ :=
      ((iter.hsuccStep_iff (k + 1) (by omega)).mp (hsucc (k + 1) (by omega))).2
    simpa only [Nat.add_sub_cancel] using hk_succ
  have hstep0 : Tendsto (fun k ↦ ‖iter.x (k + 1) - iter.x k‖) atTop (𝓝 0) :=
    iter.tendsto_norm_x_sub_zero_of_eventually_const_sigma_rho hx hconst
  have hprox0 :
      Tendsto (fun k ↦ iter.sigma k • matMulVec (alg.Q k) (iter.x (k + 1) - iter.x k))
        atTop (𝓝 0) := by
    obtain ⟨B, hB⟩ := hσ
    have hB_nn : 0 ≤ B := le_trans (le_of_lt (iter.sigma_pos 0)) (hB ⟨0, rfl⟩)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ k : ℕ,
        ‖iter.sigma k • matMulVec (alg.Q k) (iter.x (k + 1) - iter.x k)‖ ≤
          (B * alg.lamMax) * ‖iter.x (k + 1) - iter.x k‖ := by
      intro k
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (iter.sigma_pos k)]
      have hQ_le :=
        norm_matMulVec_le (alg.hQ_herm k) alg.hlamMin_pos (alg.hQ_eig k)
          (iter.x (k + 1) - iter.x k)
      have hσ_le : iter.sigma k ≤ B := hB ⟨k, rfl⟩
      have hlamMax_nn : 0 ≤ alg.lamMax := le_trans (le_of_lt alg.hlamMin_pos) alg.hlam_le
      calc
        iter.sigma k * ‖matMulVec (alg.Q k) (iter.x (k + 1) - iter.x k)‖ ≤
            iter.sigma k * (alg.lamMax * ‖iter.x (k + 1) - iter.x k‖) :=
          mul_le_mul_of_nonneg_left hQ_le (le_of_lt (iter.sigma_pos k))
        _ ≤ B * (alg.lamMax * ‖iter.x (k + 1) - iter.x k‖) :=
          mul_le_mul_of_nonneg_right hσ_le (mul_nonneg hlamMax_nn (norm_nonneg _))
        _ = (B * alg.lamMax) * ‖iter.x (k + 1) - iter.x k‖ := by ring
    have hrhs : Tendsto (fun k ↦ (B * alg.lamMax) * ‖iter.x (k + 1) - iter.x k‖) atTop (𝓝 0) := by
      simpa using hstep0.const_mul (B * alg.lamMax)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs
  exact ⟨heq0, hineq0, hstep0, hprox0⟩

/-! ### Subsequence Extraction for Unbounded `{σ_k}` -/

/-- When `{x^k}` is bounded, `σ_k → ∞`, and `‖x^{k+1} - x^k‖ → 0`, there exists a strictly
increasing index subsequence `φ : ℕ → ℕ` along which `σ_{φ(j)} Q_{φ(j)} (x^{φ(j)+1} - x^{φ(j)})`
converges to `0`. -/
theorem exists_subseq_tendsto_sigma_smul_matMulVec_zero
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hσ : Tendsto iter.sigma atTop atTop)
    (hstep : Tendsto (fun k ↦ ‖iter.x (k + 1) - iter.x k‖) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦
          iter.sigma (φ j) • matMulVec (alg.Q (φ j)) (iter.x (φ j + 1) - iter.x (φ j)))
        atTop (𝓝 0) := by
  by_cases hSeq : {k : ℕ | iter.x (k + 1) = iter.x k}.Infinite
  · refine ⟨Nat.nth (· ∈ {k : ℕ | iter.x (k + 1) = iter.x k}), Nat.nth_strictMono hSeq, ?_⟩
    have hzero :
        (fun j ↦
          iter.sigma (Nat.nth (· ∈ {k : ℕ | iter.x (k + 1) = iter.x k}) j) •
            matMulVec (alg.Q (Nat.nth (· ∈ {k : ℕ | iter.x (k + 1) = iter.x k}) j))
              (iter.x (Nat.nth (· ∈ {k : ℕ | iter.x (k + 1) = iter.x k}) j + 1) -
                iter.x (Nat.nth (· ∈ {k : ℕ | iter.x (k + 1) = iter.x k}) j))) =
        fun _ ↦ 0 := by
      ext j : 1
      have heq :
          iter.x (Nat.nth (· ∈ {k : ℕ | iter.x (k + 1) = iter.x k}) j + 1) =
            iter.x (Nat.nth (· ∈ {k : ℕ | iter.x (k + 1) = iter.x k}) j) :=
        Nat.nth_mem_of_infinite hSeq j
      rw [heq, sub_self, matMulVec_zero, smul_zero]
    rw [hzero]
    exact tendsto_const_nhds
  · have hD_inf : {k : ℕ | iter.eps (k + 1) < iter.eps k}.Infinite := by
      by_contra hD_not
      have hSeq_fin : {k : ℕ | iter.x (k + 1) = iter.x k}.Finite := Set.not_infinite.mp hSeq
      have hD_fin : {k : ℕ | iter.eps (k + 1) < iter.eps k}.Finite := Set.not_infinite.mp hD_not
      obtain ⟨k0, hk0⟩ := exists_forall_ge_not_mem_of_finite hSeq_fin
      obtain ⟨κ0, hκ0⟩ := exists_forall_ge_not_mem_of_finite hD_fin
      have heps_step : ∀ k ≥ κ0, iter.eps (k + 1) = iter.eps k := fun k hk ↦
        le_antisymm (iter.eps_antitone (Nat.le_succ k)) (not_lt.mp (hκ0 k hk))
      have heps_const : ∀ k ≥ κ0, iter.eps k = iter.eps κ0 := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => rfl
        | succ j hj ih => rw [heps_step j hj, ih]
      have hrpow0 : Tendsto (fun k ↦ ‖iter.x (k + 1) - iter.x k‖ ^ alg.α) atTop (𝓝 0) :=
        tendsto_rpow_zero_of_pos hstep alg.hα.1
      obtain ⟨κ_step, hκ_step⟩ :=
        eventually_atTop.mp ((tendsto_order.mp hrpow0).2 (iter.eps κ0) (iter.eps_pos κ0))
      set κ1 := max k0 (max κ0 κ_step)
      exact iter.subcase_bIIb_contradiction hx (iter.infinite_unsucc_of_tendsto_sigma_atTop hσ)
        (κ1 := κ1)
        (fun k hk ↦ heps_step k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)))
        fun k hk _ ↦ by
          have hk0_le : k0 ≤ k := le_trans (le_max_left _ _) hk
          have hκ0_le : κ0 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
          have hκs_le : κ_step ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
          refine ⟨hk0 k hk0_le, ?_⟩
          rw [heps_const k hκ0_le]
          exact hκ_step k hκs_le
    set Λ' := {k : ℕ | ¬ iter.succStep k ∧ iter.x (k + 1) ≠ iter.x k ∧
      iter.sigma (k + 1) = 1 / ‖iter.x (k + 1) - iter.x k‖ ^ alg.α}
    have hΛ_inf : Λ'.Infinite := iter.infinite_inv_rpow_of_infinite_eps_dec hD_inf
    set φ : ℕ → ℕ := Nat.nth (· ∈ Λ')
    have hφ_mono : StrictMono φ := Nat.nth_strictMono hΛ_inf
    refine ⟨φ, hφ_mono, ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ j : ℕ,
        ‖iter.sigma (φ j) • matMulVec (alg.Q (φ j)) (iter.x (φ j + 1) - iter.x (φ j))‖ ≤
          alg.lamMax * ‖iter.x (φ j + 1) - iter.x (φ j)‖ ^ (1 - alg.α) := by
      intro j
      obtain ⟨_, hne, hσ_eq⟩ := Nat.nth_mem_of_infinite hΛ_inf j
      set dx := iter.x (φ j + 1) - iter.x (φ j)
      change iter.sigma (φ j + 1) = 1 / ‖dx‖ ^ alg.α at hσ_eq
      have hdx_pos : 0 < ‖dx‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (iter.sigma_pos (φ j))]
      have hQ_le := norm_matMulVec_le (alg.hQ_herm (φ j)) alg.hlamMin_pos (alg.hQ_eig (φ j)) dx
      have hσ_le : iter.sigma (φ j) ≤ iter.sigma (φ j + 1) := iter.sigma_mono (Nat.le_succ (φ j))
      have hlamMax_nn : 0 ≤ alg.lamMax := le_trans (le_of_lt alg.hlamMin_pos) alg.hlam_le
      have hrpow_sub : ‖dx‖ / ‖dx‖ ^ alg.α = ‖dx‖ ^ (1 - alg.α) := by
        rw [Real.rpow_sub hdx_pos, Real.rpow_one]
      calc
        iter.sigma (φ j) * ‖matMulVec (alg.Q (φ j)) dx‖ ≤
            iter.sigma (φ j) * (alg.lamMax * ‖dx‖) :=
          mul_le_mul_of_nonneg_left hQ_le (le_of_lt (iter.sigma_pos (φ j)))
        _ ≤ iter.sigma (φ j + 1) * (alg.lamMax * ‖dx‖) :=
          mul_le_mul_of_nonneg_right hσ_le (mul_nonneg hlamMax_nn (norm_nonneg dx))
        _ = (1 / ‖dx‖ ^ alg.α) * (alg.lamMax * ‖dx‖) := by rw [hσ_eq]
        _ = alg.lamMax * (‖dx‖ / ‖dx‖ ^ alg.α) := by ring
        _ = alg.lamMax * ‖dx‖ ^ (1 - alg.α) := by rw [hrpow_sub]
    have hstep_sub : Tendsto (fun j ↦ ‖iter.x (φ j + 1) - iter.x (φ j)‖) atTop (𝓝 0) :=
      hstep.comp hφ_mono.tendsto_atTop
    have hrpow_sub0 :
        Tendsto (fun j ↦ ‖iter.x (φ j + 1) - iter.x (φ j)‖ ^ (1 - alg.α)) atTop (𝓝 0) :=
      tendsto_rpow_zero_of_pos hstep_sub (sub_pos.mpr alg.hα.2)
    have hrhs :
        Tendsto (fun j ↦ alg.lamMax * ‖iter.x (φ j + 1) - iter.x (φ j)‖ ^ (1 - alg.α))
          atTop (𝓝 0) := by
      simpa using hrpow_sub0.const_mul alg.lamMax
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs

end PsALMDCIterates

end Papers.arxiv_2505_15369

end

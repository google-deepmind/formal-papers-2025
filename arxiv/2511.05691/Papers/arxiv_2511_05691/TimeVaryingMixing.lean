module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Broderick, Ali Jadbabaie, Vanessa
   Lin, Manuel Quintero, Arnab Sarker, Sean R. Sinclair, "Network and Risk Analysis of Surety
   Bonds", arXiv:2511.05691 (v2), https://arxiv.org/abs/2511.05691. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05691.TimeVarying

/-!
# Time-Varying Mixing Bounds and Unobserved-Edge Risk Imputation

This module formalizes Theorem 4 (`\label{thm:mixing_time_tv}`) via synchronous quantile coupling
in Appendix C.1 (`\label{app:time_varying_mixing}`, lines 155–178 and 214–274) and the unobserved
contract imputation methodology in Appendix D.2 (`\label{app:simulations_unobserved_edges}`,
lines 28–56) of `arXiv:2511.05691v2`.

## Main declarations

- `Papers.«arxiv-2511.05691».TimeVaryingContractorNetwork`:
  `tvDistVec_stateDistFrom_le_norm_propMatrixProd`,
  `probTvDist_trajLaw_map_eval_le_norm_propMatrixProd`,
  `tvDistVec_stateDistFrom_le_pow`,
  `probTvDist_trajLaw_map_eval_le_pow`,
  `tendsto_tvDistVec_stateDistFrom_zero`
- `Papers.«arxiv-2511.05691».ContractorNetwork.unobservedWeight`,
  `Papers.«arxiv-2511.05691».HasEqualUnobservedTypeShares`,
  `Papers.«arxiv-2511.05691».hasEqualUnobservedTypeShares_iff_full_eq_unobserved`,
  `Papers.«arxiv-2511.05691».imputedDummyRisk`,
  `Papers.«arxiv-2511.05691».imputedDummyRisk_eq_unobserved_weighted_avg`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.imputedDummyRisk`

## Source correspondence

- `parts/app_stochastic_process_proofs.tex`
  (`\label{app:time_varying_mixing}`, lines 155–178 and 214–274): `\label{thm:mixing_time_tv}`,
  `\label{eq:tv_bound_tv}`, and `\label{eq:tmix_tv_bound}`.
- `parts/app_simulations.tex`
  (`\label{app:simulations_unobserved_edges}`, lines 28–56): unobserved contract share, equal
  segment-share assumption, and imputed dummy baseline risk.

-/

public section

namespace Papers.arxiv_2511_05691

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TimeVaryingContractorNetwork

/-! ### 3. Synchronous Quantile Coupling and Time-Varying Mixing Bound -/

section TimeVaryingMixing

/-- Optimal 1-coordinate Bernoulli quantile coupling mass on `Bool × Bool`. -/
private def tvBernoulliCouplingMass (p q : ℝ) : Bool → Bool → ℝ
  | true, true => min p q
  | true, false => p - min p q
  | false, true => q - min p q
  | false, false => 1 - max p q

private lemma tvBernoulliCouplingMass_nonneg {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a b : Bool) :
    0 ≤ tvBernoulliCouplingMass p q a b := by
  cases a <;> cases b
  · exact sub_nonneg.mpr (max_le hp1 hq1)
  · exact sub_nonneg.mpr (min_le_right p q)
  · exact sub_nonneg.mpr (min_le_left p q)
  · exact le_min hp0 hq0

private lemma sum_tvBernoulliCouplingMass_right (p q : ℝ) (a : Bool) :
    ∑ b : Bool, tvBernoulliCouplingMass p q a b = bernoulliMass p a := by
  cases a <;> simp [tvBernoulliCouplingMass]; linarith [min_add_max p q]

private lemma sum_tvBernoulliCouplingMass_left (p q : ℝ) (b : Bool) :
    ∑ a : Bool, tvBernoulliCouplingMass p q a b = bernoulliMass q b := by
  cases b <;> simp [tvBernoulliCouplingMass]; linarith [min_add_max p q]

private lemma sum_tvBernoulliCouplingMass_abs_sub (p q : ℝ) :
    (∑ ab : Bool × Bool, tvBernoulliCouplingMass p q ab.1 ab.2 *
      |(if ab.1 then (1 : ℝ) else 0) - (if ab.2 then 1 else 0)|) = |p - q| := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, tvBernoulliCouplingMass, ↓reduceIte, Bool.false_eq_true, sub_self,
    abs_zero, mul_zero, sub_zero, abs_one, mul_one, zero_sub, abs_neg, add_zero, zero_add]
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq, abs_of_nonpos (sub_nonpos.mpr hpq)]; ring
  · rw [min_eq_right hqp, abs_of_nonneg (sub_nonneg.mpr hqp)]; ring

private noncomputable def tvSyncTransitionMatrix {V : Type*} [Fintype V]
    (tv : TimeVaryingContractorNetwork V) (t : ℕ) :
    Matrix ((V → Bool) × (V → Bool)) ((V → Bool) × (V → Bool)) ℝ :=
  Matrix.of fun pq pq' ↦ ∏ i : V, tvBernoulliCouplingMass
    (tv.condFailProb t pq.1 i) (tv.condFailProb t pq.2 i) (pq'.1 i) (pq'.2 i)

private lemma tvSyncTransitionMatrix_nonneg {V : Type*} [Fintype V]
    (tv : TimeVaryingContractorNetwork V) (t : ℕ) (pq pq' : (V → Bool) × (V → Bool)) :
    0 ≤ tvSyncTransitionMatrix tv t pq pq' :=
  Finset.prod_nonneg fun i _ ↦ tvBernoulliCouplingMass_nonneg
    (tv.condFailProb_nonneg t pq.1 i) (tv.condFailProb_le_one t pq.1 i)
    (tv.condFailProb_nonneg t pq.2 i) (tv.condFailProb_le_one t pq.2 i) (pq'.1 i) (pq'.2 i)

section CouplingBounds
open scoped Matrix.Norms.Operator
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_prod_tvBernoulliCouplingMass_right (p q : V → ℝ) (u : V → Bool) :
    (∑ v : V → Bool, ∏ i : V, tvBernoulliCouplingMass (p i) (q i) (u i) (v i)) =
      ∏ i : V, bernoulliMass (p i) (u i) := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun i _ ↦ sum_tvBernoulliCouplingMass_right (p i) (q i) (u i)

private lemma sum_prod_tvBernoulliCouplingMass_left (p q : V → ℝ) (v : V → Bool) :
    (∑ u : V → Bool, ∏ i : V, tvBernoulliCouplingMass (p i) (q i) (u i) (v i)) =
      ∏ i : V, bernoulliMass (q i) (v i) := by
  rw [← Fintype.prod_sum (fun i a ↦ tvBernoulliCouplingMass (p i) (q i) a (v i))]
  exact Finset.prod_congr rfl fun i _ ↦ sum_tvBernoulliCouplingMass_left (p i) (q i) (v i)

private lemma sum_prod_tvBernoulliCouplingMass_abs_failInd (p q : V → ℝ) (i : V) :
    (∑ pq : (V → Bool) × (V → Bool),
      (∏ j : V, tvBernoulliCouplingMass (p j) (q j) (pq.1 j) (pq.2 j)) *
        |failInd pq.1 i - failInd pq.2 i|) = |p i - q i| := by
  let e : (Bool × Bool) × ({j : V // j ≠ i} → Bool × Bool) ≃ (V → Bool) × (V → Bool) :=
    { toFun := fun ⟨ab, g⟩ ↦
        (fun j ↦ if h : j = i then ab.1 else (g ⟨j, h⟩).1,
         fun j ↦ if h : j = i then ab.2 else (g ⟨j, h⟩).2)
      invFun := fun pq ↦ ((pq.1 i, pq.2 i), fun j ↦ (pq.1 j.1, pq.2 j.1))
      left_inv := fun ⟨ab, g⟩ ↦ by
        ext <;> [simp; simp; (rename_i j; simp [j.2]); (rename_i j; simp [j.2])]
      right_inv := fun pq ↦ by ext j <;> by_cases h : j = i <;> simp [h] }
  rw [← Equiv.sum_comp e]
  have hterm : ∀ w : (Bool × Bool) × ({j : V // j ≠ i} → Bool × Bool),
      (∏ j : V, tvBernoulliCouplingMass (p j) (q j) ((e w).1 j) ((e w).2 j)) *
        |failInd (e w).1 i - failInd (e w).2 i| =
      (tvBernoulliCouplingMass (p i) (q i) w.1.1 w.1.2 *
        |(if w.1.1 then (1 : ℝ) else 0) - (if w.1.2 then 1 else 0)|) *
        ∏ j : {j : V // j ≠ i},
          tvBernoulliCouplingMass (p j.1) (q j.1) (w.2 j).1 (w.2 j).2 := fun ⟨ab, g⟩ ↦ by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ tvBernoulliCouplingMass (p j) (q j) ((e (ab, g)).1 j) ((e (ab, g)).2 j))
      (Finset.mem_univ i), failInd_apply, failInd_apply,
      show (e (ab, g)).1 i = ab.1 by simp [e], show (e (ab, g)).2 i = ab.2 by simp [e]]
    have herase : (∏ j ∈ Finset.univ.erase i,
        tvBernoulliCouplingMass (p j) (q j) ((e (ab, g)).1 j) ((e (ab, g)).2 j)) =
        ∏ j : {j : V // j ≠ i},
          tvBernoulliCouplingMass (p j.1) (q j.1) (g j).1 (g j).2 := by
      rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp)]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [show (e (ab, g)).1 j.1 = (g j).1 by simp [e, j.2],
          show (e (ab, g)).2 j.1 = (g j).2 by simp [e, j.2]]
    rw [herase]; ring
  simp_rw [hterm]; rw [Fintype.sum_prod_type]
  have hunit : ∀ j : {j : V // j ≠ i},
      (∑ c : Bool × Bool, tvBernoulliCouplingMass (p j.1) (q j.1) c.1 c.2) = 1 := fun j ↦ by
    rw [Fintype.sum_prod_type]; simp_rw [sum_tvBernoulliCouplingMass_right]
    exact sum_bernoulliMass (p j.1)
  have hg : (∑ y : {j : V // j ≠ i} → Bool × Bool,
      ∏ j, tvBernoulliCouplingMass (p j.1) (q j.1) (y j).1 (y j).2) = 1 := by
    rw [← Fintype.prod_sum (fun (j : {j : V // j ≠ i}) (c : Bool × Bool) ↦
      tvBernoulliCouplingMass (p j.1) (q j.1) c.1 c.2)]
    simp [hunit]
  refine (Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_).trans
    (sum_tvBernoulliCouplingMass_abs_sub (p i) (q i))
  cases a <;> cases b <;> simp [← Finset.mul_sum, hg]

private noncomputable def tvSyncCoupling (tv : TimeVaryingContractorNetwork V)
    (x y : V → Bool) : ℕ → ((V → Bool) × (V → Bool)) → ℝ
  | 0 => Pi.single (x, y) 1
  | t + 1 => tvSyncCoupling tv x y t ᵥ* tvSyncTransitionMatrix tv t

private lemma tvSyncCoupling_nonneg (tv : TimeVaryingContractorNetwork V) (x y : V → Bool) :
    ∀ t : ℕ, ∀ pq : (V → Bool) × (V → Bool), 0 ≤ tvSyncCoupling tv x y t pq
  | 0, pq => (isProbDist_pi_single (x, y)).nonneg pq
  | t + 1, pq' => Finset.sum_nonneg fun pq _ ↦ mul_nonneg
      (tvSyncCoupling_nonneg tv x y t pq) (tvSyncTransitionMatrix_nonneg tv t pq pq')

private lemma sum_tvSyncCoupling_right (tv : TimeVaryingContractorNetwork V) (x y : V → Bool) :
    ∀ t : ℕ, ∀ u : V → Bool,
      (∑ v : V → Bool, tvSyncCoupling tv x y t (u, v)) = tv.stateDistFrom x t u
  | 0, u => by by_cases h : u = x <;> simp [tvSyncCoupling, stateDistFrom_zero, Pi.single_apply, h]
  | t + 1, u' => by
    simp only [tvSyncCoupling, stateDistFrom_succ, Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, tvSyncTransitionMatrix, Matrix.of_apply,
      sum_prod_tvBernoulliCouplingMass_right, ← transitionMatrix_apply]
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.sum_mul, sum_tvSyncCoupling_right tv x y t]

private lemma sum_tvSyncCoupling_left (tv : TimeVaryingContractorNetwork V) (x y : V → Bool) :
    ∀ t : ℕ, ∀ v : V → Bool,
      (∑ u : V → Bool, tvSyncCoupling tv x y t (u, v)) = tv.stateDistFrom y t v
  | 0, v => by by_cases h : v = y <;> simp [tvSyncCoupling, stateDistFrom_zero, Pi.single_apply, h]
  | t + 1, v' => by
    simp only [tvSyncCoupling, stateDistFrom_succ, Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, tvSyncTransitionMatrix, Matrix.of_apply,
      sum_prod_tvBernoulliCouplingMass_left, ← transitionMatrix_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_tvSyncCoupling_left tv x y t]

/-- Expected coordinate discrepancy `D_i^t = E[|X_i^t - Y_i^t|]` under `tvSyncCoupling`. -/
private noncomputable def tvExpectedDiff (tv : TimeVaryingContractorNetwork V)
    (x y : V → Bool) (t : ℕ) (i : V) : ℝ :=
  ∑ pq : (V → Bool) × (V → Bool), tvSyncCoupling tv x y t pq * |failInd pq.1 i - failInd pq.2 i|

private lemma tvExpectedDiff_zero (tv : TimeVaryingContractorNetwork V) (x y : V → Bool) (i : V) :
    tvExpectedDiff tv x y 0 i = |failInd x i - failInd y i| := by
  simp [tvExpectedDiff, tvSyncCoupling, Pi.single_apply]

/-- Coupling inequality `d_TV(P(X^t | x), P(Y^t | y)) ≤ ∑_i D_i^t` (`lines 226-231`). -/
private lemma tvDistVec_stateDistFrom_le_sum_tvExpectedDiff (tv : TimeVaryingContractorNetwork V)
    (x y : V → Bool) (t : ℕ) :
    tvDistVec (tv.stateDistFrom x t) (tv.stateDistFrom y t) ≤
      ∑ i : V, tvExpectedDiff tv x y t i := by
  let γ := tvSyncCoupling tv x y t
  have hγ : ∀ pq, 0 ≤ γ pq := tvSyncCoupling_nonneg tv x y t
  have hdisagree : tvDistVec (tv.stateDistFrom x t) (tv.stateDistFrom y t) ≤
      ∑ u : V → Bool, ∑ v ∈ Finset.univ.erase u, γ (u, v) := by
    rw [tvDistVec_apply]
    have hpt : ∀ u : V → Bool, |tv.stateDistFrom x t u - tv.stateDistFrom y t u| ≤
        (∑ v ∈ Finset.univ.erase u, γ (u, v)) + (∑ v ∈ Finset.univ.erase u, γ (v, u)) := fun u ↦ by
      rw [← sum_tvSyncCoupling_right tv x y t u, ← sum_tvSyncCoupling_left tv x y t u,
        ← Finset.add_sum_erase Finset.univ (fun v ↦ γ (u, v)) (Finset.mem_univ u),
        ← Finset.add_sum_erase Finset.univ (fun v ↦ γ (v, u)) (Finset.mem_univ u),
        add_sub_add_left_eq_sub]
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (Finset.sum_nonneg fun v _ ↦ hγ (u, v)),
          abs_of_nonneg (Finset.sum_nonneg fun v _ ↦ hγ (v, u))])
    have hsymm : (∑ u : V → Bool, ∑ v ∈ Finset.univ.erase u, γ (v, u)) =
        ∑ u : V → Bool, ∑ v ∈ Finset.univ.erase u, γ (u, v) := by
      simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hpt u
    rw [Finset.sum_add_distrib, hsymm] at hsum; linarith
  have hl1 : (∑ u : V → Bool, ∑ v ∈ Finset.univ.erase u, γ (u, v)) ≤
      ∑ pq : (V → Bool) × (V → Bool), γ pq * ∑ i : V, |failInd pq.1 i - failInd pq.2 i| := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun u _ ↦ (Finset.sum_le_sum fun v hv ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun v ↦
        mul_nonneg (hγ (u, v)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have hne : v ≠ u := (Finset.mem_erase.mp hv).1
    have hex : ∃ i₀ : V, u i₀ ≠ v i₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall).symm
    obtain ⟨i₀, hi₀⟩ := hex
    refine le_mul_of_one_le_right (hγ (u, v)) <|
      le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))
    cases h1 : u i₀ <;> cases h2 : v i₀ <;> simp_all [failInd_apply]
  refine hdisagree.trans (hl1.trans_eq ?_)
  simp_rw [Finset.mul_sum, tvExpectedDiff]; exact Finset.sum_comm

/-- One-step expected discrepancy domination `D^{t+1} ≤ M_t *ᵥ D^t` (`eq` line 242). -/
private lemma tvExpectedDiff_succ_le (tv : TimeVaryingContractorNetwork V)
    (x y : V → Bool) (t : ℕ) (i : V) :
    tvExpectedDiff tv x y (t + 1) i ≤ (tv.propMatrix t *ᵥ tvExpectedDiff tv x y t) i := by
  have hexpand : tvExpectedDiff tv x y (t + 1) i =
      ∑ pq : (V → Bool) × (V → Bool), tvSyncCoupling tv x y t pq *
        |tv.condFailProb t pq.1 i - tv.condFailProb t pq.2 i| := by
    simp only [tvExpectedDiff, tvSyncCoupling, Matrix.vecMul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun pq _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, tvSyncTransitionMatrix, Matrix.of_apply]
    rw [sum_prod_tvBernoulliCouplingMass_abs_failInd]
  rw [hexpand, Matrix.mulVec, dotProduct]
  have hdiff : ∀ pq : (V → Bool) × (V → Bool),
      |tv.condFailProb t pq.1 i - tv.condFailProb t pq.2 i| ≤
        ∑ j : V, tv.propMatrix t i j * |failInd pq.1 j - failInd pq.2 j| := fun pq ↦ by
    have hsub : tv.condFailProb t pq.1 i - tv.condFailProb t pq.2 i =
        tv.exposure t i * ∑ j : V, tv.weight t i j * (failInd pq.1 j - failInd pq.2 j) := by
      rw [condFailProb_eq_sum_univ, condFailProb_eq_sum_univ]
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hsub, abs_mul, abs_of_nonneg (tv.exposure_nonneg t i)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (tv.exposure_nonneg t i)).trans_eq ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (tv.weight_nonneg t i j), propMatrix_apply, mul_assoc]
  refine (Finset.sum_le_sum fun pq _ ↦
    mul_le_mul_of_nonneg_left (hdiff pq) (tvSyncCoupling_nonneg tv x y t pq)).trans_eq ?_
  simp_rw [Finset.mul_sum, tvExpectedDiff]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun pq _ ↦ by ring

/-- Iterated discrepancy domination `D^t ≤ (M_{t-1} ⋯ M_0) *ᵥ D^0` (`line 250`). -/
private lemma tvExpectedDiff_le_propMatrixProd_mulVec (tv : TimeVaryingContractorNetwork V)
    (x y : V → Bool) :
    ∀ t : ℕ, ∀ i : V,
      tvExpectedDiff tv x y t i ≤ (tv.propMatrixProd t *ᵥ tvExpectedDiff tv x y 0) i
  | 0, i => by rw [propMatrixProd_zero, Matrix.one_mulVec]
  | t + 1, i => by
    refine (tvExpectedDiff_succ_le tv x y t i).trans ?_
    rw [propMatrixProd_succ, ← Matrix.mulVec_mulVec]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (tvExpectedDiff_le_propMatrixProd_mulVec tv x y t j) (tv.propMatrix_nonneg t i j)

/-- Time-varying total-variation contraction bound:
`d_TV(P(X^t | x), P(Y^t | y)) ≤ |V| * ‖M_{t-1} ⋯ M_0‖_∞`. -/
theorem tvDistVec_stateDistFrom_le_norm_propMatrixProd (tv : TimeVaryingContractorNetwork V)
    (x y : V → Bool) (t : ℕ) :
    tvDistVec (tv.stateDistFrom x t) (tv.stateDistFrom y t) ≤
      (Fintype.card V : ℝ) * ‖tv.propMatrixProd t‖ := by
  have hd0 : ‖tvExpectedDiff tv x y 0‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    rw [tvExpectedDiff_zero, Real.norm_eq_abs, abs_abs]
    cases h1 : x i <;> cases h2 : y i <;> simp [failInd_apply, h1, h2]
  have hprod : ‖tv.propMatrixProd t *ᵥ tvExpectedDiff tv x y 0‖ ≤ ‖tv.propMatrixProd t‖ :=
    (Matrix.linfty_opNorm_mulVec _ _).trans <|
      (mul_le_mul_of_nonneg_left hd0 (norm_nonneg _)).trans_eq (mul_one _)
  calc tvDistVec (tv.stateDistFrom x t) (tv.stateDistFrom y t)
      ≤ ∑ i : V, tvExpectedDiff tv x y t i :=
        tvDistVec_stateDistFrom_le_sum_tvExpectedDiff tv x y t
    _ ≤ ∑ _i : V, ‖tv.propMatrixProd t *ᵥ tvExpectedDiff tv x y 0‖ :=
        Finset.sum_le_sum fun i _ ↦ (tvExpectedDiff_le_propMatrixProd_mulVec tv x y t i).trans <|
          (le_abs_self _).trans (Real.norm_eq_abs _ ▸
            norm_le_pi_norm (tv.propMatrixProd t *ᵥ tvExpectedDiff tv x y 0) i)
    _ = (Fintype.card V : ℝ) * ‖tv.propMatrixProd t *ᵥ tvExpectedDiff tv x y 0‖ := by simp
    _ ≤ (Fintype.card V : ℝ) * ‖tv.propMatrixProd t‖ :=
        mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)

/-- Measure-theoretic `probTvDist` bridge for trajectory marginals of `trajLaw`. -/
theorem probTvDist_trajLaw_map_eval_eq_tvDistVec (tv : TimeVaryingContractorNetwork V)
    (x y : V → Bool) (t : ℕ) :
    probTvDist ((tv.trajLaw x).map (fun ω ↦ ω t)) ((tv.trajLaw y).map (fun ω ↦ ω t)) =
      tvDistVec (tv.stateDistFrom x t) (tv.stateDistFrom y t) := by
  rw [tv.trajLaw_map_eval x t, tv.trajLaw_map_eval y t,
    ← tvDistVec_eq_probTvDist (tv.isProbDist_stateDistFrom x t) (tv.isProbDist_stateDistFrom y t)]

/-- Measure-theoretic `probTvDist` contraction bound in terms of `‖propMatrixProd t‖`. -/
theorem probTvDist_trajLaw_map_eval_le_norm_propMatrixProd (tv : TimeVaryingContractorNetwork V)
    (x y : V → Bool) (t : ℕ) :
    probTvDist ((tv.trajLaw x).map (fun ω ↦ ω t)) ((tv.trajLaw y).map (fun ω ↦ ω t)) ≤
      (Fintype.card V : ℝ) * ‖tv.propMatrixProd t‖ := by
  rw [tv.probTvDist_trajLaw_map_eval_eq_tvDistVec]
  exact tv.tvDistVec_stateDistFrom_le_norm_propMatrixProd x y t

/-- Time-varying geometric total-variation mixing bound:
`d_TV(P(X^t | x), P(Y^t | y)) ≤ |V| * ᾱ^{⌊t / 2⌋}`. -/
theorem tvDistVec_stateDistFrom_le_pow (tv : TimeVaryingContractorNetwork V) {αBar : ℝ}
    (hInv : tv.HasInvariantPureObligees) (hBound : tv.HasUniformExposureBound αBar)
    (x y : V → Bool) (t : ℕ) :
    tvDistVec (tv.stateDistFrom x t) (tv.stateDistFrom y t) ≤
      (Fintype.card V : ℝ) * αBar ^ (t / 2) :=
  (tv.tvDistVec_stateDistFrom_le_norm_propMatrixProd x y t).trans <|
    mul_le_mul_of_nonneg_left (tv.norm_propMatrixProd_le_pow hInv hBound t) (Nat.cast_nonneg _)

/-- Measure-theoretic `probTvDist` geometric mixing bound on trajectory marginals. -/
theorem probTvDist_trajLaw_map_eval_le_pow (tv : TimeVaryingContractorNetwork V) {αBar : ℝ}
    (hInv : tv.HasInvariantPureObligees) (hBound : tv.HasUniformExposureBound αBar)
    (x y : V → Bool) (t : ℕ) :
    probTvDist ((tv.trajLaw x).map (fun ω ↦ ω t)) ((tv.trajLaw y).map (fun ω ↦ ω t)) ≤
      (Fintype.card V : ℝ) * αBar ^ (t / 2) := by
  rw [tv.probTvDist_trajLaw_map_eval_eq_tvDistVec]
  exact tv.tvDistVec_stateDistFrom_le_pow hInv hBound x y t

/-- Under Assumptions 3 and 4, the time-varying process forgets arbitrary initial conditions in
total variation as `t → ∞`. -/
theorem tendsto_tvDistVec_stateDistFrom_zero (tv : TimeVaryingContractorNetwork V) {αBar : ℝ}
    (hInv : tv.HasInvariantPureObligees) (hBound : tv.HasUniformExposureBound αBar)
    (x y : V → Bool) :
    Tendsto (fun t : ℕ ↦ tvDistVec (tv.stateDistFrom x t) (tv.stateDistFrom y t))
      atTop (𝓝 0) := by
  have hb := tv.hasUniformExposureBound_iff.mp hBound
  have hdiv : Tendsto (fun t : ℕ ↦ t / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun t ht ↦ by omega⟩
  have hpow : Tendsto (fun t : ℕ ↦ (Fintype.card V : ℝ) * αBar ^ (t / 2)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hb.1.le hb.2.1).comp hdiv)
  exact squeeze_zero (fun _ ↦ tvDistVec_nonneg _ _)
    (tv.tvDistVec_stateDistFrom_le_pow hInv hBound x y) hpow

end CouplingBounds
end TimeVaryingMixing

end TimeVaryingContractorNetwork

/-! ### 4. Accounting for Unobserved Edges and Dummy Risk Imputation -/

section UnobservedEdges

section NetworkWeight
variable {V : Type*} [Fintype V] (net : ContractorNetwork V)

/-- Dummy outgoing weight `w_{i,out} = 1 - ∑_{k ∈ δ_in(i)} w_{ik}` assigned to unobserved
principals of obligee `i`. -/
noncomputable def ContractorNetwork.unobservedWeight (i : V) : ℝ :=
  1 - ∑ k ∈ net.inNeighborFinset i, net.weight i k
lemma ContractorNetwork.unobservedWeight_def (i : V) :
    net.unobservedWeight i = 1 - ∑ k ∈ net.inNeighborFinset i, net.weight i k := by rfl
lemma ContractorNetwork.sum_inNeighborFinset_weight (i : V) :
    ∑ k ∈ net.inNeighborFinset i, net.weight i k = ∑ k : V, net.weight i k := by
  simpa using net.sum_inNeighborFinset_weight_mul i (fun _ ↦ 1)
lemma ContractorNetwork.unobservedWeight_nonneg (i : V) : 0 ≤ net.unobservedWeight i := by
  rw [unobservedWeight_def, net.sum_inNeighborFinset_weight]; linarith [net.rowSum_weight_le_one i]
lemma ContractorNetwork.sum_inNeighbor_weight_add_unobservedWeight (i : V) :
    (∑ k ∈ net.inNeighborFinset i, net.weight i k) + net.unobservedWeight i = 1 := by
  rw [unobservedWeight_def]; ring
lemma ContractorNetwork.unobservedWeight_eq_zero_of_isPureObligee {i : V}
    (hi : net.IsPureObligee i) : net.unobservedWeight i = 0 := by
  rw [unobservedWeight_def, net.sum_inNeighborFinset_weight,
    net.rowSum_weight_eq_one_of_pureObligee i (net.isPureObligee_iff.mp hi), sub_self]

end NetworkWeight

/-- Equal unobserved segment-share condition: the observed
weight share in every product segment `k : τ` equals the unobserved weight share in segment `k`. -/
def HasEqualUnobservedTypeShares {U τ : Type*} [Fintype U] [DecidableEq U] [DecidableEq τ]
    (obs : Finset U) (wFull : U → ℝ) (ctype : U → τ) : Prop :=
  ∀ k : τ, (∑ j ∈ obs with ctype j = k, wFull j) / (∑ j ∈ obs, wFull j) =
    (∑ j ∈ obsᶜ with ctype j = k, wFull j) / (∑ j ∈ obsᶜ, wFull j)
lemma hasEqualUnobservedTypeShares_def {U τ : Type*} [Fintype U] [DecidableEq U] [DecidableEq τ]
    (obs : Finset U) (wFull : U → ℝ) (ctype : U → τ) :
    HasEqualUnobservedTypeShares obs wFull ctype = ∀ k : τ,
      (∑ j ∈ obs with ctype j = k, wFull j) / (∑ j ∈ obs, wFull j) =
        (∑ j ∈ obsᶜ with ctype j = k, wFull j) / (∑ j ∈ obsᶜ, wFull j) := by rfl
@[simp, grind =]
lemma hasEqualUnobservedTypeShares_iff {U τ : Type*} [Fintype U] [DecidableEq U] [DecidableEq τ]
    {obs : Finset U} {wFull : U → ℝ} {ctype : U → τ} :
    HasEqualUnobservedTypeShares obs wFull ctype ↔ ∀ k : τ,
      (∑ j ∈ obs with ctype j = k, wFull j) / (∑ j ∈ obs, wFull j) =
        (∑ j ∈ obsᶜ with ctype j = k, wFull j) / (∑ j ∈ obsᶜ, wFull j) := by rfl

/-- Equivalence between `HasEqualUnobservedTypeShares` (observed-share = unobserved-share) and
equality between full-network segment shares and unobserved segment shares
whenever both observed and unobserved contract weight totals are strictly positive. -/
theorem hasEqualUnobservedTypeShares_iff_full_eq_unobserved
    {U τ : Type*} [Fintype U] [DecidableEq U] [DecidableEq τ]
    {obs : Finset U} {wFull : U → ℝ} {ctype : U → τ}
    (hObs : 0 < ∑ j ∈ obs, wFull j) (hUnobs : 0 < ∑ j ∈ obsᶜ, wFull j) :
    HasEqualUnobservedTypeShares obs wFull ctype ↔ ∀ k : τ,
      (∑ j : U with ctype j = k, wFull j) / (∑ j : U, wFull j) =
        (∑ j ∈ obsᶜ with ctype j = k, wFull j) / (∑ j ∈ obsᶜ, wFull j) := by
  have hAll_eq : (∑ j : U, wFull j) = (∑ j ∈ obs, wFull j) + ∑ j ∈ obsᶜ, wFull j := by
    rw [← Finset.sum_add_sum_compl obs]
  have hAll_pos : 0 < ∑ j : U, wFull j := by linarith
  have hpart (k : τ) : (∑ j : U with ctype j = k, wFull j) =
      (∑ j ∈ obs with ctype j = k, wFull j) + ∑ j ∈ obsᶜ with ctype j = k, wFull j := by
    simp_rw [Finset.sum_filter, ← Finset.sum_add_sum_compl obs]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hk := (div_eq_div_iff hObs.ne' hUnobs.ne').mp (h k)
    rw [div_eq_div_iff hAll_pos.ne' hUnobs.ne', hpart k, hAll_eq]
    linarith
  · have hk := (div_eq_div_iff hAll_pos.ne' hUnobs.ne').mp (h k)
    rw [hpart k, hAll_eq] at hk
    rw [div_eq_div_iff hObs.ne' hUnobs.ne']
    linarith

/-- Imputed dummy baseline risk
`r_i^out = ∑_{j ∈ obs} (w_{ij} / ∑_{k ∈ obs} w_{ik}) r̄_{ctype(j)}`. -/
noncomputable def imputedDummyRisk {U τ : Type*} (obs : Finset U) (wObs : U → ℝ)
    (ctype : U → τ) (typeMedianRisk : τ → ℝ) : ℝ :=
  ∑ j ∈ obs, (wObs j / ∑ k ∈ obs, wObs k) * typeMedianRisk (ctype j)
lemma imputedDummyRisk_def {U τ : Type*} (obs : Finset U) (wObs : U → ℝ)
    (ctype : U → τ) (typeMedianRisk : τ → ℝ) : imputedDummyRisk obs wObs ctype typeMedianRisk =
      ∑ j ∈ obs, (wObs j / ∑ k ∈ obs, wObs k) * typeMedianRisk (ctype j) := by rfl

lemma imputedDummyRisk_nonneg {U τ : Type*} (obs : Finset U) (wObs : U → ℝ)
    (ctype : U → τ) (typeMedianRisk : τ → ℝ) (hw : ∀ j ∈ obs, 0 ≤ wObs j)
    (hPos : 0 < ∑ k ∈ obs, wObs k) (hr : ∀ k, 0 ≤ typeMedianRisk k) :
    0 ≤ imputedDummyRisk obs wObs ctype typeMedianRisk :=
  Finset.sum_nonneg fun j hj ↦ mul_nonneg (div_nonneg (hw j hj) hPos.le) (hr (ctype j))

lemma imputedDummyRisk_le_one {U τ : Type*} (obs : Finset U) (wObs : U → ℝ)
    (ctype : U → τ) (typeMedianRisk : τ → ℝ) (hw : ∀ j ∈ obs, 0 ≤ wObs j)
    (hPos : 0 < ∑ k ∈ obs, wObs k) (hr1 : ∀ k, typeMedianRisk k ≤ 1) :
    imputedDummyRisk obs wObs ctype typeMedianRisk ≤ 1 := by
  rw [imputedDummyRisk_def]
  calc ∑ j ∈ obs, (wObs j / ∑ k ∈ obs, wObs k) * typeMedianRisk (ctype j)
      ≤ ∑ j ∈ obs, (wObs j / ∑ k ∈ obs, wObs k) * 1 := Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (hr1 (ctype j)) (div_nonneg (hw j hj) hPos.le)
    _ = (∑ j ∈ obs, wObs j) / (∑ k ∈ obs, wObs k) := by simp [← Finset.sum_div]
    _ = 1 := div_self hPos.ne'

lemma imputedDummyRisk_mem_Icc {U τ : Type*} (obs : Finset U) (wObs : U → ℝ)
    (ctype : U → τ) (typeMedianRisk : τ → ℝ) (hw : ∀ j ∈ obs, 0 ≤ wObs j)
    (hPos : 0 < ∑ k ∈ obs, wObs k) (hr : ∀ k, typeMedianRisk k ∈ Set.Icc 0 1) :
    imputedDummyRisk obs wObs ctype typeMedianRisk ∈ Set.Icc 0 1 :=
  ⟨imputedDummyRisk_nonneg obs wObs ctype typeMedianRisk hw hPos fun k ↦ (hr k).1,
   imputedDummyRisk_le_one obs wObs ctype typeMedianRisk hw hPos fun k ↦ (hr k).2⟩

/-- Under `HasEqualUnobservedTypeShares` with positive observed and unobserved weight totals,
`imputedDummyRisk` equals the exact unobserved contract-weighted average segment median risk. -/
theorem imputedDummyRisk_eq_unobserved_weighted_avg
    {U τ : Type*} [Fintype U] [DecidableEq U] [DecidableEq τ]
    (obs : Finset U) (wFull : U → ℝ) (ctype : U → τ) (typeMedianRisk : τ → ℝ)
    (hEq : HasEqualUnobservedTypeShares obs wFull ctype)
    (hObs : 0 < ∑ j ∈ obs, wFull j) (hUnobs : 0 < ∑ j ∈ obsᶜ, wFull j) :
    imputedDummyRisk obs wFull ctype typeMedianRisk =
      (∑ j ∈ obsᶜ, wFull j * typeMedianRisk (ctype j)) / (∑ j ∈ obsᶜ, wFull j) := by
  have hRewrite : imputedDummyRisk obs wFull ctype typeMedianRisk =
      (∑ j ∈ obs, wFull j * typeMedianRisk (ctype j)) / (∑ j ∈ obs, wFull j) := by
    rw [imputedDummyRisk_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ div_mul_eq_mul_div (wFull j) _ _
  rw [hRewrite, div_eq_div_iff hObs.ne' hUnobs.ne']
  let segs : Finset τ := Finset.univ.image ctype
  have hfiber : ∀ s : Finset U, (∑ j ∈ s, wFull j * typeMedianRisk (ctype j)) =
      ∑ k ∈ segs, (∑ j ∈ s with ctype j = k, wFull j) * typeMedianRisk k := fun s ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun j _ ↦ Finset.mem_image_of_mem ctype (Finset.mem_univ j))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hfiber obs, hfiber obsᶜ, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := (div_eq_div_iff hObs.ne' hUnobs.ne').mp (hEq k)
  calc (∑ j ∈ obs with ctype j = k, wFull j) * typeMedianRisk k * ∑ j ∈ obsᶜ, wFull j
      = ((∑ j ∈ obs with ctype j = k, wFull j) * ∑ j ∈ obsᶜ, wFull j) * typeMedianRisk k := by ring
    _ = ((∑ j ∈ obsᶜ with ctype j = k, wFull j) * ∑ j ∈ obs, wFull j) * typeMedianRisk k := by
          rw [hk]
    _ = (∑ j ∈ obsᶜ with ctype j = k, wFull j) * typeMedianRisk k * ∑ j ∈ obs, wFull j := by ring

/-- Imputed dummy baseline risk `r_i^out` for obligee `i` in a `ContractorNetwork`. -/
noncomputable def ContractorNetwork.imputedDummyRisk {V τ : Type*} [Fintype V]
    (net : ContractorNetwork V) (i : V) (ctype : V → τ) (typeMedianRisk : τ → ℝ) : ℝ :=
  Papers.arxiv_2511_05691.imputedDummyRisk (net.inNeighborFinset i) (net.weight i)
    ctype typeMedianRisk
lemma ContractorNetwork.imputedDummyRisk_def {V τ : Type*} [Fintype V]
    (net : ContractorNetwork V) (i : V) (ctype : V → τ) (typeMedianRisk : τ → ℝ) :
    net.imputedDummyRisk i ctype typeMedianRisk =
      Papers.arxiv_2511_05691.imputedDummyRisk (net.inNeighborFinset i) (net.weight i)
        ctype typeMedianRisk := by rfl
lemma ContractorNetwork.imputedDummyRisk_mem_Icc {V τ : Type*} [Fintype V]
    (net : ContractorNetwork V) (i : V) (ctype : V → τ) (typeMedianRisk : τ → ℝ)
    (hPos : 0 < ∑ k ∈ net.inNeighborFinset i, net.weight i k)
    (hr : ∀ k, typeMedianRisk k ∈ Set.Icc 0 1) :
    net.imputedDummyRisk i ctype typeMedianRisk ∈ Set.Icc 0 1 :=
  Papers.arxiv_2511_05691.imputedDummyRisk_mem_Icc
    (net.inNeighborFinset i) (net.weight i) ctype typeMedianRisk
    (fun j _ ↦ net.weight_nonneg i j) hPos hr

end UnobservedEdges

end Papers.arxiv_2511_05691

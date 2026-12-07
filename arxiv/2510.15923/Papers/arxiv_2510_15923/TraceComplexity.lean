module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15923.AlgorithmTraces
public import Papers.arxiv_2510_15923.LargeStepsTraces
public import Papers.arxiv_2510_15923.ComplexityAndMinimality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Instrumented Execution Trace Complexity Bounds (Lemma 1.11, Propositions 2.5 and 2.8)

This module proves the Appendix A time-complexity bounds directly on the step counts `.steps` of
the instrumented `AlgTrace` algorithm implementations from `AlgorithmTraces.lean` and
`LargeStepsTraces.lean` (`abjAlgTrace`, `smallStepsAlgTrace`, `largeStepsBoundTrace`, and
`largeStepsAlgTrace`), complementing the arithmetic step-count models in
`ComplexityAndMinimality.lean`.

## Main results

* Lemma 1.11 / Appendix A (ABJ recursive trace): `abjAlgTrace_steps_le_nonneg`,
  `abjAlgTrace_steps_le`, `abjAlgTrace_steps_sup_isBigO_inf_mul_log_of_conjecture`,
  `abjAlgTrace_steps_sup_isBigO_inf_mul_log_k3`.
* Proposition 2.5 / Appendix A (Small Steps trace): `smallStepsAlgTrace_steps_le_add`,
  `smallStepsAlgTrace_steps_le_mul_cube_vecInfNorm`, `smallStepsAlgTrace_steps_sup_isBigO_id`.
* Proposition 2.8 / Section 2.4 / Appendix A (Large Steps trace):
  `largeStepsBoundTrace_steps_le_four_mul_computeOps`,
  `largeStepsBoundTrace_steps_sup_isBigO_log_sq_of_conjecture`,
  `largeStepsBoundTrace_steps_sup_isBigO_log_sq_k3`,
  `largeStepsAlgTrace_steps_le_four_mul`,
  `largeStepsAlgTrace_steps_sup_isBigO_id_of_conjecture`,
  `largeStepsAlgTrace_steps_sup_isBigO_id_k3`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_15923

/-! ### Section 1: ABJ Trace Complexity (`abjAlgTrace`, Lemma 1.11) -/

private theorem list_le_foldr_max' {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

private theorem foldr_max_le_of_forall' {L : List ℕ} {B : ℕ} (h : ∀ x ∈ L, x ≤ B) :
    L.foldr max 0 ≤ B := by
  induction L with
  | nil => simp
  | cons a L ih => exact max_le (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

private theorem srSummandCount_abjStep_le {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    (hv : v ≠ 0) : srSummandCount k hk (abjStep k v).1 ≤ abjMaxSummands k hk v := by
  set w := (abjStep k v).1
  by_cases hw : w = 0
  · rw [hw, srSummandCount_def, satisfyingRep_zero hk, Finsupp.support_zero, Finset.card_empty]
    exact Nat.zero_le _
  · have hw_mem : w ∈ abjPath k hk v := by
      rw [abjPath_ne_zero hk hv, List.mem_cons]; right
      rw [abjPath_ne_zero hk hw, List.mem_cons]; exact Or.inl rfl
    rw [abjMaxSummands_def]
    exact list_le_foldr_max' (List.mem_map.mpr ⟨w, hw_mem, rfl⟩)

private theorem abjMaxSummands_abjStep_le {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    (hv : v ≠ 0) : abjMaxSummands k hk (abjStep k v).1 ≤ abjMaxSummands k hk v := by
  rw [abjMaxSummands_def, abjMaxSummands_def]
  refine foldr_max_le_of_forall' fun y hy ↦ list_le_foldr_max' ?_
  rw [List.mem_map] at hy ⊢; obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, by rw [abjPath_ne_zero hk hv, List.mem_cons]; exact Or.inr hz, rfl⟩

theorem abjAlgTrace_steps_le_potential {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (abjAlgTrace k hk v).steps ≤ 8 * k * (abjMaxSummands k hk v + 1) * abjPotential v := by
  induction hp : abjPotential v generalizing v with
  | zero =>
    have hv0 : v = 0 := (abjPotential_eq_zero_iff v).mp hp
    subst hv0; rw [abjAlgTrace_steps_eq_zero_of_zero]; exact Nat.zero_le _
  | succ n ih =>
    have hv : v ≠ 0 := fun h0 ↦ by rw [h0, (abjPotential_eq_zero_iff 0).mpr rfl] at hp; omega
    have hdrop := (abjStep_invariants hk hv).1
    have hih := ih (abjStep k v).1 (by omega)
    have hmax1 := abjMaxSummands_abjStep_le hk hv
    have hmax2 := srSummandCount_abjStep_le hk hv
    rw [srSummandCount_def] at hmax2
    have h1 : (abjAlgTrace k hk (abjStep k v).1).steps ≤
        8 * k * (abjMaxSummands k hk v + 1) * n :=
      le_trans hih (Nat.mul_le_mul_right n (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmax1 1)))
    have h2 : 8 * k * ((satisfyingRep k hk (abjStep k v).1).support.card + 1) ≤
        8 * k * (abjMaxSummands k hk v + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hmax2 1)
    have hpos := abjAlgTrace_steps_pos_case hk hv
    nlinarith

/-- Nonnegative-orthant operation-count bound for the instrumented ABJ execution trace
`abjAlgTrace`: `≤ 8 * k * (L_max + 1) * ‖v‖₁`. -/
theorem abjAlgTrace_steps_le_nonneg {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    (hv : ∀ i, 0 ≤ v i) :
    ((abjAlgTrace k hk v).steps : ℝ) ≤
      8 * (k : ℝ) * ((abjMaxSummands k hk v : ℝ) + 1) * vecL1Norm v := by
  have hnat := abjAlgTrace_steps_le_potential hk v
  rw [abjPotential_of_nonneg hv] at hnat
  rw [vecL1Norm_eq_natCast]; exact_mod_cast hnat

/-- General-orthant operation-count bound for the instrumented ABJ execution trace `abjAlgTrace`:
`≤ 8 * k * (k - 1) * (L_max + 1) * ‖v‖₁`. -/
theorem abjAlgTrace_steps_le {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    ((abjAlgTrace k hk v).steps : ℝ) ≤
      8 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((abjMaxSummands k hk v : ℝ) + 1) * vecL1Norm v := by
  have hnat : (abjAlgTrace k hk v).steps ≤
      8 * k * (k - 1) * (abjMaxSummands k hk v + 1) * vecL1NormNat v := by
    have h1 := abjAlgTrace_steps_le_potential hk v
    have h2 := abjPotential_le_mul_vecL1NormNat hk v
    exact le_trans h1 (le_trans (Nat.mul_le_mul_left _ h2) (le_of_eq (by ring)))
  rw [vecL1Norm_eq_natCast]; exact_mod_cast hnat

/-- Fixed-`k` complexity of the instrumented ABJ execution trace `abjAlgTrace`: assuming
`LargeStepsLogBoundConjecture k`, worst-case `(abjAlgTrace k _ v).steps` over `{v ≠ 0 | ‖v‖_∞ ≤ x}`
is `O(x log x)`. -/
theorem abjAlgTrace_steps_sup_isBigO_inf_mul_log_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    IsBigOReal
      (fun x : ℝ ↦ sSup {((abjAlgTrace k (by omega) v).steps : ℝ) | v ∈
        {u : Fin (k - 1) → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}})
      (fun x : ℝ ↦ x * Real.log x) := by
  obtain ⟨A, hA, hmax_le⟩ := exists_abjMaxSummands_add_one_le_of_conjecture hk hconj
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 8 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2 * A
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  refine sSup_shell_isBigO (fun v ↦ (abjAlgTrace k (by omega) v).steps) vecInfNorm (· ≠ 0)
    (fun x ↦ x * Real.log x) (unit_vec_inf_witness (by omega)) (C := K)
    (by dsimp [K]; positivity) (by norm_num)
    (fun x hx ↦ mul_pos (by linarith) (lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) hx)))
    (fun x hx v _ hvx ↦ ?_)
  have hlogx_nn : 0 ≤ Real.log x := le_trans hlog2_pos.le (Real.log_le_log (by norm_num) hx)
  have hL1 : vecL1Norm v ≤ ((k - 1 : ℕ) : ℝ) * x :=
    le_trans (vecL1Norm_le_mul_vecInfNorm v) (mul_le_mul_of_nonneg_left hvx (Nat.cast_nonneg _))
  have hstep := abjAlgTrace_steps_le (by omega : 2 ≤ k) v
  have hprod : ((abjMaxSummands k (by omega) v : ℝ) + 1) * vecL1Norm v ≤
      (A * Real.log x) * (((k - 1 : ℕ) : ℝ) * x) :=
    mul_le_mul (hmax_le x hx v hvx) hL1 (vecL1Norm_nonneg v) (mul_nonneg hA.le hlogx_nn)
  have hmul := mul_le_mul_of_nonneg_left hprod
    (by positivity : (0 : ℝ) ≤ 8 * (k : ℝ) * ((k - 1 : ℕ) : ℝ))
  dsimp [K]; linarith

/-- Unconditional `O(‖v‖_∞ log ‖v‖_∞)` complexity bound for the instrumented ABJ execution trace
`abjAlgTrace` at `k = 3`. -/
theorem abjAlgTrace_steps_sup_isBigO_inf_mul_log_k3 :
    IsBigOReal
      (fun x : ℝ ↦ sSup {((abjAlgTrace 3 (by decide) v).steps : ℝ) | v ∈
        {u : Fin 2 → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}})
      (fun x : ℝ ↦ x * Real.log x) :=
  abjAlgTrace_steps_sup_isBigO_inf_mul_log_of_conjecture (by decide)
    largeStepsLogBoundConjecture_three

/-! ### Section 2: Small Steps Trace Complexity (`smallStepsAlgTrace`, Proposition 2.5) -/

theorem smallStepsAlgTrace_steps_le_add {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (smallStepsAlgTrace k hk v).steps ≤ smallStepsAlgSteps k hk v + 2 * k := by
  rw [smallStepsAlgTrace_steps_eq]
  obtain ⟨hb_val, hb_steps⟩ := smallStepsBoundTrace_spec k hk v
  have hg := vecGreedyTrace_steps_le hk v (smallStepsBoundTrace k hk v).val
  rw [hb_val] at hg ⊢
  rw [smallStepsAlgSteps_def, smallStepsBoundComputeOps_def, vecGreedyOps_def,
    vecGreedyProjectionOps_def]
  omega

/-- Uniform cubic-in-`k`, linear-in-`‖v‖_∞` time-complexity bound for the instrumented Small Steps
execution trace `smallStepsAlgTrace`: `(smallStepsAlgTrace k hk v).steps ≤ C * k³ * ‖v‖_∞`. -/
theorem smallStepsAlgTrace_steps_le_mul_cube_vecInfNorm :
    ∃ C > 0, ∀ (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ), v ≠ 0 →
      ((smallStepsAlgTrace k hk v).steps : ℝ) ≤ C * (k : ℝ) ^ 3 * vecInfNorm v := by
  obtain ⟨C, hC, hb⟩ := smallStepsAlgSteps_le_mul_cube_vecInfNorm
  refine ⟨C + 1, by positivity, fun k hk v hv ↦ ?_⟩
  have hle : ((smallStepsAlgTrace k hk v).steps : ℝ) ≤
      (smallStepsAlgSteps k hk v : ℝ) + 2 * (k : ℝ) := by
    exact_mod_cast smallStepsAlgTrace_steps_le_add hk v
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2_sq : (2 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk3 : 2 * (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have hinf : 1 ≤ vecInfNorm v := one_le_vecInfNorm_of_ne_zero hv
  have h1 := hb k hk v hv
  nlinarith

/-- Fixed-`k` Big-`O` time complexity of the instrumented Small Steps execution trace
`smallStepsAlgTrace` over `{v ≠ 0 | ‖v‖_∞ ≤ x}` is `O(x)`. -/
theorem smallStepsAlgTrace_steps_sup_isBigO_id {k : ℕ} (hk : 2 ≤ k) :
    IsBigOReal (fun x : ℝ ↦ sSup {((smallStepsAlgTrace k hk v).steps : ℝ) | v ∈
      {u : Fin (k - 1) → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}}) id := by
  obtain ⟨C, hC, hb⟩ := smallStepsAlgTrace_steps_le_mul_cube_vecInfNorm
  refine sSup_shell_isBigO (fun v ↦ (smallStepsAlgTrace k hk v).steps) vecInfNorm (· ≠ 0) id
    (unit_vec_inf_witness hk) (C := C * (k : ℝ) ^ 3) (by positivity) le_rfl
    (fun x hx ↦ by dsimp [id]; linarith) (fun x _ v hv hvx ↦ ?_)
  exact le_trans (hb k hk v hv) (mul_le_mul_of_nonneg_left hvx (by positivity))

/-! ### Section 3: Large Steps Trace Complexity (`largeStepsBoundTrace`, `largeStepsAlgTrace`,
Proposition 2.8) -/

private theorem range'_nodup (a len : ℕ) : (List.range' a len).Nodup := by
  have hp : ∀ s l, (List.range' s l).Pairwise (· < ·) := fun s l ↦ by
    induction l generalizing s with
    | zero => simp
    | succ l ih =>
      rw [List.range'_succ, List.pairwise_cons]
      exact ⟨fun b hb ↦ by obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hb; omega, ih (s + 1)⟩
  exact (hp a len).imp ne_of_lt

private theorem filter_range'_length_le_largeStepsTableSize {k : ℕ} (v : Fin (k - 1) → ℤ)
    (M : ℕ) (hbdd : BddAbove (largeStepsTableSet k v)) :
    ((List.range' 1 M).filter
      (fun (n : ℕ) ↦ decide (vecNormSq (kbonacciVec k (-(n : ℤ))) ≤ 4 * vecNormSq v))).length ≤
      largeStepsTableSize k v := by
  let L := (List.range' 1 M).filter
    (fun (n : ℕ) ↦ decide (vecNormSq (kbonacciVec k (-(n : ℤ))) ≤ 4 * vecNormSq v))
  have hnodup : L.Nodup := (range'_nodup 1 M).filter _
  have hsub : (L.toFinset : Set ℕ) ⊆ largeStepsTableSet k v := fun n hn ↦ by
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hn
    obtain ⟨j, _, hj⟩ := List.mem_range'.mp hn.1
    rw [largeStepsTableSet_def]
    refine ⟨by omega, ?_⟩
    have hcast : (vecNormSq (kbonacciVec k (-(n : ℤ))) : ℝ) ≤ 4 * (vecNormSq v : ℝ) := by
      exact_mod_cast decide_eq_true_eq.mp hn.2
    rw [← sq_vecEuclidNorm, ← sq_vecEuclidNorm] at hcast
    exact (sq_le_sq₀ (vecEuclidNorm_nonneg _)
      (mul_nonneg (by norm_num) (vecEuclidNorm_nonneg _))).mp (by linarith)
  have hfin : (largeStepsTableSet k v).Finite :=
    (Finset.finite_toSet (Finset.Icc 1 (largeStepsMaxTableIndex k v))).subset fun n hn ↦ by
      have hn' := hn
      rw [largeStepsTableSet_def] at hn'
      rw [largeStepsMaxTableIndex_def]
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hn'.1, le_csSup hbdd hn⟩)
  rw [← List.toFinset_card_of_nodup hnodup, largeStepsTableSize_def, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub hfin

private theorem le_largeStepsMaxTableIndex_of_bdd {k : ℕ} {v : Fin (k - 1) → ℤ}
    (hbdd : BddAbove (largeStepsTableSet k v)) :
    ∀ n : ℕ, 1 ≤ n → vecEuclidNorm (kbonacciVec k (-(n : ℤ))) ≤ 2 * vecEuclidNorm v →
      n ≤ largeStepsMaxTableIndex k v := fun n hn1 hnorm ↦ by
  rw [largeStepsMaxTableIndex_def]
  apply le_csSup hbdd
  rw [largeStepsTableSet_def]
  exact ⟨hn1, hnorm⟩

private theorem one_le_largeStepsIterCount {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    (hv : v ≠ 0) : 1 ≤ (largeStepsDecomp k hk v).length := by
  have hne : largeStepsDecomp k hk v ≠ [] := fun hemp ↦
    hv (by rw [← sum_largeStepsDecomp hk v, hemp]; simp)
  exact Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hne).ne'

private theorem bddAbove_largeStepsTableSet_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) {v : Fin (k - 1) → ℤ} (hv : v ≠ 0) :
    BddAbove (largeStepsTableSet k v) := by
  obtain ⟨c, _, d, _, hmem⟩ := exists_largeStepsTableSet_mem_le_log_of_conjecture hk hconj
  exact ⟨Nat.floor (c * Real.log (vecInfNorm v) + d), fun n hn ↦ Nat.le_floor (hmem v hv n hn)⟩

theorem largeStepsBoundTrace_val_of_bdd {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ)
    (hbdd : BddAbove (largeStepsTableSet k v)) :
    (largeStepsBoundTrace k hk v (largeStepsMaxTableIndex k v)).val = largeStepsBound k hk v :=
  (largeStepsBoundTrace_spec hk v _ (le_largeStepsMaxTableIndex_of_bdd hbdd)).1

theorem largeStepsBoundTrace_steps_le_four_mul_computeOps {k : ℕ} (hk : 2 ≤ k)
    {v : Fin (k - 1) → ℤ} (hv : v ≠ 0) (hbdd : BddAbove (largeStepsTableSet k v)) :
    (largeStepsBoundTrace k hk v (largeStepsMaxTableIndex k v)).steps ≤
      4 * largeStepsBoundComputeOps k hk v := by
  have hspec := largeStepsBoundTrace_spec hk v (largeStepsMaxTableIndex k v)
    (le_largeStepsMaxTableIndex_of_bdd hbdd)
  have hflt := filter_range'_length_le_largeStepsTableSize v (largeStepsMaxTableIndex k v) hbdd
  have hiter := one_le_largeStepsIterCount hk hv
  rw [largeStepsBoundComputeOps_def, largeStepsIterCount_def]
  set M := largeStepsMaxTableIndex k v; set L := (largeStepsDecomp k hk v).length
  set sz := largeStepsTableSize k v
  have h1 : L * (k * ((List.range' 1 M).filter (fun (n : ℕ) ↦
      decide (vecNormSq (kbonacciVec k (-(n : ℤ))) ≤ 4 * vecNormSq v))).length + 3 * k + 3) ≤
      L * (k * sz + 3 * k + 3) :=
    Nat.mul_le_mul_left L (by gcongr)
  have htail : 3 * k + 1 ≤ L * (3 * k + 1) := Nat.le_mul_of_pos_left _ hiter
  have h2 : k * sz + 3 * k + 3 + (3 * k + 1) ≤ 4 * (k * sz + 2 * k) := by omega
  calc (largeStepsBoundTrace k hk v M).steps
      ≤ 2 * (k * M) + L * (k * ((List.range' 1 M).filter (fun (n : ℕ) ↦
          decide (vecNormSq (kbonacciVec k (-(n : ℤ))) ≤ 4 * vecNormSq v))).length +
          3 * k + 3) + (3 * k + 1) := by linarith [hspec.2]
    _ ≤ 4 * (k * M) + L * (k * sz + 3 * k + 3) + L * (3 * k + 1) :=
        add_le_add (add_le_add (Nat.mul_le_mul_right (k * M) (by decide)) h1) htail
    _ = 4 * (k * M) + L * (k * sz + 3 * k + 3 + (3 * k + 1)) := by ring
    _ ≤ 4 * (k * M) + L * (4 * (k * sz + 2 * k)) :=
        add_le_add (le_refl _) (Nat.mul_le_mul_left L h2)
    _ = 4 * (k * M + L * (k * sz + 2 * k)) := by ring

/-- Assuming `LargeStepsLogBoundConjecture k`, worst-case step count of the instrumented
`largeStepsBoundTrace` over `{v ≠ 0 | ‖v‖_∞ ≤ x}` is `O((log x)²)`. -/
theorem largeStepsBoundTrace_steps_sup_isBigO_log_sq_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    IsBigOReal
      (fun x : ℝ ↦ sSup {((largeStepsBoundTrace k (by omega) v
        (largeStepsMaxTableIndex k v)).steps : ℝ) | v ∈
          {u : Fin (k - 1) → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}})
      (fun x : ℝ ↦ (Real.log x) ^ 2) := by
  obtain ⟨C, hC, h2⟩ := exists_largeStepsBoundComputeOps_le_log_sq_of_conjecture hk hconj
  obtain ⟨M₀, hM₀, hsmall⟩ := exists_largeStepsBoundComputeOps_small_bound hk hconj
  refine sSup_shell_log_sq_isBigO hk _ (by positivity : 0 < 4 * C) (by positivity : 0 < 4 * M₀)
    (fun v hv2 ↦ ?_) (fun v hv hv2 ↦ ?_)
  · have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv2; linarith
    have h4 : ((largeStepsBoundTrace k (by omega) v
        (largeStepsMaxTableIndex k v)).steps : ℝ) ≤
        4 * (largeStepsBoundComputeOps k (by omega) v : ℝ) := by
      exact_mod_cast largeStepsBoundTrace_steps_le_four_mul_computeOps (by omega) hv
        (bddAbove_largeStepsTableSet_of_conjecture hk hconj hv)
    nlinarith [h2 v hv2]
  · have h4 : ((largeStepsBoundTrace k (by omega) v
        (largeStepsMaxTableIndex k v)).steps : ℝ) ≤
        4 * (largeStepsBoundComputeOps k (by omega) v : ℝ) := by
      exact_mod_cast largeStepsBoundTrace_steps_le_four_mul_computeOps (by omega) hv
        (bddAbove_largeStepsTableSet_of_conjecture hk hconj hv)
    linarith [hsmall v hv hv2]

/-- Unconditional `O((log ‖v‖_∞)²)` bound on the instrumented `largeStepsBoundTrace` at `k = 3`. -/
theorem largeStepsBoundTrace_steps_sup_isBigO_log_sq_k3 :
    IsBigOReal
      (fun x : ℝ ↦ sSup {((largeStepsBoundTrace 3 (by decide) v
        (largeStepsMaxTableIndex 3 v)).steps : ℝ) | v ∈
          {u : Fin 2 → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}})
      (fun x : ℝ ↦ (Real.log x) ^ 2) :=
  largeStepsBoundTrace_steps_sup_isBigO_log_sq_of_conjecture (by decide)
    largeStepsLogBoundConjecture_three

theorem largeStepsAlgTrace_val_of_bdd {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} (hv : v ≠ 0)
    (hbdd : BddAbove (largeStepsTableSet k v)) :
    (largeStepsAlgTrace k hk v (largeStepsMaxTableIndex k v)).val = satisfyingRep k hk v :=
  largeStepsAlgTrace_val hk hv _ (le_largeStepsMaxTableIndex_of_bdd hbdd)

theorem largeStepsAlgTrace_steps_le_four_mul {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    (hv : v ≠ 0) (hbdd : BddAbove (largeStepsTableSet k v)) :
    (largeStepsAlgTrace k hk v (largeStepsMaxTableIndex k v)).steps ≤
      4 * largeStepsAlgSteps k hk v := by
  rw [largeStepsAlgTrace_steps_eq]
  have hb := largeStepsBoundTrace_spec hk v (largeStepsMaxTableIndex k v)
    (le_largeStepsMaxTableIndex_of_bdd hbdd)
  have hg := vecGreedyTrace_steps_le hk v
    (largeStepsBoundTrace k hk v (largeStepsMaxTableIndex k v)).val
  rw [hb.1] at hg ⊢
  have hb4 := largeStepsBoundTrace_steps_le_four_mul_computeOps hk hv hbdd
  rw [largeStepsAlgSteps_def, vecGreedyOps_def, vecGreedyProjectionOps_def]
  omega

/-- Conditional Big-`O` time complexity for the instrumented Large Steps execution trace
`largeStepsAlgTrace`: assuming `LargeStepsLogBoundConjecture k`, worst-case step count over
`{v ≠ 0 | ‖v‖_∞ ≤ x}` is `O(x)`. -/
theorem largeStepsAlgTrace_steps_sup_isBigO_id_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    IsBigOReal
      (fun x : ℝ ↦ sSup {((largeStepsAlgTrace k (by omega) v
        (largeStepsMaxTableIndex k v)).steps : ℝ) | v ∈
          {u : Fin (k - 1) → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}})
      id := by
  obtain ⟨C, hC, hb⟩ := exists_largeStepsAlgSteps_le_vecInfNorm_of_conjecture hk hconj
  refine sSup_shell_isBigO
    (fun v ↦ (largeStepsAlgTrace k (by omega) v (largeStepsMaxTableIndex k v)).steps)
    vecInfNorm (· ≠ 0) id (unit_vec_inf_witness (by omega)) (C := 4 * C) (by positivity) le_rfl
    (fun x hx ↦ by dsimp [id]; linarith) fun x _ v hv hvx ↦ ?_
  have h4 : ((largeStepsAlgTrace k (by omega) v (largeStepsMaxTableIndex k v)).steps : ℝ) ≤
      4 * (largeStepsAlgSteps k (by omega) v : ℝ) := by
    exact_mod_cast largeStepsAlgTrace_steps_le_four_mul (by omega) hv
      (bddAbove_largeStepsTableSet_of_conjecture hk hconj hv)
  exact le_trans h4 (by dsimp [id]; linarith [hb v hv, mul_le_mul_of_nonneg_left hvx hC.le])

/-- Unconditional Big-`O` linear time complexity for the instrumented Large Steps execution trace
`largeStepsAlgTrace` at `k = 3`. -/
theorem largeStepsAlgTrace_steps_sup_isBigO_id_k3 :
    IsBigOReal
      (fun x : ℝ ↦ sSup {((largeStepsAlgTrace 3 (by decide) v
        (largeStepsMaxTableIndex 3 v)).steps : ℝ) | v ∈
          {u : Fin 2 → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}})
      id :=
  largeStepsAlgTrace_steps_sup_isBigO_id_of_conjecture (by decide)
    largeStepsLogBoundConjecture_three

end Papers.arxiv_2510_15923

end

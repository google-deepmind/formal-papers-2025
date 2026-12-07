module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.HutchinsonSketching

import all Papers.arxiv_2507_19290.QueryModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Iterative One-Sided Candidate Refinement

Formalization of the second half of Section 3.1 of
`arXiv:2507.19290v2` (L341–380):

- `oneSidedRefinementRounds`, `oneSidedRefinementRoundCols`, `oneSidedRefinementQueries`,
  `oneSidedRefinementMeasure`: `T` rounds of `ℓ` Rademacher right matvec queries, clamping
  `|F| = 1` to `(T = 0, ℓ = 0)` and `2 ≤ |F| < 16` to a 1-round fallback (`T = 1`).
- `refinementCandidates`, `mem_refinementCandidates_iff`: surviving candidate set `C_i` after `i`
  rounds of iterative pruning.
- `oneSidedRefinementAlg`, `isOneSided_oneSidedRefinementAlg`,
  `isMeasurable_oneSidedRefinementAlg`, `oneSidedRefinementQueries_le`: explicit one-sided
  `AdaptiveMatvecAlg` issuing `O(log |F| * log (1 / δ) / ε ^ 2)` queries.
- `claim_one_sided_cutting_method`, `exists_one_sided_cutting_method_alg`
  (`\label{claim:one_sided_cutting_method}`, L374): outputs `B̃ ∈ F` with
  `‖A - B̃‖_F ≤ (1 + ε) * M` (and factor `(1 + ε) * (M / optFrob A F)` when `0 < optFrob A F`)
  with probability `> 1 - δ` for every `M ≥ optFrob A F`.

## Formalization Notes

- `\label{alg:one_side_refinement}` (L352) writes `T = log |F| / log log |F|` and
  `ℓ = (c / ε ^ 2) * log (log |F| / δ)`, which requires clamping for `|F| < 16` (`T = 0` for
  `|F| = 1`, `T = 1` fallback for `2 ≤ |F| < 16`) and `log (2 / δ)` guarding as `δ → 1⁻`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2507_19290

section OneSidedRefinement

private def finPickFirstAux {β : Type*} :
    ∀ (k : ℕ), 0 < k → (Fin k → Bool) → (Fin k → β) → β
  | 0, hk, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, _, vals => vals 0
  | k + 2, _, keep, vals =>
    if keep 0 then vals 0
    else finPickFirstAux (k + 1) (Nat.succ_pos k) (fun i ↦ keep i.succ) (fun i ↦ vals i.succ)

private lemma finPickFirstAux_spec {β : Type*} :
    ∀ (k : ℕ) (hk : 0 < k) (keep : Fin k → Bool) (vals : Fin k → β),
      ∃ idx : Fin k, finPickFirstAux k hk keep vals = vals idx ∧
        ((∃ j : Fin k, keep j = true) → keep idx = true)
  | 0, hk, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, keep, vals =>
    ⟨0, by rfl, fun ⟨j, hj⟩ ↦ by simpa [Fin.eq_zero j] using hj⟩
  | k + 2, _, keep, vals => by
    dsimp only [finPickFirstAux]
    split_ifs with h0
    · exact ⟨0, rfl, fun _ ↦ h0⟩
    · obtain ⟨idx, hval, hkeep⟩ := finPickFirstAux_spec (k + 1) (Nat.succ_pos k)
        (fun i ↦ keep i.succ) (fun i ↦ vals i.succ)
      exact ⟨idx.succ, hval, fun ⟨j, hj⟩ ↦
        Fin.cases (fun hj0 ↦ absurd hj0 h0) (fun j' hj' ↦ hkeep ⟨j', hj'⟩) j hj⟩

private lemma measurable_finPickFirstAux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ (k : ℕ) (hk : 0 < k) (keep : Fin k → α → Bool) (vals : Fin k → β),
      (∀ i, Measurable (keep i)) →
      Measurable fun a ↦ finPickFirstAux k hk (fun i ↦ keep i a) vals
  | 0, hk, _, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, _, _, _ => measurable_const
  | k + 2, _, keep, vals, hkeep => by
    dsimp only [finPickFirstAux]
    exact Measurable.ite ((hkeep 0) (measurableSet_singleton true)) measurable_const
      (measurable_finPickFirstAux (k + 1) (Nat.succ_pos k)
        (fun i ↦ keep i.succ) (fun i ↦ vals i.succ) (fun i ↦ hkeep i.succ))

/-- Number of refinement rounds `T` in `oneSidedRefinementAlg`, clamping `|F| ≤ 1` to `0` and
`2 ≤ |F| < 16` to `1`. -/
def oneSidedRefinementRounds {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) : ℕ :=
  if F.card ≤ 1 then 0
  else if F.card < 16 then 1
  else Nat.ceil (Real.log (F.card : ℝ) / Real.log (Real.log (F.card : ℝ)))

/-- Definitional unfolding of `oneSidedRefinementRounds`. -/
lemma oneSidedRefinementRounds_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) :
    oneSidedRefinementRounds F =
      if F.card ≤ 1 then 0
      else if F.card < 16 then 1
      else Nat.ceil (Real.log (F.card : ℝ) / Real.log (Real.log (F.card : ℝ))) := by rfl

/-- Number of one-sided matvec queries `ℓ` per round in `oneSidedRefinementAlg`. -/
def oneSidedRefinementRoundCols {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    ℕ :=
  if F.card ≤ 1 then 0
  else if F.card < 16 then Nat.ceil (41 * Real.log (4 * (F.card : ℝ) / δ) / (ε / 6) ^ 2)
  else Nat.ceil (41 * Real.log (8 * Real.log (F.card : ℝ) / δ) / (ε / 6) ^ 2)

/-- Definitional unfolding of `oneSidedRefinementRoundCols`. -/
lemma oneSidedRefinementRoundCols_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (ε δ : ℝ) :
    oneSidedRefinementRoundCols F ε δ =
      if F.card ≤ 1 then 0
      else if F.card < 16 then Nat.ceil (41 * Real.log (4 * (F.card : ℝ) / δ) / (ε / 6) ^ 2)
      else Nat.ceil (41 * Real.log (8 * Real.log (F.card : ℝ) / δ) / (ε / 6) ^ 2) := by rfl

/-- Total one-sided matvec queries `T * ℓ` issued by `oneSidedRefinementAlg`. -/
def oneSidedRefinementQueries {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) : ℕ :=
  oneSidedRefinementRounds F * oneSidedRefinementRoundCols F ε δ

/-- Definitional unfolding of `oneSidedRefinementQueries`. -/
lemma oneSidedRefinementQueries_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    oneSidedRefinementQueries F ε δ =
      oneSidedRefinementRounds F * oneSidedRefinementRoundCols F ε δ := by rfl

/-- Product probability measure over `T` independent Rademacher sketches of `ℓ` columns. -/
def oneSidedRefinementMeasure {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    Measure (Fin (oneSidedRefinementRounds F) →
      Fin (oneSidedRefinementRoundCols F ε δ) × Fin n → ℝ) :=
  Measure.pi fun _ : Fin (oneSidedRefinementRounds F) ↦
    rademacherSketchMeasure n (oneSidedRefinementRoundCols F ε δ)

/-- Definitional unfolding of `oneSidedRefinementMeasure`. -/
lemma oneSidedRefinementMeasure_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    oneSidedRefinementMeasure F ε δ =
      Measure.pi fun _ : Fin (oneSidedRefinementRounds F) ↦
        rademacherSketchMeasure n (oneSidedRefinementRoundCols F ε δ) := by rfl

instance instIsProbabilityMeasure_oneSidedRefinementMeasure {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    IsProbabilityMeasure (oneSidedRefinementMeasure F ε δ) := by
  rw [oneSidedRefinementMeasure_def]; infer_instance

/-- Candidate set `C_i` after `i` rounds of iterative refinement. -/
def refinementCandidates {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) {T ℓ : ℕ}
    (Z : Fin T → Matrix (Fin n) (Fin ℓ) ℝ) (S : Fin T → Matrix (Fin n) (Fin ℓ) ℝ) (ε M : ℝ) :
    (i : ℕ) → i ≤ T → Finset (Matrix (Fin n) (Fin n) ℝ)
  | 0, _ => F
  | i + 1, hi =>
    let prev := refinementCandidates F Z S ε M i (Nat.le_of_succ_le hi)
    let t : Fin T := ⟨i, hi⟩
    prev.filter fun B ↦
      by classical exact (open scoped Matrix.Norms.Frobenius in ‖Z t - B * S t‖) ≤ (1 + ε / 2) * M

/-- Exact characterization of membership in `refinementCandidates F Z S ε M i hi`. -/
theorem mem_refinementCandidates_iff {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) {T ℓ : ℕ}
    (Z : Fin T → Matrix (Fin n) (Fin ℓ) ℝ) (S : Fin T → Matrix (Fin n) (Fin ℓ) ℝ)
    (ε M : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (i : ℕ) (hi : i ≤ T),
      B ∈ refinementCandidates F Z S ε M i hi ↔
        B ∈ F ∧ ∀ (t : Fin T), t.1 < i →
          (open scoped Matrix.Norms.Frobenius in ‖Z t - B * S t‖) ≤ (1 + ε / 2) * M
  | 0, _ => by simp [refinementCandidates]
  | i + 1, hi => by
    have ih := mem_refinementCandidates_iff F Z S ε M B i (Nat.le_of_succ_le hi)
    simp only [refinementCandidates, Finset.mem_filter, ih, and_assoc]
    constructor
    · rintro ⟨hB, hprev, hcur⟩
      refine ⟨hB, fun t ht ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
      · exact hprev t hlt
      · have hteq : t = ⟨i, hi⟩ := Fin.ext heq; simpa [hteq] using hcur
    · rintro ⟨hB, hall⟩
      exact ⟨hB, fun t ht ↦ hall t (Nat.lt_succ_of_lt ht), hall ⟨i, hi⟩ (Nat.lt_succ_self i)⟩

/-- Iterative one-sided candidate refinement (`\label{alg:one_side_refinement}`, L345). -/
def oneSidedRefinementAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ M : ℝ) :
    AdaptiveMatvecAlg n (oneSidedRefinementQueries F ε δ)
      (Fin (oneSidedRefinementRounds F) → Fin (oneSidedRefinementRoundCols F ε δ) × Fin n → ℝ)
      (Matrix (Fin n) (Fin n) ℝ) where
  step k ω _ :=
    let ℓ := oneSidedRefinementRoundCols F ε δ
    let tq := finProdFinEquiv.symm (Fin.cast (oneSidedRefinementQueries_def F ε δ) k)
    (false, fun i ↦ ω tq.1 (tq.2, i) / √(ℓ : ℝ))
  output ω answers :=
    let T := oneSidedRefinementRounds F
    let ℓ := oneSidedRefinementRoundCols F ε δ
    let e := finsetIdx F
    let keep (idx : Fin F.card) : Bool := by
      classical
      exact decide (∀ t : Fin T,
        (open scoped Matrix.Norms.Frobenius in
          ‖matFromCols (fun q : Fin ℓ ↦
              answers (Fin.cast (oneSidedRefinementQueries_def F ε δ).symm
                (finProdFinEquiv (t, q)))) -
            (e idx : Matrix (Fin n) (Fin n) ℝ) *
              scaledRademacherSketch n ℓ (fun q i ↦ ω t (q, i))‖) ≤ (1 + ε / 2) * M)
    finPickFirstAux F.card hF.card_pos keep fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ)

/-- `oneSidedRefinementAlg` issues only right matvecs (`IsOneSided`). -/
theorem isOneSided_oneSidedRefinementAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ) : (oneSidedRefinementAlg F hF ε δ M).IsOneSided := by
  intro _ _ _; rfl

private lemma measurable_roundResidual {n T ℓ m : ℕ} (hm : m = T * ℓ)
    (B : Matrix (Fin n) (Fin n) ℝ) (t : Fin T) :
    Measurable fun p : (Fin T → Fin ℓ × Fin n → ℝ) × (Fin m → Fin n → ℝ) ↦
      open scoped Matrix.Norms.Frobenius in
      ‖matFromCols (fun q : Fin ℓ ↦ p.2 (Fin.cast hm.symm (finProdFinEquiv (t, q)))) -
        B * scaledRademacherSketch n ℓ (fun q i ↦ p.1 t (q, i))‖ := by
  refine measurable_frobeniusNorm _ fun i q ↦ ?_
  simp only [Matrix.sub_apply, matFromCols_apply, Matrix.mul_apply, scaledRademacherSketch_apply]
  fun_prop

/-- `oneSidedRefinementAlg` is jointly measurable. -/
theorem isMeasurable_oneSidedRefinementAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ) : (oneSidedRefinementAlg F hF ε δ M).IsMeasurable := by
  classical
  let T := oneSidedRefinementRounds F
  let ℓ := oneSidedRefinementRoundCols F ε δ
  let m := oneSidedRefinementQueries F ε δ
  have hm : m = T * ℓ := oneSidedRefinementQueries_def F ε δ
  let e := finsetIdx F
  refine ⟨fun k ↦ Measurable.prodMk measurable_const (measurable_pi_iff.mpr fun i ↦ by fun_prop),
    ?_⟩
  refine measurable_finPickFirstAux F.card hF.card_pos _ _ fun idx ↦ ?_
  let cond (p : (Fin T → Fin ℓ × Fin n → ℝ) × (Fin m → Fin n → ℝ)) : Prop :=
    ∀ t : Fin T, (open scoped Matrix.Norms.Frobenius in
      ‖matFromCols (fun q : Fin ℓ ↦ p.2 (Fin.cast hm.symm (finProdFinEquiv (t, q)))) -
        (e idx : Matrix (Fin n) (Fin n) ℝ) *
          scaledRademacherSketch n ℓ (fun q i ↦ p.1 t (q, i))‖) ≤ (1 + ε / 2) * M
  have hset : MeasurableSet {p | cond p} := by
    simp_rw [cond, Set.ofPred_forall]
    exact MeasurableSet.iInter fun t ↦
      measurableSet_le (measurable_roundResidual hm (e idx).1 t) measurable_const
  have hite : (fun p ↦ decide (cond p)) = fun p ↦ if cond p then true else false :=
    funext fun p ↦ by by_cases hp : cond p <;> simp [hp]
  change Measurable fun p ↦ decide (cond p)
  rw [hite]; exact Measurable.ite hset measurable_const measurable_const

/-- Every execution of `oneSidedRefinementAlg` returns an element of `F`. -/
theorem oneSidedRefinementAlg_run_mem {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ)
    (ω : Fin (oneSidedRefinementRounds F) → Fin (oneSidedRefinementRoundCols F ε δ) × Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (oneSidedRefinementAlg F hF ε δ M).run ω A ∈ F := by
  rw [AdaptiveMatvecAlg.run_def]
  let e := finsetIdx F
  obtain ⟨idx, hEq, _⟩ := finPickFirstAux_spec F.card hF.card_pos _
    (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))
  change finPickFirstAux F.card hF.card_pos _ (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ)) ∈ F
  rw [hEq]; exact (e idx).2

private lemma ceil_hutchCols_le {x ε : ℝ} (hx : 1 < x) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Nat.ceil (41 * x / (ε / 6) ^ 2) : ℝ) ≤ 2952 * x / ε ^ 2 := by
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
  have h1_le : (1 : ℝ) ≤ 1476 * x / ε ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hε0)]; linarith
  calc (Nat.ceil (41 * x / (ε / 6) ^ 2) : ℝ)
      ≤ 41 * x / (ε / 6) ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ = 1476 * x / ε ^ 2 + 1 := by ring
    _ ≤ 1476 * x / ε ^ 2 + 1476 * x / ε ^ 2 := by linarith
    _ = 2952 * x / ε ^ 2 := by ring

private lemma refinement_L_props {k : ℕ} (hk : 16 ≤ k) :
    Real.exp 1 < Real.log (k : ℝ) ∧ 0 < Real.log (k : ℝ) ∧
      1 < Real.log (Real.log (k : ℝ)) ∧ Real.log (Real.log (k : ℝ)) < Real.log (k : ℝ) ∧
      1 < Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by
  have hk_le : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hexp16 : Real.exp 1 < Real.log 16 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  have hL_gt_exp : Real.exp 1 < Real.log (k : ℝ) :=
    hexp16.trans_le (Real.log_le_log (by norm_num) hk_le)
  have hL_pos : 0 < Real.log (k : ℝ) := (Real.exp_pos 1).trans hL_gt_exp
  have hlogL_gt1 : 1 < Real.log (Real.log (k : ℝ)) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hL_gt_exp
  have hlogL_lt_L : Real.log (Real.log (k : ℝ)) < Real.log (k : ℝ) :=
    (Real.log_le_sub_one_of_pos hL_pos).trans_lt (by linarith)
  exact ⟨hL_gt_exp, hL_pos, hlogL_gt1, hlogL_lt_L,
    (one_lt_div (zero_lt_one.trans hlogL_gt1)).mpr hlogL_lt_L⟩

/-- Explicit `O(log |F| * log (1 / δ) / ε ^ 2)` query-complexity bound for
`oneSidedRefinementAlg` across all regimes (`|F| = 1`, `2 ≤ |F| < 16`, and `16 ≤ |F|`). -/
theorem oneSidedRefinementQueries_le {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (oneSidedRefinementQueries F ε δ : ℝ) ≤
        35424 * Real.log (F.card : ℝ) * Real.log (2 / δ) / ε ^ 2 ∧
      (δ ≤ 1 / 2 → (oneSidedRefinementQueries F ε δ : ℝ) ≤
        41328 * Real.log (F.card : ℝ) * Real.log (1 / δ) / ε ^ 2) := by
  rw [oneSidedRefinementQueries_def, oneSidedRefinementRounds_def, oneSidedRefinementRoundCols_def]
  have hlog2_d9 := Real.log_two_gt_d9
  have hlog2_δ : Real.log 2 < Real.log (2 / δ) :=
    Real.log_lt_log two_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hlog2δ_pos : 0 < Real.log (2 / δ) := (Real.log_pos one_lt_two).trans hlog2_δ
  by_cases hF1 : F.card ≤ 1
  · have hFc : F.card = 1 := Nat.le_antisymm hF1 hF.card_pos; simp [hFc]
  · have hF2r : (2 : ℝ) ≤ F.card := by exact_mod_cast (by omega : 2 ≤ F.card)
    have h1_logF : 1 ≤ 2 * Real.log (F.card : ℝ) := by linarith [Real.log_le_log two_pos hF2r]
    by_cases hF16 : F.card < 16
    · simp only [hF1, ↓reduceIte, hF16, one_mul]
      have harg_gt : Real.exp 1 < 4 * (F.card : ℝ) / δ := by
        have hdiv : (8 : ℝ) < 4 * (F.card : ℝ) / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
        linarith [Real.exp_one_lt_three]
      have hceil_le := ceil_hutchCols_le
        (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) harg_gt) hε0 hε1
      have hF15 : (F.card : ℝ) ≤ 16 := by exact_mod_cast hF16.le
      have hlog_le : Real.log (4 * (F.card : ℝ) / δ) ≤ 6 * Real.log (2 / δ) := by
        have hbd : 4 * (F.card : ℝ) / δ ≤ 2 ^ (5 : ℕ) * (2 / δ) := by
          rw [show (2 : ℝ) ^ (5 : ℕ) * (2 / δ) = 4 * 16 / δ by ring]
          gcongr
        calc Real.log (4 * (F.card : ℝ) / δ)
            ≤ Real.log (2 ^ (5 : ℕ) * (2 / δ)) := Real.log_le_log (by positivity) hbd
          _ = 5 * Real.log 2 + Real.log (2 / δ) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
          _ ≤ 6 * Real.log (2 / δ) := by linarith
      refine ⟨?_, fun hδh ↦ ?_⟩
      · calc (Nat.ceil (41 * Real.log (4 * (F.card : ℝ) / δ) / (ε / 6) ^ 2) : ℝ)
            ≤ 2952 * (6 * Real.log (2 / δ)) / ε ^ 2 :=
              hceil_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le
                (by norm_num)) (sq_nonneg _))
          _ ≤ 17712 * Real.log (2 / δ) / ε ^ 2 * (2 * Real.log (F.card : ℝ)) := by
              rw [show (2952 : ℝ) * (6 * Real.log (2 / δ)) / ε ^ 2 =
                17712 * Real.log (2 / δ) / ε ^ 2 * 1 by ring]
              exact mul_le_mul_of_nonneg_left h1_logF (by positivity)
          _ = 35424 * Real.log (F.card : ℝ) * Real.log (2 / δ) / ε ^ 2 := by ring
      · have hlog_inv : Real.log 2 ≤ Real.log (1 / δ) :=
          Real.log_le_log two_pos ((le_div_iff₀ hδ0).mpr (by linarith))
        have hlog1_nn : 0 ≤ Real.log (1 / δ) := (Real.log_pos one_lt_two).le.trans hlog_inv
        have hlog_le2 : Real.log (4 * (F.card : ℝ) / δ) ≤ 7 * Real.log (1 / δ) := by
          have hbd : 4 * (F.card : ℝ) / δ ≤ 2 ^ (6 : ℕ) * (1 / δ) := by
            rw [show (2 : ℝ) ^ (6 : ℕ) * (1 / δ) = 4 * 16 / δ by ring]
            gcongr
          calc Real.log (4 * (F.card : ℝ) / δ)
              ≤ Real.log (2 ^ (6 : ℕ) * (1 / δ)) := Real.log_le_log (by positivity) hbd
            _ = 6 * Real.log 2 + Real.log (1 / δ) := by
                rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
            _ ≤ 7 * Real.log (1 / δ) := by linarith
        calc (Nat.ceil (41 * Real.log (4 * (F.card : ℝ) / δ) / (ε / 6) ^ 2) : ℝ)
            ≤ 2952 * (7 * Real.log (1 / δ)) / ε ^ 2 :=
              hceil_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le2
                (by norm_num)) (sq_nonneg _))
          _ ≤ 20664 * Real.log (1 / δ) / ε ^ 2 * (2 * Real.log (F.card : ℝ)) := by
              rw [show (2952 : ℝ) * (7 * Real.log (1 / δ)) / ε ^ 2 =
                20664 * Real.log (1 / δ) / ε ^ 2 * 1 by ring]
              exact mul_le_mul_of_nonneg_left h1_logF (by positivity)
          _ = 41328 * Real.log (F.card : ℝ) * Real.log (1 / δ) / ε ^ 2 := by ring
    · simp only [hF1, ↓reduceIte, hF16, Nat.cast_mul]
      let L := Real.log (F.card : ℝ)
      obtain ⟨hL_gt_exp, hL_pos, hlogL_gt1, hlogL_lt_L, _⟩ :=
        refinement_L_props (Nat.le_of_not_lt hF16)
      have hL0 : L ≠ 0 := hL_pos.ne'
      have hT_le : (Nat.ceil (L / Real.log L) : ℝ) ≤ 2 * (L / Real.log L) := by
        have hratio : 1 < L / Real.log L :=
          (one_lt_div (zero_lt_one.trans hlogL_gt1)).mpr hlogL_lt_L
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ L / Real.log L)]
      have harg_gt : Real.exp 1 < 8 * L / δ := by
        have hL2 : 2 < L := lt_trans Real.exp_one_gt_two hL_gt_exp
        have hdiv : 8 * L < 8 * L / δ := (lt_div_iff₀ hδ0).mpr (by nlinarith)
        linarith [Real.exp_one_lt_three]
      have hℓ_le := ceil_hutchCols_le
        (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) harg_gt) hε0 hε1
      have hll : Real.log L ≠ 0 := (zero_lt_one.trans hlogL_gt1).ne'
      have hlog_div_le : Real.log (8 * L / δ) ≤ 5 * Real.log (2 / δ) * Real.log L := by
        have hsplit : Real.log (8 * L / δ) = 2 * Real.log 2 + Real.log (2 / δ) + Real.log L := by
          rw [show 8 * L / δ = 2 ^ (2 : ℕ) * (2 / δ) * L by ring,
            Real.log_mul (by positivity) hL0, Real.log_mul (by positivity) (by positivity),
            Real.log_pow]; norm_num
        have h1 : Real.log 2 ≤ Real.log (2 / δ) * Real.log L :=
          hlog2_δ.le.trans (le_mul_of_one_le_right hlog2δ_pos.le hlogL_gt1.le)
        have h2 : Real.log (2 / δ) ≤ Real.log (2 / δ) * Real.log L :=
          le_mul_of_one_le_right hlog2δ_pos.le hlogL_gt1.le
        have h3 : Real.log L ≤ 2 * Real.log (2 / δ) * Real.log L :=
          le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      refine ⟨?_, fun hδh ↦ ?_⟩
      · calc (Nat.ceil (L / Real.log L) : ℝ) *
              (Nat.ceil (41 * Real.log (8 * L / δ) / (ε / 6) ^ 2) : ℝ)
            ≤ (2 * (L / Real.log L)) * (2952 * (5 * Real.log (2 / δ) * Real.log L) / ε ^ 2) :=
              mul_le_mul hT_le (hℓ_le.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_div_le (by norm_num)) (sq_nonneg _)))
                (by positivity) (by positivity)
          _ = 29520 * L * Real.log (2 / δ) / ε ^ 2 := by field_simp [hll]; ring
          _ ≤ 35424 * L * Real.log (2 / δ) / ε ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                (sq_nonneg _)
      · have hlog_inv : Real.log 2 ≤ Real.log (1 / δ) :=
          Real.log_le_log two_pos ((le_div_iff₀ hδ0).mpr (by linarith))
        have hlog1_nn : 0 ≤ Real.log (1 / δ) := (Real.log_pos one_lt_two).le.trans hlog_inv
        have hlog_div_le2 : Real.log (8 * L / δ) ≤ 6 * Real.log (1 / δ) * Real.log L := by
          have hsplit : Real.log (8 * L / δ) = 3 * Real.log 2 + Real.log (1 / δ) + Real.log L := by
            rw [show 8 * L / δ = 2 ^ (3 : ℕ) * (1 / δ) * L by ring,
              Real.log_mul (by positivity) hL0,
              Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
          have h1 : Real.log 2 ≤ Real.log (1 / δ) * Real.log L :=
            hlog_inv.trans (le_mul_of_one_le_right hlog1_nn hlogL_gt1.le)
          have h2 : Real.log (1 / δ) ≤ Real.log (1 / δ) * Real.log L :=
            le_mul_of_one_le_right hlog1_nn hlogL_gt1.le
          have h3 : Real.log L ≤ 2 * Real.log (1 / δ) * Real.log L :=
            le_mul_of_one_le_left (by positivity) (by linarith)
          linarith
        calc (Nat.ceil (L / Real.log L) : ℝ) *
              (Nat.ceil (41 * Real.log (8 * L / δ) / (ε / 6) ^ 2) : ℝ)
            ≤ (2 * (L / Real.log L)) * (2952 * (6 * Real.log (1 / δ) * Real.log L) / ε ^ 2) :=
              mul_le_mul hT_le (hℓ_le.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_div_le2 (by norm_num)) (sq_nonneg _)))
                (by positivity) (by positivity)
          _ = 35424 * L * Real.log (1 / δ) / ε ^ 2 := by field_simp [hll]; ring
          _ ≤ 41328 * L * Real.log (1 / δ) / ε ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                (sq_nonneg _)

private lemma bad_matrix_sketch_gt_threshold {ε M d : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hM : 0 ≤ M) (hd : (1 + ε) * M < d) :
    (1 + ε / 2) * M < (1 - ε / 6) * d := by
  have h1 : 0 < 1 - ε / 6 := by linarith
  have hlin : (1 - ε / 6) * (1 + ε) - (1 + ε / 2) = ε * (2 - ε) / 6 := by ring
  have hpos : 0 ≤ ε * (2 - ε) / 6 := div_nonneg (mul_nonneg hε0.le (by linarith)) (by norm_num)
  have hstep : 1 + ε / 2 ≤ (1 - ε / 6) * (1 + ε) := by rw [← sub_nonneg, hlin]; exact hpos
  exact ((mul_le_mul_of_nonneg_right hstep hM).trans_eq (mul_assoc _ _ _)).trans_lt
    (mul_lt_mul_of_pos_left hd h1)

private lemma refinement_answers_round_eq {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ)
    (ω : Fin (oneSidedRefinementRounds F) → Fin (oneSidedRefinementRoundCols F ε δ) × Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (t : Fin (oneSidedRefinementRounds F)) :
    matFromCols (fun q : Fin (oneSidedRefinementRoundCols F ε δ) ↦
      (oneSidedRefinementAlg F hF ε δ M).evalAnswers ω A
        (Fin.cast (oneSidedRefinementQueries_def F ε δ).symm (finProdFinEquiv (t, q)))) =
      A * scaledRademacherSketch n (oneSidedRefinementRoundCols F ε δ) (fun q i ↦ ω t (q, i)) := by
  have hans (q : Fin (oneSidedRefinementRoundCols F ε δ)) :
      (oneSidedRefinementAlg F hF ε δ M).evalAnswers ω A
          (Fin.cast (oneSidedRefinementQueries_def F ε δ).symm (finProdFinEquiv (t, q))) =
        A *ᵥ fun i ↦ ω t (q, i) / √(oneSidedRefinementRoundCols F ε δ : ℝ) := by
    rw [evalAnswers_nonadaptive (oneSidedRefinementAlg F hF ε δ M)
      (fun ω' k i ↦
        let tq := finProdFinEquiv.symm (Fin.cast (oneSidedRefinementQueries_def F ε δ) k)
        ω' tq.1 (tq.2, i) / √(oneSidedRefinementRoundCols F ε δ : ℝ))
      (fun _ _ _ ↦ rfl) ω A]
    have hidx : Fin.cast (oneSidedRefinementQueries_def F ε δ)
        (Fin.cast (oneSidedRefinementQueries_def F ε δ).symm (finProdFinEquiv (t, q))) =
        finProdFinEquiv (t, q) := Fin.ext rfl
    rw [hidx, Equiv.symm_apply_apply]
  simp_rw [hans]; exact matFromCols_mulVec_sketch A (fun q i ↦ ω t (q, i))

private lemma rademacherRefinementSlice_law {n T ℓ : ℕ} (t : Fin T) :
    let P : Measure (Fin T → Fin ℓ × Fin n → ℝ) :=
      Measure.pi fun _ : Fin T ↦ rademacherSketchMeasure n ℓ
    iIndepFun (fun (p : Fin ℓ × Fin n) ω ↦ ω t p) P ∧
      ∀ q i, HasLaw (fun ω ↦ ω t (q, i)) TauCeti.Probability.rademacherMeasure P := by
  intro P
  have hmp : MeasurePreserving (fun ω : Fin T → Fin ℓ × Fin n → ℝ ↦ ω t) P
      (rademacherSketchMeasure n ℓ) :=
    measurePreserving_eval (fun _ : Fin T ↦ rademacherSketchMeasure n ℓ) t
  have hlawp (p : Fin ℓ × Fin n) :
      HasLaw (fun ω : Fin T → Fin ℓ × Fin n → ℝ ↦ ω t p)
        TauCeti.Probability.rademacherMeasure P :=
    (hasLaw_rademacherSketchMeasure n ℓ p.1 p.2).comp
      ⟨(measurable_pi_apply t).aemeasurable, hmp.map_eq⟩
  refine ⟨?_, fun q i ↦ hlawp (q, i)⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map fun p ↦ (hlawp p).aemeasurable]
  change P.map (fun ω ↦ ω t) = Measure.pi fun p ↦ P.map (fun ω ↦ ω t p)
  rw [hmp.map_eq, rademacherSketchMeasure_def]
  congr 1; funext p; exact (hlawp p).map_eq.symm

/-- **Iterative one-sided candidate refinement (`\label{claim:one_sided_cutting_method}`,
L374)**: given `M ≥ optFrob A F`, `oneSidedRefinementAlg` outputs `B̃ ∈ F` satisfying
`‖A - B̃‖_F ≤ (1 + ε) * M` (and `‖A - B̃‖_F ≤ ((1 + ε) * (M / optFrob A F)) * optFrob A F`
whenever `0 < optFrob A F`) with probability `> 1 - δ`. -/
theorem claim_one_sided_cutting_method {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hM : optFrob A F ≤ M) :
    1 - δ < (oneSidedRefinementMeasure F ε δ).real
      {ω | (oneSidedRefinementAlg F hF ε δ M).run ω A ∈ F ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖A - (oneSidedRefinementAlg F hF ε δ M).run ω A‖) ≤ (1 + ε) * M ∧
        (0 < optFrob A F →
          (open scoped Matrix.Norms.Frobenius in
            ‖A - (oneSidedRefinementAlg F hF ε δ M).run ω A‖) ≤
          ((1 + ε) * (M / optFrob A F)) * optFrob A F)} := by
  classical
  let T := oneSidedRefinementRounds F
  let ℓ := oneSidedRefinementRoundCols F ε δ
  let P := oneSidedRefinementMeasure F ε δ
  let _ : IsProbabilityMeasure P := instIsProbabilityMeasure_oneSidedRefinementMeasure F ε δ
  let alg := oneSidedRefinementAlg F hF ε δ M
  let S (t : Fin T) (ω : Fin T → Fin ℓ × Fin n → ℝ) :=
    scaledRademacherSketch n ℓ (fun q i ↦ ω t (q, i))
  let S_good : Set (Fin T → Fin ℓ × Fin n → ℝ) :=
    {ω | alg.run ω A ∈ F ∧
      (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤ (1 + ε) * M ∧
      (0 < optFrob A F → (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤
        ((1 + ε) * (M / optFrob A F)) * optFrob A F)}
  have hM_nn : 0 ≤ M := (optFrob_nonneg A F).trans hM
  obtain ⟨B_opt, hB_opt_mem, hB_opt_norm⟩ := exists_mem_frobenius_norm_eq_optFrob A hF
  have hgood_of_surv : ∀ ω,
      (∀ t : Fin T, (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * S t ω‖) ≤
        (1 + ε / 2) * M) →
      (∀ B ∈ F, (1 + ε) * M < (open scoped Matrix.Norms.Frobenius in ‖A - B‖) →
        ∃ t : Fin T, (1 + ε / 2) * M < (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S t ω‖)) →
      ω ∈ S_good := by
    intro ω hopt_surv hbad_elim
    have hmem : alg.run ω A ∈ F := oneSidedRefinementAlg_run_mem F hF ε δ M ω A
    let e := finsetIdx F
    let Z (t : Fin T) : Matrix (Fin n) (Fin ℓ) ℝ := A * S t ω
    let C_T := refinementCandidates F Z (fun t ↦ S t ω) ε M T le_rfl
    let keep (idx : Fin F.card) : Bool :=
      decide (∀ t : Fin T, (open scoped Matrix.Norms.Frobenius in
        ‖matFromCols (fun q : Fin ℓ ↦ alg.evalAnswers ω A
            (Fin.cast (oneSidedRefinementQueries_def F ε δ).symm (finProdFinEquiv (t, q)))) -
          (e idx : Matrix (Fin n) (Fin n) ℝ) * S t ω‖) ≤ (1 + ε / 2) * M)
    obtain ⟨idx_best, hEq, hkeep⟩ := finPickFirstAux_spec F.card hF.card_pos keep
      (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))
    have hrun_eq : alg.run ω A = (e idx_best : Matrix (Fin n) (Fin n) ℝ) := by
      rw [AdaptiveMatvecAlg.run_def]; exact hEq
    have hkeep_eq (idx : Fin F.card) :
        (keep idx = true) ↔ (e idx : Matrix (Fin n) (Fin n) ℝ) ∈ C_T := by
      simp only [keep, decide_eq_true_eq, C_T, mem_refinementCandidates_iff]
      refine ⟨fun hall ↦ ⟨(e idx).2, fun t _ ↦ ?_⟩, fun ⟨_, hall⟩ t ↦ ?_⟩
      · have ht := hall t
        dsimp only [Z, S, ℓ, alg] at ht ⊢
        rw [refinement_answers_round_eq F hF ε δ M ω A t] at ht
        simpa [← Matrix.sub_mul] using ht
      · have h := hall t t.isLt
        dsimp only [Z, S, ℓ, alg] at h ⊢
        rw [refinement_answers_round_eq F hF ε δ M ω A t]
        simpa [← Matrix.sub_mul] using h
    let idx_opt := e.symm ⟨B_opt, hB_opt_mem⟩
    have he_opt : (e idx_opt : Matrix (Fin n) (Fin n) ℝ) = B_opt :=
      congrArg Subtype.val (e.apply_symm_apply ⟨B_opt, hB_opt_mem⟩)
    have hopt_cand : B_opt ∈ C_T := (mem_refinementCandidates_iff F Z (fun t ↦ S t ω) ε M B_opt
      T le_rfl).mpr ⟨hB_opt_mem, fun t _ ↦ by simpa [Z, ← Matrix.sub_mul] using hopt_surv t⟩
    have hbest_cand : alg.run ω A ∈ C_T :=
      hrun_eq ▸ (hkeep_eq idx_best).mp
        (hkeep ⟨idx_opt, (hkeep_eq idx_opt).mpr (he_opt ▸ hopt_cand)⟩)
    have hbest_surv : ∀ t : Fin T, (open scoped Matrix.Norms.Frobenius in
        ‖(A - alg.run ω A) * S t ω‖) ≤ (1 + ε / 2) * M := by
      have hmemC := (mem_refinementCandidates_iff F Z (fun t ↦ S t ω) ε M (alg.run ω A)
        T le_rfl).mp hbest_cand
      intro t; simpa [Z, ← Matrix.sub_mul] using hmemC.2 t t.isLt
    have hle_M : (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤ (1 + ε) * M :=
      not_lt.mp fun hgt ↦ let ⟨t, ht⟩ := hbad_elim (alg.run ω A) hmem hgt
        not_le_of_gt ht (hbest_surv t)
    exact ⟨hmem, hle_M, fun hOPT ↦ by rwa [mul_assoc, div_mul_cancel₀ _ hOPT.ne']⟩
  have hcompl_lt {S_fail : Set (Fin T → Fin ℓ × Fin n → ℝ)} (hS_sub : S_failᶜ ⊆ S_good)
      (hS_lt : P.real S_fail < δ) : 1 - δ < P.real S_good := by
    have h1 : 1 ≤ P.real S_failᶜ + P.real S_fail := by
      calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
        _ = P.real (S_failᶜ ∪ S_fail) := by rw [Set.compl_union_self]
        _ ≤ P.real S_failᶜ + P.real S_fail := measureReal_union_le S_failᶜ S_fail
    have h2 : P.real S_failᶜ ≤ P.real S_good := measureReal_mono hS_sub (measure_ne_top P _)
    linarith
  by_cases hF1 : F.card ≤ 1
  · have hT0 : T = 0 := by simp [T, oneSidedRefinementRounds_def, hF1]
    have hsub : Set.univ ⊆ S_good := fun ω _ ↦
      hgood_of_surv ω (fun t ↦ Fin.elim0 (hT0 ▸ t)) fun B hB hgt ↦ by
        rw [Finset.card_le_one.mp hF1 B hB B_opt hB_opt_mem] at hgt
        have hle : (open scoped Matrix.Norms.Frobenius in ‖A - B_opt‖) ≤ (1 + ε) * M := by
          rw [hB_opt_norm]; exact hM.trans (le_mul_of_one_le_left hM_nn (by linarith))
        exact absurd hle (not_le_of_gt hgt)
    have huniv : P.real S_good = 1 :=
      le_antisymm
        ((measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ)
        (probReal_univ (μ := P) ▸ measureReal_mono hsub (measure_ne_top P _))
    change 1 - δ < P.real S_good; rw [huniv]; linarith
  · have hF2 : 2 ≤ F.card := by omega
    have hF2r : (2 : ℝ) ≤ F.card := by exact_mod_cast hF2
    have hround_law (t : Fin T) := rademacherRefinementSlice_law (n := n) (T := T) (ℓ := ℓ) t
    by_cases hF16 : F.card < 16
    · have hT1 : T = 1 := by simp [T, oneSidedRefinementRounds_def, hF1, hF16]
      have hℓ_eq : ℓ = Nat.ceil (41 * Real.log (4 * (F.card : ℝ) / δ) / (ε / 6) ^ 2) := by
        simp [ℓ, oneSidedRefinementRoundCols_def, hF1, hF16]
      let ε' := ε / 6
      let δ' := δ / (2 * (F.card : ℝ))
      have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
      have hε'0 : 0 < ε' := by positivity
      have hε'1 : ε' < 1 := by dsimp [ε']; linarith
      have hδ'0 : 0 < δ' := by positivity
      have hδ'1 : δ' < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
      have hℓ_ge : 41 * Real.log (2 / δ') / ε' ^ 2 ≤ (ℓ : ℝ) := by
        rw [hℓ_eq, show 2 / δ' = 4 * (F.card : ℝ) / δ by dsimp [δ']; field_simp; ring]
        exact Nat.le_ceil _
      let t₀ : Fin T := ⟨0, by omega⟩
      let bad (B : Matrix (Fin n) (Fin n) ℝ) : Set (Fin T → Fin ℓ × Fin n → ℝ) :=
        {ω | ¬((1 - ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B‖) ≤
            (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S t₀ ω‖) ∧
          (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S t₀ ω‖) ≤
            (1 + ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B‖))}
      have hunion_lt : P.real (⋃ B ∈ F, bad B) < δ := by
        calc P.real (⋃ B ∈ F, bad B)
            ≤ ∑ B ∈ F, P.real (bad B) := measureReal_biUnion_finset_le F bad
          _ < ∑ _B ∈ F, δ' := Finset.sum_lt_sum_of_nonempty hF fun B _ ↦
              fact_hutch_standard_fail_lt (hround_law t₀).1 (hround_law t₀).2
                (A - B) hε'0 hε'1 hδ'0 hδ'1 hℓ_ge
          _ = δ / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp [δ']; field_simp [hF_pos.ne']
          _ < δ := by linarith
      refine hcompl_lt (fun ω hω ↦ ?_) hunion_lt
      have hω_all (B : Matrix (Fin n) (Fin n) ℝ) (hB : B ∈ F) :
          (1 - ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B‖) ≤
            (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S t₀ ω‖) ∧
          (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S t₀ ω‖) ≤
            (1 + ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B‖) :=
        not_not.mp fun hnot ↦ hω (Set.mem_biUnion hB hnot)
      refine hgood_of_surv ω (fun t ↦ ?_) fun B hB hgt ↦
        ⟨t₀, (bad_matrix_sketch_gt_threshold hε0 hε1 hM_nn hgt).trans_le (hω_all B hB).1⟩
      rw [show t = t₀ from Fin.ext (by omega)]
      have hopt_nn : 0 ≤ optFrob A F := optFrob_nonneg A F
      calc (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * S t₀ ω‖)
          ≤ (1 + ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B_opt‖) :=
            (hω_all B_opt hB_opt_mem).2
        _ = (1 + ε / 6) * optFrob A F := by rw [hB_opt_norm]
        _ ≤ (1 + ε / 2) * M := by gcongr; linarith
    · let L := Real.log (F.card : ℝ)
      obtain ⟨hL_gt_exp, hL_pos, hlogL_gt1, _, hratio_gt1⟩ :=
        refinement_L_props (Nat.le_of_not_lt hF16)
      have hL0 : L ≠ 0 := hL_pos.ne'
      have hlogL0 : Real.log L ≠ 0 := (zero_lt_one.trans hlogL_gt1).ne'
      have hT_eq : T = Nat.ceil (L / Real.log L) := by
        simp [T, oneSidedRefinementRounds_def, hF1, hF16]; rfl
      have hℓ_eq : ℓ = Nat.ceil (41 * Real.log (8 * L / δ) / (ε / 6) ^ 2) := by
        simp [ℓ, oneSidedRefinementRoundCols_def, hF1, hF16]; rfl
      have hT_pos : 0 < T := by rw [hT_eq]; exact Nat.ceil_pos.mpr (by positivity)
      have hT_le : (T : ℝ) ≤ 2 * L := by
        rw [hT_eq]
        have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / Real.log L)
        have h2 : L / Real.log L ≤ L := div_le_self hL_pos.le hlogL_gt1.le
        have hL1 : 1 ≤ L := le_trans (by linarith [Real.exp_one_gt_two]) hL_gt_exp.le
        linarith
      let ε' := ε / 6
      let p := δ / (4 * L)
      have hε'0 : 0 < ε' := by positivity
      have hε'1 : ε' < 1 := by dsimp [ε']; linarith
      have hp0 : 0 < p := by positivity
      have hp1 : p < 1 := (div_lt_one (by positivity)).mpr (by nlinarith [Real.exp_one_gt_two])
      have hℓ_ge : 41 * Real.log (2 / p) / ε' ^ 2 ≤ (ℓ : ℝ) := by
        rw [hℓ_eq, show 2 / p = 8 * L / δ by dsimp [p]; field_simp; ring]; exact Nat.le_ceil _
      let optBad (t : Fin T) : Set (Fin T → Fin ℓ × Fin n → ℝ) :=
        {ω | (1 + ε / 2) * M < (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * S t ω‖)}
      have hoptUnion_lt : P.real (⋃ t : Fin T, optBad t) < δ / 2 := by
        have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT_pos⟩, Finset.mem_univ _⟩
        have hoptBad_lt (t : Fin T) : P.real (optBad t) < p := by
          have hsub : optBad t ⊆ {ω | ¬((1 - ε') * (open scoped Matrix.Norms.Frobenius in
              ‖A - B_opt‖) ≤ (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * S t ω‖) ∧
              (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * S t ω‖) ≤
                (1 + ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B_opt‖))} := by
            intro ω hω ⟨_, hhi⟩
            have hopt_nn : 0 ≤ optFrob A F := optFrob_nonneg A F
            have hhi' : (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * S t ω‖) ≤
                (1 + ε / 2) * M := by
              calc (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * S t ω‖)
                  ≤ (1 + ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B_opt‖) := hhi
                _ = (1 + ε / 6) * optFrob A F := by rw [hB_opt_norm]
                _ ≤ (1 + ε / 2) * M := by gcongr; linarith
            exact absurd hhi' (not_le_of_gt hω)
          exact (measureReal_mono hsub (measure_ne_top P _)).trans_lt
            (fact_hutch_standard_fail_lt (hround_law t).1 (hround_law t).2
              (A - B_opt) hε'0 hε'1 hp0 hp1 hℓ_ge)
        calc P.real (⋃ t : Fin T, optBad t)
            ≤ ∑ t : Fin T, P.real (optBad t) := measureReal_iUnion_fintype_le optBad
          _ < ∑ _t : Fin T, p := Finset.sum_lt_sum_of_nonempty hne fun t _ ↦ hoptBad_lt t
          _ = (T : ℝ) * p := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * L) * (δ / (4 * L)) := mul_le_mul_of_nonneg_right hT_le hp0.le
          _ = δ / 2 := by field_simp [hL0]; ring
      let badSet := F.filter fun B ↦ (1 + ε) * M < (open scoped Matrix.Norms.Frobenius in ‖A - B‖)
      let badSurv (B : Matrix (Fin n) (Fin n) ℝ) : Set (Fin T → Fin ℓ × Fin n → ℝ) :=
        ⋂ t : Fin T, {ω | (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S t ω‖) ≤
          (1 + ε / 2) * M}
      have hpT_lt : p ^ T < (δ / 4) / (F.card : ℝ) := by
        let x := L / Real.log L
        have hpow_le : p ^ T ≤ p ^ x := by
          rw [← Real.rpow_natCast p T]
          exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by rw [hT_eq]; exact Nat.le_ceil _)
        have hdecomp : p ^ x = (δ / 4) ^ x * L ^ (-x) := by
          dsimp [p]
          rw [show δ / (4 * L) = (δ / 4) * L⁻¹ by ring,
            Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hL_pos.le, ← Real.rpow_neg hL_pos.le]
        have hδ4_lt : (δ / 4) ^ x < δ / 4 :=
          (Real.rpow_lt_rpow_of_exponent_gt (by positivity) (by linarith) hratio_gt1).trans_eq
            (Real.rpow_one _)
        have hLx_eq : L ^ (-x) = (F.card : ℝ)⁻¹ := by
          rw [Real.rpow_def_of_pos hL_pos, show Real.log L * (-x) = -L by
            dsimp [x]; field_simp [hlogL0],
            Real.exp_neg, Real.exp_log (by positivity)]
        calc p ^ T ≤ p ^ x := hpow_le
          _ = (δ / 4) ^ x * (F.card : ℝ)⁻¹ := by rw [hdecomp, hLx_eq]
          _ < (δ / 4) * (F.card : ℝ)⁻¹ := mul_lt_mul_of_pos_right hδ4_lt (by positivity)
          _ = (δ / 4) / (F.card : ℝ) := (div_eq_mul_inv _ _).symm
      have hbadSurv_lt (B : Matrix (Fin n) (Fin n) ℝ) (hB : B ∈ badSet) :
          P.real (badSurv B) < (δ / 4) / (F.card : ℝ) := by
        have hB_gt : (1 + ε) * M < (open scoped Matrix.Norms.Frobenius in ‖A - B‖) :=
          (Finset.mem_filter.mp hB).2
        let roundEv (t : Fin T) : Set (Fin T → Fin ℓ × Fin n → ℝ) :=
          {ω | (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S t ω‖) ≤ (1 + ε / 2) * M}
        have hround_le (t : Fin T) : P.real (roundEv t) ≤ p := by
          have hsub : roundEv t ⊆
              {ω | ¬((1 - ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B‖) ≤
                (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S t ω‖) ∧
                (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S t ω‖) ≤
                  (1 + ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B‖))} :=
            fun ω hω ⟨hlo, _⟩ ↦
              absurd ((bad_matrix_sketch_gt_threshold hε0 hε1 hM_nn hB_gt).trans_le hlo)
                (not_lt_of_ge hω)
          exact (measureReal_mono hsub (measure_ne_top P _)).trans
            (fact_hutch_standard_fail_lt (hround_law t).1 (hround_law t).2
              (A - B) hε'0 hε'1 hp0 hp1 hℓ_ge).le
        have hind_blocks : iIndepFun (fun (t : Fin T) (ω : Fin T → Fin ℓ × Fin n → ℝ) ↦ ω t) P := by
          dsimp only [P]; rw [oneSidedRefinementMeasure_def]
          exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
        have hev_meas (t : Fin T) :
            MeasurableSet[MeasurableSpace.comap (fun ω : Fin T → Fin ℓ × Fin n → ℝ ↦ ω t)
              inferInstance] (roundEv t) := by
          refine ⟨{r : Fin ℓ × Fin n → ℝ | (open scoped Matrix.Norms.Frobenius in
            ‖(A - B) * scaledRademacherSketch n ℓ (fun q i ↦ r (q, i))‖) ≤ (1 + ε / 2) * M},
            measurableSet_le (measurable_frobeniusNorm _ fun k q ↦ ?_) measurable_const, rfl⟩
          simp only [Matrix.mul_apply, scaledRademacherSketch_apply]; fun_prop
        have hreal_inter : P.real (badSurv B) = ∏ t : Fin T, P.real (roundEv t) := by
          dsimp only [badSurv]
          rw [measureReal_def, hind_blocks.meas_iInter hev_meas, ENNReal.toReal_prod]
          simp_rw [← measureReal_def]
        rw [hreal_inter]
        calc ∏ t : Fin T, P.real (roundEv t)
            ≤ ∏ _t : Fin T, p := Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg)
              fun t _ ↦ hround_le t
          _ = p ^ T := by simp
          _ < (δ / 4) / (F.card : ℝ) := hpT_lt
      have hbadUnion_le : P.real (⋃ B ∈ badSet, badSurv B) ≤ δ / 4 := by
        calc P.real (⋃ B ∈ badSet, badSurv B)
            ≤ ∑ B ∈ badSet, P.real (badSurv B) := measureReal_biUnion_finset_le badSet badSurv
          _ ≤ ∑ _B ∈ badSet, (δ / 4) / (F.card : ℝ) :=
              Finset.sum_le_sum fun B hB ↦ (hbadSurv_lt B hB).le
          _ = (badSet.card : ℝ) * ((δ / 4) / (F.card : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (F.card : ℝ) * ((δ / 4) / (F.card : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
                (by positivity)
          _ = δ / 4 := by field_simp [Nat.cast_ne_zero.mpr hF.card_pos.ne']
      refine hcompl_lt (S_fail := (⋃ t : Fin T, optBad t) ∪ (⋃ B ∈ badSet, badSurv B))
        (fun ω hω ↦ hgood_of_surv ω
          (fun t ↦ not_lt.mp fun hnot ↦ hω (Or.inl (Set.mem_iUnion.mpr ⟨t, hnot⟩)))
          (fun B hB hgt ↦ by
            obtain ⟨t, ht⟩ := not_forall.mp fun hnot ↦
              hω (Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hB, hgt⟩)
                (Set.mem_iInter.mpr hnot)))
            exact ⟨t, not_le.mp ht⟩))
        ((measureReal_union_le _ _).trans_lt (by linarith))

/-- Existential formulation of `\label{claim:one_sided_cutting_method}` (L374). -/
theorem exists_one_sided_cutting_method_alg {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
      IsProbabilityMeasure P ∧ alg.IsOneSided ∧ alg.IsMeasurable ∧
      (m : ℝ) ≤ 35424 * Real.log (F.card : ℝ) * Real.log (2 / δ) / ε ^ 2 ∧
      (δ ≤ 1 / 2 → (m : ℝ) ≤ 41328 * Real.log (F.card : ℝ) * Real.log (1 / δ) / ε ^ 2) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, optFrob A F ≤ M →
        1 - δ < P.real {ω | alg.run ω A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤ (1 + ε) * M ∧
          (0 < optFrob A F → (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤
            ((1 + ε) * (M / optFrob A F)) * optFrob A F)} :=
  ⟨oneSidedRefinementQueries F ε δ,
    Fin (oneSidedRefinementRounds F) → Fin (oneSidedRefinementRoundCols F ε δ) × Fin n → ℝ,
    inferInstance, oneSidedRefinementMeasure F ε δ, oneSidedRefinementAlg F hF ε δ M,
    inferInstance, isOneSided_oneSidedRefinementAlg F hF ε δ M,
    isMeasurable_oneSidedRefinementAlg F hF ε δ M,
    (oneSidedRefinementQueries_le hF hε0 hε1 hδ0 hδ1).1,
    (oneSidedRefinementQueries_le hF hε0 hε1 hδ0 hδ1).2,
    fun A hM ↦ claim_one_sided_cutting_method hF hε0 hε1 hδ0 hδ1 A hM⟩

end OneSidedRefinement

end Papers.arxiv_2507_19290

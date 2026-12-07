module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Fairley, Rob Shone, Peter Jacko,
   Jefferson Huang, "A Bi-Objective Markov Decision Process Design approach to redundancy
   allocation with dynamic maintenance for a parallel system", arXiv:2504.12944 (v2),
   https://arxiv.org/abs/2504.12944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12944.APPFramework
public import Papers.arxiv_2504_12944.ProbChain
public import Papers.arxiv_2504_12944.SupermodularityAndBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# IDDMP/APP Completeness, Rate-Scaling Witness, and Non-Vacuity Witnesses
Formalizes `p-IDDMP`/`BO-IDDMP` completeness (Sec. 2.2, 3.1–3.3), Sec. 4.4 rate-scaling
witness, and `N = 2` joint non-vacuity witnesses under standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2504_12944

/-! ### 1. Section 2.2 / 3.1–3.2 `p-IDDMP` and `BO-IDDMP` Completeness -/

/-- For `p > 0`, any global `p-IDDMP` minimizer is Pareto efficient for `BO-IDDMP`. -/
theorem piddmp_optimal_isEfficient {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    {p : ℝ} (hp : 0 < p) {πStar : StateActionFreq P} {xStar : BinaryDesign P.copies}
    (hFeas : IsIDDMPFeasible P kc πStar xStar)
    (hMin : IsMinOn (fun z : StateActionFreq P × BinaryDesign P.copies ↦ pdmpObj P p z.1)
      {z | IsIDDMPFeasible P kc z.1 z.2} (πStar, xStar)) :
    Multiobjective.IsEfficient {z : StateActionFreq P × BinaryDesign P.copies |
      IsIDDMPFeasible P kc z.1 z.2} (fun z ↦ bodmpBiObj P z.1) (πStar, xStar) := by
  have hEq : (fun z : StateActionFreq P × BinaryDesign P.copies ↦ pdmpObj P p z.1) =
      Multiobjective.weightedObj ![1, p] (fun z ↦ bodmpBiObj P z.1) :=
    funext fun z ↦ pdmpObj_eq_weightedObj P p z.1
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hFeas
    (fun i ↦ by fin_cases i <;> [exact zero_lt_one; exact hp]) (hEq ▸ hMin)

private lemma eval_freq_congr {N : ℕ} {M : Fin N → ℕ}
    (π : (s : DMPState M) → FeasibleAction s → ℝ) {s s' : DMPState M} (hs : s = s')
    (a : FeasibleAction s) (a' : FeasibleAction s') (ha : a.start = a'.start) :
    π s a = π s' a' := by subst hs; congr 1; exact FeasibleAction.ext ha

private lemma sum_mul_liftFreq {N : ℕ} {P₁ P₂ : DMPParams N} (hM : ∀ i, P₁.copies i ≤ P₂.copies i)
    (π₁ : StateActionFreq P₁) (g : (s₂ : DMPState P₂.copies) → FeasibleAction s₂ → ℝ) :
    (∑ s₂, ∑ a₂, g s₂ a₂ * liftStateActionFreq hM π₁ s₂ a₂) = ∑ s₁ : DMPState P₁.copies,
      ∑ a₁ : FeasibleAction s₁, g (embedDMPState hM s₁) (embedAction hM a₁) * π₁ s₁ a₁ := by
  rw [show (∑ s₂, ∑ a₂, g s₂ a₂ * liftStateActionFreq hM π₁ s₂ a₂) = ∑ s₂ ∈ Finset.univ.filter
      (fun s₂ : DMPState P₂.copies ↦ ∀ i, P₂.copies i - P₁.copies i ≤ (s₂ i).damaged),
      ∑ a₂, g s₂ a₂ * liftStateActionFreq hM π₁ s₂ a₂ from (Finset.sum_subset
      (Finset.filter_subset _ _) fun s₂ _ hs₂ ↦ Finset.sum_eq_zero fun a₂ _ ↦ by
      rw [liftStateActionFreq_def]; split_ifs with h <;> first
        | exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) hs₂ | exact mul_zero _).symm]
  symm; refine Finset.sum_bij (fun s₁ _ ↦ embedDMPState hM s₁)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ by simp⟩)
    (fun _ _ _ _ h ↦ embedDMPState_injective hM h) (fun s₂ hs₂ ↦ ⟨unembedDMPState hM s₂
      (Finset.mem_filter.mp hs₂).2, Finset.mem_univ _, embedDMPState_unembedDMPState hM s₂ _⟩)
    fun s₁ _ ↦ ?_
  rw [show (∑ a₂ : FeasibleAction (embedDMPState hM s₁), g (embedDMPState hM s₁) a₂ *
      liftStateActionFreq hM π₁ (embedDMPState hM s₁) a₂) = ∑ a₂ ∈ Finset.univ.filter
      (fun a₂ : FeasibleAction (embedDMPState hM s₁) ↦ ∀ i, a₂.start i ≤ (s₁ i).damaged),
      g (embedDMPState hM s₁) a₂ * liftStateActionFreq hM π₁ (embedDMPState hM s₁) a₂ from
    (Finset.sum_subset (Finset.filter_subset _ _) fun a₂ _ ha₂ ↦ by
      rw [liftStateActionFreq_def]; split_ifs with hs ha <;> first
        | exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by
            have hi := ha i
            rwa [unembedDMPState_embedDMPState hM s₁ hs] at hi⟩) ha₂
        | exact mul_zero _).symm]
  exact Finset.sum_bij (fun a₁ _ ↦ embedAction hM a₁) (fun a₁ _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i ↦ by rw [embedAction_start]; exact a₁.start_le i⟩)
    (fun _ _ _ _ heq ↦ FeasibleAction.ext (funext fun i ↦ by
      simpa [embedAction_start] using congrArg (fun u ↦ u.start i) heq))
    (fun a₂ ha₂ ↦ ⟨⟨a₂.start, (Finset.mem_filter.mp ha₂).2⟩, Finset.mem_univ _,
      FeasibleAction.ext (funext fun i ↦ embedAction_start hM _ i)⟩)
    fun a₁ _ ↦ by rw [liftStateActionFreq_embed]

/-- Exact characterization of `IsIDDMPFeasible` via knapsack, symmetry-breaking, and lifts. -/
theorem isIDDMPFeasible_iff_exists_lift {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) (π : StateActionFreq P) (x : BinaryDesign P.copies) :
    IsIDDMPFeasible P kc π x ↔ kc.Satisfies x.copyCount ∧ x.IsSymmetryBroken ∧
      ∃ π₁ : StateActionFreq (P.withCopies x.copyCount), IsDMPFeasible (P.withCopies x.copyCount) π₁
        ∧ π = liftStateActionFreq (P₁ := P.withCopies x.copyCount) (P₂ := P) x.copyCount_le π₁ := by
  constructor
  · intro hFeas; obtain ⟨hπ, hxKc, hxSym, _⟩ := isIDDMPFeasible_iff.mp hFeas
    have hz : ∀ s₂ (a₂ : FeasibleAction s₂) (i : Fin N),
        (postDecision s₂ a₂ i).damaged < P.copies i - x.copyCount i → π s₂ a₂ = 0 :=
      fun s₂ a₂ i hi ↦ hFeas.freq_eq_zero_of_eq_false
        ((hxSym.eq_false_iff i ⟨x.copyCount i, by omega⟩).mpr le_rfl) s₂ a₂ (by dsimp; omega)
    let π₁ : StateActionFreq (P.withCopies x.copyCount) :=
      fun s₁ a₁ ↦ π (embedDMPState x.copyCount_le s₁) (embedAction x.copyCount_le a₁)
    have hEq : π = liftStateActionFreq (P₁ := P.withCopies x.copyCount)
        (P₂ := P) x.copyCount_le π₁ := by
      funext s₂ a₂; rw [liftStateActionFreq_def]; split_ifs with hs₂ ha
      · exact eval_freq_congr π (embedDMPState_unembedDMPState x.copyCount_le s₂ hs₂).symm a₂
          (embedAction x.copyCount_le ⟨a₂.start, ha⟩)
          (funext fun i ↦ (embedAction_start _ ⟨a₂.start, ha⟩ i).symm)
      · push Not at ha; obtain ⟨i, hi⟩ := ha; have := hs₂ i; have := a₂.start_le i
        simp only [unembedDMPState_def] at hi
        exact hz s₂ a₂ i (by rw [postDecision_damaged]; omega)
      · push Not at hs₂; obtain ⟨i, hi⟩ := hs₂
        have : (s₂ i).damaged < P.copies i - x.copyCount i := by simpa using hi
        exact hz s₂ a₂ i (by rw [postDecision_damaged]; omega)
    refine ⟨hxKc, hxSym, π₁, isDMPFeasible_iff.mpr ⟨fun s₁ a₁ ↦ hπ.nonneg _ _, ?_, ?_⟩, hEq⟩
    · have hs := sum_mul_liftFreq x.copyCount_le π₁ (fun _ _ ↦ 1)
      simp only [one_mul, ← hEq] at hs; exact hs.symm.trans hπ.sum_eq_one
    · intro s₁'; have hb := sum_mul_liftFreq x.copyCount_le π₁
        (fun s₂ a₂ ↦ dmpRate P s₂ a₂ (embedDMPState x.copyCount_le s₁'))
      have hr : ∀ s₁ (a₁ : FeasibleAction s₁), dmpRate P (embedDMPState x.copyCount_le s₁)
          (embedAction x.copyCount_le a₁) (embedDMPState x.copyCount_le s₁') =
          dmpRate (P.withCopies x.copyCount) s₁ a₁ s₁' := fun s₁ a₁ ↦ dmpRate_embedDMPState
        (P₁ := P.withCopies x.copyCount) (P₂ := P) x.copyCount_le rfl rfl s₁ a₁ s₁'
      simp_rw [← hEq, hr] at hb; exact hb.symm.trans (hπ.balance _)
  · rintro ⟨hxKc, hxSym, π₁, hπ₁, rfl⟩
    exact (isIDDMPFeasible_lift_of_le P kc x.copyCount_le hπ₁ hxSym hxKc (fun _ ↦ le_rfl)).1

/-- Singleton fully-active heuristic policy set `H_d` embedded into `StateActionFreq P`. -/
noncomputable def iddmpHeuristic {N : ℕ} (P : DMPParams N) (d : Fin N → ℕ) :
    Set (StateActionFreq P) := if hd : ∀ i, d i ≤ P.copies i then
  {(liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hd (fullyActiveFreq (P.withCopies d)))}
  else ∅

/-- Definitional equality for `iddmpHeuristic`. -/
lemma iddmpHeuristic_def {N : ℕ} (P : DMPParams N) (d : Fin N → ℕ) :
    iddmpHeuristic P d = if hd : ∀ i, d i ≤ P.copies i then {(liftStateActionFreq
      (P₁ := P.withCopies d) (P₂ := P) hd (fullyActiveFreq (P.withCopies d)))} else ∅ := by
  dsimp only [iddmpHeuristic]

/-- Characterization of `iddmpHeuristic P d` when `d ≤ P.copies`. -/
@[simp] lemma iddmpHeuristic_of_le {N : ℕ} (P : DMPParams N) {d : Fin N → ℕ}
    (hd : ∀ i, d i ≤ P.copies i) : iddmpHeuristic P d = {(liftStateActionFreq
      (P₁ := P.withCopies d) (P₂ := P) hd (fullyActiveFreq (P.withCopies d)))} := by
  simp [iddmpHeuristic_def, hd]

/-- `BOMDPDesignProblem` (`MP` / `SP1` / `SP2`) instantiation for `BO-IDDMP`. -/
noncomputable def iddmpDesignProblem {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) : BOMDPDesignProblem (Fin N → ℕ) (StateActionFreq P) where
  X := (dopFeasibleFinset P kc : Set (Fin N → ℕ))
  policies d := {π | ∃ hd : ∀ i, d i ≤ P.copies i, ∃ π₁ : StateActionFreq (P.withCopies d),
    IsDMPFeasible (P.withCopies d) π₁ ∧
    π = liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hd π₁}
  f₁ _ π := bodmpOpObj P π; f₂ _ π := bodmpFailObj P π

/-- Definitional equality for `iddmpDesignProblem`. -/
lemma iddmpDesignProblem_def {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) :
    iddmpDesignProblem P kc = ⟨(dopFeasibleFinset P kc : Set (Fin N → ℕ)),
      fun d ↦ {π | ∃ hd : ∀ i, d i ≤ P.copies i, ∃ π₁ : StateActionFreq (P.withCopies d),
        IsDMPFeasible (P.withCopies d) π₁ ∧
        π = liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hd π₁},
      fun _ π ↦ bodmpOpObj P π, fun _ π ↦ bodmpFailObj P π⟩ := by dsimp only [iddmpDesignProblem]

/-- `iddmpHeuristic` is contained in `(iddmpDesignProblem P kc).policies d` for `d ∈ X`. -/
theorem iddmpHeuristic_subset_policies {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    {d : Fin N → ℕ} (hd : d ∈ (iddmpDesignProblem P kc).X) :
    iddmpHeuristic P d ⊆ (iddmpDesignProblem P kc).policies d := by
  rw [iddmpDesignProblem_def] at hd ⊢; have hd_le := (mem_dopFeasibleFinset_iff.mp hd).1
  rw [iddmpHeuristic_of_le P hd_le]; rintro _ rfl
  exact ⟨hd_le, fullyActiveFreq (P.withCopies d), isDMPFeasible_fullyActive _, rfl⟩

private lemma exists_lift_congr {N : ℕ} (P : DMPParams N) {d₁ d₂ : Fin N → ℕ} (hd : d₁ = d₂)
    (h₁ : ∀ i, d₁ i ≤ P.copies i) (h₂ : ∀ i, d₂ i ≤ P.copies i) (π : StateActionFreq P) :
    (∃ π₁ : StateActionFreq (P.withCopies d₁), IsDMPFeasible (P.withCopies d₁) π₁ ∧
      π = liftStateActionFreq (P₁ := P.withCopies d₁) (P₂ := P) h₁ π₁) ↔
    (∃ π₂ : StateActionFreq (P.withCopies d₂), IsDMPFeasible (P.withCopies d₂) π₂ ∧
      π = liftStateActionFreq (P₁ := P.withCopies d₂) (P₂ := P) h₂ π₂) := by subst hd; exact Iff.rfl

/-- Master-problem feasibility matches `IsIDDMPFeasible` at `dopCanonicalBin d`. -/
theorem mem_iddmpDesignProblem_mpFeasible_iff {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) {d : Fin N → ℕ} {π : StateActionFreq P} :
    (d, π) ∈ (iddmpDesignProblem P kc).mpFeasible ↔
      d ∈ dopFeasibleFinset P kc ∧ IsIDDMPFeasible P kc π (dopCanonicalBin (M := P.copies) d) := by
  rw [BOMDPDesignProblem.mem_mpFeasible_iff, iddmpDesignProblem_def]; dsimp only
  refine and_congr_right fun hd ↦ ?_; have hd_le := (mem_dopFeasibleFinset_iff.mp hd).1
  have hcnt : BinaryDesign.copyCount (dopCanonicalBin (M := P.copies) d) = d := by
    rw [← dopCopyCount_eq_copyCount, dopCopyCount_dopCanonicalBin hd_le]
  rw [isIDDMPFeasible_iff_exists_lift]
  refine ⟨fun ⟨_, π₁, hπ₁, hEq⟩ ↦ ⟨by rw [hcnt]; exact (mem_dopFeasibleFinset_iff.mp hd).2,
    (isDOPSymmetryBroken_iff_binaryDesign _).mp (isDOPSymmetryBroken_dopCanonicalBin d),
    (exists_lift_congr P hcnt.symm hd_le (BinaryDesign.copyCount_le _) π).mp ⟨π₁, hπ₁, hEq⟩⟩,
    fun ⟨_, _, π₁, hπ₁, hEq⟩ ↦ ⟨hd_le, (exists_lift_congr P hcnt
      (BinaryDesign.copyCount_le _) hd_le π).mp ⟨π₁, hπ₁, hEq⟩⟩⟩

/-- Every `IsIDDMPFeasible` pair embeds into `(iddmpDesignProblem P kc).mpFeasible`. -/
theorem isIDDMPFeasible_mem_iddmpDesignProblem {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) {π : StateActionFreq P} {x : BinaryDesign P.copies}
    (hFeas : IsIDDMPFeasible P kc π x) : (x.copyCount,
      π) ∈ (iddmpDesignProblem P kc).mpFeasible := by
  obtain ⟨hxKc, _, π₁, hπ₁, rfl⟩ := (isIDDMPFeasible_iff_exists_lift P kc π x).mp hFeas
  rw [BOMDPDesignProblem.mem_mpFeasible_iff, iddmpDesignProblem_def]
  exact ⟨mem_dopFeasibleFinset_iff.mpr ⟨x.copyCount_le, hxKc⟩, x.copyCount_le, π₁, hπ₁, rfl⟩

/-- Evaluating `iddmpDesignProblem.biObj` on `iddmpHeuristic` yields `bodopBiObjInt P d`. -/
theorem iddmpDesignProblem_sp1_biObj {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    {d : Fin N → ℕ} {π : StateActionFreq P} (hd : d ∈ (iddmpDesignProblem P kc).X)
    (hπ : π ∈ iddmpHeuristic P d) (hc : Monotone P.usageCost) :
    (iddmpDesignProblem P kc).biObj (d, π) = bodopBiObjInt P d := by
  rw [iddmpDesignProblem_def] at hd; have hd_le := (mem_dopFeasibleFinset_iff.mp hd).1
  rw [iddmpHeuristic_of_le P hd_le, Set.mem_singleton_iff] at hπ; subst hπ
  have hbi := (isIDDMPFeasible_lift_fullyActive P kc hd_le (mem_dopFeasibleFinset_iff.mp hd).2 hc).2
  let π₁ := liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hd_le (fullyActiveFreq _)
  have h0 : bodmpOpObj P π₁ = bodopOpObjInt P d := by
    simpa [π₁, bodmpBiObj_zero, bodopBiObjInt_zero] using congrFun hbi 0
  have h1 : bodmpFailObj P π₁ = bodopFailObjInt P d := by
    simpa [π₁, bodmpBiObj_one, bodopBiObjInt_one] using congrFun hbi 1
  rw [BOMDPDesignProblem.biObj_def, iddmpDesignProblem_def, bodopBiObjInt_def]; dsimp only
  rw [h0, h1]

/-- Existence of a global optimal solution `(πStar, xStar)` for `p-IDDMP` by compactness. -/
theorem exists_piddmpOptFreq {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) (p : ℝ) :
    ∃ (πStar : StateActionFreq P) (xStar : BinaryDesign P.copies),
      IsIDDMPFeasible P kc πStar xStar ∧
      IsMinOn (fun z : StateActionFreq P × BinaryDesign P.copies ↦ pdmpObj P p z.1)
        {z | IsIDDMPFeasible P kc z.1 z.2} (πStar, xStar) := by
  classical
  have hev : ∀ s a, Continuous (fun π : StateActionFreq P ↦ π s a) :=
    fun s a ↦ (continuous_apply a).comp (continuous_apply s)
  have hDMP : IsClosed {π : StateActionFreq P | IsDMPFeasible P π} := by
    rw [show {π : StateActionFreq P | IsDMPFeasible P π} = (⋂ s, ⋂ a, {π | 0 ≤ π s a}) ∩
        ({π | ∑ s, ∑ a, π s a = 1} ∩ ⋂ s', {π | ∑ s, ∑ a, dmpRate P s a s' * π s a = 0}) by
      ext π; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, isDMPFeasible_iff]]
    exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const
      (hev _ _)).inter ((isClosed_eq (continuous_finsetSum _ fun s _ ↦ continuous_finsetSum _
      fun a _ ↦ hev s a) continuous_const).inter (isClosed_iInter fun _ ↦ isClosed_eq
      (continuous_finsetSum _ fun s _ ↦ continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (hev s a)) continuous_const))
  have hC : Continuous (pdmpObj P p) := by
    rw [show pdmpObj P p = fun π ↦ ∑ s, ∑ a, pCostRate P p s a * π s a from
      funext (pdmpObj_def P p)]
    exact continuous_finsetSum _ fun s _ ↦ continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (hev s a)
  have hFixed : ∀ x : BinaryDesign P.copies, x.IsSymmetryBroken → kc.Satisfies x.copyCount →
      ∃ πStar : StateActionFreq P, IsIDDMPFeasible P kc πStar x ∧
        IsMinOn (pdmpObj P p) {π | IsIDDMPFeasible P kc π x} πStar := fun x hxSym hxKc ↦ by
    have hClosed : IsClosed {π : StateActionFreq P | IsIDDMPFeasible P kc π x} := by
      rw [show {π : StateActionFreq P | IsIDDMPFeasible P kc π x} = {π | IsDMPFeasible P π} ∩
          ⋂ i, ⋂ j, {π | (∑ s, ∑ a ∈ Finset.univ.filter (fun a : FeasibleAction s ↦
            (postDecision s a i).damaged ≤ P.copies i - (j.val + 1)), π s a) ≤
            if x i j then 1 else 0} by
        ext π; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
          isIDDMPFeasible_iff, hxKc, hxSym, true_and]]
      exact hDMP.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le
        (continuous_finsetSum _ fun s _ ↦ continuous_finsetSum _ fun a _ ↦ hev s a)
        continuous_const)
    exact ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      hClosed fun _ hπ s _ a _ ↦ ⟨(isIDDMPFeasible_iff.mp hπ).1.nonneg s a,
        (isIDDMPFeasible_iff.mp hπ).1.le_one s a⟩).exists_isMinOn
      ⟨_, (isIDDMPFeasible_lift_of_le P kc x.copyCount_le (isDMPFeasible_fullyActive _)
        hxSym hxKc (fun _ ↦ le_rfl)).1⟩ hC.continuousOn
  let SX := Finset.univ.filter fun x : BinaryDesign P.copies ↦
    x.IsSymmetryBroken ∧ kc.Satisfies x.copyCount
  have hSXne : SX.Nonempty := ⟨fun _ _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    BinaryDesign.isSymmetryBroken_iff.mpr fun _ _ _ h ↦ absurd h Bool.false_ne_true,
    by simpa [show BinaryDesign.copyCount (M := P.copies) (fun _ _ ↦ false) = 0 from
      funext fun i ↦ by simp [BinaryDesign.copyCount_def]] using kc.satisfies_zero⟩⟩
  let fπ : BinaryDesign P.copies → StateActionFreq P := fun x ↦
    if hx : x.IsSymmetryBroken ∧ kc.Satisfies x.copyCount then Classical.choose (hFixed x hx.1 hx.2)
    else fullyActiveFreq P
  obtain ⟨xStar, hxM, hxMin⟩ := SX.exists_min_image (fun x ↦ pdmpObj P p (fπ x)) hSXne
  have hxP := (Finset.mem_filter.mp hxM).2
  have hfx : ∀ x (h : x.IsSymmetryBroken ∧ kc.Satisfies x.copyCount),
      fπ x = Classical.choose (hFixed x h.1 h.2) := fun x h ↦ by dsimp only [fπ]; split_ifs; rfl
  refine ⟨fπ xStar, xStar, hfx xStar hxP ▸ (Classical.choose_spec
    (hFixed xStar hxP.1 hxP.2)).1, fun ⟨π', x'⟩ hF' ↦ ?_⟩
  have hx' := (isIDDMPFeasible_iff.mp hF').2
  have hm := hxMin x' (Finset.mem_filter.mpr ⟨Finset.mem_univ x', hx'.2.1, hx'.1⟩)
  rw [hfx xStar hxP, hfx x' ⟨hx'.2.1, hx'.1⟩] at hm
  exact hfx xStar hxP ▸ le_trans hm ((Classical.choose_spec (hFixed x' hx'.2.1 hx'.1)).2 hF')

/-! ### 2. Section 3.3 Completeness -/

/-- Feasible minimizers of `edopGObj P δ` are Pareto efficient for `bodopBiObjInt P`. -/
theorem edopG_isEfficient_of_isMinOn {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    {δ ε : ℝ} (haug : 0 < (1 + δ) * dopLastUsageCost P) {x : Fin N → ℕ}
    (hxFeas : IsEDOPGFeasible P kc ε x) (hMin : IsMinOn (edopGObj P δ)
      {x' | IsEDOPGFeasible P kc ε x'} x) :
    Multiobjective.IsEfficient {x' | kc.Satisfies x'} (bodopBiObjInt P) x := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  refine ⟨(isEDOPGFeasible_iff.mp hxFeas).1, fun d hd hle i ↦ ?_⟩
  have hfail : bodopFailObjInt P d ≤ bodopFailObjInt P x := by simpa using hle 1
  have hmin := hMin (isEDOPGFeasible_iff.mpr
    ⟨hd, ((fdopObj_le_iff P d x).mpr hfail).trans (isEDOPGFeasible_iff.mp hxFeas).2⟩)
  change edopGObj P δ x ≤ edopGObj P δ d at hmin; rw [edopGObj_def, edopGObj_def] at hmin
  have h0 : bodopOpObjInt P d ≤ bodopOpObjInt P x := by simpa using hle 0
  fin_cases i
  · intro hlt; have : bodopOpObjInt P d < bodopOpObjInt P x := by simpa using hlt
    nlinarith
  · intro hlt; have : bodopFailObjInt P d < bodopFailObjInt P x := by simpa using hlt
    nlinarith

/-- Feasible minimizers of `edopObjBin P δ` are Pareto efficient for `bodopBiObjBin P`. -/
theorem edopBin_isEfficient_of_isMinOn {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    {δ ε : ℝ} (haug : 0 < (1 + δ) * dopLastUsageCost P) {x : BinaryDesign P.copies}
    (hxFeas : IsEDOPBinFeasible P kc ε x) (hMin : IsMinOn (edopObjBin P δ)
      {x' | IsEDOPBinFeasible P kc ε x'} x) : Multiobjective.IsEfficient
      {x' : BinaryDesign P.copies | IsDOPSymmetryBroken x' ∧ kc.Satisfies (dopCopyCount x')}
      (bodopBiObjBin P) x := by
  rw [Multiobjective.isEfficient_iff_forall_lt]; have hx' := isEDOPBinFeasible_iff.mp hxFeas
  refine ⟨⟨hx'.1, hx'.2.1⟩, fun d ⟨hdSym, hdKc⟩ hle i ↦ ?_⟩
  have hfail : bodopFailObjBin P d ≤ bodopFailObjBin P x := by simpa using hle 1
  rw [bodopFailObjBin_eq_bodopFailObjInt, bodopFailObjBin_eq_bodopFailObjInt,
    ← fdopObj_le_iff] at hfail
  have hmin := hMin (isEDOPBinFeasible_iff.mpr ⟨hdSym, hdKc, hfail.trans hx'.2.2⟩)
  change edopObjBin P δ x ≤ edopObjBin P δ d at hmin; rw [edopObjBin_def, edopObjBin_def] at hmin
  have h0 : bodopOpObjBin P d ≤ bodopOpObjBin P x := by simpa using hle 0
  have h1 : bodopFailObjBin P d ≤ bodopFailObjBin P x := by simpa using hle 1
  fin_cases i
  · intro hlt; have : bodopOpObjBin P d < bodopOpObjBin P x := by simpa using hlt
    nlinarith
  · intro hlt; have : bodopFailObjBin P d < bodopFailObjBin P x := by simpa using hlt
    nlinarith

/-- Canonical probability-chain embedding of `edopSolve P kc δ ε` minimizes `probChainObj`. -/
theorem edopSolve_probChain_equiv {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    {δ ε : ℝ} (hε : fdopObj P (fdopOptDesign P kc) ≤ ε) (hc_mono : Monotone P.usageCost)
    (hδ : 0 ≤ δ) (hc_nonneg : ∀ i, 0 ≤ P.usageCost i) :
    let solStar :=
      canonicalProbChainSol P (dopCanonicalBin (M := P.copies) (edopSolve P kc δ ε).2.2)
    IsProbChainFeasible P kc ε solStar ∧
      IsMinOn (probChainObj P δ) {sol | IsProbChainFeasible P kc ε sol} solStar := by
  have hmem := edopSolve_mem_and_obj P kc δ ε; have hspec := edopSolve_spec P kc δ ε hε
  set d := (edopSolve P kc δ ε).2.2; set x := dopCanonicalBin (M := P.copies) d
  have hcnt : dopCopyCount x = d :=
    dopCopyCount_dopCanonicalBin (mem_dopFeasibleFinset_iff.mp hmem.1).1
  have hxFeas : IsEDOPBinFeasible P kc ε x := isEDOPBinFeasible_iff.mpr
    ⟨isDOPSymmetryBroken_dopCanonicalBin d,
      by rw [hcnt]; exact (mem_dopFeasibleFinset_iff.mp hmem.1).2,
      by rw [hcnt, ← hmem.2.2]; exact hspec.2.1⟩
  have hxMin : IsMinOn (edopObjBin P δ) {x' | IsEDOPBinFeasible P kc ε x'} x := fun x' hx' ↦ by
    have hx'm := isEDOPBinFeasible_iff.mp hx'
    change edopObjBin P δ x ≤ edopObjBin P δ x'
    rw [edopObjBin_eq_edopGObj, edopObjBin_eq_edopGObj, hcnt]
    exact hspec.2.2 ⟨mem_dopFeasibleFinset_iff.mpr ⟨dopCopyCount_le x', hx'm.2.1⟩, hx'm.2.2⟩
  exact (isMinOn_edopObjBin_iff_isMinOn_probChainObj P kc hc_mono hδ hc_nonneg x).mp ⟨hxFeas, hxMin⟩

/-- Under the knapsack capacity bound `M_i ≥ min_j ⌊b_j / a_{ji}⌋`, `dopFeasibleFinset P kc`
coincides with `{d | kc.Satisfies d}`, so `fdopOptDesign` and `sp1Loop` hold on
`{d | kc.Satisfies d}`. -/
theorem dopFeasibleFinset_eq_satisfies_of_knapBound {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N)
    (hKnapBound : ∀ i : Fin N, ∃ j : Fin K,
      0 < kc.A j i ∧ Nat.floor (kc.b j / kc.A j i) ≤ P.copies i) :
    (∀ d : Fin N → ℕ, kc.Satisfies d → ∀ i, d i ≤ P.copies i) ∧
      (dopFeasibleFinset P kc : Set (Fin N → ℕ)) = {d | kc.Satisfies d} ∧
      IsMinOn (fdopObj P) {d | kc.Satisfies d} (fdopOptDesign P kc) ∧
      (∀ {δ Δε ε : ℝ} {sol : ℝ × ℝ × (Fin N → ℕ)}, 0 < (1 + δ) * dopLastUsageCost P →
        sol ∈ sp1Loop P kc δ Δε ε →
        Multiobjective.IsEfficient {d | kc.Satisfies d} (bodopBiObjInt P) sol.2.2) := by
  have hle : ∀ d : Fin N → ℕ, kc.Satisfies d → ∀ i, d i ≤ P.copies i := fun d hd i ↦ by
    obtain ⟨j, hApos, hfloor⟩ := hKnapBound i
    have hterm : (d i : ℝ) * kc.A j i ≤ kc.b j := by
      rw [mul_comm]
      exact le_trans (Finset.single_le_sum (fun l _ ↦ mul_nonneg (kc.A_nonneg j l)
        (Nat.cast_nonneg _)) (Finset.mem_univ i)) ((KnapsackConstraint.satisfies_iff.mp hd) j)
    exact le_trans (Nat.le_floor ((le_div_iff₀ hApos).mpr hterm)) hfloor
  have heq : (dopFeasibleFinset P kc : Set (Fin N → ℕ)) = {d | kc.Satisfies d} := by
    ext d; simp only [Finset.mem_coe, mem_dopFeasibleFinset_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hle d h, h⟩⟩
  refine ⟨hle, heq, heq ▸ isMinOn_fdopOptDesign P kc, fun haug hsol ↦ ?_⟩
  exact heq ▸ sp1Loop_isEfficient P kc haug hsol

/-- Under `hKnapBound`, every solution returned by `sp1Loop P kc δ Δε ε` is Pareto efficient on
the unconstrained knapsack-feasible set `{d | kc.Satisfies d}`. -/
theorem sp1Loop_isEfficient_of_knapBound {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (hKnapBound : ∀ i : Fin N, ∃ j : Fin K,
      0 < kc.A j i ∧ Nat.floor (kc.b j / kc.A j i) ≤ P.copies i)
    {δ Δε ε : ℝ} (haug : 0 < (1 + δ) * dopLastUsageCost P) {sol : ℝ × ℝ × (Fin N → ℕ)}
    (hsol : sol ∈ sp1Loop P kc δ Δε ε) :
    Multiobjective.IsEfficient {d | kc.Satisfies d} (bodopBiObjInt P) sol.2.2 :=
  (dopFeasibleFinset_eq_satisfies_of_knapBound P kc hKnapBound).2.2.2 haug hsol

/-! ### 3. Section 4.4 Non-Proportional Rate-Scaling Witness -/

private lemma sum_dmpRate_mul {N : ℕ} (P : DMPParams N) (s : DMPState P.copies)
    (a : FeasibleAction s) (V : DMPState P.copies → ℝ) :
    ∑ s' : DMPState P.copies, dmpRate P s a s' * V s' = ∑ i : Fin N,
      ((if h : 0 < (postDecision s a i).healthy then ((postDecision s a i).healthy : ℝ) *
          P.failRate i * (V (failStep (postDecision s a) i h) - V s) else 0) +
       (if h : 0 < (postDecision s a i).repairing then ((postDecision s a i).repairing : ℝ) *
          P.repairRate i * (V (repairStep (postDecision s a) i h) - V s) else 0)) := by
  have hz : ∑ s' : DMPState P.copies, dmpRate P s a s' * V s = 0 := by
    rw [← Finset.sum_mul, sum_dmpRate, zero_mul]
  rw [show (∑ s', dmpRate P s a s' * V s') =
      ∑ s', dmpOffDiagRate P (postDecision s a) s' * (V s' - V s) by
    rw [← sub_zero (∑ s', dmpRate P s a s' * V s'), ← hz, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    by_cases hs' : s' = s
    · subst hs'; simp [dmpOffDiagRate_postDecision_self]
    · rw [dmpRate_of_ne P a hs', mul_sub]]
  simp_rw [dmpOffDiagRate_def, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
  · by_cases hh : 0 < (postDecision s a i).healthy <;> simp only [hh, ↓reduceDIte, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
  · by_cases hr : 0 < (postDecision s a i).repairing <;> simp only [hr, ↓reduceDIte, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]

private lemma pdmpObj_ge_of_bias {N : ℕ} (P : DMPParams N) (p lam0 : ℝ) (V : DMPState P.copies → ℝ)
    (hB : ∀ s (a : FeasibleAction s), lam0 ≤ pCostRate P p s a + ∑ s', dmpRate P s a s' * V s')
    {π : StateActionFreq P} (hπ : IsDMPFeasible P π) : lam0 ≤ pdmpObj P p π := by
  have h1 : lam0 = ∑ s, ∑ a, lam0 * π s a := by simp_rw [← Finset.mul_sum, hπ.sum_eq_one, mul_one]
  have h2 : ∑ s, ∑ a, (∑ s', dmpRate P s a s' * V s') * π s a = 0 := by
    simp_rw [Finset.sum_mul, mul_right_comm _ (V _) (π _ _)]
    have hs : ∀ s, ∑ a : FeasibleAction s, ∑ s', dmpRate P s a s' * π s a * V s' =
        ∑ s', ∑ a : FeasibleAction s, dmpRate P s a s' * π s a * V s' := fun _ ↦ Finset.sum_comm
    simp_rw [hs]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s' _ ↦ ?_
    have ha : ∑ s, ∑ a, dmpRate P s a s' * π s a * V s' =
        (∑ s, ∑ a, dmpRate P s a s' * π s a) * V s' := by simp_rw [← Finset.sum_mul]
    rw [ha, hπ.balance s', zero_mul]
  calc lam0 = ∑ s, ∑ a, lam0 * π s a := h1
    _ ≤ ∑ s, ∑ a, (pCostRate P p s a + ∑ s', dmpRate P s a s' * V s') * π s a :=
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_right (hB s a) (hπ.nonneg s a)
    _ = pdmpObj P p π := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← pdmpObj_def P p π, h2, add_zero]

private abbrev rsParams : DMPParams 2 where
  copies := ![1, 1]; failRate := ![1, 1]; repairRate := ![1, 1]; usageCost := ![1, 1]
  repairCost := ![10, 1]; failRate_pos i := by fin_cases i <;> norm_num
  repairRate_pos i := by fin_cases i <;> norm_num
private def rsMult : Fin 2 → ℝ := ![10, 1]
private lemma rsMult_pos (i : Fin 2) : 0 < rsMult i := by fin_cases i <;> norm_num [rsMult]
private noncomputable abbrev rsScaled : DMPParams 2 :=
  scaleComponentRates rsParams rsMult rsMult_pos

private def mkS11 (r₀ d₀ r₁ d₁ : ℕ) (h₀ : r₀ + d₀ ≤ 1 := by decide)
    (h₁ : r₁ + d₁ ≤ 1 := by decide) : DMPState ![1, 1] :=
  fun i ↦ match i with | ⟨0, _⟩ => ⟨r₀, d₀, h₀⟩ | ⟨1, _⟩ => ⟨r₁, d₁, h₁⟩
@[simp] private lemma mkS11_0 (r₀ d₀ r₁ d₁ h₀ h₁) : mkS11 r₀ d₀ r₁ d₁ h₀ h₁ 0 = ⟨r₀, d₀, h₀⟩ := rfl
@[simp] private lemma mkS11_1 (r₀ d₀ r₁ d₁ h₀ h₁) : mkS11 r₀ d₀ r₁ d₁ h₀ h₁ 1 = ⟨r₁, d₁, h₁⟩ := rfl
private abbrev s11HH := mkS11 0 0 0 0
private abbrev s11HR := mkS11 0 0 1 0
private abbrev s11HD := mkS11 0 0 0 1
private abbrev s11DH := mkS11 0 1 0 0
private abbrev s11DR := mkS11 0 1 1 0
private abbrev s11DD := mkS11 0 1 0 1
private abbrev s11RH := mkS11 1 0 0 0
private abbrev s11RR := mkS11 1 0 1 0
private abbrev s11RD := mkS11 1 0 0 1

private lemma s11_eq (u v : DMPState ![1, 1]) : u = v ↔ (u 0).repairing = (v 0).repairing ∧
    (u 0).damaged = (v 0).damaged ∧ (u 1).repairing = (v 1).repairing ∧
    (u 1).damaged = (v 1).damaged := ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩,
  fun ⟨_, _, _, _⟩ ↦ funext fun i ↦ by fin_cases i <;> [ext <;> assumption; ext <;> assumption]⟩

private lemma cs1_eq (c : CompState 1) :
    c = ⟨0, 0, by decide⟩ ∨ c = ⟨1, 0, by decide⟩ ∨ c = ⟨0, 1, by decide⟩ := by
  rcases c with ⟨r, d, h⟩
  match r, d with | 0, 0 | 1, 0 | 0, 1 => simp | 1, 1 | _ + 2, _ | _, _ + 2 => omega

private lemma s11_mem (s : DMPState ![1, 1]) :
    s ∈ ({s11HH, s11HR, s11HD, s11DH, s11DR, s11DD, s11RH, s11RR, s11RD} : Finset _) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, s11_eq, mkS11_0, mkS11_1]
  rcases cs1_eq (s 0) with h0 | h0 | h0 <;> rcases cs1_eq (s 1) with h1 | h1 | h1 <;> simp [h0, h1]

private lemma sum_s11 (f : DMPState ![1, 1] → ℝ) : ∑ s : DMPState ![1, 1], f s =
    f s11HH + f s11HR + f s11HD + f s11DH + f s11DR + f s11DD + f s11RH + f s11RR + f s11RD := by
  rw [show (Finset.univ : Finset (DMPState ![1, 1])) = {s11HH, s11HR, s11HD, s11DH, s11DR, s11DD,
    s11RH, s11RR, s11RD} from (Finset.eq_univ_iff_forall.mpr s11_mem).symm]
  repeat rw [Finset.sum_insert (by simp [s11_eq])]
  rw [Finset.sum_singleton]; ring

private lemma ucr_eq {P : DMPParams 2} (hc : P.usageCost = ![1, 1]) (v : DMPState P.copies) :
    usageCostRate P v = if 0 < (v 0).healthy ∨ 0 < (v 1).healthy then 1 else 0 := by
  rw [usageCostRate_def]
  have hc1 : ∀ i : Fin 2, P.usageCost i = 1 := fun i ↦ by rw [hc]; fin_cases i <;> rfl
  split_ifs with hH hv hv
  · refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ (hc1 i).ge)
    rcases hv with h | h <;> exact (Finset.inf'_le P.usageCost
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).trans (hc1 _).le
  · obtain ⟨i, hi⟩ := hH; fin_cases i <;> exact absurd (Finset.mem_filter.mp hi).2 (by simp_all)
  · exact absurd (hv.elim (fun h ↦ ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h⟩⟩)
      fun h ↦ ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, h⟩⟩) hH
  · rfl

private noncomputable def rsBias (s : DMPState ![1, 1]) : ℝ :=
  if (s 0).repairing = 0 ∧ (s 0).damaged = 0 ∧ (s 1).repairing = 0 ∧ (s 1).damaged = 0 then -15
  else if ((s 0).repairing = 0 ∧ (s 0).damaged = 1 ∧ (s 1).repairing = 0 ∧ (s 1).damaged = 0) ∨
      ((s 0).repairing = 1 ∧ (s 0).damaged = 0 ∧ (s 1).repairing = 0 ∧ (s 1).damaged = 0) then
    -92 / 10
  else if (s 0).repairing = 0 ∧ (s 0).damaged = 0 ∧ ((s 1).repairing = 0 ∧ (s 1).damaged = 1 ∨
      (s 1).repairing = 1 ∧ (s 1).damaged = 0) then -116 / 10 else 0

private lemma act_eq {M : Fin 2 → ℕ} {s : DMPState M} (a : FeasibleAction s) {x₀ x₁ : ℕ}
    (h0 : a.start 0 = x₀) (h1 : a.start 1 = x₁)
    (hx₀ : x₀ ≤ (s 0).damaged) (hx₁ : x₁ ≤ (s 1).damaged) :
    a = ⟨![x₀, x₁], fun i ↦ match i with | ⟨0, _⟩ => hx₀ | ⟨1, _⟩ => hx₁⟩ :=
  FeasibleAction.ext (funext fun i ↦ match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1)

private lemma rsParams_bellman (s : DMPState rsParams.copies) (a : FeasibleAction s) :
    (102 / 10 : ℝ) ≤ pCostRate rsParams 20 s a + ∑ s', dmpRate rsParams s a s' * rsBias s' := by
  rw [sum_dmpRate_mul]
  have hus : ∀ v : DMPState ![1, 1],
      usageCostRate rsParams v = if 0 < (v 0).healthy ∨ 0 < (v 1).healthy then 1 else 0 :=
    fun v ↦ ucr_eq (P := rsParams) rfl v
  have hs := s11_mem s; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · have ha0 := a.start_le 0; have ha1 := a.start_le 1
    have hc0 : a.start 0 = 0 ∨ a.start 0 = 1 := by simp [mkS11_0] at ha0; omega
    have hc1 : a.start 1 = 0 ∨ a.start 1 = 1 := by simp [mkS11_1] at ha1; omega
    rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1
    all_goals try (simp at ha0 ha1; omega)
    all_goals
      have hae := act_eq a h0 h1 (by simp) (by simp); clear ha0 ha1 h0 h1; subst hae
      simp only [pCostRate_def, opCostRate_def, hus, repairCostRate_def, failCostRate_def,
        Fin.sum_univ_two, Fin.forall_fin_two, Fin.isValue, rsBias, failStep_same, repairStep_same,
        failStep_ne _ _ (by decide : (0 : Fin 2) ≠ 1),
        failStep_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
        repairStep_ne _ _ (by decide : (0 : Fin 2) ≠ 1),
        repairStep_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
      simp only [CompState.fail_repairing, CompState.fail_damaged,
        CompState.completeRepair_repairing, CompState.completeRepair_damaged,
        postDecision_healthy, postDecision_repairing, postDecision_damaged]
      simp only [CompState.healthy_def, mkS11_0, mkS11_1, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

private def rsPolicy : DSPolicy ![1, 1] := fun s ↦
  ⟨fun i ↦ if i = 0 then (if (s 1).healthy = 0 then (s 0).damaged else 0) else (s 1).damaged,
    fun i ↦ by fin_cases i <;> [split_ifs with h0 h1 <;> [exact le_rfl; exact Nat.zero_le _;
      exact absurd rfl h0]; simp]⟩
@[simp] private lemma rsP0 (s : DMPState ![1, 1]) :
    (rsPolicy s).start 0 = if (s 1).healthy = 0 then (s 0).damaged else 0 := by simp [rsPolicy]
@[simp] private lemma rsP1 (s : DMPState ![1, 1]) :
    (rsPolicy s).start 1 = (s 1).damaged := by simp [rsPolicy]

private noncomputable def rsStatDist (s : DMPState ![1, 1]) : ℝ :=
  if s = s11HH then 121 / 2794 else if s = s11DH then 1210 / 2794
  else if s = s11HD then 11 / 2794 else if s = s11DD then 110 / 2794
  else if s = s11RH then 66 / 2794 else if s = s11RD then 6 / 2794
  else if s = s11HR then 660 / 2794 else if s = s11DR then 610 / 2794 else 0

private lemma s11_post_eq :
    postDecision s11HH (rsPolicy s11HH) = s11HH ∧ postDecision s11DH (rsPolicy s11DH) = s11DH ∧
    postDecision s11HD (rsPolicy s11HD) = s11HR ∧ postDecision s11HR (rsPolicy s11HR) = s11HR ∧
    postDecision s11DD (rsPolicy s11DD) = s11RR ∧ postDecision s11DR (rsPolicy s11DR) = s11RR ∧
    postDecision s11RH (rsPolicy s11RH) = s11RH ∧ postDecision s11RD (rsPolicy s11RD) = s11RR := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [s11_eq, postDecision_repairing, postDecision_damaged, rsP0, rsP1,
      CompState.healthy_def, mkS11_0, mkS11_1, Matrix.cons_val_zero, Matrix.cons_val_one]; decide

private lemma isDMPFeasible_rsScaled :
    IsDMPFeasible rsScaled (policyStateActionFreq rsPolicy rsStatDist) ∧
      pdmpObj rsScaled 20 (policyStateActionFreq rsPolicy rsStatDist) = 2355 / 254 := by
  let π' : StateActionFreq rsScaled := policyStateActionFreq rsPolicy rsStatDist
  refine ⟨isDMPFeasible_iff.mpr ⟨fun s a ↦ ?_, ?_, fun s' ↦ ?_⟩, ?_⟩
  · dsimp only [π']; rw [policyStateActionFreq_apply]; split_ifs
    · dsimp only [rsStatDist]; split_ifs <;> norm_num
    · exact le_rfl
  · rw [Finset.sum_congr rfl fun s _ ↦ show (∑ a, π' s a) = rsStatDist s from by
      simp only [π', policyStateActionFreq_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte],
      sum_s11]; simp only [rsStatDist, s11_eq, mkS11_0, mkS11_1]; norm_num
  · have h0 : (∑ s : DMPState rsScaled.copies, ∑ a : FeasibleAction s,
        dmpRate rsScaled s a s' * π' s a) =
          ∑ s, dmpRate rsScaled s (rsPolicy s) s' * rsStatDist s :=
      Finset.sum_congr rfl fun s _ ↦ by simp only [π', policyStateActionFreq_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hf0 : ∀ h, failStep s11HH 0 h = s11DH := (fun _ ↦ by simp [s11_eq, failStep_same])
    have hf1 : ∀ h, failStep s11HH 1 h = s11HD := (fun _ ↦ by simp [s11_eq, failStep_same])
    have hf2 : ∀ h, failStep s11DH 1 h = s11DD := (fun _ ↦ by simp [s11_eq, failStep_same])
    have hf3 : ∀ h, failStep s11HR 0 h = s11DR := (fun _ ↦ by simp [s11_eq, failStep_same])
    have hr1 : ∀ h, repairStep s11HR 1 h = s11HH := (fun _ ↦ by simp [s11_eq, repairStep_same])
    have hr2 : ∀ h, repairStep s11RR 0 h = s11HR := (fun _ ↦ by simp [s11_eq, repairStep_same])
    have hr3 : ∀ h, repairStep s11RR 1 h = s11RH := (fun _ ↦ by simp [s11_eq, repairStep_same])
    have hr4 : ∀ h, repairStep s11RH 0 h = s11HH := (fun _ ↦ by simp [s11_eq, repairStep_same])
    have hf4 : ∀ h, failStep s11RH 1 h = s11RD := (fun _ ↦ by simp [s11_eq, failStep_same])
    rw [h0, sum_s11, show rsStatDist s11RR = 0 by simp [rsStatDist, s11_eq], mul_zero]
    simp only [dmpRate_def, s11_post_eq, dmpTotalExitRate_def, dmpOffDiagRate_def, Fin.sum_univ_two]
    simp only [hf0, hf1, hf2, hf3, hr1, hr2, hr3, hr4, hf4, CompState.healthy_def, mkS11_0,
      mkS11_1, Matrix.cons_val_zero, Matrix.cons_val_one, rsMult]
    have hs' := s11_mem s'; simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [rsStatDist, s11_eq, mkS11_0, mkS11_1]; norm_num
  · have hsum : pdmpObj rsScaled 20 π' =
        ∑ s, pCostRate rsScaled 20 s (rsPolicy s) * rsStatDist s := by
      rw [pdmpObj_def]; exact Finset.sum_congr rfl fun s _ ↦ by simp only [π',
        policyStateActionFreq_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    have hus : ∀ v : DMPState ![1, 1], usageCostRate rsScaled v =
        if 0 < (v 0).healthy ∨ 0 < (v 1).healthy then 1 else 0 := fun v ↦ ucr_eq (P :=
          rsScaled) rfl v
    rw [hsum, sum_s11]; simp only [pCostRate_def, opCostRate_def, hus, repairCostRate_def,
      failCostRate_def, Fin.sum_univ_two, postDecision_repairing, rsP0, rsP1, rsStatDist, s11_eq,
      mkS11_0, mkS11_1]; simp only [s11_post_eq, CompState.healthy_def, mkS11_0, mkS11_1,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- **Section 4.4 Non-Proportional Rate-Scaling Witness**: scaling by `![10, 1]` preserves
`fullyActiveProb`, `fullyActiveFailProb`, and `bodopBiObjInt`, lowering `p-DMP` opt at `20`. -/
theorem exists_nonProportional_scaleComponentRates_changes_opt :
    ∃ (P : DMPParams 2) (m : Fin 2 → ℝ) (hm : ∀ i, 0 < m i) (p : ℝ),
      0 < p ∧ fullyActiveProb (scaleComponentRates P m hm) = fullyActiveProb P ∧
      fullyActiveFailProb (scaleComponentRates P m hm) = fullyActiveFailProb P ∧
      bodopBiObjInt (scaleComponentRates P m hm) = bodopBiObjInt P ∧
      pdmpObj (scaleComponentRates P m hm) p (pdmpOptFreq (scaleComponentRates P m hm) p) <
        pdmpObj P p (pdmpOptFreq P p) := by
  refine ⟨rsParams, rsMult, rsMult_pos, 20, by norm_num,
    fullyActiveProb_scaleComponentRates rsParams rsMult rsMult_pos,
    fullyActiveFailProb_scaleComponentRates rsParams rsMult rsMult_pos,
    funext (bodopBiObjInt_scaleComponentRates rsParams rsMult rsMult_pos), ?_⟩
  obtain ⟨hFeas', hObj'⟩ := isDMPFeasible_rsScaled
  have hUpper : pdmpObj rsScaled 20 (pdmpOptFreq rsScaled 20) ≤ 2355 / 254 :=
    hObj' ▸ (pdmpOptFreq_spec rsScaled 20).2 hFeas'
  have hLower := pdmpObj_ge_of_bias rsParams 20 (102 / 10) rsBias rsParams_bellman
    (pdmpOptFreq_spec rsParams 20).1
  linarith

/-! ### 4. Concrete Joint Non-Vacuity Witnesses (`N = 2`) -/

/-- Non-degenerate two-component witness instance with strictly increasing usage costs. -/
noncomputable def witness2Params : DMPParams 2 where
  copies := ![1, 1]; failRate := ![1, 1]; repairRate := ![1, 1]
  usageCost := ![1 / 4, 1 / 2]; repairCost := ![1 / 4, 1 / 4]
  failRate_pos i := by fin_cases i <;> norm_num
  repairRate_pos i := by fin_cases i <;> norm_num

/-- Knapsack constraint `x_0 + x_1 ≤ 2` for `witness2Params`. -/
noncomputable def witness2Knapsack : KnapsackConstraint 1 2 where
  A := !![1, 1]; b := ![2]
  A_nonneg j i := by fin_cases j; fin_cases i <;> norm_num
  b_nonneg j := by fin_cases j; norm_num

/-- Definitional equality for `witness2Params`. -/
lemma witness2Params_def : witness2Params = ⟨![1, 1], ![1, 1], ![1, 1], ![1 / 4, 1 / 2],
    ![1 / 4, 1 / 4], fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num⟩ := by dsimp only [witness2Params]

/-- Definitional equality for `witness2Knapsack`. -/
lemma witness2Knapsack_def : witness2Knapsack = ⟨!![1, 1], ![2],
    fun j i ↦ by fin_cases j; fin_cases i <;> norm_num,
    fun j ↦ by fin_cases j; norm_num⟩ := by dsimp only [witness2Knapsack]

private lemma w2_cp : witness2Params.copies = ![1, 1] := by rw [witness2Params_def]
private lemma w2_fp : fullyActiveFailProb witness2Params = ![1 / 2, 1 / 2] := by
  funext i; rw [fullyActiveFailProb_def, witness2Params_def]; fin_cases i <;> norm_num
private lemma w2_mono : Monotone witness2Params.usageCost := fun i j hij ↦ by
  rw [witness2Params_def]; fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | norm_num
private lemma w2_uc (k : Fin 2) : 0 ≤ witness2Params.usageCost k := by
  rw [witness2Params_def]; fin_cases k <;> norm_num
private lemma w2_rc (k : Fin 2) : 0 < witness2Params.repairCost k := by
  rw [witness2Params_def]; fin_cases k <;> norm_num
private lemma w2_last : dopLastUsageCost witness2Params = 1 / 2 := by
  rw [dopLastUsageCost_of_pos witness2Params (by decide), witness2Params_def]; rfl
private lemma f0_lt : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
private lemma f1_lt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide

private lemma witness2_edopG_min :
    IsEDOPGFeasible witness2Params witness2Knapsack (Real.log (1 / 2)) ![1, 0] ∧
      IsMinOn (edopGObj witness2Params (1 / 10))
        {d | IsEDOPGFeasible witness2Params witness2Knapsack (Real.log (1 / 2)) d} ![1, 0] := by
  have hfdop : ∀ d : Fin 2 → ℕ, fdopObj witness2Params d =
      ((d 0 : ℝ) + (d 1 : ℝ)) * Real.log (1 / 2) := fun d ↦ by
    rw [fdopObj_def, w2_fp, Fin.sum_univ_two]; simp; ring
  have hev : ∀ d : Fin 2 → ℕ, edopGObj witness2Params (1 / 10) d = ((d 0 : ℝ) + (d 1 : ℝ)) / 8 +
      (1 - (1 / 2 : ℝ) ^ d 0) / 4 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ d 1) * (1 / 2 : ℝ) ^ d 0 +
      (11 / 20 : ℝ) * ((1 / 2 : ℝ) ^ d 0 * (1 / 2 : ℝ) ^ d 1) := fun d ↦ by
    rw [edopGObj_def, bodopOpObjInt_def, bodopFailObjInt_def, w2_fp, w2_last]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, f0_lt, f1_lt, Finset.prod_empty,
      Finset.prod_singleton, witness2Params_def, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hlog_neg : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  refine ⟨isEDOPGFeasible_iff.mpr ⟨(by
    rw [KnapsackConstraint.satisfies_iff]; intro j; fin_cases j
    simp [witness2Knapsack_def, Fin.sum_univ_two]), (by rw [hfdop]; norm_num)⟩, fun d hd ↦ ?_⟩
  rw [Set.mem_ofPred, isEDOPGFeasible_iff, KnapsackConstraint.satisfies_iff, hfdop] at hd
  have hsum_le : d 0 + d 1 ≤ 2 := by exact_mod_cast
    (by simpa [witness2Knapsack_def, Fin.sum_univ_two] using hd.1 0 : (d 0 : ℝ) + (d 1 : ℝ) ≤ 2)
  have hsum_pos : 0 < d 0 + d 1 := by
    by_contra h0
    have hz : (d 0 : ℝ) + (d 1 : ℝ) = 0 := by exact_mod_cast (by omega : d 0 + d 1 = 0)
    rw [hz, zero_mul] at hd; linarith [hd.2]
  change edopGObj witness2Params (1 / 10) ![1, 0] ≤ edopGObj witness2Params (1 / 10) d
  rw [hev, hev]
  have hd_cases : (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) ∨ (d 0 = 2 ∧ d 1 = 0) ∨
      (d 0 = 1 ∧ d 1 = 1) ∨ (d 0 = 0 ∧ d 1 = 2) := by omega
  rcases hd_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0,
    h1] <;> norm_num

/-- Joint non-vacuity witness for `isMinOn_edopObjBin_iff_isMinOn_probChainObj` and
`eq_canonicalProbChain_of_isMinOn` on `witness2Params`. -/
theorem witness_probChain_equiv_and_canonical :
    let P := witness2Params; let kc := witness2Knapsack
    let δ : ℝ := 1 / 10; let ε : ℝ := Real.log (1 / 2)
    let xStar : BinaryDesign P.copies := dopCanonicalBin (M := P.copies) ![1, 0]
    let solStar := canonicalProbChainSol P xStar
    0 < δ ∧ Monotone P.usageCost ∧ (∀ i, 0 ≤ P.usageCost i) ∧ 0 < dopLastUsageCost P ∧
    dopCopyCount xStar ≠ 0 ∧ IsEDOPBinFeasible P kc ε xStar ∧
    IsMinOn (edopObjBin P δ) {x' | IsEDOPBinFeasible P kc ε x'} xStar ∧
    IsProbChainFeasible P kc ε solStar ∧
    IsMinOn (probChainObj P δ) {sol | IsProbChainFeasible P kc ε sol} solStar ∧
    (∀ sol, IsProbChainFeasible P kc ε sol →
      IsMinOn (probChainObj P δ) {s | IsProbChainFeasible P kc ε s} sol →
      sol.z = canonicalProbChainZ P sol.x ∧ sol.y = canonicalProbChainY P sol.x) := by
  dsimp only; set xStar := dopCanonicalBin (M := witness2Params.copies) ![1, 0]
  have hcnt : dopCopyCount xStar = ![1, 0] :=
    dopCopyCount_dopCanonicalBin fun i ↦ by rw [w2_cp]; fin_cases i <;> decide
  obtain ⟨hdFeas, hdMin⟩ := witness2_edopG_min
  have hxFeas : IsEDOPBinFeasible witness2Params witness2Knapsack (Real.log (1 / 2)) xStar :=
    isEDOPBinFeasible_iff.mpr ⟨isDOPSymmetryBroken_dopCanonicalBin _,
      hcnt ▸ (isEDOPGFeasible_iff.mp hdFeas).1, hcnt ▸ (isEDOPGFeasible_iff.mp hdFeas).2⟩
  have hxMin : IsMinOn (edopObjBin witness2Params (1 / 10))
      {x' | IsEDOPBinFeasible witness2Params witness2Knapsack (Real.log (1 / 2)) x'} xStar := by
    intro x' hx'; have hx'm := isEDOPBinFeasible_iff.mp hx'
    change edopObjBin witness2Params (1 / 10) xStar ≤ edopObjBin witness2Params (1 / 10) x'
    rw [edopObjBin_eq_edopGObj, edopObjBin_eq_edopGObj, hcnt]
    exact hdMin (isEDOPGFeasible_iff.mpr ⟨hx'm.2.1, hx'm.2.2⟩)
  have hpc := (isMinOn_edopObjBin_iff_isMinOn_probChainObj witness2Params witness2Knapsack
    w2_mono (by norm_num) w2_uc xStar).mp ⟨hxFeas, hxMin⟩
  refine ⟨by norm_num, w2_mono, w2_uc, by rw [w2_last]; norm_num, fun h ↦ absurd (congrFun
    (hcnt.symm.trans h) 0) (by decide), hxFeas, hxMin, hpc.1, hpc.2, fun sol hsol hmin ↦
    eq_canonicalProbChain_of_isMinOn witness2Params witness2Knapsack w2_mono (by norm_num) w2_uc
      (fun _ ↦ by rw [w2_last]; norm_num) hsol hmin⟩

/-- Joint non-vacuity witness for `edopG_optimal_le_tighterCopyBound` and
`singleTypeContObj_int_min_mem_floor_ceil` on `witness2Params`. -/
theorem witness_edopG_tighterCopyBound_and_singleTypeMin :
    let P := witness2Params; let kc := witness2Knapsack
    let δ : ℝ := 1 / 10; let ε : ℝ := Real.log (1 / 2)
    Monotone P.usageCost ∧ (∀ k, 0 ≤ P.usageCost k) ∧ (∀ k, 0 < P.repairCost k) ∧ 0 ≤ δ ∧
    (∀ i, P.usageCost i < (1 + δ) * dopLastUsageCost P) ∧ IsEDOPGFeasible P kc ε ![1, 0] ∧
    (∀ i, (![1, 0] : Fin 2 → ℕ) i ≤ tighterCopyBound P kc δ ε i) ∧
    (∀ i, ∃ k : ℤ, (k = ⌊singleTypeOptReal P δ i⌋ ∨ k = ⌈singleTypeOptReal P δ i⌉) ∧
      IsMinOn (fun m : ℤ ↦ singleTypeContObj P δ i (m : ℝ)) Set.univ k) := by
  dsimp only; have hc_lt : ∀ i : Fin 2, witness2Params.usageCost i <
      (1 + 1 / 10) * dopLastUsageCost witness2Params := fun i ↦ by
    rw [w2_last, witness2Params_def]; fin_cases i <;> norm_num
  obtain ⟨hdFeas, hdMin⟩ := witness2_edopG_min
  refine ⟨w2_mono, w2_uc, w2_rc, by norm_num, hc_lt, hdFeas,
    edopG_optimal_le_tighterCopyBound witness2Params witness2Knapsack w2_mono w2_uc w2_rc
      (by norm_num) hdFeas hdMin, fun i ↦ ?_⟩
  obtain ⟨k, _, hk_min⟩ := singleTypeContObj_exists_int_min_floor_ceil
    witness2Params (1 / 10) i (hc_lt i) (w2_rc i)
  exact ⟨k, singleTypeContObj_int_min_mem_floor_ceil witness2Params (1 / 10) i
    (hc_lt i) (w2_rc i) hk_min, hk_min⟩

/-- Joint non-vacuity witness on `witness2Params` at `p = 1` for `pdmp_optimal_isEfficient` and
`piddmp_optimal_isEfficient` with nontrivial optimal design. -/
theorem witness_pdmp_and_piddmp_efficient :
    let P := witness2Params; let kc := witness2Knapsack; let πDMP := pdmpOptFreq P 1
    IsDMPFeasible P πDMP ∧ Multiobjective.IsEfficient {π | IsDMPFeasible P π} (bodmpBiObj P) πDMP ∧
    pdmpObj P 1 πDMP < 1 ∧ ∃ (πStar : StateActionFreq P) (xStar : BinaryDesign P.copies),
      IsIDDMPFeasible P kc πStar xStar ∧ Multiobjective.IsEfficient
        {z : StateActionFreq P × BinaryDesign P.copies | IsIDDMPFeasible P kc z.1 z.2}
        (fun z ↦ bodmpBiObj P z.1) (πStar, xStar) ∧ xStar.copyCount ≠ 0 := by
  dsimp only; have hDMP := pdmpOptFreq_spec witness2Params 1
  have hDMPObj : pdmpObj witness2Params 1 (pdmpOptFreq witness2Params 1) < 1 := by
    have hle := hDMP.2 (isDMPFeasible_fullyActive witness2Params)
    have hfa : pdmpObj witness2Params 1 (fullyActiveFreq witness2Params) = 3 / 4 := by
      rw [pdmpObj_eq, bodmpOpObj_fullyActive witness2Params w2_mono, bodmpFailObj_fullyActive
        witness2Params, bodopOpObjInt_def, bodopFailObjInt_def, w2_fp]
      simp_rw [Fin.sum_univ_two, Fin.prod_univ_two]; rw [f0_lt, f1_lt]; simp [witness2Params_def]
      norm_num
    change pdmpObj witness2Params 1 (pdmpOptFreq witness2Params 1) ≤ _ at hle; linarith
  obtain ⟨πStar, xStar, hFeas, hMin⟩ := exists_piddmpOptFreq witness2Params witness2Knapsack 1
  have hxNe : xStar.copyCount ≠ 0 := by
    intro h0; let d10 : Fin 2 → ℕ := ![1, 0]
    have hd10 : ∀ i, d10 i ≤ witness2Params.copies i :=
      fun i ↦ by rw [w2_cp]; fin_cases i <;> decide
    obtain ⟨hID10, hBi10⟩ := isIDDMPFeasible_lift_fullyActive witness2Params witness2Knapsack hd10
      (by rw [KnapsackConstraint.satisfies_iff]; intro j; fin_cases j; simp [witness2Knapsack_def,
        d10, Fin.sum_univ_two]) w2_mono
    let π10 := liftStateActionFreq (P₁ := witness2Params.withCopies d10) (P₂ := witness2Params)
      hd10 (fullyActiveFreq (witness2Params.withCopies d10))
    have hmin10 : pdmpObj witness2Params 1 πStar ≤ pdmpObj witness2Params 1 π10 :=
      hMin (a := (π10, dopCanonicalBin (M := witness2Params.copies) d10)) hID10
    have hpdmp10 : pdmpObj witness2Params 1 π10 = 3 / 4 := by
      rw [pdmpObj_eq, ← bodmpBiObj_zero, ← bodmpBiObj_one, hBi10, bodopBiObjInt_zero,
        bodopBiObjInt_one, bodopOpObjInt_def, bodopFailObjInt_def, w2_fp]
      simp_rw [Fin.sum_univ_two, Fin.prod_univ_two]; rw [f0_lt, f1_lt]
      simp [witness2Params_def, d10]; norm_num
    have hge1 : 1 ≤ pdmpObj witness2Params 1 πStar := by
      obtain ⟨_, _, π₁, hπ₁, hEq⟩ := (isIDDMPFeasible_iff_exists_lift _ _ _ _).mp hFeas
      have hop : 0 ≤ bodmpOpObj witness2Params πStar := by
        rw [bodmpOpObj_def]; refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
          mul_nonneg ?_ ((isIDDMPFeasible_iff.mp hFeas).1.nonneg s a)
        rw [opCostRate_def]; refine add_nonneg ?_ ?_
        · rw [usageCostRate_def]; split_ifs
          · exact (Finset.le_inf'_iff _ _).mpr fun i _ ↦ w2_uc i
          · exact le_rfl
        · rw [repairCostRate_def]
          exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (w2_rc i).le (Nat.cast_nonneg _)
      have hfail : bodmpFailObj witness2Params πStar = 1 := by
        rw [hEq, bodmpFailObj_liftStateActionFreq, bodmpFailObj_def]
        have hfc : ∀ s (a : FeasibleAction s),
            failCostRate (witness2Params.withCopies xStar.copyCount) s a = 1 := fun s a ↦ by
          rw [failCostRate_def]; split_ifs with hf; · rfl
          exfalso; apply hf; intro i; have := (postDecision s a i).healthy_add_repairing_add_damaged
          have hc : (witness2Params.withCopies xStar.copyCount).copies i = 0 := by
            simp [congrFun h0 i]
          omega
        simp_rw [hfc, one_mul, hπ₁.sum_eq_one]
      rw [pdmpObj_eq, one_mul, hfail]; linarith
    linarith
  exact ⟨hDMP.1, pdmpOptFreq_isEfficient witness2Params zero_lt_one, hDMPObj, πStar, xStar, hFeas,
    piddmp_optimal_isEfficient witness2Params witness2Knapsack zero_lt_one hFeas hMin, hxNe⟩

/-- Joint non-vacuity witness for `critical_component_emulated_by_fullyActive` on
`witness2Params`. -/
theorem witness_critical_component_emulated :
    let P := witness2Params; let kc := witness2Knapsack; let d : Fin 2 → ℕ := ![1, 0]
    let x : BinaryDesign P.copies := dopCanonicalBin (M := P.copies) ![1, 1]
    have hdP : ∀ i, d i ≤ P.copies i := fun i ↦ by rw [w2_cp]; fin_cases i <;> decide
    let πLift := liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hdP
      (fullyActiveFreq (P.withCopies d))
    IsIDDMPFeasible P kc πLift (dopCanonicalBin (M := P.copies) d) ∧
      IsIDDMPFeasible P kc πLift x ∧ bodmpBiObj P πLift = bodopBiObjInt P d := by
  dsimp only
  let x : BinaryDesign witness2Params.copies :=
    dopCanonicalBin (M := witness2Params.copies) ![1, 1]
  have hcnt : x.copyCount = ![1, 1] := by
    rw [← dopCopyCount_eq_copyCount]; exact dopCopyCount_dopCanonicalBin fun _ ↦ by rw [w2_cp]
  have hkc : witness2Knapsack.Satisfies x.copyCount := by
    rw [KnapsackConstraint.satisfies_iff]; intro j; fin_cases j; rw [hcnt]
    simp [witness2Knapsack_def, Fin.sum_univ_two]; norm_num
  exact critical_component_emulated_by_fullyActive witness2Params witness2Knapsack x
    ((isDOPSymmetryBroken_iff_binaryDesign _).mp (isDOPSymmetryBroken_dopCanonicalBin _))
    hkc (fun i ↦ by rw [hcnt]; fin_cases i <;> decide) w2_mono

/-- Joint non-vacuity witness for `dopFeasibleFinset_eq_satisfies_of_knapBound` on `6-20`, and
for `sp1Loop_head_mem`, `sp1Loop_isEfficient`, `appAlgorithm_isEfficient`, and
`appPopulationList_isIDDMPFeasible` on `witness2Params`. -/
theorem witness_sp1_app_and_knapBound :
    (∀ i : Fin 4, ∃ j : Fin 2, 0 < instance6_20Knapsack.A j i ∧
      Nat.floor (instance6_20Knapsack.b j / instance6_20Knapsack.A j i) ≤
        instance6_20Base.copies i) ∧
    (dopFeasibleFinset instance6_20Base instance6_20Knapsack : Set (Fin 4 → ℕ)) =
      {d | instance6_20Knapsack.Satisfies d} ∧
    IsMinOn (fdopObj instance6_20Base) {d | instance6_20Knapsack.Satisfies d}
      (fdopOptDesign instance6_20Base instance6_20Knapsack) ∧
    fdopObj witness2Params (fdopOptDesign witness2Params witness2Knapsack) < 0 ∧
    (edopSolve witness2Params witness2Knapsack (1 / 10) 0 ∈
        sp1Loop witness2Params witness2Knapsack (1 / 10) (-1) 0 ∧
      1 ≤ (sp1Loop witness2Params witness2Knapsack (1 / 10) (-1) 0).length) ∧
    Multiobjective.IsEfficient (dopFeasibleFinset witness2Params witness2Knapsack : Set (Fin 2 → ℕ))
      (bodopBiObjInt witness2Params) (edopSolve witness2Params witness2Knapsack (1 / 10) 0).2.2 ∧
    appAlgorithm witness2Params witness2Knapsack (1 / 10) (-1) 0 1 2 2 ≠ [] ∧
    (∀ sol ∈ appAlgorithm witness2Params witness2Knapsack (1 / 10) (-1) 0 1 2 2,
      ∃ (π : StateActionFreq witness2Params) (x : BinaryDesign witness2Params.copies),
        IsIDDMPFeasible witness2Params witness2Knapsack π x ∧
        bodmpBiObj witness2Params π = sol.biObj ∧ Multiobjective.IsEfficient
          {x | x ∈ appPopulationList witness2Params witness2Knapsack (1 / 10) (-1) 0 1 2 2}
          APPSolution.biObj sol) := by
  have h620 : ∀ i : Fin 4, ∃ j : Fin 2, 0 < instance6_20Knapsack.A j i ∧
      Nat.floor (instance6_20Knapsack.b j / instance6_20Knapsack.A j i) ≤
        instance6_20Base.copies i := fun i ↦ ⟨1,
    by rw [instance6_20Knapsack_A]; fin_cases i <;> norm_num,
    by rw [instance6_20Knapsack_A, instance6_20Knapsack_b, instance6_20Base_copies]
       fin_cases i <;> norm_num⟩
  have h620_eq := dopFeasibleFinset_eq_satisfies_of_knapBound
    instance6_20Base instance6_20Knapsack h620
  have h11 : (![1, 1] : Fin 2 → ℕ) ∈ dopFeasibleFinset witness2Params witness2Knapsack := by
    rw [mem_dopFeasibleFinset_iff, KnapsackConstraint.satisfies_iff]
    exact ⟨fun _ ↦ by rw [w2_cp],
      fun j ↦ by fin_cases j; simp [witness2Knapsack_def, Fin.sum_univ_two]; norm_num⟩
  have hlt0 : fdopObj witness2Params (fdopOptDesign witness2Params witness2Knapsack) < 0 := by
    have hle := isMinOn_fdopOptDesign witness2Params witness2Knapsack h11
    have hf11 : fdopObj witness2Params ![1, 1] = 2 * Real.log (1 / 2) := by
      rw [fdopObj_def, w2_fp, Fin.sum_univ_two]; simp; ring
    have hlog := Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    change fdopObj witness2Params _ ≤ fdopObj witness2Params ![1, 1] at hle; linarith
  have hhead := sp1Loop_head_mem witness2Params witness2Knapsack (1 / 10) hlt0
    (by norm_num : (-1 : ℝ) < 0)
  have haug : 0 < (1 + (1 / 10 : ℝ)) * dopLastUsageCost witness2Params := by
    rw [w2_last]; norm_num
  refine ⟨h620, h620_eq.2.1, h620_eq.2.2.1, hlt0, hhead,
    sp1Loop_isEfficient witness2Params witness2Knapsack haug hhead.1,
    appAlgorithm_ne_nil witness2Params witness2Knapsack (1 / 10) (-1) 0 1 2 (by decide),
    fun sol hsol ↦ ?_⟩
  obtain ⟨hm, _, heff⟩ :=
    appAlgorithm_isEfficient witness2Params witness2Knapsack (1 / 10) (-1) 0 1 2 2 hsol
  obtain ⟨π, x, hID, hbi⟩ := appPopulationList_isIDDMPFeasible witness2Params witness2Knapsack
    w2_mono (1 / 10) (-1) 0 1 2 (by norm_num) (by norm_num) 2 hm
  exact ⟨π, x, hID, hbi, heff⟩

end Papers.arxiv_2504_12944

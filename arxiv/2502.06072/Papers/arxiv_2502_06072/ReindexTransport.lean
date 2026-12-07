module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangcheng Zhang, Yige Hong, Weina Wang,
   "Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs",
   arXiv:2502.06072 (v6), https://arxiv.org/abs/2502.06072v6. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06072.IDReassignment
import TauCeti.Probability.Kernel.IonescuTulcea.Traj

/-!
# Policy and Trajectory Law Transport Under Arm Reindexing

This module transports history-dependent and stationary policies, trajectory path laws,
finite-horizon average rewards, long-run average rewards, and optimal average rewards between an
$N$-armed WCMDP `M` and its coordinate-permuted WCMDP `M.reindex σ`.

## Main declarations

* `Papers.arxiv_2502_06072.HistoryPolicy.unreindex`,
  `Papers.arxiv_2502_06072.StationaryPolicy.unreindex`,
  `Papers.arxiv_2502_06072.HistoryPolicy.reindex`: policy conjugation across arm permutations.
* `Papers.arxiv_2502_06072.WCMDP.pathLaw_unreindex`,
  `Papers.arxiv_2502_06072.WCMDP.finiteHorizonAvgReward_unreindex`,
  `Papers.arxiv_2502_06072.WCMDP.avgReward_unreindex`,
  `Papers.arxiv_2502_06072.WCMDP.optimalAvgReward_reindex`: trajectory law pushforward and
  invariance of average rewards and optimal values under ID reassignment.

## Source correspondence

Formalizes the coordinate convention in Section 3 (`arXiv:2502.06072v6`, "In the remainder of
this paper, we use the reassigned IDs to refer to arms"), linking policies on the reassigned WCMDP
back to the original WCMDP `M`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2502_06072

section PolicyTransport

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Coordinate-reindexing equivalence on profiles `Fin N → α`. -/
def permProfileEquiv {α : Type*} {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Fin N → α) ≃ (Fin N → α) where
  toFun x i := x (σ i)
  invFun y i := y (σ.symm i)
  left_inv x := funext fun i ↦ congrArg x (σ.apply_symm_apply i)
  right_inv y := funext fun i ↦ congrArg y (σ.symm_apply_apply i)

@[simp]
lemma permProfileEquiv_apply {α : Type*} {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → α) :
    permProfileEquiv σ x = fun i ↦ x (σ i) := rfl

lemma permProfileEquiv_measurable {α : Type*} [MeasurableSpace α] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) :
    Measurable (permProfileEquiv (α := α) σ) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)

/-- Coordinate-reindexing equivalence on state-action pairs `(Fin N → S) × (Fin N → A)`. -/
def permPairEquiv {S A : Type*} {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ((Fin N → S) × (Fin N → A)) ≃ ((Fin N → S) × (Fin N → A)) :=
  Equiv.prodCongr (permProfileEquiv σ) (permProfileEquiv σ)

lemma permPairEquiv_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Measurable (permPairEquiv (S := S) (A := A) σ) :=
  (permProfileEquiv_measurable σ).comp measurable_fst |>.prodMk
    ((permProfileEquiv_measurable σ).comp measurable_snd)

/-- Conjugate a history-dependent policy `π'` on `M.reindex σ` back to a feasible policy on `M`. -/
noncomputable def HistoryPolicy.unreindex {M : WCMDP S A N K} {σ : Equiv.Perm (Fin N)}
    (π' : HistoryPolicy (M.reindex σ)) : HistoryPolicy M where
  actionPMF t h s :=
    (π'.actionPMF t
      (fun u ↦ (permProfileEquiv σ (h u).1, permProfileEquiv σ (h u).2))
      (permProfileEquiv σ s)).map (permProfileEquiv σ.symm)
  feasible t h s a ha k := by
    rw [PMF.support_map, Set.mem_image] at ha
    rcases ha with ⟨a', ha', rfl⟩
    have hfeas := π'.feasible t _ _ a' ha' k
    simp only [WCMDP.reindex_cost, permProfileEquiv_apply] at hfeas ⊢
    have hsum : (∑ i : Fin N, M.cost k i (s i) (a' (σ.symm i))) =
        ∑ i : Fin N, M.cost k (σ i) (s (σ i)) (a' i) := by
      have h1 := Equiv.sum_comp σ fun i ↦ M.cost k i (s i) (a' (σ.symm i))
      exact (by simpa [σ.symm_apply_apply] using h1 :
        (∑ x : Fin N, M.cost k (σ x) (s (σ x)) (a' x)) =
          ∑ i : Fin N, M.cost k i (s i) (a' (σ.symm i))).symm
    exact hsum ▸ hfeas

/-- Conjugate a stationary policy `π'` on `M.reindex σ` back to a stationary policy on `M`. -/
noncomputable def StationaryPolicy.unreindex {M : WCMDP S A N K} {σ : Equiv.Perm (Fin N)}
    (π' : StationaryPolicy (M.reindex σ)) : StationaryPolicy M where
  actionPMF s := (π'.actionPMF (permProfileEquiv σ s)).map (permProfileEquiv σ.symm)
  feasible s a ha k := by
    rw [PMF.support_map, Set.mem_image] at ha
    rcases ha with ⟨a', ha', rfl⟩
    have hfeas := π'.feasible _ a' ha' k
    simp only [WCMDP.reindex_cost, permProfileEquiv_apply] at hfeas ⊢
    have hsum : (∑ i : Fin N, M.cost k i (s i) (a' (σ.symm i))) =
        ∑ i : Fin N, M.cost k (σ i) (s (σ i)) (a' i) := by
      have h1 := Equiv.sum_comp σ fun i ↦ M.cost k i (s i) (a' (σ.symm i))
      exact (by simpa [σ.symm_apply_apply] using h1 :
        (∑ x : Fin N, M.cost k (σ x) (s (σ x)) (a' x)) =
          ∑ i : Fin N, M.cost k i (s i) (a' (σ.symm i))).symm
    exact hsum ▸ hfeas

lemma StationaryPolicy.unreindex_toHistoryPolicy {M : WCMDP S A N K} {σ : Equiv.Perm (Fin N)}
    (π' : StationaryPolicy (M.reindex σ)) :
    (π'.unreindex).toHistoryPolicy = (π'.toHistoryPolicy).unreindex := rfl

/-- Transport a history-dependent policy `π` on `M` forward to `M.reindex σ`. -/
noncomputable def HistoryPolicy.reindex {M : WCMDP S A N K} (π : HistoryPolicy M)
    (σ : Equiv.Perm (Fin N)) : HistoryPolicy (M.reindex σ) where
  actionPMF t h s :=
    (π.actionPMF t
      (fun u ↦ (permProfileEquiv σ.symm (h u).1, permProfileEquiv σ.symm (h u).2))
      (permProfileEquiv σ.symm s)).map (permProfileEquiv σ)
  feasible t h s a ha k := by
    rw [PMF.support_map, Set.mem_image] at ha
    rcases ha with ⟨a', ha', rfl⟩
    have hfeas := π.feasible t _ _ a' ha' k
    simp only [WCMDP.reindex_cost, permProfileEquiv_apply] at hfeas ⊢
    have hsum : (∑ i : Fin N, M.cost k (σ i) (s i) (a' (σ i))) =
        ∑ i : Fin N, M.cost k i (s (σ.symm i)) (a' i) := by
      have h1 := Equiv.sum_comp σ fun i ↦ M.cost k i (s (σ.symm i)) (a' i)
      exact (by simpa [σ.symm_apply_apply] using h1 :
        (∑ x : Fin N, M.cost k (σ x) (s x) (a' (σ x))) =
          ∑ i : Fin N, M.cost k i (s (σ.symm i)) (a' i))
    exact hsum ▸ hfeas

namespace WCMDP

/-- Coordinate-reindexing map on infinite paths `ℕ → (Fin N → S) × (Fin N → A)`. -/
def pathReindex {S A : Type*} {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (ℕ → (Fin N → S) × (Fin N → A)) → (ℕ → (Fin N → S) × (Fin N → A)) :=
  fun ω t ↦ permPairEquiv σ (ω t)

private lemma measurable_pathReindex {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Measurable (pathReindex (S := S) (A := A) σ) :=
  Measurable.of_eval fun t ↦ (permPairEquiv_measurable σ).comp (measurable_pi_apply t)

private lemma nextStatePMF_reindex (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N))
    (s : Fin N → S) (a : Fin N → A) :
    (M.nextStatePMF s a).map (permProfileEquiv σ) =
      (M.reindex σ).nextStatePMF (permProfileEquiv σ s) (permProfileEquiv σ a) := by
  ext s'
  rw [PMF.map_apply, tsum_fintype,
    Finset.sum_eq_single (permProfileEquiv σ.symm s')
      (fun u _ hu ↦ by
        simp only [ite_eq_right_iff]
        intro heq; exfalso; apply hu
        exact (((permProfileEquiv σ).symm_apply_eq (x := s') (y := u)).mpr heq).symm)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  split_ifs with heq
  · simp only [nextStatePMF_apply, reindex_kernel, permProfileEquiv_apply]
    have hprod := (Equiv.prod_comp σ
      fun i ↦ ENNReal.ofReal (M.kernel i (s i) (a i) (s' (σ.symm i)))).symm
    simpa [σ.symm_apply_apply] using hprod
  · exact absurd ((permProfileEquiv σ).apply_symm_apply s').symm heq

private lemma initPMF_unreindex_map (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N))
    (π' : HistoryPolicy (M.reindex σ)) (s₀ : Fin N → S) :
    (((π'.unreindex).actionPMF 0 Fin.elim0 s₀).map (fun a₀ ↦ (s₀, a₀))).map
        (permPairEquiv σ) =
      (π'.actionPMF 0 Fin.elim0 (permProfileEquiv σ s₀)).map
        (fun a₀ ↦ (permProfileEquiv σ s₀, a₀)) := by
  dsimp only [HistoryPolicy.unreindex]
  have hpi : (fun u : Fin 0 ↦
      (permProfileEquiv σ ((Fin.elim0 u : (Fin N → S) × (Fin N → A)).1),
        permProfileEquiv σ ((Fin.elim0 u : (Fin N → S) × (Fin N → A)).2))) =
      Fin.elim0 := funext fun u ↦ Fin.elim0 u
  rw [hpi, PMF.map_comp, PMF.map_comp]
  congr 1
  funext a₀
  simp [permPairEquiv, permProfileEquiv]

private lemma stepPMF_unreindex_map (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N))
    (π' : HistoryPolicy (M.reindex σ)) (t : ℕ)
    (h : Finset.Iic t → (Fin N → S) × (Fin N → A)) :
    (let last := h ⟨t, Finset.mem_Iic.2 le_rfl⟩
     let hist : Fin (t + 1) → (Fin N → S) × (Fin N → A) :=
       fun k ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩
     (M.nextStatePMF last.1 last.2).bind fun s' ↦
       ((π'.unreindex).actionPMF (t + 1) hist s').map fun a' ↦ (s', a')).map
        (permPairEquiv σ) =
      let h' : Finset.Iic t → (Fin N → S) × (Fin N → A) :=
        fun k ↦ permPairEquiv σ (h k)
      let last' := h' ⟨t, Finset.mem_Iic.2 le_rfl⟩
      let hist' : Fin (t + 1) → (Fin N → S) × (Fin N → A) :=
        fun k ↦ h' ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩
      ((M.reindex σ).nextStatePMF last'.1 last'.2).bind fun s' ↦
        (π'.actionPMF (t + 1) hist' s').map fun a' ↦ (s', a') := by
  dsimp only
  rw [PMF.map_bind]
  have hsub : ∀ s' : Fin N → S,
      PMF.map (permPairEquiv σ)
        (((π'.unreindex).actionPMF (t + 1)
          (fun k : Fin (t + 1) ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩) s').map
            (fun a' ↦ (s', a'))) =
      (π'.actionPMF (t + 1)
        (fun k : Fin (t + 1) ↦ permPairEquiv σ (h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩))
        (permProfileEquiv σ s')).map (fun a₁ ↦ (permProfileEquiv σ s', a₁)) := fun s' ↦ by
    dsimp only [HistoryPolicy.unreindex]
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext a₀
    simp [permPairEquiv, permProfileEquiv]
  change (M.nextStatePMF (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
      (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).2).bind
    (fun s' ↦ PMF.map (permPairEquiv σ)
      (((π'.unreindex).actionPMF (t + 1)
        (fun k : Fin (t + 1) ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩) s').map
          (fun a' ↦ (s', a')))) = _
  simp_rw [hsub]
  have hbm := (PMF.bind_map
    (M.nextStatePMF (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).1 (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).2)
    (permProfileEquiv σ)
    (fun s' ↦ (π'.actionPMF (t + 1)
      (fun k : Fin (t + 1) ↦ permPairEquiv σ (h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩))
      s').map (fun a₁ ↦ (s', a₁)))).symm
  refine hbm.trans ?_
  rw [nextStatePMF_reindex]
  rfl

private def prefixReindex {S A : Type*} {N : ℕ} (σ : Equiv.Perm (Fin N)) (n : ℕ) :
    (Finset.Iic n → (Fin N → S) × (Fin N → A)) →
      (Finset.Iic n → (Fin N → S) × (Fin N → A)) :=
  fun h k ↦ permPairEquiv σ (h k)

private lemma measurable_prefixReindex {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {N : ℕ} (σ : Equiv.Perm (Fin N)) (n : ℕ) :
    Measurable (prefixReindex (S := S) (A := A) σ n) :=
  Measurable.of_eval fun k ↦ (permPairEquiv_measurable σ).comp (measurable_pi_apply k)

private lemma measure_eq_of_map_frestrictLe {α : Type*} [MeasurableSpace α]
    (μ ν : Measure (ℕ → α)) [IsFiniteMeasure μ] (huniv : μ Set.univ = ν Set.univ)
    (h : ∀ n : ℕ, μ.map (frestrictLe n) = ν.map (frestrictLe n)) : μ = ν := by
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders fun _ : ℕ ↦ α)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs ↦ ?_) huniv
  obtain ⟨N, S, mS, rfl⟩ : ∃ N S, MeasurableSet S ∧ s = cylinder (Finset.Iic N) S := by
    simpa [measurableCylinders_nat] using hs
  have hcyl : cylinder (Finset.Iic N) S = frestrictLe (π := fun _ : ℕ ↦ α) N ⁻¹' S := rfl
  rw [hcyl, ← Measure.map_apply (measurable_frestrictLe N) mS,
    ← Measure.map_apply (measurable_frestrictLe N) mS, h N]

/-- Pushing `M.pathLaw (π'.unreindex) s₀` forward by `pathReindex σ` yields
`(M.reindex σ).pathLaw π' (fun i ↦ s₀ (σ i))`. -/
theorem pathLaw_unreindex (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N))
    (π' : HistoryPolicy (M.reindex σ)) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    (M.pathLaw π'.unreindex s₀).map (pathReindex σ) =
      (M.reindex σ).pathLaw π' (fun i ↦ s₀ (σ i)) := by
  have hfin : IsFiniteMeasure ((M.pathLaw π'.unreindex s₀).map (pathReindex σ)) :=
    ⟨by rw [Measure.map_apply (measurable_pathReindex σ) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]; exact ENNReal.one_lt_top⟩
  have huniv : ((M.pathLaw π'.unreindex s₀).map (pathReindex σ)) Set.univ =
      ((M.reindex σ).pathLaw π' (fun i ↦ s₀ (σ i))) Set.univ := by
    rw [Measure.map_apply (measurable_pathReindex σ) MeasurableSet.univ, Set.preimage_univ,
      measure_univ, measure_univ]
  refine measure_eq_of_map_frestrictLe _ _ huniv fun n ↦ ?_
  have hpref : ∀ m : ℕ,
      ((M.pathLaw π'.unreindex s₀).map (pathReindex σ)).map (frestrictLe m) =
        ((M.pathLaw π'.unreindex s₀).map (frestrictLe m)).map (prefixReindex σ m) := fun m ↦ by
    rw [Measure.map_map (measurable_frestrictLe m) (measurable_pathReindex σ),
      Measure.map_map (measurable_prefixReindex σ m) (measurable_frestrictLe m)]
    rfl
  rw [hpref n]
  induction n with
  | zero =>
    simp_rw [pathLaw_def, Kernel.trajMeasure]
    rw [Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_map (measurable_prefixReindex σ 0) (MeasurableEquiv.measurable _)]
    have h0 : (prefixReindex (S := S) (A := A) σ 0 ∘
        (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦
          (Fin N → S) × (Fin N → A)).symm) =
        ((MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦
          (Fin N → S) × (Fin N → A)).symm ∘ permPairEquiv σ) := by
      funext p k
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hk)
      subst hk0
      rfl
    rw [h0, ← Measure.map_map (MeasurableEquiv.measurable _) (permPairEquiv_measurable σ),
      PMF.toMeasure_map ⇑(permPairEquiv (S := S) (A := A) σ) _ (permPairEquiv_measurable σ),
      initPMF_unreindex_map]
    rfl
  | succ n ih =>
    let stepL : (t : ℕ) → (Finset.Iic t → (Fin N → S) × (Fin N → A)) →
        PMF ((Fin N → S) × (Fin N → A)) := fun t h ↦
      let last := h ⟨t, Finset.mem_Iic.2 le_rfl⟩
      let hist : Fin (t + 1) → (Fin N → S) × (Fin N → A) :=
        fun k ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩
      (M.nextStatePMF last.1 last.2).bind fun s' ↦
        ((π'.unreindex).actionPMF (t + 1) hist s').map fun a' ↦ (s', a')
    let stepR : (t : ℕ) → (Finset.Iic t → (Fin N → S) × (Fin N → A)) →
        PMF ((Fin N → S) × (Fin N → A)) := fun t h ↦
      let last := h ⟨t, Finset.mem_Iic.2 le_rfl⟩
      let hist : Fin (t + 1) → (Fin N → S) × (Fin N → A) :=
        fun k ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩
      ((M.reindex σ).nextStatePMF last.1 last.2).bind fun s' ↦
        (π'.actionPMF (t + 1) hist s').map fun a' ↦ (s', a')
    have hcompL := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
      (X := fun _ ↦ (Fin N → S) × (Fin N → A))
      (μ₀ := (((π'.unreindex).actionPMF 0 Fin.elim0 s₀).map (fun a₀ ↦ (s₀, a₀))).toMeasure)
      (κ := fun t ↦ Kernel.ofPMF (stepL t)) n
    have hcompR := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
      (X := fun _ ↦ (Fin N → S) × (Fin N → A))
      (μ₀ := ((π'.actionPMF 0 Fin.elim0 (fun i ↦ s₀ (σ i))).map
        (fun a₀ ↦ ((fun i ↦ s₀ (σ i)), a₀))).toMeasure)
      (κ := fun t ↦ Kernel.ofPMF (stepR t)) n
    change (((M.pathLaw π'.unreindex s₀).map (frestrictLe (n + 1))).map
        (prefixReindex σ (n + 1))) =
      ((M.reindex σ).pathLaw π' (fun i ↦ s₀ (σ i))).map (frestrictLe (n + 1))
    rw [Measure.map_map (measurable_prefixReindex σ (n + 1)) (measurable_frestrictLe (n + 1))]
    let glue : (Finset.Iic n → (Fin N → S) × (Fin N → A)) × ((Fin N → S) × (Fin N → A)) →
        (Finset.Iic (n + 1) → (Fin N → S) × (Fin N → A)) := fun p k ↦
      if hk : k.1 ≤ n then p.1 (⟨k.1, Finset.mem_Iic.2 hk⟩ : Finset.Iic n) else p.2
    have hgluem : Measurable glue :=
      Measurable.of_eval fun k ↦ by
        by_cases hk : k.1 ≤ n
        · simp only [glue, hk, ↓reduceDIte]
          exact (measurable_pi_apply (⟨k.1, Finset.mem_Iic.2 hk⟩ : Finset.Iic n)).comp
            measurable_fst
        · simp only [glue, hk, ↓reduceDIte]
          exact measurable_snd
    have hfacL : (prefixReindex (S := S) (A := A) σ (n + 1) ∘
        frestrictLe (π := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) (n + 1)) =
        glue ∘ (Prod.map (prefixReindex σ n) (permPairEquiv σ)) ∘
          (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (frestrictLe n ω, ω (n + 1))) := by
      funext ω k
      rcases k with ⟨k, hk⟩
      dsimp only [Function.comp_apply, prefixReindex, frestrictLe_apply, Prod.map_apply]
      by_cases hkn : k ≤ n
      · simp only [glue, hkn, ↓reduceDIte]; rfl
      · have hkeq : k = n + 1 := by
          have := Finset.mem_Iic.mp hk
          omega
        subst hkeq
        simp only [glue, hkn, ↓reduceDIte]
    have hfacR : (frestrictLe (π := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) (n + 1)) =
        glue ∘ (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (frestrictLe n ω, ω (n + 1))) := by
      funext ω k
      rcases k with ⟨k, hk⟩
      dsimp only [Function.comp_apply, frestrictLe_apply]
      by_cases hkn : k ≤ n
      · simp only [glue, hkn, ↓reduceDIte]; rfl
      · have hkeq : k = n + 1 := by
          have := Finset.mem_Iic.mp hk
          omega
        subst hkeq
        simp only [glue, hkn, ↓reduceDIte]
    have hpairm : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        (frestrictLe n ω, ω (n + 1))) :=
      (measurable_frestrictLe (X := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) n).prodMk
        (measurable_pi_apply (n + 1))
    rw [hfacL, ← Measure.map_map hgluem
      ((measurable_prefixReindex σ n).prodMap (permPairEquiv_measurable σ) |>.comp hpairm),
      ← Measure.map_map
        ((measurable_prefixReindex σ n).prodMap (permPairEquiv_measurable σ)) hpairm]
    change (((M.pathLaw π'.unreindex s₀).map (fun ω ↦ (frestrictLe n ω, ω (n + 1)))).map
        (Prod.map (prefixReindex σ n) (permPairEquiv σ))).map glue = _
    have hpathL : (M.pathLaw π'.unreindex s₀).map (fun ω ↦ (frestrictLe n ω, ω (n + 1))) =
        (M.pathLaw π'.unreindex s₀).map (frestrictLe n) ⊗ₘ Kernel.ofPMF (stepL n) := by
      simpa [pathLaw_def, stepL] using hcompL.symm
    have hpathR : ((M.reindex σ).pathLaw π' (fun i ↦ s₀ (σ i))).map
        (fun ω ↦ (frestrictLe n ω, ω (n + 1))) =
        ((M.reindex σ).pathLaw π' (fun i ↦ s₀ (σ i))).map (frestrictLe n) ⊗ₘ
          Kernel.ofPMF (stepR n) := by
      simpa [pathLaw_def, stepR] using hcompR.symm
    rw [hpathL]
    have hmap_compProd :
        (((M.pathLaw π'.unreindex s₀).map (frestrictLe n) ⊗ₘ Kernel.ofPMF (stepL n)).map
          (Prod.map (prefixReindex σ n) (permPairEquiv σ))) =
        (((M.reindex σ).pathLaw π' (fun i ↦ s₀ (σ i))).map (frestrictLe n) ⊗ₘ
          Kernel.ofPMF (stepR n)) := by
      refine Measure.ext_prod fun {E₁ E₂} hE₁ hE₂ ↦ ?_
      have hpre : Prod.map (prefixReindex (S := S) (A := A) σ n) (permPairEquiv σ) ⁻¹'
          (E₁ ×ˢ E₂) =
          (prefixReindex (S := S) (A := A) σ n ⁻¹' E₁) ×ˢ (permPairEquiv σ ⁻¹' E₂) := by
        ext ⟨x, y⟩; simp
      rw [Measure.map_apply ((measurable_prefixReindex σ n).prodMap (permPairEquiv_measurable σ))
        (hE₁.prod hE₂), hpre, Measure.compProd_apply_prod
        (hE₁.preimage (measurable_prefixReindex σ n)) (hE₂.preimage (permPairEquiv_measurable σ)),
        Measure.compProd_apply_prod hE₁ hE₂, ← ih,
        setLIntegral_map hE₁ (Kernel.measurable_coe _ hE₂) (measurable_prefixReindex σ n)]
      refine setLIntegral_congr_fun (by measurability) fun h _ ↦ ?_
      rw [Kernel.ofPMF_apply, Kernel.ofPMF_apply,
        ← Measure.map_apply (permPairEquiv_measurable σ) hE₂,
        PMF.toMeasure_map ⇑(permPairEquiv (S := S) (A := A) σ) _ (permPairEquiv_measurable σ),
        stepPMF_unreindex_map M σ π' n h]
      rfl
    rw [hmap_compProd, ← hpathR, Measure.map_map hgluem hpairm, ← hfacR]

private lemma integral_coord_reward_unreindex (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N))
    (π' : HistoryPolicy (M.reindex σ)) (s₀ : Fin N → S) (t : ℕ) (i : Fin N)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    (∫ ω, M.reward (σ i) ((ω t).1 (σ i)) ((ω t).2 (σ i)) ∂M.pathLaw π'.unreindex s₀) =
      ∫ ω, (M.reindex σ).reward i ((ω t).1 i) ((ω t).2 i)
        ∂(M.reindex σ).pathLaw π' (fun i ↦ s₀ (σ i)) := by
  have hP := pathLaw_unreindex M σ π' s₀
  let coord : (ℕ → (Fin N → S) × (Fin N → A)) → S × A := fun ω ↦ ((ω t).1 i, (ω t).2 i)
  have hcoord : Measurable coord :=
    ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply t)))
  have hm : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
      (M.reindex σ).reward i ((ω t).1 i) ((ω t).2 i)) :=
    (measurable_of_countable (fun p : S × A ↦ (M.reindex σ).reward i p.1 p.2)).comp hcoord
  rw [← hP, integral_map (measurable_pathReindex σ).aemeasurable hm.aestronglyMeasurable]
  rfl

lemma finiteHorizonAvgReward_unreindex (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N))
    (π' : HistoryPolicy (M.reindex σ)) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (T : ℕ) :
    M.finiteHorizonAvgReward π'.unreindex s₀ T =
      (M.reindex σ).finiteHorizonAvgReward π' (fun i ↦ s₀ (σ i)) T := by
  rw [finiteHorizonAvgReward_def, finiteHorizonAvgReward_def]
  refine congrArg ((1 / (T : ℝ)) * ·) (Finset.sum_congr rfl fun t _ ↦
    congrArg ((1 / (N : ℝ)) * ·) ?_)
  rw [← Equiv.sum_comp σ fun j ↦
    ∫ ω, M.reward j ((ω t).1 j) ((ω t).2 j) ∂M.pathLaw π'.unreindex s₀]
  exact Finset.sum_congr rfl fun i _ ↦ M.integral_coord_reward_unreindex σ π' s₀ t i

lemma hasAvgReward_unreindex (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N))
    (π' : HistoryPolicy (M.reindex σ)) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    M.HasAvgReward π'.unreindex s₀ ↔
      (M.reindex σ).HasAvgReward π' (fun i ↦ s₀ (σ i)) := by
  have hfun : M.finiteHorizonAvgReward π'.unreindex s₀ =
      (M.reindex σ).finiteHorizonAvgReward π' (fun i ↦ s₀ (σ i)) :=
    funext (M.finiteHorizonAvgReward_unreindex σ π' s₀)
  rw [hasAvgReward_def, hasAvgReward_def, limsupAvgReward_def, limsupAvgReward_def,
    liminfAvgReward_def, liminfAvgReward_def, hfun]

lemma avgReward_unreindex (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N))
    (π' : HistoryPolicy (M.reindex σ)) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    M.avgReward π'.unreindex s₀ =
      (M.reindex σ).avgReward π' (fun i ↦ s₀ (σ i)) := by
  have hfun : M.finiteHorizonAvgReward π'.unreindex s₀ =
      (M.reindex σ).finiteHorizonAvgReward π' (fun i ↦ s₀ (σ i)) :=
    funext (M.finiteHorizonAvgReward_unreindex σ π' s₀)
  rw [avgReward_def, avgReward_def, hfun]

theorem optimalAvgReward_reindex (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    (M.reindex σ).optimalAvgReward (fun i ↦ s₀ (σ i)) = M.optimalAvgReward s₀ := by
  refine le_antisymm ?_ ?_
  · refine (M.reindex σ).optimalAvgReward_le_of_forall fun π' ↦ ?_
    have hfun : M.finiteHorizonAvgReward π'.unreindex s₀ =
        (M.reindex σ).finiteHorizonAvgReward π' (fun i ↦ s₀ (σ i)) :=
      funext (M.finiteHorizonAvgReward_unreindex σ π' s₀)
    have hrew : (M.reindex σ).liminfAvgReward π' (fun i ↦ s₀ (σ i)) =
        M.liminfAvgReward π'.unreindex s₀ := by
      rw [liminfAvgReward_def, liminfAvgReward_def, hfun]
    rw [hrew]
    exact M.liminfAvgReward_le_optimalAvgReward π'.unreindex s₀
  · refine M.optimalAvgReward_le_of_forall fun π ↦ ?_
    have heq : (π.reindex σ).unreindex = π := by
      ext t h s a
      simp only [HistoryPolicy.unreindex, HistoryPolicy.reindex, PMF.map_comp,
        Function.comp_def]
      have h1 : (fun x : Fin N → A ↦ permProfileEquiv σ.symm (permProfileEquiv σ x)) = id :=
        funext fun x ↦ (permProfileEquiv σ).symm_apply_apply x
      have h2 : (fun u : Fin t ↦
          (permProfileEquiv σ.symm (permProfileEquiv σ (h u).1),
            permProfileEquiv σ.symm (permProfileEquiv σ (h u).2))) = h :=
        funext fun u ↦ Prod.ext
          ((permProfileEquiv σ).symm_apply_apply (h u).1)
          ((permProfileEquiv σ).symm_apply_apply (h u).2)
      have h3 : permProfileEquiv σ.symm (permProfileEquiv σ s) = s :=
        (permProfileEquiv σ).symm_apply_apply s
      rw [h1, h2, h3, PMF.map_id]
    have hfun : M.finiteHorizonAvgReward (π.reindex σ).unreindex s₀ =
        (M.reindex σ).finiteHorizonAvgReward (π.reindex σ) (fun i ↦ s₀ (σ i)) :=
      funext (M.finiteHorizonAvgReward_unreindex σ (π.reindex σ) s₀)
    have hrew : (M.reindex σ).liminfAvgReward (π.reindex σ) (fun i ↦ s₀ (σ i)) =
        M.liminfAvgReward (π.reindex σ).unreindex s₀ := by
      rw [liminfAvgReward_def, liminfAvgReward_def, hfun]
    have hle := (M.reindex σ).liminfAvgReward_le_optimalAvgReward (π.reindex σ) (fun i ↦ s₀ (σ i))
    rwa [hrew, heq] at hle

end WCMDP
end PolicyTransport
end Papers.arxiv_2502_06072

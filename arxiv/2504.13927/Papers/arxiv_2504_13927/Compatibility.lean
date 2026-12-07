module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Herrera, U. A. Rozikov, M. V. Velasco,
   "Ising Models with Hidden Markov Structure: Applications to Probabilistic Inference in
   Machine Learning", arXiv:2504.13927 (v2), https://arxiv.org/abs/2504.13927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Papers.arxiv_2504_13927.CayleyTreeModel

/-!
# Marginal Compatibility and Kolmogorov Projective Limit for Splitting Gibbs Measures

This module formalizes Definition 1 and the Kolmogorov extension construction of
splitting Gibbs measures (SGMs) from Section 3 of F. Herrera, U. A. Rozikov, and M. V. Velasco,
*Ising Models with Hidden Markov Structure: Applications to Probabilistic Inference in Machine
Learning* (`arXiv:2504.13927v2`):

1. **Finite-volume compatibility (`extendBallSucc`, `AreMeasuresCompatibleAt`,
   `AreMeasuresCompatible`)**: marginalization of the finite-volume Gibbs distributions
   $\mu_{n+1}$ on $V_{n+1}$ over boundary configurations on $W_{n+1}$ to $\mu_n$ on $V_n$
   (Definition 1).
2. **Kolmogorov projective limit (`ballJointMeasure`, `jointMarginalFamily`,
   `splittingGibbsMeasure`, `existsUnique_splittingGibbsMeasure`)**: construction of the
   projective family of finite-dimensional marginals on `V → Bool × Bool` from compatible
   finite-volume Gibbs distributions and existence and uniqueness of the infinite-volume splitting
   Gibbs measure $\mu$ via `MeasureTheory.projectiveLimitExtension` and
   `MeasureTheory.existsUnique_isProjectiveLimit`.

## Main declarations

* `Papers.arxiv_2504_13927.extendBallSucc`,
  `Papers.arxiv_2504_13927.AreMeasuresCompatibleAt`,
  `Papers.arxiv_2504_13927.AreMeasuresCompatible`.
* `Papers.arxiv_2504_13927.ballJointMeasure`,
  `Papers.arxiv_2504_13927.jointMarginalFamily`,
  `Papers.arxiv_2504_13927.splittingGibbsMeasure`,
  `Papers.arxiv_2504_13927.map_restrict_volumeBall_splittingGibbsMeasure`,
  `Papers.arxiv_2504_13927.splittingGibbsMeasure_cylinder_volumeBall`,
  `Papers.arxiv_2504_13927.existsUnique_splittingGibbsMeasure`.

## Source correspondence

Compiled source `HRV-GibbsML-revised.tex` (`arXiv:2504.13927v2`,
Section 3):
* Definition 1 (`\label{p**}`, lines 236–243): `extendBallSucc`, `AreMeasuresCompatibleAt`,
  `AreMeasuresCompatible`.
* Kolmogorov SGM limit (lines 245–248): `ballJointMeasure`, `jointMarginalFamily`,
  `splittingGibbsMeasure`, `splittingGibbsMeasure_cylinder_volumeBall`,
  `existsUnique_splittingGibbsMeasure`.

## Formalization Notes

None in this module; see `Papers.arxiv_2504_13927.TreeRecursion` and
`README.md#formalization-notes` for Theorem 1.
-/

@[expose] public section

namespace Papers.arxiv_2504_13927

open Finset MeasureTheory SimpleGraph ProbabilityTheory

section CompatibilityAndProjectiveLimit

variable {V : Type*} {G : SimpleGraph V}

/-- Concatenation $s_n \vee w_{n+1}$ of a configuration $s_n$ on $V_n$ and a boundary
configuration $w_{n+1}$ on $W_{n+1}$ to a configuration on $V_{n+1} = V_n \sqcup W_{n+1}$. -/
noncomputable def extendBallSucc (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V] (x₀ : V) (n : ℕ)
    (s : volumeBall hG x₀ n → Bool) (w : boundarySphere hG x₀ (n + 1) → Bool) :
    volumeBall hG x₀ (n + 1) → Bool :=
  fun x ↦ if hx : x.1 ∈ volumeBall hG x₀ n then s ⟨x.1, hx⟩
    else w ⟨x.1, by
      rw [mem_boundarySphere_iff]
      have hx1 := (mem_volumeBall_iff hG).mp x.2
      have hxn : ¬ G.dist x₀ x.1 ≤ n := fun h ↦ hx ((mem_volumeBall_iff hG).mpr h)
      omega⟩

/-- Pointwise evaluation of `extendBallSucc`. -/
theorem extendBallSucc_apply (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V] (x₀ : V) (n : ℕ)
    (s : volumeBall hG x₀ n → Bool) (w : boundarySphere hG x₀ (n + 1) → Bool)
    (x : volumeBall hG x₀ (n + 1)) :
    extendBallSucc hG x₀ n s w x =
      if hx : x.1 ∈ volumeBall hG x₀ n then s ⟨x.1, hx⟩
      else w ⟨x.1, by
        rw [mem_boundarySphere_iff]
        have hx1 := (mem_volumeBall_iff hG).mp x.2
        have hxn : ¬ G.dist x₀ x.1 ≤ n := fun h ↦ hx ((mem_volumeBall_iff hG).mpr h)
        omega⟩ :=
  rfl

@[simp]
theorem restrictBallSucc_extendBallSucc (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (n : ℕ) (s : volumeBall hG x₀ n → Bool)
    (w : boundarySphere hG x₀ (n + 1) → Bool) :
    restrictBallSucc hG x₀ n (extendBallSucc hG x₀ n s w) = s := by
  ext x
  simp [extendBallSucc, x.2]

@[simp]
theorem extendBallSucc_boundary (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (n : ℕ) (s : volumeBall hG x₀ n → Bool)
    (w : boundarySphere hG x₀ (n + 1) → Bool) (y : boundarySphere hG x₀ (n + 1)) :
    extendBallSucc hG x₀ n s w ⟨y.1, boundarySphere_subset_volumeBall hG x₀ (n + 1) y.2⟩ = w y := by
  have hnot : y.1 ∉ volumeBall hG x₀ n :=
    Finset.disjoint_right.mp (disjoint_volumeBall_boundarySphere_succ hG x₀ n) y.2
  simp [extendBallSucc, hnot]

/-- **Definition 1 (`\label{p**}`, single-step)**: compatibility between $\mu_{n+1}$ on $V_{n+1}$
and $\mu_n$ on $V_n$. -/
def AreMeasuresCompatibleAt (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ) : Prop :=
  ∀ (s σ : volumeBall hG x₀ n → Bool),
    (∑ ext : (boundarySphere hG x₀ (n + 1) → Bool) × (boundarySphere hG x₀ (n + 1) → Bool),
      finiteVolumeProb hG x₀ β J p h (n + 1)
        (extendBallSucc hG x₀ n s ext.1) (extendBallSucc hG x₀ n σ ext.2)) =
      finiteVolumeProb hG x₀ β J p h n s σ

/-- **Definition 1**: full compatibility of the finite-volume Gibbs distributions
$\{\mu_n\}_{n \ge 0}$ across all volume transitions $V_{n+1} \to V_n$. -/
def AreMeasuresCompatible (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) : Prop :=
  ∀ n : ℕ, AreMeasuresCompatibleAt hG x₀ β J p h n

/-- Definitional unfolding of `AreMeasuresCompatible`. -/
theorem areMeasuresCompatible_def (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) :
    AreMeasuresCompatible hG x₀ β J p h ↔
      ∀ n : ℕ, AreMeasuresCompatibleAt hG x₀ β J p h n :=
  Iff.rfl

/-- Finite-volume Gibbs probability measure $\mu_n$ on `(volumeBall hG x₀ n → Bool × Bool)`. -/
noncomputable def ballJointMeasure (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ) :
    Measure (volumeBall hG x₀ n → Bool × Bool) :=
  ∑ cfg : volumeBall hG x₀ n → Bool × Bool,
    ENNReal.ofReal
      (finiteVolumeProb hG x₀ β J p h n (fun x ↦ (cfg x).1) (fun x ↦ (cfg x).2)) •
      Measure.dirac cfg

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma ballJointMeasure_apply_singleton (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (cfg : volumeBall hG x₀ n → Bool × Bool) :
    ballJointMeasure hG x₀ β J p h n {cfg} =
      ENNReal.ofReal
        (finiteVolumeProb hG x₀ β J p h n (fun x ↦ (cfg x).1) (fun x ↦ (cfg x).2)) := by
  classical
  rw [ballJointMeasure, finset_sum_measure_apply]
  rw [Finset.sum_eq_single cfg]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro hnot
    exact (hnot (Finset.mem_univ cfg)).elim

instance instIsProbabilityMeasureBallJointMeasure (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ) :
    IsProbabilityMeasure (ballJointMeasure hG x₀ β J p h n) where
  measure_univ := by
    rw [ballJointMeasure, finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun cfg _ ↦
      (finiteVolumeProb_pos hG x₀ β J p h n _ _).le)]
    let e : (volumeBall hG x₀ n → Bool × Bool) ≃
        (volumeBall hG x₀ n → Bool) × (volumeBall hG x₀ n → Bool) :=
      { toFun := fun cfg ↦ (fun x ↦ (cfg x).1, fun x ↦ (cfg x).2)
        invFun := fun pair x ↦ (pair.1 x, pair.2 x)
        left_inv := fun cfg ↦ by ext x : 2 <;> rfl
        right_inv := fun pair ↦ by ext <;> rfl }
    have hsum :
        (∑ cfg : volumeBall hG x₀ n → Bool × Bool,
          finiteVolumeProb hG x₀ β J p h n (fun x ↦ (cfg x).1) (fun x ↦ (cfg x).2)) =
          ∑ cfg : (volumeBall hG x₀ n → Bool) × (volumeBall hG x₀ n → Bool),
            finiteVolumeProb hG x₀ β J p h n cfg.1 cfg.2 :=
      Fintype.sum_equiv e _ _ fun cfg ↦ rfl
    rw [hsum, sum_finiteVolumeProb, ENNReal.ofReal_one]

private def ballRestrictLe (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) {n m : ℕ} (hnm : n ≤ m)
    (x : volumeBall hG x₀ n) : volumeBall hG x₀ m :=
  ⟨x.1, by
    rw [mem_volumeBall_iff]
    have hx := (mem_volumeBall_iff hG).mp x.2
    omega⟩

private def restrictBallCfgLe (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) {n m : ℕ} (hnm : n ≤ m)
    (cfg : volumeBall hG x₀ m → Bool × Bool) : volumeBall hG x₀ n → Bool × Bool :=
  fun x ↦ cfg (ballRestrictLe hG x₀ hnm x)

private lemma map_restrictBallCfgLe_succ (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (hcompat : AreMeasuresCompatibleAt hG x₀ β J p h n) :
    (ballJointMeasure hG x₀ β J p h (n + 1)).map
      (restrictBallCfgLe hG x₀ (Nat.le_succ n)) = ballJointMeasure hG x₀ β J p h n := by
  classical
  ext S hS
  rw [Measure.map_apply (measurable_of_finite _) hS]
  have h1 :
      ballJointMeasure hG x₀ β J p h (n + 1)
          (restrictBallCfgLe hG x₀ (Nat.le_succ n) ⁻¹' S) =
        ∑ cfg : volumeBall hG x₀ (n + 1) → Bool × Bool,
          if restrictBallCfgLe hG x₀ (Nat.le_succ n) cfg ∈ S then
            ENNReal.ofReal
              (finiteVolumeProb hG x₀ β J p h (n + 1) (fun x ↦ (cfg x).1) (fun x ↦ (cfg x).2))
          else 0 := by
    rw [ballJointMeasure, finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun cfg _ ↦ ?_
    simp [Measure.dirac_apply' _ ((measurable_of_finite _) hS), Set.indicator]
  have h2 :
      ballJointMeasure hG x₀ β J p h n S =
        ∑ cfg₀ : volumeBall hG x₀ n → Bool × Bool,
          if cfg₀ ∈ S then
            ENNReal.ofReal
              (finiteVolumeProb hG x₀ β J p h n (fun x ↦ (cfg₀ x).1) (fun x ↦ (cfg₀ x).2))
          else 0 := by
    rw [ballJointMeasure, finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun cfg₀ _ ↦ ?_
    simp [Measure.dirac_apply' _ hS, Set.indicator]
  rw [h1, h2]
  let e : (volumeBall hG x₀ (n + 1) → Bool × Bool) ≃
      (volumeBall hG x₀ n → Bool × Bool) ×
        ((boundarySphere hG x₀ (n + 1) → Bool) × (boundarySphere hG x₀ (n + 1) → Bool)) :=
    { toFun := fun cfg ↦
        (restrictBallCfgLe hG x₀ (Nat.le_succ n) cfg,
          (fun y ↦ (cfg ⟨y.1, boundarySphere_subset_volumeBall hG x₀ (n + 1) y.2⟩).1,
           fun y ↦ (cfg ⟨y.1, boundarySphere_subset_volumeBall hG x₀ (n + 1) y.2⟩).2))
      invFun := fun pair x ↦
        (extendBallSucc hG x₀ n (fun z ↦ (pair.1 z).1) pair.2.1 x,
         extendBallSucc hG x₀ n (fun z ↦ (pair.1 z).2) pair.2.2 x)
      left_inv := fun cfg ↦ by
        ext x <;> dsimp [restrictBallCfgLe, ballRestrictLe, extendBallSucc] <;>
          split_ifs with hx <;> rfl
      right_inv := fun ⟨cfg₀, ext₁, ext₂⟩ ↦ by
        ext z
        · dsimp [restrictBallCfgLe, ballRestrictLe, extendBallSucc]
          rw [dite_eq_left z.2]
        · dsimp [restrictBallCfgLe, ballRestrictLe, extendBallSucc]
          rw [dite_eq_left z.2]
        · simp [extendBallSucc_boundary]
        · simp [extendBallSucc_boundary] }
  rw [Fintype.sum_equiv e _ (fun pair ↦
    if pair.1 ∈ S then
      ENNReal.ofReal
        (finiteVolumeProb hG x₀ β J p h (n + 1)
          (extendBallSucc hG x₀ n (fun z ↦ (pair.1 z).1) pair.2.1)
          (extendBallSucc hG x₀ n (fun z ↦ (pair.1 z).2) pair.2.2))
    else 0) (fun cfg ↦ by
      have hfst : e.symm (e cfg) = cfg := e.symm_apply_apply cfg
      have hr : (e cfg).1 = restrictBallCfgLe hG x₀ (Nat.le_succ n) cfg := rfl
      rw [hr]
      split_ifs with hmem
      · congr 1
        have h1' : (fun x ↦ (e.symm (e cfg) x).1) = fun x ↦ (cfg x).1 := by rw [hfst]
        have h2' : (fun x ↦ (e.symm (e cfg) x).2) = fun x ↦ (cfg x).2 := by rw [hfst]
        exact congrArg₂ (finiteVolumeProb hG x₀ β J p h (n + 1)) h1'.symm h2'.symm
      · rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun cfg₀ _ ↦ ?_
  by_cases hmem : cfg₀ ∈ S
  · simp only [hmem, ↓reduceIte]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ext _ ↦
      (finiteVolumeProb_pos hG x₀ β J p h (n + 1) _ _).le)]
    rw [hcompat (fun z ↦ (cfg₀ z).1) (fun z ↦ (cfg₀ z).2)]
  · simp [hmem]

private lemma map_restrictBallCfgLe (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ)
    (hcompat : AreMeasuresCompatible hG x₀ β J p h) {n m : ℕ} (hnm : n ≤ m) :
    (ballJointMeasure hG x₀ β J p h m).map (restrictBallCfgLe hG x₀ hnm) =
      ballJointMeasure hG x₀ β J p h n := by
  induction m, hnm using Nat.le_induction with
  | base =>
    have hid : restrictBallCfgLe hG x₀ (le_refl n) = id := by
      ext cfg x : 2
      rfl
    rw [hid, Measure.map_id]
  | succ m hnm ih =>
    have hcomp :
        restrictBallCfgLe hG x₀ (Nat.le_succ_of_le hnm) =
          restrictBallCfgLe hG x₀ hnm ∘ restrictBallCfgLe hG x₀ (Nat.le_succ m) := by
      ext cfg x : 2
      rfl
    rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
      map_restrictBallCfgLe_succ hG x₀ β J p h m (hcompat m), ih]

/-- Finite-dimensional marginal measure on `∀ x : I, Bool × Bool` induced by the finite-volume
Gibbs distribution on `volumeBall hG x₀ (I.sup (G.dist x₀))`. -/
noncomputable def jointMarginalFamily (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ)
    (I : Finset V) : Measure (I → Bool × Bool) :=
  (ballJointMeasure hG x₀ β J p h (I.sup (G.dist x₀))).map
    (Finset.restrict₂ (π := fun _ ↦ Bool × Bool) fun _ hx ↦
      (mem_volumeBall_iff hG).mpr (Finset.le_sup hx))

instance instIsProbabilityMeasureJointMarginalFamily (hG : G.IsTree) [G.LocallyFinite]
    [DecidableEq V] (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ)
    (I : Finset V) :
    IsProbabilityMeasure (jointMarginalFamily hG x₀ β J p h I) where
  measure_univ := by
    rw [jointMarginalFamily, Measure.map_apply (measurable_of_finite _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- **Projective family property**: under `AreMeasuresCompatible`, the finite-dimensional
marginals `jointMarginalFamily` form a projective family of probability measures over `Finset V`. -/
theorem isProjectiveMeasureFamily_jointMarginalFamily (hG : G.IsTree) [G.LocallyFinite]
    [DecidableEq V] (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ)
    (hcompat : AreMeasuresCompatible hG x₀ β J p h) :
    IsProjectiveMeasureFamily (α := fun _ ↦ Bool × Bool)
      (jointMarginalFamily hG x₀ β J p h) := by
  intro I₀ J₀ hJI
  have hle : J₀.sup (G.dist x₀) ≤ I₀.sup (G.dist x₀) :=
    Finset.sup_le fun x hx ↦ Finset.le_sup (hJI hx)
  rw [jointMarginalFamily, jointMarginalFamily,
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    ← map_restrictBallCfgLe hG x₀ β J p h hcompat hle,
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  congr 1

/-- **Splitting Gibbs measure (`splittingGibbsMeasure`, Section 3)**: the unique probability
measure $\mu$ on `V → Bool × Bool` extending all finite-volume Gibbs distributions $\mu_n$ via
Kolmogorov's extension theorem (`MeasureTheory.projectiveLimitExtension`). -/
noncomputable def splittingGibbsMeasure (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ)
    (hcompat : AreMeasuresCompatible hG x₀ β J p h) :
    Measure (V → Bool × Bool) :=
  projectiveLimitExtension (jointMarginalFamily hG x₀ β J p h)
    (isProjectiveMeasureFamily_jointMarginalFamily hG x₀ β J p h hcompat)

instance instIsProbabilityMeasureSplittingGibbsMeasure (hG : G.IsTree) [G.LocallyFinite]
    [DecidableEq V] (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ)
    (hcompat : AreMeasuresCompatible hG x₀ β J p h) :
    IsProbabilityMeasure (splittingGibbsMeasure hG x₀ β J p h hcompat) :=
  instIsProbabilityMeasureProjectiveLimit _ _

/-- Pushing `splittingGibbsMeasure` forward along `(volumeBall hG x₀ n).restrict` recovers the
finite-volume Gibbs measure `ballJointMeasure hG x₀ β J p h n`. -/
theorem map_restrict_volumeBall_splittingGibbsMeasure (hG : G.IsTree) [G.LocallyFinite]
    [DecidableEq V] (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ)
    (hcompat : AreMeasuresCompatible hG x₀ β J p h) (n : ℕ) :
    (splittingGibbsMeasure hG x₀ β J p h hcompat).map (volumeBall hG x₀ n).restrict =
      ballJointMeasure hG x₀ β J p h n := by
  rw [splittingGibbsMeasure, map_restrict_projectiveLimit, jointMarginalFamily]
  have hmn : (volumeBall hG x₀ n).sup (G.dist x₀) ≤ n :=
    Finset.sup_le fun x hx ↦ (mem_volumeBall_iff hG).mp hx
  rw [← map_restrictBallCfgLe hG x₀ β J p h hcompat hmn,
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  have hcomp :
      Finset.restrict₂ (π := fun _ ↦ Bool × Bool)
        (fun x hx ↦ (mem_volumeBall_iff hG).mpr (Finset.le_sup hx)) ∘
        restrictBallCfgLe hG x₀ hmn = id := by
    ext cfg x : 2
    rfl
  rw [hcomp, Measure.map_id]

/-- Cylinder probability identity
$\mu(\{(s, \sigma)|_{V_n} = (s_n, \sigma_n)\}) = \mu_n(s_n, \sigma_n)$
for the splitting Gibbs measure (`splittingGibbsMeasure`). -/
theorem splittingGibbsMeasure_cylinder_volumeBall (hG : G.IsTree) [G.LocallyFinite]
    [DecidableEq V] (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ)
    (hcompat : AreMeasuresCompatible hG x₀ β J p h) (n : ℕ)
    (cfg : volumeBall hG x₀ n → Bool × Bool) :
    splittingGibbsMeasure hG x₀ β J p h hcompat
        ((volumeBall hG x₀ n).restrict ⁻¹' {cfg}) =
      ENNReal.ofReal
        (finiteVolumeProb hG x₀ β J p h n (fun x ↦ (cfg x).1) (fun x ↦ (cfg x).2)) := by
  have hm := map_restrict_volumeBall_splittingGibbsMeasure hG x₀ β J p h hcompat n
  have hsingle : MeasurableSet ({cfg} : Set (volumeBall hG x₀ n → Bool × Bool)) :=
    measurableSet_singleton cfg
  calc
    splittingGibbsMeasure hG x₀ β J p h hcompat ((volumeBall hG x₀ n).restrict ⁻¹' {cfg})
      = ((splittingGibbsMeasure hG x₀ β J p h hcompat).map (volumeBall hG x₀ n).restrict) {cfg} :=
        (Measure.map_apply (Finset.measurable_restrict _) hsingle).symm
    _ = ballJointMeasure hG x₀ β J p h n {cfg} := by rw [hm]
    _ = ENNReal.ofReal
          (finiteVolumeProb hG x₀ β J p h n (fun x ↦ (cfg x).1) (fun x ↦ (cfg x).2)) :=
        ballJointMeasure_apply_singleton hG x₀ β J p h n cfg

/-- **Existence and uniqueness (`∃!`) of the splitting Gibbs measure** extending
`jointMarginalFamily`. -/
theorem existsUnique_splittingGibbsMeasure (hG : G.IsTree) [G.LocallyFinite]
    [DecidableEq V] (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ)
    (hcompat : AreMeasuresCompatible hG x₀ β J p h) :
    ∃! μ : Measure (V → Bool × Bool),
      IsProjectiveLimit (α := fun _ : V ↦ Bool × Bool) μ
        (jointMarginalFamily hG x₀ β J p h) :=
  existsUnique_isProjectiveLimit (α := fun _ : V ↦ Bool × Bool)
    (jointMarginalFamily hG x₀ β J p h)
    (isProjectiveMeasureFamily_jointMarginalFamily hG x₀ β J p h hcompat)

end CompatibilityAndProjectiveLimit

end Papers.arxiv_2504_13927

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2512_05539.PriorDecomposition

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Ideal Observer: Discrete and Continuous Dead-Leaves Likelihood Factorization

Formalization of Section 3.2 (`likelihood.tex`) of Mahncke, Ott, Reining, and Wallis, *"Ideal
Observer for Segmentation of Dead Leaves Images"* (`arXiv:2512.05539v3`), proved under standard
Lean axioms.

## Main declarations

* `likelihood_discrete_ennreal`, `likelihood_discrete_eq_prod`,
  `likelihood_discrete_finpartition_eq_prod`, `likelihood_continuous_withDensity`,
  `likelihood_continuous_hasPDF`, `likelihood_continuous_pdf_toReal_ae_eq`,
  `likelihood_continuous_log_pdf_eq_sum`: discrete and continuous dead-leaves likelihood
  factorizations (Proposition 2).
* `likelihood_discrete_uniform_formula`, `likelihood_discrete_uniform`,
  `likelihood_discrete_uniform_const`: uniform discrete likelihood reduction and constancy across
  all unordered partitions (`likelihood.tex:38-50`).

## Source correspondence

* Section 3.2 (`likelihood.tex`): Proposition 2 (`likelihood.tex:5-12`), density likelihood,
  log-likelihood sum, and uniform discrete likelihood invariance.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Real

/-! ### Helper lemmas on product measures and partition fibers -/

section ProductHelpers

private lemma measurePreserving_prod_pi {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun p : (∀ i, α i) × (∀ i, β i) ↦ fun i ↦ (p.1 i, p.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i ↦ (μ i).prod (ν i)) := by
  let e : ((∀ i, α i) × (∀ i, β i)) ≃ᵐ (∀ i, α i × β i) :=
    { toFun := fun p i ↦ (p.1 i, p.2 i)
      invFun := fun q ↦ (fun i ↦ (q i).1, fun i ↦ (q i).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
      measurable_invFun := (measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)) }
  change MeasurePreserving e ((Measure.pi μ).prod (Measure.pi ν))
    (Measure.pi fun i ↦ (μ i).prod (ν i))
  refine ⟨e.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply e.measurable (.univ_pi hs)]
  have hpre : (e : ((∀ i, α i) × (∀ i, β i)) → ∀ i, α i × β i) ⁻¹' (Set.univ.pi s) =
      {p : (∀ i, α i) × (∀ i, β i) | ∀ i, (p.1 i, p.2 i) ∈ s i} := by
    ext p; simp [e]
  rw [Measure.prod_apply (hpre ▸ (MeasurableSet.univ_pi hs).preimage e.measurable), hpre]
  have hrow : ∀ f : ∀ i, α i,
      Measure.pi ν (Prod.mk f ⁻¹' {p | ∀ i, (p.1 i, p.2 i) ∈ s i}) =
        ∏ i, ν i (Prod.mk (f i) ⁻¹' s i) := fun f ↦ by
    have hset : Prod.mk f ⁻¹' {p : (∀ i, α i) × (∀ i, β i) | ∀ i, (p.1 i, p.2 i) ∈ s i} =
        Set.univ.pi (fun i ↦ Prod.mk (f i) ⁻¹' s i) := by
      ext t; simp
    rw [hset, Measure.pi_pi]
  rw [lintegral_congr hrow]
  let X : ∀ i, (∀ j, α j) → ℝ≥0∞ := fun i f ↦ ν i (Prod.mk (f i) ⁻¹' s i)
  have hm_X : ∀ i, Measurable (X i) := fun i ↦
    (measurable_measure_prodMk_left (hs i)).comp (measurable_pi_apply i)
  have hind : iIndepFun X (Measure.pi μ) := by
    have hid := iIndepFun_pi (μ := μ) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    exact hid.comp (fun i x ↦ ν i (Prod.mk x ⁻¹' s i))
      (fun i ↦ measurable_measure_prodMk_left (hs i))
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hind hm_X]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have heval : MeasurePreserving (Function.eval i) (Measure.pi μ) (μ i) :=
    measurePreserving_eval (μ := μ) i
  change (∫⁻ f, (fun x ↦ ν i (Prod.mk x ⁻¹' s i)) (Function.eval i f) ∂Measure.pi μ) = _
  rw [heval.lintegral_comp (measurable_measure_prodMk_left (hs i))]
  exact (Measure.prod_apply (hs i)).symm

private lemma isPartitionOf_of_isOrderedFinpartition {α : Type*} [DecidableEq α] {a : Finset α}
    {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v) :
    IsPartitionOf (fun i : Fin n ↦ (v i : Set α)) (a : Set α) := by
  have hv' := isOrderedFinpartition_iff.mp hv
  refine isPartitionOf_iff.mpr ⟨fun _ _ hij ↦ Finset.disjoint_coe.mpr (hv'.2.1 hij), ?_⟩
  ext x
  simp only [mem_iUnion, Finset.mem_coe]
  rw [← hv'.2.2, Finset.mem_biUnion]
  exact ⟨fun ⟨i, hx⟩ ↦ ⟨i, Finset.mem_univ i, hx⟩, fun ⟨i, _, hx⟩ ↦ ⟨i, hx⟩⟩

private noncomputable def orderedPartitionEquiv {α : Type*} [DecidableEq α] {a : Finset α}
    {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v) : (Σ i : Fin n, v i) ≃ a where
  toFun p := ⟨p.2.1, hv.subset p.1 p.2.2⟩
  invFun x :=
    let hp := isPartitionOf_of_isOrderedFinpartition hv
    let i := membershipFun hp ⟨x.1, x.2⟩
    ⟨i, ⟨x.1, (membershipFun_eq_iff hp ⟨x.1, x.2⟩ i).mp rfl⟩⟩
  left_inv p := by
    rcases p with ⟨i, ⟨x, hxi⟩⟩
    have hi : membershipFun (isPartitionOf_of_isOrderedFinpartition hv)
        ⟨x, hv.subset i hxi⟩ = i :=
      (membershipFun_eq_iff _ ⟨x, hv.subset i hxi⟩ i).mpr hxi
    refine Sigma.ext hi ?_
    change HEq (⟨x, _⟩ : v (membershipFun (isPartitionOf_of_isOrderedFinpartition hv)
      ⟨x, hv.subset i hxi⟩)) (⟨x, hxi⟩ : v i)
    exact (Subtype.heq_iff_coe_eq (fun y ↦ by rw [hi])).mpr rfl
  right_inv x := Subtype.ext rfl

private lemma sigmaFinite_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (h : IsProbabilityMeasure μ) : SigmaFinite μ :=
  ⟨⟨⟨fun _ ↦ Set.univ, fun _ ↦ Set.mem_univ _, fun _ ↦ h.measure_univ ▸ ENNReal.one_lt_top,
    Set.iUnion_const _⟩⟩⟩

private lemma hasLaw_blockDeadLeavesImage {Ω α E : Type*} [MeasurableSpace Ω] [DecidableEq α]
    [MeasurableSpace E] [Add E] [MeasurableAdd₂ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Finset α} {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v)
    {C : Fin n → Ω → E} {T : a → Ω → E} (hCm : ∀ i, Measurable (C i))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C P) (hT_ind : iIndepFun T P)
    (hCT_ind : IndepFun (fun ω i ↦ C i ω) (fun ω x ↦ T x ω) P) :
    HasLaw (fun ω (i : Fin n) (x : v i) ↦ C i ω + T ⟨x.1, hv.subset i x.2⟩ ω)
      (Measure.pi fun i ↦
        ((P.map (C i)).prod (Measure.pi fun x : v i ↦ P.map (T ⟨x.1, hv.subset i x.2⟩))).map
          (fun p (x : v i) ↦ p.1 + p.2 x))
      P := by
  let μC : Fin n → Measure E := fun i ↦ P.map (C i)
  let μT : a → Measure E := fun x ↦ P.map (T x)
  have hprobC : ∀ i, IsProbabilityMeasure (μC i) := fun i ↦
    inferInstanceAs (IsProbabilityMeasure (P.map (C i)))
  have hprobT : ∀ x, IsProbabilityMeasure (μT x) := fun x ↦
    inferInstanceAs (IsProbabilityMeasure (P.map (T x)))
  have hlawC : HasLaw (fun ω i ↦ C i ω) (Measure.pi μC) P :=
    hC_ind.hasLaw_pi (fun i ↦ hasLaw_map (hCm i).aemeasurable)
  have hlawT : HasLaw (fun ω x ↦ T x ω) (Measure.pi μT) P :=
    hT_ind.hasLaw_pi (fun x ↦ hasLaw_map (hTm x).aemeasurable)
  have hlawCT : HasLaw (fun ω ↦ (fun i ↦ C i ω, fun x ↦ T x ω))
      ((Measure.pi μC).prod (Measure.pi μT)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hlawC hlawT).mp hCT_ind
  let e_a : (Σ i : Fin n, v i) ≃ a := orderedPartitionEquiv hv
  let e_sigma := MeasurableEquiv.piCongrLeft (fun _ : a ↦ E) e_a
  let e_cur := MeasurableEquiv.piCurry (fun (i : Fin n) (_ : v i) ↦ E)
  let splitT : (a → E) → (i : Fin n) → (v i → E) :=
    fun t i x ↦ t ⟨x.1, hv.subset i x.2⟩
  have hmp_split : MeasurePreserving splitT (Measure.pi μT)
      (Measure.pi fun i ↦ Measure.pi fun x : v i ↦ μT ⟨x.1, hv.subset i x.2⟩) := by
    have h1 : MeasurePreserving (e_sigma.symm) (Measure.pi μT)
        (Measure.pi fun p : Σ i : Fin n, v i ↦ μT (e_a p)) :=
      (measurePreserving_piCongrLeft μT e_a).symm e_sigma
    have h2 : MeasurePreserving e_cur (Measure.pi fun p : Σ i : Fin n, v i ↦ μT (e_a p))
        (Measure.pi fun i ↦ Measure.pi fun x : v i ↦ μT ⟨x.1, hv.subset i x.2⟩) :=
      TauCeti.measurePreserving_piCurry (fun i (x : v i) ↦ μT ⟨x.1, hv.subset i x.2⟩)
    have hcomp := h2.comp h1
    have hfun : (e_cur ∘ e_sigma.symm) = splitT := by
      funext t i x
      rfl
    rwa [hfun] at hcomp
  have hmp_pair : MeasurePreserving (Prod.map id splitT)
      ((Measure.pi μC).prod (Measure.pi μT))
      ((Measure.pi μC).prod
        (Measure.pi fun i ↦ Measure.pi fun x : v i ↦ μT ⟨x.1, hv.subset i x.2⟩)) :=
    (MeasurePreserving.id (Measure.pi μC)).prod hmp_split
  have hmp_zip := measurePreserving_prod_pi μC
    (fun i ↦ Measure.pi fun x : v i ↦ μT ⟨x.1, hv.subset i x.2⟩)
  let addBlock : ∀ i : Fin n, E × (v i → E) → (v i → E) :=
    fun _ p x ↦ p.1 + p.2 x
  have hm_add : ∀ i, Measurable (addBlock i) := fun i ↦
    measurable_pi_iff.mpr fun x ↦ measurable_fst.add ((measurable_pi_apply x).comp measurable_snd)
  have hmp_add : MeasurePreserving (fun q (i : Fin n) ↦ addBlock i (q i))
      (Measure.pi fun i ↦ (μC i).prod (Measure.pi fun x : v i ↦ μT ⟨x.1, hv.subset i x.2⟩))
      (Measure.pi fun i ↦
        ((μC i).prod (Measure.pi fun x : v i ↦ μT ⟨x.1, hv.subset i x.2⟩)).map (addBlock i)) :=
    measurePreserving_pi _ _ fun i ↦ ⟨hm_add i, rfl⟩
  have hcomp := ((hmp_add.comp hmp_zip).comp hmp_pair).fun_comp_hasLaw hlawCT
  refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  funext i x
  rfl

private lemma hasLaw_deadLeavesImage_of_block {Ω α E : Type*} [MeasurableSpace Ω] [DecidableEq α]
    [MeasurableSpace E] [Add E] [MeasurableAdd₂ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Finset α} {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v)
    {μ : a → Fin n} (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {C : Fin n → Ω → E} {T : a → Ω → E} (hCm : ∀ i, Measurable (C i))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C P) (hT_ind : iIndepFun T P)
    (hCT_ind : IndepFun (fun ω i ↦ C i ω) (fun ω x ↦ T x ω) P) :
    HasLaw (fun ω x ↦ deadLeavesImage μ C T x ω)
      ((Measure.pi fun i ↦
        ((P.map (C i)).prod (Measure.pi fun x : v i ↦ P.map (T ⟨x.1, hv.subset i x.2⟩))).map
          (fun p (x : v i) ↦ p.1 + p.2 x)).map
        (fun q x ↦ q (μ x) ⟨x.1, (hμ x (μ x)).mp rfl⟩))
      P := by
  have hblk := hasLaw_blockDeadLeavesImage hv hCm hTm hC_ind hT_ind hCT_ind
  let merge : ((i : Fin n) → v i → E) → (a → E) :=
    fun q x ↦ q (μ x) ⟨x.1, (hμ x (μ x)).mp rfl⟩
  have hm_merge : Measurable merge := measurable_pi_iff.mpr fun x ↦
    (measurable_pi_apply (⟨x.1, (hμ x (μ x)).mp rfl⟩ : v (μ x))).comp (measurable_pi_apply (μ x))
  have hmp : MeasurePreserving merge
      (Measure.pi fun i ↦
        ((P.map (C i)).prod (Measure.pi fun x : v i ↦ P.map (T ⟨x.1, hv.subset i x.2⟩))).map
          (fun p (x : v i) ↦ p.1 + p.2 x))
      ((Measure.pi fun i ↦
        ((P.map (C i)).prod (Measure.pi fun x : v i ↦ P.map (T ⟨x.1, hv.subset i x.2⟩))).map
          (fun p (x : v i) ↦ p.1 + p.2 x)).map merge) :=
    ⟨hm_merge, rfl⟩
  have hcomp := hmp.fun_comp_hasLaw hblk
  refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  funext x
  simp [merge, deadLeavesImage_apply]

end ProductHelpers

/-! ### Discrete and continuous likelihood factorizations (`prop:likelihood`) -/

section LikelihoodFactorization

/-- Proposition 2 (`likelihood.tex:5-12`), `ℝ≥0∞` discrete version for an ordered partition
`v : Fin n → Finset α`. -/
theorem likelihood_discrete_ennreal {Ω α E : Type*} [MeasurableSpace Ω] [DecidableEq α]
    [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
    [AddCommGroup E] [MeasurableAdd₂ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Finset α} {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v)
    {μ : a → Fin n} (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {C : Fin n → Ω → E} {T : a → Ω → E} (hCm : ∀ i, Measurable (C i))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C P) (hT_ind : iIndepFun T P)
    (hCT_ind : IndepFun (fun ω i ↦ C i ω) (fun ω x ↦ T x ω) P) (s : a → E) :
    P {ω | ∀ x : a, deadLeavesImage μ C T x ω = s x} =
      ∏ i : Fin n, ∑ c : E,
        P (C i ⁻¹' {c}) *
          ∏ x : v i, P (T ⟨x.1, hv.subset i x.2⟩ ⁻¹' {s ⟨x.1, hv.subset i x.2⟩ - c}) := by
  classical
  have hlaw := hasLaw_blockDeadLeavesImage hv hCm hTm hC_ind hT_ind hCT_ind
  let B : ∀ i : Fin n, Set (v i → E) :=
    fun i ↦ {y | ∀ x : v i, y x = s ⟨x.1, hv.subset i x.2⟩}
  have hBm : ∀ i, MeasurableSet (B i) := fun i ↦ by
    have heq : B i = ⋂ x : v i, (fun y : v i → E ↦ y x) ⁻¹' {s ⟨x.1, hv.subset i x.2⟩} := by
      ext y; simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun x ↦ (measurable_pi_apply x) (MeasurableSet.singleton _)
  let S_blk : Ω → (i : Fin n) → (v i → E) :=
    fun ω i x ↦ C i ω + T ⟨x.1, hv.subset i x.2⟩ ω
  have hS_meas : Measurable S_blk := measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun x ↦ (hCm i).add (hTm ⟨x.1, hv.subset i x.2⟩)
  have hev : {ω | ∀ x : a, deadLeavesImage μ C T x ω = s x} = S_blk ⁻¹' (Set.univ.pi B) := by
    ext ω
    simp only [mem_ofPred_eq, deadLeavesImage_apply, mem_preimage, mem_pi, mem_univ, true_implies,
      B, S_blk]
    constructor
    · intro h i x
      have hx := h ⟨x.1, hv.subset i x.2⟩
      rwa [(hμ ⟨x.1, hv.subset i x.2⟩ i).mpr x.2] at hx
    · intro h x
      exact h (μ x) ⟨x.1, (hμ x (μ x)).mp rfl⟩
  rw [hev, ← Measure.map_apply hS_meas (.univ_pi hBm), hlaw.map_eq, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let Φ : E × (v i → E) → (v i → E) := fun p x ↦ p.1 + p.2 x
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun x ↦
    measurable_fst.add ((measurable_pi_apply x).comp measurable_snd)
  have hprobC : IsProbabilityMeasure (P.map (C i)) := inferInstance
  have hprobT : ∀ x : v i, IsProbabilityMeasure (P.map (T ⟨x.1, hv.subset i x.2⟩)) := fun _ ↦
    inferInstance
  rw [Measure.map_apply hΦ (hBm i), Measure.prod_apply ((hBm i).preimage hΦ)]
  have hpre : ∀ c : E, Prod.mk c ⁻¹' (Φ ⁻¹' B i) =
      Set.univ.pi (fun x : v i ↦ {s ⟨x.1, hv.subset i x.2⟩ - c}) := fun c ↦ by
    ext t
    simp only [mem_preimage, Φ, B, mem_ofPred_eq, mem_pi, mem_univ, mem_singleton_iff,
      true_implies]
    refine forall_congr' fun x ↦ ?_
    rw [add_comm, eq_sub_iff_add_eq]
  simp_rw [hpre, Measure.pi_pi]
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_comm, ← Measure.map_apply (hCm i) (MeasurableSet.singleton c)]
  congr 1
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [Measure.map_apply (hTm ⟨x.1, hv.subset i x.2⟩) (MeasurableSet.singleton _)]

/-- Proposition 2 (`likelihood.tex:5-12`), real-valued discrete version for an ordered
partition `v : Fin n → Finset α` with common color PMF `p_c` and texture PMF `p_t`. -/
theorem likelihood_discrete_eq_prod {Ω α E : Type*} [MeasurableSpace Ω] [DecidableEq α]
    [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
    [AddCommGroup E] [MeasurableAdd₂ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Finset α} {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v)
    {μ : a → Fin n} (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {C : Fin n → Ω → E} {T : a → Ω → E} (hCm : ∀ i, Measurable (C i))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C P) (hT_ind : iIndepFun T P)
    (hCT_ind : IndepFun (fun ω i ↦ C i ω) (fun ω x ↦ T x ω) P)
    {p_c p_t : E → ℝ} (hp_c : ∀ i c, (P (C i ⁻¹' {c})).toReal = p_c c)
    (hp_t : ∀ x t, (P (T x ⁻¹' {t})).toReal = p_t t) (s : a → E) :
    (P {ω | ∀ x : a, deadLeavesImage μ C T x ω = s x}).toReal =
      ∏ i : Fin n, ∑ c : E,
        p_c c * ∏ x : v i, p_t (s ⟨x.1, hv.subset i x.2⟩ - c) := by
  rw [likelihood_discrete_ennreal hv hμ hCm hTm hC_ind hT_ind hCT_ind s, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_sum (fun c _ ↦ ENNReal.mul_ne_top (measure_ne_top P _)
    (ENNReal.prod_ne_top (fun _ _ ↦ measure_ne_top P _)))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ENNReal.toReal_mul, hp_c i c, ENNReal.toReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun x _ ↦ hp_t ⟨x.1, hv.subset i x.2⟩ _

/-- Proposition 2 (`likelihood.tex:5-12`), unordered `Finpartition a` discrete version. -/
theorem likelihood_discrete_finpartition_eq_prod {Ω α E : Type*} [MeasurableSpace Ω]
    [DecidableEq α] [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
    [AddCommGroup E] [MeasurableAdd₂ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Finset α} (Part : Finpartition a) {μ : a → Part.parts}
    (hμ : ∀ x : a, ∀ u : Part.parts, μ x = u ↔ x.1 ∈ u.1)
    {C : Part.parts → Ω → E} {T : a → Ω → E} (hCm : ∀ u, Measurable (C u))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C P) (hT_ind : iIndepFun T P)
    (hCT_ind : IndepFun (fun ω u ↦ C u ω) (fun ω x ↦ T x ω) P)
    {p_c p_t : E → ℝ} (hp_c : ∀ u c, (P (C u ⁻¹' {c})).toReal = p_c c)
    (hp_t : ∀ x t, (P (T x ⁻¹' {t})).toReal = p_t t) (s : a → E) :
    (P {ω | ∀ x : a, deadLeavesImage μ C T x ω = s x}).toReal =
      ∏ u : Part.parts, ∑ c : E,
        p_c c * ∏ x : ↥(u : Finset α), p_t (s ⟨x.1, Part.le (Finset.mem_coe.mp u.2) x.2⟩ - c) := by
  classical
  let e : Fin Part.parts.card ≃ Part.parts := Part.parts.equivFin.symm
  let v : Fin Part.parts.card → Finset α := fun i ↦ (e i).1
  have hv : IsOrderedFinpartition a v :=
    isOrderedFinpartition_of_finpartition Part e (Equiv.refl _)
  let μ' : a → Fin Part.parts.card := fun x ↦ e.symm (μ x)
  have hμ' : ∀ x : a, ∀ i : Fin Part.parts.card, μ' x = i ↔ x.1 ∈ v i := fun x i ↦ by
    simp only [μ', v, Equiv.symm_apply_eq]
    exact hμ x (e i)
  let C' : Fin Part.parts.card → Ω → E := fun i ↦ C (e i)
  have hC'_ind : iIndepFun C' P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hC_ind
    let S' : Finset Part.parts := S.image e
    let sets' : Part.parts → Set E := fun u ↦ sets (e.symm u)
    have hsets' : ∀ u ∈ S', MeasurableSet (sets' u) := fun u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      simpa [sets'] using hsets i hi
    have hinter : (⋂ i ∈ S, C' i ⁻¹' sets i) = ⋂ u ∈ S', C u ⁻¹' sets' u := by
      ext ω
      simp only [mem_iInter, mem_preimage, S', sets', C']
      constructor
      · intro h u hu
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        simpa using h i hi
      · intro h i hi
        simpa using h (e i) (Finset.mem_image_of_mem e hi)
    rw [hinter, hC_ind S' hsets', Finset.prod_image (fun i _ j _ hij ↦ e.injective hij)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [sets', C']
  have hCT'_ind : IndepFun (fun ω i ↦ C' i ω) (fun ω x ↦ T x ω) P := by
    have hm : Measurable (fun f : Part.parts → E ↦ fun i : Fin Part.parts.card ↦ f (e i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
    exact hCT_ind.comp hm measurable_id
  have himg : ∀ x : a, deadLeavesImage μ' C' T x = deadLeavesImage μ C T x := fun x ↦ by
    funext ω
    simp [deadLeavesImage_apply, μ', C']
  have heq_set : {ω | ∀ x : a, deadLeavesImage μ C T x ω = s x} =
      {ω | ∀ x : a, deadLeavesImage μ' C' T x ω = s x} := by
    ext ω; simp_rw [himg]
  rw [heq_set, likelihood_discrete_eq_prod hv hμ' (fun i ↦ hCm (e i)) hTm hC'_ind hT_ind
    hCT'_ind (fun i c ↦ hp_c (e i) c) hp_t s]
  exact Fintype.prod_equiv e _ _ fun i ↦ rfl

private lemma leafImageLaw_eq_withDensity {E ι : Type*} [Fintype ι] [AddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    {ν : Measure E} [SigmaFinite ν] [ν.IsAddRightInvariant]
    {f_c f_t : E → ℝ≥0∞} (hf_c : Measurable f_c) (hf_t : Measurable f_t)
    (hprob_t : IsProbabilityMeasure (ν.withDensity f_t)) :
    (((ν.withDensity f_c).prod (Measure.pi fun _ : ι ↦ ν.withDensity f_t)).map
      (fun (p : E × (ι → E)) (x : ι) ↦ p.1 + p.2 x)) =
      (Measure.pi fun _ : ι ↦ ν).withDensity
        (fun y ↦ ∫⁻ c, f_c c * ∏ x : ι, f_t (y x - c) ∂ν) := by
  have hneg : Measurable (fun p : E × (ι → E) ↦ -p.1) := measurable_fst.neg
  have hm_sub : ∀ x : ι, Measurable (fun p : E × (ι → E) ↦ p.2 x - p.1) := fun x ↦ by
    simpa only [sub_eq_add_neg, Pi.add_def, Function.comp_apply] using
      ((measurable_pi_apply x).comp measurable_snd).add hneg
  have hm_kern : Measurable (fun p : E × (ι → E) ↦ f_c p.1 * ∏ x : ι, f_t (p.2 x - p.1)) :=
    (hf_c.comp measurable_fst).mul (Finset.measurable_fun_prod Finset.univ fun x _ ↦
      hf_t.comp (hm_sub x))
  have hpi : (Measure.pi fun _ : ι ↦ ν.withDensity f_t) =
      (Measure.pi fun _ : ι ↦ ν).withDensity (fun t ↦ ∏ x : ι, f_t (t x)) :=
    @TauCeti.pi_withDensity _ _ (fun _ : ι ↦ E) _ (fun _ ↦ ν) _ (fun _ ↦ f_t)
      (fun _ ↦ hf_t) (fun _ ↦ sigmaFinite_of_isProbabilityMeasure hprob_t)
  rw [hpi]
  let Φ : E × (ι → E) → (ι → E) := fun p x ↦ p.1 + p.2 x
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun x ↦
    measurable_fst.add ((measurable_pi_apply x).comp measurable_snd)
  ext U hU
  rw [Measure.map_apply hΦ hU, Measure.prod_apply (hU.preimage hΦ), withDensity_apply _ hU]
  have hslice : ∀ c : E,
      ((Measure.pi fun _ : ι ↦ ν).withDensity (fun t ↦ ∏ x : ι, f_t (t x)))
        (Prod.mk c ⁻¹' (Φ ⁻¹' U)) =
        ∫⁻ y in U, ∏ x : ι, f_t (y x - c) ∂(Measure.pi fun _ : ι ↦ ν) := fun c ↦ by
    let shift : (ι → E) → (ι → E) := fun t ↦ t + fun _ ↦ c
    have hpre_eq : Prod.mk c ⁻¹' (Φ ⁻¹' U) = shift ⁻¹' U := by
      ext t; simp [Φ, shift, Pi.add_def, add_comm]
    rw [hpre_eq, ← Measure.map_apply (measurable_add_const _) hU,
      Measure.map_add_right_withDensity (Measure.pi fun _ : ι ↦ ν) _ (fun _ ↦ c),
      withDensity_apply _ hU]
    rfl
  rw [lintegral_congr hslice, lintegral_withDensity_eq_lintegral_mul _ hf_c]
  · have hswap := lintegral_lintegral_swap (μ := ν) (ν := (Measure.pi fun _ : ι ↦ ν).restrict U)
      (f := fun c y ↦ f_c c * ∏ x : ι, f_t (y x - c)) hm_kern.aemeasurable
    refine Eq.trans ?_ hswap
    refine lintegral_congr fun c ↦ ?_
    change f_c c * ∫⁻ y in U, ∏ x : ι, f_t (y x - c) ∂(Measure.pi fun _ : ι ↦ ν) =
      ∫⁻ y in U, f_c c * ∏ x : ι, f_t (y x - c) ∂(Measure.pi fun _ : ι ↦ ν)
    exact (lintegral_const_mul _ (Finset.measurable_fun_prod Finset.univ fun x _ ↦
      hf_t.comp ((measurable_pi_apply x).sub_const _))).symm
  · refine Measurable.lintegral_prod_right ?_
    exact Finset.measurable_fun_prod Finset.univ fun x _ ↦ hf_t.comp (hm_sub x)

/-- Proposition 2 (`likelihood.tex:5-12`), continuous `withDensity` factorization on an
additive group with right-invariant Haar measure `ν`. -/
theorem likelihood_continuous_withDensity {Ω α E : Type*} [MeasurableSpace Ω] [DecidableEq α]
    [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableNeg E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
    [ν.IsAddRightInvariant] {a : Finset α} {n : ℕ} {v : Fin n → Finset α}
    (hv : IsOrderedFinpartition a v) {μ : a → Fin n}
    (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {C : Fin n → Ω → E} {T : a → Ω → E} (hCm : ∀ i, Measurable (C i))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C P) (hT_ind : iIndepFun T P)
    (hCT_ind : IndepFun (fun ω i ↦ C i ω) (fun ω x ↦ T x ω) P)
    {f_c f_t : E → ℝ≥0∞} (hf_c : Measurable f_c) (hf_t : Measurable f_t)
    (hC_law : ∀ i, HasLaw (C i) (ν.withDensity f_c) P)
    (hT_law : ∀ x, HasLaw (T x) (ν.withDensity f_t) P) :
    P.map (fun ω x ↦ deadLeavesImage μ C T x ω) =
      (Measure.pi fun _ : a ↦ ν).withDensity
        (fun s ↦ ∏ i : Fin n, ∫⁻ c, f_c c * ∏ x : v i, f_t (s ⟨x.1, hv.subset i x.2⟩ - c) ∂ν) := by
  have himg := hasLaw_deadLeavesImage_of_block hv hμ hCm hTm hC_ind hT_ind hCT_ind
  have hmap_C : ∀ i : Fin n, P.map (C i) = ν.withDensity f_c := fun i ↦ (hC_law i).map_eq
  have hmap_T : ∀ x : a, P.map (T x) = ν.withDensity f_t := fun x ↦ (hT_law x).map_eq
  have hprob_t : ∀ i : Fin n, IsProbabilityMeasure (ν.withDensity f_t) := fun i ↦ by
    obtain ⟨x, hx⟩ := (isOrderedFinpartition_iff.mp hv).1 i
    exact (hT_law ⟨x, hv.subset i hx⟩).isProbabilityMeasure_iff.mp inferInstance
  let blockDensity : ∀ i : Fin n, (v i → E) → ℝ≥0∞ :=
    fun i y ↦ ∫⁻ c, f_c c * ∏ x : v i, f_t (y x - c) ∂ν
  have hbd_meas : ∀ i : Fin n, Measurable (blockDensity i) := fun i ↦ by
    have hneg : Measurable (fun p : E × (v i → E) ↦ -p.1) := measurable_fst.neg
    refine Measurable.lintegral_prod_left ((hf_c.comp measurable_fst).mul
      (Finset.measurable_fun_prod Finset.univ fun x _ ↦
        hf_t.comp (by
          simpa only [sub_eq_add_neg, Pi.add_def, Function.comp_apply] using
            ((measurable_pi_apply x).comp measurable_snd).add hneg)))
  have hleaf : ∀ i : Fin n,
      ((P.map (C i)).prod (Measure.pi fun x : v i ↦ P.map (T ⟨x.1, hv.subset i x.2⟩))).map
        (fun p (x : v i) ↦ p.1 + p.2 x) =
        (Measure.pi fun _ : v i ↦ ν).withDensity (blockDensity i) := fun i ↦ by
    simp_rw [hmap_C, hmap_T]
    exact leafImageLaw_eq_withDensity hf_c hf_t (hprob_t i)
  have hprob_leaf : ∀ i : Fin n,
      IsProbabilityMeasure ((Measure.pi fun _ : v i ↦ ν).withDensity (blockDensity i)) :=
    fun i ↦ by
      rw [← hleaf i]
      exact inferInstance
  let merge : ((i : Fin n) → v i → E) → (a → E) :=
    fun q x ↦ q (μ x) ⟨x.1, (hμ x (μ x)).mp rfl⟩
  let he_a : (Σ i : Fin n, v i) ≃ a := orderedPartitionEquiv hv
  let e_merge : ((i : Fin n) → v i → E) ≃ᵐ (a → E) :=
    (MeasurableEquiv.piCurry (fun (i : Fin n) (_ : v i) ↦ E)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : a ↦ E) he_a)
  have hL : ∀ (s : a → E) (i : Fin n) (x : v i),
      e_merge.symm s i x = s ⟨x.1, hv.subset i x.2⟩ := by
    intro s i x
    simp only [e_merge, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.coe_piCurry]
    change ((MeasurableEquiv.piCongrLeft (fun _ : a ↦ E) he_a).symm s) ⟨i, x⟩ = _
    rw [← MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : a ↦ E) he_a
        ((MeasurableEquiv.piCongrLeft (fun _ : a ↦ E) he_a).symm s) ⟨i, x⟩,
      MeasurableEquiv.apply_symm_apply]
    rfl
  have hmerge_eq : merge = e_merge := by
    funext q
    apply e_merge.symm.injective
    funext i x
    have hR : e_merge.symm (e_merge q) i x = q i x := by
      simp only [e_merge.symm_apply_apply]
    rw [hL, hR]
    dsimp only [merge]
    have hi : μ ⟨x.1, hv.subset i x.2⟩ = i := (hμ ⟨x.1, hv.subset i x.2⟩ i).mpr x.2
    exact (show ∀ j (hx : x.1 ∈ v j), j = i → q j ⟨x.1, hx⟩ = q i x from by
      rintro _ _ rfl; rfl) _ _ hi
  rw [himg.map_eq]
  simp_rw [hleaf]
  rw [@TauCeti.pi_withDensity _ _ (fun i ↦ v i → E) _ (fun i ↦ Measure.pi fun _ : v i ↦ ν) _
    blockDensity hbd_meas (fun i ↦ sigmaFinite_of_isProbabilityMeasure (hprob_leaf i))]
  change ((Measure.pi fun i ↦ Measure.pi fun _ : v i ↦ ν).withDensity
    (fun x ↦ ∏ i, blockDensity i (x i))).map merge = _
  rw [hmerge_eq, MeasurableEquiv.map_withDensity]
  have hpi_mp : ((Measure.pi fun i ↦ Measure.pi fun _ : v i ↦ ν).map e_merge) =
      Measure.pi fun _ : a ↦ ν := by
    have hcur := (TauCeti.measurePreserving_piCurry
      (fun (i : Fin n) (_ : v i) ↦ (ν : Measure E))).symm
    have hcong := (measurePreserving_piCongrLeft (fun _ : a ↦ ν) he_a)
    exact (hcong.comp hcur).map_eq
  rw [hpi_mp]
  congr 1

/-- Proposition 2 (`likelihood.tex:5-12`), continuous `HasPDF` factorization. -/
theorem likelihood_continuous_hasPDF {Ω α E : Type*} [MeasurableSpace Ω] [DecidableEq α]
    [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableNeg E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
    [ν.IsAddRightInvariant] {a : Finset α} {n : ℕ} {v : Fin n → Finset α}
    (hv : IsOrderedFinpartition a v) {μ : a → Fin n}
    (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {C : Fin n → Ω → E} {T : a → Ω → E} (hCm : ∀ i, Measurable (C i))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C P) (hT_ind : iIndepFun T P)
    (hCT_ind : IndepFun (fun ω i ↦ C i ω) (fun ω x ↦ T x ω) P)
    {fC fT : E → ℝ} (hfC_meas : Measurable fC) (hfT_meas : Measurable fT)
    (hC_law : ∀ i, HasLaw (C i) (ν.withDensity (fun c ↦ ENNReal.ofReal (fC c))) P)
    (hT_law : ∀ x, HasLaw (T x) (ν.withDensity (fun t ↦ ENNReal.ofReal (fT t))) P) :
    HasPDF (fun ω x ↦ deadLeavesImage μ C T x ω) P (Measure.pi fun _ : a ↦ ν) ∧
      pdf (fun ω x ↦ deadLeavesImage μ C T x ω) P (Measure.pi fun _ : a ↦ ν) =ᵐ[
        Measure.pi fun _ : a ↦ ν]
        fun s ↦ ∏ i : Fin n, ∫⁻ c, ENNReal.ofReal (fC c) *
          ∏ x : v i, ENNReal.ofReal (fT (s ⟨x.1, hv.subset i x.2⟩ - c)) ∂ν := by
  have hm_S : Measurable (fun ω x ↦ deadLeavesImage μ C T x ω) := by
    simp_rw [deadLeavesImage_apply]
    exact measurable_pi_iff.mpr fun x ↦ (hCm (μ x)).add (hTm x)
  have hf_c : Measurable (fun c ↦ ENNReal.ofReal (fC c)) := ENNReal.measurable_ofReal.comp hfC_meas
  have hf_t : Measurable (fun t ↦ ENNReal.ofReal (fT t)) := ENNReal.measurable_ofReal.comp hfT_meas
  have hdens := likelihood_continuous_withDensity hv hμ hCm hTm hC_ind hT_ind hCT_ind hf_c hf_t
    hC_law hT_law
  have hneg : Measurable (fun p : E × (a → E) ↦ -p.1) := measurable_fst.neg
  have hm_rhs : Measurable (fun s : a → E ↦ ∏ i : Fin n, ∫⁻ c, ENNReal.ofReal (fC c) *
      ∏ x : v i, ENNReal.ofReal (fT (s ⟨x.1, hv.subset i x.2⟩ - c)) ∂ν) :=
    Finset.measurable_fun_prod Finset.univ fun i _ ↦ Measurable.lintegral_prod_left
      ((hf_c.comp measurable_fst).mul (Finset.measurable_fun_prod Finset.univ fun x _ ↦
        hf_t.comp (by
          simpa only [sub_eq_add_neg, Pi.add_def, Function.comp_apply] using
            ((measurable_pi_apply (⟨x.1, hv.subset i x.2⟩ : a)).comp measurable_snd).add hneg)))
  have hlaw_S : HasLaw (fun ω x ↦ deadLeavesImage μ C T x ω)
      ((Measure.pi fun _ : a ↦ ν).withDensity _) P := ⟨hm_S.aemeasurable, hdens⟩
  have hpdf := TauCeti.Probability.hasPDF_of_hasLaw_withDensity hm_rhs.aemeasurable hlaw_S
  exact ⟨hpdf, TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hm_rhs.aemeasurable hlaw_S⟩

/-- Real-valued continuous PDF factorization (`likelihood.tex:14`):
`(pdf S P (Measure.pi fun _ ↦ ν) s).toReal = ∏ i, ∫ c, fC c * ∏ x ∈ v i, fT (s x - c) ∂ν` a.e. -/
theorem likelihood_continuous_pdf_toReal_ae_eq {Ω α E : Type*} [MeasurableSpace Ω] [DecidableEq α]
    [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableNeg E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
    [ν.IsAddRightInvariant] {a : Finset α} {n : ℕ} {v : Fin n → Finset α}
    (hv : IsOrderedFinpartition a v) {μ : a → Fin n}
    (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {C : Fin n → Ω → E} {T : a → Ω → E} (hCm : ∀ i, Measurable (C i))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C P) (hT_ind : iIndepFun T P)
    (hCT_ind : IndepFun (fun ω i ↦ C i ω) (fun ω x ↦ T x ω) P)
    {fC fT : E → ℝ} (hfC_meas : Measurable fC) (hfT_meas : Measurable fT)
    (hfC_nn : ∀ c, 0 ≤ fC c) (hfT_nn : ∀ t, 0 ≤ fT t)
    (hC_law : ∀ i, HasLaw (C i) (ν.withDensity (fun c ↦ ENNReal.ofReal (fC c))) P)
    (hT_law : ∀ x, HasLaw (T x) (ν.withDensity (fun t ↦ ENNReal.ofReal (fT t))) P) :
    (fun s ↦ (pdf (fun ω x ↦ deadLeavesImage μ C T x ω) P (Measure.pi fun _ : a ↦ ν) s).toReal)
      =ᵐ[Measure.pi fun _ : a ↦ ν]
      fun s ↦ ∏ i : Fin n, ∫ c, fC c * ∏ x : v i, fT (s ⟨x.1, hv.subset i x.2⟩ - c) ∂ν := by
  classical
  obtain ⟨_, hae⟩ := likelihood_continuous_hasPDF hv hμ hCm hTm hC_ind hT_ind hCT_ind
    hfC_meas hfT_meas hC_law hT_law
  have hf_c : Measurable (fun c ↦ ENNReal.ofReal (fC c)) := ENNReal.measurable_ofReal.comp hfC_meas
  have hf_t : Measurable (fun t ↦ ENNReal.ofReal (fT t)) := ENNReal.measurable_ofReal.comp hfT_meas
  have hblock_fin : ∀ i : Fin n, ∀ᵐ s ∂(Measure.pi fun _ : a ↦ ν),
      (∫⁻ c, ENNReal.ofReal (fC c) *
        ∏ x : v i, ENNReal.ofReal (fT (s ⟨x.1, hv.subset i x.2⟩ - c)) ∂ν) < ⊤ := by
    intro i
    have hprob_t : IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (fT t)) := by
      obtain ⟨x, hx⟩ := (isOrderedFinpartition_iff.mp hv).1 i
      exact (hT_law ⟨x, hv.subset i hx⟩).isProbabilityMeasure_iff.mp inferInstance
    have hprob_c : IsProbabilityMeasure (ν.withDensity fun c ↦ ENNReal.ofReal (fC c)) :=
      (hC_law i).isProbabilityMeasure_iff.mp inferInstance
    let bd : (v i → E) → ℝ≥0∞ := fun y ↦
      ∫⁻ c, ENNReal.ofReal (fC c) * ∏ x : v i, ENNReal.ofReal (fT (y x - c)) ∂ν
    have hneg : Measurable (fun p : E × (v i → E) ↦ -p.1) := measurable_fst.neg
    have hm_bd : Measurable bd := Measurable.lintegral_prod_left ((hf_c.comp measurable_fst).mul
      (Finset.measurable_fun_prod Finset.univ fun x _ ↦
        hf_t.comp (by
          simpa only [sub_eq_add_neg, Pi.add_def, Function.comp_apply] using
            ((measurable_pi_apply x).comp measurable_snd).add hneg)))
    have hbd_law := leafImageLaw_eq_withDensity (ι := v i) hf_c hf_t hprob_t
    have hbd_int : (∫⁻ y, bd y ∂(Measure.pi fun _ : v i ↦ ν)) = 1 := by
      let Φ_loc : E × (v i → E) → (v i → E) := fun p x ↦ p.1 + p.2 x
      have hΦ_loc : Measurable Φ_loc := measurable_pi_iff.mpr fun x ↦
        measurable_fst.add ((measurable_pi_apply x).comp measurable_snd)
      have h1 : (((ν.withDensity fun c ↦ ENNReal.ofReal (fC c)).prod
          (Measure.pi fun _ : v i ↦ ν.withDensity fun t ↦ ENNReal.ofReal (fT t))).map
          Φ_loc) Set.univ = 1 := by
        have hsig_c : SigmaFinite (ν.withDensity fun c ↦ ENNReal.ofReal (fC c)) :=
          sigmaFinite_of_isProbabilityMeasure hprob_c
        have hsig_t : SigmaFinite (ν.withDensity fun t ↦ ENNReal.ofReal (fT t)) :=
          sigmaFinite_of_isProbabilityMeasure hprob_t
        rw [Measure.map_apply hΦ_loc MeasurableSet.univ, preimage_univ,
          ← Set.univ_prod_univ, Measure.prod_prod, hprob_c.measure_univ, one_mul,
          ← Set.pi_univ (Set.univ : Set (v i)), Measure.pi_pi,
          Finset.prod_eq_one (fun _ _ ↦ hprob_t.measure_univ)]
      change (Measure.map Φ_loc _ Set.univ = 1) at h1
      rw [hbd_law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
      exact h1
    have hae_y : ∀ᵐ y ∂(Measure.pi fun _ : v i ↦ ν), bd y < ⊤ :=
      ae_lt_top hm_bd (by rw [hbd_int]; exact ENNReal.one_lt_top.ne)
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : a ↦ E) (fun x ↦ x.1 ∈ v i)
    have hmp_split := measurePreserving_piEquivPiSubtypeProd (fun _ : a ↦ ν)
      (fun x : a ↦ x.1 ∈ v i)
    let e_vi : {x : a // x.1 ∈ v i} ≃ v i :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hv.subset i x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hmp_vi := measurePreserving_piCongrLeft (fun _ : v i ↦ ν) e_vi
    let N : Set (v i → E) := {y | ¬ bd y < ⊤}
    have hN0 : (Measure.pi fun _ : v i ↦ ν) N = 0 := ae_iff.mp hae_y
    have hNm : MeasurableSet N := (hm_bd (measurableSet_Iio)).compl
    let proj : (a → E) → (v i → E) := fun s x ↦ s ⟨x.1, hv.subset i x.2⟩
    have hF : ∀ s, (MeasurableEquiv.piCongrLeft (fun _ : v i ↦ E) e_vi) (split s).1 = proj s :=
      fun s ↦ ((Equiv.eq_symm_apply (MeasurableEquiv.piCongrLeft (fun _ : v i ↦ E)
        e_vi).toEquiv).mp rfl).symm
    have hpre : proj ⁻¹' N = split ⁻¹' (((MeasurableEquiv.piCongrLeft (fun _ : v i ↦ E) e_vi) ⁻¹' N)
        ×ˢ Set.univ) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, hF s]
    rw [ae_iff]
    change (Measure.pi fun _ : a ↦ ν) (proj ⁻¹' N) = 0
    rw [hpre, ← Measure.map_apply split.measurable ((hNm.preimage
      (MeasurableEquiv.piCongrLeft (fun _ : v i ↦ E) e_vi).measurable).prod MeasurableSet.univ),
      hmp_split.map_eq, Measure.prod_prod, ← Measure.map_apply
      (MeasurableEquiv.piCongrLeft (fun _ : v i ↦ E) e_vi).measurable hNm, hmp_vi.map_eq, hN0,
      zero_mul]
  have hae_all : ∀ᵐ s ∂(Measure.pi fun _ : a ↦ ν), ∀ i : Fin n,
      (∫⁻ c, ENNReal.ofReal (fC c) *
        ∏ x : v i, ENNReal.ofReal (fT (s ⟨x.1, hv.subset i x.2⟩ - c)) ∂ν) < ⊤ :=
    ae_all_iff.mpr hblock_fin
  filter_upwards [hae, hae_all] with s hs_pdf hs_fin
  rw [hs_pdf]
  have hof : ∀ i : Fin n,
      (∫⁻ c, ENNReal.ofReal (fC c) *
        ∏ x : v i, ENNReal.ofReal (fT (s ⟨x.1, hv.subset i x.2⟩ - c)) ∂ν) =
        ENNReal.ofReal (∫ c, fC c * ∏ x : v i, fT (s ⟨x.1, hv.subset i x.2⟩ - c) ∂ν) := by
    intro i
    let g : E → ℝ := fun c ↦ fC c * ∏ x : v i, fT (s ⟨x.1, hv.subset i x.2⟩ - c)
    have hg_nn : ∀ c, 0 ≤ g c := fun c ↦
      mul_nonneg (hfC_nn c) (Finset.prod_nonneg fun x _ ↦ hfT_nn _)
    have hg_eq : (fun c ↦ ENNReal.ofReal (g c)) =
        fun c ↦ ENNReal.ofReal (fC c) *
          ∏ x : v i, ENNReal.ofReal (fT (s ⟨x.1, hv.subset i x.2⟩ - c)) := by
      funext c
      simp only [g, ENNReal.ofReal_mul (hfC_nn c),
        ENNReal.ofReal_prod_of_nonneg (fun x _ ↦ hfT_nn _)]
    have hg_meas : Measurable g := hfC_meas.mul (Finset.measurable_fun_prod Finset.univ fun x _ ↦
      hfT_meas.comp (measurable_const.sub measurable_id))
    have hg_int : Integrable g ν := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      simp_rw [Real.eNorm_eq_ofReal_abs]
      have habs : (fun c ↦ ENNReal.ofReal |g c|) =
          fun c ↦ ENNReal.ofReal (fC c) *
            ∏ x : v i, ENNReal.ofReal (fT (s ⟨x.1, hv.subset i x.2⟩ - c)) := by
        funext c
        rw [abs_of_nonneg (hg_nn c)]
        exact congrFun hg_eq c
      rw [habs]
      exact hs_fin i
    rw [← hg_eq, ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn)]
  simp_rw [hof, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact ENNReal.toReal_ofReal (integral_nonneg fun c ↦
    mul_nonneg (hfC_nn c) (Finset.prod_nonneg fun x _ ↦ hfT_nn _))

/-- Log-likelihood sum decomposition (`likelihood.tex:70-73`): whenever every leaf factor is
strictly positive, `Real.log (∏ i, f_i(s)) = ∑ i, Real.log (f_i(s))`. -/
theorem likelihood_continuous_log_pdf_eq_sum {α E : Type*} [DecidableEq α]
    [MeasurableSpace E] [AddCommGroup E] (ν : Measure E) {a : Finset α} {n : ℕ}
    (v : Fin n → Finset α) (hv : IsOrderedFinpartition a v) (fC fT : E → ℝ) (s : a → E)
    (hpos : ∀ i : Fin n,
      0 < ∫ c, fC c * ∏ x : v i, fT (s ⟨x.1, hv.subset i x.2⟩ - c) ∂ν) :
    Real.log (∏ i : Fin n, ∫ c, fC c * ∏ x : v i, fT (s ⟨x.1, hv.subset i x.2⟩ - c) ∂ν) =
      ∑ i : Fin n, Real.log (∫ c, fC c * ∏ x : v i, fT (s ⟨x.1, hv.subset i x.2⟩ - c) ∂ν) :=
  Real.log_prod fun i _ ↦ (hpos i).ne'

end LikelihoodFactorization

/-! ### Discrete uniform likelihood reduction and Example 6 (`likelihood.tex:39-49`, `134-135`) -/

section DiscreteUniform

/-- Pure algebraic uniform discrete likelihood reduction (`likelihood.tex:42-49`):
when `p_c` is uniform with constant `pc` on `colors` (`colors.card * pc = 1`) and
`p_t (s x - c) = pt` on `colors`, the ordered product reduces to `pt ^ a.card`. -/
theorem likelihood_discrete_uniform_formula {α E : Type*} [DecidableEq α] [Fintype E]
    [Sub E] {a : Finset α} {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v)
    (colors : Finset E) (p_c p_t : E → ℝ) (pc pt : ℝ)
    (hpc : ∀ c ∈ colors, p_c c = pc) (hpc0 : ∀ c ∉ colors, p_c c = 0)
    (hsum : (colors.card : ℝ) * pc = 1) (s : a → E)
    (hpt : ∀ x : a, ∀ c ∈ colors, p_t (s x - c) = pt) :
    (∏ i : Fin n, ∑ c : E, p_c c * ∏ x : v i, p_t (s ⟨x.1, hv.subset i x.2⟩ - c)) =
      pt ^ a.card := by
  have hterm : ∀ i : Fin n,
      (∑ c : E, p_c c * ∏ x : v i, p_t (s ⟨x.1, hv.subset i x.2⟩ - c)) = pt ^ (v i).card := by
    intro i
    rw [← Finset.sum_subset (Finset.subset_univ colors) fun c _ hc ↦ by simp [hpc0 c hc]]
    have hinner : ∀ c ∈ colors,
        p_c c * (∏ x : v i, p_t (s ⟨x.1, hv.subset i x.2⟩ - c)) =
          pc * pt ^ (v i).card := by
      intro c hc
      rw [hpc c hc, Finset.prod_congr rfl fun x _ ↦ hpt ⟨x.1, hv.subset i x.2⟩ c hc,
        Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hsum, one_mul]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_pow_eq_pow_sum]
  have hv' := isOrderedFinpartition_iff.mp hv
  have hcard : ∑ i : Fin n, (v i).card = a.card := by
    rw [← hv'.2.2, Finset.card_biUnion fun i _ j _ hij ↦ hv'.2.1 hij]
  rw [hcard]

/-- Uniform discrete likelihood reduction (`likelihood.tex:42-49`): the pixel-image likelihood
equals `pt ^ a.card`, independent of the partition `v`. -/
theorem likelihood_discrete_uniform {Ω α E : Type*} [MeasurableSpace Ω] [DecidableEq α]
    [MeasurableSpace E] [Finite E] [MeasurableSingletonClass E]
    [AddCommGroup E] [MeasurableAdd₂ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Finset α} {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v)
    {μ : a → Fin n} (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {C : Fin n → Ω → E} {T : a → Ω → E} (hCm : ∀ i, Measurable (C i))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C P) (hT_ind : iIndepFun T P)
    (hCT_ind : IndepFun (fun ω i ↦ C i ω) (fun ω x ↦ T x ω) P)
    (colors : Finset E) {p_c p_t : E → ℝ} {pc pt : ℝ}
    (hp_c : ∀ i c, (P (C i ⁻¹' {c})).toReal = p_c c)
    (hp_t : ∀ x t, (P (T x ⁻¹' {t})).toReal = p_t t)
    (hpc : ∀ c ∈ colors, p_c c = pc) (hpc0 : ∀ c ∉ colors, p_c c = 0)
    (hsum : (colors.card : ℝ) * pc = 1)
    (s : a → E) (hpt : ∀ x : a, ∀ c ∈ colors, p_t (s x - c) = pt) :
    (P {ω | ∀ x : a, deadLeavesImage μ C T x ω = s x}).toReal = pt ^ a.card := by
  rw [@likelihood_discrete_eq_prod _ _ _ _ _ _ (Fintype.ofFinite E) _ _ _ P _ a n v hv μ hμ
    C T hCm hTm hC_ind hT_ind hCT_ind p_c p_t hp_c hp_t s]
  exact @likelihood_discrete_uniform_formula _ _ _ (Fintype.ofFinite E) _ a n v hv colors
    p_c p_t pc pt hpc hpc0 hsum s hpt

/-- Uniform discrete likelihood is constant across any two unordered partitions `P₁ P₂` of `a`
(`likelihood.tex:50`). -/
theorem likelihood_discrete_uniform_const {α E : Type*} [DecidableEq α] [Fintype E] [Sub E]
    {a : Finset α} (Part₁ Part₂ : Finpartition a) (colors : Finset E) (p_c p_t : E → ℝ)
    (pc pt : ℝ) (hpc : ∀ c ∈ colors, p_c c = pc) (hpc0 : ∀ c ∉ colors, p_c c = 0)
    (hsum : (colors.card : ℝ) * pc = 1) (s : a → E)
    (hpt : ∀ x : a, ∀ c ∈ colors, p_t (s x - c) = pt) :
    (∏ u : Part₁.parts, ∑ c : E, p_c c *
        ∏ x : ↥(u : Finset α), p_t (s ⟨x.1, Part₁.le (Finset.mem_coe.mp u.2) x.2⟩ - c)) =
      (∏ u : Part₂.parts, ∑ c : E, p_c c *
        ∏ x : ↥(u : Finset α), p_t (s ⟨x.1, Part₂.le (Finset.mem_coe.mp u.2) x.2⟩ - c)) := by
  have eval_part : ∀ Part : Finpartition a,
      (∏ u : Part.parts, ∑ c : E, p_c c *
        ∏ x : ↥(u : Finset α), p_t (s ⟨x.1, Part.le (Finset.mem_coe.mp u.2) x.2⟩ - c)) =
        pt ^ a.card := by
    intro Part
    let e : Fin Part.parts.card ≃ Part.parts := Part.parts.equivFin.symm
    have hv : IsOrderedFinpartition a (fun i ↦ (e i).1) :=
      isOrderedFinpartition_of_finpartition Part e (Equiv.refl _)
    have heq := likelihood_discrete_uniform_formula hv colors p_c p_t pc pt hpc hpc0 hsum s hpt
    exact (Fintype.prod_equiv e _ _ (fun _ ↦ rfl)).symm.trans heq
  rw [eval_part Part₁, eval_part Part₂]

end DiscreteUniform

end Papers.arxiv_2512_05539

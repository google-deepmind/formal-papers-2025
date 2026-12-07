module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan De Gregorio, David Sánchez, Raúl
   Toral, "Information-theoretic analysis of temporal dependence in discrete stochastic
   processes: Application to precipitation predictability", arXiv:2510.11276 (v2),
   https://arxiv.org/abs/2510.11276, DOI: https://doi.org/10.1063/5.0307092. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Ergodic.StationaryProcess

/-!
# Temporal Dependence, Block Entropy, and Predictability Gain: Core Definitions

Core definitions and basic API for Sections I and II of Juan De Gregorio, David Sánchez, and
Raúl Toral, *"Information-theoretic analysis of temporal dependence in discrete stochastic
processes: Application to precipitation predictability"* (`arXiv:2510.11276v2`), formalized under
standard Lean axioms.

## Main declarations

- `tailBlock`, `initBlock`: suffix and prefix subblock restrictions on finite tuples `Fin u → α`.
- `blockProb`, `condTransProb`: finite-block probabilities and $u$th-order conditional transition
  probabilities of a discrete-time process `X : ℕ → Ω → α` under `μ`.
- `HasOrderCorrelation`, `HasMarkovMemory`: $u$th-order temporal correlation and $m$th-order Markov
  memory predicates, together with conditional-probability, i.i.d. (`m = 0`), and monotonicity
  characterizations.
- `blockEntropy`, `predictabilityGain`, `HasFiniteMemory`, `processMemory`: block Shannon entropy
  $H_r$, predictability gain $\mathcal{G}_u$, finite-memory predicate, and intrinsic memory order
  $m$.
- `cumulativePredictabilityGain`, `totalPredictabilityGain`, `entropyRate`: cumulative gain
  $G(u \to k)$, total predictability gain $G_T$, and entropy rate $h$.
- `localNullHyp`, `globalNullHyp`: local and global null hypotheses $\mathbf{N}_u$ and
  $\mathbf{N}^{(\eta)}$ for memory-order hypothesis testing, with equivalences to absence of
  $(u+1)$th-order correlations and $\eta$th-order Markov memory.

## Source correspondence

Corresponds to Sections I and II of `main_v1.tex`
(`arXiv:2510.11276v2`):
- Eqs. (1)–(2): `blockProb`, `condTransProb`, `HasOrderCorrelation`.
- Eq. (3) and $m = 0$: `HasMarkovMemory`, `hasMarkovMemory_iff_condTransProb`,
  `hasMarkovMemory_zero_iff`, `HasMarkovMemory.mono`.
- Eqs. (4)–(6): `blockEntropy`, `blockEntropy_zero`, `blockEntropy_eq_sum`, `blockEntropy_nonneg`,
  `blockEntropy_le_mul_log_card`, `predictabilityGain`, `HasFiniteMemory`, `processMemory`,
  `processMemory_spec`, `le_processMemory`, `processMemory_le`.
- Eqs. (9), (11)–(12): `cumulativePredictabilityGain`, `totalPredictabilityGain`, `entropyRate`.
- Eqs. (15)–(16): `localNullHyp`, `globalNullHyp`, `localNullHyp_iff_not_hasOrderCorrelation`,
  `globalNullHyp_iff_hasMarkovMemory`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2510_11276

section TupleHelpers

variable {α : Type*}

/-- Suffix subblock of length `m` extracted from a tuple `w : Fin u → α` when `m ≤ u`. -/
def tailBlock {m u : ℕ} (hmu : m ≤ u) (w : Fin u → α) : Fin m → α :=
  fun i ↦ w ⟨u - m + i.1, by omega⟩

/-- Definitional expansion of `tailBlock`. -/
lemma tailBlock_def {m u : ℕ} (hmu : m ≤ u) (w : Fin u → α) :
    tailBlock hmu w = fun i ↦ w ⟨u - m + i.1, by omega⟩ := rfl

/-- Pointwise evaluation of `tailBlock`. -/
@[simp, grind =]
lemma tailBlock_apply {m u : ℕ} (hmu : m ≤ u) (w : Fin u → α) (i : Fin m) :
    tailBlock hmu w i = w ⟨u - m + i.1, by omega⟩ := rfl

/-- Prefix subblock of length `u - m` extracted from a tuple `w : Fin u → α` when `m ≤ u`. -/
def initBlock {m u : ℕ} (hmu : m ≤ u) (w : Fin u → α) : Fin (u - m) → α :=
  fun i ↦ w ⟨i.1, by omega⟩

/-- Definitional expansion of `initBlock`. -/
lemma initBlock_def {m u : ℕ} (hmu : m ≤ u) (w : Fin u → α) :
    initBlock hmu w = fun i ↦ w ⟨i.1, by omega⟩ := rfl

/-- Pointwise evaluation of `initBlock`. -/
@[simp, grind =]
lemma initBlock_apply {m u : ℕ} (hmu : m ≤ u) (w : Fin u → α) (i : Fin (u - m)) :
    initBlock hmu w i = w ⟨i.1, by omega⟩ := rfl

/-- Extracting the full-length tail of `w : Fin u → α` returns `w`. -/
@[simp]
lemma tailBlock_self {u : ℕ} (h : u ≤ u) (w : Fin u → α) : tailBlock h w = w := by
  ext i
  simp [tailBlock_apply]

/-- Extracting the full-length prefix of `w : Fin u → α` returns `w`. -/
@[simp]
lemma initBlock_zero {u : ℕ} (h : 0 ≤ u) (w : Fin u → α) : initBlock h w = w := by
  ext i
  simp [initBlock_apply]

/-- Extracting a length-`k` tail from a length-`m` tail of `w` extracts the length-`k` tail of
`w`. -/
lemma tailBlock_tailBlock {k m u : ℕ} (hkm : k ≤ m) (hmu : m ≤ u) (w : Fin u → α) :
    tailBlock hkm (tailBlock hmu w) = tailBlock (hkm.trans hmu) w := by
  ext i
  simp only [tailBlock_apply]
  congr 1
  ext
  dsimp
  omega

/-- Taking a `(m + 1)`-element suffix of `Fin.snoc w y` commutes with `Fin.snoc`. -/
@[simp]
theorem tailBlock_snoc {m u : ℕ} (hmu : m ≤ u) (w : Fin u → α) (y : α) :
    tailBlock (Nat.succ_le_succ hmu) (Fin.snoc w y) = Fin.snoc (tailBlock hmu w) y := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [tailBlock_apply,
      show (⟨u + 1 - (m + 1) + (Fin.last m).1, by omega⟩ : Fin (u + 1)) = Fin.last u from
        Fin.ext (by dsimp; omega),
      Fin.snoc_last, Fin.snoc_last]
  · rw [tailBlock_apply,
      show (⟨u + 1 - (m + 1) + j.castSucc.1, by omega⟩ : Fin (u + 1)) =
        (⟨u - m + j.1, by omega⟩ : Fin u).castSucc from Fin.ext (by dsimp; omega),
      Fin.snoc_castSucc, Fin.snoc_castSucc, tailBlock_apply]

/-- Prepending an element `x` with `Fin.cons` does not change any `m`-element suffix for `m ≤ u`. -/
@[simp]
theorem tailBlock_cons {m u : ℕ} (hmu : m ≤ u) (x : α) (w : Fin u → α) :
    tailBlock (Nat.le_succ_of_le hmu) (Fin.cons x w) = tailBlock hmu w := by
  ext i
  rw [tailBlock_apply,
    show (⟨u + 1 - m + i.1, by omega⟩ : Fin (u + 1)) =
      (⟨u - m + i.1, by omega⟩ : Fin u).succ from Fin.ext (by dsimp; omega),
    Fin.cons_succ, tailBlock_apply]

end TupleHelpers

section BlockAndTransitionProbabilities

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Probability of observing the finite length-`r` prefix word `w : Fin r → α` in `X` under `μ`. -/
def blockProb (μ : Measure Ω) (X : ℕ → Ω → α) (r : ℕ) (w : Fin r → α) : ℝ :=
  (TauCeti.Probability.prefixLaw μ X r).real {w}

/-- Definitional expansion of `blockProb`. -/
lemma blockProb_def (μ : Measure Ω) (X : ℕ → Ω → α) (r : ℕ) (w : Fin r → α) :
    blockProb μ X r w = (TauCeti.Probability.prefixLaw μ X r).real {w} := rfl

/-- Block probabilities are always nonnegative. -/
theorem blockProb_nonneg (μ : Measure Ω) (X : ℕ → Ω → α) (r : ℕ) (w : Fin r → α) :
    0 ≤ blockProb μ X r w :=
  measureReal_nonneg

private instance isProbabilityMeasure_prefixLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α) (r : ℕ) :
    IsProbabilityMeasure (TauCeti.Probability.prefixLaw μ X r) := by
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  infer_instance

/-- Block probabilities under a probability measure are bounded above by `1`. -/
theorem blockProb_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → α)
    (r : ℕ) (w : Fin r → α) :
    blockProb μ X r w ≤ 1 := by
  rw [blockProb_def]
  exact (measureReal_mono (Set.subset_univ {w})).trans_eq probReal_univ

/-- The empty block of length `0` has probability `1` under any probability measure. -/
@[simp]
theorem blockProb_zero_eq_one (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → α)
    (w : Fin 0 → α) :
    blockProb μ X 0 w = 1 := by
  have huniv : ({w} : Set (Fin 0 → α)) = Set.univ := by
    ext v
    simp [Subsingleton.elim v w]
  rw [blockProb_def, huniv, probReal_univ]

private lemma measureReal_map_singleton_eq_sum {α T S : Type*} [Fintype α]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (ρ : Measure T) [IsFiniteMeasure ρ] {f : T → S} (hf : Measurable f)
    {g : α → T} (hg : Function.Injective g) (s₀ : S)
    (hpre : f ⁻¹' {s₀} = Set.range g) :
    (ρ.map f).real {s₀} = ∑ y : α, ρ.real {g y} := by
  classical
  have hfin : f ⁻¹' {s₀} = ((Finset.univ.image g : Finset T) : Set T) := by
    rw [hpre]
    ext z
    simp
  rw [Measure.real_def, Measure.map_apply hf (measurableSet_singleton s₀), hfin,
    ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _,
    Finset.sum_image fun y₁ _ y₂ _ h ↦ hg h]
  rfl

/-- Marginalizing a `(r + 1)`-block probability over its last coordinate recovers the `r`-block
probability. -/
theorem sum_blockProb_snoc [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : ∀ n, AEMeasurable (X n) μ) {r : ℕ} (w : Fin r → α) :
    ∑ y : α, blockProb μ X (r + 1) (Fin.snoc w y) = blockProb μ X r w := by
  let f : (Fin (r + 1) → α) → (Fin r → α) := fun z i ↦ z i.castSucc
  have hf : Measurable f := Measurable.of_eval fun i ↦ measurable_pi_apply _
  let g : α → (Fin (r + 1) → α) := fun y ↦ Fin.snoc w y
  have hg : Function.Injective g := fun y₁ y₂ h ↦ by
    have h' : g y₁ (Fin.last r) = g y₂ (Fin.last r) := congrFun h (Fin.last r)
    simpa [g] using h'
  have hpre : f ⁻¹' {w} = Set.range g := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, f, g]
    refine ⟨fun h ↦ ⟨z (Fin.last r), ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    · ext i
      refine Fin.lastCases (by simp) (fun j ↦ ?_) i
      simpa using (congrFun h j).symm
    · subst hy
      ext i
      simp
  have hmap : (TauCeti.Probability.prefixLaw μ X (r + 1)).map f =
      TauCeti.Probability.prefixLaw μ X r :=
    TauCeti.Probability.map_prefixLaw_castLE μ (Nat.le_succ r) (fun i ↦ hX i.val)
  have hsum := measureReal_map_singleton_eq_sum (TauCeti.Probability.prefixLaw μ X (r + 1))
    hf hg w hpre
  change ((TauCeti.Probability.prefixLaw μ X (r + 1)).map f).real {w} =
    ∑ y : α, blockProb μ X (r + 1) (Fin.snoc w y) at hsum
  rw [hmap] at hsum
  exact hsum.symm

/-- For a strictly stationary process, marginalizing a `(r + 1)`-block probability over its first
coordinate recovers the `r`-block probability. -/
theorem sum_blockProb_cons [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {r : ℕ} (w : Fin r → α) :
    ∑ x : α, blockProb μ X (r + 1) (Fin.cons x w) = blockProb μ X r w := by
  let f : (Fin (r + 1) → α) → (Fin r → α) := fun z i ↦ z i.succ
  have hf : Measurable f := Measurable.of_eval fun i ↦ measurable_pi_apply _
  let g : α → (Fin (r + 1) → α) := fun x ↦ Fin.cons x w
  have hg : Function.Injective g := fun x₁ x₂ h ↦ by
    have h' : g x₁ 0 = g x₂ 0 := congrFun h 0
    simpa [g] using h'
  have hpre : f ⁻¹' {w} = Set.range g := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, f, g]
    refine ⟨fun h ↦ ⟨z 0, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    · ext i
      refine Fin.cases (by simp) (fun j ↦ ?_) i
      simpa using (congrFun h j).symm
    · subst hx
      ext i
      simp
  have hidx : (fun i : Fin (r + 1) ↦ i.val) ∘ Fin.succ = fun i : Fin r ↦ 1 + i.val := by
    ext i
    simp [Nat.add_comm]
  have hmap : (TauCeti.Probability.prefixLaw μ X (r + 1)).map f =
      TauCeti.Probability.prefixLaw μ X r := by
    rw [TauCeti.Probability.prefixLaw_def,
      TauCeti.Probability.map_blockLaw_reindex μ _ Fin.succ fun i ↦ hX.aemeasurable i.val,
      hidx, hX.blockLaw_add_eq_prefixLaw r 1]
  have hsum := measureReal_map_singleton_eq_sum (TauCeti.Probability.prefixLaw μ X (r + 1))
    hf hg w hpre
  change ((TauCeti.Probability.prefixLaw μ X (r + 1)).map f).real {w} =
    ∑ x : α, blockProb μ X (r + 1) (Fin.cons x w) at hsum
  rw [hmap] at hsum
  exact hsum.symm

/-- Block probabilities of length `r` sum to `1` over all words `w : Fin r → α`. -/
theorem sum_blockProb_eq_one [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : ∀ n, AEMeasurable (X n) μ) (r : ℕ) :
    ∑ w : Fin r → α, blockProb μ X r w = 1 := by
  induction r with
  | zero =>
    rw [Fintype.sum_unique]
    exact blockProb_zero_eq_one μ X default
  | succ r ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (r + 1) ↦ α)).sum_comp, Fintype.sum_prod_type]
    simp_rw [Fin.snocEquiv_apply]
    rw [Finset.sum_comm]
    simp_rw [sum_blockProb_snoc hX, ih]

/-- Extending a prefix `w : Fin u → α` by one symbol `y` cannot increase its block probability. -/
theorem blockProb_snoc_le_blockProb [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : ∀ n, AEMeasurable (X n) μ) (u : ℕ) (w : Fin u → α) (y : α) :
    blockProb μ X (u + 1) (Fin.snoc w y) ≤ blockProb μ X u w := by
  let f : (Fin (u + 1) → α) → (Fin u → α) := fun z i ↦ z i.castSucc
  have hf : Measurable f := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hsub : ({Fin.snoc w y} : Set (Fin (u + 1) → α)) ⊆ f ⁻¹' {w} := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    ext i
    simp [f]
  have hmap : (TauCeti.Probability.prefixLaw μ X (u + 1)).map f =
      TauCeti.Probability.prefixLaw μ X u :=
    TauCeti.Probability.map_prefixLaw_castLE μ (Nat.le_succ u) (fun i ↦ hX i.val)
  rw [blockProb_def, blockProb_def, ← hmap, Measure.real_def, Measure.real_def,
    Measure.map_apply hf (measurableSet_singleton w)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-- For a strictly stationary process, the probability of a block `w : Fin u → α` is bounded above
by the probability of its `m`-element suffix `tailBlock hmu w`. -/
theorem blockProb_le_blockProb_tailBlock [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {m u : ℕ} (hmu : m ≤ u) (w : Fin u → α) :
    blockProb μ X u w ≤ blockProb μ X m (tailBlock hmu w) := by
  have hf : Measurable (tailBlock (α := α) hmu) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hsub : ({w} : Set (Fin u → α)) ⊆ (tailBlock hmu) ⁻¹' {tailBlock hmu w} := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rfl
  have hidx : (fun i : Fin u ↦ i.val) ∘ (fun i : Fin m ↦ (⟨u - m + i.1, by omega⟩ : Fin u)) =
      fun i : Fin m ↦ (u - m) + i.val := by
    ext i
    rfl
  have hmap : (TauCeti.Probability.prefixLaw μ X u).map (tailBlock hmu) =
      TauCeti.Probability.prefixLaw μ X m := by
    rw [TauCeti.Probability.prefixLaw_def]
    change (TauCeti.Probability.blockLaw μ X (fun i : Fin u ↦ i.val)).map
        (fun z : Fin u → α ↦ fun i : Fin m ↦ z ⟨u - m + i.1, by omega⟩) =
      TauCeti.Probability.prefixLaw μ X m
    rw [TauCeti.Probability.map_blockLaw_reindex μ _ _ fun i ↦ hX.aemeasurable i.val, hidx,
      hX.blockLaw_add_eq_prefixLaw m (u - m)]
  rw [blockProb_def, blockProb_def, ← hmap, Measure.real_def, Measure.real_def,
    Measure.map_apply hf (measurableSet_singleton (tailBlock hmu w))]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-- Conditional transition probability `p(y | w)` of observing `y : α` immediately after
prefix `w : Fin u → α`. -/
def condTransProb (μ : Measure Ω) (X : ℕ → Ω → α) (u : ℕ) (w : Fin u → α) (y : α) : ℝ :=
  blockProb μ X (u + 1) (Fin.snoc w y) / blockProb μ X u w

/-- Definitional expansion of `condTransProb`. -/
lemma condTransProb_def (μ : Measure Ω) (X : ℕ → Ω → α) (u : ℕ) (w : Fin u → α) (y : α) :
    condTransProb μ X u w y =
      blockProb μ X (u + 1) (Fin.snoc w y) / blockProb μ X u w := rfl

/-- Conditional transition probabilities are nonnegative. -/
theorem condTransProb_nonneg (μ : Measure Ω) (X : ℕ → Ω → α) (u : ℕ)
    (w : Fin u → α) (y : α) :
    0 ≤ condTransProb μ X u w y :=
  div_nonneg (blockProb_nonneg μ X (u + 1) (Fin.snoc w y)) (blockProb_nonneg μ X u w)

/-- Conditional transition probabilities are bounded above by `1`. -/
theorem condTransProb_le_one [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : ∀ n, AEMeasurable (X n) μ) (u : ℕ) (w : Fin u → α) (y : α) :
    condTransProb μ X u w y ≤ 1 :=
  div_le_one_of_le₀ (blockProb_snoc_le_blockProb hX u w y) (blockProb_nonneg μ X u w)

/-- Conditional transition probabilities given a positive-probability history `w` sum to `1`. -/
theorem sum_condTransProb_eq_one [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : ∀ n, AEMeasurable (X n) μ) {u : ℕ} {w : Fin u → α}
    (hw : 0 < blockProb μ X u w) :
    ∑ y : α, condTransProb μ X u w y = 1 := by
  simp_rw [condTransProb_def, ← Finset.sum_div, sum_blockProb_snoc hX w, div_self hw.ne']

/-- Chain-rule factorization of `(u + 1)`-block probability via `u`-block probability and
conditional transition probability. -/
theorem blockProb_snoc_eq_mul_condTransProb [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : ∀ n, AEMeasurable (X n) μ) (u : ℕ) (w : Fin u → α) (y : α) :
    blockProb μ X (u + 1) (Fin.snoc w y) =
      blockProb μ X u w * condTransProb μ X u w y := by
  rw [condTransProb_def]
  by_cases hw : blockProb μ X u w = 0
  · have hle := blockProb_snoc_le_blockProb hX u w y
    have hnn := blockProb_nonneg μ X (u + 1) (Fin.snoc w y)
    have hzero : blockProb μ X (u + 1) (Fin.snoc w y) = 0 := le_antisymm (hle.trans_eq hw) hnn
    simp [hw, hzero]
  · exact (mul_div_cancel₀ _ hw).symm

end BlockAndTransitionProbabilities

section CorrelationsAndMarkovMemory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Predicate asserting that `X` exhibits `u`th-order temporal correlations (`u ≥ 1`), i.e., some
positive-probability history `w : Fin u → α` and next state `y : α` have distinct `u`th-order and
`(u - 1)`th-order conditional transition probabilities. -/
def HasOrderCorrelation (μ : Measure Ω) (X : ℕ → Ω → α) (u : ℕ) : Prop :=
  1 ≤ u ∧ ∃ (w : Fin u → α) (y : α),
    0 < blockProb μ X u w ∧
      condTransProb μ X u w y ≠
        condTransProb μ X (u - 1) (tailBlock (Nat.sub_le u 1) w) y

/-- Definitional expansion of `HasOrderCorrelation`. -/
lemma hasOrderCorrelation_def (μ : Measure Ω) (X : ℕ → Ω → α) (u : ℕ) :
    HasOrderCorrelation μ X u =
      (1 ≤ u ∧ ∃ (w : Fin u → α) (y : α),
        0 < blockProb μ X u w ∧
          condTransProb μ X u w y ≠
            condTransProb μ X (u - 1) (tailBlock (Nat.sub_le u 1) w) y) := rfl

/-- Predicate asserting that `X` has Markov memory of order `m : ℕ` (including `m = 0` for the
memoryless i.i.d. regime). -/
def HasMarkovMemory (μ : Measure Ω) (X : ℕ → Ω → α) (m : ℕ) : Prop :=
  ∀ (u : ℕ) (hmu : m ≤ u) (w : Fin u → α) (y : α),
    blockProb μ X (u + 1) (Fin.snoc w y) * blockProb μ X m (tailBlock hmu w) =
      blockProb μ X u w * blockProb μ X (m + 1) (Fin.snoc (tailBlock hmu w) y)

/-- Definitional expansion of `HasMarkovMemory`. -/
lemma hasMarkovMemory_def (μ : Measure Ω) (X : ℕ → Ω → α) (m : ℕ) :
    HasMarkovMemory μ X m =
      (∀ (u : ℕ) (hmu : m ≤ u) (w : Fin u → α) (y : α),
        blockProb μ X (u + 1) (Fin.snoc w y) * blockProb μ X m (tailBlock hmu w) =
          blockProb μ X u w * blockProb μ X (m + 1) (Fin.snoc (tailBlock hmu w) y)) := rfl

/-- For a strictly stationary process, `HasMarkovMemory μ X m` holds if and only if for every
`u ≥ m` and positive-probability history `w : Fin u → α`, the `u`th-order transition probabilities
reduce to the `m`th-order transition probabilities conditioned on `tailBlock hmu w`. -/
theorem hasMarkovMemory_iff_condTransProb [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (m : ℕ) :
    HasMarkovMemory μ X m ↔
      ∀ (u : ℕ) (hmu : m ≤ u) (w : Fin u → α) (y : α),
        0 < blockProb μ X u w →
          condTransProb μ X u w y = condTransProb μ X m (tailBlock hmu w) y := by
  refine ⟨fun hm u hmu w y hw ↦ ?_, fun hcond u hmu w y ↦ ?_⟩
  · have hm_pos : 0 < blockProb μ X m (tailBlock hmu w) :=
      lt_of_lt_of_le hw (blockProb_le_blockProb_tailBlock hX hmu w)
    rw [condTransProb_def, condTransProb_def, div_eq_div_iff hw.ne' hm_pos.ne']
    exact (hm u hmu w y).trans (mul_comm _ _)
  · by_cases hw : blockProb μ X u w = 0
    · have hzero : blockProb μ X (u + 1) (Fin.snoc w y) = 0 :=
        le_antisymm ((blockProb_snoc_le_blockProb hX.aemeasurable u w y).trans_eq hw)
          (blockProb_nonneg μ X (u + 1) (Fin.snoc w y))
      simp [hw, hzero]
    · have hw_pos : 0 < blockProb μ X u w :=
        lt_of_le_of_ne (blockProb_nonneg μ X u w) (Ne.symm hw)
      have hm_pos : 0 < blockProb μ X m (tailBlock hmu w) :=
        lt_of_lt_of_le hw_pos (blockProb_le_blockProb_tailBlock hX hmu w)
      have h := hcond u hmu w y hw_pos
      rw [condTransProb_def, condTransProb_def, div_eq_div_iff hw_pos.ne' hm_pos.ne'] at h
      exact h.trans (mul_comm _ _)

omit [MeasurableSpace α] in
private lemma snoc_tailBlock_zero_eq {u : ℕ} (h0u : 0 ≤ u) (w : Fin u → α) (y : α) :
    Fin.snoc (tailBlock h0u w) y = (fun _ : Fin 1 ↦ y) := by
  ext i
  rw [Fin.eq_zero i]
  rfl

/-- Zero-order Markov memory (`HasMarkovMemory μ X 0`) is equivalent to i.i.d. product
factorization of all finite block probabilities. -/
theorem hasMarkovMemory_zero_iff (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → α) :
    HasMarkovMemory μ X 0 ↔
      ∀ (r : ℕ) (w : Fin r → α),
        blockProb μ X r w = ∏ i : Fin r, blockProb μ X 1 (fun _ ↦ w i) := by
  refine ⟨fun hm r ↦ ?_, fun hprod u h0u w y ↦ ?_⟩
  · induction r with
    | zero =>
      intro w
      simp [blockProb_zero_eq_one μ X w]
    | succ r ih =>
      intro w
      have hw_snoc : w = Fin.snoc (Fin.init w) (w (Fin.last r)) := (Fin.snoc_init_self w).symm
      have hm_step := hm r (Nat.zero_le r) (Fin.init w) (w (Fin.last r))
      rw [blockProb_zero_eq_one μ X _, mul_one, snoc_tailBlock_zero_eq] at hm_step
      conv_lhs => rw [hw_snoc, hm_step, ih (Fin.init w)]
      rw [Fin.prod_univ_castSucc]
      rfl
  · rw [blockProb_zero_eq_one μ X _, mul_one, snoc_tailBlock_zero_eq,
      hprod (u + 1) (Fin.snoc w y), hprod u w, Fin.prod_univ_castSucc]
    simp

private lemma mul_eq_mul_of_ratio_eq {a b c d e f : ℝ} (hb : b ≠ 0)
    (h1 : a * b = c * d) (h2 : e * b = f * d) : a * f = c * e := by
  have hmul : a * f * b = c * e * b := by
    calc
      a * f * b = (a * b) * f := by ring
      _ = c * (f * d) := by rw [h1]; ring
      _ = c * (e * b) := by rw [← h2]
      _ = c * e * b := by ring
  exact mul_right_cancel₀ hb hmul

/-- Monotonicity of Markov memory order for strictly stationary processes: if `m ≤ n` and `X` has
memory `m`, then `X` also has memory `n`. -/
theorem HasMarkovMemory.mono [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {m n : ℕ} (hmn : m ≤ n)
    (hm : HasMarkovMemory μ X m) :
    HasMarkovMemory μ X n := by
  intro u hnu w y
  set v : Fin n → α := tailBlock hnu w
  have hmu : m ≤ u := hmn.trans hnu
  have htail : tailBlock hmn v = tailBlock hmu w := tailBlock_tailBlock hmn hnu w
  by_cases hwu : blockProb μ X u w = 0
  · have hzero : blockProb μ X (u + 1) (Fin.snoc w y) = 0 :=
      le_antisymm ((blockProb_snoc_le_blockProb hX.aemeasurable u w y).trans_eq hwu)
        (blockProb_nonneg μ X (u + 1) (Fin.snoc w y))
    simp [hwu, hzero]
  · have hwu_pos : 0 < blockProb μ X u w :=
      lt_of_le_of_ne (blockProb_nonneg μ X u w) (Ne.symm hwu)
    have hwm_pos : 0 < blockProb μ X m (tailBlock hmu w) :=
      lt_of_lt_of_le hwu_pos (blockProb_le_blockProb_tailBlock hX hmu w)
    have h1 := hm u hmu w y
    have h2 := hm n hmn v y
    rw [htail] at h2
    exact mul_eq_mul_of_ratio_eq hwm_pos.ne' h1 h2

end CorrelationsAndMarkovMemory

section BlockEntropyAndMemory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype α]

/-- Block Shannon entropy $H_r = -\sum_{w \in \alpha^r} p(w) \log p(w)$ of block length `r`. -/
def blockEntropy (μ : Measure Ω) (X : ℕ → Ω → α) (r : ℕ) : ℝ :=
  InformationTheory.shannonEntropyReal (TauCeti.Probability.prefixLaw μ X r)

/-- Definitional expansion of `blockEntropy`. -/
lemma blockEntropy_def (μ : Measure Ω) (X : ℕ → Ω → α) (r : ℕ) :
    blockEntropy μ X r =
      InformationTheory.shannonEntropyReal (TauCeti.Probability.prefixLaw μ X r) := rfl

/-- By convention, the block entropy of length `0` vanishes: `H_0 = 0`. -/
@[simp]
theorem blockEntropy_zero (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → α) :
    blockEntropy μ X 0 = 0 := by
  rw [blockEntropy_def, InformationTheory.shannonEntropyReal_def, Fintype.sum_unique]
  change Real.negMulLog (blockProb μ X 0 default) = 0
  rw [blockProb_zero_eq_one μ X default, Real.negMulLog_one]

/-- Explicit sum formula for block entropy: `H_r = -∑ w, p(w) * log p(w)`. -/
theorem blockEntropy_eq_sum (μ : Measure Ω) (X : ℕ → Ω → α) (r : ℕ) :
    blockEntropy μ X r =
      -∑ w : Fin r → α, blockProb μ X r w * Real.log (blockProb μ X r w) := by
  rw [blockEntropy_def, InformationTheory.shannonEntropyReal_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [blockProb_def, Real.negMulLog, neg_mul]

/-- Block entropy is nonnegative under any probability measure. -/
theorem blockEntropy_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α) (r : ℕ) :
    0 ≤ blockEntropy μ X r := by
  rw [blockEntropy_def]
  exact InformationTheory.shannonEntropyReal_nonneg _

/-- Block entropy of length `r` is bounded above by `r * log |α|`. -/
theorem blockEntropy_le_mul_log_card [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → α) (r : ℕ) :
    blockEntropy μ X r ≤ (r : ℝ) * Real.log (Fintype.card α) := by
  rw [blockEntropy_def]
  have hle := InformationTheory.shannonEntropyReal_le_log_card
    (TauCeti.Probability.prefixLaw μ X r)
  rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at hle

/-- Predictability gain `G_u = -(H_{u+2} - 2 * H_{u+1} + H_u)` at lag `u : ℕ`. -/
def predictabilityGain (μ : Measure Ω) (X : ℕ → Ω → α) (u : ℕ) : ℝ :=
  -(blockEntropy μ X (u + 2) - 2 * blockEntropy μ X (u + 1) + blockEntropy μ X u)

/-- Definitional expansion of `predictabilityGain`. -/
lemma predictabilityGain_def (μ : Measure Ω) (X : ℕ → Ω → α) (u : ℕ) :
    predictabilityGain μ X u =
      -(blockEntropy μ X (u + 2) - 2 * blockEntropy μ X (u + 1) + blockEntropy μ X u) := rfl

/-- Predicate asserting that `X` has finite memory, i.e., `predictabilityGain μ X u = 0` for all
sufficiently large `u`. -/
def HasFiniteMemory (μ : Measure Ω) (X : ℕ → Ω → α) : Prop :=
  ∃ η : ℕ, ∀ u, η ≤ u → predictabilityGain μ X u = 0

/-- Definitional expansion of `HasFiniteMemory`. -/
lemma hasFiniteMemory_def (μ : Measure Ω) (X : ℕ → Ω → α) :
    HasFiniteMemory μ X = (∃ η : ℕ, ∀ u, η ≤ u → predictabilityGain μ X u = 0) := rfl

/-- Intrinsic memory order `m = min {η | ∀ u ≥ η, G_u = 0}` of a discrete stochastic process. -/
def processMemory (μ : Measure Ω) (X : ℕ → Ω → α) : ℕ :=
  sInf {η : ℕ | ∀ u, η ≤ u → predictabilityGain μ X u = 0}

/-- Definitional expansion of `processMemory`. -/
lemma processMemory_def (μ : Measure Ω) (X : ℕ → Ω → α) :
    processMemory μ X = sInf {η : ℕ | ∀ u, η ≤ u → predictabilityGain μ X u = 0} := rfl

/-- For any finite-memory process, the predictability gain vanishes at all orders
`u ≥ processMemory`. -/
theorem processMemory_spec {μ : Measure Ω} {X : ℕ → Ω → α} (h : HasFiniteMemory μ X) :
    ∀ u, processMemory μ X ≤ u → predictabilityGain μ X u = 0 :=
  Nat.sInf_mem (show {η : ℕ | ∀ u, η ≤ u → predictabilityGain μ X u = 0}.Nonempty from h)

/-- Lower bound characterization for `processMemory`: if `η` is a lower bound on all memory
candidates, then `η ≤ processMemory μ X`. -/
theorem le_processMemory {μ : Measure Ω} {X : ℕ → Ω → α} (h : HasFiniteMemory μ X) {η : ℕ}
    (hη : ∀ m : ℕ, (∀ u, m ≤ u → predictabilityGain μ X u = 0) → η ≤ m) :
    η ≤ processMemory μ X :=
  le_csInf (show {η : ℕ | ∀ u, η ≤ u → predictabilityGain μ X u = 0}.Nonempty from h) hη

/-- Upper bound characterization for `processMemory`: if `predictabilityGain μ X u = 0` for all
`u ≥ η`, then `processMemory μ X ≤ η`. -/
theorem processMemory_le {μ : Measure Ω} {X : ℕ → Ω → α} {η : ℕ}
    (hη : ∀ u, η ≤ u → predictabilityGain μ X u = 0) :
    processMemory μ X ≤ η :=
  Nat.sInf_le hη

/-- Cumulative predictability gain `G(u → k)` from order `u` to order `k` (`u ≤ k`). -/
def cumulativePredictabilityGain (μ : Measure Ω) (X : ℕ → Ω → α)
    (u k : ℕ) (huk : u ≤ k) : ℝ :=
  ∑ w : Fin k → α, blockProb μ X k w *
    ∑ y : α, condTransProb μ X k w y *
      Real.log (condTransProb μ X k w y / condTransProb μ X u (tailBlock huk w) y)

/-- Definitional expansion of `cumulativePredictabilityGain`. -/
lemma cumulativePredictabilityGain_def (μ : Measure Ω) (X : ℕ → Ω → α)
    (u k : ℕ) (huk : u ≤ k) :
    cumulativePredictabilityGain μ X u k huk =
      ∑ w : Fin k → α, blockProb μ X k w *
        ∑ y : α, condTransProb μ X k w y *
          Real.log (condTransProb μ X k w y / condTransProb μ X u (tailBlock huk w) y) := rfl

/-- Expression of `cumulativePredictabilityGain` as a `blockProb`-weighted average of
`InformationTheory.discreteKLDiv`. -/
lemma cumulativePredictabilityGain_eq_sum_discreteKLDiv (μ : Measure Ω) (X : ℕ → Ω → α)
    (u k : ℕ) (huk : u ≤ k) :
    cumulativePredictabilityGain μ X u k huk =
      ∑ w : Fin k → α, blockProb μ X k w *
        InformationTheory.discreteKLDiv
          (condTransProb μ X k w) (condTransProb μ X u (tailBlock huk w)) := by
  rw [cumulativePredictabilityGain_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [InformationTheory.discreteKLDiv_eq_sum]

/-- Cumulative predictability gain from `u` to `u` vanishes: `G(u → u) = 0`. -/
@[simp]
theorem cumulativePredictabilityGain_self (μ : Measure Ω) (X : ℕ → Ω → α) (u : ℕ) :
    cumulativePredictabilityGain μ X u u le_rfl = 0 := by
  simp [cumulativePredictabilityGain_eq_sum_discreteKLDiv]

/-- For a strictly stationary process, cumulative predictability gain `G(u → k)` is nonnegative. -/
theorem cumulativePredictabilityGain_nonneg [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {u k : ℕ} (huk : u ≤ k) :
    0 ≤ cumulativePredictabilityGain μ X u k huk := by
  rw [cumulativePredictabilityGain_eq_sum_discreteKLDiv]
  refine Finset.sum_nonneg fun w _ ↦ ?_
  by_cases hw : blockProb μ X k w = 0
  · simp [hw]
  · have hw_pos : 0 < blockProb μ X k w :=
      lt_of_le_of_ne (blockProb_nonneg μ X k w) (Ne.symm hw)
    have hu_pos : 0 < blockProb μ X u (tailBlock huk w) :=
      lt_of_lt_of_le hw_pos (blockProb_le_blockProb_tailBlock hX huk w)
    refine mul_nonneg hw_pos.le (InformationTheory.discreteKLDiv_nonneg
      (fun y ↦ condTransProb_nonneg μ X k w y)
      (fun y ↦ condTransProb_nonneg μ X u (tailBlock huk w) y)
      (sum_condTransProb_eq_one hX.aemeasurable hw_pos)
      (sum_condTransProb_eq_one hX.aemeasurable hu_pos)
      fun y hy ↦ ?_)
    rw [condTransProb_def, div_eq_zero_iff] at hy
    have hnum_u : blockProb μ X (u + 1) (Fin.snoc (tailBlock huk w) y) = 0 :=
      hy.resolve_right hu_pos.ne'
    have hle := blockProb_le_blockProb_tailBlock hX (Nat.succ_le_succ huk) (Fin.snoc w y)
    rw [tailBlock_snoc huk w y, hnum_u] at hle
    have hnum_k : blockProb μ X (k + 1) (Fin.snoc w y) = 0 :=
      le_antisymm hle (blockProb_nonneg μ X (k + 1) (Fin.snoc w y))
    simp [condTransProb_def, hnum_k]

/-- Total predictability gain `G_T = ∑' l, G_l` summed over all orders `l : ℕ`. -/
def totalPredictabilityGain (μ : Measure Ω) (X : ℕ → Ω → α) : ℝ :=
  ∑' l : ℕ, predictabilityGain μ X l

/-- Definitional expansion of `totalPredictabilityGain`. -/
lemma totalPredictabilityGain_def (μ : Measure Ω) (X : ℕ → Ω → α) :
    totalPredictabilityGain μ X = ∑' l : ℕ, predictabilityGain μ X l := rfl

/-- For a finite-memory process with bound `η`, `totalPredictabilityGain` reduces to the finite sum
over `Finset.range η`. -/
theorem totalPredictabilityGain_eq_sum {μ : Measure Ω} {X : ℕ → Ω → α} {η : ℕ}
    (hη : ∀ u, η ≤ u → predictabilityGain μ X u = 0) :
    totalPredictabilityGain μ X = ∑ l ∈ Finset.range η, predictabilityGain μ X l :=
  tsum_eq_sum fun l hl ↦ hη l (by simp only [Finset.mem_range, not_lt] at hl; exact hl)

/-- Entropy rate `h = lim_{r → ∞} H_r / r` of a discrete stochastic process. -/
def entropyRate (μ : Measure Ω) (X : ℕ → Ω → α) : ℝ :=
  Filter.limUnder Filter.atTop (fun r : ℕ ↦ blockEntropy μ X r / (r : ℝ))

/-- Definitional expansion of `entropyRate`. -/
lemma entropyRate_def (μ : Measure Ω) (X : ℕ → Ω → α) :
    entropyRate μ X = Filter.limUnder Filter.atTop (fun r : ℕ ↦ blockEntropy μ X r / (r : ℝ)) := rfl

end BlockEntropyAndMemory

section HypothesisTesting

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Local null hypothesis `N_u` asserting that `(u + 1)`th-order transition probabilities reduce to
`u`th-order transition probabilities without loss of information. -/
def localNullHyp (μ : Measure Ω) (X : ℕ → Ω → α) (u : ℕ) : Prop :=
  ∀ (w : Fin (u + 1) → α) (y : α),
    blockProb μ X (u + 2) (Fin.snoc w y) * blockProb μ X u (tailBlock (Nat.le_succ u) w) =
      blockProb μ X (u + 1) w *
        blockProb μ X (u + 1) (Fin.snoc (tailBlock (Nat.le_succ u) w) y)

/-- Definitional expansion of `localNullHyp`. -/
lemma localNullHyp_def (μ : Measure Ω) (X : ℕ → Ω → α) (u : ℕ) :
    localNullHyp μ X u =
      (∀ (w : Fin (u + 1) → α) (y : α),
        blockProb μ X (u + 2) (Fin.snoc w y) * blockProb μ X u (tailBlock (Nat.le_succ u) w) =
          blockProb μ X (u + 1) w *
            blockProb μ X (u + 1) (Fin.snoc (tailBlock (Nat.le_succ u) w) y)) := rfl

/-- Global null hypothesis `N^(η)` asserting that `localNullHyp μ X u` holds for all `u ≥ η`. -/
def globalNullHyp (μ : Measure Ω) (X : ℕ → Ω → α) (η : ℕ) : Prop :=
  ∀ u, η ≤ u → localNullHyp μ X u

/-- Definitional expansion of `globalNullHyp`. -/
lemma globalNullHyp_def (μ : Measure Ω) (X : ℕ → Ω → α) (η : ℕ) :
    globalNullHyp μ X η = (∀ u, η ≤ u → localNullHyp μ X u) := rfl

private lemma condTransProb_pred_succ (μ : Measure Ω) (X : ℕ → Ω → α)
    (u : ℕ) (w : Fin (u + 1) → α) (y : α) :
    condTransProb μ X (u + 1 - 1) (tailBlock (Nat.sub_le (u + 1) 1) w) y =
      condTransProb μ X u (tailBlock (Nat.le_succ u) w) y := by
  have h : ∀ (k : ℕ) (hk : k = u) (hle : k ≤ u + 1),
      condTransProb μ X k (tailBlock hle w) y =
        condTransProb μ X u (tailBlock (Nat.le_succ u) w) y := by
    rintro k rfl hle
    rfl
  exact h (u + 1 - 1) (Nat.add_sub_cancel u 1) (Nat.sub_le (u + 1) 1)

/-- For a strictly stationary process, `localNullHyp μ X u` holds if and only if the process does
not exhibit `(u + 1)`th-order temporal correlations. -/
theorem localNullHyp_iff_not_hasOrderCorrelation [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (u : ℕ) :
    localNullHyp μ X u ↔ ¬ HasOrderCorrelation μ X (u + 1) := by
  rw [localNullHyp_def, hasOrderCorrelation_def, not_and, not_exists]
  refine ⟨fun hloc _ w ⟨y, hw, hne⟩ ↦ ?_, fun hnot w y ↦ ?_⟩
  · have hu_pos : 0 < blockProb μ X u (tailBlock (Nat.le_succ u) w) :=
      lt_of_lt_of_le hw (blockProb_le_blockProb_tailBlock hX (Nat.le_succ u) w)
    apply hne
    rw [condTransProb_pred_succ, condTransProb_def, condTransProb_def,
      div_eq_div_iff hw.ne' hu_pos.ne']
    exact (hloc w y).trans (mul_comm _ _)
  · have hnot' := hnot (Nat.le_add_left 1 u) w
    push Not at hnot'
    by_cases hw : blockProb μ X (u + 1) w = 0
    · have hzero : blockProb μ X (u + 2) (Fin.snoc w y) = 0 :=
        le_antisymm ((blockProb_snoc_le_blockProb hX.aemeasurable (u + 1) w y).trans_eq hw)
          (blockProb_nonneg μ X (u + 2) (Fin.snoc w y))
      simp [hw, hzero]
    · have hw_pos : 0 < blockProb μ X (u + 1) w :=
        lt_of_le_of_ne (blockProb_nonneg μ X (u + 1) w) (Ne.symm hw)
      have hu_pos : 0 < blockProb μ X u (tailBlock (Nat.le_succ u) w) :=
        lt_of_lt_of_le hw_pos (blockProb_le_blockProb_tailBlock hX (Nat.le_succ u) w)
      have heq := hnot' y hw_pos
      rw [condTransProb_pred_succ, condTransProb_def, condTransProb_def,
        div_eq_div_iff hw_pos.ne' hu_pos.ne'] at heq
      exact heq.trans (mul_comm _ _)

/-- For a strictly stationary process, the global null hypothesis `globalNullHyp μ X η` is
equivalent to `HasMarkovMemory μ X η`. -/
theorem globalNullHyp_iff_hasMarkovMemory [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (η : ℕ) :
    globalNullHyp μ X η ↔ HasMarkovMemory μ X η := by
  refine ⟨fun hg v hηv ↦ ?_, fun hm u hηu w y ↦ ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hηv
    induction d with
    | zero =>
      intro w y
      have h0 : tailBlock (Nat.le_add_right η 0) w = w := tailBlock_self _ w
      rw [h0, mul_comm]
      rfl
    | succ d ih =>
      intro w y
      set u : ℕ := η + d
      have hηu : η ≤ u := Nat.le_add_right η d
      set w' : Fin u → α := tailBlock (Nat.le_succ u) w
      have htail : tailBlock hηu w' = tailBlock (Nat.le_add_right η (d + 1)) w :=
        tailBlock_tailBlock hηu (Nat.le_succ u) w
      set z : Fin η → α := tailBlock (Nat.le_add_right η (d + 1)) w
      change blockProb μ X (u + 2) (Fin.snoc w y) * blockProb μ X η z =
        blockProb μ X (u + 1) w * blockProb μ X (η + 1) (Fin.snoc z y)
      by_cases hw : blockProb μ X (u + 1) w = 0
      · have hzero : blockProb μ X (u + 2) (Fin.snoc w y) = 0 :=
          le_antisymm ((blockProb_snoc_le_blockProb hX.aemeasurable (u + 1) w y).trans_eq hw)
            (blockProb_nonneg μ X (u + 2) (Fin.snoc w y))
        rw [hzero, hw, zero_mul, zero_mul]
      · have hw_pos : 0 < blockProb μ X (u + 1) w :=
          lt_of_le_of_ne (blockProb_nonneg μ X (u + 1) w) (Ne.symm hw)
        have hw'_pos : 0 < blockProb μ X u w' :=
          lt_of_lt_of_le hw_pos (blockProb_le_blockProb_tailBlock hX (Nat.le_succ u) w)
        have hloc := hg u hηu w y
        have hih := ih hηu w' y
        rw [htail] at hih
        exact mul_eq_mul_of_ratio_eq hw'_pos.ne' hloc
          (((mul_comm _ _).trans hih.symm).trans (mul_comm _ _))
  · set v : Fin u → α := tailBlock (Nat.le_succ u) w
    have hηu1 : η ≤ u + 1 := Nat.le_succ_of_le hηu
    have htail : tailBlock hηu v = tailBlock hηu1 w :=
      tailBlock_tailBlock hηu (Nat.le_succ u) w
    by_cases hw : blockProb μ X (u + 1) w = 0
    · have hzero : blockProb μ X (u + 2) (Fin.snoc w y) = 0 :=
        le_antisymm ((blockProb_snoc_le_blockProb hX.aemeasurable (u + 1) w y).trans_eq hw)
          (blockProb_nonneg μ X (u + 2) (Fin.snoc w y))
      simp [hw, hzero]
    · have hw_pos : 0 < blockProb μ X (u + 1) w :=
        lt_of_le_of_ne (blockProb_nonneg μ X (u + 1) w) (Ne.symm hw)
      have hη_pos : 0 < blockProb μ X η (tailBlock hηu1 w) :=
        lt_of_lt_of_le hw_pos (blockProb_le_blockProb_tailBlock hX hηu1 w)
      have h1 := hm (u + 1) hηu1 w y
      have h2 := hm u hηu v y
      rw [htail] at h2
      exact mul_eq_mul_of_ratio_eq hη_pos.ne' h1 h2

end HypothesisTesting

section BenchmarkExamples

private lemma all_eq_snoc_iff {α : Type*} {n : ℕ} (w : Fin n → α) (y : α) :
    (∀ i j : Fin (n + 1), (Fin.snoc w y : Fin (n + 1) → α) i =
        (Fin.snoc w y : Fin (n + 1) → α) j) ↔
      (∀ i j : Fin n, w i = w j) ∧ (∀ i : Fin n, w i = y) := by
  refine ⟨fun h ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun ⟨hw, hy⟩ i j ↦ ?_⟩
  · simpa using h i.castSucc j.castSucc
  · simpa using h i.castSucc (Fin.last n)
  · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rfl
    · simp [(hy j').symm]
    · simp [hy i']
    · simp [hw i' j']

private lemma blockProb_constBool_succ (r : ℕ) (w : Fin (r + 1) → Bool) :
    blockProb (PMF.uniformFintype Bool).toMeasure (fun _ (b : Bool) ↦ b) (r + 1) w =
      if ∀ i j : Fin (r + 1), w i = w j then (2 : ℝ)⁻¹ else 0 := by
  let μ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let φ : Bool → (Fin (r + 1) → Bool) := fun b _ ↦ b
  have hφ : Measurable φ := Measurable.of_eval fun _ ↦ measurable_id
  rw [blockProb_def, TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  change (μ.map φ).real {w} = _
  rw [Measure.real_def, Measure.map_apply hφ (measurableSet_singleton w)]
  split_ifs with hw
  · have hpre : φ ⁻¹' {w} = {w 0} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff, φ]
      refine ⟨fun hb ↦ congrFun hb 0, fun hb ↦ ?_⟩
      subst hb
      exact funext fun i ↦ hw 0 i
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, Fintype.card_bool]
    norm_num
  · have hpre : φ ⁻¹' {w} = ∅ := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, φ]
      exact fun hb ↦ hw fun i j ↦ (congrFun hb i).symm.trans (congrFun hb j)
    simp [hpre]

/-- Non-vacuity and memory-order separation benchmark on the stationary binary persistence chain
`X n b = b` with uniform initial state on `Bool`: `X` is strictly stationary with first-order
correlations, memory order `processMemory = 1`, `HasMarkovMemory 1`, `¬ HasMarkovMemory 0`,
`globalNullHyp 1`, and `¬ globalNullHyp 0`. -/
theorem exists_stationary_bool_memory_one :
    ∃ (μ : Measure Bool) (X : ℕ → Bool → Bool),
      IsProbabilityMeasure μ ∧ IsStationaryProcess X μ ∧
        HasOrderCorrelation μ X 1 ∧ HasMarkovMemory μ X 1 ∧ ¬ HasMarkovMemory μ X 0 ∧
          HasFiniteMemory μ X ∧ processMemory μ X = 1 ∧
            globalNullHyp μ X 1 ∧ ¬ globalNullHyp μ X 0 := by
  let μ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let X : ℕ → Bool → Bool := fun _ b ↦ b
  have hstat : IsStationaryProcess X μ := by
    simpa [X] using isStationaryProcess_orbit (MeasurePreserving.id μ) measurable_id
  have hcorr : HasOrderCorrelation μ X 1 := by
    refine ⟨le_rfl, fun _ ↦ true, true, ?_, ?_⟩
    · dsimp [μ, X]
      rw [blockProb_constBool_succ 0 (fun _ ↦ true)]
      simp
    · have h1 : condTransProb μ X 1 (fun _ ↦ true) true = 1 := by
        dsimp [μ, X]
        rw [condTransProb_def,
          show Fin.snoc (fun _ : Fin 1 ↦ true) true = (fun _ : Fin 2 ↦ true) by
            ext i; fin_cases i <;> rfl,
          blockProb_constBool_succ 1 (fun _ ↦ true),
          blockProb_constBool_succ 0 (fun _ ↦ true)]
        simp
      have h0 : condTransProb μ X (1 - 1)
          (tailBlock (Nat.sub_le 1 1) (fun _ : Fin 1 ↦ true)) true = (2 : ℝ)⁻¹ := by
        rw [condTransProb_pred_succ μ X 0 (fun _ : Fin 1 ↦ true) true]
        have hsnoc : Fin.snoc (tailBlock (Nat.le_succ 0) (fun _ : Fin 1 ↦ true)) true =
            (fun _ : Fin 1 ↦ true) := by
          ext i
          rw [Fin.eq_zero i]
          rfl
        dsimp [μ, X]
        rw [condTransProb_def, hsnoc, blockProb_zero_eq_one,
          blockProb_constBool_succ 0 (fun _ ↦ true)]
        simp
      rw [h1, h0]
      norm_num
  have hglob1 : globalNullHyp μ X 1 := by
    intro u hu w y
    obtain ⟨u', hu'⟩ := Nat.exists_eq_add_of_le hu
    rw [Nat.add_comm] at hu'
    subst hu'
    dsimp [μ, X]
    rw [blockProb_constBool_succ (u' + 2) (Fin.snoc w y),
      blockProb_constBool_succ u' (tailBlock (Nat.le_succ (u' + 1)) w),
      blockProb_constBool_succ (u' + 1) w,
      blockProb_constBool_succ (u' + 1) (Fin.snoc (tailBlock (Nat.le_succ (u' + 1)) w) y)]
    by_cases hw : ∀ i j : Fin (u' + 2), w i = w j
    · have htail : ∀ i j : Fin (u' + 1),
          tailBlock (Nat.le_succ (u' + 1)) w i = tailBlock (Nat.le_succ (u' + 1)) w j :=
        fun i j ↦ hw _ _
      split_ifs with h1 h2 h3
      · rfl
      · exact False.elim (h2 ((all_eq_snoc_iff _ y).2
          ⟨htail, fun i ↦ ((all_eq_snoc_iff w y).1 h1).2 _⟩))
      · exact False.elim (h1 ((all_eq_snoc_iff w y).2
          ⟨hw, fun i ↦ (hw i ⟨(u' + 2) - (u' + 1) + 0, by omega⟩).trans
            (((all_eq_snoc_iff _ y).1 h3).2 0)⟩))
      · simp
    · have hsnoc : ¬ ∀ i j : Fin (u' + 3), (Fin.snoc w y : Fin (u' + 3) → Bool) i =
          (Fin.snoc w y : Fin (u' + 3) → Bool) j :=
        fun h ↦ hw ((all_eq_snoc_iff w y).1 h).1
      split_ifs with h1 <;> first | exact False.elim (hsnoc h1) | simp
  have hmem1 : HasMarkovMemory μ X 1 := (globalNullHyp_iff_hasMarkovMemory hstat 1).1 hglob1
  have hnot_glob0 : ¬ globalNullHyp μ X 0 := fun hg ↦
    ((localNullHyp_iff_not_hasOrderCorrelation hstat 0).1 (hg 0 le_rfl)) hcorr
  have hnot_mem0 : ¬ HasMarkovMemory μ X 0 := fun hm ↦
    hnot_glob0 ((globalNullHyp_iff_hasMarkovMemory hstat 0).2 hm)
  have hent_succ : ∀ r : ℕ, blockEntropy μ X (r + 1) = Real.log 2 := by
    intro r
    rw [blockEntropy_eq_sum]
    let wt : Fin (r + 1) → Bool := fun _ ↦ true
    let wf : Fin (r + 1) → Bool := fun _ ↦ false
    have htf : wt ≠ wf := fun h ↦ by have := congrFun h 0; simp [wt, wf] at this
    have hsum : (∑ w : Fin (r + 1) → Bool,
        blockProb μ X (r + 1) w * Real.log (blockProb μ X (r + 1) w)) = -Real.log 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({wt, wf} : Finset (Fin (r + 1) → Bool)))
        fun w _ hw_mem ↦ ?_]
      · have hwt : blockProb μ X (r + 1) wt = (2 : ℝ)⁻¹ := by
          dsimp [μ, X]
          rw [blockProb_constBool_succ r wt]
          simp [wt]
        have hwf : blockProb μ X (r + 1) wf = (2 : ℝ)⁻¹ := by
          dsimp [μ, X]
          rw [blockProb_constBool_succ r wf]
          simp [wf]
        rw [Finset.sum_pair htf, hwt, hwf, Real.log_inv]
        ring
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
        have hnot : ¬ ∀ i j : Fin (r + 1), w i = w j := by
          intro hw0
          cases hb : w 0
          · exact hw_mem.2 (funext fun i ↦ (hw0 0 i).symm.trans hb)
          · exact hw_mem.1 (funext fun i ↦ (hw0 0 i).symm.trans hb)
        dsimp [μ, X]
        rw [blockProb_constBool_succ r w]
        split_ifs
        exact zero_mul _
    rw [hsum, neg_neg]
  have hgain0 : predictabilityGain μ X 0 = Real.log 2 := by
    rw [predictabilityGain_def, blockEntropy_zero, hent_succ 0, hent_succ 1]
    ring
  have hgain_succ : ∀ u : ℕ, predictabilityGain μ X (u + 1) = 0 := by
    intro u
    rw [predictabilityGain_def, hent_succ u, hent_succ (u + 1), hent_succ (u + 2)]
    ring
  have hfin : HasFiniteMemory μ X := ⟨1, fun u hu ↦ by
    obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [Nat.add_comm]
    exact hgain_succ u'⟩
  have hpmem : processMemory μ X = 1 := by
    refine le_antisymm (processMemory_le fun u hu ↦ ?_) (le_processMemory hfin fun m hm ↦ ?_)
    · obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le hu
      rw [Nat.add_comm]
      exact hgain_succ u'
    · by_contra! hm0
      have hm_eq : m = 0 := Nat.lt_one_iff.1 hm0
      have h0 := hm 0 (hm_eq ▸ le_rfl)
      rw [hgain0] at h0
      exact (Real.log_pos (by norm_num)).ne' h0
  exact ⟨μ, X, inferInstance, hstat, hcorr, hmem1, hnot_mem0, hfin, hpmem, hglob1, hnot_glob0⟩

end BenchmarkExamples

end Papers.arxiv_2510_11276

end

end

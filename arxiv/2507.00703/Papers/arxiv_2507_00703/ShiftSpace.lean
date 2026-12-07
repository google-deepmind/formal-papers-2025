module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, "Variational principles for
   BS dimension under amenable group actions", arXiv:2507.00703,
   https://arxiv.org/abs/2507.00703v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import Papers.arxiv_2507_00703.Defs
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two-Sided Shift Space and Interval Følner Sequences

Defines the two-sided shift space `ShiftSeq α` (`ℤ → α`) equipped with the dyadically weighted
metric `Dynamics.shiftWeightedDist`, compactness, Borel measurability, continuous shift action by
`Multiplicative ℤ`, the scoped `0-1` metric on `Bool`, cylinder measure identities for product
measures on `ShiftSeq Bool`, and interval Følner sequences including `stdFolner` in
`Multiplicative ℤ`.

## Main declarations

- `ShiftSeq`, `shiftSeqHomeomorph`, `instMetricSpaceShiftSeq`, `instCompactSpaceShiftSeq`,
  `instBorelSpaceShiftSeq`, `instMulActionShiftSeq`, `instContinuousConstSMulShiftSeq`: two-sided
  shift dynamical system over a bounded metric alphabet.
- `instMetricSpaceBool`: scoped `0-1` discrete metric on `Bool`.
- `dist_zero_le_dist_shiftSeq`, `dist_bool_eq_ite`, `dist_shiftSeq_bool_le_of_eq_on_Icc`,
  `isClosed_shiftSeq_coord_eq`, `shiftSeq_bool_infinitePi_map_pi_eq`: metric and cylinder-measure
  lemmas on `ShiftSeq`.
- `isFolnerSeq_interval`, `stdFolner`, `isFolnerSeq_stdFolner`, `tendsto_card_stdFolner_div_log`,
  `tendsto_ofReal_exp_neg_mul_add`: interval Følner sequences and exponential decay helper.
-/

public section

open Dynamics ENNReal Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal Pointwise symmDiff

namespace Papers.arxiv_2507_00703

section ShiftSpace

/-- Two-sided sequence space `ℤ → α` equipped with the dyadically weighted shift metric
`d(x, y) = ∑' k : ℤ, dist (x k) (y k) / 2 ^ k.natAbs` for a bounded metric alphabet `α`. -/
@[ext]
structure ShiftSeq (α : Type*) where
  /-- Coordinate sequence indexed by `ℤ`. -/
  val : ℤ → α

/-- Dyadically weighted distance on `ShiftSeq α` inherited from `Dynamics.shiftWeightedDist`. -/
noncomputable instance instDistShiftSeq {α : Type*} [PseudoMetricSpace α] :
    Dist (ShiftSeq α) where dist x y := shiftWeightedDist x.val y.val

/-- Definitional unfolding of `dist` on `ShiftSeq α`. -/
theorem dist_shiftSeq_def {α : Type*} [PseudoMetricSpace α] (x y : ShiftSeq α) :
    dist x y = shiftWeightedDist x.val y.val := by rfl

/-- Pseudometric space structure on `ShiftSeq α` for any bounded pseudometric space `α`. -/
noncomputable instance instPseudoMetricSpaceShiftSeq {α : Type*} [PseudoMetricSpace α]
    [BoundedSpace α] : PseudoMetricSpace (ShiftSeq α) :=
  @PseudoMetricSpace.induced (ShiftSeq α) (ℤ → α) ShiftSeq.val (shiftWeightedPseudoMetricSpace α)

/-- Metric space structure on `ShiftSeq α` for any bounded metric space `α`. -/
noncomputable instance instMetricSpaceShiftSeq {α : Type*} [MetricSpace α] [BoundedSpace α] :
    MetricSpace (ShiftSeq α) :=
  @MetricSpace.induced (ShiftSeq α) (ℤ → α) ShiftSeq.val (fun _ _ h ↦ ShiftSeq.ext h)
    (shiftWeightedMetricSpace α)

/-- Homeomorphism between `ShiftSeq α` and the product space `ℤ → α`. -/
def shiftSeqHomeomorph (α : Type*) [PseudoMetricSpace α] [BoundedSpace α] :
    ShiftSeq α ≃ₜ (ℤ → α) where
  toFun x := x.val
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := let _ := shiftWeightedPseudoMetricSpace α; continuous_induced_dom
  continuous_invFun :=
    let _ := shiftWeightedPseudoMetricSpace α; continuous_induced_rng.mpr continuous_id

/-- Evaluates `shiftSeqHomeomorph` as the underlying coordinate sequence. -/
@[simp]
theorem shiftSeqHomeomorph_apply {α : Type*} [PseudoMetricSpace α] [BoundedSpace α]
    (x : ShiftSeq α) : shiftSeqHomeomorph α x = x.val := by rfl

/-- Evaluates `(shiftSeqHomeomorph α).symm` on a coordinate sequence. -/
@[simp]
theorem shiftSeqHomeomorph_symm_apply {α : Type*} [PseudoMetricSpace α] [BoundedSpace α]
    (f : ℤ → α) : (shiftSeqHomeomorph α).symm f = ⟨f⟩ := by rfl

/-- Compactness of `ShiftSeq α` when `α` is compact. -/
instance instCompactSpaceShiftSeq {α : Type*} [PseudoMetricSpace α] [CompactSpace α] :
    CompactSpace (ShiftSeq α) := (shiftSeqHomeomorph α).symm.compactSpace

/-- Nonemptiness of `ShiftSeq α` when `α` is nonempty. -/
instance instNonemptyShiftSeq {α : Type*} [Nonempty α] : Nonempty (ShiftSeq α) :=
  let ⟨a⟩ := ‹Nonempty α›; ⟨⟨fun _ ↦ a⟩⟩

/-- Borel measurable space on `ShiftSeq α`. -/
noncomputable instance instMeasurableSpaceShiftSeq {α : Type*} [PseudoMetricSpace α]
    [BoundedSpace α] : MeasurableSpace (ShiftSeq α) := borel (ShiftSeq α)

/-- `ShiftSeq α` is a `BorelSpace`. -/
instance instBorelSpaceShiftSeq {α : Type*} [PseudoMetricSpace α] [BoundedSpace α] :
    BorelSpace (ShiftSeq α) := ⟨rfl⟩

/-- Left shift action of `Multiplicative ℤ` on `ShiftSeq α`. -/
instance instMulActionShiftSeq (α : Type*) : MulAction (Multiplicative ℤ) (ShiftSeq α) where
  smul g x := ⟨fun j ↦ x.val (j + g.toAdd)⟩
  one_smul x := by ext j; exact congrArg x.val (add_zero j)
  mul_smul g h x := by ext j; exact congrArg x.val (by rw [toAdd_mul]; ring)

/-- Coordinate evaluation of the shift action on `ShiftSeq α`. -/
@[simp, grind =]
theorem shiftSeq_smul_val {α : Type*} (g : Multiplicative ℤ) (x : ShiftSeq α) (j : ℤ) :
    (g • x).val j = x.val (j + g.toAdd) := by rfl

/-- Continuity of the shift action of `Multiplicative ℤ` on `ShiftSeq α`. -/
instance instContinuousConstSMulShiftSeq {α : Type*} [PseudoMetricSpace α] [BoundedSpace α] :
    ContinuousConstSMul (Multiplicative ℤ) (ShiftSeq α) where
  continuous_const_smul g := (shiftSeqHomeomorph α).symm.continuous.comp (continuous_pi fun j ↦
    (continuous_apply (j + g.toAdd)).comp (shiftSeqHomeomorph α).continuous)

/-- Scoped discrete `0-1` metric instance on `Bool` from `Dynamics.boolDiscreteMetricSpace`. -/
scoped instance instMetricSpaceBool : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace

/-- Coordinate `0` distance is bounded above by the weighted shift distance on `ShiftSeq α`. -/
theorem dist_zero_le_dist_shiftSeq {α : Type*} [PseudoMetricSpace α] [BoundedSpace α]
    (x y : ShiftSeq α) : dist (x.val 0) (y.val 0) ≤ dist x y := by
  simpa [dist_shiftSeq_def] using div_two_pow_le_shiftWeightedDist x.val y.val 0

/-- Explicit `0-1` formula for the scoped discrete metric on `Bool`. -/
theorem dist_bool_eq_ite (a b : Bool) : dist a b = if a = b then 0 else 1 := by
  cases a <;> cases b <;> rfl

/-- Agreement on `|k| ≤ R` bounds the weighted shift distance on `ShiftSeq Bool` by
`2 / 2 ^ R`. -/
theorem dist_shiftSeq_bool_le_of_eq_on_Icc {x y : ShiftSeq Bool} (R : ℕ)
    (heq : ∀ k : ℤ, k.natAbs ≤ R → x.val k = y.val k) : dist x y ≤ 2 / (2 : ℝ) ^ R :=
  (shiftWeightedDist_le_of_eq_on_Icc heq).trans ((mul_le_mul_of_nonneg_right
    (Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ by
      rw [dist_bool_eq_ite]; split_ifs <;> norm_num) (by positivity)).trans_eq (one_mul _))

/-- Coordinate fiber `{x : ShiftSeq α | x.val j = a}` is closed in `ShiftSeq α`. -/
theorem isClosed_shiftSeq_coord_eq {α : Type*} [PseudoMetricSpace α] [BoundedSpace α]
    [T2Space α] (j : ℤ) (a : α) : IsClosed {x : ShiftSeq α | x.val j = a} :=
  isClosed_eq ((continuous_apply j).comp (shiftSeqHomeomorph α).continuous) continuous_const

/-- Cylinder measure of a finite rectangle under the pushforward of `Measure.infinitePi μc`
to `ShiftSeq Bool`. -/
theorem shiftSeq_bool_infinitePi_map_pi_eq (μc : ℤ → Measure Bool)
    [∀ j, IsProbabilityMeasure (μc j)] (I : Finset ℤ) (t : ℤ → Set Bool) :
    ((Measure.infinitePi μc).map (shiftSeqHomeomorph Bool).symm)
        {x : ShiftSeq Bool | ∀ j ∈ I, x.val j ∈ t j} = ∏ j ∈ I, μc j (t j) := by
  have hm : MeasurableSet {x : ShiftSeq Bool | ∀ j ∈ I, x.val j ∈ t j} := by
    rw [show {x : ShiftSeq Bool | ∀ j ∈ I, x.val j ∈ t j} =
      ⋂ j ∈ I, (fun x : ShiftSeq Bool ↦ x.val j) ⁻¹' t j by ext; simp]
    exact MeasurableSet.biInter I.countable_toSet fun j _ ↦ MeasurableSet.of_discrete.preimage
      ((continuous_apply j).comp (shiftSeqHomeomorph Bool).continuous).measurable
  rw [Measure.map_apply (shiftSeqHomeomorph Bool).symm.measurable hm,
    show (shiftSeqHomeomorph Bool).symm ⁻¹' {x : ShiftSeq Bool | ∀ j ∈ I, x.val j ∈ t j} =
      (I : Set ℤ).pi t by ext; simp,
    Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]

/-- Standard interval Følner sequence `F_n = [0, n]` in `Multiplicative ℤ`. -/
def stdFolner (n : ℕ) : Finset (Multiplicative ℤ) :=
  (Finset.Ico (0 : ℤ) ((n : ℤ) + 1)).image Multiplicative.ofAdd

/-- Definitional unfolding of `stdFolner`. -/
theorem stdFolner_def (n : ℕ) :
    stdFolner n = (Finset.Ico (0 : ℤ) ((n : ℤ) + 1)).image Multiplicative.ofAdd := by rfl

/-- Cardinality of `stdFolner n`. -/
@[simp, grind =]
theorem card_stdFolner (n : ℕ) : (stdFolner n).card = n + 1 := by
  rw [stdFolner, Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Ico]
  omega

/-- Any sequence of integer intervals `[a n, a n + L n)` with positive diverging lengths
`L n → ∞` induces a Følner sequence in `Multiplicative ℤ`. -/
theorem isFolnerSeq_interval (a : ℕ → ℤ) (L : ℕ → ℕ) (hL_pos : ∀ n, 0 < L n)
    (hL_tend : Tendsto L atTop atTop) :
    IsFolnerSeq (fun n ↦ (Finset.Ico (a n) (a n + (L n : ℤ))).image Multiplicative.ofAdd) := by
  let F := fun n ↦ (Finset.Ico (a n) (a n + (L n : ℤ))).image Multiplicative.ofAdd
  have hcard : ∀ n, (F n).card = L n := fun n ↦ by
    rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Ico]; omega
  rw [isFolnerSeq_iff]
  refine ⟨fun n ↦ Finset.card_pos.mp (by rw [hcard]; exact hL_pos n), fun g ↦ ?_⟩
  let k : ℤ := g.toAdd
  have hbound : ∀ n, (((g • (F n : Set (Multiplicative ℤ))) ∆
      (F n : Set (Multiplicative ℤ))).ncard : ℝ) ≤ 4 * (k.natAbs : ℝ) := fun n ↦ by
    classical
    rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
    let A := Finset.Ico (a n) (a n + (L n : ℤ)); let B := A.image (k + ·)
    have hsmul : g • F n = B.image Multiplicative.ofAdd := by
      ext h; simp only [F, A, B, Finset.mem_smul_finset, Finset.mem_image, smul_eq_mul]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, heq⟩ ↦ ⟨k + x, ⟨x, hx, rfl⟩,
          by rw [← heq, ofAdd_add, show g = Multiplicative.ofAdd k from rfl]⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, heq⟩ ↦ ⟨Multiplicative.ofAdd x, ⟨x, hx, rfl⟩,
          by rw [← heq, ofAdd_add, show Multiplicative.ofAdd k = g from rfl]⟩⟩
    let J := Finset.Ico (a n - k.natAbs) (a n + (L n : ℤ) + k.natAbs)
    let C := Finset.Ico (a n + k.natAbs) (a n + (L n : ℤ) - k.natAbs)
    have hsd : B ∆ A ⊆ J \ C := fun y hy ↦ by
      rw [Finset.mem_symmDiff] at hy; rw [Finset.mem_sdiff]; refine ⟨?_, fun hC ↦ ?_⟩
      · rcases hy with ⟨hy1, _⟩ | ⟨hy2, _⟩
        · rcases Finset.mem_image.mp hy1 with ⟨x, hx, rfl⟩
          simp only [A, J, Finset.mem_Ico] at hx ⊢; omega
        · simp only [A, J, Finset.mem_Ico] at hy2 ⊢; omega
      · simp only [C, Finset.mem_Ico] at hC
        exact hy.elim (·.2 (Finset.mem_Ico.mpr (by omega)))
          (·.2 (Finset.mem_image.mpr ⟨y - k, Finset.mem_Ico.mpr (by omega), by ring⟩))
    rw [hsmul, show ((B.image Multiplicative.ofAdd) ∆ F n).card = (B ∆ A).card by
      dsimp only [F]; rw [← Finset.image_symmDiff B A Multiplicative.ofAdd.injective,
        Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]]
    have hle4 : (B ∆ A).card ≤ 4 * k.natAbs := by
      have hJ : J.card = L n + 2 * k.natAbs := by dsimp only [J]; rw [Int.card_Ico]; omega
      by_cases hle : (2 : ℤ) * k.natAbs ≤ L n
      · have hsub : C ⊆ J := fun _ hy ↦ by simp only [C, J, Finset.mem_Ico] at hy ⊢; omega
        have hC : C.card = L n - 2 * k.natAbs := by dsimp only [C]; rw [Int.card_Ico]; omega
        have := Finset.card_le_card hsd; have := Finset.card_sdiff_add_card_eq_card hsub; omega
      · have := (Finset.card_le_card hsd).trans (Finset.card_le_card Finset.sdiff_subset); omega
    exact_mod_cast hle4
  exact squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n ↦ by rw [hcard]; exact div_le_div_of_nonneg_right (hbound n) (Nat.cast_nonneg _))
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL_tend))

/-- `stdFolner` is a Følner sequence in `Multiplicative ℤ`. -/
theorem isFolnerSeq_stdFolner : IsFolnerSeq stdFolner := by
  convert isFolnerSeq_interval (fun _ ↦ 0) (fun n ↦ n + 1) (fun _ ↦ Nat.succ_pos _)
    (tendsto_add_atTop_nat 1) using 2 with n
  rw [stdFolner_def, zero_add, Nat.cast_add, Nat.cast_one]

/-- `stdFolner` satisfies the superlogarithmic growth condition `|stdFolner n| / log n → ∞`. -/
theorem tendsto_card_stdFolner_div_log :
    Tendsto (fun n : ℕ ↦ ((stdFolner n).card : ℝ) / Real.log n) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop
  rw [tendsto_atTop_atTop]; intro b
  let B : ℝ := max b 1; have hB : 0 < B := zero_lt_one.trans_le (le_max_right b 1)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h1.eventually (gt_mem_nhds (inv_pos.mpr hB)))
  refine ⟨max N₀ 3, fun n hn ↦ ?_⟩
  have hn3 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlt := (div_lt_iff₀ hn3).mp (hN₀ n ((le_max_left N₀ 3).trans hn))
  rw [card_stdFolner, Nat.cast_add, Nat.cast_one]
  exact (le_max_left b 1).trans (((le_div_iff₀ hlog).mpr ((mul_lt_mul_of_pos_left hlt hB).trans_eq
    (by rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul])).le).trans
    (div_le_div_of_nonneg_right (by linarith) hlog.le))

/-- Exponential decay `ENNReal.ofReal (Real.exp (-c * (m + d))) → 0` for `c > 0`. -/
theorem tendsto_ofReal_exp_neg_mul_add {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (fun m : ℕ ↦ ENNReal.ofReal (Real.exp (-c * ((m : ℝ) + d)))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc
      (tendsto_atTop_add_const_right atTop d tendsto_natCast_atTop_atTop))).congr
      fun m ↦ (neg_mul _ _).symm))

end ShiftSpace

end Papers.arxiv_2507_00703

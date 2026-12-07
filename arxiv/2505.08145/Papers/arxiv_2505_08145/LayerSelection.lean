module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_08145.ComplementaryGP
public import Papers.arxiv_2505_08145.SystemModel

/-!
# Computation-Limited Layer Selection and Closed-Form Optimization

This module formalizes the computation-limited intra-layer iteration count optimization problem,
proves a concrete two-layer counterexample demonstrating the off-by-one layer-index discrepancy in
the literal formula of `arXiv:2505.08145v2`, and establishes the repaired closed-form global
optimality theorem together with highest-layer selection under zero quantization under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.compLimitedObj`, `singleLayerSchedule`, `repairedLayerWeight`,
  `literalPaperLayerWeight`, `compLimitedObj_eq_sum_repairedLayerWeight`:
  computation-limited objective, single-active-layer schedules, and telescopic layer-weight
  decomposition.
* `Papers.arxiv_2505_08145.compLimitedCounterexampleHierarchy`,
  `compLimitedCounterexampleQuant`, `compLimitedCounterexample_suboptimal`:
  concrete two-layer counterexample to the literal layer-selection index formula.
* `Papers.arxiv_2505_08145.compLimitedObj_singleLayerSchedule_le`,
  `repairedLayerWeight_global_optimality`, `exists_repairedLayerWeight_min_schedule`,
  `compLimitedObj_zero_quant_topLayer_optimal`:
  sharp repaired closed-form global optimality theorem and highest-layer optimality when
  quantization vanishes.

## Source correspondence

* Section V, Eqs. (39) and (41) (`QMLHFL_Revised2.tex:663–677`): `compLimitedObj`,
  `singleLayerSchedule`, `repairedLayerWeight`, `literalPaperLayerWeight`,
  `compLimitedObj_eq_sum_repairedLayerWeight`, `compLimitedObj_singleLayerSchedule_le`,
  `repairedLayerWeight_global_optimality`, `compLimitedObj_zero_quant_topLayer_optimal`.

## Formalization notes

* Section V, Eq. (41) (`arXiv:2505.08145v2`, p. 7): the computation-limited
  objective in Eq. (39) expands telescopically with layer-`(n + 1)` coefficient
  $(C_n / N_{\mathrm{tot}}) \prod_{m=1}^n (1 + q_m)$ (with $C_0 = N_{\mathrm{tot}}$ and empty
  product $1$ at layer $1$), whereas Eq. (41) states the selection index as
  $\arg\min_n (C_n / N_{\mathrm{tot}}) \prod_{m=1}^n (1 + q_m)$, shifting the layer index by one.
  On `compLimitedCounterexampleHierarchy : Hierarchy 2` ($N_{\mathrm{tot}} = 4, C_1 = 2, C_2 = 1$)
  with $q = (3, 0)$ and budget $P = 2$, the literal formula uniquely selects layer $2$
  (`singleLayerSchedule 1 2 = ![1, 2]`) with objective value $2$, whereas `singleLayerSchedule 0 2`
  (`![2, 1]`) is feasible and achieves objective value $1 < 2$
  (`compLimitedCounterexample_suboptimal`). Replacing the index weight by `repairedLayerWeight`
  ($(C_{n-1} / N_{\mathrm{tot}}) \prod_{m=1}^{n-1} (1 + q_m)$ in 1-indexed notation) yields global
  optimality for all hierarchies and quantization profiles (`compLimitedObj_singleLayerSchedule_le`)
  and preserves highest-layer selection when $q = 0$
  (`compLimitedObj_zero_quant_topLayer_optimal`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2505_08145

/-! ### Private Helpers -/

private theorem filter_lt_zero_empty {N : ℕ} [NeZero N] :
    Finset.univ.filter (fun m : Fin N ↦ m < 0) = ∅ := by
  ext m
  simp

private theorem prod_filter_le_eq_mul_lt {N : ℕ} (k : Fin N) (f : Fin N → ℝ) :
    (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m ≤ k), f m) =
      f k * ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), f m := by
  have hset : Finset.univ.filter (fun m : Fin N ↦ m ≤ k) =
      insert k (Finset.univ.filter (fun m : Fin N ↦ m < k)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  rw [hset, Finset.prod_insert (by simp)]

/-! ### Computation-Limited Optimization, Layer-Index Discrepancy, and Closed-Form Solution -/

section ComputationLimited

variable {N : ℕ}

/-- Computation-limited intra-layer optimization objective, coinciding with `errorBracket H q τ`
when communication latencies vanish relative to local computation latency. -/
@[expose]
noncomputable def compLimitedObj (H : Hierarchy N) (q τ : Fin N → ℝ) : ℝ :=
  errorBracket H q τ

/-- Definitional unfolding of `compLimitedObj`. -/
theorem compLimitedObj_def (H : Hierarchy N) (q τ : Fin N → ℝ) :
    compLimitedObj H q τ = errorBracket H q τ := rfl

/-- On any constant-product surface `∏ m, τ m = P`, `optObjective α H q τ` is a positive affine
transformation of `compLimitedObj H q τ`. -/
theorem optObjective_eq_on_prod_eq (α : ℝ) (H : Hierarchy N) (q : Fin N → ℝ)
    {τ : Fin N → ℝ} {P : ℝ} (hProd : ∏ m : Fin N, τ m = P) :
    optObjective α H q τ = α * P⁻¹ + (1 - α) * compLimitedObj H q τ := by
  rw [optObjective_def, Finset.prod_inv_distrib, hProd, compLimitedObj_def H]

/-- When `α < 1`, comparing `optObjective α H q` between two schedules sharing the same total
iteration product `P` is equivalent to comparing `compLimitedObj H q`. -/
theorem optObjective_le_iff_compLimitedObj_le {α : ℝ} (hα1 : α < 1)
    (H : Hierarchy N) (q : Fin N → ℝ) {τ₁ τ₂ : Fin N → ℝ} {P : ℝ}
    (hProd₁ : ∏ m : Fin N, τ₁ m = P) (hProd₂ : ∏ m : Fin N, τ₂ m = P) :
    optObjective α H q τ₁ ≤ optObjective α H q τ₂ ↔
      compLimitedObj H q τ₁ ≤ compLimitedObj H q τ₂ := by
  rw [optObjective_eq_on_prod_eq α H q hProd₁, optObjective_eq_on_prod_eq α H q hProd₂,
    add_le_add_iff_left, mul_le_mul_iff_right₀ (by linarith : 0 < 1 - α)]

/-- When all communication latencies vanish (`tComm = 0`), `deadlineConstraint ≤ 1` reduces to the
computation-budget bound `∏ m, τ m ≤ deadline / (T * tCP)`. -/
theorem deadlineConstraint_zero_comm_le_one_iff {T deadline tCP : ℝ}
    (hT : 0 < T) (hTd : 0 < deadline) (htCP : 0 < tCP) (τ : Fin N → ℝ) :
    deadlineConstraint T deadline tCP 0 τ ≤ 1 ↔ ∏ m : Fin N, τ m ≤ deadline / (T * tCP) := by
  rw [deadlineConstraint_le_one_iff hTd, roundLatency_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have hmul : T * ((∏ m : Fin N, τ m) * tCP) = (∏ m : Fin N, τ m) * (T * tCP) := by ring
  rw [hmul, ← le_div_iff₀ (mul_pos hT htCP)]

/-- Single-active-layer schedule assigning the entire iteration budget `P` to layer `k` and `1` to
all remaining layers. -/
@[expose]
def singleLayerSchedule (k : Fin N) (P : ℝ) : Fin N → ℝ :=
  fun m ↦ if m = k then P else 1

/-- Definitional unfolding of `singleLayerSchedule`. -/
theorem singleLayerSchedule_def (k : Fin N) (P : ℝ) :
    singleLayerSchedule k P = fun m ↦ if m = k then P else 1 := rfl

@[simp, grind =]
theorem singleLayerSchedule_self (k : Fin N) (P : ℝ) : singleLayerSchedule k P k = P := by
  simp [singleLayerSchedule]

@[simp, grind =]
theorem singleLayerSchedule_of_ne {k m : Fin N} (P : ℝ) (h : m ≠ k) :
    singleLayerSchedule k P m = 1 := by
  simp [singleLayerSchedule, h]

/-- Every coordinate of `singleLayerSchedule k P` is at least `1` whenever `1 ≤ P`. -/
theorem one_le_singleLayerSchedule (k : Fin N) {P : ℝ} (hP : 1 ≤ P) (m : Fin N) :
    1 ≤ singleLayerSchedule k P m := by
  by_cases hm : m = k <;> simp [singleLayerSchedule, hm, hP]

/-- The product of all coordinates of `singleLayerSchedule k P` equals `P`. -/
@[simp, grind =]
theorem prod_singleLayerSchedule (k : Fin N) (P : ℝ) :
    ∏ m : Fin N, singleLayerSchedule k P m = P := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), singleLayerSchedule_self]
  have h1 : ∏ m ∈ Finset.univ.erase k, singleLayerSchedule k P m = 1 :=
    Finset.prod_eq_one fun m hm ↦ singleLayerSchedule_of_ne P (Finset.mem_erase.mp hm).1
  rw [h1, mul_one]

/-- Repaired computation-limited layer selection weight
$(C_k / N_{\mathrm{tot}}) \prod_{m < k} (1 + q_m)$ for `0`-indexed layer `k` (corresponding to
1-indexed layer `l = k + 1` with preceding server count $C_{l-1}$ and $C_0 = N_{\mathrm{tot}}$). -/
@[expose]
noncomputable def repairedLayerWeight (H : Hierarchy N) (q : Fin N → ℝ) (k : Fin N) : ℝ :=
  ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
    ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)

/-- Definitional unfolding of `repairedLayerWeight`. -/
theorem repairedLayerWeight_def (H : Hierarchy N) (q : Fin N → ℝ) (k : Fin N) :
    repairedLayerWeight H q k =
      ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
        ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m) := rfl

/-- At device layer `0`, `repairedLayerWeight H q 0` equals `1`. -/
@[simp, grind =]
theorem repairedLayerWeight_zero [NeZero N] (H : Hierarchy N) (q : Fin N → ℝ) :
    repairedLayerWeight H q 0 = 1 := by
  rw [repairedLayerWeight_def]
  have hcard : H.layerCard (0 : Fin N).castSucc = H.totalDevices := H.layerCard_zero
  rw [hcard, div_self H.cast_totalDevices_ne_zero, filter_lt_zero_empty, Finset.prod_empty,
    mul_one]

/-- Strict positivity of `repairedLayerWeight` when all quantization variances are nonnegative. -/
theorem repairedLayerWeight_pos (H : Hierarchy N) {q : Fin N → ℝ}
    (hq : ∀ m, 0 ≤ q m) (k : Fin N) :
    0 < repairedLayerWeight H q k := by
  rw [repairedLayerWeight_def]
  exact mul_pos (div_pos (Nat.cast_pos.mpr (H.layerCard_pos _)) H.cast_totalDevices_pos)
    (Finset.prod_pos fun m _ ↦ by linarith [hq m])

/-- Literal layer selection weight $(C_{k+1} / N_{\mathrm{tot}}) \prod_{m \le k} (1 + q_m)$
translating the un-shifted 1-indexed expression $(C_n / N_{\mathrm{tot}}) \prod_{m=1}^n (1 + q_m)$
for `n = k + 1`. -/
@[expose]
noncomputable def literalPaperLayerWeight (H : Hierarchy N) (q : Fin N → ℝ) (k : Fin N) : ℝ :=
  ((H.layerCard k.succ : ℝ) / (H.totalDevices : ℝ)) *
    ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m ≤ k), (1 + q m)

/-- Definitional unfolding of `literalPaperLayerWeight`. -/
theorem literalPaperLayerWeight_def (H : Hierarchy N) (q : Fin N → ℝ) (k : Fin N) :
    literalPaperLayerWeight H q k =
      ((H.layerCard k.succ : ℝ) / (H.totalDevices : ℝ)) *
        ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m ≤ k), (1 + q m) := rfl

/-- Telescopic decomposition of `compLimitedObj` as a weighted sum of nonnegative prefix-product
increments `(∏_{m ≤ k} τ_m) - (∏_{m < k} τ_m)` multiplied by `repairedLayerWeight H q k`. -/
theorem compLimitedObj_eq_sum_repairedLayerWeight (H : Hierarchy N) (q τ : Fin N → ℝ) :
    compLimitedObj H q τ =
      ∑ k : Fin N,
        repairedLayerWeight H q k *
          ((∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m ≤ k), τ m) -
            (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m)) := by
  rw [compLimitedObj_def H, errorBracket_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [repairedLayerWeight_def, prod_filter_le_eq_mul_lt]
  ring

/-- Evaluating `compLimitedObj` on `singleLayerSchedule k P` yields
`repairedLayerWeight H q k * (P - 1)`. -/
@[simp, grind =]
theorem compLimitedObj_singleLayerSchedule (H : Hierarchy N) (q : Fin N → ℝ)
    (k : Fin N) (P : ℝ) :
    compLimitedObj H q (singleLayerSchedule k P) = repairedLayerWeight H q k * (P - 1) := by
  rw [compLimitedObj_def H, errorBracket_def, Finset.sum_eq_single k]
  · rw [singleLayerSchedule_self, repairedLayerWeight_def]
    have hprod1 :
        ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), singleLayerSchedule k P m = 1 :=
      Finset.prod_eq_one fun m hm ↦ singleLayerSchedule_of_ne P (Finset.mem_filter.mp hm).2.ne
    rw [hprod1]; ring
  · intro j _ hj; rw [singleLayerSchedule_of_ne P hj, sub_self]; ring
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem sum_prefix_prod_diff_eq_prod_sub_one :
    ∀ {M : ℕ} (τ : Fin M → ℝ),
      (∑ k : Fin M,
        ((∏ m ∈ Finset.univ.filter (fun m : Fin M ↦ m ≤ k), τ m) -
          (∏ m ∈ Finset.univ.filter (fun m : Fin M ↦ m < k), τ m))) =
        (∏ m : Fin M, τ m) - 1
  | 0, _ => by simp
  | M + 1, τ => by
    rw [Fin.sum_univ_castSucc]
    have hinit :
        (∑ i : Fin M,
          ((∏ m ∈ Finset.univ.filter (fun m : Fin (M + 1) ↦ m ≤ i.castSucc), τ m) -
            (∏ m ∈ Finset.univ.filter (fun m : Fin (M + 1) ↦ m < i.castSucc), τ m))) =
        ∑ i : Fin M,
          ((∏ m ∈ Finset.univ.filter (fun m : Fin M ↦ m ≤ i), τ m.castSucc) -
            (∏ m ∈ Finset.univ.filter (fun m : Fin M ↦ m < i), τ m.castSucc)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle :
          Finset.univ.filter (fun m : Fin (M + 1) ↦ m ≤ i.castSucc) =
            (Finset.univ.filter (fun m : Fin M ↦ m ≤ i)).map
              ⟨Fin.castSucc, Fin.castSucc_injective M⟩ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        refine ⟨fun hm ↦ ?_, fun ⟨j, hj, hjm⟩ ↦ hjm ▸ Fin.castSucc_le_castSucc_iff.mpr hj⟩
        have hlt_m : m.val < M := lt_of_le_of_lt hm i.isLt
        exact ⟨⟨m.val, hlt_m⟩, hm, rfl⟩
      have hlt :
          Finset.univ.filter (fun m : Fin (M + 1) ↦ m < i.castSucc) =
            (Finset.univ.filter (fun m : Fin M ↦ m < i)).map
              ⟨Fin.castSucc, Fin.castSucc_injective M⟩ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        refine ⟨fun hm ↦ ?_, fun ⟨j, hj, hjm⟩ ↦ hjm ▸ Fin.castSucc_lt_castSucc_iff.mpr hj⟩
        have hlt_m : m.val < M := lt_trans hm i.isLt
        exact ⟨⟨m.val, hlt_m⟩, hm, rfl⟩
      rw [hle, hlt, Finset.prod_map, Finset.prod_map]; rfl
    have hlast_le : Finset.univ.filter (fun m : Fin (M + 1) ↦ m ≤ Fin.last M) = Finset.univ := by
      ext m; simp [Fin.le_last m]
    have hlast_lt :
        Finset.univ.filter (fun m : Fin (M + 1) ↦ m < Fin.last M) =
          Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective M⟩ := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun hm ↦ ⟨⟨m.val, hm⟩, rfl⟩, fun ⟨j, hjm⟩ ↦ hjm ▸ Fin.castSucc_lt_last j⟩
    rw [hinit, sum_prefix_prod_diff_eq_prod_sub_one (fun m : Fin M ↦ τ m.castSucc),
      hlast_le, hlast_lt, Finset.prod_map]
    change ((∏ m : Fin M, τ m.castSucc) - 1) +
      ((∏ m : Fin (M + 1), τ m) - ∏ m : Fin M, τ m.castSucc) = (∏ m : Fin (M + 1), τ m) - 1
    ring

/-! #### Concrete Two-Layer Counterexample to Literal Layer-Selection Formula -/

/-- Two-layer uniform-branching hierarchy with `4` devices, `2` layer-1 edge servers, and `1`
cloud server ($N_{\mathrm{tot}} = 4, C_1 = 2, C_2 = 1$). -/
def compLimitedCounterexampleHierarchy : Hierarchy 2 :=
  uniformBranchingHierarchy ![2, 2] (by decide)

/-- Quantization profile `q = ![3, 0]` (`q 0 = 3`, `q 1 = 0`) for the two-layer counterexample. -/
def compLimitedCounterexampleQuant : Fin 2 → ℝ := ![3, 0]

private theorem compLimitedCounterexample_cards :
    compLimitedCounterexampleHierarchy.totalDevices = 4 ∧
    compLimitedCounterexampleHierarchy.layerCard 1 = 2 ∧
    compLimitedCounterexampleHierarchy.layerCard 2 = 1 := by
  have h2 : uniformLayerCount ![2, 2] 2 = 1 := uniformLayerCount_last ![2, 2]
  have h1 : uniformLayerCount ![2, 2] 1 = 2 := by
    have hs := uniformLayerCount_castSucc ![2, 2] 1
    change uniformLayerCount ![2, 2] 1 =
      (![2, 2] : Fin 2 → ℕ) 1 * uniformLayerCount ![2, 2] 2 at hs
    rw [h2] at hs
    simpa using hs
  have h0 : uniformLayerCount ![2, 2] 0 = 4 := by
    have hs := uniformLayerCount_castSucc ![2, 2] 0
    change uniformLayerCount ![2, 2] 0 =
      (![2, 2] : Fin 2 → ℕ) 0 * uniformLayerCount ![2, 2] 1 at hs
    rw [h1] at hs
    simpa using hs
  simp [compLimitedCounterexampleHierarchy, h0, h1, h2]

/-- Evaluation of `literalPaperLayerWeight` on `compLimitedCounterexampleHierarchy` with
`q = ![3, 0]`: layer `0` has literal weight `2` and layer `1` has literal weight `1`. -/
theorem compLimitedCounterexample_literalWeights :
    literalPaperLayerWeight compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant 0 =
      2 ∧
    literalPaperLayerWeight compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant 1 =
      1 := by
  obtain ⟨hc0, hc1, hc2⟩ := compLimitedCounterexample_cards
  have hle0 : Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 0) = {0} := by decide
  have hle1 : Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 1) = {0, 1} := by decide
  constructor
  · rw [literalPaperLayerWeight_def]
    change ((compLimitedCounterexampleHierarchy.layerCard 1 : ℝ) /
      (compLimitedCounterexampleHierarchy.totalDevices : ℝ)) *
      (∏ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 0),
        (1 + compLimitedCounterexampleQuant m)) = 2
    rw [hc0, hc1, hle0, Finset.prod_singleton]
    norm_num [compLimitedCounterexampleQuant]
  · rw [literalPaperLayerWeight_def]
    change ((compLimitedCounterexampleHierarchy.layerCard 2 : ℝ) /
      (compLimitedCounterexampleHierarchy.totalDevices : ℝ)) *
      (∏ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 1),
        (1 + compLimitedCounterexampleQuant m)) = 1
    rw [hc0, hc2, hle1, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    norm_num [compLimitedCounterexampleQuant]

/-- Layer `1` (`1`-indexed layer `l = 2`) uniquely minimizes `literalPaperLayerWeight`, yet its
resulting schedule `singleLayerSchedule 1 2 = ![1, 2]` achieves `compLimitedObj = 2`, whereas the
feasible schedule `singleLayerSchedule 0 2 = ![2, 1]` achieves `compLimitedObj = 1 < 2`. -/
theorem compLimitedCounterexample_suboptimal :
    (∀ m : Fin 2, 0 ≤ compLimitedCounterexampleQuant m) ∧
    (∀ k : Fin 2,
      literalPaperLayerWeight compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant 1 ≤
        literalPaperLayerWeight compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant
          k) ∧
    literalPaperLayerWeight compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant 1 <
      literalPaperLayerWeight compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant 0 ∧
    (∀ m : Fin 2, 1 ≤ singleLayerSchedule (0 : Fin 2) 2 m) ∧
    (∏ m : Fin 2, singleLayerSchedule (0 : Fin 2) 2 m = 2) ∧
    compLimitedObj compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant
      (singleLayerSchedule 1 2) = 2 ∧
    compLimitedObj compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant
      (singleLayerSchedule 0 2) = 1 ∧
    compLimitedObj compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant
      (singleLayerSchedule 0 2) <
      compLimitedObj compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant
        (singleLayerSchedule 1 2) := by
  obtain ⟨hw0, hw1⟩ := compLimitedCounterexample_literalWeights
  obtain ⟨hc0, hc1, _⟩ := compLimitedCounterexample_cards
  have hq : ∀ m : Fin 2, 0 ≤ compLimitedCounterexampleQuant m := fun m ↦ by
    fin_cases m <;> norm_num [compLimitedCounterexampleQuant]
  have hmin : ∀ k : Fin 2,
      literalPaperLayerWeight compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant 1 ≤
        literalPaperLayerWeight compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant
          k := fun k ↦ by
    fin_cases k
    · change literalPaperLayerWeight _ _ 1 ≤ literalPaperLayerWeight _ _ 0; linarith
    · change literalPaperLayerWeight _ _ 1 ≤ literalPaperLayerWeight _ _ 1; linarith
  have hlt1 : Finset.univ.filter (fun m : Fin 2 ↦ m < 1) = {0} := by decide
  have hrw1 :
      repairedLayerWeight compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant 1 =
        2 := by
    rw [repairedLayerWeight_def]
    change ((compLimitedCounterexampleHierarchy.layerCard 1 : ℝ) /
      (compLimitedCounterexampleHierarchy.totalDevices : ℝ)) *
      (∏ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ m < 1),
        (1 + compLimitedCounterexampleQuant m)) = 2
    rw [hc0, hc1, hlt1, Finset.prod_singleton]
    norm_num [compLimitedCounterexampleQuant]
  have hobj1 :
      compLimitedObj compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant
        (singleLayerSchedule 1 2) = 2 := by
    rw [compLimitedObj_singleLayerSchedule, hrw1]; norm_num
  have hobj0 :
      compLimitedObj compLimitedCounterexampleHierarchy compLimitedCounterexampleQuant
        (singleLayerSchedule 0 2) = 1 := by
    rw [compLimitedObj_singleLayerSchedule, repairedLayerWeight_zero]; norm_num
  exact ⟨hq, hmin, by linarith, one_le_singleLayerSchedule 0 (by norm_num),
    prod_singleLayerSchedule 0 2, hobj1, hobj0, by linarith⟩

/-! #### Repaired Closed-Form Global Optimality Theorem and No-Quantization Corollary -/

/-- Feasibility of `singleLayerSchedule kOpt P` for any `1 ≤ P`: every layer has at least `1`
iteration and the total iteration product equals `P`. -/
theorem singleLayerSchedule_feasible (kOpt : Fin N) {P : ℝ} (hP : 1 ≤ P) :
    (∀ m : Fin N, 1 ≤ singleLayerSchedule kOpt P m) ∧
      ∏ m : Fin N, singleLayerSchedule kOpt P m = P :=
  ⟨one_le_singleLayerSchedule kOpt hP, prod_singleLayerSchedule kOpt P⟩

/-- Sharp repaired global lower-bound inequality: if `kOpt` minimizes `repairedLayerWeight H q`
across all `k : Fin N`, then `singleLayerSchedule kOpt P` lower-bounds `compLimitedObj H q τ` for
every schedule `τ` satisfying `∀ m, 1 ≤ τ m` and `∏ m, τ m = P`. -/
theorem compLimitedObj_singleLayerSchedule_le (H : Hierarchy N) {q : Fin N → ℝ} {P : ℝ}
    {kOpt : Fin N} (hkOpt : ∀ k : Fin N, repairedLayerWeight H q kOpt ≤ repairedLayerWeight H q k)
    {τ : Fin N → ℝ} (hτ : ∀ m : Fin N, 1 ≤ τ m) (hProd : ∏ m : Fin N, τ m = P) :
    compLimitedObj H q (singleLayerSchedule kOpt P) ≤ compLimitedObj H q τ := by
  rw [compLimitedObj_singleLayerSchedule H, compLimitedObj_eq_sum_repairedLayerWeight, ← hProd,
    ← sum_prefix_prod_diff_eq_prod_sub_one τ, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hkOpt k) ?_
  rw [prod_filter_le_eq_mul_lt k τ]
  have hfact :
      τ k * (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m) -
        (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m) =
      (τ k - 1) * ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m := by ring
  rw [hfact]
  exact mul_nonneg (sub_nonneg.mpr (hτ k)) (Finset.prod_nonneg fun m _ ↦ by linarith [hτ m])

/-- Complete repaired closed-form global optimality theorem for computation-limited optimization:
for nonnegative quantization variances `q`, budget `P ≥ 1`, and any minimizer `kOpt` of
`repairedLayerWeight H q`, `singleLayerSchedule kOpt P` is feasible, achieves nonnegative
objective value, and globally minimizes `compLimitedObj H q` over all feasible schedules `τ`. -/
theorem repairedLayerWeight_global_optimality (H : Hierarchy N)
    {q : Fin N → ℝ} (hq : ∀ m, 0 ≤ q m) {P : ℝ} (hP : 1 ≤ P) {kOpt : Fin N}
    (hkOpt : ∀ k : Fin N, repairedLayerWeight H q kOpt ≤ repairedLayerWeight H q k) :
    (∀ m : Fin N, 1 ≤ singleLayerSchedule kOpt P m) ∧
      (∏ m : Fin N, singleLayerSchedule kOpt P m = P) ∧
      0 ≤ compLimitedObj H q (singleLayerSchedule kOpt P) ∧
      ∀ τ : Fin N → ℝ, (∀ m, 1 ≤ τ m) → ∏ m, τ m = P →
        compLimitedObj H q (singleLayerSchedule kOpt P) ≤ compLimitedObj H q τ := by
  refine ⟨one_le_singleLayerSchedule kOpt hP, prod_singleLayerSchedule kOpt P, ?_, ?_⟩
  · rw [compLimitedObj_singleLayerSchedule]
    exact mul_nonneg (repairedLayerWeight_pos H hq kOpt).le (sub_nonneg.mpr hP)
  · intro τ hτ hProd
    exact compLimitedObj_singleLayerSchedule_le H hkOpt hτ hProd

/-- Existence of a globally optimal single-active-layer schedule minimizing `repairedLayerWeight`
for every `[NeZero N]` hierarchy, nonnegative quantization profile `q`, and budget `P ≥ 1`. -/
theorem exists_repairedLayerWeight_min_schedule [NeZero N] (H : Hierarchy N)
    {q : Fin N → ℝ} (hq : ∀ m, 0 ≤ q m) {P : ℝ} (hP : 1 ≤ P) :
    ∃ kOpt : Fin N,
      (∀ k : Fin N, repairedLayerWeight H q kOpt ≤ repairedLayerWeight H q k) ∧
      (∀ m : Fin N, 1 ≤ singleLayerSchedule kOpt P m) ∧
      (∏ m : Fin N, singleLayerSchedule kOpt P m = P) ∧
      0 ≤ compLimitedObj H q (singleLayerSchedule kOpt P) ∧
      ∀ τ : Fin N → ℝ, (∀ m, 1 ≤ τ m) → ∏ m, τ m = P →
        compLimitedObj H q (singleLayerSchedule kOpt P) ≤ compLimitedObj H q τ := by
  obtain ⟨kOpt, _, hkOpt⟩ :=
    Finset.exists_min_image Finset.univ (repairedLayerWeight H q) Finset.univ_nonempty
  have hmin : ∀ k : Fin N, repairedLayerWeight H q kOpt ≤ repairedLayerWeight H q k :=
    fun k ↦ hkOpt k (Finset.mem_univ k)
  exact ⟨kOpt, hmin, repairedLayerWeight_global_optimality H hq hP hmin⟩

/-- Highest intra-layer index `N - 1` (`1`-indexed layer `l = N`) in a `[NeZero N]` hierarchy. -/
def topLayer (N : ℕ) [NeZero N] : Fin N :=
  ⟨N - 1, Nat.sub_one_lt (NeZero.ne N)⟩

/-- Every layer index `k : Fin N` satisfies `k ≤ topLayer N`. -/
theorem le_topLayer [NeZero N] (k : Fin N) : k ≤ topLayer N :=
  Nat.le_sub_one_of_lt k.isLt

/-- Without quantization (`q = 0`), `repairedLayerWeight H 0 k` reduces to the normalized server
count `H.layerCard k.castSucc / H.totalDevices`. -/
@[simp, grind =]
theorem repairedLayerWeight_zero_quant (H : Hierarchy N) (k : Fin N) :
    repairedLayerWeight H 0 k = (H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ) := by
  simp [repairedLayerWeight_def H]

/-- Without quantization (`q = 0`), `repairedLayerWeight H 0` is antitone across layers because
server cardinalities decrease monotonically up the hierarchy. -/
theorem antitone_repairedLayerWeight_zero (H : Hierarchy N) :
    Antitone (repairedLayerWeight H 0) := by
  intro k₁ k₂ hk
  rw [repairedLayerWeight_zero_quant, repairedLayerWeight_zero_quant]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (H.layerCard_antitone (Fin.castSucc_le_castSucc_iff.mpr hk)))
    H.cast_totalDevices_pos.le

/-- Without quantization (`q = 0`), the highest layer `topLayer N` minimizes
`repairedLayerWeight H 0` across all layers `k : Fin N`. -/
theorem repairedLayerWeight_zero_topLayer_le [NeZero N] (H : Hierarchy N) (k : Fin N) :
    repairedLayerWeight H 0 (topLayer N) ≤ repairedLayerWeight H 0 k :=
  antitone_repairedLayerWeight_zero H (le_topLayer k)

/-- No-quantization global optimality corollary: when `q = 0`, concentrating the entire iteration
budget `P ≥ 1` at the highest layer `topLayer N` is feasible and globally optimal for
`compLimitedObj H 0`. -/
theorem compLimitedObj_zero_quant_topLayer_optimal [NeZero N] (H : Hierarchy N)
    {P : ℝ} (hP : 1 ≤ P) :
    (∀ m : Fin N, 1 ≤ singleLayerSchedule (topLayer N) P m) ∧
      (∏ m : Fin N, singleLayerSchedule (topLayer N) P m = P) ∧
      ∀ τ : Fin N → ℝ, (∀ m, 1 ≤ τ m) → ∏ m, τ m = P →
        compLimitedObj H 0 (singleLayerSchedule (topLayer N) P) ≤ compLimitedObj H 0 τ :=
  ⟨one_le_singleLayerSchedule (topLayer N) hP, prod_singleLayerSchedule (topLayer N) P,
    fun _ hτ hProd ↦
      compLimitedObj_singleLayerSchedule_le H (repairedLayerWeight_zero_topLayer_le H) hτ hProd⟩

end ComputationLimited

end Papers.arxiv_2505_08145

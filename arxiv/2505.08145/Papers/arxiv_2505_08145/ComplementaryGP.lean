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

public import PaperLib.Optimization.GeometricProgramming.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2505_08145.Hierarchy

/-!
# Synchronous Latency Model and Complementary Geometric Programming

This module formalizes the hardware and wireless per-round synchronous latency model, normalized
deadline posynomial, convergence-error trade-off objective, complementary geometric programming
(CGP) posynomial decomposition, and exact epigraph reformulation for `arXiv:2505.08145v2` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.Hierarchy.minFrequency`, `computeLatency`,
  `deviceEdgeCommLatency`, `roundLatency`, `deadlineConstraint`, `deadlinePosynomial`:
  worst-case device computation latency, wireless device-to-edge communication latency, per-round
  synchronous latency across `N` hierarchy layers, normalized deadline constraint, canonical
  posynomial representation, and global log-space convexity.
* `Papers.arxiv_2505_08145.errorBracket`, `optObjective`, `cgpPlus`, `cgpMinus`,
  `optObjective_eq_cgpPlus_sub_cgpMinus`, `cgpPlusPosynomial`, `cgpMinusPosynomial`,
  `cgpRatio`, `cgpRatio_le_one_iff`, `isEpigraphOpt_of_isPrimalCgpOpt`,
  `isPrimalCgpOpt_of_isEpigraphOpt`: normalized trade-off objective, CGP posynomial decomposition,
  and exact epigraph reformulation equivalence.

## Source correspondence

* Section V (`Learning Optimization`), Eq. (27) (`QMLHFL_Revised2.tex:557`), inline
  $t_{\mathrm{CP}}$ and $t_{\mathrm{DE}}$, Eq. (32) (`QMLHFL_Revised2.tex:596`):
  `Hierarchy.minFrequency`, `computeLatency`, `deviceEdgeCommLatency`, `roundLatency`,
  `roundLatency_succ_succ`, `deadlineConstraint`, `deadlinePosynomial`,
  `convexOn_univ_log_deadlineConstraint_coordExp`.
* Section V, Eqs. (28) (`QMLHFL_Revised2.tex:572`), `J^+`, (33) (`QMLHFL_Revised2.tex:608`):
  `errorBracket`, `errorBracket_eq_split`, `optObjective`, `cgpPlus`, `cgpMinus`,
  `optObjective_eq_cgpPlus_sub_cgpMinus`, `cgpPlusPosynomial`, `cgpMinusPosynomial`, `cgpRatio`,
  `cgpRatio_le_one_iff`, `isEpigraphOpt_of_isPrimalCgpOpt`, `isPrimalCgpOpt_of_isEpigraphOpt`.

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2505_08145

/-! ### Private Algebraic Helpers -/

private theorem filter_lt_zero_empty {N : ℕ} [NeZero N] :
    Finset.univ.filter (fun m : Fin N ↦ m < 0) = ∅ := by
  ext m
  simp

private theorem prod_rpow_ite_one_zero {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] (x : ι → ℝ) :
    (∏ i : ι, (x i) ^ (if p i then (1 : ℝ) else 0)) = ∏ i ∈ Finset.univ.filter p, x i := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p
    (fun i ↦ (x i) ^ (if p i then (1 : ℝ) else 0))]
  have h1 : (∏ i ∈ Finset.univ.filter p, (x i) ^ (if p i then (1 : ℝ) else 0)) =
      ∏ i ∈ Finset.univ.filter p, x i :=
    Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have h2 : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ p i),
      (x i) ^ (if p i then (1 : ℝ) else 0)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [h1, h2, mul_one]

private theorem prod_filter_le_eq_mul_lt {N : ℕ} (k : Fin N) (f : Fin N → ℝ) :
    (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m ≤ k), f m) =
      f k * ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), f m := by
  have hset : Finset.univ.filter (fun m : Fin N ↦ m ≤ k) =
      insert k (Finset.univ.filter (fun m : Fin N ↦ m < k)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  rw [hset, Finset.prod_insert (by simp)]

/-! ### Hardware, Channel, and Per-Round Synchronous Latency Posynomial -/

section LatencyModel

variable {N : ℕ}

/-- Minimum CPU cycle frequency $f_{\mathrm{min}} = \min_i f_i$ across all participating devices
at layer `0`. -/
@[expose]
noncomputable def Hierarchy.minFrequency (H : Hierarchy N) (freq : H.Node 0 → ℝ) : ℝ :=
  Finset.univ.inf' (@Finset.univ_nonempty (H.Node 0) (H.instFintypeNode 0) (H.instNonemptyNode 0))
    freq

/-- Definitional unfolding of `Hierarchy.minFrequency`. -/
theorem Hierarchy.minFrequency_def (H : Hierarchy N) (freq : H.Node 0 → ℝ) :
    H.minFrequency freq =
      Finset.univ.inf'
        (@Finset.univ_nonempty (H.Node 0) (H.instFintypeNode 0) (H.instNonemptyNode 0)) freq := rfl

/-- Every participating device has CPU frequency at least `H.minFrequency freq`. -/
theorem Hierarchy.minFrequency_le (H : Hierarchy N) (freq : H.Node 0 → ℝ) (i : H.Node 0) :
    H.minFrequency freq ≤ freq i :=
  Finset.inf'_le freq (Finset.mem_univ (α := H.Node 0) i)

/-- A lower bound holds for `H.minFrequency freq` if and only if it holds for every device. -/
@[simp, grind =]
theorem Hierarchy.le_minFrequency_iff (H : Hierarchy N) (freq : H.Node 0 → ℝ) {c : ℝ} :
    c ≤ H.minFrequency freq ↔ ∀ i : H.Node 0, c ≤ freq i := by
  rw [H.minFrequency_def]
  simp

/-- `H.minFrequency freq` is strictly positive if and only if every device has strictly positive
CPU frequency. -/
@[simp, grind =]
theorem Hierarchy.pos_minFrequency_iff (H : Hierarchy N) (freq : H.Node 0 → ℝ) :
    0 < H.minFrequency freq ↔ ∀ i : H.Node 0, 0 < freq i := by
  rw [H.minFrequency_def]
  simp

/-- At least one slowest device achieves `H.minFrequency freq`. -/
theorem Hierarchy.exists_eq_minFrequency (H : Hierarchy N) (freq : H.Node 0 → ℝ) :
    ∃ i : H.Node 0, freq i = H.minFrequency freq := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty freq
  exact ⟨i, hi.symm⟩

/-- Worst-case per-iteration local computation latency $t_{\mathrm{CP}} = c b / f_{\mathrm{min}}$
for `cyclesPerSample` CPU cycles per sample, mini-batch size `batchSize`, and minimum device CPU
frequency `fMin`. -/
@[expose]
noncomputable def computeLatency (cyclesPerSample batchSize fMin : ℝ) : ℝ :=
  cyclesPerSample * batchSize / fMin

/-- Definitional unfolding of `computeLatency`. -/
theorem computeLatency_def (cyclesPerSample batchSize fMin : ℝ) :
    computeLatency cyclesPerSample batchSize fMin = cyclesPerSample * batchSize / fMin := rfl

/-- Strict positivity of `computeLatency` for positive cycle count, batch size, and minimum
frequency. -/
theorem computeLatency_pos {cyclesPerSample batchSize fMin : ℝ}
    (hc : 0 < cyclesPerSample) (hb : 0 < batchSize) (hf : 0 < fMin) :
    0 < computeLatency cyclesPerSample batchSize fMin :=
  div_pos (mul_pos hc hb) hf

/-- `computeLatency` at `H.minFrequency freq` upper-bounds every individual device's per-iteration
computation latency $c b / f_i$. -/
theorem le_computeLatency_minFrequency (H : Hierarchy N) {freq : H.Node 0 → ℝ}
    (hFreq : ∀ j, 0 < freq j) {cyclesPerSample batchSize : ℝ}
    (hc : 0 ≤ cyclesPerSample) (hb : 0 ≤ batchSize) (i : H.Node 0) :
    cyclesPerSample * batchSize / freq i ≤
      computeLatency cyclesPerSample batchSize (H.minFrequency freq) :=
  div_le_div_of_nonneg_left (mul_nonneg hc hb)
    ((H.pos_minFrequency_iff freq).mpr hFreq) (H.minFrequency_le freq i)

/-- Device-to-edge wireless uplink communication latency
$t_{\mathrm{DE}} = d_{\mathrm{b}} / (W \log_2(1 + p h / N_0))$ for model payload `modelBits`,
bandwidth `bandwidth`, transmit power `txPower`, channel gain `channelGain`, and noise power
`noisePower`. -/
@[expose]
noncomputable def deviceEdgeCommLatency
    (modelBits bandwidth txPower channelGain noisePower : ℝ) : ℝ :=
  modelBits / (bandwidth * Real.logb 2 (1 + txPower * channelGain / noisePower))

/-- Definitional unfolding of `deviceEdgeCommLatency`. -/
theorem deviceEdgeCommLatency_def (modelBits bandwidth txPower channelGain noisePower : ℝ) :
    deviceEdgeCommLatency modelBits bandwidth txPower channelGain noisePower =
      modelBits / (bandwidth * Real.logb 2 (1 + txPower * channelGain / noisePower)) := rfl

/-- Strict positivity of `deviceEdgeCommLatency` when model size, bandwidth, transmit power,
channel gain, and noise power are strictly positive. -/
theorem deviceEdgeCommLatency_pos {modelBits bandwidth txPower channelGain noisePower : ℝ}
    (hd : 0 < modelBits) (hW : 0 < bandwidth) (hp : 0 < txPower)
    (hh : 0 < channelGain) (hN0 : 0 < noisePower) :
    0 < deviceEdgeCommLatency modelBits bandwidth txPower channelGain noisePower := by
  have hsnr : 0 < txPower * channelGain / noisePower := div_pos (mul_pos hp hh) hN0
  have hlog : 0 < Real.logb 2 (1 + txPower * channelGain / noisePower) :=
    div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
  exact div_pos hd (mul_pos hW hlog)

/-- Per-global-iteration synchronous latency combining local computation time
$(\prod_m \tau_m) t_{\mathrm{CP}}$ with inter-layer communications
$\sum_k (\prod_{m > k} \tau_m) t_{\mathrm{comm}, k}$, where `tComm 0` is device-to-edge latency
and `tComm k` (`k > 0`) is inter-server latency between layers `k` and `k + 1`. -/
@[expose]
noncomputable def roundLatency (tCP : ℝ) (tComm : Fin N → ℝ) (τ : Fin N → ℝ) : ℝ :=
  (∏ m : Fin N, τ m) * tCP +
    ∑ k : Fin N, (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ k < m), τ m) * tComm k

/-- Definitional unfolding of `roundLatency`. -/
theorem roundLatency_def (tCP : ℝ) (tComm : Fin N → ℝ) (τ : Fin N → ℝ) :
    roundLatency tCP tComm τ =
      (∏ m : Fin N, τ m) * tCP +
        ∑ k : Fin N, (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ k < m), τ m) * tComm k := rfl

/-- Strict positivity of `roundLatency` on the open positive orthant when `0 < tCP` and all
communication latencies are nonnegative. -/
theorem roundLatency_pos {tCP : ℝ} {tComm τ : Fin N → ℝ}
    (htCP : 0 < tCP) (htComm : ∀ k, 0 ≤ tComm k)
    (hτ : τ ∈ Optimization.positiveOrthant (Fin N)) :
    0 < roundLatency tCP tComm τ := by
  have h1 : 0 < (∏ m : Fin N, τ m) * tCP := mul_pos (Finset.prod_pos fun m _ ↦ hτ m) htCP
  have h2 : 0 ≤ ∑ k : Fin N,
      (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ k < m), τ m) * tComm k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Finset.prod_nonneg fun m _ ↦ (hτ m).le) (htComm k)
  linarith [roundLatency_def tCP tComm τ]

/-- Four-term layer decomposition of `roundLatency` for hierarchies of depth `M + 2` (`N ≥ 2`),
separating computation time, device-to-layer-1 communication `tComm 0`, intermediate server-to-
server communications, and top-tier-to-cloud communication `tComm (Fin.last (M + 1))`. -/
theorem roundLatency_succ_succ {M : ℕ} (tCP : ℝ) (tComm τ : Fin (M + 2) → ℝ) :
    roundLatency tCP tComm τ =
      (∏ m : Fin (M + 2), τ m) * tCP +
        (∏ m ∈ Finset.univ.filter (fun m : Fin (M + 2) ↦ (0 : Fin (M + 2)) < m), τ m) *
          tComm 0 +
        (∑ j : Fin M,
          (∏ m ∈ Finset.univ.filter (fun m : Fin (M + 2) ↦ j.succ.castSucc < m), τ m) *
            tComm j.succ.castSucc) +
        tComm (Fin.last (M + 1)) := by
  rw [roundLatency_def, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0 : ((0 : Fin (M + 1)).castSucc : Fin (M + 2)) = 0 := rfl
  have hlast : Finset.univ.filter (fun m : Fin (M + 2) ↦ Fin.last (M + 1) < m) = ∅ := by
    ext m; simp [Fin.le_last m]
  rw [h0, hlast, Finset.prod_empty, one_mul]
  ring

/-- Normalized total-runtime deadline constraint
$G(\boldsymbol{\tau}) = (T / T_{\mathrm{d}}) t_{\mathrm{d}}(\boldsymbol{\tau})$ for `T` global
rounds and deadline `deadline`. -/
@[expose]
noncomputable def deadlineConstraint
    (T deadline tCP : ℝ) (tComm : Fin N → ℝ) (τ : Fin N → ℝ) : ℝ :=
  (T / deadline) * roundLatency tCP tComm τ

/-- Definitional unfolding of `deadlineConstraint`. -/
theorem deadlineConstraint_def (T deadline tCP : ℝ) (tComm : Fin N → ℝ) (τ : Fin N → ℝ) :
    deadlineConstraint T deadline tCP tComm τ = (T / deadline) * roundLatency tCP tComm τ := rfl

/-- Equivalence between `deadlineConstraint T deadline tCP tComm τ ≤ 1` and total runtime bound
`T * roundLatency tCP tComm τ ≤ deadline` for `0 < deadline`. -/
theorem deadlineConstraint_le_one_iff {T deadline tCP : ℝ} (hTd : 0 < deadline)
    (tComm τ : Fin N → ℝ) :
    deadlineConstraint T deadline tCP tComm τ ≤ 1 ↔ T * roundLatency tCP tComm τ ≤ deadline := by
  rw [deadlineConstraint_def, div_mul_eq_mul_div, div_le_one hTd]

/-- Equivalence between `deadlineConstraint T deadline tCP tComm τ ≤ 1` and per-round latency
budget `roundLatency tCP tComm τ ≤ deadline / T` for `0 < T` and `0 < deadline`. -/
theorem deadlineConstraint_le_one_iff_le_div {T deadline tCP : ℝ} (hT : 0 < T) (hTd : 0 < deadline)
    (tComm τ : Fin N → ℝ) :
    deadlineConstraint T deadline tCP tComm τ ≤ 1 ↔ roundLatency tCP tComm τ ≤ deadline / T := by
  rw [deadlineConstraint_le_one_iff hTd, mul_comm, ← le_div_iff₀ hT]

/-- Canonical geometric-programming posynomial representation of `deadlineConstraint` over
`Option (Fin N)`, indexing computation by `none` and layer-`k` communication by `some k`. -/
noncomputable def deadlinePosynomial {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    (hT : 0 < T) (hTd : 0 < deadline) (htCP : 0 < tCP) (htComm : ∀ k, 0 < tComm k) :
    Optimization.Posynomial (Fin N) (Option (Fin N)) where
  terms
    | none => ⟨(T / deadline) * tCP, mul_pos (div_pos hT hTd) htCP, fun _ ↦ 1⟩
    | some k => ⟨(T / deadline) * tComm k, mul_pos (div_pos hT hTd) (htComm k),
        fun m ↦ if k < m then 1 else 0⟩

/-- `deadlinePosynomial` evaluates identically to `deadlineConstraint` for every `τ : Fin N → ℝ`
(and in particular on `Optimization.positiveOrthant (Fin N)`). -/
@[simp, grind =]
theorem deadlinePosynomial_eval {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    (hT : 0 < T) (hTd : 0 < deadline) (htCP : 0 < tCP) (htComm : ∀ k, 0 < tComm k)
    (τ : Fin N → ℝ) :
    (deadlinePosynomial hT hTd htCP htComm).eval τ =
      deadlineConstraint T deadline tCP tComm τ := by
  rw [Optimization.Posynomial.eval_def, Fintype.sum_option, deadlineConstraint_def,
    roundLatency_def]
  simp only [deadlinePosynomial, Optimization.Monomial.eval_def, Real.rpow_one]
  have hcomm :
      (∑ k : Fin N, ((T / deadline) * tComm k) *
          ∏ m : Fin N, (τ m) ^ (if k < m then (1 : ℝ) else 0)) =
        (T / deadline) * ∑ k : Fin N,
          (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ k < m), τ m) * tComm k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [prod_rpow_ite_one_zero (fun m : Fin N ↦ k < m) τ]
    ring
  rw [hcomm]
  ring

/-- Global log-space convexity of the normalized deadline constraint
`y ↦ Real.log (deadlineConstraint T deadline tCP tComm (Optimization.coordExp y))`. -/
theorem convexOn_univ_log_deadlineConstraint_coordExp {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    (hT : 0 < T) (hTd : 0 < deadline) (htCP : 0 < tCP) (htComm : ∀ k, 0 < tComm k) :
    ConvexOn ℝ Set.univ
      (fun y : Fin N → ℝ ↦
        Real.log (deadlineConstraint T deadline tCP tComm (Optimization.coordExp y))) := by
  simpa only [deadlinePosynomial_eval hT hTd htCP htComm] using
    (deadlinePosynomial hT hTd htCP htComm).convexOn_univ_log_eval_coordExp

/-- Convexity of every log-space sublevel set of `deadlineConstraint`. -/
theorem convex_sublevel_log_deadlineConstraint_coordExp {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    (hT : 0 < T) (hTd : 0 < deadline) (htCP : 0 < tCP) (htComm : ∀ k, 0 < tComm k) (t : ℝ) :
    Convex ℝ
      {y : Fin N → ℝ |
        Real.log (deadlineConstraint T deadline tCP tComm (Optimization.coordExp y)) ≤ t} := by
  simpa only [deadlinePosynomial_eval hT hTd htCP htComm] using
    (deadlinePosynomial hT hTd htCP htComm).convex_sublevel_log_eval_coordExp t

/-- Convexity of the log-space deadline-feasible region
`{y | deadlineConstraint T deadline tCP tComm (Optimization.coordExp y) ≤ 1}`. -/
theorem convex_logDeadlineFeasibleSet {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    (hT : 0 < T) (hTd : 0 < deadline) (htCP : 0 < tCP) (htComm : ∀ k, 0 < tComm k) :
    Convex ℝ
      {y : Fin N → ℝ |
        deadlineConstraint T deadline tCP tComm (Optimization.coordExp y) ≤ 1} := by
  have hset :
      {y : Fin N → ℝ |
        deadlineConstraint T deadline tCP tComm (Optimization.coordExp y) ≤ 1} =
      {y : Fin N → ℝ |
        Real.log ((deadlinePosynomial hT hTd htCP htComm).eval (Optimization.coordExp y)) ≤ 0} := by
    ext y
    change deadlineConstraint T deadline tCP tComm (Optimization.coordExp y) ≤ 1 ↔
      Real.log ((deadlinePosynomial hT hTd htCP htComm).eval (Optimization.coordExp y)) ≤ 0
    rw [← deadlinePosynomial_eval hT hTd htCP htComm]
    exact (deadlinePosynomial hT hTd htCP htComm).eval_coordExp_le_one_iff y
  rw [hset]
  exact (deadlinePosynomial hT hTd htCP htComm).convex_sublevel_log_eval_coordExp 0

end LatencyModel

/-! ### Complementary Geometric Programming and Epigraph Reformulation -/

section ComplementaryGP

variable {N : ℕ}

/-- Post-convergence error bracket weighting multi-layer local drift and quantization error
accumulation across layers `k : Fin N`. -/
@[expose]
noncomputable def errorBracket (H : Hierarchy N) (q τ : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N,
    ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) * (τ k - 1) *
      (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
      (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m)

/-- Definitional unfolding of `errorBracket`. -/
theorem errorBracket_def (H : Hierarchy N) (q τ : Fin N → ℝ) :
    errorBracket H q τ =
      ∑ k : Fin N,
        ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) * (τ k - 1) *
          (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
          (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m) := rfl

/-- Splitting of `errorBracket` separating the device-layer term `τ 0 - 1` (since
$C_0 = N_{\mathrm{tot}}$ and empty prefix products equal `1`) from higher layers `k ≠ 0`. -/
theorem errorBracket_eq_split [NeZero N] (H : Hierarchy N) (q τ : Fin N → ℝ) :
    errorBracket H q τ =
      (τ 0 - 1) +
        ∑ k ∈ Finset.univ.erase (0 : Fin N),
          ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) * (τ k - 1) *
            (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
            (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m) := by
  rw [errorBracket_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N))]
  have hcard : H.layerCard (0 : Fin N).castSucc = H.totalDevices := H.layerCard_zero
  rw [hcard, div_self H.cast_totalDevices_ne_zero, filter_lt_zero_empty, Finset.prod_empty]
  ring

/-- Nonnegativity of `errorBracket H q τ` whenever quantization variances are nonnegative and all
intra-layer iteration counts satisfy `1 ≤ τ m`. -/
theorem errorBracket_nonneg_of_one_le (H : Hierarchy N) {q τ : Fin N → ℝ}
    (hq : ∀ m, 0 ≤ q m) (hτ : ∀ m, 1 ≤ τ m) :
    0 ≤ errorBracket H q τ := by
  rw [errorBracket_def H]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (hτ k))) (Finset.prod_nonneg fun m _ ↦ by linarith [hq m]))
    (Finset.prod_nonneg fun m _ ↦ by linarith [hτ m])

/-- Dimensionless intra-layer optimization objective trading off convergence speed
($\alpha \prod_m \tau_m^{-1}$) against post-convergence error ($(1 - \alpha)$ times
`errorBracket`). -/
@[expose]
noncomputable def optObjective (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) : ℝ :=
  α * (∏ m : Fin N, (τ m)⁻¹) + (1 - α) * errorBracket H q τ

/-- Definitional unfolding of `optObjective`. -/
theorem optObjective_def (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) :
    optObjective α H q τ = α * (∏ m : Fin N, (τ m)⁻¹) + (1 - α) * errorBracket H q τ := rfl

/-- Strict positivity of `optObjective` when `0 < α ≤ 1`, quantization variances are nonnegative,
and every intra-layer iteration count satisfies `1 ≤ τ m`. -/
theorem optObjective_pos_of_one_le {α : ℝ} (H : Hierarchy N) {q τ : Fin N → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hq : ∀ m, 0 ≤ q m) (hτ : ∀ m, 1 ≤ τ m) :
    0 < optObjective α H q τ := by
  have h1 : 0 < α * ∏ m : Fin N, (τ m)⁻¹ :=
    mul_pos hα0 (Finset.prod_pos fun m _ ↦ inv_pos.mpr (by linarith [hτ m]))
  have h2 : 0 ≤ (1 - α) * errorBracket H q τ :=
    mul_nonneg (by linarith) (errorBracket_nonneg_of_one_le H hq hτ)
  linarith [optObjective_def α H q τ]

/-- Positive-part posynomial $J^+(\boldsymbol{\tau})$ in the complementary geometric programming
decomposition of `optObjective`. -/
@[expose]
noncomputable def cgpPlus (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) : ℝ :=
  α * (∏ m : Fin N, (τ m)⁻¹) +
    (1 - α) * ∑ k : Fin N,
      ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
        (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
        (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m ≤ k), τ m)

/-- Definitional unfolding of `cgpPlus`. -/
theorem cgpPlus_def (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) :
    cgpPlus α H q τ =
      α * (∏ m : Fin N, (τ m)⁻¹) +
        (1 - α) * ∑ k : Fin N,
          ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
            (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
            (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m ≤ k), τ m) := rfl

/-- Splitting of `cgpPlus` separating `τ 0` at `k = 0` from higher layers `k ≠ 0`. -/
theorem cgpPlus_eq_split [NeZero N] (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) :
    cgpPlus α H q τ =
      α * (∏ m : Fin N, (τ m)⁻¹) +
        (1 - α) * (τ 0 +
          ∑ k ∈ Finset.univ.erase (0 : Fin N),
            ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
              (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
              (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m ≤ k), τ m)) := by
  rw [cgpPlus_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N))]
  have hcard : H.layerCard (0 : Fin N).castSucc = H.totalDevices := H.layerCard_zero
  have hle0 : Finset.univ.filter (fun m : Fin N ↦ m ≤ 0) = {0} := by ext m; simp
  rw [hcard, div_self H.cast_totalDevices_ne_zero, filter_lt_zero_empty, hle0,
    Finset.prod_empty, Finset.prod_singleton]
  ring

/-- Nonnegativity of `cgpPlus` when `0 ≤ α ≤ 1`, `∀ m, 0 ≤ q m`, and `τ` lies in the open positive
orthant. -/
theorem cgpPlus_nonneg {α : ℝ} (H : Hierarchy N) {q τ : Fin N → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hq : ∀ m, 0 ≤ q m)
    (hτ : τ ∈ Optimization.positiveOrthant (Fin N)) :
    0 ≤ cgpPlus α H q τ := by
  rw [cgpPlus_def]
  have h1 : 0 ≤ α * ∏ m : Fin N, (τ m)⁻¹ :=
    mul_nonneg hα0 (Finset.prod_nonneg fun m _ ↦ inv_nonneg.mpr (hτ m).le)
  have h2 : 0 ≤ (1 - α) * ∑ k : Fin N,
      ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
        (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
        (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m ≤ k), τ m) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun m _ ↦ by linarith [hq m]))
        (Finset.prod_nonneg fun m _ ↦ (hτ m).le))
  linarith

/-- Layer-`k` monomial summand
$(1 - \alpha) \frac{C_k}{N_{\mathrm{tot}}} \prod_{m < k} (1 + q_m) \prod_{m < k} \tau_m$
of the negative-part posynomial $J^-(\boldsymbol{\tau})$. -/
@[expose]
noncomputable def cgpMinusTerm (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) (k : Fin N) : ℝ :=
  (1 - α) * ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
    (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
    (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m)

/-- Definitional unfolding of `cgpMinusTerm`. -/
theorem cgpMinusTerm_def (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) (k : Fin N) :
    cgpMinusTerm α H q τ k =
      (1 - α) * ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
        (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
        (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m) := rfl

/-- At layer `0`, `cgpMinusTerm α H q τ 0` simplifies to the constant `1 - α`. -/
@[simp, grind =]
theorem cgpMinusTerm_zero [NeZero N] (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) :
    cgpMinusTerm α H q τ 0 = 1 - α := by
  rw [cgpMinusTerm_def]
  have hcard : H.layerCard (0 : Fin N).castSucc = H.totalDevices := H.layerCard_zero
  rw [hcard, div_self H.cast_totalDevices_ne_zero, filter_lt_zero_empty, Finset.prod_empty]
  ring

/-- Nonnegativity of `cgpMinusTerm` when `α ≤ 1`, `∀ m, 0 ≤ q m`, and `∀ m, 0 ≤ τ m`. -/
theorem cgpMinusTerm_nonneg {α : ℝ} (H : Hierarchy N) {q τ : Fin N → ℝ}
    (hα1 : α ≤ 1) (hq : ∀ m, 0 ≤ q m) (hτ : ∀ m, 0 ≤ τ m) (k : Fin N) :
    0 ≤ cgpMinusTerm α H q τ k := by
  rw [cgpMinusTerm_def α H]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity))
    (Finset.prod_nonneg fun m _ ↦ by linarith [hq m])) (Finset.prod_nonneg fun m _ ↦ hτ m)

/-- Strict positivity of `cgpMinusTerm` on the positive orthant when `α < 1` and `∀ m, 0 ≤ q m`. -/
theorem cgpMinusTerm_pos {α : ℝ} (H : Hierarchy N) {q τ : Fin N → ℝ}
    (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) (hτ : τ ∈ Optimization.positiveOrthant (Fin N))
    (k : Fin N) :
    0 < cgpMinusTerm α H q τ k := by
  rw [cgpMinusTerm_def]
  have hcard : 0 < (H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ) :=
    div_pos (Nat.cast_pos.mpr (H.layerCard_pos _)) H.cast_totalDevices_pos
  exact mul_pos (mul_pos (mul_pos (by linarith) hcard)
    (Finset.prod_pos fun m _ ↦ by linarith [hq m])) (Finset.prod_pos fun m _ ↦ hτ m)

/-- Negative-part posynomial $J^-(\boldsymbol{\tau})$ in the complementary geometric programming
decomposition of `optObjective`. -/
@[expose]
noncomputable def cgpMinus (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) : ℝ :=
  (1 - α) * ∑ k : Fin N,
    ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
      (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
      (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m)

/-- Definitional unfolding of `cgpMinus`. -/
theorem cgpMinus_def (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) :
    cgpMinus α H q τ =
      (1 - α) * ∑ k : Fin N,
        ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
          (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
          (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m) := rfl

/-- `cgpMinus` equals the sum of `cgpMinusTerm` across all layers `k : Fin N`. -/
theorem cgpMinus_eq_sum_cgpMinusTerm (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) :
    cgpMinus α H q τ = ∑ k : Fin N, cgpMinusTerm α H q τ k := by
  rw [cgpMinus_def α H, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [cgpMinusTerm_def]; ring

/-- Splitting of `cgpMinus` separating the constant `1` at `k = 0` from higher layers `k ≠ 0`. -/
theorem cgpMinus_eq_split [NeZero N] (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) :
    cgpMinus α H q τ =
      (1 - α) * (1 +
        ∑ k ∈ Finset.univ.erase (0 : Fin N),
          ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
            (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
            (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m)) := by
  rw [cgpMinus_eq_sum_cgpMinusTerm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N)),
    cgpMinusTerm_zero]
  have hsum :
      ∑ k ∈ Finset.univ.erase (0 : Fin N), cgpMinusTerm α H q τ k =
        (1 - α) * ∑ k ∈ Finset.univ.erase (0 : Fin N),
          ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
            (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
            (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [cgpMinusTerm_def]; ring
  rw [hsum]
  ring

/-- Exact complementary geometric programming decomposition
`optObjective α H q τ = cgpPlus α H q τ - cgpMinus α H q τ`. -/
theorem optObjective_eq_cgpPlus_sub_cgpMinus (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) :
    optObjective α H q τ = cgpPlus α H q τ - cgpMinus α H q τ := by
  rw [optObjective_def, errorBracket_def, cgpPlus_def, cgpMinus_def]
  have hsum :
      (∑ k : Fin N,
        ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) * (τ k - 1) *
          (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
          (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m)) =
      (∑ k : Fin N,
        ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
          (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
          (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m ≤ k), τ m)) -
      (∑ k : Fin N,
        ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
          (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) *
          (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [prod_filter_le_eq_mul_lt k τ]; ring
  rw [hsum]
  ring

/-- Nonnegativity of `cgpMinus` when `α ≤ 1`, `∀ m, 0 ≤ q m`, and `∀ m, 0 ≤ τ m`. -/
theorem cgpMinus_nonneg {α : ℝ} (H : Hierarchy N) {q τ : Fin N → ℝ}
    (hα1 : α ≤ 1) (hq : ∀ m, 0 ≤ q m) (hτ : ∀ m, 0 ≤ τ m) :
    0 ≤ cgpMinus α H q τ := by
  rw [cgpMinus_eq_sum_cgpMinusTerm]
  exact Finset.sum_nonneg fun k _ ↦ cgpMinusTerm_nonneg H hα1 hq hτ k

/-- Strict positivity of the epigraph denominator `cgpMinus α H q τ + δ` when `α ≤ 1`,
`∀ m, 0 ≤ q m`, `τ ∈ Optimization.positiveOrthant (Fin N)`, and `0 < δ`. -/
theorem cgpMinus_add_pos {α : ℝ} (H : Hierarchy N) {q τ : Fin N → ℝ} {δ : ℝ}
    (hα1 : α ≤ 1) (hq : ∀ m, 0 ≤ q m) (hτ : τ ∈ Optimization.positiveOrthant (Fin N))
    (hδ : 0 < δ) :
    0 < cgpMinus α H q τ + δ :=
  add_pos_of_nonneg_of_pos (cgpMinus_nonneg H hα1 hq fun m ↦ (hτ m).le) hδ

/-- Canonical `Optimization.Posynomial` representation of `cgpPlus α H q` over `Option (Fin N)`
when `0 < α < 1` and all quantization variances are nonnegative. -/
noncomputable def cgpPlusPosynomial {α : ℝ} (H : Hierarchy N) {q : Fin N → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) :
    Optimization.Posynomial (Fin N) (Option (Fin N)) where
  terms
    | none => ⟨α, hα0, fun _ ↦ -1⟩
    | some k =>
      { coeff := (1 - α) * ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
          ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)
        coeff_pos := mul_pos (mul_pos (by linarith)
          (div_pos (Nat.cast_pos.mpr (H.layerCard_pos _)) H.cast_totalDevices_pos))
          (Finset.prod_pos fun m _ ↦ by linarith [hq m])
        exp := fun m ↦ if m ≤ k then 1 else 0 }

/-- `cgpPlusPosynomial` evaluates identically to `cgpPlus` for every `τ : Fin N → ℝ` (and in
particular on `Optimization.positiveOrthant (Fin N)`). -/
@[simp, grind =]
theorem cgpPlusPosynomial_eval {α : ℝ} (H : Hierarchy N) {q : Fin N → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) (τ : Fin N → ℝ) :
    (cgpPlusPosynomial H hα0 hα1 hq).eval τ = cgpPlus α H q τ := by
  rw [Optimization.Posynomial.eval_def, Fintype.sum_option, cgpPlus_def _ H, Finset.mul_sum]
  simp only [cgpPlusPosynomial, Optimization.Monomial.eval_def, Real.rpow_neg_one]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [prod_rpow_ite_one_zero (fun m ↦ m ≤ k) τ]; ring

/-- Global log-space convexity of `cgpPlus` when `0 < α < 1` and `∀ m, 0 ≤ q m`. -/
theorem convexOn_univ_log_cgpPlus_coordExp {α : ℝ} (H : Hierarchy N) {q : Fin N → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) :
    ConvexOn ℝ Set.univ
      (fun y : Fin N → ℝ ↦ Real.log (cgpPlus α H q (Optimization.coordExp y))) := by
  simpa only [cgpPlusPosynomial_eval H hα0 hα1 hq] using
    (cgpPlusPosynomial H hα0 hα1 hq).convexOn_univ_log_eval_coordExp

/-- Canonical `Optimization.Posynomial` representation of `cgpMinus α H q` over `Fin N` when
`α < 1` and all quantization variances are nonnegative. -/
noncomputable def cgpMinusPosynomial {α : ℝ} (H : Hierarchy N) {q : Fin N → ℝ}
    (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) :
    Optimization.Posynomial (Fin N) (Fin N) where
  terms k :=
    { coeff := (1 - α) * ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
        ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)
      coeff_pos := mul_pos (mul_pos (by linarith)
        (div_pos (Nat.cast_pos.mpr (H.layerCard_pos _)) H.cast_totalDevices_pos))
        (Finset.prod_pos fun m _ ↦ by linarith [hq m])
      exp := fun m ↦ if m < k then 1 else 0 }

/-- `cgpMinusPosynomial` evaluates identically to `cgpMinus` for every `τ : Fin N → ℝ`. -/
@[simp, grind =]
theorem cgpMinusPosynomial_eval {α : ℝ} (H : Hierarchy N) {q : Fin N → ℝ}
    (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) (τ : Fin N → ℝ) :
    (cgpMinusPosynomial H hα1 hq).eval τ = cgpMinus α H q τ := by
  rw [Optimization.Posynomial.eval_def, cgpMinus_eq_sum_cgpMinusTerm _ H]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [cgpMinusPosynomial, Optimization.Monomial.eval_def]
  rw [prod_rpow_ite_one_zero (fun m : Fin N ↦ m < k) τ, cgpMinusTerm_def]

/-- Complementary geometric programming epigraph ratio
$J(\boldsymbol{\tau}, \delta) = J^+(\boldsymbol{\tau}) / (J^-(\boldsymbol{\tau}) + \delta)$. -/
@[expose]
noncomputable def cgpRatio (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) (δ : ℝ) : ℝ :=
  cgpPlus α H q τ / (cgpMinus α H q τ + δ)

/-- Definitional unfolding of `cgpRatio`. -/
theorem cgpRatio_def (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) (δ : ℝ) :
    cgpRatio α H q τ δ = cgpPlus α H q τ / (cgpMinus α H q τ + δ) := rfl

/-- Exact epigraph reformulation equivalence: whenever `0 < cgpMinus α H q τ + δ`,
`cgpRatio α H q τ δ ≤ 1` holds if and only if `optObjective α H q τ ≤ δ`. -/
theorem cgpRatio_le_one_iff {α : ℝ} {H : Hierarchy N} {q τ : Fin N → ℝ} {δ : ℝ}
    (hDenom : 0 < cgpMinus α H q τ + δ) :
    cgpRatio α H q τ δ ≤ 1 ↔ optObjective α H q τ ≤ δ := by
  rw [cgpRatio_def, div_le_one hDenom, optObjective_eq_cgpPlus_sub_cgpMinus, sub_le_iff_le_add,
    add_comm]

/-- Primal feasibility of `τ` for the deadline-constrained CGP over `positiveOrthant (Fin N)`. -/
@[expose]
def IsPrimalCgpFeasible (T deadline tCP : ℝ) (tComm τ : Fin N → ℝ) : Prop :=
  τ ∈ Optimization.positiveOrthant (Fin N) ∧ deadlineConstraint T deadline tCP tComm τ ≤ 1

/-- Global optimality of `τOpt` for minimizing `optObjective α H q` subject to
`IsPrimalCgpFeasible`. -/
@[expose]
def IsPrimalCgpOpt (T deadline tCP : ℝ) (tComm : Fin N → ℝ) (α : ℝ)
    (H : Hierarchy N) (q τOpt : Fin N → ℝ) : Prop :=
  IsPrimalCgpFeasible T deadline tCP tComm τOpt ∧
    ∀ τ, IsPrimalCgpFeasible T deadline tCP tComm τ →
      optObjective α H q τOpt ≤ optObjective α H q τ

/-- Epigraph feasibility of `(τ, δ)` for the auxiliary-variable CGP reformulation: `τ` lies in the
positive orthant, `0 < δ`, `deadlineConstraint ... τ ≤ 1`, and `cgpRatio α H q τ δ ≤ 1`. -/
@[expose]
def IsEpigraphFeasible (T deadline tCP : ℝ) (tComm : Fin N → ℝ) (α : ℝ)
    (H : Hierarchy N) (q τ : Fin N → ℝ) (δ : ℝ) : Prop :=
  τ ∈ Optimization.positiveOrthant (Fin N) ∧ 0 < δ ∧
    deadlineConstraint T deadline tCP tComm τ ≤ 1 ∧ cgpRatio α H q τ δ ≤ 1

/-- Global optimality of `(τOpt, δOpt)` for minimizing `δ` over `IsEpigraphFeasible`. -/
@[expose]
def IsEpigraphOpt (T deadline tCP : ℝ) (tComm : Fin N → ℝ) (α : ℝ)
    (H : Hierarchy N) (q τOpt : Fin N → ℝ) (δOpt : ℝ) : Prop :=
  IsEpigraphFeasible T deadline tCP tComm α H q τOpt δOpt ∧
    ∀ τ δ, IsEpigraphFeasible T deadline tCP tComm α H q τ δ → δOpt ≤ δ

/-- Any primal CGP minimizer `τOpt` with strictly positive optimal value gives a global minimizer
`(τOpt, optObjective α H q τOpt)` of the epigraph reformulation. -/
theorem isEpigraphOpt_of_isPrimalCgpOpt {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    {α : ℝ} {H : Hierarchy N} {q τOpt : Fin N → ℝ}
    (hα1 : α ≤ 1) (hq : ∀ m, 0 ≤ q m)
    (hOpt : IsPrimalCgpOpt T deadline tCP tComm α H q τOpt)
    (hPos : 0 < optObjective α H q τOpt) :
    IsEpigraphOpt T deadline tCP tComm α H q τOpt (optObjective α H q τOpt) := by
  refine ⟨⟨hOpt.1.1, hPos, hOpt.1.2, ?_⟩, fun τ δ hFeas ↦ ?_⟩
  · rw [cgpRatio_le_one_iff (cgpMinus_add_pos H hα1 hq hOpt.1.1 hPos)]
  · exact (hOpt.2 τ ⟨hFeas.1, hFeas.2.2.1⟩).trans
      ((cgpRatio_le_one_iff (cgpMinus_add_pos H hα1 hq hFeas.1 hFeas.2.1)).mp hFeas.2.2.2)

/-- Every global minimizer `(τOpt, δOpt)` of the epigraph reformulation recovers a global minimizer
`τOpt` of the primal CGP together with exact equality `δOpt = optObjective α H q τOpt`. -/
theorem isPrimalCgpOpt_of_isEpigraphOpt {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    {α : ℝ} {H : Hierarchy N} {q τOpt : Fin N → ℝ} {δOpt : ℝ}
    (hα1 : α ≤ 1) (hq : ∀ m, 0 ≤ q m)
    (hEpi : IsEpigraphOpt T deadline tCP tComm α H q τOpt δOpt) :
    IsPrimalCgpOpt T deadline tCP tComm α H q τOpt ∧ δOpt = optObjective α H q τOpt := by
  obtain ⟨⟨hτOpt, hδOpt, hDeadOpt, hRatioOpt⟩, hMin⟩ := hEpi
  have hObjLeδ : optObjective α H q τOpt ≤ δOpt :=
    (cgpRatio_le_one_iff (cgpMinus_add_pos H hα1 hq hτOpt hδOpt)).mp hRatioOpt
  have hδLeAny : ∀ τ, IsPrimalCgpFeasible T deadline tCP tComm τ →
      δOpt ≤ optObjective α H q τ := by
    intro τ ⟨hτ, hDead⟩
    by_cases hpos : 0 < optObjective α H q τ
    · refine hMin τ (optObjective α H q τ) ⟨hτ, hpos, hDead, ?_⟩
      rw [cgpRatio_le_one_iff (cgpMinus_add_pos H hα1 hq hτ hpos)]
    · have hhalf : 0 < δOpt / 2 := half_pos hδOpt
      have hfeas_half : IsEpigraphFeasible T deadline tCP tComm α H q τ (δOpt / 2) := by
        refine ⟨hτ, hhalf, hDead, ?_⟩
        rw [cgpRatio_le_one_iff (cgpMinus_add_pos H hα1 hq hτ hhalf)]
        linarith
      linarith [hMin τ (δOpt / 2) hfeas_half]
  have hEq : δOpt = optObjective α H q τOpt :=
    le_antisymm (hδLeAny τOpt ⟨hτOpt, hDeadOpt⟩) hObjLeδ
  exact ⟨⟨⟨hτOpt, hDeadOpt⟩, fun τ hτ ↦ hEq ▸ hδLeAny τ hτ⟩, hEq⟩

end ComplementaryGP

end Papers.arxiv_2505_08145

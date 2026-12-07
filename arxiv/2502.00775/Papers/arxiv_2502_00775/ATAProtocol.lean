module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, El Mehdi Saad, Peter
   Richtárik, Francesco Orabona, "ATA: Adaptive Task Allocation for Efficient Resource
   Management in Distributed Machine Learning", arXiv:2502.00775 (v2),
   https://arxiv.org/abs/2502.00775. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00775.RAS
public import Papers.arxiv_2502_00775.PeelingConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi
import PaperLib.Probability.Moments.OrliczCondExp

/-!
# ATA and ATA-Empirical Allocation Protocols, Filtration, and Concentration

Formalization of the sequential task allocation protocols (`alg:ata`, `def:s`), round computation
time (`eq:def_c`), cumulative proxy regret (`eq:proxy_loss`), total expected time (`C_K`, `C_K^*`),
filtration measurability, stopped-sum bad-event concentration via `PeelingConcentration`, and a
canonical product-measure Rademacher model witnessing joint non-vacuity (`arXiv:2502.00775v2`).

## Main declarations

* `Papers.arxiv_2502_00775.actualTime`: round computation time `C(a)` (`eq:def_c`).
* `Papers.arxiv_2502_00775.proxyRegret`, `totalExpectedTime`, `minExpectedRoundTime`:
  cumulative proxy-loss regret (`eq:proxy_loss`) and total expected computation time `C_K`, `C_K^*`.
* `Papers.arxiv_2502_00775.ataConf`, `ataLCB`, `ataAlloc`, `ataCount`, `ataEmpMean`: `ATA`
  algorithm state (`eq:s`, `alg:ata`).
* `Papers.arxiv_2502_00775.ataEmpRad`, `ataEmpLCB`, `ataEmpUCB`, `ataEmpAlloc`:
  `ATA-Empirical` algorithm state (`def:s`).
* `Papers.arxiv_2502_00775.measureReal_ataBadEventAll_le`,
  `Papers.arxiv_2502_00775.measureReal_ataEmpBadEventAll_le`: union-bounded `1 / (r + 1)^2`
  peeling concentration bounds across all `n` workers.
* `Papers.arxiv_2502_00775.rademacherProductMeasure`, `rademacherTaskTime`,
  `rademacher_model_nonvacuity`: canonical product-measure model on `(Fin n × ℕ × Fin B) → ℝ`.

## Source correspondence

* `Sections/setup.tex`: `\label{eq:def_c}`, `C_K`, `C_K^*`.
* `Sections/algorithm.tex`: `\label{eq:s}`, `\label{def:s}`.
* `Sections/theoretical.tex`: `\label{eq:proxy_loss}`.
* `Sections/appendix_Mehdi.tex`: bad-round concentration events in `\label{proof:thm:main}` and
  `\label{proof:thm:main2}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_00775

/-! ### Round computation time `C(a)`, regret, and filtration blocks -/

section ProtocolAndCosts

/-- Active worker support `supp(a) = {i | 0 < a_i}`. -/
def suppFinset {n : ℕ} (a : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 0 < a i

/-- Membership in `suppFinset`. -/
@[simp, grind =]
lemma mem_suppFinset_iff {n : ℕ} {a : Fin n → ℕ} {i : Fin n} :
    i ∈ suppFinset a ↔ 0 < a i := by
  simp [suppFinset]

/-- Every feasible allocation with positive budget has nonempty support. -/
lemma suppFinset_nonempty_of_actionSet {n B : ℕ} (hB : 0 < B) {a : Fin n → ℕ}
    (ha : a ∈ ActionSet n B) : (suppFinset a).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have ha0 : ∀ i : Fin n, a i = 0 := fun i ↦ by
    by_contra hi
    have hmem : i ∈ suppFinset a := mem_suppFinset_iff.mpr (Nat.pos_of_ne_zero hi)
    rw [hne] at hmem
    exact Finset.notMem_empty i hmem
  have hsum := mem_actionSet_iff.mp ha
  simp [ha0] at hsum
  omega

/-- Number of active workers is bounded by budget `B`. -/
lemma suppFinset_card_le_budget {n B : ℕ} {a : Fin n → ℕ} (ha : a ∈ ActionSet n B) :
    (suppFinset a).card ≤ B := by
  calc (suppFinset a).card
      = ∑ _i ∈ suppFinset a, 1 := by simp
    _ ≤ ∑ i ∈ suppFinset a, a i := Finset.sum_le_sum fun i hi ↦ mem_suppFinset_iff.mp hi
    _ ≤ ∑ i : Fin n, a i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = B := mem_actionSet_iff.mp ha

/-- Actual computation time `C(a) = max_{i ∈ supp(a)} ∑_{u < a_i} x_{i, u}` (`eq:def_c`). -/
def actualTime {n B : ℕ} (a : Fin n → ℕ) (x : Fin n → Fin B → ℝ) : ℝ :=
  if h : (suppFinset a).Nonempty then
    (suppFinset a).sup' h fun i ↦ ∑ u : Fin B, if (u : ℕ) < a i then x i u else 0
  else 0

/-- Definitional expansion of `actualTime`. -/
lemma actualTime_def {n B : ℕ} (a : Fin n → ℕ) (x : Fin n → Fin B → ℝ) :
    actualTime a x =
      if h : (suppFinset a).Nonempty then
        (suppFinset a).sup' h fun i ↦ ∑ u : Fin B, if (u : ℕ) < a i then x i u else 0
      else 0 := by rfl

/-- Nonnegativity of `actualTime` when task times are nonnegative. -/
lemma actualTime_nonneg {n B : ℕ} (a : Fin n → ℕ) {x : Fin n → Fin B → ℝ}
    (hx : ∀ i u, 0 ≤ x i u) : 0 ≤ actualTime a x := by
  rw [actualTime_def]
  split_ifs with h
  · obtain ⟨i₀, hi₀⟩ := h
    have hi₀_nn : 0 ≤ ∑ u : Fin B, if (u : ℕ) < a i₀ then x i₀ u else 0 :=
      Finset.sum_nonneg fun u _ ↦ by split_ifs <;> [exact hx i₀ u; exact le_rfl]
    exact hi₀_nn.trans (Finset.le_sup'
      (fun i ↦ ∑ u : Fin B, if (u : ℕ) < a i then x i u else 0) hi₀)
  · exact le_rfl

/-- Every worker's batch sum is bounded by `actualTime` when task times are nonnegative. -/
lemma sum_le_actualTime {n B : ℕ} (a : Fin n → ℕ) {x : Fin n → Fin B → ℝ}
    (hx : ∀ i u, 0 ≤ x i u) (i : Fin n) :
    (∑ u : Fin B, if (u : ℕ) < a i then x i u else 0) ≤ actualTime a x := by
  by_cases hai : 0 < a i
  · have hmem : i ∈ suppFinset a := mem_suppFinset_iff.mpr hai
    have hne : (suppFinset a).Nonempty := ⟨i, hmem⟩
    simp only [actualTime_def, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun j ↦ ∑ u : Fin B, if (u : ℕ) < a j then x j u else 0) hmem
  · have hai0 : a i = 0 := by omega
    simp only [hai0, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
    exact actualTime_nonneg a hx

/-- When `0 < B`, `a ∈ ActionSet n B`, and task times are nonnegative, maximizing over `supp(a)`
(`eq:def_c`) coincides with maximizing over all workers `Fin n` (`eq:def_C`). -/
lemma actualTime_eq_univ_sup' {n B : ℕ} (hB : 0 < B) {a : Fin n → ℕ} (ha : a ∈ ActionSet n B)
    {x : Fin n → Fin B → ℝ} (hx : ∀ i u, 0 ≤ x i u) :
    actualTime a x =
      Finset.univ.sup' ⟨(suppFinset_nonempty_of_actionSet hB ha).choose, Finset.mem_univ _⟩
        (fun i ↦ ∑ u : Fin B, if (u : ℕ) < a i then x i u else 0) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ sum_le_actualTime a hx i)
  have hsupp := suppFinset_nonempty_of_actionSet hB ha
  simp only [actualTime_def, hsupp, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun i _ ↦
    Finset.le_sup' (fun j ↦ ∑ u : Fin B, if (u : ℕ) < a j then x j u else 0) (Finset.mem_univ i)

/-- Pointwise bound `|actualTime a x| ≤ ∑ i, ∑ u, |x i u|`. -/
lemma abs_actualTime_le_sum {n B : ℕ} (a : Fin n → ℕ) (x : Fin n → Fin B → ℝ) :
    |actualTime a x| ≤ ∑ i : Fin n, ∑ u : Fin B, |x i u| := by
  rw [actualTime_def]
  split_ifs with h
  · obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' h
      (fun i ↦ ∑ u : Fin B, if (u : ℕ) < a i then x i u else 0)
    rw [hi₀_eq]
    calc |∑ u : Fin B, if (u : ℕ) < a i₀ then x i₀ u else 0|
        ≤ ∑ u : Fin B, |if (u : ℕ) < a i₀ then x i₀ u else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : Fin B, |x i₀ u| := Finset.sum_le_sum fun u _ ↦ by
            split_ifs <;> simp [abs_nonneg]
      _ ≤ ∑ i : Fin n, ∑ u : Fin B, |x i u| :=
            Finset.single_le_sum (f := fun i : Fin n ↦ ∑ u : Fin B, |x i u|)
              (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
  · simp only [abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Round coordinate block `{(i, q, u) | q = r}`. -/
def roundBlock (n B r : ℕ) : Set (Fin n × ℕ × Fin B) :=
  {p | p.2.1 = r}

/-- Past coordinate block `{(i, q, u) | q < r}`. -/
def pastBlock (n B r : ℕ) : Set (Fin n × ℕ × Fin B) :=
  {p | p.2.1 < r}

/-- Per-arm round index embedding `roundIdx i q u = (i, q, u)`. -/
def armRoundIdx {n B : ℕ} (i : Fin n) (q : ℕ) (u : Fin B) : Fin n × ℕ × Fin B :=
  (i, q, u)

lemma armRoundIdx_injective {n B : ℕ} (i : Fin n) (q : ℕ) :
    Function.Injective (armRoundIdx (B := B) i q) := by
  intro u₁ u₂ h
  simp only [armRoundIdx, Prod.mk.injEq] at h
  exact h.2.2

lemma pastBlock_mono {n B : ℕ} ⦃q₁ q₂ : ℕ⦄ (hq : q₁ ≤ q₂) :
    pastBlock n B q₁ ⊆ pastBlock n B q₂ := fun _ hp ↦
  lt_of_lt_of_le hp hq

lemma range_armRoundIdx_subset_pastBlock {n B : ℕ} (i : Fin n) (q : ℕ) :
    Set.range (armRoundIdx (B := B) i q) ⊆ pastBlock n B (q + 1) := by
  rintro p ⟨u, rfl⟩
  simp [armRoundIdx, pastBlock]

lemma disjoint_pastBlock_range_armRoundIdx {n B : ℕ} (i : Fin n) (q : ℕ) :
    Disjoint (pastBlock n B q) (Set.range (armRoundIdx (B := B) i q)) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨u, rfl⟩
  simp only [pastBlock, armRoundIdx, Set.mem_ofPred_eq] at hp
  omega

lemma disjoint_pastBlock_roundBlock (n B r : ℕ) :
    Disjoint (pastBlock n B r) (roundBlock n B r) := by
  rw [Set.disjoint_left]
  intro p hp hr
  simp only [pastBlock, roundBlock, Set.mem_ofPred_eq] at hp hr
  omega

lemma armRoundIdx_mem_roundBlock {n B : ℕ} (i : Fin n) (r : ℕ) (u : Fin B) :
    armRoundIdx (B := B) i r u ∈ roundBlock n B r := by
  simp [armRoundIdx, roundBlock]

/-- Measurability of fixed-action round time wrt `blockSigma X (roundBlock n B r)`. -/
lemma measurable_actualTime_roundBlock {n B : ℕ} {Ω : Type*}
    (X : (Fin n × ℕ × Fin B) → Ω → ℝ) (a : Fin n → ℕ) (r : ℕ) :
    Measurable[TauCeti.Probability.blockSigma X (roundBlock n B r)]
      (fun ω ↦ actualTime a (fun i u ↦ X (i, r, u) ω)) := by
  let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma X (roundBlock n B r)
  by_cases h : (suppFinset a).Nonempty
  · simp only [actualTime_def, h, ↓reduceDIte]
    have heq : (fun ω ↦ (suppFinset a).sup' h
          fun i ↦ ∑ u : Fin B, if (u : ℕ) < a i then X (i, r, u) ω else 0) =
        (suppFinset a).sup' h
          (fun i ω ↦ ∑ u : Fin B, if (u : ℕ) < a i then X (i, r, u) ω else 0) :=
      funext fun ω ↦ by simp
    rw [heq]
    refine Finset.measurable_sup' h fun i _ ↦ Finset.measurable_sum _ fun u _ ↦ ?_
    split_ifs
    · exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
        (armRoundIdx_mem_roundBlock i r u)
    · exact measurable_const
  · simp only [actualTime_def, h, ↓reduceDIte]
    exact measurable_const

/-- Cumulative expected proxy regret over `K` rounds (`eq:proxy_loss`). -/
def proxyRegret {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → Ω → Fin n → ℕ)
    (μ_vec : Fin n → ℝ) (P : Measure Ω) (K : ℕ) : ℝ :=
  ∑ r ∈ Finset.range K, (∫ ω, proxyLoss (a r ω) μ_vec ∂P - proxyLoss (RAS μ_vec B) μ_vec)

/-- Definitional expansion of `proxyRegret`. -/
lemma proxyRegret_def {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → Ω → Fin n → ℕ)
    (μ_vec : Fin n → ℝ) (P : Measure Ω) (K : ℕ) :
    proxyRegret (B := B) a μ_vec P K =
      ∑ r ∈ Finset.range K, (∫ ω, proxyLoss (a r ω) μ_vec ∂P - proxyLoss (RAS μ_vec B) μ_vec) :=
  by rfl

/-- Equality with the difference `(∑ r < K, E[ℓ(a_r, μ)]) - K * ℓ(\bar a, μ)`. -/
lemma proxyRegret_eq_sub {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → Ω → Fin n → ℕ)
    (μ_vec : Fin n → ℝ) (P : Measure Ω) (K : ℕ) :
    proxyRegret (B := B) a μ_vec P K =
      (∑ r ∈ Finset.range K, ∫ ω, proxyLoss (a r ω) μ_vec ∂P) -
        (K : ℝ) * proxyLoss (RAS μ_vec B) μ_vec := by
  rw [proxyRegret, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Total expected computation time `C_K = ∑_{r < K} E[C(a_r)]`. -/
def totalExpectedTime {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → Ω → Fin n → ℕ)
    (X : (Fin n × ℕ × Fin B) → Ω → ℝ) (P : Measure Ω) (K : ℕ) : ℝ :=
  ∑ r ∈ Finset.range K, ∫ ω, actualTime (a r ω) (fun i u ↦ X (i, r, u) ω) ∂P

/-- Definitional expansion of `totalExpectedTime`. -/
lemma totalExpectedTime_def {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → Ω → Fin n → ℕ)
    (X : (Fin n × ℕ × Fin B) → Ω → ℝ) (P : Measure Ω) (K : ℕ) :
    totalExpectedTime a X P K =
      ∑ r ∈ Finset.range K, ∫ ω, actualTime (a r ω) (fun i u ↦ X (i, r, u) ω) ∂P := by rfl

/-- Optimal fixed-allocation total expected computation time `C_K^* = K * min_{a ∈ A} E[C(a)]`. -/
def minExpectedRoundTime {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω] (hn : 0 < n)
    (X : (Fin n × ℕ × Fin B) → Ω → ℝ) (P : Measure Ω) (K : ℕ) : ℝ :=
  (K : ℝ) *
    (ActionFinset n B).inf' (actionFinset_nonempty hn)
      (fun a ↦ ∫ ω, actualTime a (fun i u ↦ X (i, 0, u) ω) ∂P)

/-- Definitional expansion of `minExpectedRoundTime`. -/
lemma minExpectedRoundTime_def {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω] (hn : 0 < n)
    (X : (Fin n × ℕ × Fin B) → Ω → ℝ) (P : Measure Ω) (K : ℕ) :
    minExpectedRoundTime hn X P K =
      (K : ℝ) *
        (ActionFinset n B).inf' (actionFinset_nonempty hn)
          (fun a ↦ ∫ ω, actualTime a (fun i u ↦ X (i, 0, u) ω) ∂P) := by rfl

/-- When `a_star ∈ ActionSet n B` minimizes `a ↦ E[C(a)]`, `C_K^* = K * E[C(a_star)]`. -/
lemma minExpectedRoundTime_eq_of_isMin {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω] (hn : 0 < n)
    (X : (Fin n × ℕ × Fin B) → Ω → ℝ) (P : Measure Ω) (K : ℕ)
    {a_star : Fin n → ℕ} (ha_mem : a_star ∈ ActionSet n B)
    (ha_min : ∀ a ∈ ActionSet n B,
      ∫ ω, actualTime a_star (fun i u ↦ X (i, 0, u) ω) ∂P ≤
        ∫ ω, actualTime a (fun i u ↦ X (i, 0, u) ω) ∂P) :
    minExpectedRoundTime hn X P K =
      (K : ℝ) * ∫ ω, actualTime a_star (fun i u ↦ X (i, 0, u) ω) ∂P := by
  rw [minExpectedRoundTime]
  congr 1
  exact le_antisymm
    (Finset.inf'_le _ (mem_actionFinset_iff.mpr ha_mem))
    (Finset.le_inf' _ _ fun a ha ↦ ha_min a (mem_actionFinset_iff.mp ha))

end ProtocolAndCosts

/-! ### Generic LCB-based adaptive task allocation state machine -/

section GenericLCBProtocol

/-- Deterministic recursive history `(K_r, T_r)` on sample path `x` under score rule `lcb`. -/
def protocolHistory (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) : ℕ → (Fin n → ℕ) × (Fin n → ℝ)
  | 0 => (fun _ ↦ 0, fun _ ↦ 0)
  | r + 1 =>
      let prev := protocolHistory n B lcb x r
      let K := prev.1
      let T := prev.2
      let s : Fin n → ℝ := fun i ↦
        lcb r (K i) (if K i = 0 then 0 else T i / (K i : ℝ))
      let a := RAS s B
      (fun i ↦ K i + a i,
       fun i ↦ T i + ∑ u : Fin B, if (u : ℕ) < a i then x (i, r, u) else 0)

/-- Sample counts `K_{i, r}` prior to round `r`. -/
def protocolCount (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℕ :=
  (protocolHistory n B lcb x r).1 i

/-- Cumulative times `T_{i, r}` prior to round `r`. -/
def protocolTimeSum (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℝ :=
  (protocolHistory n B lcb x r).2 i

/-- Empirical mean `\hat μ_{i, r}` prior to round `r` (`0` if `K_{i, r} = 0`). -/
def protocolEmpMean (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℝ :=
  if protocolCount n B lcb x r i = 0 then 0
  else protocolTimeSum n B lcb x r i / (protocolCount n B lcb x r i : ℝ)

/-- Definitional expansion of `protocolEmpMean`. -/
lemma protocolEmpMean_def (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    protocolEmpMean n B lcb x r i =
      if protocolCount n B lcb x r i = 0 then 0
      else protocolTimeSum n B lcb x r i / (protocolCount n B lcb x r i : ℝ) := by rfl

/-- Score vector `s_r` at round `r`. -/
def protocolScores (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℝ :=
  lcb r (protocolCount n B lcb x r i) (protocolEmpMean n B lcb x r i)

/-- Definitional expansion of `protocolScores`. -/
lemma protocolScores_def (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    protocolScores n B lcb x r i =
      lcb r (protocolCount n B lcb x r i) (protocolEmpMean n B lcb x r i) := by rfl

/-- Selected allocation `a_r = RAS s_r B` at round `r`. -/
def protocolAlloc (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) : Fin n → ℕ :=
  RAS (protocolScores n B lcb x r) B

/-- Definitional expansion of `protocolAlloc`. -/
lemma protocolAlloc_def (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) :
    protocolAlloc n B lcb x r = RAS (protocolScores n B lcb x r) B := by rfl

@[simp]
lemma protocolCount_zero (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (i : Fin n) :
    protocolCount n B lcb x 0 i = 0 := by rfl

@[simp]
lemma protocolTimeSum_zero (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (i : Fin n) :
    protocolTimeSum n B lcb x 0 i = 0 := by rfl

lemma protocolCount_succ (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    protocolCount n B lcb x (r + 1) i =
      protocolCount n B lcb x r i + protocolAlloc n B lcb x r i := by rfl

lemma protocolTimeSum_succ (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    protocolTimeSum n B lcb x (r + 1) i =
      protocolTimeSum n B lcb x r i +
        ∑ u : Fin B, if (u : ℕ) < protocolAlloc n B lcb x r i then x (i, r, u) else 0 := by rfl

lemma protocolCount_eq_sum (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    protocolCount n B lcb x r i = ∑ q ∈ Finset.range r, protocolAlloc n B lcb x q i := by
  induction r with
  | zero => simp
  | succ r ih => rw [protocolCount_succ, Finset.sum_range_succ, ih]

lemma protocolTimeSum_eq_sum (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    protocolTimeSum n B lcb x r i =
      ∑ q ∈ Finset.range r, ∑ u : Fin B,
        if (u : ℕ) < protocolAlloc n B lcb x q i then x (i, q, u) else 0 := by
  induction r with
  | zero => simp
  | succ r ih => rw [protocolTimeSum_succ, Finset.sum_range_succ, ih]

lemma protocolAlloc_mem_actionSet {n B : ℕ} (hn : 0 < n) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) :
    protocolAlloc n B lcb x r ∈ ActionSet n B :=
  ras_mem_actionSet hn _

lemma protocolTimeSum_sub_mul_eq_sum (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) (mu : ℝ) :
    protocolTimeSum n B lcb x r i - (protocolCount n B lcb x r i : ℝ) * mu =
      ∑ q ∈ Finset.range r, ∑ u : Fin B,
        if (u : ℕ) < protocolAlloc n B lcb x q i then x (i, q, u) - mu else 0 := by
  rw [protocolTimeSum_eq_sum, protocolCount_eq_sum]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hle : protocolAlloc n B lcb x q i ≤ B := by
    have ha := protocolAlloc_mem_actionSet i.pos lcb x q
    calc protocolAlloc n B lcb x q i
        ≤ ∑ j : Fin n, protocolAlloc n B lcb x q j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = B := mem_actionSet_iff.mp ha
  have hcard : (Finset.univ.filter fun u : Fin B ↦ (u : ℕ) < protocolAlloc n B lcb x q i).card =
      protocolAlloc n B lcb x q i := by
    conv_rhs => rw [← Finset.card_range (protocolAlloc n B lcb x q i)]
    refine Finset.card_bij (fun u _ ↦ (u : ℕ)) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hu ⊢
      exact hu
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, hk.trans_le hle⟩, by simpa using hk, rfl⟩
  have hmul : (protocolAlloc n B lcb x q i : ℝ) * mu =
      ∑ u : Fin B, if (u : ℕ) < protocolAlloc n B lcb x q i then mu else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hmul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs <;> ring

/-- Sample count dichotomy `K_{i, r} = 0 ∨ B ≤ K_{i, r}` when `lcb ≥ 0` and `lcb q 0 0 = 0`. -/
lemma protocolCount_dichotomy {n B : ℕ} (hB : 0 < B) (lcb : ℕ → ℕ → ℝ → ℝ)
    (hlcb_nn : ∀ q m μhat, 0 ≤ lcb q m μhat) (hlcb0 : ∀ q, lcb q 0 0 = 0)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    protocolCount n B lcb x r i = 0 ∨ B ≤ protocolCount n B lcb x r i := by
  induction r with
  | zero => exact Or.inl rfl
  | succ r ih =>
      rcases ih with hr0 | hrB
      · have hs0 : protocolScores n B lcb x r i = 0 := by
          simp [protocolScores, protocolEmpMean, hr0, hlcb0]
        have ha_dich := ras_mem_zero_or_budget_of_exists_zero hB
          (fun j ↦ hlcb_nn r _ _) ⟨i, hs0⟩ i
        rw [protocolCount_succ, hr0, zero_add]
        rcases ha_dich with h0 | hB_eq
        · exact Or.inl h0
        · exact Or.inr hB_eq.ge
      · exact Or.inr (hrB.trans (by rw [protocolCount_succ]; omega))

/-- Measurability of `protocolHistory` with respect to `blockSigma X (pastBlock n B r)`. -/
lemma measurable_protocolHistory {n B : ℕ} {Ω : Type*} {lcb : ℕ → ℕ → ℝ → ℝ}
    (hlcb_meas : ∀ q m, Measurable (lcb q m)) (X : (Fin n × ℕ × Fin B) → Ω → ℝ) :
    ∀ r : ℕ,
      Measurable[TauCeti.Probability.blockSigma X (pastBlock n B r)]
        (fun ω ↦ (protocolHistory n B lcb (fun p ↦ X p ω) r).1) ∧
      Measurable[TauCeti.Probability.blockSigma X (pastBlock n B r)]
        (fun ω ↦ (protocolHistory n B lcb (fun p ↦ X p ω) r).2)
  | 0 => by
      change Measurable[TauCeti.Probability.blockSigma X (pastBlock n B 0)] (fun _ _ ↦ (0 : ℕ)) ∧
        Measurable[TauCeti.Probability.blockSigma X (pastBlock n B 0)] (fun _ _ ↦ (0 : ℝ))
      exact ⟨measurable_const, measurable_const⟩
  | r + 1 => by
      obtain ⟨hK_r, hT_r⟩ := measurable_protocolHistory hlcb_meas X r
      have hm_mono : TauCeti.Probability.blockSigma X (pastBlock n B r) ≤
          TauCeti.Probability.blockSigma X (pastBlock n B (r + 1)) :=
        TauCeti.Probability.blockSigma_mono (pastBlock_mono (Nat.le_succ r))
      have hK_r1 : Measurable[TauCeti.Probability.blockSigma X (pastBlock n B (r + 1))]
          (fun ω ↦ protocolCount n B lcb (fun p ↦ X p ω) r) :=
        hK_r.mono hm_mono le_rfl
      have hT_r1 : Measurable[TauCeti.Probability.blockSigma X (pastBlock n B (r + 1))]
          (fun ω ↦ protocolTimeSum n B lcb (fun p ↦ X p ω) r) :=
        hT_r.mono hm_mono le_rfl
      have hs_r : Measurable[TauCeti.Probability.blockSigma X (pastBlock n B r)]
          (fun ω ↦ protocolScores n B lcb (fun p ↦ X p ω) r) := by
        rw [@measurable_pi_iff Ω (Fin n) (fun _ ↦ ℝ)
          (TauCeti.Probability.blockSigma X (pastBlock n B r))]
        intro i
        have hKi := (measurable_pi_apply i).comp hK_r
        have hTi := (measurable_pi_apply i).comp hT_r
        have hmean_i : Measurable[TauCeti.Probability.blockSigma X (pastBlock n B r)]
            (fun ω ↦ protocolEmpMean n B lcb (fun p ↦ X p ω) r i) := by
          refine Measurable.ite (measurableSet_eq_fun hKi measurable_const) measurable_const ?_
          exact hTi.div (measurable_from_top.comp hKi)
        have hfin : Measurable[TauCeti.Probability.blockSigma X (pastBlock n B r)]
            (fun ω ↦ ∑ m ∈ Finset.range (B * r + 1),
              if protocolCount n B lcb (fun p ↦ X p ω) r i = m then
                lcb r m (protocolEmpMean n B lcb (fun p ↦ X p ω) r i)
              else 0) := by
          refine Finset.measurable_sum _ fun m _ ↦ Measurable.ite
            (measurableSet_eq_fun hKi measurable_const)
            ((hlcb_meas r m).comp hmean_i) measurable_const
        have heq : (fun ω ↦ ∑ m ∈ Finset.range (B * r + 1),
              if protocolCount n B lcb (fun p ↦ X p ω) r i = m then
                lcb r m (protocolEmpMean n B lcb (fun p ↦ X p ω) r i)
              else 0) =
            (fun ω ↦ protocolScores n B lcb (fun p ↦ X p ω) r i) := by
          ext ω
          have hK_le : protocolCount n B lcb (fun p ↦ X p ω) r i ≤ B * r := by
            rw [protocolCount_eq_sum]
            calc ∑ q ∈ Finset.range r, protocolAlloc n B lcb (fun p ↦ X p ω) q i
                ≤ ∑ _q ∈ Finset.range r, B := Finset.sum_le_sum fun q _ ↦ by
                    have ha := protocolAlloc_mem_actionSet i.pos lcb (fun p ↦ X p ω) q
                    calc protocolAlloc n B lcb (fun p ↦ X p ω) q i
                        ≤ ∑ j : Fin n, protocolAlloc n B lcb (fun p ↦ X p ω) q j :=
                          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
                      _ = B := mem_actionSet_iff.mp ha
              _ = B * r := by simp [Finset.sum_const, mul_comm]
          rw [Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hK_le))]
          rfl
        rw [← heq]
        exact hfin
      have ha_r : Measurable[TauCeti.Probability.blockSigma X (pastBlock n B r)]
          (fun ω ↦ protocolAlloc n B lcb (fun p ↦ X p ω) r) :=
        (measurable_ras B).comp hs_r
      have ha_r1 : Measurable[TauCeti.Probability.blockSigma X (pastBlock n B (r + 1))]
          (fun ω ↦ protocolAlloc n B lcb (fun p ↦ X p ω) r) :=
        ha_r.mono hm_mono le_rfl
      constructor
      · rw [@measurable_pi_iff Ω (Fin n) (fun _ ↦ ℕ)
          (TauCeti.Probability.blockSigma X (pastBlock n B (r + 1)))]
        intro i
        exact ((measurable_pi_apply i).comp hK_r1).add ((measurable_pi_apply i).comp ha_r1)
      · rw [@measurable_pi_iff Ω (Fin n) (fun _ ↦ ℝ)
          (TauCeti.Probability.blockSigma X (pastBlock n B (r + 1)))]
        intro i
        refine ((measurable_pi_apply i).comp hT_r1).add
          (Finset.measurable_sum _ fun u _ ↦ ?_)
        have hXu : Measurable[TauCeti.Probability.blockSigma X (pastBlock n B (r + 1))]
            (X (i, r, u)) :=
          TauCeti.Probability.measurable_blockSigma_of_mem
            (range_armRoundIdx_subset_pastBlock i r ⟨u, rfl⟩)
        exact Measurable.ite
          (measurableSet_lt measurable_const ((measurable_pi_apply i).comp ha_r1))
          hXu measurable_const

lemma measurable_protocolAlloc_past {n B : ℕ} {Ω : Type*} {lcb : ℕ → ℕ → ℝ → ℝ}
    (hlcb_meas : ∀ q m, Measurable (lcb q m)) (X : (Fin n × ℕ × Fin B) → Ω → ℝ) (r : ℕ) :
    Measurable[TauCeti.Probability.blockSigma X (pastBlock n B r)]
      (fun ω ↦ protocolAlloc n B lcb (fun p ↦ X p ω) r) := by
  have hK := (measurable_protocolHistory hlcb_meas X r).1
  have hT := (measurable_protocolHistory hlcb_meas X r).2
  have hs : Measurable[TauCeti.Probability.blockSigma X (pastBlock n B r)]
      (fun ω ↦ protocolScores n B lcb (fun p ↦ X p ω) r) := by
    rw [@measurable_pi_iff Ω (Fin n) (fun _ ↦ ℝ)
      (TauCeti.Probability.blockSigma X (pastBlock n B r))]
    intro i
    have hKi := (measurable_pi_apply i).comp hK
    have hTi := (measurable_pi_apply i).comp hT
    have hmean_i : Measurable[TauCeti.Probability.blockSigma X (pastBlock n B r)]
        (fun ω ↦ protocolEmpMean n B lcb (fun p ↦ X p ω) r i) :=
      Measurable.ite (measurableSet_eq_fun hKi measurable_const) measurable_const
        (hTi.div (measurable_from_top.comp hKi))
    have hfin : Measurable[TauCeti.Probability.blockSigma X (pastBlock n B r)]
        (fun ω ↦ ∑ m ∈ Finset.range (B * r + 1),
          if protocolCount n B lcb (fun p ↦ X p ω) r i = m then
            lcb r m (protocolEmpMean n B lcb (fun p ↦ X p ω) r i)
          else 0) :=
      Finset.measurable_sum _ fun m _ ↦ Measurable.ite
        (measurableSet_eq_fun hKi measurable_const)
        ((hlcb_meas r m).comp hmean_i) measurable_const
    have heq : (fun ω ↦ ∑ m ∈ Finset.range (B * r + 1),
          if protocolCount n B lcb (fun p ↦ X p ω) r i = m then
            lcb r m (protocolEmpMean n B lcb (fun p ↦ X p ω) r i)
          else 0) =
        (fun ω ↦ protocolScores n B lcb (fun p ↦ X p ω) r i) := by
      ext ω
      have hK_le : protocolCount n B lcb (fun p ↦ X p ω) r i ≤ B * r := by
        rw [protocolCount_eq_sum]
        calc ∑ q ∈ Finset.range r, protocolAlloc n B lcb (fun p ↦ X p ω) q i
            ≤ ∑ _q ∈ Finset.range r, B := Finset.sum_le_sum fun q _ ↦ by
                have ha := protocolAlloc_mem_actionSet i.pos lcb (fun p ↦ X p ω) q
                calc protocolAlloc n B lcb (fun p ↦ X p ω) q i
                    ≤ ∑ j : Fin n, protocolAlloc n B lcb (fun p ↦ X p ω) q j :=
                      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
                  _ = B := mem_actionSet_iff.mp ha
          _ = B * r := by simp [Finset.sum_const, mul_comm]
      rw [Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hK_le))]
      rfl
    rw [← heq]
    exact hfin
  exact (measurable_ras B).comp hs

lemma measurable_protocolAlloc {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {lcb : ℕ → ℕ → ℝ → ℝ} (hlcb_meas : ∀ q m, Measurable (lcb q m))
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p)) (r : ℕ) :
    Measurable (fun ω ↦ protocolAlloc n B lcb (fun p ↦ X p ω) r) :=
  (measurable_protocolAlloc_past hlcb_meas X r).mono
    (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hX_meas p) le_rfl

lemma measurable_protocolCount {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {lcb : ℕ → ℕ → ℝ → ℝ} (hlcb_meas : ∀ q m, Measurable (lcb q m))
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p)) (r : ℕ) (i : Fin n) :
    Measurable (fun ω ↦ protocolCount n B lcb (fun p ↦ X p ω) r i) :=
  ((measurable_pi_apply i).comp (measurable_protocolHistory hlcb_meas X r).1).mono
    (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hX_meas p) le_rfl

lemma measurable_protocolTimeSum {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {lcb : ℕ → ℕ → ℝ → ℝ} (hlcb_meas : ∀ q m, Measurable (lcb q m))
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p)) (r : ℕ) (i : Fin n) :
    Measurable (fun ω ↦ protocolTimeSum n B lcb (fun p ↦ X p ω) r i) :=
  ((measurable_pi_apply i).comp (measurable_protocolHistory hlcb_meas X r).2).mono
    (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hX_meas p) le_rfl

lemma measurable_protocolEmpMean {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {lcb : ℕ → ℕ → ℝ → ℝ} (hlcb_meas : ∀ q m, Measurable (lcb q m))
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p)) (r : ℕ) (i : Fin n) :
    Measurable (fun ω ↦ protocolEmpMean n B lcb (fun p ↦ X p ω) r i) :=
  Measurable.ite (measurableSet_eq_fun (measurable_protocolCount hlcb_meas hX_meas r i)
    measurable_const) measurable_const
    ((measurable_protocolTimeSum hlcb_meas hX_meas r i).div
      (measurable_from_top.comp (measurable_protocolCount hlcb_meas hX_meas r i)))

end GenericLCBProtocol

/-! ### `ATA` and `ATA-Empirical` protocols and peeling bad-event bounds -/

section ATAAndATAEmpirical

/-- Additive confidence radius `conf(i, r)` (`eq:s`) at 0-indexed round `r` (`k = r + 1`). -/
def ataConf (α : ℝ) (r m : ℕ) : ℝ :=
  2 * α * (√(Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) / (m : ℝ)) +
    Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) / (m : ℝ))

/-- Definitional expansion of `ataConf`. -/
lemma ataConf_def (α : ℝ) (r m : ℕ) :
    ataConf α r m =
      2 * α * (√(Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) / (m : ℝ)) +
        Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) / (m : ℝ)) := by rfl

/-- Lower confidence bound rule for `ATA` (`eq:s`). -/
def ataLCB (α : ℝ) (r m : ℕ) (μhat : ℝ) : ℝ :=
  if m = 0 then 0 else max 0 (μhat - ataConf α r m)

/-- Definitional expansion of `ataLCB`. -/
lemma ataLCB_def (α : ℝ) (r m : ℕ) (μhat : ℝ) :
    ataLCB α r m μhat = if m = 0 then 0 else max 0 (μhat - ataConf α r m) := by rfl

lemma ataConf_nonneg {α : ℝ} (hα : 0 ≤ α) (r m : ℕ) : 0 ≤ ataConf α r m := by
  have h1r : (1 : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 := by
    have hr : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    nlinarith
  have hlog : 0 ≤ Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) := Real.log_nonneg h1r
  rw [ataConf]
  positivity

lemma ataLCB_nonneg (α : ℝ) (r m : ℕ) (μhat : ℝ) : 0 ≤ ataLCB α r m μhat := by
  dsimp [ataLCB]
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

lemma ataLCB_zero (α : ℝ) (r : ℕ) (μhat : ℝ) : ataLCB α r 0 μhat = 0 := by
  simp [ataLCB]

lemma measurable_ataLCB (α : ℝ) (r m : ℕ) : Measurable (ataLCB α r m) := by
  by_cases hm : m = 0
  · have heq : ataLCB α r m = fun _ ↦ 0 := funext fun μhat ↦ by simp [ataLCB, hm]
    rw [heq]
    exact measurable_const
  · have heq : ataLCB α r m = fun μhat ↦ max 0 (μhat - ataConf α r m) :=
      funext fun μhat ↦ by simp [ataLCB, hm]
    rw [heq]
    exact measurable_const.max (measurable_id.sub_const _)

/-- Empirical confidence radius `C_{i, r}` (`def:s`) at 0-indexed round `r` (`k = r + 1`). -/
def ataEmpRad (r m : ℕ) : ℝ :=
  empConcRad m (1 / ((r + 1 : ℕ) : ℝ) ^ 2)

lemma ataEmpRad_def (r m : ℕ) :
    ataEmpRad r m =
      2 * √(Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) / (m : ℝ)) +
        2 * (Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) / (m : ℝ)) := by
  rw [ataEmpRad, empConcRad_def]
  congr 2 <;> [congr 2; congr 1] <;>
    rw [show 2 / (1 / ((r + 1 : ℕ) : ℝ) ^ 2) = 2 * ((r + 1 : ℕ) : ℝ) ^ 2 by
      rw [one_div, div_inv_eq_mul]]

lemma ataEmpRad_nonneg (r m : ℕ) : 0 ≤ ataEmpRad r m := by
  rw [ataEmpRad]
  have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  refine empConcRad_nonneg m (by positivity) ?_
  rw [div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
  nlinarith

/-- Multiplicative LCB rule for `ATA-Empirical` (`def:s`). -/
def ataEmpLCB (η : ℝ) (r m : ℕ) (μhat : ℝ) : ℝ :=
  if m = 0 then 0 else max 0 (μhat * (1 - η * ataEmpRad r m))

/-- Definitional expansion of `ataEmpLCB`. -/
lemma ataEmpLCB_def (η : ℝ) (r m : ℕ) (μhat : ℝ) :
    ataEmpLCB η r m μhat = if m = 0 then 0 else max 0 (μhat * (1 - η * ataEmpRad r m)) := by
  rfl

/-- For nonnegative empirical mean `0 ≤ μhat`, `ataEmpLCB` factors as `μhat * max 0 (1 - η * C)`
(`def:s`). -/
lemma ataEmpLCB_of_nonneg (η : ℝ) (r m : ℕ) {μhat : ℝ} (hμhat : 0 ≤ μhat) :
    ataEmpLCB η r m μhat = if m = 0 then 0 else μhat * max 0 (1 - η * ataEmpRad r m) := by
  rw [ataEmpLCB_def]
  split_ifs
  · rfl
  · rw [mul_max_of_nonneg _ _ hμhat, mul_zero]

/-- Multiplicative UCB rule for `ATA-Empirical` (`proof:thm:main2`). -/
def ataEmpUCB (η : ℝ) (r m : ℕ) (μhat : ℝ) : ℝ :=
  if m = 0 then 0 else μhat * (1 + 4 / 3 * η * ataEmpRad r m)

/-- Definitional expansion of `ataEmpUCB`. -/
lemma ataEmpUCB_def (η : ℝ) (r m : ℕ) (μhat : ℝ) :
    ataEmpUCB η r m μhat = if m = 0 then 0 else μhat * (1 + 4 / 3 * η * ataEmpRad r m) := by rfl

lemma ataEmpLCB_nonneg (η : ℝ) (r m : ℕ) (μhat : ℝ) : 0 ≤ ataEmpLCB η r m μhat := by
  dsimp [ataEmpLCB]
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

lemma ataEmpLCB_zero (η : ℝ) (r : ℕ) (μhat : ℝ) : ataEmpLCB η r 0 μhat = 0 := by
  simp [ataEmpLCB]

lemma measurable_ataEmpLCB (η : ℝ) (r m : ℕ) : Measurable (ataEmpLCB η r m) := by
  by_cases hm : m = 0
  · have heq : ataEmpLCB η r m = fun _ ↦ 0 := funext fun μhat ↦ by simp [ataEmpLCB, hm]
    rw [heq]
    exact measurable_const
  · have heq : ataEmpLCB η r m = fun μhat ↦ max 0 (μhat * (1 - η * ataEmpRad r m)) :=
      funext fun μhat ↦ by simp [ataEmpLCB, hm]
    rw [heq]
    exact measurable_const.max (measurable_id.mul_const _)

/-- Selected allocation vector `a_r` for `ATA` (`alg:ata`). -/
def ataAlloc (n B : ℕ) (α : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) : Fin n → ℕ :=
  protocolAlloc n B (ataLCB α) X r

lemma ataAlloc_def (n B : ℕ) (α : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) :
    ataAlloc n B α X r = protocolAlloc n B (ataLCB α) X r := by rfl

/-- Cumulative sample count `K_{i, r}` prior to round `r` for `ATA` (`alg:ata`). -/
def ataCount (n B : ℕ) (α : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℕ :=
  protocolCount n B (ataLCB α) X r i

lemma ataCount_def (n B : ℕ) (α : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    ataCount n B α X r i = protocolCount n B (ataLCB α) X r i := by rfl

/-- Cumulative observed computation time `T_{i, r}` prior to round `r` for `ATA` (`alg:ata`). -/
def ataTimeSum (n B : ℕ) (α : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℝ :=
  protocolTimeSum n B (ataLCB α) X r i

lemma ataTimeSum_def (n B : ℕ) (α : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    ataTimeSum n B α X r i = protocolTimeSum n B (ataLCB α) X r i := by rfl

/-- Empirical mean `\hat μ_{i, r}` prior to round `r` for `ATA` (`alg:ata`). -/
def ataEmpMean (n B : ℕ) (α : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℝ :=
  protocolEmpMean n B (ataLCB α) X r i

lemma ataEmpMean_def (n B : ℕ) (α : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    ataEmpMean n B α X r i = protocolEmpMean n B (ataLCB α) X r i := by rfl

/-- Lower confidence bound score `s_{i, r}` at round `r` for `ATA` (`eq:s`). -/
def ataScores (n B : ℕ) (α : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℝ :=
  protocolScores n B (ataLCB α) X r i

lemma ataScores_def (n B : ℕ) (α : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    ataScores n B α X r i = protocolScores n B (ataLCB α) X r i := by rfl

/-- Selected allocation vector `a_r` for `ATA-Empirical` (`def:s`). -/
def ataEmpAlloc (n B : ℕ) (η : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) : Fin n → ℕ :=
  protocolAlloc n B (ataEmpLCB η) X r

lemma ataEmpAlloc_def (n B : ℕ) (η : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) :
    ataEmpAlloc n B η X r = protocolAlloc n B (ataEmpLCB η) X r := by rfl

/-- Cumulative sample count `K_{i, r}` prior to round `r` for `ATA-Empirical`. -/
def ataEmpCount (n B : ℕ) (η : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℕ :=
  protocolCount n B (ataEmpLCB η) X r i

lemma ataEmpCount_def (n B : ℕ) (η : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    ataEmpCount n B η X r i = protocolCount n B (ataEmpLCB η) X r i := by rfl

/-- Cumulative observed computation time `T_{i, r}` prior to round `r` for `ATA-Empirical`. -/
def ataEmpTimeSum (n B : ℕ) (η : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℝ :=
  protocolTimeSum n B (ataEmpLCB η) X r i

lemma ataEmpTimeSum_def (n B : ℕ) (η : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    ataEmpTimeSum n B η X r i = protocolTimeSum n B (ataEmpLCB η) X r i := by rfl

/-- Empirical mean `\hat μ_{i, r}` prior to round `r` for `ATA-Empirical`. -/
def ataEmpEmpMean (n B : ℕ) (η : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℝ :=
  protocolEmpMean n B (ataEmpLCB η) X r i

lemma ataEmpEmpMean_def (n B : ℕ) (η : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    ataEmpEmpMean n B η X r i = protocolEmpMean n B (ataEmpLCB η) X r i := by rfl

/-- Multiplicative lower confidence bound score `\hat s_{i, r}` at round `r` for
`ATA-Empirical` (`def:s`). -/
def ataEmpScores (n B : ℕ) (η : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℝ :=
  protocolScores n B (ataEmpLCB η) X r i

lemma ataEmpScores_def (n B : ℕ) (η : ℝ) (X : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    ataEmpScores n B η X r i = protocolScores n B (ataEmpLCB η) X r i := by rfl

/-- Concentration failure event `\mathcal{E}_{i, r}` for `ATA` (`proof:thm:main`). -/
def ataBadEvent (n B : ℕ) (α : ℝ) {Ω : Type*} (X : (Fin n × ℕ × Fin B) → Ω → ℝ)
    (μ_vec : Fin n → ℝ) (r : ℕ) (i : Fin n) : Set Ω :=
  {ω | 0 < ataCount n B α (fun p ↦ X p ω) r i ∧
    ataConf α r (ataCount n B α (fun p ↦ X p ω) r i) <
      |ataEmpMean n B α (fun p ↦ X p ω) r i - μ_vec i|}

lemma ataBadEvent_def (n B : ℕ) (α : ℝ) {Ω : Type*} (X : (Fin n × ℕ × Fin B) → Ω → ℝ)
    (μ_vec : Fin n → ℝ) (r : ℕ) (i : Fin n) :
    ataBadEvent n B α X μ_vec r i =
      {ω | 0 < ataCount n B α (fun p ↦ X p ω) r i ∧
        ataConf α r (ataCount n B α (fun p ↦ X p ω) r i) <
          |ataEmpMean n B α (fun p ↦ X p ω) r i - μ_vec i|} := by rfl

/-- Union failure event `\mathcal{E}_r = ⋃_i \mathcal{E}_{i, r}` for `ATA`. -/
def ataBadEventAll (n B : ℕ) (α : ℝ) {Ω : Type*} (X : (Fin n × ℕ × Fin B) → Ω → ℝ)
    (μ_vec : Fin n → ℝ) (r : ℕ) : Set Ω :=
  ⋃ i : Fin n, ataBadEvent n B α X μ_vec r i

lemma ataBadEventAll_def (n B : ℕ) (α : ℝ) {Ω : Type*} (X : (Fin n × ℕ × Fin B) → Ω → ℝ)
    (μ_vec : Fin n → ℝ) (r : ℕ) :
    ataBadEventAll n B α X μ_vec r = ⋃ i : Fin n, ataBadEvent n B α X μ_vec r i := by rfl

/-- Concentration failure event `\mathcal{E}_{i, r}` for `ATA-Empirical` (`proof:thm:main2`). -/
def ataEmpBadEvent (n B : ℕ) (η : ℝ) {Ω : Type*} (X : (Fin n × ℕ × Fin B) → Ω → ℝ)
    (μ_vec : Fin n → ℝ) (r : ℕ) (i : Fin n) : Set Ω :=
  {ω | 0 < ataEmpCount n B η (fun p ↦ X p ω) r i ∧
    (μ_vec i < ataEmpScores n B η (fun p ↦ X p ω) r i ∨
      (η * ataEmpRad r (ataEmpCount n B η (fun p ↦ X p ω) r i) ≤ 1 / 4 ∧
        ataEmpUCB η r (ataEmpCount n B η (fun p ↦ X p ω) r i)
          (ataEmpEmpMean n B η (fun p ↦ X p ω) r i) < μ_vec i))}

lemma ataEmpBadEvent_def (n B : ℕ) (η : ℝ) {Ω : Type*} (X : (Fin n × ℕ × Fin B) → Ω → ℝ)
    (μ_vec : Fin n → ℝ) (r : ℕ) (i : Fin n) :
    ataEmpBadEvent n B η X μ_vec r i =
      {ω | 0 < ataEmpCount n B η (fun p ↦ X p ω) r i ∧
        (μ_vec i < ataEmpScores n B η (fun p ↦ X p ω) r i ∨
          (η * ataEmpRad r (ataEmpCount n B η (fun p ↦ X p ω) r i) ≤ 1 / 4 ∧
            ataEmpUCB η r (ataEmpCount n B η (fun p ↦ X p ω) r i)
              (ataEmpEmpMean n B η (fun p ↦ X p ω) r i) < μ_vec i))} := by rfl

/-- Union failure event `\mathcal{E}_r = ⋃_i \mathcal{E}_{i, r}` for `ATA-Empirical`. -/
def ataEmpBadEventAll (n B : ℕ) (η : ℝ) {Ω : Type*} (X : (Fin n × ℕ × Fin B) → Ω → ℝ)
    (μ_vec : Fin n → ℝ) (r : ℕ) : Set Ω :=
  ⋃ i : Fin n, ataEmpBadEvent n B η X μ_vec r i

lemma ataEmpBadEventAll_def (n B : ℕ) (η : ℝ) {Ω : Type*} (X : (Fin n × ℕ × Fin B) → Ω → ℝ)
    (μ_vec : Fin n → ℝ) (r : ℕ) :
    ataEmpBadEventAll n B η X μ_vec r = ⋃ i : Fin n, ataEmpBadEvent n B η X μ_vec r i := by rfl

@[simp]
lemma ataBadEventAll_zero (n B : ℕ) (α : ℝ) {Ω : Type*} (X : (Fin n × ℕ × Fin B) → Ω → ℝ)
    (μ_vec : Fin n → ℝ) : ataBadEventAll n B α X μ_vec 0 = ∅ := by
  ext ω
  simp [ataBadEventAll, ataBadEvent, ataCount]

@[simp]
lemma ataEmpBadEventAll_zero (n B : ℕ) (η : ℝ) {Ω : Type*} (X : (Fin n × ℕ × Fin B) → Ω → ℝ)
    (μ_vec : Fin n → ℝ) : ataEmpBadEventAll n B η X μ_vec 0 = ∅ := by
  ext ω
  simp [ataEmpBadEventAll, ataEmpBadEvent, ataEmpCount]

lemma measurableSet_ataBadEventAll {n B : ℕ} (α : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (μ_vec : Fin n → ℝ) (r : ℕ) :
    MeasurableSet (ataBadEventAll n B α X μ_vec r) := by
  refine MeasurableSet.iUnion fun i ↦ ?_
  have hcnt : Measurable fun ω ↦ ataCount n B α (fun p ↦ X p ω) r i :=
    measurable_protocolCount (measurable_ataLCB α) hX_meas r i
  have hmean : Measurable fun ω ↦ ataEmpMean n B α (fun p ↦ X p ω) r i :=
    measurable_protocolEmpMean (measurable_ataLCB α) hX_meas r i
  have hconf : Measurable fun ω ↦ ataConf α r (ataCount n B α (fun p ↦ X p ω) r i) :=
    (measurable_from_top (f := ataConf α r)).comp hcnt
  exact (measurableSet_lt measurable_const hcnt).inter
    (measurableSet_lt hconf (continuous_abs.measurable.comp (hmean.sub_const _)))

lemma measurableSet_ataEmpBadEventAll {n B : ℕ} (η : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (μ_vec : Fin n → ℝ) (r : ℕ) :
    MeasurableSet (ataEmpBadEventAll n B η X μ_vec r) := by
  refine MeasurableSet.iUnion fun i ↦ ?_
  have hcnt : Measurable fun ω ↦ ataEmpCount n B η (fun p ↦ X p ω) r i :=
    measurable_protocolCount (measurable_ataEmpLCB η) hX_meas r i
  have hmean : Measurable fun ω ↦ ataEmpEmpMean n B η (fun p ↦ X p ω) r i :=
    measurable_protocolEmpMean (measurable_ataEmpLCB η) hX_meas r i
  have hrad : Measurable fun ω ↦ η * ataEmpRad r (ataEmpCount n B η (fun p ↦ X p ω) r i) :=
    (measurable_from_top (f := fun m ↦ η * ataEmpRad r m)).comp hcnt
  have hscores : Measurable fun ω ↦ ataEmpScores n B η (fun p ↦ X p ω) r i := by
    have heq : (fun ω ↦ ataEmpScores n B η (fun p ↦ X p ω) r i) =
        fun ω ↦ if ataEmpCount n B η (fun p ↦ X p ω) r i = 0 then 0 else
          max 0 (ataEmpEmpMean n B η (fun p ↦ X p ω) r i *
            (1 - η * ataEmpRad r (ataEmpCount n B η (fun p ↦ X p ω) r i))) := by
      ext ω
      rfl
    rw [heq]
    exact Measurable.ite (measurableSet_eq_fun hcnt measurable_const) measurable_const
      (measurable_const.max (hmean.mul (measurable_const.sub hrad)))
  have hucb : Measurable fun ω ↦
      ataEmpUCB η r (ataEmpCount n B η (fun p ↦ X p ω) r i)
        (ataEmpEmpMean n B η (fun p ↦ X p ω) r i) := by
    have heq : (fun ω ↦ ataEmpUCB η r (ataEmpCount n B η (fun p ↦ X p ω) r i)
          (ataEmpEmpMean n B η (fun p ↦ X p ω) r i)) =
        fun ω ↦ if ataEmpCount n B η (fun p ↦ X p ω) r i = 0 then 0 else
          ataEmpEmpMean n B η (fun p ↦ X p ω) r i *
            (1 + 4 / 3 * η * ataEmpRad r (ataEmpCount n B η (fun p ↦ X p ω) r i)) := by
      ext ω; simp [ataEmpUCB]
    rw [heq]
    exact Measurable.ite (measurableSet_eq_fun hcnt measurable_const) measurable_const
      (hmean.mul (measurable_const.add
        (measurable_const.mul ((measurable_from_top (f := ataEmpRad r)).comp hcnt))))
  exact (measurableSet_lt measurable_const hcnt).inter
    ((measurableSet_lt measurable_const hscores).union
      ((measurableSet_le hrad measurable_const).inter (measurableSet_lt hucb measurable_const)))

/-- Peeling bound for `ataBadEvent` (`P(\mathcal{E}_{i, r}) ≤ 1 / (r + 1)^2`). -/
theorem measureReal_ataBadEvent_le {n B : ℕ} (hB : 0 < B) {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_indep : iIndepFun X P) {μ_vec : Fin n → ℝ}
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    (hX_α : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ α) (r : ℕ) (i : Fin n) :
    P.real (ataBadEvent n B α X μ_vec r i) ≤ 1 / ((r + 1 : ℕ) : ℝ) ^ 2 := by
  let a : ℕ → Ω → ℕ := fun q ω ↦ ataAlloc n B α (fun p ↦ X p ω) q i
  have ha_meas : ∀ q < r,
      Measurable[TauCeti.Probability.blockSigma X (pastBlock n B q)] (a q) := fun q _ ↦
    (measurable_pi_apply i).comp (measurable_protocolAlloc_past (measurable_ataLCB α) X q)
  have ha_le : ∀ q < r, ∀ ω, a q ω ≤ B := fun q _ ω ↦ by
    have ha := protocolAlloc_mem_actionSet i.pos (ataLCB α) (fun p ↦ X p ω) q
    calc a q ω ≤ ∑ j : Fin n, ataAlloc n B α (fun p ↦ X p ω) q j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = B := mem_actionSet_iff.mp ha
  have hK_eq : ∀ ω, (∑ q ∈ Finset.range r, a q ω) = ataCount n B α (fun p ↦ X p ω) r i :=
    fun ω ↦ (protocolCount_eq_sum n B (ataLCB α) (fun p ↦ X p ω) r i).symm
  have hK_dich : ∀ ω, ∑ q ∈ Finset.range r, a q ω = 0 ∨ B ≤ ∑ q ∈ Finset.range r, a q ω :=
    fun ω ↦ by
      rw [hK_eq ω]
      exact protocolCount_dichotomy hB (ataLCB α) (ataLCB_nonneg α)
        (fun q ↦ ataLCB_zero α q 0) _ r i
  have hpeel := peeling_concentration_sum_le hX_meas hX_indep pastBlock_mono
    (armRoundIdx_injective (B := B) i) (range_armRoundIdx_subset_pastBlock i)
    (disjoint_pastBlock_range_armRoundIdx i) (mean := μ_vec i) (α := α) (r := r)
    (fun q _ u ↦ hX_mem (i, q, u)) (fun q _ u ↦ hX_mean (i, q, u))
    (fun q _ u ↦ hX_α (i, q, u)) ha_meas ha_le hK_dich
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans hpeel
  intro ω hω
  simp only [ataBadEvent, Set.mem_ofPred_eq] at hω ⊢
  rw [hK_eq ω]
  refine ⟨hω.1, ?_⟩
  have hKpos_r : (0 : ℝ) < (ataCount n B α (fun p ↦ X p ω) r i : ℝ) := Nat.cast_pos.mpr hω.1
  have hS_eq : (∑ q ∈ Finset.range r, ∑ u : Fin B,
      if (u : ℕ) < a q ω then X (armRoundIdx i q u) ω - μ_vec i else 0) =
      ataTimeSum n B α (fun p ↦ X p ω) r i -
        (ataCount n B α (fun p ↦ X p ω) r i : ℝ) * μ_vec i :=
    (protocolTimeSum_sub_mul_eq_sum n B (ataLCB α) (fun p ↦ X p ω) r i (μ_vec i)).symm
  rw [hS_eq]
  set k : ℕ := ataCount n B α (fun p ↦ X p ω) r i
  set L : ℝ := Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2)
  have hL_nn : 0 ≤ L := by
    have hr1 : (1 : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 := by
      have hr : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
      nlinarith
    exact Real.log_nonneg hr1
  have hmean_eq : ataEmpMean n B α (fun p ↦ X p ω) r i - μ_vec i =
      (ataTimeSum n B α (fun p ↦ X p ω) r i - (k : ℝ) * μ_vec i) / (k : ℝ) := by
    change (if k = 0 then 0 else ataTimeSum n B α (fun p ↦ X p ω) r i / (k : ℝ)) - μ_vec i =
      (ataTimeSum n B α (fun p ↦ X p ω) r i - (k : ℝ) * μ_vec i) / (k : ℝ)
    simp only [hω.1.ne', ↓reduceIte]
    field_simp [hKpos_r.ne']
  have hlt := mul_lt_mul_of_pos_left hω.2 hKpos_r
  have hrhs_eq : (k : ℝ) * |ataEmpMean n B α (fun p ↦ X p ω) r i - μ_vec i| =
      |ataTimeSum n B α (fun p ↦ X p ω) r i - (k : ℝ) * μ_vec i| := by
    rw [hmean_eq, abs_div, abs_of_pos hKpos_r, mul_div_cancel₀ _ hKpos_r.ne']
  have hlhs_eq : (k : ℝ) * ataConf α r k = 2 * α * (√((k : ℝ) * L) + L) := by
    rw [ataConf]
    have hsqrt : (k : ℝ) * √(L / (k : ℝ)) = √((k : ℝ) * L) := by
      rw [show (k : ℝ) * √(L / (k : ℝ)) = √((k : ℝ) ^ 2 * (L / (k : ℝ))) by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKpos_r.le]]
      congr 1
      field_simp [hKpos_r.ne']
    calc (k : ℝ) * (2 * α * (√(L / (k : ℝ)) + L / (k : ℝ)))
        = 2 * α * ((k : ℝ) * √(L / (k : ℝ)) + (k : ℝ) * (L / (k : ℝ))) := by ring
      _ = 2 * α * (√((k : ℝ) * L) + L) := by rw [hsqrt, mul_div_cancel₀ _ hKpos_r.ne']
  linarith

/-- Union bound `P(\mathcal{E}_r) ≤ n / (r + 1)^2` for `ATA`. -/
theorem measureReal_ataBadEventAll_le {n B : ℕ} (hB : 0 < B) {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_indep : iIndepFun X P) {μ_vec : Fin n → ℝ}
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    (hX_α : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ α) (r : ℕ) :
    P.real (ataBadEventAll n B α X μ_vec r) ≤ (n : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 := by
  rw [ataBadEventAll, show (⋃ i : Fin n, ataBadEvent n B α X μ_vec r i) =
    ⋃ i ∈ (Finset.univ : Finset (Fin n)), ataBadEvent n B α X μ_vec r i by simp]
  refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
  calc ∑ i : Fin n, P.real (ataBadEvent n B α X μ_vec r i)
      ≤ ∑ _i : Fin n, (1 / ((r + 1 : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦
          measureReal_ataBadEvent_le hB hX_meas hX_indep hX_mem hX_mean hX_α r i
    _ = (n : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Peeling bound for `ataEmpBadEvent` (`P(\mathcal{E}_{i, r}) ≤ 1 / (r + 1)^2`). -/
theorem measureReal_ataEmpBadEvent_le {n B : ℕ} (hB : 0 < B) {η : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_indep : iIndepFun X P) (hX_nonneg : ∀ p, 0 ≤ᵐ[P] X p)
    {μ_vec : Fin n → ℝ} (hμ_pos : ∀ i, 0 < μ_vec i)
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    (hX_η : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ η * μ_vec p.1)
    (r : ℕ) (i : Fin n) :
    P.real (ataEmpBadEvent n B η X μ_vec r i) ≤ 1 / ((r + 1 : ℕ) : ℝ) ^ 2 := by
  let a : ℕ → Ω → ℕ := fun q ω ↦ ataEmpAlloc n B η (fun p ↦ X p ω) q i
  have ha_meas : ∀ q < r,
      Measurable[TauCeti.Probability.blockSigma X (pastBlock n B q)] (a q) := fun q _ ↦
    (measurable_pi_apply i).comp (measurable_protocolAlloc_past (measurable_ataEmpLCB η) X q)
  have ha_le : ∀ q < r, ∀ ω, a q ω ≤ B := fun q _ ω ↦ by
    have ha := protocolAlloc_mem_actionSet i.pos (ataEmpLCB η) (fun p ↦ X p ω) q
    calc a q ω ≤ ∑ j : Fin n, ataEmpAlloc n B η (fun p ↦ X p ω) q j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = B := mem_actionSet_iff.mp ha
  have hK_eq : ∀ ω, (∑ q ∈ Finset.range r, a q ω) = ataEmpCount n B η (fun p ↦ X p ω) r i :=
    fun ω ↦ (protocolCount_eq_sum n B (ataEmpLCB η) (fun p ↦ X p ω) r i).symm
  have hK_dich : ∀ ω, ∑ q ∈ Finset.range r, a q ω = 0 ∨ B ≤ ∑ q ∈ Finset.range r, a q ω :=
    fun ω ↦ by
      rw [hK_eq ω]
      exact protocolCount_dichotomy hB (ataEmpLCB η) (ataEmpLCB_nonneg η)
        (fun q ↦ ataEmpLCB_zero η q 0) _ r i
  have hpeel := peeling_concentration_sum_le hX_meas hX_indep pastBlock_mono
    (armRoundIdx_injective (B := B) i) (range_armRoundIdx_subset_pastBlock i)
    (disjoint_pastBlock_range_armRoundIdx i) (mean := μ_vec i) (α := η * μ_vec i) (r := r)
    (fun q _ u ↦ hX_mem (i, q, u)) (fun q _ u ↦ hX_mean (i, q, u))
    (fun q _ u ↦ hX_η (i, q, u)) ha_meas ha_le hK_dich
  have hall_nn : ∀ᵐ ω ∂P,
      ∀ q ∈ Finset.range r, ∀ u : Fin B, 0 ≤ X (i, q, u) ω := by
    have hq_all := (eventually_all_finset (Finset.range r)).mpr fun q _ ↦
      (eventually_all_finset (Finset.univ : Finset (Fin B))).mpr fun u _ ↦ hX_nonneg (i, q, u)
    filter_upwards [hq_all] with ω hω q hq u
    exact hω q hq u (Finset.mem_univ u)
  let N_null : Set Ω := {ω | ¬ ∀ q ∈ Finset.range r, ∀ u : Fin B, 0 ≤ X (i, q, u) ω}
  have hN_null : P N_null = 0 := ae_iff.mp hall_nn
  have hsub : ataEmpBadEvent n B η X μ_vec r i ⊆
      {ω | 0 < ∑ q ∈ Finset.range r, a q ω ∧
        2 * (η * μ_vec i) *
          (√(((∑ q ∈ Finset.range r, a q ω : ℕ) : ℝ) * Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2)) +
            Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2)) <
          |∑ q ∈ Finset.range r, ∑ u : Fin B,
            if (u : ℕ) < a q ω then X (armRoundIdx i q u) ω - μ_vec i else 0|} ∪ N_null := by
    intro ω hω
    by_cases hnn : ∀ q ∈ Finset.range r, ∀ u : Fin B, 0 ≤ X (i, q, u) ω
    · refine Or.inl ?_
      simp only [ataEmpBadEvent, Set.mem_ofPred_eq] at hω ⊢
      rw [hK_eq ω]
      refine ⟨hω.1, ?_⟩
      by_contra! hle_sum
      have hT_nn : 0 ≤ ataEmpTimeSum n B η (fun p ↦ X p ω) r i := by
        rw [ataEmpTimeSum, protocolTimeSum_eq_sum]
        refine Finset.sum_nonneg fun q hq ↦ Finset.sum_nonneg fun u _ ↦ ?_
        split_ifs
        · exact hnn q hq u
        · exact le_rfl
      set k : ℕ := ataEmpCount n B η (fun p ↦ X p ω) r i
      have hk_pos : 0 < k := hω.1
      have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hxhat_nn : 0 ≤ ataEmpEmpMean n B η (fun p ↦ X p ω) r i := by
        change 0 ≤ if k = 0 then 0 else ataEmpTimeSum n B η (fun p ↦ X p ω) r i / (k : ℝ)
        simp only [hk_pos.ne', ↓reduceIte]
        exact div_nonneg hT_nn hk_r.le
      have hS_eq : (∑ q ∈ Finset.range r, ∑ u : Fin B,
          if (u : ℕ) < a q ω then X (armRoundIdx i q u) ω - μ_vec i else 0) =
          ataEmpTimeSum n B η (fun p ↦ X p ω) r i - (k : ℝ) * μ_vec i :=
        (protocolTimeSum_sub_mul_eq_sum n B (ataEmpLCB η) (fun p ↦ X p ω) r i (μ_vec i)).symm
      rw [hS_eq] at hle_sum
      set L : ℝ := Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2)
      have hdev : |ataEmpEmpMean n B η (fun p ↦ X p ω) r i - μ_vec i| ≤
          (η * μ_vec i) * ataEmpRad r k := by
        have hmean_eq : ataEmpEmpMean n B η (fun p ↦ X p ω) r i - μ_vec i =
            (ataEmpTimeSum n B η (fun p ↦ X p ω) r i - (k : ℝ) * μ_vec i) / (k : ℝ) := by
          change (if k = 0 then 0
            else ataEmpTimeSum n B η (fun p ↦ X p ω) r i / (k : ℝ)) - μ_vec i =
            (ataEmpTimeSum n B η (fun p ↦ X p ω) r i - (k : ℝ) * μ_vec i) / (k : ℝ)
          simp only [hk_pos.ne', ↓reduceIte]
          field_simp [hk_r.ne']
        rw [hmean_eq, abs_div, abs_of_pos hk_r, div_le_iff₀ hk_r]
        refine hle_sum.trans_eq ?_
        rw [ataEmpRad_def]
        have hsqrt : √((k : ℝ) * L) = √(L / (k : ℝ)) * (k : ℝ) := by
          rw [show √(L / (k : ℝ)) * (k : ℝ) = √((L / (k : ℝ)) * (k : ℝ) ^ 2) by
            rw [Real.sqrt_mul (by
              have hr1 : (1 : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 := by
                have hr : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
                nlinarith
              exact div_nonneg (Real.log_nonneg hr1) hk_r.le), Real.sqrt_sq hk_r.le]]
          congr 1
          field_simp [hk_r.ne']
        rw [hsqrt]
        field_simp [hk_r.ne']
        ring
      have hpt := lem_conc2_pointwise hxhat_nn (hμ_pos i) le_rfl (ataEmpRad_nonneg r k) hdev
      have hs_eq : ataEmpScores n B η (fun p ↦ X p ω) r i =
          max 0 (1 - η * ataEmpRad r k) * ataEmpEmpMean n B η (fun p ↦ X p ω) r i := by
        change (if k = 0 then 0
          else max 0 (ataEmpEmpMean n B η (fun p ↦ X p ω) r i * (1 - η * ataEmpRad r k))) =
          max 0 (1 - η * ataEmpRad r k) * ataEmpEmpMean n B η (fun p ↦ X p ω) r i
        simp only [hk_pos.ne', ↓reduceIte]
        rw [mul_comm (max 0 (1 - η * ataEmpRad r k)),
          mul_max_of_nonneg _ _ hxhat_nn, mul_zero]
      have hu_eq : ataEmpUCB η r k (ataEmpEmpMean n B η (fun p ↦ X p ω) r i) =
          (1 + 4 / 3 * η * ataEmpRad r k) * ataEmpEmpMean n B η (fun p ↦ X p ω) r i := by
        change (if k = 0 then 0 else
            ataEmpEmpMean n B η (fun p ↦ X p ω) r i * (1 + 4 / 3 * η * ataEmpRad r k)) =
          (1 + 4 / 3 * η * ataEmpRad r k) * ataEmpEmpMean n B η (fun p ↦ X p ω) r i
        simp only [hk_pos.ne', ↓reduceIte]
        ring
      rcases hω.2 with hs_lt | ⟨hqtr, hu_lt⟩
      · rw [hs_eq] at hs_lt
        linarith [hpt.1]
      · rw [hu_eq] at hu_lt
        linarith [hpt.2 hqtr]
    · exact Or.inr hnn
  have hunion := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  rw [measureReal_def P N_null, hN_null, ENNReal.toReal_zero, add_zero] at hunion
  exact hunion.trans hpeel

/-- Union bound `P(\mathcal{E}_r) ≤ n / (r + 1)^2` for `ATA-Empirical`. -/
theorem measureReal_ataEmpBadEventAll_le {n B : ℕ} (hB : 0 < B) {η : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_indep : iIndepFun X P) (hX_nonneg : ∀ p, 0 ≤ᵐ[P] X p)
    {μ_vec : Fin n → ℝ} (hμ_pos : ∀ i, 0 < μ_vec i)
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    (hX_η : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ η * μ_vec p.1) (r : ℕ) :
    P.real (ataEmpBadEventAll n B η X μ_vec r) ≤ (n : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 := by
  rw [ataEmpBadEventAll, show (⋃ i : Fin n, ataEmpBadEvent n B η X μ_vec r i) =
    ⋃ i ∈ (Finset.univ : Finset (Fin n)), ataEmpBadEvent n B η X μ_vec r i by simp]
  refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
  calc ∑ i : Fin n, P.real (ataEmpBadEvent n B η X μ_vec r i)
      ≤ ∑ _i : Fin n, (1 / ((r + 1 : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ measureReal_ataEmpBadEvent_le hB hX_meas hX_indep
          hX_nonneg hμ_pos hX_mem hX_mean hX_η r i
    _ = (n : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end ATAAndATAEmpirical

/-! ### Canonical product-measure Rademacher model for joint non-vacuity and sharpness -/

section CanonicalProductModel

/-- Canonical infinite-product Rademacher measure on `(Fin n × ℕ × Fin B) → ℝ`. -/
def rademacherProductMeasure (n B : ℕ) : Measure ((Fin n × ℕ × Fin B) → ℝ) :=
  Measure.infinitePi fun _ : Fin n × ℕ × Fin B ↦ TauCeti.Probability.rademacherMeasure

/-- The canonical Rademacher product measure on `(Fin n × ℕ × Fin B) → ℝ` is a probability
measure. -/
instance isProbabilityMeasure_rademacherProductMeasure (n B : ℕ) :
    IsProbabilityMeasure (rademacherProductMeasure n B) := by
  dsimp [rademacherProductMeasure]
  infer_instance

/-- Binary `±1` sign mapping agreeing `rademacherMeasure`-a.e. with `id`. -/
def radSign (z : ℝ) : ℝ :=
  if 0 ≤ z then 1 else -1

/-- Pointwise task-time family `μ_i + ε_i · radSign (ω_{i, q, u})` on the product space. -/
def rademacherTaskTime {n B : ℕ} (μ_vec ε_vec : Fin n → ℝ)
    (p : Fin n × ℕ × Fin B) (ω : (Fin n × ℕ × Fin B) → ℝ) : ℝ :=
  μ_vec p.1 + ε_vec p.1 * radSign (ω p)

lemma measurable_radSign : Measurable radSign :=
  Measurable.ite (measurableSet_Ici) measurable_const measurable_const

lemma radSign_ae_eq_id : radSign =ᵐ[TauCeti.Probability.rademacherMeasure] id := by
  have hms : MeasurableSet {a : ℝ | ¬radSign a = id a} :=
    (measurableSet_eq_fun measurable_radSign measurable_id).compl
  rw [Filter.EventuallyEq, ae_iff, TauCeti.Probability.rademacherMeasure_eq, add_apply,
    smul_apply, smul_apply, Measure.dirac_apply' _ hms, Measure.dirac_apply' _ hms]
  simp [radSign]

lemma measurable_rademacherTaskTime {n B : ℕ} (μ_vec ε_vec : Fin n → ℝ)
    (p : Fin n × ℕ × Fin B) :
    Measurable (rademacherTaskTime (B := B) μ_vec ε_vec p) :=
  measurable_const.add (measurable_const.mul (measurable_radSign.comp (measurable_pi_apply p)))

lemma iIndepFun_rademacherTaskTime {n B : ℕ} (μ_vec ε_vec : Fin n → ℝ) :
    iIndepFun (rademacherTaskTime (B := B) μ_vec ε_vec) (rademacherProductMeasure n B) :=
  iIndepFun_infinitePi fun _p ↦
    measurable_const.add (measurable_const.mul measurable_radSign)

/-- Task times of the same worker `p.1 = q.1` are identically distributed across all rounds and
units under `rademacherProductMeasure`. -/
lemma identDistrib_rademacherTaskTime {n B : ℕ} (μ_vec ε_vec : Fin n → ℝ)
    (p q : Fin n × ℕ × Fin B) (hpq : p.1 = q.1) :
    IdentDistrib (rademacherTaskTime (B := B) μ_vec ε_vec p)
      (rademacherTaskTime (B := B) μ_vec ε_vec q)
      (rademacherProductMeasure n B) (rademacherProductMeasure n B) := by
  have heval : IdentDistrib (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ ω p)
      (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ ω q)
      (rademacherProductMeasure n B) (rademacherProductMeasure n B) :=
    ⟨(measurable_pi_apply p).aemeasurable, (measurable_pi_apply q).aemeasurable, by
      dsimp [rademacherProductMeasure]
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hg : Measurable (fun x : ℝ ↦ μ_vec q.1 + ε_vec q.1 * radSign x) :=
    measurable_const.add (measurable_const.mul measurable_radSign)
  unfold rademacherTaskTime
  rw [hpq]
  exact heval.comp hg

lemma rademacherTaskTime_bounds {n B : ℕ} (μ_vec ε_vec : Fin n → ℝ)
    (p : Fin n × ℕ × Fin B) (ω : (Fin n × ℕ × Fin B) → ℝ) :
    μ_vec p.1 - |ε_vec p.1| ≤ rademacherTaskTime (B := B) μ_vec ε_vec p ω ∧
      rademacherTaskTime (B := B) μ_vec ε_vec p ω ≤ μ_vec p.1 + |ε_vec p.1| := by
  have h1 : |ε_vec p.1 * radSign (ω p)| ≤ |ε_vec p.1| := by
    rw [abs_mul, show |radSign (ω p)| = 1 by dsimp [radSign]; split_ifs <;> norm_num, mul_one]
  rcases abs_le.mp h1 with ⟨hl, hr⟩
  dsimp only [rademacherTaskTime]
  exact ⟨by linarith, by linarith⟩

lemma rademacherTaskTime_nonneg {n B : ℕ} {μ_vec ε_vec : Fin n → ℝ}
    (hε : ∀ i, |ε_vec i| ≤ μ_vec i) (p : Fin n × ℕ × Fin B)
    (ω : (Fin n × ℕ × Fin B) → ℝ) :
    0 ≤ rademacherTaskTime (B := B) μ_vec ε_vec p ω := by
  linarith [(rademacherTaskTime_bounds μ_vec ε_vec p ω).1, hε p.1]

private lemma rademacherTaskTime_ae_eq {n B : ℕ} (μ_vec ε_vec : Fin n → ℝ)
    (p : Fin n × ℕ × Fin B) :
    rademacherTaskTime (B := B) μ_vec ε_vec p =ᵐ[rademacherProductMeasure n B]
      fun ω ↦ μ_vec p.1 + ε_vec p.1 * ω p := by
  have hlaw : Measure.map (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ ω p)
      (rademacherProductMeasure n B) = TauCeti.Probability.rademacherMeasure :=
    Measure.infinitePi_map_eval _ p
  have hev : Measurable (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ ω p) := measurable_pi_apply p
  have hae : (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ radSign (ω p)) =ᵐ[rademacherProductMeasure n B]
      fun ω ↦ ω p := by
    have hms : MeasurableSet {x : ℝ | radSign x = id x} :=
      measurableSet_eq_fun measurable_radSign measurable_id
    have h1 := (ae_map_iff (μ := rademacherProductMeasure n B)
      (p := fun x : ℝ ↦ radSign x = id x) hev.aemeasurable hms).mp
    rw [hlaw] at h1
    exact h1 radSign_ae_eq_id
  filter_upwards [hae] with ω hω
  dsimp only [rademacherTaskTime]
  rw [hω]

private lemma eOrliczPsiNorm_eval_rademacher {n B : ℕ} (p : Fin n × ℕ × Fin B) :
    eOrliczPsiNorm 1 (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ ω p) (rademacherProductMeasure n B) =
      eOrliczPsiNorm 1 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure := by
  have hlaw : Measure.map (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ ω p)
      (rademacherProductMeasure n B) = TauCeti.Probability.rademacherMeasure :=
    Measure.infinitePi_map_eval _ p
  simp_rw [eOrliczPsiNorm_def, id_eq]
  congr 1; funext c; congr 1; funext _
  have hm_fun : Measurable (fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz 1 (|x| / (c : ℝ)))) :=
    ((continuousOn_psiOrlicz zero_lt_one).comp_continuous (continuous_abs.div_const _)
      fun _ ↦ div_nonneg (abs_nonneg _) c.coe_nonneg).measurable.ennreal_ofReal
  have hmap : ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz 1 (|x| / (c : ℝ)))
      ∂TauCeti.Probability.rademacherMeasure =
      ∫⁻ ω : (Fin n × ℕ × Fin B) → ℝ, ENNReal.ofReal (psiOrlicz 1 (|ω p| / (c : ℝ)))
        ∂(rademacherProductMeasure n B) := by
    rw [← hlaw, lintegral_map hm_fun (measurable_pi_apply p)]
  rw [hmap]

lemma memOrliczPsi_one_rademacherTaskTime {n B : ℕ} (μ_vec ε_vec : Fin n → ℝ)
    (p : Fin n × ℕ × Fin B) :
    MemOrliczPsi 1 (rademacherTaskTime (B := B) μ_vec ε_vec p) (rademacherProductMeasure n B) := by
  have heval_mem : MemOrliczPsi 1 (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ ω p)
      (rademacherProductMeasure n B) := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_eval_rademacher]
    exact (memOrliczPsi_id_rademacherMeasure zero_lt_one).1
  have hconst : MemOrliczPsi 1 (fun _ : (Fin n × ℕ × Fin B) → ℝ ↦ μ_vec p.1)
      (rademacherProductMeasure n B) := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_one]
    exact ENNReal.ofReal_ne_top
  have hlin : MemOrliczPsi 1 (fun ω ↦ μ_vec p.1 + ε_vec p.1 * ω p)
      (rademacherProductMeasure n B) :=
    hconst.add_of_one_le le_rfl aestronglyMeasurable_const
      ((measurable_pi_apply p).aestronglyMeasurable.const_mul _)
      (heval_mem.const_mul zero_lt_one (ε_vec p.1))
  rw [memOrliczPsi_iff, eOrliczPsiNorm_congr_ae (rademacherTaskTime_ae_eq μ_vec ε_vec p)]
  exact hlin

lemma integral_rademacherTaskTime {n B : ℕ} (μ_vec ε_vec : Fin n → ℝ)
    (p : Fin n × ℕ × Fin B) :
    ∫ ω, rademacherTaskTime (B := B) μ_vec ε_vec p ω ∂(rademacherProductMeasure n B) =
      μ_vec p.1 := by
  rw [integral_congr_ae (rademacherTaskTime_ae_eq μ_vec ε_vec p)]
  have hint_eval : Integrable (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ ω p)
      (rademacherProductMeasure n B) := by
    have heval_mem : MemOrliczPsi 1 (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ ω p)
        (rademacherProductMeasure n B) := by
      rw [memOrliczPsi_iff, eOrliczPsiNorm_eval_rademacher]
      exact (memOrliczPsi_id_rademacherMeasure zero_lt_one).1
    exact heval_mem.integrable zero_lt_one (measurable_pi_apply p).aestronglyMeasurable
  have hint_zero : ∫ ω : (Fin n × ℕ × Fin B) → ℝ, ω p ∂(rademacherProductMeasure n B) = 0 := by
    have hlaw : Measure.map (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ ω p)
        (rademacherProductMeasure n B) = TauCeti.Probability.rademacherMeasure :=
      Measure.infinitePi_map_eval _ p
    have hmap : ∫ x : ℝ, x ∂(Measure.map (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ ω p)
        (rademacherProductMeasure n B)) =
        ∫ ω : (Fin n × ℕ × Fin B) → ℝ, ω p ∂(rademacherProductMeasure n B) :=
      integral_map (measurable_pi_apply p).aemeasurable aestronglyMeasurable_id
    calc ∫ ω, ω p ∂(rademacherProductMeasure n B)
        = ∫ x : ℝ, x ∂(Measure.map (fun ω : (Fin n × ℕ × Fin B) → ℝ ↦ ω p)
            (rademacherProductMeasure n B)) := hmap.symm
      _ = ∫ x : ℝ, x ∂TauCeti.Probability.rademacherMeasure := by rw [hlaw]
      _ = 0 := by rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
  rw [integral_add (integrable_const _) (hint_eval.const_mul _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul, hint_zero, mul_zero, add_zero]

lemma psiOrliczNorm_one_rademacherTaskTime_sub {n B : ℕ} (μ_vec ε_vec : Fin n → ℝ)
    (p : Fin n × ℕ × Fin B) :
    psiOrliczNorm 1 (fun ω ↦ rademacherTaskTime (B := B) μ_vec ε_vec p ω - μ_vec p.1)
      (rademacherProductMeasure n B) = |ε_vec p.1| / Real.log 2 := by
  have hae : (fun ω ↦ rademacherTaskTime (B := B) μ_vec ε_vec p ω - μ_vec p.1) =ᵐ[
      rademacherProductMeasure n B] fun ω ↦ ε_vec p.1 * ω p := by
    filter_upwards [rademacherTaskTime_ae_eq μ_vec ε_vec p] with ω hω
    linarith
  rw [psiOrliczNorm_congr_ae hae, psiOrliczNorm_const_mul zero_lt_one, psiOrliczNorm_def,
    eOrliczPsiNorm_eval_rademacher, ← psiOrliczNorm_def,
    (memOrliczPsi_id_rademacherMeasure zero_lt_one).2]
  simp [div_eq_mul_inv]

/-- Joint non-vacuity witness showing the `ATA` and `ATA-Empirical` model hypotheses are mutually
consistent and strictly non-degenerate on every instance `n ≥ 2, B ≥ 1`. -/
lemma rademacher_model_nonvacuity {n B : ℕ} (hn : 2 ≤ n) (hB : 1 ≤ B) :
    let μ_vec : Fin n → ℝ := fun i ↦ (i : ℝ) + 1
    let ε_vec : Fin n → ℝ := fun _ ↦ 1 / 2
    let P := rademacherProductMeasure n B
    let X := rademacherTaskTime (B := B) μ_vec ε_vec
    IsProbabilityMeasure P ∧ (∀ p, Measurable (X p)) ∧ iIndepFun X P ∧
      (∀ p, 0 ≤ᵐ[P] X p) ∧ (∀ i, 0 < μ_vec i) ∧
      (∀ p, MemOrliczPsi 1 (X p) P) ∧ (∀ p, ∫ ω, X p ω ∂P = μ_vec p.1) ∧
      (∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ 1) ∧
      (∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ 1 * μ_vec p.1) ∧
      proxyLoss (RAS μ_vec B) μ_vec < (B : ℝ) * μ_vec ⟨1, by omega⟩ := by
  intro μ_vec ε_vec P X
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp_lt
  refine ⟨inferInstance, measurable_rademacherTaskTime μ_vec ε_vec,
    iIndepFun_rademacherTaskTime μ_vec ε_vec,
    fun p ↦ ae_of_all _ (rademacherTaskTime_nonneg (fun i ↦ by
      dsimp [μ_vec, ε_vec]; norm_num; linarith [Nat.cast_nonneg (α := ℝ) i.val]) p),
    fun i ↦ by dsimp [μ_vec]; positivity,
    memOrliczPsi_one_rademacherTaskTime μ_vec ε_vec,
    integral_rademacherTaskTime μ_vec ε_vec,
    fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · rw [psiOrliczNorm_one_rademacherTaskTime_sub]
    dsimp [ε_vec]
    norm_num
    rw [div_le_one (Real.log_pos one_lt_two)]
    linarith
  · rw [psiOrliczNorm_one_rademacherTaskTime_sub]
    dsimp [μ_vec, ε_vec]
    norm_num
    have h1 : 1 / 2 / Real.log 2 ≤ 1 := by
      rw [div_le_one (Real.log_pos one_lt_two)]
      linarith
    have h2 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.1.val]
    linarith
  · let a₀ : Fin n → ℕ := fun i ↦ if i.val = 0 then B else 0
    have ha₀ : a₀ ∈ ActionSet n B := by
      rw [mem_actionSet_iff]
      let i₀ : Fin n := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : a₀ i₀ = B := by simp [a₀, i₀]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, a₀ j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_erase, ne_eq, Fin.ext_iff] at hj
        have hj0 : j.val ≠ 0 := hj.1
        simp [a₀, hj0]
      rw [h0, hrest, add_zero]
    have hopt := ras_optimality (s := μ_vec) (fun i ↦ by dsimp [μ_vec]; positivity) ha₀
    have ha₀_loss : proxyLoss a₀ μ_vec ≤ (B : ℝ) := by
      rw [proxyLoss_le_iff (by omega : 0 < n)]
      intro i
      by_cases hi : i.val = 0
      · simp [a₀, μ_vec, hi]
      · simp [a₀, hi]
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hμ1 : μ_vec ⟨1, by omega⟩ = 2 := by simp [μ_vec]; norm_num
    rw [hμ1]
    linarith

end CanonicalProductModel

end Papers.arxiv_2502_00775

end

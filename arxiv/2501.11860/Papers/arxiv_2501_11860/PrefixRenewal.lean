module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Shirin Jalali,
"Bayesian Despeckling of Structured Sources", arXiv:2501.11860 (v2),
https://arxiv.org/abs/2501.11860. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_11860.RenewalCoupling

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2501_11860.GeometricTail

/-!
# Prefix Renewal Coupling and Truncated Geometric MSE Lower Bound

This module establishes the finite-sample prefix renewal coupling between `Bernoulli(q_0)` coin
flips and fixed-count i.i.d. positive-support `Geometric(q_0)` segment lengths, together with the
Chernoff-truncated segment MSE lower bound used in Section 4 of *Bayesian Despeckling of
Structured Sources* (`arXiv:2501.11860v2`).

## Main declarations

* `Papers.arxiv_2501_11860.weightList`, `singleRunBools`, `appendRunsList`,
  `bernoulli_segMSE_sum_ge`: injective prefix encoding of `M` run lengths `(t_0, ..., t_{M-1})`
  with `∑ t_r ≤ m` into `Fin m → Bool`, lower-bounding the expected Bernoulli segment MSE sum.
* `Papers.arxiv_2501_11860.truncated_geom_segMSE_sum_ge`: exponential tail bound on
  the complement event `∑ t_r ≥ n` yielding the finite-sample lower bound for `M` i.i.d.
  `Geometric(q_0)` segments.

## Source correspondence

* Section 4, Eq. (17) & Eq. (28) (lines 615–620, 742–753).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_11860

/-! ### Prefix renewal injection on finite coin-flip lists -/

/-- List-level product probability weight of a finite coin-flip list `bs : List Bool`. -/
@[expose] noncomputable def weightList (q₀ : unitInterval) (bs : List Bool) : ℝ :=
  (bs.map fun b ↦ if b then (q₀ : ℝ) else 1 - (q₀ : ℝ)).prod

/-- Agreement of `weightList` on `List.ofFn b` with `weightBool q₀ b`. -/
theorem weightList_ofFn {m : ℕ} (q₀ : unitInterval) (b : Fin m → Bool) :
    weightList q₀ (List.ofFn b) = weightBool q₀ b := by
  rw [weightList, List.map_ofFn, List.prod_ofFn]
  rfl

/-- Boolean encoding of a single run of length `t ≥ 1`: `t - 1` `false`s followed by `true`. -/
@[expose] def singleRunBools (t : ℕ) : List Bool :=
  List.replicate (t - 1) false ++ [true]

/-- Concatenation of run encodings `ts : List ℕ` and remaining coin flips `b_rem : List Bool`. -/
@[expose] def appendRunsList (ts : List ℕ) (b_rem : List Bool) : List Bool :=
  ts.flatMap singleRunBools ++ b_rem

private theorem singleRunBools_length {t : ℕ} (ht : 1 ≤ t) : (singleRunBools t).length = t := by
  simp [singleRunBools]
  omega

private theorem appendRunsList_length {ts : List ℕ} (ht : ∀ t ∈ ts, 1 ≤ t) (b_rem : List Bool) :
    (appendRunsList ts b_rem).length = ts.sum + b_rem.length := by
  induction ts with
  | nil => simp [appendRunsList]
  | cons t ts' ih =>
    have ht1 : 1 ≤ t := ht t List.mem_cons_self
    have hts' : ∀ s ∈ ts', 1 ≤ s := fun s hs ↦ ht s (List.mem_cons_of_mem t hs)
    simp only [appendRunsList, List.flatMap_cons, List.append_assoc, List.length_append,
      List.sum_cons]
    have ih' := ih hts'
    simp only [appendRunsList, List.length_append] at ih'
    rw [singleRunBools_length ht1, ih']
    ring

private theorem weightList_appendRunsList (q₀ : unitInterval) {ts : List ℕ}
    (ht : ∀ t ∈ ts, 1 ≤ t) (b_rem : List Bool) :
    weightList q₀ (appendRunsList ts b_rem) =
      (ts.map fun t ↦ (1 - (q₀ : ℝ)) ^ (t - 1) * (q₀ : ℝ)).prod * weightList q₀ b_rem := by
  induction ts with
  | nil => simp [appendRunsList, weightList]
  | cons t ts' ih =>
    have hts' : ∀ s ∈ ts', 1 ≤ s := fun s hs ↦ ht s (List.mem_cons_of_mem t hs)
    have ih' := ih hts'
    simp only [appendRunsList, List.flatMap_cons, weightList, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons] at ih' ⊢
    have hsingle :
        ((singleRunBools t).map fun b ↦ if b then (q₀ : ℝ) else 1 - (q₀ : ℝ)).prod =
        (1 - (q₀ : ℝ)) ^ (t - 1) * (q₀ : ℝ) := by
      simp [singleRunBools, List.map_replicate, List.prod_replicate]
    rw [hsingle, mul_assoc, ih', ← mul_assoc]

private theorem appendRunsList_injective :
    ∀ {ts₁ ts₂ : List ℕ}, (∀ t ∈ ts₁, 1 ≤ t) → (∀ t ∈ ts₂, 1 ≤ t) →
      ts₁.length = ts₂.length → ∀ {b₁ b₂ : List Bool},
      appendRunsList ts₁ b₁ = appendRunsList ts₂ b₂ → ts₁ = ts₂ ∧ b₁ = b₂
  | [], [], _, _, _, _, _, h => ⟨rfl, h⟩
  | t₁ :: ts₁', t₂ :: ts₂', ht₁, ht₂, hlen, b₁, b₂, h => by
    have ht1_pos : 1 ≤ t₁ := ht₁ t₁ List.mem_cons_self
    have ht2_pos : 1 ≤ t₂ := ht₂ t₂ List.mem_cons_self
    obtain ⟨k₁, rfl⟩ : ∃ k₁, t₁ = k₁ + 1 := ⟨t₁ - 1, (Nat.sub_add_cancel ht1_pos).symm⟩
    obtain ⟨k₂, rfl⟩ : ∃ k₂, t₂ = k₂ + 1 := ⟨t₂ - 1, (Nat.sub_add_cancel ht2_pos).symm⟩
    have hcons : ∀ (k : ℕ) (ts : List ℕ) (b : List Bool),
        appendRunsList ((k + 1 + 1) :: ts) b = false :: appendRunsList ((k + 1) :: ts) b := by
      intro k ts b
      simp [appendRunsList, singleRunBools, List.replicate_succ]
    have hk_eq : k₁ = k₂ := by
      clear * - h hcons
      induction k₁ generalizing k₂ with
      | zero =>
        cases k₂ with
        | zero => rfl
        | succ k₂' => simp [appendRunsList, singleRunBools, List.replicate_succ] at h
      | succ k₁' ihk =>
        cases k₂ with
        | zero => simp [appendRunsList, singleRunBools, List.replicate_succ] at h
        | succ k₂' =>
          rw [hcons, hcons, List.cons.injEq] at h
          exact congrArg Nat.succ (ihk k₂' h.2)
    subst hk_eq
    simp only [appendRunsList, singleRunBools, Nat.add_sub_cancel, List.flatMap_cons,
      List.append_assoc, List.append_cancel_left_eq] at h
    have ih := appendRunsList_injective
      (fun s hs ↦ ht₁ s (List.mem_cons_of_mem _ hs))
      (fun s hs ↦ ht₂ s (List.mem_cons_of_mem _ hs))
      (Nat.succ.inj hlen) h
    exact ⟨congrArg _ ih.1, ih.2⟩

private theorem boolRuns_cast_congr {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (b₁ : Fin m₁ → Bool) (b₂ : Fin m₂ → Bool)
    (hb : ∀ i : Fin m₁, b₁ i = b₂ (i.cast hm)) :
    boolRuns b₁ = boolRuns b₂ := by
  subst hm
  congr 1
  ext i
  exact hb i

private theorem boolRuns_list_congr {L₁ L₂ : List Bool} (h : L₁ = L₂) :
    boolRuns (fun i : Fin L₁.length ↦ L₁[i.1]'i.2) =
      boolRuns (fun i : Fin L₂.length ↦ L₂[i.1]'i.2) := by
  subst h
  rfl

private theorem boolRuns_ofFn_eq_list {m : ℕ} {b : Fin m → Bool} {L : List Bool}
    (h : List.ofFn b = L) :
    boolRuns b = boolRuns (fun i : Fin L.length ↦ L[i.1]'i.2) := by
  subst h
  refine boolRuns_cast_congr (List.length_ofFn (f := b)).symm b
    (fun i : Fin (List.ofFn b).length ↦ (List.ofFn b)[i.1]'i.2) fun i ↦ ?_
  simp

private theorem boolRuns_ofFn_prepend :
    ∀ (k : ℕ) {n : ℕ} (b : Fin n → Bool),
      let bs : List Bool := List.replicate k false ++ true :: List.ofFn b
      boolRuns (fun i : Fin bs.length ↦ bs[i.1]'i.2) =
        (k + 1) :: boolRuns (fun i : Fin (List.ofFn b).length ↦ (List.ofFn b)[i.1]'i.2)
  | 0, n, b => by
    intro bs
    let bs' : List Bool := true :: List.ofFn b
    have hbs_eq : bs = bs' := by simp [bs, bs']
    have htail :
        (fun i : Fin (List.ofFn b).length ↦
          (fun j : Fin bs'.length ↦ bs'[j.1]'j.2) i.succ) =
        (fun i : Fin (List.ofFn b).length ↦ (List.ofFn b)[i.1]'i.2) := rfl
    rw [boolRuns_list_congr hbs_eq]
    rcases boolRuns_succ_cases (fun i : Fin bs'.length ↦ bs'[i.1]'i.2) with
      ⟨_, hres⟩ | ⟨hb0, _⟩
    · rw [hres, htail]
    · simp [bs'] at hb0
  | k + 1, n, b => by
    intro bs
    let prev : List Bool := List.replicate k false ++ true :: List.ofFn b
    let bs' : List Bool := false :: prev
    have ih := boolRuns_ofFn_prepend k b
    have hbs_eq : bs = bs' := by simp [bs, bs', prev, List.replicate_succ]
    have htail :
        (fun i : Fin prev.length ↦
          (fun j : Fin bs'.length ↦ bs'[j.1]'j.2) i.succ) =
        (fun i : Fin prev.length ↦ prev[i.1]'i.2) := rfl
    rw [boolRuns_list_congr hbs_eq]
    rcases boolRuns_succ_cases (fun i : Fin bs'.length ↦ bs'[i.1]'i.2) with
      ⟨hb0, _⟩ | ⟨_, l, ls, ht', hres⟩
    · simp [bs'] at hb0
    · rw [htail, ih] at ht'
      injection ht' with hl hls
      rw [hres, ← hl, ← hls]

private theorem boolRuns_ofFn_appendRunsList :
    ∀ (ts : List ℕ), (∀ t ∈ ts, 1 ≤ t) → ∀ {rem : ℕ} (b_rem : Fin rem → Bool),
      let bs : List Bool := appendRunsList ts (List.ofFn b_rem)
      boolRuns (fun i : Fin bs.length ↦ bs[i.1]'i.2) = ts ++ boolRuns b_rem
  | [], _, rem, b_rem => by
    intro bs
    have hofn : List.ofFn b_rem = bs := by simp [bs, appendRunsList]
    exact (boolRuns_ofFn_eq_list hofn).symm
  | t :: ts', ht, rem, b_rem => by
    intro bs
    have ht1 : 1 ≤ t := ht t List.mem_cons_self
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht1).symm⟩
    let bs_tail : List Bool := appendRunsList ts' (List.ofFn b_rem)
    let b_tail : Fin bs_tail.length → Bool := fun i ↦ bs_tail[i.1]'i.2
    have ih := boolRuns_ofFn_appendRunsList ts' (fun s hs ↦ ht s (List.mem_cons_of_mem _ hs)) b_rem
    have hofn_tail : List.ofFn b_tail = bs_tail :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp [b_tail]
    have hbs_eq : bs = List.replicate k false ++ true :: List.ofFn b_tail := by
      rw [hofn_tail]
      simp [bs, bs_tail, appendRunsList, singleRunBools]
    have hprep := boolRuns_ofFn_prepend k b_tail
    rw [boolRuns_list_congr hbs_eq, hprep,
      ← boolRuns_ofFn_eq_list (rfl : List.ofFn b_tail = List.ofFn b_tail), ih]
    rfl

/-- Prefix renewal lower bound on finite `Bernoulli(q_0)` coin flips: for any `M m : ℕ`,
`∑_{t : Fin M → Fin (m + 1), 1 ≤ t_r, ∑ t_r ≤ m} (∏ (1 - q_0)^{t_r - 1} q_0)
    ∑ speckleSegmentMSE (t_r)
  ≤ ∑_{b : Fin m → Bool} weightBool q_0 b ∑ len ∈ boolRuns b, speckleSegmentMSE len`. -/
theorem bernoulli_segMSE_sum_ge (q₀ : unitInterval) (M m : ℕ) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin M → Fin (m + 1) ↦
        (∀ r, 1 ≤ (t r : ℕ)) ∧ ∑ r, (t r : ℕ) ≤ m),
        (∏ r : Fin M, (1 - (q₀ : ℝ)) ^ ((t r : ℕ) - 1) * (q₀ : ℝ)) *
          ∑ r : Fin M, speckleSegmentMSE (t r : ℕ) ≤
      ∑ b : Fin m → Bool, weightBool q₀ b *
        ((boolRuns b).map speckleSegmentMSE).sum := by
  have h1q : 0 ≤ 1 - (q₀ : ℝ) := sub_nonneg.mpr q₀.2.2
  let S : Finset (Fin M → Fin (m + 1)) :=
    Finset.univ.filter (fun t : Fin M → Fin (m + 1) ↦
      (∀ r, 1 ≤ (t r : ℕ)) ∧ ∑ r, (t r : ℕ) ≤ m)
  let Φ : (t : Fin M → Fin (m + 1)) → (Fin (m - ∑ r, (t r : ℕ)) → Bool) → Fin m → Bool :=
    fun t b_rem i ↦
      let bs := appendRunsList (List.ofFn fun r ↦ (t r : ℕ)) (List.ofFn b_rem)
      if hi : i.1 < bs.length then bs[i.1]'hi else false
  have hlen_Φ : ∀ t ∈ S, ∀ b_rem : Fin (m - ∑ r, (t r : ℕ)) → Bool,
      (appendRunsList (List.ofFn fun r ↦ (t r : ℕ)) (List.ofFn b_rem)).length = m := by
    intro t ht b_rem
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [appendRunsList_length]
    · simp [List.sum_ofFn, Nat.add_sub_cancel' ht.2]
    · intro s hs
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hs
      exact ht.1 r
  have hΦ_inj : Set.InjOn (fun p : Σ t : Fin M → Fin (m + 1), Fin (m - ∑ r, (t r : ℕ)) → Bool ↦
      Φ p.1 p.2) (S.sigma fun t ↦ (Finset.univ : Finset (Fin (m - ∑ r, (t r : ℕ)) → Bool))) := by
    rintro ⟨t₁, b₁⟩ hp1 ⟨t₂, b₂⟩ hp2 heq
    rw [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hp1 hp2
    have h1 := hp1.1
    have h2 := hp2.1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hl1 := hlen_Φ t₁ hp1.1 b₁
    have hl2 := hlen_Φ t₂ hp2.1 b₂
    have hbs_eq :
        appendRunsList (List.ofFn fun r ↦ (t₁ r : ℕ)) (List.ofFn b₁) =
        appendRunsList (List.ofFn fun r ↦ (t₂ r : ℕ)) (List.ofFn b₂) := by
      refine List.ext_getElem (hl1.trans hl2.symm) fun i hi1 hi2 ↦ ?_
      have hi_fun := congrFun heq ⟨i, hl1 ▸ hi1⟩
      simpa [Φ, hi1, hi2] using hi_fun
    have hinj := appendRunsList_injective
      (fun s hs ↦ by obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hs; exact h1.1 r)
      (fun s hs ↦ by obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hs; exact h2.1 r)
      (by simp) hbs_eq
    have ht_eq : t₁ = t₂ := by
      have hfn := List.ofFn_injective hinj.1
      funext r
      exact Fin.ext (congrFun hfn r)
    subst ht_eq
    have hb_eq : b₁ = b₂ := List.ofFn_injective hinj.2
    subst hb_eq
    rfl
  have hterm_le : ∀ t ∈ S,
      (∏ r : Fin M, (1 - (q₀ : ℝ)) ^ ((t r : ℕ) - 1) * (q₀ : ℝ)) *
        ∑ r : Fin M, speckleSegmentMSE (t r : ℕ) ≤
      ∑ b_rem : Fin (m - ∑ r, (t r : ℕ)) → Bool,
        weightBool q₀ (Φ t b_rem) * ((boolRuns (Φ t b_rem)).map speckleSegmentMSE).sum := by
    intro t ht
    have ht' := ht
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    obtain ⟨ht_pos, _⟩ := ht'
    have hpt : ∀ b_rem : Fin (m - ∑ r, (t r : ℕ)) → Bool,
        (∏ r : Fin M, (1 - (q₀ : ℝ)) ^ ((t r : ℕ) - 1) * (q₀ : ℝ)) * weightBool q₀ b_rem *
          (∑ r : Fin M, speckleSegmentMSE (t r : ℕ)) ≤
        weightBool q₀ (Φ t b_rem) * ((boolRuns (Φ t b_rem)).map speckleSegmentMSE).sum := by
      intro b_rem
      let bs := appendRunsList (List.ofFn fun r ↦ (t r : ℕ)) (List.ofFn b_rem)
      have hbs_len : bs.length = m := hlen_Φ t ht b_rem
      have hofn_eq : List.ofFn (Φ t b_rem) = bs := by
        refine List.ext_getElem (by simp [hbs_len]) fun i hi1 hi2 ↦ by simp [Φ, bs, hi2]
      have hw_eq : weightBool q₀ (Φ t b_rem) =
          (∏ r : Fin M, (1 - (q₀ : ℝ)) ^ ((t r : ℕ) - 1) * (q₀ : ℝ)) * weightBool q₀ b_rem := by
        rw [← weightList_ofFn, hofn_eq, weightList_appendRunsList q₀
          (fun s hs ↦ by obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hs; exact ht_pos r) (List.ofFn b_rem),
          weightList_ofFn]
        congr 1
        simp [List.map_ofFn, List.prod_ofFn]
      have hbr_eq : boolRuns (Φ t b_rem) =
          (List.ofFn fun r ↦ (t r : ℕ)) ++ boolRuns b_rem := by
        rw [boolRuns_ofFn_eq_list hofn_eq]
        exact boolRuns_ofFn_appendRunsList (List.ofFn fun r ↦ (t r : ℕ))
          (fun s hs ↦ by obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hs; exact ht_pos r) b_rem
      rw [hw_eq, hbr_eq, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn]
      have hnonneg : 0 ≤ ((boolRuns b_rem).map speckleSegmentMSE).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨len, _, rfl⟩ := List.mem_map.mp hx
          exact speckleSegmentMSE_nonneg len
      have hmul_nonneg : 0 ≤ (∏ r : Fin M, (1 - (q₀ : ℝ)) ^ ((t r : ℕ) - 1) * (q₀ : ℝ)) *
          weightBool q₀ b_rem :=
        mul_nonneg (Finset.prod_nonneg fun r _ ↦ mul_nonneg (pow_nonneg h1q _) q₀.2.1)
          (weightBool_nonneg q₀ b_rem)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnonneg) hmul_nonneg
    let c := ∏ r : Fin M, (1 - (q₀ : ℝ)) ^ ((t r : ℕ) - 1) * (q₀ : ℝ)
    let S_mse := ∑ r : Fin M, speckleSegmentMSE (t r : ℕ)
    have hsum_c : c * S_mse =
        ∑ b_rem : Fin (m - ∑ r, (t r : ℕ)) → Bool, (c * weightBool q₀ b_rem * S_mse) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_weightBool_eq_one, mul_one]
    calc c * S_mse
        = ∑ b_rem : Fin (m - ∑ r, (t r : ℕ)) → Bool, (c * weightBool q₀ b_rem * S_mse) := hsum_c
      _ ≤ ∑ b_rem : Fin (m - ∑ r, (t r : ℕ)) → Bool,
            weightBool q₀ (Φ t b_rem) * ((boolRuns (Φ t b_rem)).map speckleSegmentMSE).sum :=
          Finset.sum_le_sum fun b_rem _ ↦ hpt b_rem
  let dom := S.sigma fun t ↦ (Finset.univ : Finset (Fin (m - ∑ r, (t r : ℕ)) → Bool))
  calc ∑ t ∈ S, (∏ r : Fin M, (1 - (q₀ : ℝ)) ^ ((t r : ℕ) - 1) * (q₀ : ℝ)) *
          ∑ r : Fin M, speckleSegmentMSE (t r : ℕ)
      ≤ ∑ t ∈ S, ∑ b_rem : Fin (m - ∑ r, (t r : ℕ)) → Bool,
          weightBool q₀ (Φ t b_rem) * ((boolRuns (Φ t b_rem)).map speckleSegmentMSE).sum :=
        Finset.sum_le_sum hterm_le
    _ = ∑ p ∈ dom, weightBool q₀ (Φ p.1 p.2) *
          ((boolRuns (Φ p.1 p.2)).map speckleSegmentMSE).sum :=
        Finset.sum_sigma' S (fun _ ↦ Finset.univ)
          (fun t b_rem ↦ weightBool q₀ (Φ t b_rem) *
            ((boolRuns (Φ t b_rem)).map speckleSegmentMSE).sum)
    _ = ∑ b ∈ dom.image (fun p : Σ t : Fin M → Fin (m + 1),
          Fin (m - ∑ r, (t r : ℕ)) → Bool ↦ Φ p.1 p.2),
          weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum :=
        (Finset.sum_image (f := fun b ↦ weightBool q₀ b *
          ((boolRuns b).map speckleSegmentMSE).sum) hΦ_inj).symm
    _ ≤ ∑ b : Fin m → Bool, weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun b _ _ ↦ mul_nonneg (weightBool_nonneg q₀ b)
            (List.sum_nonneg fun x hx ↦ by
              obtain ⟨len, _, rfl⟩ := List.mem_map.mp hx
              exact speckleSegmentMSE_nonneg len))

/-! ### Truncated geometric segment-MSE sum lower bound -/

private theorem integrable_prod_exp_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {T : Fin N → Ω → ℕ}
    (hT : ProbabilityTheory.iIndepFun T P)
    {s : ℝ} (hint : ∀ i, Integrable (fun ω ↦ Real.exp (s * (T i ω : ℝ))) P) :
    Integrable (fun ω ↦ Real.exp (s * ∑ i : Fin N, (T i ω : ℝ))) P := by
  have hcongr : (fun ω ↦ Real.exp (s * ∑ i : Fin N, (T i ω : ℝ))) =
      fun ω ↦ ∏ i : Fin N, Real.exp (s * (T i ω : ℝ)) := by
    ext ω
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hcongr]
  have hcomp : ProbabilityTheory.iIndepFun
      (fun (i : Fin N) (ω : Ω) ↦ Real.exp (s * (T i ω : ℝ))) P :=
    hT.comp (fun _ (m : ℕ) ↦ Real.exp (s * (m : ℝ))) (fun _ ↦ Measurable.of_discrete)
  have hmeas : ∀ i, AEMeasurable (fun ω ↦ Real.exp (s * (T i ω : ℝ))) P :=
    fun i ↦ (hint i).1.aemeasurable
  suffices h : ∀ u : Finset (Fin N),
      Integrable (fun ω ↦ ∏ i ∈ u, Real.exp (s * (T i ω : ℝ))) P from h Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    have hcongr2 : (fun ω ↦ ∏ j ∈ insert i u, Real.exp (s * (T j ω : ℝ))) =
        (∏ j ∈ u, fun ω ↦ Real.exp (s * (T j ω : ℝ))) *
          (fun ω ↦ Real.exp (s * (T i ω : ℝ))) := by
      ext ω
      rw [Finset.prod_insert hi, Pi.mul_apply, Finset.prod_apply, mul_comm]
    rw [hcongr2]
    have ih' : Integrable (∏ j ∈ u, fun ω ↦ Real.exp (s * (T j ω : ℝ))) P := by
      convert ih using 1
      ext ω
      simp
    exact (hcomp.indepFun_finsetProd_of_notMem₀ hmeas hi).integrable_mul ih' (hint i)

private theorem integral_prod_exp_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {T : Fin N → Ω → ℕ}
    (hT : ProbabilityTheory.iIndepFun T P)
    {s : ℝ} (hint : ∀ i, Integrable (fun ω ↦ Real.exp (s * (T i ω : ℝ))) P) :
    (∫ ω, Real.exp (s * ∑ i : Fin N, (T i ω : ℝ)) ∂P) =
      ∏ i : Fin N, ∫ ω, Real.exp (s * (T i ω : ℝ)) ∂P := by
  have hcongr : (fun ω ↦ Real.exp (s * ∑ i : Fin N, (T i ω : ℝ))) =
      fun ω ↦ ∏ i : Fin N, Real.exp (s * (T i ω : ℝ)) := by
    ext ω
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hcongr]
  have hcomp : ProbabilityTheory.iIndepFun
      (fun (i : Fin N) (ω : Ω) ↦ Real.exp (s * (T i ω : ℝ))) P :=
    hT.comp (fun _ (m : ℕ) ↦ Real.exp (s * (m : ℝ))) (fun _ ↦ Measurable.of_discrete)
  exact hcomp.integral_fun_prod_eq_prod_integral fun i ↦ (hint i).aestronglyMeasurable

/-- Truncated expectation lower bound for `M` i.i.d. `Geometric(q_0)` segment lengths summing
to `≤ n - 1`: when `1 ≤ M < n q_0` and `t_2 = n / M - 1 / q_0`, the finite-horizon sum
`∑_{t : Fin M → Fin n, 1 ≤ t_r, ∑ t_r ≤ n - 1} (∏ (1 - q_0)^{t_r - 1} q_0) ∑ speckleSegmentMSE t_r`
is bounded below by `M E[speckleSegmentMSE T]` minus the Chernoff tail penalty. -/
theorem truncated_geom_segMSE_sum_ge {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    {M n : ℕ} (hM_pos : 1 ≤ M) (hn : 1 ≤ n) (hM_lt : (M : ℝ) < (n : ℝ) * (q₀ : ℝ)) :
    let t₂ : ℝ := (n : ℝ) / (M : ℝ) - 1 / (q₀ : ℝ)
    let μ_seg : ℝ := ∑' m : ℕ,
      if 1 ≤ m then speckleSegmentMSE m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0
    (M : ℝ) * μ_seg - 2 * ((n : ℝ) + (1 + (q₀ : ℝ) * t₂) / ((q₀ : ℝ) ^ 2 * t₂)) *
        Real.exp (-(M : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂)))) ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin M → Fin n ↦
          (∀ r, 1 ≤ (t r : ℕ)) ∧ ∑ r, (t r : ℕ) ≤ n - 1),
        (∏ r : Fin M, (1 - (q₀ : ℝ)) ^ ((t r : ℕ) - 1) * (q₀ : ℝ)) *
          ∑ r : Fin M, speckleSegmentMSE (t r : ℕ) := by
  intro t₂ μ_seg
  have h1q : 0 ≤ 1 - (q₀ : ℝ) := sub_nonneg.mpr q₀.2.2
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have ht₂_pos : 0 < t₂ := by
    dsimp only [t₂]
    rw [sub_pos, div_lt_div_iff₀ hq₀ hM_real_pos, one_mul]
    exact hM_lt
  let Ω := Fin M → ℕ
  let P : Measure Ω := Measure.pi fun _ : Fin M ↦ shiftedGeometricMeasure q₀
  let T : Fin M → Ω → ℕ := fun r ω ↦ ω r
  have hT_indep : ProbabilityTheory.iIndepFun T P := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hT_law : ∀ r, HasLaw (T r) (shiftedGeometricMeasure q₀) P := fun r ↦
    (measurePreserving_eval (fun _ : Fin M ↦ shiftedGeometricMeasure q₀) r).hasLaw
  have hq_ne : q₀ ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hq₀)
  have hint_posGeom :
      Integrable (fun m : ℕ ↦ speckleSegmentMSE m) (shiftedGeometricMeasure q₀) := by
    let s₀ : ℝ := (q₀ : ℝ) / 2
    have hs₀_pos : 0 < s₀ := by positivity
    have hs₀_pole : (1 - (q₀ : ℝ)) * Real.exp s₀ < 1 := by
      rcases eq_or_lt_of_le (unitInterval.le_one q₀) with hq1 | hq1
      · simp [hq1]
      · have h1mq : 0 < 1 - (q₀ : ℝ) := sub_pos.mpr hq1
        have h1s : 1 - s₀ ≤ Real.exp (-s₀) := by linarith [Real.add_one_le_exp (-s₀)]
        have hexp_lt : Real.exp s₀ < 1 / (1 - (q₀ : ℝ)) := by
          rw [lt_div_iff₀ h1mq, mul_comm, ← lt_div_iff₀ (Real.exp_pos s₀)]
          calc 1 - (q₀ : ℝ) < 1 - s₀ := by dsimp only [s₀]; linarith
            _ ≤ Real.exp (-s₀) := h1s
            _ = 1 / Real.exp s₀ := by rw [Real.exp_neg, one_div]
        rwa [← lt_div_iff₀' h1mq]
    have hexp_int := integrable_exp_mul_shiftedGeometricMeasure hq₀ hs₀_pole
    refine (hexp_int.const_mul (2 / s₀)).mono
      (Measurable.of_discrete).aestronglyMeasurable (ae_of_all _ fun m ↦ ?_)
    rw [Real.norm_of_nonneg (speckleSegmentMSE_nonneg m), Real.norm_of_nonneg (by positivity)]
    have hm_exp : (m : ℝ) ≤ (1 / s₀) * Real.exp (s₀ * (m : ℝ)) := by
      have h1 := Real.add_one_le_exp (s₀ * (m : ℝ))
      rw [← mul_le_mul_iff_of_pos_left hs₀_pos]
      calc s₀ * (m : ℝ)
          ≤ Real.exp (s₀ * (m : ℝ)) := by linarith
        _ = s₀ * ((1 / s₀) * Real.exp (s₀ * (m : ℝ))) := by field_simp [hs₀_pos.ne']
    have h2m := speckleSegmentMSE_le_two_mul m
    calc speckleSegmentMSE m ≤ 2 * (m : ℝ) := h2m
      _ ≤ 2 * ((1 / s₀) * Real.exp (s₀ * (m : ℝ))) := mul_le_mul_of_nonneg_left hm_exp (by norm_num)
      _ = (2 / s₀) * Real.exp (s₀ * (m : ℝ)) := by ring
  have hint_r : ∀ r : Fin M, Integrable (fun ω : Ω ↦ speckleSegmentMSE (ω r)) P := fun r ↦
    (hT_law r).integrable_comp hint_posGeom
  let f_sum : Ω → ℝ := fun ω ↦ ∑ r : Fin M, speckleSegmentMSE (ω r)
  have hE_each : ∀ r : Fin M, ∫ ω : Ω, speckleSegmentMSE (ω r) ∂P = μ_seg := by
    intro r
    have hmap : ∫ ω : Ω, speckleSegmentMSE (ω r) ∂P =
        ∫ m : ℕ, speckleSegmentMSE m ∂shiftedGeometricMeasure q₀ := by
      rw [← (hT_law r).map_eq,
        integral_map (hT_law r).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    rw [hmap, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun m ↦ speckleSegmentMSE_nonneg m)
      (Measurable.of_discrete).aestronglyMeasurable,
      lintegral_countable' fun m ↦ ENNReal.ofReal (speckleSegmentMSE m)]
    have hfin : ∀ m : ℕ, ENNReal.ofReal (speckleSegmentMSE m) *
        shiftedGeometricMeasure q₀ {m} ≠ ⊤ := fun m ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [ENNReal.tsum_toReal_eq hfin]
    refine tsum_congr fun m ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (speckleSegmentMSE_nonneg m),
      ← Measure.real_def]
    by_cases hm : 1 ≤ m
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
      simp only [hm, ↓reduceIte, Measure.real_def, shiftedGeometricMeasure_singleton hq_ne k,
        Nat.add_sub_cancel,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 - (q₀ : ℝ)) ^ k * (q₀ : ℝ))]
    · obtain rfl : m = 0 := by omega
      simp [speckleSegmentMSE_zero]
  have hsum_int_val : ∀ u : Finset (Fin M),
      Integrable (fun ω : Ω ↦ ∑ r ∈ u, speckleSegmentMSE (ω r)) P ∧
        (∫ ω : Ω, (∑ r ∈ u, speckleSegmentMSE (ω r)) ∂P) = (u.card : ℝ) * μ_seg := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | insert r u hr ih =>
      have hcongr : (fun ω : Ω ↦ ∑ s ∈ insert r u, speckleSegmentMSE (ω s)) =
          (fun ω : Ω ↦ speckleSegmentMSE (ω r) + ∑ s ∈ u, speckleSegmentMSE (ω s)) := by
        ext ω
        exact Finset.sum_insert hr
      rw [hcongr]
      refine ⟨(hint_r r).add ih.1, ?_⟩
      rw [integral_add (hint_r r) ih.1, hE_each r, ih.2, Finset.card_insert_of_notMem hr]
      push_cast
      ring
  have hint_sum : Integrable f_sum P := (hsum_int_val Finset.univ).1
  have hE_sum : ∫ ω : Ω, f_sum ω ∂P = (M : ℝ) * μ_seg := by
    simpa using (hsum_int_val Finset.univ).2
  let A : Set Ω := {ω : Ω | ∑ r : Fin M, ω r ≤ n - 1}
  have hA_meas : MeasurableSet A := MeasurableSet.of_discrete
  let G : Finset (Fin M → Fin n) :=
    Finset.univ.filter fun t : Fin M → Fin n ↦ (∀ r, 1 ≤ (t r : ℕ)) ∧ ∑ r, (t r : ℕ) ≤ n - 1
  let toΩ : (Fin M → Fin n) ↪ Ω :=
    ⟨fun t r ↦ (t r : ℕ), fun t₁ t₂ h ↦ funext fun r ↦ Fin.ext (congrFun h r)⟩
  let GΩ : Finset Ω := G.map toΩ
  have hae_pos : ∀ᵐ ω ∂P, ∀ r : Fin M, 1 ≤ ω r := by
    rw [ae_all_iff]
    intro r
    have hnull : P {ω : Ω | ¬ 1 ≤ ω r} = 0 := by
      change P ((T r) ⁻¹' {m : ℕ | ¬ 1 ≤ m}) = 0
      rw [← Measure.map_apply_of_aemeasurable (hT_law r).aemeasurable MeasurableSet.of_discrete,
        (hT_law r).map_eq]
      exact ae_iff.mp (ae_pos_shiftedGeometricMeasure q₀)
    exact ae_iff.mpr (by simpa using hnull)
  have hP_single : ∀ t : Fin M → Fin n, (∀ r, 1 ≤ (t r : ℕ)) →
      P.real {toΩ t} = ∏ r : Fin M, (1 - (q₀ : ℝ)) ^ ((t r : ℕ) - 1) * (q₀ : ℝ) := by
    intro t ht
    have huniv : ({toΩ t} : Set Ω) = Set.univ.pi (fun r : Fin M ↦ ({(t r : ℕ)} : Set ℕ)) := by
      ext ω
      exact ⟨fun h r _ ↦ congrFun h r, fun h ↦ funext fun r ↦ h r (Set.mem_univ r)⟩
    rw [Measure.real_def, huniv, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k, (t r : ℕ) = k + 1 := ⟨(t r : ℕ) - 1, (Nat.sub_add_cancel (ht r)).symm⟩
    rw [hk, shiftedGeometricMeasure_singleton hq_ne k, Nat.add_sub_cancel,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 - (q₀ : ℝ)) ^ k * (q₀ : ℝ))]
  have hE_ind_A : ∫ ω : Ω, A.indicator f_sum ω ∂P =
      ∑ t ∈ G, (∏ r : Fin M, (1 - (q₀ : ℝ)) ^ ((t r : ℕ) - 1) * (q₀ : ℝ)) *
        ∑ r : Fin M, speckleSegmentMSE (t r : ℕ) := by
    have hae_eq : A.indicator f_sum =ᵐ[P] (GΩ : Set Ω).indicator f_sum := by
      filter_upwards [hae_pos] with ω hω
      by_cases hAω : ω ∈ A
      · have hsum_le : ∑ r : Fin M, ω r ≤ n - 1 := hAω
        let t : Fin M → Fin n := fun r ↦ ⟨ω r, by
          have h1 : ω r ≤ ∑ s : Fin M, ω s :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
          omega⟩
        have htG : t ∈ G := by simp [G, t, hω, hsum_le]
        have hmem : ω ∈ GΩ := Finset.mem_map.mpr ⟨t, htG, by ext r; rfl⟩
        rw [Set.indicator_of_mem hAω, Set.indicator_of_mem hmem]
      · have hnot : ω ∉ GΩ := by
          intro hmem
          obtain ⟨t, htG, rfl⟩ := Finset.mem_map.mp hmem
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at htG
          exact hAω htG.2
        rw [Set.indicator_of_notMem hAω, Set.indicator_of_notMem hnot]
    have hG_union : (GΩ : Set Ω) = ⋃ ω ∈ GΩ, ({ω} : Set Ω) := by
      ext ω
      simp
    have hint_fin : ∀ ω ∈ GΩ, IntegrableOn f_sum ({ω} : Set Ω) P := fun _ _ ↦
      hint_sum.integrableOn
    rw [integral_congr_ae hae_eq, integral_indicator MeasurableSet.of_discrete, hG_union,
      integral_biUnion_finset GΩ (fun ω _ ↦ measurableSet_singleton ω)
        (fun ω₁ _ ω₂ _ hne ↦ Set.disjoint_singleton.mpr hne) hint_fin]
    simp_rw [integral_singleton, smul_eq_mul]
    simp only [GΩ, Finset.sum_map]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [hP_single t ht.1]
    rfl
  have hsplit : ∫ ω : Ω, f_sum ω ∂P = ∫ ω : Ω, A.indicator f_sum ω ∂P +
      ∫ ω : Ω, Aᶜ.indicator f_sum ω ∂P := by
    have had := integral_add (hint_sum.indicator hA_meas) (hint_sum.indicator hA_meas.compl)
    rw [← had]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    exact (congrFun (Set.indicator_self_add_compl A f_sum) ω).symm
  have htail_le : ∫ ω : Ω, Aᶜ.indicator f_sum ω ∂P ≤
      2 * ((n : ℝ) + (1 + (q₀ : ℝ) * t₂) / ((q₀ : ℝ) ^ 2 * t₂)) *
        Real.exp (-(M : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂)))) := by
    rcases eq_or_lt_of_le (unitInterval.le_one q₀) with hq1 | hq1
    · have hM_lt_n : M < n := by
        have hlt : (M : ℝ) < (n : ℝ) * (1 : ℝ) := hq1 ▸ hM_lt
        exact_mod_cast (by linarith : (M : ℝ) < (n : ℝ))
      have hae1 : ∀ᵐ ω ∂P, ∀ r : Fin M, ω r = 1 := by
        rw [ae_all_iff]
        intro r
        have hnull : P {ω : Ω | ω r ≠ 1} = 0 := by
          change P ((T r) ⁻¹' {m : ℕ | m ≠ 1}) = 0
          rw [← Measure.map_apply_of_aemeasurable (hT_law r).aemeasurable
            MeasurableSet.of_discrete, (hT_law r).map_eq,
            ← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete]
          refine tsum_eq_zero_iff.mpr fun m ↦ ?_
          by_cases hm : m ≠ 1
          · rw [Set.indicator_of_mem hm]
            rcases m with _ | _ | m'
            · simp
            · exact False.elim (hm rfl)
            · rw [show m' + 2 = (m' + 1) + 1 by ring,
                shiftedGeometricMeasure_singleton hq_ne (m' + 1)]
              simp [hq1]
          · simp [hm]
        exact ae_iff.mpr (by simpa using hnull)
      have hzero : ∫ ω : Ω, Aᶜ.indicator f_sum ω ∂P = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae1] with ω hω
        have hmemA : ω ∈ A := by
          simp only [A, Set.mem_ofPred_eq, hω, Finset.sum_const, Finset.card_fin, smul_eq_mul,
            mul_one]
          omega
        simp [Set.indicator_of_notMem, hmemA]
      rw [hzero]
      exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (Real.exp_pos _).le
    · let u : ℝ := (q₀ : ℝ) * t₂
      have hu : 0 < u := mul_pos hq₀ ht₂_pos
      let s : ℝ := (q₀ : ℝ) * u / (1 + u)
      have hs_pos : 0 < s := by positivity
      have hs_lt : s < (q₀ : ℝ) := by
        dsimp only [s]
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      have hexp_neg : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
      have hden_pos : 0 < Real.exp (-s) - (1 - (q₀ : ℝ)) := by linarith
      have hpole : (1 - (q₀ : ℝ)) * Real.exp s < 1 := by
        calc (1 - (q₀ : ℝ)) * Real.exp s
            < Real.exp (-s) * Real.exp s := mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos s)
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hint_law :
          Integrable (fun m : ℕ ↦ Real.exp (s * (m : ℝ))) (shiftedGeometricMeasure q₀) :=
        integrable_exp_mul_shiftedGeometricMeasure hq₀ hpole
      have hint_e : ∀ r : Fin M, Integrable (fun ω : Ω ↦ Real.exp (s * (ω r : ℝ))) P := fun r ↦
        (hT_law r).integrable_comp hint_law
      have hmgf_le : ∀ r : Fin M, (∫ ω : Ω, Real.exp (s * (ω r : ℝ)) ∂P) ≤ 1 + u := by
        intro r
        have hint_eq : (∫ ω : Ω, Real.exp (s * (ω r : ℝ)) ∂P) =
            ∫ m : ℕ, Real.exp (s * (m : ℝ)) ∂shiftedGeometricMeasure q₀ := by
          rw [← (hT_law r).map_eq,
            integral_map (hT_law r).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
        rw [hint_eq, ← mgf, mgf_shiftedGeometricMeasure hq₀ hpole]
        have hsub_pos : 0 < (q₀ : ℝ) - s := sub_pos.mpr hs_lt
        calc (q₀ : ℝ) / (Real.exp (-s) - (1 - (q₀ : ℝ)))
            ≤ (q₀ : ℝ) / ((q₀ : ℝ) - s) :=
              div_le_div_of_nonneg_left hq₀.le hsub_pos (by linarith)
          _ = 1 + u := by
              dsimp only [s, u]
              field_simp [hq₀.ne', (by linarith : 1 + (q₀ : ℝ) * t₂ ≠ 0)]
              ring
      have hint_prod : Integrable (fun ω : Ω ↦ Real.exp (s * ∑ r : Fin M, (ω r : ℝ))) P :=
        integrable_prod_exp_iIndepFun hT_indep hint_e
      have hs_inv : 1 / s = (1 + (q₀ : ℝ) * t₂) / ((q₀ : ℝ) ^ 2 * t₂) := by
        dsimp only [s, u]
        field_simp [hq₀.ne', ht₂_pos.ne']
      let K : ℝ := 2 * ((n : ℝ) + 1 / s) * Real.exp (-s * (n : ℝ))
      have hpt : ∀ ω : Ω, Aᶜ.indicator f_sum ω ≤
          K * Real.exp (s * ∑ r : Fin M, (ω r : ℝ)) := by
        intro ω
        by_cases hAc : ω ∈ Aᶜ
        · rw [Set.indicator_of_mem hAc]
          simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hAc
          have hn_le_S : (n : ℝ) ≤ ∑ r : Fin M, (ω r : ℝ) := by
            have hnat : n ≤ ∑ r : Fin M, ω r := by omega
            exact_mod_cast hnat
          set S_real : ℝ := ∑ r : Fin M, (ω r : ℝ)
          have hf_le : f_sum ω ≤ 2 * S_real := by
            dsimp only [f_sum, S_real]
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun r _ ↦ speckleSegmentMSE_le_two_mul (ω r)
          have h1exp : 1 ≤ Real.exp (s * (S_real - (n : ℝ))) :=
            Real.one_le_exp (mul_nonneg hs_pos.le (sub_nonneg.mpr hn_le_S))
          have hlinexp : s * (S_real - (n : ℝ)) ≤ Real.exp (s * (S_real - (n : ℝ))) :=
            by linarith [Real.add_one_le_exp (s * (S_real - (n : ℝ)))]
          have hdiff_le : S_real - (n : ℝ) ≤ (1 / s) * Real.exp (s * (S_real - (n : ℝ))) := by
            rw [← mul_le_mul_iff_of_pos_left hs_pos]
            calc s * (S_real - (n : ℝ))
                ≤ Real.exp (s * (S_real - (n : ℝ))) := hlinexp
              _ = s * ((1 / s) * Real.exp (s * (S_real - (n : ℝ)))) := by
                  field_simp [hs_pos.ne']
          have hS_le : S_real ≤ ((n : ℝ) + 1 / s) * Real.exp (s * (S_real - (n : ℝ))) := by
            calc S_real = (n : ℝ) * 1 + (S_real - (n : ℝ)) := by ring
              _ ≤ (n : ℝ) * Real.exp (s * (S_real - (n : ℝ))) +
                    (1 / s) * Real.exp (s * (S_real - (n : ℝ))) := by
                  gcongr
              _ = ((n : ℝ) + 1 / s) * Real.exp (s * (S_real - (n : ℝ))) := by ring
          have hexp_split : Real.exp (s * (S_real - (n : ℝ))) =
              Real.exp (-s * (n : ℝ)) * Real.exp (s * S_real) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc f_sum ω ≤ 2 * S_real := hf_le
            _ ≤ 2 * (((n : ℝ) + 1 / s) * Real.exp (s * (S_real - (n : ℝ)))) := by linarith
            _ = K * Real.exp (s * S_real) := by
                dsimp only [K]
                rw [hexp_split]
                ring
        · rw [Set.indicator_of_notMem hAc]
          exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
            (Real.exp_pos _).le) (Real.exp_pos _).le
      have hint_ind : Integrable (Aᶜ.indicator f_sum) P :=
        hint_sum.indicator hA_meas.compl
      have hint_rhs : Integrable (fun ω : Ω ↦ K * Real.exp (s * ∑ r : Fin M, (ω r : ℝ))) P :=
        hint_prod.const_mul K
      have hE_ind_le : ∫ ω : Ω, Aᶜ.indicator f_sum ω ∂P ≤
          K * ∫ ω : Ω, Real.exp (s * ∑ r : Fin M, (ω r : ℝ)) ∂P := by
        rw [← integral_const_mul]
        exact integral_mono hint_ind hint_rhs hpt
      have hE_prod_eq : (∫ ω : Ω, Real.exp (s * ∑ r : Fin M, (ω r : ℝ)) ∂P) =
          ∏ r : Fin M, ∫ ω : Ω, Real.exp (s * (ω r : ℝ)) ∂P :=
        integral_prod_exp_iIndepFun hT_indep hint_e
      have hprod_le : (∏ r : Fin M, ∫ ω : Ω, Real.exp (s * (ω r : ℝ)) ∂P) ≤ (1 + u) ^ M := by
        have hle' : (∏ r : Fin M, ∫ ω : Ω, Real.exp (s * (ω r : ℝ)) ∂P) ≤ ∏ _r : Fin M, (1 + u) :=
          Finset.prod_le_prod₀ (fun r _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            (fun r _ ↦ hmgf_le r)
        simpa using hle'
      have hexp_eq : Real.exp (-s * (n : ℝ)) * (1 + u) ^ M =
          Real.exp (-(M : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂)))) := by
        have h1u : 0 < 1 + u := by linarith
        have hlog_inv : Real.log (1 / (1 + (q₀ : ℝ) * t₂)) = -Real.log (1 + u) := by
          rw [show (q₀ : ℝ) * t₂ = u by rfl, Real.log_div one_ne_zero h1u.ne', Real.log_one,
            zero_sub]
        rw [hlog_inv]
        nth_rw 1 [← Real.exp_log h1u]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        dsimp only [s, u, t₂]
        field_simp [hq₀.ne', hM_real_pos.ne', ht₂_pos.ne']
        ring
      have hK_nonneg : 0 ≤ K := by dsimp only [K]; positivity
      calc ∫ ω : Ω, Aᶜ.indicator f_sum ω ∂P
          ≤ K * ∫ ω : Ω, Real.exp (s * ∑ r : Fin M, (ω r : ℝ)) ∂P := hE_ind_le
        _ = K * ∏ r : Fin M, ∫ ω : Ω, Real.exp (s * (ω r : ℝ)) ∂P := by rw [hE_prod_eq]
        _ ≤ K * (1 + u) ^ M := mul_le_mul_of_nonneg_left hprod_le hK_nonneg
        _ = 2 * ((n : ℝ) + (1 + (q₀ : ℝ) * t₂) / ((q₀ : ℝ) ^ 2 * t₂)) *
              (Real.exp (-s * (n : ℝ)) * (1 + u) ^ M) := by
            dsimp only [K]
            rw [hs_inv]
            ring
        _ = _ := by rw [hexp_eq]
  change _ ≤ ∑ t ∈ G, _
  linarith

end Papers.arxiv_2501_11860

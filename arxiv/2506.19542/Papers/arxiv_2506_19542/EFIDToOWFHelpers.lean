module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19542.EFIDAmplify
public import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.UniversalHash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hash-Isolation and First-Success Helpers for Impagliazzo–Luby

This module provides the probability-theoretic core of the Impagliazzo–Luby (1989) reduction from
distributional one-way functions to weak one-way functions:
1. `bindIterate_firstSuccess_law`: exact survival and first-success sub-distribution formula for
   `bindIterate` over independent `Option`-valued trials.
2. `wordHash_level_subdist_bound`: two-universal hash-isolation `L¹` bound for a single hash
   output length `k ≤ m_h`.
3. `impagliazzo_luby_good_fiber_statDist_lt`: for any fiber `S ⊆ {0, 1}^n` on which the summed
   per-level failure probability satisfies `∑_{k ≤ m_h} ε_k ≤ 1 / 64`, the descending-level
   first-success sampler achieves statistical distance `< 1 / 8` from the uniform law on `S`.

## Main results

* `Papers.arxiv_2506_19542.bindIterate_firstSuccess_law`: exact sub-distribution of first
  success in `bindIterate`.
* `Papers.arxiv_2506_19542.wordHash_level_subdist_bound`: single-level `L¹` hash-isolation bound.
* `Papers.arxiv_2506_19542.impagliazzo_luby_good_fiber_statDist_lt`: per-fiber statistical
  distance `< 1 / 8` for the Impagliazzo–Luby sampler.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-- Real probability of `true` under `p.map D` written as an indicator `tsum`. -/
theorem pmf_map_bool_toReal_eq {α : Type*} (p : PMF α) (D : α → Bool) :
    ((p.map D) true).toReal = ∑' a : α, if D a then (p a).toReal else 0 := by
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun a => by
    split_ifs <;> [exact p.apply_ne_top a; exact ENNReal.zero_ne_top])]
  exact tsum_congr fun a => by cases D a <;> simp

/-! ### First-Success Sub-Distribution Identity for `bindIterate` -/

/-- Exact survival probability and first-success sub-distribution for `T` sequential independent
`Option`-valued trials implemented via `bindIterate`. -/
theorem bindIterate_firstSuccess_law {α : Type*} (trial : ℕ → PMF (Option α))
    (default : α) (T : ℕ) :
    let step (st : (ℕ × Bool) × α) : PMF ((ℕ × Bool) × α) :=
      (trial st.1.1).map fun o =>
        match o with
        | some a => if st.1.2 then ((st.1.1 + 1, true), st.2) else ((st.1.1 + 1, true), a)
        | none => ((st.1.1 + 1, st.1.2), st.2)
    let surv (s : ℕ) : ENNReal := ∏ i ∈ Finset.range s, trial i none
    ((bindIterate T step ((0, false), default)).map fun st => st.1.2) false = surv T ∧
    ∀ a : α,
      ((bindIterate T step ((0, false), default)).map fun st =>
        if st.1.2 then some st.2 else none) (some a) =
      ∑ s ∈ Finset.range T, surv s * trial s (some a) := by
  classical
  intro step surv
  have hfst : ∀ s st, st ∈ (bindIterate s step ((0, false), default)).support → st.1.1 = s := by
    intro s; induction s with
    | zero =>
      intro st hst; rw [bindIterate_zero, PMF.mem_support_pure_iff] at hst; rw [hst]
    | succ s ih =>
      intro st hst; rw [bindIterate_succ, PMF.mem_support_bind_iff] at hst
      obtain ⟨st0, hst0, h1⟩ := hst; dsimp only [step] at h1
      rw [PMF.mem_support_map_iff] at h1; obtain ⟨o, -, rfl⟩ := h1
      cases o with
      | none => simp [ih st0 hst0]
      | some a => split_ifs <;> simp [ih st0 hst0]
  induction T with
  | zero =>
    constructor
    · simp [surv, bindIterate_zero]
    · intro a; simp [bindIterate_zero]
  | succ T ih =>
    obtain ⟨hsurvT, hsomeT⟩ := ih
    constructor
    · rw [bindIterate_succ, PMF.map_bind]
      have hcongr :
          (bindIterate T step ((0, false), default)).bind
            (fun st => (step st).map fun st' => st'.1.2) =
          (bindIterate T step ((0, false), default)).bind fun st =>
            (trial T).map fun o => if st.1.2 then true else o.isSome := by
        refine pmf_bind_congr_support _ _ _ fun st hst => ?_
        have h1 := hfst T st hst
        dsimp only [step]; rw [h1, PMF.map_comp]
        congr 1; funext o; cases o <;> cases st.1.2 <;> simp
      rw [hcongr, PMF.bind_apply]
      have hinner (st : (ℕ × Bool) × α) :
          ((trial T).map fun o => if st.1.2 then true else o.isSome) false =
            (if false = st.1.2 then (1 : ENNReal) else 0) * trial T none := by
        rw [PMF.map_apply]
        cases st.1.2
        · simp only [↓reduceIte, Bool.false_eq_true, one_mul]
          rw [tsum_eq_single none]
          · simp
          · intro o ho; cases o with
            | none => exact False.elim (ho rfl)
            | some _ => simp
        · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, tsum_eq_zero_iff]
          intro o; simp
      simp_rw [hinner, ← mul_assoc, ENNReal.tsum_mul_right]
      have hsumF : (∑' st : (ℕ × Bool) × α,
          bindIterate T step ((0, false), default) st * if false = st.1.2 then 1 else 0) =
          ((bindIterate T step ((0, false), default)).map fun st => st.1.2) false := by
        rw [PMF.map_apply]; refine tsum_congr fun st => by cases st.1.2 <;> simp
      rw [hsumF, hsurvT]
      dsimp only [surv]; rw [Finset.prod_range_succ]
    · intro a
      rw [bindIterate_succ, PMF.map_bind]
      have hcongr :
          (bindIterate T step ((0, false), default)).bind
            (fun st => (step st).map fun st' => if st'.1.2 then some st'.2 else none) =
          (bindIterate T step ((0, false), default)).bind fun st =>
            (trial T).map fun o => if st.1.2 then some st.2 else o := by
        refine pmf_bind_congr_support _ _ _ fun st hst => ?_
        have h1 := hfst T st hst
        dsimp only [step]; rw [h1, PMF.map_comp]
        congr 1; funext o; cases o <;> cases st.1.2 <;> simp
      rw [hcongr, PMF.bind_apply]
      have hinner (st : (ℕ × Bool) × α) :
          ((trial T).map fun o => if st.1.2 then some st.2 else o) (some a) =
            (if some a = (if st.1.2 then some st.2 else none) then (1 : ENNReal) else 0) +
            (if false = st.1.2 then (1 : ENNReal) else 0) * trial T (some a) := by
        cases st.1.2
        · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, zero_add, one_mul]
          exact congrFun (congrArg DFunLike.coe (PMF.map_id (trial T))) (some a)
        · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, add_zero, PMF.map_apply]
          by_cases ha : a = st.2
          · subst ha; simp only [↓reduceIte]; exact (trial T).tsum_coe
          · simp only [Option.some.injEq, ha, ↓reduceIte, tsum_zero]
      simp_rw [hinner, mul_add, tsum_add, ← mul_assoc, ENNReal.tsum_mul_right]
      have h1 : (∑' st : (ℕ × Bool) × α,
          bindIterate T step ((0, false), default) st *
            if some a = (if st.1.2 then some st.2 else none) then 1 else 0) =
          ((bindIterate T step ((0, false), default)).map fun st =>
            if st.1.2 then some st.2 else none) (some a) := by
        rw [PMF.map_apply]
        refine tsum_congr fun st => by split_ifs <;> simp
      have h2 : (∑' st : (ℕ × Bool) × α,
          bindIterate T step ((0, false), default) st * if false = st.1.2 then 1 else 0) =
          ((bindIterate T step ((0, false), default)).map fun st => st.1.2) false := by
        rw [PMF.map_apply]; refine tsum_congr fun st => by cases st.1.2 <;> simp
      rw [h1, h2, hsomeT a, hsurvT, Finset.sum_range_succ]

/-! ### Single-Level Hash-Isolation Sub-Distribution Bound -/

/-- Two-universal hash-isolation `L¹` bound for a single output length `k ≤ m_h`. -/
theorem wordHash_level_subdist_bound {n m_h k : ℕ} (hk : k ≤ m_h)
    (S : Finset (BitString n)) (hS_ne : S.Nonempty)
    (alg : List Bool → List Bool → PMF (BitString n)) :
    let seedDist := BitString.uniformList (m_h * n)
    let hashOf (seed : List Bool) (x : BitString n) : List Bool :=
      BitString.LinearHash.wordHash k seed (List.ofFn x)
    let p_acc (x : BitString n) : ℝ :=
      ((seedDist.bind fun seed =>
        (BitString.uniformList k).bind fun h =>
          (alg seed h).map fun x' =>
            decide (x' = x ∧ x' ∈ S ∧ hashOf seed x' = h)) true).toReal
    let _ : Nonempty {x // x ∈ S} := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
    let ε_fail : ℝ :=
      (((PMF.uniformOfFintype {x // x ∈ S}).bind fun x =>
        seedDist.bind fun seed =>
          (alg seed (hashOf seed x.1)).map fun x' =>
            decide (¬ (x' ∈ S ∧ hashOf seed x' = hashOf seed x.1))) true).toReal
    let coll : ℝ := (S.card : ℝ) / (2 : ℝ) ^ k
    (∑ x ∈ S, |p_acc x - (1 : ℝ) / (2 : ℝ) ^ k|) ≤
      ((S.card : ℝ) / (2 : ℝ) ^ k) * (2 * coll + ε_fail) := by
  classical
  intro seedDist hashOf p_acc _ ε_fail coll
  let matDist := PMF.uniformOfFintype (Fin m_h → BitString n)
  let eMat : (Fin m_h → BitString n) ≃ BitString (m_h * n) :=
    (BitString.blocksEquiv (m := m_h) (k := n)).symm
  have hseed_eq : seedDist = matDist.map fun M => List.ofFn (eMat M) := by
    dsimp only [seedDist, BitString.uniformList, matDist]
    have hmap : (PMF.uniformOfFintype (Fin m_h → BitString n)).map eMat =
        PMF.uniformOfFintype (BitString (m_h * n)) :=
      PMF.uniformOfFintype_map_equiv eMat
    rw [← hmap, PMF.map_comp]; rfl
  have hhash_eq (M : Fin m_h → BitString n) (x : BitString n) :
      hashOf (List.ofFn (eMat M)) x =
        List.ofFn (BitString.LinearHash.hash (M ∘ Fin.castLE hk) x) := by
    dsimp only [hashOf]
    rw [BitString.LinearHash.wordHash_eq_ofFn]
    congr 1; funext i
    simp only [BitString.LinearHash.hash, Function.comp_apply]
    congr 1; funext j
    simp only [BitString.block, BitString.ofList, eMat, BitString.blocksEquiv,
      List.getD_eq_getElem?_getD]
    have hlt : i.val * n + j.val < m_h * n := by
      have hi : i.val < m_h := lt_of_lt_of_le i.isLt hk
      calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * n := by ring
        _ ≤ m_h * n := Nat.mul_le_mul_right _ hi
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; simpa [add_comm, mul_comm] using hlt),
      List.getElem_ofFn, Option.getD_some]
    have hinv := congrFun
      (congrFun ((BitString.blocksEquiv (m := m_h) (k := n)).apply_symm_apply M) (Fin.castLE hk i))
      j
    have hidx :
        (⟨j.val + n * i.val, by simpa [add_comm, mul_comm] using hlt⟩ : Fin (m_h * n)) =
          finProdFinEquiv (Fin.castLE hk i, j) := by
      ext; dsimp [finProdFinEquiv]
    simpa [BitString.blocksEquiv, BitString.block, ← hidx] using hinv
  let H (M : Fin m_h → BitString n) (x : BitString n) : BitString k :=
    BitString.LinearHash.hash (M ∘ Fin.castLE hk) x
  let iso (M : Fin m_h → BitString n) (x : BitString n) : Prop :=
    ∀ x' ∈ S, x' ≠ x → H M x' ≠ H M x
  let qAlg (M : Fin m_h → BitString n) (h : BitString k) (x' : BitString n) : ℝ :=
    ((alg (List.ofFn (eMat M)) (List.ofFn h)) x').toReal
  let accProb (M : Fin m_h → BitString n) (x : BitString n) : ℝ :=
    (∑ x' ∈ S, if H M x' = H M x then qAlg M (H M x) x' else 0)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcard_bk : (Fintype.card (BitString k) : ℝ) = (2 : ℝ) ^ k := by simp [BitString]
  have hp_acc_eq (x : BitString n) (hx : x ∈ S) :
      p_acc x =
        ∑ M : Fin m_h → BitString n, (matDist M).toReal *
          ((1 / (2 : ℝ) ^ k) * qAlg M (H M x) x) := by
    dsimp only [p_acc]
    rw [hseed_eq, PMF.bind_map, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [ENNReal.toReal_mul]; congr 1
    dsimp only [Function.comp_apply, BitString.uniformList]
    rw [PMF.bind_map, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    dsimp only [Function.comp_apply]
    have hinner (h : BitString k) :
        ((PMF.uniformOfFintype (BitString k) h *
          ((alg (List.ofFn (eMat M)) (List.ofFn h)).map fun x' =>
            decide (x' = x ∧ x' ∈ S ∧ hashOf (List.ofFn (eMat M)) x' = List.ofFn h)) true)).toReal =
        if h = H M x then (1 / (2 : ℝ) ^ k) * qAlg M (H M x) x else 0 := by
      rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, hcard_bk, ← one_div, PMF.map_apply]
      by_cases hh : h = H M x
      · subst hh
        rw [ite_eq_left rfl]; congr 1
        rw [tsum_eq_single x]
        · rw [hhash_eq, ite_eq_left (by simp [hx, H])]
        · intro x' hx'; rw [ite_eq_right (by simp [hx'])]
      · rw [ite_eq_right hh, tsum_eq_zero_iff.mpr (fun x' => by
            by_cases hx' : x' = x
            · rw [hx']
              have hne : hashOf (List.ofFn (eMat M)) x ≠ List.ofFn h := by
                rw [hhash_eq]; exact fun heq => hh (List.ofFn_inj.mp heq).symm
              simp [hne]
            · simp [hx']),
          ENNReal.toReal_zero, mul_zero]
    rw [Finset.sum_congr rfl fun h _ => hinner h]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hε_eq :
      ε_fail =
        ((S.card : ℝ)⁻¹) * ∑ x ∈ S, ∑ M : Fin m_h → BitString n, (matDist M).toReal *
          (1 - accProb M x) := by
    dsimp only [ε_fail]
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    simp_rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_coe, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_coe_sort S (fun x => ∑ M : Fin m_h → BitString n,
      (matDist M).toReal * (1 - accProb M x))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hseed_eq, PMF.bind_map, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [ENNReal.toReal_mul]; congr 1
    dsimp only [Function.comp_apply]
    have hcomp :
        (((alg (List.ofFn (eMat M)) (hashOf (List.ofFn (eMat M)) x.1)).map fun x' =>
          decide (¬ (x' ∈ S ∧ hashOf (List.ofFn (eMat M)) x' = hashOf (List.ofFn (eMat M)) x.1)))
            true).toReal =
        1 - accProb M x.1 := by
      have htot : ∑ x' : BitString n, qAlg M (H M x.1) x' = 1 := by
        dsimp only [qAlg]
        have h1 := (alg (List.ofFn (eMat M)) (List.ofFn (H M x.1))).tsum_coe
        rw [tsum_fintype] at h1
        rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
      rw [pmf_map_bool_toReal_eq, tsum_fintype, hhash_eq]
      have hsplit :
          (∑ x' : BitString n, if decide (¬ (x' ∈ S ∧ hashOf (List.ofFn (eMat M)) x' =
              List.ofFn (H M x.1))) then qAlg M (H M x.1) x' else 0) +
          (∑ x' : BitString n, if x' ∈ S ∧ H M x' = H M x.1 then qAlg M (H M x.1) x' else 0) = 1
          := by
        rw [← Finset.sum_add_distrib, ← htot]
        refine Finset.sum_congr rfl fun x' _ => ?_
        have hiff : (hashOf (List.ofFn (eMat M)) x' = List.ofFn (H M x.1)) ↔ H M x' = H M x.1 := by
          rw [hhash_eq]; exact List.ofFn_inj
        by_cases h1 : x' ∈ S ∧ H M x' = H M x.1 <;> simp [hiff, h1]
      have hacc_eq :
          (∑ x' : BitString n, if x' ∈ S ∧ H M x' = H M x.1 then qAlg M (H M x.1) x' else 0) =
          accProb M x.1 := by
        dsimp only [accProb]
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x'; simp
      dsimp only [qAlg] at hsplit hacc_eq
      linarith
    exact hcomp
  have hq_nn (M : Fin m_h → BitString n) (h : BitString k) (x' : BitString n) :
      0 ≤ qAlg M h x' := ENNReal.toReal_nonneg
  have hq_le1 (M : Fin m_h → BitString n) (h : BitString k) (x' : BitString n) :
      qAlg M h x' ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal (a := alg (List.ofFn (eMat M)) (List.ofFn h) x') zero_le_one
      (by simpa using PMF.coe_le_one _ _)
  have hiso_acc (M : Fin m_h → BitString n) (x : BitString n) (hx : x ∈ S) (hiso : iso M x) :
      qAlg M (H M x) x = accProb M x := by
    dsimp only [accProb]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' hx' hne; rw [ite_eq_right (hiso x' hx' hne)]
    · intro hnx; exact False.elim (hnx hx)
  have hcoll_x (x : BitString n) :
      (∑ M : Fin m_h → BitString n, if ¬ iso M x then (matDist M).toReal else 0) ≤ coll := by
    have h2u : IsTwoUniversal matDist H := BitString.LinearHash.isTwoUniversal_prefix hk
    have hle := h2u.collision_with_set_le S x
    rw [hcard_bk] at hle
    have heq : (∑ M : Fin m_h → BitString n, if ¬ iso M x then (matDist M).toReal else 0) =
        ∑ M : Fin m_h → BitString n,
          if ∃ y ∈ S, y ≠ x ∧ H M y = H M x then (matDist M).toReal else 0 := by
      refine Finset.sum_congr rfl fun M _ => ?_
      have hiff : (¬ iso M x) ↔ ∃ y ∈ S, y ≠ x ∧ H M y = H M x := by
        dsimp only [iso]; push Not; rfl
      simp [hiff]
    rw [heq]
    have hcard_le : ((S.erase x).card : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset x S))
    have hdiv : ((S.erase x).card : ℝ) / (2 : ℝ) ^ k ≤ (S.card : ℝ) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right hcard_le h2k_pos.le
    convert hle.trans (by convert hdiv)
  have hpt (x : BitString n) (hx : x ∈ S) :
      |p_acc x - 1 / (2 : ℝ) ^ k| ≤
        (1 / (2 : ℝ) ^ k) *
          (∑ M : Fin m_h → BitString n, (matDist M).toReal *
            ((1 - accProb M x) + if ¬ iso M x then (2 : ℝ) else 0)) := by
    have hsum1 : ∑ M : Fin m_h → BitString n, (matDist M).toReal = 1 := by
      have h := matDist.tsum_coe; rw [tsum_fintype] at h
      rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
    rw [hp_acc_eq x hx]
    have hrew :
        (∑ M : Fin m_h → BitString n, (matDist M).toReal * ((1 / (2 : ℝ) ^ k) * qAlg M (H M x) x)) -
          1 / (2 : ℝ) ^ k =
        (1 / (2 : ℝ) ^ k) * ∑ M : Fin m_h → BitString n,
          (matDist M).toReal * (qAlg M (H M x) x - 1) := by
      calc _ = (1 / (2 : ℝ) ^ k) * (∑ M, (matDist M).toReal * qAlg M (H M x) x) -
              (1 / (2 : ℝ) ^ k) * (∑ M, (matDist M).toReal) := by
            rw [hsum1, mul_one, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun M _ => by ring
        _ = (1 / (2 : ℝ) ^ k) * ∑ M, (matDist M).toReal * (qAlg M (H M x) x - 1) := by
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun M _ => by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun M _ => ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hacc_le1 : accProb M x ≤ 1 := by
      dsimp only [accProb]
      have htot : ∑ x' : BitString n, qAlg M (H M x) x' = 1 := by
        dsimp only [qAlg]
        have h1 := (alg (List.ofFn (eMat M)) (List.ofFn (H M x))).tsum_coe
        rw [tsum_fintype] at h1
        rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
      rw [← htot]
      calc (∑ x' ∈ S, if H M x' = H M x then qAlg M (H M x) x' else 0)
          ≤ ∑ x' ∈ S, qAlg M (H M x) x' :=
            Finset.sum_le_sum fun x' _ => by split_ifs <;> [exact le_rfl; exact hq_nn _ _ _]
        _ ≤ ∑ x' : BitString n, qAlg M (H M x) x' :=
            Finset.sum_le_univ_sum_of_nonneg fun x' => hq_nn _ _ _
    by_cases hi : iso M x
    · rw [ite_eq_right (not_not.mpr hi), add_zero, hiso_acc M x hx hi,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [ite_eq_left hi, abs_of_nonpos (by linarith [hq_le1 M (H M x) x])]
      linarith [hq_nn M (H M x) x, hacc_le1]
  calc ∑ x ∈ S, |p_acc x - 1 / (2 : ℝ) ^ k|
      ≤ ∑ x ∈ S, (1 / (2 : ℝ) ^ k) *
          (∑ M : Fin m_h → BitString n, (matDist M).toReal *
            ((1 - accProb M x) + if ¬ iso M x then (2 : ℝ) else 0)) :=
        Finset.sum_le_sum fun x hx => hpt x hx
    _ = (1 / (2 : ℝ) ^ k) *
          ((∑ x ∈ S, ∑ M : Fin m_h → BitString n, (matDist M).toReal * (1 - accProb M x)) +
           2 * ∑ x ∈ S, ∑ M : Fin m_h → BitString n,
             if ¬ iso M x then (matDist M).toReal else 0) := by
        rw [← Finset.mul_sum]; congr 1
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => by split_ifs <;> ring
    _ ≤ (1 / (2 : ℝ) ^ k) * ((S.card : ℝ) * ε_fail + 2 * ((S.card : ℝ) * coll)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · have hSpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS_ne).ne'
          rw [hε_eq, ← mul_assoc, mul_inv_cancel₀ hSpos, one_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          calc ∑ x ∈ S, ∑ M, (if ¬ iso M x then (matDist M).toReal else 0)
              ≤ ∑ _x ∈ S, coll := Finset.sum_le_sum fun x _ => hcoll_x x
            _ = (S.card : ℝ) * coll := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((S.card : ℝ) / (2 : ℝ) ^ k) * (2 * coll + ε_fail) := by ring

/-! ### Per-Fiber Statistical Distance Bound for the Descending-Level Sampler -/

/-- Helper avoiding `bindIterate` unfolding on large constant iteration counts. -/
private theorem bindIterate_firstSuccess_some_of_eq {α : Type*} (trial : ℕ → PMF (Option α))
    (default : α) (T : ℕ) (step : (ℕ × Bool) × α → PMF ((ℕ × Bool) × α))
    (m : (ℕ × Bool) × α → Option α)
    (hstep : step = fun st => (trial st.1.1).map fun o =>
      match o with
      | some a => if st.1.2 then ((st.1.1 + 1, true), st.2) else ((st.1.1 + 1, true), a)
      | none => ((st.1.1 + 1, st.1.2), st.2))
    (hm : m = fun st => if st.1.2 then some st.2 else none) (a : α) :
    ((bindIterate T step ((0, false), default)).map m) (some a) =
      ∑ s ∈ Finset.range T, (∏ i ∈ Finset.range s, trial i none) * trial s (some a) := by
  subst hstep; subst hm
  exact (bindIterate_firstSuccess_law trial default T).2 a

/-- For any nonempty fiber `S ⊆ {0, 1}^n` and any family of per-level hash inverters `alg k`
whose summed failure error over `k = 0, …, m_h` is at most `1 / 64` (with `n + 8 ≤ m_h`), running
`8192` independent trials at each descending level `k = m_h, …, 0` and returning the first valid
hit produces a distribution within statistical distance `< 1 / 8` of the uniform distribution on
`S`. -/
theorem impagliazzo_luby_good_fiber_statDist_lt {n m_h : ℕ} (hm_h : n + 8 ≤ m_h)
    (S : Finset (BitString n)) (hS_ne : S.Nonempty)
    (alg : ℕ → List Bool → List Bool → PMF (BitString n)) :
    let hashOf (k : ℕ) (seed : List Bool) (x : BitString n) : List Bool :=
      BitString.LinearHash.wordHash k seed (List.ofFn x)
    let _ : Nonempty {x // x ∈ S} := let ⟨x, hx⟩ := hS_ne; ⟨⟨x, hx⟩⟩
    let ε_k (k : ℕ) : ℝ :=
      (((PMF.uniformOfFintype {x // x ∈ S}).bind fun x =>
        (BitString.uniformList (m_h * n)).bind fun seed =>
          (alg k seed (hashOf k seed x.1)).map fun x' =>
            decide (¬ (x' ∈ S ∧ hashOf k seed x' = hashOf k seed x.1))) true).toReal
    let R : ℕ := 8192
    let kAt (s : ℕ) : ℕ := m_h - s / R
    let trial (s : ℕ) : PMF (Option (BitString n)) :=
      (BitString.uniformList (m_h * n)).bind fun seed =>
        (BitString.uniformList (kAt s)).bind fun h =>
          (alg (kAt s) seed h).map fun x' =>
            if x' ∈ S ∧ hashOf (kAt s) seed x' = h then some x' else none
    let step (st : (ℕ × Bool) × List Bool) : PMF ((ℕ × Bool) × List Bool) :=
      (trial st.1.1).map fun o =>
        match o with
        | some a => if st.1.2 then ((st.1.1 + 1, true), st.2) else ((st.1.1 + 1, true), List.ofFn a)
        | none => ((st.1.1 + 1, st.1.2), st.2)
    (∑ k ∈ Finset.range (m_h + 1), ε_k k) ≤ 1 / 64 →
    statDist ((PMF.uniformOfFintype {x // x ∈ S}).map fun x => List.ofFn x.1)
      ((bindIterate (R * (m_h + 1)) step ((0, false), [])).map fun st => st.2) < 1 / 8 := by
  classical
  intro hashOf _ ε_k R kAt trial step hgood
  let : Nonempty {x // x ∈ S} := let ⟨x, hx⟩ := hS_ne; ⟨⟨x, hx⟩⟩
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  have hS_le : S.card ≤ 2 ^ n := by simpa [BitString] using Finset.card_le_univ S
  let kStar : ℕ := Nat.log 2 S.card + 8
  have hkStar_le : kStar ≤ m_h := by
    have := (Nat.log_mono_right hS_le).trans_eq (Nat.log_pow Nat.one_lt_two n)
    dsimp [kStar]; omega
  have hratio_lo : (1 / 256 : ℝ) ≤ (S.card : ℝ) / (2 : ℝ) ^ kStar := by
    have h1 : 2 ^ Nat.log 2 S.card ≤ S.card := Nat.pow_log_le_self 2 hS_pos.ne'
    have h2 : (2 : ℝ) ^ kStar = 256 * (2 : ℝ) ^ Nat.log 2 S.card := by
      dsimp [kStar]; rw [pow_add]; norm_num; ring
    rw [h2, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1R : (2 : ℝ) ^ Nat.log 2 S.card ≤ (S.card : ℝ) := by exact_mod_cast h1
    linarith
  have hratio_hi (k : ℕ) (hk : kStar ≤ k) : (S.card : ℝ) / (2 : ℝ) ^ k ≤ 1 / 128 := by
    have h1 : S.card < 2 ^ (Nat.log 2 S.card + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two S.card
    have h2 : (2 : ℝ) ^ (Nat.log 2 S.card + 1) * 128 ≤ (2 : ℝ) ^ k := by
      have hpow : 2 ^ (Nat.log 2 S.card + 1 + 7) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by decide) (by dsimp [kStar] at hk; omega)
      have hR : ((2 ^ (Nat.log 2 S.card + 1 + 7) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hpow
      simpa [pow_add] using hR
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1R : (S.card : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 S.card + 1) := by exact_mod_cast h1.le
    nlinarith
  let T_tot : ℕ := R * (m_h + 1)
  let trialL (s : ℕ) : PMF (Option (List Bool)) := (trial s).map (Option.map List.ofFn)
  have hsome_eq (a : List Bool) :
      ((bindIterate T_tot step ((0, false), [])).map fun st =>
          if st.1.2 then some st.2 else none) (some a) =
        ∑ s ∈ Finset.range T_tot, (∏ i ∈ Finset.range s, trialL i none) * trialL s (some a) :=
    bindIterate_firstSuccess_some_of_eq trialL [] T_tot step _
      (by
        funext st; dsimp only [step, trialL]; rw [PMF.map_comp]
        congr 1; funext o; cases o <;> cases st.1.2 <;> rfl)
      (by funext st; cases st.1.2 <;> rfl) a
  let surv (s : ℕ) : ℝ := (∏ i ∈ Finset.range s, trialL i none).toReal
  have hsurv_nn (s : ℕ) : 0 ≤ surv s := ENNReal.toReal_nonneg
  have htrial_none (s : ℕ) : (trialL s none).toReal = (trial s none).toReal := by
    dsimp only [trialL]; rw [PMF.map_apply]
    congr 1
    rw [tsum_eq_single none]
    · simp
    · intro o ho; cases o with
      | none => exact False.elim (ho rfl)
      | some _ => simp
  have htrial_some (s : ℕ) (x : BitString n) :
      (trialL s (some (List.ofFn x))).toReal = (trial s (some x)).toReal := by
    dsimp only [trialL]; rw [PMF.map_apply]
    congr 1
    rw [tsum_eq_single (some x)]
    · simp
    · intro o ho; cases o with
      | none => simp
      | some a =>
        have hne : x ≠ a := fun h => ho (by rw [h])
        simp [Option.map, List.ofFn_inj, hne]
  have hlevel_bd (s : ℕ) :
      let k := kAt s
      (∑ x ∈ S, |(trial s (some x)).toReal - 1 / (2 : ℝ) ^ k|) ≤
        ((S.card : ℝ) / (2 : ℝ) ^ k) * (2 * ((S.card : ℝ) / (2 : ℝ) ^ k) + ε_k k) := by
    intro k
    have hk_le : k ≤ m_h := Nat.sub_le _ _
    have hbd := wordHash_level_subdist_bound hk_le S hS_ne (alg k)
    have hpt_eq (x : BitString n) :
        (trial s (some x)).toReal =
          (((BitString.uniformList (m_h * n)).bind fun seed =>
            (BitString.uniformList k).bind fun h =>
              (alg k seed h).map fun x' =>
                decide (x' = x ∧ x' ∈ S ∧ hashOf k seed x' = h)) true).toReal := by
      congr 1; dsimp only [trial]
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun seed => congrArg _ ?_
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun h => congrArg _ ?_
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun x' => ?_
      by_cases h1 : x' = x
      · subst h1
        by_cases h2 : x' ∈ S ∧ hashOf (kAt s) seed x' = h <;> simp [h2, k]
      · by_cases h2 : x' ∈ S ∧ hashOf (kAt s) seed x' = h <;> simp [h1, Ne.symm h1, h2, k]
    simp_rw [hpt_eq]; exact hbd
  let T_star : ℕ := R * (m_h - kStar + 1)
  have hT_star_le : T_star ≤ T_tot := Nat.mul_le_mul_left R (by omega)
  have hacc_level_ge (s : ℕ) (hs : s < T_star) :
      let k := kAt s
      (1 / 2 : ℝ) * ((S.card : ℝ) / (2 : ℝ) ^ k) ≤ ∑ x ∈ S, (trial s (some x)).toReal := by
    intro k
    have hk_ge : kStar ≤ k := by
      dsimp only [k, kAt]
      have hdiv : s / R < m_h - kStar + 1 := Nat.div_lt_of_lt_mul hs
      omega
    have hk_le : k ≤ m_h := Nat.sub_le _ _
    have hε_le : ε_k k ≤ 1 / 64 := by
      have hmem : k ∈ Finset.range (m_h + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.single_le_sum (f := ε_k) (fun _ _ => ENNReal.toReal_nonneg) hmem).trans hgood
    have hbd := hlevel_bd s
    have hratio := hratio_hi k hk_ge
    have hdiff :
        (S.card : ℝ) / (2 : ℝ) ^ k - ∑ x ∈ S, (trial s (some x)).toReal ≤
          ∑ x ∈ S, |(trial s (some x)).toReal - 1 / (2 : ℝ) ^ k| := by
      have hsum_c : ∑ _x ∈ S, (1 / (2 : ℝ) ^ k) = (S.card : ℝ) / (2 : ℝ) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [← hsum_c, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_sub_comm]; exact le_abs_self _
    have hrr : 2 * ((S.card : ℝ) / (2 : ℝ) ^ k) + ε_k k ≤ 1 / 2 := by linarith
    have hbd2 : ∑ x ∈ S, |(trial s (some x)).toReal - 1 / (2 : ℝ) ^ k| ≤
        (1 / 2 : ℝ) * ((S.card : ℝ) / (2 : ℝ) ^ k) :=
      hbd.trans ((mul_le_mul_of_nonneg_left hrr (by positivity)).trans_eq (by ring))
    linarith
  have htrial_sum_add (s : ℕ) :
      (∑ x ∈ S, (trial s (some x)).toReal) + (trial s none).toReal = 1 := by
    have htot := (trial s).tsum_coe
    rw [tsum_fintype, Fintype.sum_option] at htot
    have hzero : ∀ x : BitString n, x ∉ S → trial s (some x) = 0 := by
      intro x hx; dsimp only [trial]
      rw [PMF.bind_apply, tsum_eq_zero_iff]; intro seed
      refine mul_eq_zero_of_right _ (by
        rw [PMF.bind_apply, tsum_eq_zero_iff]; intro h
        refine mul_eq_zero_of_right _ (by
          rw [PMF.map_apply, tsum_eq_zero_iff]; intro x'
          by_cases h1 : x' ∈ S ∧ hashOf (kAt s) seed x' = h
          · have hne : some x ≠ some x' := fun heq => hx (Option.some.inj heq ▸ h1.1)
            simp [h1, hne]
          · simp [h1]))
    have hsum_some : ∑ x : BitString n, trial s (some x) = ∑ x ∈ S, trial s (some x) :=
      (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hzero x hx).symm
    rw [hsum_some] at htot
    have h1 : (trial s none).toReal + (∑ x ∈ S, (trial s (some x)).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
        ← ENNReal.toReal_add (PMF.apply_ne_top _ _)
          (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _),
        htot, ENNReal.toReal_one]
    linarith
  have hsurv_star_le : surv T_star ≤ 1 / 17 := by
    dsimp only [surv]; rw [ENNReal.toReal_prod]
    let lo : ℕ := R * (m_h - kStar)
    have hT_eq : T_star = lo + R := by dsimp [T_star, lo]; ring
    rw [hT_eq, Finset.prod_range_add]
    have hpre_le1 : ∏ i ∈ Finset.range lo, (trialL i none).toReal ≤ 1 := by
      rw [← ENNReal.toReal_prod]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using Finset.prod_le_one fun i _ => PMF.coe_le_one (trialL i) none)
    have hpost_le : ∏ j ∈ Finset.range R, (trialL (lo + j) none).toReal ≤
        (1 - 1 / 512 : ℝ) ^ R := by
      have hterm (j : ℕ) (hj_lt : j < R) : (trialL (lo + j) none).toReal ≤ 1 - 1 / 512 := by
        rw [htrial_none]
        have hk_eq : kAt (lo + j) = kStar := by
          dsimp only [kAt, lo]
          have hdiv : (R * (m_h - kStar) + j) / R = m_h - kStar := by
            rw [Nat.mul_add_div (by decide : 0 < R), Nat.div_eq_of_lt hj_lt, add_zero]
          rw [hdiv]; omega
        have hacc := hacc_level_ge (lo + j) (by rw [hT_eq]; omega)
        dsimp only at hacc; rw [hk_eq] at hacc
        have hsum := htrial_sum_add (lo + j)
        linarith
      have hind (m : ℕ) (hm : m ≤ R) :
          ∏ j ∈ Finset.range m, (trialL (lo + j) none).toReal ≤ (1 - 1 / 512 : ℝ) ^ m := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, pow_succ]
          exact mul_le_mul (ih (Nat.le_of_succ_le hm)) (hterm m hm)
            ENNReal.toReal_nonneg (by positivity)
      exact hind R le_rfl
    have hpow17 : (1 - 1 / 512 : ℝ) ^ R ≤ 1 / 17 := by
      have hgen (N : ℕ) (hN : 8192 ≤ N) : (1 - 1 / 512 : ℝ) ^ N ≤ 1 / 17 := by
        have hinv : (1 - 1 / 512 : ℝ) = (1 + 1 / 511 : ℝ)⁻¹ := by norm_num
        have h1 : 1 + (N : ℝ) * (1 / 511 : ℝ) ≤ (1 + 1 / 511 : ℝ) ^ N :=
          one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 511) N
        have hNR : (8192 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hbern : (17 : ℝ) ≤ (1 + 1 / 511 : ℝ) ^ N := by linarith
        rw [hinv, inv_pow, one_div (17 : ℝ)]
        exact inv_anti₀ (by norm_num : (0 : ℝ) < 17) hbern
      exact hgen R le_rfl
    calc (∏ i ∈ Finset.range lo, (trialL i none).toReal) *
            (∏ j ∈ Finset.range R, (trialL (lo + j) none).toReal)
        ≤ 1 * (1 - 1 / 512 : ℝ) ^ R :=
          mul_le_mul hpre_le1 hpost_le (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
            zero_le_one
      _ = (1 - 1 / 512 : ℝ) ^ R := one_mul _
      _ ≤ 1 / 17 := hpow17
  let U : PMF (List Bool) := (PMF.uniformOfFintype {x // x ∈ S}).map fun x => List.ofFn x.1
  let V : PMF (List Bool) := (bindIterate T_tot step ((0, false), [])).map fun st => st.2
  let V_good (x : BitString n) : ℝ :=
    ∑ s ∈ Finset.range T_star, surv s * (trial s (some x)).toReal
  have hV_ge (x : BitString n) : V_good x ≤ (V (List.ofFn x)).toReal := by
    have h1 : ((bindIterate T_tot step ((0, false), [])).map fun st =>
        if st.1.2 then some st.2 else none) (some (List.ofFn x)) ≤ V (List.ofFn x) := by
      dsimp only [V]; rw [PMF.map_apply, PMF.map_apply]
      refine tsum_le_tsum fun st => ?_
      cases st.1.2
      · simp
      · by_cases h : List.ofFn x = st.2 <;> simp [h]
    have h2 := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h1
    rw [hsome_eq (List.ofFn x), ENNReal.toReal_sum (fun _ _ =>
      ENNReal.mul_ne_top (Finset.prod_le_one (fun _ _ => PMF.coe_le_one _ _) |>.trans_lt
        ENNReal.one_lt_top).ne (PMF.apply_ne_top _ _))] at h2
    refine le_trans ?_ h2
    have hsub :
        (∑ s ∈ Finset.range T_star,
          ((∏ i ∈ Finset.range s, trialL i none) * trialL s (some (List.ofFn x))).toReal) ≤
        ∑ s ∈ Finset.range T_tot,
          ((∏ i ∈ Finset.range s, trialL i none) * trialL s (some (List.ofFn x))).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT_star_le)
        fun _ _ _ => ENNReal.toReal_nonneg
    refine le_trans ?_ hsub
    refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
    rw [ENNReal.toReal_mul, htrial_some s x]
  have hV_good_sum : ∑ x ∈ S, V_good x = 1 - surv T_star := by
    dsimp only [V_good]; rw [Finset.sum_comm]
    have htele (T : ℕ) :
        (∑ s ∈ Finset.range T, ∑ x ∈ S, surv s * (trial s (some x)).toReal) = 1 - surv T := by
      induction T with
      | zero => simp [surv]
      | succ T ih =>
        rw [Finset.sum_range_succ, ih, ← Finset.mul_sum]
        have hstep_surv : surv (T + 1) = surv T * (trial T none).toReal := by
          dsimp only [surv]; rw [Finset.prod_range_succ, ENNReal.toReal_mul, htrial_none]
        have hsum1 := htrial_sum_add T
        have hmul : surv T * (∑ x ∈ S, (trial T (some x)).toReal) +
            surv T * (trial T none).toReal = surv T := by
          rw [← mul_add, hsum1, mul_one]
        rw [hstep_surv]; linarith
    exact htele T_star
  let W : ℝ := ∑ s ∈ Finset.range T_star, surv s * ((S.card : ℝ) / (2 : ℝ) ^ (kAt s))
  have hW_err : ∑ x ∈ S, |V_good x - W / S.card| ≤ 1 / 16 := by
    have hSposR : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_pos
    have hW_div : W / S.card = ∑ s ∈ Finset.range T_star, surv s * (1 / (2 : ℝ) ^ (kAt s)) := by
      dsimp only [W]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => by field_simp
    calc ∑ x ∈ S, |V_good x - W / S.card|
        = ∑ x ∈ S, |∑ s ∈ Finset.range T_star,
            surv s * ((trial s (some x)).toReal - 1 / (2 : ℝ) ^ (kAt s))| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hW_div]; dsimp only [V_good]; rw [← Finset.sum_sub_distrib]
          exact congrArg abs (Finset.sum_congr rfl fun s _ => by ring)
      _ ≤ ∑ x ∈ S, ∑ s ∈ Finset.range T_star,
            surv s * |(trial s (some x)).toReal - 1 / (2 : ℝ) ^ (kAt s)| := by
          refine Finset.sum_le_sum fun x _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
          rw [abs_mul, abs_of_nonneg (hsurv_nn s)]
      _ = ∑ s ∈ Finset.range T_star, surv s *
            ∑ x ∈ S, |(trial s (some x)).toReal - 1 / (2 : ℝ) ^ (kAt s)| := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ Finset.range T_star, surv s * (((S.card : ℝ) / (2 : ℝ) ^ (kAt s)) * (1 / 32)) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs_lt : s < T_star := Finset.mem_range.mp hs
          have hk_ge : kStar ≤ kAt s := by
            dsimp only [kAt]
            have hdiv : s / R < m_h - kStar + 1 := Nat.div_lt_of_lt_mul hs_lt
            omega
          have hε_le : ε_k (kAt s) ≤ 1 / 64 := by
            have hmem : kAt s ∈ Finset.range (m_h + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le m_h (s / R)))
            exact (Finset.single_le_sum (f := ε_k) (fun _ _ => ENNReal.toReal_nonneg) hmem).trans
              hgood
          have hbd := hlevel_bd s
          have hrr : 2 * ((S.card : ℝ) / (2 : ℝ) ^ (kAt s)) + ε_k (kAt s) ≤ 1 / 32 := by
            linarith [hratio_hi (kAt s) hk_ge]
          exact mul_le_mul_of_nonneg_left
            (hbd.trans (mul_le_mul_of_nonneg_left hrr (by positivity))) (hsurv_nn s)
      _ ≤ ∑ s ∈ Finset.range T_star, surv s *
            ((2 * ∑ x ∈ S, (trial s (some x)).toReal) * (1 / 32)) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hacc := hacc_level_ge s (Finset.mem_range.mp hs)
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by norm_num))
            (hsurv_nn s)
          linarith
      _ = (1 / 16 : ℝ) * (1 - surv T_star) := by
          rw [← hV_good_sum]; dsimp only [V_good]; rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum]
          ring
      _ ≤ 1 / 16 := by linarith [hsurv_nn T_star]
  obtain ⟨T_dist, hT_dist⟩ := exists_bool_distinguisher_eq_statDist U V
  rw [← hT_dist]
  have hU_true : ((U.map T_dist) true).toReal =
      ∑ x ∈ S, if T_dist (List.ofFn x) then (1 / (S.card : ℝ)) else 0 := by
    dsimp only [U]
    rw [PMF.map_comp, pmf_map_bool_toReal_eq, tsum_fintype, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [Function.comp_apply]
    rw [PMF.uniformOfFintype_apply, Fintype.card_coe, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      one_div]
  have hV_true_ge :
      ∑ x ∈ S, (if T_dist (List.ofFn x) then V_good x else 0) ≤ ((V.map T_dist) true).toReal := by
    rw [pmf_map_bool_toReal_eq]
    have hsub :
        (∑ x ∈ S, if T_dist (List.ofFn x) then V_good x else 0) ≤
        ∑ x ∈ S, if T_dist (List.ofFn x) then (V (List.ofFn x)).toReal else 0 :=
      Finset.sum_le_sum fun x _ => by split_ifs <;> [exact hV_ge x; exact le_rfl]
    refine hsub.trans ?_
    have hsumm : Summable (fun w : List Bool => if T_dist w then (V w).toReal else 0) :=
      Summable.of_nonneg_of_le
        (fun _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
        (summable_pmf_toReal V)
    have hinj : Function.Injective (List.ofFn : BitString n → List Bool) :=
      fun _ _ h => List.ofFn_inj.mp h
    rw [← Finset.sum_image (f := fun w => if T_dist w then (V w).toReal else 0)
      (fun _ _ _ _ h => hinj h)]
    exact Summable.sum_le_tsum _
      (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hsumm
  have hdiff_UV :
      ((U.map T_dist) true).toReal - ((V.map T_dist) true).toReal ≤
        ∑ x ∈ S, (if T_dist (List.ofFn x) then (1 / (S.card : ℝ) - V_good x) else 0) := by
    have h1 :
        (∑ x ∈ S, if T_dist (List.ofFn x) then (1 / (S.card : ℝ)) else 0) -
        (∑ x ∈ S, if T_dist (List.ofFn x) then V_good x else 0) =
        ∑ x ∈ S, if T_dist (List.ofFn x) then (1 / (S.card : ℝ) - V_good x) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    linarith [hU_true, hV_true_ge]
  let Aset := S.filter fun x => T_dist (List.ofFn x) = true
  let θ : ℝ := (Aset.card : ℝ) / S.card
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := (div_le_one (Nat.cast_pos.mpr hS_pos)).mpr
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
  let a (x : BitString n) : ℝ := W / S.card - V_good x
  have hsum_a : ∑ x ∈ S, a x = W - (1 - surv T_star) := by
    dsimp only [a]; rw [Finset.sum_sub_distrib, hV_good_sum, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hS_pos.ne')]
  have hsum_A :
      (∑ x ∈ S, if T_dist (List.ofFn x) then (1 / (S.card : ℝ) - V_good x) else 0) =
      θ * surv T_star + (1 - θ) * (∑ x ∈ Aset, a x) - θ * (∑ x ∈ S \ Aset, a x) := by
    have h1 : (∑ x ∈ S, if T_dist (List.ofFn x) then (1 / (S.card : ℝ) - V_good x) else 0) =
        ∑ x ∈ Aset, (1 / (S.card : ℝ) - V_good x) := by rw [Finset.sum_filter]
    rw [h1]
    have h2 : ∑ x ∈ Aset, (1 / (S.card : ℝ) - V_good x) = θ * (1 - W) + ∑ x ∈ Aset, a x := by
      have hstep : ∀ x ∈ Aset, 1 / (S.card : ℝ) - V_good x = (1 - W) / S.card + a x := fun x _ =>
        by dsimp only [a]; ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [θ]; ring
    have h3 : (∑ x ∈ Aset, a x) + (∑ x ∈ S \ Aset, a x) = W - (1 - surv T_star) := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _), hsum_a]
    have hmul : θ * ((∑ x ∈ Aset, a x) + (∑ x ∈ S \ Aset, a x)) = θ * (W - (1 - surv T_star)) :=
      congrArg (θ * ·) h3
    rw [h2]; linarith
  have hbound_A :
      (1 - θ) * (∑ x ∈ Aset, a x) - θ * (∑ x ∈ S \ Aset, a x) ≤ ∑ x ∈ S, |a x| := by
    have h1 : (1 - θ) * (∑ x ∈ Aset, a x) ≤ ∑ x ∈ Aset, |a x| := by
      calc (1 - θ) * (∑ x ∈ Aset, a x)
          ≤ (1 - θ) * ∑ x ∈ Aset, |a x| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => le_abs_self _) (by linarith)
        _ ≤ 1 * ∑ x ∈ Aset, |a x| :=
            mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ = ∑ x ∈ Aset, |a x| := one_mul _
    have h2 : -(θ * (∑ x ∈ S \ Aset, a x)) ≤ ∑ x ∈ S \ Aset, |a x| := by
      calc -(θ * (∑ x ∈ S \ Aset, a x))
          = θ * (-(∑ x ∈ S \ Aset, a x)) := by ring
        _ ≤ θ * ∑ x ∈ S \ Aset, |a x| :=
            mul_le_mul_of_nonneg_left (by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_le_sum fun x _ => neg_le_abs _) hθ0
        _ ≤ 1 * ∑ x ∈ S \ Aset, |a x| :=
            mul_le_mul_of_nonneg_right hθ1 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ = ∑ x ∈ S \ Aset, |a x| := one_mul _
    have h3 : (∑ x ∈ Aset, |a x|) + (∑ x ∈ S \ Aset, |a x|) = ∑ x ∈ S, |a x| := by
      rw [add_comm]; exact Finset.sum_sdiff (Finset.filter_subset _ _)
    linarith
  have habs_a : ∑ x ∈ S, |a x| ≤ 1 / 16 := by simpa only [a, abs_sub_comm] using hW_err
  have hθ_surv : θ * surv T_star ≤ 1 / 17 :=
    (mul_le_of_le_one_left (hsurv_nn _) hθ1).trans hsurv_star_le
  linarith

end Papers.arxiv_2506_19542

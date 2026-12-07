module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Couronné, Sandro Gallo, Leonardo T.
   Rolla, "The critical curve of long-range percolation on oriented trees", arXiv:2510.03922,
   https://arxiv.org/abs/2510.03922v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03922.TwoEdgeBounds
import Mathlib.Topology.Constructions


/-!
# Supermultiplicative Bounds and Axis Spectral Radii of the Two-Edge Model

This module formalizes Lemmas `lemma:sillybound` and `lemma:pczero` of Couronné, Gallo, and Rolla
(`arXiv:2510.03922`, Section 2.3):

1. **Supermultiplicative lower bound and `lemma:sillybound`**:
   `rhoQ_ge_twoEdge_supermult` ($p^k + q^l - p^k q^l \le \rho_Q(p, q)^{lk}$),
   `pc_lt_inv_d_pow` ($p_c(q) < d^{-l}$ for $q > 0$), and
   `qc_lt_inv_d_pow` ($q_c(p) < d^{-k}$ for $p > 0$).
2. **Axis spectral radii (`lemma:pczero`)**:
   `rhoQ_twoEdge_q_zero` ($\rho_Q(p, 0) = p^{1/l}$) and
   `rhoQ_twoEdge_p_zero` ($\rho_Q(0, q) = q^{1/k}$).

## Main declarations

- `Papers.arxiv_2510_03922.rhoQ_ge_twoEdge_supermult`: Section 2.3 supermultiplicative bound.
- `Papers.arxiv_2510_03922.pc_lt_inv_d_pow`,
  `Papers.arxiv_2510_03922.qc_lt_inv_d_pow`: Lemma `lemma:sillybound`.
- `Papers.arxiv_2510_03922.rhoQ_twoEdge_q_zero`,
  `Papers.arxiv_2510_03922.rhoQ_twoEdge_p_zero`: Lemma `lemma:pczero`.

## Source correspondence

- `multirange251208.tex`, Section 2.3 (lines 630–677, Lemmas
  `lemma:sillybound` and `lemma:pczero`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal unitInterval Finset

namespace Papers.arxiv_2510_03922

/-! ### 1. Supermultiplicative lower bound and Lemma `lemma:sillybound` -/

section SillyBound

private theorem prob_ray_segment_open {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (hk : StrictMono k) (p : Fin m → unitInterval) (j : Fin m) (hkj : 0 < k j)
    (a lenSteps : ℕ) :
    (percMeasure d k p).real
      { ω | ∀ t < lenSteps,
        ω (LongRangeEdge.mk' (rayVertex d hd (a + t * k j))
          (rayVertex d hd (a + (t + 1) * k j)) j
          ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
          (by simp only [rayVertex_length]; ring)) = true } =
      (p j : ℝ) ^ lenSteps := by
  let e : ℕ → LongRangeEdge d k := fun t ↦
    LongRangeEdge.mk' (rayVertex d hd (a + t * k j))
      (rayVertex d hd (a + (t + 1) * k j)) j
      ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
      (by simp only [rayVertex_length]; ring)
  have hinj : Function.Injective e := by
    intro t₁ t₂ h
    have hlen := congrArg (fun x : LongRangeEdge d k ↦ x.1.1.length) h
    simp only [e, LongRangeEdge.mk'_fst, rayVertex_length] at hlen
    nlinarith
  let S : Finset (LongRangeEdge d k) := (Finset.range lenSteps).image e
  have heq : { ω : LongRangeEdge d k → Bool | ∀ t < lenSteps, ω (e t) = true } =
      { ω | ∀ x ∈ S, ω x = true } := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_range,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rw [heq, prob_finset_all_true k p S,
    Finset.prod_image (fun t₁ _ t₂ _ h ↦ hinj h)]
  have htype : ∀ t ∈ Finset.range lenSteps, (p (e t).typeIdx : ℝ) = (p j : ℝ) := by
    intro t _
    simp only [e]
    rw [LongRangeEdge.typeIdx_mk' hk]
  rw [Finset.prod_congr rfl htype, Finset.prod_const, Finset.card_range]

private theorem prob_twoEdge_block_open {d : ℕ} (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) (p q : unitInterval) (s : ℕ) :
    let len := twoEdgeLengths l k
    let prob := twoEdgeProb p q
    let a := s * (l * k)
    let E_short : Set (LongRangeEdge d len → Bool) :=
      { ω | ∀ t < k,
        ω (LongRangeEdge.mk' (rayVertex d hd (a + t * l))
          (rayVertex d hd (a + (t + 1) * l)) 0
          ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
          (by simp only [rayVertex_length, len, twoEdgeLengths_def,
            Matrix.cons_val_zero]; ring)) = true }
    let E_long : Set (LongRangeEdge d len → Bool) :=
      { ω | ∀ t < l,
        ω (LongRangeEdge.mk' (rayVertex d hd (a + t * k))
          (rayVertex d hd (a + (t + 1) * k)) 1
          ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
          (by simp only [rayVertex_length, len, twoEdgeLengths_def, Matrix.cons_val_one,
            Matrix.cons_val_zero]; ring)) = true }
    (percMeasure d len prob).real (E_short ∪ E_long) =
      (p : ℝ) ^ k + (q : ℝ) ^ l - (p : ℝ) ^ k * (q : ℝ) ^ l := by
  intro len prob a E_short E_long
  have hk_mono : StrictMono len := by
    intro i j hij
    have hlen : len = ![l, k] := rfl
    rw [hlen]; fin_cases i <;> fin_cases j <;> simp_all
  let S0 : Finset (LongRangeEdge d len) :=
    (Finset.range k).image fun t ↦
      LongRangeEdge.mk' (rayVertex d hd (a + t * l))
        (rayVertex d hd (a + (t + 1) * l)) 0
        ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
        (by simp only [rayVertex_length, len, twoEdgeLengths_def, Matrix.cons_val_zero]; ring)
  let S1 : Finset (LongRangeEdge d len) :=
    (Finset.range l).image fun t ↦
      LongRangeEdge.mk' (rayVertex d hd (a + t * k))
        (rayVertex d hd (a + (t + 1) * k)) 1
        ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
        (by simp only [rayVertex_length, len, twoEdgeLengths_def, Matrix.cons_val_one,
          Matrix.cons_val_zero]; ring)
  have hEs_eq : E_short = { ω | ∀ e ∈ S0, ω e = true } := by
    ext ω
    simp only [E_short, S0, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_range,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hEl_eq : E_long = { ω | ∀ e ∈ S1, ω e = true } := by
    ext ω
    simp only [E_long, S1, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_range,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro e he0 he1
    simp only [S0, Finset.mem_image, Finset.mem_range] at he0
    simp only [S1, Finset.mem_image, Finset.mem_range] at he1
    rcases he0 with ⟨t0, _, rfl⟩
    rcases he1 with ⟨t1, _, h⟩
    have ht := congrArg LongRangeEdge.typeIdx h
    rw [LongRangeEdge.typeIdx_mk' hk_mono, LongRangeEdge.typeIdx_mk' hk_mono] at ht
    simp at ht
  have hinter_eq : E_short ∩ E_long = { ω | ∀ e ∈ S0 ∪ S1, ω e = true } := by
    ext ω
    rw [hEs_eq, hEl_eq]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    exact ⟨fun ⟨h0, h1⟩ e he ↦ he.elim (h0 e) (h1 e),
      fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩⟩
  have hEl_meas : MeasurableSet E_long := by
    rw [hEl_eq]
    have : { ω : LongRangeEdge d len → Bool | ∀ e ∈ S1, ω e = true } =
        ⋂ e ∈ S1, (fun ω ↦ ω e) ⁻¹' {true} := by ext ω; simp
    rw [this]
    exact Finset.measurableSet_biInter S1 fun e _ ↦
      measurable_pi_apply e (measurableSet_singleton _)
  have hp_short : (percMeasure d len prob).real E_short = (p : ℝ) ^ k := by
    simpa [E_short, len, twoEdgeLengths_def, prob, twoEdgeProb_def] using
      prob_ray_segment_open hd len hk_mono prob 0 hl a k
  have hp_long : (percMeasure d len prob).real E_long = (q : ℝ) ^ l := by
    simpa [E_long, len, twoEdgeLengths_def, prob, twoEdgeProb_def] using
      prob_ray_segment_open hd len hk_mono prob 1 (lt_trans hl hlk) a l
  have hp_inter : (percMeasure d len prob).real (E_short ∩ E_long) =
      (p : ℝ) ^ k * (q : ℝ) ^ l := by
    rw [hinter_eq, prob_finset_all_true len prob (S0 ∪ S1), Finset.prod_union hdisj]
    have hp0 : ∏ e ∈ S0, (prob e.typeIdx : ℝ) = (p : ℝ) ^ k := by
      rw [← prob_finset_all_true len prob S0, ← hEs_eq, hp_short]
    have hp1 : ∏ e ∈ S1, (prob e.typeIdx : ℝ) = (q : ℝ) ^ l := by
      rw [← prob_finset_all_true len prob S1, ← hEl_eq, hp_long]
    rw [hp0, hp1]
  have hpie := measureReal_union_add_inter (μ := percMeasure d len prob) (s := E_short) hEl_meas
  linarith

private theorem indepFun_measureReal_inter_mono {Ω α β : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure Ω} {f : Ω → α} {g : Ω → β} (hind : IndepFun f g μ)
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real (f ⁻¹' A ∩ g ⁻¹' B) = μ.real (f ⁻¹' A) * μ.real (g ⁻¹' B) := by
  simp only [Measure.real,
    (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind) A B hA hB,
    ENNReal.toReal_mul]

/-- **Supermultiplicative lower bound from Section 2.3 of `arXiv:2510.03922`**:
For any $d \ge 2$, $1 \le l < k$, and $p, q \in [0, 1]$,
$$p^k + q^l - p^k q^l \le \rho_Q(p, q)^{lk}.$$ -/
theorem rhoQ_ge_twoEdge_supermult (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (p q : unitInterval) :
    (p : ℝ) ^ k + (q : ℝ) ^ l - (p : ℝ) ^ k * (q : ℝ) ^ l ≤
      rhoQ (twoEdgeLengths l k) (twoEdgeProb p q) (km := k) ^ (l * k) := by
  let len := twoEdgeLengths l k
  let prob := twoEdgeProb p q
  have hk_mono : StrictMono len := by
    intro i j hij
    have hlen : len = ![l, k] := rfl
    rw [hlen]; fin_cases i <;> fin_cases j <;> simp_all
  have hk_pos : ∀ j : Fin 2, 0 < len j := fun j ↦ by
    have hlen : len = ![l, k] := rfl
    rw [hlen]; fin_cases j <;> simp [hl, Nat.zero_lt_of_lt hlk]
  have hk_le : ∀ j : Fin 2, len j ≤ k := fun j ↦ by
    have hlen : len = ![l, k] := rfl
    rw [hlen]; fin_cases j <;> simp [hlk.le]
  let c : ℝ := (p : ℝ) ^ k + (q : ℝ) ^ l - (p : ℝ) ^ k * (q : ℝ) ^ l
  have hc_nonneg : 0 ≤ c := by
    have hp0 : 0 ≤ (p : ℝ) ^ k := pow_nonneg p.2.1 k
    have hq0 : 0 ≤ (q : ℝ) ^ l := pow_nonneg q.2.1 l
    have hp1 : (p : ℝ) ^ k ≤ 1 := pow_le_one₀ p.2.1 p.2.2
    have hq1 : (q : ℝ) ^ l ≤ 1 := pow_le_one₀ q.2.1 q.2.2
    dsimp [c]
    nlinarith
  let blockCond : ℕ → (LongRangeEdge d len → Bool) → Prop := fun s ω ↦
    let a := s * (l * k)
    (∀ t < k,
      ω (LongRangeEdge.mk' (rayVertex d hd (a + t * l))
        (rayVertex d hd (a + (t + 1) * l)) 0
        ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
        (by simp only [rayVertex_length, len, twoEdgeLengths_def,
          Matrix.cons_val_zero]; ring)) = true) ∨
    (∀ t < l,
      ω (LongRangeEdge.mk' (rayVertex d hd (a + t * k))
        (rayVertex d hd (a + (t + 1) * k)) 1
        ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
        (by simp only [rayVertex_length, len, twoEdgeLengths_def, Matrix.cons_val_one,
          Matrix.cons_val_zero]; ring)) = true)
  have hblock_reach : ∀ (s : ℕ) (ω : LongRangeEdge d len → Bool), blockCond s ω →
      OpenPath len ω (rayVertex d hd (s * (l * k))) (rayVertex d hd ((s + 1) * (l * k))) := by
    intro s ω hω
    rcases hω with hs | hl_mem
    · have hwalk : ∀ t ≤ k, OpenPath len ω (rayVertex d hd (s * (l * k)))
          (rayVertex d hd (s * (l * k) + t * l)) := by
        intro t
        induction t with
        | zero =>
          intro _
          simpa using OpenPath.refl len ω (rayVertex d hd (s * (l * k)))
        | succ t' iht =>
          intro ht
          have hp1 := iht (Nat.le_of_succ_le ht)
          have he_open := hs t' (Nat.lt_of_succ_le ht)
          exact hp1.trans (OpenPath.single ⟨_, he_open⟩)
      have htot : s * (l * k) + k * l = (s + 1) * (l * k) := by ring
      simpa [htot] using hwalk k le_rfl
    · have hwalk : ∀ t ≤ l, OpenPath len ω (rayVertex d hd (s * (l * k)))
          (rayVertex d hd (s * (l * k) + t * k)) := by
        intro t
        induction t with
        | zero =>
          intro _
          simpa using OpenPath.refl len ω (rayVertex d hd (s * (l * k)))
        | succ t' iht =>
          intro ht
          have hp1 := iht (Nat.le_of_succ_le ht)
          have he_open := hl_mem t' (Nat.lt_of_succ_le ht)
          exact hp1.trans (OpenPath.single ⟨_, he_open⟩)
      have htot : s * (l * k) + l * k = (s + 1) * (l * k) := by ring
      simpa [htot] using hwalk l le_rfl
  have hBj_prob : ∀ r : ℕ,
      c ^ r ≤ (percMeasure d len prob).real { ω | ∀ s < r, blockCond s ω } := by
    intro r
    induction r with
    | zero =>
      have huniv : { ω : LongRangeEdge d len → Bool | ∀ s < 0, blockCond s ω } = Set.univ := by
        ext ω; simp
      rw [pow_zero, huniv, probReal_univ]
    | succ r ihr =>
      let S_pref : Set (LongRangeEdge d len) := { e | e.1.1.length < r * (l * k) }
      let S_curr : Set (LongRangeEdge d len) := { e | r * (l * k) ≤ e.1.1.length }
      have hdisj_sc : Disjoint S_pref S_curr := by
        rw [Set.disjoint_left]
        intro e h1 h2
        have h1' : e.1.1.length < r * (l * k) := h1
        have h2' : r * (l * k) ≤ e.1.1.length := h2
        omega
      have hind := ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure
        (edgeProbVec d len prob) hdisj_sc
      let Ev_pref : Set (LongRangeEdge d len → Bool) := { ω | ∀ s < r, blockCond s ω }
      let Ev_curr : Set (LongRangeEdge d len → Bool) := { ω | blockCond r ω }
      have hpref_bound : ∀ {s t : ℕ}, s < r → t < k →
          s * (l * k) + t * l < r * (l * k) := by
        intro s t hs ht
        have hs1 : (s + 1) * (l * k) ≤ r * (l * k) := Nat.mul_le_mul_right _ hs
        have ht1 : t * l < l * k := by nlinarith
        nlinarith
      have hpref_bound2 : ∀ {s t : ℕ}, s < r → t < l →
          s * (l * k) + t * k < r * (l * k) := by
        intro s t hs ht
        have hs1 : (s + 1) * (l * k) ≤ r * (l * k) := Nat.mul_le_mul_right _ hs
        have ht1 : t * k < l * k := by nlinarith
        nlinarith
      let U_pref_short : ℕ → ℕ → Set (S_pref → Bool) := fun s t ↦
        { η | ∃ (hs : s < r) (ht : t < k),
          η ⟨LongRangeEdge.mk' (rayVertex d hd (s * (l * k) + t * l))
            (rayVertex d hd (s * (l * k) + (t + 1) * l)) 0
            ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
            (by simp only [rayVertex_length, len, twoEdgeLengths_def,
              Matrix.cons_val_zero]; ring),
            by simp only [S_pref, Set.mem_ofPred_eq, LongRangeEdge.mk'_fst, rayVertex_length]
               exact hpref_bound hs ht⟩ = true }
      let U_pref_long : ℕ → ℕ → Set (S_pref → Bool) := fun s t ↦
        { η | ∃ (hs : s < r) (ht : t < l),
          η ⟨LongRangeEdge.mk' (rayVertex d hd (s * (l * k) + t * k))
            (rayVertex d hd (s * (l * k) + (t + 1) * k)) 1
            ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
            (by simp only [rayVertex_length, len, twoEdgeLengths_def, Matrix.cons_val_one,
              Matrix.cons_val_zero]; ring),
            by simp only [S_pref, Set.mem_ofPred_eq, LongRangeEdge.mk'_fst, rayVertex_length]
               exact hpref_bound2 hs ht⟩ = true }
      let U_pref : Set (S_pref → Bool) :=
        ⋂ s ∈ Finset.range r,
          (⋂ t ∈ Finset.range k, U_pref_short s t) ∪
          (⋂ t ∈ Finset.range l, U_pref_long s t)
      let U_curr_short : ℕ → Set (S_curr → Bool) := fun t ↦
        { η | η ⟨LongRangeEdge.mk' (rayVertex d hd (r * (l * k) + t * l))
            (rayVertex d hd (r * (l * k) + (t + 1) * l)) 0
            ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
            (by simp only [rayVertex_length, len, twoEdgeLengths_def,
              Matrix.cons_val_zero]; ring),
            by simp only [S_curr, Set.mem_ofPred_eq, LongRangeEdge.mk'_fst, rayVertex_length]
               exact Nat.le_add_right _ _⟩ = true }
      let U_curr_long : ℕ → Set (S_curr → Bool) := fun t ↦
        { η | η ⟨LongRangeEdge.mk' (rayVertex d hd (r * (l * k) + t * k))
            (rayVertex d hd (r * (l * k) + (t + 1) * k)) 1
            ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
            (by simp only [rayVertex_length, len, twoEdgeLengths_def, Matrix.cons_val_one,
              Matrix.cons_val_zero]; ring),
            by simp only [S_curr, Set.mem_ofPred_eq, LongRangeEdge.mk'_fst, rayVertex_length]
               exact Nat.le_add_right _ _⟩ = true }
      let U_curr : Set (S_curr → Bool) :=
        (⋂ t ∈ Finset.range k, U_curr_short t) ∪
        (⋂ t ∈ Finset.range l, U_curr_long t)
      have hEv_pref_eq : Ev_pref = S_pref.domRestrict ⁻¹' U_pref := by
        ext ω
        simp only [Ev_pref, U_pref, U_pref_short, U_pref_long, blockCond,
          Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter, Finset.mem_range,
          Set.mem_union, Set.domRestrict_apply]
        refine forall₂_congr fun s hs ↦ or_congr ?_ ?_
        · constructor
          · intro h t ht; exact ⟨hs, ht, h t ht⟩
          · rintro h t ht; exact (h t ht).2.2
        · constructor
          · intro h t ht; exact ⟨hs, ht, h t ht⟩
          · rintro h t ht; exact (h t ht).2.2
      have hEv_curr_eq : Ev_curr = S_curr.domRestrict ⁻¹' U_curr := by
        ext ω
        simp only [Ev_curr, U_curr, U_curr_short, U_curr_long, blockCond,
          Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union, Set.mem_iInter,
          Finset.mem_range, Set.domRestrict_apply]
      have hEv_succ_eq : { ω : LongRangeEdge d len → Bool | ∀ s < r + 1, blockCond s ω } =
          Ev_pref ∩ Ev_curr := by
        ext ω
        simp only [Ev_pref, Ev_curr, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          exact ⟨fun s hs ↦ h s (Nat.lt_succ_of_lt hs), h r (Nat.lt_succ_self r)⟩
        · rintro ⟨hp, hc_r⟩ s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact hp s hlt
          · exact hc_r
      have hUp_meas : MeasurableSet U_pref := by
        refine Finset.measurableSet_biInter (Finset.range r) fun s _ ↦ MeasurableSet.union ?_ ?_
        · refine Finset.measurableSet_biInter (Finset.range k) fun t _ ↦ ?_
          by_cases hs : s < r
          · by_cases ht : t < k
            · let e_st : S_pref :=
                ⟨LongRangeEdge.mk' (rayVertex d hd (s * (l * k) + t * l))
                  (rayVertex d hd (s * (l * k) + (t + 1) * l)) 0
                  ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
                  (by simp only [rayVertex_length, len, twoEdgeLengths_def,
                    Matrix.cons_val_zero]; ring),
                  by simp only [S_pref, Set.mem_ofPred_eq, LongRangeEdge.mk'_fst,
                       rayVertex_length]
                     exact hpref_bound hs ht⟩
              have heq : U_pref_short s t = (fun η : S_pref → Bool ↦ η e_st) ⁻¹' {true} := by
                ext η
                simp [U_pref_short, e_st, hs, ht]
              rw [heq]
              exact (@measurable_pi_apply S_pref (fun _ ↦ Bool) _ e_st)
                (measurableSet_singleton true)
            · have heq : U_pref_short s t = ∅ := by
                ext η; simp [U_pref_short, ht]
              rw [heq]; exact MeasurableSet.empty
          · have heq : U_pref_short s t = ∅ := by
              ext η; simp [U_pref_short, hs]
            rw [heq]; exact MeasurableSet.empty
        · refine Finset.measurableSet_biInter (Finset.range l) fun t _ ↦ ?_
          by_cases hs : s < r
          · by_cases ht : t < l
            · let e_st : S_pref :=
                ⟨LongRangeEdge.mk' (rayVertex d hd (s * (l * k) + t * k))
                  (rayVertex d hd (s * (l * k) + (t + 1) * k)) 1
                  ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
                  (by simp only [rayVertex_length, len, twoEdgeLengths_def, Matrix.cons_val_one,
                    Matrix.cons_val_zero]; ring),
                  by simp only [S_pref, Set.mem_ofPred_eq, LongRangeEdge.mk'_fst,
                       rayVertex_length]
                     exact hpref_bound2 hs ht⟩
              have heq : U_pref_long s t = (fun η : S_pref → Bool ↦ η e_st) ⁻¹' {true} := by
                ext η
                simp [U_pref_long, e_st, hs, ht]
              rw [heq]
              exact (@measurable_pi_apply S_pref (fun _ ↦ Bool) _ e_st)
                (measurableSet_singleton true)
            · have heq : U_pref_long s t = ∅ := by
                ext η; simp [U_pref_long, ht]
              rw [heq]; exact MeasurableSet.empty
          · have heq : U_pref_long s t = ∅ := by
              ext η; simp [U_pref_long, hs]
            rw [heq]; exact MeasurableSet.empty
      have hUc_meas : MeasurableSet U_curr := by
        refine MeasurableSet.union ?_ ?_
        · refine Finset.measurableSet_biInter (Finset.range k) fun t _ ↦ ?_
          exact (@measurable_pi_apply S_curr (fun _ ↦ Bool) _ _) (measurableSet_singleton true)
        · refine Finset.measurableSet_biInter (Finset.range l) fun t _ ↦ ?_
          exact (@measurable_pi_apply S_curr (fun _ ↦ Bool) _ _) (measurableSet_singleton true)
      have hprob_split : (percMeasure d len prob).real (Ev_pref ∩ Ev_curr) =
          (percMeasure d len prob).real Ev_pref * (percMeasure d len prob).real Ev_curr := by
        rw [hEv_pref_eq, hEv_curr_eq]
        exact indepFun_measureReal_inter_mono hind hUp_meas hUc_meas
      have hEc_val : (percMeasure d len prob).real Ev_curr = c :=
        prob_twoEdge_block_open hd hl hlk p q r
      rw [hEv_succ_eq, hprob_split, hEc_val, pow_succ]
      exact mul_le_mul_of_nonneg_right ihr hc_nonneg
  have hu_ge : ∀ j : ℕ, c ^ j ≤ rayReachProb d hd len prob (j * (l * k)) := by
    intro j
    have hsub_tail : { ω : LongRangeEdge d len → Bool | ∀ s < j, blockCond s ω } ⊆
        rayTailEvent d hd len (j * (l * k)) := by
      intro ω hω
      have hwalk_s : ∀ s ≤ j, OpenPath len ω (rootVertex d) (rayVertex d hd (s * (l * k))) := by
        intro s
        induction s with
        | zero =>
          intro _
          simpa [rayVertex_zero] using OpenPath.refl len ω (rootVertex d)
        | succ s' ihs =>
          intro hs
          have hp1 := ihs (Nat.le_of_succ_le hs)
          have hstep := hblock_reach s' ω (hω s' (Nat.lt_of_succ_le hs))
          exact hp1.trans hstep
      exact ⟨j * (l * k), le_rfl, hwalk_s j le_rfl⟩
    exact (hBj_prob j).trans (measureReal_mono hsub_tail (measure_ne_top _ _))
  have hlk_pos : 0 < l * k := Nat.mul_pos hl (Nat.zero_lt_of_lt hlk)
  have hk_pos_nat : 0 < k := Nat.zero_lt_of_lt hlk
  let seq : ℕ → ℝ := fun j ↦
    rayReachProb d hd len prob (j * (l * k)) ^ (((j * (l * k) : ℕ) : ℝ)⁻¹)
  have hlim_seq : Tendsto seq atTop (𝓝 (rhoQ len prob (km := k))) :=
    (tendsto_rayReachProb_rpow d hd len hk_mono hk_pos hk_le prob hk_pos_nat).comp
      (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦
        Nat.le_trans hj (Nat.le_mul_of_pos_right j hlk_pos)⟩)
  have hlim_pow : Tendsto (fun j ↦ seq j ^ (l * k)) atTop
      (𝓝 (rhoQ len prob (km := k) ^ (l * k))) :=
    hlim_seq.pow (l * k)
  refine ge_of_tendsto hlim_pow ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj_pos : 0 < j := hj
  have hjlk_pos : (0 : ℝ) < ((j * (l * k) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hj_pos hlk_pos)
  have hbase : c ^ j ≤ rayReachProb d hd len prob (j * (l * k)) := hu_ge j
  have h1 : (c ^ j) ^ (((j * (l * k) : ℕ) : ℝ)⁻¹) ≤ seq j :=
    Real.rpow_le_rpow (pow_nonneg hc_nonneg j) hbase (inv_nonneg.mpr hjlk_pos.le)
  have h2 : ((c ^ j) ^ (((j * (l * k) : ℕ) : ℝ)⁻¹)) ^ (l * k) ≤ seq j ^ (l * k) :=
    pow_le_pow_left₀ (Real.rpow_nonneg (pow_nonneg hc_nonneg j) _) h1 (l * k)
  have hsimp : ((c ^ j) ^ (((j * (l * k) : ℕ) : ℝ)⁻¹)) ^ (l * k) = c := by
    rw [← Real.rpow_natCast c j, ← Real.rpow_mul hc_nonneg,
      ← Real.rpow_natCast _ (l * k), ← Real.rpow_mul hc_nonneg]
    have hne_j : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj_pos.ne'
    have hne_lk : ((l * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlk_pos.ne'
    have hexp : (j : ℝ) * (((j * (l * k) : ℕ) : ℝ)⁻¹) * ((l * k : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_mul]
      field_simp [hne_j, hne_lk]
    rw [hexp, Real.rpow_one]
  rwa [hsimp] at h2

/-- **Lemma `lemma:sillybound` (part 1) of `arXiv:2510.03922`**:
For every $d \ge 2$, $1 \le l < k$, and $q > 0$,
$$p_c(q) < d^{-l}.$$ -/
theorem pc_lt_inv_d_pow (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (q : unitInterval) (hq : 0 < (q : ℝ)) :
    pc d l k q < 1 / (d : ℝ) ^ l := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hdl_gt1 : (1 : ℝ) < (d : ℝ) ^ l := one_lt_pow₀ hd_gt1 hl.ne'
  have hinv_dl_lt1 : 1 / (d : ℝ) ^ l < 1 := (div_lt_one (pow_pos hd_pos l)).mpr hdl_gt1
  have hinv_dl_pos : 0 < 1 / (d : ℝ) ^ l := div_pos zero_lt_one (pow_pos hd_pos l)
  let pinv : unitInterval := ⟨1 / (d : ℝ) ^ l, hinv_dl_pos.le, hinv_dl_lt1.le⟩
  have hk_pos_nat : 0 < k := Nat.zero_lt_of_lt hlk
  have hk_mono : StrictMono (twoEdgeLengths l k) := by
    intro i j hij
    have hlen : twoEdgeLengths l k = ![l, k] := rfl
    rw [hlen]; fin_cases i <;> fin_cases j <;> simp_all
  have hk_pos : ∀ j : Fin 2, 0 < twoEdgeLengths l k j := fun j ↦ by
    have hlen : twoEdgeLengths l k = ![l, k] := rfl
    rw [hlen]; fin_cases j <;> simp [hl, hk_pos_nat]
  have hk_le : ∀ j : Fin 2, twoEdgeLengths l k j ≤ k := fun j ↦ by
    have hlen : twoEdgeLengths l k = ![l, k] := rfl
    rw [hlen]; fin_cases j <;> simp [hlk.le]
  have hrho_gt : 1 / (d : ℝ) < rhoQ (twoEdgeLengths l k) (twoEdgeProb pinv q) (km := k) := by
    have hsup := rhoQ_ge_twoEdge_supermult d hd hl hlk pinv q
    have hql_pos : 0 < (q : ℝ) ^ l := pow_pos hq l
    have hpk_lt1 : (pinv : ℝ) ^ k < 1 := pow_lt_one₀ pinv.2.1 hinv_dl_lt1 (by omega)
    have hpk_eq : (pinv : ℝ) ^ k = (1 / (d : ℝ)) ^ (l * k) := by
      dsimp [pinv]
      rw [one_div, inv_pow, ← pow_mul, one_div, inv_pow]
    have hstrict : (1 / (d : ℝ)) ^ (l * k) <
        (pinv : ℝ) ^ k + (q : ℝ) ^ l - (pinv : ℝ) ^ k * (q : ℝ) ^ l := by
      rw [hpk_eq]
      nlinarith
    have hpow_lt : (1 / (d : ℝ)) ^ (l * k) <
        rhoQ (twoEdgeLengths l k) (twoEdgeProb pinv q) (km := k) ^ (l * k) :=
      lt_of_lt_of_le hstrict hsup
    by_contra hle
    push Not at hle
    have hpow_le : rhoQ (twoEdgeLengths l k) (twoEdgeProb pinv q) (km := k) ^ (l * k) ≤
        (1 / (d : ℝ)) ^ (l * k) :=
      pow_le_pow_left₀ (rhoQ_nonneg _ _) hle (l * k)
    linarith
  have hcont : Continuous (fun p : unitInterval ↦
      rhoQ (twoEdgeLengths l k) (twoEdgeProb p q) (km := k)) := by
    refine (continuous_rhoQ (twoEdgeLengths l k) hk_pos_nat).comp ?_
    refine continuous_pi fun j ↦ ?_
    fin_cases j
    · exact continuous_id
    · exact continuous_const
  have hopen : IsOpen { p : unitInterval |
      1 / (d : ℝ) < rhoQ (twoEdgeLengths l k) (twoEdgeProb p q) (km := k) } :=
    isOpen_lt continuous_const hcont
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen pinv hrho_gt
  let p0_val : ℝ := max 0 ((1 / (d : ℝ) ^ l) - ε / 2)
  have hp0_lt : p0_val < 1 / (d : ℝ) ^ l := max_lt hinv_dl_pos (by linarith)
  have hp0_le1 : p0_val ≤ 1 := hp0_lt.le.trans hinv_dl_lt1.le
  let p0 : unitInterval := ⟨p0_val, le_max_left _ _, hp0_le1⟩
  have hdist : dist p0 pinv < ε := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    dsimp [p0, pinv, p0_val]
    constructor
    · have : (1 / (d : ℝ) ^ l) - ε / 2 ≤ max 0 ((1 / (d : ℝ) ^ l) - ε / 2) := le_max_right _ _
      linarith
    · linarith
  have hrho_p0 : (d : ℝ)⁻¹ < rhoQ (twoEdgeLengths l k) (twoEdgeProb p0 q) (km := k) := by
    simpa [one_div] using hball hdist
  have htheta_p0 : 0 < thetaTwo d l k p0 q :=
    theta_pos_of_inv_d_lt_rhoQ d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
      (twoEdgeProb p0 q) hk_pos_nat hrho_p0
  have hpc_le : pc d l k q ≤ (p0 : ℝ) := by
    by_cases hp0_zero : (p0 : ℝ) = 0
    · have hp0_eq0 : p0 = 0 := Subtype.ext hp0_zero
      rw [hp0_eq0] at htheta_p0
      have hpc0 : pc d l k q = 0 := by
        refine le_antisymm ?_ (pc_nonneg d l k q)
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let x : ℝ := min δ (1 / 2)
        have hx0 : 0 < x := lt_min hδ (by norm_num)
        have hx1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        have hx_le : (0 : unitInterval) ≤ Set.projIcc 0 1 zero_le_one x :=
          Subtype.coe_le_coe.mp
            (by rw [Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩]; exact hx0.le)
        have htx : 0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one x) q :=
          lt_of_lt_of_le htheta_p0 (thetaTwo_mono d l k hx_le le_rfl)
        have hmem : x ∈ { r : ℝ | 0 < r ∧ r < 1 ∧
            0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one r) q } := ⟨hx0, hx1, htx⟩
        have hbdd : BddBelow { r : ℝ | 0 < r ∧ r < 1 ∧
            0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one r) q } := ⟨0, fun _ hr ↦ hr.1.le⟩
        exact (csInf_le hbdd hmem).trans ((min_le_left _ _).trans (by linarith))
      exact hpc0.le.trans_eq hp0_zero.symm
    · have hp0_pos : 0 < (p0 : ℝ) := lt_of_le_of_ne p0.2.1 (Ne.symm hp0_zero)
      refine csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ ?_
      refine ⟨hp0_pos, hp0_lt.trans hinv_dl_lt1, ?_⟩
      simpa [Set.projIcc_of_mem zero_le_one p0.2] using htheta_p0
  exact lt_of_le_of_lt hpc_le hp0_lt

/-- **Lemma `lemma:sillybound` (part 2) of `arXiv:2510.03922`**:
For every $d \ge 2$, $1 \le l < k$, and $p > 0$,
$$q_c(p) < d^{-k}.$$ -/
theorem qc_lt_inv_d_pow (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (p : unitInterval) (hp : 0 < (p : ℝ)) :
    qc d l k p < 1 / (d : ℝ) ^ k := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hk_pos_nat : 0 < k := Nat.zero_lt_of_lt hlk
  have hdk_gt1 : (1 : ℝ) < (d : ℝ) ^ k := one_lt_pow₀ hd_gt1 hk_pos_nat.ne'
  have hinv_dk_lt1 : 1 / (d : ℝ) ^ k < 1 := (div_lt_one (pow_pos hd_pos k)).mpr hdk_gt1
  have hinv_dk_pos : 0 < 1 / (d : ℝ) ^ k := div_pos zero_lt_one (pow_pos hd_pos k)
  let qinv : unitInterval := ⟨1 / (d : ℝ) ^ k, hinv_dk_pos.le, hinv_dk_lt1.le⟩
  have hk_mono : StrictMono (twoEdgeLengths l k) := by
    intro i j hij
    have hlen : twoEdgeLengths l k = ![l, k] := rfl
    rw [hlen]; fin_cases i <;> fin_cases j <;> simp_all
  have hk_pos : ∀ j : Fin 2, 0 < twoEdgeLengths l k j := fun j ↦ by
    have hlen : twoEdgeLengths l k = ![l, k] := rfl
    rw [hlen]; fin_cases j <;> simp [hl, hk_pos_nat]
  have hk_le : ∀ j : Fin 2, twoEdgeLengths l k j ≤ k := fun j ↦ by
    have hlen : twoEdgeLengths l k = ![l, k] := rfl
    rw [hlen]; fin_cases j <;> simp [hlk.le]
  have hrho_gt : 1 / (d : ℝ) < rhoQ (twoEdgeLengths l k) (twoEdgeProb p qinv) (km := k) := by
    have hsup := rhoQ_ge_twoEdge_supermult d hd hl hlk p qinv
    have hpk_pos : 0 < (p : ℝ) ^ k := pow_pos hp k
    have hql_lt1 : (qinv : ℝ) ^ l < 1 := pow_lt_one₀ qinv.2.1 hinv_dk_lt1 hl.ne'
    have hql_eq : (qinv : ℝ) ^ l = (1 / (d : ℝ)) ^ (l * k) := by
      dsimp [qinv]
      rw [one_div, inv_pow, ← pow_mul, mul_comm k l, one_div, inv_pow]
    have hstrict : (1 / (d : ℝ)) ^ (l * k) <
        (p : ℝ) ^ k + (qinv : ℝ) ^ l - (p : ℝ) ^ k * (qinv : ℝ) ^ l := by
      rw [hql_eq]
      nlinarith
    have hpow_lt : (1 / (d : ℝ)) ^ (l * k) <
        rhoQ (twoEdgeLengths l k) (twoEdgeProb p qinv) (km := k) ^ (l * k) :=
      lt_of_lt_of_le hstrict hsup
    by_contra hle
    push Not at hle
    have hpow_le : rhoQ (twoEdgeLengths l k) (twoEdgeProb p qinv) (km := k) ^ (l * k) ≤
        (1 / (d : ℝ)) ^ (l * k) :=
      pow_le_pow_left₀ (rhoQ_nonneg _ _) hle (l * k)
    linarith
  have hcont : Continuous (fun q : unitInterval ↦
      rhoQ (twoEdgeLengths l k) (twoEdgeProb p q) (km := k)) := by
    refine (continuous_rhoQ (twoEdgeLengths l k) hk_pos_nat).comp ?_
    refine continuous_pi fun j ↦ ?_
    fin_cases j
    · exact continuous_const
    · exact continuous_id
  have hopen : IsOpen { q : unitInterval |
      1 / (d : ℝ) < rhoQ (twoEdgeLengths l k) (twoEdgeProb p q) (km := k) } :=
    isOpen_lt continuous_const hcont
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen qinv hrho_gt
  let q0_val : ℝ := max 0 ((1 / (d : ℝ) ^ k) - ε / 2)
  have hq0_lt : q0_val < 1 / (d : ℝ) ^ k := max_lt hinv_dk_pos (by linarith)
  have hq0_le1 : q0_val ≤ 1 := hq0_lt.le.trans hinv_dk_lt1.le
  let q0 : unitInterval := ⟨q0_val, le_max_left _ _, hq0_le1⟩
  have hdist : dist q0 qinv < ε := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    dsimp [q0, qinv, q0_val]
    constructor
    · have : (1 / (d : ℝ) ^ k) - ε / 2 ≤ max 0 ((1 / (d : ℝ) ^ k) - ε / 2) := le_max_right _ _
      linarith
    · linarith
  have hrho_q0 : (d : ℝ)⁻¹ < rhoQ (twoEdgeLengths l k) (twoEdgeProb p q0) (km := k) := by
    simpa [one_div] using hball hdist
  have htheta_q0 : 0 < thetaTwo d l k p q0 :=
    theta_pos_of_inv_d_lt_rhoQ d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
      (twoEdgeProb p q0) hk_pos_nat hrho_q0
  have hqc_le : qc d l k p ≤ (q0 : ℝ) := by
    by_cases hq0_zero : (q0 : ℝ) = 0
    · have hq0_eq0 : q0 = 0 := Subtype.ext hq0_zero
      rw [hq0_eq0] at htheta_q0
      have hqc0 : qc d l k p = 0 := by
        refine le_antisymm ?_ (qc_nonneg d l k p)
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let x : ℝ := min δ (1 / 2)
        have hx0 : 0 < x := lt_min hδ (by norm_num)
        have hx1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        have hx_le : (0 : unitInterval) ≤ Set.projIcc 0 1 zero_le_one x :=
          Subtype.coe_le_coe.mp
            (by rw [Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩]; exact hx0.le)
        have htx : 0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one x) :=
          lt_of_lt_of_le htheta_q0 (thetaTwo_mono d l k le_rfl hx_le)
        have hmem : x ∈ { r : ℝ | 0 < r ∧ r < 1 ∧
            0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one r) } := ⟨hx0, hx1, htx⟩
        have hbdd : BddBelow { r : ℝ | 0 < r ∧ r < 1 ∧
            0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one r) } := ⟨0, fun _ hr ↦ hr.1.le⟩
        exact (csInf_le hbdd hmem).trans ((min_le_left _ _).trans (by linarith))
      exact hqc0.le.trans_eq hq0_zero.symm
    · have hq0_pos : 0 < (q0 : ℝ) := lt_of_le_of_ne q0.2.1 (Ne.symm hq0_zero)
      refine csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ ?_
      refine ⟨hq0_pos, hq0_lt.trans hinv_dk_lt1, ?_⟩
      simpa [Set.projIcc_of_mem zero_le_one q0.2] using htheta_q0
  exact lt_of_le_of_lt hqc_le hq0_lt

end SillyBound

/-! ### 2. Axis spectral radii (`lemma:pczero`) and critical-curve properties -/

section AxisSpectralRadius

private theorem rayReachProb_twoEdge_single_type (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) {prob : Fin 2 → unitInterval} {j₀ j₁ : Fin 2} (hne : j₀ ≠ j₁)
    (hzero : (prob j₀ : ℝ) = 0) (n : ℕ) :
    let len := twoEdgeLengths l k
    rayReachProb d hd len prob n = (prob j₁ : ℝ) ^ ((n + len j₁ - 1) / len j₁) := by
  intro len
  have hk_mono : StrictMono len := by
    intro a b hab
    have hlen : len = ![l, k] := rfl
    rw [hlen]; fin_cases a <;> fin_cases b <;> simp_all
  have hj1_pos : 0 < len j₁ := by
    have hlen : len = ![l, k] := rfl
    rw [hlen]; fin_cases j₁ <;> simp [hl, lt_trans hl hlk]
  by_cases hn0 : n = 0
  · subst hn0
    have hdiv : (0 + len j₁ - 1) / len j₁ = 0 := Nat.div_eq_of_lt (by omega)
    rw [rayReachProb_zero, hdiv, pow_zero]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let s : ℕ := (n + len j₁ - 1) / len j₁
    have hs_pos : 0 < s := Nat.div_pos (by omega) hj1_pos
    have hs_ge : n ≤ s * len j₁ := by
      have hdiv := Nat.lt_div_mul_add hj1_pos (a := n + len j₁ - 1)
      change n + len j₁ - 1 < s * len j₁ + len j₁ at hdiv
      omega
    have hs_lt : (s - 1) * len j₁ < n := by
      have hdiv := Nat.div_mul_le_self (n + len j₁ - 1) (len j₁)
      change s * len j₁ ≤ n + len j₁ - 1 at hdiv
      have hs_add : s - 1 + 1 = s := Nat.sub_add_cancel hs_pos
      have hs1 : (s - 1) * len j₁ + len j₁ = s * len j₁ := by
        calc (s - 1) * len j₁ + len j₁ = (s - 1 + 1) * len j₁ := by ring
          _ = s * len j₁ := by rw [hs_add]
      omega
    have hlb : (prob j₁ : ℝ) ^ s ≤ rayReachProb d hd len prob n :=
      (rayReachProb_mul_ge_pow d hd len hk_mono prob j₁ s).trans
        (rayReachProb_antitone d hd len prob hs_ge)
    let badEdge : ℕ → LongRangeEdge d len := fun a ↦
      LongRangeEdge.mk' (rayVertex d hd a) (rayVertex d hd (a + len j₀)) j₀
        ((rayVertex_isPrefix_iff d hd _ _).mpr (Nat.le_add_right a _))
        (by simp only [rayVertex_length])
    let badEv : Set (LongRangeEdge d len → Bool) :=
      ⋃ a ∈ Finset.range n, { ω | ω (badEdge a) = true }
    have hbad_prob : (percMeasure d len prob).real badEv = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      calc (percMeasure d len prob).real badEv
          ≤ ∑ a ∈ Finset.range n,
              (percMeasure d len prob).real { ω | ω (badEdge a) = true } :=
              measureReal_biUnion_finset_le _ _
        _ = ∑ a ∈ Finset.range n, (0 : ℝ) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hsing := prob_finset_all_true len prob {badEdge a}
              have hset : { ω : LongRangeEdge d len → Bool | ω (badEdge a) = true } =
                  { ω | ∀ e ∈ ({badEdge a} : Finset _), ω e = true } := by
                ext ω; simp
              rw [hset, hsing, Finset.prod_singleton]
              have ht : (badEdge a).typeIdx = j₀ := LongRangeEdge.typeIdx_mk' hk_mono _ _ j₀ _ _
              rw [ht, hzero]
        _ = 0 := Finset.sum_const_zero
    let stepEdge : ℕ → LongRangeEdge d len := fun t ↦
      LongRangeEdge.mk' (rayVertex d hd (t * len j₁)) (rayVertex d hd ((t + 1) * len j₁)) j₁
        ((rayVertex_isPrefix_iff d hd _ _).mpr (by nlinarith))
        (by simp only [rayVertex_length, Nat.succ_mul])
    let goodEv : Set (LongRangeEdge d len → Bool) :=
      { ω | ∀ t < s, ω (stepEdge t) = true }
    have hsub : rayTailEvent d hd len n \ badEv ⊆ goodEv := by
      rintro ω ⟨⟨r, hrn, hpath⟩, hnobad⟩
      have hnotbad : ∀ a < n, ω (badEdge a) = false := by
        intro a ha
        have hnot : ω ∉ { ω' : LongRangeEdge d len → Bool | ω' (badEdge a) = true } :=
          fun hm ↦ hnobad (Set.mem_biUnion (Finset.mem_range.mpr ha) hm)
        cases hval : ω (badEdge a) <;> simp [hval] at hnot ⊢
      have hreach : ∀ v : TreeVertex d, v <+: rayVertex d hd r →
          OpenPath len ω (rootVertex d) v →
          (n ≤ v.length ∨ ∃ t : ℕ, v = rayVertex d hd (t * len j₁)) ∧
            ∀ i : ℕ, i * len j₁ < min v.length n → ω (stepEdge i) = true := by
        intro v hv_pref hp
        induction hp with
        | refl =>
          refine ⟨Or.inr ⟨0, by simp [rayVertex_zero]⟩, fun i hi ↦ ?_⟩
          simp only [rootVertex_length, Nat.zero_min] at hi
          exact (Nat.not_lt_zero _ hi).elim
        | @tail b c hbc hstep ih =>
          have hb_pref : b <+: rayVertex d hd r := hstep.isPrefix.trans hv_pref
          obtain ⟨hb_reach, hchain⟩ := ih hb_pref
          rcases hstep with ⟨⟨j, hpref_bc, hlen_bc⟩, hopen⟩
          have hc_eq : c = rayVertex d hd c.length := eq_rayVertex_of_isPrefix hd hv_pref
          by_cases hbn : n ≤ b.length
          · have hcn : n ≤ c.length := le_trans hbn hpref_bc.length_le
            have hmin_eq : min c.length n = min b.length n := by omega
            refine ⟨Or.inl hcn, fun i hi ↦ ?_⟩
            rw [hmin_eq] at hi
            exact hchain i hi
          · push Not at hbn
            have hb_lt_n : b.length < n := hbn
            rcases hb_reach with hbn' | ⟨t, hbt⟩
            · exact absurd hbn' (not_le_of_gt hb_lt_n)
            · have hblen : b.length = t * len j₁ := by rw [hbt, rayVertex_length]
              have hj_eq : j = j₁ := by
                by_contra hjne
                have hj0 : j = j₀ := by
                  fin_cases j <;> fin_cases j₀ <;> fin_cases j₁ <;> simp at hne hjne ⊢
                have he_eq : (⟨(b, c), ⟨j, hpref_bc, hlen_bc⟩⟩ : LongRangeEdge d len) =
                    badEdge b.length := by
                  apply Subtype.ext
                  ext1
                  · change b = rayVertex d hd b.length
                    rw [hbt]
                    exact congrArg (rayVertex d hd) (rayVertex_length d hd (t * len j₁)).symm
                  · change c = rayVertex d hd (b.length + len j₀)
                    rw [hc_eq, hlen_bc, hj0]
                rw [he_eq] at hopen
                have hf := hnotbad b.length hb_lt_n
                rw [hf] at hopen
                exact Bool.false_ne_true hopen
              have hclen : c.length = (t + 1) * len j₁ := by
                rw [hlen_bc, hj_eq, hblen, Nat.succ_mul]
              refine ⟨Or.inr ⟨t + 1, by rw [hc_eq, hclen]⟩, fun i hi ↦ ?_⟩
              have hi_lt : i * len j₁ < (t + 1) * len j₁ := lt_of_lt_of_le hi (by rw [hclen]; omega)
              have hi_le : i ≤ t := by
                by_contra hnot
                push Not at hnot
                have : (t + 1) * len j₁ ≤ i * len j₁ := Nat.mul_le_mul_right _ hnot
                omega
              rcases lt_or_eq_of_le hi_le with hlt | hi_eq
              · apply hchain i
                have : i * len j₁ < t * len j₁ := Nat.mul_lt_mul_of_pos_right hlt hj1_pos
                omega
              · subst hi_eq
                have he_eq : (⟨(b, c), ⟨j, hpref_bc, hlen_bc⟩⟩ : LongRangeEdge d len) =
                    stepEdge i := by
                  apply Subtype.ext
                  ext1
                  · exact hbt
                  · change c = rayVertex d hd ((i + 1) * len j₁)
                    rw [hc_eq, hclen]
                rwa [← he_eq]
      have hres := hreach (rayVertex d hd r) List.prefix_rfl hpath
      intro t ht
      apply hres.2 t
      have ht_le : t ≤ s - 1 := by omega
      have hmul_le : t * len j₁ ≤ (s - 1) * len j₁ := Nat.mul_le_mul_right _ ht_le
      have hlen_r : (rayVertex d hd r).length = r := rayVertex_length d hd r
      omega
    have hgood_prob : (percMeasure d len prob).real goodEv = (prob j₁ : ℝ) ^ s := by
      simpa [goodEv, stepEdge] using prob_ray_segment_open hd len hk_mono prob j₁ hj1_pos 0 s
    have hbad_meas : MeasurableSet badEv :=
      Finset.measurableSet_biUnion (Finset.range n) fun a _ ↦
        (@measurable_pi_apply (LongRangeEdge d len) (fun _ ↦ Bool) _ (badEdge a))
          (measurableSet_singleton true)
    have htail_le : rayReachProb d hd len prob n ≤
        (percMeasure d len prob).real (rayTailEvent d hd len n \ badEv) +
          (percMeasure d len prob).real badEv := by
      have hsub_u : rayTailEvent d hd len n ⊆ (rayTailEvent d hd len n \ badEv) ∪ badEv :=
        fun ω hω ↦ by by_cases hb : ω ∈ badEv <;> [exact Or.inr hb; exact Or.inl ⟨hω, hb⟩]
      calc rayReachProb d hd len prob n
          ≤ (percMeasure d len prob).real ((rayTailEvent d hd len n \ badEv) ∪ badEv) :=
              measureReal_mono hsub_u (measure_ne_top _ _)
        _ ≤ (percMeasure d len prob).real (rayTailEvent d hd len n \ badEv) +
              (percMeasure d len prob).real badEv := measureReal_union_le _ _
    have hub : rayReachProb d hd len prob n ≤ (prob j₁ : ℝ) ^ s := by
      calc rayReachProb d hd len prob n
          ≤ (percMeasure d len prob).real (rayTailEvent d hd len n \ badEv) +
              (percMeasure d len prob).real badEv := htail_le
        _ = (percMeasure d len prob).real (rayTailEvent d hd len n \ badEv) := by
              rw [hbad_prob, add_zero]
        _ ≤ (percMeasure d len prob).real goodEv := measureReal_mono hsub (measure_ne_top _ _)
        _ = (prob j₁ : ℝ) ^ s := hgood_prob
    exact le_antisymm hub hlb

/-- **Lemma `lemma:pczero` (part 1) of `arXiv:2510.03922`**:
For $d \ge 2$, $1 \le l < k$, and $p \in [0, 1]$,
$$\rho_Q(p, 0) = p^{1/l}.$$ -/
theorem rhoQ_twoEdge_q_zero (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (p : unitInterval) :
    rhoQ (twoEdgeLengths l k) (twoEdgeProb p 0) (km := k) = (p : ℝ) ^ ((l : ℝ)⁻¹) := by
  let len := twoEdgeLengths l k
  let prob := twoEdgeProb p 0
  have hk_mono : StrictMono len := by
    intro a b hab
    have hlen : len = ![l, k] := rfl
    rw [hlen]; fin_cases a <;> fin_cases b <;> simp_all
  have hk_pos : ∀ j : Fin 2, 0 < len j := fun j ↦ by
    have hlen : len = ![l, k] := rfl
    rw [hlen]; fin_cases j <;> simp [hl, lt_trans hl hlk]
  have hk_le : ∀ j : Fin 2, len j ≤ k := fun j ↦ by
    have hlen : len = ![l, k] := rfl
    rw [hlen]; fin_cases j <;> simp [hlk.le]
  have hlim := tendsto_rayReachProb_rpow d hd len hk_mono hk_pos hk_le prob (lt_trans hl hlk)
  have hsub : Tendsto (fun j : ℕ ↦ (rayReachProb d hd len prob ((j + 1) * l)) ^
      ((((j + 1) * l : ℕ) : ℝ)⁻¹)) atTop (𝓝 (rhoQ len prob (km := k))) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦
      Nat.le_trans hj (Nat.le_trans (Nat.le_succ j) (Nat.le_mul_of_pos_right _ hl))⟩)
  have heq : (fun j : ℕ ↦ (rayReachProb d hd len prob ((j + 1) * l)) ^
      ((((j + 1) * l : ℕ) : ℝ)⁻¹)) = fun _ ↦ (p : ℝ) ^ ((l : ℝ)⁻¹) := by
    ext j
    have hzero : (prob 1 : ℝ) = 0 := rfl
    have hne10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    have hu := rayReachProb_twoEdge_single_type d hd hl hlk hne10 hzero ((j + 1) * l)
    have hlen0 : twoEdgeLengths l k 0 = l := rfl
    have hprob0 : prob 0 = p := rfl
    have hdiv : ((j + 1) * l + l - 1) / l = j + 1 := by
      have h1 : (j + 1) * l ≤ (j + 1) * l + l - 1 := by omega
      have h2 : (j + 1) * l + l - 1 < (j + 1 + 1) * l := by
        have hmul : (j + 1 + 1) * l = (j + 1) * l + l := Nat.succ_mul (j + 1) l
        omega
      exact Nat.div_eq_of_lt_le h1 h2
    rw [hu]
    change ((prob 0 : ℝ) ^ (((j + 1) * l + twoEdgeLengths l k 0 - 1) / twoEdgeLengths l k 0)) ^
      ((((j + 1) * l : ℕ) : ℝ)⁻¹) = _
    rw [hlen0, hprob0, hdiv]
    simp only [← Real.rpow_natCast (p : ℝ) (j + 1), ← Real.rpow_mul p.2.1]
    congr 1
    have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, _root_.mul_inv_rev, mul_comm ((l : ℝ)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ hj_ne, one_mul]
  rw [heq] at hsub
  exact (tendsto_const_nhds_iff.mp hsub).symm

/-- **Lemma `lemma:pczero` (part 2) of `arXiv:2510.03922`**:
For $d \ge 2$, $1 \le l < k$, and $q \in [0, 1]$,
$$\rho_Q(0, q) = q^{1/k}.$$ -/
theorem rhoQ_twoEdge_p_zero (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (q : unitInterval) :
    rhoQ (twoEdgeLengths l k) (twoEdgeProb 0 q) (km := k) = (q : ℝ) ^ ((k : ℝ)⁻¹) := by
  let len := twoEdgeLengths l k
  let prob := twoEdgeProb 0 q
  have hk_pos_nat : 0 < k := lt_trans hl hlk
  have hk_mono : StrictMono len := by
    intro a b hab
    have hlen : len = ![l, k] := rfl
    rw [hlen]; fin_cases a <;> fin_cases b <;> simp_all
  have hk_pos : ∀ j : Fin 2, 0 < len j := fun j ↦ by
    have hlen : len = ![l, k] := rfl
    rw [hlen]; fin_cases j <;> simp [hl, hk_pos_nat]
  have hk_le : ∀ j : Fin 2, len j ≤ k := fun j ↦ by
    have hlen : len = ![l, k] := rfl
    rw [hlen]; fin_cases j <;> simp [hlk.le]
  have hlim := tendsto_rayReachProb_rpow d hd len hk_mono hk_pos hk_le prob hk_pos_nat
  have hsub : Tendsto (fun j : ℕ ↦ (rayReachProb d hd len prob ((j + 1) * k)) ^
      ((((j + 1) * k : ℕ) : ℝ)⁻¹)) atTop (𝓝 (rhoQ len prob (km := k))) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦
      Nat.le_trans hj (Nat.le_trans (Nat.le_succ j) (Nat.le_mul_of_pos_right _ hk_pos_nat))⟩)
  have heq : (fun j : ℕ ↦ (rayReachProb d hd len prob ((j + 1) * k)) ^
      ((((j + 1) * k : ℕ) : ℝ)⁻¹)) = fun _ ↦ (q : ℝ) ^ ((k : ℝ)⁻¹) := by
    ext j
    have hzero : (prob 0 : ℝ) = 0 := rfl
    have hne01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    have hu := rayReachProb_twoEdge_single_type d hd hl hlk hne01 hzero ((j + 1) * k)
    have hlen1 : twoEdgeLengths l k 1 = k := rfl
    have hprob1 : prob 1 = q := rfl
    have hdiv : ((j + 1) * k + k - 1) / k = j + 1 := by
      have h1 : (j + 1) * k ≤ (j + 1) * k + k - 1 := by omega
      have h2 : (j + 1) * k + k - 1 < (j + 1 + 1) * k := by
        have hmul : (j + 1 + 1) * k = (j + 1) * k + k := Nat.succ_mul (j + 1) k
        omega
      exact Nat.div_eq_of_lt_le h1 h2
    rw [hu]
    change ((prob 1 : ℝ) ^ (((j + 1) * k + twoEdgeLengths l k 1 - 1) / twoEdgeLengths l k 1)) ^
      ((((j + 1) * k : ℕ) : ℝ)⁻¹) = _
    rw [hlen1, hprob1, hdiv]
    simp only [← Real.rpow_natCast (q : ℝ) (j + 1), ← Real.rpow_mul q.2.1]
    congr 1
    have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, _root_.mul_inv_rev, mul_comm ((k : ℝ)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ hj_ne, one_mul]
  rw [heq] at hsub
  exact (tendsto_const_nhds_iff.mp hsub).symm

end AxisSpectralRadius

end Papers.arxiv_2510_03922

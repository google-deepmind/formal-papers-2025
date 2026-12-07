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

public import Papers.arxiv_2510_03922.MultiEdgeTheorem


/-!
# Two-Edge Backward Ray Recurrence and Recursive Bounds

This module formalizes the exact two-edge backward ray recursion `\eqref{eq:rec}`, the
upper-bound inequality `\eqref{eq:upper3}`, the $l = 1$ lower-bound inequality
`\eqref{eq:lower3}`, and the general-$l$ recursive upper bound for all $1 \le l < k$ of
Couronné, Gallo, and Rolla (`arXiv:2510.03922`, Section 2.2).

## Main declarations

- `Papers.arxiv_2510_03922.rayReachProb_twoEdge_rec`: exact two-edge recursion
  `\eqref{eq:rec}` for $u_i$.
- `Papers.arxiv_2510_03922.rayReachProb_twoEdge_ge`: `\eqref{eq:upper3}`.
- `Papers.arxiv_2510_03922.rayReachProb_twoEdge_le_easy`: trivial upper recurrence
  $u_i \le p u_{i-l} + q u_{i-k}$.
- `Papers.arxiv_2510_03922.rayReachProb_twoEdge_le_of_l_eq_one`: `\eqref{eq:lower3}` for
  $l = 1$.
- `Papers.arxiv_2510_03922.rayReachProb_twoEdge_le_general`: general-$l$ bound
  $u_i \le p u_{i-l} + q(1 - p^2 q) u_{i-k}$ for all $1 \le l < k$.

## Source correspondence

- `multirange251208.tex`, Section 2.2 (lines 534–576,
  equations `\eqref{eq:rec}`, `\eqref{eq:upper3}`, `\eqref{eq:lower3}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval Finset

namespace Papers.arxiv_2510_03922

section TwoEdgeRecursion

private theorem indepFun_measureReal_inter_preimage_two {Ω α β : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure Ω} {f : Ω → α} {g : Ω → β} (hind : IndepFun f g μ)
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real (f ⁻¹' A ∩ g ⁻¹' B) = μ.real (f ⁻¹' A) * μ.real (g ⁻¹' B) := by
  simp only [Measure.real,
    (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind) A B hA hB,
    ENNReal.toReal_mul]

private theorem rayBackReach_factors_depth (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (M : ℕ) (s : ℤ) (D : ℕ) (hD : D ≤ M - s.toNat) :
    ∃ B : Set ({ e : LongRangeEdge d k | D ≤ e.1.1.length } → Bool),
      MeasurableSet B ∧
      { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M s ω = true } =
        { e : LongRangeEdge d k | D ≤ e.1.1.length }.domRestrict ⁻¹' B := by
  let T : Set (LongRangeEdge d k) := { e | D ≤ e.1.1.length }
  by_cases hs0 : s ≤ 0
  · refine ⟨Set.univ, MeasurableSet.univ, ?_⟩
    ext ω
    simp [rayBackReach_of_nonpos d hd k M hs0 ω]
  · push Not at hs0
    let extT : (T → Bool) → (LongRangeEdge d k → Bool) := fun η e ↦
      if he : e ∈ T then η ⟨e, he⟩ else false
    refine ⟨{ η : T → Bool | rayBackReach d hd k M s (extT η) = true }, ?_, ?_⟩
    · have hmeas_ext : Measurable extT := by
        refine Measurable.of_eval fun e ↦ ?_
        by_cases he : e ∈ T
        · simp only [extT, he, ↓reduceDIte]
          exact @measurable_pi_apply T (fun _ ↦ Bool) _ ⟨e, he⟩
        · simp only [extT, he, ↓reduceDIte]
          exact measurable_const
      have hmeas_ray : MeasurableSet
          { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M s ω = true } := by
        have heq : { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M s ω = true } =
            ⋃ r : ℕ, ⋃ (_ : M ≤ r),
              { ω | OpenPath k ω (rayVertex d hd (M - s.toNat)) (rayVertex d hd r) } := by
          ext ω
          simp [rayBackReach_eq_true_iff_of_pos d hd k M hs0]
        rw [heq]
        refine MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦ ?_
        exact measurableSet_openPath k (rayVertex d hd (M - s.toNat)) (rayVertex d hd r)
      exact hmeas_ext hmeas_ray
    · ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, rayBackReach_eq_true_iff_of_pos d hd k M hs0]
      refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
      have hstep_iff : ∀ u w, rayVertex d hd (M - s.toNat) <+: u →
          (OpenAdj k (extT (T.domRestrict ω)) u w ↔ OpenAdj k ω u w) := by
        intro u w hpref
        have hu_len : D ≤ u.length := by
          have := hpref.length_le
          simp only [rayVertex_length] at this
          omega
        constructor
        · rintro ⟨h, hopen⟩
          have heT : (⟨(u, w), h⟩ : LongRangeEdge d k) ∈ T := hu_len
          simp only [extT, heT, ↓reduceDIte, Set.domRestrict_apply] at hopen
          exact ⟨h, hopen⟩
        · rintro ⟨h, hopen⟩
          have heT : (⟨(u, w), h⟩ : LongRangeEdge d k) ∈ T := hu_len
          refine ⟨h, ?_⟩
          simp only [extT, heT, ↓reduceDIte, Set.domRestrict_apply]
          exact hopen
      have hfwd : ∀ y : TreeVertex d,
          OpenPath k (extT (T.domRestrict ω)) (rayVertex d hd (M - s.toNat)) y →
          OpenPath k ω (rayVertex d hd (M - s.toNat)) y := by
        intro y hp
        induction hp with
        | refl => exact OpenPath.refl _ _ _
        | @tail b c hp' hst ih =>
          exact ih.trans (OpenPath.single ((hstep_iff b c (OpenPath.isPrefix hp')).mp hst))
      have hbwd : ∀ y : TreeVertex d,
          OpenPath k ω (rayVertex d hd (M - s.toNat)) y →
          OpenPath k (extT (T.domRestrict ω)) (rayVertex d hd (M - s.toNat)) y := by
        intro y hp
        induction hp with
        | refl => exact OpenPath.refl _ _ _
        | @tail b c hp' hst ih =>
          exact ih.trans (OpenPath.single ((hstep_iff b c (OpenPath.isPrefix hp')).mpr hst))
      exact ⟨hbwd (rayVertex d hd r), hfwd (rayVertex d hd r)⟩

private theorem prob_single_edge_true {m d : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    (e : LongRangeEdge d k) :
    (percMeasure d k p).real { ω : LongRangeEdge d k → Bool | ω e = true } = (p e.typeIdx : ℝ) := by
  have h := prob_finset_all_true k p {e}
  simpa using h

/-- **Equation `\eqref{eq:rec}` of `arXiv:2510.03922`**:
For $d \ge 2$, $1 \le l < k$, $p, q \in [0, 1]$, and $M \ge i \ge k$,
$$u_i = p u_{i-l} + q u_{i-k} - p q \, \mathbb{P}_{p,q}(Y^{(M)}_{i-l} = 1 \wedge
Y^{(M)}_{i-k} = 1).$$ -/
theorem rayReachProb_twoEdge_rec (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (p q : unitInterval) {M i : ℕ} (hik : k ≤ i) (hiM : i ≤ M) :
    rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) i =
      (p : ℝ) * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - l) +
        (q : ℝ) * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - k) -
        (p : ℝ) * (q : ℝ) * (percMeasure d (twoEdgeLengths l k) (twoEdgeProb p q)).real
          ({ ω | rayBackReach d hd (twoEdgeLengths l k) M (i - l : ℤ) ω = true } ∩
           { ω | rayBackReach d hd (twoEdgeLengths l k) M (i - k : ℤ) ω = true }) := by
  let len := twoEdgeLengths l k
  let prob := twoEdgeProb p q
  have hlen_def : len = ![l, k] := rfl
  have hprob_def : prob = ![p, q] := rfl
  have hk_mono : StrictMono len := by
    intro a b hab
    rw [hlen_def]
    fin_cases a <;> fin_cases b <;> simp_all
  have hk_pos : ∀ j : Fin 2, 0 < len j := fun j ↦ by
    rw [hlen_def]; fin_cases j <;> simp [hl, lt_trans hl hlk]
  let a : ℕ := M - i
  let el : LongRangeEdge d len :=
    LongRangeEdge.mk' (rayVertex d hd a) (rayVertex d hd (a + l)) 0
      ((rayVertex_isPrefix_iff d hd _ _).mpr (Nat.le_add_right a l))
      (by simp only [rayVertex_length, hlen_def, Matrix.cons_val_zero])
  let ek : LongRangeEdge d len :=
    LongRangeEdge.mk' (rayVertex d hd a) (rayVertex d hd (a + k)) 1
      ((rayVertex_isPrefix_iff d hd _ _).mpr (Nat.le_add_right a k))
      (by simp only [rayVertex_length]; rfl)
  have hel_type : el.typeIdx = 0 := LongRangeEdge.typeIdx_mk' hk_mono _ _ 0 _ _
  have hek_type : ek.typeIdx = 1 := LongRangeEdge.typeIdx_mk' hk_mono _ _ 1 _ _
  have hel_ne_ek : el ≠ ek := by
    intro h
    have hlen := congrArg (fun e : LongRangeEdge d len ↦ e.1.2.length) h
    simp only [el, ek, LongRangeEdge.mk'_snd, rayVertex_length] at hlen
    omega
  let El : Set (LongRangeEdge d len → Bool) := { ω | ω el = true }
  let Ek : Set (LongRangeEdge d len → Bool) := { ω | ω ek = true }
  let Bl : Set (LongRangeEdge d len → Bool) :=
    { ω | rayBackReach d hd len M (i - l : ℤ) ω = true }
  let Bk : Set (LongRangeEdge d len → Bool) :=
    { ω | rayBackReach d hd len M (i - k : ℤ) ω = true }
  have hunion : { ω : LongRangeEdge d len → Bool | rayBackReach d hd len M (i : ℤ) ω = true } =
      (El ∩ Bl) ∪ (Ek ∩ Bk) := by
    ext ω
    have hi_pos : (0 : ℤ) < (i : ℤ) := Nat.cast_pos.mpr (by omega)
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, El, Ek, Bl, Bk,
      rayBackReach_eq_true_iff_of_pos d hd len M hi_pos]
    constructor
    · rintro ⟨r, hrM, hpath⟩
      have ha_lt_r : a < r := by dsimp [a]; omega
      rcases Relation.ReflTransGen.cases_head hpath with heq0 | ⟨w, hadj, hrest⟩
      · have hlen0 := congrArg List.length heq0
        simp only [rayVertex_length] at hlen0
        omega
      · have hw_pref : w <+: rayVertex d hd r := OpenPath.isPrefix hrest
        have hw_eq : w = rayVertex d hd w.length := eq_rayVertex_of_isPrefix hd hw_pref
        rcases hadj with ⟨⟨j, _, hlen_j⟩, hopen⟩
        simp only [rayVertex_length] at hlen_j
        fin_cases j
        · have hw_val : w = rayVertex d hd (a + l) := by
            rw [hw_eq, hlen_j]; rfl
          subst hw_val
          have hel_open : ω el = true := by
            have he_eq : (⟨(rayVertex d hd a, rayVertex d hd (a + l)), _⟩ : LongRangeEdge d len) =
                el := Subtype.ext rfl
            rw [← he_eq]
            exact hopen
          left
          refine ⟨hel_open, ?_⟩
          have hil_pos : (0 : ℤ) < (i - l : ℤ) := by omega
          rw [rayBackReach_eq_true_iff_of_pos d hd len M hil_pos]
          have hsub_eq : M - ((i : ℤ) - (l : ℤ)).toNat = a + l := by
            have : ((i : ℤ) - (l : ℤ)).toNat = i - l := by omega
            rw [this]; dsimp [a]; omega
          rw [hsub_eq]
          exact ⟨r, hrM, hrest⟩
        · have hw_val : w = rayVertex d hd (a + k) := by
            rw [hw_eq, hlen_j]; rfl
          subst hw_val
          have hek_open : ω ek = true := by
            have he_eq : (⟨(rayVertex d hd a, rayVertex d hd (a + k)), _⟩ : LongRangeEdge d len) =
                ek := Subtype.ext rfl
            rw [← he_eq]
            exact hopen
          right
          refine ⟨hek_open, ?_⟩
          by_cases hik_eq : i = k
          · subst hik_eq
            simp only [sub_self]
            exact rayBackReach_of_nonpos d hd len M le_rfl ω
          · have hik_pos : (0 : ℤ) < (i - k : ℤ) := by omega
            rw [rayBackReach_eq_true_iff_of_pos d hd len M hik_pos]
            have hsub_eq : M - ((i : ℤ) - (k : ℤ)).toNat = a + k := by
              have : ((i : ℤ) - (k : ℤ)).toNat = i - k := by omega
              rw [this]; dsimp [a]; omega
            rw [hsub_eq]
            exact ⟨r, hrM, hrest⟩
    · rintro (⟨hel_o, hbl⟩ | ⟨hek_o, hbk⟩)
      · have hil_pos : (0 : ℤ) < (i - l : ℤ) := by omega
        rw [rayBackReach_eq_true_iff_of_pos d hd len M hil_pos] at hbl
        rcases hbl with ⟨r, hrM, hpath⟩
        have hsub_eq : M - ((i : ℤ) - (l : ℤ)).toNat = a + l := by
          have : ((i : ℤ) - (l : ℤ)).toNat = i - l := by omega
          rw [this]; dsimp [a]; omega
        rw [hsub_eq] at hpath
        have hstep : OpenAdj len ω (rayVertex d hd a) (rayVertex d hd (a + l)) :=
          ⟨el.2, hel_o⟩
        exact ⟨r, hrM, (OpenPath.single hstep).trans hpath⟩
      · have hstep : OpenAdj len ω (rayVertex d hd a) (rayVertex d hd (a + k)) :=
          ⟨ek.2, hek_o⟩
        by_cases hik_eq : i = k
        · subst hik_eq
          refine ⟨M, le_rfl, ?_⟩
          have ha_eq : a + i = M := by dsimp [a]; omega
          have ha_sub : a + i - (i : ℤ).toNat = a := by omega
          rw [← ha_eq, ha_sub]
          exact OpenPath.single hstep
        · have hik_pos : (0 : ℤ) < (i - k : ℤ) := by omega
          rw [rayBackReach_eq_true_iff_of_pos d hd len M hik_pos] at hbk
          rcases hbk with ⟨r, hrM, hpath⟩
          have hsub_eq : M - ((i : ℤ) - (k : ℤ)).toNat = a + k := by
            have : ((i : ℤ) - (k : ℤ)).toNat = i - k := by omega
            rw [this]; dsimp [a]; omega
          rw [hsub_eq] at hpath
          exact ⟨r, hrM, (OpenPath.single hstep).trans hpath⟩
  let T : Set (LongRangeEdge d len) := { e | a + l ≤ e.1.1.length }
  obtain ⟨U_l, hUl_meas, hBl_pre⟩ := rayBackReach_factors_depth d hd len M (i - l : ℤ) (a + l)
    (by
      have : ((i : ℤ) - (l : ℤ)).toNat = i - l := by omega
      rw [this]; dsimp [a]; omega)
  obtain ⟨U_k, hUk_meas, hBk_pre⟩ := rayBackReach_factors_depth d hd len M (i - k : ℤ) (a + l)
    (by
      have : ((i : ℤ) - (k : ℤ)).toNat = i - k := by omega
      rw [this]; dsimp [a]; omega)
  have hEl_meas : MeasurableSet El :=
    @measurable_pi_apply (LongRangeEdge d len) (fun _ ↦ Bool) _ el {true}
      (measurableSet_singleton true)
  have hEk_meas : MeasurableSet Ek :=
    @measurable_pi_apply (LongRangeEdge d len) (fun _ ↦ Bool) _ ek {true}
      (measurableSet_singleton true)
  have hBl_meas : MeasurableSet Bl := by
    dsimp only [Bl]
    rw [hBl_pre]
    exact (Measurable.of_eval fun e : T ↦ @measurable_pi_apply _ (fun _ ↦ Bool) _ e.1) hUl_meas
  have hBk_meas : MeasurableSet Bk := by
    dsimp only [Bk]
    rw [hBk_pre]
    exact (Measurable.of_eval fun e : T ↦ @measurable_pi_apply _ (fun _ ↦ Bool) _ e.1) hUk_meas
  have hdisj_el_T : Disjoint ({el} : Set (LongRangeEdge d len)) T := by
    rw [Set.disjoint_singleton_left]
    intro helT
    have hlen : a + l ≤ el.1.1.length := helT
    simp only [el, LongRangeEdge.mk'_fst, rayVertex_length] at hlen
    omega
  have hdisj_ek_T : Disjoint ({ek} : Set (LongRangeEdge d len)) T := by
    rw [Set.disjoint_singleton_left]
    intro hekT
    have hlen : a + l ≤ ek.1.1.length := hekT
    simp only [ek, LongRangeEdge.mk'_fst, rayVertex_length] at hlen
    omega
  have hdisj_elk_T : Disjoint ({el, ek} : Set (LongRangeEdge d len)) T := by
    rw [Set.disjoint_insert_left]
    exact ⟨Set.disjoint_singleton_left.mp hdisj_el_T, hdisj_ek_T⟩
  have hprob_El_Bl : (percMeasure d len prob).real (El ∩ Bl) =
      (p : ℝ) * rayReachProb d hd len prob (i - l) := by
    have hind := ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure
      (edgeProbVec d len prob) hdisj_el_T
    let idx0 : ({el} : Set (LongRangeEdge d len)) := ⟨el, rfl⟩
    let Al0 : Set (({el} : Set (LongRangeEdge d len)) → Bool) := { η | η idx0 = true }
    have hAl0_meas : MeasurableSet Al0 :=
      @measurable_pi_apply ({el} : Set (LongRangeEdge d len)) (fun _ ↦ Bool) _ idx0 {true}
        (measurableSet_singleton true)
    have hpreAl : ({el} : Set (LongRangeEdge d len)).domRestrict ⁻¹' Al0 = El := rfl
    have hil_cast : ((i : ℤ) - (l : ℤ)) = ((i - l : ℕ) : ℤ) := (Int.ofNat_sub (by omega)).symm
    dsimp only [Bl, T]
    rw [← hpreAl, hBl_pre, percMeasure_def,
      indepFun_measureReal_inter_preimage_two hind hAl0_meas hUl_meas,
      ← percMeasure_def, hpreAl, ← hBl_pre, prob_single_edge_true, hel_type,
      hil_cast, prob_rayBackReach_eq_rayReachProb d hd len hk_mono prob (by omega)]
    rfl
  have hprob_Ek_Bk : (percMeasure d len prob).real (Ek ∩ Bk) =
      (q : ℝ) * rayReachProb d hd len prob (i - k) := by
    have hind := ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure
      (edgeProbVec d len prob) hdisj_ek_T
    let idx0 : ({ek} : Set (LongRangeEdge d len)) := ⟨ek, rfl⟩
    let Ak0 : Set (({ek} : Set (LongRangeEdge d len)) → Bool) := { η | η idx0 = true }
    have hAk0_meas : MeasurableSet Ak0 :=
      @measurable_pi_apply ({ek} : Set (LongRangeEdge d len)) (fun _ ↦ Bool) _ idx0 {true}
        (measurableSet_singleton true)
    have hpreAk : ({ek} : Set (LongRangeEdge d len)).domRestrict ⁻¹' Ak0 = Ek := rfl
    have hik_cast : ((i : ℤ) - (k : ℤ)) = ((i - k : ℕ) : ℤ) := (Int.ofNat_sub hik).symm
    dsimp only [Bk, T]
    rw [← hpreAk, hBk_pre, percMeasure_def,
      indepFun_measureReal_inter_preimage_two hind hAk0_meas hUk_meas,
      ← percMeasure_def, hpreAk, ← hBk_pre, prob_single_edge_true, hek_type,
      hik_cast, prob_rayBackReach_eq_rayReachProb d hd len hk_mono prob (by omega)]
    rfl
  have hprob_inter : (percMeasure d len prob).real ((El ∩ Bl) ∩ (Ek ∩ Bk)) =
      (p : ℝ) * (q : ℝ) * (percMeasure d len prob).real (Bl ∩ Bk) := by
    have hind := ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure
      (edgeProbVec d len prob) hdisj_elk_T
    let S12 : Set (LongRangeEdge d len) := {el, ek}
    let idx1 : S12 := ⟨el, Or.inl rfl⟩
    let idx2 : S12 := ⟨ek, Or.inr rfl⟩
    let A12 : Set (S12 → Bool) := { η | η idx1 = true ∧ η idx2 = true }
    have hA12_meas : MeasurableSet A12 :=
      (@measurable_pi_apply S12 (fun _ ↦ Bool) _ idx1 {true} (measurableSet_singleton true)).inter
        (@measurable_pi_apply S12 (fun _ ↦ Bool) _ idx2 {true} (measurableSet_singleton true))
    have hpre12 : S12.domRestrict ⁻¹' A12 = El ∩ Ek := by
      ext ω; simp [S12, A12, El, Ek, idx1, idx2]
    have hrearr : (El ∩ Bl) ∩ (Ek ∩ Bk) = (El ∩ Ek) ∩ (Bl ∩ Bk) := by
      ext ω; simp only [Set.mem_inter_iff]; tauto
    have hBlBk_pre : Bl ∩ Bk = T.domRestrict ⁻¹' (U_l ∩ U_k) := by
      dsimp only [Bl, Bk]
      rw [hBl_pre, hBk_pre]; rfl
    have hprob_ElEk : (percMeasure d len prob).real (El ∩ Ek) = (p : ℝ) * (q : ℝ) := by
      have hind12 := ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure
        (edgeProbVec d len prob) (Set.disjoint_singleton.mpr hel_ne_ek)
      let i1 : ({el} : Set (LongRangeEdge d len)) := ⟨el, rfl⟩
      let i2 : ({ek} : Set (LongRangeEdge d len)) := ⟨ek, rfl⟩
      have hm1 : MeasurableSet { η : ({el} : Set (LongRangeEdge d len)) → Bool | η i1 = true } :=
        @measurable_pi_apply ({el} : Set (LongRangeEdge d len)) (fun _ ↦ Bool) _ i1 {true}
          (measurableSet_singleton true)
      have hm2 : MeasurableSet { η : ({ek} : Set (LongRangeEdge d len)) → Bool | η i2 = true } :=
        @measurable_pi_apply ({ek} : Set (LongRangeEdge d len)) (fun _ ↦ Bool) _ i2 {true}
          (measurableSet_singleton true)
      have hp1 : ({el} : Set (LongRangeEdge d len)).domRestrict ⁻¹'
          { η | η i1 = true } = El := rfl
      have hp2 : ({ek} : Set (LongRangeEdge d len)).domRestrict ⁻¹'
          { η | η i2 = true } = Ek := rfl
      rw [← hp1, ← hp2, percMeasure_def,
        indepFun_measureReal_inter_preimage_two hind12 hm1 hm2,
        ← percMeasure_def, hp1, hp2, prob_single_edge_true, prob_single_edge_true,
        hel_type, hek_type]
      rfl
    rw [hrearr, ← hpre12, hBlBk_pre, percMeasure_def,
      indepFun_measureReal_inter_preimage_two hind hA12_meas (hUl_meas.inter hUk_meas),
      ← percMeasure_def, hpre12, ← hBlBk_pre, hprob_ElEk]
  have hLHS : rayReachProb d hd len prob i =
      (percMeasure d len prob).real { ω | rayBackReach d hd len M (i : ℤ) ω = true } :=
    (prob_rayBackReach_eq_rayReachProb d hd len hk_mono prob hiM).symm
  have hpie := measureReal_union_add_inter (μ := percMeasure d len prob)
    (s := El ∩ Bl) (hEk_meas.inter hBk_meas)
  change rayReachProb d hd len prob i =
    (p : ℝ) * rayReachProb d hd len prob (i - l) +
      (q : ℝ) * rayReachProb d hd len prob (i - k) -
      (p : ℝ) * (q : ℝ) * (percMeasure d len prob).real (Bl ∩ Bk)
  rw [hLHS, hunion]
  rw [hprob_El_Bl, hprob_Ek_Bk, hprob_inter] at hpie
  linarith

/-- **Equation `\eqref{eq:upper3}` of `arXiv:2510.03922`**:
For all $1 \le l < k$ and $i \ge k$,
$$u_i \ge p(1 - q) u_{i-l} + q u_{i-k}.$$ -/
theorem rayReachProb_twoEdge_ge (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (p q : unitInterval) {i : ℕ} (hik : k ≤ i) :
    (p : ℝ) * (1 - (q : ℝ)) * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - l) +
      (q : ℝ) * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - k) ≤
      rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) i := by
  have hk_mono : StrictMono (twoEdgeLengths l k) := by
    intro a b hab
    have hlen : twoEdgeLengths l k = ![l, k] := rfl
    rw [hlen]; fin_cases a <;> fin_cases b <;> simp_all
  have hrec := rayReachProb_twoEdge_rec d hd hl hlk p q hik le_rfl
  have hinter_le : (percMeasure d (twoEdgeLengths l k) (twoEdgeProb p q)).real
      ({ ω | rayBackReach d hd (twoEdgeLengths l k) i (i - l : ℤ) ω = true } ∩
       { ω | rayBackReach d hd (twoEdgeLengths l k) i (i - k : ℤ) ω = true }) ≤
      rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - l) := by
    calc (percMeasure d (twoEdgeLengths l k) (twoEdgeProb p q)).real
          ({ ω | rayBackReach d hd (twoEdgeLengths l k) i (i - l : ℤ) ω = true } ∩
           { ω | rayBackReach d hd (twoEdgeLengths l k) i (i - k : ℤ) ω = true })
        ≤ (percMeasure d (twoEdgeLengths l k) (twoEdgeProb p q)).real
            { ω | rayBackReach d hd (twoEdgeLengths l k) i (i - l : ℤ) ω = true } :=
            measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
      _ = rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - l) := by
            have hil_cast : ((i : ℤ) - (l : ℤ)) = ((i - l : ℕ) : ℤ) :=
              (Int.ofNat_sub (by omega)).symm
            rw [hil_cast]
            exact prob_rayBackReach_eq_rayReachProb d hd (twoEdgeLengths l k) hk_mono
              (twoEdgeProb p q) (by omega)
  have hpq_nonneg : 0 ≤ (p : ℝ) * (q : ℝ) := mul_nonneg (p.2.1) (q.2.1)
  nlinarith

/-- Trivial upper recursion $u_i \le p u_{i-l} + q u_{i-k}$ for all $1 \le l < k$ and $i \ge k$. -/
theorem rayReachProb_twoEdge_le_easy (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (p q : unitInterval) {i : ℕ} (hik : k ≤ i) :
    rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) i ≤
      (p : ℝ) * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - l) +
        (q : ℝ) * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - k) := by
  have hrec := rayReachProb_twoEdge_rec d hd hl hlk p q hik le_rfl
  have hnonneg : 0 ≤ (p : ℝ) * (q : ℝ) * (percMeasure d (twoEdgeLengths l k) (twoEdgeProb p q)).real
      ({ ω | rayBackReach d hd (twoEdgeLengths l k) i (i - l : ℤ) ω = true } ∩
       { ω | rayBackReach d hd (twoEdgeLengths l k) i (i - k : ℤ) ω = true }) :=
    mul_nonneg (mul_nonneg p.2.1 q.2.1) ENNReal.toReal_nonneg
  linarith

/-- **Equation `\eqref{eq:lower3}` of `arXiv:2510.03922` (for $l = 1, k \ge 2$)**:
When $l = 1$ and $k \ge 2$, for every $i \ge k$,
$$u_i \le p u_{i-1} + q(1 - p^k) u_{i-k}.$$ -/
theorem rayReachProb_twoEdge_le_of_l_eq_one (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k)
    (p q : unitInterval) {i : ℕ} (hik : k ≤ i) :
    rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) i ≤
      (p : ℝ) * rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) +
        (q : ℝ) * (1 - (p : ℝ) ^ k) *
          rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - k) := by
  let len := twoEdgeLengths 1 k
  let prob := twoEdgeProb p q
  have hlen_def : len = ![1, k] := rfl
  have hk_mono : StrictMono len := by
    intro a b hab
    rw [hlen_def]
    fin_cases a <;> fin_cases b <;> simp_all [Nat.lt_of_succ_le hk]
  let a : ℕ := 0
  let shortEdge : ℕ → LongRangeEdge d len := fun s ↦
    LongRangeEdge.mk' (rayVertex d hd (a + 1 + s)) (rayVertex d hd (a + 1 + s + 1)) 0
      ((rayVertex_isPrefix_iff d hd _ _).mpr (Nat.le_succ _))
      (by simp only [rayVertex_length, hlen_def, Matrix.cons_val_zero])
  have hshort_inj : Function.Injective shortEdge := by
    intro s₁ s₂ h
    have hlen := congrArg (fun e : LongRangeEdge d len ↦ e.1.1.length) h
    simp only [shortEdge, LongRangeEdge.mk'_fst, rayVertex_length] at hlen
    omega
  let S_chain : Finset (LongRangeEdge d len) := (Finset.range (k - 1)).image shortEdge
  let E_chain : Set (LongRangeEdge d len → Bool) := { ω | ∀ e ∈ S_chain, ω e = true }
  let Bk : Set (LongRangeEdge d len → Bool) :=
    { ω | rayBackReach d hd len i (i - k : ℤ) ω = true }
  let B1 : Set (LongRangeEdge d len → Bool) :=
    { ω | rayBackReach d hd len i (i - 1 : ℤ) ω = true }
  have hsub : Bk ∩ E_chain ⊆ B1 ∩ Bk := by
    rintro ω ⟨hbk, hchain⟩
    refine ⟨?_, hbk⟩
    have hi1_pos : (0 : ℤ) < (i - 1 : ℤ) := by omega
    dsimp only [B1]
    rw [Set.mem_ofPred_eq, rayBackReach_eq_true_iff_of_pos d hd len i hi1_pos]
    have hwalk : ∀ t ≤ k - 1, OpenPath len ω (rayVertex d hd (a + 1))
        (rayVertex d hd (a + 1 + t)) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact OpenPath.refl len ω _
      | succ t' iht =>
        intro ht
        have hp1 := iht (Nat.le_of_succ_le ht)
        have he_open : ω (shortEdge t') = true :=
          hchain (shortEdge t')
            (Finset.mem_image.mpr ⟨t', Finset.mem_range.mpr (by omega), rfl⟩)
        have hst : OpenAdj len ω (rayVertex d hd (a + 1 + t'))
            (rayVertex d hd (a + 1 + t' + 1)) :=
          ⟨(shortEdge t').2, he_open⟩
        have hstep_eq : a + 1 + (t' + 1) = a + 1 + t' + 1 := by omega
        rw [hstep_eq]
        exact hp1.trans (OpenPath.single hst)
    have hreach_k : OpenPath len ω (rayVertex d hd (a + 1)) (rayVertex d hd (a + k)) := by
      have hk_eq : a + 1 + (k - 1) = a + k := by omega
      have hw := hwalk (k - 1) le_rfl
      rwa [hk_eq] at hw
    have hsub1 : i - ((i : ℤ) - 1).toNat = a + 1 := by
      have h1 : ((i : ℤ) - 1).toNat = i - 1 := by omega
      have hi1 : 1 ≤ i := by omega
      rw [h1]; dsimp [a]; omega
    rw [hsub1]
    by_cases hik_eq : i = k
    · subst hik_eq
      refine ⟨i, le_rfl, ?_⟩
      have ha_eq : a + i = i := by dsimp [a]; omega
      rwa [← ha_eq]
    · have hik_pos : (0 : ℤ) < (i - k : ℤ) := by omega
      dsimp only [Bk] at hbk
      rw [Set.mem_ofPred_eq, rayBackReach_eq_true_iff_of_pos d hd len i hik_pos] at hbk
      rcases hbk with ⟨r, hri, hrest⟩
      have hsubk : i - ((i : ℤ) - (k : ℤ)).toNat = a + k := by
        have h1 : ((i : ℤ) - (k : ℤ)).toNat = i - k := by omega
        rw [h1]; dsimp [a]; omega
      rw [hsubk] at hrest
      exact ⟨r, hri, hreach_k.trans hrest⟩
  let T : Set (LongRangeEdge d len) := { e | a + k ≤ e.1.1.length }
  obtain ⟨Uk, hUk_meas, hBk_pre⟩ :=
    rayBackReach_factors_depth d hd len i (i - k : ℤ) (a + k) (by
      have h1 : ((i - k : ℤ)).toNat = i - k := by omega
      rw [h1]; dsimp [a]; omega)
  let S_set : Set (LongRangeEdge d len) := (S_chain : Set (LongRangeEdge d len))
  have hdisj_ST : Disjoint S_set T := by
    rw [Set.disjoint_left]
    intro e heS heT
    simp only [S_set, S_chain, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio] at heS
    rcases heS with ⟨s, hs, rfl⟩
    have hlen : a + k ≤ (shortEdge s).1.1.length := heT
    dsimp only [a, shortEdge, LongRangeEdge.mk'_fst] at hlen
    rw [rayVertex_length] at hlen
    omega
  have hind := ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure
    (edgeProbVec d len prob) hdisj_ST
  let E0 : Set (S_set → Bool) := { η | ∀ e : S_set, η e = true }
  have hE0_meas : MeasurableSet E0 := by
    have heq : E0 = ⋂ e : S_set, (fun η : S_set → Bool ↦ η e) ⁻¹' {true} := by
      ext η; simp [E0]
    rw [heq]
    exact MeasurableSet.iInter fun e ↦
      @measurable_pi_apply S_set (fun _ ↦ Bool) _ e {true} (measurableSet_singleton true)
  have hpreE : S_set.domRestrict ⁻¹' E0 = E_chain := by
    ext ω
    simp [E0, E_chain, S_set]
  have hprob_Echain : (percMeasure d len prob).real E_chain = (p : ℝ) ^ (k - 1) := by
    rw [prob_finset_all_true, Finset.prod_image (fun x _ y _ hxy ↦ hshort_inj hxy)]
    have htype : ∀ s ∈ Finset.range (k - 1), (prob (shortEdge s).typeIdx : ℝ) = (p : ℝ) := by
      intro s _
      have ht0 : (shortEdge s).typeIdx = 0 := LongRangeEdge.typeIdx_mk' hk_mono _ _ 0 _ _
      rw [ht0]
      rfl
    rw [Finset.prod_congr rfl htype, Finset.prod_const, Finset.card_range]
  have hprob_Bk : (percMeasure d len prob).real Bk =
      rayReachProb d hd len prob (i - k) := by
    have hik_cast : ((i : ℤ) - (k : ℤ)) = ((i - k : ℕ) : ℤ) := (Int.ofNat_sub hik).symm
    dsimp only [Bk]
    rw [hik_cast]
    exact prob_rayBackReach_eq_rayReachProb d hd len hk_mono prob (Nat.sub_le i k)
  have hinter_ge : (p : ℝ) ^ (k - 1) * rayReachProb d hd len prob (i - k) ≤
      (percMeasure d len prob).real (B1 ∩ Bk) := by
    calc (p : ℝ) ^ (k - 1) * rayReachProb d hd len prob (i - k)
        = (percMeasure d len prob).real E_chain * (percMeasure d len prob).real Bk := by
            rw [hprob_Echain, hprob_Bk]
      _ = (percMeasure d len prob).real (E_chain ∩ Bk) := by
            dsimp only [Bk, T]
            rw [← hpreE, hBk_pre, percMeasure_def,
              indepFun_measureReal_inter_preimage_two hind hE0_meas hUk_meas,
              ← percMeasure_def]
      _ = (percMeasure d len prob).real (Bk ∩ E_chain) := by
            rw [Set.inter_comm]
      _ ≤ (percMeasure d len prob).real (B1 ∩ Bk) :=
            measureReal_mono hsub (measure_ne_top _ _)
  have hrec := rayReachProb_twoEdge_rec d hd zero_lt_one (by omega : 1 < k) p q hik le_rfl
  change rayReachProb d hd len prob i =
    (p : ℝ) * rayReachProb d hd len prob (i - 1) +
      (q : ℝ) * rayReachProb d hd len prob (i - k) -
      (p : ℝ) * (q : ℝ) * (percMeasure d len prob).real (B1 ∩ Bk) at hrec
  have hpq_nonneg : 0 ≤ (p : ℝ) * (q : ℝ) := mul_nonneg p.2.1 q.2.1
  have hpk_eq : (p : ℝ) * (q : ℝ) * ((p : ℝ) ^ (k - 1) * rayReachProb d hd len prob (i - k)) =
      (q : ℝ) * (p : ℝ) ^ k * rayReachProb d hd len prob (i - k) := by
    have hpow : (p : ℝ) * (p : ℝ) ^ (k - 1) = (p : ℝ) ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
    calc (p : ℝ) * (q : ℝ) * ((p : ℝ) ^ (k - 1) * rayReachProb d hd len prob (i - k))
        = (q : ℝ) * ((p : ℝ) * (p : ℝ) ^ (k - 1)) * rayReachProb d hd len prob (i - k) := by ring
      _ = (q : ℝ) * (p : ℝ) ^ k * rayReachProb d hd len prob (i - k) := by rw [hpow]
  have hmul_le : (q : ℝ) * (p : ℝ) ^ k * rayReachProb d hd len prob (i - k) ≤
      (p : ℝ) * (q : ℝ) * (percMeasure d len prob).real (B1 ∩ Bk) := by
    rw [← hpk_eq]
    exact mul_le_mul_of_nonneg_left hinter_ge hpq_nonneg
  linarith

/-- General-$l$ recursive upper bound for all $1 \le l < k$ and $i \ge k$:
$$u_i \le p u_{i-l} + q(1 - p^2 q) u_{i-k}.$$ -/
theorem rayReachProb_twoEdge_le_general (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) (p q : unitInterval) {i : ℕ} (hik : k ≤ i) :
    rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) i ≤
      (p : ℝ) * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - l) +
        (q : ℝ) * (1 - (p : ℝ) ^ 2 * (q : ℝ)) *
          rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - k) := by
  let len := twoEdgeLengths l k
  let prob := twoEdgeProb p q
  have hlen_def : len = ![l, k] := rfl
  have hk_mono : StrictMono len := by
    intro a b hab
    rw [hlen_def]
    fin_cases a <;> fin_cases b <;> simp_all
  let e_q : LongRangeEdge d len :=
    LongRangeEdge.mk' (rayVertex d hd l) (rayVertex d hd (l + k)) 1
      ((rayVertex_isPrefix_iff d hd _ _).mpr (Nat.le_add_right l k))
      (by simp only [rayVertex_length, hlen_def, Matrix.cons_val_one, Matrix.cons_val_zero])
  let e_p : LongRangeEdge d len :=
    LongRangeEdge.mk' (rayVertex d hd k) (rayVertex d hd (k + l)) 0
      ((rayVertex_isPrefix_iff d hd _ _).mpr (Nat.le_add_right k l))
      (by simp only [rayVertex_length, hlen_def, Matrix.cons_val_zero])
  have heq_type : e_q.typeIdx = 1 := LongRangeEdge.typeIdx_mk' hk_mono _ _ 1 _ _
  have hep_type : e_p.typeIdx = 0 := LongRangeEdge.typeIdx_mk' hk_mono _ _ 0 _ _
  have he_ne : e_q ≠ e_p := by
    intro h
    have hlen := congrArg (fun e : LongRangeEdge d len ↦ e.1.1.length) h
    simp only [e_q, e_p, LongRangeEdge.mk'_fst, rayVertex_length] at hlen
    omega
  let Eq_set : Set (LongRangeEdge d len → Bool) := { ω | ω e_q = true }
  let Ep_set : Set (LongRangeEdge d len → Bool) := { ω | ω e_p = true }
  let Bl : Set (LongRangeEdge d len → Bool) :=
    { ω | rayBackReach d hd len i (i - l : ℤ) ω = true }
  let Bk : Set (LongRangeEdge d len → Bool) :=
    { ω | rayBackReach d hd len i (i - k : ℤ) ω = true }
  let B_lk : Set (LongRangeEdge d len → Bool) :=
    { ω | rayBackReach d hd len i ((i : ℤ) - ((l + k : ℕ) : ℤ)) ω = true }
  have hsub : Eq_set ∩ Ep_set ∩ B_lk ⊆ Bl ∩ Bk := by
    rintro ω ⟨⟨heq_o, hep_o⟩, hblk⟩
    have hadj_q : OpenAdj len ω (rayVertex d hd l) (rayVertex d hd (l + k)) := ⟨e_q.2, heq_o⟩
    have hadj_p : OpenAdj len ω (rayVertex d hd k) (rayVertex d hd (k + l)) := ⟨e_p.2, hep_o⟩
    have hreach_lk : OpenPath len ω (rayVertex d hd (l + k)) (rayVertex d hd (l + k)) :=
      OpenPath.refl len ω _
    have htail : ∃ r ≥ i, OpenPath len ω (rayVertex d hd (l + k)) (rayVertex d hd r) := by
      by_cases hilk : i ≤ l + k
      · exact ⟨l + k, hilk, hreach_lk⟩
      · push Not at hilk
        have hilk_pos : (0 : ℤ) < (i : ℤ) - ((l + k : ℕ) : ℤ) := by omega
        dsimp only [B_lk] at hblk
        rw [Set.mem_ofPred_eq, rayBackReach_eq_true_iff_of_pos d hd len i hilk_pos] at hblk
        rcases hblk with ⟨r, hri, hpath⟩
        have hsub_eq : i - ((i : ℤ) - ((l + k : ℕ) : ℤ)).toNat = l + k := by omega
        rw [hsub_eq] at hpath
        exact ⟨r, hri, hpath⟩
    rcases htail with ⟨r, hri, hpath⟩
    refine ⟨?_, ?_⟩
    · have hil_pos : (0 : ℤ) < (i - l : ℤ) := by omega
      dsimp only [Bl]
      rw [Set.mem_ofPred_eq, rayBackReach_eq_true_iff_of_pos d hd len i hil_pos]
      have hsub_l : i - ((i : ℤ) - (l : ℤ)).toNat = l := by omega
      rw [hsub_l]
      exact ⟨r, hri, (OpenPath.single hadj_q).trans hpath⟩
    · by_cases hik_eq : i = k
      · subst hik_eq
        dsimp only [Bk]
        rw [Set.mem_ofPred_eq, sub_self]
        exact rayBackReach_of_nonpos d hd len i le_rfl ω
      · have hik_pos : (0 : ℤ) < (i - k : ℤ) := by omega
        dsimp only [Bk]
        rw [Set.mem_ofPred_eq, rayBackReach_eq_true_iff_of_pos d hd len i hik_pos]
        have hsub_k : i - ((i : ℤ) - (k : ℤ)).toNat = k := by omega
        rw [hsub_k]
        have hkl_eq : rayVertex d hd (k + l) = rayVertex d hd (l + k) := by
          congr 1; omega
        exact ⟨r, hri, ((OpenPath.single hadj_p).trans (hkl_eq ▸ OpenPath.refl len ω _)).trans
          hpath⟩
  have hinter_ge : (p : ℝ) * (q : ℝ) * rayReachProb d hd len prob (i - k) ≤
      (percMeasure d len prob).real (Bl ∩ Bk) := by
    by_cases hilk : i ≤ l + k
    · have hsub_le : Eq_set ∩ Ep_set ⊆ Bl ∩ Bk := by
        intro ω hω
        exact hsub ⟨hω, by
          dsimp only [B_lk]
          rw [Set.mem_ofPred_eq]
          exact rayBackReach_of_nonpos d hd len i (by omega) ω⟩
      have hprob_EqEp : (percMeasure d len prob).real (Eq_set ∩ Ep_set) = (q : ℝ) * (p : ℝ) := by
        have hind12 := ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure
          (edgeProbVec d len prob) (Set.disjoint_singleton.mpr he_ne)
        let j1 : ({e_q} : Set (LongRangeEdge d len)) := ⟨e_q, rfl⟩
        let j2 : ({e_p} : Set (LongRangeEdge d len)) := ⟨e_p, rfl⟩
        have hm1 : MeasurableSet { η : ({e_q} : Set (LongRangeEdge d len)) → Bool | η j1 = true } :=
          @measurable_pi_apply ({e_q} : Set (LongRangeEdge d len)) (fun _ ↦ Bool) _ j1 {true}
            (measurableSet_singleton true)
        have hm2 : MeasurableSet { η : ({e_p} : Set (LongRangeEdge d len)) → Bool | η j2 = true } :=
          @measurable_pi_apply ({e_p} : Set (LongRangeEdge d len)) (fun _ ↦ Bool) _ j2 {true}
            (measurableSet_singleton true)
        have hp1 : ({e_q} : Set (LongRangeEdge d len)).domRestrict ⁻¹'
            { η | η j1 = true } = Eq_set := rfl
        have hp2 : ({e_p} : Set (LongRangeEdge d len)).domRestrict ⁻¹'
            { η | η j2 = true } = Ep_set := rfl
        rw [← hp1, ← hp2, percMeasure_def,
          indepFun_measureReal_inter_preimage_two hind12 hm1 hm2,
          ← percMeasure_def, hp1, hp2, prob_single_edge_true, prob_single_edge_true,
          heq_type, hep_type]
        rfl
      have hle1 : rayReachProb d hd len prob (i - k) ≤ 1 :=
        rayReachProb_le_one d hd len prob (i - k)
      have hpq0 : 0 ≤ (p : ℝ) * (q : ℝ) := mul_nonneg p.2.1 q.2.1
      calc (p : ℝ) * (q : ℝ) * rayReachProb d hd len prob (i - k)
          ≤ (q : ℝ) * (p : ℝ) := by nlinarith
        _ = (percMeasure d len prob).real (Eq_set ∩ Ep_set) := hprob_EqEp.symm
        _ ≤ (percMeasure d len prob).real (Bl ∩ Bk) :=
            measureReal_mono hsub_le (measure_ne_top _ _)
    · push Not at hilk
      let T : Set (LongRangeEdge d len) := { e | l + k ≤ e.1.1.length }
      obtain ⟨U_lk, hUlk_meas, hBlk_pre⟩ :=
        rayBackReach_factors_depth d hd len i ((i : ℤ) - ((l + k : ℕ) : ℤ)) (l + k) (by
          have h1 : ((i : ℤ) - ((l + k : ℕ) : ℤ)).toNat = i - (l + k) := by omega
          rw [h1]; omega)
      let S12 : Set (LongRangeEdge d len) := {e_q, e_p}
      have hdisj_ST : Disjoint S12 T := by
        rw [Set.disjoint_insert_left, Set.disjoint_singleton_left]
        constructor
        · intro hlen
          have h1 : l + k ≤ e_q.1.1.length := hlen
          simp only [e_q, LongRangeEdge.mk'_fst, rayVertex_length] at h1
          omega
        · intro hlen
          have h1 : l + k ≤ e_p.1.1.length := hlen
          simp only [e_p, LongRangeEdge.mk'_fst, rayVertex_length] at h1
          omega
      have hind := ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure
        (edgeProbVec d len prob) hdisj_ST
      let i1 : S12 := ⟨e_q, Or.inl rfl⟩
      let i2 : S12 := ⟨e_p, Or.inr rfl⟩
      let A12 : Set (S12 → Bool) := { η | η i1 = true ∧ η i2 = true }
      have hA12_meas : MeasurableSet A12 :=
        (@measurable_pi_apply S12 (fun _ ↦ Bool) _ i1 {true} (measurableSet_singleton true)).inter
          (@measurable_pi_apply S12 (fun _ ↦ Bool) _ i2 {true} (measurableSet_singleton true))
      have hpre12 : S12.domRestrict ⁻¹' A12 = Eq_set ∩ Ep_set := by
        ext ω; simp [S12, A12, Eq_set, Ep_set, i1, i2]
      have hprob_EqEp : (percMeasure d len prob).real (Eq_set ∩ Ep_set) =
          (q : ℝ) * (p : ℝ) := by
        have hind12 := ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure
          (edgeProbVec d len prob) (Set.disjoint_singleton.mpr he_ne)
        let j1 : ({e_q} : Set (LongRangeEdge d len)) := ⟨e_q, rfl⟩
        let j2 : ({e_p} : Set (LongRangeEdge d len)) := ⟨e_p, rfl⟩
        have hm1 : MeasurableSet { η : ({e_q} : Set (LongRangeEdge d len)) → Bool | η j1 = true } :=
          @measurable_pi_apply ({e_q} : Set (LongRangeEdge d len)) (fun _ ↦ Bool) _ j1 {true}
            (measurableSet_singleton true)
        have hm2 : MeasurableSet { η : ({e_p} : Set (LongRangeEdge d len)) → Bool | η j2 = true } :=
          @measurable_pi_apply ({e_p} : Set (LongRangeEdge d len)) (fun _ ↦ Bool) _ j2 {true}
            (measurableSet_singleton true)
        have hp1 : ({e_q} : Set (LongRangeEdge d len)).domRestrict ⁻¹'
            { η | η j1 = true } = Eq_set := rfl
        have hp2 : ({e_p} : Set (LongRangeEdge d len)).domRestrict ⁻¹'
            { η | η j2 = true } = Ep_set := rfl
        rw [← hp1, ← hp2, percMeasure_def,
          indepFun_measureReal_inter_preimage_two hind12 hm1 hm2,
          ← percMeasure_def, hp1, hp2, prob_single_edge_true, prob_single_edge_true,
          heq_type, hep_type]
        rfl
      have hprob_Blk : (percMeasure d len prob).real B_lk =
          rayReachProb d hd len prob (i - (l + k)) := by
        have hcast : (i : ℤ) - ((l + k : ℕ) : ℤ) = ((i - (l + k) : ℕ) : ℤ) :=
          (Int.ofNat_sub (le_of_lt hilk)).symm
        dsimp only [B_lk]
        rw [hcast]
        exact prob_rayBackReach_eq_rayReachProb d hd len hk_mono prob (Nat.sub_le i (l + k))
      have hanti : rayReachProb d hd len prob (i - k) ≤
          rayReachProb d hd len prob (i - (l + k)) :=
        rayReachProb_antitone d hd len prob (by omega)
      have hmul_le : (p : ℝ) * (q : ℝ) * rayReachProb d hd len prob (i - k) ≤
          (q : ℝ) * (p : ℝ) * rayReachProb d hd len prob (i - (l + k)) := by
        have hpq0 : 0 ≤ (p : ℝ) * (q : ℝ) := mul_nonneg p.2.1 q.2.1
        nlinarith
      calc (p : ℝ) * (q : ℝ) * rayReachProb d hd len prob (i - k)
          ≤ (q : ℝ) * (p : ℝ) * rayReachProb d hd len prob (i - (l + k)) := hmul_le
        _ = (percMeasure d len prob).real (Eq_set ∩ Ep_set) *
              (percMeasure d len prob).real B_lk := by
              rw [hprob_EqEp, hprob_Blk]
        _ = (percMeasure d len prob).real ((Eq_set ∩ Ep_set) ∩ B_lk) := by
              dsimp only [B_lk, T]
              rw [← hpre12, hBlk_pre, percMeasure_def,
                indepFun_measureReal_inter_preimage_two hind hA12_meas hUlk_meas,
                ← percMeasure_def]
        _ ≤ (percMeasure d len prob).real (Bl ∩ Bk) :=
              measureReal_mono hsub (measure_ne_top _ _)
  have hrec := rayReachProb_twoEdge_rec d hd hl hlk p q hik le_rfl
  change rayReachProb d hd len prob i =
    (p : ℝ) * rayReachProb d hd len prob (i - l) +
      (q : ℝ) * rayReachProb d hd len prob (i - k) -
      (p : ℝ) * (q : ℝ) * (percMeasure d len prob).real (Bl ∩ Bk) at hrec
  have hpq_nonneg : 0 ≤ (p : ℝ) * (q : ℝ) := mul_nonneg p.2.1 q.2.1
  have hmul_le : (q : ℝ) * ((p : ℝ) ^ 2 * (q : ℝ)) * rayReachProb d hd len prob (i - k) ≤
      (p : ℝ) * (q : ℝ) * (percMeasure d len prob).real (Bl ∩ Bk) := by
    have heq : (q : ℝ) * ((p : ℝ) ^ 2 * (q : ℝ)) * rayReachProb d hd len prob (i - k) =
        (p : ℝ) * (q : ℝ) * ((p : ℝ) * (q : ℝ) * rayReachProb d hd len prob (i - k)) := by
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hinter_ge hpq_nonneg
  linarith

end TwoEdgeRecursion

end Papers.arxiv_2510_03922

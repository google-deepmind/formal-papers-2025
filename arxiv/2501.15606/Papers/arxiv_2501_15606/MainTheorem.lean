module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Cho, James Oxley, "Weak maps and
   the Tutte Polynomial", arXiv:2501.15606v3, https://arxiv.org/abs/2501.15606v3, DOI:
   https://doi.org/10.1016/j.aam.2025.102933. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2501_15606.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Tutte Polynomial Inequality for Rank-Preserving Weak Maps

Formalizes the main Tutte polynomial comparison theorem for finite matroids related by a
rank-preserving weak map, together with its loop/coloop base lemma, the hyperbola `H_1`
equality remark, and the generalized Lucas inequalities under standard Lean axioms.

## Main declarations
- `isRankPreservingWeakMap_dual`, `hasRankPreservingWeakMap_dual`: duality invariance of
  rank-preserving weak maps.
- `isIso_unif_sum_unif_of_forall_isLoop_or_isColoop`, `tutteEval_sub_pow_realSgn`,
  `tutteEval_ge_pow_rank_mul_pow_nullity_iff`, `tutteEval_gt_pow_rank_mul_pow_nullity_iff`:
  comparison against `x^k y^m` for matroids of rank `k` and nullity `m`.
- `eq_of_isRankPreservingWeakMap_refl_of_isIso`, `tutteEval_sub_tutteEval_realSgn_of_eq`,
  `tutteEval_sub_tutteEval_realSgn`, `tutteEval_ge_of_hasRankPreservingWeakMap_iff`,
  `tutteEval_gt_of_hasRankPreservingWeakMap_iff`: main Tutte comparison theorem for
  rank-preserving weak maps.
- `tutteEval_eq_of_eq_rank_of_ncard_eq_on_hyperbola`: equality along the hyperbola
  `x + y = x * y`.
- `lucas_tutteEval_pos_zero`, `lucas_tutteEval_zero_pos`, `lucas_inequalities`: boundary
  evaluations and the five Lucas inequalities.

## Source correspondence

In `tutte_rpwm.tex`:
- Lemma 3 (`tutte_rpwm.tex:216-218`): `isRankPreservingWeakMap_dual`,
  `hasRankPreservingWeakMap_dual`.
- Lemma 4 (`tutte_rpwm.tex:234-277`, `\label{lc}`):
  `isIso_unif_sum_unif_of_forall_isLoop_or_isColoop`, `tutteEval_sub_pow_realSgn`,
  `tutteEval_ge_pow_rank_mul_pow_nullity_iff`, `tutteEval_gt_pow_rank_mul_pow_nullity_iff`.
- Theorem 2 (`tutte_rpwm.tex:127-129, 281-324`, `\label{main}`):
  `eq_of_isRankPreservingWeakMap_refl_of_isIso`, `tutteEval_sub_tutteEval_realSgn_of_eq`,
  `tutteEval_sub_tutteEval_realSgn`, `tutteEval_ge_of_hasRankPreservingWeakMap_iff`,
  `tutteEval_gt_of_hasRankPreservingWeakMap_iff`.
- Hyperbola `H_1` equality remark (`tutte_rpwm.tex:132-134`):
  `tutteEval_eq_of_eq_rank_of_ncard_eq_on_hyperbola`.
- Theorem 1 (`tutte_rpwm.tex:114-123`, `\label{lucas}`): `lucas_tutteEval_pos_zero`,
  `lucas_tutteEval_zero_pos`, `lucas_inequalities`.
-/

public section

open Set Function Matroid

namespace Papers.arxiv_2501_15606

section Duality

/-- A rank-preserving weak map `φ` from `M` to `N` is also a rank-preserving weak map from `M✶`
to `N✶`. -/
theorem isRankPreservingWeakMap_dual {α β : Type*} {M : Matroid α} {N : Matroid β}
    [M.Finite] [N.Finite] {φ : M.E ≃ N.E} (hφ : M.IsRankPreservingWeakMap N φ) :
    M✶.IsRankPreservingWeakMap N✶ (φ : M✶.E ≃ N✶.E) :=
  hφ.dual

/-- Existence of a rank-preserving weak map is preserved under matroid duality. -/
theorem hasRankPreservingWeakMap_dual {α β : Type*} {M : Matroid α} {N : Matroid β}
    [M.Finite] [N.Finite] (h : M.HasRankPreservingWeakMap N) :
    M✶.HasRankPreservingWeakMap N✶ := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨(φ : M✶.E ≃ N✶.E), hφ.dual⟩

end Duality

section LoopColoopComparison

private lemma realSgn_add_add_of_zero_or_eq {a b c : ℝ}
    (ha : a = 0 ∨ realSgn a = realSgn c) (hb : b = 0 ∨ realSgn b = realSgn c) :
    realSgn (a + b + c) = realSgn c := by
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rw [zero_add, zero_add]
  · rw [zero_add]
    exact (realSgn_add_of_eq hb).trans hb
  · rw [add_zero]
    exact (realSgn_add_of_eq ha).trans ha
  · have hab : realSgn (a + b) = realSgn c :=
      (realSgn_add_of_eq (ha.trans hb.symm)).trans ha
    exact (realSgn_add_of_eq hab).trans hab

private lemma induction_ncard_ground {α : Type*} (P : ∀ M : Matroid α, [M.Finite] → Prop)
    (hstep : ∀ M : Matroid α, [M.Finite] →
      (∀ K : Matroid α, [K.Finite] → K.E.ncard < M.E.ncard → P K) → P M)
    (M : Matroid α) [M.Finite] : P M := by
  suffices ∀ (n : ℕ) (K : Matroid α) [K.Finite], K.E.ncard ≤ n → P K from
    this M.E.ncard M le_rfl
  intro n
  induction n with
  | zero =>
    intro K _ h0
    exact hstep K fun L _ hlt ↦ False.elim (by omega)
  | succ n ih =>
    intro K _ hle
    rcases eq_or_lt_of_le hle with _ | hlt
    · exact hstep K fun L _ hlt' ↦ ih L (by omega)
    · exact ih K (Nat.lt_succ_iff.mp hlt)

/-- A finite matroid in which every ground element is either a loop or a coloop is isomorphic to
`U_{k,k} ⊕ U_{0,m}`, where `k` is its rank and `m` is its nullity. -/
theorem isIso_unif_sum_unif_of_forall_isLoop_or_isColoop {α : Type*} {M : Matroid α}
    [M.Finite] (h : ∀ e ∈ M.E, M.IsLoop e ∨ M.IsColoop e) :
    M.IsIso ((unif M.rank M.rank).sum (unif 0 (M.nullity M.E))) := by
  classical
  have hB_eq : ∀ B : Set α, M.IsBase B → B = M.coloops := by
    intro B hB
    ext e
    rw [← isColoop_iff_mem_coloops]
    refine ⟨fun heB ↦ ?_, fun hec ↦ hec.mem_of_isBase hB⟩
    rcases h e (hB.subset_ground heB) with hloop | hcoloop
    · exact False.elim (hloop.not_indep_of_mem heB hB.indep)
    · exact hcoloop
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  have hcol_base : M.IsBase M.coloops := hB_eq B₀ hB₀ ▸ hB₀
  have hcol_card : M.coloops.ncard = M.rank := hcol_base.ncard_eq_rank
  have hcol_sub : M.coloops ⊆ M.E := fun e he ↦ (isColoop_iff_mem_coloops.mpr he).mem_ground
  have hloops_eq : M.loops = M.E \ M.coloops := by
    ext e
    rw [← isLoop_iff, mem_sdiff, ← isColoop_iff_mem_coloops]
    refine ⟨fun hl ↦ ⟨hl.mem_ground, hl.not_isColoop⟩, fun ⟨heE, hnc⟩ ↦ ?_⟩
    exact (h e heE).resolve_right hnc
  have hloops_card : M.loops.ncard = M.nullity M.E := by
    have hsplit : M.loops.ncard + M.coloops.ncard = M.E.ncard := by
      rw [hloops_eq]
      exact ncard_sdiff_add_ncard_of_subset hcol_sub M.ground_finite
    have hrk := M.rk_add_nullity (X := M.E) (by simpa using M.ground_finite)
    rw [inter_self, rk_ground] at hrk
    omega
  have hcol_fin : M.coloops.Finite := M.ground_finite.subset hcol_sub
  have hloops_fin : M.loops.Finite := M.ground_finite.subset (hloops_eq ▸ sdiff_subset)
  have : Finite M.coloops := hcol_fin.to_subtype
  have : Finite M.loops := hloops_fin.to_subtype
  have hc_nat : Nat.card M.coloops = M.rank := by
    rw [Nat.card_coe_set_eq, hcol_card]
  have hl_nat : Nat.card M.loops = M.nullity M.E := by
    rw [Nat.card_coe_set_eq, hloops_card]
  let eC : M.coloops ≃ Fin M.rank := Finite.equivFinOfCardEq hc_nat
  let eL : M.loops ≃ Fin (M.nullity M.E) := Finite.equivFinOfCardEq hl_nat
  let S := (unif M.rank M.rank).sum (unif 0 (M.nullity M.E))
  have hSE : S.E = univ := by
    rw [sum_ground, unif_ground, unif_ground]
    ext z
    rcases z with a | b <;> simp
  let φ₁ : M.E ≃ M.coloops ⊕ M.loops :=
    { toFun := fun x ↦ if hx : M.IsColoop x.1 then
        Sum.inl ⟨x.1, isColoop_iff_mem_coloops.mp hx⟩
      else Sum.inr ⟨x.1, isLoop_iff.mp ((h x.1 x.2).resolve_right hx)⟩
      invFun := Sum.elim (fun x ↦ ⟨x.1, hcol_sub x.2⟩)
        (fun y ↦ ⟨y.1, (hloops_eq.subset y.2).1⟩)
      left_inv := fun x ↦ by dsimp; split_ifs <;> rfl
      right_inv := by
        rintro (x | y)
        · have hx : M.IsColoop x.1 := isColoop_iff_mem_coloops.mpr x.2
          simp [hx]
        · have hy : ¬ M.IsColoop y.1 := (isLoop_iff.mpr y.2).not_isColoop
          simp [hy] }
  let φ : M.E ≃ S.E :=
    (φ₁.trans (Equiv.sumCongr eC eL)).trans
      ((Equiv.Set.univ _).symm.trans (Set.equivOfEq hSE.symm))
  refine ⟨Iso.ofForallIndep φ fun I ↦ ?_⟩
  have hleft : M.Indep ((↑) '' I) ↔ ∀ x ∈ I, M.IsColoop x.1 := by
    refine ⟨fun hI x hxI ↦ ?_, fun hcol ↦ hcol_base.indep.subset ?_⟩
    · refine (h x.1 x.2).resolve_left fun hl ↦ ?_
      exact hl.not_indep_of_mem (mem_image_of_mem Subtype.val hxI) hI
    · rintro _ ⟨x, hxI, rfl⟩
      exact isColoop_iff_mem_coloops.mp (hcol x hxI)
  have hφ_coe (x : M.E) :
      (φ x : Fin M.rank ⊕ Fin (M.nullity M.E)) =
        if hx : M.IsColoop x.1 then
          Sum.inl (eC ⟨x.1, isColoop_iff_mem_coloops.mp hx⟩)
        else
          Sum.inr (eL ⟨x.1, isLoop_iff.mp ((h x.1 x.2).resolve_right hx)⟩) := by
    change ((φ₁.trans (Equiv.sumCongr eC eL)) x) = _
    dsimp only [Equiv.trans_apply, φ₁, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  have hright : S.Indep ((↑) '' (φ '' I)) ↔ ∀ x ∈ I, M.IsColoop x.1 := by
    rw [sum_indep_iff, unif_indep_iff, unif_indep_iff, Nat.cast_zero, nonpos_iff_eq_zero,
      encard_eq_zero]
    have hcard : (Sum.inl ⁻¹' ((↑) '' (φ '' I) :
        Set (Fin M.rank ⊕ Fin (M.nullity M.E)))).encard ≤ M.rank := by
      have hsub := encard_mono (subset_univ (Sum.inl ⁻¹' ((↑) '' (φ '' I) :
        Set (Fin M.rank ⊕ Fin (M.nullity M.E)))))
      simpa using hsub
    rw [and_iff_right hcard]
    constructor
    · intro hempty x hxI
      by_contra hnc
      let b : Fin (M.nullity M.E) := eL ⟨x.1, isLoop_iff.mp ((h x.1 x.2).resolve_right hnc)⟩
      have hcoe : (φ x : Fin M.rank ⊕ Fin (M.nullity M.E)) = Sum.inr b := by
        rw [hφ_coe x]
        split_ifs
        rfl
      have hmem : b ∈ Sum.inr ⁻¹' ((↑) '' (φ '' I) :
          Set (Fin M.rank ⊕ Fin (M.nullity M.E))) :=
        ⟨φ x, ⟨x, hxI, rfl⟩, hcoe⟩
      rw [hempty] at hmem
      exact hmem
    · intro hcol
      ext b
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨x, hxI, rfl⟩, hx⟩
      have hxcol := hcol x hxI
      have hcoe : (φ x : Fin M.rank ⊕ Fin (M.nullity M.E)) =
          Sum.inl (eC ⟨x.1, isColoop_iff_mem_coloops.mp hxcol⟩) := by
        rw [hφ_coe x]
        split_ifs
        rfl
      rw [hcoe] at hx
      exact Sum.inl_ne_inr hx
  rw [hleft, hright]

/-- Sign comparison for `T(M; x, y) - x^k y^m` when `M` is not isomorphic to `U_{k,k} ⊕ U_{0,m}`.
-/
theorem tutteEval_sub_pow_realSgn {α : Type*} {M : Matroid α} [M.Finite] {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hne : ¬ M.IsIso ((unif M.rank M.rank).sum (unif 0 (M.nullity M.E)))) :
    realSgn (tutteEval M x y - x ^ M.rank * y ^ M.nullity M.E) = realSgn (x + y - x * y) := by
  refine induction_ncard_ground (fun K _ ↦
    ¬ K.IsIso ((unif K.rank K.rank).sum (unif 0 (K.nullity K.E))) →
      realSgn (tutteEval K x y - x ^ K.rank * y ^ K.nullity K.E) = realSgn (x + y - x * y))
    ?_ M hne
  intro K _ ih hKne
  have hex : ∃ e ∈ K.E, ¬ K.IsLoop e ∧ ¬ K.IsColoop e := by
    by_contra hall
    push Not at hall
    refine hKne (isIso_unif_sum_unif_of_forall_isLoop_or_isColoop fun e he ↦ ?_)
    exact or_iff_not_imp_left.mpr (hall e he)
  obtain ⟨e, he, hl, hc⟩ := hex
  have hnl : K.IsNonloop e := isNonloop_of_not_isLoop he hl
  have hdel_card : (K ＼ {e}).E.ncard + 1 = K.E.ncard := by
    rw [delete_ground]
    exact ncard_sdiff_singleton_add_one he K.ground_finite
  have hcon_card : (K ／ {e}).E.ncard + 1 = K.E.ncard := by
    rw [contract_ground]
    exact ncard_sdiff_singleton_add_one he K.ground_finite
  have hrk_pos : 1 ≤ K.rank := by
    calc
      1 = ({e} : Set α).ncard := (ncard_singleton e).symm
      _ = K.rk {e} := hnl.indep.rk_eq_ncard.symm
      _ ≤ K.rank := K.rk_le_rank {e}
  have hrk_del : (K ＼ {e}).rank = K.rank := deleteElem_rank_eq_of_not_isColoop hc
  have hrk_con : (K ／ {e}).rank + 1 = K.rank := hnl.contractElem_rank_add_one_eq
  have hnull_K : K.rank + K.nullity K.E = K.E.ncard := by
    have h := K.rk_add_nullity (X := K.E) (by simpa using K.ground_finite)
    rwa [inter_self, rk_ground] at h
  have hnull_del : (K ＼ {e}).rank + (K ＼ {e}).nullity (K ＼ {e}).E = (K ＼ {e}).E.ncard := by
    have h := (K ＼ {e}).rk_add_nullity (X := (K ＼ {e}).E) (by simpa using (K ＼ {e}).ground_finite)
    rwa [inter_self, rk_ground] at h
  have hnull_con : (K ／ {e}).rank + (K ／ {e}).nullity (K ／ {e}).E = (K ／ {e}).E.ncard := by
    have h := (K ／ {e}).rk_add_nullity (X := (K ／ {e}).E) (by simpa using (K ／ {e}).ground_finite)
    rwa [inter_self, rk_ground] at h
  have hnull_pos : 1 ≤ K.nullity K.E := by
    have hle : (K ＼ {e}).rank ≤ (K ＼ {e}).E.ncard := by omega
    omega
  let k : ℕ := K.rank - 1
  let m : ℕ := K.nullity K.E - 1
  have hk_eq : K.rank = k + 1 := by omega
  have hm_eq : K.nullity K.E = m + 1 := by omega
  have hrk_del' : (K ＼ {e}).rank = k + 1 := by omega
  have hnull_del' : (K ＼ {e}).nullity (K ＼ {e}).E = m := by omega
  have hrk_con' : (K ／ {e}).rank = k := by omega
  have hnull_con' : (K ／ {e}).nullity (K ／ {e}).E = m + 1 := by omega
  let a : ℝ := tutteEval (K ＼ {e}) x y - x ^ (k + 1) * y ^ m
  let b : ℝ := tutteEval (K ／ {e}) x y - x ^ k * y ^ (m + 1)
  let c : ℝ := x ^ k * y ^ m * (x + y - x * y)
  have hsplit : tutteEval K x y - x ^ K.rank * y ^ K.nullity K.E = a + b + c := by
    rw [tutteEval_eq_add_of_not_isLoop_of_not_isColoop he hl hc x y, hk_eq, hm_eq]
    dsimp only [a, b, c]
    simp only [pow_succ]
    ring
  have ha : a = 0 ∨ realSgn a = realSgn c := by
    have hc_sgn : realSgn c = realSgn (x + y - x * y) :=
      realSgn_pos_mul (mul_pos (pow_pos hx k) (pow_pos hy m))
    by_cases hiso : (K ＼ {e}).IsIso
        ((unif (K ＼ {e}).rank (K ＼ {e}).rank).sum (unif 0 ((K ＼ {e}).nullity (K ＼ {e}).E)))
    · left
      have h1 := tutteEval_eq_of_isIso hiso x y
      rw [unif_sum_unif_tutteEval, hrk_del', hnull_del'] at h1
      dsimp only [a]
      linarith
    · right
      have h1 := ih (K ＼ {e}) (by omega) hiso
      rw [hrk_del', hnull_del'] at h1
      exact h1.trans hc_sgn.symm
  have hb : b = 0 ∨ realSgn b = realSgn c := by
    have hc_sgn : realSgn c = realSgn (x + y - x * y) :=
      realSgn_pos_mul (mul_pos (pow_pos hx k) (pow_pos hy m))
    by_cases hiso : (K ／ {e}).IsIso
        ((unif (K ／ {e}).rank (K ／ {e}).rank).sum (unif 0 ((K ／ {e}).nullity (K ／ {e}).E)))
    · left
      have h1 := tutteEval_eq_of_isIso hiso x y
      rw [unif_sum_unif_tutteEval, hrk_con', hnull_con'] at h1
      dsimp only [b]
      linarith
    · right
      have h1 := ih (K ／ {e}) (by omega) hiso
      rw [hrk_con', hnull_con'] at h1
      exact h1.trans hc_sgn.symm
  have hc_sgn : realSgn c = realSgn (x + y - x * y) :=
    realSgn_pos_mul (mul_pos (pow_pos hx k) (pow_pos hy m))
  rw [hsplit, realSgn_add_add_of_zero_or_eq ha hb, hc_sgn]

/-- Non-strict comparison of `T(M; x, y)` against `x^k y^m` for `x, y > 0`. -/
theorem tutteEval_ge_pow_rank_mul_pow_nullity_iff {α : Type*} {M : Matroid α} [M.Finite]
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    tutteEval M x y ≥ x ^ M.rank * y ^ M.nullity M.E ↔
      x + y ≥ x * y ∨ M.IsIso ((unif M.rank M.rank).sum (unif 0 (M.nullity M.E))) := by
  by_cases hiso : M.IsIso ((unif M.rank M.rank).sum (unif 0 (M.nullity M.E)))
  · have heq := tutteEval_eq_of_isIso hiso x y
    rw [unif_sum_unif_tutteEval] at heq
    simp [heq, hiso]
  · have hsgn := tutteEval_sub_pow_realSgn hx hy hiso
    rw [ge_iff_le, ← sub_nonneg, ← realSgn_ge_zero_iff, hsgn, realSgn_ge_zero_iff,
      sub_nonneg, ← ge_iff_le]
    simp [hiso]

/-- Strict comparison of `T(M; x, y)` against `x^k y^m` when `x, y > 0` and `M` is not isomorphic
to `U_{k,k} ⊕ U_{0,m}`. -/
theorem tutteEval_gt_pow_rank_mul_pow_nullity_iff {α : Type*} {M : Matroid α} [M.Finite]
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hne : ¬ M.IsIso ((unif M.rank M.rank).sum (unif 0 (M.nullity M.E)))) :
    tutteEval M x y > x ^ M.rank * y ^ M.nullity M.E ↔ x + y > x * y := by
  have hsgn := tutteEval_sub_pow_realSgn hx hy hne
  rw [gt_iff_lt, ← sub_pos, ← realSgn_eq_one_iff, hsgn, realSgn_eq_one_iff, sub_pos,
    ← gt_iff_lt]

end LoopColoopComparison

section MainTheorem

/-- If `M` and `N` share the same ground set, the identity map is a rank-preserving weak map from
`M` to `N`, and `M` is isomorphic to `N`, then `M = N`. -/
theorem eq_of_isRankPreservingWeakMap_refl_of_isIso {α : Type*} {M N : Matroid α}
    [M.Finite] [N.Finite] (hE : M.E = N.E)
    (hφ : M.IsRankPreservingWeakMap N (Set.equivOfEq hE)) (hiso : M.IsIso N) :
    M = N := by
  have hsub : {B : Set α | N.IsBase B} ⊆ {B : Set α | M.IsBase B} := by
    intro B hB
    have hBsub : B ⊆ N.E := hB.subset_ground
    let B₀ : Set N.E := {x : N.E | (x : α) ∈ B}
    have hB₀_eq : ((↑) '' B₀ : Set α) = B := by
      ext y
      simp only [B₀, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hBsub hy, hy⟩⟩
    have hB₀ : N.IsBase ((↑) '' B₀) := hB₀_eq.symm ▸ hB
    have hMB := ((isRankPreservingWeakMap_iff_forall_isBase (Set.equivOfEq hE)).mp hφ).2 B₀ hB₀
    have hMB_eq : ((↑) '' ((Set.equivOfEq hE).symm '' B₀) : Set α) = B := by
      ext x
      simp only [B₀, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨a, ⟨b, hbB, rfl⟩, rfl⟩
        exact hbB
      · intro hx
        exact ⟨(Set.equivOfEq hE).symm ⟨x, hBsub hx⟩, ⟨⟨x, hBsub hx⟩, hx, rfl⟩, rfl⟩
    exact hMB_eq ▸ hMB
  have hcard : {B : Set α | M.IsBase B}.ncard = {B : Set α | N.IsBase B}.ncard := by
    have htut := tutteEval_eq_of_isIso hiso 1 1
    rw [tutteEval_one_one_eq_numBases, tutteEval_one_one_eq_numBases,
      numBases_def, numBases_def, Nat.cast_inj] at htut
    exact htut
  have hfin : {B : Set α | M.IsBase B}.Finite :=
    M.ground_finite.powerset.subset fun B hB ↦ hB.subset_ground
  have heq : {B : Set α | N.IsBase B} = {B : Set α | M.IsBase B} :=
    Set.eq_of_subset_of_ncard_le hsub hcard.le hfin
  refine ext_isBase hE fun B _ ↦ ?_
  have hmem : B ∈ {B : Set α | N.IsBase B} ↔ B ∈ {B : Set α | M.IsBase B} := by
    rw [heq]
  exact hmem.symm

private lemma isRankPreservingWeakMap_deleteElem_setCongr {α : Type*} {M N : Matroid α}
    [M.Finite] [N.Finite] (hE : M.E = N.E)
    (hφ : M.IsRankPreservingWeakMap N (Set.equivOfEq hE)) {e : α} (he : e ∈ M.E)
    (hnc : ¬ N.IsColoop e) :
    (M ＼ {e}).IsRankPreservingWeakMap (N ＼ {e})
      (Set.equivOfEq (by rw [delete_ground, delete_ground, hE] :
        (M ＼ {e}).E = (N ＼ {e}).E)) := by
  have hE_del : (M ＼ {e}).E = (N ＼ {e}).E := by
    rw [delete_ground, delete_ground, hE]
  obtain ⟨ψ, hψ_val, hψ⟩ := hφ.deleteElem he hnc
  have hψ_eq : ψ = Set.equivOfEq hE_del := Equiv.ext fun x ↦ Subtype.ext (hψ_val x)
  rwa [hψ_eq] at hψ

private lemma isRankPreservingWeakMap_contractElem_setCongr {α : Type*} {M N : Matroid α}
    [M.Finite] [N.Finite] (hE : M.E = N.E)
    (hφ : M.IsRankPreservingWeakMap N (Set.equivOfEq hE)) {e : α} (he : e ∈ M.E)
    (hnl : ¬ N.IsLoop e) :
    (M ／ {e}).IsRankPreservingWeakMap (N ／ {e})
      (Set.equivOfEq (by rw [contract_ground, contract_ground, hE] :
        (M ／ {e}).E = (N ／ {e}).E)) := by
  have hE_con : (M ／ {e}).E = (N ／ {e}).E := by
    rw [contract_ground, contract_ground, hE]
  obtain ⟨ψ, hψ_val, hψ⟩ := hφ.contractElem he hnl
  have hψ_eq : ψ = Set.equivOfEq hE_con := Equiv.ext fun x ↦ Subtype.ext (hψ_val x)
  rwa [hψ_eq] at hψ

private lemma not_deleteElem_eq_and_contractElem_eq {α : Type*} {M N : Matroid α}
    (hE : M.E = N.E) {e : α} (hMnl : ¬ M.IsLoop e) (hNnl : ¬ N.IsLoop e) (hne : M ≠ N) :
    ¬ (M ＼ {e} = N ＼ {e} ∧ M ／ {e} = N ／ {e}) := by
  rintro ⟨hdel, hcon⟩
  apply hne
  refine ext_indep hE fun I hIE ↦ ?_
  by_cases heI : e ∈ I
  · have heM_nl : M.IsNonloop e := isNonloop_of_not_isLoop (hIE heI) hMnl
    have heN_nl : N.IsNonloop e := isNonloop_of_not_isLoop (hE ▸ hIE heI) hNnl
    have hI_eq : insert e (I \ {e}) = I := by
      rw [insert_sdiff_singleton, insert_eq_of_mem heI]
    have hnot : e ∉ I \ {e} := fun h ↦ h.2 rfl
    have hM_iff : M.Indep I ↔ (M ／ {e}).Indep (I \ {e}) := by
      rw [heM_nl.contractElem_indep_iff, hI_eq, and_iff_right hnot]
    have hN_iff : N.Indep I ↔ (N ／ {e}).Indep (I \ {e}) := by
      rw [heN_nl.contractElem_indep_iff, hI_eq, and_iff_right hnot]
    rw [hM_iff, hN_iff, hcon]
  · have hdisj : Disjoint I {e} := disjoint_singleton_right.mpr heI
    have hM_iff : M.Indep I ↔ (M ＼ {e}).Indep I := by
      rw [delete_indep_iff, and_iff_left hdisj]
    have hN_iff : N.Indep I ↔ (N ＼ {e}).Indep I := by
      rw [delete_indep_iff, and_iff_left hdisj]
    rw [hM_iff, hN_iff, hdel]

/-- Same-ground-set sign comparison for `T(M; x, y) - T(N; x, y)` when `M ≠ N` and the
identity map is a rank-preserving weak map from `M` to `N`. -/
theorem tutteEval_sub_tutteEval_realSgn_of_eq {α : Type*} {M N : Matroid α}
    [M.Finite] [N.Finite] (hE : M.E = N.E)
    (hφ : M.IsRankPreservingWeakMap N (Set.equivOfEq hE)) (hne : M ≠ N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    realSgn (tutteEval M x y - tutteEval N x y) = realSgn (x + y - x * y) := by
  let P : ∀ K : Matroid α, [K.Finite] → Prop := fun K _ ↦
    ∀ L : Matroid α, [L.Finite] → ∀ hKL : K.E = L.E,
      K.IsRankPreservingWeakMap L (Set.equivOfEq hKL) → K ≠ L →
        realSgn (tutteEval K x y - tutteEval L x y) = realSgn (x + y - x * y)
  refine induction_ncard_ground P ?_ M N hE hφ hne
  intro K _ ih L _ hKL hψ hKLne
  by_cases hloopcol : ∀ e ∈ L.E, L.IsLoop e ∨ L.IsColoop e
  · have hLiso := isIso_unif_sum_unif_of_forall_isLoop_or_isColoop hloopcol
    have hrk : K.rank = L.rank := ((isRankPreservingWeakMap_iff_rank_eq _).mp hψ).2
    have hnull : K.nullity K.E = L.nullity L.E := by
      have hK := K.rk_add_nullity (X := K.E) (by simpa using K.ground_finite)
      have hL := L.rk_add_nullity (X := L.E) (by simpa using L.ground_finite)
      rw [inter_self, rk_ground] at hK hL
      have hcard : K.E.ncard = L.E.ncard := congrArg Set.ncard hKL
      omega
    have hLiso' : L.IsIso ((unif K.rank K.rank).sum (unif 0 (K.nullity K.E))) := by
      rwa [hrk, hnull]
    have hKnotiso : ¬ K.IsIso ((unif K.rank K.rank).sum (unif 0 (K.nullity K.E))) := by
      intro hKiso
      exact hKLne (eq_of_isRankPreservingWeakMap_refl_of_isIso hKL hψ (hKiso.trans hLiso'.symm))
    have hLeval := tutteEval_eq_of_isIso hLiso' x y
    rw [unif_sum_unif_tutteEval] at hLeval
    rw [hLeval]
    exact tutteEval_sub_pow_realSgn hx hy hKnotiso
  · push Not at hloopcol
    obtain ⟨e, heL, hLnl, hLnc⟩ := hloopcol
    have heK : e ∈ K.E := hKL ▸ heL
    have himg : ((Set.equivOfEq hKL) ⟨e, heK⟩ : α) = e := rfl
    have hKnl : ¬ K.IsLoop e := fun hl ↦
      hLnl (by simpa [himg] using hψ.isLoop heK hl)
    have hKnc : ¬ K.IsColoop e := fun hc ↦
      hLnc (by simpa [himg] using hψ.isColoop heK hc)
    have htK := tutteEval_eq_add_of_not_isLoop_of_not_isColoop heK hKnl hKnc x y
    have htL := tutteEval_eq_add_of_not_isLoop_of_not_isColoop heL hLnl hLnc x y
    have hdiff : tutteEval K x y - tutteEval L x y =
        (tutteEval (K ＼ {e}) x y - tutteEval (L ＼ {e}) x y) +
          (tutteEval (K ／ {e}) x y - tutteEval (L ／ {e}) x y) := by
      rw [htK, htL]
      ring
    have hdel_card : (K ＼ {e}).E.ncard < K.E.ncard := by
      rw [delete_ground]
      have h1 := ncard_sdiff_singleton_add_one heK K.ground_finite
      omega
    have hcon_card : (K ／ {e}).E.ncard < K.E.ncard := by
      rw [contract_ground]
      have h1 := ncard_sdiff_singleton_add_one heK K.ground_finite
      omega
    have hE_del : (K ＼ {e}).E = (L ＼ {e}).E := by rw [delete_ground, delete_ground, hKL]
    have hE_con : (K ／ {e}).E = (L ／ {e}).E := by rw [contract_ground, contract_ground, hKL]
    have hψ_del := isRankPreservingWeakMap_deleteElem_setCongr hKL hψ heK hLnc
    have hψ_con := isRankPreservingWeakMap_contractElem_setCongr hKL hψ heK hLnl
    have hnot_both := not_deleteElem_eq_and_contractElem_eq hKL hKnl hLnl hKLne
    rw [hdiff]
    by_cases hdel_eq : K ＼ {e} = L ＼ {e}
    · have hcon_ne : K ／ {e} ≠ L ／ {e} := fun hcon_eq ↦ hnot_both ⟨hdel_eq, hcon_eq⟩
      rw [hdel_eq, sub_self, zero_add]
      exact ih (K ／ {e}) hcon_card (L ／ {e}) hE_con hψ_con hcon_ne
    · by_cases hcon_eq : K ／ {e} = L ／ {e}
      · rw [hcon_eq, sub_self, add_zero]
        exact ih (K ＼ {e}) hdel_card (L ＼ {e}) hE_del hψ_del hdel_eq
      · have hs1 := ih (K ＼ {e}) hdel_card (L ＼ {e}) hE_del hψ_del hdel_eq
        have hs2 := ih (K ／ {e}) hcon_card (L ／ {e}) hE_con hψ_con hcon_eq
        exact (realSgn_add_of_eq (hs1.trans hs2.symm)).trans hs1

/-- Sign comparison for `T(M; x, y) - T(N; x, y)` whenever `M` admits a rank-preserving weak map
onto `N` and `M` is not isomorphic to `N`. -/
theorem tutteEval_sub_tutteEval_realSgn {α β : Type*} {M : Matroid α} {N : Matroid β}
    [M.Finite] [N.Finite] (h : M.HasRankPreservingWeakMap N) (hne : ¬ M.IsIso N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    realSgn (tutteEval M x y - tutteEval N x y) = realSgn (x + y - x * y) := by
  obtain ⟨φ, hφ⟩ := h
  let fM : M.E → α := Subtype.val
  let fN : M.E → β := fun z ↦ (φ z : β)
  let M' : Matroid M.E := M.comap fM
  let N' : Matroid M.E := N.comap fN
  have hM'E : M'.E = univ := by
    rw [comap_ground_eq]
    ext z
    simp [fM]
  have hN'E : N'.E = univ := by
    rw [comap_ground_eq]
    ext z
    simp [fN]
  have hE' : M'.E = N'.E := hM'E.trans hN'E.symm
  have : M'.Finite :=
    ⟨by rw [comap_ground_eq]; exact M.ground_finite.preimage fun _ _ _ _ h ↦ Subtype.ext h⟩
  have : N'.Finite :=
    ⟨by
      rw [comap_ground_eq]
      exact N.ground_finite.preimage fun _ _ _ _ h ↦ φ.injective (Subtype.ext h)⟩
  let eM_eq : M'.E ≃ M.E := Equiv.subtypeUnivEquiv fun z ↦ hM'E ▸ mem_univ z
  let eM : M'.Iso M := Iso.ofForallIndep eM_eq fun I ↦ by
    have himg : fM '' ((↑) '' I) = (↑) '' (eM_eq '' I) := by
      ext a
      simp only [mem_image]
      constructor
      · rintro ⟨w, ⟨z, hzI, rfl⟩, rfl⟩
        exact ⟨eM_eq z, ⟨z, hzI, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨z, hzI, rfl⟩, rfl⟩
        exact ⟨z.1, ⟨z, hzI, rfl⟩, rfl⟩
    rw [comap_indep_iff, and_iff_left (Subtype.val_injective.injOn), himg]
  let eN_eq : N'.E ≃ N.E :=
    { toFun := fun z ↦ φ z.1
      invFun := fun w ↦ ⟨φ.symm w, hN'E ▸ mem_univ _⟩
      left_inv := fun z ↦ Subtype.ext (φ.symm_apply_apply z.1)
      right_inv := fun w ↦ φ.apply_symm_apply w }
  let eN : N'.Iso N := Iso.ofForallIndep eN_eq fun I ↦ by
    have himg : fN '' ((↑) '' I) = (↑) '' (eN_eq '' I) := by
      ext b
      simp only [mem_image]
      constructor
      · rintro ⟨w, ⟨z, hzI, rfl⟩, rfl⟩
        exact ⟨eN_eq z, ⟨z, hzI, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨z, hzI, rfl⟩, rfl⟩
        exact ⟨z.1, ⟨z, hzI, rfl⟩, rfl⟩
    have hinj : Injective fN := fun z₁ z₂ h ↦ φ.injective (Subtype.ext h)
    rw [comap_indep_iff, and_iff_left hinj.injOn, himg]
  have hφ' : M'.IsRankPreservingWeakMap N' (Set.equivOfEq hE') := by
    have h1 := (eM.isRankPreservingWeakMap.trans hφ).trans eN.symm.isRankPreservingWeakMap
    convert h1 using 1
    ext z
    simp [eM, eN, eM_eq, eN_eq]
  have hne' : M' ≠ N' := by
    intro heq
    have h1 : N'.IsIso M := heq ▸ ⟨eM⟩
    exact hne (h1.symm.trans ⟨eN⟩)
  rw [← tutteEval_eq_of_iso eM x y, ← tutteEval_eq_of_iso eN x y]
  exact tutteEval_sub_tutteEval_realSgn_of_eq hE' hφ' hne' hx hy

/-- Main comparison theorem for rank-preserving weak maps: for `x, y > 0`,
`T(M; x, y) ≥ T(N; x, y)` if and only if `x + y ≥ x * y` or `M ≅ N`. -/
theorem tutteEval_ge_of_hasRankPreservingWeakMap_iff {α β : Type*} {M : Matroid α}
    {N : Matroid β} [M.Finite] [N.Finite] (h : M.HasRankPreservingWeakMap N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    tutteEval M x y ≥ tutteEval N x y ↔ x + y ≥ x * y ∨ M.IsIso N := by
  by_cases hiso : M.IsIso N
  · simp [tutteEval_eq_of_isIso hiso x y, hiso]
  · have hsgn := tutteEval_sub_tutteEval_realSgn h hiso hx hy
    rw [ge_iff_le, ← sub_nonneg, ← realSgn_ge_zero_iff, hsgn, realSgn_ge_zero_iff,
      sub_nonneg, ← ge_iff_le]
    simp [hiso]

/-- Strict comparison theorem for rank-preserving weak maps: for `x, y > 0` and non-isomorphic `M`
and `N`, `T(M; x, y) > T(N; x, y)` if and only if `x + y > x * y`. -/
theorem tutteEval_gt_of_hasRankPreservingWeakMap_iff {α β : Type*} {M : Matroid α}
    {N : Matroid β} [M.Finite] [N.Finite] (h : M.HasRankPreservingWeakMap N)
    (hne : ¬ M.IsIso N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    tutteEval M x y > tutteEval N x y ↔ x + y > x * y := by
  have hsgn := tutteEval_sub_tutteEval_realSgn h hne hx hy
  rw [gt_iff_lt, ← sub_pos, ← realSgn_eq_one_iff, hsgn, realSgn_eq_one_iff, sub_pos,
    ← gt_iff_lt]

end MainTheorem

section HyperbolaAndLucas

/-- Along the hyperbola `H_1` (`x + y = x * y`), any two finite matroids of equal rank and equal
ground-set size have identical Tutte polynomial evaluations. -/
theorem tutteEval_eq_of_eq_rank_of_ncard_eq_on_hyperbola {α β : Type*} {M : Matroid α}
    {N : Matroid β} [M.Finite] [N.Finite] (hrk : M.rank = N.rank)
    (hcard : M.E.ncard = N.E.ncard) {x y : ℝ} (hxy : x + y = x * y) :
    tutteEval M x y = tutteEval N x y := by
  rw [tutteEval_eq_on_hyperbola hxy, tutteEval_eq_on_hyperbola hxy, hrk, hcard]

/-- Boundary evaluation along `y = 0`: if `M` admits a rank-preserving weak map onto `N`, then
`T(M; x, 0) ≥ T(N; x, 0)` for every `x > 0`. -/
theorem lucas_tutteEval_pos_zero {α β : Type*} {M : Matroid α} {N : Matroid β}
    [M.Finite] [N.Finite] (h : M.HasRankPreservingWeakMap N) {x : ℝ} (hx : 0 < x) :
    tutteEval M x 0 ≥ tutteEval N x 0 := by
  let y : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have htend : Filter.Tendsto y Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hM : Filter.Tendsto (fun n ↦ tutteEval M x (y n)) Filter.atTop (nhds (tutteEval M x 0)) :=
    (tutteEval_continuous_right M x).continuousAt.tendsto.comp htend
  have hN : Filter.Tendsto (fun n ↦ tutteEval N x (y n)) Filter.atTop (nhds (tutteEval N x 0)) :=
    (tutteEval_continuous_right N x).continuousAt.tendsto.comp htend
  refine le_of_tendsto_of_tendsto' hN hM fun n ↦ ?_
  have hy_pos : 0 < y n := by positivity
  have hy_le : y n ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    linarith
  have hxy : x + y n ≥ x * y n := by
    have hmul : x * y n ≤ x * 1 := mul_le_mul_of_nonneg_left hy_le hx.le
    linarith
  exact (tutteEval_ge_of_hasRankPreservingWeakMap_iff h hx hy_pos).mpr (Or.inl hxy)

/-- Boundary evaluation along `x = 0`: if `M` admits a rank-preserving weak map onto `N`, then
`T(M; 0, y) ≥ T(N; 0, y)` for every `y > 0`. -/
theorem lucas_tutteEval_zero_pos {α β : Type*} {M : Matroid α} {N : Matroid β}
    [M.Finite] [N.Finite] (h : M.HasRankPreservingWeakMap N) {y : ℝ} (hy : 0 < y) :
    tutteEval M 0 y ≥ tutteEval N 0 y := by
  rw [← dual_tutteEval (M := M) y 0, ← dual_tutteEval (M := N) y 0]
  exact lucas_tutteEval_pos_zero (hasRankPreservingWeakMap_dual h) hy

/-- The five Lucas inequalities for a non-isomorphic rank-preserving weak map from `M` to `N`. -/
theorem lucas_inequalities {α β : Type*} {M : Matroid α} {N : Matroid β}
    [M.Finite] [N.Finite] (hne : ¬ M.IsIso N) (h : M.HasRankPreservingWeakMap N) :
    tutteEval M 1 1 > tutteEval N 1 1 ∧
      tutteEval M 2 1 > tutteEval N 2 1 ∧
      tutteEval M 1 2 > tutteEval N 1 2 ∧
      (∀ x : ℝ, 0 < x → tutteEval M x 0 ≥ tutteEval N x 0) ∧
      (∀ y : ℝ, 0 < y → tutteEval M 0 y ≥ tutteEval N 0 y) := by
  refine ⟨?_, ?_, ?_, fun _ hx ↦ lucas_tutteEval_pos_zero h hx,
    fun _ hy ↦ lucas_tutteEval_zero_pos h hy⟩
  · exact (tutteEval_gt_of_hasRankPreservingWeakMap_iff h hne
      (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact (tutteEval_gt_of_hasRankPreservingWeakMap_iff h hne
      (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact (tutteEval_gt_of_hasRankPreservingWeakMap_iff h hne
      (by norm_num) (by norm_num)).mpr (by norm_num)

end HyperbolaAndLucas

end Papers.arxiv_2501_15606

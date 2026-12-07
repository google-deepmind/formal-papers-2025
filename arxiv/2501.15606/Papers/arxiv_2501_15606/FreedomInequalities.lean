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

public import «Papers».arxiv_2501_15606.FreedomDefs
import «Papers».arxiv_2501_15606.MainTheorem

/-!
# Freedom Inequalities and Minor Maps for `arXiv:2501.15606`

Constructs the canonical swap bijection `freerSwapMap` between single-element contractions
`M / {f}` and `M / {g}`, proves that `freerSwapMap` is a rank-preserving weak map when `f` is
freer than `g` and `g` is not a loop, derives the positive-orthant Tutte-polynomial comparison
for contractions and its sharp dual repair for deletions (along with the genuine counterexample
showing `¬ M.IsColoop f` cannot be weakened to `¬ M.IsColoop g`), establishes the counting
inequalities for bases, rank-`k` flats, hyperplanes, circuits, and spanning circuits, and
proves the restriction characterization of relative freedom.

## Main declarations

- `freerSwapMap`, `freerSwapMap_apply_right`, `freerSwapMap_apply_of_ne`,
  `freerSwapMap_symm_apply_left`, `freerSwapMap_symm_apply_of_ne`: canonical swap bijection
  between `(M ／ {f}).E` and `(M ／ {g}).E`.
- `freerSwapMap_isRankPreservingWeakMap`, `contractElem_hasRankPreservingWeakMap`:
  rank-preserving weak map from `M / {f}` to `M / {g}` when `f` is freer than `g` and `g` is
  not a loop.
- `tutteEval_contractElem_ge_iff`, `tutteEval_contractElem_gt_iff`: positive-orthant
  Tutte-polynomial comparison for `M / {f}` and `M / {g}`.
- `cor7_counterexample`, `tutteEval_deleteElem_le_iff`: counterexample showing `¬ M.IsColoop f`
  is required in the deletion comparison, together with the sharp dual theorem.
- `numBasesContaining_ge_of_isFreer`, `numRankFlatsContaining_ge_of_isFreer`,
  `numHyperplanesContaining_ge_of_isFreer`, `numCircuitsContaining_ge_of_isFreer`,
  `isFreer_counting_inequalities`: counting inequalities for bases, rank-`k` flats, hyperplanes,
  and circuits containing `f` versus `g`.
- `numSpanningCircuitsContaining_ge_of_isFreer`: spanning-circuit inequality
  `γ'(f; M) ≥ γ'(g; M)`.
- `numBasesContaining_restrict_insert_lt_of_isCyclicFlat`,
  `isFreer_iff_forall_restrict_numBasesContaining_ge`: cyclic-flat restriction witness and
  restriction characterization of relative freedom.

## Source correspondence

In `tutte_rpwm.tex`:
- `tutte_rpwm.tex:338` (`\label{freermap}`): `freerSwapMap`,
  `freerSwapMap_isRankPreservingWeakMap`, `contractElem_hasRankPreservingWeakMap`.
- Corollary 6 (`tutte_rpwm.tex:362-364`, `\label{combos}`):
  `tutteEval_contractElem_ge_iff`, `tutteEval_contractElem_gt_iff`.
- Corollary 7 (`tutte_rpwm.tex:366-372`, erratum + sharp repair):
  `cor7_counterexample`, `tutteEval_deleteElem_le_iff`.
- Corollary 8 (`tutte_rpwm.tex:376-396`, `\label{cnt}`):
  `numBasesContaining_ge_of_isFreer`, `numRankFlatsContaining_ge_of_isFreer`,
  `numHyperplanesContaining_ge_of_isFreer`, `numCircuitsContaining_ge_of_isFreer`,
  `isFreer_counting_inequalities`.
- Corollary 9 (`tutte_rpwm.tex:406-412`): `numSpanningCircuitsContaining_ge_of_isFreer`.
- Lemma 10 (`tutte_rpwm.tex:414-428`, `\label{restriction}`):
  `numBasesContaining_restrict_insert_lt_of_isCyclicFlat`,
  `isFreer_iff_forall_restrict_numBasesContaining_ge`.
-/

public section

open Set Function Matroid

namespace Papers.arxiv_2501_15606

section FreedomSwapAndWeakMap

variable {α : Type*} {M : Matroid α} {f g : α}

/-- Canonical bijection `φ_{gf} : E(M / {f}) ≃ E(M / {g})` sending `g ↦ f` and fixing every
other element of `E(M) \ {f, g}`. -/
noncomputable def freerSwapMap (hne : f ≠ g) (hf : f ∈ M.E) (hg : g ∈ M.E) :
    (M ／ {f}).E ≃ (M ／ {g}).E := by
  classical
  refine
    { toFun := fun x ↦ if hxg : x.1 = g then ⟨f, ?_⟩ else ⟨x.1, ?_⟩
      invFun := fun y ↦ if hyf : y.1 = f then ⟨g, ?_⟩ else ⟨y.1, ?_⟩
      left_inv := fun x ↦ Subtype.ext ?_
      right_inv := fun y ↦ Subtype.ext ?_ }
  · rw [contract_ground, mem_sdiff, mem_singleton_iff]
    exact ⟨hf, hne⟩
  · have hx : x.1 ∈ M.E \ {f} := (contract_ground M {f}).subset x.2
    rw [contract_ground, mem_sdiff, mem_singleton_iff]
    exact ⟨hx.1, hxg⟩
  · rw [contract_ground, mem_sdiff, mem_singleton_iff]
    exact ⟨hg, hne.symm⟩
  · have hy : y.1 ∈ M.E \ {g} := (contract_ground M {g}).subset y.2
    rw [contract_ground, mem_sdiff, mem_singleton_iff]
    exact ⟨hy.1, hyf⟩
  · have hx : x.1 ∈ M.E \ {f} := (contract_ground M {f}).subset x.2
    dsimp only
    split_ifs with hxg h1 h2
    · exact hxg.symm
    · exact False.elim (h1 rfl)
    · exact False.elim (hx.2 h2)
    · rfl
  · have hy : y.1 ∈ M.E \ {g} := (contract_ground M {g}).subset y.2
    dsimp only
    split_ifs with hyf h1 h2
    · exact hyf.symm
    · exact False.elim (h1 rfl)
    · exact False.elim (hy.2 h2)
    · rfl

/-- Evaluation of `freerSwapMap` at the element `g ∈ (M / {f}).E` yields `f`. -/
lemma freerSwapMap_apply_right (hne : f ≠ g) (hf : f ∈ M.E) (hg : g ∈ M.E)
    {x : (M ／ {f}).E} (hx : (x : α) = g) :
    (freerSwapMap hne hf hg x : α) = f := by
  classical
  unfold freerSwapMap
  dsimp only [Equiv.coe_fn_mk]
  split_ifs
  rfl

/-- Evaluation of `freerSwapMap` at any element `x ∈ (M / {f}).E` other than `g` fixes `x`. -/
lemma freerSwapMap_apply_of_ne (hne : f ≠ g) (hf : f ∈ M.E) (hg : g ∈ M.E)
    {x : (M ／ {f}).E} (hx : (x : α) ≠ g) :
    (freerSwapMap hne hf hg x : α) = x := by
  classical
  unfold freerSwapMap
  dsimp only [Equiv.coe_fn_mk]
  split_ifs with h
  · exact False.elim (hx h)
  · rfl

/-- Evaluation of `(freerSwapMap).symm` at the element `f ∈ (M / {g}).E` yields `g`. -/
lemma freerSwapMap_symm_apply_left (hne : f ≠ g) (hf : f ∈ M.E) (hg : g ∈ M.E)
    {y : (M ／ {g}).E} (hy : (y : α) = f) :
    ((freerSwapMap hne hf hg).symm y : α) = g := by
  classical
  unfold freerSwapMap
  dsimp only [Equiv.coe_fn_symm_mk]
  split_ifs
  rfl

/-- Evaluation of `(freerSwapMap).symm` at any element `y ∈ (M / {g}).E` other than `f`
fixes `y`. -/
lemma freerSwapMap_symm_apply_of_ne (hne : f ≠ g) (hf : f ∈ M.E) (hg : g ∈ M.E)
    {y : (M ／ {g}).E} (hy : (y : α) ≠ f) :
    ((freerSwapMap hne hf hg).symm y : α) = y := by
  classical
  unfold freerSwapMap
  dsimp only [Equiv.coe_fn_symm_mk]
  split_ifs with h
  · exact False.elim (hy h)
  · rfl

/-- If `f` is freer than `g` in `M` and `g` is not a loop of `M`, then `freerSwapMap` is a
rank-preserving weak map from `M / {f}` to `M / {g}`. -/
theorem freerSwapMap_isRankPreservingWeakMap (hfg : IsFreer M f g) (hg : ¬ M.IsLoop g) :
    (M ／ {f}).IsRankPreservingWeakMap (M ／ {g})
      (freerSwapMap hfg.ne hfg.mem_ground_left hfg.mem_ground_right) := by
  have hf : f ∈ M.E := hfg.mem_ground_left
  have hgE : g ∈ M.E := hfg.mem_ground_right
  have hne : f ≠ g := hfg.ne
  have hf_nl : M.IsNonloop f :=
    isNonloop_of_not_isLoop hf (hfg.not_isLoop_left_of_not_isLoop_right hg)
  have hg_nl : M.IsNonloop g := isNonloop_of_not_isLoop hgE hg
  rw [isRankPreservingWeakMap_def]
  refine ⟨fun I hI ↦ ?_, ?_⟩
  · let φ := freerSwapMap hne hf hgE
    let I₀ : Set α := (↑) '' I
    let J₀ : Set α := (↑) '' (φ.symm '' I)
    change (M ／ {f}).Indep J₀
    have hI' : g ∉ I₀ ∧ M.Indep (insert g I₀) := hg_nl.contractElem_indep_iff.mp hI
    rw [hf_nl.contractElem_indep_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, _, hyf⟩
      have hyE : (y : α) ∈ M.E \ {f} := (contract_ground M {f}).subset y.2
      exact hyE.2 hyf
    · by_cases hfI : f ∈ I₀
      · have heq : insert f J₀ = insert g I₀ := by
          ext z
          constructor
          · rintro (rfl | ⟨y, ⟨w, hwI, rfl⟩, rfl⟩)
            · exact Or.inr hfI
            · by_cases hwf : (w : α) = f
              · rw [freerSwapMap_symm_apply_left hne hf hgE hwf]
                exact Or.inl rfl
              · rw [freerSwapMap_symm_apply_of_ne hne hf hgE hwf]
                exact Or.inr ⟨w, hwI, rfl⟩
          · rintro (rfl | hzI)
            · obtain ⟨w, hwI, hwf⟩ := hfI
              exact Or.inr ⟨_, ⟨w, hwI, rfl⟩, freerSwapMap_symm_apply_left hne hf hgE hwf⟩
            · by_cases hzf : z = f
              · exact Or.inl hzf
              · obtain ⟨w, hwI, hwz⟩ := hzI
                have hwf : (w : α) ≠ f := hwz.symm ▸ hzf
                refine Or.inr ⟨_, ⟨w, hwI, rfl⟩, ?_⟩
                rw [freerSwapMap_symm_apply_of_ne hne hf hgE hwf, hwz]
        rw [heq]
        exact hI'.2
      · have hJeq : J₀ = I₀ := by
          ext z
          constructor
          · rintro ⟨y, ⟨w, hwI, rfl⟩, rfl⟩
            have hwf : (w : α) ≠ f := fun h ↦ hfI ⟨w, hwI, h⟩
            rw [freerSwapMap_symm_apply_of_ne hne hf hgE hwf]
            exact ⟨w, hwI, rfl⟩
          · rintro ⟨w, hwI, rfl⟩
            have hwf : (w : α) ≠ f := fun h ↦ hfI ⟨w, hwI, h⟩
            exact ⟨_, ⟨w, hwI, rfl⟩, freerSwapMap_symm_apply_of_ne hne hf hgE hwf⟩
        rw [hJeq]
        have hI₀ : M.Indep I₀ := hI'.2.subset (subset_insert g I₀)
        by_contra hdep
        have hcl_f : f ∈ M.closure I₀ := by
          by_contra hnot
          exact hdep ((hI₀.insert_indep_iff_of_notMem hfI).mpr ⟨hf, hnot⟩)
        obtain ⟨C, hCsub, hC, hfC⟩ := exists_isCircuit_of_mem_closure hcl_f hfI
        have hgcl_C : g ∈ M.closure C := ((isFreer_def M f g).mp hfg).2.2.2 C hC hfC
        have hC_sdiff : C \ {f} ⊆ I₀ := fun w ⟨hwC, hwf⟩ ↦
          (mem_insert_iff.mp (hCsub hwC)).resolve_left hwf
        have hfcl_C : f ∈ M.closure (C \ {f}) := hC.mem_closure_sdiff_singleton_of_mem hfC
        have hC_cl_sub : C ⊆ M.closure (C \ {f}) := fun w hwC ↦ by
          by_cases hwf : w = f
          · exact hwf ▸ hfcl_C
          · exact M.mem_closure_of_mem' ⟨hwC, hwf⟩ (hC.subset_ground hwC)
        have hgcl_I : g ∈ M.closure I₀ :=
          (M.closure_subset_closure hC_sdiff)
            (M.closure_subset_closure_of_subset_closure hC_cl_sub hgcl_C)
        exact ((hI₀.insert_indep_iff_of_notMem hI'.1).mp hI'.2).2 hgcl_I
  · have hadd : (M ／ {f}).eRank + 1 = (M ／ {g}).eRank + 1 :=
      hf_nl.contractElem_eRank_add_one_eq.trans hg_nl.contractElem_eRank_add_one_eq.symm
    cases hf_er : (M ／ {f}).eRank with
    | top =>
      cases hg_er : (M ／ {g}).eRank with
      | top => rfl
      | coe b =>
        rw [hf_er, hg_er, top_add, ← Nat.cast_one, ← Nat.cast_add] at hadd
        exact False.elim (ENat.top_ne_natCast (b + 1) hadd)
    | coe a =>
      cases hg_er : (M ／ {g}).eRank with
      | top =>
        rw [hf_er, hg_er, top_add, ← Nat.cast_one, ← Nat.cast_add] at hadd
        exact False.elim (ENat.natCast_ne_top (a + 1) hadd)
      | coe b =>
        rw [hf_er, hg_er, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj] at hadd
        congr 1
        omega

/-- Existence of a rank-preserving weak map from `M / {f}` to `M / {g}` when `f` is freer
than `g` in `M` and `g` is not a loop of `M`. -/
theorem contractElem_hasRankPreservingWeakMap (hfg : IsFreer M f g) (hg : ¬ M.IsLoop g) :
    (M ／ {f}).HasRankPreservingWeakMap (M ／ {g}) :=
  ⟨freerSwapMap hfg.ne hfg.mem_ground_left hfg.mem_ground_right,
    freerSwapMap_isRankPreservingWeakMap hfg hg⟩

end FreedomSwapAndWeakMap

section TutteComparisonsAndErratum

/-- Positive-orthant Tutte-polynomial comparison for single-element contractions under relative
freedom: for `x, y > 0`, if `f` is freer than `g` in a finite matroid `M` and `g` is not a loop,
then `T(M / {f}; x, y) ≥ T(M / {g}; x, y)` if and only if `x + y ≥ x * y` or
`M / {f} ≅ M / {g}`. -/
theorem tutteEval_contractElem_ge_iff {α : Type*} {M : Matroid α} [M.Finite] {f g : α}
    (hfg : IsFreer M f g) (hg : ¬ M.IsLoop g) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    tutteEval (M ／ {f}) x y ≥ tutteEval (M ／ {g}) x y ↔
      x + y ≥ x * y ∨ (M ／ {f}).IsIso (M ／ {g}) :=
  tutteEval_ge_of_hasRankPreservingWeakMap_iff
    (contractElem_hasRankPreservingWeakMap hfg hg) hx hy

/-- Strict positive-orthant Tutte-polynomial comparison for non-isomorphic contractions under
relative freedom: for `x, y > 0`, if `f` is freer than `g` in a finite matroid `M`, `g` is not
a loop, and `M / {f}` is not isomorphic to `M / {g}`, then
`T(M / {f}; x, y) > T(M / {g}; x, y)` if and only if `x + y > x * y`. -/
theorem tutteEval_contractElem_gt_iff {α : Type*} {M : Matroid α} [M.Finite] {f g : α}
    (hfg : IsFreer M f g) (hg : ¬ M.IsLoop g) (hne : ¬ (M ／ {f}).IsIso (M ／ {g}))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    tutteEval (M ／ {f}) x y > tutteEval (M ／ {g}) x y ↔ x + y > x * y :=
  tutteEval_gt_of_hasRankPreservingWeakMap_iff
    (contractElem_hasRankPreservingWeakMap hfg hg) hne hx hy

/-- Counterexample showing that replacing `¬ M.IsColoop f` by `¬ M.IsColoop g` in the deletion
Tutte-polynomial comparison makes both directions false: for `M := U_{1,1} ⊕ U_{1,2}` with
coloop `f := Sum.inl 0` and non-coloop `g := Sum.inr 0`, `f` is freer than `g`, `g` is not a
coloop, `M \ {f}` and `M \ {g}` are not isomorphic, `T(M \ {f}; 1/2, 1) = 3/2 > 1/4 =
T(M \ {g}; 1/2, 1)` even though `1/2 + 1 ≥ (1/2) * 1`, and `T(M \ {f}; 3, 3) = 6 ≤ 9 =
T(M \ {g}; 3, 3)` even though `¬ (3 + 3 ≥ 3 * 3)`. -/
theorem cor7_counterexample :
    let M : Matroid (Fin 1 ⊕ Fin 2) := (unif 1 1).sum (unif 1 2)
    let f : Fin 1 ⊕ Fin 2 := Sum.inl 0
    let g : Fin 1 ⊕ Fin 2 := Sum.inr 0
    IsFreer M f g ∧ ¬ M.IsColoop g ∧ ¬ (M ＼ {f}).IsIso (M ＼ {g}) ∧
      ((1 / 2 : ℝ) + 1 ≥ (1 / 2 : ℝ) * 1 ∧
        tutteEval (M ＼ {f}) (1 / 2) 1 > tutteEval (M ＼ {g}) (1 / 2) 1) ∧
      (tutteEval (M ＼ {f}) 3 3 ≤ tutteEval (M ＼ {g}) 3 3 ∧ ¬ ((3 : ℝ) + 3 ≥ 3 * 3)) := by
  intro M f g
  have hMfin : M.Finite := sum_finite
  have hg_mem : g ∈ M.E := by
    rw [sum_ground]
    exact Or.inr ⟨0, unif_ground 1 2 ▸ mem_univ 0, rfl⟩
  have hne : f ≠ g := Sum.inl_ne_inr
  have hf_coloop : M.IsColoop f := by
    rw [isColoop_iff_forall_mem_isBase]
    intro B hB
    rw [sum_isBase_iff] at hB
    exact unif_one_one_isColoop.1.mem_of_isBase hB.1
  have hfreer : IsFreer M f g := isFreer_of_isColoop hf_coloop hg_mem hne
  have hg_not_coloop : ¬ M.IsColoop g := by
    intro hg
    let B : Set (Fin 1 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 1}
    have hB : M.IsBase B := by
      rw [sum_isBase_iff, unif_isBase_iff (by decide), unif_isBase_iff (by decide)]
      have hL : Sum.inl ⁻¹' B = ({0} : Set (Fin 1)) := by
        ext x
        simp only [B, mem_preimage, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ Sum.inl.inj h1) (fun h2 ↦ nomatch h2),
          fun h ↦ Or.inl (congrArg Sum.inl h)⟩
      have hR : Sum.inr ⁻¹' B = ({1} : Set (Fin 2)) := by
        ext x
        simp only [B, mem_preimage, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ nomatch h1) (fun h2 ↦ Sum.inr.inj h2),
          fun h ↦ Or.inr (congrArg Sum.inr h)⟩
      rw [hL, hR, encard_singleton, encard_singleton]
      exact ⟨rfl, rfl⟩
    have hgB : g ∈ B := hg.mem_of_isBase hB
    rcases hgB with h | h
    · exact Sum.inr_ne_inl h
    · exact absurd (Sum.inr.inj h) (by decide)
  have hM_eval : ∀ x y : ℝ, tutteEval M x y = x * (x + y) := fun x y ↦ by
    rw [sum_tutteEval, unif_self_tutteEval, unif_one_two_tutteEval, pow_one]
  have hdel_f : ∀ {x y : ℝ}, x ≠ 0 → tutteEval (M ＼ {f}) x y = x + y := fun {x y} hx ↦ by
    have h1 := tutteEval_eq_deleteElem_of_isColoop hf_coloop x y
    rw [hM_eval] at h1
    exact mul_left_cancel₀ hx h1.symm
  have hdel_g_eq : M ＼ {g} = (unif 1 1).sum ((unif 1 2) ＼ {(0 : Fin 2)}) := by
    refine ext_indep ?_ fun I _ ↦ ?_
    · rw [delete_ground, sum_ground, sum_ground, delete_ground]
      ext z
      rcases z with a | b <;> simp [g]
    · rw [delete_indep_iff, sum_indep_iff, sum_indep_iff, delete_indep_iff,
        disjoint_singleton_right, disjoint_singleton_right]
      simp only [g, mem_preimage]
      tauto
  have hdel_g : ∀ x y : ℝ, tutteEval (M ＼ {g}) x y = x * x := fun x y ↦ by
    have hfin : ((unif 1 2) ＼ {(0 : Fin 2)}).Finite := (delete_isRestriction _ _).finite
    rw [hdel_g_eq, sum_tutteEval, unif_self_tutteEval, pow_one,
      tutteEval_eq_of_iso (unifDeleteElemIso 1 1 0), unif_self_tutteEval, pow_one]
  have hnot_iso : ¬ (M ＼ {f}).IsIso (M ＼ {g}) := by
    intro hiso
    have heq := tutteEval_eq_of_isIso hiso (1 / 2) 1
    rw [hdel_f (by norm_num), hdel_g] at heq
    norm_num at heq
  refine ⟨hfreer, hg_not_coloop, hnot_iso, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · norm_num
  · rw [hdel_f (by norm_num), hdel_g]
    norm_num
  · rw [hdel_f (by norm_num), hdel_g]
    norm_num
  · norm_num

/-- Sharp dual deletion Tutte-polynomial comparison: for `x, y > 0`, if `f` is freer than `g` in
a finite matroid `M` and `f` is not a coloop of `M`, then `T(M \ {f}; x, y) ≤ T(M \ {g}; x, y)`
if and only if `x + y ≥ x * y` or `M \ {f} ≅ M \ {g}`. -/
theorem tutteEval_deleteElem_le_iff {α : Type*} {M : Matroid α} [M.Finite] {f g : α}
    (hfg : IsFreer M f g) (hf : ¬ M.IsColoop f) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    tutteEval (M ＼ {f}) x y ≤ tutteEval (M ＼ {g}) x y ↔
      x + y ≥ x * y ∨ (M ＼ {f}).IsIso (M ＼ {g}) := by
  have hf_nl : ¬ M✶.IsLoop f := by rwa [dual_isLoop_iff_isColoop]
  have hcor := tutteEval_contractElem_ge_iff hfg.dual hf_nl hy hx
  have hMdel_f_fin : (M ＼ {f}).Finite := (delete_isRestriction M {f}).finite
  have hMdel_g_fin : (M ＼ {g}).Finite := (delete_isRestriction M {g}).finite
  rw [← dual_delete M {g}, ← dual_delete M {f}, dual_tutteEval (M := M ＼ {g}) y x,
    dual_tutteEval (M := M ＼ {f}) y x] at hcor
  have hiso_iff : ((M ＼ {g})✶).IsIso ((M ＼ {f})✶) ↔ (M ＼ {f}).IsIso (M ＼ {g}) := by
    refine ⟨fun ⟨e⟩ ↦ ⟨?_⟩, fun ⟨e⟩ ↦ ⟨e.symm.dual⟩⟩
    have e' := e.symm.dual
    rwa [dual_dual, dual_dual] at e'
  rw [hiso_iff] at hcor
  have hxy : y + x ≥ y * x ↔ x + y ≥ x * y := by rw [add_comm, mul_comm]
  rw [hxy] at hcor
  exact hcor

end TutteComparisonsAndErratum

section CountingInequalities

variable {α : Type*} {M : Matroid α} {f g : α}

/-- If `f` is freer than `g` in a finite matroid `M`, then the number of bases containing `f` is
at least the number of bases containing `g` (`b(f; M) ≥ b(g; M)`). -/
theorem numBasesContaining_ge_of_isFreer [M.Finite] (hfg : IsFreer M f g) :
    numBasesContaining M g ≤ numBasesContaining M f := by
  by_cases hg : M.IsLoop g
  · rw [numBasesContaining_eq_zero_of_isLoop hg]
    exact Nat.zero_le _
  · have hfnl : M.IsNonloop f :=
      isNonloop_of_not_isLoop hfg.mem_ground_left (hfg.not_isLoop_left_of_not_isLoop_right hg)
    have hgnl : M.IsNonloop g := isNonloop_of_not_isLoop hfg.mem_ground_right hg
    rw [numBasesContaining_eq_numBases_contractElem hfnl,
      numBasesContaining_eq_numBases_contractElem hgnl]
    have h1 := (tutteEval_contractElem_ge_iff hfg hg zero_lt_one zero_lt_one).mpr
      (Or.inl (by norm_num))
    rw [tutteEval_one_one_eq_numBases, tutteEval_one_one_eq_numBases, ge_iff_le,
      Nat.cast_le] at h1
    exact h1

/-- If `f` is freer than `g` in a finite matroid `M` and `g` is not a loop of `M`, then the
number of rank-`k` flats containing `f` is at least the number of rank-`k` flats containing `g`
for every `k : ℕ` (`W_k(f; M) ≥ W_k(g; M)`). -/
theorem numRankFlatsContaining_ge_of_isFreer [M.Finite] (hfg : IsFreer M f g)
    (hg : ¬ M.IsLoop g) (k : ℕ) :
    numRankFlatsContaining M k g ≤ numRankFlatsContaining M k f := by
  have hfnl : M.IsNonloop f :=
    isNonloop_of_not_isLoop hfg.mem_ground_left (hfg.not_isLoop_left_of_not_isLoop_right hg)
  have hgnl : M.IsNonloop g := isNonloop_of_not_isLoop hfg.mem_ground_right hg
  cases k with
  | zero =>
    rw [numRankFlatsContaining_zero_eq_zero hgnl, numRankFlatsContaining_zero_eq_zero hfnl]
  | succ m =>
    rw [numRankFlatsContaining_eq_whitneySecond_contractElem hgnl (Nat.succ_pos m),
      numRankFlatsContaining_eq_whitneySecond_contractElem hfnl (Nat.succ_pos m),
      Nat.succ_sub_one]
    exact (contractElem_hasRankPreservingWeakMap hfg hg).whitneySecond_ge m

/-- If `f` is freer than `g` in a finite matroid `M` and `g` is not a loop of `M`, then the
number of hyperplanes containing `f` is at least the number of hyperplanes containing `g`
(`h(f; M) ≥ h(g; M)`). -/
theorem numHyperplanesContaining_ge_of_isFreer [M.Finite] (hfg : IsFreer M f g)
    (hg : ¬ M.IsLoop g) :
    numHyperplanesContaining M g ≤ numHyperplanesContaining M f := by
  have hgnl : M.IsNonloop g := isNonloop_of_not_isLoop hfg.mem_ground_right hg
  have hr : 1 ≤ M.rank := by
    calc
      1 = ({g} : Set α).ncard := (ncard_singleton g).symm
      _ = M.rk {g} := hgnl.indep.rk_eq_ncard.symm
      _ ≤ M.rank := M.rk_le_rank {g}
  rw [numHyperplanesContaining_eq_numRankFlatsContaining hr g,
    numHyperplanesContaining_eq_numRankFlatsContaining hr f]
  exact numRankFlatsContaining_ge_of_isFreer hfg hg (M.rank - 1)

/-- If `f` is freer than `g` in a finite matroid `M` and `f` is not a coloop of `M`, then the
number of circuits containing `f` is at least the number of circuits containing `g`
(`γ(f; M) ≥ γ(g; M)`). -/
theorem numCircuitsContaining_ge_of_isFreer [M.Finite] (hfg : IsFreer M f g)
    (hf : ¬ M.IsColoop f) :
    numCircuitsContaining M g ≤ numCircuitsContaining M f := by
  have hf_nl : ¬ M✶.IsLoop f := by rwa [dual_isLoop_iff_isColoop]
  have hhyp := numHyperplanesContaining_ge_of_isFreer hfg.dual hf_nl
  rw [numCircuitsContaining_eq_numHyperplanes_sub_dual hfg.mem_ground_right,
    numCircuitsContaining_eq_numHyperplanes_sub_dual hfg.mem_ground_left]
  exact Nat.sub_le_sub_left hhyp (numHyperplanes M✶)

/-- Combined element-counting inequalities under relative freedom for bases, rank-`k` flats,
hyperplanes, and circuits containing `f` versus `g`. -/
theorem isFreer_counting_inequalities [M.Finite] (hfg : IsFreer M f g) :
    numBasesContaining M g ≤ numBasesContaining M f ∧
      (¬ M.IsLoop g → ∀ k : ℕ, numRankFlatsContaining M k g ≤ numRankFlatsContaining M k f) ∧
      (¬ M.IsLoop g → numHyperplanesContaining M g ≤ numHyperplanesContaining M f) ∧
      (¬ M.IsColoop f → numCircuitsContaining M g ≤ numCircuitsContaining M f) :=
  ⟨numBasesContaining_ge_of_isFreer hfg,
    fun hg k ↦ numRankFlatsContaining_ge_of_isFreer hfg hg k,
    fun hg ↦ numHyperplanesContaining_ge_of_isFreer hfg hg,
    fun hf ↦ numCircuitsContaining_ge_of_isFreer hfg hf⟩

end CountingInequalities

section SpanningCircuitsAndRestriction

variable {α : Type*} {M : Matroid α} {f g : α}

/-- If `f` is freer than `g` in a finite matroid `M`, then the number of spanning circuits of
`M` containing `f` is at least the number of spanning circuits of `M` containing `g`
(`γ'(f; M) ≥ γ'(g; M)`). -/
theorem numSpanningCircuitsContaining_ge_of_isFreer [M.Finite] (hfg : IsFreer M f g) :
    numSpanningCircuitsContaining M g ≤ numSpanningCircuitsContaining M f := by
  classical
  rw [numSpanningCircuitsContaining_def, numSpanningCircuitsContaining_def]
  let Sg : Set (Set α) := {C : Set α | IsSpanningCircuit M C ∧ g ∈ C}
  let Sf : Set (Set α) := {C : Set α | IsSpanningCircuit M C ∧ f ∈ C}
  let φ : Set α → Set α := fun D ↦ if f ∈ D then D else insert f (D \ {g})
  have hmaps : MapsTo φ Sg Sf := by
    intro D hD
    simp only [Sg, Sf, mem_ofPred_eq, isSpanningCircuit_iff] at hD ⊢
    rcases hD with ⟨⟨hDc, hDs⟩, hgD⟩
    by_cases hfD : f ∈ D
    · dsimp only [φ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfD h)]
      exact ⟨⟨hDc, hDs⟩, hfD⟩
    · dsimp only [φ]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfD)]
      let B : Set α := D \ {g}
      have hBind : M.Indep B := hDc.sdiff_singleton_indep hgD
      have hBcl : M.closure B = M.E := by
        have hDsub : D ⊆ M.closure B := by
          intro w hwD
          by_cases hwg : w = g
          · exact hwg ▸ hDc.mem_closure_sdiff_singleton_of_mem hgD
          · exact M.mem_closure_of_mem' ⟨hwD, hwg⟩ (hDc.subset_ground hwD)
        exact Subset.antisymm (M.closure_subset_ground B)
          (hDs.closure_eq ▸ M.closure_subset_closure_of_subset_closure hDsub)
      have hBbase : M.IsBase B := hBind.isBase_of_spanning ⟨hBcl, hBind.subset_ground⟩
      have hfB : f ∉ B := fun h ↦ hfD h.1
      have hdep : M.Dep (insert f B) := hBbase.insert_dep ⟨hfg.mem_ground_left, hfB⟩
      obtain ⟨C, hCsub, hC⟩ := hdep.exists_isCircuit_subset
      have hfC : f ∈ C := by
        by_contra hfnot
        have hCB : C ⊆ B := fun w hw ↦
          (mem_insert_iff.mp (hCsub hw)).resolve_left (fun h ↦ hfnot (h ▸ hw))
        exact hC.not_indep (hBind.subset hCB)
      have hCeq : C = insert f B := by
        by_contra hne
        have hgclC : g ∈ M.closure C := ((isFreer_def M f g).mp hfg).2.2.2 C hC hfC
        have hfclC : f ∈ M.closure (C \ {f}) := hC.mem_closure_sdiff_singleton_of_mem hfC
        have hC_sub_cl : C ⊆ M.closure (C \ {f}) := fun w hw ↦ by
          by_cases hwf : w = f
          · exact hwf ▸ hfclC
          · exact M.mem_closure_of_mem' ⟨hw, hwf⟩ (hC.subset_ground hw)
        have hgclCs : g ∈ M.closure (C \ {f}) :=
          M.closure_subset_closure_of_subset_closure hC_sub_cl hgclC
        have hCs_sub_B : C \ {f} ⊂ B := by
          refine ssubset_iff_subset_ne.mpr ⟨fun w hw ↦
            (mem_insert_iff.mp (hCsub hw.1)).resolve_left hw.2, fun heq ↦ hne ?_⟩
          have h1 : insert f (C \ {f}) = insert f B := congrArg (insert f) heq
          rwa [insert_sdiff_singleton, insert_eq_of_mem hfC] at h1
        have hdep_g : ¬ M.Indep (insert g (C \ {f})) := by
          have hgnot : g ∉ C \ {f} := fun h ↦ (hCs_sub_B.subset h).2 rfl
          have hCs_ind : M.Indep (C \ {f}) := hC.sdiff_singleton_indep hfC
          intro hind
          exact ((hCs_ind.insert_indep_iff_of_notMem hgnot).mp hind).2 hgclCs
        have hsubD : insert g (C \ {f}) ⊂ D := by
          obtain ⟨x, hxB, hxCs⟩ := exists_of_ssubset hCs_sub_B
          refine ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ hxCs ?_⟩
          · rintro w (rfl | hw)
            · exact hgD
            · exact (hCs_sub_B.subset hw).1
          · have hxD : x ∈ D := hxB.1
            rw [← heq] at hxD
            rcases mem_insert_iff.mp hxD with rfl | hx'
            · exact False.elim (hxB.2 rfl)
            · exact hx'
        exact hdep_g (hDc.ssubset_indep hsubD)
      have hSpan : M.Spanning (insert f B) :=
        hBbase.spanning.superset (subset_insert f B)
          (insert_subset hfg.mem_ground_left hBbase.subset_ground)
      exact ⟨⟨hCeq ▸ hC, hSpan⟩, mem_insert f B⟩
  have hinj : InjOn φ Sg := by
    intro D₁ hD₁ D₂ hD₂ heq
    by_cases hf₁ : f ∈ D₁ <;> by_cases hf₂ : f ∈ D₂
    · simpa only [φ, hf₁, hf₂, ↓reduceIte] using heq
    · simp only [φ, hf₁, hf₂, ↓reduceIte] at heq
      have hg₁ : g ∈ D₁ := hD₁.2
      rw [heq] at hg₁
      rcases mem_insert_iff.mp hg₁ with hgf | ⟨_, hgg⟩
      · exact False.elim (hfg.ne hgf.symm)
      · exact False.elim (hgg rfl)
    · simp only [φ, hf₁, hf₂, ↓reduceIte] at heq
      have hg₂ : g ∈ D₂ := hD₂.2
      rw [← heq] at hg₂
      rcases mem_insert_iff.mp hg₂ with hgf | ⟨_, hgg⟩
      · exact False.elim (hfg.ne hgf.symm)
      · exact False.elim (hgg rfl)
    · simp only [φ, hf₁, hf₂, ↓reduceIte] at heq
      have hdiff : D₁ \ {g} = D₂ \ {g} := by
        have h1 := congrArg (fun S : Set α ↦ S \ {f}) heq
        have hf₁' : f ∉ D₁ \ {g} := fun h ↦ hf₁ h.1
        have hf₂' : f ∉ D₂ \ {g} := fun h ↦ hf₂ h.1
        rwa [insert_sdiff_self_of_notMem hf₁', insert_sdiff_self_of_notMem hf₂'] at h1
      have h2 := congrArg (insert g) hdiff
      rwa [insert_sdiff_singleton, insert_eq_of_mem hD₁.2,
        insert_sdiff_singleton, insert_eq_of_mem hD₂.2] at h2
  have hSffin : Sf.Finite :=
    M.ground_finite.powerset.subset fun C hC ↦
      ((isSpanningCircuit_iff M C).mp hC.1).1.subset_ground
  exact ncard_le_ncard_of_injOn φ hmaps hinj hSffin

/-- Cyclic-flat restriction witness for relative freedom: if `Z` is a cyclic flat of a finite
matroid `M` containing `f` and avoiding `g ∈ M.E`, then in `N' := M ↾ insert g Z`, `g` is a
coloop while `f` is not, so `b(f; N') < b(g; N')`. -/
lemma numBasesContaining_restrict_insert_lt_of_isCyclicFlat [M.Finite] {Z : Set α}
    (hg : g ∈ M.E) (hZ : M.IsCyclicFlat Z) (hfZ : f ∈ Z) (hgZ : g ∉ Z) :
    numBasesContaining (M ↾ insert g Z) f < numBasesContaining (M ↾ insert g Z) g := by
  classical
  let R : Set α := insert g Z
  let N' : Matroid α := M ↾ R
  have hRE : R ⊆ M.E := insert_subset hg hZ.subset_ground
  have hN'fin : N'.Finite := (M.restrict_isRestriction R hRE).finite
  have hg_coloop : N'.IsColoop g := by
    rw [isColoop_iff_forall_mem_isBase]
    intro B hB
    by_contra hgB
    have hBind : M.Indep B := hB.indep.of_restrict
    have hBR : B ⊆ R := hB.subset_ground
    have hBZ : B ⊆ Z := fun x hxB ↦
      (mem_insert_iff.mp (hBR hxB)).resolve_left (fun h ↦ hgB (h ▸ hxB))
    have hgnot : g ∉ M.closure B := fun hcl ↦
      hgZ (hZ.isFlat.closure ▸ M.closure_subset_closure hBZ hcl)
    have hins : N'.Indep (insert g B) := by
      rw [restrict_indep_iff]
      exact ⟨(hBind.insert_indep_iff_of_notMem hgB).mpr ⟨hg, hgnot⟩,
        insert_subset (mem_insert g Z) hBR⟩
    have hsub : insert g B = B := (hB.eq_of_subset_indep hins (subset_insert g B)).symm
    exact hgB (hsub ▸ mem_insert g B)
  have hf_not_coloop : ¬ N'.IsColoop f := by
    intro hf_coloop
    have hcyc : f ∈ M.cyclicCore Z := by rwa [hZ.isCyclic.cyclicCore_eq]
    obtain ⟨C, hC, hCZ, hfC⟩ := mem_cyclicCore_iff.mp hcyc
    have hC_N' : N'.IsCircuit C :=
      (M.restrict_isCircuit_iff hRE).mpr ⟨hC, hCZ.trans (subset_insert g Z)⟩
    obtain ⟨B, hB, hCB⟩ := (hC_N'.sdiff_singleton_indep hfC).exists_isBase_superset
    have hfB : f ∈ B := hf_coloop.mem_of_isBase hB
    have hsub : C ⊆ B := fun w hw ↦ if hwf : w = f then hwf ▸ hfB else hCB ⟨hw, hwf⟩
    exact hC_N'.not_indep (hB.indep.subset hsub)
  have hlt : numBasesContaining N' f < numBases N' :=
    lt_of_le_of_ne (numBasesContaining_le_numBases f)
      (fun heq ↦ hf_not_coloop (numBasesContaining_eq_numBases_iff.mp heq))
  rwa [numBasesContaining_eq_numBases_of_isColoop hg_coloop]

/-- Restriction characterization of relative freedom: for distinct elements `f, g ∈ M.E` of a
finite matroid `M`, `f` is freer than `g` in `M` if and only if `b(f; M ↾ R) ≥ b(g; M ↾ R)`
for every restriction `M ↾ R` with `R ⊆ M.E` containing `{f, g}`. -/
theorem isFreer_iff_forall_restrict_numBasesContaining_ge [M.Finite]
    (hf : f ∈ M.E) (hg : g ∈ M.E) (hne : f ≠ g) :
    IsFreer M f g ↔
      ∀ R : Set α, R ⊆ M.E → f ∈ R → g ∈ R →
        numBasesContaining (M ↾ R) g ≤ numBasesContaining (M ↾ R) f := by
  refine ⟨fun hfg R hRE hfR hgR ↦ ?_, fun h ↦ ?_⟩
  · have hRfin : (M ↾ R).Finite := (M.restrict_isRestriction R hRE).finite
    exact numBasesContaining_ge_of_isFreer (hfg.restrict hRE hfR hgR)
  · rw [isFreer_iff_forall_isCyclicFlat]
    refine ⟨hf, hg, hne, fun Z hZ hfZ ↦ ?_⟩
    by_contra hgZ
    have hlt := numBasesContaining_restrict_insert_lt_of_isCyclicFlat hg hZ hfZ hgZ
    have hle := h (insert g Z) (insert_subset hg hZ.subset_ground)
      (mem_insert_of_mem g hfZ) (mem_insert g Z)
    exact absurd hle (not_le_of_gt hlt)

end SpanningCircuitsAndRestriction

end Papers.arxiv_2501_15606

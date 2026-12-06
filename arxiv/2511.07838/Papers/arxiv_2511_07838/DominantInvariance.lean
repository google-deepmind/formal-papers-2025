module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.DominantFormula
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arborification Invariance of Dominant Phases (Proposition `proof_dis`)

This module proves arborification invariance of dominant parts (Assumption `Assumption_1`,
`\eqref{condition_dominant_parts}`) for general dispersive equations `\eqref{dis}` of order
$\sigma \ge 2$ in dimension $d \ge 1$, completing the word-level half of Proposition `proof_dis`
on top of the tree-recursive dominant phase formula in `DominantFormula`.

## Main declarations

- `wordDom_eq_dominant_formula`: word-level dominant phase formula for all even dispersion orders
  $\sigma \ge 2$ whenever `oppLeaves T ≠ 0 ∨ L.lowerPart = 0`.
- `wordDom_eq_dominant_formula_of_aligned`: word-level dominant phase formula for arbitrary
  dispersion order $\sigma \ge 2$ under `HasAlignedOppSubtrees T.rootLabel.2 T`.
- `satisfiesAssumption1_of_even_dispersion`: Assumption `Assumption_1` for even dispersion orders
  $\sigma \ge 2$ (e.g. NLS $\sigma = 2$, biharmonic $\sigma = 4$).
- `satisfiesAssumption1_of_aligned_dispersion`: Assumption `Assumption_1` for arbitrary
  dispersion order $\sigma \ge 2$ under opposite-parity subtree alignment.
- `satisfiesAssumption1_of_sameParity_dispersion`: Assumption `Assumption_1` for arbitrary
  dispersion order $\sigma \ge 2$ (without `Even σ` or `HasAlignedOppSubtrees`) when all leaves
  share the root parity (`oppLeaves T = 0`) and `L.lowerPart = 0`.

## Source correspondence

- Proposition `proof_dis` (word-level arborification invariance and Assumption `Assumption_1`,
  `arXiv:2511.07838`, Section 5): `wordDom_eq_dominant_formula`,
  `wordDom_eq_dominant_formula_of_aligned`, `satisfiesAssumption1_of_even_dispersion`,
  `satisfiesAssumption1_of_aligned_dispersion`, `satisfiesAssumption1_of_sameParity_dispersion`.
  See `Papers/arxiv_2511_07838/README.md` (`## Formalization Notes`) and `DominantExamples` for
  the four mathematical discrepancies in the printed statement of Proposition `proof_dis`
  (including the odd-order alignment condition and the `oppLeaves T ≠ 0 ∨ L.lowerPart = 0`
  sharpness condition).
-/

public section

namespace Papers.arxiv_2511_07838

open scoped TensorProduct

/-! ### 1. Single-letter contraction and `arbo` word decomposition -/

/-- Single-letter cut relation `SingleLetterCut T L T'`: `T'` is obtained from `T` by cutting
one corolla letter subtree `L ∈ A` attached beneath a $\mathfrak{t}_1$-node and replacing that
$\mathfrak{t}_1$-node by a leaf with the same parity and frequency. -/
private inductive SingleLetterCut {ι : Type*} : DecTree ι → DecTree ι → DecTree ι → Prop
  | plantT1_leaf (p : EdgeParity) (k : SymFreq ι) (L : DecTree ι) :
      IsLetter L → SingleLetterCut (plantT1 p k {L}) L (leaf p k)
  | plant_child (o : EdgeLabel) (k : SymFreq ι) (c c' L : DecTree ι) (F : Forest ι) :
      SingleLetterCut c L c' →
        SingleLetterCut (DecTree.plant o k (c ::ₘ F)) L (DecTree.plant o k (c' ::ₘ F))

private lemma singleLetterCut_root {ι : Type*} {T L T' : DecTree ι}
    (hcut : SingleLetterCut T L T') :
    IsLetter L ∧ T'.rootLabel = T.rootLabel ∧ T'.rootFreq = T.rootFreq := by
  induction hcut with
  | plantT1_leaf p k L hL =>
    exact ⟨hL, by simp [plantT1_def, leaf_def], by simp [plantT1_def, leaf_def]⟩
  | plant_child o k c c' L F _ ih =>
    exact ⟨ih.1, by simp, by simp⟩

private lemma singleLetterCut_ord {ι : Type*} {T L T' : DecTree ι}
    (hcut : SingleLetterCut T L T') : treeOrd T = treeOrd T' + 1 := by
  induction hcut with
  | plantT1_leaf p k L hL =>
    rw [plantT1_def, leaf_def, treeOrd_plant, treeOrd_plant, forestOrd_singleton,
      hL.treeOrd_eq_one, forestOrd_zero]
  | plant_child o k c c' L F _ ih =>
    rw [treeOrd_plant, treeOrd_plant, ← Multiset.singleton_add, ← Multiset.singleton_add,
      forestOrd_add, forestOrd_add, forestOrd_singleton, forestOrd_singleton, ih]
    omega

/-- Preserved structural invariants under a single-letter cut `SingleLetterCut T L T'`. -/
private lemma singleLetterCut_invariants {ι : Type*} {T L T' : DecTree ι}
    (hcut : SingleLetterCut T L T')
    (halt : IsAlternatingTree T) (hpm : IsParityMatched T)
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) (hdisj : HasDisjointUnitLeaves T) :
    IsAlternatingTree T' ∧ IsParityMatched T' ∧ HasT1Leaves T' ∧ IsFreqBalanced T' ∧
      HasDisjointUnitLeaves T' ∧
      IsAlternatingTree L ∧ IsParityMatched L ∧ HasT1Leaves L ∧ IsFreqBalanced L ∧
      HasDisjointUnitLeaves L ∧
      (∃ M : Multiset (EdgeParity × SymFreq ι),
        treeLeaves T = treeLeaves L + M ∧
          treeLeaves T' = {(L.rootLabel.2, L.rootFreq)} + M) := by
  classical
  induction hcut with
  | plantT1_leaf p k L hL =>
    rw [isAlternatingTree_plantT1] at halt
    have hLalt : IsAlternatingTree L := hL.isAlternatingTree
    have hpm' := (isParityMatched_plant (.t1, p) k {L}).mp (by rwa [← plantT1_def])
    have hLp : L.rootLabel.2 = p := hpm'.1 rfl L (Multiset.mem_singleton_self L)
    have hLpm : IsParityMatched L := hpm'.2 L (Multiset.mem_singleton_self L)
    have ht1' := (hasT1Leaves_plant (.t1, p) k {L}).mp (by rwa [← plantT1_def])
    have hLt1 : HasT1Leaves L := ht1'.2 L (Multiset.mem_singleton_self L)
    have hbal' := (isFreqBalanced_plant (.t1, p) k {L}).mp (by rwa [← plantT1_def])
    have hLbal : IsFreqBalanced L := hbal'.2 L (Multiset.mem_singleton_self L)
    have hLfreq : L.rootFreq = k := by
      have hb := hbal'.1 (Multiset.singleton_ne_zero L)
      rw [Multiset.map_singleton, Multiset.sum_singleton, hLp] at hb
      have hm := congrArg (p.sign • ·) hb
      simp only [smul_smul, EdgeParity.sign_mul_self, one_smul] at hm
      exact hm.symm
    have hleaves_eq : treeLeaves (plantT1 p k {L}) = treeLeaves L := by
      rw [plantT1_def, treeLeaves_plant_of_ne_zero _ _ (Multiset.singleton_ne_zero L),
        Multiset.singleton_bind]
    have hdisj' := (hasDisjointUnitLeaves_iff _).mp hdisj
    have hLdisj : HasDisjointUnitLeaves L :=
      (hasDisjointUnitLeaves_iff L).mpr
        ⟨fun q hq ↦ hdisj'.1 q (hleaves_eq ▸ hq), hleaves_eq ▸ hdisj'.2⟩
    have hLdisj' := (hasDisjointUnitLeaves_iff L).mp hLdisj
    have hleaf_alt : IsAlternatingTree (leaf p k) := by
      rw [leaf_def, ← plantT1_def, isAlternatingTree_plantT1]
      exact Or.inl rfl
    have hleaf_pm : IsParityMatched (leaf p k) := by
      rw [leaf_def, isParityMatched_plant]; simp
    have hleaf_t1 : HasT1Leaves (leaf p k) := by
      rw [leaf_def, hasT1Leaves_plant]; simp
    have hleaf_bal : IsFreqBalanced (leaf p k) := by
      rw [leaf_def, isFreqBalanced_plant]; simp
    have hleaf_disj : HasDisjointUnitLeaves (leaf p k) := by
      obtain ⟨hLsupp, hLcoeff⟩ := rootFreq_support_and_coeff hLt1 hLbal hLdisj
      refine (hasDisjointUnitLeaves_iff _).mpr ⟨fun q hq i hi ↦ ?_, ?_⟩
      · rw [treeLeaves_leaf, Multiset.mem_singleton] at hq
        subst hq
        have hi' : i ∈ leafVarSet L := by rw [← hLsupp, hLfreq]; exact hi
        rcases mem_leafVarSet.mp hi' with ⟨r, hr, hir⟩
        have hc := hLcoeff r hr i hir
        rw [hLp, hLfreq] at hc
        rcases hLdisj'.1 r hr i hir with h1 | h1
        · cases p <;> cases hr1 : r.1 <;> rw [h1, hr1] at hc <;> simp at hc <;>
            dsimp only <;> omega
        · cases p <;> cases hr1 : r.1 <;> rw [h1, hr1] at hc <;> simp at hc <;>
            dsimp only <;> omega
      · rw [treeLeaves_leaf, Multiset.singleton_bind]; exact k.support.nodup
    refine ⟨hleaf_alt, hleaf_pm, hleaf_t1, hleaf_bal, hleaf_disj, hLalt, hLpm, hLt1, hLbal,
      hLdisj, ⟨0, by rw [hleaves_eq, add_zero], by rw [treeLeaves_leaf, hLp, hLfreq, add_zero]⟩⟩
  | plant_child o k c c' L F hcut ih =>
    obtain ⟨hL_let, hlab_eq, hfreq_eq⟩ := singleLetterCut_root hcut
    have hne_c : c ::ₘ F ≠ 0 := Multiset.cons_ne_zero
    have hne_c' : c' ::ₘ F ≠ 0 := Multiset.cons_ne_zero
    have hleaves_T : treeLeaves (DecTree.plant o k (c ::ₘ F)) =
        treeLeaves c + F.bind treeLeaves := by
      rw [treeLeaves_plant_of_ne_zero o k hne_c, Multiset.cons_bind]
    have hleaves_T' : treeLeaves (DecTree.plant o k (c' ::ₘ F)) =
        treeLeaves c' + F.bind treeLeaves := by
      rw [treeLeaves_plant_of_ne_zero o k hne_c', Multiset.cons_bind]
    have hpm_plant := (isParityMatched_plant o k (c ::ₘ F)).mp hpm
    have ht1_plant := (hasT1Leaves_plant o k (c ::ₘ F)).mp ht1
    have hbal_plant := (isFreqBalanced_plant o k (c ::ₘ F)).mp hbal
    have hdisj' := (hasDisjointUnitLeaves_iff _).mp hdisj
    have hdisj_c : HasDisjointUnitLeaves c := by
      refine (hasDisjointUnitLeaves_iff c).mpr
        ⟨fun q hq ↦ hdisj'.1 q (by rw [hleaves_T]; exact Multiset.mem_add.mpr (Or.inl hq)), ?_⟩
      have hnd := hdisj'.2
      rw [hleaves_T, Multiset.add_bind, Multiset.nodup_add] at hnd
      exact hnd.1
    have halt_c_only : IsAlternatingTree c := by
      rcases o with ⟨ty, p⟩
      cases ty
      · rw [← plantT1_def, isAlternatingTree_plantT1] at halt
        rcases halt with h0 | ⟨u, hu, _, hualt⟩
        · exact absurd h0 hne_c
        · have hcmem : c ∈ ({u} : Forest ι) := hu ▸ Multiset.mem_cons_self c F
          exact (Multiset.mem_singleton.mp hcmem) ▸ hualt
      · rw [← plantT2_def, isAlternatingTree_plantT2] at halt
        exact (halt c (Multiset.mem_cons_self c F)).2
    obtain ⟨hc'alt, hc'pm, hc't1, hc'bal, hc'disj, hLalt, hLpm, hLt1, hLbal, hLdisj, M, hMc,
      hMc'⟩ :=
      ih halt_c_only (hpm_plant.2 c (Multiset.mem_cons_self c F))
        (ht1_plant.2 c (Multiset.mem_cons_self c F))
        (hbal_plant.2 c (Multiset.mem_cons_self c F)) hdisj_c
    have hT'alt : IsAlternatingTree (DecTree.plant o k (c' ::ₘ F)) := by
      rcases o with ⟨ty, p⟩
      cases ty
      · rw [← plantT1_def, isAlternatingTree_plantT1] at halt ⊢
        rcases halt with h0 | ⟨u, hu, hut2, _⟩
        · exact absurd h0 hne_c
        · right
          have hcard := congrArg Multiset.card hu
          simp only [Multiset.card_cons, Multiset.card_singleton] at hcard
          have hF0 : F = 0 := Multiset.card_eq_zero.mp (by omega)
          subst hF0
          have hcu : c = u := by simpa using hu
          subst hcu
          exact ⟨c', rfl, by rw [hlab_eq, hut2], hc'alt⟩
      · rw [← plantT2_def, isAlternatingTree_plantT2] at halt ⊢
        intro d hd
        rcases Multiset.mem_cons.mp hd with rfl | hdF
        · exact ⟨by rw [hlab_eq]; exact (halt c (Multiset.mem_cons_self c F)).1, hc'alt⟩
        · exact halt d (Multiset.mem_cons_of_mem hdF)
    have hT'pm : IsParityMatched (DecTree.plant o k (c' ::ₘ F)) := by
      rw [isParityMatched_plant]
      refine ⟨fun ho1 d hd ↦ ?_, fun d hd ↦ ?_⟩
      · rcases Multiset.mem_cons.mp hd with rfl | hdF
        · rw [hlab_eq]; exact hpm_plant.1 ho1 c (Multiset.mem_cons_self c F)
        · exact hpm_plant.1 ho1 d (Multiset.mem_cons_of_mem hdF)
      · rcases Multiset.mem_cons.mp hd with rfl | hdF
        · exact hc'pm
        · exact hpm_plant.2 d (Multiset.mem_cons_of_mem hdF)
    have hT't1 : HasT1Leaves (DecTree.plant o k (c' ::ₘ F)) := by
      rw [hasT1Leaves_plant]
      refine ⟨fun h0 ↦ absurd h0 hne_c', fun d hd ↦ ?_⟩
      rcases Multiset.mem_cons.mp hd with rfl | hdF
      · exact hc't1
      · exact ht1_plant.2 d (Multiset.mem_cons_of_mem hdF)
    have hT'bal : IsFreqBalanced (DecTree.plant o k (c' ::ₘ F)) := by
      rw [isFreqBalanced_plant]
      refine ⟨fun _ ↦ ?_, fun d hd ↦ ?_⟩
      · have hb := hbal_plant.1 hne_c
        simpa [hlab_eq, hfreq_eq] using hb
      · rcases Multiset.mem_cons.mp hd with rfl | hdF
        · exact hc'bal
        · exact hbal_plant.2 d (Multiset.mem_cons_of_mem hdF)
    have hT'disj : HasDisjointUnitLeaves (DecTree.plant o k (c' ::ₘ F)) := by
      have hnd_T := hdisj'.2
      rw [hleaves_T, Multiset.add_bind, Multiset.nodup_add] at hnd_T
      have hsupp_eq : (treeLeaves c').bind (fun q ↦ q.2.support.val) =
          (treeLeaves c).bind (fun q ↦ q.2.support.val) := by
        obtain ⟨hLsupp, _⟩ := rootFreq_support_and_coeff hLt1 hLbal hLdisj
        have hLval : L.rootFreq.support.val = (treeLeaves L).bind fun q ↦ q.2.support.val := by
          rw [hLsupp, leafVarSet_val_of_nodup ((hasDisjointUnitLeaves_iff L).mp hLdisj).2]
        rw [hMc', hMc, Multiset.add_bind, Multiset.add_bind, Multiset.singleton_bind, hLval]
      refine (hasDisjointUnitLeaves_iff _).mpr ⟨fun q hq i hi ↦ ?_, ?_⟩
      · rw [hleaves_T', Multiset.mem_add] at hq
        rcases hq with hqc' | hqF
        · exact ((hasDisjointUnitLeaves_iff c').mp hc'disj).1 q hqc' i hi
        · exact hdisj'.1 q (by rw [hleaves_T]; exact Multiset.mem_add.mpr (Or.inr hqF)) i hi
      · rw [hleaves_T', Multiset.add_bind, hsupp_eq]
        exact Multiset.nodup_add.mpr hnd_T
    refine ⟨hT'alt, hT'pm, hT't1, hT'bal, hT'disj, hLalt, hLpm, hLt1, hLbal, hLdisj,
      ⟨M + F.bind treeLeaves, by rw [hleaves_T, hMc, add_assoc],
        by rw [hleaves_T', hMc', add_assoc]⟩⟩

/-- On an alternating parity-matched tree `T`, `HasAlignedOppSubtrees a_r` is preserved by
`SingleLetterCut`. -/
private lemma singleLetterCut_aligned_aux {ι : Type*} {a_r : EdgeParity} {T L T' : DecTree ι}
    (hcut : SingleLetterCut T L T')
    (halt : IsAlternatingTree T) (hpm : IsParityMatched T)
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) (hdisj : HasDisjointUnitLeaves T)
    (hal : HasAlignedOppSubtrees a_r T) :
    HasAlignedOppSubtrees a_r T' ∧
      (L.rootLabel.2 ≠ a_r →
        ∀ p ∈ treeLeaves L, ∀ i ∈ p.2.support, p.1.sign * p.2 i = -a_r.sign) := by
  classical
  induction hcut with
  | plantT1_leaf p k L hL =>
    rw [plantT1_def, hasAlignedOppSubtrees_plant] at hal
    have hbal_b := (isFreqBalanced_plant (.t1, p) k {L}).mp (by rwa [← plantT1_def])
    have ht1_b := (hasT1Leaves_plant (.t1, p) k {L}).mp (by rwa [← plantT1_def])
    have hleaves_eq : treeLeaves (DecTree.plant (.t1, p) k {L}) = treeLeaves L := by
      rw [treeLeaves_plant_of_ne_zero _ _ (Multiset.singleton_ne_zero L), Multiset.singleton_bind]
    have hdisj' := (hasDisjointUnitLeaves_iff _).mp hdisj
    rw [plantT1_def] at hdisj'
    have hLdisj : HasDisjointUnitLeaves L :=
      (hasDisjointUnitLeaves_iff L).mpr
        ⟨fun q hq ↦ hdisj'.1 q (hleaves_eq ▸ hq), hleaves_eq ▸ hdisj'.2⟩
    have hHalL := hal.2 L (Multiset.mem_singleton_self L)
    have hHalL_root : L.rootLabel.2 ≠ a_r →
        ∀ q ∈ treeLeaves L, ∀ i ∈ q.2.support, q.1.sign * q.2 i = -a_r.sign := by
      have h := (hasAlignedOppSubtrees_plant a_r L.rootLabel L.rootFreq L.children).mp
        (by rwa [DecTree.plant_eta])
      simpa [DecTree.plant_eta] using h.1
    refine ⟨?_, hHalL_root⟩
    rw [leaf_def, hasAlignedOppSubtrees_plant]
    refine ⟨fun hp q hq i hi ↦ ?_, by simp⟩
    rw [treeLeaves_plant_zero, Multiset.mem_singleton] at hq
    subst hq
    have hbal_p := hbal_b.1 (Multiset.singleton_ne_zero L)
    rw [Multiset.map_singleton, Multiset.sum_singleton] at hbal_p
    obtain ⟨hLsupp, hLcoeff⟩ := rootFreq_support_and_coeff
      (ht1_b.2 L (Multiset.mem_singleton_self L))
      (hbal_b.2 L (Multiset.mem_singleton_self L)) hLdisj
    have hsup_eq : k.support = leafVarSet L := by
      have hs : (p.sign • k).support = k.support := by
        ext j; have hp0 : p.sign ≠ 0 := by cases p <;> norm_num
        simp [Finsupp.mem_support_iff, hp0]
      have hsL : (L.rootLabel.2.sign • L.rootFreq).support = L.rootFreq.support := by
        ext j; have h0 : L.rootLabel.2.sign ≠ 0 := by cases L.rootLabel.2 <;> norm_num
        simp [Finsupp.mem_support_iff, h0]
      rw [← hs, hbal_p, hsL, hLsupp]
    have hiL : i ∈ leafVarSet L := hsup_eq ▸ hi
    rcases mem_leafVarSet.mp hiL with ⟨r, hr, hir⟩
    have hki : p.sign * k i = L.rootLabel.2.sign * L.rootFreq i := by
      have := congrArg (· i) hbal_p; simpa using this
    rw [hki, hLcoeff r hr i hir]
    exact hal.1 hp r (hleaves_eq ▸ hr) i hir
  | plant_child o k c c' L F hcut ih =>
    obtain ⟨_, hlab_eq, hfreq_eq⟩ := singleLetterCut_root hcut
    have hne_c : c ::ₘ F ≠ 0 := Multiset.cons_ne_zero
    have hne_c' : c' ::ₘ F ≠ 0 := Multiset.cons_ne_zero
    have hpm_p := (isParityMatched_plant o k (c ::ₘ F)).mp hpm
    have ht1_p := (hasT1Leaves_plant o k (c ::ₘ F)).mp ht1
    have hbal_p := (isFreqBalanced_plant o k (c ::ₘ F)).mp hbal
    have hal_p := (hasAlignedOppSubtrees_plant a_r o k (c ::ₘ F)).mp hal
    have hleaves_T : treeLeaves (DecTree.plant o k (c ::ₘ F)) =
        treeLeaves c + F.bind treeLeaves := by
      rw [treeLeaves_plant_of_ne_zero o k hne_c, Multiset.cons_bind]
    have hleaves_T' : treeLeaves (DecTree.plant o k (c' ::ₘ F)) =
        treeLeaves c' + F.bind treeLeaves := by
      rw [treeLeaves_plant_of_ne_zero o k hne_c', Multiset.cons_bind]
    have halt_c : IsAlternatingTree c := by
      rcases o with ⟨ty, p⟩
      cases ty
      · rw [← plantT1_def, isAlternatingTree_plantT1] at halt
        rcases halt with h0 | ⟨u, hu, _, hualt⟩
        · exact absurd h0 hne_c
        · exact (Multiset.mem_singleton.mp (hu ▸ Multiset.mem_cons_self c F)) ▸ hualt
      · rw [← plantT2_def, isAlternatingTree_plantT2] at halt
        exact (halt c (Multiset.mem_cons_self c F)).2
    have hdisj' := (hasDisjointUnitLeaves_iff _).mp hdisj
    have hdisj_c : HasDisjointUnitLeaves c := by
      refine (hasDisjointUnitLeaves_iff c).mpr
        ⟨fun q hq ↦ hdisj'.1 q (by rw [hleaves_T]; exact Multiset.mem_add.mpr (Or.inl hq)), ?_⟩
      have hnd := hdisj'.2; rw [hleaves_T, Multiset.add_bind, Multiset.nodup_add] at hnd
      exact hnd.1
    obtain ⟨hc'alt, hc'pm, hc't1, hc'bal, hc'disj, _, _, _, _, _, _, _, _⟩ :=
      singleLetterCut_invariants hcut halt_c (hpm_p.2 c (Multiset.mem_cons_self c F))
        (ht1_p.2 c (Multiset.mem_cons_self c F))
        (hbal_p.2 c (Multiset.mem_cons_self c F)) hdisj_c
    obtain ⟨hc'al, hLal⟩ := ih halt_c (hpm_p.2 c (Multiset.mem_cons_self c F))
      (ht1_p.2 c (Multiset.mem_cons_self c F))
      (hbal_p.2 c (Multiset.mem_cons_self c F)) hdisj_c (hal_p.2 c (Multiset.mem_cons_self c F))
    refine ⟨?_, hLal⟩
    rw [hasAlignedOppSubtrees_plant]
    refine ⟨fun ho q hq i hi ↦ ?_, fun d hd ↦ ?_⟩
    · rw [hleaves_T', Multiset.mem_add] at hq
      rcases hq with hqc' | hqF
      · obtain ⟨hcsupp, hccoeff⟩ := rootFreq_support_and_coeff
          (ht1_p.2 c (Multiset.mem_cons_self c F))
          (hbal_p.2 c (Multiset.mem_cons_self c F)) hdisj_c
        obtain ⟨hc'supp, hc'coeff⟩ := rootFreq_support_and_coeff hc't1 hc'bal hc'disj
        have hi_c : i ∈ leafVarSet c := by
          rw [← hcsupp, ← hfreq_eq, hc'supp]
          exact mem_leafVarSet.mpr ⟨q, hqc', hi⟩
        rcases mem_leafVarSet.mp hi_c with ⟨r, hr, hir⟩
        rw [← hc'coeff q hqc' i hi, hlab_eq, hfreq_eq, hccoeff r hr i hir]
        exact hal_p.1 ho r (by rw [hleaves_T]; exact Multiset.mem_add.mpr (Or.inl hr)) i hir
      · exact hal_p.1 ho q (by rw [hleaves_T]; exact Multiset.mem_add.mpr (Or.inr hqF)) i hi
    · rcases Multiset.mem_cons.mp hd with rfl | hdF
      · exact hc'al
      · exact hal_p.2 d (Multiset.mem_cons_of_mem hdF)

/-- On an alternating tree `T`, `(projA ⊗ id)(graftAdj T)` lies in the span of `T ⊗ 1` (if
`IsLetter T`) and `L ⊗ T'` with `SingleLetterCut T L T'`. -/
private lemma lTensor_projA_graftAdj_mem_span {ι : Type*} {T : DecTree ι}
    (halt : IsAlternatingTree T) :
    TensorProduct.map projA LinearMap.id (graftAdj (treeBasis T)) ∈
      Submodule.span ℂ
        {z | (IsLetter T ∧ z = treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg ι)) ∨
          ∃ (L T' : DecTree ι), SingleLetterCut T L T' ∧ z = treeBasis L ⊗ₜ[ℂ] treeBasis T'} := by
  classical
  induction T using DecTree.induction with
  | hplant o k F ih =>
    have hch_alt : ∀ c ∈ F, IsAlternatingTree c := by
      rcases o with ⟨ty, p⟩
      cases ty
      · rw [← plantT1_def, isAlternatingTree_plantT1] at halt
        rcases halt with rfl | ⟨u, rfl, _, hualt⟩
        · intro c hc; simp at hc
        · intro c hc; exact (Multiset.mem_singleton.mp hc) ▸ hualt
      · rw [← plantT2_def, isAlternatingTree_plantT2] at halt
        exact fun c hc ↦ (halt c hc).2
    have hF : TensorProduct.map projA LinearMap.id (graftAdj (forestBasis F)) ∈
        Submodule.span ℂ
          {z | ∃ (L c c' : DecTree ι) (G : Forest ι),
            F = c ::ₘ G ∧
              ((IsLetter c ∧ L = c ∧ z = treeBasis L ⊗ₜ[ℂ] forestBasis G) ∨
                (SingleLetterCut c L c' ∧ z = treeBasis L ⊗ₜ[ℂ] forestBasis (c' ::ₘ G)))} := by
      have aux : ∀ (H : Forest ι), (∀ c ∈ H, IsAlternatingTree c) →
          (∀ c ∈ H, TensorProduct.map projA LinearMap.id (graftAdj (treeBasis c)) ∈
            Submodule.span ℂ
              {z | (IsLetter c ∧ z = treeBasis c ⊗ₜ[ℂ] (1 : ForestAlg ι)) ∨
                ∃ (L c' : DecTree ι), SingleLetterCut c L c' ∧
                  z = treeBasis L ⊗ₜ[ℂ] treeBasis c'}) →
          TensorProduct.map projA LinearMap.id (graftAdj (forestBasis H)) ∈
            Submodule.span ℂ
              {z | ∃ (L c c' : DecTree ι) (G : Forest ι),
                H = c ::ₘ G ∧
                  ((IsLetter c ∧ L = c ∧ z = treeBasis L ⊗ₜ[ℂ] forestBasis G) ∨
                    (SingleLetterCut c L c' ∧ z = treeBasis L ⊗ₜ[ℂ] forestBasis (c' ::ₘ G)))} := by
        intro H
        induction H using Multiset.induction_on with
        | empty => intro _ _; simp
        | cons c G ihG =>
          intro hHalt hHih
          rw [← Multiset.singleton_add, forestBasis_add, graftAdj_mul, map_add, ← treeBasis_def]
          refine Submodule.add_mem _ ?_ ?_
          · have hmul : ∀ u : ForestAlg ι ⊗[ℂ] ForestAlg ι,
                TensorProduct.map projA LinearMap.id
                    (u * ((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis G)) =
                  TensorProduct.map projA LinearMap.id u *
                    ((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis G) := fun u ↦
              TensorProduct.inductionOn u (fun a b ↦ by simp)
                (fun x y hx hy ↦ by rw [add_mul, map_add, map_add, add_mul, hx, hy])
            rw [hmul]
            refine Submodule.span_induction ?_ ?_ ?_ ?_ (hHih c (Multiset.mem_cons_self c G))
            · rintro _ (⟨hlet, rfl⟩ | ⟨L, c', hcut, rfl⟩)
              · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
                exact Submodule.subset_span ⟨c, c, c, G, rfl, Or.inl ⟨hlet, rfl, rfl⟩⟩
              · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, treeBasis_def c',
                  ← forestBasis_add, Multiset.singleton_add]
                exact Submodule.subset_span ⟨L, c, c', G, rfl, Or.inr ⟨hcut, rfl⟩⟩
            · simp
            · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
            · intro r a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
          · have hmul : ∀ u : ForestAlg ι ⊗[ℂ] ForestAlg ι,
                TensorProduct.map projA LinearMap.id
                    (((1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis c) * u) =
                  ((1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis c) *
                    TensorProduct.map projA LinearMap.id u := fun u ↦
              TensorProduct.inductionOn u (fun a b ↦ by simp)
                (fun x y hx hy ↦ by rw [mul_add, map_add, map_add, mul_add, hx, hy])
            rw [hmul]
            refine Submodule.span_induction ?_ ?_ ?_ ?_
              (ihG (fun x hx ↦ hHalt x (Multiset.mem_cons_of_mem hx))
                (fun x hx ↦ hHih x (Multiset.mem_cons_of_mem hx)))
            · rintro _ ⟨L, d, d', G', hGeq, (⟨hdlet, rfl, rfl⟩ | ⟨hcut, rfl⟩)⟩
              · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, treeBasis_def c,
                  ← forestBasis_add, Multiset.singleton_add]
                refine Submodule.subset_span ⟨L, L, L, c ::ₘ G', ?_, Or.inl ⟨hdlet, rfl, rfl⟩⟩
                rw [hGeq, Multiset.cons_swap]
              · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, treeBasis_def c,
                  ← forestBasis_add, Multiset.singleton_add]
                refine Submodule.subset_span ⟨L, d, d', c ::ₘ G', ?_, Or.inr ⟨hcut, ?_⟩⟩
                · rw [hGeq, Multiset.cons_swap]
                · congr 2; rw [Multiset.singleton_add, Multiset.cons_swap]
            · simp
            · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
            · intro r a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
      exact aux F hch_alt (fun c hc ↦ ih c hc (hch_alt c hc))
    have hlT : ∀ u : ForestAlg ι ⊗[ℂ] ForestAlg ι,
        TensorProduct.map projA LinearMap.id (LinearMap.lTensor (ForestAlg ι) (plantLin o k) u) =
          LinearMap.lTensor (ForestAlg ι) (plantLin o k)
            (TensorProduct.map projA LinearMap.id u) := fun u ↦
      TensorProduct.inductionOn u (fun a b ↦ by simp)
        (fun x y hx hy ↦ by simp only [map_add, hx, hy])
    rcases o with ⟨ty, p⟩
    have hbase : LinearMap.lTensor (ForestAlg ι) (plantLin (ty, p) k)
        (TensorProduct.map projA LinearMap.id (graftAdj (forestBasis F))) ∈
        Submodule.span ℂ
          {z | (IsLetter (DecTree.plant (ty, p) k F) ∧
                z = treeBasis (DecTree.plant (ty, p) k F) ⊗ₜ[ℂ] (1 : ForestAlg ι)) ∨
            ∃ (L T' : DecTree ι), SingleLetterCut (DecTree.plant (ty, p) k F) L T' ∧
              z = treeBasis L ⊗ₜ[ℂ] treeBasis T'} := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
      · rintro _ ⟨L, c, c', G, hFeq, (⟨hclet, rfl, rfl⟩ | ⟨hcut, rfl⟩)⟩
        · cases ty
          · rw [← plantT1_def, isAlternatingTree_plantT1] at halt
            rcases halt with h0 | ⟨u, hu, _, _⟩
            · exact absurd (hFeq.symm.trans h0) Multiset.cons_ne_zero
            · have hcard := congrArg Multiset.card (hFeq.symm.trans hu)
              simp only [Multiset.card_cons, Multiset.card_singleton] at hcard
              have hG0 : G = 0 := Multiset.card_eq_zero.mp (by omega)
              subst hG0
              rw [LinearMap.lTensor_tmul, plantLin_forestBasis, hFeq]
              have hcut_leaf : SingleLetterCut (DecTree.plant (.t1, p) k (L ::ₘ 0)) L (leaf p k) :=
                by
                  rw [Multiset.cons_zero, ← plantT1_def]
                  exact .plantT1_leaf p k L hclet
              exact Submodule.subset_span
                (Or.inr ⟨L, leaf p k, hcut_leaf, by rw [leaf_def]⟩)
          · rw [← plantT2_def, isAlternatingTree_plantT2] at halt
            have hc1 : L.rootLabel.1 = .t1 := (halt L (hFeq ▸ Multiset.mem_cons_self L G)).1
            have hc2 : L.rootLabel.1 = .t2 := ((isLetter_iff L).mp hclet).1
            rw [hc1] at hc2; cases hc2
        · rw [LinearMap.lTensor_tmul, plantLin_forestBasis, hFeq]
          exact Submodule.subset_span (Or.inr ⟨L, DecTree.plant (ty, p) k (c' ::ₘ G),
            .plant_child (ty, p) k c c' L G hcut, rfl⟩)
      · simp
      · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
    cases ty
    · rw [← plantT1_def, graftAdj_plantT1, plantT1_def, hlT]; exact hbase
    · rw [← plantT2_def, graftAdj_plantT2, plantT2_def, map_add, hlT]
      refine Submodule.add_mem _ hbase ?_
      rw [TensorProduct.map_tmul, LinearMap.id_apply, projA_treeBasis]
      by_cases hlet : IsLetter (DecTree.plant (.t2, p) k F)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlet h)]
        exact Submodule.subset_span (Or.inl ⟨hlet, rfl⟩)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlet), TensorProduct.zero_tmul]
        exact Submodule.zero_mem _

/-- Every word `w ∈ (arbo (treeBasis T)).support` of an alternating $\mathfrak{t}_2$-rooted tree `T`
either equals `[T]` (when `IsLetter T`) or has the form `L :: w'` for some single-letter cut
`SingleLetterCut T L T'` and `w' ∈ (arbo (treeBasis T')).support`. -/
private lemma arbo_treeBasis_support_decomp {ι : Type*} {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (halt : IsAlternatingTree T) {w : Word ι}
    (hw : w ∈ (arbo (treeBasis T)).support) :
    (IsLetter T ∧ w = [T]) ∨
      ∃ (L T' : DecTree ι) (w' : Word ι),
        SingleLetterCut T L T' ∧ w = L :: w' ∧ w' ∈ (arbo (treeBasis T')).support := by
  classical
  have hpos : 0 < forestOrd ({T} : Forest ι) := by
    rw [forestOrd_singleton, ← DecTree.plant_eta T, treeOrd_plant, ht2,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    omega
  rw [treeBasis_def, arbo_eq_concat_graftAdj hpos, ← treeBasis_def] at hw
  have hcomp : TensorProduct.map projA arbo (graftAdj (treeBasis T)) =
      LinearMap.lTensor (ForestAlg ι) arbo
        (TensorProduct.map projA LinearMap.id (graftAdj (treeBasis T))) := by
    have hfun : TensorProduct.map (projA (ι := ι)) (arbo (ι := ι)) =
        LinearMap.lTensor (ForestAlg ι) arbo ∘ₗ TensorProduct.map projA LinearMap.id := by
      ext a b; simp
    exact DFunLike.congr_fun hfun (graftAdj (treeBasis T))
  rw [hcomp] at hw
  have hspan := lTensor_projA_graftAdj_mem_span halt
  let P : ForestAlg ι ⊗[ℂ] ForestAlg ι → Prop := fun u ↦
    ∀ w ∈ (concatLin (LinearMap.lTensor (ForestAlg ι) arbo u)).support,
      (IsLetter T ∧ w = [T]) ∨
        ∃ (L T' : DecTree ι) (w' : Word ι),
          SingleLetterCut T L T' ∧ w = L :: w' ∧ w' ∈ (arbo (treeBasis T')).support
  have hP : P (TensorProduct.map projA LinearMap.id (graftAdj (treeBasis T))) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro _ (⟨hlet, rfl⟩ | ⟨L, T', hcut, rfl⟩)
      · intro w hw'
        rw [LinearMap.lTensor_tmul, arbo_one, concatLin_treeBasis, emptyWord_def,
          prependWordAlg_wordBasis, wordBasis_def] at hw'
        exact Or.inl ⟨hlet, Finset.mem_singleton.mp (Finsupp.support_single_subset hw')⟩
      · intro w hw'
        rw [LinearMap.lTensor_tmul, concatLin_treeBasis, prependWordAlg_eq_mapDomain] at hw'
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hw') with ⟨w', hw'_mem, rfl⟩
        exact Or.inr ⟨L, T', w', hcut, rfl, hw'_mem⟩
    · intro w hw'; simp at hw'
    · intro a b _ _ ha hb w hw'
      rw [map_add, map_add] at hw'
      rcases Finset.mem_union.mp (Finsupp.support_add hw') with h | h
      · exact ha w h
      · exact hb w h
    · intro c a _ ha w hw'
      rw [map_smul, map_smul] at hw'
      exact ha w (Finsupp.support_smul hw')
  exact hP w hw

/-! ### 2. Unified word-level dominant-phase core theorem -/

/-- Unified sign-alignment invariant preserved by single-letter cuts, covering:
1. even dispersion order `Even σ` (with `ε = -a_r.sign`),
2. arbitrary dispersion order under `HasAlignedOppSubtrees a_r T` (with `ε = -a_r.sign`),
3. arbitrary dispersion order when all leaves share the signed root parity `a_r.sign`
   (with `ε = a_r.sign`). -/
private def WordDomInv {ι : Type*} (σ : ℕ) (a_r : EdgeParity) (ε : ℤ) (T : DecTree ι) : Prop :=
  (Even σ ∧ ε = -a_r.sign) ∨
    (HasAlignedOppSubtrees a_r T ∧ ε = -a_r.sign) ∨
    ((∀ p ∈ treeLeaves T, ∀ i ∈ p.2.support, p.1.sign * p.2 i = a_r.sign) ∧ ε = a_r.sign)

private lemma wordDomInv_coeff_ne_zero {ι : Type*} {σ : ℕ} {a_r : EdgeParity} {ε : ℤ}
    {T : DecTree ι} (hinv : WordDomInv σ a_r ε T) :
    2 * a_r.sign * ε ^ σ ≠ 0 := by
  have hε : ε = -a_r.sign ∨ ε = a_r.sign := by
    rcases hinv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  rcases hε with rfl | rfl <;> cases a_r <;> simp

private lemma wordDomInv_cut {ι : Type*} {σ : ℕ} {ε : ℤ} {T S T' : DecTree ι}
    (hcut : SingleLetterCut T S T')
    (halt : IsAlternatingTree T) (hpm : IsParityMatched T)
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) (hdisj : HasDisjointUnitLeaves T)
    (hinv : WordDomInv σ T.rootLabel.2 ε T) :
    WordDomInv σ T'.rootLabel.2 ε T' := by
  obtain ⟨_, hT'lab, _⟩ := singleLetterCut_root hcut
  rw [hT'lab]
  rcases hinv with ⟨he, hε⟩ | ⟨hal, hε⟩ | ⟨hsame, hε⟩
  · exact Or.inl ⟨he, hε⟩
  · exact Or.inr (Or.inl
      ⟨(singleLetterCut_aligned_aux hcut halt hpm ht1 hbal hdisj hal).1, hε⟩)
  · obtain ⟨_, _, _, _, _, _, _, hSt1, hSbal, hSdisj, M, hM_T, hM_T'⟩ :=
      singleLetterCut_invariants hcut halt hpm ht1 hbal hdisj
    obtain ⟨hSsupp, hScoeff⟩ := rootFreq_support_and_coeff hSt1 hSbal hSdisj
    refine Or.inr (Or.inr ⟨fun q hq i hi ↦ ?_, hε⟩)
    rw [hM_T', Multiset.mem_add, Multiset.mem_singleton] at hq
    rcases hq with rfl | hqM
    · have hiS : i ∈ leafVarSet S := hSsupp ▸ hi
      rcases mem_leafVarSet.mp hiS with ⟨r, hr, hir⟩
      rw [hScoeff r hr i hir]
      exact hsame r (by rw [hM_T]; exact Multiset.mem_add.mpr (Or.inl hr)) i hir
    · exact hsame q (by rw [hM_T]; exact Multiset.mem_add.mpr (Or.inr hqM)) i hi

/-- Pure-power expansion of any corolla letter `S ∈ A` with `HasT1Leaves`, `IsFreqBalanced`, and
`HasDisjointUnitLeaves`. -/
private lemma letter_phase_purePow {ι : Type*} [DecidableEq ι] {d σ : ℕ} (hσ : 2 ≤ σ)
    (L : DispersionSymbol d σ) {S : DecTree ι} (hSlet : IsLetter S) (hSt1 : HasT1Leaves S)
    (hSbal : IsFreqBalanced S) (hSdisj : HasDisjointUnitLeaves S) :
    ∃ RS : FreqPoly ι d,
      freqDeg RS < σ ∧
        treePhase (dispBasePoly L) S =
          (∑ i ∈ leafVarSet S,
            MvPolynomial.C
              ((((if i ∈ oppVarSet S then 2 * S.rootLabel.2.sign else 0) *
                (S.rootLabel.2.sign * S.rootFreq i) ^ σ) : ℤ) : ℝ) *
              symFreqPow d σ (symVar i)) + RS := by
  obtain ⟨hSt2, hSch⟩ := (isLetter_iff S).mp hSlet
  have hSne : S.children ≠ 0 := by
    have h := (hasT1Leaves_plant S.rootLabel S.rootFreq S.children).mp
      (by rwa [DecTree.plant_eta])
    intro h0; have := h.1 h0; rw [hSt2] at this; cases this
  have hleaves_S : treeLeaves S = S.children.map fun c ↦ (c.rootLabel.2, c.rootFreq) := by
    conv_lhs => rw [← DecTree.plant_eta S]
    rw [treeLeaves_plant_of_ne_zero _ _ hSne]
    have hbd : S.children.bind treeLeaves =
        S.children.bind fun c ↦ ({(c.rootLabel.2, c.rootFreq)} :
          Multiset (EdgeParity × SymFreq ι)) := by
      refine Multiset.bind_congr fun c hc ↦ ?_
      obtain ⟨_, hc0⟩ := hSch c hc
      conv_lhs => rw [← DecTree.plant_eta c, hc0]
      exact treeLeaves_plant_zero c.rootLabel c.rootFreq
    rw [hbd, Multiset.bind_singleton]
  have hnd_ch : (S.children.bind fun c ↦ c.rootFreq.support.val).Nodup := by
    have h := ((hasDisjointUnitLeaves_iff S).mp hSdisj).2
    rw [hleaves_S, Multiset.bind_map] at h
    exact h
  obtain ⟨hSsupp, hScoeff⟩ := rootFreq_support_and_coeff hSt1 hSbal hSdisj
  obtain ⟨R0, hR0_deg, hR0_eq⟩ :=
    edgePoly_dispBasePoly_eq_purePow_add_lower hσ L S.rootLabel S.rootFreq
  rw [hSt2, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hSsupp] at hR0_eq
  obtain ⟨Rch, hRch_deg, hRch_eq⟩ := forestPhase_leaves_purePow hσ L S.children hSch hnd_ch
  refine ⟨R0 + Rch, (freqDeg_add_le _ _).trans_lt (max_lt hR0_deg hRch_deg), ?_⟩
  have hphaseS : treePhase (dispBasePoly L) S =
      edgePoly (dispBasePoly L) S.rootLabel S.rootFreq +
        forestPhase (dispBasePoly L) S.children := by
    conv_lhs => rw [← DecTree.plant_eta S, treePhase_plant]
  have hch_finset :
      (S.children.map fun c ↦ ∑ i ∈ c.rootFreq.support,
        MvPolynomial.C (((-c.rootLabel.2.sign * (c.rootLabel.2.sign * c.rootFreq i) ^ σ :
          ℤ) : ℝ)) * symFreqPow d σ (symVar i)).sum =
      ∑ i ∈ leafVarSet S,
        MvPolynomial.C
          (((-(if i ∈ oppVarSet S then -S.rootLabel.2.sign else S.rootLabel.2.sign) *
            (S.rootLabel.2.sign * S.rootFreq i) ^ σ : ℤ) : ℝ)) *
          symFreqPow d σ (symVar i) := by
    have hcongr : (S.children.map fun c ↦ ∑ i ∈ c.rootFreq.support,
          MvPolynomial.C (((-c.rootLabel.2.sign * (c.rootLabel.2.sign * c.rootFreq i) ^ σ :
            ℤ) : ℝ)) * symFreqPow d σ (symVar i)) =
        S.children.map fun c ↦ ∑ i ∈ c.rootFreq.support,
          MvPolynomial.C
            (((-(if i ∈ oppVarSet S then -S.rootLabel.2.sign else S.rootLabel.2.sign) *
              (S.rootLabel.2.sign * S.rootFreq i) ^ σ : ℤ) : ℝ)) *
            symFreqPow d σ (symVar i) := by
      refine Multiset.map_congr rfl fun c hc ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      have hcmem : (c.rootLabel.2, c.rootFreq) ∈ treeLeaves S :=
        hleaves_S ▸ Multiset.mem_map_of_mem _ hc
      have hce := hScoeff (c.rootLabel.2, c.rootFreq) hcmem i hi
      have hiff := mem_oppVarSet_iff_of_disjoint hSdisj hcmem hi
      rw [← hce]
      by_cases hne : c.rootLabel.2 ≠ S.rootLabel.2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hne) h),
          sign_mul_neg_self S.rootLabel.2 c.rootLabel.2 hne]
      · have heq : c.rootLabel.2 = S.rootLabel.2 := by tauto
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hne), heq]
    rw [hcongr, multiset_sum_finset_sum_of_nodup S.children (fun c ↦ c.rootFreq.support) _ hnd_ch]
    congr 1
    ext i
    simp only [leafVarSet_def, hleaves_S, Multiset.bind_map, Multiset.mem_toFinset]
  rw [hphaseS, hR0_eq, hRch_eq, hch_finset]
  have hcomb :
      (∑ i ∈ leafVarSet S,
          MvPolynomial.C ((S.rootLabel.2.sign * (S.rootLabel.2.sign * S.rootFreq i) ^ σ : ℤ) :
            ℝ) * symFreqPow d σ (symVar i)) +
        (∑ i ∈ leafVarSet S,
          MvPolynomial.C
            (((-(if i ∈ oppVarSet S then -S.rootLabel.2.sign else S.rootLabel.2.sign) *
              (S.rootLabel.2.sign * S.rootFreq i) ^ σ : ℤ) : ℝ)) *
            symFreqPow d σ (symVar i)) =
      ∑ i ∈ leafVarSet S,
        MvPolynomial.C
          ((((if i ∈ oppVarSet S then 2 * S.rootLabel.2.sign else 0) *
            (S.rootLabel.2.sign * S.rootFreq i) ^ σ) : ℤ) : ℝ) *
          symFreqPow d σ (symVar i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_mul, ← map_add]
    congr 2
    split_ifs <;> push_cast <;> ring
  calc
    _ = ((∑ i ∈ leafVarSet S,
          MvPolynomial.C ((S.rootLabel.2.sign * (S.rootLabel.2.sign * S.rootFreq i) ^ σ : ℤ) :
            ℝ) * symFreqPow d σ (symVar i)) +
        (∑ i ∈ leafVarSet S,
          MvPolynomial.C
            (((-(if i ∈ oppVarSet S then -S.rootLabel.2.sign else S.rootLabel.2.sign) *
              (S.rootLabel.2.sign * S.rootFreq i) ^ σ : ℤ) : ℝ)) *
            symFreqPow d σ (symVar i))) + (R0 + Rch) := by ring
    _ = _ := by rw [hcomb]

/-- Core inductive theorem for `wordDom (treePhase (dispBasePoly L)) w` on every word
`w ∈ (arbo (treeBasis T)).support`, parameterized by `WordDomInv σ T.rootLabel.2 ε T`. -/
private lemma wordDom_inductive_core {ι : Type*} {d σ : ℕ} (hσ : 2 ≤ σ) (hd : 0 < d)
    (L : DispersionSymbol d σ) (ε : ℤ) :
    ∀ n (T : DecTree ι), treeOrd T ≤ n →
      T.rootLabel.1 = .t2 → IsAlternatingTree T → IsParityMatched T →
      HasT1Leaves T → IsFreqBalanced T → HasDisjointUnitLeaves T →
      WordDomInv σ T.rootLabel.2 ε T →
      ∀ w ∈ (arbo (treeBasis T)).support,
        ((oppVarSet T).Nonempty →
          wordDom (treePhase (dispBasePoly L)) w =
            MvPolynomial.C ((2 * T.rootLabel.2.sign * ε ^ σ : ℤ) : ℝ) *
              symFreqPow d σ (∑ i ∈ oppVarSet T, symVar i)) ∧
        (oppVarSet T = ∅ →
          freqDeg (wordDom (treePhase (dispBasePoly L)) w) < σ ∧
            (L.lowerPart = 0 → wordDom (treePhase (dispBasePoly L)) w = 0)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T hord ht2
    have hpos : 0 < treeOrd T := by
      rw [← DecTree.plant_eta T, treeOrd_plant, ht2, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      omega
    omega
  | succ n ih =>
    intro T hord ht2 halt hpm ht1 hbal hdisj hinv w hw
    have hσ1 : 1 ≤ σ := by omega
    have hc_ne : (2 * T.rootLabel.2.sign * ε ^ σ : ℤ) ≠ 0 := wordDomInv_coeff_ne_zero hinv
    have hdisj' := (hasDisjointUnitLeaves_iff T).mp hdisj
    have hunit_of_mem : ∀ i ∈ leafVarSet T,
        T.rootLabel.2.sign * T.rootFreq i = 1 ∨ T.rootLabel.2.sign * T.rootFreq i = -1 := by
      intro i hi
      rcases mem_leafVarSet.mp hi with ⟨p, hp, hip⟩
      rw [(rootFreq_support_and_coeff ht1 hbal hdisj).2 p hp i hip]
      rcases hdisj'.1 p hp i hip with h1 | h1 <;> cases p.1 <;> simp [h1]
    have hpow_opp : ∀ i ∈ oppVarSet T,
        (T.rootLabel.2.sign * T.rootFreq i) ^ σ = ε ^ σ := by
      intro i hi
      rcases hinv with ⟨heven, hε⟩ | ⟨hal, hε⟩ | ⟨hsame, hε⟩
      · have hunit := hunit_of_mem i (oppVarSet_subset_leafVarSet T hi)
        have hneg_even : (-1 : ℤ) ^ σ = 1 := Even.neg_one_pow heven
        rcases hunit with h1 | h1 <;> rw [h1, hε] <;> cases T.rootLabel.2 <;> simp [hneg_even]
      · rcases mem_oppVarSet.mp hi with ⟨p, hp, hpne, hip⟩
        rw [(rootFreq_support_and_coeff ht1 hbal hdisj).2 p hp i hip, hε]
        have hleaf_al : ∀ (U : DecTree ι), HasAlignedOppSubtrees T.rootLabel.2 U →
            ∀ q ∈ treeLeaves U, q.1 ≠ T.rootLabel.2 →
              ∀ j ∈ q.2.support, q.1.sign * q.2 j = -T.rootLabel.2.sign := by
          intro U
          induction U using DecTree.induction with
          | hplant o k F ihU =>
            intro hUal q hq hqne j hj
            rw [hasAlignedOppSubtrees_plant] at hUal
            by_cases hF : F = 0
            · subst hF
              rw [treeLeaves_plant_zero, Multiset.mem_singleton] at hq
              subst hq
              exact hUal.1 hqne (o.2, k) (by rw [treeLeaves_plant_zero]; simp) j hj
            · rw [treeLeaves_plant_of_ne_zero o k hF, Multiset.mem_bind] at hq
              rcases hq with ⟨c, hc, hqc⟩
              exact ihU c hc (hUal.2 c hc) q hqc hqne j hj
        rw [hleaf_al T hal p hp hpne i hip]
      · rcases mem_oppVarSet.mp hi with ⟨p, hp, _, hip⟩
        rw [(rootFreq_support_and_coeff ht1 hbal hdisj).2 p hp i hip, hsame p hp i hip, hε]
    rcases arbo_treeBasis_support_decomp ht2 halt hw with ⟨hlet, rfl⟩ |
      ⟨S, T', w', hcut, rfl, hw'⟩
    · -- Base case: `T` is a corolla letter and `w = [T]`
      obtain ⟨RT, hRT_deg, hRT_eq⟩ := letter_phase_purePow hσ L hlet ht1 hbal hdisj
      have hphase : treePhase (dispBasePoly L) T =
          MvPolynomial.C ((2 * T.rootLabel.2.sign * ε ^ σ : ℤ) : ℝ) *
            (∑ i ∈ oppVarSet T, symFreqPow d σ (symVar i)) + RT := by
        rw [hRT_eq]
        congr 1
        rw [Finset.mul_sum, sum_subset_eq_sum_ite (oppVarSet_subset_leafVarSet T)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hop : i ∈ oppVarSet T
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hop h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hop h), hpow_opp i hop]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hop),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hop)]
          simp
      rw [wordDom_cons, wordDom_nil, add_zero, hphase]
      refine ⟨fun hne ↦ projDom_of_purePow_add_lower hσ1 hd hc_ne hne hRT_deg,
        fun hempty ↦ ?_⟩
      rw [hempty, Finset.sum_empty, mul_zero, zero_add]
      refine ⟨(freqDeg_projDom_le _).trans_lt hRT_deg, fun hlow0 ↦ ?_⟩
      have hRT_eq' : RT = treePhase (dispBasePoly L) T := by
        rw [hphase, hempty, Finset.sum_empty, mul_zero, zero_add]
      rw [hRT_eq']
      exact projDom_eq_zero_of_isHomogTotal_of_freqDeg_lt
        (isHomogTotal_treePhase_of_lowerPart_zero hlow0 T) (hRT_eq' ▸ hRT_deg)
    · -- Inductive step: `w = S :: w'` with `SingleLetterCut T S T'` and `w' ∈ arbo(T')`
      obtain ⟨hS_let, hT'lab, _⟩ := singleLetterCut_root hcut
      have hT'ord : treeOrd T' ≤ n := by have := singleLetterCut_ord hcut; omega
      obtain ⟨hT'alt, hT'pm, hT't1, hT'bal, hT'disj, _, _, hSt1, hSbal, hSdisj, M,
        hM_T, hM_T'⟩ := singleLetterCut_invariants hcut halt hpm ht1 hbal hdisj
      have hT't2 : T'.rootLabel.1 = .t2 := by rw [hT'lab, ht2]
      have hinv' : WordDomInv σ T'.rootLabel.2 ε T' :=
        wordDomInv_cut hcut halt hpm ht1 hbal hdisj hinv
      have hih := ih T' hT'ord hT't2 hT'alt hT'pm hT't1 hT'bal hT'disj hinv' w' hw'
      obtain ⟨hSsupp, hScoeff⟩ := rootFreq_support_and_coeff hSt1 hSbal hSdisj
      obtain ⟨_, hTcoeff⟩ := rootFreq_support_and_coeff ht1 hbal hdisj
      have hS_sub_T : leafVarSet S ⊆ leafVarSet T := by
        intro i hi
        rcases mem_leafVarSet.mp hi with ⟨p, hp, hip⟩
        exact mem_leafVarSet.mpr ⟨p, by rw [hM_T]; exact Multiset.mem_add.mpr (Or.inl hp), hip⟩
      have hT_eq_T' : leafVarSet T = leafVarSet T' := by
        ext i
        simp only [mem_leafVarSet, hM_T, hM_T', Multiset.mem_add, Multiset.mem_singleton]
        constructor
        · rintro ⟨p, hpS | hpM, hip⟩
          · exact ⟨(S.rootLabel.2, S.rootFreq), Or.inl rfl,
              hSsupp ▸ mem_leafVarSet.mpr ⟨p, hpS, hip⟩⟩
          · exact ⟨p, Or.inr hpM, hip⟩
        · rintro ⟨p, rfl | hpM, hip⟩
          · rcases mem_leafVarSet.mp (hSsupp ▸ hip) with ⟨q, hqS, hiq⟩
            exact ⟨q, Or.inl hqS, hiq⟩
          · exact ⟨p, Or.inr hpM, hip⟩
      have hdisj_S_M : Disjoint (leafVarSet S) ((M.bind fun p ↦ p.2.support.val).toFinset) := by
        rw [Finset.disjoint_left]
        intro i hiS hiM
        have hnd := hdisj'.2
        rw [hM_T, Multiset.add_bind, Multiset.nodup_add] at hnd
        rw [leafVarSet_def] at hiS
        exact Multiset.disjoint_left.mp hnd.2.2 (Multiset.mem_toFinset.mp hiS)
          (Multiset.mem_toFinset.mp hiM)
      have hcoeff_S_eq_T : ∀ i ∈ leafVarSet S,
          S.rootLabel.2.sign * S.rootFreq i = T.rootLabel.2.sign * T.rootFreq i := by
        intro i hi
        rcases mem_leafVarSet.mp hi with ⟨p, hp, hip⟩
        rw [hScoeff p hp i hip,
          hTcoeff p (by rw [hM_T]; exact Multiset.mem_add.mpr (Or.inl hp)) i hip]
      obtain ⟨RS, hRS_deg, hRS_eq⟩ := letter_phase_purePow hσ L hS_let hSt1 hSbal hSdisj
      have htotal :
          ∃ R : FreqPoly ι d,
            freqDeg R < σ ∧
              treePhase (dispBasePoly L) S + wordDom (treePhase (dispBasePoly L)) w' =
                MvPolynomial.C ((2 * T.rootLabel.2.sign * ε ^ σ : ℤ) : ℝ) *
                  (∑ i ∈ oppVarSet T, symFreqPow d σ (symVar i)) + R := by
        have hw'_exp : ∃ Rw' : FreqPoly ι d,
            freqDeg Rw' < σ ∧
              wordDom (treePhase (dispBasePoly L)) w' =
                MvPolynomial.C ((2 * T.rootLabel.2.sign * ε ^ σ : ℤ) : ℝ) *
                  (∑ i ∈ oppVarSet T', symFreqPow d σ (symVar i)) + Rw' := by
          by_cases hne' : (oppVarSet T').Nonempty
          · have hwd := hih.1 hne'
            rw [hT'lab] at hwd
            obtain ⟨Rw, hRw_deg, hRw_eq⟩ :=
              symFreqPow_sum_eq_purePow_add_lower (d := d) hσ (oppVarSet T') (fun _ ↦ 1)
            have hs1 : (∑ i ∈ oppVarSet T', (1 : ℤ) • symVar i) =
                ∑ i ∈ oppVarSet T', symVar i :=
              Finset.sum_congr rfl fun _ _ ↦ one_zsmul _
            rw [hs1] at hRw_eq
            have hRw' : symFreqPow d σ (∑ i ∈ oppVarSet T', symVar i) =
                (∑ i ∈ oppVarSet T', symFreqPow d σ (symVar i)) + Rw := by
              rw [hRw_eq]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp
            refine ⟨MvPolynomial.C ((2 * T.rootLabel.2.sign * ε ^ σ : ℤ) : ℝ) * Rw,
              (freqDeg_C_mul_le _ _).trans_lt hRw_deg, ?_⟩
            rw [hwd, hRw', mul_add]
          · have hemp' : oppVarSet T' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
            refine ⟨wordDom (treePhase (dispBasePoly L)) w', (hih.2 hemp').1, ?_⟩
            rw [hemp', Finset.sum_empty, mul_zero, zero_add]
        obtain ⟨Rw', hRw'_deg, hRw'_eq⟩ := hw'_exp
        refine ⟨RS + Rw', (freqDeg_add_le _ _).trans_lt (max_lt hRS_deg hRw'_deg), ?_⟩
        rw [hRS_eq, hRw'_eq]
        have hsum_comb :
            (∑ i ∈ leafVarSet S,
                MvPolynomial.C
                  ((((if i ∈ oppVarSet S then 2 * S.rootLabel.2.sign else 0) *
                    (S.rootLabel.2.sign * S.rootFreq i) ^ σ) : ℤ) : ℝ) *
                  symFreqPow d σ (symVar i)) +
              MvPolynomial.C ((2 * T.rootLabel.2.sign * ε ^ σ : ℤ) : ℝ) *
                (∑ i ∈ oppVarSet T', symFreqPow d σ (symVar i)) =
            MvPolynomial.C ((2 * T.rootLabel.2.sign * ε ^ σ : ℤ) : ℝ) *
              (∑ i ∈ oppVarSet T, symFreqPow d σ (symVar i)) := by
          rw [sum_subset_eq_sum_ite (s := leafVarSet S) hS_sub_T, Finset.mul_sum, Finset.mul_sum,
            sum_subset_eq_sum_ite (s := oppVarSet T') (hT_eq_T' ▸ oppVarSet_subset_leafVarSet T'),
            sum_subset_eq_sum_ite (s := oppVarSet T) (oppVarSet_subset_leafVarSet T),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          by_cases hiS : i ∈ leafVarSet S
          · have hiM : i ∉ M.bind fun p ↦ p.2.support.val := fun hm ↦
              Finset.disjoint_left.mp hdisj_S_M hiS (Multiset.mem_toFinset.mpr hm)
            have hT'mem : i ∈ oppVarSet T' ↔ S.rootLabel.2 ≠ T.rootLabel.2 := by
              rw [mem_oppVarSet, hM_T', hT'lab]
              constructor
              · rintro ⟨p, hp, hne, hip⟩
                rw [Multiset.mem_add, Multiset.mem_singleton] at hp
                rcases hp with rfl | hpM
                · exact hne
                · exact absurd (Multiset.mem_bind.mpr ⟨p, hpM, hip⟩) hiM
              · intro hne
                exact ⟨(S.rootLabel.2, S.rootFreq),
                  Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _)),
                  hne, hSsupp ▸ hiS⟩
            have hTmem : i ∈ oppVarSet T ↔
                ((i ∈ oppVarSet S ∧ S.rootLabel.2 = T.rootLabel.2) ∨
                  (i ∉ oppVarSet S ∧ S.rootLabel.2 ≠ T.rootLabel.2)) := by
              rcases mem_leafVarSet.mp hiS with ⟨p, hpS, hip⟩
              have hpT : p ∈ treeLeaves T := by
                rw [hM_T]; exact Multiset.mem_add.mpr (Or.inl hpS)
              have hS_iff := mem_oppVarSet_iff_of_disjoint hSdisj hpS hip
              have hT_iff := mem_oppVarSet_iff_of_disjoint hdisj hpT hip
              rw [hT_iff, hS_iff]
              cases hp1 : p.1 <;> cases hS1 : S.rootLabel.2 <;>
                cases hT1 : T.rootLabel.2 <;> decide
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiS h), hcoeff_S_eq_T i hiS]
            by_cases hST : S.rootLabel.2 = T.rootLabel.2
            · have hnotT' : i ∉ oppVarSet T' := fun h ↦ (hT'mem.mp h) hST
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotT'), add_zero]
              by_cases hopS : i ∈ oppVarSet S
              · have hopT : i ∈ oppVarSet T := hTmem.mpr (Or.inl ⟨hopS, hST⟩)
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd hopS h),
                  ite_eq_left_iff.mpr (fun h ↦ absurd hopT h), hpow_opp i hopT, hST]
              · have hnotT : i ∉ oppVarSet T := by
                  rw [hTmem]; push Not; exact ⟨fun h ↦ absurd h hopS, fun _ ↦ hST⟩
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hopS),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hnotT)]
                simp
            · have hinT' : i ∈ oppVarSet T' := hT'mem.mpr hST
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hinT' h)]
              by_cases hopS : i ∈ oppVarSet S
              · have hnotT : i ∉ oppVarSet T := by
                  rw [hTmem]; push Not; exact ⟨fun _ ↦ hST, fun h ↦ absurd hopS h⟩
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd hopS h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hnotT)]
                have hpow_cancel : (T.rootLabel.2.sign * T.rootFreq i) ^ σ = ε ^ σ := by
                  rcases hinv with ⟨heven, hε⟩ | ⟨hal, hε⟩ | ⟨hsame, hε⟩
                  · have hunit := hunit_of_mem i hi
                    have hneg1 : (-1 : ℤ) ^ σ = 1 := Even.neg_one_pow heven
                    rcases hunit with h1 | h1 <;> rw [h1, hε] <;>
                      cases T.rootLabel.2 <;> simp [hneg1]
                  · have hSal :=
                      (singleLetterCut_aligned_aux hcut halt hpm ht1 hbal hdisj hal).2 hST
                    rcases mem_leafVarSet.mp hiS with ⟨p, hpS, hip⟩
                    rw [← hcoeff_S_eq_T i hiS, hScoeff p hpS i hip, hSal p hpS i hip, hε]
                  · rcases mem_leafVarSet.mp hi with ⟨p, hp, hip⟩
                    rw [hTcoeff p hp i hip, hsame p hp i hip, hε]
                rw [hpow_cancel, ← add_mul, ← map_add]
                have hzero : (((2 * S.rootLabel.2.sign * ε ^ σ : ℤ) : ℝ) +
                    ((2 * T.rootLabel.2.sign * ε ^ σ : ℤ) : ℝ)) = 0 := by
                  rw [sign_mul_neg_self T.rootLabel.2 S.rootLabel.2 hST]
                  push_cast; ring
                rw [hzero, map_zero, zero_mul]
              · have hopT : i ∈ oppVarSet T := hTmem.mpr (Or.inr ⟨hopS, hST⟩)
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hopS),
                  ite_eq_left_iff.mpr (fun h ↦ absurd hopT h)]
                simp
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hiS), zero_add]
            have hiff_M : i ∈ oppVarSet T' ↔ i ∈ oppVarSet T := by
              simp only [mem_oppVarSet, hM_T, hM_T', hT'lab, Multiset.mem_add,
                Multiset.mem_singleton]
              constructor
              · rintro ⟨p, rfl | hpM, hne, hip⟩
                · exact absurd (hSsupp ▸ hip) hiS
                · exact ⟨p, Or.inr hpM, hne, hip⟩
              · rintro ⟨p, hpS | hpM, hne, hip⟩
                · exact absurd (mem_leafVarSet.mpr ⟨p, hpS, hip⟩) hiS
                · exact ⟨p, Or.inr hpM, hne, hip⟩
            by_cases h : i ∈ oppVarSet T
            · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (hiff_M.mpr h) h'),
                ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
            · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd (hiff_M.mp h') h),
                ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
        calc
          _ = ((∑ i ∈ leafVarSet S,
                MvPolynomial.C
                  ((((if i ∈ oppVarSet S then 2 * S.rootLabel.2.sign else 0) *
                    (S.rootLabel.2.sign * S.rootFreq i) ^ σ) : ℤ) : ℝ) *
                  symFreqPow d σ (symVar i)) +
              MvPolynomial.C ((2 * T.rootLabel.2.sign * ε ^ σ : ℤ) : ℝ) *
                (∑ i ∈ oppVarSet T', symFreqPow d σ (symVar i))) + (RS + Rw') := by ring
          _ = _ := by rw [hsum_comb]
      obtain ⟨R, hR_deg, hR_eq⟩ := htotal
      rw [wordDom_cons, hR_eq]
      refine ⟨fun hne ↦ projDom_of_purePow_add_lower hσ1 hd hc_ne hne hR_deg,
        fun hempty ↦ ?_⟩
      rw [hempty, Finset.sum_empty, mul_zero, zero_add]
      refine ⟨(freqDeg_projDom_le _).trans_lt hR_deg, fun hlow0 ↦ ?_⟩
      have hR_arg : R = treePhase (dispBasePoly L) S + wordDom (treePhase (dispBasePoly L)) w' := by
        rw [hR_eq, hempty, Finset.sum_empty, mul_zero, zero_add]
      have hhom : IsHomogTotal σ R := by
        rw [hR_arg]
        refine isHomogTotal_add (isHomogTotal_treePhase_of_lowerPart_zero hlow0 S) ?_
        by_cases hne' : (oppVarSet T').Nonempty
        · rw [hih.1 hne']; exact isHomogTotal_C_mul _ (isHomogTotal_symFreqPow d σ _)
        · rw [(hih.2 (Finset.not_nonempty_iff_eq_empty.mp hne')).2 hlow0]
          exact isHomogTotal_zero σ
      exact projDom_eq_zero_of_isHomogTotal_of_freqDeg_lt hhom hR_deg

/-! ### 3. Repaired Proposition `proof_dis` and Assumption `Assumption_1` -/

/-- **Repaired Proposition `proof_dis` (word part, even dispersion order $\sigma$)**: for any even
dispersion order `2 ≤ σ`, `0 < d`, and any alternating, parity-matched, frequency-balanced
$\mathfrak{t}_2$-rooted tree with distinct leaf variables, every word
`w ∈ (arbo (treeBasis T)).support` satisfies the exact dominant-phase formula whenever
`oppLeaves T ≠ 0 ∨ L.lowerPart = 0`. -/
theorem wordDom_eq_dominant_formula {ι : Type*} {d σ : ℕ} (hσ : 2 ≤ σ) (heven : Even σ)
    (hd : 0 < d) (L : DispersionSymbol d σ) {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (halt : IsAlternatingTree T) (hpm : IsParityMatched T)
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) (hdist : HasDistinctLeafVars T)
    (hcond : oppLeaves T ≠ 0 ∨ L.lowerPart = 0)
    {w : Word ι} (hw : w ∈ (arbo (treeBasis T)).support) :
    wordDom (treePhase (dispBasePoly L)) w =
      MvPolynomial.C (domCoeff T.rootLabel.2 σ : ℝ) * symFreqPow d σ (oppSum T) := by
  have hcore := wordDom_inductive_core hσ hd L (-T.rootLabel.2.sign) (treeOrd T) T le_rfl ht2 halt
    hpm ht1 hbal (hasDisjointUnitLeaves_of_distinct hdist) (Or.inl ⟨heven, rfl⟩) w hw
  rcases hcond with hopp | hlow0
  · rw [← sum_oppVarSet_eq_oppSum hdist, domCoeff_def]
    exact hcore.1 ((oppVarSet_nonempty_iff hdist).mpr hopp)
  · by_cases hopp : oppLeaves T = 0
    · have hemp : oppVarSet T = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h ↦
        ((oppVarSet_nonempty_iff hdist).mp h) hopp
      rw [(hcore.2 hemp).2 hlow0, oppSum_def, hopp, Multiset.map_zero, Multiset.sum_zero,
        symFreqPow_zero_of_ne_zero (by omega), mul_zero]
    · rw [← sum_oppVarSet_eq_oppSum hdist, domCoeff_def]
      exact hcore.1 ((oppVarSet_nonempty_iff hdist).mpr hopp)

/-- **Repaired Proposition `proof_dis` (word part, arbitrary order $\sigma \ge 2$ with aligned
opposite-parity subtrees)**: covers all odd orders $\sigma \ge 3$ (e.g. KdV) whenever every
opposite-parity subtree is aligned (`HasAlignedOppSubtrees T.rootLabel.2 T`). -/
theorem wordDom_eq_dominant_formula_of_aligned {ι : Type*} {d σ : ℕ} (hσ : 2 ≤ σ) (hd : 0 < d)
    (L : DispersionSymbol d σ) {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (halt : IsAlternatingTree T) (hpm : IsParityMatched T)
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) (hdist : HasDistinctLeafVars T)
    (hal : HasAlignedOppSubtrees T.rootLabel.2 T)
    (hcond : oppLeaves T ≠ 0 ∨ L.lowerPart = 0)
    {w : Word ι} (hw : w ∈ (arbo (treeBasis T)).support) :
    wordDom (treePhase (dispBasePoly L)) w =
      MvPolynomial.C (domCoeff T.rootLabel.2 σ : ℝ) * symFreqPow d σ (oppSum T) := by
  have hcore := wordDom_inductive_core hσ hd L (-T.rootLabel.2.sign) (treeOrd T) T le_rfl ht2 halt
    hpm ht1 hbal (hasDisjointUnitLeaves_of_distinct hdist) (Or.inr (Or.inl ⟨hal, rfl⟩)) w hw
  rcases hcond with hopp | hlow0
  · rw [← sum_oppVarSet_eq_oppSum hdist, domCoeff_def]
    exact hcore.1 ((oppVarSet_nonempty_iff hdist).mpr hopp)
  · by_cases hopp : oppLeaves T = 0
    · have hemp : oppVarSet T = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h ↦
        ((oppVarSet_nonempty_iff hdist).mp h) hopp
      rw [(hcore.2 hemp).2 hlow0, oppSum_def, hopp, Multiset.map_zero, Multiset.sum_zero,
        symFreqPow_zero_of_ne_zero (by omega), mul_zero]
    · rw [← sum_oppVarSet_eq_oppSum hdist, domCoeff_def]
      exact hcore.1 ((oppVarSet_nonempty_iff hdist).mpr hopp)

/-- **Assumption 1 for even-order dispersive equations** (e.g. NLS $\sigma = 2$, biharmonic
$\sigma = 4$): `SatisfiesAssumption1 (dispBasePoly L) T` holds for every alternating,
parity-matched, frequency-balanced $\mathfrak{t}_2$-rooted tree with distinct leaf variables
whenever `oppLeaves T ≠ 0 ∨ L.lowerPart = 0`. -/
theorem satisfiesAssumption1_of_even_dispersion {ι : Type*} {d σ : ℕ} (hσ : 2 ≤ σ)
    (heven : Even σ) (hd : 0 < d) (L : DispersionSymbol d σ) {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (halt : IsAlternatingTree T) (hpm : IsParityMatched T)
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) (hdist : HasDistinctLeafVars T)
    (hcond : oppLeaves T ≠ 0 ∨ L.lowerPart = 0) :
    SatisfiesAssumption1 (dispBasePoly L) T :=
  (satisfiesAssumption1_iff (dispBasePoly L) T).mpr fun _ hw ↦
    (wordDom_eq_dominant_formula hσ heven hd L ht2 halt hpm ht1 hbal hdist hcond hw).trans
      (treeDom_eq_dominant_formula hσ hd L ht2 halt hpm ht1 hbal hdist hcond).symm

/-- **Assumption 1 for general dispersive equations of any order $\sigma \ge 2$** under
opposite-parity subtree alignment (`HasAlignedOppSubtrees T.rootLabel.2 T`, automatically satisfied
by all real-valued equations such as KdV whose edges all carry the same parity). -/
theorem satisfiesAssumption1_of_aligned_dispersion {ι : Type*} {d σ : ℕ} (hσ : 2 ≤ σ)
    (hd : 0 < d) (L : DispersionSymbol d σ) {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (halt : IsAlternatingTree T) (hpm : IsParityMatched T)
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) (hdist : HasDistinctLeafVars T)
    (hal : HasAlignedOppSubtrees T.rootLabel.2 T)
    (hcond : oppLeaves T ≠ 0 ∨ L.lowerPart = 0) :
    SatisfiesAssumption1 (dispBasePoly L) T :=
  (satisfiesAssumption1_iff (dispBasePoly L) T).mpr fun _ hw ↦
    (wordDom_eq_dominant_formula_of_aligned hσ hd L ht2 halt hpm ht1 hbal hdist hal hcond hw).trans
      (treeDom_eq_dominant_formula hσ hd L ht2 halt hpm ht1 hbal hdist hcond).symm

/-- **Assumption 1 when all leaves share the root parity and `L.lowerPart = 0`**:
for any dispersion order `2 ≤ σ` (even or odd, without assuming `Even σ` or
`HasAlignedOppSubtrees`), if `oppLeaves T = 0` and `L.lowerPart = 0`, then both
`treeDom (dispBasePoly L) T` and every `wordDom (treePhase (dispBasePoly L)) w` for
`w ∈ (arbo (treeBasis T)).support` vanish, so `SatisfiesAssumption1 (dispBasePoly L) T` holds. -/
theorem satisfiesAssumption1_of_sameParity_dispersion {ι : Type*} {d σ : ℕ} (hσ : 2 ≤ σ)
    (hd : 0 < d) (L : DispersionSymbol d σ) {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (halt : IsAlternatingTree T) (hpm : IsParityMatched T)
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) (hdist : HasDistinctLeafVars T)
    (hopp : oppLeaves T = 0) (hlow0 : L.lowerPart = 0) :
    SatisfiesAssumption1 (dispBasePoly L) T := by
  refine (satisfiesAssumption1_iff (dispBasePoly L) T).mpr fun w hw ↦ ?_
  have hsame : ∀ p ∈ treeLeaves T, ∀ i ∈ p.2.support, p.1.sign * p.2 i = T.rootLabel.2.sign := by
    intro p hp i hi
    rcases ((hasDistinctLeafVars_iff T).mp hdist).1 p hp with ⟨j, hj⟩
    have hij : i = j := by
      rw [hj, symVar_def, Finsupp.support_single _ one_ne_zero] at hi
      exact Finset.mem_singleton.mp hi
    subst hij
    have hp_mem : (p.1, i) ∈ leavesWithParity T := by
      rw [leavesWithParity_def, Multiset.mem_bind]
      refine ⟨p, hp, Multiset.mem_map.mpr ⟨i, ?_, rfl⟩⟩
      exact hi
    have hpeq : p.1 = T.rootLabel.2 := by
      by_contra hne
      have : (p.1, i) ∈ oppLeaves T := by
        rw [oppLeaves_def, Multiset.mem_filter]
        exact ⟨hp_mem, hne⟩
      rw [hopp] at this
      simp at this
    rw [hpeq, hj, symVar_apply_self, mul_one]
  have hcore := wordDom_inductive_core hσ hd L T.rootLabel.2.sign (treeOrd T) T le_rfl ht2 halt
    hpm ht1 hbal (hasDisjointUnitLeaves_of_distinct hdist) (Or.inr (Or.inr ⟨hsame, rfl⟩)) w hw
  have hemp : oppVarSet T = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h ↦
    ((oppVarSet_nonempty_iff hdist).mp h) hopp
  rw [(hcore.2 hemp).2 hlow0,
    treeDom_eq_dominant_formula hσ hd L ht2 halt hpm ht1 hbal hdist (Or.inr hlow0),
    oppSum_def, hopp, Multiset.map_zero, Multiset.sum_zero,
    symFreqPow_zero_of_ne_zero (by omega), mul_zero]

end Papers.arxiv_2511_07838

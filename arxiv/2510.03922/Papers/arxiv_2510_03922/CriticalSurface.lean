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

public import Papers.arxiv_2510_03922.SubcriticalExtinction

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration


/-!
# Supercritical Percolation via Embedded Galton–Watson Process

This module completes Lemma `lemma:percu` of Couronné, Gallo, and Rolla
(`arXiv:2510.03922`, Section 2.1) by proving the supercritical survival theorem
`theta_pos_of_inv_d_lt_rhoQ`: if $\rho_Q(\mathbf{p}) > 1/d$, then $\theta(\mathbf{p}) > 0$.

## Main declarations

- `Papers.arxiv_2510_03922.theta_pos_of_inv_d_lt_rhoQ`: supercritical half of Lemma
  `lemma:percu`.

## Source correspondence

- `multirange251208.tex`, Section 2.1 (lines 461–483):
  embedded Galton–Watson process $\mathcal{T} \subseteq \mathcal{C}(o)$ and survival
  probability $\theta(\mathbf{p}) > 0$ when $\rho_Q(\mathbf{p}) > 1/d$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval Finset

namespace Papers.arxiv_2510_03922

/-! ### 1. Embedded Galton–Watson process and subtree independence -/

section SupercriticalBranching

private noncomputable def shiftSubtreeEdge {m d : ℕ} (k : Fin m → ℕ) (w : TreeVertex d) :
    LongRangeEdge d k ≃ { e : LongRangeEdge d k // w <+: e.1.1 } where
  toFun e :=
    ⟨LongRangeEdge.mk' (w ++ e.1.1) (w ++ e.1.2) e.typeIdx
      (List.prefix_append_right_inj w |>.mpr e.typeIdx_spec.1)
      (by simp [e.typeIdx_spec.2, Nat.add_assoc]), List.prefix_append w e.1.1⟩
  invFun e :=
    LongRangeEdge.mk' (e.1.1.1.drop w.length) (e.1.1.2.drop w.length) e.1.typeIdx
      (by
        rcases e.1.typeIdx_spec.1 with ⟨suf, hsuf⟩
        refine ⟨suf, ?_⟩
        obtain ⟨suf1, hsuf1⟩ := e.2
        rw [← hsuf, ← hsuf1]
        simp)
      (by
        have hw_le : w.length ≤ e.1.1.1.length := e.2.length_le
        have hlen := e.1.typeIdx_spec.2
        simp only [List.length_drop]
        omega)
  left_inv e := by
    apply Subtype.ext
    ext1 <;> exact List.drop_left
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    rcases e.2 with ⟨suf1, hsuf1⟩
    have hdrop1 : e.1.1.1.drop w.length = suf1 := by rw [← hsuf1]; exact List.drop_left
    have hw_pref2 : w <+: e.1.1.2 := e.2.trans e.1.typeIdx_spec.1
    rcases hw_pref2 with ⟨suf2, hsuf2⟩
    have hdrop2 : e.1.1.2.drop w.length = suf2 := by rw [← hsuf2]; exact List.drop_left
    ext1
    · change w ++ e.1.1.1.drop w.length = e.1.1.1; rw [hdrop1, hsuf1]
    · change w ++ e.1.1.2.drop w.length = e.1.1.2; rw [hdrop2, hsuf2]

private theorem openPath_shiftSubtree_iff {m d : ℕ} (k : Fin m → ℕ) (w : TreeVertex d)
    (ω : LongRangeEdge d k → Bool) (u v : TreeVertex d) :
    OpenPath k (fun e ↦ ω (shiftSubtreeEdge k w e).1) u v ↔
      OpenPath k ω (w ++ u) (w ++ v) := by
  constructor
  · intro h
    induction h with
    | refl => exact OpenPath.refl _ _ _
    | @tail b c _ hstep ih =>
      refine ih.trans (OpenPath.single ?_)
      rcases hstep with ⟨⟨j, hp, hl⟩, hopen⟩
      refine ⟨⟨j, List.prefix_append_right_inj w |>.mpr hp, by simp [hl, Nat.add_assoc]⟩, ?_⟩
      have heq : (⟨(w ++ b, w ++ c),
          ⟨j, List.prefix_append_right_inj w |>.mpr hp, by simp [hl, Nat.add_assoc]⟩⟩ :
          LongRangeEdge d k) =
          (shiftSubtreeEdge k w ⟨(b, c), ⟨j, hp, hl⟩⟩).1 := by
        apply Subtype.ext; rfl
      rw [heq]
      exact hopen
  · intro h
    have hmem : ∀ z : TreeVertex d, OpenPath k ω (w ++ u) z →
        ∃ z' : TreeVertex d, z = w ++ z' ∧
          OpenPath k (fun e ↦ ω (shiftSubtreeEdge k w e).1) u z' := by
      intro z hz
      induction hz with
      | refl => exact ⟨u, rfl, OpenPath.refl _ _ u⟩
      | @tail b c _ hstep ih =>
        rcases ih with ⟨b', rfl, ih_path⟩
        rcases hstep with ⟨⟨j, hp, hl⟩, hopen⟩
        have hb'_pref : b' <+: c.drop w.length := by
          rcases hp with ⟨suf, hsuf⟩
          refine ⟨suf, ?_⟩
          rw [← hsuf, List.append_assoc]
          exact List.drop_left.symm
        have hc_eq : c = w ++ c.drop w.length := by
          have hw_pref : w <+: c := (List.prefix_append w b').trans hp
          rcases hw_pref with ⟨s, hs⟩
          have hs_drop : c.drop w.length = s := by rw [← hs]; exact List.drop_left
          rw [hs_drop, hs]
        have hl' : (c.drop w.length).length = b'.length + k j := by
          have hw_le : w.length ≤ c.length := ((List.prefix_append w b').trans hp).length_le
          simp only [List.length_append] at hl
          simp only [List.length_drop]
          omega
        refine ⟨c.drop w.length, hc_eq, ih_path.trans (OpenPath.single ⟨⟨j, hb'_pref, hl'⟩, ?_⟩)⟩
        have heq : (shiftSubtreeEdge k w ⟨(b', c.drop w.length), ⟨j, hb'_pref, hl'⟩⟩).1 =
            ⟨(w ++ b', c), ⟨j, hp, hl⟩⟩ := by
          apply Subtype.ext
          ext1
          · rfl
          · exact hc_eq.symm
        dsimp only
        rw [heq]
        exact hopen
    obtain ⟨v', hv', hpath⟩ := hmem (w ++ v) h
    have hv_eq : v = v' := List.append_cancel_left hv'
    rwa [hv_eq]

private theorem map_shiftSubtree_percMeasure {m d : ℕ} (k : Fin m → ℕ)
    (hk : StrictMono k) (p : Fin m → unitInterval) (w : TreeVertex d) :
    (percMeasure d k p).map
        (fun ω : LongRangeEdge d k → Bool ↦ fun e ↦ ω (shiftSubtreeEdge k w e).1) =
      percMeasure d k p := by
  let S : Set (LongRangeEdge d k) := { e | w <+: e.1.1 }
  let pull : (LongRangeEdge d k → Bool) → (LongRangeEdge d k → Bool) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (shiftSubtreeEdge k w).symm) ∘ S.domRestrict
  have hpull_eq : (fun ω : LongRangeEdge d k → Bool ↦ fun e ↦ ω (shiftSubtreeEdge k w e).1) =
      pull := by
    ext ω e
    simp [pull, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Set.domRestrict]
  have hmeas_dom : Measurable (S.domRestrict : (LongRangeEdge d k → Bool) → S → Bool) :=
    Measurable.of_eval fun e : S ↦ @measurable_pi_apply (LongRangeEdge d k) (fun _ ↦ Bool) _ e.1
  rw [hpull_eq, ← Measure.map_map (MeasurableEquiv.measurable _) hmeas_dom,
    percMeasure_def, ProbabilityTheory.map_domRestrict_bernoulliProdMeasure]
  have hprob_eq : (fun e : S ↦ edgeProbVec d k p e.1) =
      fun a : S ↦ edgeProbVec d k p ((shiftSubtreeEdge k w).symm a) := by
    ext a
    have ha_eq : ((shiftSubtreeEdge k w) ((shiftSubtreeEdge k w).symm a)).1 = a.1 :=
      congrArg Subtype.val ((shiftSubtreeEdge k w).apply_symm_apply a)
    exact congrArg Subtype.val
      ((congrArg (edgeProbVec d k p) ha_eq).symm.trans
        (by
          simp only [edgeProbVec_apply, shiftSubtreeEdge, Equiv.coe_fn_mk]
          rw [LongRangeEdge.typeIdx_mk' hk]))
  rw [hprob_eq]
  exact ProbabilityTheory.map_piCongrLeft_bernoulliProdMeasure
    (edgeProbVec d k p) (shiftSubtreeEdge k w).symm

private noncomputable def offspringCount {m d : ℕ} (k : Fin m → ℕ) (km n : ℕ)
    (w : TreeVertex d) (ω : LongRangeEdge d k → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun v₀ : Fin n → Fin d ↦ ω ∈ branchEvent k km n w v₀).card

private theorem measurable_offspringCount (d : ℕ) {m : ℕ} (k : Fin m → ℕ)
    (km n : ℕ) (w : TreeVertex d) :
    Measurable (offspringCount k km n w) := by
  classical
  have hsum : offspringCount k km n w =
      fun ω ↦ ∑ v₀ : Fin n → Fin d, if ω ∈ branchEvent k km n w v₀ then (1 : ℕ) else 0 := by
    ext ω
    rw [offspringCount, Finset.card_filter]
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun v₀ _ ↦
    Measurable.ite (measurableSet_branchEvent d k km n w v₀) measurable_const measurable_const

private noncomputable def branchWitness {m d : ℕ} (k : Fin m → ℕ) (km n : ℕ)
    (w : TreeVertex d) (v₀ : Fin n → Fin d) (ω : LongRangeEdge d k → Bool) : TreeVertex d := by
  classical
  exact if h : ω ∈ branchEvent k km n w v₀ then Classical.choose h else w ++ vertexOfWord v₀

private theorem branchWitness_spec {m d : ℕ} {k : Fin m → ℕ} {km n : ℕ}
    {w : TreeVertex d} {v₀ : Fin n → Fin d} {ω : LongRangeEdge d k → Bool}
    (h : ω ∈ branchEvent k km n w v₀) :
    w ++ vertexOfWord v₀ <+: branchWitness k km n w v₀ ω ∧
      (branchWitness k km n w v₀ ω).length < w.length + n + km ∧
      OpenPath k ω w (branchWitness k km n w v₀ ω) := by
  classical
  dsimp only [branchWitness]
  simp only [h, ↓reduceDIte]
  rcases Classical.choose_spec h with ⟨z, j, hzu, hlen, hpref, hult, _, hopen, hpath⟩
  exact ⟨hpref, hult, hpath.trans (OpenPath.single ⟨⟨j, hzu, hlen⟩, hopen⟩)⟩

private noncomputable def gwGen {m d : ℕ} (k : Fin m → ℕ) (km n : ℕ) :
    ℕ → (LongRangeEdge d k → Bool) → Finset (TreeVertex d)
  | 0, _ => {rootVertex d}
  | g + 1, ω => by
    classical
    exact (gwGen k km n g ω).biUnion fun w ↦
      (Finset.univ.filter fun v₀ : Fin n → Fin d ↦ ω ∈ branchEvent k km n w v₀).image
        fun v₀ ↦ branchWitness k km n w v₀ ω

private def PrefixAnti {d : ℕ} (W : Finset (TreeVertex d)) : Prop :=
  ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ¬ (w₁ <+: w₂)

private theorem gwGen_props {m d : ℕ} (k : Fin m → ℕ) (km n : ℕ)
    (g : ℕ) (ω : LongRangeEdge d k → Bool) :
    (∀ w ∈ gwGen k km n g ω, OpenPath k ω (rootVertex d) w ∧ g * n ≤ w.length) ∧
      PrefixAnti (gwGen k km n g ω) := by
  classical
  induction g with
  | zero =>
    refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_⟩
    · simp only [gwGen, Finset.mem_singleton] at hw
      subst hw
      exact ⟨OpenPath.refl _ _ _, by simp⟩
    · simp only [gwGen, Finset.mem_singleton] at hw₁ hw₂
      exact absurd (hw₁.trans hw₂.symm) hne
  | succ g ih =>
    rcases ih with ⟨ih_path, ih_anti⟩
    refine ⟨?_, ?_⟩
    · intro u hu
      simp only [gwGen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu
      rcases hu with ⟨w, hw, v₀, hv₀, rfl⟩
      obtain ⟨hpref, _, hwu⟩ := branchWitness_spec hv₀
      obtain ⟨hrootw, hwlen⟩ := ih_path w hw
      refine ⟨hrootw.trans hwu, ?_⟩
      have hlen_ge : w.length + n ≤ (branchWitness k km n w v₀ ω).length := by
        have := hpref.length_le
        simp [vertexOfWord_length] at this
        omega
      have : (g + 1) * n = g * n + n := Nat.succ_mul g n
      omega
    · intro u₁ hu₁ u₂ hu₂ hne hpref12
      simp only [gwGen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu₁ hu₂
      rcases hu₁ with ⟨w₁, hw₁, v₁, hv₁, rfl⟩
      rcases hu₂ with ⟨w₂, hw₂, v₂, hv₂, rfl⟩
      obtain ⟨hp1, _, _⟩ := branchWitness_spec hv₁
      obtain ⟨hp2, _, _⟩ := branchWitness_spec hv₂
      have hw1_le : w₁ <+: branchWitness k km n w₂ v₂ ω :=
        ((List.prefix_append w₁ (vertexOfWord v₁)).trans hp1).trans hpref12
      have hw2_le : w₂ <+: branchWitness k km n w₂ v₂ ω :=
        (List.prefix_append w₂ (vertexOfWord v₂)).trans hp2
      have hw_eq : w₁ = w₂ := by
        by_contra hw_ne
        rcases List.prefix_or_prefix_of_prefix hw1_le hw2_le with h12 | h21
        · exact ih_anti w₁ hw₁ w₂ hw₂ hw_ne h12
        · exact ih_anti w₂ hw₂ w₁ hw₁ (Ne.symm hw_ne) h21
      subst hw_eq
      have hv1_le : w₁ ++ vertexOfWord v₁ <+: branchWitness k km n w₁ v₂ ω := hp1.trans hpref12
      have hlen_eq : (w₁ ++ vertexOfWord v₁).length = (w₁ ++ vertexOfWord v₂).length := by
        simp [vertexOfWord_length]
      have heq_list : w₁ ++ vertexOfWord v₁ = w₁ ++ vertexOfWord v₂ := by
        rcases List.prefix_or_prefix_of_prefix hv1_le hp2 with h12 | h21
        · exact List.IsPrefix.eq_of_length h12 hlen_eq
        · exact (List.IsPrefix.eq_of_length h21 hlen_eq.symm).symm
      have hv_eq : v₁ = v₂ := by
        have hword := List.append_cancel_left heq_list
        funext i
        have hval := congrArg (fun l : List (Fin d) ↦ l[i.1]?) hword
        change (List.ofFn v₁)[i.1]? = (List.ofFn v₂)[i.1]? at hval
        simp only [List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] at hval
        exact hval
      subst hv_eq
      exact hne rfl

private theorem gwGen_card_succ {m d : ℕ} (k : Fin m → ℕ) (km n : ℕ)
    (g : ℕ) (ω : LongRangeEdge d k → Bool) :
    (gwGen k km n (g + 1) ω).card = ∑ w ∈ gwGen k km n g ω, offspringCount k km n w ω := by
  classical
  have hdisj : ∀ w₁ ∈ gwGen k km n g ω, ∀ w₂ ∈ gwGen k km n g ω, w₁ ≠ w₂ →
      Disjoint
        ((Finset.univ.filter fun v₀ : Fin n → Fin d ↦ ω ∈ branchEvent k km n w₁ v₀).image
          fun v₀ ↦ branchWitness k km n w₁ v₀ ω)
        ((Finset.univ.filter fun v₀ : Fin n → Fin d ↦ ω ∈ branchEvent k km n w₂ v₀).image
          fun v₀ ↦ branchWitness k km n w₂ v₀ ω) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    rcases hu₁ with ⟨v₁, hv₁, rfl⟩
    rcases hu₂ with ⟨v₂, hv₂, heq⟩
    obtain ⟨hp1, _, _⟩ := branchWitness_spec hv₁
    obtain ⟨hp2, _, _⟩ := branchWitness_spec hv₂
    have hw1_le : w₁ <+: branchWitness k km n w₁ v₁ ω :=
      (List.prefix_append w₁ (vertexOfWord v₁)).trans hp1
    have hw2_le : w₂ <+: branchWitness k km n w₁ v₁ ω := by
      rw [← heq]
      exact (List.prefix_append w₂ (vertexOfWord v₂)).trans hp2
    have hanti := (gwGen_props k km n g ω).2
    rcases List.prefix_or_prefix_of_prefix hw1_le hw2_le with h12 | h21
    · exact hanti w₁ hw₁ w₂ hw₂ hne h12
    · exact hanti w₂ hw₂ w₁ hw₁ (Ne.symm hne) h21
  rw [gwGen, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.card_image_of_injOn]
  · rfl
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv₁ hv₂
    dsimp only at heq
    obtain ⟨hp1, _, _⟩ := branchWitness_spec hv₁
    obtain ⟨hp2, _, _⟩ := branchWitness_spec hv₂
    rw [heq] at hp1
    have hlen_eq : (w ++ vertexOfWord v₁).length = (w ++ vertexOfWord v₂).length := by
      simp [vertexOfWord_length]
    have heq_list : w ++ vertexOfWord v₁ = w ++ vertexOfWord v₂ := by
      rcases List.prefix_or_prefix_of_prefix hp1 hp2 with h12 | h21
      · exact List.IsPrefix.eq_of_length h12 hlen_eq
      · exact (List.IsPrefix.eq_of_length h21 hlen_eq.symm).symm
    have hword := List.append_cancel_left heq_list
    funext i
    have hval := congrArg (fun l : List (Fin d) ↦ l[i.1]?) hword
    change (List.ofFn v₁)[i.1]? = (List.ofFn v₂)[i.1]? at hval
    simp only [List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] at hval
    exact hval

end SupercriticalBranching

/-! ### 2. Subtree measurability and supercritical survival proof -/

section CriticalSurfaceTheorems

private theorem measurableSet_comap_domRestrict_of_dependsOn {ι : Type*} (S : Set ι)
    {A : Set (ι → Bool)} (hA : MeasurableSet A)
    (hdep : ∀ ω₁ ω₂ : ι → Bool, S.domRestrict ω₁ = S.domRestrict ω₂ → (ω₁ ∈ A ↔ ω₂ ∈ A)) :
    MeasurableSet[MeasurableSpace.comap S.domRestrict MeasurableSpace.pi] A := by
  classical
  let extF : (S → Bool) → (ι → Bool) := fun η i ↦ if hi : i ∈ S then η ⟨i, hi⟩ else false
  have hext_meas : Measurable extF := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i ∈ S
    · simp [extF, hi, measurable_pi_apply]
    · simp [extF, hi, measurable_const]
  have hpre : S.domRestrict ⁻¹' (extF ⁻¹' A) = A := by
    ext ω
    simp only [Set.mem_preimage]
    refine hdep (extF (S.domRestrict ω)) ω ?_
    ext ⟨i, hi⟩
    simp [extF, hi]
  rw [← hpre]
  exact ⟨extF ⁻¹' A, hext_meas hA, rfl⟩

private theorem measurableSet_gwGen {m d : ℕ} (k : Fin m → ℕ) (km n : ℕ) :
    ∀ (g : ℕ) (W : Finset (TreeVertex d)),
      MeasurableSet { ω : LongRangeEdge d k → Bool | gwGen k km n g ω = W } := by
  classical
  intro g
  induction g with
  | zero =>
    intro W
    by_cases hW : W = {rootVertex d}
    · subst hW
      have huniv : { ω : LongRangeEdge d k → Bool | gwGen k km n 0 ω = {rootVertex d} } =
          Set.univ := by ext ω; simp [gwGen]
      rw [huniv]; exact MeasurableSet.univ
    · have hemp : { ω : LongRangeEdge d k → Bool | gwGen k km n 0 ω = W } = ∅ := by
        ext ω; simp [gwGen, Ne.symm hW]
      rw [hemp]; exact MeasurableSet.empty
  | succ g ih =>
    intro W
    have hlen_bound : ∀ (r : ℕ) (ω : LongRangeEdge d k → Bool) (u : TreeVertex d),
        u ∈ gwGen k km n r ω → u.length ≤ r * (n + km) := by
      intro r
      induction r with
      | zero =>
        intro ω u hu
        simp only [gwGen, Finset.mem_singleton] at hu
        subst hu; simp
      | succ r ihr =>
        intro ω u hu
        simp only [gwGen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hu
        rcases hu with ⟨w, hw, v₀, hv₀, rfl⟩
        obtain ⟨_, hult, _⟩ := branchWitness_spec hv₀
        have hwlen := ihr ω w hw
        have : (r + 1) * (n + km) = r * (n + km) + (n + km) := Nat.succ_mul r (n + km)
        omega
    let V_bound : Finset (TreeVertex d) :=
      (Finset.range (g * (n + km) + 1)).biUnion fun r ↦
        (Finset.univ : Finset (Fin r → Fin d)).image vertexOfWord
    have hsub_V : ∀ ω : LongRangeEdge d k → Bool, gwGen k km n g ω ∈ V_bound.powerset := by
      intro ω
      rw [Finset.mem_powerset]
      intro w hw
      obtain ⟨c, hc⟩ := exists_word_of_length w
      have hwlen := hlen_bound g ω w hw
      simp only [V_bound, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨w.length, Nat.lt_succ_of_le hwlen, c, hc⟩
    have heq : { ω : LongRangeEdge d k → Bool | gwGen k km n (g + 1) ω = W } =
        ⋃ W₀ ∈ V_bound.powerset,
          { ω | gwGen k km n g ω = W₀ } ∩
            { ω | W₀.biUnion (fun w ↦
              (Finset.univ.filter fun v₀ : Fin n → Fin d ↦ ω ∈ branchEvent k km n w v₀).image
                fun v₀ ↦ branchWitness k km n w v₀ ω) = W } := by
      ext ω
      simp only [Set.mem_ofPred_eq, gwGen, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro h
        exact ⟨gwGen k km n g ω, hsub_V ω, rfl, h⟩
      · rintro ⟨W₀, _, rfl, h⟩
        exact h
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun W₀ _ ↦ (ih W₀).inter ?_
    have hwit_fin : ∀ (w : TreeVertex d) (v₀ : Fin n → Fin d) (u : TreeVertex d),
        MeasurableSet { ω : LongRangeEdge d k → Bool | branchWitness k km n w v₀ ω = u } := by
      intro w v₀ u
      let F_edges : Finset (LongRangeEdge d k) :=
        ((Finset.range (w.length + n)).biUnion fun r ↦
          (Finset.univ : Finset (Fin r → Fin d)).biUnion fun cx ↦
            (Finset.univ : Finset (Fin m)).biUnion fun j ↦
              (Finset.univ : Finset (Fin (k j) → Fin d)).image fun cs ↦
                LongRangeEdge.mk' (vertexOfWord cx) (vertexOfWord cx ++ vertexOfWord cs) j
                  (List.prefix_append _ _) (by simp [vertexOfWord_length]))
      let extF : (F_edges → Bool) → (LongRangeEdge d k → Bool) :=
        fun η e ↦ if he : e ∈ F_edges then η ⟨e, he⟩ else false
      have heq_f : { ω : LongRangeEdge d k → Bool | branchWitness k km n w v₀ ω = u } =
          (fun ω : LongRangeEdge d k → Bool ↦ fun e : F_edges ↦ ω e.1) ⁻¹'
            { η : F_edges → Bool | branchWitness k km n w v₀ (extF η) = u } := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        suffices h_eq : branchWitness k km n w v₀ (extF fun e : F_edges ↦ ω e.1) =
            branchWitness k km n w v₀ ω by rw [h_eq]
        have h_agree_edge : ∀ (x y : TreeVertex d) (j : Fin m) (hxy : x <+: y)
            (hlen : y.length = x.length + k j), x.length < w.length + n →
            extF (fun e : F_edges ↦ ω e.1) ⟨(x, y), ⟨j, hxy, hlen⟩⟩ =
              ω ⟨(x, y), ⟨j, hxy, hlen⟩⟩ := by
          intro x y j hxy hlen hxlt
          have hmem : (⟨(x, y), ⟨j, hxy, hlen⟩⟩ : LongRangeEdge d k) ∈ F_edges := by
            obtain ⟨cx, hcx⟩ := exists_word_of_length x
            rcases hxy with ⟨suf, hsuf⟩
            obtain ⟨cs, hcs⟩ := exists_word_of_length suf
            have hcs_len : suf.length = k j := by
              have := congrArg List.length hsuf
              simp at this; omega
            let cs' : Fin (k j) → Fin d := fun i ↦ cs ⟨i.1, by omega⟩
            have hcs'_eq : vertexOfWord cs' = suf := by
              rw [← hcs]
              change List.ofFn cs' = List.ofFn cs
              apply List.ext_getElem
              · simp [hcs_len]
              · intro i _ _; simp [cs']
            simp only [F_edges, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
              Finset.mem_univ, true_and]
            refine ⟨x.length, hxlt, cx, j, cs', ?_⟩
            apply Subtype.ext
            ext1
            · exact hcx
            · simp [hcx, hcs'_eq, hsuf]
          simp [extF, hmem]
        have h_agree_path : ∀ z : TreeVertex d, z.length < w.length + n →
            (OpenPath k (extF fun e : F_edges ↦ ω e.1) w z ↔ OpenPath k ω w z) := by
          intro z hzlt
          suffices hsuff : ∀ (ξ₁ ξ₂ : LongRangeEdge d k → Bool),
              (∀ (x y : TreeVertex d) (j : Fin m) (hxy : x <+: y)
                (hlen : y.length = x.length + k j), x.length < w.length + n →
                ξ₁ ⟨(x, y), ⟨j, hxy, hlen⟩⟩ = ξ₂ ⟨(x, y), ⟨j, hxy, hlen⟩⟩) →
              OpenPath k ξ₁ w z → OpenPath k ξ₂ w z by
            exact ⟨hsuff _ _ h_agree_edge, hsuff _ _ fun x y j hxy hlen hx ↦
              (h_agree_edge x y j hxy hlen hx).symm⟩
          intro ξ₁ ξ₂ hξ hp
          induction hp with
          | refl => exact OpenPath.refl _ _ _
          | @tail x y hwx hstep ihp =>
            rcases hstep with ⟨⟨j, hxy, hlen⟩, hopen⟩
            have hxlt : x.length < w.length + n := by
              have := hxy.length_le; omega
            refine (ihp hxlt).trans (OpenPath.single ⟨⟨j, hxy, hlen⟩, ?_⟩)
            rw [← hξ x y j hxy hlen hxlt]
            exact hopen
        have hev_iff : (extF fun e : F_edges ↦ ω e.1) ∈ branchEvent k km n w v₀ ↔
            ω ∈ branchEvent k km n w v₀ := by
          change (∃ u' z j hzu hlen, w ++ vertexOfWord v₀ <+: u' ∧
            u'.length < w.length + n + km ∧ z.length < w.length + n ∧
            (extF fun e : F_edges ↦ ω e.1) ⟨(z, u'), ⟨j, hzu, hlen⟩⟩ = true ∧
            OpenPath k (extF fun e : F_edges ↦ ω e.1) w z) ↔
            (∃ u' z j hzu hlen, w ++ vertexOfWord v₀ <+: u' ∧ u'.length < w.length + n + km ∧
              z.length < w.length + n ∧ ω ⟨(z, u'), ⟨j, hzu, hlen⟩⟩ = true ∧ OpenPath k ω w z)
          refine exists_congr fun u' ↦ exists_congr fun z ↦ exists_congr fun j ↦
            exists_congr fun hzu ↦ exists_congr fun hlen ↦ ?_
          by_cases hzlt : z.length < w.length + n
          · simp [hzlt, h_agree_edge z u' j hzu hlen hzlt, h_agree_path z hzlt]
          · simp [hzlt]
        simp only [branchWitness]
        by_cases h1 : (extF fun e : F_edges ↦ ω e.1) ∈ branchEvent k km n w v₀
        · have h2 : ω ∈ branchEvent k km n w v₀ := hev_iff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          have hpred_eq :
              (fun u' : TreeVertex d ↦ ∃ z j hzu hlen,
                w ++ vertexOfWord v₀ <+: u' ∧ u'.length < w.length + n + km ∧
                z.length < w.length + n ∧
                (extF fun e : F_edges ↦ ω e.1) ⟨(z, u'), ⟨j, hzu, hlen⟩⟩ = true ∧
                OpenPath k (extF fun e : F_edges ↦ ω e.1) w z) =
              (fun u' : TreeVertex d ↦ ∃ z j hzu hlen,
                w ++ vertexOfWord v₀ <+: u' ∧ u'.length < w.length + n + km ∧
                z.length < w.length + n ∧ ω ⟨(z, u'), ⟨j, hzu, hlen⟩⟩ = true ∧
                OpenPath k ω w z) := by
            ext u'
            refine exists_congr fun z ↦ exists_congr fun j ↦
              exists_congr fun hzu ↦ exists_congr fun hlen ↦ ?_
            by_cases hzlt : z.length < w.length + n
            · simp [hzlt, h_agree_edge z u' j hzu hlen hzlt, h_agree_path z hzlt]
            · simp [hzlt]
          change Classical.choose h1 = Classical.choose h2
          congr
        · have h2 : ω ∉ branchEvent k km n w v₀ := fun h ↦ h1 (hev_iff.mpr h)
          simp only [h1, h2, ↓reduceDIte]
      rw [heq_f]
      have hmeas_res : Measurable (fun ω : LongRangeEdge d k → Bool ↦ fun e : F_edges ↦ ω e.1) :=
        Measurable.of_eval fun e : F_edges ↦
          @measurable_pi_apply (LongRangeEdge d k) (fun _ ↦ Bool) _ e.1
      exact hmeas_res MeasurableSet.of_discrete
    have h_eval : ∀ ω : LongRangeEdge d k → Bool,
        (W₀.biUnion fun w ↦
          (Finset.univ.filter fun v₀ : Fin n → Fin d ↦ ω ∈ branchEvent k km n w v₀).image
            fun v₀ ↦ branchWitness k km n w v₀ ω) = W ↔
        ∃ (act : W₀ → Finset (Fin n → Fin d))
          (wit : (w : W₀) → (v₀ : Fin n → Fin d) → TreeVertex d),
          (W₀.attach.biUnion fun w ↦ (act w).image fun v₀ ↦ wit w v₀) = W ∧
          (∀ (w : W₀) (v₀ : Fin n → Fin d),
            (v₀ ∈ act w ↔ ω ∈ branchEvent k km n w.1 v₀) ∧
            (v₀ ∈ act w → branchWitness k km n w.1 v₀ ω = wit w v₀)) := by
      intro ω
      constructor
      · intro hT
        refine ⟨fun w ↦ Finset.univ.filter fun v₀ ↦ ω ∈ branchEvent k km n w.1 v₀,
          fun w v₀ ↦ branchWitness k km n w.1 v₀ ω, ?_, fun w v₀ ↦ ?_⟩
        · convert hT using 2
          ext u
          simp [Finset.mem_biUnion, Finset.mem_image]
        · simp
      · rintro ⟨act, wit, hT, hspec⟩
        convert hT using 2
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_attach]
        constructor
        · rintro ⟨w, hw, v₀, hv₀, rfl⟩
          obtain ⟨hact, hwit⟩ := hspec ⟨w, hw⟩ v₀
          exact ⟨⟨w, hw⟩, v₀, hact.mpr hv₀, (hwit (hact.mpr hv₀)).symm⟩
        · rintro ⟨w, v₀, hv₀, rfl⟩
          obtain ⟨hact, hwit⟩ := hspec w v₀
          exact ⟨w.1, w.2, v₀, hact.mp hv₀, hwit hv₀⟩
    let B_all : Finset (TreeVertex d) :=
      W₀.biUnion fun w ↦
        (Finset.range (w.length + n + km + 1)).biUnion fun r ↦
          (Finset.univ : Finset (Fin r → Fin d)).image vertexOfWord
    have hpre_eq : { ω : LongRangeEdge d k → Bool |
          W₀.biUnion (fun w ↦
            (Finset.univ.filter fun v₀ : Fin n → Fin d ↦ ω ∈ branchEvent k km n w v₀).image
              fun v₀ ↦ branchWitness k km n w v₀ ω) = W } =
        ⋃ (act : W₀ → Finset (Fin n → Fin d)),
          ⋃ (wit : W₀ → (Fin n → Fin d) → B_all),
            ⋃ (_ : (W₀.attach.biUnion fun w ↦ (act w).image fun v₀ ↦ (wit w v₀).1) = W),
              ⋂ (w : W₀), ⋂ (v₀ : Fin n → Fin d),
                if v₀ ∈ act w then
                  branchEvent k km n w.1 v₀ ∩
                    { ω | branchWitness k km n w.1 v₀ ω = (wit w v₀).1 }
                else (branchEvent k km n w.1 v₀)ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, h_eval, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · rintro ⟨act, wit, hT, hspec⟩
        have hwit_mem : ∀ (w : W₀) (v₀ : Fin n → Fin d),
            ∃ b : B_all, v₀ ∈ act w → wit w v₀ = b.1 := by
          intro w v₀
          by_cases hv₀ : v₀ ∈ act w
          · have heq := ((hspec w v₀).2 hv₀).symm
            have hlen_lt : (branchWitness k km n w.1 v₀ ω).length < w.1.length + n + km :=
              (branchWitness_spec ((hspec w v₀).1.mp hv₀)).2.1
            obtain ⟨c, hc⟩ := exists_word_of_length (branchWitness k km n w.1 v₀ ω)
            have hmem : branchWitness k km n w.1 v₀ ω ∈ B_all := by
              simp only [B_all, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
                Finset.mem_univ, true_and]
              exact ⟨w.1, w.2, _, Nat.lt_succ_of_le hlen_lt.le, c, hc⟩
            exact ⟨⟨branchWitness k km n w.1 v₀ ω, hmem⟩, fun _ ↦ heq⟩
          · obtain ⟨b, hb⟩ : ∃ b, b ∈ B_all := by
              let c : Fin 0 → Fin d := Fin.elim0
              refine ⟨vertexOfWord c, ?_⟩
              simp only [B_all, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
                Finset.mem_univ, true_and]
              exact ⟨w.1, w.2, 0, Nat.zero_lt_succ _, c, rfl⟩
            exact ⟨⟨b, hb⟩, fun h ↦ absurd h hv₀⟩
        choose wit' hwit' using hwit_mem
        refine ⟨act, wit', ?_, fun w v₀ ↦ ?_⟩
        · convert hT using 2
          ext u
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨v₀, hv₀, rfl⟩
            exact ⟨v₀, hv₀, hwit' _ v₀ hv₀⟩
          · rintro ⟨v₀, hv₀, rfl⟩
            exact ⟨v₀, hv₀, (hwit' _ v₀ hv₀).symm⟩
        · by_cases hv₀ : v₀ ∈ act w
          · simp only [hv₀, ↓reduceIte]
            exact ⟨(hspec w v₀).1.mp hv₀, ((hspec w v₀).2 hv₀).trans (hwit' w v₀ hv₀)⟩
          · simp only [hv₀, ↓reduceIte]
            intro hmem
            exact hv₀ ((hspec w v₀).1.mpr hmem)
      · rintro ⟨act, wit', hT, hspec⟩
        refine ⟨act, fun w v₀ ↦ (wit' w v₀).1, hT, fun w v₀ ↦ ?_⟩
        have hs := hspec w v₀
        by_cases hv₀ : v₀ ∈ act w
        · simp only [hv₀, ↓reduceIte] at hs
          exact ⟨⟨fun _ ↦ hs.1, fun _ ↦ hv₀⟩, fun _ ↦ hs.2⟩
        · simp only [hv₀, ↓reduceIte] at hs
          exact ⟨⟨fun h ↦ absurd h hv₀, fun h ↦ absurd h hs⟩, fun h ↦ absurd h hv₀⟩
    rw [hpre_eq]
    refine MeasurableSet.iUnion fun act ↦ MeasurableSet.iUnion fun wit' ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun w ↦
        MeasurableSet.iInter fun v₀ ↦ ?_
    split_ifs
    · exact (measurableSet_branchEvent d k km n w.1 v₀).inter (hwit_fin w.1 v₀ _)
    · exact (measurableSet_branchEvent d k km n w.1 v₀).compl

private theorem gwGen_meas_compl {m d : ℕ} (k : Fin m → ℕ) (km n : ℕ)
    (g : ℕ) (W : Finset (TreeVertex d)) :
    MeasurableSet[MeasurableSpace.comap
      { e : LongRangeEdge d k | ∀ u ∈ W, ¬ (u <+: e.1.1) }.domRestrict MeasurableSpace.pi]
      { ω | gwGen k km n g ω = W } := by
  classical
  refine measurableSet_comap_domRestrict_of_dependsOn _ (measurableSet_gwGen k km n g W) ?_
  let E_out : Set (LongRangeEdge d k) := { e | ∀ u ∈ W, ¬ (u <+: e.1.1) }
  have hex_anc : ∀ (r s : ℕ) (ω : LongRangeEdge d k → Bool) (u : TreeVertex d),
      u ∈ gwGen k km n (r + s) ω →
      ∃ w ∈ gwGen k km n r ω, w <+: u ∧ w.length + s * n ≤ u.length := by
    intro r s ω
    induction s with
    | zero =>
      intro u hu
      exact ⟨u, hu, List.prefix_rfl, by simp⟩
    | succ s ihs =>
      intro u hu
      rw [show r + (s + 1) = (r + s) + 1 by omega] at hu
      simp only [gwGen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu
      rcases hu with ⟨y, hy, v₀, hv₀, rfl⟩
      obtain ⟨hp, _, _⟩ := branchWitness_spec hv₀
      obtain ⟨w, hw, hwy, hwlen⟩ := ihs y hy
      have hy_len : y.length + n ≤ (branchWitness k km n y v₀ ω).length := by
        have := hp.length_le
        simp [vertexOfWord_length] at this
        omega
      refine ⟨w, hw, hwy.trans ((List.prefix_append y (vertexOfWord v₀)).trans hp), ?_⟩
      have : (s + 1) * n = s * n + n := Nat.succ_mul s n
      omega
  suffices hfwd : ∀ ω₁ ω₂ : LongRangeEdge d k → Bool,
      E_out.domRestrict ω₁ = E_out.domRestrict ω₂ →
      gwGen k km n g ω₁ = W → gwGen k km n g ω₂ = W by
    intro ω₁ ω₂ heq
    exact ⟨hfwd ω₁ ω₂ heq, hfwd ω₂ ω₁ heq.symm⟩
  intro ω₁ ω₂ heq h1
  have hgen_eq : ∀ r : ℕ, r ≤ g → gwGen k km n r ω₂ = gwGen k km n r ω₁ := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ihr =>
      intro hr
      have hprev := ihr (Nat.le_of_succ_le hr)
      have hstep_agree : ∀ w ∈ gwGen k km n r ω₁, ∀ v₀ : Fin n → Fin d,
          (ω₁ ∈ branchEvent k km n w v₀ ↔ ω₂ ∈ branchEvent k km n w v₀) ∧
          branchWitness k km n w v₀ ω₁ = branchWitness k km n w v₀ ω₂ := by
        intro w hw v₀
        have hx_in_Eout : ∀ (x y : TreeVertex d) (j : Fin m) (hxy : x <+: y)
            (hlen : y.length = x.length + k j),
            w <+: x → x.length < w.length + n →
            (⟨(x, y), ⟨j, hxy, hlen⟩⟩ : LongRangeEdge d k) ∈ E_out := by
          intro x y j hxy hlen hwx hx_lt u huW hux
          rw [← h1] at huW
          obtain ⟨s, hs⟩ : ∃ s, r + (s + 1) = g := ⟨g - (r + 1), by omega⟩
          rw [← hs] at huW
          obtain ⟨w', hw', hw'u, hw'len⟩ := hex_anc r (s + 1) ω₁ u huW
          have hw'x : w' <+: x := hw'u.trans hux
          have hw_eq_w' : w = w' := by
            by_contra hne
            rcases List.prefix_or_prefix_of_prefix hwx hw'x with h12 | h21
            · exact (gwGen_props k km n r ω₁).2 w hw w' hw' hne h12
            · exact (gwGen_props k km n r ω₁).2 w' hw' w hw (Ne.symm hne) h21
          subst hw_eq_w'
          have hu_le_x : u.length ≤ x.length := hux.length_le
          have hs_ge : n ≤ (s + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos s)
          omega
        have hpath_agree : ∀ z : TreeVertex d, z.length < w.length + n →
            (OpenPath k ω₁ w z ↔ OpenPath k ω₂ w z) := by
          intro z hzlt
          suffices hsuff : ∀ (ξ₁ ξ₂ : LongRangeEdge d k → Bool),
              E_out.domRestrict ξ₁ = E_out.domRestrict ξ₂ →
              OpenPath k ξ₁ w z → OpenPath k ξ₂ w z by
            exact ⟨hsuff ω₁ ω₂ heq, hsuff ω₂ ω₁ heq.symm⟩
          intro ξ₁ ξ₂ hξ hp
          induction hp with
          | refl => exact OpenPath.refl _ _ _
          | @tail x y hwx hstep ihp =>
            rcases hstep with ⟨⟨j, hxy, hlen⟩, hopen⟩
            have hxlt : x.length < w.length + n := by
              have := hxy.length_le; omega
            have he_out := hx_in_Eout x y j hxy hlen (OpenPath.isPrefix hwx) hxlt
            have heq_e : ξ₁ ⟨(x, y), ⟨j, hxy, hlen⟩⟩ = ξ₂ ⟨(x, y), ⟨j, hxy, hlen⟩⟩ :=
              congrFun hξ ⟨⟨(x, y), ⟨j, hxy, hlen⟩⟩, he_out⟩
            refine (ihp hxlt).trans (OpenPath.single ⟨⟨j, hxy, hlen⟩, ?_⟩)
            rwa [← heq_e]
        have hev_iff : ω₁ ∈ branchEvent k km n w v₀ ↔ ω₂ ∈ branchEvent k km n w v₀ := by
          change (∃ u' z j hzu hlen, w ++ vertexOfWord v₀ <+: u' ∧
            u'.length < w.length + n + km ∧ z.length < w.length + n ∧
            ω₁ ⟨(z, u'), ⟨j, hzu, hlen⟩⟩ = true ∧ OpenPath k ω₁ w z) ↔
            (∃ u' z j hzu hlen, w ++ vertexOfWord v₀ <+: u' ∧ u'.length < w.length + n + km ∧
              z.length < w.length + n ∧ ω₂ ⟨(z, u'), ⟨j, hzu, hlen⟩⟩ = true ∧ OpenPath k ω₂ w z)
          refine exists_congr fun u' ↦ exists_congr fun z ↦ exists_congr fun j ↦
            exists_congr fun hzu ↦ exists_congr fun hlen ↦ ?_
          by_cases hzlt : z.length < w.length + n
          · by_cases hwz : w <+: z
            · have he_out := hx_in_Eout z u' j hzu hlen hwz hzlt
              have heq_e : ω₁ ⟨(z, u'), ⟨j, hzu, hlen⟩⟩ = ω₂ ⟨(z, u'), ⟨j, hzu, hlen⟩⟩ :=
                congrFun heq ⟨⟨(z, u'), ⟨j, hzu, hlen⟩⟩, he_out⟩
              simp [hzlt, heq_e, hpath_agree z hzlt]
            · have hnot1 : ¬ OpenPath k ω₁ w z := fun hp ↦ hwz (OpenPath.isPrefix hp)
              have hnot2 : ¬ OpenPath k ω₂ w z := fun hp ↦ hwz (OpenPath.isPrefix hp)
              simp [hnot1, hnot2]
          · simp [hzlt]
        refine ⟨hev_iff, ?_⟩
        simp only [branchWitness]
        by_cases h1' : ω₁ ∈ branchEvent k km n w v₀
        · have h2' : ω₂ ∈ branchEvent k km n w v₀ := hev_iff.mp h1'
          simp only [h1', h2', ↓reduceDIte]
          have hpred_eq :
              (fun u' : TreeVertex d ↦ ∃ z j hzu hlen,
                w ++ vertexOfWord v₀ <+: u' ∧ u'.length < w.length + n + km ∧
                z.length < w.length + n ∧ ω₁ ⟨(z, u'), ⟨j, hzu, hlen⟩⟩ = true ∧
                OpenPath k ω₁ w z) =
              (fun u' : TreeVertex d ↦ ∃ z j hzu hlen,
                w ++ vertexOfWord v₀ <+: u' ∧ u'.length < w.length + n + km ∧
                z.length < w.length + n ∧ ω₂ ⟨(z, u'), ⟨j, hzu, hlen⟩⟩ = true ∧
                OpenPath k ω₂ w z) := by
            ext u'
            refine exists_congr fun z ↦ exists_congr fun j ↦
              exists_congr fun hzu ↦ exists_congr fun hlen ↦ ?_
            by_cases hzlt : z.length < w.length + n
            · by_cases hwz : w <+: z
              · have he_out := hx_in_Eout z u' j hzu hlen hwz hzlt
                have heq_e : ω₁ ⟨(z, u'), ⟨j, hzu, hlen⟩⟩ = ω₂ ⟨(z, u'), ⟨j, hzu, hlen⟩⟩ :=
                  congrFun heq ⟨⟨(z, u'), ⟨j, hzu, hlen⟩⟩, he_out⟩
                simp [hzlt, heq_e, hpath_agree z hzlt]
              · have hnot1 : ¬ OpenPath k ω₁ w z := fun hp ↦ hwz (OpenPath.isPrefix hp)
                have hnot2 : ¬ OpenPath k ω₂ w z := fun hp ↦ hwz (OpenPath.isPrefix hp)
                simp [hnot1, hnot2]
            · simp [hzlt]
          change Classical.choose h1' = Classical.choose h2'
          congr
        · have h2' : ω₂ ∉ branchEvent k km n w v₀ := fun h ↦ h1' (hev_iff.mpr h)
          simp only [h1', h2', ↓reduceDIte]
      simp only [gwGen, hprev]
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, v₀, hv₀, rfl⟩
        obtain ⟨hev, hwit⟩ := hstep_agree w hw v₀
        exact ⟨w, hw, v₀, hev.mpr hv₀, hwit⟩
      · rintro ⟨w, hw, v₀, hv₀, rfl⟩
        obtain ⟨hev, hwit⟩ := hstep_agree w hw v₀
        exact ⟨w, hw, v₀, hev.mp hv₀, hwit.symm⟩
  rw [hgen_eq g le_rfl]
  exact h1

private theorem integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s', f i x) = fun x ↦ f a x + ∑ i ∈ s', f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s', f i x) = fun x ↦ f a x + ∑ i ∈ s', f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s'))
      (integrable_finset_sum' μ s' f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Supercritical half of **Lemma `lemma:percu` of `arXiv:2510.03922`**:
If $\rho_Q(\mathbf{p}) > 1/d$, then $\theta(\mathbf{p}) > 0$. -/
theorem theta_pos_of_inv_d_lt_rhoQ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    (p : Fin m → unitInterval) (hkm : 0 < km)
    (hrho : (d : ℝ)⁻¹ < rhoQ k p (km := km)) :
    0 < theta d k p := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let α : ℝ := ((d : ℝ)⁻¹ + rhoQ k p (km := km)) / 2
  have hinv_lt_α : (d : ℝ)⁻¹ < α := by dsimp [α]; linarith
  have hα_lt_rho : α < rhoQ k p (km := km) := by dsimp [α]; linarith
  have hα_pos : 0 < α := lt_trans (inv_pos.mpr hd_pos) hinv_lt_α
  have hone_lt_dα : 1 < (d : ℝ) * α := by
    have := mul_lt_mul_of_pos_left hinv_lt_α hd_pos
    rwa [mul_inv_cancel₀ hd_pos.ne'] at this
  have hlim := tendsto_rayReachProb_rpow d hd k hk hk_pos hk_le p hkm
  have hev_n : ∃ n : ℕ, 0 < n ∧ 1 < (d : ℝ) ^ n * rayReachProb d hd k p n := by
    have hev := ((tendsto_order.mp hlim).1 α hα_lt_rho).and (eventually_gt_atTop 0)
    obtain ⟨n, hnα, hn0⟩ := hev.exists
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hu_ge : α ^ n ≤ rayReachProb d hd k p n := by
      have hpow := Real.rpow_le_rpow hα_pos.le hnα.le (Nat.cast_nonneg n)
      rw [← Real.rpow_mul (rayReachProb_nonneg d hd k p n), inv_mul_cancel₀ hn_pos.ne',
        Real.rpow_one, Real.rpow_natCast] at hpow
      exact hpow
    refine ⟨n, hn0, ?_⟩
    calc (1 : ℝ) < ((d : ℝ) * α) ^ n := one_lt_pow₀ hone_lt_dα (Nat.ne_of_gt hn0)
      _ = (d : ℝ) ^ n * α ^ n := mul_pow _ _ _
      _ ≤ (d : ℝ) ^ n * rayReachProb d hd k p n :=
            mul_le_mul_of_nonneg_left hu_ge (by positivity)
  obtain ⟨n, hn, hmean_gt⟩ := hev_n
  have hmean_root :
      1 < ∫ ω, (offspringCount k km n (rootVertex d) ω : ℝ) ∂(percMeasure d k p) := by
    classical
    have hsum_fn : (fun ω : LongRangeEdge d k → Bool ↦
        (offspringCount k km n (rootVertex d) ω : ℝ)) =
        fun ω ↦ ∑ v₀ : Fin n → Fin d,
          (branchEvent k km n (rootVertex d) v₀).indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      rw [offspringCount, Finset.card_filter]
      simp [Set.indicator]
    rw [hsum_fn, integral_finset_sum' _ Finset.univ _ (fun v₀ _ ↦
      (integrable_const (1 : ℝ)).indicator (measurableSet_branchEvent d k km n _ v₀))]
    calc (1 : ℝ) < (d : ℝ) ^ n * rayReachProb d hd k p n := hmean_gt
      _ = ∑ _v₀ : Fin n → Fin d, rayReachProb d hd k p n := by simp
      _ ≤ ∑ v₀ : Fin n → Fin d,
            (percMeasure d k p).real (branchEvent k km n (rootVertex d) v₀) :=
            Finset.sum_le_sum fun v₀ _ ↦
              rayReachProb_le_prob_branchEvent_root d hd k hk hk_le p hn v₀
      _ = ∑ v₀ : Fin n → Fin d,
            ∫ ω, (branchEvent k km n (rootVertex d) v₀).indicator (fun _ ↦ (1 : ℝ)) ω
              ∂(percMeasure d k p) := by
            refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
            rw [integral_indicator_const (1 : ℝ) (measurableSet_branchEvent d k km n _ v₀),
              smul_eq_mul, mul_one]
  let N_max : ℕ := d ^ n
  have hcount_le : ∀ (w : TreeVertex d) (ω : LongRangeEdge d k → Bool),
      offspringCount k km n w ω ≤ N_max := by
    intro w ω
    classical
    calc offspringCount k km n w ω
        ≤ (Finset.univ : Finset (Fin n → Fin d)).card := Finset.card_filter_le _ _
      _ = N_max := by simp [N_max]
  let pgf : ℝ → ℝ := fun s ↦
    ∫ ω, s ^ (offspringCount k km n (rootVertex d) ω) ∂(percMeasure d k p)
  have hpgf_poly : ∀ s : ℝ, pgf s =
      ∑ r ∈ Finset.range (N_max + 1),
        (percMeasure d k p).real { ω | offspringCount k km n (rootVertex d) ω = r } * s ^ r := by
    intro s
    have hpart : (fun ω : LongRangeEdge d k → Bool ↦
        s ^ (offspringCount k km n (rootVertex d) ω)) =
        fun ω ↦ ∑ r ∈ Finset.range (N_max + 1),
          { ω' | offspringCount k km n (rootVertex d) ω' = r }.indicator
            (fun _ ↦ s ^ r) ω := by
      ext ω
      rw [Finset.sum_eq_single (offspringCount k km n (rootVertex d) ω)]
      · simp
      · intro r _ hr
        simp [Set.indicator, Ne.symm hr]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hcount_le _ ω))) hmem
    rw [show pgf s = ∫ ω, s ^ (offspringCount k km n (rootVertex d) ω) ∂(percMeasure d k p)
      from rfl, hpart, integral_finset_sum']
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmeas_r : MeasurableSet { ω | offspringCount k km n (rootVertex d) ω = r } :=
        measurable_offspringCount d k km n _ (measurableSet_singleton r)
      rw [integral_indicator_const (s ^ r) hmeas_r, smul_eq_mul, mul_comm]
    · intro r _
      have hmeas_r : MeasurableSet { ω | offspringCount k km n (rootVertex d) ω = r } :=
        measurable_offspringCount d k km n _ (measurableSet_singleton r)
      exact (integrable_const (s ^ r)).indicator hmeas_r
  have hpgf_one : pgf 1 = 1 := by
    simp [pgf, probReal_univ]
  have hex_s₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ pgf s₀ ≤ s₀ := by
    let p_r : ℕ → ℝ := fun r ↦
      (percMeasure d k p).real { ω | offspringCount k km n (rootVertex d) ω = r }
    have hp_nonneg : ∀ r, 0 ≤ p_r r := fun _ ↦ ENNReal.toReal_nonneg
    have hsum1 : ∑ r ∈ Finset.range (N_max + 1), p_r r = 1 := by
      have h1 := hpgf_poly 1
      simp only [one_pow, mul_one] at h1
      rw [← h1, hpgf_one]
    have hmean_poly :
        (∫ ω, (offspringCount k km n (rootVertex d) ω : ℝ) ∂(percMeasure d k p)) =
        ∑ r ∈ Finset.range (N_max + 1), p_r r * (r : ℝ) := by
      have hpart : (fun ω : LongRangeEdge d k → Bool ↦
          (offspringCount k km n (rootVertex d) ω : ℝ)) =
          fun ω ↦ ∑ r ∈ Finset.range (N_max + 1),
            { ω' | offspringCount k km n (rootVertex d) ω' = r }.indicator
              (fun _ ↦ (r : ℝ)) ω := by
        ext ω
        rw [Finset.sum_eq_single (offspringCount k km n (rootVertex d) ω)]
        · simp
        · intro r _ hr
          simp [Set.indicator, Ne.symm hr]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hcount_le _ ω))) hmem
      rw [hpart, integral_finset_sum']
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hmeas_r : MeasurableSet { ω | offspringCount k km n (rootVertex d) ω = r } :=
          measurable_offspringCount d k km n _ (measurableSet_singleton r)
        rw [integral_indicator_const (r : ℝ) hmeas_r, smul_eq_mul, mul_comm]
      · intro r _
        have hmeas_r : MeasurableSet { ω | offspringCount k km n (rootVertex d) ω = r } :=
          measurable_offspringCount d k km n _ (measurableSet_singleton r)
        exact (integrable_const (r : ℝ)).indicator hmeas_r
    have hpow_bound : ∀ (r : ℕ) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
        (1 - ε) ^ r ≤ 1 - (r : ℝ) * ε + (r : ℝ) ^ 2 * ε ^ 2 := by
      intro r ε hε0 hε1
      induction r with
      | zero => simp
      | succ r ihr =>
        have h1m : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
        have hmul : (1 - ε) ^ (r + 1) ≤ (1 - (r : ℝ) * ε + (r : ℝ) ^ 2 * ε ^ 2) * (1 - ε) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right ihr h1m
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hε3 : (r : ℝ) ^ 2 * ε ^ 3 ≥ 0 := by positivity
        have hstep : (1 - (r : ℝ) * ε + (r : ℝ) ^ 2 * ε ^ 2) * (1 - ε) ≤
            1 - ((r + 1 : ℕ) : ℝ) * ε + ((r + 1 : ℕ) : ℝ) ^ 2 * ε ^ 2 := by
          push_cast
          nlinarith [sq_nonneg ε, mul_nonneg hr0 (sq_nonneg ε)]
        exact hmul.trans hstep
    let μ : ℝ := ∫ ω, (offspringCount k km n (rootVertex d) ω : ℝ) ∂(percMeasure d k p)
    let M₂ : ℝ := ∑ r ∈ Finset.range (N_max + 1), p_r r * (r : ℝ) ^ 2
    have hM₂_nonneg : 0 ≤ M₂ :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hp_nonneg r) (sq_nonneg _)
    let ε : ℝ := min (1 / 2) ((μ - 1) / (2 * (M₂ + 1)))
    have hε_pos : 0 < ε := by
      refine lt_min (by norm_num) (div_pos (by linarith [hmean_root]) (by linarith))
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_one : ε ≤ 1 := hε_le_half.trans (by norm_num)
    have hε_small : M₂ * ε < μ - 1 := by
      have hε_le2 : ε ≤ (μ - 1) / (2 * (M₂ + 1)) := min_le_right _ _
      have hden_pos : 0 < 2 * (M₂ + 1) := by linarith
      have hmul := (le_div_iff₀ hden_pos).mp hε_le2
      nlinarith [hmean_root]
    refine ⟨1 - ε, by linarith, by linarith, ?_⟩
    rw [hpgf_poly (1 - ε)]
    calc ∑ r ∈ Finset.range (N_max + 1), p_r r * (1 - ε) ^ r
        ≤ ∑ r ∈ Finset.range (N_max + 1), p_r r * (1 - (r : ℝ) * ε + (r : ℝ) ^ 2 * ε ^ 2) :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (hpow_bound r ε hε_pos.le hε_le_one) (hp_nonneg r)
      _ = (∑ r ∈ Finset.range (N_max + 1), p_r r) -
            ε * (∑ r ∈ Finset.range (N_max + 1), p_r r * (r : ℝ)) +
            ε ^ 2 * (∑ r ∈ Finset.range (N_max + 1), p_r r * (r : ℝ) ^ 2) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
      _ = 1 - ε * μ + ε ^ 2 * M₂ := by rw [hsum1, ← hmean_poly]
      _ ≤ 1 - ε := by nlinarith [sq_nonneg ε]
  obtain ⟨s₀, hs₀_pos, hs₀_lt, hpgf_le⟩ := hex_s₀
  have hbranch_law : ∀ w : TreeVertex d,
      ∫ ω, s₀ ^ (offspringCount k km n w ω) ∂(percMeasure d k p) = pgf s₀ := by
    intro w
    let pull : (LongRangeEdge d k → Bool) → (LongRangeEdge d k → Bool) :=
      fun ω e ↦ ω (shiftSubtreeEdge k w e).1
    have hmeas_pull : Measurable pull :=
      Measurable.of_eval fun e ↦ @measurable_pi_apply (LongRangeEdge d k) (fun _ ↦ Bool) _ _
    have hmap := map_shiftSubtree_percMeasure k hk p w
    have hcomp : (fun ω : LongRangeEdge d k → Bool ↦
        s₀ ^ (offspringCount k km n (rootVertex d) (pull ω))) =
        fun ω ↦ s₀ ^ (offspringCount k km n w ω) := by
      ext ω
      congr 1
      classical
      simp only [offspringCount]
      congr 1
      ext v₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (∃ u z j hzu hlen, rootVertex d ++ vertexOfWord v₀ <+: u ∧
        u.length < (rootVertex d).length + n + km ∧ z.length < (rootVertex d).length + n ∧
        pull ω ⟨(z, u), ⟨j, hzu, hlen⟩⟩ = true ∧ OpenPath k (pull ω) (rootVertex d) z) ↔
        (∃ u z j hzu hlen, w ++ vertexOfWord v₀ <+: u ∧ u.length < w.length + n + km ∧
          z.length < w.length + n ∧ ω ⟨(z, u), ⟨j, hzu, hlen⟩⟩ = true ∧ OpenPath k ω w z)
      simp only [rootVertex_def, List.nil_append, List.append_nil, List.length_nil, zero_add,
        pull, openPath_shiftSubtree_iff]
      constructor
      · rintro ⟨u, z, j, hzu, hlen, hpref, hult, hzlt, hopen, hpath⟩
        refine ⟨w ++ u, w ++ z, j, List.prefix_append_right_inj w |>.mpr hzu,
          by simp [hlen, Nat.add_assoc], List.prefix_append_right_inj w |>.mpr hpref,
          by simp [hult, Nat.add_assoc], by simp [hzlt], ?_, hpath⟩
        have heq : (⟨(w ++ z, w ++ u),
            ⟨j, List.prefix_append_right_inj w |>.mpr hzu,
              by simp [hlen, Nat.add_assoc]⟩⟩ : LongRangeEdge d k) =
            (shiftSubtreeEdge k w ⟨(z, u), ⟨j, hzu, hlen⟩⟩).1 := by
          apply Subtype.ext; rfl
        rwa [heq]
      · rintro ⟨u, z, j, hzu, hlen, hpref, hult, hzlt, hopen, hpath⟩
        have hwz : w <+: z := OpenPath.isPrefix hpath
        have hwu : w <+: u := hwz.trans hzu
        rcases hwz with ⟨z', rfl⟩
        rcases hwu with ⟨u', rfl⟩
        have hz'u' : z' <+: u' := (List.prefix_append_right_inj w).mp hzu
        have hlen' : u'.length = z'.length + k j := by
          simp only [List.length_append] at hlen; omega
        refine ⟨u', z', j, hz'u', hlen', (List.prefix_append_right_inj w).mp hpref,
          by simp only [List.length_append] at hult; omega,
          by simp only [List.length_append] at hzlt; omega, ?_, hpath⟩
        have heq : (shiftSubtreeEdge k w ⟨(z', u'), ⟨j, hz'u', hlen'⟩⟩).1 =
            ⟨(w ++ z', w ++ u'), ⟨j, hzu, hlen⟩⟩ := by
          apply Subtype.ext; rfl
        rwa [heq]
    calc ∫ ω, s₀ ^ (offspringCount k km n w ω) ∂(percMeasure d k p)
        = ∫ ω, s₀ ^ (offspringCount k km n (rootVertex d) (pull ω)) ∂(percMeasure d k p) :=
            congrArg (fun f ↦ ∫ ω, f ω ∂(percMeasure d k p)) hcomp.symm
      _ = ∫ ω, s₀ ^ (offspringCount k km n (rootVertex d) ω) ∂((percMeasure d k p).map pull) :=
            (integral_map hmeas_pull.aemeasurable
              (Measurable.const_pow
                (measurable_offspringCount d k km n _) s₀).aestronglyMeasurable).symm
      _ = pgf s₀ := by rw [hmap]
  have hoff_meas_subtree : ∀ w : TreeVertex d,
      Measurable[MeasurableSpace.comap
        { e : LongRangeEdge d k | w <+: e.1.1 }.domRestrict MeasurableSpace.pi]
        (fun ω ↦ s₀ ^ (offspringCount k km n w ω)) := by
    intro w
    refine Measurable.const_pow ?_ s₀
    intro s _
    refine measurableSet_comap_domRestrict_of_dependsOn _
      (measurable_offspringCount d k km n w MeasurableSet.of_discrete) ?_
    intro ω₁ ω₂ heq
    suffices h_eq : offspringCount k km n w ω₁ = offspringCount k km n w ω₂ by
      simp only [Set.mem_preimage, h_eq]
    classical
    simp only [offspringCount]
    congr 1
    ext v₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (∃ u z j hzu hlen, w ++ vertexOfWord v₀ <+: u ∧ u.length < w.length + n + km ∧
      z.length < w.length + n ∧ ω₁ ⟨(z, u), ⟨j, hzu, hlen⟩⟩ = true ∧ OpenPath k ω₁ w z) ↔
      (∃ u z j hzu hlen, w ++ vertexOfWord v₀ <+: u ∧ u.length < w.length + n + km ∧
        z.length < w.length + n ∧ ω₂ ⟨(z, u), ⟨j, hzu, hlen⟩⟩ = true ∧ OpenPath k ω₂ w z)
    refine exists_congr fun u ↦ exists_congr fun z ↦ ?_
    by_cases hwz : w <+: z
    · have hp_iff : OpenPath k ω₁ w z ↔ OpenPath k ω₂ w z := by
        suffices hsuff : ∀ (ξ₁ ξ₂ : LongRangeEdge d k → Bool),
            { e : LongRangeEdge d k | w <+: e.1.1 }.domRestrict ξ₁ =
              { e : LongRangeEdge d k | w <+: e.1.1 }.domRestrict ξ₂ →
            OpenPath k ξ₁ w z → OpenPath k ξ₂ w z by
          exact ⟨hsuff ω₁ ω₂ heq, hsuff ω₂ ω₁ heq.symm⟩
        intro ξ₁ ξ₂ hξ hp
        induction hp with
        | refl => exact OpenPath.refl _ _ _
        | @tail x y hwx hstep ihp =>
          rcases hstep with ⟨⟨j', hxy, hlen'⟩, hopen⟩
          have he_sub : (⟨(x, y), ⟨j', hxy, hlen'⟩⟩ : LongRangeEdge d k) ∈
              { e : LongRangeEdge d k | w <+: e.1.1 } := OpenPath.isPrefix hwx
          have heq_e' : ξ₁ ⟨(x, y), ⟨j', hxy, hlen'⟩⟩ = ξ₂ ⟨(x, y), ⟨j', hxy, hlen'⟩⟩ :=
            congrFun hξ ⟨⟨(x, y), ⟨j', hxy, hlen'⟩⟩, he_sub⟩
          refine (ihp (OpenPath.isPrefix hwx)).trans (OpenPath.single ⟨⟨j', hxy, hlen'⟩, ?_⟩)
          rwa [← heq_e']
      refine exists_congr fun j ↦ exists_congr fun hzu ↦ exists_congr fun hlen ↦ ?_
      have heq_e : ω₁ ⟨(z, u), ⟨j, hzu, hlen⟩⟩ = ω₂ ⟨(z, u), ⟨j, hzu, hlen⟩⟩ :=
        congrFun heq ⟨⟨(z, u), ⟨j, hzu, hlen⟩⟩, hwz⟩
      simp [heq_e, hp_iff]
    · have hnot1 : ¬ OpenPath k ω₁ w z := fun hp ↦ hwz (OpenPath.isPrefix hp)
      have hnot2 : ¬ OpenPath k ω₂ w z := fun hp ↦ hwz (OpenPath.isPrefix hp)
      simp [hnot1, hnot2]
  have hint_prod : ∀ (W : Finset (TreeVertex d)), PrefixAnti W →
      ∀ (A : Set (LongRangeEdge d k → Bool)),
        MeasurableSet[MeasurableSpace.comap
          { e : LongRangeEdge d k | ∀ u ∈ W, ¬ (u <+: e.1.1) }.domRestrict MeasurableSpace.pi] A →
        ∫ ω in A, ∏ w ∈ W, s₀ ^ (offspringCount k km n w ω) ∂(percMeasure d k p) =
          (percMeasure d k p).real A * (pgf s₀) ^ W.card := by
    intro W
    induction W using Finset.induction_on with
    | empty =>
      intro _ A _
      simp [Measure.real]
    | @insert w₀ W' hw₀ ih =>
      intro hanti A hA
      have hanti' : PrefixAnti W' := fun w₁ hw₁ w₂ hw₂ hne ↦
        hanti w₁ (Finset.mem_insert_of_mem hw₁) w₂ (Finset.mem_insert_of_mem hw₂) hne
      let S₀ : Set (LongRangeEdge d k) := { e | w₀ <+: e.1.1 }
      let S₀c : Set (LongRangeEdge d k) := S₀ᶜ
      have hdisj : Disjoint S₀ S₀c := disjoint_compl_right
      have hind := ProbabilityTheory.indep_comap_domRestrict_bernoulliProdMeasure
        (edgeProbVec d k p) hdisj
      rw [← percMeasure_def] at hind
      have hA_compl :
          MeasurableSet[MeasurableSpace.comap S₀c.domRestrict MeasurableSpace.pi] A := by
        rcases hA with ⟨B, hB, rfl⟩
        let proj : (S₀c → Bool) →
            ({ e : LongRangeEdge d k | ∀ u ∈ insert w₀ W', ¬ (u <+: e.1.1) } → Bool) :=
          fun η ⟨e, he⟩ ↦ η ⟨e, fun h ↦ he w₀ (Finset.mem_insert_self w₀ W') h⟩
        have hproj_meas : Measurable proj :=
          Measurable.of_eval fun e ↦ @measurable_pi_apply S₀c (fun _ ↦ Bool) _ _
        exact ⟨proj ⁻¹' B, hproj_meas hB, rfl⟩
      have hW'_compl : Measurable[MeasurableSpace.comap S₀c.domRestrict MeasurableSpace.pi]
          (fun ω : LongRangeEdge d k → Bool ↦ ∏ w ∈ W', s₀ ^ (offspringCount k km n w ω)) := by
        refine Finset.measurable_prod W' fun w hw ↦ ?_
        have hSw := hoff_meas_subtree w
        intro s hs
        rcases hSw hs with ⟨C, hC, hpreC⟩
        let proj : (S₀c → Bool) → ({ e : LongRangeEdge d k | w <+: e.1.1 } → Bool) :=
          fun η ⟨e, he⟩ ↦ η ⟨e, by
            intro hw₀e
            have hwne : w₀ ≠ w := fun h ↦ hw₀ (h ▸ hw)
            rcases List.prefix_or_prefix_of_prefix hw₀e he with h12 | h21
            · exact hanti w₀ (Finset.mem_insert_self _ _) w (Finset.mem_insert_of_mem hw) hwne h12
            · exact hanti w (Finset.mem_insert_of_mem hw) w₀ (Finset.mem_insert_self _ _)
                hwne.symm h21⟩
        have hproj_meas : Measurable proj :=
          Measurable.of_eval fun e ↦ @measurable_pi_apply S₀c (fun _ ↦ Bool) _ _
        refine ⟨proj ⁻¹' C, hproj_meas hC, ?_⟩
        ext ω
        exact Set.ext_iff.mp hpreC ω
      have hA_top : MeasurableSet A := by
        rcases hA with ⟨B, hB, rfl⟩
        have hmeas_dom : Measurable
            ({ e : LongRangeEdge d k | ∀ u ∈ insert w₀ W', ¬ (u <+: e.1.1) }.domRestrict :
              (LongRangeEdge d k → Bool) → _) :=
          Measurable.of_eval fun e ↦ @measurable_pi_apply (LongRangeEdge d k) (fun _ ↦ Bool) _ e.1
        exact hmeas_dom hB
      have hX_meas : AEStronglyMeasurable
          (fun ω : LongRangeEdge d k → Bool ↦ s₀ ^ (offspringCount k km n w₀ ω))
          (percMeasure d k p) :=
        ((Measurable.const_pow (measurable_offspringCount d k km n w₀) s₀)).aestronglyMeasurable
      have hY_meas : AEStronglyMeasurable
          (A.indicator fun ω : LongRangeEdge d k → Bool ↦
            ∏ w ∈ W', s₀ ^ (offspringCount k km n w ω))
          (percMeasure d k p) :=
        (Finset.measurable_prod W' fun w _ ↦
          Measurable.const_pow (measurable_offspringCount d k km n w) s₀).indicator hA_top
          |>.aestronglyMeasurable
      have hind_fn : IndepFun
          (fun ω : LongRangeEdge d k → Bool ↦ s₀ ^ (offspringCount k km n w₀ ω))
          (A.indicator fun ω : LongRangeEdge d k → Bool ↦
            ∏ w ∈ W', s₀ ^ (offspringCount k km n w ω))
          (percMeasure d k p) := by
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro t1 t2 ht1 ht2
        simpa using hind _ _ (hoff_meas_subtree w₀ ht1) ((hW'_compl.indicator hA_compl) ht2)
      have hrewrite :
          ∫ ω in A, ∏ w ∈ insert w₀ W', s₀ ^ (offspringCount k km n w ω) ∂(percMeasure d k p) =
          ∫ ω, (s₀ ^ (offspringCount k km n w₀ ω)) *
            (A.indicator fun ω' ↦ ∏ w ∈ W', s₀ ^ (offspringCount k km n w ω')) ω
            ∂(percMeasure d k p) := by
        rw [← integral_indicator hA_top]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        by_cases hω : ω ∈ A
        · simp [hω, Finset.prod_insert hw₀]
        · simp [hω]
      rw [hrewrite, IndepFun.integral_fun_mul_eq_mul_integral hind_fn hX_meas hY_meas,
        hbranch_law w₀, integral_indicator hA_top, ih hanti' A
          (by
            rcases hA with ⟨B, hB, rfl⟩
            let proj : ({ e : LongRangeEdge d k | ∀ u ∈ W', ¬ (u <+: e.1.1) } → Bool) →
                ({ e : LongRangeEdge d k | ∀ u ∈ insert w₀ W', ¬ (u <+: e.1.1) } → Bool) :=
              fun η ⟨e, he⟩ ↦ η ⟨e, fun u hu ↦ he u (Finset.mem_insert_of_mem hu)⟩
            exact ⟨proj ⁻¹' B, (Measurable.of_eval fun e ↦
              @measurable_pi_apply _ (fun _ ↦ Bool) _ _) hB, rfl⟩),
        Finset.card_insert_of_notMem hw₀, pow_succ']
      ring
  have hgen_pgf : ∀ g : ℕ,
      ∫ ω, s₀ ^ (gwGen k km n g ω).card ∂(percMeasure d k p) ≤ s₀ := by
    intro g
    induction g with
    | zero =>
      have hcard : ∀ ω : LongRangeEdge d k → Bool, (gwGen k km n 0 ω).card = 1 :=
        fun _ ↦ by simp [gwGen]
      simp [hcard]
    | succ g ihg =>
      have hlen_bound : ∀ (ω : LongRangeEdge d k → Bool) (u : TreeVertex d),
          u ∈ gwGen k km n g ω → u.length ≤ g * (n + km) := by
        clear ihg
        induction g with
        | zero =>
          intro ω u hu
          simp only [gwGen, Finset.mem_singleton] at hu; subst hu; simp
        | succ r ihr =>
          intro ω u hu
          simp only [gwGen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hu
          rcases hu with ⟨w, hw, v₀, hv₀, rfl⟩
          obtain ⟨_, hult, _⟩ := branchWitness_spec hv₀
          have hwlen := ihr ω w hw
          have : (r + 1) * (n + km) = r * (n + km) + (n + km) := Nat.succ_mul r (n + km)
          omega
      let V_bound : Finset (TreeVertex d) :=
        (Finset.range (g * (n + km) + 1)).biUnion fun r ↦
          (Finset.univ : Finset (Fin r → Fin d)).image vertexOfWord
      have hmem_pow : ∀ ω : LongRangeEdge d k → Bool, gwGen k km n g ω ∈ V_bound.powerset := by
        intro ω
        rw [Finset.mem_powerset]
        intro w hw
        obtain ⟨c, hc⟩ := exists_word_of_length w
        simp only [V_bound, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨w.length, Nat.lt_succ_of_le (hlen_bound ω w hw), c, hc⟩
      have hpart1 : (fun ω : LongRangeEdge d k → Bool ↦
          s₀ ^ (gwGen k km n (g + 1) ω).card) =
          fun ω ↦ ∑ W ∈ V_bound.powerset,
            { ω' | gwGen k km n g ω' = W }.indicator
              (fun ω' ↦ ∏ w ∈ W, s₀ ^ (offspringCount k km n w ω')) ω := by
        ext ω
        rw [Finset.sum_eq_single (gwGen k km n g ω)]
        · simp [gwGen_card_succ k km n g ω, Finset.prod_pow_eq_pow_sum]
        · intro W _ hW
          simp [Set.indicator, Ne.symm hW]
        · intro hmem
          exact absurd (hmem_pow ω) hmem
      have hpart0 : (fun ω : LongRangeEdge d k → Bool ↦
          s₀ ^ (gwGen k km n g ω).card) =
          fun ω ↦ ∑ W ∈ V_bound.powerset,
            { ω' | gwGen k km n g ω' = W }.indicator (fun _ ↦ s₀ ^ W.card) ω := by
        ext ω
        rw [Finset.sum_eq_single (gwGen k km n g ω)]
        · simp
        · intro W _ hW
          simp [Set.indicator, Ne.symm hW]
        · intro hmem
          exact absurd (hmem_pow ω) hmem
      have hprod_le1 : ∀ (s : Finset (TreeVertex d)) (ω : LongRangeEdge d k → Bool),
          ∏ w ∈ s, s₀ ^ (offspringCount k km n w ω) ≤ 1 := by
        intro s ω
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.prod_insert ha]
          have h1 : 0 ≤ s₀ ^ (offspringCount k km n a ω) := pow_nonneg hs₀_pos.le _
          have h2 : s₀ ^ (offspringCount k km n a ω) ≤ 1 := pow_le_one₀ hs₀_pos.le hs₀_lt.le
          have h3 : 0 ≤ ∏ w ∈ s', s₀ ^ (offspringCount k km n w ω) :=
            Finset.prod_nonneg fun w _ ↦ pow_nonneg hs₀_pos.le _
          nlinarith
      rw [hpart1, integral_finset_sum' _ _ _ (fun W _ ↦
        Integrable.of_bound
          ((Finset.measurable_prod W fun w _ ↦
            Measurable.const_pow (measurable_offspringCount d k km n w) s₀).indicator
            (measurableSet_gwGen k km n g W)).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by
            by_cases hω : gwGen k km n g ω = W
            · simp only [hω, Set.mem_ofPred_eq, indicator_of_mem,
                Real.norm_of_nonneg (Finset.prod_nonneg fun w _ ↦ pow_nonneg hs₀_pos.le _)]
              exact hprod_le1 W ω
            · simp [hω]))]
      calc ∑ W ∈ V_bound.powerset,
            ∫ ω, { ω' | gwGen k km n g ω' = W }.indicator
              (fun ω' ↦ ∏ w ∈ W, s₀ ^ (offspringCount k km n w ω')) ω ∂(percMeasure d k p)
          = ∑ W ∈ V_bound.powerset,
              ∫ ω in { ω' | gwGen k km n g ω' = W },
                ∏ w ∈ W, s₀ ^ (offspringCount k km n w ω) ∂(percMeasure d k p) := by
              refine Finset.sum_congr rfl fun W _ ↦
                integral_indicator (measurableSet_gwGen k km n g W)
        _ ≤ ∑ W ∈ V_bound.powerset,
              (percMeasure d k p).real { ω' | gwGen k km n g ω' = W } * s₀ ^ W.card := by
              refine Finset.sum_le_sum fun W _ ↦ ?_
              by_cases hne : ∃ ω, gwGen k km n g ω = W
              · obtain ⟨ω₀, rfl⟩ := hne
                rw [hint_prod _ (gwGen_props k km n g ω₀).2 _
                  (gwGen_meas_compl k km n g _)]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (integral_nonneg fun _ ↦ pow_nonneg hs₀_pos.le _) hpgf_le _)
                  ENNReal.toReal_nonneg
              · push Not at hne
                have hemp : { ω' : LongRangeEdge d k → Bool | gwGen k km n g ω' = W } = ∅ := by
                  ext ω; simp [hne ω]
                simp [hemp]
        _ = ∫ ω, s₀ ^ (gwGen k km n g ω).card ∂(percMeasure d k p) := by
              rw [hpart0, integral_finset_sum' _ _ _ (fun W _ ↦
                (integrable_const _).indicator (measurableSet_gwGen k km n g W))]
              refine Finset.sum_congr rfl fun W _ ↦ ?_
              rw [integral_indicator_const _ (measurableSet_gwGen k km n g W),
                smul_eq_mul, mul_comm]
        _ ≤ s₀ := ihg
  have hsurv_g : ∀ g : ℕ,
      1 - s₀ ≤ (percMeasure d k p).real { ω | (gwGen k km n g ω).Nonempty } := by
    intro g
    have hlen_bound : ∀ (ω : LongRangeEdge d k → Bool) (u : TreeVertex d),
        u ∈ gwGen k km n g ω → u.length ≤ g * (n + km) := by
      induction g with
      | zero =>
        intro ω u hu
        simp only [gwGen, Finset.mem_singleton] at hu; subst hu; simp
      | succ r ihr =>
        intro ω u hu
        simp only [gwGen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hu
        rcases hu with ⟨w, hw, v₀, hv₀, rfl⟩
        obtain ⟨_, hult, _⟩ := branchWitness_spec hv₀
        have hwlen := ihr ω w hw
        have : (r + 1) * (n + km) = r * (n + km) + (n + km) := Nat.succ_mul r (n + km)
        omega
    let V_bound : Finset (TreeVertex d) :=
      (Finset.range (g * (n + km) + 1)).biUnion fun r ↦
        (Finset.univ : Finset (Fin r → Fin d)).image vertexOfWord
    have hmem_pow : ∀ ω : LongRangeEdge d k → Bool, gwGen k km n g ω ∈ V_bound.powerset := by
      intro ω
      rw [Finset.mem_powerset]
      intro w hw
      obtain ⟨c, hc⟩ := exists_word_of_length w
      simp only [V_bound, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨w.length, Nat.lt_succ_of_le (hlen_bound ω w hw), c, hc⟩
    have hpart0 : (fun ω : LongRangeEdge d k → Bool ↦
        s₀ ^ (gwGen k km n g ω).card) =
        fun ω ↦ ∑ W ∈ V_bound.powerset,
          { ω' | gwGen k km n g ω' = W }.indicator (fun _ ↦ s₀ ^ W.card) ω := by
      ext ω
      rw [Finset.sum_eq_single (gwGen k km n g ω)]
      · simp
      · intro W _ hW
        simp [Set.indicator, Ne.symm hW]
      · intro hmem
        exact absurd (hmem_pow ω) hmem
    have hint_card : Integrable
        (fun ω : LongRangeEdge d k → Bool ↦ s₀ ^ (gwGen k km n g ω).card)
        (percMeasure d k p) := by
      rw [hpart0]
      exact integrable_finset_sum' _ _ _ fun W _ ↦
        (integrable_const _).indicator (measurableSet_gwGen k km n g W)
    have hemp_le : (percMeasure d k p).real { ω | gwGen k km n g ω = ∅ } ≤ s₀ := by
      have hmeas_emp : MeasurableSet { ω : LongRangeEdge d k → Bool | gwGen k km n g ω = ∅ } :=
        measurableSet_gwGen k km n g ∅
      calc (percMeasure d k p).real { ω | gwGen k km n g ω = ∅ }
          = ∫ ω, { ω' | gwGen k km n g ω' = ∅ }.indicator (fun _ ↦ (1 : ℝ)) ω
              ∂(percMeasure d k p) := by
              rw [integral_indicator_const (1 : ℝ) hmeas_emp, smul_eq_mul, mul_one]
        _ ≤ ∫ ω, s₀ ^ (gwGen k km n g ω).card ∂(percMeasure d k p) := by
              refine integral_mono ((integrable_const (1 : ℝ)).indicator hmeas_emp)
                hint_card (fun ω ↦ ?_)
              by_cases hω : gwGen k km n g ω = ∅
              · simp [hω]
              · simp only [hω, Set.mem_ofPred_eq, not_false_eq_true, indicator_of_notMem]
                exact pow_nonneg hs₀_pos.le _
        _ ≤ s₀ := hgen_pgf g
    have hcompl : { ω : LongRangeEdge d k → Bool | (gwGen k km n g ω).Nonempty } =
        { ω | gwGen k km n g ω = ∅ }ᶜ := by
      ext ω
      simp [Finset.nonempty_iff_ne_empty]
    have hsum1_g : (percMeasure d k p).real { ω | (gwGen k km n g ω).Nonempty } +
        (percMeasure d k p).real { ω | gwGen k km n g ω = ∅ } = 1 := by
      rw [hcompl, ← measureReal_union disjoint_compl_left (measurableSet_gwGen k km n g ∅)
        (measure_ne_top _ _) (measure_ne_top _ _), compl_union_self, probReal_univ]
    linarith
  let E : ℕ → Set (LongRangeEdge d k → Bool) := fun g ↦ { ω | (gwGen k km n g ω).Nonempty }
  have hE_meas : ∀ g, MeasurableSet (E g) := by
    intro g
    have hcompl : E g = { ω | gwGen k km n g ω = ∅ }ᶜ := by
      ext ω; simp [E, Finset.nonempty_iff_ne_empty]
    rw [hcompl]
    exact (measurableSet_gwGen k km n g ∅).compl
  have hE_anti : Antitone E := by
    intro g₁ g₂ hg
    induction hg with
    | refl => exact le_rfl
    | @step r _ ihr =>
      intro ω hω
      simp only [E, Set.mem_ofPred_eq, gwGen, Finset.biUnion_nonempty] at hω
      rcases hω with ⟨w, hw, _⟩
      exact ihr ⟨w, hw⟩
  have hE_inter : (⋂ g : ℕ, E g) ⊆ percolatesEvent d k := by
    intro ω hω
    change (openCluster k ω (rootVertex d)).Infinite
    intro hfin
    let S : Finset (TreeVertex d) := hfin.toFinset
    let M : ℕ := S.sup List.length
    have hM_le : M + 1 ≤ (M + 1) * n := Nat.le_mul_of_pos_right (M + 1) hn
    obtain ⟨w, hw⟩ := Set.mem_iInter.mp hω (M + 1)
    obtain ⟨hpath, hwlen⟩ := (gwGen_props k km n (M + 1) ω).1 w hw
    have hwS : w ∈ S := hfin.mem_toFinset.mpr (mem_openCluster.mpr hpath)
    have hwM : w.length ≤ M := Finset.le_sup hwS
    omega
  have hlim_E : Tendsto (fun g : ℕ ↦ (percMeasure d k p).real (E g)) atTop
      (𝓝 ((percMeasure d k p).real (⋂ g : ℕ, E g))) :=
    (ENNReal.tendsto_toReal (measure_ne_top (percMeasure d k p) _)).comp
      (tendsto_measure_iInter_atTop (fun g ↦ (hE_meas g).nullMeasurableSet)
        hE_anti ⟨0, measure_ne_top _ _⟩)
  have hinter_ge : 1 - s₀ ≤ (percMeasure d k p).real (⋂ g : ℕ, E g) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_E (Eventually.of_forall hsurv_g)
  have htheta_ge : 1 - s₀ ≤ theta d k p := by
    rw [theta_def]
    exact hinter_ge.trans (measureReal_mono hE_inter (measure_ne_top _ _))
  linarith

end CriticalSurfaceTheorems

end Papers.arxiv_2510_03922

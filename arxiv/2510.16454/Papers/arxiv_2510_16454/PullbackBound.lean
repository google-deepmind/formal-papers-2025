module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Kucherov, Yakov Nekrich, "Online
   computation of normalized substring complexity", arXiv:2510.16454,
   https://arxiv.org/abs/2510.16454. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2510_16454.OnlineUpdate

import CslibFrontier.Foundations.Data.List.CommonPrefix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2510_16454.LeafTreeEntropy
import Papers.arxiv_2510_16454.TwoTreePareto

/-!
# The $O(n \log n)$ Bound on Pullback $\alpha_i$ Values (Theorem 2)

This module proves Theorem 2 (`th2`, Section 4) of Kucherov and Nekrich (`arXiv:2510.16454`):
$$\sum \{ \alpha_i \mid 2 \le i \le n,\; \alpha_i \le \alpha_{i-1} \} = O(n \log n),$$
with the explicit unconditional upper bound $5 n \log_2 n + 4 n$ (and the natural-number bound
$5 n \lfloor \log_2 n \rfloor + 9 n$).

Rather than relying on the intermediate claim at `main.tex:256`, this formalization uses the
self-contained two-tree heavy-light Pareto bound (`TwoTreePareto.heavyLight_twoTree_pareto_bound`)
applied to the compacted reversed-prefix trie $T_L$ and compacted suffix trie $T_R$ constructed
via `CslibFrontier.Foundations.Data.List.CommonPrefix.lcpLen`.

## Main results

* `Papers.«arxiv-2510.16454».theorem2_sum_pullback_alpha_real`:
  explicit $5 n \log_2 n + 4 n$ bound for all non-empty words $w$.
* `Papers.«arxiv-2510.16454».theorem2_sum_pullback_alpha`:
  explicit natural-number bound $5 n \lfloor \log_2 n \rfloor + 9 n$ for all words $w$.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454 (2025).
-/

namespace Papers.arxiv_2510_16454

public section

variable {α ι β : Type*}

/-! ### Prefix-Trie Construction and Pullback-to-Pareto Reduction -/

private noncomputable def buildPrefixTreeAux [DecidableEq ι] [DecidableEq β]
    (f : ι → List β) (hf : Function.Injective f) (maxLen : ℕ) :
    ∀ (fuel d : ℕ) (S : Finset ι), S.Nonempty →
      (∀ a ∈ S, (f a).length ≤ maxLen) →
      (∀ a ∈ S, ∀ b ∈ S, (f a).take d = (f b).take d) →
      maxLen + 1 - d ≤ fuel →
      LeafTree ι
  | 0, d, S, hS, hlen, hagree, hfuel =>
      -- unreachable unless d ≥ maxLen + 1, in which case S is a singleton!
      .leaf (Classical.choose hS)
  | fuel + 1, d, S, hS, hlen, hagree, hfuel =>
      if hcard : S.card = 1 then
        .leaf (Classical.choose hS)
      else
        let keys := S.image (fun a => (f a)[d]?)
        if hkeys : keys.card ≤ 1 then
          buildPrefixTreeAux f hf maxLen fuel (d + 1) S hS hlen
            (fun a ha b hb => by
              have htake := hagree a ha b hb
              have hsame : (f a)[d]? = (f b)[d]? :=
                Finset.card_le_one.mp hkeys _ (Finset.mem_image_of_mem _ ha)
                  _ (Finset.mem_image_of_mem _ hb)
              rw [List.take_add_one, List.take_add_one, htake, hsame])
            (by omega)
        else
          let groups : List (Finset ι) :=
            keys.toList.map (fun k => S.filter (fun a => (f a)[d]? = k))
          let children : List (LeafTree ι) :=
            groups.attach.map (fun ⟨G, hG⟩ =>
              have hGne : G.Nonempty := by
                rcases List.mem_map.mp hG with ⟨k, hk, rfl⟩
                rcases Finset.mem_image.mp (Finset.mem_toList.mp hk) with ⟨a, ha, rfl⟩
                exact ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
              have hGsub : G ⊆ S := by
                rcases List.mem_map.mp hG with ⟨k, _, rfl⟩
                exact Finset.filter_subset _ _
              buildPrefixTreeAux f hf maxLen fuel (d + 1) G hGne
                (fun a ha => hlen a (hGsub ha))
                (fun a ha b hb => by
                  rcases List.mem_map.mp hG with ⟨k, _, rfl⟩
                  have ha' := Finset.mem_filter.mp ha
                  have hb' := Finset.mem_filter.mp hb
                  rw [List.take_add_one, List.take_add_one, hagree a ha'.1 b hb'.1, ha'.2, hb'.2])
                (by omega))
          .node d children

private lemma buildPrefixTreeAux_spec [DecidableEq ι] [DecidableEq β]
    (f : ι → List β) (hf : Function.Injective f) (maxLen : ℕ) :
    ∀ (fuel d : ℕ) (S : Finset ι) (hS : S.Nonempty)
      (hlen : ∀ a ∈ S, (f a).length ≤ maxLen)
      (hagree : ∀ a ∈ S, ∀ b ∈ S, (f a).take d = (f b).take d)
      (hfuel : maxLen + 1 - d ≤ fuel),
      let t := buildPrefixTreeAux f hf maxLen fuel d S hS hlen hagree hfuel
      t.Valid ∧ t.leaves = S ∧
      (∀ dn csn, t = .node dn csn → d ≤ dn) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ dep, t.SplitsAt a b dep ↔ List.lcpLen (f a) (f b) = dep) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d S hS hlen hagree hfuel
    have hd_ge : maxLen + 1 ≤ d := by omega
    have hcard1 : S.card = 1 := by
      refine Finset.card_eq_one.mpr ⟨Classical.choose hS, ?_⟩
      ext b
      simp only [Finset.mem_singleton]
      constructor
      · intro hb
        have ha := Classical.choose_spec hS
        have htake := hagree b hb _ ha
        rw [List.take_of_length_le (by have := hlen b hb; omega),
          List.take_of_length_le (by have := hlen _ ha; omega)] at htake
        exact hf htake
      · rintro rfl; exact Classical.choose_spec hS
    have hS_eq : S = {Classical.choose hS} := by
      ext b
      simp only [Finset.mem_singleton]
      exact ⟨fun hb => Finset.card_le_one.mp (by omega) b hb _ (Classical.choose_spec hS),
        fun h => h ▸ Classical.choose_spec hS⟩
    refine ⟨by simp only [buildPrefixTreeAux]; exact LeafTree.valid_leaf _,
      by simp only [buildPrefixTreeAux]; rw [LeafTree.leaves_leaf]; exact hS_eq.symm,
      fun _ _ h => by simp [buildPrefixTreeAux] at h, ?_⟩
    intro a ha b hb hab
    rw [hS_eq] at ha hb
    simp only [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | succ fuel ih =>
    intro d S hS hlen hagree hfuel
    unfold buildPrefixTreeAux
    split_ifs with hcard
    · have hS_eq : S = {Classical.choose hS} := by
        ext b
        simp only [Finset.mem_singleton]
        exact ⟨fun hb => Finset.card_le_one.mp (by omega) b hb _ (Classical.choose_spec hS),
          fun h => h ▸ Classical.choose_spec hS⟩
      refine ⟨LeafTree.valid_leaf _, (by rw [LeafTree.leaves_leaf]; exact hS_eq.symm),
        (fun _ _ h => by cases h), ?_⟩
      intro a ha b hb hab
      rw [hS_eq] at ha hb
      simp only [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · dsimp only
      split_ifs with hkeys
      · have hrec := ih (d + 1) S hS hlen
          (fun a ha b hb => by
            have htake := hagree a ha b hb
            have hsame : (f a)[d]? = (f b)[d]? :=
              Finset.card_le_one.mp hkeys _ (Finset.mem_image_of_mem _ ha)
                _ (Finset.mem_image_of_mem _ hb)
            rw [List.take_add_one, List.take_add_one, htake, hsame])
          (by omega)
        refine ⟨hrec.1, hrec.2.1, fun dn csn heq => Nat.le_of_succ_le (hrec.2.2.1 dn csn heq),
          hrec.2.2.2⟩
      · set keys := S.image (fun a => (f a)[d]?)
        have hkeys_ge2 : 2 ≤ keys.card := by omega
        set groups := keys.toList.map (fun k => S.filter (fun a => (f a)[d]? = k))
        let mkChild : {G // G ∈ groups} → LeafTree ι := fun ⟨G, hG⟩ =>
          have hGne : G.Nonempty := by
            rcases List.mem_map.mp hG with ⟨k, hk, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_toList.mp hk) with ⟨a, ha, rfl⟩
            exact ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
          have hGsub : G ⊆ S := by
            rcases List.mem_map.mp hG with ⟨k, _, rfl⟩
            exact Finset.filter_subset _ _
          buildPrefixTreeAux f hf maxLen fuel (d + 1) G hGne
            (fun a ha => hlen a (hGsub ha))
            (fun a ha b hb => by
              rcases List.mem_map.mp hG with ⟨k, _, rfl⟩
              have ha' := Finset.mem_filter.mp ha
              have hb' := Finset.mem_filter.mp hb
              rw [List.take_add_one, List.take_add_one, hagree a ha'.1 b hb'.1, ha'.2, hb'.2])
            (by omega)
        set children := groups.attach.map mkChild
        have hchild_spec : ∀ g : {G // G ∈ groups},
            (mkChild g).Valid ∧ (mkChild g).leaves = g.1 ∧
            (∀ dn csn, mkChild g = .node dn csn → d < dn) ∧
            (∀ a ∈ g.1, ∀ b ∈ g.1, a ≠ b → ∀ dep,
              (mkChild g).SplitsAt a b dep ↔ List.lcpLen (f a) (f b) = dep) := by
          rintro ⟨G, hG⟩
          have hGne : G.Nonempty := by
            rcases List.mem_map.mp hG with ⟨k, hk, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_toList.mp hk) with ⟨a, ha, rfl⟩
            exact ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
          have hGsub : G ⊆ S := by
            rcases List.mem_map.mp hG with ⟨k, _, rfl⟩
            exact Finset.filter_subset _ _
          have hrec := ih (d + 1) G hGne (fun a ha => hlen a (hGsub ha))
            (fun a ha b hb => by
              rcases List.mem_map.mp hG with ⟨k, _, rfl⟩
              have ha' := Finset.mem_filter.mp ha
              have hb' := Finset.mem_filter.mp hb
              rw [List.take_add_one, List.take_add_one, hagree a ha'.1 b hb'.1, ha'.2, hb'.2])
            (by omega)
          exact ⟨hrec.1, hrec.2.1, fun dn csn heq => hrec.2.2.1 dn csn heq, hrec.2.2.2⟩
        have hlen_ch : 2 ≤ children.length := by
          simp [children, groups, hkeys_ge2]
        have hpw_keys : keys.toList.Pairwise (· ≠ ·) := Finset.nodup_toList keys
        have hpw_ch : children.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [children, List.length_map, List.length_attach, groups,
            List.length_map] at hi hj
          simp only [children, List.getElem_map, List.getElem_attach]
          have hgi : groups[i]'(by simp only [groups, List.length_map]; exact hi) ∈ groups :=
            List.getElem_mem _
          have hgj : groups[j]'(by simp only [groups, List.length_map]; exact hj) ∈ groups :=
            List.getElem_mem _
          rw [(hchild_spec ⟨groups[i]'(by simp only [groups, List.length_map]; exact hi), hgi⟩).2.1,
            (hchild_spec ⟨groups[j]'(by simp only [groups, List.length_map]; exact hj), hgj⟩).2.1]
          simp only [groups, List.getElem_map]
          have hne_k : keys.toList[i] ≠ keys.toList[j] :=
            List.pairwise_iff_getElem.mp hpw_keys i j hi hj hij
          rw [Finset.disjoint_left]
          intro z h1 h2
          exact hne_k ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hleaves_node : (LeafTree.node d children).leaves = S := by
          ext a
          rw [LeafTree.leaves_node, mem_foldr_union_iff]
          simp only [children, List.mem_map]
          constructor
          · rintro ⟨_, ⟨g, _, rfl⟩, ha⟩
            rw [(hchild_spec g).2.1] at ha
            rcases List.mem_map.mp g.2 with ⟨k, _, hGeq⟩
            rw [← hGeq] at ha
            exact (Finset.mem_filter.mp ha).1
          · intro ha
            have hk : (f a)[d]? ∈ keys.toList :=
              Finset.mem_toList.mpr (Finset.mem_image_of_mem _ ha)
            let G := S.filter (fun z => (f z)[d]? = (f a)[d]?)
            have hG : G ∈ groups := List.mem_map.mpr ⟨(f a)[d]?, hk, rfl⟩
            refine ⟨mkChild ⟨G, hG⟩, ⟨⟨G, hG⟩, List.mem_attach _ _, rfl⟩, ?_⟩
            rw [(hchild_spec ⟨G, hG⟩).2.1]
            exact Finset.mem_filter.mpr ⟨ha, rfl⟩
        have hval_root : (LeafTree.node d children).Valid := by
          rw [LeafTree.valid_node_iff]
          refine ⟨hlen_ch, fun c hc => ?_, hpw_ch, fun c hc dn csn heq => ?_⟩
          · rcases List.mem_map.mp hc with ⟨g, _, rfl⟩
            exact (hchild_spec g).1
          · rcases List.mem_map.mp hc with ⟨g, _, rfl⟩
            exact (hchild_spec g).2.2.1 dn csn heq
        refine ⟨hval_root, hleaves_node, fun dn csn heq => by cases heq; exact le_rfl, ?_⟩
        intro a ha b hb hab dep
        have hka : (f a)[d]? ∈ keys.toList := Finset.mem_toList.mpr (Finset.mem_image_of_mem _ ha)
        have hkb : (f b)[d]? ∈ keys.toList := Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hb)
        let Ga := S.filter (fun z => (f z)[d]? = (f a)[d]?)
        let Gb := S.filter (fun z => (f z)[d]? = (f b)[d]?)
        have hGa : Ga ∈ groups := List.mem_map.mpr ⟨(f a)[d]?, hka, rfl⟩
        have hGb : Gb ∈ groups := List.mem_map.mpr ⟨(f b)[d]?, hkb, rfl⟩
        have hca_mem : mkChild ⟨Ga, hGa⟩ ∈ children :=
          List.mem_map.mpr ⟨⟨Ga, hGa⟩, List.mem_attach _ _, rfl⟩
        have hcb_mem : mkChild ⟨Gb, hGb⟩ ∈ children :=
          List.mem_map.mpr ⟨⟨Gb, hGb⟩, List.mem_attach _ _, rfl⟩
        have ha_ca : a ∈ (mkChild ⟨Ga, hGa⟩).leaves := by
          rw [(hchild_spec ⟨Ga, hGa⟩).2.1]; exact Finset.mem_filter.mpr ⟨ha, rfl⟩
        have hb_cb : b ∈ (mkChild ⟨Gb, hGb⟩).leaves := by
          rw [(hchild_spec ⟨Gb, hGb⟩).2.1]; exact Finset.mem_filter.mpr ⟨hb, rfl⟩
        have htake_ab : (f a).take d = (f b).take d := hagree a ha b hb
        -- Notice d ≤ min (f a).length (f b).length when (f a)[d]? ≠ (f b)[d]? or when both agree:
        by_cases hsame : (f a)[d]? = (f b)[d]?
        · -- Same child Ga = Gb!
          have hrec_iff := (hchild_spec ⟨Ga, hGa⟩).2.2.2 a
            (Finset.mem_filter.mpr ⟨ha, rfl⟩) b (Finset.mem_filter.mpr ⟨hb, hsame.symm⟩) hab dep
          rw [← hrec_iff, LeafTree.splitsAt_node_iff]
          constructor
          · rintro (⟨_, c₁, hc₁, c₂, hc₂, hdj, ha₁, hb₂⟩ | ⟨c, hc, hs⟩)
            · rcases List.mem_map.mp hc₁ with ⟨g₁, _, rfl⟩
              rcases List.mem_map.mp hc₂ with ⟨g₂, _, rfl⟩
              rw [(hchild_spec g₁).2.1] at ha₁
              rw [(hchild_spec g₂).2.1] at hb₂
              rcases List.mem_map.mp g₁.2 with ⟨k₁, _, hg₁⟩
              rcases List.mem_map.mp g₂.2 with ⟨k₂, _, hg₂⟩
              rw [← hg₁] at ha₁; rw [← hg₂] at hb₂
              have hk1 : (f a)[d]? = k₁ := (Finset.mem_filter.mp ha₁).2
              have hk2 : (f b)[d]? = k₂ := (Finset.mem_filter.mp hb₂).2
              have hkeq : k₁ = k₂ := by rw [← hk1, ← hk2, hsame]
              have hgeq : g₁.1 = g₂.1 := by rw [← hg₁, ← hg₂, hkeq]
              have : a ∈ (mkChild g₂).leaves := by
                rw [(hchild_spec g₂).2.1, ← hgeq, ← hg₁]; exact ha₁
              have h1' : a ∈ (mkChild g₁).leaves := by
                rw [(hchild_spec g₁).2.1, ← hg₁]; exact ha₁
              exact absurd this (Finset.disjoint_left.mp hdj h1')
            · rcases List.mem_map.mp hc with ⟨g, _, rfl⟩
              obtain ⟨ha_g, _, _⟩ := LeafTree.splitsAt_mem hs
              rw [(hchild_spec g).2.1] at ha_g
              rcases List.mem_map.mp g.2 with ⟨k, _, hgk⟩
              rw [← hgk] at ha_g
              have hk : (f a)[d]? = k := (Finset.mem_filter.mp ha_g).2
              have hgeq : g.1 = Ga := by rw [← hgk, ← hk]
              have hgeq' : g = ⟨Ga, hGa⟩ := Subtype.ext hgeq
              have hceq : mkChild g = mkChild ⟨Ga, hGa⟩ := congrArg mkChild hgeq'
              rwa [← hceq]
          · intro h; exact Or.inr ⟨mkChild ⟨Ga, hGa⟩, hca_mem, h⟩
        · -- Different children Ga ≠ Gb: splits at d, and lcpLen (f a) (f b) = d!
          have hdj : Disjoint (mkChild ⟨Ga, hGa⟩).leaves (mkChild ⟨Gb, hGb⟩).leaves := by
            rw [(hchild_spec ⟨Ga, hGa⟩).2.1, (hchild_spec ⟨Gb, hGb⟩).2.1, Finset.disjoint_left]
            intro z h1 h2
            exact hsame ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hlcp_eq : List.lcpLen (f a) (f b) = d := by
            have hd_le_a : d ≤ (f a).length := by
              by_contra hlt
              have hna : (f a)[d]? = none := List.getElem?_eq_none (by omega)
              have htake_len : ((f a).take d).length = (f a).length := by
                rw [List.length_take]; omega
              have htake_len_b : ((f b).take d).length = (f a).length := by
                rw [← htake_ab, htake_len]
              rw [List.length_take] at htake_len_b
              have hnb : (f b)[d]? = none := by
                by_cases hbd : d ≤ (f b).length
                · omega
                · exact List.getElem?_eq_none (by omega)
              exact hsame (hna.trans hnb.symm)
            have hd_le_b : d ≤ (f b).length := by
              by_contra hlt
              have hnb : (f b)[d]? = none := List.getElem?_eq_none (by omega)
              have htake_len : ((f b).take d).length = (f b).length := by
                rw [List.length_take]; omega
              have htake_len_a : ((f a).take d).length = (f b).length := by
                rw [htake_ab, htake_len]
              rw [List.length_take] at htake_len_a
              omega
            have hge : d ≤ List.lcpLen (f a) (f b) :=
              List.le_lcpLen_iff.mpr ⟨hd_le_a, hd_le_b, htake_ab⟩
            have hle : List.lcpLen (f a) (f b) ≤ d := by
              by_contra hgt
              have hsucc := List.le_lcpLen_iff.mp (by omega : d + 1 ≤ List.lcpLen (f a) (f b))
              have hget := congrArg (fun l => l[d]?) hsucc.2.2
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at hget
              exact hsame hget
            omega
          rw [hlcp_eq]
          constructor
          · intro hsp
            have hroot : (LeafTree.node d children).SplitsAt a b d :=
              (LeafTree.splitsAt_node_iff ..).mpr
                (Or.inl ⟨rfl, mkChild ⟨Ga, hGa⟩, hca_mem, mkChild ⟨Gb, hGb⟩, hcb_mem, hdj,
                  ha_ca, hb_cb⟩)
            exact (LeafTree.splitsAt_unique hval_root hsp hroot).symm
          · rintro rfl
            exact (LeafTree.splitsAt_node_iff ..).mpr
              (Or.inl ⟨rfl, mkChild ⟨Ga, hGa⟩, hca_mem, mkChild ⟨Gb, hGb⟩, hcb_mem, hdj,
                ha_ca, hb_cb⟩)

private def revPrefixKey (w : List α) (x : Fin w.length) : List (α ⊕ Fin w.length) :=
  ((w.take (x.val + 1)).reverse).map Sum.inl ++ [Sum.inr x]

private def suffixKey (w : List α) (x : Fin w.length) : List (α ⊕ Fin w.length) :=
  (w.drop x.val).map Sum.inl ++ [Sum.inr x]

private lemma revPrefixKey_injective (w : List α) : Function.Injective (revPrefixKey w) := by
  intro x y h
  have hlast := congrArg List.getLast? h
  simpa [revPrefixKey] using hlast

private lemma suffixKey_injective (w : List α) : Function.Injective (suffixKey w) := by
  intro x y h
  have hlast := congrArg List.getLast? h
  simpa [suffixKey] using hlast

private lemma le_lcpLen_revPrefixKey_iff [DecidableEq α] {w : List α} {x y : Fin w.length}
    (hxy : x ≠ y) {a : ℕ} :
    a ≤ List.lcpLen (revPrefixKey w x) (revPrefixKey w y) ↔
      a ≤ x.val + 1 ∧ a ≤ y.val + 1 ∧
      substrAt w (x.val + 1 - a) a = substrAt w (y.val + 1 - a) a := by
  rw [List.le_lcpLen_iff]
  have hlen_key : ∀ z : Fin w.length, (revPrefixKey w z).length = z.val + 2 := fun z => by
    simp [revPrefixKey]
  have hlenx : (revPrefixKey w x).length = x.val + 2 := hlen_key x
  have hleny : (revPrefixKey w y).length = y.val + 2 := hlen_key y
  have hget_rev : ∀ (z : Fin w.length) (j : ℕ) (hj : j < z.val + 1),
      (revPrefixKey w z)[j]'(by rw [hlen_key z]; omega) =
        Sum.inl (w[z.val - j]'(by omega)) := by
    intro z j hj
    unfold revPrefixKey
    have hml : (((w.take (z.val + 1)).reverse).map (Sum.inl : α → α ⊕ Fin w.length)).length =
        z.val + 1 := by
      simp
    rw [List.getElem_append_left (by omega), List.getElem_map, List.getElem_reverse,
      List.getElem_take]
    congr 2
    simp only [List.length_take, Nat.min_eq_left (by omega : z.val + 1 ≤ w.length)]
    omega
  constructor
  · rintro ⟨hx, hy, htake⟩
    have hax : a ≤ x.val + 1 := by
      by_contra hgt
      have haeq : a = x.val + 2 := by omega
      have hge_y : x.val + 2 ≤ y.val + 2 := by omega
      have hget := congrArg (fun l => l[x.val + 1]?) htake
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at hget
      have hlx : (revPrefixKey w x)[x.val + 1]'(by omega) = Sum.inr x := by
        unfold revPrefixKey
        have hml : (((w.take (x.val + 1)).reverse).map (Sum.inl : α → α ⊕ Fin w.length)).length =
            x.val + 1 := by
          simp
        rw [List.getElem_append_right (by omega)]
        simp
      rw [List.getElem?_eq_getElem (by omega), hlx] at hget
      by_cases hxy_eq : x.val = y.val
      · exact hxy (Fin.ext hxy_eq)
      · have hlt_y : x.val + 1 < y.val + 1 := by omega
        rw [List.getElem?_eq_getElem (by omega), hget_rev y (x.val + 1) hlt_y] at hget
        cases hget
    have hay : a ≤ y.val + 1 := by
      by_contra hgt
      have haeq : a = y.val + 2 := by omega
      have hget := congrArg (fun l => l[y.val + 1]?) htake
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at hget
      have hly : (revPrefixKey w y)[y.val + 1]'(by omega) = Sum.inr y := by
        unfold revPrefixKey
        have hml : (((w.take (y.val + 1)).reverse).map (Sum.inl : α → α ⊕ Fin w.length)).length =
            y.val + 1 := by
          simp
        rw [List.getElem_append_right (by omega)]
        simp
      rw [List.getElem?_eq_getElem (by omega), hget_rev x (y.val + 1) (by omega),
        List.getElem?_eq_getElem (by omega), hly] at hget
      cases hget
    refine ⟨hax, hay, ?_⟩
    apply List.ext_getElem
    · rw [length_substrAt (by omega), length_substrAt (by omega)]
    · intro j hj₁ hj₂
      rw [length_substrAt (by omega)] at hj₁
      rw [substrAt_getElem hj₁ (by omega), substrAt_getElem hj₁ (by omega)]
      set idx := a - 1 - j
      have hidx : idx < a := by omega
      have hget := congrArg (fun l => l[idx]?) htake
      rw [List.getElem?_take_of_lt hidx, List.getElem?_take_of_lt hidx,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        hget_rev x idx (by omega), hget_rev y idx (by omega)] at hget
      have hval := Sum.inl.inj (Option.some.inj hget)
      convert hval using 2 <;> omega
  · rintro ⟨hax, hay, hsub⟩
    refine ⟨by omega, by omega, ?_⟩
    apply List.ext_getElem
    · rw [List.length_take, List.length_take]; omega
    · intro j hj₁ hj₂
      rw [List.length_take] at hj₁
      have hja : j < a := by omega
      rw [List.getElem_take, List.getElem_take, hget_rev x j (by omega), hget_rev y j (by omega)]
      congr 1
      set idx := a - 1 - j
      have hidx : idx < a := by omega
      have hget := congrArg (fun l => l[idx]?) hsub
      rw [List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hidx),
        List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hidx)] at hget
      have hval := Option.some.inj hget
      rw [substrAt_getElem hidx (by omega), substrAt_getElem hidx (by omega)] at hval
      convert hval using 2 <;> omega

private lemma le_lcpLen_suffixKey_iff [DecidableEq α] {w : List α} {x y : Fin w.length}
    (hxy : x ≠ y) {b : ℕ} :
    b ≤ List.lcpLen (suffixKey w x) (suffixKey w y) ↔
      x.val + b ≤ w.length ∧ y.val + b ≤ w.length ∧
      substrAt w x.val b = substrAt w y.val b := by
  rw [List.le_lcpLen_iff]
  have hlenx : (suffixKey w x).length = w.length - x.val + 1 := by simp [suffixKey]
  have hleny : (suffixKey w y).length = w.length - y.val + 1 := by simp [suffixKey]
  have hget_suf : ∀ (z : Fin w.length) (j : ℕ) (hj : j < w.length - z.val),
      (suffixKey w z)[j]'(by simp [suffixKey]; omega) = Sum.inl (w[z.val + j]'(by omega)) := by
    intro z j hj
    unfold suffixKey
    rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_drop]
  constructor
  · rintro ⟨hx, hy, htake⟩
    have hbx : x.val + b ≤ w.length := by
      by_contra hgt
      have hbeq : b = w.length - x.val + 1 := by omega
      have hget := congrArg (fun l => l[w.length - x.val]?) htake
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at hget
      have hlx : (suffixKey w x)[w.length - x.val]'(by omega) = Sum.inr x := by
        unfold suffixKey
        rw [List.getElem_append_right (by simp)]
        simp
      rw [List.getElem?_eq_getElem (by omega), hlx] at hget
      by_cases hxy_eq : x.val = y.val
      · exact hxy (Fin.ext hxy_eq)
      · rw [List.getElem?_eq_getElem (by omega), hget_suf y (w.length - x.val) (by omega)] at hget
        cases hget
    have hby : y.val + b ≤ w.length := by
      by_contra hgt
      have hbeq : b = w.length - y.val + 1 := by omega
      have hget := congrArg (fun l => l[w.length - y.val]?) htake
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at hget
      have hly : (suffixKey w y)[w.length - y.val]'(by omega) = Sum.inr y := by
        unfold suffixKey
        rw [List.getElem_append_right (by simp)]
        simp
      rw [List.getElem?_eq_getElem (by omega), hget_suf x (w.length - y.val) (by omega),
        List.getElem?_eq_getElem (by omega), hly] at hget
      cases hget
    refine ⟨hbx, hby, ?_⟩
    apply List.ext_getElem
    · rw [length_substrAt hbx, length_substrAt hby]
    · intro j hj₁ hj₂
      rw [length_substrAt hbx] at hj₁
      rw [substrAt_getElem hj₁ hbx, substrAt_getElem hj₁ hby]
      have hget := congrArg (fun l => l[j]?) htake
      rw [List.getElem?_take_of_lt hj₁, List.getElem?_take_of_lt hj₁,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        hget_suf x j (by omega), hget_suf y j (by omega)] at hget
      exact Sum.inl.inj (Option.some.inj hget)
  · rintro ⟨hbx, hby, hsub⟩
    refine ⟨by omega, by omega, ?_⟩
    apply List.ext_getElem
    · rw [List.length_take, List.length_take]; omega
    · intro j hj₁ hj₂
      rw [List.length_take] at hj₁
      have hjb : j < b := by omega
      rw [List.getElem_take, List.getElem_take, hget_suf x j (by omega), hget_suf y j (by omega)]
      congr 1
      have hget := congrArg (fun l => l[j]?) hsub
      rw [List.getElem?_eq_getElem (by rw [length_substrAt hbx]; exact hjb),
        List.getElem?_eq_getElem (by rw [length_substrAt hby]; exact hjb)] at hget
      have hval := Option.some.inj hget
      rwa [substrAt_getElem hjb hbx, substrAt_getElem hjb hby] at hval

/-- **Theorem 2 (`th2`, real-logarithm form)**: For every non-empty string $w$ of length $n$,
$$\sum \{ \alpha_i \mid 2 \le i \le n,\; \alpha_i \le \alpha_{i-1} \} \le 5 n \log_2 n + 4 n.$$ -/
theorem theorem2_sum_pullback_alpha_real [DecidableEq α] (w : List α) (hw : 1 ≤ w.length) :
    (∑ i ∈ pullbackSet w, prefixAlpha w i : ℝ) ≤
      5 * (w.length : ℝ) * Real.logb 2 (w.length : ℝ) + 4 * (w.length : ℝ) := by
  classical
  set n := w.length
  have hn_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hw⟩, Finset.mem_univ _⟩
  let T₁ := buildPrefixTreeAux (revPrefixKey w) (revPrefixKey_injective w) (n + 1) (n + 2) 0
    Finset.univ hn_ne (fun x _ => by simp [revPrefixKey]; omega)
    (fun _ _ _ _ => rfl) (by omega)
  let T₂ := buildPrefixTreeAux (suffixKey w) (suffixKey_injective w) (n + 1) (n + 2) 0
    Finset.univ hn_ne (fun x _ => by simp [suffixKey]; omega)
    (fun _ _ _ _ => rfl) (by omega)
  obtain ⟨hT₁_val, hT₁_leaves, _, hT₁_split⟩ :=
    buildPrefixTreeAux_spec (revPrefixKey w) (revPrefixKey_injective w) (n + 1) (n + 2) 0
      Finset.univ hn_ne _ _ (by omega)
  obtain ⟨hT₂_val, hT₂_leaves, _, hT₂_split⟩ :=
    buildPrefixTreeAux_spec (suffixKey w) (suffixKey_injective w) (n + 1) (n + 2) 0
      Finset.univ hn_ne _ _ (by omega)
  -- Step 1: Bound ∑_{i ∈ pullbackSet w} (α_{i-1} - 1) ≤ ∑_{x : Fin n} (paretoSet T₁ T₂ univ x
  -- n).card
  let pairs := (pullbackSet w).sigma (fun i => Finset.Ico (i - prefixAlpha w (i - 1)) (i - 1))
  have hpairs_card : pairs.card = ∑ i ∈ pullbackSet w, (prefixAlpha w (i - 1) - 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi_Icc := (Finset.mem_filter.mp hi).1
    rcases Finset.mem_Icc.mp hi_Icc with ⟨hi2, hin⟩
    have hα_pos : 1 ≤ prefixAlpha w (i - 1) := alpha_pos (by rw [List.length_take]; omega)
    have hα_le : prefixAlpha w (i - 1) ≤ i - 1 := by
      change alpha (w.take (i - 1)) ≤ i - 1
      have h := alpha_le_length (w.take (i - 1))
      rw [List.length_take] at h
      omega
    rw [Nat.card_Ico]
    omega
  let targets := (Finset.univ : Finset (Fin n)).sigma
    (fun x => paretoSet T₁ T₂ Finset.univ x n)
  have htargets_card : targets.card = ∑ x : Fin n, (paretoSet T₁ T₂ Finset.univ x n).card :=
    Finset.card_sigma _ _
  let phi : (Σ _ : ℕ, ℕ) → (Σ _ : Fin n, ℕ × ℕ) := fun p =>
    if hx : p.2 < n then
      ⟨⟨p.2, hx⟩, (p.2 - (p.1 - prefixAlpha w (p.1 - 1)) + 1, (p.1 - 1) - p.2)⟩
    else
      ⟨⟨0, hw⟩, (0, 0)⟩
  have hphi_maps : ∀ p ∈ pairs, phi p ∈ targets := by
    rintro ⟨i, x⟩ hpx
    rw [Finset.mem_sigma] at hpx
    rcases hpx with ⟨hi, hx_ico⟩
    dsimp only at hi hx_ico
    rcases Finset.mem_filter.mp hi with ⟨hi_Icc, hpb⟩
    rcases Finset.mem_Icc.mp hi_Icc with ⟨hi2, hin⟩
    rcases Finset.mem_Ico.mp hx_ico with ⟨hpx_le, hx_lt⟩
    have hx_n : x < n := by omega
    have hαprev_pos : 1 ≤ prefixAlpha w (i - 1) := alpha_pos (by rw [List.length_take]; omega)
    have hαprev_le : prefixAlpha w (i - 1) ≤ i - 1 := by
      change alpha (w.take (i - 1)) ≤ i - 1
      have h := alpha_le_length (w.take (i - 1))
      rw [List.length_take] at h; omega
    set L := prefixAlpha w (i - 1) - 1
    set p_i := i - prefixAlpha w (i - 1)
    have hpL : p_i + L = i - 1 := by omega
    set xf : Fin n := ⟨x, hx_n⟩
    have hxf_val : xf.val = x := rfl
    set a := x - p_i + 1
    set b := (i - 1) - x
    have hphi_eq : phi ⟨i, x⟩ = ⟨xf, (a, b)⟩ := by simp [phi, hx_n, xf, a, b, p_i]
    rw [hphi_eq, Finset.mem_sigma]
    dsimp only
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_paretoSet_iff]
    -- Establish shared Pareto-domination impossibilities `hno_left` and `hno_right` once!
    have hno_left : ∀ y' : Fin n, y' < xf →
        ¬ (a + 1 ≤ List.lcpLen (revPrefixKey w y') (revPrefixKey w xf) ∧
          b ≤ List.lcpLen (suffixKey w y') (suffixKey w xf)) := by
      intro y' hy' ⟨hLa, hRb⟩
      rw [le_lcpLen_revPrefixKey_iff (ne_of_lt hy')] at hLa
      rw [le_lcpLen_suffixKey_iff (ne_of_lt hy')] at hRb
      have hy'_lt : y'.val < x := hy'
      have hLa1 : a + 1 ≤ y'.val + 1 := hLa.1
      have hRb1 : y'.val + b ≤ w.length := hRb.1
      apply alpha_suffix_notMem (w := w.take (i - 1)) (by rw [List.length_take]; omega)
      have hlen_t1' : (w.take (i - 1)).length = i - 1 := by rw [List.length_take]; omega
      have hαeq : alpha (w.take (i - 1)) = L + 1 := by
        change prefixAlpha w (i - 1) = L + 1; omega
      refine mem_substrSet_iff.mpr ⟨y'.val + 1 - (a + 1), ?_, ?_⟩
      · rw [List.length_take, hlen_t1']; omega
      · rw [substrAt_take_eq (by omega), substrAt_take_eq (by omega)]
        have hsuf_eq : (w.take (i - 1)).drop ((w.take (i - 1)).length - prefixAlpha w (i - 1)) =
            substrAt w (p_i - 1) (L + 1) := by
          rw [← substrAt_suffix (by rw [hlen_t1']; omega), hlen_t1']
          have h1 : i - 1 - prefixAlpha w (i - 1) = p_i - 1 := by omega
          have h2 : prefixAlpha w (i - 1) = L + 1 := by omega
          rw [h1, h2, substrAt_take_eq (by omega)]
        change _ = (w.take (i - 1)).drop ((w.take (i - 1)).length - prefixAlpha w (i - 1))
        rw [hsuf_eq]
        apply List.ext_getElem
        · rw [length_substrAt (by omega), length_substrAt (by omega)]; omega
        · intro j hj₁ hj₂
          rw [length_substrAt (by omega)] at hj₁
          rw [substrAt_getElem hj₁ (by omega), substrAt_getElem (by omega) (by omega)]
          by_cases hja : j < a + 1
          · have hget := congrArg (fun l => l[j]?) hLa.2.2
            rw [List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hja),
              List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hja)] at hget
            have hv := Option.some.inj hget
            rw [substrAt_getElem hja (by omega), substrAt_getElem hja (by omega)] at hv
            convert hv using 2; omega
          · have hjb : j - a < b := by omega
            have hget := congrArg (fun l => l[j - a]?) hRb.2.2
            rw [List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hjb),
              List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hjb)] at hget
            have hv := Option.some.inj hget
            rw [substrAt_getElem hjb (by omega), substrAt_getElem hjb (by omega)] at hv
            convert hv using 2
            · omega
            · omega
    have hno_right : ∀ y' : Fin n, y' < xf →
        ¬ (a ≤ List.lcpLen (revPrefixKey w y') (revPrefixKey w xf) ∧
          b + 1 ≤ List.lcpLen (suffixKey w y') (suffixKey w xf)) := by
      intro y' hy' ⟨hLa, hRb⟩
      rw [le_lcpLen_revPrefixKey_iff (ne_of_lt hy')] at hLa
      rw [le_lcpLen_suffixKey_iff (ne_of_lt hy')] at hRb
      have hy'_lt : y'.val < x := hy'
      have hLa1 : a ≤ y'.val + 1 := hLa.1
      have hRb1 : y'.val + (b + 1) ≤ w.length := hRb.1
      have hlen_ti : (w.take i).length = i := by rw [List.length_take]; omega
      apply suffix_notMem_take_pred_of_alpha_le (w := w.take i) (k := L + 1)
        (by change prefixAlpha w i ≤ L + 1; omega) (by omega) (by omega)
      refine mem_substrSet_iff.mpr ⟨y'.val + 1 - a, ?_, ?_⟩
      · rw [List.length_take, hlen_ti]; omega
      · rw [substrAt_take_eq (by omega), substrAt_take_eq (by omega)]
        have hsuf_eq : (w.take i).drop ((w.take i).length - (L + 1)) =
            substrAt w p_i (L + 1) := by
          rw [← substrAt_suffix (by rw [hlen_ti]; omega), hlen_ti,
            show i - (L + 1) = p_i by omega, substrAt_take_eq (by omega)]
        rw [hsuf_eq]
        apply List.ext_getElem
        · rw [length_substrAt (by omega), length_substrAt (by omega)]
        · intro j hj₁ hj₂
          rw [length_substrAt (by omega)] at hj₁
          rw [substrAt_getElem hj₁ (by omega), substrAt_getElem hj₁ (by omega)]
          by_cases hja : j < a
          · have hget := congrArg (fun l => l[j]?) hLa.2.2
            rw [List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hja),
              List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hja)] at hget
            have hv := Option.some.inj hget
            rw [substrAt_getElem hja (by omega), substrAt_getElem hja (by omega)] at hv
            convert hv using 2; omega
          · have hjb : j - (a - 1) < b + 1 := by omega
            have hget := congrArg (fun l => l[j - (a - 1)]?) hRb.2.2
            rw [List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hjb),
              List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hjb)] at hget
            have hv := Option.some.inj hget
            rw [substrAt_getElem hjb (by omega), substrAt_getElem hjb (by omega)] at hv
            convert hv using 2
            · omega
            · omega
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, ?_, ?_⟩
    · -- Witness y < xf realizing (a, b)!
      have hL_lt : L < alpha (w.take (i - 1)) := by change L < prefixAlpha w (i - 1); omega
      have hmem_prev := mem_substrSet_take_pred_of_lt_alpha hL_lt
      rcases mem_substrSet_iff.mp hmem_prev with ⟨q, hq, hqsub⟩
      have hlen_t1 : (w.take (i - 1)).length = i - 1 := by rw [List.length_take]; omega
      have hlen_t2 : ((w.take (i - 1)).take ((w.take (i - 1)).length - 1)).length = i - 2 := by
        rw [List.length_take, hlen_t1]; omega
      rw [hlen_t2] at hq
      have hq_lt_p : q < p_i := by omega
      have hqsub_eq : substrAt w q L = substrAt w p_i L := by
        have h1 : substrAt ((w.take (i - 1)).take ((w.take (i - 1)).length - 1)) q L =
            substrAt w q L := by
          rw [substrAt_take_eq (by omega), substrAt_take_eq (by omega)]
        have h2 : (w.take (i - 1)).drop ((w.take (i - 1)).length - L) = substrAt w p_i L := by
          rw [← substrAt_suffix (by rw [hlen_t1]; omega), hlen_t1,
            show i - 1 - L = p_i by omega, substrAt_take_eq (by omega)]
        rw [← h1, hqsub, h2]
      set yf : Fin n := ⟨q + (x - p_i), by omega⟩
      have hyf_val : yf.val = q + (x - p_i) := rfl
      have hyx : yf < xf := Fin.mk_lt_mk.mpr (by omega)
      have hL_ge : a ≤ List.lcpLen (revPrefixKey w yf) (revPrefixKey w xf) := by
        rw [le_lcpLen_revPrefixKey_iff (ne_of_lt hyx)]
        refine ⟨by omega, by omega, ?_⟩
        apply List.ext_getElem
        · rw [length_substrAt (by omega), length_substrAt (by omega)]
        · intro j hj₁ hj₂
          rw [length_substrAt (by omega)] at hj₁
          rw [substrAt_getElem hj₁ (by omega), substrAt_getElem hj₁ (by omega)]
          have hget := congrArg (fun l => l[j]?) hqsub_eq
          rw [List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; omega),
            List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; omega)] at hget
          have hv := Option.some.inj hget
          rw [substrAt_getElem (by omega) (by omega), substrAt_getElem (by omega) (by omega)] at hv
          convert hv using 2 <;> omega
      have hR_ge : b ≤ List.lcpLen (suffixKey w yf) (suffixKey w xf) := by
        rw [le_lcpLen_suffixKey_iff (ne_of_lt hyx)]
        refine ⟨by omega, by omega, ?_⟩
        apply List.ext_getElem
        · rw [length_substrAt (by omega), length_substrAt (by omega)]
        · intro j hj₁ hj₂
          rw [length_substrAt (by omega)] at hj₁
          rw [substrAt_getElem hj₁ (by omega), substrAt_getElem hj₁ (by omega)]
          have hget := congrArg (fun l => l[x - p_i + j]?) hqsub_eq
          rw [List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; omega),
            List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; omega)] at hget
          have hv := Option.some.inj hget
          rw [substrAt_getElem (by omega) (by omega), substrAt_getElem (by omega) (by omega)] at hv
          convert hv using 2 <;> omega
      have hL_eq : List.lcpLen (revPrefixKey w yf) (revPrefixKey w xf) = a := by
        by_contra hne
        exact hno_left yf hyx ⟨by omega, hR_ge⟩
      have hR_eq : List.lcpLen (suffixKey w yf) (suffixKey w xf) = b := by
        by_contra hne
        exact hno_right yf hyx ⟨hL_ge, by omega⟩
      exact ⟨yf, Finset.mem_univ _, hyx,
        (hT₁_split yf (Finset.mem_univ _) xf (Finset.mem_univ _) (ne_of_lt hyx) a).mpr hL_eq,
        (hT₂_split yf (Finset.mem_univ _) xf (Finset.mem_univ _) (ne_of_lt hyx) b).mpr hR_eq⟩
    · -- Pareto optimality directly from `hno_left` and `hno_right`!
      intro y' _ hy' a' b' hsa' hsb'
      have hL' : List.lcpLen (revPrefixKey w y') (revPrefixKey w xf) = a' :=
        (hT₁_split y' (Finset.mem_univ _) xf (Finset.mem_univ _) (ne_of_lt hy') a').mp hsa'
      have hR' : List.lcpLen (suffixKey w y') (suffixKey w xf) = b' :=
        (hT₂_split y' (Finset.mem_univ _) xf (Finset.mem_univ _) (ne_of_lt hy') b').mp hsb'
      exact ⟨fun ⟨ha_lt, hb_le⟩ => hno_left y' hy' ⟨by omega, by omega⟩,
        fun ⟨ha_le, hb_lt⟩ => hno_right y' hy' ⟨by omega, by omega⟩⟩
  have hphi_inj : Set.InjOn phi (pairs : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨i₁, x₁⟩ h1 ⟨i₂, x₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_sigma] at h1 h2
    dsimp only at h1 h2
    have hx1 : x₁ < n := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1).2
      have := (Finset.mem_Ico.mp h1.2).2
      omega
    have hx2 : x₂ < n := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2.1).1).2
      have := (Finset.mem_Ico.mp h2.2).2
      omega
    simp only [phi, hx1, hx2, ↓reduceDIte] at heq
    have hx_eq : x₁ = x₂ := congrArg (fun p => p.1.val) heq
    have hb_eq : (i₁ - 1) - x₁ = (i₂ - 1) - x₂ := by
      have := congrArg (fun p => p.2.2) heq
      exact this
    have hi1_ge : x₁ < i₁ - 1 := (Finset.mem_Ico.mp h1.2).2
    have hi2_ge : x₂ < i₂ - 1 := (Finset.mem_Ico.mp h2.2).2
    have hi_eq : i₁ = i₂ := by omega
    subst hx_eq hi_eq
    rfl
  have hsum_L_le : ∑ i ∈ pullbackSet w, (prefixAlpha w (i - 1) - 1) ≤
      ∑ x : Fin n, (paretoSet T₁ T₂ Finset.univ x n).card := by
    rw [← hpairs_card, ← htargets_card]
    calc
      pairs.card = (pairs.image phi).card := (Finset.card_image_of_injOn hphi_inj).symm
      _ ≤ targets.card := Finset.card_le_card (Finset.image_subset_iff.mpr hphi_maps)
  -- Step 2: Apply heavyLight_twoTree_pareto_bound!
  have hbound := heavyLight_twoTree_pareto_bound T₂ hT₂_val n n T₁ hT₁_val
    (by rw [hT₁_leaves, hT₂_leaves]) (by rw [hT₁_leaves]; simp [n])
  rw [hT₁_leaves] at hbound
  simp only [Finset.card_univ, Fintype.card_fin] at hbound
  -- Step 3: ∑_{i ∈ P} α_i ≤ ∑_{i ∈ P} ((α_{i-1} - 1) + 1) ≤ (∑_{i ∈ P} (α_{i-1} - 1)) + n!
  have hpb_card : (pullbackSet w).card ≤ n := by
    calc
      (pullbackSet w).card ≤ (Finset.Icc 2 n).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ n := by simp
  have hα_le : ∑ i ∈ pullbackSet w, prefixAlpha w i ≤
      (∑ i ∈ pullbackSet w, (prefixAlpha w (i - 1) - 1)) + (pullbackSet w).card := by
    have hstep : ∀ i ∈ pullbackSet w, prefixAlpha w i ≤ (prefixAlpha w (i - 1) - 1) + 1 := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_Icc, hpb⟩
      rcases Finset.mem_Icc.mp hi_Icc with ⟨hi2, hin⟩
      have hα_pos : 1 ≤ prefixAlpha w (i - 1) := alpha_pos (by rw [List.length_take]; omega)
      omega
    calc
      ∑ i ∈ pullbackSet w, prefixAlpha w i
        ≤ ∑ i ∈ pullbackSet w, ((prefixAlpha w (i - 1) - 1) + 1) := Finset.sum_le_sum hstep
      _ = (∑ i ∈ pullbackSet w, (prefixAlpha w (i - 1) - 1)) + (pullbackSet w).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 : (∑ i ∈ pullbackSet w, prefixAlpha w i : ℝ) ≤
      (∑ x : Fin n, (paretoSet T₁ T₂ Finset.univ x n).card : ℝ) + (n : ℝ) := by
    have : ∑ i ∈ pullbackSet w, prefixAlpha w i ≤
        (∑ x : Fin n, (paretoSet T₁ T₂ Finset.univ x n).card) + n := by omega
    exact_mod_cast this
  linarith

/-- **Theorem 2 (`th2`, natural-number form)**: For every string $w$ of length $n$,
$$\sum \{ \alpha_i \mid 2 \le i \le n,\; \alpha_i \le \alpha_{i-1} \}
  \le 5 n \lfloor \log_2 n \rfloor + 9 n.$$ -/
theorem theorem2_sum_pullback_alpha [DecidableEq α] (w : List α) :
    ∑ i ∈ pullbackSet w, prefixAlpha w i ≤
      5 * w.length * Nat.log 2 w.length + 9 * w.length := by
  by_cases hw : 1 ≤ w.length
  · have hreal := theorem2_sum_pullback_alpha_real w hw
    have hlog_lt : Real.logb 2 (w.length : ℝ) ≤ (Nat.log 2 w.length : ℝ) + 1 := by
      have hpow : w.length < 2 ^ (Nat.log 2 w.length + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) w.length
      have hpowR : (w.length : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 w.length + 1) := by
        exact_mod_cast le_of_lt hpow
      have hw_pos : (0 : ℝ) < (w.length : ℝ) := by positivity
      calc
        Real.logb 2 (w.length : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 w.length + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) hw_pos hpowR
        _ = (Nat.log 2 w.length : ℝ) + 1 := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          push_cast; ring
    have hnatR : ((∑ i ∈ pullbackSet w, prefixAlpha w i : ℕ) : ℝ) ≤
        ((5 * w.length * Nat.log 2 w.length + 9 * w.length : ℕ) : ℝ) := by
      push_cast
      have hwn : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast hnatR
  · have h0 : w.length = 0 := by omega
    simp [pullbackSet_of_length_zero h0]

end

end Papers.arxiv_2510_16454

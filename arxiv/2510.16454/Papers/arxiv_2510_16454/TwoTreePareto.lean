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

public import Papers.arxiv_2510_16454.LeafTreeEntropy

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two-Tree Heavy-Light Pareto Bound

This module establishes the two-tree heavy-light Pareto frontier bound
(`heavyLight_twoTree_pareto_bound`): for any two valid compacted leaf trees `t₁, t₂` on `Fin n`
with `t₁.leaves ⊆ t₂.leaves`, the sum of Pareto-optimal `(depth₁, depth₂)` frontier sizes over
all leaves `r ∈ t₁.leaves` is at most $5 m \log_2 m + 3 m$ where $m = |t_1.\mathrm{leaves}|$.

## Main definitions

* `Papers.«arxiv-2510.16454».IsParetoPair`: strictly Pareto-optimal LCA depth pair for a leaf `r`
  among earlier leaves `y < r`.
* `Papers.«arxiv-2510.16454».paretoSet`: finite set of Pareto-optimal depth pairs bounded by `maxD`.

## Main results

* `Papers.«arxiv-2510.16454».heavyLight_twoTree_pareto_bound`:
  $\sum_{r \in S} |\mathrm{paretoSet}(r)| \le 5 m \log_2 m + 3 m$.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454 (2025).
-/

namespace Papers.arxiv_2510_16454

public section

variable {ι : Type*}

/-! ### Two-Tree Heavy-Light Pareto Bound -/

/-- A pair `(a, b)` is Pareto-optimal for leaf `r` among earlier leaves `y < r` in `S`
(with respect to trees `t₁, t₂`) if it is realized by some `y < r` in `S` and no `y' < r` in `S`
strictly dominates it. -/
@[expose] def IsParetoPair {n : ℕ} (t₁ t₂ : LeafTree (Fin n)) (S : Finset (Fin n))
    (r : Fin n) (a b : ℕ) : Prop :=
  (∃ y ∈ S, y < r ∧ t₁.SplitsAt y r a ∧ t₂.SplitsAt y r b) ∧
  (∀ y' ∈ S, y' < r → ∀ a' b', t₁.SplitsAt y' r a' → t₂.SplitsAt y' r b' →
    ¬ (a < a' ∧ b ≤ b') ∧ ¬ (a ≤ a' ∧ b < b'))

/-- Finset of Pareto-undominated split-depth pairs `(a, b)` for leaf `r` in `(t₁, t₂)` over `S`. -/
@[expose] noncomputable def paretoSet {n : ℕ} (t₁ t₂ : LeafTree (Fin n))
    (S : Finset (Fin n)) (r : Fin n) (maxD : ℕ) : Finset (ℕ × ℕ) :=
  by
    classical
    exact ((Finset.range (maxD + 1)) ×ˢ (Finset.range (maxD + 1))).filter
      (fun p => IsParetoPair t₁ t₂ S r p.1 p.2)

lemma mem_paretoSet_iff {n : ℕ} {t₁ t₂ : LeafTree (Fin n)} {S : Finset (Fin n)}
    {r : Fin n} {maxD : ℕ} {p : ℕ × ℕ} :
    p ∈ paretoSet t₁ t₂ S r maxD ↔
      p ∈ Finset.range (maxD + 1) ×ˢ Finset.range (maxD + 1) ∧
        IsParetoPair t₁ t₂ S r p.1 p.2 := by
  classical
  simp only [paretoSet, Finset.mem_filter]

/-- Pick a child with maximum leaf count from a list of `LeafTree`s, returning `(heavy, lights)`. -/
private def pickHeavy [DecidableEq ι] : List (LeafTree ι) → Option (LeafTree ι × List (LeafTree ι))
  | [] => none
  | c :: rest =>
      match pickHeavy rest with
      | none => some (c, [])
      | some (h, ls) =>
          if h.leaves.card ≤ c.leaves.card then some (c, h :: ls) else some (h, c :: ls)

private lemma pickHeavy_spec [DecidableEq ι] :
    ∀ cs : List (LeafTree ι), cs ≠ [] →
      ∃ h ls, pickHeavy cs = some (h, ls) ∧
        (∀ c ∈ ls, c.leaves.card ≤ h.leaves.card) ∧
        (h :: ls).Perm cs
  | [], hne => absurd rfl hne
  | c :: rest, _ => by
    cases hrest : rest with
    | nil =>
      refine ⟨c, [], by simp [pickHeavy], (fun _ h => nomatch h), List.Perm.refl _⟩
    | cons c₂ rest₂ =>
      obtain ⟨h, ls, hpick, hmax, hperm⟩ := pickHeavy_spec (c₂ :: rest₂) (by simp)
      unfold pickHeavy
      rw [hpick]
      dsimp only
      split_ifs with hle
      · refine ⟨c, h :: ls, rfl, ?_, List.Perm.cons c hperm⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hle
        · exact le_trans (hmax x hx') hle
      · refine ⟨h, c :: ls, rfl, ?_, (List.Perm.swap c h ls).trans (List.Perm.cons c hperm)⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hmax x hx'

private lemma pickHeavy_mem [DecidableEq ι] {cs : List (LeafTree ι)} {h : LeafTree ι}
    {ls : List (LeafTree ι)} (hp : pickHeavy cs = some (h, ls)) : h ∈ cs := by
  have hne : cs ≠ [] := by intro hem; rw [hem] at hp; simp [pickHeavy] at hp
  obtain ⟨h', ls', hp', _, hperm⟩ := pickHeavy_spec cs hne
  rw [hp'] at hp
  cases hp
  exact hperm.subset (List.mem_cons_self ..)

/-- Extract the heavy spine of a `LeafTree`: returns `(spineNodes, bottomLeaf?)` where each entry
`(d, ls)` of `spineNodes` holds the node depth `d` and its list of light children `ls`. -/
private def heavySpine [DecidableEq ι] : LeafTree ι → List (ℕ × List (LeafTree ι)) × Option ι
  | .leaf a => ([], some a)
  | .node d cs =>
      match _hpick : pickHeavy cs with
      | none => ([], none)
      | some (h, ls) =>
          let res := heavySpine h
          ((d, ls) :: res.1, res.2)
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hlt := List.sizeOf_lt_of_mem (pickHeavy_mem _hpick)
  omega

private lemma heavySpine_spec [DecidableEq ι] :
    ∀ t : LeafTree ι, t.Valid →
      ∃ zbot, (heavySpine t).2 = some zbot ∧
        zbot ∈ t.leaves ∧
        (∀ p ∈ (heavySpine t).1, ∀ c ∈ p.2, c.Valid ∧ 2 * c.leaves.card ≤ t.leaves.card) ∧
        ((heavySpine t).1.Pairwise (fun p₁ p₂ => p₁.1 < p₂.1)) ∧
        (∀ p ∈ (heavySpine t).1, ∀ c ∈ p.2, ∀ dn csn, c = .node dn csn → p.1 < dn) ∧
        (∀ z, z ∈ t.leaves ↔
          z = zbot ∨ ∃ p ∈ (heavySpine t).1, ∃ c ∈ p.2, z ∈ c.leaves) ∧
        (∀ p ∈ (heavySpine t).1, ∀ c ∈ p.2, zbot ∉ c.leaves) ∧
        (∀ p ∈ (heavySpine t).1, p.2.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves)) ∧
        ((heavySpine t).1.Pairwise (fun p₁ p₂ =>
          ∀ c₁ ∈ p₁.2, ∀ c₂ ∈ p₂.2, Disjoint c₁.leaves c₂.leaves)) ∧
        (∀ d₀, (∀ dn csn, t = .node dn csn → d₀ < dn) →
          ∀ p ∈ (heavySpine t).1, d₀ < p.1) ∧
        (∀ a b dep, a ∈ t.leaves → b ∈ t.leaves → a ≠ b →
          (t.SplitsAt a b dep ↔
            (∃ p ∈ (heavySpine t).1, ∃ c ∈ p.2, a ∈ c.leaves ∧ b ∈ c.leaves ∧ c.SplitsAt a b dep) ∨
            (∃ p ∈ (heavySpine t).1, p.1 = dep ∧
              ((∃ c₁ ∈ p.2, ∃ c₂ ∈ p.2, Disjoint c₁.leaves c₂.leaves ∧
                  a ∈ c₁.leaves ∧ b ∈ c₂.leaves) ∨
               ((∃ c ∈ p.2, a ∈ c.leaves) ∧
                  (b = zbot ∨ ∃ p' ∈ (heavySpine t).1, p.1 < p'.1 ∧ ∃ c' ∈ p'.2, b ∈ c'.leaves)) ∨
               ((∃ c ∈ p.2, b ∈ c.leaves) ∧
                  (a = zbot ∨ ∃ p' ∈ (heavySpine t).1, p.1 < p'.1 ∧
                    ∃ c' ∈ p'.2, a ∈ c'.leaves))))))
  | .leaf a, _ => by
    refine ⟨a, by simp [heavySpine], by simp [LeafTree.leaves],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [heavySpine, LeafTree.leaves, LeafTree.splitsAt_leaf_iff]
  | .node d cs, ht => by
    simp only [LeafTree.valid_node_iff] at ht
    rcases ht with ⟨hlen, hval, hpw, hdep⟩
    have hcs_ne : cs ≠ [] := by intro h; simp [h] at hlen
    obtain ⟨h, ls, hpick, hmax, hperm⟩ := pickHeavy_spec cs hcs_ne
    have hh_mem : h ∈ cs := hperm.subset (List.mem_cons_self ..)
    have hls_sub : ∀ c ∈ ls, c ∈ cs := fun c hc => hperm.subset (List.mem_cons_of_mem _ hc)
    have hh_val : h.Valid := hval h hh_mem
    have hcard_tot : (LeafTree.node d cs).leaves.card =
        h.leaves.card + (ls.map (fun c => c.leaves.card)).sum := by
      simp only [LeafTree.leaves_node]
      rw [card_foldr_union_of_pairwise hpw]
      have hpm : ((h :: ls).map (fun c => c.leaves.card)).Perm (cs.map (fun c => c.leaves.card)) :=
        hperm.map _
      simpa using hpm.sum_eq.symm
    -- Pairwise disjointness transfers across permutations!
    have hpw_hls : (h :: ls).Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves) :=
      (hperm.pairwise_iff (fun {_ _} hd => hd.symm)).mpr hpw
    rw [List.pairwise_cons] at hpw_hls
    rcases hpw_hls with ⟨hh_disj_ls, hpw_ls⟩
    obtain ⟨zbot, hzbot_eq, hzbot_h, hrec_light, hrec_pw_d, hrec_dep, hrec_mem, hrec_not_zbot,
      hrec_pw_c, hrec_pw_p, hrec_gt, hrec_split⟩ := heavySpine_spec h hh_val
    have hsp_eq : heavySpine (.node d cs) = ((d, ls) :: (heavySpine h).1, some zbot) := by
      conv_lhs => unfold heavySpine
      split
      · rename_i hnone
        rw [hpick] at hnone
        cases hnone
      · rename_i h' ls' hsome
        rw [hpick] at hsome
        cases hsome
        exact Prod.ext rfl hzbot_eq
    have hd_lt_rec : ∀ p ∈ (heavySpine h).1, d < p.1 := hrec_gt d (hdep h hh_mem)
    have hmem_node : ∀ z, z ∈ (LeafTree.node d cs).leaves ↔
        z ∈ h.leaves ∨ ∃ c ∈ ls, z ∈ c.leaves := by
      intro z
      simp only [LeafTree.leaves_node, mem_foldr_union_iff]
      constructor
      · rintro ⟨c, hc, hz⟩
        rcases List.mem_cons.mp (hperm.symm.subset hc) with rfl | hcl
        · exact Or.inl hz
        · exact Or.inr ⟨c, hcl, hz⟩
      · rintro (hz | ⟨c, hc, hz⟩)
        · exact ⟨h, hh_mem, hz⟩
        · exact ⟨c, hls_sub c hc, hz⟩
    have hh_le_tot : h.leaves.card ≤ (LeafTree.node d cs).leaves.card := by omega
    refine ⟨zbot, by rw [hsp_eq], (hmem_node zbot).mpr (Or.inl hzbot_h), ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [hsp_eq]
      intro p hp c hc
      rcases List.mem_cons.mp hp with rfl | hp'
      · refine ⟨hval c (hls_sub c hc), ?_⟩
        have hcle : c.leaves.card ≤ h.leaves.card := hmax c hc
        have hcsum : c.leaves.card ≤ (ls.map (fun x => x.leaves.card)).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hc)
        omega
      · obtain ⟨hcval, hcle⟩ := hrec_light p hp' c hc
        exact ⟨hcval, le_trans hcle hh_le_tot⟩
    · rw [hsp_eq, List.pairwise_cons]
      exact ⟨fun p hp => hd_lt_rec p hp, hrec_pw_d⟩
    · rw [hsp_eq]
      intro p hp c hc dn csn heq
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hdep c (hls_sub c hc) dn csn heq
      · exact hrec_dep p hp' c hc dn csn heq
    · rw [hsp_eq]
      intro z
      rw [hmem_node, hrec_mem]
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | ⟨p, hp, c, hc, hz⟩) | ⟨c, hc, hz⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨p, Or.inr hp, c, hc, hz⟩
        · exact Or.inr ⟨(d, ls), Or.inl rfl, c, hc, hz⟩
      · rintro (rfl | ⟨p, rfl | hp, c, hc, hz⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨c, hc, hz⟩
        · exact Or.inl (Or.inr ⟨p, hp, c, hc, hz⟩)
    · rw [hsp_eq]
      intro p hp c hc
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Finset.disjoint_left.mp (hh_disj_ls c hc) hzbot_h
      · exact hrec_not_zbot p hp' c hc
    · rw [hsp_eq]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hpw_ls
      · exact hrec_pw_c p hp'
    · rw [hsp_eq, List.pairwise_cons]
      refine ⟨fun p hp c₁ hc₁ c₂ hc₂ => ?_, hrec_pw_p⟩
      have hsub2 : c₂.leaves ⊆ h.leaves := fun z hz =>
        (hrec_mem z).mpr (Or.inr ⟨p, hp, c₂, hc₂, hz⟩)
      exact Disjoint.mono_right hsub2 (hh_disj_ls c₁ hc₁).symm
    · rw [hsp_eq]
      intro d₀ hd₀ p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hd₀ d cs rfl
      · exact lt_trans (hd₀ d cs rfl) (hd_lt_rec p hp')
    · rw [hsp_eq]
      intro a b dep ha hb hab
      rw [LeafTree.splitsAt_node_iff]
      simp only [List.mem_cons]
      constructor
      · rintro (⟨rfl, c₁, hc₁, c₂, hc₂, hdisj, ha₁, hb₂⟩ | ⟨c, hc, hs⟩)
        · right
          rcases List.mem_cons.mp (hperm.symm.subset hc₁) with rfl | hc₁l <;>
          rcases List.mem_cons.mp (hperm.symm.subset hc₂) with rfl | hc₂l
          · exact absurd ha₁ (Finset.disjoint_left.mp hdisj ha₁)
          · refine ⟨(d, ls), Or.inl rfl, rfl, Or.inr (Or.inr ⟨⟨c₂, hc₂l, hb₂⟩, ?_⟩)⟩
            rcases (hrec_mem a).mp ha₁ with rfl | ⟨p', hp', c', hc', ha'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨p', Or.inr hp', hd_lt_rec p' hp', c', hc', ha'⟩
          · refine ⟨(d, ls), Or.inl rfl, rfl, Or.inr (Or.inl ⟨⟨c₁, hc₁l, ha₁⟩, ?_⟩)⟩
            rcases (hrec_mem b).mp hb₂ with rfl | ⟨p', hp', c', hc', hb'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨p', Or.inr hp', hd_lt_rec p' hp', c', hc', hb'⟩
          · exact ⟨(d, ls), Or.inl rfl, rfl, Or.inl ⟨c₁, hc₁l, c₂, hc₂l, hdisj, ha₁, hb₂⟩⟩
        · rcases List.mem_cons.mp (hperm.symm.subset hc) with rfl | hcl
          · obtain ⟨ha_h, hb_h, _⟩ := LeafTree.splitsAt_mem hs
            rcases (hrec_split a b dep ha_h hb_h hab).mp hs with
                ⟨p, hp, c', hc', ha', hb', hs'⟩ | ⟨p, hp, hpeq, hcases⟩
            · exact Or.inl ⟨p, Or.inr hp, c', hc', ha', hb', hs'⟩
            · right
              refine ⟨p, Or.inr hp, hpeq, ?_⟩
              rcases hcases with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
              · exact Or.inl h1
              · refine Or.inr (Or.inl ⟨h2a, ?_⟩)
                rcases h2b with rfl | ⟨p', hp', hlt, hc'⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨p', Or.inr hp', hlt, hc'⟩
              · refine Or.inr (Or.inr ⟨h3a, ?_⟩)
                rcases h3b with rfl | ⟨p', hp', hlt, hc'⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨p', Or.inr hp', hlt, hc'⟩
          · obtain ⟨ha_c, hb_c, _⟩ := LeafTree.splitsAt_mem hs
            exact Or.inl ⟨(d, ls), Or.inl rfl, c, hcl, ha_c, hb_c, hs⟩
      · rintro (⟨p, rfl | hp, c, hc, ha', hb', hs⟩ | ⟨p, rfl | hp, hpeq, hcases⟩)
        · exact Or.inr ⟨c, hls_sub c hc, hs⟩
        · have ha_h : a ∈ h.leaves := (hrec_mem a).mpr (Or.inr ⟨p, hp, c, hc, ha'⟩)
          have hb_h : b ∈ h.leaves := (hrec_mem b).mpr (Or.inr ⟨p, hp, c, hc, hb'⟩)
          exact Or.inr ⟨h, hh_mem,
            (hrec_split a b dep ha_h hb_h hab).mpr (Or.inl ⟨p, hp, c, hc, ha', hb', hs⟩)⟩
        · left
          rcases hcases with ⟨c₁, hc₁, c₂, hc₂, hdisj, ha₁, hb₂⟩ |
            ⟨⟨c₁, hc₁, ha₁⟩, hb_rest⟩ | ⟨⟨c₂, hc₂, hb₂⟩, ha_rest⟩
          · exact ⟨hpeq, c₁, hls_sub c₁ hc₁, c₂, hls_sub c₂ hc₂, hdisj, ha₁, hb₂⟩
          · have hb_h : b ∈ h.leaves := by
              rcases hb_rest with rfl | ⟨p', rfl | hp', hlt, c', hc', hb'⟩
              · exact hzbot_h
              · omega
              · exact (hrec_mem b).mpr (Or.inr ⟨p', hp', c', hc', hb'⟩)
            exact ⟨hpeq, c₁, hls_sub c₁ hc₁, h, hh_mem, (hh_disj_ls c₁ hc₁).symm, ha₁, hb_h⟩
          · have ha_h : a ∈ h.leaves := by
              rcases ha_rest with rfl | ⟨p', rfl | hp', hlt, c', hc', ha'⟩
              · exact hzbot_h
              · omega
              · exact (hrec_mem a).mpr (Or.inr ⟨p', hp', c', hc', ha'⟩)
            exact ⟨hpeq, h, hh_mem, c₂, hls_sub c₂ hc₂, hh_disj_ls c₂ hc₂, ha_h, hb₂⟩
        · have hmem_h_of : ∀ z, (z = zbot ∨ ∃ p', (p' = (d, ls) ∨ p' ∈ (heavySpine h).1) ∧
              p.1 < p'.1 ∧ ∃ c' ∈ p'.2, z ∈ c'.leaves) → z ∈ h.leaves := by
            intro z hz
            rcases hz with rfl | ⟨p', rfl | hp', hlt, c', hc', hz'⟩
            · exact hzbot_h
            · have := hd_lt_rec p hp; omega
            · exact (hrec_mem z).mpr (Or.inr ⟨p', hp', c', hc', hz'⟩)
          have hmem_h_sub : ∀ z, (∃ c ∈ p.2, z ∈ c.leaves) → z ∈ h.leaves := by
            rintro z ⟨c, hc, hz⟩
            exact (hrec_mem z).mpr (Or.inr ⟨p, hp, c, hc, hz⟩)
          have ha_h : a ∈ h.leaves := by
            rcases hcases with ⟨c₁, hc₁, _, _, _, ha₁, _⟩ | ⟨ha1, _⟩ | ⟨_, ha2⟩
            · exact hmem_h_sub a ⟨c₁, hc₁, ha₁⟩
            · exact hmem_h_sub a ha1
            · exact hmem_h_of a ha2
          have hb_h : b ∈ h.leaves := by
            rcases hcases with ⟨_, _, c₂, hc₂, _, _, hb₂⟩ | ⟨_, hb2⟩ | ⟨hb1, _⟩
            · exact hmem_h_sub b ⟨c₂, hc₂, hb₂⟩
            · exact hmem_h_of b hb2
            · exact hmem_h_sub b hb1
          refine Or.inr ⟨h, hh_mem, (hrec_split a b dep ha_h hb_h hab).mpr (Or.inr ⟨p, hp, hpeq,
            ?_⟩)⟩
          rcases hcases with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
          · exact Or.inl h1
          · refine Or.inr (Or.inl ⟨h2a, ?_⟩)
            rcases h2b with rfl | ⟨p', rfl | hp', hlt, hc'⟩
            · exact Or.inl rfl
            · have := hd_lt_rec p hp; omega
            · exact Or.inr ⟨p', hp', hlt, hc'⟩
          · refine Or.inr (Or.inr ⟨h3a, ?_⟩)
            rcases h3b with rfl | ⟨p', rfl | hp', hlt, hc'⟩
            · exact Or.inl rfl
            · have := hd_lt_rec p hp; omega
            · exact Or.inr ⟨p', hp', hlt, hc'⟩

/-- Predicate stating that leaf `r` triggers a `treeEvents` record event at the internal node of
depth `dep` in `t`. -/
private def IsNodeEvent {n : ℕ} : LeafTree (Fin n) → (Fin n → ℕ) → Fin n → ℕ → Prop
  | .leaf _, _, _, _ => False
  | .node d cs, x, r, dep =>
      (d = dep ∧ ∃ c ∈ cs, r ∈ c.leaves ∧
        (c.leaves.filter (· < r)).sup x < ((LeafTree.node d cs).leaves.filter (· < r)).sup x ∧
        ((LeafTree.node d cs).leaves.filter (· < r)).sup x < x r) ∨
      (∃ c : { c // c ∈ cs }, IsNodeEvent c.1 x r dep)
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hlt := List.sizeOf_lt_of_mem c.2
  omega

private lemma isNodeEvent_leaf_iff {n : ℕ} (a : Fin n) (x : Fin n → ℕ) (r : Fin n) (dep : ℕ) :
    IsNodeEvent (.leaf a) x r dep ↔ False := by
  simp [IsNodeEvent]

private lemma isNodeEvent_node_iff {n : ℕ} (d : ℕ) (cs : List (LeafTree (Fin n)))
    (x : Fin n → ℕ) (r : Fin n) (dep : ℕ) :
    IsNodeEvent (.node d cs) x r dep ↔
      (d = dep ∧ ∃ c ∈ cs, r ∈ c.leaves ∧
        (c.leaves.filter (· < r)).sup x < ((LeafTree.node d cs).leaves.filter (· < r)).sup x ∧
        ((LeafTree.node d cs).leaves.filter (· < r)).sup x < x r) ∨
      (∃ c ∈ cs, IsNodeEvent c x r dep) := by
  conv_lhs => unfold IsNodeEvent
  simp only [Subtype.exists, exists_prop]

private lemma isNodeEvent_depth_gt {n : ℕ} {x : Fin n → ℕ} {r : Fin n} :
    ∀ {t : LeafTree (Fin n)}, t.Valid → ∀ {d₀ dep : ℕ},
      (∀ dn csn, t = .node dn csn → d₀ < dn) → IsNodeEvent t x r dep → d₀ < dep
  | .leaf _, _, _, _, _, hev => by rw [isNodeEvent_leaf_iff] at hev; exact hev.elim
  | .node dn csn, ht, d₀, dep, hgt, hev => by
    simp only [LeafTree.valid_node_iff] at ht
    rcases ht with ⟨_, hval, _, hdep⟩
    have hdlt : d₀ < dn := hgt dn csn rfl
    rw [isNodeEvent_node_iff] at hev
    rcases hev with ⟨rfl, _⟩ | ⟨c, hc, hsub⟩
    · exact hdlt
    · exact lt_trans hdlt (isNodeEvent_depth_gt (hval c hc) (hdep c hc) hsub)

private lemma isNodeEvent_mem {n : ℕ} {x : Fin n → ℕ} {r : Fin n} {dep : ℕ} :
    ∀ {t : LeafTree (Fin n)}, IsNodeEvent t x r dep → r ∈ t.leaves
  | .leaf _, h => by rw [isNodeEvent_leaf_iff] at h; exact h.elim
  | .node _ cs, h => by
    rw [isNodeEvent_node_iff] at h
    rcases h with ⟨_, c, hc, hr, _, _⟩ | ⟨c, hc, hsub⟩
    · rw [LeafTree.leaves]; exact mem_foldr_union_iff.mpr ⟨c, hc, hr⟩
    · rw [LeafTree.leaves]; exact mem_foldr_union_iff.mpr ⟨c, hc, isNodeEvent_mem hsub⟩

private lemma sum_card_isNodeEvent_le_treeEvents {n : ℕ} (x : Fin n → ℕ) (maxD : ℕ) :
    ∀ (t : LeafTree (Fin n)), t.Valid →
      (∑ r ∈ t.leaves, by
        classical
        exact ((Finset.range (maxD + 1)).filter (fun b => IsNodeEvent t x r b)).card) ≤
      treeEvents t x
  | .leaf a, _ => by
    classical
    simp [LeafTree.leaves, isNodeEvent_leaf_iff, treeEvents]
  | .node d cs, ht => by
    classical
    simp only [LeafTree.valid_node_iff] at ht
    rcases ht with ⟨hlen, hval, hpw, hdep⟩
    simp only [treeEvents, LeafTree.leaves]
    -- Split sum over cs.foldr (∪) ∅ into sum over each child c ∈ cs!
    have hsum_fold : ∀ (l : List (LeafTree (Fin n))),
        l.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves) →
        ∀ (f : Fin n → ℕ),
        (∑ r ∈ l.foldr (fun c acc => c.leaves ∪ acc) ∅, f r) =
          (l.map (fun c => ∑ r ∈ c.leaves, f r)).sum := by
      intro l hpl f
      induction l with
      | nil => simp
      | cons c rest ih =>
        rw [List.pairwise_cons] at hpl
        rcases hpl with ⟨hd, hpr⟩
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        have hdj : Disjoint c.leaves (rest.foldr (fun c' acc => c'.leaves ∪ acc) ∅) := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          rcases mem_foldr_union_iff.mp h2 with ⟨c', hc', hz'⟩
          exact Finset.disjoint_left.mp (hd c' hc') h1 hz'
        rw [Finset.sum_union hdj, ih hpr]
    rw [hsum_fold cs hpw]
    -- For each c ∈ cs and r ∈ c.leaves, IsNodeEvent (.node d cs) x r b splits into b = d (if root
    -- triggers for r in c) OR IsNodeEvent c x r b (with b > d)!
    set allL : Finset (Fin n) := cs.foldr (fun (c' : LeafTree (Fin n)) acc => c'.leaves ∪ acc) ∅
    have hchild_le : ∀ c ∈ cs,
        (∑ r ∈ c.leaves,
          ((Finset.range (maxD + 1)).filter (fun b => IsNodeEvent (.node d cs) x r b)).card) ≤
        (c.leaves.filter (fun r =>
          (c.leaves.filter (· < r)).sup x < (allL.filter (· < r)).sup x ∧
          (allL.filter (· < r)).sup x < x r)).card +
        treeEvents c x := by
      intro c hc
      have hdisj_other : ∀ c' ∈ cs, c' ≠ c → Disjoint c.leaves c'.leaves := by
        intro c' hc' hne
        rcases List.pairwise_iff_getElem.mp hpw with hget
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
        have hij : i ≠ j := by rintro rfl; exact hne rfl
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hget i j hi hj hlt
        · exact (hget j i hj hi hgt).symm
      have hper_r : ∀ r ∈ c.leaves,
          ((Finset.range (maxD + 1)).filter (fun b => IsNodeEvent (.node d cs) x r b)).card ≤
          (if (c.leaves.filter (· < r)).sup x < (allL.filter (· < r)).sup x ∧
              (allL.filter (· < r)).sup x < x r
            then 1 else 0) +
          ((Finset.range (maxD + 1)).filter (fun b => IsNodeEvent c x r b)).card := by
        intro r hr
        by_cases htrig : (c.leaves.filter (· < r)).sup x < (allL.filter (· < r)).sup x ∧
            (allL.filter (· < r)).sup x < x r
        · simp only [htrig]
          have hsub : (Finset.range (maxD + 1)).filter (fun b => IsNodeEvent (.node d cs) x r b) ⊆
              insert d ((Finset.range (maxD + 1)).filter (fun b => IsNodeEvent c x r b)) := by
            intro b hb
            rcases Finset.mem_filter.mp hb with ⟨hbr, hbev⟩
            rw [Finset.mem_insert]
            rw [isNodeEvent_node_iff] at hbev
            rcases hbev with ⟨rfl, _⟩ | ⟨c', hc', hsub'⟩
            · exact Or.inl rfl
            · have hceq : c' = c := by
                by_contra hne
                exact Finset.disjoint_left.mp (hdisj_other c' hc' hne) hr (isNodeEvent_mem hsub')
              subst hceq
              exact Or.inr (Finset.mem_filter.mpr ⟨hbr, hsub'⟩)
          calc
            _ ≤ (insert d ((Finset.range (maxD + 1)).filter
                  (fun b => IsNodeEvent c x r b))).card := Finset.card_le_card hsub
            _ ≤ 1 + ((Finset.range (maxD + 1)).filter (fun b => IsNodeEvent c x r b)).card := by
                have := Finset.card_insert_le d ((Finset.range (maxD + 1)).filter
                  (fun b => IsNodeEvent c x r b))
                omega
        · simp only [htrig, ↓reduceIte, zero_add]
          apply Finset.card_le_card
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbr, hbev⟩
          rw [Finset.mem_filter]
          refine ⟨hbr, ?_⟩
          rw [isNodeEvent_node_iff] at hbev
          rcases hbev with ⟨_, c', hc', hrc', h1, h2⟩ | ⟨c', hc', hsub'⟩
          · have hceq : c' = c := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj_other c' hc' hne) hr hrc'
            subst hceq
            rw [LeafTree.leaves_node] at h1 h2
            exact absurd ⟨h1, h2⟩ htrig
          · have hceq : c' = c := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj_other c' hc' hne) hr (isNodeEvent_mem hsub')
            subst hceq
            exact hsub'
      calc
        _ ≤ ∑ r ∈ c.leaves,
            ((if (c.leaves.filter (· < r)).sup x < (allL.filter (· < r)).sup x ∧
                (allL.filter (· < r)).sup x < x r
              then 1 else 0) +
            ((Finset.range (maxD + 1)).filter (fun b => IsNodeEvent c x r b)).card) :=
          Finset.sum_le_sum hper_r
        _ = (c.leaves.filter (fun r =>
              (c.leaves.filter (· < r)).sup x < (allL.filter (· < r)).sup x ∧
              (allL.filter (· < r)).sup x < x r)).card +
            ∑ r ∈ c.leaves, ((Finset.range (maxD +
              1)).filter (fun b => IsNodeEvent c x r b)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
        _ ≤ _ := Nat.add_le_add_left (sum_card_isNodeEvent_le_treeEvents x maxD c (hval c hc)) _
    -- Sum hchild_le over cs!
    rw [nodeEventCount_eq_sum]
    have hsum_cs : ∀ (l : List (LeafTree (Fin n))),
        (∀ c ∈ l,
          (∑ r ∈ c.leaves,
            ((Finset.range (maxD + 1)).filter (fun b => IsNodeEvent (.node d cs) x r b)).card) ≤
          (c.leaves.filter (fun r =>
            (c.leaves.filter (· < r)).sup x < (allL.filter (· < r)).sup x ∧
            (allL.filter (· < r)).sup x < x r)).card + treeEvents c x) →
        (l.map (fun c => ∑ r ∈ c.leaves,
          ((Finset.range (maxD + 1)).filter (fun b => IsNodeEvent (.node d cs) x r b)).card)).sum ≤
        (l.map (fun c =>
          (c.leaves.filter (fun r =>
            (c.leaves.filter (· < r)).sup x < (allL.filter (· < r)).sup x ∧
            (allL.filter (· < r)).sup x < x r)).card)).sum +
        (l.map (fun c => treeEvents c x)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons c rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hl c (List.mem_cons_self ..)
        have h2 := ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))
        omega
    exact hsum_cs cs hchild_le

/-- Helper: `SplitsAt` is preserved by `LeafTree.restrict` when both leaves satisfy `P`. -/
private lemma LeafTree.restrict_splitsAt_iff [DecidableEq ι] (P : ι → Bool) :
    ∀ {t t' : LeafTree ι}, t.Valid → t.restrict P = some t' →
      ∀ {a b : ι} {dep : ℕ}, a ∈ t'.leaves → b ∈ t'.leaves →
        (t'.SplitsAt a b dep ↔ t.SplitsAt a b dep)
  | .leaf x, t', _, hres, a, b, dep, ha, hb => by
    rw [LeafTree.restrict_leaf] at hres
    cases hP : P x with
    | true =>
      simp only [hP, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      simp [LeafTree.splitsAt_leaf_iff]
    | false =>
      simp only [hP, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hres
  | .node d cs, t', ht, hres, a, b, dep, ha, hb => by
    simp only [LeafTree.valid_node_iff] at ht
    rcases ht with ⟨hlen, hval, hpw, hdep⟩
    have hdisj_cs : ∀ {c₁ c₂ : LeafTree ι}, c₁ ∈ cs → c₂ ∈ cs → c₁ ≠ c₂ →
        Disjoint c₁.leaves c₂.leaves := by
      intro c₁ c₂ hc₁ hc₂ hne
      rcases List.pairwise_iff_getElem.mp hpw with hget
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hc₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hc₂
      have hij : i₁ ≠ i₂ := by rintro rfl; exact hne rfl
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hget i₁ i₂ hi₁ hi₂ hlt
      · exact (hget i₂ i₁ hi₂ hi₁ hgt).symm
    have hmem_filt : ∀ {c' : LeafTree ι}, c' ∈ cs.filterMap (LeafTree.restrict P) →
        ∃ c ∈ cs, c.restrict P = some c' ∧ c'.leaves = c.leaves.filter (fun z => P z = true) := by
      intro c' hc'
      rcases List.mem_filterMap.mp hc' with ⟨c, hc, hrc⟩
      rcases LeafTree.restrict_spec P c (hval c hc) with ⟨hn, _⟩ | ⟨c'', hs, _, hl, _⟩
      · rw [hn] at hrc; cases hrc
      · rw [hs] at hrc; cases hrc
        exact ⟨c, hc, hs, hl⟩
    rw [LeafTree.restrict_node] at hres
    cases hcs' : cs.filterMap (LeafTree.restrict P) with
    | nil => rw [hcs'] at hres; cases hres
    | cons c₁ rest =>
      cases rest with
      | nil =>
        rw [hcs'] at hres; cases hres
        obtain ⟨c, hc, hrc, hl⟩ := hmem_filt (by rw [hcs']; exact List.mem_cons_self ..)
        rw [LeafTree.restrict_splitsAt_iff P (hval c hc) hrc ha hb, LeafTree.splitsAt_node_iff]
        have ha_c : a ∈ c.leaves := (Finset.mem_filter.mp (hl ▸ ha)).1
        have hb_c : b ∈ c.leaves := (Finset.mem_filter.mp (hl ▸ hb)).1
        constructor
        · intro h; exact Or.inr ⟨c, hc, h⟩
        · rintro (⟨_, c₁', hc₁', c₂', hc₂', hdj, ha₁, hb₂⟩ | ⟨c₀, hc₀, hs₀⟩)
          · have e1 : c₁' = c := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj_cs hc₁' hc hne) ha₁ ha_c
            have e2 : c₂' = c := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj_cs hc₂' hc hne) hb₂ hb_c
            subst e1 e2
            exact absurd ha₁ (Finset.disjoint_left.mp hdj ha₁)
          · obtain ⟨ha₀, _, _⟩ := LeafTree.splitsAt_mem hs₀
            have e0 : c₀ = c := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj_cs hc₀ hc hne) ha₀ ha_c
            subst e0; exact hs₀
      | cons c₂ rest₂ =>
        rw [hcs'] at hres; cases hres
        rw [LeafTree.splitsAt_node_iff, LeafTree.splitsAt_node_iff]
        constructor
        · rintro (⟨rfl, x₁, hx₁, x₂, hx₂, hdj, ha₁, hb₂⟩ | ⟨x, hx, hs⟩)
          · obtain ⟨c₁', hc₁', hrc₁, hl₁⟩ := hmem_filt (by rw [hcs']; exact hx₁)
            obtain ⟨c₂', hc₂', hrc₂, hl₂⟩ := hmem_filt (by rw [hcs']; exact hx₂)
            have ha₁' : a ∈ c₁'.leaves := (Finset.mem_filter.mp (hl₁ ▸ ha₁)).1
            have hb₂' : b ∈ c₂'.leaves := (Finset.mem_filter.mp (hl₂ ▸ hb₂)).1
            have hne' : c₁' ≠ c₂' := by
              rintro rfl
              rw [hrc₁] at hrc₂; cases hrc₂
              exact Finset.disjoint_left.mp hdj ha₁ ha₁
            exact Or.inl ⟨rfl, c₁', hc₁', c₂', hc₂', hdisj_cs hc₁' hc₂' hne', ha₁', hb₂'⟩
          · obtain ⟨c', hc', hrc', _⟩ := hmem_filt (by rw [hcs']; exact hx)
            obtain ⟨ha', hb', _⟩ := LeafTree.splitsAt_mem hs
            exact Or.inr ⟨c', hc',
              (LeafTree.restrict_splitsAt_iff P (hval c' hc') hrc' ha' hb').mp hs⟩
        · rintro (⟨rfl, c₁', hc₁', c₂', hc₂', hdj, ha₁, hb₂⟩ | ⟨c', hc', hs⟩)
          · rw [LeafTree.leaves_node] at ha hb
            have hPa : P a = true := by
              rcases mem_foldr_union_iff.mp ha with ⟨x, hx, hax⟩
              obtain ⟨cx, _, _, hlx⟩ := hmem_filt (by rw [hcs']; exact hx)
              rw [hlx] at hax
              exact (Finset.mem_filter.mp hax).2
            have hPb : P b = true := by
              rcases mem_foldr_union_iff.mp hb with ⟨x, hx, hbx⟩
              obtain ⟨cx, _, _, hlx⟩ := hmem_filt (by rw [hcs']; exact hx)
              rw [hlx] at hbx
              exact (Finset.mem_filter.mp hbx).2
            rcases LeafTree.restrict_spec P c₁' (hval c₁' hc₁') with
                ⟨_, hemp⟩ | ⟨x₁, hrx₁, _, hl₁, _⟩
            · have hm : a ∈ c₁'.leaves.filter (fun z => P z = true) :=
                Finset.mem_filter.mpr ⟨ha₁, hPa⟩
              rw [hemp] at hm; exact absurd hm (Finset.notMem_empty _)
            rcases LeafTree.restrict_spec P c₂' (hval c₂' hc₂') with
                ⟨_, hemp⟩ | ⟨x₂, hrx₂, _, hl₂, _⟩
            · have hm : b ∈ c₂'.leaves.filter (fun z => P z = true) :=
                Finset.mem_filter.mpr ⟨hb₂, hPb⟩
              rw [hemp] at hm; exact absurd hm (Finset.notMem_empty _)
            have hx₁ : x₁ ∈ c₁ :: c₂ :: rest₂ := by
              rw [← hcs']; exact List.mem_filterMap.mpr ⟨c₁', hc₁', hrx₁⟩
            have hx₂ : x₂ ∈ c₁ :: c₂ :: rest₂ := by
              rw [← hcs']; exact List.mem_filterMap.mpr ⟨c₂', hc₂', hrx₂⟩
            have hdj' : Disjoint x₁.leaves x₂.leaves := by
              rw [hl₁, hl₂]; exact Finset.disjoint_filter_filter hdj
            exact Or.inl ⟨rfl, x₁, hx₁, x₂, hx₂, hdj',
              by rw [hl₁]; exact Finset.mem_filter.mpr ⟨ha₁, hPa⟩,
              by rw [hl₂]; exact Finset.mem_filter.mpr ⟨hb₂, hPb⟩⟩
          · rw [LeafTree.leaves_node] at ha hb
            obtain ⟨ha', hb', _⟩ := LeafTree.splitsAt_mem hs
            have hPa : P a = true := by
              rcases mem_foldr_union_iff.mp ha with ⟨x, hx, hax⟩
              obtain ⟨cx, _, _, hlx⟩ := hmem_filt (by rw [hcs']; exact hx)
              rw [hlx] at hax
              exact (Finset.mem_filter.mp hax).2
            have hPb : P b = true := by
              rcases mem_foldr_union_iff.mp hb with ⟨x, hx, hbx⟩
              obtain ⟨cx, _, _, hlx⟩ := hmem_filt (by rw [hcs']; exact hx)
              rw [hlx] at hbx
              exact (Finset.mem_filter.mp hbx).2
            rcases LeafTree.restrict_spec P c' (hval c' hc') with
                ⟨_, hemp⟩ | ⟨x, hrx, _, hlx, _⟩
            · have hm : a ∈ c'.leaves.filter (fun z => P z = true) :=
                Finset.mem_filter.mpr ⟨ha', hPa⟩
              rw [hemp] at hm; exact absurd hm (Finset.notMem_empty _)
            have hx : x ∈ c₁ :: c₂ :: rest₂ := by
              rw [← hcs']; exact List.mem_filterMap.mpr ⟨c', hc', hrx⟩
            have ha_x : a ∈ x.leaves := by rw [hlx]; exact Finset.mem_filter.mpr ⟨ha', hPa⟩
            have hb_x : b ∈ x.leaves := by rw [hlx]; exact Finset.mem_filter.mpr ⟨hb', hPb⟩
            exact Or.inr ⟨x, hx,
              (LeafTree.restrict_splitsAt_iff P (hval c' hc') hrx ha_x hb_x).mpr hs⟩

/-- Helper: if `t.SplitsAt y r b` and `y' ∈ t.leaves`, then `t.SplitsAt y' r b'` at some depth
`b'`, and if `y'` lies in the same subtree of the node at depth `b` as `r`, then `b' > b`;
if `y'` lies in the node at depth `b`, then `b' ≥ b`. -/
lemma LeafTree.exists_splitsAt [DecidableEq ι] :
    ∀ {t : LeafTree ι}, t.Valid → ∀ {a b : ι}, a ∈ t.leaves → b ∈ t.leaves → a ≠ b →
      ∃ d, t.SplitsAt a b d
  | .leaf x, _, a, b, ha, hb, hab => by
    simp only [LeafTree.leaves, Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | .node d cs, ht, a, b, ha, hb, hab => by
    simp only [LeafTree.valid_node_iff] at ht
    rcases ht with ⟨_, hval, hpw, _⟩
    rw [LeafTree.leaves] at ha hb
    rcases mem_foldr_union_iff.mp ha with ⟨c₁, hc₁, ha₁⟩
    rcases mem_foldr_union_iff.mp hb with ⟨c₂, hc₂, hb₂⟩
    by_cases hceq : c₁ = c₂
    · subst hceq
      obtain ⟨dep, hs⟩ := LeafTree.exists_splitsAt (hval c₁ hc₁) ha₁ hb₂ hab
      exact ⟨dep, (LeafTree.splitsAt_node_iff ..).mpr (Or.inr ⟨c₁, hc₁, hs⟩)⟩
    · have hdj : Disjoint c₁.leaves c₂.leaves := by
        rcases List.pairwise_iff_getElem.mp hpw with hget
        obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hc₁
        obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hc₂
        have hij : i₁ ≠ i₂ := by rintro rfl; exact hceq rfl
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hget i₁ i₂ hi₁ hi₂ hlt
        · exact (hget i₂ i₁ hi₂ hi₁ hgt).symm
      exact ⟨d, (LeafTree.splitsAt_node_iff ..).mpr (Or.inl ⟨rfl, c₁, hc₁, c₂, hc₂, hdj, ha₁, hb₂⟩)⟩

private lemma LeafTree.splitsAt_symm [DecidableEq ι] :
    ∀ {t : LeafTree ι} {a b : ι} {d : ℕ}, t.SplitsAt a b d → t.SplitsAt b a d
  | .leaf _, _, _, _, h => by rw [LeafTree.splitsAt_leaf_iff] at h; exact h.elim
  | .node _ cs, _, _, _, h => by
    rw [LeafTree.splitsAt_node_iff] at h ⊢
    rcases h with ⟨rfl, c₁, hc₁, c₂, hc₂, hdj, ha, hb⟩ | ⟨c, hc, hs⟩
    · exact Or.inl ⟨rfl, c₂, hc₂, c₁, hc₁, hdj.symm, hb, ha⟩
    · exact Or.inr ⟨c, hc, LeafTree.splitsAt_symm hs⟩

/-- Key bridge from a spine-split Pareto pair `(a, b)` with `spineDepth y < spineDepth r` to
`IsNodeEvent t₂' x r b`. -/
private lemma isNodeEvent_of_pareto_split {n : ℕ} (x : Fin n → ℕ) {y r : Fin n} {b : ℕ}
    (hy : y < r) (hxyr : x y < x r) (hxy_pos : 1 ≤ x y) :
    ∀ {t : LeafTree (Fin n)}, t.Valid → t.SplitsAt y r b →
    (∀ y' ∈ t.leaves, y' < r → ∀ b', t.SplitsAt y' r b' → b ≤ b' → x y' ≤ x y) →
    (∀ y' ∈ t.leaves, y' < r → ∀ b', t.SplitsAt y' r b' → b < b' → x y' < x y) →
    IsNodeEvent t x r b
  | .leaf _, _, hsplit, _, _ => by rw [LeafTree.splitsAt_leaf_iff] at hsplit; exact hsplit.elim
  | .node d cs, ht, hsplit, hdom_node, hdom_child => by
    have ht_orig : (LeafTree.node d cs).Valid := ht
    simp only [LeafTree.valid_node_iff] at ht
    rcases ht with ⟨hlen, hval, hpw, hdep⟩
    rw [LeafTree.splitsAt_node_iff] at hsplit
    rw [isNodeEvent_node_iff]
    rcases hsplit with ⟨rfl, c₁, hc₁, c₂, hc₂, hdj, hy₁, hr₂⟩ | ⟨c, hc, hsub⟩
    · left
      refine ⟨rfl, c₂, hc₂, hr₂, ?_, ?_⟩
      · have hle_y : x y ≤ ((LeafTree.node d cs).leaves.filter (· < r)).sup x :=
          Finset.le_sup (f := x)
            (Finset.mem_filter.mpr
              ⟨by rw [LeafTree.leaves_node]; exact mem_foldr_union_iff.mpr ⟨c₁, hc₁, hy₁⟩, hy⟩)
        have hlt_c2 : (c₂.leaves.filter (· < r)).sup x < x y := by
          by_cases hemp : (c₂.leaves.filter (· < r)) = ∅
          · rw [hemp, Finset.sup_empty]
            change 0 < x y
            omega
          · obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup _
              (Finset.nonempty_iff_ne_empty.mpr hemp) x
            rw [hmax]
            rcases Finset.mem_filter.mp hj with ⟨hjc, hjr⟩
            have hjne : j ≠ r := ne_of_lt hjr
            obtain ⟨b', hsb'⟩ := LeafTree.exists_splitsAt (hval c₂ hc₂) hjc hr₂ hjne
            have hbgt : d < b' :=
              LeafTree.splitsAt_depth_gt (hval c₂ hc₂) (hdep c₂ hc₂) hsb'
            exact hdom_child j
              (by rw [LeafTree.leaves_node]; exact mem_foldr_union_iff.mpr ⟨c₂, hc₂, hjc⟩) hjr b'
              ((LeafTree.splitsAt_node_iff ..).mpr (Or.inr ⟨c₂, hc₂, hsb'⟩)) hbgt
        omega
      · have hle_all : ((LeafTree.node d cs).leaves.filter (· < r)).sup x ≤ x y := by
          apply Finset.sup_le
          intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjall, hjr⟩
          obtain ⟨b', hsb'⟩ := LeafTree.exists_splitsAt ht_orig hjall
            (by rw [LeafTree.leaves_node]; exact mem_foldr_union_iff.mpr ⟨c₂, hc₂,
              hr₂⟩) (ne_of_lt hjr)
          have hble : d ≤ b' := by
            rw [LeafTree.splitsAt_node_iff] at hsb'
            rcases hsb' with ⟨rfl, _⟩ | ⟨c', hc', hsc'⟩
            · exact le_rfl
            · exact le_of_lt (LeafTree.splitsAt_depth_gt (hval c' hc') (hdep c' hc') hsc')
          exact hdom_node j hjall hjr b' hsb' hble
        omega
    · right
      refine ⟨c, hc, isNodeEvent_of_pareto_split x hy hxyr hxy_pos (hval c hc) hsub ?_ ?_⟩
      · intro y' hy' hy'r b' hsb' hbb'
        exact hdom_node y'
          (by rw [LeafTree.leaves_node]; exact mem_foldr_union_iff.mpr ⟨c, hc, hy'⟩) hy'r b'
          ((LeafTree.splitsAt_node_iff ..).mpr (Or.inr ⟨c, hc, hsb'⟩)) hbb'
      · intro y' hy' hy'r b' hsb' hbb'
        exact hdom_child y'
          (by rw [LeafTree.leaves_node]; exact mem_foldr_union_iff.mpr ⟨c, hc, hy'⟩) hy'r b'
          ((LeafTree.splitsAt_node_iff ..).mpr (Or.inr ⟨c, hc, hsb'⟩)) hbb'

/-- Upper bound on `groupEntropy S x` when `S` decomposes as `{zbot}` union a pairwise-disjoint
list of nonempty light subtrees on each of which `x` is constant. -/
private lemma groupEntropy_le_of_light_partition {n : ℕ}
    (S : Finset (Fin n)) (x : Fin n → ℕ) (zbot : Fin n)
    (lightList : List (LeafTree (Fin n)))
    (hMpos : 1 ≤ S.card) (hzbot_mem : zbot ∈ S)
    (hlight_union : S = insert zbot (lightList.foldr (fun c acc => c.leaves ∪ acc) ∅))
    (hzbot_not_union : zbot ∉ lightList.foldr (fun c acc => c.leaves ∪ acc) ∅)
    (hlight_pw : lightList.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves))
    (hconst : ∀ c ∈ lightList, c.leaves.Nonempty ∧ c.leaves ⊆ S ∧
      ∀ u ∈ c.leaves, ∀ z ∈ c.leaves, x u = x z) :
    groupEntropy S x ≤
      Real.logb 2 (S.card : ℝ) +
      (lightList.map (fun c =>
        (c.leaves.card : ℝ) * Real.logb 2 ((S.card : ℝ) / (c.leaves.card : ℝ)))).sum := by
  set M := S.card
  have hent_pt : groupEntropy S x =
      ∑ z ∈ S, Real.logb 2 ((M : ℝ) / ((S.filter (fun u => x u = x z)).card : ℝ)) := by
    rw [groupEntropy_eq_sum]
    trans (∑ v ∈ S.image x, ∑ z ∈ S.filter (fun z => x z = v),
        Real.logb 2 ((M : ℝ) / ((S.filter (fun u => x u = x z)).card : ℝ)))
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      trans (∑ _z ∈ S.filter (fun z => x z = v),
          Real.logb 2 ((M : ℝ) / ((S.filter (fun u => x u = v)).card : ℝ)))
      · rw [Finset.sum_const, nsmul_eq_mul]
      · refine Finset.sum_congr rfl (fun z hz => ?_)
        congr 4; ext u; simp only [Finset.mem_filter]; rw [(Finset.mem_filter.mp hz).2]
    · rw [← Finset.sum_biUnion]
      · congr 1; ext z
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hz, _⟩ => hz, fun hz => ⟨x z, ⟨z, hz, rfl⟩, hz, rfl⟩⟩
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro z h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hent_pt]
  conv_lhs => arg 1; rw [hlight_union]
  rw [Finset.sum_insert hzbot_not_union]
  have hzbot_le : Real.logb 2 ((M : ℝ) / ((S.filter (fun u => x u = x zbot)).card : ℝ)) ≤
      Real.logb 2 (M : ℝ) := by
    have hc1 : 1 ≤ (S.filter (fun u => x u = x zbot)).card :=
      Finset.card_pos.mpr ⟨zbot, Finset.mem_filter.mpr ⟨hzbot_mem, rfl⟩⟩
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact div_le_self (by positivity) (by exact_mod_cast hc1)
  refine add_le_add hzbot_le ?_
  have hsum_foldR : ∀ (l : List (LeafTree (Fin n))),
      l.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves) →
      (∀ c ∈ l, c ∈ lightList) →
      (∑ z ∈ l.foldr (fun c acc => c.leaves ∪ acc) ∅,
        Real.logb 2 ((M : ℝ) / ((S.filter (fun u => x u = x z)).card : ℝ))) ≤
      (l.map (fun c =>
        (c.leaves.card : ℝ) * Real.logb 2 ((M : ℝ) / (c.leaves.card : ℝ)))).sum := by
    intro l hpl hlsub
    induction l with
    | nil => simp
    | cons c rest ih =>
      rw [List.pairwise_cons] at hpl
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hdj : Disjoint c.leaves (rest.foldr (fun c' acc => c'.leaves ∪ acc) ∅) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        rcases mem_foldr_union_iff.mp h2 with ⟨c', hc', hz'⟩
        exact Finset.disjoint_left.mp (hpl.1 c' hc') h1 hz'
      rw [Finset.sum_union hdj]
      refine add_le_add ?_ (ih hpl.2 (fun c' hc' => hlsub c' (List.mem_cons_of_mem _ hc')))
      obtain ⟨hne, hsub_S, hxeq⟩ := hconst c (hlsub c (List.mem_cons_self ..))
      have hc_pos : 0 < c.leaves.card := Finset.card_pos.mpr hne
      calc
        ∑ z ∈ c.leaves, Real.logb 2 ((M : ℝ) / ((S.filter (fun u => x u = x z)).card : ℝ))
          ≤ ∑ _z ∈ c.leaves, Real.logb 2 ((M : ℝ) / (c.leaves.card : ℝ)) := by
            refine Finset.sum_le_sum (fun z hz => ?_)
            have hsub_c : c.leaves ⊆ S.filter (fun u => x u = x z) :=
              fun u hu => Finset.mem_filter.mpr ⟨hsub_S hu, hxeq u hu z hz⟩
            have hle_card : c.leaves.card ≤ (S.filter (fun u => x u = x z)).card :=
              Finset.card_le_card hsub_c
            have hf_pos : 0 < (S.filter (fun u => x u = x z)).card := lt_of_lt_of_le hc_pos hle_card
            apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by exact_mod_cast hle_card)
        _ = (c.leaves.card : ℝ) * Real.logb 2 ((M : ℝ) / (c.leaves.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  exact hsum_foldR lightList hlight_pw (fun _ h => h)

/-- Combine strong-induction Pareto bounds on light subtrees (`2 * |c| ≤ M`) with the
`2 * |c| * log₂(M / |c|)` entropy contribution into `5 * (M - 1) * log₂ M`. -/
private lemma pareto_light_ih_combine {n : ℕ} (M : ℕ) (hMpos : 1 ≤ M)
    (lightList : List (LeafTree (Fin n))) (f : LeafTree (Fin n) → ℕ)
    (hM_eq : (M : ℝ) = 1 + (lightList.map (fun c => (c.leaves.card : ℝ))).sum)
    (hper : ∀ c ∈ lightList, 0 < c.leaves.card ∧ 2 * c.leaves.card ≤ M ∧
      (f c : ℝ) ≤ 5 * (c.leaves.card : ℝ) * Real.logb 2 (c.leaves.card : ℝ) +
        3 * (c.leaves.card : ℝ)) :
    ((lightList.map f).sum : ℝ) +
    2 * (lightList.map (fun c =>
      (c.leaves.card : ℝ) * Real.logb 2 ((M : ℝ) / (c.leaves.card : ℝ)))).sum ≤
    5 * ((M : ℝ) - 1) * Real.logb 2 (M : ℝ) := by
  have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
  have hper_c : ∀ c ∈ lightList,
      ((f c : ℕ) : ℝ) +
      2 * ((c.leaves.card : ℝ) * Real.logb 2 ((M : ℝ) / (c.leaves.card : ℝ))) ≤
      5 * (c.leaves.card : ℝ) * Real.logb 2 (M : ℝ) := by
    intro c hc
    obtain ⟨hc_pos, hchalf, hih⟩ := hper c hc
    have hc_posR : (0 : ℝ) < (c.leaves.card : ℝ) := by positivity
    have hlog_div : Real.logb 2 ((M : ℝ) / (c.leaves.card : ℝ)) =
        Real.logb 2 (M : ℝ) - Real.logb 2 (c.leaves.card : ℝ) :=
      Real.logb_div (ne_of_gt hM_posR) (ne_of_gt hc_posR)
    have hlog_half : Real.logb 2 (c.leaves.card : ℝ) + 1 ≤ Real.logb 2 (M : ℝ) := by
      have h1 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      rw [h1, ← Real.logb_mul (ne_of_gt hc_posR) (by norm_num)]
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have h2 : 2 * (c.leaves.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hchalf
      linarith
    have h3 : 3 * (c.leaves.card : ℝ) * Real.logb 2 (c.leaves.card : ℝ) +
        3 * (c.leaves.card : ℝ) ≤ 3 * (c.leaves.card : ℝ) * Real.logb 2 (M : ℝ) := by
      nlinarith
    have h2eq : 2 * ((c.leaves.card : ℝ) * (Real.logb 2 (M : ℝ) -
        Real.logb 2 (c.leaves.card : ℝ))) =
        2 * (c.leaves.card : ℝ) * Real.logb 2 (M : ℝ) -
        2 * (c.leaves.card : ℝ) * Real.logb 2 (c.leaves.card : ℝ) := by ring
    rw [hlog_div, h2eq]
    linarith
  have hsum_c : ∀ (l : List (LeafTree (Fin n))),
      (∀ c ∈ l, ((f c : ℕ) : ℝ) +
        2 * ((c.leaves.card : ℝ) * Real.logb 2 ((M : ℝ) / (c.leaves.card : ℝ))) ≤
        5 * (c.leaves.card : ℝ) * Real.logb 2 (M : ℝ)) →
      ((l.map f).sum : ℝ) +
      2 * (l.map (fun c =>
        (c.leaves.card : ℝ) * Real.logb 2 ((M : ℝ) / (c.leaves.card : ℝ)))).sum ≤
      5 * (l.map (fun c => (c.leaves.card : ℝ))).sum * Real.logb 2 (M : ℝ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons c rest ih' =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have h1 := hl c (List.mem_cons_self ..)
      have h2 := ih' (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))
      linarith
  have h := hsum_c lightList hper_c
  have hsum_eq : (lightList.map (fun c => (c.leaves.card : ℝ))).sum = (M : ℝ) - 1 := by linarith
  rwa [hsum_eq] at h

/-- Strong-induction Two-Tree Heavy-Light Pareto Bound:
for any two valid `LeafTree`s `t₁, t₂` on `Fin n` with `t₁.leaves ⊆ t₂.leaves`,
the sum of Pareto frontier sizes over all leaves `r ∈ t₁.leaves` is at most
$5 m \log_2 m + 3 m$ where $m = |t_1.\mathrm{leaves}|$. -/
theorem heavyLight_twoTree_pareto_bound {n : ℕ} (t₂ : LeafTree (Fin n)) (ht₂ : t₂.Valid)
    (maxD : ℕ) :
    ∀ (m : ℕ) (t₁ : LeafTree (Fin n)), t₁.Valid → t₁.leaves ⊆ t₂.leaves → t₁.leaves.card ≤ m →
      (∑ r ∈ t₁.leaves, (paretoSet t₁ t₂ t₁.leaves r maxD).card : ℝ) ≤
        5 * (t₁.leaves.card : ℝ) * Real.logb 2 (t₁.leaves.card : ℝ) +
          3 * (t₁.leaves.card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t₁ ht₁ hsub hm
    classical
    set S := t₁.leaves
    set M := S.card
    have hSne : S.Nonempty := t₁.leaves_nonempty ht₁
    have hMpos : 1 ≤ M := Finset.card_pos.mpr hSne
    by_cases hM1 : M = 1
    · -- Base case: single leaf, no earlier y < r in S!
      have hzero : ∑ r ∈ S, (paretoSet t₁ t₂ S r maxD).card = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.card_eq_zero]
        ext p
        simp only [paretoSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hp
        rcases hp.1 with ⟨y, hy, hyr, _, _⟩
        have hyr_eq : y = r := Finset.card_le_one.mp (by omega) y hy r hr
        exact ne_of_lt hyr hyr_eq
      rw [← Nat.cast_sum, hzero, hM1]
      simp
    · -- Inductive case: M ≥ 2. Extract the heavy spine of t₁!
      obtain ⟨zbot, hzbot_eq, hzbot_mem, hlight, hpw_d, hdep_sp, hmem_sp, hnot_zbot,
        hpw_c, hpw_p, _, hsplit_sp⟩ := heavySpine_spec t₁ ht₁
      set sp := (heavySpine t₁).1
      -- Define weight function x : Fin n → ℕ:
      -- for z in a light child at spine node (d, ls), x z = d + 1;
      -- for z = zbot, x z = (sp.map Prod.fst).foldr max 0 + 2 (strictly greater than all d + 1).
      let topVal : ℕ := (sp.map Prod.fst).foldr max 0 + 2
      let x : Fin n → ℕ := fun z =>
        match sp.find? (fun p => p.2.any (fun c => decide (z ∈ c.leaves))) with
        | some p => p.1 + 1
        | none => topVal
      have htop_gt : ∀ p ∈ sp, p.1 + 1 < topVal := by
        intro p hp
        have hle : p.1 ≤ (sp.map Prod.fst).foldr max 0 := by
          have aux : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.foldr max 0 := by
            intro l a ha
            induction l with
            | nil => cases ha
            | cons b rest ih =>
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact le_max_left _ _
              · exact le_trans (ih ha') (le_max_right _ _)
          exact aux (sp.map Prod.fst) p.1 (List.mem_map_of_mem hp)
        omega
      have hx_of_light : ∀ p ∈ sp, ∀ c ∈ p.2, ∀ z ∈ c.leaves, x z = p.1 + 1 := by
        intro p hp c hc z hz
        have huniq : ∀ p' ∈ sp, (p'.2.any (fun c' => decide (z ∈ c'.leaves))) = true → p' = p := by
          intro p' hp' hany
          rcases List.any_eq_true.mp hany with ⟨c', hc', hzc'⟩
          have hz' : z ∈ c'.leaves := of_decide_eq_true hzc'
          by_contra hne
          -- Use pairwise disjointness of sp!
          rcases List.pairwise_iff_getElem.mp hpw_p with hget
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
          have hij : i ≠ j := by rintro rfl; exact hne rfl
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact Finset.disjoint_left.mp (hget i j hi hj hlt c' hc' c hc) hz' hz
          · exact Finset.disjoint_left.mp (hget j i hj hi hgt c hc c' hc') hz hz'
        have hfind : sp.find? (fun q => q.2.any (fun c' => decide (z ∈ c'.leaves))) = some p := by
          cases hf : sp.find? (fun q => q.2.any (fun c' => decide (z ∈ c'.leaves))) with
          | none =>
            have hfalse := List.find?_eq_none.mp hf p hp
            have htrue : p.2.any (fun c' => decide (z ∈ c'.leaves)) = true :=
              List.any_eq_true.mpr ⟨c, hc, decide_eq_true hz⟩
            exact absurd htrue hfalse
          | some p' =>
            have hp'm := List.mem_of_find?_eq_some hf
            have hp'p := List.find?_some hf
            rw [huniq p' hp'm hp'p]
        simp [x, hfind]
      have hx_zbot : x zbot = topVal := by
        have hfind : sp.find? (fun q => q.2.any (fun c' => decide (zbot ∈ c'.leaves))) = none := by
          rw [List.find?_eq_none]
          intro p hp hany
          rcases List.any_eq_true.mp hany with ⟨c, hc, hzc⟩
          exact hnot_zbot p hp c hc (of_decide_eq_true hzc)
        simp [x, hfind]
      have hx_pos : ∀ z ∈ S, 1 ≤ x z := by
        intro z hz
        rcases (hmem_sp z).mp hz with rfl | ⟨p, hp, c, hc, hzc⟩
        · rw [hx_zbot]; omega
        · rw [hx_of_light p hp c hc z hzc]; omega
      -- Compute the split depth on the spine in terms of x:
      -- If y, r ∈ S (y ≠ r) do NOT share a light child, then t₁.SplitsAt y r a ↔ a + 1 = min (x y)
      -- (x r)!
      have hspine_depth_eq : ∀ {y r : Fin n} {a : ℕ}, y ∈ S → r ∈ S → y ≠ r →
          t₁.SplitsAt y r a →
          (∃ p ∈ sp, ∃ c ∈ p.2, y ∈ c.leaves ∧ r ∈ c.leaves ∧ c.SplitsAt y r a) ∨
          (a + 1 = min (x y) (x r)) := by
        intro y r a hy hr hyr hsp
        rcases (hsplit_sp y r a hy hr hyr).mp hsp with hsame | ⟨p, hp, rfl, hcases⟩
        · exact Or.inl hsame
        · right
          rcases hcases with ⟨c₁, hc₁, c₂, hc₂, _, hy₁, hr₂⟩ |
            ⟨⟨c₁, hc₁, hy₁⟩, hr_rest⟩ | ⟨⟨c₂, hc₂, hr₂⟩, hy_rest⟩
          · rw [hx_of_light p hp c₁ hc₁ y hy₁, hx_of_light p hp c₂ hc₂ r hr₂, min_self]
          · rw [hx_of_light p hp c₁ hc₁ y hy₁]
            have hlt : p.1 + 1 < x r := by
              rcases hr_rest with rfl | ⟨p', hp', hlt', c', hc', hr'⟩
              · rw [hx_zbot]; exact htop_gt p hp
              · rw [hx_of_light p' hp' c' hc' r hr']; omega
            omega
          · rw [hx_of_light p hp c₂ hc₂ r hr₂]
            have hlt : p.1 + 1 < x y := by
              rcases hy_rest with rfl | ⟨p', hp', hlt', c', hc', hy'⟩
              · rw [hx_zbot]; exact htop_gt p hp
              · rw [hx_of_light p' hp' c' hc' y hy']; omega
            omega
      -- Also for ANY y', r ∈ S (y' ≠ r) with t₁.SplitsAt y' r a':
      -- a' + 1 ≥ min (x y') (x r) ALWAYS holds!
      have hsplit_ge_min_x : ∀ {y' r : Fin n} {a' : ℕ}, y' ∈ S → r ∈ S → y' ≠ r →
          t₁.SplitsAt y' r a' → min (x y') (x r) ≤ a' + 1 := by
        intro y' r a' hy' hr hne hsp
        rcases hspine_depth_eq hy' hr hne hsp with ⟨p, hp, c, hc, hyc, hrc, hsc⟩ | heq
        · rw [hx_of_light p hp c hc y' hyc, hx_of_light p hp c hc r hrc, min_self]
          have hgt : p.1 < a' :=
            LeafTree.splitsAt_depth_gt (hlight p hp c hc).1 (hdep_sp p hp c hc) hsc
          omega
        · omega
      -- Restrict t₂ to S!
      let PS : Fin n → Bool := fun z => decide (z ∈ S)
      have hres2 : ∃ t₂', t₂.restrict PS = some t₂' ∧ t₂'.Valid ∧ t₂'.leaves = S := by
        rcases LeafTree.restrict_spec PS t₂ ht₂ with ⟨_, hemp⟩ | ⟨t₂', hsome, hv', hl', _⟩
        · obtain ⟨z, hz⟩ := hSne
          have hm : z ∈ t₂.leaves.filter (fun u => PS u = true) :=
            Finset.mem_filter.mpr ⟨hsub hz, by simp [PS, hz]⟩
          rw [hemp] at hm; exact absurd hm (Finset.notMem_empty _)
        · refine ⟨t₂', hsome, hv', ?_⟩
          rw [hl']
          ext z
          simp only [Finset.mem_filter, PS, decide_eq_true_eq, and_iff_right_iff_imp]
          exact fun hz => hsub hz
      rcases hres2 with ⟨t₂', ht₂'_eq, ht₂'_val, ht₂'_leaves⟩
      -- For each r ∈ S, split paretoSet t₁ t₂ S r maxD into 3 parts:
      -- (A) pairs realized by y in the SAME light child c as r
      -- (B1) pairs with a + 1 = x r (at most 1 per r!)
      -- (B2) pairs with a + 1 < x r (maps injectively via Prod.snd to IsNodeEvent t₂' x r b!)
      have hper_r_bound : ∀ r ∈ S,
          (paretoSet t₁ t₂ S r maxD).card ≤
          (match sp.find? (fun p => p.2.any (fun c => decide (r ∈ c.leaves))) with
            | none => 0
            | some p =>
              match p.2.find? (fun c => decide (r ∈ c.leaves)) with
              | none => 0
              | some c => (paretoSet c t₂ c.leaves r maxD).card) +
          1 +
          ((Finset.range (maxD + 1)).filter (fun b => IsNodeEvent t₂' x r b)).card := by
        intro r hr
        let Pset : Finset (ℕ × ℕ) := paretoSet t₁ t₂ S r maxD
        let partA : Finset (ℕ × ℕ) :=
          @Finset.filter (ℕ × ℕ) (fun ab => x r < ab.1 + 1) (fun ab => Nat.decLt _ _) Pset
        let partB1 : Finset (ℕ × ℕ) :=
          @Finset.filter (ℕ × ℕ) (fun ab => ab.1 + 1 = x r) (fun ab => instDecidableEqNat _ _) Pset
        let partB2 : Finset (ℕ × ℕ) :=
          @Finset.filter (ℕ × ℕ) (fun ab => ab.1 + 1 < x r) (fun ab => Nat.decLt _ _) Pset
        have hcov : Pset ⊆ (partA ∪ partB1) ∪ partB2 := by
          intro ab hab
          simp only [Finset.mem_union, Finset.mem_filter, partA, partB1, partB2]
          rcases lt_trichotomy (ab.1 + 1) (x r) with h1 | h2 | h3
          · exact Or.inr ⟨hab, h1⟩
          · exact Or.inl (Or.inr ⟨hab, h2⟩)
          · exact Or.inl (Or.inl ⟨hab, h3⟩)
        -- 1. partB1.card ≤ 1 (antichain: same first coord forces same second coord!)
        have hB1 : partB1.card ≤ 1 := by
          refine Finset.card_le_one.mpr (fun p₁ hp₁ p₂ hp₂ => ?_)
          simp only [partB1, Finset.mem_filter] at hp₁ hp₂
          rcases hp₁ with ⟨hp1m, ha1⟩
          rcases hp₂ with ⟨hp2m, ha2⟩
          have h1eq : p₁.1 = p₂.1 := by omega
          have hpar1 : IsParetoPair t₁ t₂ S r p₁.1 p₁.2 := (Finset.mem_filter.mp hp1m).2
          have hpar2 : IsParetoPair t₁ t₂ S r p₂.1 p₂.2 := (Finset.mem_filter.mp hp2m).2
          rcases hpar1.1 with ⟨y₁, hy₁, hy₁r, hs1a, hs1b⟩
          rcases hpar2.1 with ⟨y₂, hy₂, hy₂r, hs2a, hs2b⟩
          have h2eq : p₁.2 = p₂.2 := by
            rcases lt_trichotomy p₁.2 p₂.2 with hlt | heq | hgt
            · exact absurd ⟨by omega, hlt⟩ (hpar1.2 y₂ hy₂ hy₂r p₂.1 p₂.2 hs2a hs2b).2
            · exact heq
            · exact absurd ⟨by omega, hgt⟩ (hpar2.2 y₁ hy₁ hy₁r p₁.1 p₁.2 hs1a hs1b).2
          exact Prod.ext h1eq h2eq
        -- 2. partB2.card ≤ ((range (maxD + 1)).filter (IsNodeEvent t₂' x r)).card via Prod.snd!
        have hB2 : partB2.card ≤
            ((Finset.range (maxD + 1)).filter (fun b => IsNodeEvent t₂' x r b)).card := by
          have hinj : Set.InjOn Prod.snd (partB2 : Set (ℕ × ℕ)) := by
            intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_coe, partB2, Finset.mem_filter] at hp₁ hp₂
            rcases hp₁ with ⟨hp1m, _⟩
            rcases hp₂ with ⟨hp2m, _⟩
            have hpar1 : IsParetoPair t₁ t₂ S r p₁.1 p₁.2 := (Finset.mem_filter.mp hp1m).2
            have hpar2 : IsParetoPair t₁ t₂ S r p₂.1 p₂.2 := (Finset.mem_filter.mp hp2m).2
            rcases hpar1.1 with ⟨y₁, hy₁, hy₁r, hs1a, hs1b⟩
            rcases hpar2.1 with ⟨y₂, hy₂, hy₂r, hs2a, hs2b⟩
            have h1eq : p₁.1 = p₂.1 := by
              rcases lt_trichotomy p₁.1 p₂.1 with hlt | hq | hgt
              · exact absurd ⟨hlt, by omega⟩ (hpar1.2 y₂ hy₂ hy₂r p₂.1 p₂.2 hs2a hs2b).1
              · exact hq
              · exact absurd ⟨hgt, by omega⟩ (hpar2.2 y₁ hy₁ hy₁r p₁.1 p₁.2 hs1a hs1b).1
            exact Prod.ext h1eq heq
          have himg : partB2.image Prod.snd ⊆
              (Finset.range (maxD + 1)).filter (fun b => IsNodeEvent t₂' x r b) := by
            intro b hb
            rcases Finset.mem_image.mp hb with ⟨⟨a, b'⟩, hab, rfl⟩
            simp only [partB2, Finset.mem_filter] at hab
            rcases hab with ⟨habm, halt⟩
            rcases Finset.mem_filter.mp habm with ⟨habR, hpar⟩
            rw [Finset.mem_product] at habR
            rw [Finset.mem_filter]
            refine ⟨habR.2, ?_⟩
            rcases hpar.1 with ⟨y, hy, hyr, hsa, hsb⟩
            have hxy_eq : x y = a + 1 := by
              rcases hspine_depth_eq hy hr (ne_of_lt hyr) hsa with
                  ⟨p, hp, c, hc, hyc, hrc, hsc⟩ | heq
              · rw [hx_of_light p hp c hc r hrc] at halt
                have hgt : p.1 < a :=
                  LeafTree.splitsAt_depth_gt (hlight p hp c hc).1 (hdep_sp p hp c hc) hsc
                omega
              · omega
            have hsb' : t₂'.SplitsAt y r b' :=
              (LeafTree.restrict_splitsAt_iff PS ht₂ ht₂'_eq (ht₂'_leaves ▸ hy)
                (ht₂'_leaves ▸ hr)).mpr hsb
            have hxy_pos : 1 ≤ x y := hx_pos y hy
            have hdom_node : ∀ y' ∈ t₂'.leaves, y' < r → ∀ b₂, t₂'.SplitsAt y' r b₂ →
                b' ≤ b₂ → x y' ≤ x y := by
              intro y' hy' hy'r b₂ hsb₂ hle
              rw [ht₂'_leaves] at hy'
              obtain ⟨a', hsa'⟩ := LeafTree.exists_splitsAt ht₁ hy' hr (ne_of_lt hy'r)
              have hsb₂' : t₂.SplitsAt y' r b₂ :=
                (LeafTree.restrict_splitsAt_iff PS ht₂ ht₂'_eq (ht₂'_leaves ▸ hy')
                  (ht₂'_leaves ▸ hr)).mp hsb₂
              have hmin_le : min (x y') (x r) ≤ a' + 1 :=
                hsplit_ge_min_x hy' hr (ne_of_lt hy'r) hsa'
              exact Nat.le_of_not_lt fun hgt => by
                have ha_lt : a < a' := by omega
                exact (hpar.2 y' hy' hy'r a' b₂ hsa' hsb₂').1 ⟨ha_lt, hle⟩
            have hdom_child : ∀ y' ∈ t₂'.leaves, y' < r → ∀ b₂, t₂'.SplitsAt y' r b₂ →
                b' < b₂ → x y' < x y := by
              intro y' hy' hy'r b₂ hsb₂ hlt
              rw [ht₂'_leaves] at hy'
              obtain ⟨a', hsa'⟩ := LeafTree.exists_splitsAt ht₁ hy' hr (ne_of_lt hy'r)
              have hsb₂' : t₂.SplitsAt y' r b₂ :=
                (LeafTree.restrict_splitsAt_iff PS ht₂ ht₂'_eq (ht₂'_leaves ▸ hy')
                  (ht₂'_leaves ▸ hr)).mp hsb₂
              have hmin_le : min (x y') (x r) ≤ a' + 1 :=
                hsplit_ge_min_x hy' hr (ne_of_lt hy'r) hsa'
              exact Nat.lt_of_not_ge fun hge => by
                have ha_le : a ≤ a' := by omega
                exact (hpar.2 y' hy' hy'r a' b₂ hsa' hsb₂').2 ⟨ha_le, hlt⟩
            exact isNodeEvent_of_pareto_split x hyr (by omega) hxy_pos ht₂'_val hsb'
              hdom_node hdom_child
          calc
            partB2.card = (partB2.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ ((Finset.range (maxD + 1)).filter (fun b => IsNodeEvent t₂' x r b)).card :=
              Finset.card_le_card himg
        -- 3. partA.card ≤ paretoSet c t₂ c.leaves r maxD (when r is in light child c)!
        have hA : partA.card ≤
            match sp.find? (fun p => p.2.any (fun c => decide (r ∈ c.leaves))) with
            | none => 0
            | some p =>
              match p.2.find? (fun c => decide (r ∈ c.leaves)) with
              | none => 0
              | some c => (paretoSet c t₂ c.leaves r maxD).card := by
          cases hfp : sp.find? (fun p => p.2.any (fun c => decide (r ∈ c.leaves))) with
          | none =>
            -- r = zbot, so no pair can have x r < a + 1!
            have hemp : partA = ∅ := by
              ext ab
              simp only [partA, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro habm hgt
              have hpar : IsParetoPair t₁ t₂ S r ab.1 ab.2 := (Finset.mem_filter.mp habm).2
              rcases hpar.1 with ⟨y, hy, hyr, hsa, _⟩
              rcases hspine_depth_eq hy hr (ne_of_lt hyr) hsa with
                  ⟨p, hp, c, hc, _, hrc, _⟩ | heq
              · have hfalse := List.find?_eq_none.mp hfp p hp
                exact absurd (List.any_eq_true.mpr ⟨c, hc, decide_eq_true hrc⟩) hfalse
              · omega
            simp [hemp]
          | some p =>
            have hpm := List.mem_of_find?_eq_some hfp
            have hpp := List.find?_some hfp
            rcases List.any_eq_true.mp hpp with ⟨c₀, hc₀, hrc₀⟩
            dsimp only
            split
            · rename_i hfc
              have hfalse := List.find?_eq_none.mp hfc c₀ hc₀
              exact absurd hrc₀ hfalse
            · rename_i c hfc
              have hcm := List.mem_of_find?_eq_some hfc
              have hrc : r ∈ c.leaves := by
                have hsome := List.find?_some hfc
                exact of_decide_eq_true (by simpa using hsome)
              apply Finset.card_le_card
              intro ab hab
              simp only [partA, Finset.mem_filter] at hab
              rcases hab with ⟨habm, hgt⟩
              rcases Finset.mem_filter.mp habm with ⟨habR, hpar⟩
              rw [paretoSet, Finset.mem_filter]
              refine ⟨habR, ?_, ?_⟩
              · rcases hpar.1 with ⟨y, hy, hyr, hsa, hsb⟩
                rcases hspine_depth_eq hy hr (ne_of_lt hyr) hsa with
                    ⟨p', hp', c', hc', hyc', hrc', hsc'⟩ | heq
                · -- Prove c' = c by disjointness of sp and p.2!
                  have hp'eq : p' = p := by
                    by_contra hne
                    rcases List.pairwise_iff_getElem.mp hpw_p with hget
                    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpm
                    have hij : i ≠ j := by rintro rfl; exact hne rfl
                    rcases lt_or_gt_of_ne hij with hlt | hgt'
                    · exact Finset.disjoint_left.mp (hget i j hi hj hlt c' hc' c hcm) hrc' hrc
                    · exact Finset.disjoint_left.mp (hget j i hj hi hgt' c hcm c' hc') hrc hrc'
                  subst p'
                  have hc'eq : c' = c := by
                    by_contra hne
                    rcases List.pairwise_iff_getElem.mp (hpw_c p hpm) with hget
                    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcm
                    have hij : i ≠ j := by rintro rfl; exact hne rfl
                    rcases lt_or_gt_of_ne hij with hlt | hgt'
                    · exact Finset.disjoint_left.mp (hget i j hi hj hlt) hrc' hrc
                    · exact Finset.disjoint_left.mp (hget j i hj hi hgt') hrc hrc'
                  subst hc'eq
                  exact ⟨y, hyc', hyr, hsc', hsb⟩
                · omega
              · intro y' hy' hy'r a' b' hsa' hsb'
                have hy'S : y' ∈ S := (hmem_sp y').mpr (Or.inr ⟨p, hpm, c, hcm, hy'⟩)
                have hsa_t1 : t₁.SplitsAt y' r a' :=
                  (hsplit_sp y' r a' hy'S hr (ne_of_lt hy'r)).mpr
                    (Or.inl ⟨p, hpm, c, hcm, hy', hrc, hsa'⟩)
                exact hpar.2 y' hy'S hy'r a' b' hsa_t1 hsb'
        have hcov_card : Pset.card ≤ partA.card + partB1.card + partB2.card := by
          calc
            Pset.card ≤ ((partA ∪ partB1) ∪ partB2).card := Finset.card_le_card hcov
            _ ≤ (partA ∪ partB1).card + partB2.card := Finset.card_union_le _ _
            _ ≤ partA.card + partB1.card + partB2.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
        change Pset.card ≤ _
        omega
      -- Sum hper_r_bound over r ∈ S!
      let lightList : List (LeafTree (Fin n)) := (sp.map Prod.snd).flatten
      have hlight_pw : lightList.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves) := by
        have aux : ∀ (l : List (ℕ × List (LeafTree (Fin n)))),
            (∀ p ∈ l, p.2.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves)) →
            l.Pairwise (fun p₁ p₂ => ∀ c₁ ∈ p₁.2, ∀ c₂ ∈ p₂.2, Disjoint c₁.leaves c₂.leaves) →
            (l.map Prod.snd).flatten.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves) := by
          intro l hpc hpp
          induction l with
          | nil => simp
          | cons p rest ih =>
            rw [List.pairwise_cons] at hpp
            simp only [List.map_cons, List.flatten_cons, List.pairwise_append]
            refine ⟨hpc p (List.mem_cons_self ..),
              ih (fun q hq => hpc q (List.mem_cons_of_mem _ hq)) hpp.2, ?_⟩
            intro c₁ hc₁ c₂ hc₂
            rcases List.mem_flatten.mp hc₂ with ⟨ls₂, hls₂, hc₂m⟩
            rcases List.mem_map.mp hls₂ with ⟨p₂, hp₂, rfl⟩
            exact hpp.1 p₂ hp₂ c₁ hc₁ c₂ hc₂m
        exact aux sp hpw_c hpw_p
      have hlight_union : S = insert zbot (lightList.foldr (fun c acc => c.leaves ∪ acc) ∅) := by
        ext z
        rw [hmem_sp, Finset.mem_insert, mem_foldr_union_iff]
        constructor
        · rintro (rfl | ⟨p, hp, c, hc, hzc⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨c, List.mem_flatten.mpr ⟨p.2, List.mem_map_of_mem hp, hc⟩, hzc⟩
        · rintro (rfl | ⟨c, hc, hzc⟩)
          · exact Or.inl rfl
          · rcases List.mem_flatten.mp hc with ⟨ls, hls, hcm⟩
            rcases List.mem_map.mp hls with ⟨p, hp, rfl⟩
            exact Or.inr ⟨p, hp, c, hcm, hzc⟩
      have hzbot_not_union : zbot ∉ lightList.foldr (fun c acc => c.leaves ∪ acc) ∅ := by
        intro h
        rcases mem_foldr_union_iff.mp h with ⟨c, hc, hzc⟩
        rcases List.mem_flatten.mp hc with ⟨ls, hls, hcm⟩
        rcases List.mem_map.mp hls with ⟨p, hp, rfl⟩
        exact hnot_zbot p hp c hcm hzc
      -- Bound ∑ r ∈ S, partA_term r = ∑ c ∈ lightList, ∑ r ∈ c.leaves, paretoSet c ...
      have hsum_A :
          (∑ r ∈ S, match sp.find? (fun p => p.2.any (fun c => decide (r ∈ c.leaves))) with
            | none => 0
            | some p =>
              match p.2.find? (fun c => decide (r ∈ c.leaves)) with
              | none => 0
              | some c => (paretoSet c t₂ c.leaves r maxD).card) =
          (lightList.map (fun c => ∑ r ∈ c.leaves, (paretoSet c t₂ c.leaves r maxD).card)).sum := by
        rw [hlight_union, Finset.sum_insert hzbot_not_union]
        have hzbot_term :
            (match sp.find? (fun p => p.2.any (fun c => decide (zbot ∈ c.leaves))) with
              | none => 0
              | some p =>
                match p.2.find? (fun c => decide (zbot ∈ c.leaves)) with
                | none => 0
                | some c => (paretoSet c t₂ c.leaves zbot maxD).card) = 0 := by
          have hfind : sp.find? (fun q => q.2.any (fun c' => decide (zbot ∈ c'.leaves))) =
            none := by
            rw [List.find?_eq_none]
            intro p hp hany
            rcases List.any_eq_true.mp hany with ⟨c, hc, hzc⟩
            exact hnot_zbot p hp c hc (of_decide_eq_true hzc)
          simp [hfind]
        rw [hzbot_term, zero_add]
        -- For each c ∈ lightList and r ∈ c.leaves, the nested match returns paretoSet c ...!
        have hsum_fold : ∀ (l : List (LeafTree (Fin n))),
            l.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves) →
            (∀ c ∈ l, c ∈ lightList) →
            (∑ r ∈ l.foldr (fun c acc => c.leaves ∪ acc) ∅,
              match sp.find? (fun p => p.2.any (fun c => decide (r ∈ c.leaves))) with
              | none => 0
              | some p =>
                match p.2.find? (fun c => decide (r ∈ c.leaves)) with
                | none => 0
                | some c => (paretoSet c t₂ c.leaves r maxD).card) =
            (l.map (fun c => ∑ r ∈ c.leaves, (paretoSet c t₂ c.leaves r maxD).card)).sum := by
          intro l hpl hlsub
          induction l with
          | nil => simp
          | cons c rest ih =>
            rw [List.pairwise_cons] at hpl
            simp only [List.foldr_cons, List.map_cons, List.sum_cons]
            have hdj : Disjoint c.leaves (rest.foldr (fun c' acc => c'.leaves ∪ acc) ∅) := by
              rw [Finset.disjoint_left]
              intro z h1 h2
              rcases mem_foldr_union_iff.mp h2 with ⟨c', hc', hz'⟩
              exact Finset.disjoint_left.mp (hpl.1 c' hc') h1 hz'
            rw [Finset.sum_union hdj,
              ih hpl.2 (fun c' hc' => hlsub c' (List.mem_cons_of_mem _ hc'))]
            congr 1
            refine Finset.sum_congr rfl (fun r hr => ?_)
            have hcm : c ∈ lightList := hlsub c (List.mem_cons_self ..)
            rcases List.mem_flatten.mp hcm with ⟨ls, hls, hcls⟩
            rcases List.mem_map.mp hls with ⟨p, hp, rfl⟩
            have hfp : sp.find? (fun q => q.2.any (fun c' => decide (r ∈ c'.leaves))) = some p := by
              cases hf : sp.find? (fun q => q.2.any (fun c' => decide (r ∈ c'.leaves))) with
              | none =>
                exact absurd (List.any_eq_true.mpr ⟨c, hcls, decide_eq_true hr⟩)
                  (List.find?_eq_none.mp hf p hp)
              | some p' =>
                have hp'm := List.mem_of_find?_eq_some hf
                have hp's : p'.2.any (fun c' => decide (r ∈ c'.leaves)) = true := by
                  simpa using List.find?_some hf
                rcases List.any_eq_true.mp hp's with ⟨c', hc', hrc'⟩
                have hr' : r ∈ c'.leaves := of_decide_eq_true hrc'
                have hpeq : p' = p := by
                  by_contra hne
                  rcases List.pairwise_iff_getElem.mp hpw_p with hget
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'm
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
                  have hij : i ≠ j := by rintro rfl; exact hne rfl
                  rcases lt_or_gt_of_ne hij with hlt | hgt'
                  · exact Finset.disjoint_left.mp (hget i j hi hj hlt c' hc' c hcls) hr' hr
                  · exact Finset.disjoint_left.mp (hget j i hj hi hgt' c hcls c' hc') hr hr'
                rw [hpeq]
            have hfc : p.2.find? (fun c' => decide (r ∈ c'.leaves)) = some c := by
              cases hf : p.2.find? (fun c' => decide (r ∈ c'.leaves)) with
              | none =>
                exact absurd (decide_eq_true hr) (List.find?_eq_none.mp hf c hcls)
              | some c' =>
                have hc'm := List.mem_of_find?_eq_some hf
                have hr' : r ∈ c'.leaves := of_decide_eq_true (by simpa using List.find?_some hf)
                have hceq : c' = c := by
                  by_contra hne
                  rcases List.pairwise_iff_getElem.mp (hpw_c p hp) with hget
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'm
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcls
                  have hij : i ≠ j := by rintro rfl; exact hne rfl
                  rcases lt_or_gt_of_ne hij with hlt | hgt'
                  · exact Finset.disjoint_left.mp (hget i j hi hj hlt) hr' hr
                  · exact Finset.disjoint_left.mp (hget j i hj hi hgt') hr hr'
                rw [hceq]
            simp [hfp, hfc]
        exact hsum_fold lightList hlight_pw (fun _ h => h)
      -- Bound groupEntropy S x via light-subtree partition!
      have hent_le : groupEntropy S x ≤
          Real.logb 2 (M : ℝ) +
          (lightList.map (fun c =>
            (c.leaves.card : ℝ) * Real.logb 2 ((M : ℝ) / (c.leaves.card : ℝ)))).sum := by
        refine groupEntropy_le_of_light_partition S x zbot lightList hMpos hzbot_mem
          hlight_union hzbot_not_union hlight_pw (fun c hcm => ?_)
        rcases List.mem_flatten.mp hcm with ⟨ls, hls, hcls⟩
        rcases List.mem_map.mp hls with ⟨p, hp, rfl⟩
        refine ⟨c.leaves_nonempty (hlight p hp c hcls).1,
          fun u hu => (hmem_sp u).mpr (Or.inr ⟨p, hp, c, hcls, hu⟩),
          fun u hu z hz => by rw [hx_of_light p hp c hcls u hu, hx_of_light p hp c hcls z hz]⟩
      -- Combine IH on every c ∈ lightList with 2 * groupEntropy + 3 * M!
      have hM_eq_sum : (M : ℝ) = 1 + (lightList.map (fun c => (c.leaves.card : ℝ))).sum := by
        have hnat : M = 1 + (lightList.map (fun c => c.leaves.card)).sum := by
          change S.card = _
          rw [hlight_union, Finset.card_insert_of_notMem hzbot_not_union,
            card_foldr_union_of_pairwise hlight_pw]
          omega
        rw [hnat]
        push_cast
        simp [List.map_map, Function.comp_def]
      have hlight_ih :
          ((lightList.map (fun c =>
              ∑ r ∈ c.leaves, (paretoSet c t₂ c.leaves r maxD).card)).sum : ℝ) +
          2 * (lightList.map (fun c =>
              (c.leaves.card : ℝ) * Real.logb 2 ((M : ℝ) / (c.leaves.card : ℝ)))).sum ≤
          5 * ((M : ℝ) - 1) * Real.logb 2 (M : ℝ) := by
        refine pareto_light_ih_combine M hMpos lightList
          (fun c => ∑ r ∈ c.leaves, (paretoSet c t₂ c.leaves r maxD).card) hM_eq_sum
          (fun c hc => ?_)
        rcases List.mem_flatten.mp hc with ⟨ls, hls, hcls⟩
        rcases List.mem_map.mp hls with ⟨p, hp, rfl⟩
        obtain ⟨hcval, hchalf⟩ := hlight p hp c hcls
        have hcsub : c.leaves ⊆ t₂.leaves :=
          fun z hz => hsub ((hmem_sp z).mpr (Or.inr ⟨p, hp, c, hcls, hz⟩))
        have hc_pos : 0 < c.leaves.card := Finset.card_pos.mpr (c.leaves_nonempty hcval)
        have hchalf' : 2 * c.leaves.card ≤ M := hchalf
        have hMeq : M = t₁.leaves.card := rfl
        have hclt : c.leaves.card < m := by omega
        have hih := ih c.leaves.card hclt c hcval hcsub le_rfl
        exact ⟨hc_pos, hchalf', by simpa only [Nat.cast_sum] using hih⟩
      -- Assemble all bounds!
      have htot_nat :
          ∑ r ∈ S, (paretoSet t₁ t₂ S r maxD).card ≤
          (lightList.map (fun c => ∑ r ∈ c.leaves, (paretoSet c t₂ c.leaves r maxD).card)).sum +
          M + treeEvents t₂' x := by
        have hsum1 := Finset.sum_le_sum hper_r_bound
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          hsum_A] at hsum1
        have htev := sum_card_isNodeEvent_le_treeEvents x maxD t₂' ht₂'_val
        rw [ht₂'_leaves] at htev
        omega
      have htot_real :
          (∑ r ∈ S, (paretoSet t₁ t₂ S r maxD).card : ℝ) ≤
          ((lightList.map (fun c => ∑ r ∈ c.leaves,
              (paretoSet c t₂ c.leaves r maxD).card)).sum : ℝ) +
          (M : ℝ) + (treeEvents t₂' x : ℝ) := by
        exact_mod_cast htot_nat
      have hent_cat := caterpillar_tree_entropy_bound x M t₂' ht₂'_val (by rw [ht₂'_leaves])
      rw [ht₂'_leaves] at hent_cat
      have hlogM_nonneg : 0 ≤ Real.logb 2 (M : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hMpos)
      linarith


end

end Papers.arxiv_2510_16454

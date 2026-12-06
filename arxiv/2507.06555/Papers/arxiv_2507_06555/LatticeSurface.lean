module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoharu Kawana, "Landau theory for lattice
   higher gauge theory and Kramers-Wannier duality", arXiv:2507.06555 (v1),
   https://arxiv.org/abs/2507.06555. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06555.LatticeComplex

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Self-Avoiding Plaquette Shift & Non-Branching Helpers

Supporting lemmas for shifted-plaquette sums `plaquette c₁' + plaquette c₁` on the periodic
hypercubic lattice $\Lambda_D(L)$ (`3 ≤ L`), establishing non-branching surface admissibility
(both codimension-1 degree `≤ 2` and lower-dimensional link connectivity), including the
wrap-around helper `zmod_add_two_ne`.
-/

public section
namespace Papers.arxiv_2507_06555
open Finset

lemma zmod_add_ne {L a : ℕ} (ha0 : 0 < a) (haL : a < L) (x : ZMod L) :
    x + a ≠ x := fun h ↦ by
  have hv := congrArg ZMod.val (by simpa using congrArg (· - x) h : (a : ZMod L) = 0)
  rw [ZMod.val_natCast_of_lt haL, ZMod.val_zero] at hv; omega

private lemma zmod_add_one_ne {L : ℕ} (hL : 2 ≤ L) (x : ZMod L) : x + 1 ≠ x := by
  simpa using zmod_add_ne (by omega) hL x

lemma zmod_add_two_ne {L : ℕ} (hL : 3 ≤ L) (x : ZMod L) : x + 1 + 1 ≠ x := by
  simpa [add_assoc, one_add_one_eq_two] using zmod_add_ne (by omega) hL x

lemma plaquette_shift_cancel {D L q : ℕ} [NeZero L] (hL : 2 ≤ L)
    (c₁ : HypercubicCell D L (q + 1)) (μ : Fin D) (hμ : μ ∈ c₁.dirs) {c : HypercubicCell D L q}
    (hp : c.pos = c₁.pos + unitVec D L μ) (hd : c.dirs = c₁.dirs.erase μ) :
    (plaquette ⟨c₁.pos + unitVec D L μ, c₁.dirs, c₁.card_eq⟩ + plaquette c₁) c = 0 := by
  let c₁' : HypercubicCell D L (q + 1) := ⟨c₁.pos + unitVec D L μ, c₁.dirs, c₁.card_eq⟩
  rw [Pi.add_apply, plaquette_apply, plaquette_apply, inc_eq_of_mem_erase c₁' c hμ hd,
    inc_eq_of_mem_erase c₁ c hμ hd, hp]
  simp [c₁', add_unitVec_ne_self hL c₁.pos μ, (add_unitVec_ne_self hL c₁'.pos μ).symm]

lemma plaquette_shift_overlap {D L q : ℕ} [NeZero L] (hL : 3 ≤ L)
    (c₁ : HypercubicCell D L (q + 1)) (μ : Fin D) (c : HypercubicCell D L q)
    (h1 : plaquette ⟨c₁.pos + unitVec D L μ, c₁.dirs, c₁.card_eq⟩ c ≠ 0)
    (h2 : plaquette c₁ c ≠ 0) : c.pos = c₁.pos + unitVec D L μ ∧ c.dirs = c₁.dirs.erase μ := by
  have hL2 : 2 ≤ L := by omega
  let c₁' : HypercubicCell D L (q + 1) := ⟨c₁.pos + unitVec D L μ, c₁.dirs, c₁.card_eq⟩
  rcases (inc_ne_zero_iff hL2 c₁' c).mp (by simpa [plaquette_apply] using h1) with ⟨α, _, d1, p1⟩
  rcases (inc_ne_zero_iff hL2 c₁ c).mp (by simpa [plaquette_apply] using h2) with ⟨β, hβ, d2, p2⟩
  have hαβ : α = β := by by_contra h; exact (mem_erase.mp (d1.symm.trans d2 ▸
    mem_erase.mpr ⟨Ne.symm h, hβ⟩)).1 rfl
  subst hαβ; have hαμ : α = μ := by
    by_contra hne
    have h1m : c.pos μ = c₁.pos μ + 1 := by
      rcases p1 with h | h <;> simp [c₁', h, unitVec_ne D L (Ne.symm hne)]
    have h2m : c.pos μ = c₁.pos μ := by
      rcases p2 with h | h <;> simp [h, unitVec_ne D L (Ne.symm hne)]
    exact absurd (h1m.symm.trans h2m) (zmod_add_one_ne hL2 (c₁.pos μ))
  subst hαμ; refine ⟨?_, d2⟩; let x := c₁.pos α
  rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
  · exact absurd (by simpa [c₁'] using congrFun (p1.symm.trans p2) α) (zmod_add_one_ne hL2 x)
  · exact p2
  · exact absurd (by simpa [c₁'] using congrFun (p1.symm.trans p2) α) (zmod_add_two_ne hL x)
  · exact absurd (by simpa [c₁'] using congrFun (p1.symm.trans p2) α) (zmod_add_one_ne hL2 x)

private lemma plaquette_inc_pos_mu {D L q : ℕ} [NeZero L] (hL : 2 ≤ L)
    {c₀ : HypercubicCell D L (q + 2)} {c : HypercubicCell D L (q + 1)}
    {e : HypercubicCell D L q} {μ : Fin D}
    (hp : plaquette c₀ c ≠ 0) (hi : inc c e ≠ 0) :
    (e.pos μ = c₀.pos μ ∨ e.pos μ = c₀.pos μ + 1) ∧ (μ ∈ e.dirs → e.pos μ = c₀.pos μ) := by
  rcases (inc_ne_zero_iff hL c₀ c).mp (by simpa [plaquette_apply] using hp) with ⟨β, _, hd, hpc⟩
  rcases (inc_ne_zero_iff hL c e).mp hi with ⟨α, hα, hed, hpe⟩
  by_cases hβ : β = μ
  · subst hβ; have hαμ : α ≠ β := fun h ↦ by rw [h, hd] at hα; exact notMem_erase _ _ hα
    have hec : e.pos β = c.pos β := by
      rcases hpe with h | h <;> simp [h, unitVec_ne D L (Ne.symm hαμ)]
    refine ⟨by rcases hpc with h | h <;> [left; right] <;> simp [hec, h],
      fun hm ↦ absurd (erase_subset α c.dirs (hed ▸ hm)) (by rw [hd]; exact notMem_erase _ _)⟩
  · have hcm : c.pos μ = c₀.pos μ := by
      rcases hpc with h | h <;> simp [h, unitVec_ne D L (Ne.symm hβ)]
    refine ⟨?_, fun hm ↦ ?_⟩
    · by_cases hαμ : α = μ
      · subst hαμ; rcases hpe with h | h <;> [left; right] <;> simp [h, hcm]
      · left; rcases hpe with h | h <;> simp [h, hcm, unitVec_ne D L (Ne.symm hαμ)]
    · have hαμ : α ≠ μ := fun h ↦ by subst h; rw [hed] at hm; exact notMem_erase _ _ hm
      rcases hpe with h | h <;> simp [h, hcm, unitVec_ne D L (Ne.symm hαμ)]

/-- Adding an adjacent shifted plaquette along `μ ∈ c₁.dirs` yields a non-branching chain
(both codimension-1 degree `≤ 2` and lower-dimensional link connectivity) when `3 ≤ L`. -/
lemma plaquette_add_shift_nonBranching {D L p : ℕ} [NeZero L] (hL : 3 ≤ L)
    (c₁ : HypercubicCell D L (p + 1)) (μ : Fin D) (hμ : μ ∈ c₁.dirs) :
    IsNonBranching (plaquette ⟨c₁.pos + unitVec D L μ, c₁.dirs, c₁.card_eq⟩ + plaquette c₁) := by
  let Cell := HypercubicCell
  cases p with | zero => exact isNonBranching_zero _ | succ q =>
    rw [isNonBranching_succ_iff]
    let c₁' : Cell D L (q + 2) := ⟨c₁.pos + unitVec D L μ, c₁.dirs, c₁.card_eq⟩
    have hL2 : 2 ≤ L := by omega
    refine ⟨fun e ↦ ?_, fun r hr v a b ha hb hva hvb ↦ ?_⟩
    · let S := univ.filter fun c ↦ (plaquette c₁' + plaquette c₁) c ≠ 0 ∧ inc c e ≠ 0
      let S₁ := univ.filter fun c ↦ plaquette c₁ c ≠ 0 ∧ inc c e ≠ 0
      let S₂ := univ.filter fun c ↦ plaquette c₁' c ≠ 0 ∧ inc c e ≠ 0
      have hS_sub : S ⊆ S₁ ∪ S₂ := fun c hc ↦ by
        rcases mem_filter.mp hc with ⟨_, hs, hi⟩; by_cases h1 : plaquette c₁ c = 0
        · exact mem_union_right _ (mem_filter.mpr
            ⟨mem_univ _, fun h2 ↦ hs (by rw [Pi.add_apply, h2, h1, add_zero]), hi⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1, hi⟩)
      by_cases hS1 : S₁ = ∅
      · exact (Finset.card_le_card hS_sub).trans (by
          rw [hS1, empty_union]
          exact ((isNonBranching_succ_iff _).mp
            (isSelfAvoidingSurface_plaquette hL2 c₁').nonBranching).1 e)
      by_cases hS2 : S₂ = ∅
      · exact (Finset.card_le_card hS_sub).trans (by
          rw [hS2, union_empty]
          exact ((isNonBranching_succ_iff _).mp
            (isSelfAvoidingSurface_plaquette hL2 c₁).nonBranching).1 e)
      rcases nonempty_iff_ne_empty.mpr hS1 with ⟨ca, hca⟩
      rcases nonempty_iff_ne_empty.mpr hS2 with ⟨cb, hcb⟩
      have ha := plaquette_inc_pos_mu hL2 (μ := μ) (mem_filter.mp hca).2.1 (mem_filter.mp hca).2.2
      have hb := plaquette_inc_pos_mu hL2 (μ := μ) (mem_filter.mp hcb).2.1 (mem_filter.mp hcb).2.2
      have hμe : μ ∉ e.dirs := fun hm ↦ absurd
        (by simpa [c₁'] using (hb.2 hm).symm.trans (ha.2 hm)) (zmod_add_one_ne hL2 (c₁.pos μ))
      have hm1 : e.pos μ = c₁.pos μ + 1 := by
        rcases ha.1 with h1 | h1
        · rcases hb.1 with h2 | h2 <;> simp only [c₁', Pi.add_apply, unitVec_self] at h2
          · exact absurd (h2.symm.trans h1) (zmod_add_one_ne hL2 (c₁.pos μ))
          · exact absurd (h2.symm.trans h1) (zmod_add_two_ne hL (c₁.pos μ))
        · exact h1
      have hcard : (insert μ e.dirs).card = q + 1 := by rw [card_insert_of_notMem hμe, e.card_eq]
      let T : Finset (Cell D L (q + 1)) :=
        {⟨e.pos, insert μ e.dirs, hcard⟩, ⟨e.pos - unitVec D L μ, insert μ e.dirs, hcard⟩}
      refine (Finset.card_le_card (t := T) fun c hc ↦ ?_).trans Finset.card_le_two
      rcases (inc_ne_zero_iff hL2 c e).mp (mem_filter.mp hc).2.2 with ⟨α, hαc, hedirs, hpe⟩
      have hstep {γ} (hγ : γ ∈ c₁.dirs) (hd : c.dirs = c₁.dirs.erase γ)
          (hcp : γ = μ → c.pos = c₁.pos + unitVec D L μ) : c ∈ T := by
        by_cases hγμ : γ = μ
        · subst hγμ; exact absurd (plaquette_shift_cancel hL2 c₁ γ hγ (hcp rfl) hd)
            (mem_filter.mp hc).2.1
        · have hαμ : α = μ := by by_contra hne; exact hμe (hedirs ▸ mem_erase.mpr
            ⟨fun heq ↦ hne heq.symm, hd ▸ mem_erase.mpr ⟨Ne.symm hγμ, hμ⟩⟩)
          have hcd : c.dirs = insert μ e.dirs := by rw [hedirs, ← hαμ, insert_erase hαc]
          subst hαμ; rcases hpe with h1 | h2
          · exact mem_insert.mpr (Or.inl (HypercubicCell.ext h1.symm hcd))
          · exact mem_insert.mpr (Or.inr (mem_singleton.mpr
              (HypercubicCell.ext (eq_sub_of_add_eq h2.symm) hcd)))
      have hposμ (hd : c.dirs = c₁.dirs.erase μ) : c.pos μ = c₁.pos μ + 1 := by
        have hαne : α ≠ μ := fun h ↦ by subst h; rw [hd] at hαc; exact notMem_erase _ _ hαc
        exact (by rcases hpe with h | h <;> simp [h, unitVec_ne D L (Ne.symm hαne)] :
          e.pos μ = c.pos μ).symm.trans hm1
      rcases mem_union.mp (hS_sub hc) with hS | hS
      · rcases (inc_ne_zero_iff hL2 c₁ c).mp
            (by simpa [plaquette_apply] using (mem_filter.mp hS).2.1) with ⟨γ, hγ, hd, hp⟩
        refine hstep hγ hd fun hγμ ↦ by subst hγμ; exact hp.elim (fun h ↦
          absurd (by simpa [h] using hposμ hd) (zmod_add_one_ne hL2 (c₁.pos γ)).symm) id
      · rcases (inc_ne_zero_iff hL2 c₁' c).mp
            (by simpa [plaquette_apply] using (mem_filter.mp hS).2.1) with ⟨γ, hγ, hd, hp⟩
        refine hstep hγ hd fun hγμ ↦ by
          subst hγμ
          exact hp.elim id (fun h ↦
            absurd (by simpa [c₁', h] using (hposμ hd).symm)
              (zmod_add_one_ne hL2 (c₁.pos γ + 1)))
    · let C' := plaquette c₁' + plaquette c₁
      have same_plaq (c₀ : Cell D L (q + 2)) {x y : Cell D L (q + 1)}
          (hxC : C' x ≠ 0) (hyC : C' y ≠ 0) (hx : plaquette c₀ x ≠ 0) (hy : plaquette c₀ y ≠ 0)
          (hvx : IsCellFace v x) (hvy : IsCellFace v y) :
          Relation.ReflTransGen (LinkAdj C' v) x y := by
        rcases eq_or_linkAdj_plaquette_of_isCellFace hL2 c₀ v hx hy hvx hvy with rfl | h
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ((linkAdj_iff C' v x y).mpr
            ⟨hxC, hyC, hvx, hvy, ((linkAdj_iff (plaquette c₀) v x y).mp h).2.2.2.2⟩)
      have cross_plaq {x y : Cell D L (q + 1)} (hxC : C' x ≠ 0) (hyC : C' y ≠ 0)
          (hx1 : plaquette c₁ x ≠ 0) (hy2 : plaquette c₁' y ≠ 0)
          (hvx : IsCellFace v x) (hvy : IsCellFace v y) :
          Relation.ReflTransGen (LinkAdj C' v) x y := by
        have hv_c1 := isCellFace_pos_dirs hL2
          (hvx.trans (isCellFace_of_inc (by simpa [plaquette_apply] using hx1)))
        have hv_c1' := isCellFace_pos_dirs hL2
          (hvy.trans (isCellFace_of_inc (by simpa [plaquette_apply] using hy2)))
        have hμv : μ ∉ v.dirs := fun hm ↦ absurd
          ((hv_c1.2.1 μ hm).symm.trans (by simpa [c₁'] using hv_c1'.2.1 μ hm))
          (zmod_add_one_ne hL2 (c₁.pos μ)).symm
        have hv_mu : v.pos μ = c₁.pos μ + 1 := by
          rcases hv_c1.2.2.2 μ (mem_sdiff.mpr ⟨hμ, hμv⟩) with h1 | h1
          · rcases hv_c1'.2.2.2 μ (mem_sdiff.mpr ⟨hμ, hμv⟩) with h2 | h2
            · exact absurd (h1.symm.trans (by simpa [c₁'] using h2))
                (zmod_add_one_ne hL2 (c₁.pos μ)).symm
            · exact absurd (h1.symm.trans (by simpa [c₁', add_assoc] using h2))
                (zmod_add_two_ne hL (c₁.pos μ)).symm
          · exact h1
        have hne_diff : (c₁.dirs \ insert μ v.dirs).Nonempty := by
          by_contra hem
          rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
          have hle := (Finset.card_le_card hem).trans (card_insert_le μ v.dirs)
          rw [c₁.card_eq, v.card_eq] at hle; omega
        rcases hne_diff with ⟨ν, hν⟩
        rcases mem_sdiff.mp hν with ⟨hνc1, hν_ins⟩
        have hνμ : ν ≠ μ := fun h ↦ hν_ins (h ▸ mem_insert_self μ v.dirs)
        have hνv : ν ∉ v.dirs := fun h ↦ hν_ins (mem_insert_of_mem h)
        let a₀ : Cell D L (q + 1) :=
          ⟨if v.pos ν = c₁.pos ν then c₁.pos else c₁.pos + unitVec D L ν, c₁.dirs.erase ν,
            by rw [card_erase_of_mem hνc1, c₁.card_eq]; omega⟩
        let b₀ : Cell D L (q + 1) := ⟨a₀.pos + unitVec D L μ, c₁.dirs.erase ν, a₀.card_eq⟩
        let e₀ : Cell D L q := ⟨b₀.pos, (c₁.dirs.erase ν).erase μ, by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hνμ.symm, hμ⟩), a₀.card_eq]; omega⟩
        have ha₀1 : plaquette c₁ a₀ ≠ 0 := by
          rw [plaquette_apply, inc_eq_of_mem_erase c₁ a₀ hνc1 rfl]
          by_cases hvν : v.pos ν = c₁.pos ν
          · have hne : c₁.pos ≠ c₁.pos + unitVec D L ν := (add_unitVec_ne_self hL2 c₁.pos ν).symm
            have hpos : a₀.pos = c₁.pos := by simp [a₀, hvν]
            rw [hpos]; simp [hne]
          · have hne : c₁.pos + unitVec D L ν ≠ c₁.pos := add_unitVec_ne_self hL2 c₁.pos ν
            have hpos : a₀.pos = c₁.pos + unitVec D L ν := by simp [a₀, hvν]
            rw [hpos]; simp [hne]
        have hb₀2 : plaquette c₁' b₀ ≠ 0 := by
          rw [plaquette_apply, inc_eq_of_mem_erase c₁' b₀ hνc1 rfl]
          by_cases hvν : v.pos ν = c₁.pos ν
          · have hne : c₁'.pos ≠ c₁'.pos + unitVec D L ν :=
              (add_unitVec_ne_self hL2 c₁'.pos ν).symm
            have hpos : b₀.pos = c₁'.pos := by simp [b₀, a₀, c₁', hvν]
            rw [hpos]; simp [hne]
          · have hne : c₁'.pos + unitVec D L ν ≠ c₁'.pos := add_unitVec_ne_self hL2 c₁'.pos ν
            have hpos : b₀.pos = c₁'.pos + unitVec D L ν := by
              simp [b₀, a₀, c₁', hvν, add_right_comm]
            rw [hpos]; simp [hne]
        have ha₀2 : plaquette c₁' a₀ = 0 := by
          by_contra hnz
          have hmem : μ ∈ a₀.dirs := mem_erase.mpr ⟨hνμ.symm, hμ⟩
          rw [(plaquette_shift_overlap hL c₁ μ a₀ hnz ha₀1).2] at hmem
          exact notMem_erase μ c₁.dirs hmem
        have hb₀1 : plaquette c₁ b₀ = 0 := by
          by_contra hnz
          have hmem : μ ∈ b₀.dirs := mem_erase.mpr ⟨hνμ.symm, hμ⟩
          rw [(plaquette_shift_overlap hL c₁ μ b₀ hb₀2 hnz).2] at hmem
          exact notMem_erase μ c₁.dirs hmem
        have ha₀C : C' a₀ ≠ 0 := by
          dsimp only [C']; rw [Pi.add_apply, ha₀2, zero_add]; exact ha₀1
        have hb₀C : C' b₀ ≠ 0 := by
          dsimp only [C']; rw [Pi.add_apply, hb₀1, add_zero]; exact hb₀2
        have hv_nu := hv_c1.2.2.2 ν (mem_sdiff.mpr ⟨hνc1, hνv⟩)
        have ha₀_nu : a₀.pos ν = v.pos ν := by
          dsimp only [a₀]; split_ifs with h
          · exact h.symm
          · rcases hv_nu with h1 | h2
            · exact absurd h1 h
            · simp [h2]
        have ha₀_ne : ∀ α, α ≠ ν → a₀.pos α = c₁.pos α := fun α hα ↦ by
          dsimp only [a₀]; split_ifs <;> simp [unitVec_ne D L hα]
        have hva₀ : IsCellFace v a₀ := by
          rw [isCellFace_iff_pos_dirs hL2 (by omega)]
          refine ⟨fun α hα ↦ mem_erase.mpr ⟨fun h ↦ hνv (h ▸ hα), hv_c1.1 hα⟩, ?_, ?_, ?_⟩
          · intro α hα
            have hαν : α ≠ ν := fun h ↦ hνv (h ▸ hα)
            rw [ha₀_ne α hαν, hv_c1.2.1 α hα]
          · intro α hα
            by_cases hαν : α = ν
            · rw [hαν]; exact ha₀_nu.symm
            · have hαc : α ∉ c₁.dirs := fun hm ↦ hα (mem_erase.mpr ⟨hαν, hm⟩)
              rw [ha₀_ne α hαν, hv_c1.2.2.1 α hαc]
          · intro α hα
            rcases mem_sdiff.mp hα with ⟨hαa, hαv⟩
            rw [ha₀_ne α (mem_erase.mp hαa).1]
            exact hv_c1.2.2.2 α (mem_sdiff.mpr ⟨(mem_erase.mp hαa).2, hαv⟩)
        have hvb₀ : IsCellFace v b₀ := by
          rw [isCellFace_iff_pos_dirs hL2 (by omega)]
          refine ⟨fun α hα ↦ mem_erase.mpr ⟨fun h ↦ hνv (h ▸ hα), hv_c1.1 hα⟩, ?_, ?_, ?_⟩
          · intro α hα
            have hαμ : α ≠ μ := fun h ↦ hμv (h ▸ hα)
            have hαν : α ≠ ν := fun h ↦ hνv (h ▸ hα)
            simp [b₀, unitVec_ne D L hαμ, ha₀_ne α hαν, hv_c1.2.1 α hα]
          · intro α hα
            have hαμ : α ≠ μ := fun h ↦ hα (h ▸ mem_erase.mpr ⟨hνμ.symm, hμ⟩)
            by_cases hαν : α = ν
            · rw [hαν]; simp [b₀, unitVec_ne D L hνμ, ha₀_nu]
            · have hαc : α ∉ c₁.dirs := fun hm ↦ hα (mem_erase.mpr ⟨hαν, hm⟩)
              simp [b₀, unitVec_ne D L hαμ, ha₀_ne α hαν, hv_c1.2.2.1 α hαc]
          · intro α hα
            rcases mem_sdiff.mp hα with ⟨hαb, hαv⟩
            by_cases hαμ : α = μ
            · left; rw [hαμ]; simp [b₀, ha₀_ne μ hνμ.symm, hv_mu]
            · simp only [b₀, Pi.add_apply, unitVec_ne D L hαμ, add_zero,
                ha₀_ne α (mem_erase.mp hαb).1]
              exact hv_c1.2.2.2 α (mem_sdiff.mpr ⟨(mem_erase.mp hαb).2, hαv⟩)
        have hve₀ : IsCellFace v e₀ := by
          rw [isCellFace_iff_pos_dirs hL2 (by omega)]
          refine ⟨fun α hα ↦ mem_erase.mpr ⟨fun h ↦ hμv (h ▸ hα),
            mem_erase.mpr ⟨fun h ↦ hνv (h ▸ hα), hv_c1.1 hα⟩⟩, ?_, ?_, ?_⟩
          · intro α hα
            exact (isCellFace_pos_dirs hL2 hvb₀).2.1 α hα
          · intro α hα
            by_cases hαμ : α = μ
            · rw [hαμ]; simp [e₀, b₀, ha₀_ne μ hνμ.symm, hv_mu]
            · have hαb : α ∉ b₀.dirs := fun hm ↦ hα (mem_erase.mpr ⟨hαμ, hm⟩)
              exact (isCellFace_pos_dirs hL2 hvb₀).2.2.1 α hαb
          · intro α hα
            rcases mem_sdiff.mp hα with ⟨hαe, hαv⟩
            exact (isCellFace_pos_dirs hL2 hvb₀).2.2.2 α
              (mem_sdiff.mpr ⟨mem_of_mem_erase hαe, hαv⟩)
        have hinca : inc a₀ e₀ ≠ 0 := by
          rw [inc_eq_of_mem_erase a₀ e₀ (mem_erase.mpr ⟨hνμ.symm, hμ⟩) rfl]
          have hne : a₀.pos + unitVec D L μ ≠ a₀.pos := add_unitVec_ne_self hL2 a₀.pos μ
          have hpos : e₀.pos = a₀.pos + unitVec D L μ := rfl
          rw [hpos]; simp [hne]
        have hincb : inc b₀ e₀ ≠ 0 := by
          rw [inc_eq_of_mem_erase b₀ e₀ (mem_erase.mpr ⟨hνμ.symm, hμ⟩) rfl]
          have hne : b₀.pos ≠ b₀.pos + unitVec D L μ := (add_unitVec_ne_self hL2 b₀.pos μ).symm
          have hpos : e₀.pos = b₀.pos := rfl
          rw [hpos]; simp [hne]
        have hstep1 := same_plaq c₁ hxC ha₀C hx1 ha₀1 hvx hva₀
        have hmid : Relation.ReflTransGen (LinkAdj C' v) a₀ b₀ :=
          Relation.ReflTransGen.single
            ((linkAdj_iff C' v a₀ b₀).mpr ⟨ha₀C, hb₀C, hva₀, hvb₀, e₀, hve₀, hinca, hincb⟩)
        have hstep2 := same_plaq c₁' hb₀C hyC hb₀2 hy2 hvb₀ hvy
        exact hstep1.trans (hmid.trans hstep2)
      by_cases ha1 : plaquette c₁ a = 0 <;> by_cases hb1 : plaquette c₁ b = 0
      · have ha2 : plaquette c₁' a ≠ 0 := fun h2 ↦ ha (by rw [Pi.add_apply, h2, ha1, add_zero])
        have hb2 : plaquette c₁' b ≠ 0 := fun h2 ↦ hb (by rw [Pi.add_apply, h2, hb1, add_zero])
        exact same_plaq c₁' ha hb ha2 hb2 hva hvb
      · have ha2 : plaquette c₁' a ≠ 0 := fun h2 ↦ ha (by rw [Pi.add_apply, h2, ha1, add_zero])
        have hrev := cross_plaq hb ha hb1 ha2 hvb hva
        clear ha1 hb1 ha2 hva hvb ha hb
        induction hrev with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ h ih => exact (Relation.ReflTransGen.single (linkAdj_symm h)).trans ih
      · have hb2 : plaquette c₁' b ≠ 0 := fun h2 ↦ hb (by rw [Pi.add_apply, h2, hb1, add_zero])
        exact cross_plaq ha hb ha1 hb2 hva hvb
      · exact same_plaq c₁ ha hb ha1 hb1 hva hvb

end Papers.arxiv_2507_06555

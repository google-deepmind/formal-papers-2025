module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12998.Complexity.ConvexNetwork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Solvability of Convex `SWAMP(r)` (Theorem `thr:poly`)

Proves the exact minimum `s`-`t` cut characterization of `convexNetwork k r inst` and derives
**Theorem `thr:poly`** (`main.tex:292–295`, citing Zhou et al. 2022): for every monotonic
discrete convex rational reward function `r` on `{0, ..., k}`, the decision problem
`SwampDecision k r` belongs to `Cslib.Complexity.P encSwampInstance`.

## Main definitions

* `Papers.arxiv_2506_12998.convexDecider`: polynomial-time decider for convex `SWAMP(r)`.

## Main results

* `Papers.arxiv_2506_12998.minCut_lt_iff_mem_swampDecision`: exact equivalence between
  `(convexNetwork k r inst).cutCapacity C_cut < scaledTotalReward k r inst` and
  `inst ∈ SwampDecision k r`.
* `Papers.arxiv_2506_12998.swampDecision_mem_P_of_convex`: **Theorem `thr:poly`** —
  if `r` is monotonic and convex on `{0, ..., k}`, then
  `SwampDecision k r ∈ P encSwampInstance`.
-/

public section

namespace Papers.arxiv_2506_12998

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Cslib.Algorithms.Lean.MaxFlow

/-! ### Exact minimum-cut characterization of `convexNetwork` -/

/-- Scaled integer score `F(S) = (nV + 1) · q · ∑_e w(e) · r_ℕ(|e ∩ S|)` for a subset `S`. -/
private def scaledScoreNat (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) (S : Finset ℕ) : ℕ :=
  convexScale inst *
    ((cleanedEdges inst).map fun e ↦ e.1 * scaledRewardNat k r (e.2.toFinset ∩ S).card).sum

private theorem scaledScoreNat_eq_fin_sum (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance)
    (S : Finset ℕ) :
    scaledScoreNat k r inst S =
      ∑ e : Fin (cleanedEdges inst).length,
        convexScale inst * (cleanedEdges inst)[e].1 *
          scaledRewardNat k r ((cleanedEdges inst)[e].2.toFinset ∩ S).card := by
  unfold scaledScoreNat
  rw [list_sum_map_eq_fin_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

private def cutToVerts (k : ℕ) (inst : SwampInstance)
    (A : Finset (Fin (convexNetSize k inst))) : Finset ℕ :=
  ((Finset.univ : Finset (Fin inst.distinctVertices.length)).filter
    fun u ↦ convexVNode k inst u ∈ A).image (fun u ↦ inst.distinctVertices[u])

private theorem cutToVerts_subset_vertices (k : ℕ) (inst : SwampInstance)
    (A : Finset (Fin (convexNetSize k inst))) {v : ℕ} (hv : v ∈ cutToVerts k inst A) :
    v ∈ inst.vertices := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
  exact inst.mem_distinctVertices.mp (List.getElem_mem u.2)

private theorem card_cutToVerts (k : ℕ) (inst : SwampInstance)
    (A : Finset (Fin (convexNetSize k inst))) :
    (cutToVerts k inst A).card =
      ((Finset.univ : Finset (Fin inst.distinctVertices.length)).filter
        fun u ↦ convexVNode k inst u ∈ A).card := by
  unfold cutToVerts
  exact Finset.card_image_of_injective _ fun u₁ u₂ h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff inst.nodup_distinctVertices).mp h)

private theorem cutCapacity_eq_sum_all {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (A : Finset V) :
    N.cutCapacity A = ∑ i : V, ∑ j : V, if i ∈ A ∧ j ∉ A then N.cap i j else 0 := by
  unfold Network.cutCapacity
  have hinner : ∀ i : V,
      (∑ j : V, if i ∈ A ∧ j ∉ A then N.cap i j else 0) =
        if i ∈ A then ∑ j ∈ Finset.univ \ A, N.cap i j else 0 := by
    intro i
    rw [← Finset.sum_filter]
    by_cases hi : i ∈ A
    · simp only [hi, true_and, ↓reduceIte]
      congr 1; ext j; simp [Finset.mem_sdiff]
    · simp only [hi, false_and, ↓reduceIte, Finset.filter_false, Finset.sum_empty]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  congr 1; ext x; simp

private theorem finset_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

/-- Shared hinge summation across all cleaned edges of `inst`. -/
private theorem sum_hinge_cleanedEdges {k : ℕ} {r : ℕ → ℚ}
    (hr : IsMonotoneRewardQ k r) (hconv : IsConvexRewardQ k r)
    {inst : SwampInstance} (hmax : inst.MaxEdgeSizeLe k) (S : Finset ℕ) :
    scaledScoreNat k r inst S +
      ((∑ e : Fin (cleanedEdges inst).length,
          convexScale inst * (cleanedEdges inst)[e].1 * convexSlope1 k r *
            ((cleanedEdges inst)[e].2.toFinset \ S).card) +
      (∑ e : Fin (cleanedEdges inst).length, ∑ t ∈ Finset.Ico 1 (cleanedEdges inst)[e].2.length,
        convexScale inst * (cleanedEdges inst)[e].1 * convexDiff2 k r t *
          min ((cleanedEdges inst)[e].2.length - t)
            ((cleanedEdges inst)[e].2.toFinset \ S).card)) =
    scaledTotalReward k r inst := by
  rw [scaledScoreNat_eq_fin_sum, scaledTotalReward_eq_fin_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hcard_add : ((cleanedEdges inst)[e].2.toFinset ∩ S).card +
      ((cleanedEdges inst)[e].2.toFinset \ S).card = (cleanedEdges inst)[e].2.length := by
    rw [add_comm, Finset.card_sdiff_add_card_inter,
      List.toFinset_card_of_nodup (nodup_cleanedEdge inst e)]
  have hle_len : ((cleanedEdges inst)[e].2.toFinset ∩ S).card ≤
      (cleanedEdges inst)[e].2.length := by omega
  have hsdiff_eq : ((cleanedEdges inst)[e].2.toFinset \ S).card =
      (cleanedEdges inst)[e].2.length - ((cleanedEdges inst)[e].2.toFinset ∩ S).card := by omega
  have hid := convex_cut_hinge_identity k hr hconv hle_len (length_cleanedEdge_le hmax e)
  rw [hsdiff_eq]
  calc convexScale inst * (cleanedEdges inst)[e].1 *
          scaledRewardNat k r ((cleanedEdges inst)[e].2.toFinset ∩ S).card +
        (convexScale inst * (cleanedEdges inst)[e].1 * convexSlope1 k r *
            ((cleanedEdges inst)[e].2.length - ((cleanedEdges inst)[e].2.toFinset ∩ S).card) +
          ∑ t ∈ Finset.Ico 1 (cleanedEdges inst)[e].2.length,
            convexScale inst * (cleanedEdges inst)[e].1 * convexDiff2 k r t *
              min ((cleanedEdges inst)[e].2.length - t)
                ((cleanedEdges inst)[e].2.length - ((cleanedEdges inst)[e].2.toFinset ∩ S).card))
      = convexScale inst * (cleanedEdges inst)[e].1 *
          (scaledRewardNat k r ((cleanedEdges inst)[e].2.toFinset ∩ S).card +
            (convexSlope1 k r *
                ((cleanedEdges inst)[e].2.length - ((cleanedEdges inst)[e].2.toFinset ∩ S).card) +
              ∑ t ∈ Finset.Ico 1 (cleanedEdges inst)[e].2.length,
                convexDiff2 k r t *
                  min ((cleanedEdges inst)[e].2.length - t)
                    ((cleanedEdges inst)[e].2.length -
                      ((cleanedEdges inst)[e].2.toFinset ∩ S).card))) := by
        rw [mul_add, mul_add, Finset.mul_sum]
        congr 2
        · ring
        · refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ = convexScale inst * (cleanedEdges inst)[e].1 *
          scaledRewardNat k r (cleanedEdges inst)[e].2.length := by rw [hid]

/-- Shared rewrite of `∑ t ∈ Ico 1 m, f t` as an indicator sum over `Fin k`. -/
private theorem sum_Ico_eq_sum_fin {k m : ℕ} (hmk : m ≤ k) (f : ℕ → ℕ) :
    ∑ t ∈ Finset.Ico 1 m, f t =
      ∑ t : Fin k, if 1 ≤ t.1 ∧ t.1 < m then f t.1 else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (t : ℕ) (ht : t ∈ Finset.Ico 1 m) ↦
      (⟨t, (Finset.mem_Ico.mp ht).2.trans_le hmk⟩ : Fin k))
    (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp ht⟩)
    (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
    (fun t ht ↦ ⟨t.1, Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Shared cardinality identity relating `|e \ S|` to vertex nodes `u ∉ A`. -/
private theorem card_sdiff_eq_filter {k : ℕ} {inst : SwampInstance}
    {A : Finset (Fin (convexNetSize k inst))} {S : Finset ℕ}
    (hmemS : ∀ u : Fin inst.distinctVertices.length,
      inst.distinctVertices[u] ∈ S ↔ convexVNode k inst u ∈ A)
    (e : Fin (cleanedEdges inst).length) :
    ((cleanedEdges inst)[e].2.toFinset \ S).card =
      ((Finset.univ : Finset (Fin inst.distinctVertices.length)).filter
        fun u ↦ inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2 ∧
          convexVNode k inst u ∉ A).card := by
  have himg : ((Finset.univ : Finset (Fin inst.distinctVertices.length)).filter
      fun u ↦ inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2 ∧
        convexVNode k inst u ∉ A).image (fun u ↦ inst.distinctVertices[u]) =
      (cleanedEdges inst)[e].2.toFinset \ S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, fun hS ↦ h2 ((hmemS u).mp hS)⟩
    · rintro ⟨hxe, hxS⟩
      have hxV : x ∈ inst.distinctVertices := mem_cleanedEdge_mem_distinctVertices inst e hxe
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxV
      exact ⟨⟨idx, hidx⟩, ⟨hxe, fun hA' ↦ hxS ((hmemS ⟨idx, hidx⟩).mpr hA')⟩, rfl⟩
  rw [← himg]
  exact Finset.card_image_of_injective _ fun u₁ u₂ h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff inst.nodup_distinctVertices).mp h)

/-- Shared sum of `s → Uset` crossing arcs for any `s`-`t` cut `A` whose vertex-side matches `S`. -/
private theorem sum_s_Uset_eq {k : ℕ} {r : ℕ → ℚ} {inst : SwampInstance}
    {A : Finset (Fin (convexNetSize k inst))} {S : Finset ℕ}
    (hsA : (convexNetwork k r inst).s ∈ A)
    (hmemS : ∀ u : Fin inst.distinctVertices.length,
      inst.distinctVertices[u] ∈ S ↔ convexVNode k inst u ∈ A) :
    (∑ j ∈ (Finset.univ.image (convexVNode k inst)),
      if (convexNetwork k r inst).s ∈ A ∧ j ∉ A then
        (convexNetwork k r inst).cap (convexNetwork k r inst).s j
      else 0) =
      ∑ e : Fin (cleanedEdges inst).length,
        convexScale inst * (cleanedEdges inst)[e].1 * convexSlope1 k r *
          ((cleanedEdges inst)[e].2.toFinset \ S).card := by
  rw [Finset.sum_image (fun _ _ _ _ h ↦ convexVNode_injective k inst h)]
  simp_rw [hsA, true_and, convexNetwork_cap_s_vNode]
  have h1 : ∀ u : Fin inst.distinctVertices.length,
      (if convexVNode k inst u ∉ A then
        ∑ e : Fin (cleanedEdges inst).length,
          if inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2 then
            convexScale inst * (cleanedEdges inst)[e].1 * convexSlope1 k r else 0
      else 0) =
      ∑ e : Fin (cleanedEdges inst).length,
        if inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2 ∧ convexVNode k inst u ∉ A then
          convexScale inst * (cleanedEdges inst)[e].1 * convexSlope1 k r else 0 := by
    intro u
    by_cases hu : convexVNode k inst u ∈ A <;> simp [hu]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, card_sdiff_eq_filter hmemS e]

/-- Core cut-capacity lower bound for Zhou et al.'s convex flow network. -/
private theorem convexNetwork_cut_identity {k : ℕ} {r : ℕ → ℚ}
    (hr : IsMonotoneRewardQ k r) (hconv : IsConvexRewardQ k r)
    {inst : SwampInstance} (hmax : inst.MaxEdgeSizeLe k)
    (A : Finset (Fin (convexNetSize k inst))) (hA : (convexNetwork k r inst).IsCut A) :
    let S := cutToVerts k inst A
    scaledTotalReward k r inst + convexAlphaInt k r inst * S.card ≤
      (convexNetwork k r inst).cutCapacity A + scaledScoreNat k r inst S := by
  intro S
  have hmemS : ∀ u : Fin inst.distinctVertices.length,
      inst.distinctVertices[u] ∈ S ↔ convexVNode k inst u ∈ A := by
    intro u
    constructor
    · intro h
      obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp h
      have : u' = u := Fin.ext ((List.Nodup.getElem_inj_iff inst.nodup_distinctVertices).mp heq)
      subst this; exact (Finset.mem_filter.mp hu').2
    · intro h
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩, rfl⟩
  let Uset : Finset (Fin (convexNetSize k inst)) := Finset.univ.image (convexVNode k inst)
  let Zset : Finset (Fin (convexNetSize k inst)) :=
    (Finset.univ : Finset (Fin (cleanedEdges inst).length × Fin k)).image
      fun p ↦ convexZNode k inst p.1 p.2
  have hdisj_sU : Disjoint ({(convexNetwork k r inst).s} : Finset _) Uset := by
    rw [Finset.disjoint_singleton_left]
    intro h; obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
    exact convexVNode_ne_s k r inst u hu
  have hdisj_sZ : Disjoint ({(convexNetwork k r inst).s} : Finset _) Zset := by
    rw [Finset.disjoint_singleton_left]
    intro h; obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
    exact convexZNode_ne_s k r inst p.1 p.2 hp
  have hdisj_UZ : Disjoint Uset Zset := by
    rw [Finset.disjoint_left]
    intro x hxU hxZ
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxU
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hxZ
    exact convexVNode_ne_zNode k inst u p.1 p.2 hp.symm
  have hsum_ge :
      (∑ j : Fin (convexNetSize k inst),
        if (convexNetwork k r inst).s ∈ A ∧ j ∉ A then
          (convexNetwork k r inst).cap (convexNetwork k r inst).s j else 0) +
      (∑ i ∈ Uset, ∑ j : Fin (convexNetSize k inst),
        if i ∈ A ∧ j ∉ A then (convexNetwork k r inst).cap i j else 0) +
      (∑ i ∈ Zset, ∑ j : Fin (convexNetSize k inst),
        if i ∈ A ∧ j ∉ A then (convexNetwork k r inst).cap i j else 0) ≤
      (convexNetwork k r inst).cutCapacity A := by
    rw [cutCapacity_eq_sum_all]
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i ↦ ∑ j : Fin (convexNetSize k inst),
        if i ∈ A ∧ j ∉ A then (convexNetwork k r inst).cap i j else 0)
      (Finset.subset_univ (({(convexNetwork k r inst).s} ∪ Uset) ∪ Zset))
      (fun _ _ _ ↦ Nat.zero_le _)
    rwa [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_sZ, hdisj_UZ⟩),
      Finset.sum_union hdisj_sU, Finset.sum_singleton] at h
  have hs_split :
      (∑ j ∈ Uset, if (convexNetwork k r inst).s ∈ A ∧ j ∉ A then
        (convexNetwork k r inst).cap (convexNetwork k r inst).s j else 0) +
      (∑ j ∈ Zset, if (convexNetwork k r inst).s ∈ A ∧ j ∉ A then
        (convexNetwork k r inst).cap (convexNetwork k r inst).s j else 0) ≤
      ∑ j : Fin (convexNetSize k inst),
        if (convexNetwork k r inst).s ∈ A ∧ j ∉ A then
          (convexNetwork k r inst).cap (convexNetwork k r inst).s j else 0 := by
    rw [← Finset.sum_union hdisj_UZ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
  have hU_ge : convexAlphaInt k r inst * S.card ≤
      ∑ i ∈ Uset, ∑ j : Fin (convexNetSize k inst),
        if i ∈ A ∧ j ∉ A then (convexNetwork k r inst).cap i j else 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ convexVNode_injective k inst h)]
    have h1 : ∑ u : Fin inst.distinctVertices.length,
          (if convexVNode k inst u ∈ A then convexAlphaInt k r inst else 0) ≤
        ∑ u : Fin inst.distinctVertices.length, ∑ j : Fin (convexNetSize k inst),
          if convexVNode k inst u ∈ A ∧ j ∉ A then
            (convexNetwork k r inst).cap (convexVNode k inst u) j else 0 := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hsingle := Finset.single_le_sum
        (f := fun j ↦ if convexVNode k inst u ∈ A ∧ j ∉ A then
          (convexNetwork k r inst).cap (convexVNode k inst u) j else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (convexNetwork k r inst).t)
      simpa [hA.2, convexNetwork_cap_vNode_t] using hsingle
    refine le_trans ?_ h1
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, card_cutToVerts]
  have hsU_eq := sum_s_Uset_eq (r := r) hA.1 hmemS
  have hZ_ge :
      ∑ e : Fin (cleanedEdges inst).length, ∑ t ∈ Finset.Ico 1 (cleanedEdges inst)[e].2.length,
        convexScale inst * (cleanedEdges inst)[e].1 * convexDiff2 k r t *
          min ((cleanedEdges inst)[e].2.length - t)
            ((cleanedEdges inst)[e].2.toFinset \ S).card ≤
      (∑ j ∈ Zset, if (convexNetwork k r inst).s ∈ A ∧ j ∉ A then
        (convexNetwork k r inst).cap (convexNetwork k r inst).s j else 0) +
      (∑ i ∈ Zset, ∑ j : Fin (convexNetSize k inst),
        if i ∈ A ∧ j ∉ A then (convexNetwork k r inst).cap i j else 0) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ convexZNode_injective k inst h),
      Finset.sum_image (fun _ _ _ _ h ↦ convexZNode_injective k inst h),
      ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [sum_Ico_eq_sum_fin (length_cleanedEdge_le hmax e)]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases ht : 1 ≤ t.1 ∧ t.1 < (cleanedEdges inst)[e].2.length
    · simp only [ht, and_self, ↓reduceIte]
      by_cases hzA : convexZNode k inst e t ∈ A
      · have hz_out : convexScale inst * (cleanedEdges inst)[e].1 * convexDiff2 k r t.1 *
              ((cleanedEdges inst)[e].2.toFinset \ S).card ≤
            ∑ j : Fin (convexNetSize k inst),
              if convexZNode k inst e t ∈ A ∧ j ∉ A then
                (convexNetwork k r inst).cap (convexZNode k inst e t) j else 0 := by
          refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Uset)
            (fun _ _ _ ↦ Nat.zero_le _))
          rw [Finset.sum_image (fun _ _ _ _ h ↦ convexVNode_injective k inst h)]
          simp_rw [hzA, true_and, convexNetwork_cap_zNode_vNode]
          have h1 : ∑ u : Fin inst.distinctVertices.length,
              (if convexVNode k inst u ∉ A then
                if 1 ≤ t.1 ∧ t.1 < (cleanedEdges inst)[e].2.length ∧
                    inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2 then
                  convexScale inst * (cleanedEdges inst)[e].1 * convexDiff2 k r t.1 else 0
              else 0) =
              ∑ u : Fin inst.distinctVertices.length,
                if inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2 ∧
                    convexVNode k inst u ∉ A then
                  convexScale inst * (cleanedEdges inst)[e].1 * convexDiff2 k r t.1 else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases h1 : convexVNode k inst u ∈ A <;>
              by_cases h2 : inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2
            · simp [h1]
            · simp [h1]
            · simp only [h1, not_false_eq_true, ↓reduceIte, ht.1, ht.2, h2, and_self]
            · simp only [h1, not_false_eq_true, ↓reduceIte, h2, and_false, false_and]
          rw [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
            card_sdiff_eq_filter hmemS e]
        exact le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
          (le_trans hz_out (Nat.le_add_left _ _))
      · have hsz : convexScale inst * (cleanedEdges inst)[e].1 * convexDiff2 k r t.1 *
              ((cleanedEdges inst)[e].2.length - t.1) ≤
            if (convexNetwork k r inst).s ∈ A ∧ convexZNode k inst e t ∉ A then
              (convexNetwork k r inst).cap (convexNetwork k r inst).s (convexZNode k inst e t)
            else 0 := by
          simp only [hA.1, hzA, not_false_eq_true, and_self, ↓reduceIte,
            convexNetwork_cap_s_zNode, ht.1, ht.2, le_refl]
        exact le_trans (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))
          (le_trans hsz (Nat.le_add_right _ _))
    · simp only [ht, ↓reduceIte, Nat.zero_le]
  have hsum_id := sum_hinge_cleanedEdges hr hconv hmax S
  linarith

/-- Matching cut upper bound: for any `S ⊆ inst.vertices`, there is an `s`-`t` cut `A`
achieving `cutCapacity A + F(S) ≤ F(V) + α_int · |S|`. -/
private theorem exists_cut_convexNetwork_le {k : ℕ} {r : ℕ → ℚ}
    (hr : IsMonotoneRewardQ k r) (hconv : IsConvexRewardQ k r)
    {inst : SwampInstance} (hmax : inst.MaxEdgeSizeLe k)
    {S : Finset ℕ} (hSV : ∀ v ∈ S, v ∈ inst.vertices) :
    ∃ A : Finset (Fin (convexNetSize k inst)),
      (convexNetwork k r inst).IsCut A ∧
      (convexNetwork k r inst).cutCapacity A + scaledScoreNat k r inst S ≤
        scaledTotalReward k r inst + convexAlphaInt k r inst * S.card := by
  let A : Finset (Fin (convexNetSize k inst)) :=
    ({(convexNetwork k r inst).s} ∪
      ((Finset.univ : Finset (Fin inst.distinctVertices.length)).filter
        fun u ↦ inst.distinctVertices[u] ∈ S).image (convexVNode k inst)) ∪
    ((Finset.univ : Finset (Fin (cleanedEdges inst).length × Fin k)).filter
      fun p ↦ p.2.1 ≤ ((cleanedEdges inst)[p.1].2.toFinset ∩ S).card).image
        (fun p ↦ convexZNode k inst p.1 p.2)
  have hA_cut : (convexNetwork k r inst).IsCut A := by
    refine ⟨by simp [A], ?_⟩
    simp only [A, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, not_or, not_exists, not_and]
    refine ⟨⟨(convexNetwork_s_ne_t k r inst).symm, fun u _ h ↦ convexVNode_ne_t k r inst u h⟩,
      fun p _ h ↦ convexZNode_ne_t k r inst p.1 p.2 h⟩
  refine ⟨A, hA_cut, ?_⟩
  have hA_v : ∀ u : Fin inst.distinctVertices.length,
      convexVNode k inst u ∈ A ↔ inst.distinctVertices[u] ∈ S := by
    intro u
    simp only [A, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ((h | ⟨u', hu', heq⟩) | ⟨p, _, heq⟩)
      · exact False.elim (convexVNode_ne_s k r inst u h)
      · exact (convexVNode_injective k inst heq) ▸ hu'
      · exact False.elim (convexVNode_ne_zNode k inst u p.1 p.2 heq.symm)
    · intro hu; exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
  have hmemS : ∀ u : Fin inst.distinctVertices.length,
      inst.distinctVertices[u] ∈ S ↔ convexVNode k inst u ∈ A := fun u ↦ (hA_v u).symm
  have hA_z : ∀ (e : Fin (cleanedEdges inst).length) (t : Fin k),
      convexZNode k inst e t ∈ A ↔ t.1 ≤ ((cleanedEdges inst)[e].2.toFinset ∩ S).card := by
    intro e t
    simp only [A, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ((h | ⟨u, _, heq⟩) | ⟨p, hp, heq⟩)
      · exact False.elim (convexZNode_ne_s k r inst e t h)
      · exact False.elim (convexVNode_ne_zNode k inst u e t heq)
      · have hp' : p = (e, t) := convexZNode_injective k inst heq
        subst hp'; exact hp
    · intro ht; exact Or.inr ⟨(e, t), ht, rfl⟩
  have hScard : ((Finset.univ : Finset (Fin inst.distinctVertices.length)).filter
      fun u ↦ convexVNode k inst u ∈ A).card = S.card := by
    have himg : ((Finset.univ : Finset (Fin inst.distinctVertices.length)).filter
        fun u ↦ convexVNode k inst u ∈ A).image (fun u ↦ inst.distinctVertices[u]) = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hA_v]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hxS
        have hxV : x ∈ inst.distinctVertices := inst.mem_distinctVertices.mpr (hSV x hxS)
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxV
        exact ⟨⟨idx, hidx⟩, hxS, rfl⟩
    rw [← himg]
    exact (Finset.card_image_of_injective _ fun u₁ u₂ h ↦
      Fin.ext ((List.Nodup.getElem_inj_iff inst.nodup_distinctVertices).mp h)).symm
  let Uset : Finset (Fin (convexNetSize k inst)) := Finset.univ.image (convexVNode k inst)
  let Zset : Finset (Fin (convexNetSize k inst)) :=
    (Finset.univ : Finset (Fin (cleanedEdges inst).length × Fin k)).image
      fun p ↦ convexZNode k inst p.1 p.2
  have huniv_eq : (Finset.univ : Finset (Fin (convexNetSize k inst))) =
      (({(convexNetwork k r inst).s} ∪ {(convexNetwork k r inst).t}) ∪ Uset) ∪ Zset := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      true_iff, Uset, Zset]
    rcases convexNetwork_node_cases k r inst x with rfl | rfl | ⟨u, rfl⟩ | ⟨e, t, rfl⟩
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr ⟨u, trivial, rfl⟩)
    · exact Or.inr ⟨(e, t), trivial, rfl⟩
  have hsum_le_union : ∀ (f : Fin (convexNetSize k inst) → ℕ),
      ∑ x : Fin (convexNetSize k inst), f x ≤
        f (convexNetwork k r inst).s + f (convexNetwork k r inst).t +
          (∑ x ∈ Uset, f x) + ∑ x ∈ Zset, f x := by
    intro f
    conv_lhs => rw [huniv_eq]
    calc ∑ x ∈ (({(convexNetwork k r inst).s} ∪ {(convexNetwork k r inst).t}) ∪ Uset) ∪ Zset, f x
        ≤ (∑ x ∈ ({(convexNetwork k r inst).s} ∪ {(convexNetwork k r inst).t}) ∪ Uset, f x) +
            ∑ x ∈ Zset, f x := finset_sum_union_le _ _ _
      _ ≤ ((∑ x ∈ {(convexNetwork k r inst).s} ∪ {(convexNetwork k r inst).t}, f x) +
            ∑ x ∈ Uset, f x) + ∑ x ∈ Zset, f x :=
          Nat.add_le_add_right (finset_sum_union_le _ _ _) _
      _ ≤ ((f (convexNetwork k r inst).s + f (convexNetwork k r inst).t) +
            ∑ x ∈ Uset, f x) + ∑ x ∈ Zset, f x := by
          refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
          simpa using finset_sum_union_le {(convexNetwork k r inst).s}
            {(convexNetwork k r inst).t} f
  have ht_zero : (∑ j : Fin (convexNetSize k inst),
      if (convexNetwork k r inst).t ∈ A ∧ j ∉ A then
        (convexNetwork k r inst).cap (convexNetwork k r inst).t j else 0) = 0 := by
    simp [hA_cut.2]
  have hU_le : (∑ i ∈ Uset, ∑ j : Fin (convexNetSize k inst),
      if i ∈ A ∧ j ∉ A then (convexNetwork k r inst).cap i j else 0) ≤
      convexAlphaInt k r inst * S.card := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ convexVNode_injective k inst h)]
    have hrow : ∀ u : Fin inst.distinctVertices.length,
        (∑ j : Fin (convexNetSize k inst),
          if convexVNode k inst u ∈ A ∧ j ∉ A then
            (convexNetwork k r inst).cap (convexVNode k inst u) j else 0) ≤
        if convexVNode k inst u ∈ A then convexAlphaInt k r inst else 0 := by
      intro u
      refine (hsum_le_union _).trans ?_
      have hU0 : (∑ j ∈ Uset, if convexVNode k inst u ∈ A ∧ j ∉ A then
          (convexNetwork k r inst).cap (convexVNode k inst u) j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp hj
        simp [convexNetwork_cap_vNode_of_ne_t k r inst u (convexVNode_ne_t k r inst u')]
      have hZ0 : (∑ j ∈ Zset, if convexVNode k inst u ∈ A ∧ j ∉ A then
          (convexNetwork k r inst).cap (convexVNode k inst u) j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
        simp [convexNetwork_cap_vNode_of_ne_t k r inst u (convexZNode_ne_t k r inst p.1 p.2)]
      simp [hA_cut.1, hA_cut.2, hU0, hZ0, convexNetwork_cap_vNode_t]
    calc _ ≤ ∑ u : Fin inst.distinctVertices.length,
            if convexVNode k inst u ∈ A then convexAlphaInt k r inst else 0 :=
          Finset.sum_le_sum fun u _ ↦ hrow u
      _ = convexAlphaInt k r inst * S.card := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, hScard]
  have hs_le : (∑ j : Fin (convexNetSize k inst),
        if (convexNetwork k r inst).s ∈ A ∧ j ∉ A then
          (convexNetwork k r inst).cap (convexNetwork k r inst).s j else 0) ≤
      (∑ j ∈ Uset, if (convexNetwork k r inst).s ∈ A ∧ j ∉ A then
        (convexNetwork k r inst).cap (convexNetwork k r inst).s j else 0) +
      (∑ j ∈ Zset, if (convexNetwork k r inst).s ∈ A ∧ j ∉ A then
        (convexNetwork k r inst).cap (convexNetwork k r inst).s j else 0) := by
    refine (hsum_le_union _).trans ?_
    simp [hA_cut.1, convexNetwork_cap_s_t]
  have hsU_eq := sum_s_Uset_eq (r := r) hA_cut.1 hmemS
  have hZ_le :
      (∑ j ∈ Zset, if (convexNetwork k r inst).s ∈ A ∧ j ∉ A then
        (convexNetwork k r inst).cap (convexNetwork k r inst).s j else 0) +
      (∑ i ∈ Zset, ∑ j : Fin (convexNetSize k inst),
        if i ∈ A ∧ j ∉ A then (convexNetwork k r inst).cap i j else 0) ≤
      ∑ e : Fin (cleanedEdges inst).length, ∑ t ∈ Finset.Ico 1 (cleanedEdges inst)[e].2.length,
        convexScale inst * (cleanedEdges inst)[e].1 * convexDiff2 k r t *
          min ((cleanedEdges inst)[e].2.length - t)
            ((cleanedEdges inst)[e].2.toFinset \ S).card := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ convexZNode_injective k inst h),
      Finset.sum_image (fun _ _ _ _ h ↦ convexZNode_injective k inst h),
      ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [sum_Ico_eq_sum_fin (length_cleanedEdge_le hmax e)]
    have hcard_add : ((cleanedEdges inst)[e].2.toFinset ∩ S).card +
        ((cleanedEdges inst)[e].2.toFinset \ S).card = (cleanedEdges inst)[e].2.length := by
      rw [add_comm, Finset.card_sdiff_add_card_inter,
        List.toFinset_card_of_nodup (nodup_cleanedEdge inst e)]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hz_out_le : (∑ j : Fin (convexNetSize k inst),
          if convexZNode k inst e t ∈ A ∧ j ∉ A then
            (convexNetwork k r inst).cap (convexZNode k inst e t) j else 0) ≤
        ∑ j ∈ Uset, if convexZNode k inst e t ∈ A ∧ j ∉ A then
          (convexNetwork k r inst).cap (convexZNode k inst e t) j else 0 := by
      refine (hsum_le_union _).trans ?_
      have ht0 : (convexNetwork k r inst).cap (convexZNode k inst e t)
          (convexNetwork k r inst).t = 0 :=
        convexNetwork_cap_zNode_of_not_vNode k r inst e t
          (fun u h ↦ convexVNode_ne_t k r inst u h.symm)
      have hZ0 : (∑ j ∈ Zset, if convexZNode k inst e t ∈ A ∧ j ∉ A then
          (convexNetwork k r inst).cap (convexZNode k inst e t) j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
        simp [convexNetwork_cap_zNode_of_not_vNode k r inst e t
          (fun u h ↦ convexVNode_ne_zNode k inst u p.1 p.2 h.symm)]
      simp [hA_cut.1, ht0, hZ0]
    by_cases ht : 1 ≤ t.1 ∧ t.1 < (cleanedEdges inst)[e].2.length
    · simp only [ht, and_self, ↓reduceIte]
      by_cases hzA : convexZNode k inst e t ∈ A
      · have hle_min : ((cleanedEdges inst)[e].2.toFinset \ S).card =
            min ((cleanedEdges inst)[e].2.length - t.1)
              ((cleanedEdges inst)[e].2.toFinset \ S).card := by
          have := (hA_z e t).mp hzA; omega
        have hsz0 : (if (convexNetwork k r inst).s ∈ A ∧ convexZNode k inst e t ∉ A then
            (convexNetwork k r inst).cap (convexNetwork k r inst).s (convexZNode k inst e t)
          else 0) = 0 := by simp [hzA]
        rw [hsz0, zero_add]
        refine hz_out_le.trans ?_
        rw [Finset.sum_image (fun _ _ _ _ h ↦ convexVNode_injective k inst h)]
        simp_rw [hzA, true_and, convexNetwork_cap_zNode_vNode]
        have h1 : ∑ u : Fin inst.distinctVertices.length,
            (if convexVNode k inst u ∉ A then
              if 1 ≤ t.1 ∧ t.1 < (cleanedEdges inst)[e].2.length ∧
                  inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2 then
                convexScale inst * (cleanedEdges inst)[e].1 * convexDiff2 k r t.1 else 0
            else 0) =
            ∑ u : Fin inst.distinctVertices.length,
              if inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2 ∧
                  convexVNode k inst u ∉ A then
                convexScale inst * (cleanedEdges inst)[e].1 * convexDiff2 k r t.1 else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases h1 : convexVNode k inst u ∈ A <;>
            by_cases h2 : inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2
          · simp [h1]
          · simp [h1]
          · simp only [h1, not_false_eq_true, ↓reduceIte, ht.1, ht.2, h2, and_self]
          · simp only [h1, not_false_eq_true, ↓reduceIte, h2, and_false, false_and]
        rw [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
          ← card_sdiff_eq_filter hmemS e, ← hle_min]
      · have hle_min : (cleanedEdges inst)[e].2.length - t.1 =
            min ((cleanedEdges inst)[e].2.length - t.1)
              ((cleanedEdges inst)[e].2.toFinset \ S).card := by
          have h1 : ¬ t.1 ≤ ((cleanedEdges inst)[e].2.toFinset ∩ S).card :=
            fun h ↦ hzA ((hA_z e t).mpr h)
          omega
        have hout0 : (∑ j : Fin (convexNetSize k inst),
            if convexZNode k inst e t ∈ A ∧ j ∉ A then
              (convexNetwork k r inst).cap (convexZNode k inst e t) j else 0) = 0 := by
          simp [hzA]
        rw [hout0, add_zero]
        simp only [hA_cut.1, hzA, not_false_eq_true, and_self, ↓reduceIte,
          convexNetwork_cap_s_zNode, ht.1, ht.2]
        rw [← hle_min]
    · simp only [ht, ↓reduceIte]
      have hU0 : (∑ j ∈ Uset, if convexZNode k inst e t ∈ A ∧ j ∉ A then
          (convexNetwork k r inst).cap (convexZNode k inst e t) j else 0) = 0 := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ convexVNode_injective k inst h)]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hnot3 : ¬ (1 ≤ t.1 ∧ t.1 < (cleanedEdges inst)[e].2.length ∧
            inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2) :=
          fun h ↦ ht ⟨h.1, h.2.1⟩
        simp only [convexNetwork_cap_zNode_vNode, hnot3, ↓reduceIte, ite_self]
      have hout0 : (∑ j : Fin (convexNetSize k inst),
          if convexZNode k inst e t ∈ A ∧ j ∉ A then
            (convexNetwork k r inst).cap (convexZNode k inst e t) j else 0) = 0 :=
        Nat.eq_zero_of_le_zero (hz_out_le.trans_eq hU0)
      rw [hout0, add_zero]
      simp only [convexNetwork_cap_s_zNode, ht, ↓reduceIte, ite_self, le_refl]
  have hmain := hsum_le_union (fun i ↦ ∑ j : Fin (convexNetSize k inst),
    if i ∈ A ∧ j ∉ A then (convexNetwork k r inst).cap i j else 0)
  rw [← cutCapacity_eq_sum_all] at hmain
  have hsum_id := sum_hinge_cleanedEdges hr hconv hmax S
  linarith

/-- Exact equivalence between the minimum `s`-`t` cut capacity of `convexNetwork` and
`SwampDecision k r` on valid instances with positive `thresholdNum`. -/
theorem minCut_lt_iff_mem_swampDecision {k : ℕ} {r : ℕ → ℚ}
    (hr : IsMonotoneRewardQ k r) (hconv : IsConvexRewardQ k r)
    {inst : SwampInstance} (hden : 0 < inst.thresholdDen) (hnum : 0 < inst.thresholdNum)
    (hmax : inst.MaxEdgeSizeLe k) {C_cut : Finset (Fin (convexNetSize k inst))}
    (hmin : (convexNetwork k r inst).IsMinCut C_cut) :
    (convexNetwork k r inst).cutCapacity C_cut < scaledTotalReward k r inst ↔
      inst ∈ SwampDecision k r := by
  have hDpos : 0 < rewardCommonDen k r := rewardCommonDen_pos k r
  have hscore_bridge : ∀ (S : Finset ℕ), (∀ v ∈ S, v ∈ inst.vertices) →
      (scaledScoreNat k r inst S : ℚ) =
        ((inst.distinctVertices.length + 1 : ℕ) : ℚ) * (rewardCommonDen k r : ℚ) *
          ((inst.thresholdDen : ℚ) *
            (inst.edges.map fun e ↦ (e.1 : ℚ) * r (e.2.toFinset ∩ S).card).sum) := by
    intro S hSV
    unfold scaledScoreNat
    rw [convexScale_eq, cleanedEdges_eq_map, Nat.cast_mul, Nat.cast_mul, Nat.cast_list_sum,
      List.map_map, List.map_map]
    have hmap_eq : (inst.edges.map ((Nat.cast ∘
          fun e : ℕ × List ℕ ↦ e.1 * scaledRewardNat k r (e.2.toFinset ∩ S).card) ∘
          (fun e : ℕ × List ℕ ↦ (e.1, inst.cleanEdgeVerts e.2)))) =
        (inst.edges.map fun e ↦ (rewardCommonDen k r : ℚ) *
          ((e.1 : ℚ) * r (e.2.toFinset ∩ S).card)) := by
      refine List.map_congr_left fun e he ↦ ?_
      dsimp only [Function.comp_apply]
      have hinter : (inst.cleanEdgeVerts e.2).toFinset ∩ S = e.2.toFinset ∩ S := by
        ext v
        simp only [Finset.mem_inter, List.mem_toFinset, SwampInstance.mem_cleanEdgeVerts]
        exact ⟨fun ⟨⟨hv1, _⟩, hvS⟩ ↦ ⟨hv1, hvS⟩, fun ⟨hv1, hvS⟩ ↦ ⟨⟨hv1, hSV v hvS⟩, hvS⟩⟩
      have hcard_le : (e.2.toFinset ∩ S).card ≤ k := by
        have hsub : e.2.toFinset ∩ S ⊆ e.2.toFinset.filter (· ∈ inst.vertices) := by
          intro v hv
          rw [Finset.mem_filter]
          exact ⟨(Finset.mem_inter.mp hv).1, hSV v (Finset.mem_inter.mp hv).2⟩
        exact (Finset.card_le_card hsub).trans (hmax.card_le e he)
      rw [hinter, Nat.cast_mul, scaledRewardNat_cast hr hcard_le]
      ring
    rw [hmap_eq, List.sum_map_mul_left]
    ring
  have hS_equiv : ∀ (S : Finset ℕ), S.Nonempty → (∀ v ∈ S, v ∈ inst.vertices) →
      (convexAlphaInt k r inst * S.card < scaledScoreNat k r inst S ↔
        (inst.thresholdNum : ℚ) * (S.card : ℚ) ≤
          (inst.thresholdDen : ℚ) *
            (inst.edges.map fun e ↦ (e.1 : ℚ) * r (e.2.toFinset ∩ S).card).sum) := by
    intro S hSne hSV
    have hScard_le : S.card ≤ inst.distinctVertices.length := by
      rw [inst.length_distinctVertices]
      refine Finset.card_le_card fun v hv ↦ List.mem_toFinset.mpr (hSV v hv)
    have hScard_pos : 0 < S.card := hSne.card_pos
    have hprod_ge1 : 1 ≤ (inst.distinctVertices.length + 1) * rewardCommonDen k r *
        inst.thresholdNum := by
      have : 0 < (inst.distinctVertices.length + 1) * rewardCommonDen k r * inst.thresholdNum :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hDpos) hnum
      omega
    have hiff_nat : convexAlphaInt k r inst * S.card < scaledScoreNat k r inst S ↔
        (inst.distinctVertices.length + 1) * rewardCommonDen k r * inst.thresholdNum * S.card ≤
          scaledScoreNat k r inst S := by
      rw [convexAlphaInt_eq]
      have hmul_sub : ((inst.distinctVertices.length + 1) * rewardCommonDen k r *
            inst.thresholdNum - 1) * S.card + S.card =
          (inst.distinctVertices.length + 1) * rewardCommonDen k r *
            inst.thresholdNum * S.card := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left S.card hprod_ge1)]
      have hdvd : (inst.distinctVertices.length + 1) ∣ scaledScoreNat k r inst S := by
        unfold scaledScoreNat
        rw [convexScale_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      obtain ⟨qS, hqS⟩ := hdvd
      have h1 : (inst.distinctVertices.length + 1) *
          (rewardCommonDen k r * inst.thresholdNum * S.card) =
          (inst.distinctVertices.length + 1) * rewardCommonDen k r *
            inst.thresholdNum * S.card := by
        ring
      constructor
      · intro hlt
        have hlt2 : (inst.distinctVertices.length + 1) *
            (rewardCommonDen k r * inst.thresholdNum * S.card) <
            (inst.distinctVertices.length + 1) * qS + S.card := by
          rw [h1, ← hqS]; omega
        have hMle : rewardCommonDen k r * inst.thresholdNum * S.card ≤ qS := by
          by_contra hgt
          have hge : qS + 1 ≤ rewardCommonDen k r * inst.thresholdNum * S.card := by omega
          have := Nat.mul_le_mul_left (inst.distinctVertices.length + 1) hge
          rw [mul_add, mul_one] at this
          omega
        rw [hqS, ← h1]
        exact Nat.mul_le_mul_left _ hMle
      · intro hle; omega
    rw [hiff_nat]
    have hpos_q : (0 : ℚ) < ((inst.distinctVertices.length + 1 : ℕ) : ℚ) *
        (rewardCommonDen k r : ℚ) := by positivity
    constructor
    · intro hle
      have hq : (((inst.distinctVertices.length + 1) * rewardCommonDen k r *
            inst.thresholdNum * S.card : ℕ) : ℚ) ≤ (scaledScoreNat k r inst S : ℚ) := by
        exact_mod_cast hle
      rw [hscore_bridge S hSV] at hq
      have hmul : (((inst.distinctVertices.length + 1 : ℕ) : ℚ) * (rewardCommonDen k r : ℚ)) *
            ((inst.thresholdNum : ℚ) * (S.card : ℚ)) ≤
          (((inst.distinctVertices.length + 1 : ℕ) : ℚ) * (rewardCommonDen k r : ℚ)) *
            ((inst.thresholdDen : ℚ) *
              (inst.edges.map fun e ↦ (e.1 : ℚ) * r (e.2.toFinset ∩ S).card).sum) := by
        push_cast at hq ⊢; linarith
      exact le_of_mul_le_mul_left hmul hpos_q
    · intro hq
      have hmul := mul_le_mul_of_nonneg_left hq hpos_q.le
      have hq' : (((inst.distinctVertices.length + 1) * rewardCommonDen k r *
            inst.thresholdNum * S.card : ℕ) : ℚ) ≤ (scaledScoreNat k r inst S : ℚ) := by
        rw [hscore_bridge S hSV]
        push_cast at hmul ⊢
        linarith
      exact_mod_cast hq'
  rw [mem_swampDecision_iff]
  constructor
  · intro hlt
    have hcut_id := convexNetwork_cut_identity hr hconv hmax C_cut hmin.1
    set S := cutToVerts k inst C_cut
    have hSV : ∀ v ∈ S, v ∈ inst.vertices := fun v hv ↦ cutToVerts_subset_vertices k inst C_cut hv
    have hstrict : convexAlphaInt k r inst * S.card < scaledScoreNat k r inst S := by omega
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : scaledScoreNat k r inst ∅ = 0 := by
        unfold scaledScoreNat
        have : ((cleanedEdges inst).map fun e ↦
            e.1 * scaledRewardNat k r (e.2.toFinset ∩ ∅).card).sum = 0 := by
          simp [scaledRewardNat_zero hr]
        rw [this, mul_zero]
      rw [h, h0] at hstrict
      omega
    exact ⟨hden, hmax, S, hSne, hSV, (hS_equiv S hSne hSV).mp hstrict⟩
  · rintro ⟨_, _, S, hSne, hSV, hineq⟩
    have hstrict : convexAlphaInt k r inst * S.card < scaledScoreNat k r inst S :=
      (hS_equiv S hSne hSV).mpr hineq
    obtain ⟨A, hAcut, hAle⟩ := exists_cut_convexNetwork_le hr hconv hmax hSV
    have hmin_le : (convexNetwork k r inst).cutCapacity C_cut ≤
        (convexNetwork k r inst).cutCapacity A := hmin.2 A hAcut
    omega

/-! ### Polynomial-time decider and Theorem `thr:poly` -/

/-- Polynomial-time decider for convex `SWAMP(r)`. -/
noncomputable def convexDecider (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) : Bool :=
  decide (0 < inst.thresholdDen) &&
    inst.maxEdgeSizeCheck k &&
    !inst.distinctVertices.isEmpty &&
    (decide (inst.thresholdNum = 0) ||
      decide (convexMinCutVal k r inst < scaledTotalRewardExec k r inst))

private theorem convexDecider_eq_true_iff {k : ℕ} {r : ℕ → ℚ}
    (hr : IsMonotoneRewardQ k r) (hconv : IsConvexRewardQ k r) (inst : SwampInstance) :
    convexDecider k r inst = true ↔ inst ∈ SwampDecision k r := by
  unfold convexDecider
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, SwampInstance.maxEdgeSizeCheck_eq_true_iff]
  have hzero_yes : ∀ (_ : 0 < inst.thresholdDen) (_ : inst.MaxEdgeSizeLe k)
      (_ : inst.distinctVertices ≠ []) (_ : inst.thresholdNum = 0),
      inst ∈ SwampDecision k r := by
    intro hden hmax hne hnum0
    rw [mem_swampDecision_iff]
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
    have hv' : v ∈ inst.vertices := inst.mem_distinctVertices.mp hv
    refine ⟨hden, hmax, {v}, Finset.singleton_nonempty v,
      fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact hv', ?_⟩
    rw [hnum0, Nat.cast_zero, zero_mul]
    refine mul_nonneg (Nat.cast_nonneg _) (List.sum_nonneg fun x hx ↦ ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hcard : (e.2.toFinset ∩ {v}).card ≤ k := by
      have hsub : e.2.toFinset ∩ {v} ⊆ e.2.toFinset.filter (· ∈ inst.vertices) := by
        intro w hw
        rw [Finset.mem_filter]
        have hv1 := Finset.mem_singleton.mp (Finset.mem_inter.mp hw).2
        exact ⟨(Finset.mem_inter.mp hw).1, hv1 ▸ hv'⟩
      exact (Finset.card_le_card hsub).trans (hmax.card_le e he)
    exact mul_nonneg (Nat.cast_nonneg _) (hr.nonneg hcard)
  constructor
  · rintro ⟨⟨⟨hden, hmax⟩, hne⟩, hnum0 | hlt⟩
    · exact hzero_yes hden hmax hne hnum0
    · rw [scaledTotalRewardExec_eq hmax] at hlt
      by_cases hnum0 : inst.thresholdNum = 0
      · exact hzero_yes hden hmax hne hnum0
      · obtain ⟨C_cut, hmin, heq⟩ := convexMinCutVal_spec k r inst
        rw [heq] at hlt
        exact (minCut_lt_iff_mem_swampDecision hr hconv hden (Nat.pos_of_ne_zero hnum0)
          hmax hmin).mp hlt
  · intro hmem
    obtain ⟨hden, hmax, S, hSne, hSV, hineq⟩ := mem_swampDecision_iff.mp hmem
    have hne : inst.distinctVertices ≠ [] := by
      obtain ⟨v, hv⟩ := hSne
      exact List.ne_nil_of_mem (inst.mem_distinctVertices.mpr (hSV v hv))
    refine ⟨⟨⟨hden, hmax⟩, hne⟩, ?_⟩
    by_cases hnum0 : inst.thresholdNum = 0
    · exact Or.inl hnum0
    · right
      rw [scaledTotalRewardExec_eq hmax]
      obtain ⟨C_cut, hmin, heq⟩ := convexMinCutVal_spec k r inst
      rw [heq]
      exact (minCut_lt_iff_mem_swampDecision hr hconv hden (Nat.pos_of_ne_zero hnum0)
        hmax hmin).mpr hmem

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_convexDecider (k : ℕ) (r : ℕ → ℚ) :
    ComputableInPolyTime (convexDecider k r) encSwampInstance encBool := by
  unfold convexDecider
  have h1 : ComputableInPolyTime (fun inst : SwampInstance ↦ decide (0 < inst.thresholdDen))
      encSwampInstance encBool :=
    ComputableInPolyTime.binary_pos.comp SwampInstance.computableInPolyTime_thresholdDen
  have h2 := SwampInstance.computableInPolyTime_maxEdgeSizeCheck k
  have h3 : ComputableInPolyTime (fun inst : SwampInstance ↦ !inst.distinctVertices.isEmpty)
      encSwampInstance encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.listIsEmpty' encNat).comp
        SwampInstance.computableInPolyTime_distinctVertices)
  have h4 : ComputableInPolyTime (fun inst : SwampInstance ↦ decide (inst.thresholdNum = 0))
      encSwampInstance encBool := by
    have h := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_pos.comp SwampInstance.computableInPolyTime_thresholdNum)
    convert h using 1
    funext inst
    cases hn : inst.thresholdNum <;> simp [hn]
  have h5 := ComputableInPolyTime.binary_lt'
    (computableInPolyTime_convexMinCutVal k r)
    (computableInPolyTime_scaledTotalRewardExec k r)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.pair h2)).pair h3)).pair
      (ComputableInPolyTime.bool_or.comp (h4.pair h5)))

/-- **Theorem `thr:poly`** (`main.tex:292–295`, citing Zhou et al. 2022): if `r` is a monotonic
discrete convex rational reward function on `{0, ..., k}`, then `SWAMP(r)` is polynomial-time
solvable (`SwampDecision k r ∈ P encSwampInstance`). -/
theorem swampDecision_mem_P_of_convex {k : ℕ} {r : ℕ → ℚ}
    (hr : IsMonotoneRewardQ k r) (hconv : IsConvexRewardQ k r) :
    SwampDecision k r ∈ P encSwampInstance := by
  rw [mem_P]
  exact ⟨convexDecider k r, computableInPolyTime_convexDecider k r,
    fun inst ↦ (convexDecider_eq_true_iff hr hconv inst).symm⟩

end Papers.arxiv_2506_12998

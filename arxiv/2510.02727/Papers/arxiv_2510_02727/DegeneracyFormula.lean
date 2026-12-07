module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Torres, Ramavarapu Sreenivas, Richard
   Sowers, "Path Enumeration by Position-Visit Counts in Recombining Trinomial Trees",
   arXiv:2510.02727 (v2), https://arxiv.org/abs/2510.02727v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02727.Tree
public import Papers.arxiv_2510_02727.Cardinality
public import Papers.arxiv_2510_02727.EulerTrail
public import Papers.arxiv_2510_02727.TransitionMatrix
public import TauCeti.Combinatorics.Enumerative.TransitionCount
public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import Mathlib.Algebra.Polynomial.Laurent

import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Exact Path Degeneracy Formula, Fiber Recovery, and Weighted Aggregation

Formalizes the main degeneracy theorems and corollaries from `\label{subsec:tuple-degeneracy}` and
`\label{app:trinomial-degeneracy}` of `arXiv:2510.02727v2`:

- `pathDegeneracy`, `crossingOfWalk`, and fiber bijection with
  `eulerTrailSeqs (trinomialTransMatrix c m)`.
- `pathDegeneracy_mul_eq_explicit_sum`, `pathDegeneracy_eq_explicit_sum_rat`, and determinant form
  `pathDegeneracy_eq_det_sum_rat`.
- Raw-path fiber sum & Laurent-coefficient recovery `sum_pathDegeneracy_eq_card_WalksAt`,
  `card_WalksAt_eq_laurent_coeff`, `sum_pathDegeneracy_eq_laurent_coeff`.
- Weighted aggregation `sum_walk_posProj_eq_sum_pathDegeneracy`,
  `mean_walk_posProj_eq_degeneracy_mean`, `card_walk_posProj_agg_eq_sum_pathDegeneracy`, and the
  $D=4, k^*=0$ witness
  `pathDegeneracy_witnessCounts40`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2510_02727

/-! ### Path Degeneracy Definition and Walk Crossing Vector -/

/-- Number $\deg_1(\hat c; k^*)$ of depth-`D` trinomial walks ending at `kStar` whose
position-visit counts equal `c`. -/
noncomputable def pathDegeneracy {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : ℕ :=
  ((WalksAt D kStar).filter fun p ↦ cardMap D kStar p = c).card

/-- Definitional expansion of `pathDegeneracy`. -/
theorem pathDegeneracy_def {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) :
    pathDegeneracy c = ((WalksAt D kStar).filter fun p ↦ cardMap D kStar p = c).card := rfl

/-- A visit-count vector has positive degeneracy iff it belongs to `cardSet D kStar`. -/
theorem pathDegeneracy_pos_iff {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar} :
    0 < pathDegeneracy c ↔ c ∈ cardSet D kStar := by
  rw [pathDegeneracy_def, Finset.card_pos, Finset.Nonempty, mem_cardSet]
  simp only [Finset.mem_filter]

/-- Crossing vector $m(\mathbf p)$ extracted from a trinomial walk `p`. -/
noncomputable def crossingOfWalk {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar)
    (p : TrinomialWalk D) (j : ℤ) : ℕ :=
  if j ∈ Finset.Ico (supportMin c) (supportMax c) then
    min (TauCeti.transitionCount p.posProj j (j + 1))
        (TauCeti.transitionCount p.posProj (j + 1) j)
  else 0

private theorem sum_fin_sub_eq {D : ℕ} (f : Fin (D + 1) → ℤ) :
    ∑ d : Fin D, (f d.castSucc - f d.succ) = f 0 - f (Fin.last D) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    have hrec := ih (fun i ↦ f i.castSucc); simp only [Fin.castSucc_zero] at hrec
    rw [hrec]
    change f 0 - f (Fin.last D).castSucc +
      (f (Fin.last D).castSucc - f (Fin.last (D + 1))) = f 0 - f (Fin.last (D + 1))
    ring

private theorem transitionCount_posProj_sub_eq {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ WalksAt D kStar) (j : ℤ) :
    (TauCeti.transitionCount p.posProj j (j + 1) : ℤ) -
      TauCeti.transitionCount p.posProj (j + 1) j = cutImbalance kStar j := by
  have hterm : ∀ d : Fin D, ((if p.posProj d.castSucc ≤ j then (1 : ℤ) else 0) -
        (if p.posProj d.succ ≤ j then 1 else 0)) =
      (if p.posProj d.castSucc = j ∧ p.posProj d.succ = j + 1 then (1 : ℤ) else 0) -
        (if p.posProj d.castSucc = j + 1 ∧ p.posProj d.succ = j then 1 else 0) := fun d ↦ by
    have hstep := p.posProj_step_abs_le d; rw [abs_le] at hstep; split_ifs <;> omega
  have hsum := sum_fin_sub_eq (fun i : Fin (D + 1) ↦ if p.posProj i ≤ j then (1 : ℤ) else 0)
  rw [p.posProj_zero, p.posProj_last, mem_WalksAt.mp hp] at hsum
  simp_rw [hterm, Finset.sum_sub_distrib] at hsum
  rw [TauCeti.transitionCount_eq_card_filter, TauCeti.transitionCount_eq_card_filter,
    Finset.card_filter, Finset.card_filter, cutImbalance_apply]
  push_cast; exact hsum

private theorem occCount_posProj_eq {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ WalksAt D kStar) (j : ℤ) :
    Function.occCount p.posProj j = cardMap D kStar p j := by
  rw [Function.occCount_eq_card_filter, Finset.card_filter,
    sum_posProj_eq_sum_cardMap (R := ℕ) hp (fun x ↦ if x = j then 1 else 0)]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hj : j ∈ cardRange D kStar
  · rw [Finset.sum_ite_eq', ite_eq_left hj]
  · rw [(cardMap D kStar p).apply_eq_zero_of_not_mem hj, Finset.sum_ite_eq', ite_eq_right hj]

private theorem transitionCount_posProj_adj_eq {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    {p : TrinomialWalk D} (hp : p ∈ WalksAt D kStar) {m : ℤ → ℕ}
    (hm_eq : crossingOfWalk c p = m) {x : ℤ} (hx : x ∈ Finset.Ico (supportMin c) (supportMax c)) :
    TauCeti.transitionCount p.posProj x (x + 1) =
      uCount kStar m (supportMin c) (supportMax c) x ∧
    TauCeti.transitionCount p.posProj (x + 1) x =
      dCount kStar m (supportMin c) (supportMax c) x := by
  have hdiff := transitionCount_posProj_sub_eq hp x
  have hpn := cutImbalancePos_sub_cutImbalanceNeg kStar x
  have hm_x := congrFun hm_eq x; rw [crossingOfWalk, ite_eq_left hx] at hm_x
  simp only [uCount_apply, dCount_apply, ite_eq_left (Finset.mem_Ico.mp hx)]
  rcases cutImbalancePos_eq_zero_or_neg_eq_zero kStar x with hz | hz <;>
    (rw [hz] at hpn ⊢; omega)

private theorem transitionCount_posProj_ne_adj {D : ℕ} (p : TrinomialWalk D) {j x : ℤ}
    (h1 : x ≠ j) (h2 : x ≠ j + 1) (h3 : x ≠ j - 1) :
    TauCeti.transitionCount p.posProj j x = 0 := by
  by_contra hne
  have hpos : 0 < TauCeti.transitionCount p.posProj j x := Nat.pos_of_ne_zero hne
  rw [TauCeti.transitionCount_eq_card_filter, Finset.card_pos] at hpos
  obtain ⟨d, hd⟩ := hpos; have hs := p.posProj_step_abs_le d
  obtain ⟨hdu, hdx⟩ := (Finset.mem_filter.mp hd).2; rw [hdu, hdx, abs_le] at hs; omega

private theorem transitionCount_posProj_self_eq_hCount {D : ℕ} {kStar : ℤ}
    {c : VisitCounts D kStar} {p : TrinomialWalk D} (hp : p ∈ WalksAt D kStar)
    (hcp : cardMap D kStar p = c) {m : ℤ → ℕ} (hm_eq : crossingOfWalk c p = m)
    {j : ℤ} (hj : j ∈ Finset.Icc (supportMin c) (supportMax c)) :
    (TauCeti.transitionCount p.posProj j j : ℤ) =
      hCount c m (supportMin c) (supportMax c) j := by
  have hj' := Finset.mem_Icc.mp hj
  have hmem_Icc : ∀ d : Fin (D + 1),
      p.posProj d ∈ Finset.Icc (supportMin c) (supportMax c) := fun d ↦ by
    have hcd : 0 < c (p.posProj d) := by
      rw [← hcp, cardMap_apply_of_mem hp]; exact visitCount_pos_iff.mpr ⟨d, rfl⟩
    exact Finset.mem_Icc.mpr ⟨supportMin_le_of_pos hcd, le_supportMax_of_pos hcd⟩
  have hsum_r := TauCeti.sum_transitionCount_right p.posProj
    (S := Finset.Icc (supportMin c) (supportMax c)) (fun d ↦ hmem_Icc d.succ) j
  have hocc := Function.occCount_castSucc p.posProj j
  rw [occCount_posProj_eq hp j, hcp, p.posProj_last, mem_WalksAt.mp hp] at hocc
  have hsum_split :
      (∑ v ∈ Finset.Icc (supportMin c) (supportMax c),
          TauCeti.transitionCount p.posProj j v) =
        TauCeti.transitionCount p.posProj j j +
          uCount kStar m (supportMin c) (supportMax c) j +
          dCount kStar m (supportMin c) (supportMax c) (j - 1) := by
    have hdec : ∀ v ∈ Finset.Icc (supportMin c) (supportMax c),
        TauCeti.transitionCount p.posProj j v =
          (if v = j then TauCeti.transitionCount p.posProj j j else 0) +
          (if v = j + 1 then uCount kStar m (supportMin c) (supportMax c) j else 0) +
          (if v = j - 1 then dCount kStar m (supportMin c) (supportMax c) (j - 1) else 0) :=
      fun v hv ↦ by
        by_cases c1 : v = j
        · subst c1; simp [show v ≠ v + 1 by omega, show v ≠ v - 1 by omega]
        · by_cases c2 : v = j + 1
          · subst c2
            rw [ite_eq_right c1, ite_eq_left rfl, ite_eq_right (by omega : ¬ j + 1 = j - 1),
              zero_add, add_zero]
            exact (transitionCount_posProj_adj_eq hp hm_eq
              (Finset.mem_Ico.mpr ⟨hj'.1, (Finset.mem_Icc.mp hv).2⟩)).1
          · by_cases c3 : v = j - 1
            · subst c3
              rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left rfl, zero_add, zero_add]
              have hadj := (transitionCount_posProj_adj_eq hp hm_eq
                (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hv).1, by omega⟩)).2
              rwa [show j - 1 + 1 = j by ring] at hadj
            · simp [c1, c2, c3, transitionCount_posProj_ne_adj p c1 c2 c3]
    rw [Finset.sum_congr rfl hdec, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', ite_eq_left hj, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hu1 : (if j + 1 ∈ Finset.Icc (supportMin c) (supportMax c) then
          uCount kStar m (supportMin c) (supportMax c) j else 0) =
        uCount kStar m (supportMin c) (supportMax c) j := by
      split_ifs with h
      · rfl
      · simp only [Finset.mem_Icc] at h
        simp [uCount_apply, show ¬ (supportMin c ≤ j ∧ j < supportMax c) by omega]
    have hd1 : (if j - 1 ∈ Finset.Icc (supportMin c) (supportMax c) then
          dCount kStar m (supportMin c) (supportMax c) (j - 1) else 0) =
        dCount kStar m (supportMin c) (supportMax c) (j - 1) := by
      split_ifs with h
      · rfl
      · simp only [Finset.mem_Icc] at h
        rw [dCount_apply, ite_eq_right]; rintro ⟨h1, h2⟩; exact absurd ⟨by omega, by omega⟩ h
    rw [hu1, hd1]
  rw [hsum_r] at hsum_split; rw [hCount_apply, ite_eq_left hj']
  have h1 : (if kStar = j then (1 : ℤ) else 0) = (if j = kStar then 1 else 0) := by
    split_ifs <;> first | rfl | omega
  have hoccZ : (Function.occCount (p.posProj ∘ Fin.castSucc) j : ℤ) +
      (if kStar = j then 1 else 0) = c j := by exact_mod_cast hocc
  have hsplitZ : (Function.occCount (p.posProj ∘ Fin.castSucc) j : ℤ) =
      (TauCeti.transitionCount p.posProj j j : ℤ) +
        uCount kStar m (supportMin c) (supportMax c) j +
        dCount kStar m (supportMin c) (supportMax c) (j - 1) := by exact_mod_cast hsum_split
  omega

private theorem exists_crossing_of_reach {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ WalksAt D kStar) {j : ℤ} (d₀ : Fin (D + 1)) :
    (p.posProj d₀ ≤ j → j < kStar →
      0 < TauCeti.transitionCount p.posProj j (j + 1)) ∧
    (j + 1 ≤ p.posProj d₀ → kStar ≤ j →
      0 < TauCeti.transitionCount p.posProj (j + 1) j) := by
  refine ⟨fun hd₀ hjk ↦ ?_, fun hd₀ hkj ↦ ?_⟩ <;>
    (rw [TauCeti.transitionCount_eq_card_filter, Finset.card_pos, Finset.Nonempty]
     by_contra hnone; push Not at hnone)
  · have hbound : ∀ m : ℕ, (hm : d₀.1 + m ≤ D) →
        p.posProj ⟨d₀.1 + m, Nat.lt_succ_of_le hm⟩ ≤ j := fun m hm ↦ by
      induction m with
      | zero => exact hd₀
      | succ m ihm =>
        have hstep := p.posProj_step_abs_le ⟨d₀.1 + m, by omega⟩
        have hcs : (⟨d₀.1 + m, by omega⟩ : Fin D).castSucc = ⟨d₀.1 + m, by omega⟩ := rfl
        have hs : (⟨d₀.1 + m, by omega⟩ : Fin D).succ =
            ⟨d₀.1 + (m + 1), by omega⟩ := Fin.ext (Nat.add_assoc d₀.1 m 1)
        rw [hcs, hs, abs_le] at hstep; have ihm' := ihm (by omega)
        by_contra hgt
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcs]; omega,
          by rw [hs]; omega⟩) (hnone ⟨d₀.1 + m, by omega⟩)
    have hle : d₀.1 ≤ D := Nat.lt_succ_iff.mp d₀.2
    have hlast := hbound (D - d₀.1) (Nat.add_sub_cancel' hle).le
    rw [show (⟨d₀.1 + (D - d₀.1), Nat.lt_succ_of_le (Nat.add_sub_cancel' hle).le⟩ : Fin (D + 1)) =
      Fin.last D from Fin.ext (Nat.add_sub_cancel' hle), p.posProj_last, mem_WalksAt.mp hp]
      at hlast
    omega
  · have hbound : ∀ m : ℕ, (hm : d₀.1 + m ≤ D) →
        j + 1 ≤ p.posProj ⟨d₀.1 + m, Nat.lt_succ_of_le hm⟩ := fun m hm ↦ by
      induction m with
      | zero => exact hd₀
      | succ m ihm =>
        have hstep := p.posProj_step_abs_le ⟨d₀.1 + m, by omega⟩
        have hcs : (⟨d₀.1 + m, by omega⟩ : Fin D).castSucc = ⟨d₀.1 + m, by omega⟩ := rfl
        have hs : (⟨d₀.1 + m, by omega⟩ : Fin D).succ =
            ⟨d₀.1 + (m + 1), by omega⟩ := Fin.ext (Nat.add_assoc d₀.1 m 1)
        rw [hcs, hs, abs_le] at hstep; have ihm' := ihm (by omega)
        by_contra hlt
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcs]; omega,
          by rw [hs]; omega⟩) (hnone ⟨d₀.1 + m, by omega⟩)
    have hle : d₀.1 ≤ D := Nat.lt_succ_iff.mp d₀.2
    have hlast := hbound (D - d₀.1) (Nat.add_sub_cancel' hle).le
    rw [show (⟨d₀.1 + (D - d₀.1), Nat.lt_succ_of_le (Nat.add_sub_cancel' hle).le⟩ : Fin (D + 1)) =
      Fin.last D from Fin.ext (Nat.add_sub_cancel' hle), p.posProj_last, mem_WalksAt.mp hp]
      at hlast
    omega

private theorem crossingOfWalk_mem_feasibleCrossings {D : ℕ} {kStar : ℤ}
    {c : VisitCounts D kStar} {p : TrinomialWalk D} (hp : p ∈ WalksAt D kStar)
    (hcp : cardMap D kStar p = c) : crossingOfWalk c p ∈ feasibleCrossings c := by
  have hc : c ∈ cardSet D kStar := hcp ▸ cardMap_mem_cardSet hp
  refine mem_feasibleCrossings.mpr ⟨fun j hj ↦ by simp [crossingOfWalk, hj],
    fun j hj ↦ by
      rw [← transitionCount_posProj_self_eq_hCount hp hcp rfl hj]; exact Int.natCast_nonneg _,
    fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hj' := Finset.mem_Ico.mp hj
    rw [← (transitionCount_posProj_adj_eq hp rfl
      (Finset.mem_Ico.mpr ⟨hj'.1, hj'.2.trans_le (kStar_le_supportMax hc)⟩)).1]
    have ha_pos : 0 < cardMap D kStar p (supportMin c) :=
      hcp.symm ▸ apply_supportMin_pos (support_nonempty_of_mem_cardSet hc)
    rw [cardMap_apply_of_mem hp] at ha_pos
    obtain ⟨da, hda⟩ := visitCount_pos_iff.mp ha_pos
    exact (exists_crossing_of_reach hp da).1 (by rw [hda]; exact hj'.1) hj'.2
  · have hj' := Finset.mem_Ico.mp hj
    have hak := supportMin_le_of_pos (mem_supportSet.mp (kStar_mem_supportSet_of_mem_cardSet hc))
    rw [← (transitionCount_posProj_adj_eq hp rfl
      (Finset.mem_Ico.mpr ⟨hak.trans hj'.1, hj'.2⟩)).2]
    have hb_pos : 0 < cardMap D kStar p (supportMax c) :=
      hcp.symm ▸ apply_supportMax_pos (support_nonempty_of_mem_cardSet hc)
    rw [cardMap_apply_of_mem hp] at hb_pos
    obtain ⟨db, hdb⟩ := visitCount_pos_iff.mp hb_pos
    exact (exists_crossing_of_reach hp db).2 (by rw [hdb]; omega) hj'.1

private theorem transitionCount_cast_Icc {D D_N : ℕ} (hDN : D_N = D) {a b : ℤ}
    (p : TrinomialWalk D) (w : Fin (D_N + 1) → Finset.Icc a b)
    (hw : ∀ i : Fin (D + 1), p.posProj i = (w (Fin.cast (congrArg (· + 1) hDN.symm) i)).1)
    (u v : Finset.Icc a b) :
    TauCeti.transitionCount w u v = TauCeti.transitionCount p.posProj u.1 v.1 := by
  rw [TauCeti.transitionCount_eq_card_filter, TauCeti.transitionCount_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ Fin.cast hDN i)
    (fun i hi ↦ by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi
      have hcs : Fin.cast (congrArg (· + 1) hDN.symm) (Fin.cast hDN i).castSucc = i.castSucc :=
        Fin.ext rfl
      have hs : Fin.cast (congrArg (· + 1) hDN.symm) (Fin.cast hDN i).succ = i.succ :=
        Fin.ext rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hw, hcs, h1]
      · rw [hw, hs, h2])
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
      have hcs : (Fin.cast hDN (Fin.cast hDN.symm j)).castSucc = j.castSucc := Fin.ext rfl
      have hs : (Fin.cast hDN (Fin.cast hDN.symm j)).succ = j.succ := Fin.ext rfl
      refine ⟨Fin.cast hDN.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        Fin.ext rfl⟩
      · exact Subtype.ext (by
          have hcs' : Fin.cast (congrArg (· + 1) hDN.symm) j.castSucc =
              (Fin.cast hDN.symm j).castSucc := Fin.ext rfl
          rw [← hcs', ← hw]; exact h1)
      · exact Subtype.ext (by
          have hs' : Fin.cast (congrArg (· + 1) hDN.symm) j.succ =
              (Fin.cast hDN.symm j).succ := Fin.ext rfl
          rw [← hs', ← hw]; exact h2))

private theorem card_fiber_crossingOfWalk_eq {D : ℕ} {kStar : ℤ}
    {c : VisitCounts D kStar} (hc : c ∈ cardSet D kStar) {m : ℤ → ℕ}
    (hm : m ∈ feasibleCrossings c)
    (h0_mem : (0 : ℤ) ∈ Finset.Icc (supportMin c) (supportMax c))
    (hk_mem : kStar ∈ Finset.Icc (supportMin c) (supportMax c)) :
    (@Finset.filter _ (fun p ↦ cardMap D kStar p = c ∧ crossingOfWalk c p = m)
        (Classical.decPred _) (WalksAt D kStar)).card =
      (eulerTrailSeqs (trinomialTransMatrix c m) ⟨0, h0_mem⟩ ⟨kStar, hk_mem⟩).card := by
  classical
  let a := supportMin c; let b := supportMax c
  let N := trinomialTransMatrix c m
  let D_N := ∑ u : Finset.Icc a b, ∑ v : Finset.Icc a b, N u v
  have hDN : D_N = D := trinomialTransMatrix_total hc hm
  let toW : {p : TrinomialWalk D //
      p ∈ WalksAt D kStar ∧ cardMap D kStar p = c ∧ crossingOfWalk c p = m} →
      Fin (D_N + 1) → Finset.Icc a b := fun p i ↦
    ⟨p.1.posProj (Fin.cast (congrArg (· + 1) hDN) i), by
      have hcp := p.2.2.1
      have hpos : 0 < c (p.1.posProj (Fin.cast (congrArg (· + 1) hDN) i)) := by
        have hpos' : 0 < cardMap D kStar p.1 (p.1.posProj (Fin.cast (congrArg (· + 1) hDN) i)) := by
          rw [cardMap_apply_of_mem p.2.1]; exact visitCount_pos_iff.mpr ⟨_, rfl⟩
        rwa [hcp] at hpos'
      exact Finset.mem_Icc.mpr ⟨supportMin_le_of_pos hpos, le_supportMax_of_pos hpos⟩⟩
  let toP : {w : Fin (D_N + 1) → Finset.Icc a b //
      w ∈ eulerTrailSeqs N ⟨0, h0_mem⟩ ⟨kStar, hk_mem⟩} → TrinomialWalk D := fun w ↦
    have hw := mem_eulerTrailSeqs.mp w.2
    (TrinomialWalk.walkEquivPosSeq D).symm
      ⟨fun i ↦ (w.1 (Fin.cast (congrArg (· + 1) hDN.symm) i)).1,
        by simp [hw.1], fun d ↦ by
          let d' : Fin D_N := Fin.cast hDN.symm d
          have hpos : 0 < N (w.1 d'.castSucc) (w.1 d'.succ) := by
            rw [← hw.2.2 (w.1 d'.castSucc) (w.1 d'.succ), TauCeti.transitionCount_eq_card_filter,
              Finset.card_pos]
            exact ⟨d', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
          have heq_s : Fin.cast (congrArg (· + 1) hDN.symm) d.succ = d'.succ := Fin.ext rfl
          have heq_cs : Fin.cast (congrArg (· + 1) hDN.symm) d.castSucc = d'.castSucc :=
            Fin.ext rfl
          change |(w.1 (Fin.cast (congrArg (· + 1) hDN.symm) d.succ)).1 -
            (w.1 (Fin.cast (congrArg (· + 1) hDN.symm) d.castSucc)).1| ≤ 1
          rw [heq_s, heq_cs]
          exact trinomialTransMatrix_pos_abs_le hpos⟩
  have htoW_mem : ∀ p, toW p ∈ eulerTrailSeqs N ⟨0, h0_mem⟩ ⟨kStar, hk_mem⟩ := fun p ↦ by
    refine mem_eulerTrailSeqs.mpr ⟨Subtype.ext (by simp [toW]), Subtype.ext (by
        dsimp only [toW]
        rw [show Fin.cast (congrArg (· + 1) hDN) (Fin.last D_N) = Fin.last D from
          Fin.ext hDN, p.1.posProj_last, mem_WalksAt.mp p.2.1]),
      fun u v ↦ ?_⟩
    rw [transitionCount_cast_Icc hDN p.1 (toW p) (fun _ ↦ by simp [toW])]
    have hu_mem := Finset.mem_Icc.mp u.2; have hv_mem := Finset.mem_Icc.mp v.2
    by_cases h1 : u.1 = v.1
    · have huv : u = v := Subtype.ext h1
      rw [← huv]; dsimp only [N]; rw [trinomialTransMatrix_self]
      have hh := hCountNat_coe_of_nonneg ((mem_feasibleCrossings.mp hm).2.1 u.1 u.2)
      have hs := transitionCount_posProj_self_eq_hCount p.2.1 p.2.2.1 p.2.2.2 u.2; omega
    · by_cases h2 : v.1 = u.1 + 1
      · dsimp only [N]; rw [trinomialTransMatrix_succ c m h2, h2]
        exact (transitionCount_posProj_adj_eq p.2.1 p.2.2.2
          (Finset.mem_Ico.mpr ⟨hu_mem.1, by omega⟩)).1
      · by_cases h3 : u.1 = v.1 + 1
        · dsimp only [N]; rw [trinomialTransMatrix_pred c m h3, h3]
          exact (transitionCount_posProj_adj_eq p.2.1 p.2.2.2
            (Finset.mem_Ico.mpr ⟨hv_mem.1, by omega⟩)).2
        · dsimp only [N]; rw [trinomialTransMatrix_of_ne c m (Ne.symm h1) h2 (by omega)]
          exact transitionCount_posProj_ne_adj p.1 (fun h ↦ h1 h.symm) h2
            (fun h ↦ h3 (by omega))
  have htoP_mem : ∀ w, toP w ∈ WalksAt D kStar ∧ cardMap D kStar (toP w) = c ∧
      crossingOfWalk c (toP w) = m := fun w ↦ by
    have hw := mem_eulerTrailSeqs.mp w.2
    have hproj : ∀ i, (toP w).posProj i =
        (w.1 (Fin.cast (congrArg (· + 1) hDN.symm) i)).1 := fun i ↦
      TrinomialWalk.walkEquivPosSeq_symm_posProj _ i
    have hmem : toP w ∈ WalksAt D kStar := by
      rw [mem_WalksAt, ← (toP w).posProj_last, hproj,
        show Fin.cast (congrArg (· + 1) hDN.symm) (Fin.last D) = Fin.last D_N from
          Fin.ext (by rw [Fin.val_cast, Fin.val_last, Fin.val_last, hDN])]
      exact congrArg Subtype.val hw.2.1
    have htc : ∀ u v : Finset.Icc a b,
        TauCeti.transitionCount (toP w).posProj u.1 v.1 = N u v := fun u v ↦
      (transitionCount_cast_Icc hDN (toP w) w.1 hproj u v).symm.trans (hw.2.2 u v)
    have hcp : cardMap D kStar (toP w) = c := by
      rw [VisitCounts.ext_iff_mem_cardRange]; intro j hj
      by_cases hj_mem : j ∈ Finset.Icc a b
      · let u : Finset.Icc a b := ⟨j, hj_mem⟩
        have hsum_r := TauCeti.sum_transitionCount_right w.1 (S := Finset.univ)
          (fun _ ↦ Finset.mem_univ _) u
        have hocc := (Function.occCount_castSucc w.1 u).symm
        rw [hw.2.1] at hocc
        have hrow : ∑ v : Finset.Icc a b, TauCeti.transitionCount w.1 u v =
            c j - (if j = kStar then 1 else 0) := by
          rw [Finset.sum_congr rfl fun v _ ↦ hw.2.2 u v]
          exact trinomialTransMatrix_row_sum hc hm u
        rw [hsum_r] at hrow
        have hocc_w : Function.occCount w.1 u = c j := by
          have hpos := pos_of_mem_Icc_support hc hj_mem
          have heq : (if (⟨kStar, hk_mem⟩ : Finset.Icc a b) = u then 1 else 0) =
              (if j = kStar then 1 else 0) := by
            by_cases hjk : j = kStar
            · subst hjk; simp [u]
            · simp [hjk, show (⟨kStar, hk_mem⟩ : Finset.Icc a b) ≠ u from
                fun h ↦ hjk (congrArg Subtype.val h).symm]
          rw [heq] at hocc
          by_cases hjk : j = kStar
          · rw [ite_eq_left hjk] at hrow hocc; omega
          · rw [ite_eq_right hjk] at hrow hocc; omega
        have hocc_p : Function.occCount (toP w).posProj j = Function.occCount w.1 u := by
          rw [Function.occCount_eq_card_filter, Function.occCount_eq_card_filter]
          refine Finset.card_bij (fun i _ ↦ Fin.cast (congrArg (· + 1) hDN.symm) i)
            (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext <| by
              rw [← hproj]; exact (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun i hi ↦ ⟨Fin.cast (congrArg (· + 1) hDN) i, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by
                rw [hproj, Fin.cast_cast, Fin.cast_eq_self]
                exact congrArg Subtype.val (Finset.mem_filter.mp hi).2⟩,
              Fin.ext rfl⟩)
        have hloc := occCount_posProj_eq hmem j
        rw [cardMap_apply_of_mem hmem] at hloc ⊢
        exact hloc.symm.trans (hocc_p.trans hocc_w)
      · have hc0 : c j = 0 := by
          by_contra hne
          exact hj_mem (Finset.mem_Icc.mpr ⟨supportMin_le_of_pos (Nat.pos_of_ne_zero hne),
            le_supportMax_of_pos (Nat.pos_of_ne_zero hne)⟩)
        have hp0 : cardMap D kStar (toP w) j = 0 := by
          rw [cardMap_apply_of_mem hmem]; by_contra hne
          obtain ⟨d, hd⟩ := visitCount_pos_iff.mp (Nat.pos_of_ne_zero hne)
          rw [hproj] at hd; exact hj_mem (hd ▸ (w.1 _).2)
        exact hp0.trans hc0.symm
    refine ⟨hmem, hcp, funext fun j ↦ ?_⟩
    by_cases hj : j ∈ Finset.Ico a b
    · have hj' := Finset.mem_Ico.mp hj
      let u : Finset.Icc a b := ⟨j, Finset.mem_Icc.mpr ⟨hj'.1, hj'.2.le⟩⟩
      let v : Finset.Icc a b := ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩⟩
      have h1 := htc u v; have h2 := htc v u
      dsimp only [N] at h1 h2
      rw [trinomialTransMatrix_succ c m rfl] at h1
      rw [trinomialTransMatrix_pred c m rfl] at h2
      rw [crossingOfWalk, ite_eq_left hj, h1, h2]; exact min_uCount_dCount kStar m hj
    · rw [crossingOfWalk, ite_eq_right hj]; exact ((mem_feasibleCrossings.mp hm).1 j hj).symm
  let φ : {p : TrinomialWalk D //
        p ∈ WalksAt D kStar ∧ cardMap D kStar p = c ∧ crossingOfWalk c p = m} ≃
      {w : Fin (D_N + 1) → Finset.Icc a b //
        w ∈ eulerTrailSeqs N ⟨0, h0_mem⟩ ⟨kStar, hk_mem⟩} :=
    { toFun := fun p ↦ ⟨toW p, htoW_mem p⟩
      invFun := fun w ↦ ⟨toP w, htoP_mem w⟩
      left_inv := fun _ ↦ Subtype.ext <| TrinomialWalk.posProj_injective <| funext fun i ↦ by
        simp [toP, toW]
      right_inv := fun _ ↦ Subtype.ext <| funext fun i ↦ Subtype.ext <| by
        simp [toW, toP] }
  have hsub_dom : (@Finset.filter _ (fun p ↦ cardMap D kStar p = c ∧ crossingOfWalk c p = m)
      (Classical.decPred _) (WalksAt D kStar)).card =
      Fintype.card {p : TrinomialWalk D //
        p ∈ WalksAt D kStar ∧ cardMap D kStar p = c ∧ crossingOfWalk c p = m} := by
    rw [← Fintype.card_coe]
    have hmem_filt : ∀ p : TrinomialWalk D,
        p ∈ @Finset.filter _ (fun p ↦ cardMap D kStar p = c ∧ crossingOfWalk c p = m)
            (Classical.decPred _) (WalksAt D kStar) ↔
          p ∈ WalksAt D kStar ∧ cardMap D kStar p = c ∧ crossingOfWalk c p = m :=
      fun p ↦ @Finset.mem_filter _ _ (Classical.decPred _) _ _
    exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, (hmem_filt x.1).mp x.2⟩,
      fun x ↦ ⟨x.1, (hmem_filt x.1).mpr x.2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [hsub_dom, ← Fintype.card_coe, Fintype.card_congr φ]

private theorem ite_coe_eq_ite {a b : ℤ} {x y : ℤ} (hx : x ∈ Finset.Icc a b)
    (hy : y ∈ Finset.Icc a b) :
    (if (⟨x, hx⟩ : Finset.Icc a b) = ⟨y, hy⟩ then (1 : ℤ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h; simp
  · simp [h, show (⟨x, hx⟩ : Finset.Icc a b) ≠ ⟨y, hy⟩ from fun heq ↦ h (congrArg Subtype.val heq)]

/-! ### Exact Trinomial Degeneracy Theorem -/

/-- Denominator-cleared natural-number product identity for `pathDegeneracy c`. -/
theorem pathDegeneracy_mul_eq_explicit_sum {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) : ∀ m ∈ feasibleCrossings c,
      (@Finset.filter _ (fun p ↦ cardMap D kStar p = c ∧ crossingOfWalk c p = m)
          (Classical.decPred _) (WalksAt D kStar)).card *
        ((∏ j ∈ Finset.Icc (supportMin c) (supportMax c),
            Nat.factorial (hCountNat c m (supportMin c) (supportMax c) j)) *
          (∏ j ∈ Finset.Ico (supportMin c) (supportMax c),
            Nat.factorial (uCount kStar m (supportMin c) (supportMax c) j) *
            Nat.factorial (dCount kStar m (supportMin c) (supportMax c) j))) =
        (∏ j ∈ Finset.Icc (supportMin c) (supportMax c), Nat.factorial (c j - 1)) *
          ((∏ j ∈ Finset.Ico (supportMin c) kStar,
              uCount kStar m (supportMin c) (supportMax c) j) *
            (∏ j ∈ Finset.Ico kStar (supportMax c),
              dCount kStar m (supportMin c) (supportMax c) j)) := by
  classical
  intro m hm
  let a := supportMin c; let b := supportMax c
  have h0_mem : (0 : ℤ) ∈ Finset.Icc a b :=
    Finset.mem_Icc.mpr ⟨supportMin_le_zero hc, zero_le_supportMax hc⟩
  have hk_mem : kStar ∈ Finset.Icc a b :=
    Finset.mem_Icc.mpr ⟨supportMin_le_of_pos
      (mem_supportSet.mp (kStar_mem_supportSet_of_mem_cardSet hc)), kStar_le_supportMax hc⟩
  rw [card_fiber_crossingOfWalk_eq hc hm h0_mem hk_mem]
  let N := trinomialTransMatrix c m; let termV : Finset.Icc a b := ⟨kStar, hk_mem⟩
  have harb_eq := card_isInArborescence_trinomial m hk_mem
  have harb_pos :
      0 < (@Finset.filter _ ((transitionMultigraph N).IsInArborescence termV)
        (Classical.decPred _) Finset.univ).card := by
    rw [harb_eq, Nat.mul_pos_iff_of_pos_left]
    · exact Finset.prod_pos fun j hj ↦ (mem_feasibleCrossings.mp hm).2.2.2 j hj
    · exact Finset.prod_pos fun j hj ↦ (mem_feasibleCrossings.mp hm).2.2.1 j hj
  have heuler := card_eulerTrailSeqs_eq N ⟨0, h0_mem⟩ termV
    (fun u ↦ by
      have hb := trinomialTransMatrix_balance hc hm u
      rw [ite_coe_eq_ite u.2 h0_mem, ite_coe_eq_ite u.2 hk_mem]; exact hb) harb_pos
  have hnum_eq : (∏ u : Finset.Icc a b,
      Nat.factorial (∑ v : Finset.Icc a b, N u v + (if u = termV then 1 else 0) - 1)) =
      ∏ j ∈ Finset.Icc a b, Nat.factorial (c j - 1) := by
    rw [← Finset.prod_coe_sort (Finset.Icc a b) (fun j ↦ Nat.factorial (c j - 1))]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hr := trinomialTransMatrix_row_sum hc hm u
    have hpos := pos_of_mem_Icc_support hc u.2
    have h1 : (if u = termV then 1 else 0) = if u.1 = kStar then 1 else 0 := by
      exact_mod_cast ite_coe_eq_ite u.2 hk_mem
    rw [hr, h1]
    by_cases huk : u.1 = kStar
    · rw [ite_eq_left huk]; congr 1
    · rw [ite_eq_right huk]; congr 1
  rw [← trinomialTransMatrix_prod_factorial c m, heuler, harb_eq, hnum_eq, mul_comm]

/-- **Exact degeneracy of a trinomial cardinality tuple**: for every `c ∈ cardSet D kStar`,
`pathDegeneracy c`
equals the finite-sum explicit factorial/crossing product over `feasibleCrossings c`. -/
theorem pathDegeneracy_eq_explicit_sum_rat {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) : (pathDegeneracy c : ℚ) =
      (∏ j ∈ Finset.Icc (supportMin c) (supportMax c), (Nat.factorial (c j - 1) : ℚ)) *
        ∑ m ∈ feasibleCrossings c,
          ((∏ j ∈ Finset.Ico (supportMin c) kStar,
              (uCount kStar m (supportMin c) (supportMax c) j : ℚ)) *
            (∏ j ∈ Finset.Ico kStar (supportMax c),
              (dCount kStar m (supportMin c) (supportMax c) j : ℚ))) /
          ((∏ j ∈ Finset.Icc (supportMin c) (supportMax c),
              (Nat.factorial (hCountNat c m (supportMin c) (supportMax c) j) : ℚ)) *
            (∏ j ∈ Finset.Ico (supportMin c) (supportMax c),
              (Nat.factorial (uCount kStar m (supportMin c) (supportMax c) j) : ℚ) *
              (Nat.factorial (dCount kStar m (supportMin c) (supportMax c) j) : ℚ))) := by
  classical
  let a := supportMin c; let b := supportMax c
  have hpart : pathDegeneracy c = ∑ m ∈ feasibleCrossings c,
      (@Finset.filter _ (fun p ↦ cardMap D kStar p = c ∧ crossingOfWalk c p = m)
        (Classical.decPred _) (WalksAt D kStar)).card := by
    rw [pathDegeneracy_def, Finset.card_eq_sum_card_fiberwise (f := crossingOfWalk c)
      (fun p hp ↦ crossingOfWalk_mem_feasibleCrossings
        (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1; ext p; simp only [Finset.mem_filter]; tauto
  rw [hpart, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hden_pos : (0 : ℚ) < ((∏ j ∈ Finset.Icc a b, (Nat.factorial (hCountNat c m a b j) : ℚ)) *
      (∏ j ∈ Finset.Ico a b, (Nat.factorial (uCount kStar m a b j) : ℚ) *
        (Nat.factorial (dCount kStar m a b j) : ℚ))) :=
    mul_pos (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Finset.prod_pos fun _ _ ↦ mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  rw [mul_div_assoc', eq_div_iff hden_pos.ne']
  have hq : ((@Finset.filter _ (fun p ↦ cardMap D kStar p = c ∧ crossingOfWalk c p = m)
        (Classical.decPred _) (WalksAt D kStar)).card : ℚ) *
      (((∏ j ∈ Finset.Icc a b, Nat.factorial (hCountNat c m a b j)) *
        (∏ j ∈ Finset.Ico a b,
          Nat.factorial (uCount kStar m a b j) * Nat.factorial (dCount kStar m a b j)) : ℕ) : ℚ) =
      ((∏ j ∈ Finset.Icc a b, Nat.factorial (c j - 1) : ℕ) : ℚ) *
        (((∏ j ∈ Finset.Ico a kStar, uCount kStar m a b j) *
          (∏ j ∈ Finset.Ico kStar b, dCount kStar m a b j) : ℕ) : ℚ) := by
    exact_mod_cast pathDegeneracy_mul_eq_explicit_sum hc m hm
  push_cast at hq; exact hq

/-- Determinant representation of path degeneracy,
expressing the numerator via the `(kStar, kStar)` principal minor of
`(transitionMultigraph (trinomialTransMatrix c m)).outLaplacianMatrix`. -/
theorem pathDegeneracy_eq_det_sum_rat {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar)
    (hk_mem : kStar ∈ Finset.Icc (supportMin c) (supportMax c)) : (pathDegeneracy c : ℚ) =
      (∏ j ∈ Finset.Icc (supportMin c) (supportMax c), (Nat.factorial (c j - 1) : ℚ)) *
        ∑ m ∈ feasibleCrossings c,
          ((((transitionMultigraph (trinomialTransMatrix c m)).outLaplacianMatrix
              (fun _ ↦ (1 : ℤ))).submatrix
            (fun x : {v : Finset.Icc (supportMin c) (supportMax c) // v ≠ ⟨kStar, hk_mem⟩} ↦ x.1)
            (fun x : {v : Finset.Icc (supportMin c) (supportMax c) // v ≠ ⟨kStar, hk_mem⟩} ↦
              x.1)).det : ℚ) /
          ((∏ j ∈ Finset.Icc (supportMin c) (supportMax c),
              (Nat.factorial (hCountNat c m (supportMin c) (supportMax c) j) : ℚ)) *
            (∏ j ∈ Finset.Ico (supportMin c) (supportMax c),
              (Nat.factorial (uCount kStar m (supportMin c) (supportMax c) j) : ℚ) *
              (Nat.factorial (dCount kStar m (supportMin c) (supportMax c) j) : ℚ))) := by
  rw [pathDegeneracy_eq_explicit_sum_rat hc]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  have hdet := det_submatrix_outLaplacianMatrix_trinomial m hk_mem
  have hnum : ((((transitionMultigraph (trinomialTransMatrix c m)).outLaplacianMatrix
      (fun _ ↦ (1 : ℤ))).submatrix
      (fun x : {v : Finset.Icc (supportMin c) (supportMax c) // v ≠ ⟨kStar, hk_mem⟩} ↦ x.1)
      (fun x : {v : Finset.Icc (supportMin c) (supportMax c) // v ≠ ⟨kStar, hk_mem⟩} ↦
        x.1)).det : ℚ) =
      (∏ j ∈ Finset.Ico (supportMin c) kStar,
        (uCount kStar m (supportMin c) (supportMax c) j : ℚ)) *
      (∏ j ∈ Finset.Ico kStar (supportMax c),
        (dCount kStar m (supportMin c) (supportMax c) j : ℚ)) := by
    exact_mod_cast hdet.1.trans hdet.2.2
  rw [hnum]

/-! ### Recovery of Raw Paths, Weighted Aggregation, and Running Witness -/

/-- Summing `pathDegeneracy c` over `cardSet D kStar` recovers `(WalksAt D kStar).card`. -/
theorem sum_pathDegeneracy_eq_card_WalksAt (D : ℕ) (kStar : ℤ) :
    ∑ c ∈ cardSet D kStar, pathDegeneracy c = (WalksAt D kStar).card :=
  (Finset.card_eq_sum_card_fiberwise (f := cardMap D kStar)
    (fun _ hp ↦ cardMap_mem_cardSet hp)).symm

private theorem prod_T_eq_T_sum {D : ℕ} (s : Fin D → TriStep) :
    (∏ i : Fin D, (LaurentPolynomial.T (s i).1 : LaurentPolynomial ℤ)) =
      LaurentPolynomial.T (∑ i : Fin D, (s i).1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun i ↦ s i.succ), ← LaurentPolynomial.T_add]

/-- The number of depth-`D` trinomial walks ending at `kStar` equals the `kStar`-coefficient
of the Laurent polynomial $(z^{-1} + 1 + z)^D$. -/
theorem card_WalksAt_eq_laurent_coeff (D : ℕ) (kStar : ℤ) : ((WalksAt D kStar).card : ℤ) =
    ((LaurentPolynomial.T (-1) + 1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ D).coeff
      kStar := by
  have huniv : (Finset.univ : Finset TriStep) = {TriStep.down, TriStep.stay, TriStep.up} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hx with rfl | rfl | rfl
    exacts [Or.inl (TriStep.ext TriStep.down_val.symm),
      Or.inr (Or.inl (TriStep.ext TriStep.stay_val.symm)),
      Or.inr (Or.inr (TriStep.ext TriStep.up_val.symm))]
  have hbase : (LaurentPolynomial.T (-1) + 1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ) =
      ∑ s : TriStep, LaurentPolynomial.T s.1 := by
    rw [huniv, Finset.sum_insert (by simp [TriStep.ext_iff]),
      Finset.sum_insert (by simp [TriStep.ext_iff]), Finset.sum_singleton,
      TriStep.down_val, TriStep.stay_val, TriStep.up_val, LaurentPolynomial.T_zero]; ring
  have hpow : (∑ s : TriStep, LaurentPolynomial.T s.1 : LaurentPolynomial ℤ) ^ D =
      ∑ p : TrinomialWalk D, LaurentPolynomial.T p.endPos := by
    calc (∑ s : TriStep, LaurentPolynomial.T s.1 : LaurentPolynomial ℤ) ^ D
        = ∏ _i : Fin D, ∑ s : TriStep, LaurentPolynomial.T s.1 := by
          rw [Finset.prod_const, Finset.card_fin]
      _ = ∑ s : Fin D → TriStep, ∏ i : Fin D, LaurentPolynomial.T (s i).1 :=
          Fintype.prod_sum (fun (_ : Fin D) (s : TriStep) ↦ LaurentPolynomial.T s.1)
      _ = ∑ s : Fin D → TriStep, LaurentPolynomial.T (∑ i : Fin D, (s i).1) :=
          Finset.sum_congr rfl fun s _ ↦ prod_T_eq_T_sum s
      _ = ∑ p : TrinomialWalk D, LaurentPolynomial.T p.endPos :=
          (Fintype.sum_equiv (TrinomialWalk.walkEquivSteps D)
            (fun p ↦ LaurentPolynomial.T p.endPos)
            (fun s ↦ LaurentPolynomial.T (∑ i : Fin D, (s i).1))
            (fun p ↦ by
              have hp : p = TrinomialWalk.ofSteps p.stepInc :=
                ((TrinomialWalk.walkEquivSteps D).left_inv p).symm
              conv_lhs => rw [hp, TrinomialWalk.endPos_ofSteps]
              rfl)).symm
  rw [hbase, hpow]
  simp only [AddMonoidAlgebra.coeff_sum]
  have heq : WalksAt D kStar = Finset.univ.filter fun p : TrinomialWalk D ↦ p.endPos = kStar := by
    ext p; rw [Finset.mem_filter, mem_WalksAt]; simp
  rw [heq, Finset.card_filter]; simp

/-- Fiber sum of `pathDegeneracy c` equals $[z^{k^*}](z^{-1} + 1 + z)^D$. -/
theorem sum_pathDegeneracy_eq_laurent_coeff (D : ℕ) (kStar : ℤ) :
    (∑ c ∈ cardSet D kStar, (pathDegeneracy c : ℤ)) =
      ((LaurentPolynomial.T (-1) + 1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ D).coeff
        kStar := by
  exact_mod_cast (sum_pathDegeneracy_eq_card_WalksAt D kStar).symm ▸
    card_WalksAt_eq_laurent_coeff D kStar

/-- Path-sum aggregation grouped by `cardSet D kStar` with `pathDegeneracy` weights. -/
theorem sum_walk_posProj_eq_sum_pathDegeneracy {R : Type*} [Semiring R] (D : ℕ) (kStar : ℤ)
    (v : ℤ → R) :
    ∑ p ∈ WalksAt D kStar, ∑ d : Fin (D + 1), v (p.posProj d) =
      ∑ c ∈ cardSet D kStar, (pathDegeneracy c : R) *
        ∑ j ∈ cardRange D kStar, (c j : R) * v j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := cardMap D kStar)
    (fun _ hp ↦ cardMap_mem_cardSet hp) (f := fun p ↦ ∑ d : Fin (D + 1), v (p.posProj d))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hterm : ∀ p ∈ (WalksAt D kStar).filter (fun p ↦ cardMap D kStar p = c),
      ∑ d : Fin (D + 1), v (p.posProj d) = ∑ j ∈ cardRange D kStar, (c j : R) * v j := by
    intro p hp; obtain ⟨hpw, hpc⟩ := Finset.mem_filter.mp hp
    rw [sum_posProj_eq_sum_cardMap_mul hpw v, hpc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, pathDegeneracy_def]

/-- Uniform average of path sums expressed via `pathDegeneracy`. -/
theorem mean_walk_posProj_eq_degeneracy_mean {R : Type*} [Field R] (D : ℕ) (kStar : ℤ)
    (v : ℤ → R) :
    (∑ p ∈ WalksAt D kStar, ∑ d : Fin (D + 1), v (p.posProj d)) / ((WalksAt D kStar).card : R) =
      (∑ c ∈ cardSet D kStar, (pathDegeneracy c : R) *
          ∑ j ∈ cardRange D kStar, (c j : R) * v j) /
        (∑ c ∈ cardSet D kStar, (pathDegeneracy c : R)) := by
  rw [sum_walk_posProj_eq_sum_pathDegeneracy, ← sum_pathDegeneracy_eq_card_WalksAt D kStar,
    Nat.cast_sum]

/-- Multiplicity $N_p$ of a fixed numerical aggregate `p_val` expressed by summing `pathDegeneracy`
over matching tuples. -/
theorem card_walk_posProj_agg_eq_sum_pathDegeneracy {R : Type*} [Semiring R] [DecidableEq R]
    (D : ℕ) (kStar : ℤ) (v : ℤ → R) (p_val : R) :
    ((WalksAt D kStar).filter fun p ↦ (∑ d : Fin (D + 1), v (p.posProj d)) = p_val).card =
      ∑ c ∈ (cardSet D kStar).filter
          (fun c ↦ (∑ j ∈ cardRange D kStar, (c j : R) * v j) = p_val),
        pathDegeneracy c := by
  rw [Finset.card_eq_sum_card_fiberwise (f := cardMap D kStar)
    (t := (cardSet D kStar).filter (fun c ↦ (∑ j ∈ cardRange D kStar, (c j : R) * v j) = p_val))
    (fun p hp ↦ by
      obtain ⟨hpw, hpv⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨cardMap_mem_cardSet hpw, ?_⟩
      rwa [← sum_posProj_eq_sum_cardMap_mul hpw v])]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc' := (Finset.mem_filter.mp hc).2; rw [pathDegeneracy_def]; congr 1; ext p
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hpw, _⟩, hpc⟩ ↦ ⟨hpw, hpc⟩,
    fun ⟨hpw, hpc⟩ ↦ ⟨⟨hpw, by rw [sum_posProj_eq_sum_cardMap_mul hpw v, hpc]; exact hc'⟩, hpc⟩⟩

/-- Running witness visit-count vector `(0, 0, 4, 1, 0)` at `D = 4, kStar = 0` (`c 0 = 4, c 1 = 1`).
-/
def witnessCounts40 : VisitCounts 4 0 :=
  VisitCounts.ofFn fun k ↦ if k = 0 then 4 else if k = 1 then 1 else 0

/-- Membership of `witnessCounts40` in `cardSet 4 0`. -/
theorem witnessCounts40_mem_cardSet : witnessCounts40 ∈ cardSet 4 0 := by
  let p := TrinomialWalk.ofSteps ![TriStep.up, TriStep.down, TriStep.stay, TriStep.stay]
  have hp : p ∈ WalksAt 4 0 := by rw [mem_WalksAt, TrinomialWalk.endPos_ofSteps]; decide
  refine mem_cardSet.mpr ⟨p, hp, ?_⟩
  rw [VisitCounts.ext_iff_mem_cardRange]; intro k hk
  have hsum := sum_posProj_eq_sum_cardMap (R := ℕ) hp (fun j ↦ if j = k then 1 else 0)
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun hnot ↦ absurd hk hnot)] at hsum
  simp only [ite_true, smul_eq_mul, mul_one] at hsum
  rw [← hsum, witnessCounts40, VisitCounts.ofFn_apply_of_mem _ hk]
  have hk' := mem_cardRange.mp hk; rw [kMinus_le_iff, le_kPlus_iff] at hk'
  have hcr : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcr with rfl | rfl | rfl | rfl | rfl <;>
    simp only [p, TrinomialWalk.posProj_ofSteps] <;> decide

/-- Exact degeneracy evaluation `pathDegeneracy witnessCounts40 = 3` via
`pathDegeneracy_eq_explicit_sum_rat`. -/
theorem pathDegeneracy_witnessCounts40 : pathDegeneracy witnessCounts40 = 3 := by
  have hc := witnessCounts40_mem_cardSet
  have hmin : supportMin witnessCounts40 = 0 := by
    refine le_antisymm (supportMin_le_zero hc) ?_
    have h0 : ¬ witnessCounts40 (-2) > 0 := by decide
    have h1 : ¬ witnessCounts40 (-1) > 0 := by decide
    have hcr := mem_cardRange.mp (supportMin_mem_cardRange (support_nonempty_of_mem_cardSet hc))
    rw [kMinus_le_iff, le_kPlus_iff] at hcr
    have ha := apply_supportMin_pos (support_nonempty_of_mem_cardSet hc)
    by_contra hlt
    have hcases : supportMin witnessCounts40 = -2 ∨ supportMin witnessCounts40 = -1 := by omega
    rcases hcases with h | h <;> rw [h] at ha <;> contradiction
  have hmax : supportMax witnessCounts40 = 1 := by
    refine le_antisymm ?_ (le_supportMax_of_pos (by decide : 0 < witnessCounts40 1))
    have h2 : ¬ witnessCounts40 2 > 0 := by decide
    have hcr := mem_cardRange.mp (supportMax_mem_cardRange (support_nonempty_of_mem_cardSet hc))
    rw [kMinus_le_iff, le_kPlus_iff] at hcr
    have hb := apply_supportMax_pos (support_nonempty_of_mem_cardSet hc)
    by_contra hgt
    have : supportMax witnessCounts40 = 2 := by omega
    rw [this] at hb; exact h2 hb
  have hc0 : witnessCounts40 0 = 4 := by decide
  have hc1 : witnessCounts40 1 = 1 := by decide
  have hm_eq : feasibleCrossings witnessCounts40 = {fun j ↦ if j = 0 then 1 else 0} := by
    ext m; rw [Finset.mem_singleton, mem_feasibleCrossings, hmin, hmax]
    constructor
    · rintro ⟨hsupp, hh, _, hd⟩; ext j
      by_cases hj : j = 0
      · subst hj; rw [ite_eq_left rfl]
        have hd0 := hd 0 (by simp); have hh1 := hh 1 (by simp)
        simp only [dCount_apply, uCount_apply, hCount_apply, cutImbalancePos_apply,
          cutImbalanceNeg_apply, cutImbalance_apply, hc1] at hd0 hh1
        rw [show (1 : ℤ) - 1 = 0 by ring] at hh1
        split_ifs at hd0 hh1 <;> omega
      · rw [hsupp j (by simp only [Finset.mem_Ico]; omega), ite_eq_right hj]
    · rintro rfl
      refine ⟨fun j hj ↦ by simp only [Finset.mem_Ico] at hj; simp [show j ≠ 0 by omega],
        fun j hj ↦ ?_, fun j hj ↦ by simp at hj, fun j hj ↦ ?_⟩
      · have hj' := Finset.mem_Icc.mp hj
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · simp [hCount_apply, uCount_apply, dCount_apply, cutImbalancePos_apply,
            cutImbalance_apply, hc0]
        · simp [hCount_apply, uCount_apply, dCount_apply, cutImbalanceNeg_apply,
            cutImbalance_apply, hc1]
      · have hj' := Finset.mem_Ico.mp hj; obtain rfl : j = 0 := by omega
        simp [dCount_apply, cutImbalanceNeg_apply, cutImbalance_apply]
  have hrat := pathDegeneracy_eq_explicit_sum_rat hc
  rw [hmin, hmax, hm_eq, Finset.sum_singleton, show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide,
    show Finset.Ico (0 : ℤ) 0 = ∅ by decide, show Finset.Ico (0 : ℤ) 1 = {0} by decide] at hrat
  simp only [Finset.prod_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.prod_singleton, Finset.prod_empty, hc0, hc1, Nat.add_one_sub_one, hCountNat_def,
    hCount_apply, uCount_apply, dCount_apply, cutImbalancePos_apply, cutImbalanceNeg_apply,
    cutImbalance_apply] at hrat
  norm_num [Nat.factorial] at hrat; exact_mod_cast hrat

end Papers.arxiv_2510_02727

end

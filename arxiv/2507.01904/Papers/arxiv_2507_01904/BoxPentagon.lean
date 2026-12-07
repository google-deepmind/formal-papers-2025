module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. B. Alkalaev, Semyon Mandrygin,
   "Multipoint conformal integrals in $D$ dimensions. Part II: Polygons and basis functions",
   arXiv:2507.01904 (v1), https://arxiv.org/abs/2507.01904. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01904.PolygonalSeries

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Box ($n = 4$) and Pentagon ($n = 5$) Conformal Integrals

Formalizes Sections 4.1 and 4.2 of Alkalaev and
Mandrygin (`arXiv:2507.01904v2`) under standard Lean axioms (Appendix B.1 lives in
`PentagonAppendix`):

1. Box ($n = 4$): `orderedTripleSet 4` ($R_4$, card $4$), `masterTripleSet 4 = {t_4_123}`,
   chambers, triangle-factor `\eqref{S_4_123}`, leg-factor `\eqref{V_4_123}`, cross-ratios
   `\eqref{cros_4}`, transianic matrix `\eqref{B4_123}`, double series `\eqref{H4_123}`,
   unconditional Appell $F_4$ reductions `\eqref{H4_123_F4}` and Horn summability for all
   four triples, cyclic swaps `\eqref{cross_4_cycled}`, `\eqref{basis_4_1}`, and
   `\eqref{box_reconstruction}`.
2. Pentagon ($n = 5$): `orderedTripleSet 5` ($R_5$, card $10$), `masterTripleSet 5` (card $2$),
   triangle-factors `\eqref{S_5}`, chambers, leg-factors `\eqref{V_5}`, cross-ratios
   `\eqref{cross_5_123}` and `\eqref{cross_5_124}`, box-to-pentagon prefix embeddings $4 \to 5$,
   transianic matrices `\eqref{B5_123}` and `\eqref{B5_124}`, 5-fold series `\eqref{H5_123}` and
   `\eqref{H5_122}` (note paper label typo `\label{H5_122}` for `H_5^{<124>}` at
   `Arxiv_1.tex:1405`), cyclic orbits `\eqref{basis_5_orbit_123}`–`\eqref{basis_5_orbit_124}`,
   and 10-term reconstruction `\eqref{pentagon_reconstruction}`.
-/

public section

namespace Papers.arxiv_2507_01904

open Finset Polynomial SpecialFunctions

/-! ### Shared Private Helpers for $n = 4$ and $n = 5$ -/

private theorem card_sdiff_eq_of_subset {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ \ s).card = n - s.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
private theorem sqDist_permConfig {D n : ℕ} (π : Equiv.Perm (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (i j : Fin n) :
    sqDist (permConfig π x) i j = sqDist x (π i) (π j) := by
  rw [sqDist_apply, sqDist_apply, permConfig_apply, permConfig_apply]
private theorem cycShift_pow_val_eq {n : ℕ} (r : ℕ) (a b : Fin n) (h : (a.1 + r) % n = b.1) :
    (cycShift n ^ r) a = b := Fin.ext (by rw [val_cycShift_pow]; exact h)
private theorem quadCrossRatio_cycShift {D n : ℕ} (r : ℕ) (a b c d a' b' c' d' : Fin n)
    (ha : (cycShift n ^ r) a = a') (hb : (cycShift n ^ r) b = b')
    (hc : (cycShift n ^ r) c = c') (hd : (cycShift n ^ r) d = d')
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    quadCrossRatio (permConfig (cycShift n ^ r) x) a b c d = quadCrossRatio x a' b' c' d' := by
  simp only [quadCrossRatio_apply, sqDist_permConfig, ha, hb, hc, hd]
private def cycTripleMatchB {n : ℕ} (r : ℕ) (t s : OrderedTriple n) : Bool :=
  let ok (u : Fin n) := (u.1 + r) % n == s.i.1 || (u.1 + r) % n == s.j.1 || (u.1 + r) % n == s.k.1
  ok t.i && ok t.j && ok t.k
private theorem cycAction_of_matchB {n r : ℕ} {t s : OrderedTriple n}
    (h : cycTripleMatchB r t s = true) : cycAction r t = s := by
  simp only [cycTripleMatchB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  have mem_of {a : Fin n} (ha : (a.1 + r) % n = s.i.1 ∨ (a.1 + r) % n = s.j.1 ∨
      (a.1 + r) % n = s.k.1) : (cycShift n ^ r) a ∈ s.toFinset := by
    rw [OrderedTriple.mem_toFinset]; rcases ha with h1 | h1 | h1
    exacts [Or.inl (cycShift_pow_val_eq r a s.i h1),
      Or.inr (Or.inl (cycShift_pow_val_eq r a s.j h1)),
      Or.inr (Or.inr (cycShift_pow_val_eq r a s.k h1))]
  apply OrderedTriple.toFinset_injective; rw [cycAction_toFinset]
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by
    rw [Finset.card_image_of_injective _ (cycShift n ^ r).injective, t.card_toFinset,
      s.card_toFinset])
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  rw [OrderedTriple.mem_toFinset] at hx
  rcases hx with rfl | rfl | rfl <;> [exact mem_of h.1.1; exact mem_of h.1.2; exact mem_of h.2]
private theorem cycAction_mod_self {n : ℕ} (m : ℕ) (t : OrderedTriple n) :
    cycAction m t = cycAction (m % n) t := by
  apply OrderedTriple.toFinset_injective; rw [cycAction_toFinset, cycAction_toFinset]
  exact Finset.image_congr fun x _ ↦
    Fin.ext (by rw [val_cycShift_pow, val_cycShift_pow, Nat.add_mod_mod])
private theorem isMasterTriple_of_lt {n : ℕ} (hn : 0 < n) (t : OrderedTriple n)
    (h : ∀ m < n, t.sumVal < (cycAction m t).sumVal ∨
      (t.sumVal = (cycAction m t).sumVal ∧ t ≤ cycAction m t)) : IsMasterTriple t := by
  rw [isMasterTriple_iff]; intro m; rw [cycAction_mod_self]; exact h (m % n) (Nat.mod_lt m hn)
private theorem not_isMasterTriple_of_matchB {n r : ℕ} {t s : OrderedTriple n}
    (hm : cycTripleMatchB r t s = true)
    (hsum : s.i.1 + s.j.1 + s.k.1 < t.i.1 + t.j.1 + t.k.1) : ¬ IsMasterTriple t := by
  intro ht; have h0 := (isMasterTriple_iff t).mp ht r
  rw [cycAction_of_matchB hm, OrderedTriple.sumVal_def, OrderedTriple.sumVal_def] at h0; omega
private theorem fin5_cases (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x <;> simp
private theorem list_finRange_five_flatMap {α : Type*} (f : Fin 5 → List α)
    (p m : Fin 5) (hpm : p < m) (hzero : ∀ x : Fin 5, x ≠ p → x ≠ m → f x = []) :
    (List.finRange 5).flatMap f = f p ++ f m := by
  rw [show List.finRange 5 = [0, 1, 2, 3, 4] by decide]
  rcases fin5_cases p with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd hpm (by decide) | simp [hzero]
private theorem fin4_uniq_outside (t : OrderedTriple 4) (m : Fin 4) (hm : m ∉ t.toFinset) :
    ∀ x : Fin 4, x ≠ m → x ∈ t.toFinset := fun x hxm ↦ by_contra fun hxt ↦ by
  have hle := Finset.card_le_card (show ({x, m} : Finset (Fin 4)) ⊆ Finset.univ \ t.toFinset
    from fun y hy ↦ by rcases Finset.mem_insert.mp hy with rfl | hy' <;> simp_all)
  rw [Finset.card_pair hxm, card_sdiff_eq_of_subset, t.card_toFinset] at hle; omega
private theorem algCrossRatios_four_of_eq (t : OrderedTriple 4) (m : Fin 4) (s : Fin 3)
    (hch_eq : openChamber t s = {m}) : algCrossRatios 4 t = let uvw := chamberTriple t s
      [.quad uvw.1 uvw.2.1 uvw.2.2 m, .quad uvw.2.2 uvw.2.1 uvw.1 m] := by
  have hm_not : m ∉ t.toFinset := Finset.disjoint_left.mp
    (disjoint_openChamber_toFinset t s) (hch_eq ▸ Finset.mem_singleton_self m)
  have huniq := fin4_uniq_outside t m hm_not
  have hflt : Finset.univ.filter (fun p : Fin 4 ↦ p ∉ t.toFinset ∧ p < m) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      (Finset.mem_filter.mp hp).2.1 (huniq p (Finset.mem_filter.mp hp).2.2.ne)
  have hch := (mem_openChamber_iff_chamberOf_eq hm_not s).mp (hch_eq ▸ Finset.mem_singleton_self m)
  have hfor_m : algCrossRatiosFor 4 t m = let uvw := chamberTriple t s
      [.quad uvw.1 uvw.2.1 uvw.2.2 m, .quad uvw.2.2 uvw.2.1 uvw.1 m] := by
    simp only [algCrossRatiosFor_def, hm_not, ↓reduceIte, hch, hflt,
      Finset.sort_empty, List.map_nil, List.append_nil]
  rw [algCrossRatios_def, show List.finRange 4 = [0, 1, 2, 3] by decide]
  rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
    simp [hfor_m, fun x hx ↦ algCrossRatiosFor_of_mem (huniq x hx)]
private theorem algCrossRatios_five_eq (t : OrderedTriple 5) (p m : Fin 5) (sp sm : Fin 3)
    (hpm : p < m) (hp_ch : p ∈ openChamber t sp) (hm_ch : m ∈ openChamber t sm) :
    algCrossRatios 5 t = let uvw_p := chamberTriple t sp; let uvw_m := chamberTriple t sm
      [.quad uvw_p.1 uvw_p.2.1 uvw_p.2.2 p, .quad uvw_p.2.2 uvw_p.2.1 uvw_p.1 p,
        .quad uvw_m.1 uvw_m.2.1 uvw_m.2.2 m, .quad uvw_m.2.2 uvw_m.2.1 uvw_m.1 m,
        if sp = sm then .cubic uvw_m.1 uvw_m.2.1 uvw_m.2.2 p m
        else .quad (vertexOfChamber t sp) uvw_m.2.1 p m] := by
  have hp_not := Finset.disjoint_left.mp (disjoint_openChamber_toFinset t sp) hp_ch
  have hm_not := Finset.disjoint_left.mp (disjoint_openChamber_toFinset t sm) hm_ch
  have huniv (x : Fin 5) (hxp : x ≠ p) (hxm : x ≠ m) : x ∈ t.toFinset := by_contra fun hxt ↦ by
    have hle := Finset.card_le_card (show ({x, p, m} : Finset (Fin 5)) ⊆ Finset.univ \ t.toFinset
      from fun y hy ↦ by rcases Finset.mem_insert.mp hy with rfl | hy' <;>
        [simp [hxt]; rcases Finset.mem_insert.mp hy' with rfl | hy'' <;> simp_all])
    rw [Finset.card_triple_eq_three_iff.mpr ⟨hxp, hxm, hpm.ne⟩, card_sdiff_eq_of_subset,
      t.card_toFinset] at hle; omega
  have hflt_p : Finset.univ.filter (fun q : Fin 5 ↦ q ∉ t.toFinset ∧ q < p) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ (Finset.mem_filter.mp hq).2.1
      (huniv q (Finset.mem_filter.mp hq).2.2.ne ((Finset.mem_filter.mp hq).2.2.trans hpm).ne)
  have hflt_m : Finset.univ.filter (fun q : Fin 5 ↦ q ∉ t.toFinset ∧ q < m) = {p} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hq, hqm⟩ ↦ by_contra fun hqp ↦ hq (huniv q hqp hqm.ne),
      by rintro rfl; exact ⟨hp_not, hpm⟩⟩
  rw [algCrossRatios_def, list_finRange_five_flatMap (algCrossRatiosFor 5 t) p m hpm
    fun x hxp hxm ↦ algCrossRatiosFor_of_mem (huniv x hxp hxm)]
  simp only [algCrossRatiosFor_def, hp_not, hm_not, ↓reduceIte, hflt_p, hflt_m,
    (mem_openChamber_iff_chamberOf_eq hp_not sp).mp hp_ch,
    (mem_openChamber_iff_chamberOf_eq hm_not sm).mp hm_ch,
    Finset.sort_empty, List.map_nil, List.append_nil, Finset.sort_singleton, List.map_singleton]
  split_ifs <;> rfl
private theorem legFactor_four_of_eq {D : ℕ} (t : OrderedTriple 4) (a : Fin 4 → ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin D)) (m : Fin 4) (s : Fin 3)
    (hch_eq : openChamber t s = {m}) :
    legFactor t a x = (sqDist x t.i t.j) ^ (cycIntervalDualSum (D : ℝ) a t.i t.j) *
      (sqDist x t.j t.k) ^ (cycIntervalDualSum (D : ℝ) a t.j t.k) *
      (sqDist x t.k t.i) ^ (cycIntervalDualSum (D : ℝ) a t.k t.i) *
      (sqDist x (vertexOfChamber t s) m) ^ (-a m) := by
  have hm_not : m ∉ t.toFinset := Finset.disjoint_left.mp
    (disjoint_openChamber_toFinset t s) (hch_eq ▸ Finset.mem_singleton_self m)
  have hempty (s' : Fin 3) (hs' : s' ≠ s) : openChamber t s' = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      Finset.disjoint_left.mp (disjoint_openChamber_toFinset t s') hy
        (fin4_uniq_outside t m hm_not y fun h ↦ Finset.disjoint_left.mp
          (openChamber_pairwiseDisjoint t hs') hy (h ▸ hch_eq ▸ Finset.mem_singleton_self m))
  rw [legFactor_apply]
  rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
    simp [hch_eq, hempty, mul_assoc]
private theorem legFactor_five_eq {D : ℕ} (t : OrderedTriple 5) (a : Fin 5 → ℝ)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) (c0 c1 c2 : Finset (Fin 5))
    (hc0 : ∀ p : Fin 5, (t.j < p ∧ p < t.k) ↔ p ∈ c0)
    (hc1 : ∀ p : Fin 5, (t.k < p ∨ p < t.i) ↔ p ∈ c1)
    (hc2 : ∀ p : Fin 5, (t.i < p ∧ p < t.j) ↔ p ∈ c2) :
    legFactor t a x = (sqDist x t.i t.j) ^ cycIntervalDualSum (D : ℝ) a t.i t.j *
      (sqDist x t.j t.k) ^ cycIntervalDualSum (D : ℝ) a t.j t.k *
      (sqDist x t.k t.i) ^ cycIntervalDualSum (D : ℝ) a t.k t.i *
      ((∏ p ∈ c0, (sqDist x t.i p) ^ (-a p)) *
        (∏ p ∈ c1, (sqDist x t.j p) ^ (-a p)) * (∏ p ∈ c2, (sqDist x t.k p) ^ (-a p))) := by
  have h0 : openChamber t 0 = c0 := by ext p; rw [mem_openChamber_zero_iff]; exact hc0 p
  have h1 : openChamber t 1 = c1 := by ext p; rw [mem_openChamber_one_iff]; exact hc1 p
  have h2 : openChamber t 2 = c2 := by ext p; rw [mem_openChamber_two_iff]; exact hc2 p
  rw [legFactor_apply, h0, h1, h2]; ring

/-! ### 1. Box Conformal Integral (§4.1) -/

section Box

/-- Canonical ordered triple `⟨0, 1, 2⟩` ($\langle 123 \rangle$) for $n = 4$. -/
def t_4_123 : OrderedTriple 4 := ⟨0, 1, 2, by decide, by decide⟩
theorem t_4_123_def : t_4_123 = ⟨0, 1, 2, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_4_123_i : t_4_123.i = 0 := by with_unfolding_all rfl
theorem t_4_123_j : t_4_123.j = 1 := by with_unfolding_all rfl
theorem t_4_123_k : t_4_123.k = 2 := by with_unfolding_all rfl
/-- Ordered triple `⟨1, 2, 3⟩` ($\langle 234 \rangle$) for $n = 4$. -/
def t_4_234 : OrderedTriple 4 := ⟨1, 2, 3, by decide, by decide⟩
theorem t_4_234_def : t_4_234 = ⟨1, 2, 3, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_4_234_i : t_4_234.i = 1 := by with_unfolding_all rfl
theorem t_4_234_j : t_4_234.j = 2 := by with_unfolding_all rfl
theorem t_4_234_k : t_4_234.k = 3 := by with_unfolding_all rfl
/-- Ordered triple `⟨0, 2, 3⟩` ($\langle 134 \rangle$) for $n = 4$. -/
def t_4_134 : OrderedTriple 4 := ⟨0, 2, 3, by decide, by decide⟩
theorem t_4_134_def : t_4_134 = ⟨0, 2, 3, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_4_134_i : t_4_134.i = 0 := by with_unfolding_all rfl
theorem t_4_134_j : t_4_134.j = 2 := by with_unfolding_all rfl
theorem t_4_134_k : t_4_134.k = 3 := by with_unfolding_all rfl
/-- Ordered triple `⟨0, 1, 3⟩` ($\langle 124 \rangle$) for $n = 4$. -/
def t_4_124 : OrderedTriple 4 := ⟨0, 1, 3, by decide, by decide⟩
theorem t_4_124_def : t_4_124 = ⟨0, 1, 3, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_4_124_i : t_4_124.i = 0 := by with_unfolding_all rfl
theorem t_4_124_j : t_4_124.j = 1 := by with_unfolding_all rfl
theorem t_4_124_k : t_4_124.k = 3 := by with_unfolding_all rfl

/-- Cyclic orbit parameterization of all four box triples from `t_4_123`. -/
theorem cycAction_one_t_4_123 : cycAction 1 t_4_123 = t_4_234 :=
  cycAction_of_matchB (by with_unfolding_all decide)
theorem cycAction_two_t_4_123 : cycAction 2 t_4_123 = t_4_134 :=
  cycAction_of_matchB (by with_unfolding_all decide)
theorem cycAction_three_t_4_123 : cycAction 3 t_4_123 = t_4_124 :=
  cycAction_of_matchB (by with_unfolding_all decide)

/-- Explicit enumeration of $R_4$ and $T_4$ (`Arxiv_1.tex:1028`). -/
theorem orderedTripleSet_four :
    orderedTripleSet 4 = {t_4_123, t_4_234, t_4_134, t_4_124} := by
  ext t; simp only [mem_orderedTripleSet, Finset.mem_insert, Finset.mem_singleton, true_iff,
    OrderedTriple.ext_iff, t_4_123_i, t_4_123_j, t_4_123_k, t_4_234_i, t_4_234_j, t_4_234_k,
    t_4_134_i, t_4_134_j, t_4_134_k, t_4_124_i, t_4_124_j, t_4_124_k]
  rcases t with ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, hij, hjk⟩
  have h1 : i < j := hij; have h2 : j < k := hjk; simp only [Fin.ext_iff]; omega
theorem card_orderedTripleSet_four : (orderedTripleSet 4).card = 4 := by rw [card_orderedTripleSet]

theorem masterTripleSet_four : masterTripleSet 4 = {t_4_123} := by
  have hm123 : IsMasterTriple t_4_123 := isMasterTriple_of_lt (by decide) t_4_123 fun m hm ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
    · rw [cycAction_zero]; exact Or.inr ⟨rfl, le_rfl⟩
    · simp only [cycAction_one_t_4_123, OrderedTriple.sumVal_def]; with_unfolding_all decide
    · simp only [cycAction_two_t_4_123, OrderedTriple.sumVal_def]; with_unfolding_all decide
    · simp only [cycAction_three_t_4_123, OrderedTriple.sumVal_def]; with_unfolding_all decide
  ext t; rw [mem_masterTripleSet, Finset.mem_singleton]
  have ht := mem_orderedTripleSet t; rw [orderedTripleSet_four] at ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact iff_of_true hm123 rfl
  · exact iff_of_false (not_isMasterTriple_of_matchB (r := 3) (s := t_4_123)
      (by with_unfolding_all decide) (by with_unfolding_all decide))
      fun h ↦ absurd (congrArg OrderedTriple.i h) (by rw [t_4_234_i, t_4_123_i]; decide)
  · exact iff_of_false (not_isMasterTriple_of_matchB (r := 2) (s := t_4_123)
      (by with_unfolding_all decide) (by with_unfolding_all decide))
      fun h ↦ absurd (congrArg OrderedTriple.j h) (by rw [t_4_134_j, t_4_123_j]; decide)
  · exact iff_of_false (not_isMasterTriple_of_matchB (r := 1) (s := t_4_123)
      (by with_unfolding_all decide) (by with_unfolding_all decide))
      fun h ↦ absurd (congrArg OrderedTriple.k h) (by rw [t_4_124_k, t_4_123_k]; decide)
theorem card_masterTripleSet_four : (masterTripleSet 4).card = 1 := by
  rw [masterTripleSet_four, Finset.card_singleton]

/-- Box master triangle-factor $\mathrm{S}_4^{\langle 123\rangle}(\mathbf{a})$ (`\eqref{S_4_123}`).
-/
theorem triangleFactor_box_123 (D : ℝ) (a : Fin 4 → ℝ) :
    triangleFactor D a t_4_123 =
      (Real.Gamma (-cycIntervalDualSum D a 0 1) * Real.Gamma (-cycIntervalDualSum D a 1 2) *
          Real.Gamma (-cycIntervalDualSum D a 2 0)) /
        (Real.Gamma (a 0) * Real.Gamma (a 1) * Real.Gamma (a 2)) := by
  rw [triangleFactor_def, t_4_123_i, t_4_123_j, t_4_123_k]
theorem openChamber_box_123_zero : openChamber t_4_123 0 = ∅ := by
  ext x; rw [mem_openChamber_zero_iff, t_4_123_j, t_4_123_k]; fin_cases x <;> simp
theorem openChamber_box_123_one : openChamber t_4_123 1 = {3} := by
  ext x; rw [mem_openChamber_one_iff, t_4_123_k, t_4_123_i]; fin_cases x <;> simp
theorem openChamber_box_123_two : openChamber t_4_123 2 = ∅ := by
  ext x; rw [mem_openChamber_two_iff, t_4_123_i, t_4_123_j]; fin_cases x <;> simp
theorem chamberCard_box_123 :
    chamberCard t_4_123 0 = 0 ∧ chamberCard t_4_123 1 = 1 ∧ chamberCard t_4_123 2 = 0 := by
  rw [chamberCard_apply, chamberCard_apply, chamberCard_apply,
    openChamber_box_123_zero, openChamber_box_123_one, openChamber_box_123_two]; simp
/-- Box master leg-factor $\mathrm{V}_4^{\langle 123\rangle}(\mathbf{a} \mid \mathbf{x})$
(`Arxiv_1.tex:1064`, `\eqref{V_4_123}`). -/
theorem legFactor_box_123 (D : ℕ) (a : Fin 4 → ℝ) (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    legFactor t_4_123 a x =
      (sqDist x 0 1) ^ (cycIntervalDualSum (D : ℝ) a 0 1) *
        (sqDist x 1 2) ^ (cycIntervalDualSum (D : ℝ) a 1 2) *
        (sqDist x 2 0) ^ (cycIntervalDualSum (D : ℝ) a 2 0) * (sqDist x 1 3) ^ (-a 3) := by
  rw [legFactor_four_of_eq t_4_123 a x 3 1 openChamber_box_123_one,
    vertexOfChamber_one, t_4_123_i, t_4_123_j, t_4_123_k]

/-- Canonical 2-element cross-ratio index equivalence `Fin 2 ≃ Fin (algCrossRatios 4 t).length`
for any 4-point triple `t`. -/
def boxCrossIndex (t : OrderedTriple 4) : Fin 2 ≃ Fin (algCrossRatios 4 t).length :=
  finCongr (by simpa using (length_algCrossRatios 4 t).symm)
theorem boxCrossIndex_def (t : OrderedTriple 4) :
    boxCrossIndex t = finCongr (by simpa using (length_algCrossRatios 4 t).symm) := by
  with_unfolding_all rfl
@[simp] theorem val_boxCrossIndex (t : OrderedTriple 4) (p : Fin 2) :
    (boxCrossIndex t p : ℕ) = p.1 := by rw [boxCrossIndex_def]; rfl
@[simp] theorem val_boxCrossIndex_symm (t : OrderedTriple 4)
    (q : Fin (algCrossRatios 4 t).length) : ((boxCrossIndex t).symm q : ℕ) = q.1 := by
  rw [boxCrossIndex_def]; rfl

theorem algCrossRatios_box_123 : algCrossRatios 4 t_4_123 = [.quad 0 1 2 3, .quad 2 1 0 3] := by
  rw [algCrossRatios_four_of_eq t_4_123 3 1 openChamber_box_123_one,
    chamberTriple_one, t_4_123_i, t_4_123_j, t_4_123_k]
theorem length_algCrossRatios_box_123 : (algCrossRatios 4 t_4_123).length = 2 := by
  rw [algCrossRatios_box_123]; rfl
/-- Dolan–Osborn box cross-ratios (`\eqref{cros_4}`) and transianic matrix (`\eqref{B4_123}`). -/
theorem cross_box_123_zero {D : ℕ} (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 0) = quadCrossRatio x 0 1 2 3 ∧
      polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 0) =
        (sqDist x 0 1 * sqDist x 2 3) / (sqDist x 0 2 * sqDist x 1 3) := by
  simp only [polygonalCrossRatioVec_apply, Fin.getElem_fin, val_boxCrossIndex,
    algCrossRatios_box_123, Fin.val_zero, List.getElem_cons_zero, CrossRatioDiagram.eval_quad,
    quadCrossRatio_apply, and_self]
theorem cross_box_123_one {D : ℕ} (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 1) = quadCrossRatio x 2 1 0 3 ∧
      polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 1) =
        (sqDist x 0 3 * sqDist x 1 2) / (sqDist x 0 2 * sqDist x 1 3) := by
  simp only [polygonalCrossRatioVec_apply, Fin.getElem_fin, val_boxCrossIndex,
    algCrossRatios_box_123, Fin.val_one, List.getElem_cons_succ, List.getElem_cons_zero,
    CrossRatioDiagram.eval_quad, quadCrossRatio_apply, sqDist_comm x 2 1, sqDist_comm x 0 3,
    sqDist_comm x 2 0, mul_comm (sqDist x 1 2), and_self]
theorem transianicVertexMatrix_box_123 (l : Fin 4) (p : Fin 2) :
    transianicVertexMatrix 4 t_4_123 l (boxCrossIndex t_4_123 p) = 1 := by
  fin_cases p <;> fin_cases l <;>
    simp [transianicVertexMatrix_apply, transianicVertexIndex_apply, algCrossRatios_box_123]
theorem transianicTriangleMatrix_box_123 (e : Fin 3) (p : Fin 2) :
    transianicTriangleMatrix 4 t_4_123 e (boxCrossIndex t_4_123 p) =
      if e = 0 then (if p = 0 then 1 else 0)
      else if e = 1 then (if p = 0 then 0 else 1) else -1 := by
  fin_cases e <;> fin_cases p <;>
    simp [transianicTriangleMatrix_apply, t_4_123_i, t_4_123_j, t_4_123_k,
      transianicEdgeIndex_apply, algCrossRatios_box_123]

private def boxNatPairEquiv (t : OrderedTriple 4) :
    (Fin (algCrossRatios 4 t).length → ℕ) ≃ ℕ × ℕ where
  toFun k := (k (boxCrossIndex t 0), k (boxCrossIndex t 1))
  invFun mn q := if (boxCrossIndex t).symm q = 0 then mn.1 else mn.2
  left_inv k := funext fun q ↦ by
    dsimp only; generalize hq : (boxCrossIndex t).symm q = i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      rw [← (Equiv.symm_apply_eq _).mp hq] <;> simp
  right_inv _ := by ext <;> simp
private theorem boxNatPairEquiv_symm_apply (t : OrderedTriple 4) (mn : ℕ × ℕ)
    (q : Fin (algCrossRatios 4 t).length) :
    (boxNatPairEquiv t).symm mn q = if (boxCrossIndex t).symm q = 0 then mn.1 else mn.2 := by
  with_unfolding_all rfl
private theorem chamberTriple_props {n : ℕ} (t : OrderedTriple n) (s : Fin 3) :
    let u := (chamberTriple t s).1; let v := (chamberTriple t s).2.1
    let w := (chamberTriple t s).2.2
    v = vertexOfChamber t s ∧ u ∈ t.toFinset ∧ v ∈ t.toFinset ∧ w ∈ t.toFinset ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  have hneq : t.i ≠ t.j ∧ t.i ≠ t.k ∧ t.j ≠ t.k := ⟨t.hij.ne, t.hik.ne, t.hjk.ne⟩
  fin_cases s <;> simp [hneq.1, hneq.2.1, hneq.2.2, hneq.1.symm, hneq.2.1.symm, hneq.2.2.symm]
private theorem transianicEdgeIndex_quad_ca {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (had : a ≠ d) :
    transianicEdgeIndex (.quad a b c d) s(c, a) = -1 := by
  simp only [transianicEdgeIndex_apply, CrossRatioDiagram.greenEdges_quad,
    CrossRatioDiagram.orangeEdges_quad, Finset.mem_insert, Finset.mem_singleton]
  split_ifs with h1 h2
  · exfalso; rcases h1 with h1 | h1 <;> rw [Sym2.eq_iff] at h1 <;> tauto
  · rfl
  · exact absurd (Or.inl Sym2.eq_swap) h2
private theorem transianicEdgeIndex_quad_bc {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    transianicEdgeIndex (.quad a b c d) s(b, c) = 0 := by
  have hne {x y u v : Fin n} (h1 : x ≠ u ∨ y ≠ v) (h2 : x ≠ v ∨ y ≠ u) : s(x, y) ≠ s(u, v) :=
    fun h ↦ (Sym2.eq_iff.mp h).elim (fun p ↦ h1.elim (· p.1) (· p.2))
      (fun p ↦ h2.elim (· p.1) (· p.2))
  simp only [transianicEdgeIndex_apply, CrossRatioDiagram.greenEdges_quad,
    CrossRatioDiagram.orangeEdges_quad, Finset.mem_insert, Finset.mem_singleton]
  split_ifs with ha hb
  · exact absurd ha (not_or.mpr ⟨hne (Or.inl hab.symm) (Or.inr hac.symm),
      hne (Or.inr hcd) (Or.inl hbd)⟩)
  · exact absurd hb (not_or.mpr ⟨hne (Or.inl hab.symm) (Or.inr hac.symm),
      hne (Or.inr hcd) (Or.inl hbd)⟩)
  · rfl
private theorem polygonalTerm_four_eq_tsum_term (D : ℝ) (t : OrderedTriple 4) (m : Fin 4)
    (s : Fin 3) (hch_eq : openChamber t s = {m}) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t).length → ℝ) (mn : ℕ × ℕ) :
    let uvw := chamberTriple t s
    polygonalTerm D t a y ((boxNatPairEquiv t).symm mn) =
      ((-1 : ℝ) ^ (mn.1 + mn.2) * (ascPochhammer ℝ (mn.1 + mn.2)).eval (a m)) /
        (intPochhammer (1 + cycIntervalDualSum D a uvw.1 uvw.2.1) (mn.1 : ℤ) *
          intPochhammer (1 + cycIntervalDualSum D a uvw.2.1 uvw.2.2) (mn.2 : ℤ) *
          intPochhammer (1 + cycIntervalDualSum D a uvw.2.2 uvw.1) (-(mn.1 + mn.2 : ℕ) : ℤ)) *
        ((y (boxCrossIndex t 0) ^ mn.1 / (mn.1.factorial : ℝ)) *
          (y (boxCrossIndex t 1) ^ mn.2 / (mn.2.factorial : ℝ))) := by
  intro uvw
  have hm_not : m ∉ t.toFinset := Finset.disjoint_left.mp
    (disjoint_openChamber_toFinset t s) (hch_eq ▸ Finset.mem_singleton_self m)
  have halg := algCrossRatios_four_of_eq t m s hch_eq; dsimp only at halg
  obtain ⟨_, hu_in, hv_in, hw_in, huv, huw, hvw⟩ := chamberTriple_props t s
  have ⟨hm1, hm2, hm3⟩ : m ≠ uvw.1 ∧ m ≠ uvw.2.1 ∧ m ≠ uvw.2.2 :=
    ⟨fun h ↦ hm_not (h ▸ hu_in), fun h ↦ hm_not (h ▸ hv_in), fun h ↦ hm_not (h ▸ hw_in)⟩
  have hsdiff : Finset.univ \ t.toFinset = {m} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx ↦ by_contra fun hxm ↦ hx (fin4_uniq_outside t m hm_not x hxm),
      by rintro rfl; exact hm_not⟩
  let k := (boxNatPairEquiv t).symm mn
  have hk0 : k (boxCrossIndex t 0) = mn.1 := by simp [k, boxNatPairEquiv_symm_apply]
  have hk1 : k (boxCrossIndex t 1) = mn.2 := by simp [k, boxNatPairEquiv_symm_apply]
  have hv_exp : polygonalVertexExp t m k = mn.1 + mn.2 := by
    rw [polygonalVertexExp_apply, (Fintype.sum_equiv (boxCrossIndex t)
      (fun p : Fin 2 ↦ if m ∈ (algCrossRatios 4 t)[boxCrossIndex t p].vertices then
        k (boxCrossIndex t p) else 0) _ (fun _ ↦ rfl)).symm, Fin.sum_univ_two]
    simp [halg, hk0, hk1]
  have he_exp (u₁ u₂ : Fin 4) : ∑ p, transianicEdgeIndex (algCrossRatios 4 t)[p] s(u₁, u₂) *
      (k p : ℤ) = transianicEdgeIndex (.quad uvw.1 uvw.2.1 uvw.2.2 m) s(u₁, u₂) * (mn.1 : ℤ) +
        transianicEdgeIndex (.quad uvw.2.2 uvw.2.1 uvw.1 m) s(u₁, u₂) * (mn.2 : ℤ) := by
    rw [(Fintype.sum_equiv (boxCrossIndex t) _ _ fun _ ↦ rfl).symm, Fin.sum_univ_two]
    simp only [Fin.getElem_fin, val_boxCrossIndex, halg, Fin.val_zero, Fin.val_one,
      List.getElem_cons_zero, List.getElem_cons_succ, hk0, hk1]; dsimp only [uvw]
  have he_uv : ∑ p, transianicEdgeIndex (algCrossRatios 4 t)[p] s(uvw.1, uvw.2.1) * (k p : ℤ) =
      (mn.1 : ℤ) := by
    rw [he_exp, transianicEdgeIndex_apply,
      show s(uvw.1, uvw.2.1) = s(uvw.2.1, uvw.1) from Sym2.eq_swap,
      transianicEdgeIndex_quad_bc hvw.symm huw.symm hm2.symm hm1.symm]; simp
  have he_vw : ∑ p, transianicEdgeIndex (algCrossRatios 4 t)[p] s(uvw.2.1, uvw.2.2) * (k p : ℤ) =
      (mn.2 : ℤ) := by
    rw [he_exp, transianicEdgeIndex_quad_bc huv huw hm2.symm hm3.symm,
      show s(uvw.2.1, uvw.2.2) = s(uvw.2.2, uvw.2.1) from Sym2.eq_swap,
      transianicEdgeIndex_apply]; simp
  have he_wu : ∑ p, transianicEdgeIndex (algCrossRatios 4 t)[p] s(uvw.2.2, uvw.1) * (k p : ℤ) =
      -(mn.1 + mn.2 : ℕ) := by
    rw [he_exp, transianicEdgeIndex_quad_ca huv hvw hm3.symm hm1.symm,
      show s(uvw.2.2, uvw.1) = s(uvw.1, uvw.2.2) from Sym2.eq_swap,
      transianicEdgeIndex_quad_ca hvw.symm huv.symm hm1.symm hm3.symm]; push_cast; ring
  have hden_eq : intPochhammer (1 + cycIntervalDualSum D a t.i t.j) (polygonalEdgeExp t 0 k) *
        intPochhammer (1 + cycIntervalDualSum D a t.j t.k) (polygonalEdgeExp t 1 k) *
        intPochhammer (1 + cycIntervalDualSum D a t.k t.i) (polygonalEdgeExp t 2 k) =
      intPochhammer (1 + cycIntervalDualSum D a uvw.1 uvw.2.1) (mn.1 : ℤ) *
        intPochhammer (1 + cycIntervalDualSum D a uvw.2.1 uvw.2.2) (mn.2 : ℤ) *
        intPochhammer (1 + cycIntervalDualSum D a uvw.2.2 uvw.1) (-(mn.1 + mn.2 : ℕ) : ℤ) := by
    rw [polygonalEdgeExp_zero, polygonalEdgeExp_one, polygonalEdgeExp_two]
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
    · simp only [uvw, chamberTriple_zero] at he_uv he_vw he_wu ⊢; rw [he_uv, he_vw, he_wu]; ring
    · simp only [uvw, chamberTriple_one] at he_uv he_vw he_wu ⊢; rw [he_uv, he_vw, he_wu]
    · simp only [uvw, chamberTriple_two] at he_uv he_vw he_wu ⊢; rw [he_uv, he_vw, he_wu]; ring
  have hpow_eq : (∏ p, y p ^ k p / (k p).factorial) = (y (boxCrossIndex t 0) ^ mn.1 /
      (mn.1.factorial : ℝ)) * (y (boxCrossIndex t 1) ^ mn.2 / (mn.2.factorial : ℝ)) := by
    rw [(Fintype.prod_equiv (boxCrossIndex t) _ _ fun _ ↦ rfl).symm, Fin.prod_univ_two, hk0, hk1]
  rw [polygonalTerm_apply, polygonalCoeff_apply, hsdiff, Finset.prod_singleton, hv_exp, hden_eq,
    hpow_eq]
private theorem polygonalTerm_four_eq_appellF4Term (D : ℝ) (t : OrderedTriple 4) (m : Fin 4)
    (s : Fin 3) (hch_eq : openChamber t s = {m}) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t).length → ℝ) (mn : ℕ × ℕ) :
    let uvw := chamberTriple t s
    polygonalTerm D t a y ((boxNatPairEquiv t).symm mn) =
      SpecialFunctions.appellF4Term (a m) (-cycIntervalDualSum D a uvw.2.2 uvw.1)
        (1 + cycIntervalDualSum D a uvw.1 uvw.2.1)
        (1 + cycIntervalDualSum D a uvw.2.1 uvw.2.2)
        (y (boxCrossIndex t 0)) (y (boxCrossIndex t 1)) mn := by
  intro uvw; have htsum := polygonalTerm_four_eq_tsum_term D t m s hch_eq a y mn
  dsimp only at htsum
  have hrefl : intPochhammer (1 + cycIntervalDualSum D a uvw.2.2 uvw.1) (-(mn.1 + mn.2 : ℕ) : ℤ) =
      (-1 : ℝ) ^ (mn.1 + mn.2) /
        (ascPochhammer ℝ (mn.1 + mn.2)).eval (-cycIntervalDualSum D a uvw.2.2 uvw.1) := by
    simpa only [sub_neg_eq_add] using
      intPochhammer_one_sub_neg_natCast (-cycIntervalDualSum D a uvw.2.2 uvw.1) (mn.1 + mn.2)
  rw [htsum, hrefl, intPochhammer_natCast, intPochhammer_natCast, SpecialFunctions.appellF4Term_mk]
  set P₂ := (ascPochhammer ℝ (mn.1 + mn.2)).eval (-cycIntervalDualSum D a uvw.2.2 uvw.1)
  set Q₁ := (ascPochhammer ℝ mn.1).eval (1 + cycIntervalDualSum D a uvw.1 uvw.2.1)
  set Q₂ := (ascPochhammer ℝ mn.2).eval (1 + cycIntervalDualSum D a uvw.2.1 uvw.2.2)
  have hsg : ((-1 : ℝ) ^ (mn.1 + mn.2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  by_cases hQ : Q₁ * Q₂ = 0
  · simp [hQ]
  · by_cases hP₂ : P₂ = 0 <;> [simp [hP₂]; field_simp [hsg, hQ, hP₂]]
private theorem polygonalFunction_four_eq_appellF4 (D : ℝ) (t : OrderedTriple 4) (m : Fin 4)
    (s : Fin 3) (hch_eq : openChamber t s = {m}) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t).length → ℝ) :
    let uvw := chamberTriple t s
    polygonalFunction D t a y = SpecialFunctions.appellF4 (a m)
      (-cycIntervalDualSum D a uvw.2.2 uvw.1) (1 + cycIntervalDualSum D a uvw.1 uvw.2.1)
      (1 + cycIntervalDualSum D a uvw.2.1 uvw.2.2)
      (y (boxCrossIndex t 0)) (y (boxCrossIndex t 1)) := by
  intro uvw
  rw [polygonalFunction_apply, SpecialFunctions.appellF4_apply, ← (boxNatPairEquiv t).symm.tsum_eq]
  exact tsum_congr (polygonalTerm_four_eq_appellF4Term D t m s hch_eq a y)
private theorem summable_polygonalTerm_four_of_eq (D : ℝ) (t : OrderedTriple 4) (m : Fin 4)
    (s : Fin 3) (hch_eq : openChamber t s = {m}) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t).length → ℝ)
    (hc1 : ∀ k : ℕ, 1 + cycIntervalDualSum D a (chamberTriple t s).1 (chamberTriple t s).2.1 ≠
      -(k : ℝ))
    (hc2 : ∀ k : ℕ, 1 + cycIntervalDualSum D a (chamberTriple t s).2.1 (chamberTriple t s).2.2 ≠
      -(k : ℝ))
    (hy : Real.sqrt |y (boxCrossIndex t 0)| + Real.sqrt |y (boxCrossIndex t 1)| < 1) :
    Summable (polygonalTerm D t a y) := by
  let uvw := chamberTriple t s
  rw [← (boxNatPairEquiv t).symm.summable_iff]
  exact (SpecialFunctions.summable_appellF4Term (a m) (-cycIntervalDualSum D a uvw.2.2 uvw.1)
    hc1 hc2 hy).congr fun mn ↦ (polygonalTerm_four_eq_appellF4Term D t m s hch_eq a y mn).symm

/-- Explicit double hypergeometric series (`\eqref{H4_123}`) for `t_4_123` over `ℕ × ℕ`. -/
theorem polygonalFunction_box_123_eq_tsum (D : ℝ) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t_4_123).length → ℝ) :
    polygonalFunction D t_4_123 a y = ∑' m : ℕ × ℕ,
      ((-1 : ℝ) ^ (m.1 + m.2) * (ascPochhammer ℝ (m.1 + m.2)).eval (a 3)) /
        (intPochhammer (1 + cycIntervalDualSum D a 0 1) (m.1 : ℤ) *
          intPochhammer (1 + cycIntervalDualSum D a 1 2) (m.2 : ℤ) *
          intPochhammer (1 + cycIntervalDualSum D a 2 0) (-(m.1 + m.2 : ℕ) : ℤ)) *
        ((y (boxCrossIndex t_4_123 0) ^ m.1 / (m.1.factorial : ℝ)) *
          (y (boxCrossIndex t_4_123 1) ^ m.2 / (m.2.factorial : ℝ))) := by
  rw [polygonalFunction_apply, ← (boxNatPairEquiv t_4_123).symm.tsum_eq]
  exact tsum_congr fun mn ↦ by
    simpa only [chamberTriple_one, t_4_123_i, t_4_123_j, t_4_123_k] using
      polygonalTerm_four_eq_tsum_term D t_4_123 3 1 openChamber_box_123_one a y mn
/-- Unconditional Appell $F_4$ reduction (`\eqref{H4_123_F4}`) and Horn summability for `t_4_123`.
-/
theorem polygonalFunction_box_123_eq_appellF4 (D : ℝ) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t_4_123).length → ℝ) :
    polygonalFunction D t_4_123 a y = SpecialFunctions.appellF4 (a 3)
      (-cycIntervalDualSum D a 2 0) (1 + cycIntervalDualSum D a 0 1)
      (1 + cycIntervalDualSum D a 1 2) (y (boxCrossIndex t_4_123 0))
      (y (boxCrossIndex t_4_123 1)) := by
  simpa only [chamberTriple_one, t_4_123_i, t_4_123_j, t_4_123_k] using
    polygonalFunction_four_eq_appellF4 D t_4_123 3 1 openChamber_box_123_one a y
theorem polygonalFunction_box_123_vec_eq_appellF4 (D : ℝ) (a : Fin 4 → ℝ) (y : Fin 2 → ℝ) :
    polygonalFunction D t_4_123 a (y ∘ (boxCrossIndex t_4_123).symm) =
      SpecialFunctions.appellF4 (a 3) (-cycIntervalDualSum D a 2 0)
        (1 + cycIntervalDualSum D a 0 1) (1 + cycIntervalDualSum D a 1 2) (y 0) (y 1) := by
  rw [polygonalFunction_box_123_eq_appellF4]; simp
theorem polygonalFunctionEval_box_123_eq_appellF4 (D : ℕ) (a : Fin 4 → ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t_4_123 a x = SpecialFunctions.appellF4 (a 3)
      (-cycIntervalDualSum (D : ℝ) a 2 0) (1 + cycIntervalDualSum (D : ℝ) a 0 1)
      (1 + cycIntervalDualSum (D : ℝ) a 1 2) (quadCrossRatio x 0 1 2 3)
      (quadCrossRatio x 2 1 0 3) := by
  rw [polygonalFunctionEval_apply, polygonalFunction_box_123_eq_appellF4,
    (cross_box_123_zero x).1, (cross_box_123_one x).1]
theorem summable_polygonalTerm_box_123 (D : ℝ) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t_4_123).length → ℝ)
    (hc1 : ∀ k : ℕ, 1 + cycIntervalDualSum D a 0 1 ≠ -(k : ℝ))
    (hc2 : ∀ k : ℕ, 1 + cycIntervalDualSum D a 1 2 ≠ -(k : ℝ))
    (hy : Real.sqrt |y (boxCrossIndex t_4_123 0)| +
      Real.sqrt |y (boxCrossIndex t_4_123 1)| < 1) : Summable (polygonalTerm D t_4_123 a y) :=
  summable_polygonalTerm_four_of_eq D t_4_123 3 1 openChamber_box_123_one a y
    (by simpa only [chamberTriple_one, t_4_123_i, t_4_123_j] using hc1)
    (by simpa only [chamberTriple_one, t_4_123_j, t_4_123_k] using hc2) hy
theorem summable_polygonalTerm_box_123_eval (D : ℕ) (a : Fin 4 → ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin D))
    (hc1 : ∀ k : ℕ, 1 + cycIntervalDualSum (D : ℝ) a 0 1 ≠ -(k : ℝ))
    (hc2 : ∀ k : ℕ, 1 + cycIntervalDualSum (D : ℝ) a 1 2 ≠ -(k : ℝ))
    (hx : Real.sqrt |quadCrossRatio x 0 1 2 3| + Real.sqrt |quadCrossRatio x 2 1 0 3| < 1) :
    Summable (polygonalTerm (D : ℝ) t_4_123 a (polygonalCrossRatioVec t_4_123 x)) := by
  refine summable_polygonalTerm_box_123 (D : ℝ) a _ hc1 hc2 ?_
  rwa [(cross_box_123_zero x).1, (cross_box_123_one x).1]

private theorem cross_box_nonmaster {D : ℕ} (t : OrderedTriple 4) (r : ℕ) (q₀ q₁ : Fin 2)
    {i₁ i₂ i₃ i₄ u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : Fin 4}
    (halg : algCrossRatios 4 t = [.quad i₁ i₂ i₃ i₄, .quad i₃ i₂ i₁ i₄])
    (hcyc : (0 + r) % 4 = i₁.1 ∧ (1 + r) % 4 = i₂.1 ∧ (2 + r) % 4 = i₃.1 ∧ (3 + r) % 4 = i₄.1)
    (x : Fin 4 → EuclideanSpace ℝ (Fin D))
    (h0_ref : polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 q₀) =
      quadCrossRatio x u₁ u₂ u₃ u₄ ∧ polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 q₀) =
        (sqDist x a₀ b₀ * sqDist x c₀ d₀) / (sqDist x 0 2 * sqDist x 1 3))
    (h1_ref : polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 q₁) =
      quadCrossRatio x v₁ v₂ v₃ v₄ ∧ polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 q₁) =
        (sqDist x a₁ b₁ * sqDist x c₁ d₁) / (sqDist x 0 2 * sqDist x 1 3))
    (hr0 : quadCrossRatio x i₁ i₂ i₃ i₄ =
      (sqDist x a₀ b₀ * sqDist x c₀ d₀) / (sqDist x 0 2 * sqDist x 1 3))
    (hr1 : quadCrossRatio x i₃ i₂ i₁ i₄ =
      (sqDist x a₁ b₁ * sqDist x c₁ d₁) / (sqDist x 0 2 * sqDist x 1 3)) :
    (polygonalCrossRatioVec t x (boxCrossIndex t 0) = quadCrossRatio x i₁ i₂ i₃ i₄ ∧
      polygonalCrossRatioVec t x (boxCrossIndex t 0) =
        polygonalCrossRatioVec t_4_123 (permConfig (cycShift 4 ^ r) x) (boxCrossIndex t_4_123 0) ∧
      polygonalCrossRatioVec t x (boxCrossIndex t 0) =
        polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 q₀) ∧
      polygonalCrossRatioVec t x (boxCrossIndex t 0) =
        (sqDist x a₀ b₀ * sqDist x c₀ d₀) / (sqDist x 0 2 * sqDist x 1 3)) ∧
    (polygonalCrossRatioVec t x (boxCrossIndex t 1) = quadCrossRatio x i₃ i₂ i₁ i₄ ∧
      polygonalCrossRatioVec t x (boxCrossIndex t 1) =
        polygonalCrossRatioVec t_4_123 (permConfig (cycShift 4 ^ r) x) (boxCrossIndex t_4_123 1) ∧
      polygonalCrossRatioVec t x (boxCrossIndex t 1) =
        polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 q₁) ∧
      polygonalCrossRatioVec t x (boxCrossIndex t 1) =
        (sqDist x a₁ b₁ * sqDist x c₁ d₁) / (sqDist x 0 2 * sqDist x 1 3)) := by
  have ha0 : polygonalCrossRatioVec t x (boxCrossIndex t 0) = quadCrossRatio x i₁ i₂ i₃ i₄ := by
    simp [halg]
  have ha1 : polygonalCrossRatioVec t x (boxCrossIndex t 1) = quadCrossRatio x i₃ i₂ i₁ i₄ := by
    simp [halg]
  have hs0 : polygonalCrossRatioVec t x (boxCrossIndex t 0) =
      polygonalCrossRatioVec t_4_123 (permConfig (cycShift 4 ^ r) x) (boxCrossIndex t_4_123 0) := by
    simp only [polygonalCrossRatioVec_apply, Fin.getElem_fin, val_boxCrossIndex, halg,
      algCrossRatios_box_123, Fin.val_zero, List.getElem_cons_zero, CrossRatioDiagram.eval_quad]
    exact (quadCrossRatio_cycShift r 0 1 2 3 i₁ i₂ i₃ i₄ (cycShift_pow_val_eq r 0 i₁ hcyc.1)
      (cycShift_pow_val_eq r 1 i₂ hcyc.2.1) (cycShift_pow_val_eq r 2 i₃ hcyc.2.2.1)
      (cycShift_pow_val_eq r 3 i₄ hcyc.2.2.2) x).symm
  have hs1 : polygonalCrossRatioVec t x (boxCrossIndex t 1) =
      polygonalCrossRatioVec t_4_123 (permConfig (cycShift 4 ^ r) x) (boxCrossIndex t_4_123 1) := by
    simp only [polygonalCrossRatioVec_apply, Fin.getElem_fin, val_boxCrossIndex, halg,
      algCrossRatios_box_123, Fin.val_one, List.getElem_cons_succ, List.getElem_cons_zero,
      CrossRatioDiagram.eval_quad]
    exact (quadCrossRatio_cycShift r 2 1 0 3 i₃ i₂ i₁ i₄ (cycShift_pow_val_eq r 2 i₃ hcyc.2.2.1)
      (cycShift_pow_val_eq r 1 i₂ hcyc.2.1) (cycShift_pow_val_eq r 0 i₁ hcyc.1)
      (cycShift_pow_val_eq r 3 i₄ hcyc.2.2.2) x).symm
  exact ⟨⟨ha0, hs0, ha0.trans (hr0.trans h0_ref.2.symm), ha0.trans hr0⟩,
    ⟨ha1, hs1, ha1.trans (hr1.trans h1_ref.2.symm), ha1.trans hr1⟩⟩

/-- Non-master box triple `t_4_234`: open chamber, leg-factor, cross-ratios, Appell $F_4$, and
Horn summability (`\eqref{cross_4_cycled}`, `Arxiv_1.tex:1176`). -/
theorem openChamber_box_234_one : openChamber t_4_234 1 = {0} := by
  ext x; rw [mem_openChamber_one_iff, t_4_234_k, t_4_234_i]; fin_cases x <;> simp
theorem legFactor_box_234 (D : ℕ) (a : Fin 4 → ℝ) (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    legFactor t_4_234 a x = (sqDist x 1 2) ^ (cycIntervalDualSum (D : ℝ) a 1 2) *
      (sqDist x 2 3) ^ (cycIntervalDualSum (D : ℝ) a 2 3) *
      (sqDist x 3 1) ^ (cycIntervalDualSum (D : ℝ) a 3 1) * (sqDist x 2 0) ^ (-a 0) := by
  rw [legFactor_four_of_eq t_4_234 a x 0 1 openChamber_box_234_one,
    vertexOfChamber_one, t_4_234_i, t_4_234_j, t_4_234_k]
theorem algCrossRatios_box_234 : algCrossRatios 4 t_4_234 = [.quad 1 2 3 0, .quad 3 2 1 0] := by
  rw [algCrossRatios_four_of_eq t_4_234 0 1 openChamber_box_234_one,
    chamberTriple_one, t_4_234_i, t_4_234_j, t_4_234_k]
theorem cross_box_234 {D : ℕ} (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    (polygonalCrossRatioVec t_4_234 x (boxCrossIndex t_4_234 0) = quadCrossRatio x 1 2 3 0 ∧
      polygonalCrossRatioVec t_4_234 x (boxCrossIndex t_4_234 0) =
        polygonalCrossRatioVec t_4_123 (permConfig (cycShift 4 ^ 1) x) (boxCrossIndex t_4_123 0) ∧
      polygonalCrossRatioVec t_4_234 x (boxCrossIndex t_4_234 0) =
        polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 1) ∧
      polygonalCrossRatioVec t_4_234 x (boxCrossIndex t_4_234 0) =
        (sqDist x 0 3 * sqDist x 1 2) / (sqDist x 0 2 * sqDist x 1 3)) ∧
    (polygonalCrossRatioVec t_4_234 x (boxCrossIndex t_4_234 1) = quadCrossRatio x 3 2 1 0 ∧
      polygonalCrossRatioVec t_4_234 x (boxCrossIndex t_4_234 1) =
        polygonalCrossRatioVec t_4_123 (permConfig (cycShift 4 ^ 1) x) (boxCrossIndex t_4_123 1) ∧
      polygonalCrossRatioVec t_4_234 x (boxCrossIndex t_4_234 1) =
        polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 0) ∧
      polygonalCrossRatioVec t_4_234 x (boxCrossIndex t_4_234 1) =
        (sqDist x 0 1 * sqDist x 2 3) / (sqDist x 0 2 * sqDist x 1 3)) :=
  cross_box_nonmaster t_4_234 1 1 0 algCrossRatios_box_234 (by decide) x
    (cross_box_123_one x) (cross_box_123_zero x)
    (by simp only [quadCrossRatio_apply, sqDist_comm x 3 0, sqDist_comm x 2 0]; ring)
    (by simp only [quadCrossRatio_apply, sqDist_comm x 3 2, sqDist_comm x 1 0, sqDist_comm x 3 1,
      sqDist_comm x 2 0]; ring)
theorem polygonalFunction_box_234_eq_appellF4 (D : ℝ) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t_4_234).length → ℝ) :
    polygonalFunction D t_4_234 a y = SpecialFunctions.appellF4 (a 0)
      (-cycIntervalDualSum D a 3 1) (1 + cycIntervalDualSum D a 1 2)
      (1 + cycIntervalDualSum D a 2 3) (y (boxCrossIndex t_4_234 0))
      (y (boxCrossIndex t_4_234 1)) := by
  simpa only [chamberTriple_one, t_4_234_i, t_4_234_j, t_4_234_k] using
    polygonalFunction_four_eq_appellF4 D t_4_234 0 1 openChamber_box_234_one a y
theorem polygonalFunctionEval_box_234_eq_appellF4 (D : ℕ) (a : Fin 4 → ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t_4_234 a x = SpecialFunctions.appellF4 (a 0)
      (-cycIntervalDualSum (D : ℝ) a 3 1) (1 + cycIntervalDualSum (D : ℝ) a 1 2)
      (1 + cycIntervalDualSum (D : ℝ) a 2 3) (quadCrossRatio x 2 1 0 3)
      (quadCrossRatio x 0 1 2 3) := by
  rw [polygonalFunctionEval_apply, polygonalFunction_box_234_eq_appellF4,
    (cross_box_234 x).1.2.2.1, (cross_box_234 x).2.2.2.1,
    (cross_box_123_one x).1, (cross_box_123_zero x).1]
theorem summable_polygonalTerm_box_234 (D : ℝ) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t_4_234).length → ℝ)
    (hc1 : ∀ k : ℕ, 1 + cycIntervalDualSum D a 1 2 ≠ -(k : ℝ))
    (hc2 : ∀ k : ℕ, 1 + cycIntervalDualSum D a 2 3 ≠ -(k : ℝ))
    (hy : Real.sqrt |y (boxCrossIndex t_4_234 0)| +
      Real.sqrt |y (boxCrossIndex t_4_234 1)| < 1) : Summable (polygonalTerm D t_4_234 a y) :=
  summable_polygonalTerm_four_of_eq D t_4_234 0 1 openChamber_box_234_one a y
    (by simpa only [chamberTriple_one, t_4_234_i, t_4_234_j] using hc1)
    (by simpa only [chamberTriple_one, t_4_234_j, t_4_234_k] using hc2) hy

/-- Non-master box triple `t_4_134`: open chamber, leg-factor, cross-ratios, Appell $F_4$, and
Horn summability (`\eqref{cross_4_cycled}`, `Arxiv_1.tex:1186`). -/
theorem openChamber_box_134_two : openChamber t_4_134 2 = {1} := by
  ext x; rw [mem_openChamber_two_iff, t_4_134_i, t_4_134_j]; fin_cases x <;> simp
theorem legFactor_box_134 (D : ℕ) (a : Fin 4 → ℝ) (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    legFactor t_4_134 a x = (sqDist x 0 2) ^ (cycIntervalDualSum (D : ℝ) a 0 2) *
      (sqDist x 2 3) ^ (cycIntervalDualSum (D : ℝ) a 2 3) *
      (sqDist x 3 0) ^ (cycIntervalDualSum (D : ℝ) a 3 0) * (sqDist x 3 1) ^ (-a 1) := by
  rw [legFactor_four_of_eq t_4_134 a x 1 2 openChamber_box_134_two,
    vertexOfChamber_two, t_4_134_i, t_4_134_j, t_4_134_k]
theorem algCrossRatios_box_134 : algCrossRatios 4 t_4_134 = [.quad 2 3 0 1, .quad 0 3 2 1] := by
  rw [algCrossRatios_four_of_eq t_4_134 1 2 openChamber_box_134_two,
    chamberTriple_two, t_4_134_i, t_4_134_j, t_4_134_k]
theorem cross_box_134 {D : ℕ} (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    (polygonalCrossRatioVec t_4_134 x (boxCrossIndex t_4_134 0) = quadCrossRatio x 2 3 0 1 ∧
      polygonalCrossRatioVec t_4_134 x (boxCrossIndex t_4_134 0) =
        polygonalCrossRatioVec t_4_123 (permConfig (cycShift 4 ^ 2) x) (boxCrossIndex t_4_123 0) ∧
      polygonalCrossRatioVec t_4_134 x (boxCrossIndex t_4_134 0) =
        polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 0) ∧
      polygonalCrossRatioVec t_4_134 x (boxCrossIndex t_4_134 0) =
        (sqDist x 0 1 * sqDist x 2 3) / (sqDist x 0 2 * sqDist x 1 3)) ∧
    (polygonalCrossRatioVec t_4_134 x (boxCrossIndex t_4_134 1) = quadCrossRatio x 0 3 2 1 ∧
      polygonalCrossRatioVec t_4_134 x (boxCrossIndex t_4_134 1) =
        polygonalCrossRatioVec t_4_123 (permConfig (cycShift 4 ^ 2) x) (boxCrossIndex t_4_123 1) ∧
      polygonalCrossRatioVec t_4_134 x (boxCrossIndex t_4_134 1) =
        polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 1) ∧
      polygonalCrossRatioVec t_4_134 x (boxCrossIndex t_4_134 1) =
        (sqDist x 0 3 * sqDist x 1 2) / (sqDist x 0 2 * sqDist x 1 3)) :=
  cross_box_nonmaster t_4_134 2 0 1 algCrossRatios_box_134 (by decide) x
    (cross_box_123_zero x) (cross_box_123_one x)
    (by simp only [quadCrossRatio_apply, sqDist_comm x 2 0, sqDist_comm x 3 1]; ring)
    (by simp only [quadCrossRatio_apply, sqDist_comm x 2 1, sqDist_comm x 3 1])
theorem polygonalFunction_box_134_eq_appellF4 (D : ℝ) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t_4_134).length → ℝ) :
    polygonalFunction D t_4_134 a y = SpecialFunctions.appellF4 (a 1)
      (-cycIntervalDualSum D a 0 2) (1 + cycIntervalDualSum D a 2 3)
      (1 + cycIntervalDualSum D a 3 0) (y (boxCrossIndex t_4_134 0))
      (y (boxCrossIndex t_4_134 1)) := by
  simpa only [chamberTriple_two, t_4_134_i, t_4_134_j, t_4_134_k] using
    polygonalFunction_four_eq_appellF4 D t_4_134 1 2 openChamber_box_134_two a y
theorem polygonalFunctionEval_box_134_eq_appellF4 (D : ℕ) (a : Fin 4 → ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t_4_134 a x = SpecialFunctions.appellF4 (a 1)
      (-cycIntervalDualSum (D : ℝ) a 0 2) (1 + cycIntervalDualSum (D : ℝ) a 2 3)
      (1 + cycIntervalDualSum (D : ℝ) a 3 0) (quadCrossRatio x 0 1 2 3)
      (quadCrossRatio x 2 1 0 3) := by
  rw [polygonalFunctionEval_apply, polygonalFunction_box_134_eq_appellF4,
    (cross_box_134 x).1.2.2.1, (cross_box_134 x).2.2.2.1,
    (cross_box_123_zero x).1, (cross_box_123_one x).1]
theorem summable_polygonalTerm_box_134 (D : ℝ) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t_4_134).length → ℝ)
    (hc1 : ∀ k : ℕ, 1 + cycIntervalDualSum D a 2 3 ≠ -(k : ℝ))
    (hc2 : ∀ k : ℕ, 1 + cycIntervalDualSum D a 3 0 ≠ -(k : ℝ))
    (hy : Real.sqrt |y (boxCrossIndex t_4_134 0)| +
      Real.sqrt |y (boxCrossIndex t_4_134 1)| < 1) : Summable (polygonalTerm D t_4_134 a y) :=
  summable_polygonalTerm_four_of_eq D t_4_134 1 2 openChamber_box_134_two a y
    (by simpa only [chamberTriple_two, t_4_134_j, t_4_134_k] using hc1)
    (by simpa only [chamberTriple_two, t_4_134_k, t_4_134_i] using hc2) hy

/-- Non-master box triple `t_4_124`: open chamber, leg-factor, cross-ratios, Appell $F_4$, and
Horn summability (`\eqref{cross_4_cycled}`, `Arxiv_1.tex:1196`). -/
theorem openChamber_box_124_zero : openChamber t_4_124 0 = {2} := by
  ext x; rw [mem_openChamber_zero_iff, t_4_124_j, t_4_124_k]; fin_cases x <;> simp
theorem legFactor_box_124 (D : ℕ) (a : Fin 4 → ℝ) (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    legFactor t_4_124 a x = (sqDist x 0 1) ^ (cycIntervalDualSum (D : ℝ) a 0 1) *
      (sqDist x 1 3) ^ (cycIntervalDualSum (D : ℝ) a 1 3) *
      (sqDist x 3 0) ^ (cycIntervalDualSum (D : ℝ) a 3 0) * (sqDist x 0 2) ^ (-a 2) := by
  rw [legFactor_four_of_eq t_4_124 a x 2 0 openChamber_box_124_zero,
    vertexOfChamber_zero, t_4_124_i, t_4_124_j, t_4_124_k]
theorem algCrossRatios_box_124 : algCrossRatios 4 t_4_124 = [.quad 3 0 1 2, .quad 1 0 3 2] := by
  rw [algCrossRatios_four_of_eq t_4_124 2 0 openChamber_box_124_zero,
    chamberTriple_zero, t_4_124_i, t_4_124_j, t_4_124_k]
theorem cross_box_124 {D : ℕ} (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    (polygonalCrossRatioVec t_4_124 x (boxCrossIndex t_4_124 0) = quadCrossRatio x 3 0 1 2 ∧
      polygonalCrossRatioVec t_4_124 x (boxCrossIndex t_4_124 0) =
        polygonalCrossRatioVec t_4_123 (permConfig (cycShift 4 ^ 3) x) (boxCrossIndex t_4_123 0) ∧
      polygonalCrossRatioVec t_4_124 x (boxCrossIndex t_4_124 0) =
        polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 1) ∧
      polygonalCrossRatioVec t_4_124 x (boxCrossIndex t_4_124 0) =
        (sqDist x 0 3 * sqDist x 1 2) / (sqDist x 0 2 * sqDist x 1 3)) ∧
    (polygonalCrossRatioVec t_4_124 x (boxCrossIndex t_4_124 1) = quadCrossRatio x 1 0 3 2 ∧
      polygonalCrossRatioVec t_4_124 x (boxCrossIndex t_4_124 1) =
        polygonalCrossRatioVec t_4_123 (permConfig (cycShift 4 ^ 3) x) (boxCrossIndex t_4_123 1) ∧
      polygonalCrossRatioVec t_4_124 x (boxCrossIndex t_4_124 1) =
        polygonalCrossRatioVec t_4_123 x (boxCrossIndex t_4_123 0) ∧
      polygonalCrossRatioVec t_4_124 x (boxCrossIndex t_4_124 1) =
        (sqDist x 0 1 * sqDist x 2 3) / (sqDist x 0 2 * sqDist x 1 3)) :=
  cross_box_nonmaster t_4_124 3 1 0 algCrossRatios_box_124 (by decide) x
    (cross_box_123_one x) (cross_box_123_zero x)
    (by simp only [quadCrossRatio_apply, sqDist_comm x 3 0, sqDist_comm x 3 1]; ring)
    (by simp only [quadCrossRatio_apply, sqDist_comm x 1 0, sqDist_comm x 3 2, sqDist_comm x 1 3]
        ring)
theorem polygonalFunction_box_124_eq_appellF4 (D : ℝ) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t_4_124).length → ℝ) :
    polygonalFunction D t_4_124 a y = SpecialFunctions.appellF4 (a 2)
      (-cycIntervalDualSum D a 1 3) (1 + cycIntervalDualSum D a 3 0)
      (1 + cycIntervalDualSum D a 0 1) (y (boxCrossIndex t_4_124 0))
      (y (boxCrossIndex t_4_124 1)) := by
  simpa only [chamberTriple_zero, t_4_124_i, t_4_124_j, t_4_124_k] using
    polygonalFunction_four_eq_appellF4 D t_4_124 2 0 openChamber_box_124_zero a y
theorem polygonalFunctionEval_box_124_eq_appellF4 (D : ℕ) (a : Fin 4 → ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t_4_124 a x = SpecialFunctions.appellF4 (a 2)
      (-cycIntervalDualSum (D : ℝ) a 1 3) (1 + cycIntervalDualSum (D : ℝ) a 3 0)
      (1 + cycIntervalDualSum (D : ℝ) a 0 1) (quadCrossRatio x 2 1 0 3)
      (quadCrossRatio x 0 1 2 3) := by
  rw [polygonalFunctionEval_apply, polygonalFunction_box_124_eq_appellF4,
    (cross_box_124 x).1.2.2.1, (cross_box_124 x).2.2.2.1,
    (cross_box_123_one x).1, (cross_box_123_zero x).1]
theorem summable_polygonalTerm_box_124 (D : ℝ) (a : Fin 4 → ℝ)
    (y : Fin (algCrossRatios 4 t_4_124).length → ℝ)
    (hc1 : ∀ k : ℕ, 1 + cycIntervalDualSum D a 3 0 ≠ -(k : ℝ))
    (hc2 : ∀ k : ℕ, 1 + cycIntervalDualSum D a 0 1 ≠ -(k : ℝ))
    (hy : Real.sqrt |y (boxCrossIndex t_4_124 0)| +
      Real.sqrt |y (boxCrossIndex t_4_124 1)| < 1) : Summable (polygonalTerm D t_4_124 a y) :=
  summable_polygonalTerm_four_of_eq D t_4_124 2 0 openChamber_box_124_zero a y
    (by simpa only [chamberTriple_zero, t_4_124_k, t_4_124_i] using hc1)
    (by simpa only [chamberTriple_zero, t_4_124_i, t_4_124_j] using hc2) hy

/-- Cyclic basis relations (`\eqref{basis_4_1}`) and reconstruction (`\eqref{box_reconstruction}`).
-/
theorem basisFunction_box_234 (D : ℕ) (a : Fin 4 → ℝ) (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_4_234 a x =
      basisFunction D t_4_123 (permConfig (cycShift 4 ^ 1) a) (permConfig (cycShift 4 ^ 1) x) := by
  rw [← cycAction_one_t_4_123, basisFunction_cycAction]
theorem basisFunction_box_134 (D : ℕ) (a : Fin 4 → ℝ) (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_4_134 a x =
      basisFunction D t_4_123 (permConfig (cycShift 4 ^ 2) a) (permConfig (cycShift 4 ^ 2) x) := by
  rw [← cycAction_two_t_4_123, basisFunction_cycAction]
theorem basisFunction_box_124 (D : ℕ) (a : Fin 4 → ℝ) (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_4_124 a x =
      basisFunction D t_4_123 (permConfig (cycShift 4 ^ 3) a) (permConfig (cycShift 4 ^ 3) x) := by
  rw [← cycAction_three_t_4_123, basisFunction_cycAction]
theorem nonRepeatingReconstructionSum_four_eq_sum_range (D : ℕ) (a : Fin 4 → ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D 4 a x =
      ∑ l ∈ Finset.range 4, basisFunction D (cycAction l t_4_123) a x := by
  rw [nonRepeatingReconstructionSum_eq_sum_range_of_not_three_dvd D (by decide),
    Finset.sum_comm, masterTripleSet_four, Finset.sum_singleton]
theorem nonRepeatingReconstructionSum_four_eq (D : ℕ) (a : Fin 4 → ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D 4 a x =
      basisFunction D t_4_123 a x + basisFunction D t_4_234 a x +
        basisFunction D t_4_134 a x + basisFunction D t_4_124 a x := by
  rw [nonRepeatingReconstructionSum_four_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, cycAction_zero,
    cycAction_one_t_4_123, cycAction_two_t_4_123, cycAction_three_t_4_123]

end Box

/-! ### 2. Pentagon Conformal Integral (§4.2) -/

section Pentagon

/-- Master triple $\langle 123 \rangle \in T_5$ (`0 < 1 < 2` in 0-based `Fin 5`); together with
`t_5_124`, generates all ten triples in $R_5$ (`Arxiv_1.tex:1203`). -/
def t_5_123 : OrderedTriple 5 := ⟨0, 1, 2, by decide, by decide⟩
theorem t_5_123_def : t_5_123 = ⟨0, 1, 2, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_5_123_i : t_5_123.i = 0 := by with_unfolding_all rfl
theorem t_5_123_j : t_5_123.j = 1 := by with_unfolding_all rfl
theorem t_5_123_k : t_5_123.k = 2 := by with_unfolding_all rfl
/-- Ordered triple $\langle 234 \rangle \in R_5$ (`1 < 2 < 3` in 0-based `Fin 5`). -/
def t_5_234 : OrderedTriple 5 := ⟨1, 2, 3, by decide, by decide⟩
theorem t_5_234_def : t_5_234 = ⟨1, 2, 3, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_5_234_i : t_5_234.i = 1 := by with_unfolding_all rfl
theorem t_5_234_j : t_5_234.j = 2 := by with_unfolding_all rfl
theorem t_5_234_k : t_5_234.k = 3 := by with_unfolding_all rfl
/-- Ordered triple $\langle 345 \rangle \in R_5$ (`2 < 3 < 4` in 0-based `Fin 5`). -/
def t_5_345 : OrderedTriple 5 := ⟨2, 3, 4, by decide, by decide⟩
theorem t_5_345_def : t_5_345 = ⟨2, 3, 4, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_5_345_i : t_5_345.i = 2 := by with_unfolding_all rfl
theorem t_5_345_j : t_5_345.j = 3 := by with_unfolding_all rfl
theorem t_5_345_k : t_5_345.k = 4 := by with_unfolding_all rfl
/-- Ordered triple $\langle 145 \rangle \in R_5$ (`0 < 3 < 4` in 0-based `Fin 5`). -/
def t_5_145 : OrderedTriple 5 := ⟨0, 3, 4, by decide, by decide⟩
theorem t_5_145_def : t_5_145 = ⟨0, 3, 4, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_5_145_i : t_5_145.i = 0 := by with_unfolding_all rfl
theorem t_5_145_j : t_5_145.j = 3 := by with_unfolding_all rfl
theorem t_5_145_k : t_5_145.k = 4 := by with_unfolding_all rfl
/-- Ordered triple $\langle 125 \rangle \in R_5$ (`0 < 1 < 4` in 0-based `Fin 5`). -/
def t_5_125 : OrderedTriple 5 := ⟨0, 1, 4, by decide, by decide⟩
theorem t_5_125_def : t_5_125 = ⟨0, 1, 4, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_5_125_i : t_5_125.i = 0 := by with_unfolding_all rfl
theorem t_5_125_j : t_5_125.j = 1 := by with_unfolding_all rfl
theorem t_5_125_k : t_5_125.k = 4 := by with_unfolding_all rfl
/-- Master triple $\langle 124 \rangle \in T_5$ (`0 < 1 < 3` in 0-based `Fin 5`). -/
def t_5_124 : OrderedTriple 5 := ⟨0, 1, 3, by decide, by decide⟩
theorem t_5_124_def : t_5_124 = ⟨0, 1, 3, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_5_124_i : t_5_124.i = 0 := by with_unfolding_all rfl
theorem t_5_124_j : t_5_124.j = 1 := by with_unfolding_all rfl
theorem t_5_124_k : t_5_124.k = 3 := by with_unfolding_all rfl
/-- Ordered triple $\langle 235 \rangle \in R_5$ (`1 < 2 < 4` in 0-based `Fin 5`). -/
def t_5_235 : OrderedTriple 5 := ⟨1, 2, 4, by decide, by decide⟩
theorem t_5_235_def : t_5_235 = ⟨1, 2, 4, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_5_235_i : t_5_235.i = 1 := by with_unfolding_all rfl
theorem t_5_235_j : t_5_235.j = 2 := by with_unfolding_all rfl
theorem t_5_235_k : t_5_235.k = 4 := by with_unfolding_all rfl
/-- Ordered triple $\langle 134 \rangle \in R_5$ (`0 < 2 < 3` in 0-based `Fin 5`). -/
def t_5_134 : OrderedTriple 5 := ⟨0, 2, 3, by decide, by decide⟩
theorem t_5_134_def : t_5_134 = ⟨0, 2, 3, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_5_134_i : t_5_134.i = 0 := by with_unfolding_all rfl
theorem t_5_134_j : t_5_134.j = 2 := by with_unfolding_all rfl
theorem t_5_134_k : t_5_134.k = 3 := by with_unfolding_all rfl
/-- Ordered triple $\langle 245 \rangle \in R_5$ (`1 < 3 < 4` in 0-based `Fin 5`). -/
def t_5_245 : OrderedTriple 5 := ⟨1, 3, 4, by decide, by decide⟩
theorem t_5_245_def : t_5_245 = ⟨1, 3, 4, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_5_245_i : t_5_245.i = 1 := by with_unfolding_all rfl
theorem t_5_245_j : t_5_245.j = 3 := by with_unfolding_all rfl
theorem t_5_245_k : t_5_245.k = 4 := by with_unfolding_all rfl
/-- Ordered triple $\langle 135 \rangle \in R_5$ (`0 < 2 < 4` in 0-based `Fin 5`). -/
def t_5_135 : OrderedTriple 5 := ⟨0, 2, 4, by decide, by decide⟩
theorem t_5_135_def : t_5_135 = ⟨0, 2, 4, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_5_135_i : t_5_135.i = 0 := by with_unfolding_all rfl
theorem t_5_135_j : t_5_135.j = 2 := by with_unfolding_all rfl
theorem t_5_135_k : t_5_135.k = 4 := by with_unfolding_all rfl

theorem cycAction_one_t_5_123 : cycAction 1 t_5_123 = t_5_234 :=
  cycAction_of_matchB (by with_unfolding_all decide)
theorem cycAction_two_t_5_123 : cycAction 2 t_5_123 = t_5_345 :=
  cycAction_of_matchB (by with_unfolding_all decide)
theorem cycAction_three_t_5_123 : cycAction 3 t_5_123 = t_5_145 :=
  cycAction_of_matchB (by with_unfolding_all decide)
theorem cycAction_four_t_5_123 : cycAction 4 t_5_123 = t_5_125 :=
  cycAction_of_matchB (by with_unfolding_all decide)
theorem cycAction_one_t_5_124 : cycAction 1 t_5_124 = t_5_235 :=
  cycAction_of_matchB (by with_unfolding_all decide)
theorem cycAction_two_t_5_124 : cycAction 2 t_5_124 = t_5_134 :=
  cycAction_of_matchB (by with_unfolding_all decide)
theorem cycAction_three_t_5_124 : cycAction 3 t_5_124 = t_5_245 :=
  cycAction_of_matchB (by with_unfolding_all decide)
theorem cycAction_four_t_5_124 : cycAction 4 t_5_124 = t_5_135 :=
  cycAction_of_matchB (by with_unfolding_all decide)

theorem orderedTripleSet_five : orderedTripleSet 5 =
    {t_5_123, t_5_234, t_5_345, t_5_145, t_5_125,
      t_5_124, t_5_235, t_5_134, t_5_245, t_5_135} := by
  ext t; simp only [mem_orderedTripleSet, Finset.mem_insert, Finset.mem_singleton, true_iff,
    OrderedTriple.ext_iff, t_5_123_i, t_5_123_j, t_5_123_k, t_5_234_i, t_5_234_j, t_5_234_k,
    t_5_345_i, t_5_345_j, t_5_345_k, t_5_145_i, t_5_145_j, t_5_145_k, t_5_125_i, t_5_125_j,
    t_5_125_k, t_5_124_i, t_5_124_j, t_5_124_k, t_5_235_i, t_5_235_j, t_5_235_k, t_5_134_i,
    t_5_134_j, t_5_134_k, t_5_245_i, t_5_245_j, t_5_245_k, t_5_135_i, t_5_135_j, t_5_135_k]
  rcases t with ⟨i, j, k, hij, hjk⟩
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) |
      (fin_cases k <;> first | exact absurd hjk (by decide) | (dsimp; decide))
theorem card_orderedTripleSet_five : (orderedTripleSet 5).card = 10 := by rw [card_orderedTripleSet]

theorem masterTripleSet_five : masterTripleSet 5 = {t_5_123, t_5_124} := by
  have hm123 : IsMasterTriple t_5_123 := isMasterTriple_of_lt (by decide) t_5_123 fun m hm ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [cycAction_zero]; exact Or.inr ⟨rfl, le_rfl⟩
    · simp only [cycAction_one_t_5_123, OrderedTriple.sumVal_def]; with_unfolding_all decide
    · simp only [cycAction_two_t_5_123, OrderedTriple.sumVal_def]; with_unfolding_all decide
    · simp only [cycAction_three_t_5_123, OrderedTriple.sumVal_def]; with_unfolding_all decide
    · simp only [cycAction_four_t_5_123, OrderedTriple.sumVal_def]; with_unfolding_all decide
  have hm124 : IsMasterTriple t_5_124 := isMasterTriple_of_lt (by decide) t_5_124 fun m hm ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [cycAction_zero]; exact Or.inr ⟨rfl, le_rfl⟩
    · simp only [cycAction_one_t_5_124, OrderedTriple.sumVal_def]; with_unfolding_all decide
    · simp only [cycAction_two_t_5_124, OrderedTriple.sumVal_def]; with_unfolding_all decide
    · simp only [cycAction_three_t_5_124, OrderedTriple.sumVal_def]; with_unfolding_all decide
    · simp only [cycAction_four_t_5_124, OrderedTriple.sumVal_def]; with_unfolding_all decide
  have hnot {r} {t s : OrderedTriple 5} (hm : cycTripleMatchB r t s = true)
      (h1 : 3 < t.i.1 + t.j.1 + t.k.1) (h2 : 4 < t.i.1 + t.j.1 + t.k.1)
      (hs : s.i.1 + s.j.1 + s.k.1 < t.i.1 + t.j.1 + t.k.1) :
      (IsMasterTriple t ↔ t = t_5_123 ∨ t = t_5_124) :=
    iff_of_false (not_isMasterTriple_of_matchB hm hs) <| fun h ↦ h.elim
      (fun e ↦ by rw [e, t_5_123_i, t_5_123_j, t_5_123_k] at h1; omega)
      (fun e ↦ by rw [e, t_5_124_i, t_5_124_j, t_5_124_k] at h2; omega)
  ext t; rw [mem_masterTripleSet, Finset.mem_insert, Finset.mem_singleton]
  have ht := mem_orderedTripleSet t; rw [orderedTripleSet_five] at ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true hm123 (Or.inl rfl)
  · exact hnot (r := 4) (s := t_5_123) (by with_unfolding_all decide)
      (by with_unfolding_all decide) (by with_unfolding_all decide) (by with_unfolding_all decide)
  · exact hnot (r := 3) (s := t_5_123) (by with_unfolding_all decide)
      (by with_unfolding_all decide) (by with_unfolding_all decide) (by with_unfolding_all decide)
  · exact hnot (r := 2) (s := t_5_123) (by with_unfolding_all decide)
      (by with_unfolding_all decide) (by with_unfolding_all decide) (by with_unfolding_all decide)
  · exact hnot (r := 1) (s := t_5_123) (by with_unfolding_all decide)
      (by with_unfolding_all decide) (by with_unfolding_all decide) (by with_unfolding_all decide)
  · exact iff_of_true hm124 (Or.inr rfl)
  · exact hnot (r := 4) (s := t_5_124) (by with_unfolding_all decide)
      (by with_unfolding_all decide) (by with_unfolding_all decide) (by with_unfolding_all decide)
  · exact hnot (r := 3) (s := t_5_124) (by with_unfolding_all decide)
      (by with_unfolding_all decide) (by with_unfolding_all decide) (by with_unfolding_all decide)
  · exact hnot (r := 2) (s := t_5_124) (by with_unfolding_all decide)
      (by with_unfolding_all decide) (by with_unfolding_all decide) (by with_unfolding_all decide)
  · exact hnot (r := 1) (s := t_5_124) (by with_unfolding_all decide)
      (by with_unfolding_all decide) (by with_unfolding_all decide) (by with_unfolding_all decide)
theorem card_masterTripleSet_five : (masterTripleSet 5).card = 2 := by
  rw [masterTripleSet_five, Finset.card_pair]
  intro h; have hk := congrArg OrderedTriple.k h; rw [t_5_123_k, t_5_124_k] at hk; revert hk; decide

/-- Canonical 5-element cross-ratio index equivalence and pentagon diagram permutations. -/
def pentagonCrossIndex (t : OrderedTriple 5) : Fin 5 ≃ Fin (algCrossRatios 5 t).length :=
  finCongr (by simpa using (length_algCrossRatios 5 t).symm)
theorem pentagonCrossIndex_def (t : OrderedTriple 5) :
    pentagonCrossIndex t = finCongr (by simpa using (length_algCrossRatios 5 t).symm) := by
  with_unfolding_all rfl
@[simp] theorem val_pentagonCrossIndex (t : OrderedTriple 5) (p : Fin 5) :
    (pentagonCrossIndex t p : ℕ) = p.1 := by rw [pentagonCrossIndex_def]; rfl
@[simp] theorem val_pentagonCrossIndex_symm (t : OrderedTriple 5)
    (q : Fin (algCrossRatios 5 t).length) : ((pentagonCrossIndex t).symm q : ℕ) = q.1 := by
  rw [pentagonCrossIndex_def]; rfl
/-- Transposition swapping paper cross-ratio indices $2$ and $3$ (`3` and `4` in 1-based indexing)
for the pentagon master triple $\langle 124 \rangle$. -/
def pentagonPerm124 : Equiv.Perm (Fin 5) := Equiv.swap 2 3
theorem pentagonPerm124_def : pentagonPerm124 = Equiv.swap 2 3 := by with_unfolding_all rfl
@[simp] theorem pentagonPerm124_apply (p : Fin 5) :
    pentagonPerm124 p = if p = 2 then 3 else if p = 3 then 2 else p := by
  rw [pentagonPerm124_def]; fin_cases p <;> decide

private def pentagonNatEquiv (t : OrderedTriple 5) (π : Equiv.Perm (Fin 5)) :
    (Fin (algCrossRatios 5 t).length → ℕ) ≃ (Fin 5 → ℕ) where
  toFun k p := k (pentagonCrossIndex t (π p))
  invFun m q := m (π.symm ((pentagonCrossIndex t).symm q))
  left_inv k := funext fun q ↦ congrArg k (Fin.ext (by simp))
  right_inv m := funext fun p ↦ congrArg m (by
    rw [show (pentagonCrossIndex t).symm (pentagonCrossIndex t (π p)) = π p from
      Fin.ext (by simp), Equiv.symm_apply_apply])
private theorem pentagonNatEquiv_symm_apply (t : OrderedTriple 5) (π : Equiv.Perm (Fin 5))
    (m : Fin 5 → ℕ) (p : Fin 5) :
    (pentagonNatEquiv t π).symm m (pentagonCrossIndex t (π p)) = m p := by
  change m (π.symm ((pentagonCrossIndex t).symm (pentagonCrossIndex t (π p)))) = m p
  rw [show (pentagonCrossIndex t).symm (pentagonCrossIndex t (π p)) = π p from Fin.ext (by simp),
    Equiv.symm_apply_apply]
private theorem pentagon_edgeSum_eq (t : OrderedTriple 5) (π : Equiv.Perm (Fin 5))
    (u₁ u₂ : Fin 5) (c : Fin 5 → ℤ)
    (hc : ∀ p : Fin 5,
      transianicEdgeIndex (algCrossRatios 5 t)[pentagonCrossIndex t (π p)] s(u₁, u₂) = c p)
    (m : Fin 5 → ℕ) :
    ∑ p : Fin 5, transianicEdgeIndex (algCrossRatios 5 t)[pentagonCrossIndex t (π p)] s(u₁, u₂) *
      (m p : ℤ) = ∑ p : Fin 5, c p * (m p : ℤ) :=
  Finset.sum_congr rfl fun p _ ↦ by rw [hc p]
private theorem pentagon_series_of_eq (D : ℝ) (t : OrderedTriple 5) (π : Equiv.Perm (Fin 5))
    (u₀ u₁ u₂ v₀ v₁ : Fin 5) (e0 e1 e2 : (Fin 5 → ℕ) → ℤ)
    (hv01 : v₀ ≠ v₁) (hsdiff : Finset.univ \ t.toFinset = {v₀, v₁})
    (hu : (t.i = u₀ ∧ t.j = u₁ ∧ t.k = u₂) ∨ (t.j = u₀ ∧ t.k = u₁ ∧ t.i = u₂) ∨
      (t.k = u₀ ∧ t.i = u₁ ∧ t.j = u₂))
    (hv0 : ∀ p : Fin 5,
      v₀ ∈ (algCrossRatios 5 t)[pentagonCrossIndex t (π p)].vertices ↔ p = 0 ∨ p = 1 ∨ p = 4)
    (hv1 : ∀ p : Fin 5,
      v₁ ∈ (algCrossRatios 5 t)[pentagonCrossIndex t (π p)].vertices ↔ p = 2 ∨ p = 3 ∨ p = 4)
    (he0 : ∀ m : Fin 5 → ℕ, ∑ p : Fin 5, transianicEdgeIndex
      (algCrossRatios 5 t)[pentagonCrossIndex t (π p)] s(u₀, u₁) * (m p : ℤ) = e0 m)
    (he1 : ∀ m : Fin 5 → ℕ, ∑ p : Fin 5, transianicEdgeIndex
      (algCrossRatios 5 t)[pentagonCrossIndex t (π p)] s(u₁, u₂) * (m p : ℤ) = e1 m)
    (he2 : ∀ m : Fin 5 → ℕ, ∑ p : Fin 5, transianicEdgeIndex
      (algCrossRatios 5 t)[pentagonCrossIndex t (π p)] s(u₂, u₀) * (m p : ℤ) = e2 m)
    (a : Fin 5 → ℝ) (y : Fin (algCrossRatios 5 t).length → ℝ) :
    polygonalFunction D t a y = ∑' m : Fin 5 → ℕ,
      ((-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) * (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a v₀) *
          (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a v₁)) /
        (intPochhammer (1 + cycIntervalDualSum D a u₀ u₁) (e0 m) *
          intPochhammer (1 + cycIntervalDualSum D a u₁ u₂) (e1 m) *
          intPochhammer (1 + cycIntervalDualSum D a u₂ u₀) (e2 m)) *
        ∏ p : Fin 5, y (pentagonCrossIndex t (π p)) ^ m p / (m p).factorial := by
  rw [polygonalFunction_apply, ← (pentagonNatEquiv t π).symm.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  let e : Fin 5 ≃ Fin (algCrossRatios 5 t).length := π.trans (pentagonCrossIndex t)
  let k := (pentagonNatEquiv t π).symm m
  have hk (p : Fin 5) : k (pentagonCrossIndex t (π p)) = m p :=
    pentagonNatEquiv_symm_apply t π m p
  have hv0_exp : polygonalVertexExp t v₀ k = m 0 + m 1 + m 4 := by
    rw [polygonalVertexExp_apply, ← Fintype.sum_equiv e (fun p : Fin 5 ↦ if v₀ ∈
      (algCrossRatios 5 t)[e p].vertices then k (e p) else 0) _ (fun _ ↦ rfl), Fin.sum_univ_five]
    simp only [e, Equiv.trans_apply, hv0, hk, Fin.isValue, Fin.reduceEq, false_or, or_false,
      ↓reduceIte]; ring
  have hv1_exp : polygonalVertexExp t v₁ k = m 2 + m 3 + m 4 := by
    rw [polygonalVertexExp_apply, ← Fintype.sum_equiv e (fun p : Fin 5 ↦ if v₁ ∈
      (algCrossRatios 5 t)[e p].vertices then k (e p) else 0) _ (fun _ ↦ rfl), Fin.sum_univ_five]
    simp only [e, Equiv.trans_apply, hv1, hk, Fin.isValue, Fin.reduceEq, false_or, or_false,
      ↓reduceIte]; ring
  have hsign : (-1 : ℝ) ^ (m 0 + m 1 + m 4) * (-1 : ℝ) ^ (m 2 + m 3 + m 4) =
      (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) := by
    rw [← pow_add, show m 0 + m 1 + m 4 + (m 2 + m 3 + m 4) =
      m 0 + m 1 + m 2 + m 3 + 2 * m 4 by omega, pow_add, pow_mul]; norm_num
  have he_sum (x₁ x₂ : Fin 5) : ∑ q, transianicEdgeIndex (algCrossRatios 5 t)[q] s(x₁, x₂) *
      (k q : ℤ) = ∑ p : Fin 5, transianicEdgeIndex (algCrossRatios 5 t)[e p] s(x₁, x₂) *
        (m p : ℤ) :=
    (Fintype.sum_equiv e _ _ fun p ↦ by simp only [e, Equiv.trans_apply, hk]).symm
  have hden_eq : intPochhammer (1 + cycIntervalDualSum D a t.i t.j) (polygonalEdgeExp t 0 k) *
        intPochhammer (1 + cycIntervalDualSum D a t.j t.k) (polygonalEdgeExp t 1 k) *
        intPochhammer (1 + cycIntervalDualSum D a t.k t.i) (polygonalEdgeExp t 2 k) =
      intPochhammer (1 + cycIntervalDualSum D a u₀ u₁) (e0 m) *
        intPochhammer (1 + cycIntervalDualSum D a u₁ u₂) (e1 m) *
        intPochhammer (1 + cycIntervalDualSum D a u₂ u₀) (e2 m) := by
    rw [polygonalEdgeExp_zero, polygonalEdgeExp_one, polygonalEdgeExp_two]
    rcases hu with ⟨hi, hj, hk'⟩ | ⟨hj, hk', hi⟩ | ⟨hk', hi, hj⟩ <;>
      rw [hi, hj, hk'] <;> simp only [he_sum, e, Equiv.trans_apply, he0, he1, he2] <;> ring
  have hpow_eq : (∏ q, y q ^ k q / (k q).factorial) =
      ∏ p : Fin 5, y (pentagonCrossIndex t (π p)) ^ m p / (m p).factorial :=
    (Fintype.prod_equiv e _ _ fun p ↦ by simp only [e, Equiv.trans_apply, hk]).symm
  rw [polygonalTerm_apply, polygonalCoeff_apply, hsdiff, Finset.prod_pair hv01, hv0_exp, hv1_exp,
    hden_eq, hpow_eq, mul_mul_mul_comm, hsign, ← mul_assoc]

/-- Master pentagon triple `t_5_123`: triangle-factor (`\eqref{S_5}`), chambers, leg-factor
(`\eqref{V_5}`), cross-ratios (`\eqref{cross_5_123}`), prefix embedding, transianic matrix
(`\eqref{B5_123}`), and 5-fold series (`\eqref{H5_123}`). -/
theorem triangleFactor_pentagon_123 (D : ℝ) (a : Fin 5 → ℝ) :
    triangleFactor D a t_5_123 =
      (Real.Gamma (-cycIntervalDualSum D a 0 1) * Real.Gamma (-cycIntervalDualSum D a 1 2) *
          Real.Gamma (-cycIntervalDualSum D a 2 0)) /
        (Real.Gamma (a 0) * Real.Gamma (a 1) * Real.Gamma (a 2)) := by
  rw [triangleFactor_def, t_5_123_i, t_5_123_j, t_5_123_k]
theorem openChamber_pentagon_123_zero : openChamber t_5_123 0 = ∅ := by
  ext x; rw [mem_openChamber_zero_iff, t_5_123_j, t_5_123_k]; fin_cases x <;> simp
theorem openChamber_pentagon_123_one : openChamber t_5_123 1 = {3, 4} := by
  ext x; rw [mem_openChamber_one_iff, t_5_123_k, t_5_123_i]; fin_cases x <;> simp
theorem openChamber_pentagon_123_two : openChamber t_5_123 2 = ∅ := by
  ext x; rw [mem_openChamber_two_iff, t_5_123_i, t_5_123_j]; fin_cases x <;> simp
theorem chamberCard_pentagon_123 :
    chamberCard t_5_123 0 = 0 ∧ chamberCard t_5_123 1 = 2 ∧ chamberCard t_5_123 2 = 0 := by
  rw [chamberCard_apply, chamberCard_apply, chamberCard_apply, openChamber_pentagon_123_zero,
    openChamber_pentagon_123_one, openChamber_pentagon_123_two]; simp
theorem legFactor_pentagon_123 (D : ℕ) (a : Fin 5 → ℝ) (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    legFactor t_5_123 a x = (sqDist x 0 1) ^ cycIntervalDualSum (D : ℝ) a 0 1 *
      (sqDist x 1 2) ^ cycIntervalDualSum (D : ℝ) a 1 2 *
      (sqDist x 2 0) ^ cycIntervalDualSum (D : ℝ) a 2 0 *
      ((sqDist x 1 3) ^ (-a 3) * (sqDist x 1 4) ^ (-a 4)) := by
  rw [legFactor_five_eq t_5_123 a x ∅ {3, 4} ∅ (by simp [t_5_123_j, t_5_123_k]; omega)
    (by intro p; fin_cases p <;> simp [t_5_123_k, t_5_123_i])
    (by simp [t_5_123_i, t_5_123_j]; omega), t_5_123_i, t_5_123_j, t_5_123_k]
  simp [Finset.prod_pair (by decide : (3 : Fin 5) ≠ 4)]
theorem algCrossRatios_pentagon_123 : algCrossRatios 5 t_5_123 =
    [.quad 0 1 2 3, .quad 2 1 0 3, .quad 0 1 2 4, .quad 2 1 0 4, .cubic 0 1 2 3 4] := by
  rw [algCrossRatios_five_eq t_5_123 3 4 1 1 (by decide)
    (openChamber_pentagon_123_one ▸ by decide) (openChamber_pentagon_123_one ▸ by decide),
    chamberTriple_one, t_5_123_i, t_5_123_j, t_5_123_k]; simp
theorem length_algCrossRatios_pentagon_123 : (algCrossRatios 5 t_5_123).length = 5 := by
  rw [algCrossRatios_pentagon_123]; rfl
theorem cross_pentagon_123 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    (polygonalCrossRatioVec t_5_123 x (pentagonCrossIndex t_5_123 0) = quadCrossRatio x 0 1 2 3 ∧
      polygonalCrossRatioVec t_5_123 x (pentagonCrossIndex t_5_123 0) =
        (sqDist x 0 1 * sqDist x 2 3) / (sqDist x 0 2 * sqDist x 1 3)) ∧
    (polygonalCrossRatioVec t_5_123 x (pentagonCrossIndex t_5_123 1) = quadCrossRatio x 2 1 0 3 ∧
      polygonalCrossRatioVec t_5_123 x (pentagonCrossIndex t_5_123 1) =
        (sqDist x 0 3 * sqDist x 1 2) / (sqDist x 0 2 * sqDist x 1 3)) ∧
    (polygonalCrossRatioVec t_5_123 x (pentagonCrossIndex t_5_123 2) = quadCrossRatio x 0 1 2 4 ∧
      polygonalCrossRatioVec t_5_123 x (pentagonCrossIndex t_5_123 2) =
        (sqDist x 0 1 * sqDist x 2 4) / (sqDist x 0 2 * sqDist x 1 4)) ∧
    (polygonalCrossRatioVec t_5_123 x (pentagonCrossIndex t_5_123 3) = quadCrossRatio x 2 1 0 4 ∧
      polygonalCrossRatioVec t_5_123 x (pentagonCrossIndex t_5_123 3) =
        (sqDist x 0 4 * sqDist x 1 2) / (sqDist x 0 2 * sqDist x 1 4)) ∧
    (polygonalCrossRatioVec t_5_123 x (pentagonCrossIndex t_5_123 4) =
        cubicCrossRatio x 0 1 2 3 4 ∧
      polygonalCrossRatioVec t_5_123 x (pentagonCrossIndex t_5_123 4) =
        (sqDist x 0 1 * sqDist x 1 2 * sqDist x 3 4) /
          (sqDist x 0 2 * sqDist x 1 3 * sqDist x 1 4)) := by
  have h1 : (algCrossRatios 5 t_5_123)[(pentagonCrossIndex t_5_123 1 : ℕ)] = .quad 2 1 0 3 := by
    simp [algCrossRatios_pentagon_123]
  have h3 : (algCrossRatios 5 t_5_123)[(pentagonCrossIndex t_5_123 3 : ℕ)] = .quad 2 1 0 4 := by
    simp [algCrossRatios_pentagon_123]
  refine ⟨⟨by simp [algCrossRatios_pentagon_123],
      by simp [algCrossRatios_pentagon_123, quadCrossRatio_apply]⟩,
    ⟨by simp [algCrossRatios_pentagon_123], by
      rw [polygonalCrossRatioVec_apply, Fin.getElem_fin, h1, CrossRatioDiagram.eval_quad,
        quadCrossRatio_apply, sqDist_comm x 2 1, sqDist_comm x 2 0]; ring⟩,
    ⟨by simp [algCrossRatios_pentagon_123],
      by simp [algCrossRatios_pentagon_123, quadCrossRatio_apply]⟩,
    ⟨by simp [algCrossRatios_pentagon_123], by
      rw [polygonalCrossRatioVec_apply, Fin.getElem_fin, h3, CrossRatioDiagram.eval_quad,
        quadCrossRatio_apply, sqDist_comm x 2 1, sqDist_comm x 2 0]; ring⟩,
    ⟨by simp [algCrossRatios_pentagon_123],
      by simp [algCrossRatios_pentagon_123, cubicCrossRatio_apply]⟩⟩
theorem t_4_123_castSucc : t_4_123.castSucc = t_5_123 := by
  apply OrderedTriple.toFinset_injective
  rw [OrderedTriple.castSucc_toFinset, OrderedTriple.toFinset_def, OrderedTriple.toFinset_def,
    t_4_123_i, t_4_123_j, t_4_123_k, t_5_123_i, t_5_123_j, t_5_123_k]; decide
theorem cross_pentagon_123_prefix {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D)) (p : Fin 2) :
    polygonalCrossRatioVec t_5_123 x
      (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide)
        (boxCrossIndex t_4_123 p)) =
      polygonalCrossRatioVec t_4_123 (fun l ↦ x l.castSucc) (boxCrossIndex t_4_123 p) := by
  have h (t' : OrderedTriple 5) (ht : t' = t_4_123.castSucc) :
      polygonalCrossRatioVec t' x
        (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide)
          (boxCrossIndex t_4_123 p)) =
        polygonalCrossRatioVec t_4_123 (fun l ↦ x l.castSucc) (boxCrossIndex t_4_123 p) := by
    cases ht
    simp only [polygonalCrossRatioVec_apply, Fin.getElem_fin, Fin.val_castLE]
    rw [algCrossRatios_prefix t_4_123 _ (boxCrossIndex t_4_123 p).isLt, CrossRatioDiagram.eval_map]
  exact h t_5_123 t_4_123_castSucc.symm
theorem transianic_pentagon_123_embed :
    (∀ p : Fin (algCrossRatios 4 t_4_123).length,
      let p' : Fin (algCrossRatios 5 t_5_123).length :=
        Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p
      transianicVertexMatrix 5 t_5_123 4 p' = 0) ∧
    (∀ p : Fin (algCrossRatios 5 t_5_123).length, 2 ≤ p.1 →
      transianicVertexMatrix 5 t_5_123 4 p = 1) ∧
    (∀ (l : Fin 4) (p : Fin (algCrossRatios 4 t_4_123).length),
      let p' : Fin (algCrossRatios 5 t_5_123).length :=
        Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p
      transianicVertexMatrix 5 t_5_123 l.castSucc p' = transianicVertexMatrix 4 t_4_123 l p) ∧
    (∀ (e : Fin 3) (p : Fin (algCrossRatios 4 t_4_123).length),
      let p' : Fin (algCrossRatios 5 t_5_123).length :=
        Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p
      transianicTriangleMatrix 5 t_5_123 e p' = transianicTriangleMatrix 4 t_4_123 e p) := by
  have h (t' : OrderedTriple 5) (ht : t' = t_4_123.castSucc) :
      (∀ p : Fin (algCrossRatios 4 t_4_123).length,
        transianicVertexMatrix 5 t' 4 (Fin.castLE (by rw [ht]; simpa using
          (algCrossRatios_isPrefix t_4_123).length_le) p) = 0) ∧
      (∀ p : Fin (algCrossRatios 5 t').length, 2 ≤ p.1 → transianicVertexMatrix 5 t' 4 p = 1) ∧
      (∀ (l : Fin 4) (p : Fin (algCrossRatios 4 t_4_123).length),
        transianicVertexMatrix 5 t' l.castSucc (Fin.castLE (by rw [ht]; simpa using
          (algCrossRatios_isPrefix t_4_123).length_le) p) = transianicVertexMatrix 4 t_4_123 l p) ∧
      (∀ (e : Fin 3) (p : Fin (algCrossRatios 4 t_4_123).length),
        transianicTriangleMatrix 5 t' e (Fin.castLE (by rw [ht]; simpa using
          (algCrossRatios_isPrefix t_4_123).length_le) p) =
          transianicTriangleMatrix 4 t_4_123 e p) :=
    by cases ht; simpa only [show (Fin.last 4 : Fin 5) = 4 from rfl,
      show 4 * (4 - 3) / 2 = 2 from rfl] using transianic_embed t_4_123
  exact h t_5_123 t_4_123_castSucc.symm
theorem transianicVertexMatrix_pentagon_123 (l p : Fin 5) :
    transianicVertexMatrix 5 t_5_123 l (pentagonCrossIndex t_5_123 p) =
      if l = 3 then (if p = 0 ∨ p = 1 ∨ p = 4 then 1 else 0)
      else if l = 4 then (if p = 2 ∨ p = 3 ∨ p = 4 then 1 else 0) else 1 := by
  fin_cases l <;> fin_cases p <;>
    simp [transianicVertexMatrix_apply, transianicVertexIndex_apply, algCrossRatios_pentagon_123]
theorem transianicTriangleMatrix_pentagon_123 (e : Fin 3) (p : Fin 5) :
    transianicTriangleMatrix 5 t_5_123 e (pentagonCrossIndex t_5_123 p) =
      if e = 0 then (if p = 0 ∨ p = 2 ∨ p = 4 then 1 else 0)
      else if e = 1 then (if p = 1 ∨ p = 3 ∨ p = 4 then 1 else 0) else -1 := by
  fin_cases e <;> fin_cases p <;>
    simp [transianicTriangleMatrix_apply, t_5_123_i, t_5_123_j, t_5_123_k,
      transianicEdgeIndex_apply, algCrossRatios_pentagon_123]
theorem polygonalFunction_pentagon_123_eq_tsum (D : ℝ) (a : Fin 5 → ℝ)
    (y : Fin (algCrossRatios 5 t_5_123).length → ℝ) :
    polygonalFunction D t_5_123 a y = ∑' m : Fin 5 → ℕ,
      ((-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) * (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a 3) *
          (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a 4)) /
        (intPochhammer (1 + cycIntervalDualSum D a 0 1) (m 0 + m 2 + m 4 : ℕ) *
          intPochhammer (1 + cycIntervalDualSum D a 1 2) (m 1 + m 3 + m 4 : ℕ) *
          intPochhammer (1 + cycIntervalDualSum D a 2 0) (-(m 0 + m 1 + m 2 + m 3 + m 4 : ℕ) : ℤ)) *
        ∏ p : Fin 5, y (pentagonCrossIndex t_5_123 p) ^ m p / (m p).factorial := by
  have hsdiff : Finset.univ \ t_5_123.toFinset = {3, 4} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, OrderedTriple.mem_toFinset,
      t_5_123_i, t_5_123_j, t_5_123_k, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> decide
  refine (pentagon_series_of_eq D t_5_123 1 0 1 2 3 4 (fun m ↦ (m 0 + m 2 + m 4 : ℕ))
    (fun m ↦ (m 1 + m 3 + m 4 : ℕ)) (fun m ↦ -(m 0 + m 1 + m 2 + m 3 + m 4 : ℕ)) (by decide)
    hsdiff (Or.inl ⟨t_5_123_i, t_5_123_j, t_5_123_k⟩) ?_ ?_ ?_ ?_ ?_ a y).trans ?_
  · intro p; fin_cases p <;> simp [algCrossRatios_pentagon_123]
  · intro p; fin_cases p <;> simp [algCrossRatios_pentagon_123]
  · intro m; rw [pentagon_edgeSum_eq t_5_123 1 0 1 (fun p ↦ if p = 0 ∨ p = 2 ∨ p = 4 then 1 else 0)
      (fun p ↦ by fin_cases p <;> simp [transianicEdgeIndex_apply, algCrossRatios_pentagon_123]) m,
      Fin.sum_univ_five]
    simp only [Fin.isValue, Fin.reduceEq, or_self, or_false, false_or, ↓reduceIte]
    push_cast; ring
  · intro m; rw [pentagon_edgeSum_eq t_5_123 1 1 2 (fun p ↦ if p = 1 ∨ p = 3 ∨ p = 4 then 1 else 0)
      (fun p ↦ by fin_cases p <;> simp [transianicEdgeIndex_apply, algCrossRatios_pentagon_123]) m,
      Fin.sum_univ_five]
    simp only [Fin.isValue, Fin.reduceEq, or_self, or_false, false_or, ↓reduceIte]
    push_cast; ring
  · intro m; rw [pentagon_edgeSum_eq t_5_123 1 2 0 (fun _ ↦ -1)
      (fun p ↦ by fin_cases p <;> simp [transianicEdgeIndex_apply, algCrossRatios_pentagon_123]) m,
      Fin.sum_univ_five]
    push_cast; ring
  · simp only [Equiv.Perm.one_apply]
theorem polygonalFunction_pentagon_123_reduction (D : ℝ) {a : Fin 5 → ℝ} (ha : a 4 = 0)
    (y : Fin (algCrossRatios 5 t_5_123).length → ℝ)
    (y₀ : Fin (algCrossRatios 4 t_4_123).length → ℝ)
    (hy : ∀ p : Fin (algCrossRatios 4 t_4_123).length,
      y (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p) = y₀ p) :
    polygonalFunction D t_5_123 a y = polygonalFunction D t_4_123 (fun l ↦ a l.castSucc) y₀ := by
  have h (t' : OrderedTriple 5) (ht : t' = t_4_123.castSucc)
      (y' : Fin (algCrossRatios 5 t').length → ℝ) (hy' : ∀ p, y' (Fin.castLE (by rw [ht]; simpa
        using (algCrossRatios_isPrefix t_4_123).length_le) p) = y₀ p) :
      polygonalFunction D t' a y' = polygonalFunction D t_4_123 (fun l ↦ a l.castSucc) y₀ := by
    cases ht; exact polygonalFunction_reduction_castSucc D t_4_123 ha y' y₀ hy'
  exact h t_5_123 t_4_123_castSucc.symm y hy
theorem polygonalFunctionEval_pentagon_123_reduction (D : ℕ) {a : Fin 5 → ℝ} (ha : a 4 = 0)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t_5_123 a x =
      polygonalFunctionEval D t_4_123 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
  rw [polygonalFunctionEval_apply, polygonalFunctionEval_apply]
  exact polygonalFunction_pentagon_123_reduction (D : ℝ) ha _ _ fun p ↦ by
    have hp := cross_pentagon_123_prefix x ((boxCrossIndex t_4_123).symm p)
    rwa [Equiv.apply_symm_apply] at hp

/-- Master pentagon triple `t_5_124`: triangle-factor (`\eqref{S_5}`), chambers, leg-factor
(`\eqref{V_5}`), cross-ratios (`\eqref{cross_5_124}`), prefix embedding, transianic matrix
(`\eqref{B5_124}`), and 5-fold series (`\eqref{H5_122}`). -/
theorem triangleFactor_pentagon_124 (D : ℝ) (a : Fin 5 → ℝ) :
    triangleFactor D a t_5_124 =
      (Real.Gamma (-cycIntervalDualSum D a 0 1) * Real.Gamma (-cycIntervalDualSum D a 1 3) *
          Real.Gamma (-cycIntervalDualSum D a 3 0)) /
        (Real.Gamma (a 0) * Real.Gamma (a 1) * Real.Gamma (a 3)) := by
  rw [triangleFactor_def, t_5_124_i, t_5_124_j, t_5_124_k]
theorem openChamber_pentagon_124_zero : openChamber t_5_124 0 = {2} := by
  ext x; rw [mem_openChamber_zero_iff, t_5_124_j, t_5_124_k]; fin_cases x <;> simp
theorem openChamber_pentagon_124_one : openChamber t_5_124 1 = {4} := by
  ext x; rw [mem_openChamber_one_iff, t_5_124_k, t_5_124_i]; fin_cases x <;> simp
theorem openChamber_pentagon_124_two : openChamber t_5_124 2 = ∅ := by
  ext x; rw [mem_openChamber_two_iff, t_5_124_i, t_5_124_j]; fin_cases x <;> simp
theorem chamberCard_pentagon_124 :
    chamberCard t_5_124 0 = 1 ∧ chamberCard t_5_124 1 = 1 ∧ chamberCard t_5_124 2 = 0 := by
  rw [chamberCard_apply, chamberCard_apply, chamberCard_apply, openChamber_pentagon_124_zero,
    openChamber_pentagon_124_one, openChamber_pentagon_124_two]; simp
theorem legFactor_pentagon_124 (D : ℕ) (a : Fin 5 → ℝ) (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    legFactor t_5_124 a x = (sqDist x 0 1) ^ cycIntervalDualSum (D : ℝ) a 0 1 *
      (sqDist x 1 3) ^ cycIntervalDualSum (D : ℝ) a 1 3 *
      (sqDist x 3 0) ^ cycIntervalDualSum (D : ℝ) a 3 0 *
      ((sqDist x 0 2) ^ (-a 2) * (sqDist x 1 4) ^ (-a 4)) := by
  rw [legFactor_five_eq t_5_124 a x {2} {4} ∅
    (by intro p; fin_cases p <;> simp [t_5_124_j, t_5_124_k])
    (by intro p; fin_cases p <;> simp [t_5_124_k, t_5_124_i])
    (by simp [t_5_124_i, t_5_124_j]; omega), t_5_124_i, t_5_124_j, t_5_124_k]; simp
theorem algCrossRatios_pentagon_124 : algCrossRatios 5 t_5_124 =
    [.quad 3 0 1 2, .quad 1 0 3 2, .quad 0 1 3 4, .quad 3 1 0 4, .quad 0 1 2 4] := by
  rw [algCrossRatios_five_eq t_5_124 2 4 0 1 (by decide)
    (openChamber_pentagon_124_zero ▸ by decide) (openChamber_pentagon_124_one ▸ by decide),
    chamberTriple_zero, chamberTriple_one, vertexOfChamber_zero, t_5_124_i, t_5_124_j, t_5_124_k]
  simp
theorem length_algCrossRatios_pentagon_124 : (algCrossRatios 5 t_5_124).length = 5 := by
  rw [algCrossRatios_pentagon_124]; rfl
theorem cross_pentagon_124 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    (polygonalCrossRatioVec t_5_124 x (pentagonCrossIndex t_5_124 0) = quadCrossRatio x 3 0 1 2 ∧
      polygonalCrossRatioVec t_5_124 x (pentagonCrossIndex t_5_124 0) =
        (sqDist x 0 3 * sqDist x 1 2) / (sqDist x 0 2 * sqDist x 1 3)) ∧
    (polygonalCrossRatioVec t_5_124 x (pentagonCrossIndex t_5_124 1) = quadCrossRatio x 1 0 3 2 ∧
      polygonalCrossRatioVec t_5_124 x (pentagonCrossIndex t_5_124 1) =
        (sqDist x 0 1 * sqDist x 2 3) / (sqDist x 0 2 * sqDist x 1 3)) ∧
    (polygonalCrossRatioVec t_5_124 x (pentagonCrossIndex t_5_124 2) = quadCrossRatio x 0 1 3 4 ∧
      polygonalCrossRatioVec t_5_124 x (pentagonCrossIndex t_5_124 2) =
        (sqDist x 0 1 * sqDist x 3 4) / (sqDist x 0 3 * sqDist x 1 4)) ∧
    (polygonalCrossRatioVec t_5_124 x (pentagonCrossIndex t_5_124 3) = quadCrossRatio x 3 1 0 4 ∧
      polygonalCrossRatioVec t_5_124 x (pentagonCrossIndex t_5_124 3) =
        (sqDist x 0 4 * sqDist x 1 3) / (sqDist x 0 3 * sqDist x 1 4)) ∧
    (polygonalCrossRatioVec t_5_124 x (pentagonCrossIndex t_5_124 4) = quadCrossRatio x 0 1 2 4 ∧
      polygonalCrossRatioVec t_5_124 x (pentagonCrossIndex t_5_124 4) =
        (sqDist x 0 1 * sqDist x 2 4) / (sqDist x 0 2 * sqDist x 1 4)) := by
  have h0 : (algCrossRatios 5 t_5_124)[(pentagonCrossIndex t_5_124 0 : ℕ)] = .quad 3 0 1 2 := by
    simp [algCrossRatios_pentagon_124]
  have h1 : (algCrossRatios 5 t_5_124)[(pentagonCrossIndex t_5_124 1 : ℕ)] = .quad 1 0 3 2 := by
    simp [algCrossRatios_pentagon_124]
  have h3 : (algCrossRatios 5 t_5_124)[(pentagonCrossIndex t_5_124 3 : ℕ)] = .quad 3 1 0 4 := by
    simp [algCrossRatios_pentagon_124]
  refine ⟨⟨by simp [algCrossRatios_pentagon_124], by
      rw [polygonalCrossRatioVec_apply, Fin.getElem_fin, h0, CrossRatioDiagram.eval_quad,
        quadCrossRatio_apply, sqDist_comm x 3 0, sqDist_comm x 3 1]; ring⟩,
    ⟨by simp [algCrossRatios_pentagon_124], by
      rw [polygonalCrossRatioVec_apply, Fin.getElem_fin, h1, CrossRatioDiagram.eval_quad,
        quadCrossRatio_apply, sqDist_comm x 1 0, sqDist_comm x 3 2]; ring⟩,
    ⟨by simp [algCrossRatios_pentagon_124],
      by simp [algCrossRatios_pentagon_124, quadCrossRatio_apply]⟩,
    ⟨by simp [algCrossRatios_pentagon_124], by
      rw [polygonalCrossRatioVec_apply, Fin.getElem_fin, h3, CrossRatioDiagram.eval_quad,
        quadCrossRatio_apply, sqDist_comm x 3 1, sqDist_comm x 3 0]; ring⟩,
    ⟨by simp [algCrossRatios_pentagon_124],
      by simp [algCrossRatios_pentagon_124, quadCrossRatio_apply]⟩⟩
theorem t_4_124_castSucc : t_4_124.castSucc = t_5_124 := by
  apply OrderedTriple.toFinset_injective
  rw [OrderedTriple.castSucc_toFinset, OrderedTriple.toFinset_def, OrderedTriple.toFinset_def,
    t_4_124_i, t_4_124_j, t_4_124_k, t_5_124_i, t_5_124_j, t_5_124_k]; decide
theorem cross_pentagon_124_prefix {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D)) (p : Fin 2) :
    polygonalCrossRatioVec t_5_124 x
      (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide)
        (boxCrossIndex t_4_124 p)) =
      polygonalCrossRatioVec t_4_124 (fun l ↦ x l.castSucc) (boxCrossIndex t_4_124 p) := by
  have h (t' : OrderedTriple 5) (ht : t' = t_4_124.castSucc) :
      polygonalCrossRatioVec t' x
        (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide)
          (boxCrossIndex t_4_124 p)) =
        polygonalCrossRatioVec t_4_124 (fun l ↦ x l.castSucc) (boxCrossIndex t_4_124 p) := by
    cases ht
    simp only [polygonalCrossRatioVec_apply, Fin.getElem_fin, Fin.val_castLE]
    rw [algCrossRatios_prefix t_4_124 _ (boxCrossIndex t_4_124 p).isLt, CrossRatioDiagram.eval_map]
  exact h t_5_124 t_4_124_castSucc.symm
theorem transianic_pentagon_124_embed :
    (∀ p : Fin (algCrossRatios 4 t_4_124).length,
      let p' : Fin (algCrossRatios 5 t_5_124).length :=
        Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p
      transianicVertexMatrix 5 t_5_124 4 p' = 0) ∧
    (∀ p : Fin (algCrossRatios 5 t_5_124).length, 2 ≤ p.1 →
      transianicVertexMatrix 5 t_5_124 4 p = 1) ∧
    (∀ (l : Fin 4) (p : Fin (algCrossRatios 4 t_4_124).length),
      let p' : Fin (algCrossRatios 5 t_5_124).length :=
        Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p
      transianicVertexMatrix 5 t_5_124 l.castSucc p' = transianicVertexMatrix 4 t_4_124 l p) ∧
    (∀ (e : Fin 3) (p : Fin (algCrossRatios 4 t_4_124).length),
      let p' : Fin (algCrossRatios 5 t_5_124).length :=
        Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p
      transianicTriangleMatrix 5 t_5_124 e p' = transianicTriangleMatrix 4 t_4_124 e p) := by
  have h (t' : OrderedTriple 5) (ht : t' = t_4_124.castSucc) :
      (∀ p : Fin (algCrossRatios 4 t_4_124).length,
        transianicVertexMatrix 5 t' 4 (Fin.castLE (by rw [ht]; simpa using
          (algCrossRatios_isPrefix t_4_124).length_le) p) = 0) ∧
      (∀ p : Fin (algCrossRatios 5 t').length, 2 ≤ p.1 → transianicVertexMatrix 5 t' 4 p = 1) ∧
      (∀ (l : Fin 4) (p : Fin (algCrossRatios 4 t_4_124).length),
        transianicVertexMatrix 5 t' l.castSucc (Fin.castLE (by rw [ht]; simpa using
          (algCrossRatios_isPrefix t_4_124).length_le) p) = transianicVertexMatrix 4 t_4_124 l p) ∧
      (∀ (e : Fin 3) (p : Fin (algCrossRatios 4 t_4_124).length),
        transianicTriangleMatrix 5 t' e (Fin.castLE (by rw [ht]; simpa using
          (algCrossRatios_isPrefix t_4_124).length_le) p) =
          transianicTriangleMatrix 4 t_4_124 e p) :=
    by cases ht; simpa only [show (Fin.last 4 : Fin 5) = 4 from rfl,
      show 4 * (4 - 3) / 2 = 2 from rfl] using transianic_embed t_4_124
  exact h t_5_124 t_4_124_castSucc.symm
theorem transianicVertexMatrix_pentagon_124 (l p : Fin 5) :
    transianicVertexMatrix 5 t_5_124 l (pentagonCrossIndex t_5_124 p) =
      if l = 2 then (if p = 0 ∨ p = 1 ∨ p = 4 then 1 else 0)
      else if l = 3 then (if p = 4 then 0 else 1)
      else if l = 4 then (if p = 2 ∨ p = 3 ∨ p = 4 then 1 else 0) else 1 := by
  fin_cases l <;> fin_cases p <;>
    simp [transianicVertexMatrix_apply, transianicVertexIndex_apply, algCrossRatios_pentagon_124]
theorem transianicTriangleMatrix_pentagon_124 (e : Fin 3) (p : Fin 5) :
    transianicTriangleMatrix 5 t_5_124 e (pentagonCrossIndex t_5_124 p) =
      if e = 0 then (if p = 1 ∨ p = 2 ∨ p = 4 then 1 else 0)
      else if e = 1 then (if p = 0 ∨ p = 1 then -1 else if p = 3 then 1 else 0)
      else (if p = 0 then 1 else if p = 2 ∨ p = 3 then -1 else 0) := by
  fin_cases e <;> fin_cases p <;>
    simp [transianicTriangleMatrix_apply, t_5_124_i, t_5_124_j, t_5_124_k,
      transianicEdgeIndex_apply, algCrossRatios_pentagon_124]
theorem polygonalFunction_pentagon_124_eq_tsum (D : ℝ) (a : Fin 5 → ℝ)
    (y : Fin (algCrossRatios 5 t_5_124).length → ℝ) :
    polygonalFunction D t_5_124 a y = ∑' m : Fin 5 → ℕ,
      ((-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) * (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a 2) *
          (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a 4)) /
        (intPochhammer (1 + cycIntervalDualSum D a 0 1) (m 1 + m 3 + m 4 : ℕ) *
          intPochhammer (1 + cycIntervalDualSum D a 1 3) ((m 2 : ℤ) - m 0 - m 1) *
          intPochhammer (1 + cycIntervalDualSum D a 3 0) ((m 0 : ℤ) - m 2 - m 3)) *
        ∏ p : Fin 5,
          y (pentagonCrossIndex t_5_124 (pentagonPerm124 p)) ^ m p / (m p).factorial := by
  have hsdiff : Finset.univ \ t_5_124.toFinset = {2, 4} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, OrderedTriple.mem_toFinset,
      t_5_124_i, t_5_124_j, t_5_124_k, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> decide
  refine pentagon_series_of_eq D t_5_124 pentagonPerm124 0 1 3 2 4 (fun m ↦ (m 1 + m 3 + m 4 : ℕ))
    (fun m ↦ (m 2 : ℤ) - m 0 - m 1) (fun m ↦ (m 0 : ℤ) - m 2 - m 3) (by decide) hsdiff
    (Or.inl ⟨t_5_124_i, t_5_124_j, t_5_124_k⟩) ?_ ?_ ?_ ?_ ?_ a y
  · intro p; fin_cases p <;> simp [algCrossRatios_pentagon_124]
  · intro p; fin_cases p <;> simp [algCrossRatios_pentagon_124]
  · intro m; rw [pentagon_edgeSum_eq t_5_124 pentagonPerm124 0 1
      (fun p ↦ if p = 1 ∨ p = 3 ∨ p = 4 then 1 else 0)
      (fun p ↦ by fin_cases p <;> simp [transianicEdgeIndex_apply, algCrossRatios_pentagon_124]) m,
      Fin.sum_univ_five]
    simp only [Fin.isValue, Fin.reduceEq, or_self, or_false, false_or, ↓reduceIte]
    push_cast; ring
  · intro m; rw [pentagon_edgeSum_eq t_5_124 pentagonPerm124 1 3
      (fun p ↦ if p = 0 ∨ p = 1 then -1 else if p = 2 then 1 else 0)
      (fun p ↦ by fin_cases p <;> simp [transianicEdgeIndex_apply, algCrossRatios_pentagon_124]) m,
      Fin.sum_univ_five]
    simp only [Fin.isValue, Fin.reduceEq, or_self, or_false, false_or, ↓reduceIte]
    ring
  · intro m; rw [pentagon_edgeSum_eq t_5_124 pentagonPerm124 3 0
      (fun p ↦ if p = 0 then 1 else if p = 2 ∨ p = 3 then -1 else 0)
      (fun p ↦ by fin_cases p <;> simp [transianicEdgeIndex_apply, algCrossRatios_pentagon_124]) m,
      Fin.sum_univ_five]
    simp only [Fin.isValue, Fin.reduceEq, or_self, or_false, false_or, ↓reduceIte]
    ring
theorem polygonalFunction_pentagon_124_reduction (D : ℝ) {a : Fin 5 → ℝ} (ha : a 4 = 0)
    (y : Fin (algCrossRatios 5 t_5_124).length → ℝ)
    (y₀ : Fin (algCrossRatios 4 t_4_124).length → ℝ)
    (hy : ∀ p : Fin (algCrossRatios 4 t_4_124).length,
      y (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p) = y₀ p) :
    polygonalFunction D t_5_124 a y = polygonalFunction D t_4_124 (fun l ↦ a l.castSucc) y₀ := by
  have h (t' : OrderedTriple 5) (ht : t' = t_4_124.castSucc)
      (y' : Fin (algCrossRatios 5 t').length → ℝ) (hy' : ∀ p, y' (Fin.castLE (by rw [ht]; simpa
        using (algCrossRatios_isPrefix t_4_124).length_le) p) = y₀ p) :
      polygonalFunction D t' a y' = polygonalFunction D t_4_124 (fun l ↦ a l.castSucc) y₀ := by
    cases ht; exact polygonalFunction_reduction_castSucc D t_4_124 ha y' y₀ hy'
  exact h t_5_124 t_4_124_castSucc.symm y hy
theorem polygonalFunctionEval_pentagon_124_reduction (D : ℕ) {a : Fin 5 → ℝ} (ha : a 4 = 0)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t_5_124 a x =
      polygonalFunctionEval D t_4_124 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
  rw [polygonalFunctionEval_apply, polygonalFunctionEval_apply]
  exact polygonalFunction_pentagon_124_reduction (D : ℝ) ha _ _ fun p ↦ by
    have hp := cross_pentagon_124_prefix x ((boxCrossIndex t_4_124).symm p)
    rwa [Equiv.apply_symm_apply] at hp

/-- Cyclic basis relations (`\eqref{basis_5_orbit_123}`, `\eqref{basis_5_orbit_124}`) and
10-term pentagon reconstruction (`\eqref{pentagon_reconstruction}`). -/
theorem basisFunction_pentagon_234 (D : ℕ) (a : Fin 5 → ℝ) (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_5_234 a x =
      basisFunction D t_5_123 (permConfig (cycShift 5 ^ 1) a) (permConfig (cycShift 5 ^ 1) x) := by
  rw [← cycAction_one_t_5_123, basisFunction_cycAction]
theorem basisFunction_pentagon_345 (D : ℕ) (a : Fin 5 → ℝ) (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_5_345 a x =
      basisFunction D t_5_123 (permConfig (cycShift 5 ^ 2) a) (permConfig (cycShift 5 ^ 2) x) := by
  rw [← cycAction_two_t_5_123, basisFunction_cycAction]
theorem basisFunction_pentagon_145 (D : ℕ) (a : Fin 5 → ℝ) (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_5_145 a x =
      basisFunction D t_5_123 (permConfig (cycShift 5 ^ 3) a) (permConfig (cycShift 5 ^ 3) x) := by
  rw [← cycAction_three_t_5_123, basisFunction_cycAction]
theorem basisFunction_pentagon_125 (D : ℕ) (a : Fin 5 → ℝ) (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_5_125 a x =
      basisFunction D t_5_123 (permConfig (cycShift 5 ^ 4) a) (permConfig (cycShift 5 ^ 4) x) := by
  rw [← cycAction_four_t_5_123, basisFunction_cycAction]
theorem basisFunction_pentagon_235 (D : ℕ) (a : Fin 5 → ℝ) (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_5_235 a x =
      basisFunction D t_5_124 (permConfig (cycShift 5 ^ 1) a) (permConfig (cycShift 5 ^ 1) x) := by
  rw [← cycAction_one_t_5_124, basisFunction_cycAction]
theorem basisFunction_pentagon_134 (D : ℕ) (a : Fin 5 → ℝ) (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_5_134 a x =
      basisFunction D t_5_124 (permConfig (cycShift 5 ^ 2) a) (permConfig (cycShift 5 ^ 2) x) := by
  rw [← cycAction_two_t_5_124, basisFunction_cycAction]
theorem basisFunction_pentagon_245 (D : ℕ) (a : Fin 5 → ℝ) (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_5_245 a x =
      basisFunction D t_5_124 (permConfig (cycShift 5 ^ 3) a) (permConfig (cycShift 5 ^ 3) x) := by
  rw [← cycAction_three_t_5_124, basisFunction_cycAction]
theorem basisFunction_pentagon_135 (D : ℕ) (a : Fin 5 → ℝ) (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_5_135 a x =
      basisFunction D t_5_124 (permConfig (cycShift 5 ^ 4) a) (permConfig (cycShift 5 ^ 4) x) := by
  rw [← cycAction_four_t_5_124, basisFunction_cycAction]
theorem nonRepeatingReconstructionSum_five_eq_sum_range (D : ℕ) (a : Fin 5 → ℝ)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D 5 a x = ∑ m ∈ Finset.range 5,
      (basisFunction D (cycAction m t_5_123) a x + basisFunction D (cycAction m t_5_124) a x) := by
  rw [nonRepeatingReconstructionSum_eq_sum_range_of_not_three_dvd D (by decide)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [masterTripleSet_five, Finset.sum_pair fun h ↦ by
    have hk := congrArg OrderedTriple.k h; rw [t_5_123_k, t_5_124_k] at hk; revert hk; decide]
theorem nonRepeatingReconstructionSum_five_eq (D : ℕ) (a : Fin 5 → ℝ)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D 5 a x =
      (basisFunction D t_5_123 a x + basisFunction D t_5_234 a x +
          basisFunction D t_5_345 a x + basisFunction D t_5_145 a x +
          basisFunction D t_5_125 a x) +
        (basisFunction D t_5_124 a x + basisFunction D t_5_235 a x +
          basisFunction D t_5_134 a x + basisFunction D t_5_245 a x +
          basisFunction D t_5_135 a x) := by
  rw [nonRepeatingReconstructionSum_five_eq_sum_range, Finset.sum_add_distrib]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cycAction_zero,
    cycAction_one_t_5_123, cycAction_two_t_5_123, cycAction_three_t_5_123, cycAction_four_t_5_123,
    cycAction_one_t_5_124, cycAction_two_t_5_124, cycAction_three_t_5_124, cycAction_four_t_5_124]

end Pentagon

end Papers.arxiv_2507_01904

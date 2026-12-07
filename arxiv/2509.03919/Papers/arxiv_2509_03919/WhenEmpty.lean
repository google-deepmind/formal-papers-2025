module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, Peter J. Cameron, "On the
   difference of the intersection power graph and the power graph of a finite group",
   arXiv:2509.03919v2, https://arxiv.org/abs/2509.03919v2, DOI:
   https://doi.org/10.1016/j.disc.2026.115387. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.GroupTheory.PowerGraph.CographSimple
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2509_03919.Defs

/-!
# Emptiness Criteria and Cograph Implications for the Difference Graph

This module formalizes Section 2 of S. Bera and P. J. Cameron, *"On the difference of the
intersection power graph and the power graph of a finite group"* (`arXiv:2509.03919v2`), under
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:

1. **Subgroup heredity** (Proposition 2.1):
   - `subgroupUndeletedDiffGraphEmbedding` and `isEmpty_diffGraphVertex_subgroup_of_isEmpty`.
2. **Two-generator / trivial-center induction criterion** (Theorem 2.2):
   - `isEmpty_diffGraphVertex_iff_forall_proper_subgroup`.
3. **Prime-order isolation and EPPO groups** (Proposition 2.3, and Remark 2.4):
   - `isIsolated_undeletedDiffGraph_of_prime_orderOf`,
     `isEmpty_diffGraphVertex_of_forall_prime_orderOf`, and
     `isEmpty_diffGraphVertex_alternatingGroup_fin_five` ($A_5$).
4. **Cograph implication and converse counterexample** (Proposition 2.5, and Remark 2.6):
   - `isCograph_powerGraph_of_isEmpty_diffGraphVertex` and
     `isCograph_powerGraph_and_nonempty_diffGraphVertex_zmod4_prod_zmod2` on
     `Multiplicative (ZMod 4) × Multiplicative (ZMod 2)`.

## Main declarations

- `Papers.arxiv_2509_03919.subgroupUndeletedDiffGraphEmbedding`
- `Papers.arxiv_2509_03919.isEmpty_diffGraphVertex_iff_forall_proper_subgroup`
- `Papers.arxiv_2509_03919.isIsolated_undeletedDiffGraph_of_prime_orderOf`
- `Papers.arxiv_2509_03919.isEmpty_diffGraphVertex_of_forall_prime_orderOf`
- `Papers.arxiv_2509_03919.isEmpty_diffGraphVertex_alternatingGroup_fin_five`
- `Papers.arxiv_2509_03919.isCograph_powerGraph_of_isEmpty_diffGraphVertex`
- `Papers.arxiv_2509_03919.isCograph_powerGraph_and_nonempty_diffGraphVertex_zmod4_prod_zmod2`

## Source correspondence

- `Diff-R2_DM_-Unmarked.tex` (`arXiv:2509.03919v2`):
  - Lines 208–212 (Proposition 2.1): `subgroupUndeletedDiffGraphEmbedding`,
    `subgroup_undeletedDiffGraph_adj_iff`.
  - Lines 221–234 (Theorem 2.2): `isEmpty_diffGraphVertex_iff_forall_proper_subgroup`.
  - Lines 238–264 (Proposition 2.3 and Remark 2.4):
    `isIsolated_undeletedDiffGraph_of_prime_orderOf`,
    `isEmpty_diffGraphVertex_of_forall_prime_orderOf`,
    `isEmpty_diffGraphVertex_alternatingGroup_fin_five`.
  - Lines 270–291 (Proposition 2.5 and Remark 2.6):
    `isCograph_powerGraph_of_isEmpty_diffGraphVertex`,
    `isCograph_powerGraph_and_nonempty_diffGraphVertex_zmod4_prod_zmod2`.

## Formalization Notes

None. (In Proposition 2.3(b), "every element of $G$ has prime order" follows the standard
group-theoretic convention quantifying over non-identity elements $a \in G \setminus \{1\}$, as in
the source proof and its Remark on $A_5$.)
-/

public section

namespace Papers.arxiv_2509_03919

section WhenEmpty

variable {G : Type*} [Group G]

/-- Adjacency in `undeletedDiffGraph H` for a subgroup `H ≤ G` agrees with adjacency in
`undeletedDiffGraph G`. -/
theorem subgroup_undeletedDiffGraph_adj_iff (H : Subgroup G) {x y : H} :
    (undeletedDiffGraph H).Adj x y ↔ (undeletedDiffGraph G).Adj (x : G) (y : G) := by
  rw [undeletedDiffGraph_adj_iff_sdiff, undeletedDiffGraph_adj_iff_sdiff]
  exact and_congr (Subgroup.intersectionPowerGraph_adj_iff H)
    (not_congr H.powerGraphEmbedding.map_rel_iff.symm)

/-- For any subgroup `H ≤ G`, `undeletedDiffGraph H` embeds as the induced subgraph of
`undeletedDiffGraph G` on `H`. -/
def subgroupUndeletedDiffGraphEmbedding (H : Subgroup G) :
    undeletedDiffGraph H ↪g undeletedDiffGraph G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := (subgroup_undeletedDiffGraph_adj_iff H).symm

@[simp]
theorem subgroupUndeletedDiffGraphEmbedding_apply (H : Subgroup G) (x : H) :
    subgroupUndeletedDiffGraphEmbedding H x = (x : G) := by
  rfl

/-- Every vertex of `diffGraph H` for a subgroup `H ≤ G` embeds into `diffGraphVertex G`. -/
theorem coe_mem_diffGraphVertex_of_mem_subgroup {H : Subgroup G} (u : diffGraphVertex H) :
    (u.1 : G) ∈ diffGraphVertex G := by
  obtain ⟨v, hv⟩ := mem_diffGraphVertex_iff_exists_adj.mp u.2
  exact mem_diffGraphVertex_iff_exists_adj.mpr
    ⟨(v : G), (subgroup_undeletedDiffGraph_adj_iff H).mp hv⟩

/-- For any subgroup `H ≤ G`, `diffGraph H` embeds as an induced subgraph of `diffGraph G`. -/
def subgroupDiffGraphEmbedding (H : Subgroup G) :
    diffGraph H ↪g diffGraph G where
  toFun u := ⟨(u.1 : G), coe_mem_diffGraphVertex_of_mem_subgroup u⟩
  inj' u v h := by
    have hval : ((u.1 : H) : G) = ((v.1 : H) : G) := congrArg (fun w : diffGraphVertex G ↦ w.1) h
    exact Subtype.ext (Subtype.ext hval)
  map_rel_iff' {u v} := by
    simp only [diffGraph_adj]
    exact (subgroup_undeletedDiffGraph_adj_iff H).symm

@[simp]
theorem coe_subgroupDiffGraphEmbedding_apply (H : Subgroup G) (u : diffGraphVertex H) :
    ((subgroupDiffGraphEmbedding H u : diffGraphVertex G) : G) = (u.1 : G) := by
  rfl

/-- Emptiness of `diffGraphVertex G` passes to every subgroup `H ≤ G`. -/
theorem isEmpty_diffGraphVertex_subgroup_of_isEmpty (H : Subgroup G)
    (hG : IsEmpty (diffGraphVertex G)) :
    IsEmpty (diffGraphVertex H) :=
  ⟨fun u ↦ hG.false (subgroupDiffGraphEmbedding H u)⟩

/-- If either `G` cannot be generated by two elements or `Subgroup.center G = ⊥`, then
`diffGraph G` is empty if and only if `diffGraph H` is empty for every proper subgroup `H` of
`G`. -/
theorem isEmpty_diffGraphVertex_iff_forall_proper_subgroup
    (hG : (¬ ∃ x y : G, Subgroup.closure ({x, y} : Set G) = ⊤) ∨ Subgroup.center G = ⊥) :
    IsEmpty (diffGraphVertex G) ↔ ∀ H : Subgroup G, H ≠ ⊤ → IsEmpty (diffGraphVertex H) := by
  classical
  refine ⟨fun h H _ ↦ isEmpty_diffGraphVertex_subgroup_of_isEmpty H h, fun hprop ↦ ?_⟩
  rw [isEmpty_diffGraphVertex_iff, SimpleGraph.eq_bot_iff_isIsolated]
  intro x y hxy
  let H : Subgroup G := Subgroup.closure ({x, y} : Set G)
  by_cases hH : H = ⊤
  · rcases hG with hno2 | hcenter
    · exact hno2 ⟨x, y, hH⟩
    · rw [undeletedDiffGraph_adj] at hxy
      apply hxy.1
      rw [eq_bot_iff]
      intro z hz
      have hzx : Commute x z := by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz.1
        exact Commute.zpow_right (Commute.refl x) k
      have hzy : Commute y z := by
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz.2
        exact Commute.zpow_right (Commute.refl y) m
      have hz_cent : z ∈ Subgroup.centralizer ({x, y} : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        rintro g (rfl | rfl)
        · exact hzx
        · exact hzy
      have hz_center : z ∈ Subgroup.center G := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hgH : g ∈ H := hH ▸ Subgroup.mem_top g
        rw [← Subgroup.centralizer_closure] at hz_cent
        exact Subgroup.mem_centralizer_iff.mp hz_cent g hgH
      rwa [hcenter] at hz_center
  · have hemp := hprop H hH
    rw [isEmpty_diffGraphVertex_iff, SimpleGraph.eq_bot_iff_isIsolated] at hemp
    have hxH : x ∈ H := Subgroup.subset_closure (by simp)
    have hyH : y ∈ H := Subgroup.subset_closure (by simp)
    have hadjH : (undeletedDiffGraph H).Adj ⟨x, hxH⟩ ⟨y, hyH⟩ :=
      (subgroup_undeletedDiffGraph_adj_iff H).mpr hxy
    exact hemp ⟨x, hxH⟩ ⟨y, hyH⟩ hadjH

/-- Every element `a : G` of prime order is isolated in the undeleted difference graph
`undeletedDiffGraph G`. -/
theorem isIsolated_undeletedDiffGraph_of_prime_orderOf {a : G} (ha : (orderOf a).Prime) :
    (undeletedDiffGraph G).IsIsolated a := by
  intro b hab
  rw [undeletedDiffGraph_adj] at hab
  obtain ⟨hinf, hanb, -⟩ := hab
  obtain ⟨c, hc_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hinf
  have hca : (c : G) ∈ Subgroup.zpowers a := c.2.1
  have hcb : (c : G) ∈ Subgroup.zpowers b := c.2.2
  have hc_ne_one : (c : G) ≠ 1 := Subtype.coe_ne_coe.mpr hc_ne
  have hord_c_ne_one : orderOf (c : G) ≠ 1 := mt orderOf_eq_one_iff.mp hc_ne_one
  have hord_eq : orderOf (c : G) = orderOf a :=
    ((ha.dvd_iff_eq hord_c_ne_one).mp (orderOf_dvd_of_mem_zpowers hca)).symm
  have hfin : Finite (Subgroup.zpowers a) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact ha.ne_zero)
  have hle : Subgroup.zpowers (c : G) ≤ Subgroup.zpowers a := Subgroup.zpowers_le.mpr hca
  have hcard_eq : Nat.card (Subgroup.zpowers (c : G)) = Nat.card (Subgroup.zpowers a) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, hord_eq]
  have hsub_eq : Subgroup.zpowers (c : G) = Subgroup.zpowers a :=
    Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge
  have ha_mem_c : a ∈ Subgroup.zpowers (c : G) := by
    rw [hsub_eq]
    exact Subgroup.mem_zpowers a
  exact hanb (Subgroup.zpowers_le.mpr hcb ha_mem_c)

/-- If every non-identity element of `G` has prime order, then `diffGraph G` is empty. -/
theorem isEmpty_diffGraphVertex_of_forall_prime_orderOf
    (hG : ∀ a : G, a ≠ 1 → (orderOf a).Prime) :
    IsEmpty (diffGraphVertex G) := by
  classical
  rw [isEmpty_diffGraphVertex_iff, SimpleGraph.eq_bot_iff_isIsolated]
  intro a
  rcases eq_or_ne a 1 with rfl | ha
  · exact isIsolated_undeletedDiffGraph_one
  · exact isIsolated_undeletedDiffGraph_of_prime_orderOf (hG a ha)

/-- The alternating group `alternatingGroup (Fin 5)` ($A_5$) has empty difference graph, since
every non-identity element of $A_5$ has prime order $2$, $3$, or $5$. -/
theorem isEmpty_diffGraphVertex_alternatingGroup_fin_five :
    IsEmpty (diffGraphVertex (alternatingGroup (Fin 5))) := by
  apply isEmpty_diffGraphVertex_of_forall_prime_orderOf
  intro x hx1
  let σ : Equiv.Perm (Fin 5) := x.1
  have hσ1 : σ ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
  have hsign : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp x.2
  have hct_ne : σ.cycleType ≠ 0 := mt Equiv.Perm.cycleType_eq_zero.mp hσ1
  have hsum_le : σ.cycleType.sum ≤ 5 := by simpa using σ.sum_cycleType_le
  have h2le : ∀ m ∈ σ.cycleType, 2 ≤ m := fun _ hm ↦ Equiv.Perm.two_le_of_mem_cycleType hm
  have hcard_mul : 2 * Multiset.card σ.cycleType ≤ σ.cycleType.sum := by
    simpa [mul_comm] using Multiset.card_nsmul_le_sum h2le
  rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType]
  obtain ⟨m₁, hm₁⟩ := Multiset.exists_mem_of_ne_zero hct_ne
  set s := σ.cycleType.erase m₁
  have hct₁ : σ.cycleType = m₁ ::ₘ s := (Multiset.cons_erase hm₁).symm
  rcases eq_or_ne s 0 with hs0 | hs
  · rw [hs0] at hct₁
    have hm₁_2 : 2 ≤ m₁ := h2le m₁ hm₁
    have hm₁_5 : m₁ ≤ 5 := by simpa [hct₁] using hsum_le
    rw [Equiv.Perm.sign_of_cycleType, hct₁] at hsign
    rw [hct₁]
    interval_cases m₁
    · exact absurd hsign (by decide)
    · decide
    · exact absurd hsign (by decide)
    · decide
  · obtain ⟨m₂, hm₂⟩ := Multiset.exists_mem_of_ne_zero hs
    set t := s.erase m₂
    have hct : σ.cycleType = m₁ ::ₘ m₂ ::ₘ t :=
      hct₁.trans (congrArg (m₁ ::ₘ ·) (Multiset.cons_erase hm₂).symm)
    have ht0 : t = 0 := by
      rw [← Multiset.card_eq_zero]
      have hcard_le : Multiset.card σ.cycleType ≤ 2 := by omega
      simpa [hct] using hcard_le
    rw [ht0] at hct
    have hm₁_2 : 2 ≤ m₁ := h2le m₁ hm₁
    have hm₂_2 : 2 ≤ m₂ := h2le m₂ (by simp [hct])
    have hm_sum : m₁ + m₂ ≤ 5 := by simpa [hct] using hsum_le
    have hm₁_3 : m₁ ≤ 3 := by omega
    have hm₂_3 : m₂ ≤ 3 := by omega
    rw [Equiv.Perm.sign_of_cycleType, hct] at hsign
    rw [hct]
    interval_cases m₁ <;> interval_cases m₂
    · decide
    · exact absurd hsign (by decide)
    · exact absurd hsign (by decide)
    · omega

/-- If `diffGraph G` is empty, then the power graph `Group.powerGraph G` is a cograph. -/
theorem isCograph_powerGraph_of_isEmpty_diffGraphVertex
    (hG : IsEmpty (diffGraphVertex G)) :
    (Group.powerGraph G).IsCograph := by
  classical
  rw [isEmpty_diffGraphVertex_iff, SimpleGraph.eq_bot_iff_isIsolated] at hG
  rw [SimpleGraph.isCograph_iff_forall_four]
  intro a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  have hac_ne : a ≠ c := fun h ↦ by subst h; exact hnad hcd
  have hbd_ne : b ≠ d := fun h ↦ by subst h; exact hnad hab
  have hb1 : b ≠ 1 := by
    rintro rfl
    exact hnbd (Group.powerGraph_adj_one_left.mpr hbd_ne.symm)
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hnac (Group.powerGraph_adj_one_right.mpr hac_ne)
  rw [Group.powerGraph_adj] at hab hbc hcd
  rcases hab.2 with hab_le | hba_le
  · rcases hbc.2 with hbc_le | hcb_le
    · exact hnac (Group.powerGraph_adj.mpr
        ⟨hac_ne, Or.inl (Subgroup.zpowers_le.mpr hbc_le hab_le)⟩)
    · rcases hcd.2 with hcd_le | hdc_le
      · have hinf : Subgroup.zpowers b ⊓ Subgroup.zpowers d ≠ ⊥ := by
          intro hbot
          have hc_mem : c ∈ Subgroup.zpowers b ⊓ Subgroup.zpowers d := ⟨hcb_le, hcd_le⟩
          rw [hbot, Subgroup.mem_bot] at hc_mem
          exact hc1 hc_mem
        have hbd_diff : (undeletedDiffGraph G).Adj b d :=
          undeletedDiffGraph_adj.mpr ⟨hinf,
            fun hbd ↦ hnbd (Group.powerGraph_adj.mpr ⟨hbd_ne, Or.inl hbd⟩),
            fun hdb ↦ hnbd (Group.powerGraph_adj.mpr ⟨hbd_ne, Or.inr hdb⟩)⟩
        exact hG b d hbd_diff
      · exact hnbd (Group.powerGraph_adj.mpr
          ⟨hbd_ne, Or.inr (Subgroup.zpowers_le.mpr hcb_le hdc_le)⟩)
  · rcases hbc.2 with hbc_le | hcb_le
    · have hinf : Subgroup.zpowers a ⊓ Subgroup.zpowers c ≠ ⊥ := by
        intro hbot
        have hb_mem : b ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers c := ⟨hba_le, hbc_le⟩
        rw [hbot, Subgroup.mem_bot] at hb_mem
        exact hb1 hb_mem
      have hac_diff : (undeletedDiffGraph G).Adj a c :=
        undeletedDiffGraph_adj.mpr ⟨hinf,
          fun hac ↦ hnac (Group.powerGraph_adj.mpr ⟨hac_ne, Or.inl hac⟩),
          fun hca ↦ hnac (Group.powerGraph_adj.mpr ⟨hac_ne, Or.inr hca⟩)⟩
      exact hG a c hac_diff
    · exact hnac (Group.powerGraph_adj.mpr
        ⟨hac_ne, Or.inr (Subgroup.zpowers_le.mpr hba_le hcb_le)⟩)

private lemma mem_zpowers_zmod4_prod_zmod2_iff
    (x y : Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) :
    x ∈ Subgroup.zpowers y ↔ ∃ k : Fin 4, y ^ (k : ℕ) = x := by
  have hy4 : y ^ (4 : ℕ) = 1 := by
    rcases y with ⟨y₁, y₂⟩
    ext
    · change Multiplicative.toAdd (y₁ ^ (4 : ℕ)) = 0
      revert y₁; decide
    · change Multiplicative.toAdd (y₂ ^ (4 : ℕ)) = 0
      revert y₂; decide
  constructor
  · intro hxy
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxy
    have h0 : 0 ≤ n % 4 := Int.emod_nonneg n (by decide)
    have hlt : n % 4 < 4 := Int.emod_lt_of_pos n (by decide)
    refine ⟨⟨(n % 4).toNat, by omega⟩, ?_⟩
    have hn : 4 * (n / 4) + n % 4 = n := Int.mul_ediv_add_emod n 4
    calc
      y ^ (n % 4).toNat = y ^ ((n % 4).toNat : ℤ) := (zpow_natCast y _).symm
      _ = y ^ (n % 4) := by rw [Int.toNat_of_nonneg h0]
      _ = (y ^ (4 : ℤ)) ^ (n / 4) * y ^ (n % 4) := by
            rw [zpow_ofNat, hy4, one_zpow, one_mul]
      _ = y ^ (4 * (n / 4) + n % 4) := by rw [← zpow_mul, ← zpow_add]
      _ = y ^ n := by rw [hn]
  · rintro ⟨k, rfl⟩
    exact Subgroup.npow_mem_zpowers y k

private lemma zmod4_prod_zmod2_nsmul_cases (x y : ZMod 4 × ZMod 2) (k : Fin 4)
    (h : (k : ℕ) • y = x) :
    x = 0 ∨ x = y ∨ y = -x ∨ (x = (2, 0) ∧ (2 : ℕ) • y = (2, 0)) := by
  revert x y k h
  decide

/-- On `G = Multiplicative (ZMod 4) × Multiplicative (ZMod 2)`, `(Group.powerGraph G).IsCograph`
holds whereas `diffGraphVertex G` is nonempty. -/
theorem isCograph_powerGraph_and_nonempty_diffGraphVertex_zmod4_prod_zmod2 :
    (Group.powerGraph (Multiplicative (ZMod 4) × Multiplicative (ZMod 2))).IsCograph ∧
      Nonempty (diffGraphVertex (Multiplicative (ZMod 4) × Multiplicative (ZMod 2))) := by
  let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
  let w0 : G := (Multiplicative.ofAdd 2, Multiplicative.ofAdd 0)
  have mem_cases : ∀ {x y : G}, x ∈ Subgroup.zpowers y →
      x = 1 ∨ y ∈ Subgroup.zpowers x ∨ (x = w0 ∧ y ^ (2 : ℕ) = w0) := by
    intro x y hxy
    obtain ⟨k, hk⟩ := (mem_zpowers_zmod4_prod_zmod2_iff x y).mp hxy
    have hadd : (k : ℕ) • (Multiplicative.toAdd y.1, Multiplicative.toAdd y.2) =
        (Multiplicative.toAdd x.1, Multiplicative.toAdd x.2) := by
      have h1 := congrArg (fun p : G ↦ Multiplicative.toAdd p.1) hk
      have h2 := congrArg (fun p : G ↦ Multiplicative.toAdd p.2) hk
      exact Prod.ext h1 h2
    rcases zmod4_prod_zmod2_nsmul_cases _ _ k hadd with hx0 | hxy_eq | hy_neg | ⟨hxw, hy2⟩
    · left
      ext
      · exact congrArg Prod.fst hx0
      · exact congrArg Prod.snd hx0
    · right; left
      have h_eq : x = y := by
        ext
        · exact congrArg Prod.fst hxy_eq
        · exact congrArg Prod.snd hxy_eq
      exact h_eq ▸ Subgroup.mem_zpowers x
    · right; left
      have h_inv : y = x⁻¹ := by
        ext
        · exact congrArg Prod.fst hy_neg
        · exact congrArg Prod.snd hy_neg
      rw [h_inv]
      exact inv_mem (Subgroup.mem_zpowers x)
    · right; right
      refine ⟨?_, ?_⟩
      · ext
        · exact congrArg Prod.fst hxw
        · exact congrArg Prod.snd hxw
      · ext
        · exact congrArg Prod.fst hy2
        · exact congrArg Prod.snd hy2
  constructor
  · rw [SimpleGraph.isCograph_iff_forall_four]
    intro a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
    have hac_ne : a ≠ c := fun h ↦ by subst h; exact hnad hcd
    have hbd_ne : b ≠ d := fun h ↦ by subst h; exact hnad hab
    have had_ne : a ≠ d := fun h ↦ by subst h; exact hnac ((Group.powerGraph G).adj_symm hcd)
    have ha1 : a ≠ 1 := by
      rintro rfl
      exact hnad (Group.powerGraph_adj_one_left.mpr had_ne.symm)
    have hb1 : b ≠ 1 := by
      rintro rfl
      exact hnbd (Group.powerGraph_adj_one_left.mpr hbd_ne.symm)
    have hc1 : c ≠ 1 := by
      rintro rfl
      exact hnac (Group.powerGraph_adj_one_right.mpr hac_ne)
    have hd1 : d ≠ 1 := by
      rintro rfl
      exact hnad (Group.powerGraph_adj_one_right.mpr had_ne)
    have hnot_eq_bc : Subgroup.zpowers b ≠ Subgroup.zpowers c := by
      intro heq
      rw [Group.powerGraph_adj] at hab
      apply hnac
      rw [Group.powerGraph_adj]
      rcases hab.2 with hab' | hba'
      · exact ⟨hac_ne, Or.inl (heq ▸ hab')⟩
      · have hcb : c ∈ Subgroup.zpowers b := heq ▸ Subgroup.mem_zpowers c
        exact ⟨hac_ne, Or.inr (Subgroup.zpowers_le.mpr hba' hcb)⟩
    rw [Group.powerGraph_adj] at hbc
    rcases hbc.2 with hbc' | hcb'
    · rcases mem_cases hbc' with rfl | hcb_back | ⟨rfl, hc2⟩
      · exact hb1 rfl
      · exact hnot_eq_bc (le_antisymm (Subgroup.zpowers_le.mpr hbc')
          (Subgroup.zpowers_le.mpr hcb_back))
      · rw [Group.powerGraph_adj] at hcd
        rcases hcd.2 with hcd' | hdc'
        · exact hnbd ⟨hbd_ne, Or.inl (Subgroup.zpowers_le.mpr hcd'
            (hc2 ▸ Subgroup.npow_mem_zpowers c 2))⟩
        · rcases mem_cases hdc' with rfl | hcd_back | ⟨rfl, -⟩
          · exact hd1 rfl
          · exact hnbd ⟨hbd_ne, Or.inl (Subgroup.zpowers_le.mpr hcd_back
              (hc2 ▸ Subgroup.npow_mem_zpowers c 2))⟩
          · exact hbd_ne rfl
    · rcases mem_cases hcb' with rfl | hbc_back | ⟨rfl, hb2⟩
      · exact hc1 rfl
      · exact hnot_eq_bc (le_antisymm (Subgroup.zpowers_le.mpr hbc_back)
          (Subgroup.zpowers_le.mpr hcb'))
      · rw [Group.powerGraph_adj] at hab
        rcases hab.2 with hab' | hba'
        · rcases mem_cases hab' with rfl | hba_back | ⟨rfl, -⟩
          · exact ha1 rfl
          · exact hnac ⟨hac_ne, Or.inr (Subgroup.zpowers_le.mpr hba_back
              (hb2 ▸ Subgroup.npow_mem_zpowers b 2))⟩
          · exact hac_ne rfl
        · exact hnac ⟨hac_ne, Or.inr (Subgroup.zpowers_le.mpr hba'
            (hb2 ▸ Subgroup.npow_mem_zpowers b 2))⟩
  · let u : G := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
    let v : G := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
    let w : G := (Multiplicative.ofAdd 2, Multiplicative.ofAdd 0)
    have hu2 : u ^ 2 = w := by decide
    have hv2 : v ^ 2 = w := by decide
    have hw1 : w ≠ 1 := by decide
    have hinf : Subgroup.zpowers u ⊓ Subgroup.zpowers v ≠ ⊥ := by
      intro hbot
      have hmem : w ∈ Subgroup.zpowers u ⊓ Subgroup.zpowers v :=
        ⟨hu2 ▸ Subgroup.npow_mem_zpowers u 2, hv2 ▸ Subgroup.npow_mem_zpowers v 2⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hw1 hmem
    have hunv : u ∉ Subgroup.zpowers v := by
      rw [mem_zpowers_zmod4_prod_zmod2_iff]
      decide
    have hvnu : v ∉ Subgroup.zpowers u := by
      rw [mem_zpowers_zmod4_prod_zmod2_iff]
      decide
    exact ⟨⟨u, mem_diffGraphVertex_iff_exists_adj.mpr
      ⟨v, undeletedDiffGraph_adj.mpr ⟨hinf, hunv, hvnu⟩⟩⟩⟩

end WhenEmpty

end Papers.arxiv_2509_03919

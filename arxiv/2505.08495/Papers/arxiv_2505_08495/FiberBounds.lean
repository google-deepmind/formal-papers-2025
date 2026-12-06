module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ka Hin Leung, Ran Tao, Daohua Wang, Tao
   Zhang, "On lattice tilings of $\mathbb{Z}^n$ by limited magnitude error balls
   $\mathcal{B}(n,2,k_{1},k_{2})$ with $k_1>k_2$", arXiv:2505.08495,
   https://arxiv.org/abs/2505.08495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2505_08495.PowerDisjointness
public import Papers.arxiv_2505_08495.SylowRankBound

/-!
# Elementary `p`-Subgroup Fiber Bounds for `𝓑(n, 2, k₁, k₂)` Lattice Tilings

This module proves Section 2, Lemma 2.9 of `arXiv:2505.08495v1` under standard
Lean axioms: upper bounds on the maximum fiber cardinality `C = maxFiberCard T (k₁ + k₂ + 1)` and
on `ψ(m, 0) = psiOne T m` for composite `m ∈ [k₁ + k₂ + 1, 2k₁]`.

## Main declarations

* `Papers.arxiv_2505_08495.fiberCardSet`, `Papers.arxiv_2505_08495.fiberCardSet_def`,
  `Papers.arxiv_2505_08495.fiberCardSet_bddAbove`,
  `Papers.arxiv_2505_08495.maxFiberCard_le_of_forall`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.maxFiberCard_le`: Section 2, Lemma 2.9(a).
* `Papers.arxiv_2505_08495.IsBallTilingSet.psiOne_le`: Section 2, Lemma 2.9(b).

## Source correspondence

* Section 2, `\label{lem8}` (`L305–316`): `maxFiberCard_le`, `psiOne_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08495

section Fibers

/-- The set of fiber sizes `|{x ∈ T | g^m = x^m}|` as `g` ranges over `T`. -/
noncomputable def fiberCardSet {G : Type*} [Group G] (T : Set G) (m : ℤ) : Set ℕ :=
  Set.range fun g : T ↦ {x ∈ T | g.1 ^ m = x ^ m}.ncard

/-- Unfolding identity for `fiberCardSet`. -/
theorem fiberCardSet_def {G : Type*} [Group G] (T : Set G) (m : ℤ) :
    fiberCardSet T m = Set.range fun g : T ↦ {x ∈ T | g.1 ^ m = x ^ m}.ncard := rfl

/-- For a finite set `T`, `fiberCardSet T m` is bounded above by `T.ncard`. -/
theorem fiberCardSet_bddAbove {G : Type*} [Group G] {T : Set G} (hT : T.Finite) (m : ℤ) :
    BddAbove (fiberCardSet T m) :=
  ⟨T.ncard, by rintro _ ⟨g, rfl⟩; exact Set.ncard_le_ncard (fun _ hx ↦ hx.1) hT⟩

/-- Pointwise upper bound principle for `maxFiberCard T m`. -/
theorem maxFiberCard_le_of_forall {G : Type*} [Group G] {T : Set G} (m : ℤ) {B : ℕ}
    (hB : ∀ g ∈ T, {x ∈ T | g ^ m = x ^ m}.ncard ≤ B) : maxFiberCard T m ≤ B := by
  rw [maxFiberCard_def, ← fiberCardSet_def]
  rcases Set.eq_empty_or_nonempty T with rfl | ⟨g₀, hg₀⟩
  · have hemp : fiberCardSet (∅ : Set G) m = ∅ := by ext x; simp [fiberCardSet_def]
    rw [hemp, csSup_empty]; exact Nat.zero_le B
  · rw [fiberCardSet_def]
    refine csSup_le ⟨_, ⟨⟨g₀, hg₀⟩, rfl⟩⟩ ?_; rintro _ ⟨⟨g, hg⟩, rfl⟩; exact hB g hg

end Fibers

/-! ### 3. Auxiliary `p`-core cardinality inequality and combinatorial helpers -/

namespace IsBallTilingSet

section Helpers

variable {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G}

private theorem exists_two_mul_choose_two (n : ℕ) :
    ∃ v, n * (n - 1) = 2 * v ∧ n.choose 2 = v := by
  rcases Nat.even_mul_pred_self n |>.two_dvd with ⟨v, hv⟩
  exact ⟨v, hv, by rw [Nat.choose_two_right, hv, Nat.mul_div_cancel_left _ (by decide)]⟩

private theorem ncard_biUnion_finset_le {α β : Type*}
    (s : Finset α) (f : α → Set β) : (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x by ext y; simp, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private theorem ncard_biUnion_finset {α β : Type*} [Finite β]
    (s : Finset α) (f : α → Set β) (hdisj : (s : Set α).PairwiseDisjoint f) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hd : Disjoint (f a) (⋃ x ∈ s, f x) := by
      rw [Set.disjoint_left]; rintro y hya hyu; simp only [Set.mem_iUnion] at hyu
      obtain ⟨b, hbs, hyb⟩ := hyu
      exact Set.disjoint_left.mp (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hbs)) (fun hEq ↦ ha (hEq ▸ hbs))) hya hyb
    rw [show (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x by ext y; simp,
      Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
      Finset.sum_insert ha, ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private theorem choose_two_le_of_diag_pow_mem (h : IsBallTilingSet k₁ k₂ T) {A S : Set G}
    {α : ℤ} (hα : α ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (t : A → G) (htT : ∀ a : A, t a ∈ T) (ht_inj : Function.Injective t)
    (hmem : ∀ a b : A, a ≠ b → (t a) ^ α * (t b) ^ α ∈ S) :
    A.ncard.choose 2 ≤ S.ncard := by
  classical
  have := h.finite_group; let Bt := (Set.toFinite (Set.range t)).toFinset
  have hBt_card : Bt.card = A.ncard := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), Set.ncard_range_of_injective ht_inj,
      Nat.card_coe_set_eq]
  have hBt_mem : ∀ x ∈ Bt, ∃ a : A, t a = x :=
    fun _ hx ↦ Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hx)
  let φ : G × G → G := fun q ↦ q.1 ^ α * q.2 ^ α; let FS := (Set.toFinite S).toFinset
  have hsub : Bt.offDiag ⊆ FS.biUnion fun y ↦ Bt.offDiag.filter fun q ↦ φ q = y := by
    intro q hq; rcases q with ⟨q1, q2⟩; obtain ⟨hq1, hq2, hne⟩ := Finset.mem_offDiag.mp hq
    obtain ⟨a, rfl⟩ := hBt_mem q1 hq1; obtain ⟨b, rfl⟩ := hBt_mem q2 hq2
    exact Finset.mem_biUnion.mpr ⟨φ (t a, t b), (Set.Finite.mem_toFinset _).mpr
      (hmem a b (fun hEq ↦ hne (congr_arg t hEq))), Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  have hfib : ∀ y ∈ FS, (Bt.offDiag.filter fun q ↦ φ q = y).card ≤ 2 := by
    intro y _; rcases (Bt.offDiag.filter fun q ↦ φ q = y).eq_empty_or_nonempty with hemp | ⟨q₀, hq₀⟩
    · simp [hemp]
    · rcases q₀ with ⟨q₀1, q₀2⟩; obtain ⟨hq₀', hy₀⟩ := Finset.mem_filter.mp hq₀
      obtain ⟨hq₀1, hq₀2, hne₀⟩ := Finset.mem_offDiag.mp hq₀'
      obtain ⟨a₀, rfl⟩ := hBt_mem q₀1 hq₀1; obtain ⟨b₀, rfl⟩ := hBt_mem q₀2 hq₀2
      refine (Finset.card_le_card (t := ({(t a₀, t b₀), (t b₀, t a₀)} : Finset (G × G))) ?_).trans
        Finset.card_le_two
      intro q hq; rcases q with ⟨q1, q2⟩; obtain ⟨hq', hy⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2, hne⟩ := Finset.mem_offDiag.mp hq'
      obtain ⟨a, rfl⟩ := hBt_mem q1 hq1; obtain ⟨b, rfl⟩ := hBt_mem q2 hq2
      have hset := h.pairPowerSet_inj_unordered hα (htT a) (htT b) (htT a₀) (htT b₀) hne hne₀
        (hy.trans hy₀.symm)
      have hm1 : t a ∈ ({t a₀, t b₀} : Set G) := by rw [← hset]; simp
      have hm2 : t b ∈ ({t a₀, t b₀} : Set G) := by rw [← hset]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
      · exact absurd (h1.trans h2.symm) hne
  have hle2 : Bt.offDiag.card ≤ 2 * S.ncard :=
    ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ((Finset.sum_le_sum hfib).trans
      (by rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card S (Set.toFinite S),
        mul_comm]))
  rw [Finset.offDiag_card, ← Nat.mul_sub_one, hBt_card] at hle2
  obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two A.ncard; omega

private theorem mul_pred_le_of_off_pow_mem (h : IsBallTilingSet k₁ k₂ T) {A S : Set G}
    {α β : ℤ} (hα : α ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hβ : β ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hαβ : α ≠ β)
    (t : A → G) (htT : ∀ a : A, t a ∈ T) (ht_inj : Function.Injective t)
    (hmem : ∀ a b : A, a ≠ b → (t a) ^ α * (t b) ^ β ∈ S) :
    A.ncard * (A.ncard - 1) ≤ S.ncard := by
  classical
  have := h.finite_group; let Bt := (Set.toFinite (Set.range t)).toFinset
  have hBt_card : Bt.card = A.ncard := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), Set.ncard_range_of_injective ht_inj,
      Nat.card_coe_set_eq]
  have hBt_mem : ∀ x ∈ Bt, ∃ a : A, t a = x :=
    fun _ hx ↦ Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hx)
  let φ : G × G → G := fun q ↦ q.1 ^ α * q.2 ^ β
  have hinj : Set.InjOn φ (Bt.offDiag : Set (G × G)) := by
    rintro ⟨q11, q12⟩ hq₁ ⟨q21, q22⟩ hq₂ heq
    obtain ⟨hq11, hq12, hne1⟩ := Finset.mem_offDiag.mp hq₁
    obtain ⟨hq21, hq22, hne2⟩ := Finset.mem_offDiag.mp hq₂
    obtain ⟨a₁, rfl⟩ := hBt_mem q11 hq11; obtain ⟨b₁, rfl⟩ := hBt_mem q12 hq12
    obtain ⟨a₂, rfl⟩ := hBt_mem q21 hq21; obtain ⟨b₂, rfl⟩ := hBt_mem q22 hq22
    obtain ⟨he1, he2⟩ := h.pairPowerSet_inj_of_ne hα hβ hαβ
      (htT a₁) (htT b₁) (htT a₂) (htT b₂) hne1 hne2 heq
    exact Prod.ext he1 he2
  have hsub : φ '' (Bt.offDiag : Set (G × G)) ⊆ S := by
    rintro _ ⟨⟨q1, q2⟩, hq, rfl⟩; obtain ⟨hq1, hq2, hne⟩ := Finset.mem_offDiag.mp hq
    obtain ⟨a, rfl⟩ := hBt_mem q1 hq1; obtain ⟨b, rfl⟩ := hBt_mem q2 hq2
    exact hmem a b (fun hEq ↦ hne (congr_arg t hEq))
  rw [← hBt_card, Nat.mul_sub_one, ← Finset.offDiag_card, ← Set.ncard_coe_finset,
    ← hinj.ncard_image]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

private theorem card_scaled_ball_inter_le (h : IsBallTilingSet k₁ k₂ T) (K : Set G)
    (J : Finset ℤ) (c : ℤ) (hc : 0 < c)
    (hJ : ∀ j ∈ J, j * c ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (h1K : (1 : G) ∈ K)
    {N1 N2d N2o : ℕ}
    (hS1 : ∀ j ∈ J, N1 ≤ (K ∩ powerSet T (j * c)).ncard)
    (hS2_diag : ∀ j ∈ J, N2d ≤ (K ∩ pairPowerSet T (j * c) (j * c)).ncard)
    (hS2_off : ∀ i ∈ J, ∀ j ∈ J, i < j → N2o ≤ (K ∩ pairPowerSet T (i * c) (j * c)).ncard)
    (h2 : 2 * N2d = N2o) :
    1 + J.card * N1 + J.card ^ 2 * N2d ≤ K.ncard := by
  classical
  have := h.finite_group
  have hc0 : c ≠ 0 := hc.ne'
  let P1 : ℤ → Set G := fun j ↦ K ∩ powerSet T (j * c)
  let P2 : ℤ → Set G := fun j ↦ K ∩ pairPowerSet T (j * c) (j * c)
  let Joff := J.offDiag.filter fun q : ℤ × ℤ ↦ q.1 < q.2
  let P3 : ℤ × ℤ → Set G := fun q ↦ K ∩ pairPowerSet T (q.1 * c) (q.2 * c)
  have hmul_le : ∀ {a b : ℤ}, a ≤ b → a * c ≤ b * c :=
    fun hab ↦ mul_le_mul_of_nonneg_right hab hc.le
  have hJoff_card : 2 * Joff.card = J.card * (J.card - 1) := by
    have hunion : J.offDiag = Joff ∪ Joff.image Prod.swap := by
      ext q; simp only [Joff, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk]
      constructor
      · rintro ⟨h1, h2, hne⟩; rcases lt_trichotomy q.1 q.2 with hlt | heq | hgt
        · exact Or.inl ⟨⟨h1, h2, hne⟩, hlt⟩
        · exact absurd heq hne
        · exact Or.inr ⟨q.2, q.1, ⟨⟨h2, h1, hne.symm⟩, hgt⟩, Prod.ext rfl rfl⟩
      · rintro (⟨h1, _⟩ | ⟨a, b, ⟨⟨h1, h2, hne⟩, _⟩, rfl, rfl⟩)
        · exact h1
        · exact ⟨h2, h1, hne.symm⟩
    have hdisj : Disjoint Joff (Joff.image Prod.swap) := by
      rw [Finset.disjoint_left]; intro q hq1 hq2
      obtain ⟨_, _, hq2', rfl, rfl⟩ := by simpa [Prod.swap] using Finset.mem_image.mp hq2
      have := (Finset.mem_filter.mp hq1).2; have := (Finset.mem_filter.mp hq2').2; omega
    have hcard := congr_arg Finset.card hunion
    rw [Finset.offDiag_card, ← Nat.mul_sub_one, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Prod.swap_injective] at hcard; omega
  let U1 := ⋃ j ∈ J, P1 j; let U2 := ⋃ j ∈ J, P2 j; let U3 := ⋃ q ∈ Joff, P3 q
  have hU1 : J.card * N1 ≤ U1.ncard := by
    rw [ncard_biUnion_finset J P1 fun i hi j hj hij ↦ Set.disjoint_left.mpr fun _ hx1 hx2 ↦
      Set.disjoint_left.mp (h.disjoint_powerSet (hJ i hi) (hJ j hj)
        (fun hEq ↦ hij (mul_right_cancel₀ hc0 hEq))) hx1.2 hx2.2]
    calc J.card * N1 = ∑ _j ∈ J, N1 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ J, (P1 j).ncard := Finset.sum_le_sum hS1
  have hU2 : J.card * N2d ≤ U2.ncard := by
    rw [ncard_biUnion_finset J P2 fun i hi j hj hij ↦ Set.disjoint_left.mpr fun _ hx1 hx2 ↦
      Set.disjoint_left.mp (h.disjoint_pairPowerSet (hJ i hi) (hJ i hi) le_rfl (hJ j hj) (hJ j hj)
        le_rfl (fun hEq ↦ hij (mul_right_cancel₀ hc0 (congr_arg Prod.fst hEq)))) hx1.2 hx2.2]
    calc J.card * N2d = ∑ _j ∈ J, N2d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ J, (P2 j).ncard := Finset.sum_le_sum hS2_diag
  have hU3 : Joff.card * N2o ≤ U3.ncard := by
    rw [ncard_biUnion_finset Joff P3 fun q₁ hq₁ q₂ hq₂ hne ↦ by
      simp only [Joff, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hq₁ hq₂
      refine Set.disjoint_left.mpr fun _ hx1 hx2 ↦ ?_
      have hp_ne : (q₁.1 * c, q₁.2 * c) ≠ (q₂.1 * c, q₂.2 * c) := fun hEq ↦
        hne (Prod.ext (mul_right_cancel₀ hc0 (congr_arg Prod.fst hEq))
          (mul_right_cancel₀ hc0 (congr_arg Prod.snd hEq)))
      exact Set.disjoint_left.mp (h.disjoint_pairPowerSet (hJ q₁.1 hq₁.1.1) (hJ q₁.2 hq₁.1.2.1)
        (hmul_le hq₁.2.le) (hJ q₂.1 hq₂.1.1) (hJ q₂.2 hq₂.1.2.1) (hmul_le hq₂.2.le) hp_ne)
        hx1.2 hx2.2]
    rw [← smul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun q hq ↦ ?_
    simp only [Joff, Finset.mem_filter, Finset.mem_offDiag] at hq
    exact hS2_off q.1 hq.1.1 q.2 hq.1.2.1 hq.2
  have hd1 : Disjoint ({1} : Set G) U1 := by
    rw [Set.disjoint_singleton_left, Set.mem_iUnion]; rintro ⟨j, hj⟩; rw [Set.mem_iUnion] at hj
    exact h.one_notMem_powerSet (hJ j hj.1) hj.2.2
  have hd2 : Disjoint (({1} : Set G) ∪ U1) U2 := by
    rw [Set.disjoint_left]; rintro x (rfl | hx1) hx2
    · simp only [U2, Set.mem_iUnion] at hx2; obtain ⟨j, hj, hx⟩ := hx2
      exact h.one_notMem_pairPowerSet (hJ j hj) (hJ j hj) hx.2
    · simp only [U1, U2, Set.mem_iUnion] at hx1 hx2
      obtain ⟨l, hl, hxl⟩ := hx1; obtain ⟨j, hj, hxj⟩ := hx2
      exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet (hJ l hl) (hJ j hj) (hJ j hj))
        hxl.2 hxj.2
  have hd3 : Disjoint (({1} : Set G) ∪ U1 ∪ U2) U3 := by
    rw [Set.disjoint_left]; rintro x ((rfl | hx1) | hx2) hx3
    · simp only [U3, Joff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_offDiag] at hx3
      obtain ⟨q, ⟨⟨hq1, hq2, _⟩, _⟩, hx⟩ := hx3
      exact h.one_notMem_pairPowerSet (hJ q.1 hq1) (hJ q.2 hq2) hx.2
    · simp only [U1, U3, Joff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_offDiag] at hx1 hx3
      obtain ⟨l, hl, hxl⟩ := hx1; obtain ⟨q, ⟨⟨hq1, hq2, _⟩, _⟩, hxq⟩ := hx3
      exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet (hJ l hl) (hJ q.1 hq1)
        (hJ q.2 hq2)) hxl.2 hxq.2
    · simp only [U2, U3, Joff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_offDiag] at hx2 hx3
      obtain ⟨j, hj, hxj⟩ := hx2; obtain ⟨q, ⟨⟨hq1, hq2, _⟩, hlt⟩, hxq⟩ := hx3
      have hp_ne : (j * c, j * c) ≠ (q.1 * c, q.2 * c) := fun hEq ↦
        hlt.ne ((mul_right_cancel₀ hc0 (congr_arg Prod.fst hEq)).symm.trans
          (mul_right_cancel₀ hc0 (congr_arg Prod.snd hEq)))
      exact Set.disjoint_left.mp (h.disjoint_pairPowerSet (hJ j hj) (hJ j hj) le_rfl
        (hJ q.1 hq1) (hJ q.2 hq2) (hmul_le hlt.le) hp_ne) hxj.2 hxq.2
  have hsubK : ({1} : Set G) ∪ U1 ∪ U2 ∪ U3 ⊆ K := by
    rintro x (((rfl | hx1) | hx2) | hx3)
    · exact h1K
    · simp only [U1, Set.mem_iUnion] at hx1; obtain ⟨_, _, hx⟩ := hx1; exact hx.1
    · simp only [U2, Set.mem_iUnion] at hx2; obtain ⟨_, _, hx⟩ := hx2; exact hx.1
    · simp only [U3, Set.mem_iUnion] at hx3; obtain ⟨_, _, hx⟩ := hx3; exact hx.1
  have hall : 1 + U1.ncard + U2.ncard + U3.ncard ≤ K.ncard := by
    rw [← Set.ncard_singleton (1 : G),
      ← Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
      ← Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
      ← Set.ncard_union_eq hd3 (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard hsubK (Set.toFinite _)
  have hsq : J.card * N2d + Joff.card * N2o = J.card ^ 2 * N2d := by
    calc J.card * N2d + Joff.card * N2o = (J.card + 2 * Joff.card) * N2d := by rw [← h2]; ring
      _ = (J.card + J.card * (J.card - 1)) * N2d := by rw [hJoff_card]
      _ = J.card ^ 2 * N2d := by
          rcases J.card with _ | n
          · simp
          · rw [Nat.add_sub_cancel]; ring
  omega


end Helpers

/-! ### 4. Elementary `p`-subgroup fiber bounds (Section 2, Lemma 2.9) -/

private def kerPowEquivTorsionBy (G : Type*) [CommGroup G] (p : ℕ) :
    MonoidHom.ker (powMonoidHom p : G →* G) ≃ AddSubgroup.torsionBy (Additive G) (p : ℤ) where
  toFun x := ⟨Additive.ofMul x.1, AddSubgroup.torsionBy.nsmul_iff.mpr <|
    congrArg Additive.ofMul (MonoidHom.mem_ker.mp x.2)⟩
  invFun y := ⟨Additive.toMul y.1, MonoidHom.mem_ker.mpr <|
    congrArg Additive.toMul (AddSubgroup.torsionBy.nsmul_iff.mp y.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem natCard_ker_powMonoidHom_eq (G : Type*) [CommGroup G] [Finite G]
    (p : ℕ) (hp : p.Prime) :
    Nat.card (MonoidHom.ker (powMonoidHom p : G →* G)) = p ^ AddCommGroup.pRank (Additive G) p := by
  have : Finite (Additive G) := Finite.of_equiv G Additive.ofMul
  rw [Nat.card_congr (kerPowEquivTorsionBy G p),
    AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp]

section FiberBounds

variable {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G}

private theorem minFac_div_props (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ < k₁) {m : ℕ}
    (hm_comp : ¬ m.Prime) (hm_lo : k₁ + k₂ + 1 ≤ m) (hm_hi : m ≤ 2 * k₁) :
    let p := m.minFac; let ℓ := m / p
    p.Prime ∧ p ∣ m ∧ p * ℓ = m ∧ p ≤ ℓ ∧ ℓ ≤ k₁ ∧ ¬ (k₁ = 13 ∧ k₂ = 6 ∧ p = 7) ∧
      ∀ [Fact p.Prime], AddCommGroup.pRank (Additive G) p ≤ if k₁ + k₂ = 3 then 3 else 2 := by
  have hm_ge : 4 ≤ m := by
    rcases lt_trichotomy m 2 with hlt | rfl | hgt
    · omega
    · exact absurd Nat.prime_two hm_comp
    · rcases eq_or_ne m 3 with rfl | hne3
      · exact absurd Nat.prime_three hm_comp
      · omega
  have hp_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  let p := m.minFac; let ℓ := m / p
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  have hm_fac : p * ℓ = m := Nat.mul_div_cancel' hp_dvd
  have hℓ_ge_p : p ≤ ℓ := by
    by_contra hlt
    have hℓ_pos : 0 < ℓ := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
    have hℓ_ne1 : ℓ ≠ 1 := fun hℓ1 ↦ by
      have hm_p : m = p := by rw [← hm_fac, hℓ1, mul_one]
      exact hm_comp (hm_p ▸ hp_prime)
    have hmin : p ≤ ℓ.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
      ((Nat.minFac_dvd ℓ).trans ⟨p, by linarith⟩)
    have := Nat.minFac_le hℓ_pos; omega
  have hℓ_le_k₁ : ℓ ≤ k₁ := by have := hp_prime.two_le; nlinarith only [hm_fac, hm_hi, this]
  have hne13 : ¬ (k₁ = 13 ∧ k₂ = 6 ∧ p = 7) := by
    rintro ⟨rfl, rfl, hp7⟩; nlinarith only [hm_fac, hℓ_ge_p, hm_hi, hp7]
  exact ⟨hp_prime, hp_dvd, hm_fac, hℓ_ge_p, hℓ_le_k₁, hne13,
    fun {_} ↦ h.pRank_le hk hp_prime.two_le (hℓ_ge_p.trans hℓ_le_k₁)⟩

private theorem div_add_div_eq_pred {k₁ k₂ p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : 2 ≤ p)
    (hfac : p * ℓ = k₁ + k₂ + 1) : k₁ / ℓ + k₂ / ℓ = p - 1 := by
  have h1 : k₁ = ℓ * (k₁ / ℓ) + k₁ % ℓ := (Nat.div_add_mod k₁ ℓ).symm
  have h2 : k₂ = ℓ * (k₂ / ℓ) + k₂ % ℓ := (Nat.div_add_mod k₂ ℓ).symm
  have hr1 : k₁ % ℓ < ℓ := Nat.mod_lt k₁ hℓ
  have hr2 : k₂ % ℓ < ℓ := Nat.mod_lt k₂ hℓ
  have hdist : ℓ * (k₁ / ℓ + k₂ / ℓ) = ℓ * (k₁ / ℓ) + ℓ * (k₂ / ℓ) := Nat.mul_add _ _ _
  have hsum : ℓ * p = ℓ * (k₁ / ℓ + k₂ / ℓ) + (k₁ % ℓ + k₂ % ℓ + 1) := by
    linarith only [h1, h2, hfac, hdist, Nat.mul_comm p ℓ]
  have hlt : k₁ / ℓ + k₂ / ℓ < p := by
    by_contra hge
    have hle := Nat.mul_le_mul_left ℓ (Nat.not_lt.mp hge)
    omega
  have hgt : p - 2 < k₁ / ℓ + k₂ / ℓ := by
    by_contra hle
    have hm1 := Nat.mul_le_mul_left ℓ (show k₁ / ℓ + k₂ / ℓ + 2 ≤ p by omega)
    rw [Nat.mul_add, mul_two] at hm1
    omega
  omega

private theorem mul_mem_puncturedIcc_div {k₁ k₂ ℓ : ℕ} (hℓ : 0 < ℓ) {j : ℤ}
    (hj : j ∈ puncturedIcc (-((k₂ / ℓ : ℕ) : ℤ)) ((k₁ / ℓ : ℕ) : ℤ)) :
    j * (ℓ : ℤ) ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by
  rw [mem_puncturedIcc] at hj ⊢
  have h1 : (ℓ : ℤ) * (k₁ / ℓ : ℕ) ≤ k₁ := by exact_mod_cast Nat.mul_div_le k₁ ℓ
  have h2 : (ℓ : ℤ) * (k₂ / ℓ : ℕ) ≤ k₂ := by exact_mod_cast Nat.mul_div_le k₂ ℓ
  have hℓ0 : (0 : ℤ) ≤ (ℓ : ℤ) := Int.natCast_nonneg ℓ
  refine ⟨by nlinarith only [hj.1, h2, hℓ0], by nlinarith only [hj.2.1, h1, hℓ0],
    mul_ne_zero hj.2.2 (Int.ofNat_ne_zero.mpr hℓ.ne')⟩

private theorem fiber_coset_bound_odd (h : IsBallTilingSet k₁ k₂ T) {m : ℕ}
    (hm_comp : ¬ m.Prime) (hm_eq : m = k₁ + k₂ + 1) (hk : k₂ < k₁) (u : G)
    (hs5 : 5 ≤ k₁ + k₂) (hp3 : 3 ≤ m.minFac) :
    let p := m.minFac; let ℓ := m / p; let H := MonoidHom.ker (powMonoidHom p : G →* G)
    let A := {a : G | a ∈ H ∧ u * a ∈ powerSet T (ℓ : ℤ)}
    (p - 2) * A.ncard * (A.ncard - 1) ≤ 2 * p ^ 2 := by
  dsimp only
  have := h.finite_group
  obtain ⟨hp_prime, _, hm_fac, hℓ_ge_p, _, _, hrank_fn⟩ :=
    minFac_div_props h hk hm_comp (by omega) (by omega)
  have : Fact m.minFac.Prime := ⟨hp_prime⟩
  set p := m.minFac; set ℓ := m / p; have hrank := hrank_fn
  have hℓ_pos : 0 < ℓ := by linarith only [hℓ_ge_p, hp_prime.two_le]
  set H := MonoidHom.ker (powMonoidHom p : G →* G)
  have hHp2 : Nat.card H ≤ p ^ 2 := by
    rw [natCard_ker_powMonoidHom_eq G p hp_prime]
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq (by omega))] at hrank
    exact Nat.pow_le_pow_right hp_prime.pos hrank
  set A : Set G := {a : G | a ∈ H ∧ u * a ∈ powerSet T (ℓ : ℤ)}
  choose t htT hteq using (fun a : A ↦ a.2.2); dsimp only at hteq
  have ht_inj : Function.Injective t := fun a₁ a₂ heq ↦ by
    have h1 := hteq a₁; rw [heq, hteq a₂] at h1; exact Subtype.ext (mul_left_cancel h1.symm)
  let q₁ := k₁ / ℓ; let q₂ := k₂ / ℓ
  have hq_sum : q₁ + q₂ = p - 1 := div_add_div_eq_pred hℓ_pos hp_prime.two_le (hm_fac.trans hm_eq)
  let J := puncturedIcc (-(q₂ : ℤ)) (q₁ : ℤ)
  have hJ_mul : ∀ j ∈ J, j * (ℓ : ℤ) ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) :=
    fun _ hj ↦ mul_mem_puncturedIcc_div hℓ_pos hj
  let cosetH : Set G := (fun x : G ↦ u ^ ((q₁ : ℤ) - (q₂ : ℤ)) * x) '' (H : Set G)
  have hcoset_card : cosetH.ncard = Nat.card H :=
    (Set.ncard_image_of_injective _ (mul_right_injective _)).trans
      (Nat.card_coe_set_eq (H : Set G))
  have hpair_step : ∀ (α β : ℤ), α + β = (q₁ : ℤ) - (q₂ : ℤ) →
      ∀ a b : A, (t a) ^ (α * (ℓ : ℤ)) * (t b) ^ (β * (ℓ : ℤ)) ∈ cosetH := by
    intro α β hab_sum a b
    refine ⟨a.1 ^ α * b.1 ^ β, H.mul_mem (H.zpow_mem a.2.1 α) (H.zpow_mem b.2.1 β), ?_⟩
    rw [mul_comm α, zpow_mul, hteq a, mul_comm β, zpow_mul, hteq b,
      mul_zpow, mul_zpow, ← hab_sum, zpow_add]; exact mul_mul_mul_comm _ _ _ _
  obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two A.ncard
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two (by omega))
  let Jlt := J.filter fun α : ℤ ↦ α < (q₁ : ℤ) - (q₂ : ℤ) - α ∧ (q₁ : ℤ) - (q₂ : ℤ) - α ∈ J
  let slice : ℤ → Set G := fun α ↦
    cosetH ∩ pairPowerSet T (α * (ℓ : ℤ)) (((q₁ : ℤ) - (q₂ : ℤ) - α) * (ℓ : ℤ))
  have hslice_card : ∀ α ∈ Jlt, A.ncard * (A.ncard - 1) ≤ (slice α).ncard := by
    intro α hα; simp only [Jlt, Finset.mem_filter] at hα
    exact mul_pred_le_of_off_pow_mem h (hJ_mul α hα.1) (hJ_mul _ hα.2.2)
      (by nlinarith only [hα.2.1, hℓ_ge_p, hp3]) t htT ht_inj fun a b hab ↦
        ⟨hpair_step α _ (by ring) a b, t a, htT a, t b, htT b, fun hEq ↦ hab (ht_inj hEq), rfl⟩
  have hslice_disj : (Jlt : Set ℤ).PairwiseDisjoint slice := by
    intro α₁ hα₁ α₂ hα₂ hne; simp only [Jlt, Finset.mem_coe, Finset.mem_filter] at hα₁ hα₂
    refine Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
    have hp_ne : (α₁ * (ℓ : ℤ), ((q₁ : ℤ) - (q₂ : ℤ) - α₁) * (ℓ : ℤ)) ≠
        (α₂ * (ℓ : ℤ), ((q₁ : ℤ) - (q₂ : ℤ) - α₂) * (ℓ : ℤ)) := fun hEq ↦
      hne (mul_right_cancel₀ (by omega : (ℓ : ℤ) ≠ 0) (congr_arg Prod.fst hEq))
    exact Set.disjoint_left.mp (h.disjoint_pairPowerSet (hJ_mul α₁ hα₁.1) (hJ_mul _ hα₁.2.2)
      (by nlinarith only [hα₁.2.1, hℓ_ge_p, hp3]) (hJ_mul α₂ hα₂.1) (hJ_mul _ hα₂.2.2)
      (by nlinarith only [hα₂.2.1, hℓ_ge_p, hp3]) hp_ne) hx₁.2 hx₂.2
  have hJlt_le : Jlt.card * (A.ncard * (A.ncard - 1)) ≤ (⋃ α ∈ Jlt, slice α).ncard := by
    rw [ncard_biUnion_finset Jlt slice hslice_disj, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hslice_card
  by_cases hmid0 : (q₁ : ℤ) - (q₂ : ℤ) = 0
  · have hJlt_card : (p - 1) / 2 ≤ Jlt.card := by
      let S := Finset.Icc (-(q₂ : ℤ)) (-1)
      have hsubS : S ⊆ Jlt := fun α hα ↦ by
        simp only [S, Finset.mem_Icc] at hα
        simp only [Jlt, J, Finset.mem_filter, mem_puncturedIcc]; omega
      have hScard : S.card = q₂ := by rw [Int.card_Icc]; omega
      exact (by omega : (p - 1) / 2 ≤ q₂).trans (hScard ▸ Finset.card_le_card hsubS)
    have hunion_sub : (⋃ α ∈ Jlt, slice α) ⊆ cosetH := by
      rintro x hx; simp only [Set.mem_iUnion] at hx; obtain ⟨_, _, hx⟩ := hx; exact hx.1
    have hcard_le : Jlt.card * (A.ncard * (A.ncard - 1)) ≤ Nat.card H := by
      rw [← hcoset_card]; exact hJlt_le.trans (Set.ncard_le_ncard hunion_sub (Set.toFinite _))
    have h1 : (p - 1) / 2 * (A.ncard * (A.ncard - 1)) ≤ p ^ 2 :=
      (Nat.mul_le_mul_right _ hJlt_card).trans (hcard_le.trans hHp2)
    have hp_half : 2 * ((p - 1) / 2) = p - 1 := by omega
    have h1' : (p - 1) * (A.ncard * (A.ncard - 1)) ≤ 2 * p ^ 2 := by
      calc (p - 1) * (A.ncard * (A.ncard - 1)) =
          2 * ((p - 1) / 2 * (A.ncard * (A.ncard - 1))) := by
            conv_lhs => rw [← hp_half]
            rw [mul_assoc]
        _ ≤ 2 * p ^ 2 := Nat.mul_le_mul_left 2 h1
    rw [mul_assoc (p - 2)]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by decide : 1 ≤ 2) p)).trans h1'
  · let α₀ : ℤ := ((q₁ : ℤ) - (q₂ : ℤ)) / 2
    have hα₀_def : 2 * α₀ = (q₁ : ℤ) - (q₂ : ℤ) := Int.mul_ediv_cancel' (by omega)
    have hα₀_mem : α₀ ∈ J := by rw [mem_puncturedIcc]; omega
    let diagSet : Set G := cosetH ∩ pairPowerSet T (α₀ * (ℓ : ℤ)) (α₀ * (ℓ : ℤ))
    have hdiag_card : A.ncard.choose 2 ≤ diagSet.ncard :=
      choose_two_le_of_diag_pow_mem h (hJ_mul α₀ hα₀_mem) t htT ht_inj fun a b hab ↦
        ⟨hpair_step α₀ α₀ (by omega) a b, t a, htT a, t b, htT b, fun hEq ↦ hab (ht_inj hEq), rfl⟩
    have hdisj_ud : Disjoint (⋃ α ∈ Jlt, slice α) diagSet := by
      rw [Set.disjoint_left]; rintro x hx hxd
      simp only [Set.mem_iUnion] at hx; obtain ⟨α, hα, hxs⟩ := hx
      have hα' := Finset.mem_filter.mp hα
      have hp_ne : (α * (ℓ : ℤ), ((q₁ : ℤ) - (q₂ : ℤ) - α) * (ℓ : ℤ)) ≠
          (α₀ * (ℓ : ℤ), α₀ * (ℓ : ℤ)) := fun hEq ↦ by
        have := mul_right_cancel₀ (by omega : (ℓ : ℤ) ≠ 0) (congr_arg Prod.fst hEq); omega
      exact Set.disjoint_left.mp (h.disjoint_pairPowerSet (hJ_mul α hα'.1) (hJ_mul _ hα'.2.2)
        (by nlinarith only [hα'.2.1, hℓ_ge_p, hp3])
        (hJ_mul α₀ hα₀_mem) (hJ_mul α₀ hα₀_mem) le_rfl hp_ne) hxs.2 hxd.2
    have hJlt_card : (p - 3) / 2 ≤ Jlt.card := by
      let S := ((Finset.Icc (-(q₂ : ℤ)) (α₀ - 1)).erase 0).erase ((q₁ : ℤ) - (q₂ : ℤ))
      have hsubS : S ⊆ Jlt := fun α hα ↦ by
        simp only [S, Finset.mem_erase, Finset.mem_Icc] at hα
        simp only [Jlt, J, Finset.mem_filter, mem_puncturedIcc]; omega
      have hIcc : (Finset.Icc (-(q₂ : ℤ)) (α₀ - 1)).card = (p - 1) / 2 := by
        rw [Int.card_Icc]; omega
      by_cases h0 : (0 : ℤ) ∈ Finset.Icc (-(q₂ : ℤ)) (α₀ - 1)
      · have hnot2 : ((q₁ : ℤ) - (q₂ : ℤ)) ∉ (Finset.Icc (-(q₂ : ℤ)) (α₀ - 1)).erase 0 := by
          simp only [Finset.mem_erase, Finset.mem_Icc] at h0 ⊢; omega
        have hS_eq : S = (Finset.Icc (-(q₂ : ℤ)) (α₀ - 1)).erase 0 :=
          Finset.erase_eq_of_notMem hnot2
        have hc : (p - 1) / 2 - 1 ≤ S.card := by
          rw [hS_eq, ← hIcc]; exact Finset.pred_card_le_card_erase
        exact (by omega : (p - 3) / 2 ≤ S.card).trans (Finset.card_le_card hsubS)
      · have hS_eq : S = (Finset.Icc (-(q₂ : ℤ)) (α₀ - 1)).erase ((q₁ : ℤ) - (q₂ : ℤ)) := by
          simp only [S, Finset.erase_eq_of_notMem h0]
        have hc : (p - 1) / 2 - 1 ≤ S.card := by
          rw [hS_eq, ← hIcc]; exact Finset.pred_card_le_card_erase
        exact (by omega : (p - 3) / 2 ≤ S.card).trans (Finset.card_le_card hsubS)
    have hunion_sub : (⋃ α ∈ Jlt, slice α) ∪ diagSet ⊆ cosetH := by
      refine Set.union_subset ?_ (fun _ hx ↦ hx.1)
      rintro x hx; simp only [Set.mem_iUnion] at hx; obtain ⟨_, _, hx⟩ := hx; exact hx.1
    have hcard_sum : Jlt.card * (A.ncard * (A.ncard - 1)) + A.ncard.choose 2 ≤ Nat.card H := by
      calc Jlt.card * (A.ncard * (A.ncard - 1)) + A.ncard.choose 2
          ≤ (⋃ α ∈ Jlt, slice α).ncard + diagSet.ncard := Nat.add_le_add hJlt_le hdiag_card
        _ = ((⋃ α ∈ Jlt, slice α) ∪ diagSet).ncard :=
            (Set.ncard_union_eq hdisj_ud (Set.toFinite _) (Set.toFinite _)).symm
        _ ≤ cosetH.ncard := Set.ncard_le_ncard hunion_sub (Set.toFinite _)
        _ = Nat.card H := hcoset_card
    rw [hv1, hv2] at hcard_sum
    have hp_half : 2 * ((p - 3) / 2) = p - 3 := by omega
    have hmul_le : (p - 3) * v + v ≤ p ^ 2 := by
      have h0 := (Nat.add_le_add_right (Nat.mul_le_mul_right _ hJlt_card) _).trans
        (hcard_sum.trans hHp2)
      rw [← hp_half]; linarith only [h0]
    have hv_le : (p - 2) * v ≤ p ^ 2 := by
      have hrel : (p - 3) * v + v = (p - 2) * v := by
        zify [show 3 ≤ p by omega, show 2 ≤ p by omega]; ring
      linarith only [hmul_le, hrel]
    nlinarith only [hv_le, hv1, hp3]

private theorem fiber_coset_bound_of_eq (h : IsBallTilingSet k₁ k₂ T) {m : ℕ}
    (hm_comp : ¬ m.Prime) (hm_eq : m = k₁ + k₂ + 1) (hk : k₂ < k₁) (u : G) :
    let p := m.minFac; let ℓ := m / p; let H := MonoidHom.ker (powMonoidHom p : G →* G)
    let A := {a : G | a ∈ H ∧ u * a ∈ powerSet T (ℓ : ℤ)}
    (k₁ + k₂ = 3 → A.ncard ≤ 4) ∧ (5 ≤ k₁ + k₂ ∧ p = 2 → A.ncard ≤ 3) ∧
      (5 ≤ k₁ + k₂ ∧ 3 ≤ p → (p - 2) * A.ncard * (A.ncard - 1) ≤ 2 * p ^ 2) := by
  dsimp only
  have := h.finite_group
  obtain ⟨hp_prime, _, hm_fac, hℓ_ge_p, hℓ_le_k₁, _, hrank_fn⟩ :=
    minFac_div_props h hk hm_comp (by omega) (by omega)
  have : Fact m.minFac.Prime := ⟨hp_prime⟩
  set p := m.minFac; set ℓ := m / p; have hrank := hrank_fn
  have hℓ_pos : 0 < ℓ := by linarith only [hℓ_ge_p, hp_prime.two_le]
  set H := MonoidHom.ker (powMonoidHom p : G →* G)
  have hH_card : Nat.card H = p ^ AddCommGroup.pRank (Additive G) p :=
    natCard_ker_powMonoidHom_eq G p hp_prime
  set A : Set G := {a : G | a ∈ H ∧ u * a ∈ powerSet T (ℓ : ℤ)}
  choose t htT hteq using (fun a : A ↦ a.2.2); dsimp only at hteq
  have ht_inj : Function.Injective t := fun a₁ a₂ heq ↦ by
    have h1 := hteq a₁; rw [heq, hteq a₂] at h1; exact Subtype.ext (mul_left_cancel h1.symm)
  let q₁ := k₁ / ℓ; let q₂ := k₂ / ℓ
  have hq_sum : q₁ + q₂ = p - 1 := div_add_div_eq_pred hℓ_pos hp_prime.two_le (hm_fac.trans hm_eq)
  let J := puncturedIcc (-(q₂ : ℤ)) (q₁ : ℤ)
  have hJ_mul : ∀ j ∈ J, j * (ℓ : ℤ) ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) :=
    fun _ hj ↦ mul_mem_puncturedIcc_div hℓ_pos hj
  let cosetH : Set G := (fun x : G ↦ u ^ ((q₁ : ℤ) - (q₂ : ℤ)) * x) '' (H : Set G)
  have hcoset_card : cosetH.ncard = Nat.card H :=
    (Set.ncard_image_of_injective _ (mul_right_injective _)).trans
      (Nat.card_coe_set_eq (H : Set G))
  have hpair_step : ∀ (α β : ℤ), α + β = (q₁ : ℤ) - (q₂ : ℤ) →
      ∀ a b : A, (t a) ^ (α * (ℓ : ℤ)) * (t b) ^ (β * (ℓ : ℤ)) ∈ cosetH := by
    intro α β hab_sum a b
    refine ⟨a.1 ^ α * b.1 ^ β, H.mul_mem (H.zpow_mem a.2.1 α) (H.zpow_mem b.2.1 β), ?_⟩
    rw [mul_comm α, zpow_mul, hteq a, mul_comm β, zpow_mul, hteq b,
      mul_zpow, mul_zpow, ← hab_sum, zpow_add]; exact mul_mul_mul_comm _ _ _ _
  obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two A.ncard
  have hp2_diag : p = 2 → A.ncard.choose 2 ≤ Nat.card H := fun _ ↦ by
    let cosetH2 : Set G := (fun x : G ↦ u ^ (2 : ℤ) * x) '' (H : Set G)
    have hcoset2_card : cosetH2.ncard = Nat.card H :=
      (Set.ncard_image_of_injective _ (mul_right_injective _)).trans
        (Nat.card_coe_set_eq (H : Set G))
    have hq1_pos : 1 ≤ q₁ := (Nat.le_div_iff_mul_le hℓ_pos).mpr (by linarith only [hℓ_le_k₁])
    have h1J : (1 : ℤ) ∈ J := by
      rw [mem_puncturedIcc]
      exact ⟨by linarith only [hq1_pos], by exact_mod_cast hq1_pos, one_ne_zero⟩
    rw [← hcoset2_card]
    refine choose_two_le_of_diag_pow_mem h (hJ_mul 1 h1J) t htT ht_inj fun a b _ ↦ ?_
    refine ⟨a.1 * b.1, H.mul_mem a.2.1 b.2.1, ?_⟩
    rw [one_mul, hteq a, hteq b, zpow_two]
    exact mul_mul_mul_comm u u a.1 b.1
  have hH_pow : ∀ {r : ℕ}, (k₁ + k₂ = 3 → AddCommGroup.pRank (Additive G) p ≤ r) →
      (k₁ + k₂ ≠ 3 → AddCommGroup.pRank (Additive G) p ≤ r) → Nat.card H ≤ p ^ r :=
    fun h1 h2 ↦ by
      rw [hH_card]; exact Nat.pow_le_pow_right hp_prime.pos (by by_cases hs : k₁ + k₂ = 3 <;> tauto)
  refine ⟨?_, ?_, fun ⟨hs5, hp3⟩ ↦ fiber_coset_bound_odd h hm_comp hm_eq hk u hs5 hp3⟩
  · intro hs3
    have hp2 : p = 2 := by
      have hp_lo := hp_prime.two_le
      nlinarith only [hm_fac, hm_eq, hs3, hp_lo, hℓ_ge_p]
    have hH8 : Nat.card H ≤ 8 := (hH_pow (r := 3) (fun _ ↦ by
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hs3 hne)] at hrank; exact hrank)
      (fun hne ↦ absurd hs3 hne)).trans (by rw [hp2]; decide)
    have hcard_le := hp2_diag hp2; rw [hv2] at hcard_le
    by_contra hgt
    have hA5 : 5 ≤ A.ncard := by omega
    have hsub4 : 4 ≤ A.ncard - 1 := by omega
    nlinarith only [hv1, hcard_le, hH8, hA5, hsub4]
  · rintro ⟨hs5, hp2⟩
    have hH4 : Nat.card H ≤ 4 := (hH_pow (r := 2) (fun h3 ↦ absurd h3 (by omega)) (fun _ ↦ by
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq (by omega))] at hrank; exact hrank)).trans
      (by rw [hp2]; decide)
    have hcard_le := hp2_diag hp2; rw [hv2] at hcard_le
    by_contra hgt
    have hA4 : 4 ≤ A.ncard := by omega
    have hsub3 : 3 ≤ A.ncard - 1 := by omega
    nlinarith only [hv1, hcard_le, hH4, hA4, hsub3]

/-- When `k₁ + k₂ + 1` is composite with smallest prime divisor `p = (k₁ + k₂ + 1).minFac`, the
maximum fiber size `C = maxFiberCard T (k₁ + k₂ + 1)` satisfies `C ≤ 4` for `k₁ + k₂ = 3`,
`C ≤ 3` for `k₁ + k₂ ≥ 5` and `p = 2`, and `C ≤ 3 * Real.sqrt p` (`C^2 ≤ 9 * p`) for
`k₁ + k₂ ≥ 5` and `p ≥ 3`. -/
theorem maxFiberCard_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ < k₁)
    (hcomp : ¬ (k₁ + k₂ + 1).Prime) :
    let p := (k₁ + k₂ + 1).minFac; let C := maxFiberCard T (k₁ + k₂ + 1 : ℤ)
    (k₁ + k₂ = 3 → C ≤ 4) ∧ (5 ≤ k₁ + k₂ ∧ p = 2 → C ≤ 3) ∧
      (5 ≤ k₁ + k₂ ∧ 3 ≤ p → (C : ℝ) ≤ 3 * Real.sqrt p ∧ C ^ 2 ≤ 9 * p) := by
  dsimp only
  obtain ⟨hp_prime, _, hm_fac, hℓ_ge_p, hℓ_le_k₁, _, _⟩ :=
    minFac_div_props h hk hcomp le_rfl (by omega)
  set p := (k₁ + k₂ + 1).minFac; set ℓ := (k₁ + k₂ + 1) / p
  have hℓ_mem : (ℓ : ℤ) ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by
    have := hp_prime.two_le; rw [mem_puncturedIcc]; omega
  let H := MonoidHom.ker (powMonoidHom p : G →* G)
  have hfiber_eq : ∀ g ∈ T,
      {t ∈ T | g ^ (k₁ + k₂ + 1 : ℤ) = t ^ (k₁ + k₂ + 1 : ℤ)}.ncard =
        {a : G | a ∈ H ∧ g ^ (ℓ : ℤ) * a ∈ powerSet T (ℓ : ℤ)}.ncard := by
    intro g _
    let F := {t ∈ T | g ^ (k₁ + k₂ + 1 : ℤ) = t ^ (k₁ + k₂ + 1 : ℤ)}
    let A := {a : G | a ∈ H ∧ g ^ (ℓ : ℤ) * a ∈ powerSet T (ℓ : ℤ)}
    have hbij : Set.BijOn (fun t : G ↦ t ^ (ℓ : ℤ) * (g ^ (ℓ : ℤ))⁻¹) F A := by
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        refine ⟨?_, ⟨t, ht.1, by dsimp only; rw [mul_comm (t ^ (ℓ : ℤ)), mul_inv_cancel_left]⟩⟩
        rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow, mul_inv_eq_one,
          ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
        norm_cast
        rw [mul_comm ℓ p, hm_fac]
        exact_mod_cast ht.2.symm
      · intro t₁ ht₁ t₂ ht₂ heq; exact h.injOn_zpow hℓ_mem ht₁.1 ht₂.1 (mul_right_cancel heq)
      · rintro a ⟨haH, t, htT, hta⟩
        dsimp only at hta
        have ha : t ^ (ℓ : ℤ) * (g ^ (ℓ : ℤ))⁻¹ = a := by
          rw [hta, mul_comm (g ^ (ℓ : ℤ)), mul_inv_cancel_right]
        refine ⟨t, ⟨htT, ?_⟩, ha⟩
        have hker : a ^ p = 1 := MonoidHom.mem_ker.mp haH
        rw [← ha, mul_pow, inv_pow, mul_inv_eq_one,
          ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul] at hker
        norm_cast at hker
        rw [mul_comm ℓ p, hm_fac] at hker
        exact_mod_cast hker.symm
    exact hbij.ncard_eq
  refine ⟨?_, ?_, ?_⟩
  · intro hs3; refine maxFiberCard_le_of_forall _ fun g hg ↦ ?_; rw [hfiber_eq g hg]
    exact (fiber_coset_bound_of_eq h hcomp rfl hk (g ^ (ℓ : ℤ))).1 hs3
  · rintro ⟨hs5, hp2⟩; refine maxFiberCard_le_of_forall _ fun g hg ↦ ?_; rw [hfiber_eq g hg]
    exact (fiber_coset_bound_of_eq h hcomp rfl hk (g ^ (ℓ : ℤ))).2.1 ⟨hs5, hp2⟩
  · rintro ⟨hs5, hp3⟩
    have hC_sq : maxFiberCard T (k₁ + k₂ + 1 : ℤ) ^ 2 ≤ 9 * p := by
      have hC_le : maxFiberCard T (k₁ + k₂ + 1 : ℤ) ≤ Nat.sqrt (9 * p) := by
        refine maxFiberCard_le_of_forall (k₁ + k₂ + 1 : ℤ) fun g hg ↦ ?_; rw [Nat.le_sqrt]
        set c := {t ∈ T | g ^ (k₁ + k₂ + 1 : ℤ) = t ^ (k₁ + k₂ + 1 : ℤ)}.ncard
        have hq : (p - 2) * c * (c - 1) ≤ 2 * p ^ 2 := by
          dsimp only [c]; rw [hfiber_eq g hg]
          exact (fiber_coset_bound_of_eq h hcomp rfl hk (g ^ (ℓ : ℤ))).2.2 ⟨hs5, hp3⟩
        by_cases hp7 : 7 ≤ p
        · by_contra hgt
          have hc8 : 8 ≤ c := by nlinarith only [hgt, hp7]
          have hp_rel : 5 * p ≤ 7 * (p - 2) := by omega
          have hc_rel : 7 * c ≤ 8 * (c - 1) := by omega
          have hmul1 : 5 * p * (7 * c) ≤ 7 * (p - 2) * (8 * (c - 1)) :=
            Nat.mul_le_mul hp_rel hc_rel
          have hmul2 : 5 * p * (7 * c) * c ≤ 7 * (p - 2) * (8 * (c - 1)) * c :=
            Nat.mul_le_mul_right c hmul1
          have h35 : 35 * p * (c * c) ≤ 56 * ((p - 2) * c * (c - 1)) := by
            calc 35 * p * (c * c) = 5 * p * (7 * c) * c := by ring
              _ ≤ 7 * (p - 2) * (8 * (c - 1)) * c := hmul2
              _ = 56 * ((p - 2) * c * (c - 1)) := by ring
          have h9p : 9 * p + 1 ≤ c * c := by omega
          nlinarith only [h35, hq, h9p, hp7]
        · have hp35 : p = 3 ∨ p = 5 := by
            interval_cases p <;> first | exact absurd hp_prime (by decide) | simp
          rcases hp35 with hp_eq | hp_eq <;> rw [hp_eq] at hq ⊢
          · by_contra hgt
            have hc6 : 6 ≤ c := by nlinarith only [hgt]
            have hc5 : 5 ≤ c - 1 := by omega
            nlinarith only [hq, hc6, hc5]
          · by_contra hgt
            have hc7 : 7 ≤ c := by nlinarith only [hgt]
            have hc6 : 6 ≤ c - 1 := by omega
            nlinarith only [hq, hc7, hc6]
      exact (Nat.pow_le_pow_left hC_le 2).trans (by rw [sq]; exact Nat.sqrt_le (9 * p))
    refine ⟨?_, hC_sq⟩
    have hreal : ((maxFiberCard T (k₁ + k₂ + 1 : ℤ) : ℝ)) ^ 2 ≤ (3 * Real.sqrt p) ^ 2 := by
      calc ((maxFiberCard T (k₁ + k₂ + 1 : ℤ) : ℝ)) ^ 2
          = ((maxFiberCard T (k₁ + k₂ + 1 : ℤ) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((9 * p : ℕ) : ℝ) := Nat.cast_le.mpr hC_sq
        _ = (3 * Real.sqrt p) ^ 2 := by
            push_cast; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring
    exact le_of_sq_le_sq hreal (by positivity)

/-- For any composite `m ∈ [k₁ + k₂ + 1, 2k₁]`, `ψ(m, 0) ≤ 3` when `k₁ + k₂ = 3` or
`k₁ + k₂ + 1 < m`, and `ψ(m, 0) ≤ 2` when `m = k₁ + k₂ + 1 ≥ 6`. -/
theorem psiOne_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ < k₁) {m : ℕ}
    (hm_comp : ¬ m.Prime) (hm_lo : k₁ + k₂ + 1 ≤ m) (hm_hi : m ≤ 2 * k₁) :
    (k₁ + k₂ = 3 → psiOne T (m : ℤ) ≤ 3) ∧
      (m = k₁ + k₂ + 1 ∧ 6 ≤ k₁ + k₂ + 1 → psiOne T (m : ℤ) ≤ 2) ∧
      (k₁ + k₂ + 1 < m → psiOne T (m : ℤ) ≤ 3) := by
  have := h.finite_group
  obtain ⟨hp_prime, _, hm_fac, hℓ_ge_p, hℓ_le_k₁, _, hrank_fn⟩ :=
    minFac_div_props h hk hm_comp hm_lo hm_hi
  have : Fact m.minFac.Prime := ⟨hp_prime⟩
  set p := m.minFac; set ℓ := m / p; have hrank := hrank_fn
  have hℓ_pos : 0 < ℓ := by linarith only [hℓ_ge_p, hp_prime.two_le]
  have hℓ_int_pos : (0 : ℤ) < (ℓ : ℤ) := Int.natCast_pos.mpr hℓ_pos
  have hℓ0 : (ℓ : ℤ) ≠ 0 := hℓ_int_pos.ne'
  let H := MonoidHom.ker (powMonoidHom p : G →* G)
  have hH_card : Nat.card H = p ^ AddCommGroup.pRank (Additive G) p :=
    natCard_ker_powMonoidHom_eq G p hp_prime
  have hℓ_mem : (ℓ : ℤ) ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by
    have := hp_prime.two_le; rw [mem_puncturedIcc]; omega
  let A : Set G := {a : G | a ∈ H ∧ a ∈ powerSet T (ℓ : ℤ)}
  have hpsi_eq : psiOne T (m : ℤ) = A.ncard := by
    rw [psiOne_def]
    have hbij : Set.BijOn (fun t : G ↦ t ^ (ℓ : ℤ)) {t ∈ T | t ^ (m : ℤ) = 1} A := by
      refine ⟨?_, ?_, ?_⟩
      · intro t ht; refine ⟨?_, ⟨t, ht.1, rfl⟩⟩
        rw [MonoidHom.mem_ker, powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, ← Nat.cast_mul,
          mul_comm ℓ p, hm_fac]; exact ht.2
      · intro t₁ ht₁ t₂ ht₂ heq; exact h.injOn_zpow hℓ_mem ht₁.1 ht₂.1 heq
      · rintro a ⟨haH, t, htT, rfl⟩; refine ⟨t, ⟨htT, ?_⟩, rfl⟩
        have hker : (t ^ (ℓ : ℤ)) ^ p = 1 := MonoidHom.mem_ker.mp haH
        rw [← zpow_natCast, ← zpow_mul, ← Nat.cast_mul, mul_comm ℓ p, hm_fac] at hker; exact hker
    exact hbij.ncard_eq
  choose t htT hteq using (fun a : A ↦ a.2.2); dsimp only at hteq
  have ht_inj : Function.Injective t := fun a₁ a₂ heq ↦ by
    have h1 := hteq a₁; rw [heq, hteq a₂] at h1; exact Subtype.ext h1.symm
  let q₁ := k₁ / ℓ; let q₂ := k₂ / ℓ; let d := q₁ + q₂
  let J := puncturedIcc (-(q₂ : ℤ)) (q₁ : ℤ)
  have hd_card : J.card = d := card_puncturedIcc_neg_natCast_natCast q₁ q₂
  have hJ_mul : ∀ j ∈ J, j * (ℓ : ℤ) ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) :=
    fun _ hj ↦ mul_mem_puncturedIcc_div hℓ_pos hj
  obtain ⟨va, hva1, hva2⟩ := exists_two_mul_choose_two A.ncard
  have h1_bound : 1 + A.ncard + A.ncard.choose 2 ≤ Nat.card H := by
    have h1J : (1 : ℤ) ∈ J := by
      have hq1_pos : 1 ≤ q₁ := (Nat.le_div_iff_mul_le hℓ_pos).mpr (by linarith only [hℓ_le_k₁])
      rw [mem_puncturedIcc]
      exact ⟨by linarith only [hq1_pos], by exact_mod_cast hq1_pos, one_ne_zero⟩
    have h1 := card_scaled_ball_inter_le h (H : Set G) {1} (ℓ : ℤ) hℓ_int_pos
      (fun j hj ↦ hJ_mul j (Finset.mem_singleton.mp hj ▸ h1J)) H.one_mem (N1 := A.ncard)
      (fun j hj ↦ by rw [Finset.mem_singleton.mp hj, one_mul]; exact le_rfl)
      (fun j hj ↦ by
        rw [Finset.mem_singleton.mp hj, one_mul]
        have h1ℓ := hJ_mul 1 h1J; rw [one_mul] at h1ℓ
        exact choose_two_le_of_diag_pow_mem h h1ℓ t htT ht_inj fun a b hab ↦
          ⟨by rw [hteq a, hteq b]; exact H.mul_mem a.2.1 b.2.1,
            t a, htT a, t b, htT b, fun hEq ↦ hab (ht_inj hEq), rfl⟩)
      (fun i hi j hj hlt ↦ by
        rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj] at hlt; exact absurd rfl hlt.ne)
      (by omega : 2 * A.ncard.choose 2 = A.ncard * (A.ncard - 1))
    rw [Finset.card_singleton] at h1
    exact (by linarith only [h1] : 1 + A.ncard + A.ncard.choose 2 ≤ (H : Set G).ncard).trans_eq
      (Nat.card_coe_set_eq (H : Set G))
  have hd_bound : 1 + d * A.ncard + d ^ 2 * A.ncard.choose 2 ≤ Nat.card H := by
    have h1 := card_scaled_ball_inter_le h (H : Set G) J (ℓ : ℤ) hℓ_int_pos hJ_mul H.one_mem
      (N1 := A.ncard) (fun j hj ↦ by
        have hsub : (fun a : G ↦ a ^ j) '' A ⊆ (H : Set G) ∩ powerSet T (j * (ℓ : ℤ)) := by
          rintro _ ⟨a, ha, rfl⟩; obtain ⟨g, hg, rfl⟩ := ha.2
          exact ⟨H.zpow_mem ha.1 j, g, hg, by dsimp only; rw [← zpow_mul, mul_comm j (ℓ : ℤ)]⟩
        have hinj : Set.InjOn (fun a : G ↦ a ^ j) A := fun a₁ ha₁ a₂ ha₂ heq ↦ by
          obtain ⟨g₁, hg₁, rfl⟩ := ha₁.2; obtain ⟨g₂, hg₂, rfl⟩ := ha₂.2
          dsimp only at heq
          rw [← zpow_mul, ← zpow_mul, mul_comm (ℓ : ℤ) j] at heq
          rw [h.injOn_zpow (hJ_mul j hj) hg₁ hg₂ heq]
        exact hinj.ncard_image.symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _)))
      (fun j hj ↦ choose_two_le_of_diag_pow_mem h (hJ_mul j hj) t htT ht_inj fun a b hab ↦
        ⟨by simp only [mul_comm j (ℓ : ℤ), zpow_mul, hteq]
            exact H.mul_mem (H.zpow_mem a.2.1 j) (H.zpow_mem b.2.1 j),
          t a, htT a, t b, htT b, fun hEq ↦ hab (ht_inj hEq), rfl⟩)
      (fun i hi j hj hlt ↦ mul_pred_le_of_off_pow_mem h (hJ_mul i hi) (hJ_mul j hj)
        (fun hEq ↦ hlt.ne (mul_right_cancel₀ hℓ0 hEq)) t htT ht_inj fun a b hab ↦
          ⟨by rw [mul_comm i (ℓ : ℤ), zpow_mul, hteq a, mul_comm j (ℓ : ℤ), zpow_mul, hteq b]
              exact H.mul_mem (H.zpow_mem a.2.1 i) (H.zpow_mem b.2.1 j),
            t a, htT a, t b, htT b, fun hEq ↦ hab (ht_inj hEq), rfl⟩)
      (by omega : 2 * A.ncard.choose 2 = A.ncard * (A.ncard - 1))
    rw [hd_card] at h1
    exact h1.trans_eq (Nat.card_coe_set_eq (H : Set G))
  rw [hpsi_eq]
  have hp2_bound : Nat.card H ≤ 4 → A.ncard ≤ 2 := fun hH4 ↦ by
    rw [hva2] at h1_bound
    by_contra hgt
    have hA3 : 3 ≤ A.ncard := by omega
    have hsub2 : 2 ≤ A.ncard - 1 := by omega
    nlinarith only [h1_bound, hH4, hva1, hA3, hsub2]
  have hs3_bound : k₁ + k₂ = 3 → A.ncard ≤ 3 := fun hs3 ↦ by
    have hp2 : p = 2 := by
      have hm6 : p * ℓ ≤ 6 := by omega
      have hp_lo := hp_prime.two_le; nlinarith only [hm6, hp_lo, hℓ_ge_p]
    have hH8 : Nat.card H ≤ 8 := by
      have hr3 : AddCommGroup.pRank (Additive G) p ≤ 3 := by
        rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hs3 hne)] at hrank; exact hrank
      have hpow3 : Nat.card H ≤ p ^ 3 := by
        rw [hH_card]; exact Nat.pow_le_pow_right hp_prime.pos hr3
      exact hpow3.trans (by rw [hp2]; decide)
    rw [hva2] at h1_bound
    by_contra hgt
    have hA4 : 4 ≤ A.ncard := by omega
    have hsub3 : 3 ≤ A.ncard - 1 := by omega
    nlinarith only [h1_bound, hH8, hva1, hA4, hsub3]
  refine ⟨hs3_bound, ?_, ?_⟩
  · rintro ⟨hm_eq, hm6⟩
    have hHp2 : Nat.card H ≤ p ^ 2 := by
      have hr2 : AddCommGroup.pRank (Additive G) p ≤ 2 := by
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq (by omega))] at hrank; exact hrank
      rw [hH_card]; exact Nat.pow_le_pow_right hp_prime.pos hr2
    by_cases hp2 : p = 2
    · exact hp2_bound (hHp2.trans (by rw [hp2]; decide))
    · have hd_eq : d = p - 1 := div_add_div_eq_pred hℓ_pos hp_prime.two_le (hm_fac.trans hm_eq)
      by_contra hgt
      have hA3 : 3 ≤ A.ncard := by omega
      have hsub2 : 2 ≤ A.ncard - 1 := by omega
      have hch3 : 3 ≤ A.ncard.choose 2 := by rw [hva2]; nlinarith only [hva1, hA3, hsub2]
      have hd_ge2 : 2 ≤ d := by have := hp_prime.two_le; omega
      have h1 : 1 + d * 3 + d ^ 2 * 3 ≤ 1 + d * A.ncard + d ^ 2 * A.ncard.choose 2 := by
        nlinarith only [hA3, hch3, hd_ge2]
      have hle : 1 + (p - 1) * 3 + (p - 1) ^ 2 * 3 ≤ p ^ 2 := by
        rw [← hd_eq]; exact h1.trans (hd_bound.trans hHp2)
      set t := p - 1; have hp_eq : p = t + 1 := by omega
      rw [hp_eq] at hle; nlinarith only [hle, hd_eq, hd_ge2]
  · intro hm_gt
    by_cases hs3 : k₁ + k₂ = 3
    · exact hs3_bound hs3
    · have hHp2 : Nat.card H ≤ p ^ 2 := by
        have hr2 : AddCommGroup.pRank (Additive G) p ≤ 2 := by
          rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hs3)] at hrank; exact hrank
        rw [hH_card]; exact Nat.pow_le_pow_right hp_prime.pos hr2
      by_cases hp2 : p = 2
      · exact (hp2_bound (hHp2.trans (by rw [hp2]; decide))).trans (by decide)
      · have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp2)
        let t := (p - 1) / 2; have hp_eq : p = 2 * t + 1 := by omega
        have hd_ge : t ≤ d := by
          have hmul : t * ℓ ≤ k₁ := by nlinarith only [hm_fac, hm_hi, hp_eq]
          have hq1_ge : t ≤ q₁ := (Nat.le_div_iff_mul_le hℓ_pos).mpr hmul
          dsimp only [d]; linarith only [hq1_ge]
        by_contra hgt
        have hA4 : 4 ≤ A.ncard := by omega
        have hsub3 : 3 ≤ A.ncard - 1 := by omega
        have hch6 : 6 ≤ A.ncard.choose 2 := by rw [hva2]; nlinarith only [hva1, hA4, hsub3]
        have h1 : 1 + t * 4 + t ^ 2 * 6 ≤ 1 + d * A.ncard + d ^ 2 * A.ncard.choose 2 := by
          nlinarith only [hd_ge, hA4, hch6]
        have hle : 1 + t * 4 + t ^ 2 * 6 ≤ p ^ 2 := h1.trans (hd_bound.trans hHp2)
        rw [hp_eq] at hle; have ht1 : 1 ≤ t := by have := hp_prime.two_le; omega
        have ht_sq : 1 ≤ t ^ 2 := by nlinarith only [ht1]
        nlinarith only [hle, ht1, ht_sq]

end FiberBounds

end IsBallTilingSet

end Papers.arxiv_2505_08495

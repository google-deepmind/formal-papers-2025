module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Cristhian Garay López,
   "Minimal solutions of tropical linear differential systems", arXiv:2503.23703v1,
   https://arxiv.org/abs/2503.23703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2503_23703.SystemStructure

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# General Upper Bounds and Uniqueness for Regular Strongly-Generic Systems

This module formalizes the Section 5 uniqueness, holonomicity, and upper-bound results of
Grigoriev and Garay López, *Minimal solutions of tropical linear differential systems*
(`arXiv:2503.23703v1`), building on `Papers.arxiv_2503_23703.SystemStructure`:

- The repaired structure and uniqueness theorem (Lemma 5.3) for square
  systems satisfying `SysIsRegular` and `SysIsStronglyGeneric`: every minimal solution has a
  unique high exponent $q_j \ge k_j$ in each coordinate, satisfies
  $|S_{u_1}| + \dots + |S_{u_n}| \le 2n$, and is uniquely determined (along with all active
  slices $S_{u_j, l}$) by its low part $\{x = (j, \alpha) \mid \alpha < k_j,\, \alpha \in S_j\}$.
- Top-stratum characterization (`minSol_forall_eq_activeLow_of_card_low_eq`): when
  $|S_{u_1}| + \dots + |S_{u_n}| = 2n$, the equations biject with the $n$ low exponents via
  unique minimization of `evalA (sys l)`, feeding into the permutation-inversion upper bound of
  Section 6.
- Holonomicity of every regular strongly-generic square system
  (`isHolonomic_of_sysIsRegular_of_sysIsStronglyGeneric`) and the binomial upper bound
  Eq. (63) (`ncard_sysMinSolSet_le_bound60`) together with its sharper subset-counting
  intermediates.

## Main declarations

* `minSol_existsUnique_high_of_stronglyGeneric`, `minSol_forall_low_exists_activeLow`,
  `minSol_card_low_le`, `minSol_sum_card_eq_card_low_add`, `minSol_sum_card_le`:
  high-exponent uniqueness and cardinality bounds.
* `minSol_eq_of_lowPart_eq`, `minSol_unique_extended`: repaired Lemma 5.3.
* `minSol_forall_eq_activeLow_of_card_low_eq`: top-stratum bijection between equations and low
  exponents.
* `isHolonomic_of_sysIsRegular_of_sysIsStronglyGeneric`, `ncard_sysMinSolSet_le_sum_choose`,
  `ncard_sysMinSolSet_le_sum_prod_choose`, `ncard_sysMinSolSet_le_bound60`: holonomicity and
  upper bound Eq. (63).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.23703v1`), Section 5 (Lemma 5.3 and Eq. (63)).

## Formalization Notes

Lemma 5.3 requires `SysIsStronglyGeneric` (extending the pairwise difference condition of
Definition 4.3 to alternating paths of length $r \ge 1$) for $n \ge 3$; for $n = 2$ it coincides
with `SysIsGeneric` (`sysIsStronglyGeneric_iff_sysIsGeneric_two`).
-/

public section

namespace Papers.arxiv_2503_23703

/-! ### Acyclicity, Hall's inequality, and Lemma 5.3 -/

section UniqueExtended

private theorem sum_fin_telescope {r : ℕ} (f : Fin (r + 1) → ℤ) :
    ∑ t : Fin r, (f t.succ - f t.castSucc) = f (Fin.last r) - f 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i ↦ f i.castSucc)
    simp_rw [← Fin.succ_castSucc] at h1
    have hlast : (Fin.last r).succ = Fin.last (r + 1) := Fin.succ_last r
    rw [h1, hlast, Fin.castSucc_zero]
    linarith

private theorem noAltCycle_activeHigh {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hsg : SysIsStronglyGeneric sys) {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) :
    NoAltCycle (activeHigh sys S) := by
  classical
  intro r hr l j hl hj hedge
  have hne : S ≠ ⊥ := (mem_minNonzero_iff.mp hS).1.2
  have hm_ex : ∀ x : Fin n, ∃ m : ℤ, ((m : ℤ) : WithTop ℤ) = tropEval (sys x) S := fun x ↦
    WithTop.ne_top_iff_exists.mp ((tropEval_ne_top_iff (sys x)).mpr hne)
  choose m hm using hm_ex
  let c : Equiv.Perm (Fin r) :=
    { toFun := fun t ↦ ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
      invFun := fun t ↦ ⟨(t.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
      left_inv := fun ⟨t, ht⟩ ↦ Fin.ext (by
        dsimp only
        by_cases h : t + 1 < r
        · rw [Nat.mod_eq_of_lt h, show t + 1 + r - 1 = t + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt ht]
        · have ht1 : t + 1 = r := by omega
          rw [ht1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega)
      right_inv := fun ⟨t, ht⟩ ↦ Fin.ext (by
        dsimp only
        by_cases h : t = 0
        · subst h
          have h1 : (0 + r - 1) % r = r - 1 := by
            rw [Nat.zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, show r - 1 + 1 = r by omega, Nat.mod_self]
        · have h1 : (t + r - 1) % r = t - 1 := by
            rw [show t + r - 1 = (t - 1) + r by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt ht]) }
  let A : Finset (Fin n) := Finset.univ.image l
  let B : Finset (Fin n) := Finset.univ.image j
  let el : Fin r ≃ {x : Fin n // x ∈ A} :=
    Equiv.ofBijective (fun t ↦ ⟨l t, Finset.mem_image_of_mem l (Finset.mem_univ t)⟩)
      ⟨fun a b h ↦ hl (Subtype.ext_iff.mp h), fun ⟨x, hx⟩ ↦ by
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨t, rfl⟩⟩
  let ej : Fin r ≃ {y : Fin n // y ∈ B} :=
    Equiv.ofBijective (fun t ↦ ⟨j t, Finset.mem_image_of_mem j (Finset.mem_univ t)⟩)
      ⟨fun a b h ↦ hj (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy; exact ⟨t, rfl⟩⟩
  have hcard_compl : Fintype.card {x : Fin n // x ∉ A} = Fintype.card {y : Fin n // y ∉ B} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      Finset.card_image_of_injective _ hl, Finset.card_image_of_injective _ hj]
  let ec : {x : Fin n // x ∉ A} ≃ {y : Fin n // y ∉ B} := Fintype.equivOfCardEq hcard_compl
  let σ₁ : Equiv.Perm (Fin n) :=
    ((Equiv.sumCompl (· ∈ A)).symm.trans (Equiv.sumCongr (el.symm.trans ej) ec)).trans
      (Equiv.sumCompl (· ∈ B))
  let σ₂ : Equiv.Perm (Fin n) :=
    ((Equiv.sumCompl (· ∈ A)).symm.trans
      (Equiv.sumCongr ((el.symm.trans c.symm).trans ej) ec)).trans
      (Equiv.sumCompl (· ∈ B))
  have hσ1_l : ∀ t : Fin r, σ₁ (l t) = j t := fun t ↦ by
    have hmem : l t ∈ A := Finset.mem_image_of_mem l (Finset.mem_univ t)
    change (Equiv.sumCompl (· ∈ B)) (Equiv.sumCongr (el.symm.trans ej) ec
      ((Equiv.sumCompl (· ∈ A)).symm (l t))) = j t
    rw [Equiv.sumCompl_symm_apply_of_pos hmem]
    have hel : el.symm ⟨l t, hmem⟩ = t := el.symm_apply_apply t
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, hel,
      Equiv.sumCompl_apply_inl]
    rfl
  have hσ2_lc : ∀ t : Fin r, σ₂ (l (c t)) = j t := fun t ↦ by
    have hmem : l (c t) ∈ A := Finset.mem_image_of_mem l (Finset.mem_univ (c t))
    change (Equiv.sumCompl (· ∈ B)) (Equiv.sumCongr ((el.symm.trans c.symm).trans ej) ec
      ((Equiv.sumCompl (· ∈ A)).symm (l (c t)))) = j t
    rw [Equiv.sumCompl_symm_apply_of_pos hmem]
    have hel : el.symm ⟨l (c t), hmem⟩ = c t := el.symm_apply_apply (c t)
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, hel,
      Equiv.symm_apply_apply, Equiv.sumCompl_apply_inl]
    rfl
  have hσ_compl : ∀ x ∉ A, σ₁ x = σ₂ x := fun x hx ↦ by
    change (Equiv.sumCompl (· ∈ B)) (Equiv.sumCongr (el.symm.trans ej) ec
      ((Equiv.sumCompl (· ∈ A)).symm x)) =
      (Equiv.sumCompl (· ∈ B)) (Equiv.sumCongr ((el.symm.trans c.symm).trans ej) ec
      ((Equiv.sumCompl (· ∈ A)).symm x))
    rw [Equiv.sumCompl_symm_apply_of_neg hx]
    rfl
  have hσ_ne : σ₁ ≠ σ₂ := fun heq ↦ by
    let t₀ : Fin r := ⟨0, by omega⟩
    have hval := congr_fun (congr_arg DFunLike.coe heq) (l (c t₀))
    rw [hσ1_l (c t₀), hσ2_lc t₀] at hval
    have hct := congr_arg Fin.val (hj hval)
    simp [c, t₀, Nat.mod_eq_of_lt (show 1 < r by omega)] at hct
  have hterm_diff : ∀ t : Fin r,
      evalA (sys (l t)) (j t) (k (j t)) - evalA (sys (l (c t))) (j t) (k (j t)) =
        m (l t) - m (l (c t)) := fun t ↦ by
    obtain ⟨q₁, hqk₁, hq₁S, hev₁⟩ := (hedge t).1
    obtain ⟨q₂, hqk₂, hq₂S, hev₂⟩ := (hedge t).2
    have hqeq : q₁ = q₂ := minSol_highPartSet_subsingleton hS (j t) ⟨hq₁S, hqk₁⟩ ⟨hq₂S, hqk₂⟩
    subst hqeq
    have he1 : evalA (sys (l t)) (j t) (k (j t)) + (q₁ : ℤ) - (k (j t) : ℤ) = m (l t) := by
      rw [← evalA_eq_add_sub_of_ge (sys (l t)) (j t) hqk₁]
      exact WithTop.coe_eq_coe.mp (hev₁.trans (hm (l t)).symm)
    have he2 :
        evalA (sys (l (c t))) (j t) (k (j t)) + (q₁ : ℤ) - (k (j t) : ℤ) = m (l (c t)) := by
      rw [← evalA_eq_add_sub_of_ge (sys (l (c t))) (j t) hqk₂]
      exact WithTop.coe_eq_coe.mp (hev₂.trans (hm (l (c t))).symm)
    omega
  have hsum_eq : ∑ x : Fin n, evalA (sys x) (σ₁ x) (k (σ₁ x)) =
      ∑ x : Fin n, evalA (sys x) (σ₂ x) (k (σ₂ x)) := by
    rw [← Finset.sum_add_sum_compl A, ← Finset.sum_add_sum_compl A]
    congr 1
    · have hA1 : ∑ x ∈ A, evalA (sys x) (σ₁ x) (k (σ₁ x)) =
          ∑ t : Fin r, evalA (sys (l t)) (j t) (k (j t)) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hl h)]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [hσ1_l t]
      have hA2 : ∑ x ∈ A, evalA (sys x) (σ₂ x) (k (σ₂ x)) =
          ∑ t : Fin r, evalA (sys (l (c t))) (j t) (k (j t)) := by
        have hAimg : A = Finset.univ.image (fun t : Fin r ↦ l (c t)) := by
          ext x
          simp only [A, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨t, ht⟩ ↦ ⟨c.symm t, by simpa using ht⟩, fun ⟨t, ht⟩ ↦ ⟨c t, ht⟩⟩
        rw [hAimg, Finset.sum_image (fun a _ b _ h ↦ c.injective (hl h))]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [hσ2_lc t]
      rw [hA1, hA2]
      have hsub : ∑ t : Fin r,
          (evalA (sys (l t)) (j t) (k (j t)) - evalA (sys (l (c t))) (j t) (k (j t))) = 0 := by
        calc ∑ t : Fin r,
              (evalA (sys (l t)) (j t) (k (j t)) - evalA (sys (l (c t))) (j t) (k (j t)))
            = ∑ t : Fin r, (m (l t) - m (l (c t))) :=
              Finset.sum_congr rfl fun t _ ↦ hterm_diff t
          _ = (∑ t : Fin r, m (l t)) - (∑ t : Fin r, m (l (c t))) := Finset.sum_sub_distrib _ _
          _ = 0 := by rw [Equiv.sum_comp c (fun t ↦ m (l t)), sub_self]
      rw [Finset.sum_sub_distrib] at hsub
      linarith
    · exact Finset.sum_congr rfl fun x hx ↦ by rw [hσ_compl x (Finset.mem_compl.mp hx)]
  exact hσ_ne ((sysIsStronglyGeneric_def.mp hsg).1 hsum_eq)

private theorem not_reflTransGen_activeLow {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hsg : SysIsStronglyGeneric sys) {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys)
    {l₁ l₂ : Fin n} (hne : l₁ ≠ l₂)
    (hreach : Relation.ReflTransGen (leftAdj (activeHigh sys S)) l₁ l₂)
    (h1 : ∃ x, activeLow sys S l₁ x) (h2 : ∃ x, activeLow sys S l₂ x) : False := by
  obtain ⟨r, hr, l, j, hl, hj, hl0, hllast, hedge⟩ :=
    exists_simple_altPath_of_reflTransGen hreach hne
  obtain ⟨x₁, hx₁⟩ := h1
  obtain ⟨x₂, hx₂⟩ := h2
  have hSne : S ≠ ⊥ := (mem_minNonzero_iff.mp hS).1.2
  have hm_ex : ∀ x : Fin n, ∃ m : ℤ, ((m : ℤ) : WithTop ℤ) = tropEval (sys x) S := fun x ↦
    WithTop.ne_top_iff_exists.mp ((tropEval_ne_top_iff (sys x)).mpr hSne)
  choose m hm using hm_ex
  have hlow1 : evalA (sys (l 0)) x₁.1 x₁.2.1 = m (l 0) :=
    WithTop.coe_eq_coe.mp (by rw [hl0]; exact hx₁.2.trans (hm l₁).symm)
  have hlow2 : evalA (sys (l (Fin.last r))) x₂.1 x₂.2.1 = m (l (Fin.last r)) :=
    WithTop.coe_eq_coe.mp (by rw [hllast]; exact hx₂.2.trans (hm l₂).symm)
  have hstep : ∀ t : Fin r,
      evalA (sys (l t.succ)) (j t) (k (j t)) - evalA (sys (l t.castSucc)) (j t) (k (j t)) =
        m (l t.succ) - m (l t.castSucc) := fun t ↦ by
    obtain ⟨q₁, hqk₁, hq₁S, hev₁⟩ := (hedge t).1
    obtain ⟨q₂, hqk₂, hq₂S, hev₂⟩ := (hedge t).2
    have hqeq : q₁ = q₂ := minSol_highPartSet_subsingleton hS (j t) ⟨hq₁S, hqk₁⟩ ⟨hq₂S, hqk₂⟩
    subst hqeq
    have he1 : evalA (sys (l t.castSucc)) (j t) (k (j t)) + (q₁ : ℤ) - (k (j t) : ℤ) =
        m (l t.castSucc) := by
      rw [← evalA_eq_add_sub_of_ge (sys (l t.castSucc)) (j t) hqk₁]
      exact WithTop.coe_eq_coe.mp (hev₁.trans (hm (l t.castSucc)).symm)
    have he2 : evalA (sys (l t.succ)) (j t) (k (j t)) + (q₁ : ℤ) - (k (j t) : ℤ) =
        m (l t.succ) := by
      rw [← evalA_eq_add_sub_of_ge (sys (l t.succ)) (j t) hqk₂]
      exact WithTop.coe_eq_coe.mp (hev₂.trans (hm (l t.succ)).symm)
    omega
  have hsum : ∑ t : Fin r,
      (evalA (sys (l t.succ)) (j t) (k (j t)) - evalA (sys (l t.castSucc)) (j t) (k (j t))) =
        m (l (Fin.last r)) - m (l 0) := by
    calc ∑ t : Fin r,
          (evalA (sys (l t.succ)) (j t) (k (j t)) - evalA (sys (l t.castSucc)) (j t) (k (j t)))
        = ∑ t : Fin r, (m (l t.succ) - m (l t.castSucc)) :=
          Finset.sum_congr rfl fun t _ ↦ hstep t
      _ = m (l (Fin.last r)) - m (l 0) := sum_fin_telescope (fun i ↦ m (l i))
  have hzero : evalA (sys (l 0)) x₁.1 x₁.2.1 - evalA (sys (l (Fin.last r))) x₂.1 x₂.2.1 +
      ∑ t : Fin r,
        (evalA (sys (l t.succ)) (j t) (k (j t)) - evalA (sys (l t.castSucc)) (j t) (k (j t))) =
      0 := by
    rw [hlow1, hlow2, hsum]; omega
  exact (sysIsStronglyGeneric_def.mp hsg).2 r hr l hl j hj x₁.1 x₂.1 x₁.2 x₂.2 hzero

private theorem activeHigh_hall {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) (A : Finset (Fin n))
    [DecidableRel (activeHigh sys S)] :
    A.card ≤ (Finset.univ.filter (fun j : Fin n ↦ ∃ l ∈ A, activeHigh sys S l j)).card := by
  classical
  let adj := activeHigh sys S
  let eqv := Relation.ReflTransGen (leftAdj adj)
  have heqv_symm : ∀ {x y : Fin n}, eqv x y → eqv y x := fun h ↦
    (@Relation.ReflTransGen.stdSymm _ _ leftAdj_symm).symm _ _ h
  let cls : Fin n → Finset (Fin n) := fun l ↦ Finset.univ.filter (fun l' ↦ eqv l l')
  let classes : Finset (Finset (Fin n)) := Finset.univ.image cls
  have hcls_disj : Set.PairwiseDisjoint (classes : Set (Finset (Fin n))) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
    change Disjoint (cls a₁) (cls a₂)
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    apply hne
    ext l'
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂ ⊢
    exact ⟨fun h ↦ Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hl₂ (heqv_symm hl₁)) h,
      fun h ↦ Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hl₁ (heqv_symm hl₂)) h⟩
  have hA_eq : A = classes.biUnion (fun C ↦ A ∩ C) := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun hl ↦ ⟨cls l, Finset.mem_image_of_mem cls (Finset.mem_univ l), hl,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩,
      fun ⟨_, _, hl, _⟩ ↦ hl⟩
  let B : Finset (Fin n) → Finset (Fin n) := fun C ↦
    Finset.univ.filter (fun j : Fin n ↦ ∃ l ∈ A ∩ C, adj l j)
  have hB_disj : Set.PairwiseDisjoint (classes : Set (Finset (Fin n))) B := by
    intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint (B C₁) (B C₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    obtain ⟨l₁, hl₁, hadj₁⟩ := (Finset.mem_filter.mp hj₁).2
    obtain ⟨l₂, hl₂, hadj₂⟩ := (Finset.mem_filter.mp hj₂).2
    have hdisj12 := hcls_disj hC₁ hC₂ hne
    have hlne : l₁ ≠ l₂ := fun heq ↦
      Finset.disjoint_left.mp hdisj12 (Finset.mem_inter.mp hl₁).2
        (heq ▸ (Finset.mem_inter.mp hl₂).2)
    have hstep : eqv l₁ l₂ := Relation.ReflTransGen.single ⟨hlne, j, hadj₁, hadj₂⟩
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
    have hl₁C : eqv a₁ l₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hl₁).2).2
    have hl₂C₁ : l₂ ∈ cls a₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.trans hl₁C hstep⟩
    exact Finset.disjoint_left.mp hdisj12 hl₂C₁ (Finset.mem_inter.mp hl₂).2
  have hcomp_le : ∀ C ∈ classes, (A ∩ C).card ≤ (B C).card := by
    intro C hC
    by_cases hAC : (A ∩ C).Nonempty
    · have hacyc : NoAltCycle adj := noAltCycle_activeHigh hsg hS
      have hforest := card_edges_le_of_noAltCycle (adj := adj) hacyc (A ∩ C) (B C) (Or.inl hAC)
      let lowR := (A ∩ C).filter (fun l ↦ ∃ x, activeLow sys S l x)
      have hlowR_card : lowR.card ≤ 1 := Finset.card_le_one.mpr fun l₁ hl₁ l₂ hl₂ ↦ by
        by_contra hne
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hC
        have hr1 : eqv a l₁ :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hl₁).1).2).2
        have hr2 : eqv a l₂ :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hl₂).1).2).2
        exact not_reflTransGen_activeLow hsg hS hne
          (Relation.ReflTransGen.trans (heqv_symm hr1) hr2)
          (Finset.mem_filter.mp hl₁).2 (Finset.mem_filter.mp hl₂).2
      have hedge_eq : (((A ∩ C) ×ˢ (B C)).filter (fun p ↦ adj p.1 p.2)).card =
          ∑ l ∈ A ∩ C, (Finset.univ.filter (adj l)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [← Finset.card_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨l, hl, h⟩, h⟩⟩
      have hsum_ge : 2 * (A ∩ C).card - lowR.card ≤
          ∑ l ∈ A ∩ C, (Finset.univ.filter (adj l)).card := by
        have hsplit : ∑ l ∈ A ∩ C, (Finset.univ.filter (adj l)).card =
            (∑ l ∈ lowR, (Finset.univ.filter (adj l)).card) +
              ∑ l ∈ (A ∩ C) \ lowR, (Finset.univ.filter (adj l)).card := by
          rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
        have h1 : lowR.card ≤ ∑ l ∈ lowR, (Finset.univ.filter (adj l)).card := by
          calc lowR.card = ∑ _l ∈ lowR, 1 := by simp
            _ ≤ ∑ l ∈ lowR, (Finset.univ.filter (adj l)).card :=
              Finset.sum_le_sum fun l _ ↦ (minSol_highDeg_ge hreg hS l).1
        have h2 : 2 * ((A ∩ C) \ lowR).card ≤
            ∑ l ∈ (A ∩ C) \ lowR, (Finset.univ.filter (adj l)).card := by
          calc 2 * ((A ∩ C) \ lowR).card = ∑ _l ∈ (A ∩ C) \ lowR, 2 := by simp [mul_comm]
            _ ≤ ∑ l ∈ (A ∩ C) \ lowR, (Finset.univ.filter (adj l)).card :=
              Finset.sum_le_sum fun l hl ↦
                (minSol_highDeg_ge hreg hS l).2 fun hlow ↦
                  (Finset.mem_sdiff.mp hl).2
                    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hl).1, hlow⟩)
        have hcard_sdiff : ((A ∩ C) \ lowR).card + lowR.card = (A ∩ C).card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAC]; simp
  have hA_disj : Set.PairwiseDisjoint (classes : Set (Finset (Fin n))) (fun C ↦ A ∩ C) :=
    fun C₁ hC₁ C₂ hC₂ hne ↦
      (hcls_disj hC₁ hC₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  calc A.card = (classes.biUnion (fun C ↦ A ∩ C)).card := by rw [← hA_eq]
    _ = ∑ C ∈ classes, (A ∩ C).card := Finset.card_biUnion hA_disj
    _ ≤ ∑ C ∈ classes, (B C).card := Finset.sum_le_sum hcomp_le
    _ = (classes.biUnion B).card := (Finset.card_biUnion hB_disj).symm
    _ ≤ (Finset.univ.filter (fun j : Fin n ↦ ∃ l ∈ A, adj l j)).card := by
      refine Finset.card_le_card fun j hj ↦ ?_
      obtain ⟨C, -, hjB⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨l, hlAC, hadj⟩ := (Finset.mem_filter.mp hjB).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, (Finset.mem_inter.mp hlAC).1, hadj⟩

/-- Part 1 of Lemma 5.3: for a regular strongly-generic square system,
every minimal solution `S ∈ sysMinSolSet sys` has a unique high exponent `q ≥ k j` in every
coordinate `j : Fin n`. -/
theorem minSol_existsUnique_high_of_stronglyGeneric {n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) (j : Fin n) :
    ∃! q : ℕ, k j ≤ q ∧ q ∈ S j := by
  classical
  have hhall := activeHigh_hall hreg hsg hS Finset.univ
  have hfull : Finset.univ.filter (fun j' : Fin n ↦ ∃ l ∈ (Finset.univ : Finset (Fin n)),
      activeHigh sys S l j') = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using hhall))
  have hjmem : j ∈ Finset.univ.filter (fun j' : Fin n ↦ ∃ l ∈ (Finset.univ : Finset (Fin n)),
      activeHigh sys S l j') := by rw [hfull]; exact Finset.mem_univ j
  obtain ⟨l, -, q, hqk, hqS, _⟩ := (Finset.mem_filter.mp hjmem).2
  exact ⟨q, ⟨hqk, hqS⟩, fun q' ⟨hq'k, hq'S⟩ ↦
    minSol_highPartSet_subsingleton hS j ⟨hq'S, hq'k⟩ ⟨hqS, hqk⟩⟩

/-- Every low exponent present in a minimal solution `S` of a regular strongly-generic square
system is active in at least one equation `l : Fin n`. -/
theorem minSol_forall_low_exists_activeLow {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) :
    ∀ x ∈ lowFinset k S, ∃ l : Fin n, activeLow sys S l x := by
  intro x hx
  have hxS : x.2.1 ∈ S x.1 := mem_lowFinset_iff.mp hx
  obtain ⟨q, ⟨hqk, hqS⟩, _⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS x.1
  have hne : (fun j' : Fin n ↦ if j' = x.1 then S x.1 \ {x.2.1} else S j') ≠ ⊥ := by
    intro hbot
    have hq_in : q ∈ (fun j' : Fin n ↦ if j' = x.1 then S x.1 \ {x.2.1} else S j') x.1 := by
      simp [hqS, show q ≠ x.2.1 by omega]
    rw [hbot] at hq_in
    exact hq_in
  obtain ⟨l, hl⟩ := minSol_exists_eq_active_of_erase_ne_bot hS hxS hne
  exact ⟨l, hl.1, hl.2⟩

/-- Part 2a of Lemma 5.3: a minimal solution of a regular strongly-generic
square system has at most `n` low exponents in total. -/
theorem minSol_card_low_le {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) :
    (lowFinset k S).card ≤ n := by
  classical
  have hex := minSol_forall_low_exists_activeLow hreg hsg hS
  let f : ↥(lowFinset k S) → Fin n := fun x ↦ Classical.choose (hex x.1 x.2)
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ Subtype.ext <|
    minSol_activeLow_subsingleton hreg S (f x₁)
      (Classical.choose_spec (hex x₁.1 x₁.2))
      (h ▸ Classical.choose_spec (hex x₂.1 x₂.2))
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, Fintype.card_fin] at hle
  exact hle

/-- Exact cardinality relation for a minimal solution of a regular strongly-generic square system:
`∑ j, (S j).ncard = (lowFinset k S).card + n`. -/
theorem minSol_sum_card_eq_card_low_add {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) :
    ∑ j : Fin n, (S j).ncard = (lowFinset k S).card + n := by
  classical
  have hcoord : ∀ j : Fin n,
      (S j).ncard = (Finset.univ.filter (fun α : Fin (k j) ↦ α.1 ∈ S j)).card + 1 := by
    intro j
    obtain ⟨q, ⟨hqk, hqS⟩, hquniq⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS j
    let low_j : Finset (Fin (k j)) := Finset.univ.filter (fun α : Fin (k j) ↦ α.1 ∈ S j)
    let low_j_nat : Finset ℕ := low_j.image Fin.val
    have hSj : S j = insert q (low_j_nat : Set ℕ) := by
      ext α
      simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, low_j_nat, low_j]
      constructor
      · intro hα
        by_cases hαk : k j ≤ α
        · exact Or.inl (hquniq α ⟨hαk, hα⟩)
        · exact Or.inr ⟨⟨α, lt_of_not_ge hαk⟩, hα, rfl⟩
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact hqS
        · exact ha
    have hq_not_mem : q ∉ (low_j_nat : Set ℕ) := by
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and, low_j_nat, low_j]
      intro a _ haq; omega
    calc (S j).ncard
        = (insert q (low_j_nat : Set ℕ)).ncard := by rw [hSj]
      _ = (low_j_nat : Set ℕ).ncard + 1 :=
          Set.ncard_insert_of_notMem hq_not_mem low_j_nat.finite_toSet
      _ = low_j_nat.card + 1 := by rw [Set.ncard_coe_finset]
      _ = low_j.card + 1 := by rw [Finset.card_image_of_injective _ Fin.val_injective]
  have hsigma : (lowFinset k S).card =
      ∑ j : Fin n, (Finset.univ.filter (fun α : Fin (k j) ↦ α.1 ∈ S j)).card := by
    have heq : lowFinset k S = Finset.univ.sigma
        (fun j : Fin n ↦ Finset.univ.filter (fun α : Fin (k j) ↦ α.1 ∈ S j)) := by
      ext ⟨j, α⟩; simp
    rw [heq, Finset.card_sigma]
  rw [hsigma]
  calc ∑ j : Fin n, (S j).ncard
      = ∑ j : Fin n, ((Finset.univ.filter (fun α : Fin (k j) ↦ α.1 ∈ S j)).card + 1) :=
        Finset.sum_congr rfl fun j _ ↦ hcoord j
    _ = (∑ j : Fin n, (Finset.univ.filter (fun α : Fin (k j) ↦ α.1 ∈ S j)).card) +
          ∑ _j : Fin n, 1 := Finset.sum_add_distrib
    _ = (∑ j : Fin n, (Finset.univ.filter (fun α : Fin (k j) ↦ α.1 ∈ S j)).card) + n := by simp

/-- Part 2b of Lemma 5.3: for a regular strongly-generic square system,
every minimal solution satisfies `∑ j, (S j).ncard ≤ 2 * n`. -/
theorem minSol_sum_card_le {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) :
    ∑ j : Fin n, (S j).ncard ≤ 2 * n := by
  have h1 := minSol_sum_card_eq_card_low_add hreg hsg hS
  have h2 := minSol_card_low_le hreg hsg hS
  omega

/-- Top-stratum bijection for Section 6: when a minimal solution `S` of a regular
strongly-generic square system has `n` low exponents (equivalently `∑ j, (S j).ncard = 2 * n`),
there is a bijection `f : Fin n ≃ lowFinset k S` sending each equation `l` to the unique
element of `lowFinset k S` that is active in `sys l` and minimizes `evalA (sys l)` over
`lowFinset k S`. -/
theorem minSol_forall_eq_activeLow_of_card_low_eq {n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) (hcard : (lowFinset k S).card = n) :
    ∃ f : Fin n ≃ ↥(lowFinset k S),
      ∀ l : Fin n,
        activeLow sys S l (f l).1 ∧
        (∀ y ∈ lowFinset k S,
          evalA (sys l) (f l).1.1 (f l).1.2.1 ≤ evalA (sys l) y.1 y.2.1) ∧
        (∀ y ∈ lowFinset k S,
          (∀ z ∈ lowFinset k S,
            evalA (sys l) y.1 y.2.1 ≤ evalA (sys l) z.1 z.2.1) → y = (f l).1) := by
  classical
  have hex := minSol_forall_low_exists_activeLow hreg hsg hS
  let g : ↥(lowFinset k S) → Fin n := fun x ↦ Classical.choose (hex x.1 x.2)
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ Subtype.ext <|
    minSol_activeLow_subsingleton hreg S (g x₁)
      (Classical.choose_spec (hex x₁.1 x₁.2))
      (h ▸ Classical.choose_spec (hex x₂.1 x₂.2))
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by rw [Fintype.card_coe, Fintype.card_fin, hcard]⟩
  let f : Fin n ≃ ↥(lowFinset k S) := (Equiv.ofBijective g hg_bij).symm
  refine ⟨f, fun l ↦ ?_⟩
  have hact : activeLow sys S l (f l).1 := by
    have hgf : g (f l) = l := (Equiv.ofBijective g hg_bij).apply_symm_apply l
    have hspec : activeLow sys S (g (f l)) (f l).1 := Classical.choose_spec (hex (f l).1 (f l).2)
    rwa [hgf] at hspec
  have hmin : ∀ y ∈ lowFinset k S,
      evalA (sys l) (f l).1.1 (f l).1.2.1 ≤ evalA (sys l) y.1 y.2.1 := fun y hy ↦ by
    have hle : ((evalA (sys l) (f l).1.1 (f l).1.2.1 : ℤ) : WithTop ℤ) ≤
        ((evalA (sys l) y.1 y.2.1 : ℤ) : WithTop ℤ) := by
      rw [hact.2]
      exact tropEval_le_evalA_of_mem (mem_lowFinset_iff.mp hy)
    exact WithTop.coe_le_coe.mp hle
  refine ⟨hact, hmin, fun y hy hyle ↦ ?_⟩
  have heq : evalA (sys l) y.1 y.2.1 = evalA (sys l) (f l).1.1 (f l).1.2.1 :=
    le_antisymm (hyle (f l).1 (f l).2) (hmin y hy)
  exact (isRegular_iff.mp (sysIsRegular_iff.mp hreg l)).2 heq

private theorem minSol_high_le_of_lowPart_eq {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    {S S' : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) (hS' : S' ∈ sysMinSolSet sys)
    (hlow : lowPart k S = lowPart k S')
    {q q' : Fin n → ℕ}
    (hq : ∀ j, k j ≤ q j ∧ q j ∈ S j) (hq' : ∀ j, k j ≤ q' j ∧ q' j ∈ S' j) :
    ∀ j : Fin n, q' j ≤ q j := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨j₀, hj₀⟩ := hnot
  have hSne : S ≠ ⊥ := (mem_minNonzero_iff.mp hS).1.2
  have hS'ne : S' ≠ ⊥ := (mem_minNonzero_iff.mp hS').1.2
  choose m hm using fun l : Fin n ↦
    WithTop.ne_top_iff_exists.mp ((tropEval_ne_top_iff (sys l)).mpr hSne)
  choose m' hm' using fun l : Fin n ↦
    WithTop.ne_top_iff_exists.mp ((tropEval_ne_top_iff (sys l)).mpr hS'ne)
  let diff : Fin n → ℤ := fun j ↦ (q' j : ℤ) - (q j : ℤ)
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  let Δ : ℤ := (Finset.univ.image diff).max' (huniv_ne.image diff)
  have hdiff_le : ∀ j : Fin n, diff j ≤ Δ := fun j ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem diff (Finset.mem_univ j))
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by simp only [diff]; omega) (hdiff_le j₀)
  have hm'_le : ∀ l : Fin n, m' l ≤ m l + Δ := fun l ↦ by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le Nat.zero_lt_one (minSol_highDeg_ge hreg hS l).1)
    obtain ⟨q₁, hqk₁, hq₁S, hev₁⟩ := (Finset.mem_filter.mp hj).2
    have hqeq : q₁ = q j :=
      minSol_highPartSet_subsingleton hS j ⟨hq₁S, hqk₁⟩ ⟨(hq j).2, (hq j).1⟩
    subst hqeq
    have heqS : evalA (sys l) j (q j) = m l := WithTop.coe_eq_coe.mp (hev₁.trans (hm l).symm)
    have hleS' : m' l ≤ evalA (sys l) j (q' j) :=
      WithTop.coe_le_coe.mp ((hm' l).trans_le (tropEval_le_evalA_of_mem (hq' j).2))
    have hshift1 := evalA_eq_add_sub_of_ge (sys l) j (hq j).1
    have hshift2 := evalA_eq_add_sub_of_ge (sys l) j (hq' j).1
    have hd := hdiff_le j
    simp only [diff] at hd
    omega
  let Vp : Finset (Fin n) := Finset.univ.filter (fun j ↦ diff j = Δ)
  let Up : Finset (Fin n) := Finset.univ.filter (fun l ↦ m' l = m l + Δ)
  have hVp_ne : Vp.Nonempty := by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.max'_mem _ (huniv_ne.image diff))
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hUp_nolow : ∀ l ∈ Up, ¬ ∃ x, activeLow sys S l x := fun l hl ⟨x, hxS, hxev⟩ ↦ by
    have hxS' : x.2.1 ∈ S' x.1 := by
      have : x ∈ lowPart k S' := hlow ▸ hxS
      exact this
    have hleS' : m' l ≤ evalA (sys l) x.1 x.2.1 :=
      WithTop.coe_le_coe.mp ((hm' l).trans_le (tropEval_le_evalA_of_mem hxS'))
    have heqS : evalA (sys l) x.1 x.2.1 = m l := WithTop.coe_eq_coe.mp (hxev.trans (hm l).symm)
    have hlUp : m' l = m l + Δ := (Finset.mem_filter.mp hl).2
    omega
  have hUp_nbrs : ∀ l ∈ Up, ∀ j, activeHigh sys S l j → j ∈ Vp :=
    fun l hl j ⟨q₁, hqk₁, hq₁S, hev₁⟩ ↦ by
    have hqeq : q₁ = q j :=
      minSol_highPartSet_subsingleton hS j ⟨hq₁S, hqk₁⟩ ⟨(hq j).2, (hq j).1⟩
    subst hqeq
    have heqS : evalA (sys l) j (q j) = m l := WithTop.coe_eq_coe.mp (hev₁.trans (hm l).symm)
    have hleS' : m' l ≤ evalA (sys l) j (q' j) :=
      WithTop.coe_le_coe.mp ((hm' l).trans_le (tropEval_le_evalA_of_mem (hq' j).2))
    have hshift1 := evalA_eq_add_sub_of_ge (sys l) j (hq j).1
    have hshift2 := evalA_eq_add_sub_of_ge (sys l) j (hq' j).1
    have hlUp : m' l = m l + Δ := (Finset.mem_filter.mp hl).2
    have hd := hdiff_le j
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [diff] at hd ⊢
    omega
  have hVp_to_Up : ∀ j ∈ Vp, ∀ l, activeHigh sys S' l j → l ∈ Up :=
    fun j hj l ⟨q₁, hqk₁, hq₁S', hev₁⟩ ↦ by
    have hqeq : q₁ = q' j :=
      minSol_highPartSet_subsingleton hS' j ⟨hq₁S', hqk₁⟩ ⟨(hq' j).2, (hq' j).1⟩
    subst hqeq
    have heqS' : evalA (sys l) j (q' j) = m' l := WithTop.coe_eq_coe.mp (hev₁.trans (hm' l).symm)
    have hleS : m l ≤ evalA (sys l) j (q j) :=
      WithTop.coe_le_coe.mp ((hm l).trans_le (tropEval_le_evalA_of_mem (hq j).2))
    have hshift1 := evalA_eq_add_sub_of_ge (sys l) j (hq j).1
    have hshift2 := evalA_eq_add_sub_of_ge (sys l) j (hq' j).1
    have hjVp : (q' j : ℤ) - (q j : ℤ) = Δ := (Finset.mem_filter.mp hj).2
    have hle_m' := hm'_le l
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hVp_le_Up : Vp.card ≤ Up.card := by
    have hhall := activeHigh_hall hreg hsg hS' Upᶜ
    have hsub :
        Finset.univ.filter (fun j : Fin n ↦ ∃ l ∈ Upᶜ, activeHigh sys S' l j) ⊆ Vpᶜ := by
      intro j hj
      obtain ⟨l, hlUpc, hadj⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_compl.mpr fun hjVp ↦
        Finset.mem_compl.mp hlUpc (hVp_to_Up j hjVp l hadj)
    have hcard_le : Upᶜ.card ≤ Vpᶜ.card := le_trans hhall (Finset.card_le_card hsub)
    have hUsum := Finset.card_add_card_compl Up
    have hVsum := Finset.card_add_card_compl Vp
    omega
  have hforest :=
    card_edges_le_of_noAltCycle (noAltCycle_activeHigh hsg hS) Up Vp (Or.inr hVp_ne)
  have hedge_ge : 2 * Up.card ≤
      ((Up ×ˢ Vp).filter (fun p ↦ activeHigh sys S p.1 p.2)).card := by
    calc 2 * Up.card = ∑ _l ∈ Up, 2 := by simp [mul_comm]
      _ ≤ ∑ l ∈ Up, ∑ j ∈ Vp, if activeHigh sys S l j then 1 else 0 := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        rw [← Finset.card_filter]
        have heq_f :
            Vp.filter (activeHigh sys S l) = Finset.univ.filter (activeHigh sys S l) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨And.right, fun h ↦ ⟨hUp_nbrs l hl j h, h⟩⟩
        rw [heq_f]
        exact (minSol_highDeg_ge hreg hS l).2 (hUp_nolow l hl)
      _ = ((Up ×ˢ Vp).filter (fun p ↦ activeHigh sys S p.1 p.2)).card := by
        rw [Finset.card_filter, Finset.sum_product]
  omega

/-- Part 3 of Lemma 5.3: for a regular strongly-generic square system,
a minimal solution `S ∈ sysMinSolSet sys` is uniquely determined by its low part `lowPart k S`. -/
theorem minSol_eq_of_lowPart_eq {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    {S S' : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) (hS' : S' ∈ sysMinSolSet sys)
    (hlow : lowPart k S = lowPart k S') : S = S' := by
  choose q hq hquniq using minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS
  choose q' hq' hq'uniq using minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS'
  have hle1 := minSol_high_le_of_lowPart_eq hreg hsg hS hS' hlow hq hq'
  have hle2 := minSol_high_le_of_lowPart_eq hreg hsg hS' hS hlow.symm hq' hq
  have hqq' : ∀ j, q j = q' j := fun j ↦ le_antisymm (hle2 j) (hle1 j)
  funext j
  ext α
  by_cases hαk : k j ≤ α
  · exact ⟨fun hα ↦ by rw [hquniq j α ⟨hαk, hα⟩, hqq' j]; exact (hq' j).2,
      fun hα ↦ by rw [hq'uniq j α ⟨hαk, hα⟩, ← hqq' j]; exact (hq j).2⟩
  · have hlt : α < k j := lt_of_not_ge hαk
    change (⟨j, ⟨α, hlt⟩⟩ : Σ j : Fin n, Fin (k j)) ∈ lowPart k S ↔
      (⟨j, ⟨α, hlt⟩⟩ : Σ j : Fin n, Fin (k j)) ∈ lowPart k S'
    rw [hlow]

/-- Full statement of repaired Lemma 5.3: for a regular strongly-generic
square system `sys`, every minimal solution `S ∈ sysMinSolSet sys` has a unique high exponent
`q j ≥ k j` per coordinate, satisfies `∑ j, (S j).ncard ≤ 2 * n`, and its full tuple `S` and
all active slices `activeSlice sys S l j` are uniquely determined by `lowPart k S`. -/
theorem minSol_unique_extended {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) :
    (∀ j : Fin n, ∃! q : ℕ, k j ≤ q ∧ q ∈ S j) ∧
    (∑ j : Fin n, (S j).ncard ≤ 2 * n) ∧
    ∀ S' ∈ sysMinSolSet sys, lowPart k S = lowPart k S' →
      S = S' ∧ ∀ l j : Fin n, activeSlice sys S l j = activeSlice sys S' l j := by
  refine ⟨minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS,
    minSol_sum_card_le hreg hsg hS, fun S' hS' hlow ↦ ?_⟩
  have hSS' := minSol_eq_of_lowPart_eq hreg hsg hS hS' hlow
  exact ⟨hSS', fun l j ↦ by rw [hSS']⟩

end UniqueExtended

/-! ### Holonomicity and upper bound Eq. (63) -/

section HolonomicityAndUpperBound

/-- Every regular strongly-generic square system is holonomic (`(sysMinSolSet sys).Finite`). -/
theorem isHolonomic_of_sysIsRegular_of_sysIsStronglyGeneric {n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) :
    IsHolonomic sys := by
  have hinj : Set.InjOn (lowFinset k) (sysMinSolSet sys) := fun S hS S' hS' h ↦
    minSol_eq_of_lowPart_eq hreg hsg hS hS' (lowFinset_eq_iff_lowPart_eq.mp h)
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

private theorem ncard_sysMinSolSet_le_card_lowFinsets {n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) :
    (sysMinSolSet sys).ncard ≤
      ((Finset.univ : Finset (Finset (Σ j : Fin n, Fin (k j)))).filter
        (fun F ↦ F.card ≤ n)).card := by
  let T := (Finset.univ : Finset (Finset (Σ j : Fin n, Fin (k j)))).filter (fun F ↦ F.card ≤ n)
  have hinj : Set.InjOn (lowFinset k) (sysMinSolSet sys) := fun S hS S' hS' h ↦
    minSol_eq_of_lowPart_eq hreg hsg hS hS' (lowFinset_eq_iff_lowPart_eq.mp h)
  have hsub : lowFinset k '' sysMinSolSet sys ⊆ (T : Set _) := by
    rintro _ ⟨S, hS, rfl⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, minSol_card_low_le hreg hsg hS⟩)
  calc (sysMinSolSet sys).ncard
      = (lowFinset k '' sysMinSolSet sys).ncard := hinj.ncard_image.symm
    _ ≤ (T : Set _).ncard := Set.ncard_le_ncard hsub T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T

/-- Sharper total-order binomial upper bound on `sysMinSolSet sys`:
`#μ(Sol(Σ)) ≤ ∑_{r = 0}^n (∑_j k_j).choose r`. -/
theorem ncard_sysMinSolSet_le_sum_choose {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) :
    (sysMinSolSet sys).ncard ≤ ∑ r ∈ Finset.range (n + 1), (∑ j : Fin n, k j).choose r := by
  let T := (Finset.univ : Finset (Finset (Σ j : Fin n, Fin (k j)))).filter (fun F ↦ F.card ≤ n)
  have hT_eq : T = (Finset.range (n + 1)).biUnion
      (fun r ↦ (Finset.univ : Finset (Σ j : Fin n, Fin (k j))).powersetCard r) := by
    ext F
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨F.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨r, hr, hcard⟩ ↦ by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ)
      (fun r ↦ (Finset.univ : Finset (Σ j : Fin n, Fin (k j))).powersetCard r) := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro F h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hT_card : T.card = ∑ r ∈ Finset.range (n + 1), (∑ j : Fin n, k j).choose r := by
    rw [hT_eq, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_sigma]
    simp
  exact hT_card ▸ ncard_sysMinSolSet_le_card_lowFinsets hreg hsg

/-- Sharper coordinatewise binomial upper bound on `sysMinSolSet sys`:
`#μ(Sol(Σ)) ≤ ∑_{d_1 + ... + d_n ≤ n} ∏_j (k_j).choose (d_j)`. -/
theorem ncard_sysMinSolSet_le_sum_prod_choose {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) :
    (sysMinSolSet sys).ncard ≤
      ∑ d ∈ (Finset.univ : Finset (Fin n → Fin (n + 1))).filter
        (fun d ↦ ∑ j : Fin n, (d j).1 ≤ n), ∏ j : Fin n, (k j).choose (d j).1 := by
  let T := (Finset.univ : Finset (Finset (Σ j : Fin n, Fin (k j)))).filter (fun F ↦ F.card ≤ n)
  let T_tup := (Finset.univ : Finset ((j : Fin n) → Finset (Fin (k j)))).filter
    (fun g ↦ ∑ j : Fin n, (g j).card ≤ n)
  let D := (Finset.univ : Finset (Fin n → Fin (n + 1))).filter
    (fun d ↦ ∑ j : Fin n, (d j).1 ≤ n)
  have hT_eq_tup : T.card = T_tup.card := by
    refine Finset.card_bij (fun F _ j ↦ Finset.univ.filter (fun α : Fin (k j) ↦ ⟨j, α⟩ ∈ F))
      ?_ ?_ ?_
    · intro F hF
      have hcard : F.card ≤ n := (Finset.mem_filter.mp hF).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsig : F = Finset.univ.sigma
          (fun j : Fin n ↦ Finset.univ.filter (fun α : Fin (k j) ↦ ⟨j, α⟩ ∈ F)) := by
        ext ⟨j, α⟩; simp
      rw [hsig, Finset.card_sigma] at hcard
      exact hcard
    · intro F₁ _ F₂ _ h
      ext ⟨j, α⟩
      have hj := congr_fun h j
      have hmem := congr_arg (fun s : Finset (Fin (k j)) ↦ α ∈ s) hj
      simpa using hmem
    · intro g hg
      refine ⟨Finset.univ.sigma g, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.card_sigma]
        exact (Finset.mem_filter.mp hg).2
      · funext j; ext α; simp
  let fiber : (Fin n → Fin (n + 1)) → Finset ((j : Fin n) → Finset (Fin (k j))) := fun d ↦
    Fintype.piFinset (fun j : Fin n ↦ (Finset.univ : Finset (Fin (k j))).powersetCard (d j).1)
  have hT_tup_eq : T_tup = D.biUnion fiber := by
    ext g
    simp only [T_tup, D, fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Fintype.mem_piFinset, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hg
      have hj_le : ∀ j : Fin n, (g j).card < n + 1 := fun j ↦
        Nat.lt_succ_of_le (le_trans
          (Finset.single_le_sum (f := fun i : Fin n ↦ (g i).card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) hg)
      refine ⟨fun j ↦ ⟨(g j).card, hj_le j⟩, ?_, fun _ ↦ rfl⟩
      simpa using hg
    · rintro ⟨d, hd, hg⟩
      calc ∑ j : Fin n, (g j).card = ∑ j : Fin n, (d j).1 :=
            Finset.sum_congr rfl fun j _ ↦ hg j
        _ ≤ n := hd
  have hdisj : Set.PairwiseDisjoint (D : Set (Fin n → Fin (n + 1))) fiber := by
    intro d₁ _ d₂ _ hne
    change Disjoint (fiber d₁) (fiber d₂)
    rw [Finset.disjoint_left]
    intro g h1 h2
    apply hne
    funext j
    have h1j := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp h1 j)).2
    have h2j := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp h2 j)).2
    exact Fin.ext (h1j.symm.trans h2j)
  have hcard_tup : T_tup.card = ∑ d ∈ D, ∏ j : Fin n, (k j).choose (d j).1 := by
    rw [hT_tup_eq, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc (sysMinSolSet sys).ncard ≤ T.card := ncard_sysMinSolSet_le_card_lowFinsets hreg hsg
    _ = T_tup.card := hT_eq_tup
    _ = ∑ d ∈ D, ∏ j : Fin n, (k j).choose (d j).1 := hcard_tup

/-- Eq. (63): upper bound on the number of minimal solutions of a regular
strongly-generic square system:
`#μ(Sol(Σ)) ≤ ∑_{d_1 + ... + d_n ≤ n} ∏_j (k_j + d_j - 1).choose (d_j)`. -/
theorem ncard_sysMinSolSet_le_bound60 {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) :
    (sysMinSolSet sys).ncard ≤
      ∑ d ∈ (Finset.univ : Finset (Fin n → Fin (n + 1))).filter
        (fun d ↦ ∑ j : Fin n, (d j).1 ≤ n),
        ∏ j : Fin n, (k j + (d j).1 - 1).choose (d j).1 := by
  refine le_trans (ncard_sysMinSolSet_le_sum_prod_choose hreg hsg) ?_
  refine Finset.sum_le_sum fun d _ ↦ Finset.prod_le_prod fun j _ ↦ ?_
  by_cases hd0 : (d j).1 = 0
  · simp [hd0]
  · exact Nat.choose_le_choose (d j).1 (by omega)

end HolonomicityAndUpperBound

end Papers.arxiv_2503_23703

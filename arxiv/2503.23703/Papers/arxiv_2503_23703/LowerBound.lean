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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2503_23703.GeneralBounds
public import Papers.arxiv_2503_23703.Systems

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Holonomicity of Regular Generic Systems and Cyclic Lower Bounds

This module formalizes Proposition 4.1 (ii) (holonomicity of regular generic square
systems) and the Section 5 lower-bound construction and counting results of Grigoriev and Garay
López, *Minimal solutions of tropical linear differential systems* (`arXiv:2503.23703v1`):

- Acyclicity of `activeHigh sys S` from Eq. (16) alone
  (`noAltCycle_activeHigh_of_inj_tropDet`) and holonomicity of every regular square system with
  injective tropical determinant (`isHolonomic_of_sysIsRegular_of_inj_tropDet`,
  `isHolonomic_of_sysIsRegular_of_sysIsGeneric`), proving Proposition 4.1 (ii)
  without requiring `SysIsStronglyGeneric`.
- Cyclic predecessor `cycPrev`, cyclic independent sets `IsCyclicIndep` of $C_n$, and the
  partition `P ⊔ P.image cycPrev ⊔ lowerFreeSet P = Finset.univ`.
- Theorem 5.1: explicit minimal solutions `lowerSol` for every regular strongly-generic
  square system satisfying the cyclic coefficient inequalities `SysSatisfiesLowerIneqs`, together
  with exact active slices and minimal-solution membership (`lowerSol_isSysSol`,
  `lowerSol_activeSlice_eq`, `lowerSol_mem_sysMinSolSet`).
- Remark 5.2 and Remark 6.6 (ii): exact cardinality identities, global
  injectivity across independent sets and index choices, per-independent-set count, the total
  independent-set lower bound `ncard_sysMinSolSet_ge_sum_cyclicIndep`, existence of witnessing
  systems `exists_sys_lower_bound`, and the $n = 3$ specialization `(5 * m ^ 3 + 3 * m ^ 2) / 2`
  (`ncard_sysMinSolSet_ge_three`, `ncard_sysMinSolSet_ge_three_real`,
  `exists_sys_three_lower_bound`).

## Main declarations

* `noAltCycle_activeHigh_of_inj_tropDet`, `isHolonomic_of_sysIsRegular_of_inj_tropDet`,
  `isHolonomic_of_sysIsRegular_of_sysIsGeneric`: Proposition 4.1 (ii).
* `cycPrev`, `IsCyclicIndep`, `lowerFreeSet`, `lowerPartition_disjoint`, `lowerPartition_union`:
  cyclic independent sets and index partition.
* `lowerHighExp`, `lowerSol`, `lowerSol_isSysSol`, `lowerSol_activeSlice_eq`,
  `lowerSol_mem_sysMinSolSet`: Theorem 5.1.
* `lowerSol_sum_activeSlice_ncard`, `lowerSol_sum_ncard_eq_two_mul`, `lowerSol_injective`,
  `card_lowerConfigs_eq`, `ncard_sysMinSolSet_ge_sum_cyclicIndep`, `exists_sys_lower_bound`,
  `ncard_sysMinSolSet_ge_three`, `ncard_sysMinSolSet_ge_three_real`,
  `exists_sys_three_lower_bound`: Remark 5.2 and $n = 3$ lower bound.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.23703v1`), Section 4 (Proposition 4.1 (ii)),
Section 5 (Theorem 5.1, Remark 5.2), and Section 6 (Remark 6.6 (ii)).
-/

public section

namespace Papers.arxiv_2503_23703

/-! ### Proposition 4.1 (ii): holonomicity of regular generic square systems -/

section RegularGenericHolonomic

/-- Eq. (16) (injectivity of the tropical determinant permutation sums) already
implies that the active-high bipartite graph `activeHigh sys S` of any minimal solution `S` has
no simple alternating cycle. -/
theorem noAltCycle_activeHigh_of_inj_tropDet {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (h61 : Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      ∑ l : Fin n, evalA (sys l) (σ l) (k (σ l))))
    {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) :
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
    have hval := DFunLike.congr_fun heq (l (c t₀))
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
  exact hσ_ne (h61 hsum_eq)

/-- Every regular square system satisfying Eq. (16) (injective tropical determinant
permutation sums) is holonomic: its minimal nonzero solution set is finite. -/
theorem isHolonomic_of_sysIsRegular_of_inj_tropDet {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys)
    (h61 : Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      ∑ l : Fin n, evalA (sys l) (σ l) (k (σ l)))) :
    IsHolonomic sys := by
  classical
  by_cases hn : n = 0
  · subst hn
    exact Set.toFinite _
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
    let g : Fin n × Fin n × (Σ j : Fin n, Fin (k j)) → ℕ := fun p ↦
      (evalA (sys p.1) p.2.2.1 p.2.2.2.1 -
        evalA (sys p.1) p.2.1 (k p.2.1) + (k p.2.1 : ℤ)).toNat
    let B : ℕ := max (Finset.univ.sup k) (Finset.univ.sup g)
    have hsub : sysMinSolSet sys ⊆ {S : Fin n → Set ℕ | ∀ j : Fin n, S j ⊆ Set.Iic B} := by
      intro S hS
      have hlow_ne : (lowPart k S).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hnolow : ∀ l : Fin n, ¬ ∃ x, activeLow sys S l x := fun l ⟨x, hxS, _⟩ ↦ by
          have : x ∈ lowPart k S := hxS
          rw [hempty] at this
          exact this
        have hacyc := noAltCycle_activeHigh_of_inj_tropDet h61 hS
        have hforest := card_edges_le_of_noAltCycle (adj := activeHigh sys S) hacyc
          Finset.univ Finset.univ (Or.inl huniv_ne)
        have hedge_ge : 2 * n ≤
            ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦
              activeHigh sys S p.1 p.2)).card := by
          calc 2 * n = ∑ _l : Fin n, 2 := by simp [mul_comm]
            _ ≤ ∑ l : Fin n, (Finset.univ.filter (activeHigh sys S l)).card :=
              Finset.sum_le_sum fun l _ ↦ (minSol_highDeg_ge hreg hS l).2 (hnolow l)
            _ = ∑ l : Fin n, ∑ j : Fin n, if activeHigh sys S l j then 1 else 0 :=
              Finset.sum_congr rfl fun l _ ↦ Finset.card_filter _ _
            _ = ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦
                activeHigh sys S p.1 p.2)).card := by
              rw [Finset.card_filter, Finset.sum_product]
        simp only [Finset.card_univ, Fintype.card_fin] at hforest
        omega
      obtain ⟨x₀, hx₀S⟩ := hlow_ne
      intro j q hqS
      by_cases hqk : q < k j
      · exact le_trans hqk.le
          (le_trans (Finset.le_sup (f := k) (Finset.mem_univ j)) (le_max_left _ _))
      · have hk_le : k j ≤ q := Nat.le_of_not_lt hqk
        have hne_erase : (fun j' : Fin n ↦ if j' = j then S j \ {q} else S j') ≠ ⊥ := by
          intro hbot
          have hx_in : x₀.2.1 ∈ (fun j' : Fin n ↦ if j' = j then S j \ {q} else S j') x₀.1 := by
            by_cases hxj : x₀.1 = j
            · simp only [hxj, ite_true, Set.mem_sdiff, Set.mem_singleton_iff]
              refine ⟨hxj ▸ hx₀S, fun heq ↦ ?_⟩
              have hlt : x₀.2.1 < k j := hxj ▸ x₀.2.2
              omega
            · simp only [hxj, ite_false]
              exact hx₀S
          rw [hbot] at hx_in
          exact hx_in
        obtain ⟨l, hl⟩ := minSol_exists_eq_active_of_erase_ne_bot hS hqS hne_erase
        have hle_eval : evalA (sys l) j q ≤ evalA (sys l) x₀.1 x₀.2.1 :=
          WithTop.coe_le_coe.mp (hl.2.trans_le (tropEval_le_evalA_of_mem hx₀S))
        rw [evalA_eq_add_sub_of_ge (sys l) j hk_le] at hle_eval
        have hq_le_toNat : q ≤ g (l, j, x₀) := by
          dsimp only [g]
          omega
        have hle_sup : g (l, j, x₀) ≤ Finset.univ.sup g :=
          Finset.le_sup (f := g) (Finset.mem_univ (l, j, x₀))
        exact le_trans hq_le_toNat (le_trans hle_sup (le_max_right _ _))
    have hfin_box : ∀ M : ℕ, {S : Fin n → Set ℕ | ∀ j : Fin n, S j ⊆ Set.Iic M}.Finite := by
      intro M
      let f : {S : Fin n → Set ℕ // ∀ j : Fin n, S j ⊆ Set.Iic M} →
          (Fin n → Finset (Fin (M + 1))) :=
        fun S j ↦ Finset.univ.filter (fun α : Fin (M + 1) ↦ α.1 ∈ S.1 j)
      have hf_inj : Function.Injective f := by
        intro ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ heq
        apply Subtype.ext
        funext j
        ext α
        by_cases hα : α ≤ M
        · have hmem := congr_arg (fun g : Fin n → Finset (Fin (M + 1)) ↦
            (⟨α, Nat.lt_succ_of_le hα⟩ : Fin (M + 1)) ∈ g j) heq
          simpa [f] using hmem
        · exact ⟨fun h ↦ absurd (h₁ j h) hα, fun h ↦ absurd (h₂ j h) hα⟩
      exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)
    exact (hfin_box B).subset hsub

/-- Proposition 4.1 (ii): every regular generic square system is holonomic. -/
theorem isHolonomic_of_sysIsRegular_of_sysIsGeneric {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys) : IsHolonomic sys :=
  isHolonomic_of_sysIsRegular_of_inj_tropDet hreg (sysIsGeneric_def.mp hgen).1

end RegularGenericHolonomic

/-! ### Cyclic predecessor and independent sets of the $n$-cycle -/

section CyclicIndependentSets

/-- Cyclic predecessor on `Fin n`: $l \mapsto (l - 1) \bmod n$. -/
@[expose]
def cycPrev {n : ℕ} (l : Fin n) : Fin n :=
  ⟨(l.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos l)⟩

/-- Value of `cycPrev l`. -/
@[simp, grind =]
theorem cycPrev_val {n : ℕ} (l : Fin n) : (cycPrev l).1 = (l.1 + n - 1) % n := rfl

/-- `cycNext (cycPrev l) = l`. -/
@[simp, grind =]
theorem cycNext_cycPrev {n : ℕ} (l : Fin n) : cycNext (cycPrev l) = l := by
  ext
  simp only [cycNext_val, cycPrev_val]
  by_cases hl : l.1 = 0
  · have hpos : 0 < n := Fin.pos l
    have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hl, Nat.zero_add, h1, show n - 1 + 1 = n by omega, Nat.mod_self]
  · have h1 : (l.1 + n - 1) % n = l.1 - 1 := by
      rw [show l.1 + n - 1 = (l.1 - 1) + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show l.1 - 1 + 1 = l.1 by omega, Nat.mod_eq_of_lt l.2]

/-- `cycPrev (cycNext l) = l`. -/
@[simp, grind =]
theorem cycPrev_cycNext {n : ℕ} (l : Fin n) : cycPrev (cycNext l) = l := by
  ext
  simp only [cycPrev_val, cycNext_val]
  by_cases hlt : l.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt, show l.1 + 1 + n - 1 = l.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt l.2]
  · have hlast : l.1 + 1 = n := by omega
    rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- `cycPrev` is injective on `Fin n`. -/
theorem cycPrev_injective {n : ℕ} : Function.Injective (@cycPrev n) := fun a b h ↦ by
  have := congr_arg cycNext h
  simpa using this

/-- `cycNext l = p ↔ l = cycPrev p`. -/
theorem cycNext_eq_iff {n : ℕ} {l p : Fin n} : cycNext l = p ↔ l = cycPrev p :=
  ⟨fun h ↦ by rw [← h, cycPrev_cycNext], fun h ↦ by rw [h, cycNext_cycPrev]⟩

/-- For $n \ge 2$, `cycPrev l ≠ l`. -/
theorem cycPrev_ne_self {n : ℕ} (hn : 2 ≤ n) (l : Fin n) : cycPrev l ≠ l := fun h ↦
  cycNext_ne_self hn l (by rw [← h, cycNext_cycPrev]; exact h.symm)

/-- A subset `P : Finset (Fin n)` is a cyclic independent set of $C_n$ if no two cyclic neighbors
both belong to `P` (equivalently $p_{j+1} \ge p_j + 2 \pmod n$). -/
def IsCyclicIndep {n : ℕ} (P : Finset (Fin n)) : Prop :=
  ∀ p ∈ P, cycNext p ∉ P

/-- Definitional expansion of `IsCyclicIndep`. -/
theorem isCyclicIndep_def {n : ℕ} (P : Finset (Fin n)) :
    IsCyclicIndep P ↔ ∀ p ∈ P, cycNext p ∉ P := Iff.rfl

/-- Decidability of `IsCyclicIndep` on `Finset (Fin n)`. -/
instance instDecidablePredIsCyclicIndep {n : ℕ} : DecidablePred (@IsCyclicIndep n) :=
  fun P ↦ inferInstanceAs (Decidable (∀ p ∈ P, cycNext p ∉ P))

/-- The free index set `Finset.univ \ (P ∪ P.image cycPrev)` of indices $r \ne p_j, p_j - 1 \pmod n$
associated to a cyclic independent set `P`. -/
def lowerFreeSet {n : ℕ} (P : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ (P ∪ P.image cycPrev)

/-- Membership characterization of `lowerFreeSet P`. -/
@[simp, grind =]
theorem mem_lowerFreeSet_iff {n : ℕ} {P : Finset (Fin n)} {r : Fin n} :
    r ∈ lowerFreeSet P ↔ r ∉ P ∧ cycNext r ∉ P := by
  simp only [lowerFreeSet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image, not_or, not_exists, not_and]
  refine and_congr Iff.rfl ⟨fun h hnext ↦ h (cycNext r) hnext (cycPrev_cycNext r),
    fun h p hp heq ↦ h (by rw [← heq, cycNext_cycPrev]; exact hp)⟩

/-- Pairwise disjointness of the three sets `P`, `P.image cycPrev`, and `lowerFreeSet P`
for any cyclic independent set `P`. -/
theorem lowerPartition_disjoint {n : ℕ} {P : Finset (Fin n)} (hP : IsCyclicIndep P) :
    Disjoint P (P.image cycPrev) ∧
    Disjoint P (lowerFreeSet P) ∧
    Disjoint (P.image cycPrev) (lowerFreeSet P) := by
  refine ⟨Finset.disjoint_left.mpr fun x hxP hximg ↦ ?_,
    Finset.disjoint_left.mpr fun x hxP hxfree ↦ (mem_lowerFreeSet_iff.mp hxfree).1 hxP,
    Finset.disjoint_left.mpr fun x hximg hxfree ↦ ?_⟩
  · obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hximg
    exact hP (cycPrev p) hxP (by simpa using hpP)
  · obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hximg
    exact (mem_lowerFreeSet_iff.mp hxfree).2 (by simpa using hpP)

/-- `P ∪ P.image cycPrev ∪ lowerFreeSet P = Finset.univ`. -/
theorem lowerPartition_union {n : ℕ} (P : Finset (Fin n)) :
    P ∪ P.image cycPrev ∪ lowerFreeSet P = Finset.univ := by
  ext x
  simp [lowerFreeSet]

end CyclicIndependentSets

/-! ### Theorem 5.1: explicit minimal solutions under cyclic inequalities -/

section LowerBoundConstruction

private lemma evalA_diag_of_lowerIneqs {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) (l : Fin n) {α : ℕ} (hα : α ≤ k l) :
    evalA (sys l) l α = sys l l ⟨α, Nat.lt_succ_of_le hα⟩ := by
  have hstep := hineq.1 l
  have hanti : ∀ (a b : Fin (k l + 1)), a.1 < b.1 →
      sys l l b - (b.1 : ℤ) < sys l l a - (a.1 : ℤ) := by
    intro a b hab
    have hind : ∀ (d : ℕ) (hd : a.1 + d + 1 ≤ k l),
        sys l l ⟨a.1 + d + 1, by omega⟩ - ((a.1 + d + 1 : ℕ) : ℤ) <
          sys l l a - (a.1 : ℤ) := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hs := hstep ⟨a.1, by omega⟩
        have h1 : (⟨a.1, by omega⟩ : Fin (k l)).succ = ⟨a.1 + 0 + 1, by omega⟩ := Fin.ext (by simp)
        have h2 : (⟨a.1, by omega⟩ : Fin (k l)).castSucc = a := Fin.ext rfl
        rw [h1, h2] at hs; omega
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hs := hstep ⟨a.1 + d + 1, by omega⟩
        have h1 : (⟨a.1 + d + 1, by omega⟩ : Fin (k l)).succ =
            ⟨a.1 + (d + 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
        have h2 : (⟨a.1 + d + 1, by omega⟩ : Fin (k l)).castSucc =
            ⟨a.1 + d + 1, by omega⟩ := Fin.ext rfl
        rw [h1, h2] at hs; omega
    have hb_eq : b = ⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
    have hlt := hind (b.1 - a.1 - 1) (by omega)
    rw [← hb_eq] at hlt
    have hval : (a.1 + (b.1 - a.1 - 1) + 1 : ℕ) = b.1 := by omega
    rw [hval] at hlt; exact hlt
  rw [evalA_eq_evalA1]
  apply le_antisymm (by simpa using evalA1_le (sys l l) ⟨α, Nat.lt_succ_of_le hα⟩ le_rfl)
  refine le_evalA1_iff.mpr fun i hi ↦ ?_
  rcases lt_or_eq_of_le hi with hlt | heq
  · have := hanti i ⟨α, Nat.lt_succ_of_le hα⟩ hlt; dsimp only at this; omega
  · obtain rfl : i = ⟨α, Nat.lt_succ_of_le hα⟩ := Fin.ext heq; omega

private lemma evalA_diag_strictAnti {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) (l : Fin n) {α β : ℕ} (hαβ : α < β) (hβ : β ≤ k l) :
    evalA (sys l) l β < evalA (sys l) l α := by
  rw [evalA_diag_of_lowerIneqs hineq l (le_trans hαβ.le hβ),
    evalA_diag_of_lowerIneqs hineq l hβ]
  have hstep := hineq.1 l
  have hind : ∀ (d : ℕ) (hd : α + d + 1 ≤ k l),
      sys l l ⟨α + d + 1, by omega⟩ < sys l l ⟨α, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hs := hstep ⟨α, by omega⟩
      have h1 : (⟨α, by omega⟩ : Fin (k l)).succ = ⟨α + 0 + 1, by omega⟩ := Fin.ext (by simp)
      have h2 : (⟨α, by omega⟩ : Fin (k l)).castSucc = ⟨α, by omega⟩ := Fin.ext rfl
      rw [h1, h2] at hs; omega
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hs := hstep ⟨α + d + 1, by omega⟩
      have h1 : (⟨α + d + 1, by omega⟩ : Fin (k l)).succ =
          ⟨α + (d + 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
      have h2 : (⟨α + d + 1, by omega⟩ : Fin (k l)).castSucc =
          ⟨α + d + 1, by omega⟩ := Fin.ext rfl
      rw [h1, h2] at hs; omega
  have hlt := hind (β - α - 1) (by omega)
  have hval : (⟨α + (β - α - 1) + 1, by omega⟩ : Fin (k l + 1)) = ⟨β, Nat.lt_succ_of_le hβ⟩ :=
    Fin.ext (by simp; omega)
  rw [hval] at hlt; exact hlt

private lemma evalA_cycNext_of_lowerIneqs {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) (l : Fin n) (α : ℕ) :
    evalA (sys l) (cycNext l) α =
      sys l (cycNext l) ⟨0, Nat.zero_lt_succ _⟩ + (α : ℤ) := by
  have hstep := hineq.2.1 l
  have hmono : ∀ i : Fin (k (cycNext l) + 1),
      sys l (cycNext l) ⟨0, Nat.zero_lt_succ _⟩ + (i.1 : ℤ) ≤ sys l (cycNext l) i := by
    intro ⟨m, hm⟩
    induction m with
    | zero => simp
    | succ m ih =>
      have hprev := ih (by omega)
      have hs := hstep ⟨m, by omega⟩
      have h1 : (⟨m, by omega⟩ : Fin (k (cycNext l))).succ = ⟨m + 1, hm⟩ := Fin.ext rfl
      have h2 : (⟨m, by omega⟩ : Fin (k (cycNext l))).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
      rw [h1, h2] at hs
      dsimp only at hprev ⊢
      omega
  rw [evalA_eq_evalA1]
  apply le_antisymm
  · simpa using evalA1_le (sys l (cycNext l)) ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_le α)
  · refine le_evalA1_iff.mpr fun i _ ↦ ?_
    have := hmono i; omega

private lemma cycNext_top_ge_evalA {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) (l : Fin n) {β : ℕ} (hβ : β ≤ k (cycNext l)) :
    evalA (sys l) (cycNext l) β ≤
      sys l (cycNext l) ⟨k (cycNext l), Nat.lt_succ_self _⟩ := by
  rw [evalA_cycNext_of_lowerIneqs hineq l β]
  have hstep := hineq.2.1 l
  have hmono : ∀ (m : ℕ) (hm : m ≤ k (cycNext l)),
      sys l (cycNext l) ⟨0, Nat.zero_lt_succ _⟩ + (m : ℤ) ≤
        sys l (cycNext l) ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hs := hstep ⟨m, by omega⟩
      have h1 : (⟨m, by omega⟩ : Fin (k (cycNext l))).succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
      have h2 : (⟨m, by omega⟩ : Fin (k (cycNext l))).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
      rw [h1, h2] at hs; omega
  have htop := hmono (k (cycNext l)) le_rfl
  omega

private lemma evalA_other_gt_cycNext {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) (l j : Fin n) (hjl : j ≠ l) (hjc : j ≠ cycNext l)
    (α : ℕ) :
    sys l (cycNext l) ⟨k (cycNext l), Nat.lt_succ_self _⟩ < evalA (sys l) j α := by
  obtain ⟨i, _, hi⟩ := exists_evalA1_eq (sys l j) α
  have hgt := hineq.2.2.2 l j hjl hjc i
  rw [evalA_eq_evalA1, hi]
  have hik : i.1 ≤ k j := Nat.lt_succ_iff.mp i.2
  omega

private lemma evalA_diag_lt_cycNext {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) (l : Fin n) {α : ℕ} (hα : α ≤ k l) (β : ℕ) :
    evalA (sys l) l α < evalA (sys l) (cycNext l) β := by
  have h0 : evalA (sys l) l α ≤ evalA (sys l) l 0 := by
    rcases Nat.eq_zero_or_pos α with rfl | hpos
    · exact le_rfl
    · exact (evalA_diag_strictAnti hineq l hpos hα).le
  rw [evalA_diag_of_lowerIneqs hineq l (Nat.zero_le _)] at h0
  rw [evalA_cycNext_of_lowerIneqs hineq l β]
  have h53 := hineq.2.2.1 l
  omega

/-- Target evaluation value in equation `l` for the lower-bound solution associated to cyclic
independent set `P` and low index choices `(i1, i2, ir)`. -/
def lowerTarget {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) {P : Finset (Fin n)}
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) (l : Fin n) : ℤ :=
  if hP : l ∈ P then evalA (sys l) l (i2 l hP).1
  else if hN : cycNext l ∈ P then evalA (sys l) (cycNext l) (i1 (cycNext l) hN).1
  else evalA (sys l) l (ir l (mem_lowerFreeSet_iff.mpr ⟨hP, hN⟩)).1

/-- High exponent $q_l > k_l$ solving $A_{q_l, l}(P_l) = \mathrm{lowerTarget}(l)$ in Theorem 5.1. -/
def lowerHighExp {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) {P : Finset (Fin n)}
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) (l : Fin n) : ℕ :=
  (lowerTarget sys i1 i2 ir l - evalA (sys l) l (k l) + (k l : ℤ)).toNat

/-- Explicit minimal solution $S = (S_{u_1}, \dots, S_{u_n})$ of Theorem 5.1 (Eq. (62)). -/
def lowerSol {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) {P : Finset (Fin n)}
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) : Fin n → Set ℕ :=
  fun l ↦
    if hP : l ∈ P then {(i1 l hP).1, (i2 l hP).1, lowerHighExp sys i1 i2 ir l}
    else if hN : cycNext l ∈ P then {lowerHighExp sys i1 i2 ir l}
    else {(ir l (mem_lowerFreeSet_iff.mpr ⟨hP, hN⟩)).1, lowerHighExp sys i1 i2 ir l}

/-- `lowerSol` coordinate value for `p ∈ P`. -/
theorem lowerSol_apply_of_mem {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k} {P : Finset (Fin n)}
    {i1 i2 : (p : Fin n) → p ∈ P → Fin (k p)}
    {ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)} {p : Fin n} (hp : p ∈ P) :
    lowerSol sys i1 i2 ir p = {(i1 p hp).1, (i2 p hp).1, lowerHighExp sys i1 i2 ir p} := by
  simp [lowerSol, hp]

/-- `lowerSol` coordinate value for `l` with `cycNext l ∈ P` (for cyclic independent `P`). -/
theorem lowerSol_apply_of_cycNext_mem {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    {P : Finset (Fin n)} (hP : IsCyclicIndep P)
    {i1 i2 : (p : Fin n) → p ∈ P → Fin (k p)}
    {ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)} {l : Fin n} (hN : cycNext l ∈ P) :
    lowerSol sys i1 i2 ir l = {lowerHighExp sys i1 i2 ir l} := by
  have hlnot : l ∉ P := fun hlP ↦ hP l hlP hN
  simp [lowerSol, hlnot, hN]

/-- `lowerSol` coordinate value for `r ∈ lowerFreeSet P`. -/
theorem lowerSol_apply_of_mem_free {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    {P : Finset (Fin n)}
    {i1 i2 : (p : Fin n) → p ∈ P → Fin (k p)}
    {ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)} {r : Fin n} (hr : r ∈ lowerFreeSet P) :
    lowerSol sys i1 i2 ir r = {(ir r hr).1, lowerHighExp sys i1 i2 ir r} := by
  obtain ⟨h1, h2⟩ := mem_lowerFreeSet_iff.mp hr
  simp [lowerSol, h1, h2]

/-- Every high exponent `lowerHighExp` is strictly larger than `k l`. -/
theorem k_lt_lowerHighExp {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) {P : Finset (Fin n)}
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) (l : Fin n) :
    k l < lowerHighExp sys i1 i2 ir l := by
  have hlt : evalA (sys l) l (k l) < lowerTarget sys i1 i2 ir l := by
    simp only [lowerTarget]
    split_ifs with hP hN
    · exact evalA_diag_strictAnti hineq l (i2 l hP).2 le_rfl
    · exact evalA_diag_lt_cycNext hineq l le_rfl (i1 (cycNext l) hN).1
    · exact evalA_diag_strictAnti hineq l (ir l _).2 le_rfl
  simp only [lowerHighExp]
  omega

/-- `evalA (sys l) l (lowerHighExp ... l) = lowerTarget ... l`. -/
theorem evalA_lowerHighExp_eq {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) {P : Finset (Fin n)}
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) (l : Fin n) :
    evalA (sys l) l (lowerHighExp sys i1 i2 ir l) = lowerTarget sys i1 i2 ir l := by
  have hgt := k_lt_lowerHighExp hineq i1 i2 ir l
  rw [evalA_eq_add_sub_of_ge (sys l) l hgt.le]
  have hlt : evalA (sys l) l (k l) < lowerTarget sys i1 i2 ir l := by
    simp only [lowerTarget]
    split_ifs with hP hN
    · exact evalA_diag_strictAnti hineq l (i2 l hP).2 le_rfl
    · exact evalA_diag_lt_cycNext hineq l le_rfl (i1 (cycNext l) hN).1
    · exact evalA_diag_strictAnti hineq l (ir l _).2 le_rfl
  simp only [lowerHighExp]
  omega

/-- Every coordinate `l` of `lowerSol` contains `lowerHighExp ... l`. -/
theorem lowerHighExp_mem_lowerSol {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    {P : Finset (Fin n)}
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) (l : Fin n) :
    lowerHighExp sys i1 i2 ir l ∈ lowerSol sys i1 i2 ir l := by
  simp only [lowerSol]
  split_ifs <;> simp

/-- Every coordinate of `lowerSol` is finite. -/
theorem lowerSol_finite {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k} {P : Finset (Fin n)}
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) (l : Fin n) :
    (lowerSol sys i1 i2 ir l).Finite := by
  simp only [lowerSol]
  split_ifs <;> simp

/-- `lowerSol` is never `⊥` when `n ≥ 1`. -/
theorem lowerSol_ne_bot {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} {sys : TLDESystem n k}
    {P : Finset (Fin n)}
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) :
    lowerSol sys i1 i2 ir ≠ ⊥ := fun hbot ↦ by
  have hmem := lowerHighExp_mem_lowerSol (sys := sys) i1 i2 ir ⟨0, by omega⟩
  rw [hbot] at hmem
  exact hmem

/-- `lowerTarget ... l` is strictly bounded above by `sys l (cycNext l) (k (cycNext l))` for all
equations `l` except possibly equality when `i1 = k`, which cannot occur since `i1 < k`. -/
private lemma lowerTarget_le_cycNext_top {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) {P : Finset (Fin n)}
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) (l : Fin n) :
    lowerTarget sys i1 i2 ir l ≤
      sys l (cycNext l) ⟨k (cycNext l), Nat.lt_succ_self _⟩ := by
  simp only [lowerTarget]
  split_ifs with hP hN
  · exact le_trans (evalA_diag_lt_cycNext hineq l (i2 l hP).2.le 0).le
      (cycNext_top_ge_evalA hineq l (Nat.zero_le _))
  · exact cycNext_top_ge_evalA hineq l (i1 (cycNext l) hN).2.le
  · exact le_trans (evalA_diag_lt_cycNext hineq l (ir l _).2.le 0).le
      (cycNext_top_ge_evalA hineq l (Nat.zero_le _))

/-- Strictly minimal evaluation lemma for `lowerSol`: for every equation `l` and every `(j, α)`
with `α ∈ lowerSol ... j`, `lowerTarget ... l ≤ evalA (sys l) j α`, with equality iff `(j, α)` is
one of the two designated active monomials of equation `l`. -/
private lemma lowerSol_evalA_ge_and_eq_iff {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hineq : SysSatisfiesLowerIneqs sys)
    {P : Finset (Fin n)} (hP : IsCyclicIndep P)
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (hi12 : ∀ p hp, (i1 p hp).1 ≤ (i2 p hp).1)
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) (l j : Fin n) {α : ℕ}
    (hα : α ∈ lowerSol sys i1 i2 ir j) :
    lowerTarget sys i1 i2 ir l ≤ evalA (sys l) j α ∧
    (evalA (sys l) j α = lowerTarget sys i1 i2 ir l ↔
      (j = l ∧ α = lowerHighExp sys i1 i2 ir l) ∨
      (∃ h : l ∈ P, j = l ∧ α = (i2 l h).1) ∨
      (∃ h : cycNext l ∈ P, j = cycNext l ∧ α = (i1 (cycNext l) h).1) ∨
      (∃ h : l ∈ lowerFreeSet P, j = l ∧ α = (ir l h).1)) := by
  have hqgt : ∀ u, k u < lowerHighExp sys i1 i2 ir u := k_lt_lowerHighExp hineq i1 i2 ir
  have hqev : ∀ u, evalA (sys u) u (lowerHighExp sys i1 i2 ir u) = lowerTarget sys i1 i2 ir u :=
    evalA_lowerHighExp_eq hineq i1 i2 ir
  by_cases hjl : j = l
  · subst j
    by_cases hP_l : l ∈ P
    · rw [lowerSol_apply_of_mem hP_l] at hα
      have hN_l : cycNext l ∉ P := hP l hP_l
      have hfree_l : l ∉ lowerFreeSet P := fun hf ↦ (mem_lowerFreeSet_iff.mp hf).1 hP_l
      have htar : lowerTarget sys i1 i2 ir l = evalA (sys l) l (i2 l hP_l).1 := by
        simp [lowerTarget, hP_l]
      rcases hα with rfl | rfl | rfl
      · have hle : evalA (sys l) l (i2 l hP_l).1 ≤ evalA (sys l) l (i1 l hP_l).1 := by
          rcases lt_or_eq_of_le (hi12 l hP_l) with hlt | heq
          · exact (evalA_diag_strictAnti hineq l hlt (i2 l hP_l).2.le).le
          · rw [heq]
        refine ⟨by rw [htar]; exact hle, ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
        · have hi_eq : (i1 l hP_l).1 = (i2 l hP_l).1 := by
            rcases lt_or_eq_of_le (hi12 l hP_l) with hlt | heq'
            · exact absurd (heq.trans htar) (evalA_diag_strictAnti hineq l hlt (i2 l hP_l).2.le).ne'
            · exact heq'
          exact Or.inr (Or.inl ⟨hP_l, rfl, hi_eq⟩)
        · rcases h with ⟨_, hq⟩ | ⟨_, _, heq⟩ | ⟨hN, _, _⟩ | ⟨hf, _, _⟩
          · exact absurd hq (by have := hqgt l; have := (i1 l hP_l).2; omega)
          · rw [htar, heq]
          · exact (hN_l hN).elim
          · exact (hfree_l hf).elim
      · exact ⟨by rw [htar], ⟨fun _ ↦ Or.inr (Or.inl ⟨hP_l, rfl, rfl⟩), fun _ ↦ htar.symm⟩⟩
      · exact ⟨by rw [hqev l], ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun _ ↦ hqev l⟩⟩
    · by_cases hN_l : cycNext l ∈ P
      · rw [lowerSol_apply_of_cycNext_mem hP hN_l] at hα
        rcases hα with rfl
        exact ⟨by rw [hqev l], ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun _ ↦ hqev l⟩⟩
      · have hfree_l : l ∈ lowerFreeSet P := mem_lowerFreeSet_iff.mpr ⟨hP_l, hN_l⟩
        rw [lowerSol_apply_of_mem_free hfree_l] at hα
        have htar : lowerTarget sys i1 i2 ir l = evalA (sys l) l (ir l hfree_l).1 := by
          simp [lowerTarget, hP_l, hN_l]
        rcases hα with rfl | rfl
        · exact ⟨by rw [htar], ⟨fun _ ↦ Or.inr (Or.inr (Or.inr ⟨hfree_l, rfl, rfl⟩)),
            fun _ ↦ htar.symm⟩⟩
        · exact ⟨by rw [hqev l], ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun _ ↦ hqev l⟩⟩
  · by_cases hjc : j = cycNext l
    · subst hjc
      have hne_l : cycNext l ≠ l := cycNext_ne_self hn l
      by_cases hN_l : cycNext l ∈ P
      · have hP_l : l ∉ P := fun hlP ↦ hP l hlP hN_l
        have hfree_l : l ∉ lowerFreeSet P := fun hf ↦ (mem_lowerFreeSet_iff.mp hf).2 hN_l
        have htar : lowerTarget sys i1 i2 ir l =
            evalA (sys l) (cycNext l) (i1 (cycNext l) hN_l).1 := by
          simp [lowerTarget, hP_l, hN_l]
        rw [lowerSol_apply_of_mem hN_l] at hα
        rcases hα with rfl | rfl | rfl
        · exact ⟨by rw [htar],
            ⟨fun _ ↦ Or.inr (Or.inr (Or.inl ⟨hN_l, rfl, rfl⟩)), fun _ ↦ htar.symm⟩⟩
        · rw [htar, evalA_cycNext_of_lowerIneqs hineq l, evalA_cycNext_of_lowerIneqs hineq l]
          have h12 := hi12 (cycNext l) hN_l
          refine ⟨by omega, ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hN_l, rfl, by omega⟩))
          · rcases h with ⟨hlc, _⟩ | ⟨hPl, _, _⟩ | ⟨_, _, heq⟩ | ⟨hfl, _, _⟩
            · exact (hne_l hlc).elim
            · exact (hP_l hPl).elim
            · rw [heq]
            · exact (hfree_l hfl).elim
        · rw [htar, evalA_cycNext_of_lowerIneqs hineq l, evalA_cycNext_of_lowerIneqs hineq l]
          have hgt : (i1 (cycNext l) hN_l).1 < lowerHighExp sys i1 i2 ir (cycNext l) :=
            lt_trans (i1 (cycNext l) hN_l).2 (hqgt (cycNext l))
          refine ⟨by omega, ⟨fun heq ↦ by omega, fun h ↦ ?_⟩⟩
          rcases h with ⟨hlc, _⟩ | ⟨hPl, _, _⟩ | ⟨_, _, heq⟩ | ⟨hfl, _, _⟩
          · exact (hne_l hlc).elim
          · exact (hP_l hPl).elim
          · omega
          · exact (hfree_l hfl).elim
      · have hlt : lowerTarget sys i1 i2 ir l < evalA (sys l) (cycNext l) α := by
          simp only [lowerTarget, hN_l, dite_false]
          split_ifs with hP_l
          · exact evalA_diag_lt_cycNext hineq l (i2 l hP_l).2.le α
          · exact evalA_diag_lt_cycNext hineq l (ir l _).2.le α
        refine ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne', fun h ↦ ?_⟩⟩
        rcases h with ⟨hlc, _⟩ | ⟨_, hlc, _⟩ | ⟨hN, _, _⟩ | ⟨_, hlc, _⟩
        · exact (hne_l hlc).elim
        · exact (hne_l hlc).elim
        · exact (hN_l hN).elim
        · exact (hne_l hlc).elim
    · have hlt : lowerTarget sys i1 i2 ir l < evalA (sys l) j α :=
        lt_of_le_of_lt (lowerTarget_le_cycNext_top hineq i1 i2 ir l)
          (evalA_other_gt_cycNext hineq l j hjl hjc α)
      refine ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne', fun h ↦ ?_⟩⟩
      rcases h with ⟨h', _⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩
      · exact (hjl h').elim
      · exact (hjl h').elim
      · exact (hjc h').elim
      · exact (hjl h').elim

/-- Tropical evaluation of equation `l` at `lowerSol` equals `lowerTarget ... l`. -/
theorem tropEval_lowerSol_eq {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) {P : Finset (Fin n)} (hP : IsCyclicIndep P)
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (hi12 : ∀ p hp, (i1 p hp).1 ≤ (i2 p hp).1)
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) (l : Fin n) :
    tropEval (sys l) (lowerSol sys i1 i2 ir) = ((lowerTarget sys i1 i2 ir l : ℤ) : WithTop ℤ) := by
  apply le_antisymm
  · rw [← evalA_lowerHighExp_eq hineq i1 i2 ir l]
    exact tropEval_le_evalA_of_mem (lowerHighExp_mem_lowerSol i1 i2 ir l)
  · rw [tropEval_eq_inf_tropEval1]
    refine Finset.le_inf fun j _ ↦ ?_
    have hglb := tropEval1_isGLB_evalA1 (sys l j) (lowerSol sys i1 i2 ir j)
    refine hglb.2 ?_
    rintro _ ⟨α, hα, rfl⟩
    exact WithTop.coe_le_coe.mpr
      (lowerSol_evalA_ge_and_eq_iff hn hineq hP i1 i2 hi12 ir l j hα).1

/-- Exact characterization of the active slices `activeSlice sys (lowerSol ...) l j` in Theorem 5.1
(`main.tex:1260, 1270`). -/
theorem lowerSol_activeSlice_eq {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) {P : Finset (Fin n)} (hP : IsCyclicIndep P)
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (hi12 : ∀ p hp, (i1 p hp).1 ≤ (i2 p hp).1)
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) (l j : Fin n) :
    activeSlice sys (lowerSol sys i1 i2 ir) l j =
      if hPl : l ∈ P then
        if j = l then {(i2 l hPl).1, lowerHighExp sys i1 i2 ir l} else ∅
      else if hNl : cycNext l ∈ P then
        if j = l then {lowerHighExp sys i1 i2 ir l}
        else if j = cycNext l then {(i1 (cycNext l) hNl).1}
        else ∅
      else
        if j = l then {(ir l (mem_lowerFreeSet_iff.mpr ⟨hPl, hNl⟩)).1,
          lowerHighExp sys i1 i2 ir l}
        else ∅ := by
  have hev := tropEval_lowerSol_eq hn hineq hP i1 i2 hi12 ir l
  ext α
  rw [mem_activeSlice_iff, hev, WithTop.coe_eq_coe]
  by_cases hPl : l ∈ P
  · have hNl : cycNext l ∉ P := hP l hPl
    have hfl : l ∉ lowerFreeSet P := fun hf ↦ (mem_lowerFreeSet_iff.mp hf).1 hPl
    simp only [hPl, dite_true]
    constructor
    · rintro ⟨hαS, hαeq⟩
      have hiff := (lowerSol_evalA_ge_and_eq_iff hn hineq hP i1 i2 hi12 ir l j hαS).2.mp hαeq
      rcases hiff with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨hN, _, _⟩ | ⟨hf, _, _⟩
      · simp
      · simp
      · exact (hNl hN).elim
      · exact (hfl hf).elim
    · split_ifs with hjl
      · subst j
        rintro (rfl | rfl)
        · exact ⟨by rw [lowerSol_apply_of_mem hPl]; simp, by simp [lowerTarget, hPl]⟩
        · exact ⟨lowerHighExp_mem_lowerSol i1 i2 ir l, evalA_lowerHighExp_eq hineq i1 i2 ir l⟩
      · intro h; exact h.elim
  · by_cases hNl : cycNext l ∈ P
    · have hfl : l ∉ lowerFreeSet P := fun hf ↦ (mem_lowerFreeSet_iff.mp hf).2 hNl
      have hne : cycNext l ≠ l := cycNext_ne_self hn l
      simp only [hPl, hNl, dite_false, dite_true]
      constructor
      · rintro ⟨hαS, hαeq⟩
        have hiff := (lowerSol_evalA_ge_and_eq_iff hn hineq hP i1 i2 hi12 ir l j hαS).2.mp hαeq
        rcases hiff with ⟨rfl, rfl⟩ | ⟨hP', _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨hf, _, _⟩
        · simp
        · exact (hPl hP').elim
        · simp [hne]
        · exact (hfl hf).elim
      · split_ifs with hjl hjc
        · subst j
          rintro rfl
          exact ⟨lowerHighExp_mem_lowerSol i1 i2 ir l, evalA_lowerHighExp_eq hineq i1 i2 ir l⟩
        · subst j
          rintro rfl
          exact ⟨by rw [lowerSol_apply_of_mem hNl]; simp, by simp [lowerTarget, hPl, hNl]⟩
        · intro h; exact h.elim
    · have hfl : l ∈ lowerFreeSet P := mem_lowerFreeSet_iff.mpr ⟨hPl, hNl⟩
      simp only [hPl, hNl, dite_false]
      constructor
      · rintro ⟨hαS, hαeq⟩
        have hiff := (lowerSol_evalA_ge_and_eq_iff hn hineq hP i1 i2 hi12 ir l j hαS).2.mp hαeq
        rcases hiff with ⟨rfl, rfl⟩ | ⟨hP', _, _⟩ | ⟨hN', _, _⟩ | ⟨_, rfl, rfl⟩
        · simp
        · exact (hPl hP').elim
        · exact (hNl hN').elim
        · simp
      · split_ifs with hjl
        · subst j
          rintro (rfl | rfl)
          · exact ⟨by rw [lowerSol_apply_of_mem_free hfl]; simp, by simp [lowerTarget, hPl, hNl]⟩
          · exact ⟨lowerHighExp_mem_lowerSol i1 i2 ir l, evalA_lowerHighExp_eq hineq i1 i2 ir l⟩
        · intro h; exact h.elim

/-- `lowerSol` is a solution of every equation of `sys`. -/
theorem lowerSol_isSysSol {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) {P : Finset (Fin n)} (hP : IsCyclicIndep P)
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (hi12 : ∀ p hp, (i1 p hp).1 ≤ (i2 p hp).1)
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) :
    IsSysSol sys (lowerSol sys i1 i2 ir) := by
  intro l
  have hev := tropEval_lowerSol_eq hn hineq hP i1 i2 hi12 ir l
  have hqgt := k_lt_lowerHighExp hineq i1 i2 ir l
  have hqev := evalA_lowerHighExp_eq hineq i1 i2 ir l
  have hqmem := lowerHighExp_mem_lowerSol (sys := sys) i1 i2 ir l
  by_cases hPl : l ∈ P
  · let T₀ := singleSol l (i2 l hPl).1 ⊔ singleSol l (lowerHighExp sys i1 i2 ir l)
    have hT0_sol : IsSol (sys l) T₀ := isSol_two_monomials_of_evalA_eq
      (Or.inr (lt_trans (i2 l hPl).2 hqgt))
      (by rw [hqev]; simp [lowerTarget, hPl]) (fun _ ↦ (i2 l hPl).2)
    have hT0_le : T₀ ≤ lowerSol sys i1 i2 ir := sup_le
      (singleSol_le_iff.mpr (by rw [lowerSol_apply_of_mem hPl]; simp))
      (singleSol_le_iff.mpr hqmem)
    have hT0_ev : tropEval (sys l) T₀ = tropEval (sys l) (lowerSol sys i1 i2 ir) := by
      rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
        hqev, hev]
      simp [lowerTarget, hPl]
    exact isSol_of_between_of_tropEval_eq hT0_sol hT0_le le_rfl hT0_ev
  · by_cases hNl : cycNext l ∈ P
    · let T₀ := singleSol (cycNext l) (i1 (cycNext l) hNl).1 ⊔
        singleSol l (lowerHighExp sys i1 i2 ir l)
      have hT0_sol : IsSol (sys l) T₀ := isSol_two_monomials_of_evalA_eq
        (Or.inl (cycNext_ne_self hn l))
        (by rw [hqev]; simp [lowerTarget, hPl, hNl]) (fun h ↦ (cycNext_ne_self hn l h).elim)
      have hT0_le : T₀ ≤ lowerSol sys i1 i2 ir := sup_le
        (singleSol_le_iff.mpr (by rw [lowerSol_apply_of_mem hNl]; simp))
        (singleSol_le_iff.mpr hqmem)
      have hT0_ev : tropEval (sys l) T₀ = tropEval (sys l) (lowerSol sys i1 i2 ir) := by
        rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
          hqev, hev]
        simp [lowerTarget, hPl, hNl]
      exact isSol_of_between_of_tropEval_eq hT0_sol hT0_le le_rfl hT0_ev
    · have hfl : l ∈ lowerFreeSet P := mem_lowerFreeSet_iff.mpr ⟨hPl, hNl⟩
      let T₀ := singleSol l (ir l hfl).1 ⊔ singleSol l (lowerHighExp sys i1 i2 ir l)
      have hT0_sol : IsSol (sys l) T₀ := isSol_two_monomials_of_evalA_eq
        (Or.inr (lt_trans (ir l hfl).2 hqgt))
        (by rw [hqev]; simp [lowerTarget, hPl, hNl]) (fun _ ↦ (ir l hfl).2)
      have hT0_le : T₀ ≤ lowerSol sys i1 i2 ir := sup_le
        (singleSol_le_iff.mpr (by rw [lowerSol_apply_of_mem_free hfl]; simp))
        (singleSol_le_iff.mpr hqmem)
      have hT0_ev : tropEval (sys l) T₀ = tropEval (sys l) (lowerSol sys i1 i2 ir) := by
        rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
          hqev, hev]
        simp [lowerTarget, hPl, hNl]
      exact isSol_of_between_of_tropEval_eq hT0_sol hT0_le le_rfl hT0_ev

/-- Theorem 5.1 (`main.tex:1230-1250`): for every regular strongly-generic square
system satisfying the cyclic inequalities `SysSatisfiesLowerIneqs`, every cyclic independent set
`P` and valid low index choices `(i1, i2, ir)` yield a minimal nonzero solution
`lowerSol sys i1 i2 ir ∈ sysMinSolSet sys`. -/
theorem lowerSol_mem_sysMinSolSet {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    (hineq : SysSatisfiesLowerIneqs sys) {P : Finset (Fin n)} (hP : IsCyclicIndep P)
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (hi12 : ∀ p hp, (i1 p hp).1 ≤ (i2 p hp).1)
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) :
    lowerSol sys i1 i2 ir ∈ sysMinSolSet sys := by
  set S := lowerSol sys i1 i2 ir with hS_def
  have hSsol : IsSysSol sys S := lowerSol_isSysSol hn hineq hP i1 i2 hi12 ir
  have hSne : S ≠ ⊥ := lowerSol_ne_bot (by omega) i1 i2 ir
  have hSfin : ∀ j, (S j).Finite := lowerSol_finite i1 i2 ir
  obtain ⟨T, hTS, hTmin⟩ := exists_minimal_le_of_finite
    (P := fun X ↦ X ∈ sysSolSet sys ∧ X ≠ ⊥) ⟨hSsol, hSne⟩ hSfin
  have hqT : ∀ j : Fin n, lowerHighExp sys i1 i2 ir j ∈ T j := fun j ↦ by
    obtain ⟨q, ⟨hqk, hqTj⟩, _⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hTmin j
    have hqSj : q ∈ S j := hTS j hqTj
    have hqeq : q = lowerHighExp sys i1 i2 ir j := by
      simp only [hS_def, lowerSol] at hqSj
      split_ifs at hqSj with hPj hNj
      · rcases hqSj with rfl | rfl | rfl
        · exact absurd hqk (not_le.mpr (i1 j hPj).2)
        · exact absurd hqk (not_le.mpr (i2 j hPj).2)
        · rfl
      · rcases hqSj with rfl; rfl
      · rcases hqSj with rfl | rfl
        · exact absurd hqk (not_le.mpr (ir j _).2)
        · rfl
    rwa [← hqeq]
  have hTeval : ∀ l : Fin n,
      tropEval (sys l) T = ((lowerTarget sys i1 i2 ir l : ℤ) : WithTop ℤ) := fun l ↦ by
    apply le_antisymm
    · rw [← evalA_lowerHighExp_eq hineq i1 i2 ir l]
      exact tropEval_le_evalA_of_mem (hqT l)
    · rw [← tropEval_lowerSol_eq hn hineq hP i1 i2 hi12 ir l, ← hS_def]
      exact tropEval_anti hTS
  have hpartner : ∀ l : Fin n,
      ∃ (j : Fin n) (α : ℕ), (j, α) ≠ (l, lowerHighExp sys i1 i2 ir l) ∧
        α ∈ activeSlice sys S l j ∧ α ∈ T j := fun l ↦ by
    obtain ⟨j₁, j₂, α₁, α₂, hne, h1, h2⟩ := minSol_exists_two_active_monomials hreg hTmin l
    have htoS : ∀ j α, α ∈ activeSlice sys T l j → α ∈ activeSlice sys S l j ∧ α ∈ T j :=
      fun j α h ↦ ⟨⟨hTS j h.1, h.2.trans ((hTeval l).trans
        (tropEval_lowerSol_eq hn hineq hP i1 i2 hi12 ir l).symm)⟩, h.1⟩
    by_cases h1eq : (j₁, α₁) = (l, lowerHighExp sys i1 i2 ir l)
    · exact ⟨j₂, α₂, fun h2eq ↦ hne (h1eq.trans h2eq.symm), (htoS j₂ α₂ h2).1, (htoS j₂ α₂ h2).2⟩
    · exact ⟨j₁, α₁, h1eq, (htoS j₁ α₁ h1).1, (htoS j₁ α₁ h1).2⟩
  have hST : S ≤ T := by
    intro j α hα
    by_cases hPj : j ∈ P
    · rw [hS_def, lowerSol_apply_of_mem hPj] at hα
      rcases hα with rfl | rfl | rfl
      · let l := cycPrev j
        have hNl : cycNext l ∈ P := by simpa [l] using hPj
        have hPl : l ∉ P := fun hlP ↦ hP l hlP hNl
        obtain ⟨j', α', hne', hact', hα'T⟩ := hpartner l
        rw [hS_def, lowerSol_activeSlice_eq hn hineq hP i1 i2 hi12 ir l j'] at hact'
        simp only [hPl, hNl, dite_false, dite_true] at hact'
        split_ifs at hact' with h1 h2
        · subst j'
          rcases hact' with rfl
          exact (hne' rfl).elim
        · subst j'
          rcases hact' with rfl
          have hlj : cycNext l = j := cycNext_cycPrev j
          have hmem : ∀ (u : Fin n) (hu : u ∈ P),
              u = j → (i1 u hu).1 ∈ T u → (i1 j hPj).1 ∈ T j := by
            rintro _ _ rfl h; exact h
          exact hmem (cycNext l) hNl hlj hα'T
        · exact hact'.elim
      · obtain ⟨j', α', hne', hact', hα'T⟩ := hpartner j
        rw [hS_def, lowerSol_activeSlice_eq hn hineq hP i1 i2 hi12 ir j j'] at hact'
        simp only [hPj, dite_true] at hact'
        split_ifs at hact' with h1
        · subst j'
          rcases hact' with rfl | rfl
          · exact hα'T
          · exact (hne' rfl).elim
        · exact hact'.elim
      · exact hqT j
    · by_cases hNj : cycNext j ∈ P
      · rw [hS_def, lowerSol_apply_of_cycNext_mem hP hNj] at hα
        rcases hα with rfl
        exact hqT j
      · have hfj : j ∈ lowerFreeSet P := mem_lowerFreeSet_iff.mpr ⟨hPj, hNj⟩
        rw [hS_def, lowerSol_apply_of_mem_free hfj] at hα
        rcases hα with rfl | rfl
        · obtain ⟨j', α', hne', hact', hα'T⟩ := hpartner j
          rw [hS_def, lowerSol_activeSlice_eq hn hineq hP i1 i2 hi12 ir j j'] at hact'
          simp only [hPj, hNj, dite_false] at hact'
          split_ifs at hact' with h1
          · subst j'
            rcases hact' with rfl | rfl
            · exact hα'T
            · exact (hne' rfl).elim
          · exact hact'.elim
        · exact hqT j
  have hSeqT : S = T := le_antisymm hST hTS
  exact hSeqT ▸ hTmin

end LowerBoundConstruction

/-! ### Remark 5.2: cardinalities, global injectivity, and total lower bound -/

section LowerBoundCounting

/-- Remark 5.2 (active-slice multiplicity sum): for every `lowerSol` solution,
the sum of cardinalities of all active slices equals `2 * n`. -/
theorem lowerSol_sum_activeSlice_ncard {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hineq : SysSatisfiesLowerIneqs sys) {P : Finset (Fin n)}
    (hP : IsCyclicIndep P) (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (hi12 : ∀ p hp, (i1 p hp).1 ≤ (i2 p hp).1)
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) :
    ∑ l : Fin n, ∑ j : Fin n, (activeSlice sys (lowerSol sys i1 i2 ir) l j).ncard = 2 * n := by
  have hqgt := k_lt_lowerHighExp hineq i1 i2 ir
  have hrow : ∀ l : Fin n,
      ∑ j : Fin n, (activeSlice sys (lowerSol sys i1 i2 ir) l j).ncard = 2 := fun l ↦ by
    simp_rw [lowerSol_activeSlice_eq hn hineq hP i1 i2 hi12 ir l]
    by_cases hPl : l ∈ P
    · simp only [hPl, dite_true]
      rw [Finset.sum_eq_single l (fun j _ hj ↦ by simp [hj])
        (fun h ↦ (h (Finset.mem_univ l)).elim)]
      simp only [ite_true]
      have hne : (i2 l hPl).1 ≠ lowerHighExp sys i1 i2 ir l :=
        Nat.ne_of_lt (lt_trans (i2 l hPl).2 (hqgt l))
      exact Set.ncard_pair hne
    · by_cases hNl : cycNext l ∈ P
      · simp only [hPl, hNl, dite_false, dite_true]
        have hne : cycNext l ≠ l := cycNext_ne_self hn l
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase l).erase (cycNext l),
            (if j = l then ({lowerHighExp sys i1 i2 ir l} : Set ℕ)
              else if j = cycNext l then {(i1 (cycNext l) hNl).1} else ∅).ncard = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have h1 : j ≠ cycNext l := (Finset.mem_erase.mp hj).1
            have h2 : j ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [h1, h2]
        rw [hrest, add_zero]
        simp [hne]
      · simp only [hPl, hNl, dite_false]
        rw [Finset.sum_eq_single l (fun j _ hj ↦ by simp [hj])
          (fun h ↦ (h (Finset.mem_univ l)).elim)]
        simp only [ite_true]
        have hne : (ir l (mem_lowerFreeSet_iff.mpr ⟨hPl, hNl⟩)).1 ≠
            lowerHighExp sys i1 i2 ir l :=
          Nat.ne_of_lt (lt_trans (ir l _).2 (hqgt l))
        exact Set.ncard_pair hne
  calc ∑ l : Fin n, ∑ j : Fin n, (activeSlice sys (lowerSol sys i1 i2 ir) l j).ncard
      = ∑ _l : Fin n, 2 := Finset.sum_congr rfl fun l _ ↦ hrow l
    _ = 2 * n := by simp [mul_comm]

/-- Remark 5.2 (set cardinality): when `i1 p < i2 p` for all `p ∈ P`,
the sum of coordinate cardinalities of `lowerSol` equals `2 * n`. -/
theorem lowerSol_sum_ncard_eq_two_mul {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) {P : Finset (Fin n)} (hP : IsCyclicIndep P)
    (i1 i2 : (p : Fin n) → p ∈ P → Fin (k p))
    (hi12_lt : ∀ p hp, (i1 p hp).1 < (i2 p hp).1)
    (ir : (r : Fin n) → r ∈ lowerFreeSet P → Fin (k r)) :
    ∑ j : Fin n, (lowerSol sys i1 i2 ir j).ncard = 2 * n := by
  have hqgt := k_lt_lowerHighExp hineq i1 i2 ir
  obtain ⟨hd1, hd2, hd3⟩ := lowerPartition_disjoint hP
  have hunion := lowerPartition_union P
  have hcard_sum : P.card + (P.image cycPrev).card + (lowerFreeSet P).card = n := by
    have hdisj12 : Disjoint (P ∪ P.image cycPrev) (lowerFreeSet P) :=
      Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩
    have hc := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_union_of_disjoint hd1,
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have himg_card : (P.image cycPrev).card = P.card :=
    Finset.card_image_of_injective P cycPrev_injective
  have hsplit : ∑ j : Fin n, (lowerSol sys i1 i2 ir j).ncard =
      (∑ j ∈ P, (lowerSol sys i1 i2 ir j).ncard) +
      (∑ j ∈ P.image cycPrev, (lowerSol sys i1 i2 ir j).ncard) +
      (∑ j ∈ lowerFreeSet P, (lowerSol sys i1 i2 ir j).ncard) := by
    have hdisj12 : Disjoint (P ∪ P.image cycPrev) (lowerFreeSet P) :=
      Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩
    rw [← Finset.sum_union hd1, ← Finset.sum_union hdisj12, hunion]
  have hPsum : ∑ j ∈ P, (lowerSol sys i1 i2 ir j).ncard = 3 * P.card := by
    have h3 : ∀ j ∈ P, (lowerSol sys i1 i2 ir j).ncard = 3 := fun j hj ↦ by
      rw [lowerSol_apply_of_mem hj]
      have h12 : (i1 j hj).1 ≠ (i2 j hj).1 := Nat.ne_of_lt (hi12_lt j hj)
      have h1q : (i1 j hj).1 ≠ lowerHighExp sys i1 i2 ir j :=
        Nat.ne_of_lt (lt_trans (i1 j hj).2 (hqgt j))
      have h2q : (i2 j hj).1 ≠ lowerHighExp sys i1 i2 ir j :=
        Nat.ne_of_lt (lt_trans (i2 j hj).2 (hqgt j))
      rw [Set.ncard_insert_of_notMem (by simp [h12, h1q]) (Set.toFinite _), Set.ncard_pair h2q]
    rw [Finset.sum_congr rfl h3]; simp [mul_comm]
  have hNsum : ∑ j ∈ P.image cycPrev, (lowerSol sys i1 i2 ir j).ncard = P.card := by
    have h1 : ∀ j ∈ P.image cycPrev, (lowerSol sys i1 i2 ir j).ncard = 1 := fun j hj ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
      rw [lowerSol_apply_of_cycNext_mem hP (by simpa using hp), Set.ncard_singleton]
    rw [Finset.sum_congr rfl h1]; simp [himg_card]
  have hFsum : ∑ j ∈ lowerFreeSet P, (lowerSol sys i1 i2 ir j).ncard =
      2 * (lowerFreeSet P).card := by
    have h2 : ∀ j ∈ lowerFreeSet P, (lowerSol sys i1 i2 ir j).ncard = 2 := fun j hj ↦ by
      rw [lowerSol_apply_of_mem_free hj]
      exact Set.ncard_pair (Nat.ne_of_lt (lt_trans (ir j hj).2 (hqgt j)))
    rw [Finset.sum_congr rfl h2]; simp [mul_comm]
  rw [hsplit, hPsum, hNsum, hFsum]
  omega

/-- The finite configuration type of valid parameters `(i1, i2, ir)` for a fixed cyclic independent
set `P : Finset (Fin n)`. -/
@[expose]
def LowerConfig {n : ℕ} (k : Fin n → ℕ) (P : Finset (Fin n)) : Type :=
  ((p : ↥P) → {ab : Fin (k p.1) × Fin (k p.1) // ab.1.1 ≤ ab.2.1}) ×
    ((r : ↥(lowerFreeSet P)) → Fin (k r.1))

/-- Fintype instance on `LowerConfig k P`. -/
instance instFintypeLowerConfig {n : ℕ} (k : Fin n → ℕ) (P : Finset (Fin n)) :
    Fintype (LowerConfig k P) :=
  inferInstanceAs (Fintype
    (((p : ↥P) → {ab : Fin (k p.1) × Fin (k p.1) // ab.1.1 ≤ ab.2.1}) ×
      ((r : ↥(lowerFreeSet P)) → Fin (k r.1))))

/-- Solution tuple associated to a packaged configuration `cfg : LowerConfig k P`. -/
def lowerSolOfConfig {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) {P : Finset (Fin n)}
    (cfg : LowerConfig k P) : Fin n → Set ℕ :=
  lowerSol sys (fun p hp ↦ (cfg.1 ⟨p, hp⟩).1.1) (fun p hp ↦ (cfg.1 ⟨p, hp⟩).1.2)
    (fun r hr ↦ cfg.2 ⟨r, hr⟩)

/-- Every packaged configuration `cfg : LowerConfig k P` maps into `sysMinSolSet sys`. -/
theorem lowerSolOfConfig_mem_sysMinSolSet {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    (hineq : SysSatisfiesLowerIneqs sys) {P : Finset (Fin n)} (hP : IsCyclicIndep P)
    (cfg : LowerConfig k P) :
    lowerSolOfConfig sys cfg ∈ sysMinSolSet sys :=
  lowerSol_mem_sysMinSolSet hn hreg hsg hineq hP _ _ (fun p hp ↦ (cfg.1 ⟨p, hp⟩).2) _

/-- Global injectivity of `lowerSol` across both the cyclic independent set `P` and the low-index
choices `(i1, i2, ir)`. -/
theorem lowerSol_injective {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hineq : SysSatisfiesLowerIneqs sys) :
    Function.Injective (fun x : Σ P : {P : Finset (Fin n) // IsCyclicIndep P},
      LowerConfig k P.1 ↦ lowerSolOfConfig sys x.2) := by
  rintro ⟨⟨P, hP⟩, cfg⟩ ⟨⟨P', hP'⟩, cfg'⟩ heq
  dsimp only [lowerSolOfConfig] at heq
  have hnoLow_iff : ∀ (Q : Finset (Fin n)) (hQ : IsCyclicIndep Q) (c : LowerConfig k Q) (l : Fin n),
      (∀ α < k l, α ∉ lowerSolOfConfig sys c l) ↔ cycNext l ∈ Q := by
    intro Q hQ c l
    have hqQ := k_lt_lowerHighExp hineq (fun p hp ↦ (c.1 ⟨p, hp⟩).1.1)
      (fun p hp ↦ (c.1 ⟨p, hp⟩).1.2) (fun r hr ↦ c.2 ⟨r, hr⟩) l
    by_cases hlQ : l ∈ Q
    · constructor
      · intro h
        exact (h _ (c.1 ⟨l, hlQ⟩).1.1.2
          (by rw [lowerSolOfConfig, lowerSol_apply_of_mem hlQ]; simp)).elim
      · intro hN; exact (hQ l hlQ hN).elim
    · by_cases hNQ : cycNext l ∈ Q
      · simp only [hNQ, iff_true]
        intro α hα hmem
        rw [lowerSolOfConfig, lowerSol_apply_of_cycNext_mem hQ hNQ] at hmem
        rcases hmem with rfl
        omega
      · have hfl : l ∈ lowerFreeSet Q := mem_lowerFreeSet_iff.mpr ⟨hlQ, hNQ⟩
        simp only [hNQ, iff_false]
        intro h
        exact h _ (c.2 ⟨l, hfl⟩).2
          (by rw [lowerSolOfConfig, lowerSol_apply_of_mem_free hfl]; simp)
  have hPeq : P = P' := by
    ext p
    have h1 := hnoLow_iff P hP cfg (cycPrev p)
    have h2 := hnoLow_iff P' hP' cfg' (cycPrev p)
    rw [cycNext_cycPrev] at h1 h2
    have hS : lowerSolOfConfig sys cfg (cycPrev p) = lowerSolOfConfig sys cfg' (cycPrev p) :=
      congr_fun heq (cycPrev p)
    rw [← h1, ← h2, hS]
  subst hPeq
  have hqgt := k_lt_lowerHighExp hineq (fun p hp ↦ (cfg.1 ⟨p, hp⟩).1.1)
    (fun p hp ↦ (cfg.1 ⟨p, hp⟩).1.2) (fun r hr ↦ cfg.2 ⟨r, hr⟩)
  have hqgt' := k_lt_lowerHighExp hineq (fun p hp ↦ (cfg'.1 ⟨p, hp⟩).1.1)
    (fun p hp ↦ (cfg'.1 ⟨p, hp⟩).1.2) (fun r hr ↦ cfg'.2 ⟨r, hr⟩)
  have hcfg1 : cfg.1 = cfg'.1 := by
    funext ⟨p, hp⟩
    have hpS : lowerSolOfConfig sys cfg p = lowerSolOfConfig sys cfg' p := congr_fun heq p
    rw [lowerSolOfConfig, lowerSol_apply_of_mem hp,
      lowerSolOfConfig, lowerSol_apply_of_mem hp] at hpS
    let a1 := (cfg.1 ⟨p, hp⟩).1.1.1
    let a2 := (cfg.1 ⟨p, hp⟩).1.2.1
    let b1 := (cfg'.1 ⟨p, hp⟩).1.1.1
    let b2 := (cfg'.1 ⟨p, hp⟩).1.2.1
    have ha12 : a1 ≤ a2 := (cfg.1 ⟨p, hp⟩).2
    have hb12 : b1 ≤ b2 := (cfg'.1 ⟨p, hp⟩).2
    have ha1k : a1 < k p := (cfg.1 ⟨p, hp⟩).1.1.2
    have ha2k : a2 < k p := (cfg.1 ⟨p, hp⟩).1.2.2
    have hb1k : b1 < k p := (cfg'.1 ⟨p, hp⟩).1.1.2
    have hb2k : b2 < k p := (cfg'.1 ⟨p, hp⟩).1.2.2
    have hq1 : k p < lowerHighExp sys (fun p hp ↦ (cfg.1 ⟨p, hp⟩).1.1)
        (fun p hp ↦ (cfg.1 ⟨p, hp⟩).1.2) (fun r hr ↦ cfg.2 ⟨r, hr⟩) p := hqgt p
    have hq2 : k p < lowerHighExp sys (fun p hp ↦ (cfg'.1 ⟨p, hp⟩).1.1)
        (fun p hp ↦ (cfg'.1 ⟨p, hp⟩).1.2) (fun r hr ↦ cfg'.2 ⟨r, hr⟩) p := hqgt' p
    have hpair : ({a1, a2} : Set ℕ) = {b1, b2} := by
      ext x
      have hx := Set.ext_iff.mp hpS x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      constructor
      · rintro (rfl | rfl)
        · rcases hx.mp (Or.inl rfl) with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h (Nat.ne_of_lt (lt_trans ha1k hq2))
        · rcases hx.mp (Or.inr (Or.inl rfl)) with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h (Nat.ne_of_lt (lt_trans ha2k hq2))
      · rintro (rfl | rfl)
        · rcases hx.mpr (Or.inl rfl) with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h (Nat.ne_of_lt (lt_trans hb1k hq1))
        · rcases hx.mpr (Or.inr (Or.inl rfl)) with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h (Nat.ne_of_lt (lt_trans hb2k hq1))
    have h1 : a1 = b1 ∧ a2 = b2 := by
      have ha1b : a1 = b1 ∨ a1 = b2 := by
        simpa using (Set.ext_iff.mp hpair a1).mp (Or.inl rfl)
      have ha2b : a2 = b1 ∨ a2 = b2 := by
        simpa using (Set.ext_iff.mp hpair a2).mp (Or.inr rfl)
      have hb1a : b1 = a1 ∨ b1 = a2 := by
        simpa using (Set.ext_iff.mp hpair b1).mpr (Or.inl rfl)
      have hb2a : b2 = a1 ∨ b2 = a2 := by
        simpa using (Set.ext_iff.mp hpair b2).mpr (Or.inr rfl)
      omega
    exact Subtype.ext (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))
  have hcfg2 : cfg.2 = cfg'.2 := by
    funext ⟨r, hr⟩
    have hrS : lowerSolOfConfig sys cfg r = lowerSolOfConfig sys cfg' r := congr_fun heq r
    rw [lowerSolOfConfig, lowerSol_apply_of_mem_free hr,
      lowerSolOfConfig, lowerSol_apply_of_mem_free hr] at hrS
    have hmem := (Set.ext_iff.mp hrS (cfg.2 ⟨r, hr⟩).1).mp (Or.inl rfl)
    rcases hmem with heq_r | hq_r
    · exact Fin.ext heq_r
    · exact absurd hq_r (Nat.ne_of_lt (lt_trans (cfg.2 ⟨r, hr⟩).2 (hqgt' r)))
  have hcfg : cfg = cfg' := Prod.ext hcfg1 hcfg2
  subst hcfg
  rfl

/-- Number of ordered pairs `(a, b) : Fin m × Fin m` with `a.1 ≤ b.1` equals `m * (m + 1) / 2`. -/
private lemma card_fin_le_pairs (m : ℕ) :
    Fintype.card {ab : Fin m × Fin m // ab.1.1 ≤ ab.2.1} = m * (m + 1) / 2 := by
  have hcard : Fintype.card {ab : Fin m × Fin m // ab.1.1 ≤ ab.2.1} =
      ∑ b : Fin m, (b.1 + 1) := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun ab : Fin m × Fin m ↦ ab.1.1 ≤ ab.2.1)).card =
        ∑ b : Fin m, (Finset.univ.filter (fun a : Fin m ↦ a.1 ≤ b.1)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.card_filter]
    rw [hfilt]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hbij : (Finset.univ.filter (fun a : Fin m ↦ a.1 ≤ b.1)).card =
        (Finset.range (b.1 + 1)).card := by
      refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
      · intro a ha; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)
      · intro a₁ _ a₂ _ h; exact Fin.ext h
      · intro x hx
        have hlt : x < b.1 + 1 := Finset.mem_range.mp hx
        exact ⟨⟨x, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hlt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard]
  have hsum : ∀ r : ℕ, 2 * ∑ b : Fin r, (b.1 + 1) = r * (r + 1) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  have := hsum m
  omega

/-- Remark 5.2 (per-independent-set count): for a fixed cyclic independent set
`P`, the number of configurations `LowerConfig k P` equals
`(∏ p ∈ P, k p * (k p + 1) / 2) * (∏ r ∈ lowerFreeSet P, k r)`. -/
theorem card_lowerConfigs_eq {n : ℕ} (k : Fin n → ℕ) (P : Finset (Fin n)) :
    Fintype.card (LowerConfig k P) =
      (∏ p ∈ P, k p * (k p + 1) / 2) * (∏ r ∈ lowerFreeSet P, k r) := by
  change Fintype.card (((p : ↥P) → {ab : Fin (k p.1) × Fin (k p.1) // ab.1.1 ≤ ab.2.1}) ×
    ((r : ↥(lowerFreeSet P)) → Fin (k r.1))) = _
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  congr 1
  · calc ∏ p : ↥P, Fintype.card {ab : Fin (k p.1) × Fin (k p.1) // ab.1.1 ≤ ab.2.1}
        = ∏ p : ↥P, k p.1 * (k p.1 + 1) / 2 :=
          Finset.prod_congr rfl fun p _ ↦ card_fin_le_pairs (k p.1)
      _ = ∏ p ∈ P, k p * (k p + 1) / 2 :=
          Finset.prod_coe_sort P (fun p ↦ k p * (k p + 1) / 2)
  · calc ∏ r : ↥(lowerFreeSet P), Fintype.card (Fin (k r.1))
        = ∏ r : ↥(lowerFreeSet P), k r.1 :=
          Finset.prod_congr rfl fun r _ ↦ Fintype.card_fin (k r.1)
      _ = ∏ r ∈ lowerFreeSet P, k r := Finset.prod_coe_sort (lowerFreeSet P) k

/-- Total lower bound (Theorem 5.1 and Remark 5.2): for every
regular strongly-generic square system (`n ≥ 2`) satisfying `SysSatisfiesLowerIneqs`, the number
of minimal solutions is at least the sum over all cyclic independent sets `P` of $C_n$ of
`(∏ p ∈ P, k p * (k p + 1) / 2) * (∏ r ∈ lowerFreeSet P, k r)`. -/
theorem ncard_sysMinSolSet_ge_sum_cyclicIndep {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    (hineq : SysSatisfiesLowerIneqs sys) :
    ∑ P ∈ (Finset.univ : Finset (Finset (Fin n))).filter IsCyclicIndep,
      (∏ p ∈ P, k p * (k p + 1) / 2) * (∏ r ∈ lowerFreeSet P, k r) ≤
      (sysMinSolSet sys).ncard := by
  let Dom := Σ P : {P : Finset (Fin n) // IsCyclicIndep P}, LowerConfig k P.1
  let f : Dom → (Fin n → Set ℕ) := fun x ↦ lowerSolOfConfig sys x.2
  have hfin : (sysMinSolSet sys).Finite :=
    isHolonomic_of_sysIsRegular_of_sysIsStronglyGeneric hreg hsg
  have hinj : Function.Injective f := lowerSol_injective hineq
  have hsub : Set.range f ⊆ sysMinSolSet sys := by
    rintro _ ⟨⟨⟨P, hP⟩, cfg⟩, rfl⟩
    exact lowerSolOfConfig_mem_sysMinSolSet hn hreg hsg hineq hP cfg
  have hle : Fintype.card Dom ≤ (sysMinSolSet sys).ncard := by
    calc Fintype.card Dom
        = Nat.card Dom := Nat.card_eq_fintype_card.symm
      _ = (Set.univ : Set Dom).ncard := (Set.ncard_univ Dom).symm
      _ = (f '' Set.univ).ncard := (hinj.injOn).ncard_image.symm
      _ = (Set.range f).ncard := by rw [Set.image_univ]
      _ ≤ (sysMinSolSet sys).ncard := Set.ncard_le_ncard hsub hfin
  have hdom : Fintype.card Dom =
      ∑ P ∈ (Finset.univ : Finset (Finset (Fin n))).filter IsCyclicIndep,
        (∏ p ∈ P, k p * (k p + 1) / 2) * (∏ r ∈ lowerFreeSet P, k r) := by
    rw [Fintype.card_sigma]
    calc ∑ P : {P : Finset (Fin n) // IsCyclicIndep P}, Fintype.card (LowerConfig k P.1)
        = ∑ P : {P : Finset (Fin n) // IsCyclicIndep P},
            (∏ p ∈ P.1, k p * (k p + 1) / 2) * (∏ r ∈ lowerFreeSet P.1, k r) :=
          Finset.sum_congr rfl fun P _ ↦ card_lowerConfigs_eq k P.1
      _ = ∑ P ∈ (Finset.univ : Finset (Finset (Fin n))).filter IsCyclicIndep,
            (∏ p ∈ P, k p * (k p + 1) / 2) * (∏ r ∈ lowerFreeSet P, k r) :=
          (Finset.sum_subtype (Finset.univ.filter IsCyclicIndep) (fun P ↦ by simp)
            (fun P ↦ (∏ p ∈ P, k p * (k p + 1) / 2) * (∏ r ∈ lowerFreeSet P, k r))).symm
  exact hdom ▸ hle

/-- Existence of a regular strongly-generic square system achieving the cyclic independent-set
lower bound for every `n ≥ 2` and positive order vector `k`. -/
theorem exists_sys_lower_bound {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ} (hk : ∀ j, 1 ≤ k j) :
    ∃ sys : TLDESystem n k, SysIsRegular sys ∧ SysIsStronglyGeneric sys ∧
      ∑ P ∈ (Finset.univ : Finset (Finset (Fin n))).filter IsCyclicIndep,
        (∏ p ∈ P, k p * (k p + 1) / 2) * (∏ r ∈ lowerFreeSet P, k r) ≤
        (sysMinSolSet sys).ncard := by
  obtain ⟨sys, hreg, hsg, hineq⟩ := exists_sys_regular_stronglyGeneric_lower hn hk
  exact ⟨sys, hreg, hsg, ncard_sysMinSolSet_ge_sum_cyclicIndep hn hreg hsg hineq⟩

/-! ### Specialization to $n = 3$ (Remark 6.6 (ii)) -/

/-- Exact enumeration of cyclic independent sets of $C_3$: the empty set and the three
singletons. -/
private lemma cyclicIndep_fin3 :
    (Finset.univ : Finset (Finset (Fin 3))).filter IsCyclicIndep =
      {∅, {0}, {1}, {2}} := by
  decide

/-- For $n = 3$ and uniform order $k_1 = k_2 = k_3 = m$, the cyclic independent-set sum equals
`(5 * m ^ 3 + 3 * m ^ 2) / 2`. -/
theorem sum_cyclicIndep_three (m : ℕ) :
    ∑ P ∈ (Finset.univ : Finset (Finset (Fin 3))).filter IsCyclicIndep,
      (∏ p ∈ P, (fun _ : Fin 3 ↦ m) p * ((fun _ : Fin 3 ↦ m) p + 1) / 2) *
        (∏ r ∈ lowerFreeSet P, (fun _ : Fin 3 ↦ m) r) =
      (5 * m ^ 3 + 3 * m ^ 2) / 2 := by
  rw [cyclicIndep_fin3]
  have hfree0 : lowerFreeSet (∅ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hfree1 : lowerFreeSet ({0} : Finset (Fin 3)) = {1} := by decide
  have hfree2 : lowerFreeSet ({1} : Finset (Fin 3)) = {2} := by decide
  have hfree3 : lowerFreeSet ({2} : Finset (Fin 3)) = {0} := by decide
  have hsum :
      ∑ P ∈ ({∅, {0}, {1}, {2}} : Finset (Finset (Fin 3))),
        (∏ _p ∈ P, m * (m + 1) / 2) * (∏ _r ∈ lowerFreeSet P, m) =
      m ^ 3 + 3 * ((m * (m + 1) / 2) * m) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hfree0, hfree1, hfree2, hfree3]
    simp only [Finset.prod_empty, one_mul, Finset.prod_singleton,
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)))]
    ring
  rw [hsum]
  have heven : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
  obtain ⟨t, ht⟩ := heven
  have hdiv : m * (m + 1) / 2 = t := by omega
  have h5 : 5 * m ^ 3 + 3 * m ^ 2 = 2 * (m ^ 3 + 3 * (t * m)) := by
    have : 2 * t = m * (m + 1) := ht.symm
    nlinarith
  rw [hdiv, h5, Nat.mul_div_right _ (by decide)]

/-- Remark 6.6 (ii) ($n = 3$, exact natural-number form): for a regular strongly-generic
$3 \times 3$ system of uniform order `m` satisfying `SysSatisfiesLowerIneqs`,
`(5 * m ^ 3 + 3 * m ^ 2) / 2 ≤ (sysMinSolSet sys).ncard`. -/
theorem ncard_sysMinSolSet_ge_three {m : ℕ} {sys : TLDESystem 3 (fun _ : Fin 3 ↦ m)}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    (hineq : SysSatisfiesLowerIneqs sys) :
    (5 * m ^ 3 + 3 * m ^ 2) / 2 ≤ (sysMinSolSet sys).ncard := by
  rw [← sum_cyclicIndep_three m]
  exact ncard_sysMinSolSet_ge_sum_cyclicIndep (by decide) hreg hsg hineq

/-- Remark 6.6 (ii) ($n = 3$, real form):
`(5 / 2 : ℝ) * m ^ 3 ≤ (sysMinSolSet sys).ncard`. -/
theorem ncard_sysMinSolSet_ge_three_real {m : ℕ} {sys : TLDESystem 3 (fun _ : Fin 3 ↦ m)}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    (hineq : SysSatisfiesLowerIneqs sys) :
    (5 / 2 : ℝ) * (m : ℝ) ^ 3 ≤ ((sysMinSolSet sys).ncard : ℝ) := by
  have hnat := ncard_sysMinSolSet_ge_three hreg hsg hineq
  have heven : 2 ∣ 5 * m ^ 3 + 3 * m ^ 2 := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m |>.two_dvd
    refine ⟨2 * m ^ 3 + m ^ 2 + m * t, ?_⟩
    have : m * (m + 1) = 2 * t := ht
    nlinarith
  have h2 : 5 * m ^ 3 ≤ 2 * (sysMinSolSet sys).ncard := by
    obtain ⟨q, hq⟩ := heven
    rw [hq, Nat.mul_div_right _ (by decide)] at hnat
    omega
  have h2r : (5 : ℝ) * (m : ℝ) ^ 3 ≤ 2 * ((sysMinSolSet sys).ncard : ℝ) := by
    exact_mod_cast h2
  linarith

/-- Existence of a regular strongly-generic $3 \times 3$ system of uniform order `m ≥ 1` with at
least `(5 * m ^ 3 + 3 * m ^ 2) / 2` minimal solutions. -/
theorem exists_sys_three_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    ∃ sys : TLDESystem 3 (fun _ : Fin 3 ↦ m), SysIsRegular sys ∧ SysIsStronglyGeneric sys ∧
      (5 * m ^ 3 + 3 * m ^ 2) / 2 ≤ (sysMinSolSet sys).ncard := by
  obtain ⟨sys, hreg, hsg, hineq⟩ := exists_sys_regular_stronglyGeneric_lower (n := 3)
    (by decide) (k := fun _ ↦ m) (fun _ ↦ hm)
  exact ⟨sys, hreg, hsg, ncard_sysMinSolSet_ge_three hreg hsg hineq⟩

end LowerBoundCounting

end Papers.arxiv_2503_23703

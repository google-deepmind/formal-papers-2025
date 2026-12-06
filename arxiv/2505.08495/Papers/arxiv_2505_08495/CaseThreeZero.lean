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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2505_08495.CaseThreeZeroBounds

/-!
# Classification of Lattice Tilings by `𝓑(n, 2, 3, 0)`

This module eliminates `|T| ∈ {4, 5, 6}` from Section 3 of `arXiv:2505.08495v1`, proves exact
equality in Lemma 3.1(b) for every `IsBallTilingSet 3 0 T`, and deduces
the classification theorem for `𝓑(n, 2, 3, 0)` (`n ≥ 3`, Theorem 1.1 / `\label{mainthm3}`) under
standard Lean axioms: a lattice tiling of `ℤⁿ` by `𝓑(n, 2, 3, 0)` exists if and only if `n = 3`.

## Main declarations

* `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_le_three_of_three_zero`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_eq_three_of_three_zero`: elimination of
  `n = 4, 5, 6` and exact reduction `|T| = 3` for `|T| ≥ 3`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_three_zero_of_sub_eq_four`: exact
  cardinality formula
  `|S(i, j)| = |T|^2 - |T| - ⌊(C - 1) |T| / 2⌋ - ψ(4, -i, j)` for `(i, j) ∈ 𝒳` with `j - i = 4`
  (Lemma 3.1(b)).
* `Papers.arxiv_2505_08495.hasLatticeTiling_errorBall_three_zero_iff`: for `n ≥ 3`,
  `HasLatticeTiling (errorBall n 2 3 0) ↔ n = 3`.

## Source correspondence

* Section 3 (`L476–536`), Lemma 3.1(b):
  `ncard_le_three_of_three_zero`, `ncard_eq_three_of_three_zero`,
  `ncard_pairPowerSet_three_zero_of_sub_eq_four`.
* Section 1, Theorem 1.1 (`\label{mainthm3}`, `L76–78`):
  `hasLatticeTiling_errorBall_three_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08495

namespace IsBallTilingSet

section ThreeZero

variable {G : Type*} [CommGroup G] {T : Set G}

/-! ### 1. Reduction to cyclic group `ZMod N` and elimination of `n = 4` -/

private theorem prime_dvd_exponent_of_dvd_card {H : Type*} [Group H] [Finite H] {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ Nat.card H) : p ∣ Monoid.exponent H := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  exact hg ▸ Monoid.order_dvd_exponent g

private noncomputable def zmodMulEquivOfCard {H : Type*} [CommGroup H] [Finite H] {N : ℕ}
    (hcard : Nat.card H = N) (hdiv : N ∣ Monoid.exponent H) : Multiplicative (ZMod N) ≃* H :=
  hcard ▸ zmodCyclicMulEquiv (IsCyclic.of_exponent_eq_card
    (Nat.dvd_antisymm Group.exponent_dvd_nat_card (hcard ▸ hdiv)))

private theorem exists_zmod_injOn_of_three_zero (h : IsBallTilingSet 3 0 T) {n N : ℕ}
    (hn : T.ncard = n) (e : Multiplicative (ZMod N) ≃* G) :
    ∃ t : Fin n → ZMod N, Function.Injective t ∧
      Set.InjOn (fun a : Fin n → ℤ ↦ ∑ k : Fin n, (a k : ZMod N) * t k) (errorBall n 2 3 0) := by
  have hG : Finite G := h.finite_group
  let T' : Set (ZMod N) := (fun g ↦ Multiplicative.toAdd (e.symm g)) '' T
  have hinj_map : Function.Injective (fun g : G ↦ Multiplicative.toAdd (e.symm g)) :=
    Multiplicative.toAdd.injective.comp e.symm.injective
  have hT'_card : T'.ncard = n := by rw [Set.ncard_image_of_injective _ hinj_map, hn]
  let equivT : Fin n ≃ T' := ((h.finite_set.image _).equivFinOfCardEq hT'_card).symm
  let t : Fin n → ZMod N := fun k ↦ (equivT k).1
  let g : Fin n → G := fun k ↦ e (Multiplicative.ofAdd (t k))
  have ht_inj : Function.Injective t := fun _ _ hij ↦ equivT.injective (Subtype.ext hij)
  have hg_inj : Function.Injective g := fun _ _ hij ↦
    ht_inj (Multiplicative.ofAdd.injective (e.injective hij))
  have ht_mem : ∀ k : Fin n, g k ∈ T := by
    intro k; obtain ⟨x, hx, hxk⟩ := (equivT k).2
    have h1 : Multiplicative.ofAdd (t k) = e.symm x :=
      Multiplicative.toAdd.injective (by simp [t, hxk])
    dsimp only [g]; rw [h1, MulEquiv.apply_symm_apply]; exact hx
  have he_eval : ∀ a : Fin n → ℤ,
      e (Multiplicative.ofAdd (∑ k : Fin n, (a k : ZMod N) * t k)) = ∏ k : Fin n, g k ^ (a k) := by
    intro a; induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons k s hk ih =>
      rw [Finset.sum_cons, ofAdd_add, map_mul, Finset.prod_cons, ih]; congr 1
      have hz : Multiplicative.ofAdd ((a k : ZMod N) * t k) =
          (Multiplicative.ofAdd (t k)) ^ (a k) := by rw [← ofAdd_zsmul, zsmul_eq_mul]
      rw [hz, map_zpow]
  refine ⟨t, ht_inj, fun a ha b hb heq ↦ ?_⟩; dsimp only at heq
  have hprod_eq : (∏ k : Fin n, g k ^ (a k)) = ∏ k : Fin n, g k ^ (b k) := by
    rw [← he_eval a, ← he_eval b, heq]
  let I := puncturedIcc 0 3
  have hterm : ∀ x ∈ errorBall n 2 3 0,
      (x = 0 ∧ (∏ k : Fin n, g k ^ x k) = 1) ∨
      (∃ p : Fin n, x = Pi.single p (x p) ∧ x p ∈ I ∧ (∏ k : Fin n, g k ^ x k) = g p ^ x p) ∨
      (∃ u v : Fin n, u ≠ v ∧ x = Pi.single u (x u) + Pi.single v (x v) ∧
        x u ∈ I ∧ x v ∈ I ∧ (∏ k : Fin n, g k ^ x k) = g u ^ x u * g v ^ x v) := by
    intro x hx
    rcases mem_errorBall_two_cases hx with rfl | ⟨p, hx_eq, hpI⟩ | ⟨u, v, huv, hx_eq, huI, hvI⟩
    · exact Or.inl ⟨rfl, by simp⟩
    · refine Or.inr (Or.inl ⟨p, hx_eq, hpI, Finset.prod_eq_single p
        (fun j _ hjp ↦ by
          have hxj : (Pi.single p (x p) : Fin n → ℤ) j = 0 :=
            Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℤ) hjp (x p)
          rw [hx_eq, hxj, zpow_zero])
        (fun hp' ↦ absurd (Finset.mem_univ p) hp')⟩)
    · refine Or.inr (Or.inr ⟨u, v, huv, hx_eq, huI, hvI, ?_⟩)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        ← mul_assoc]
      suffices hrest : (∏ k ∈ (Finset.univ.erase u).erase v, g k ^ x k) = 1 by rw [hrest, mul_one]
      refine Finset.prod_eq_one fun k hk ↦ ?_
      obtain ⟨hkv, hku⟩ := Finset.mem_erase.mp hk
      have h1 : (Pi.single u (x u) : Fin n → ℤ) k = 0 :=
        Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℤ) (Finset.mem_erase.mp hku).1 (x u)
      have h2 : (Pi.single v (x v) : Fin n → ℤ) k = 0 :=
        Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℤ) hkv (x v)
      have hxk : (Pi.single u (x u) + Pi.single v (x v) : Fin n → ℤ) k = 0 := by simp [h1, h2]
      rw [hx_eq, hxk, zpow_zero]
  have eq_or_swap : ∀ {x1 x2 y1 y2 : G}, x1 ≠ x2 → ({x1, x2} : Set G) = {y1, y2} →
      (x1 = y1 ∧ x2 = y2) ∨ (x1 = y2 ∧ x2 = y1) := by
    intro x1 x2 y1 y2 hne hset
    have hm1 : x1 ∈ ({y1, y2} : Set G) := by rw [← hset]; simp
    have hm2 : x2 ∈ ({y1, y2} : Set G) := by rw [← hset]; simp
    rcases Set.mem_insert_iff.mp hm1 with h11 | h12
    · rcases Set.mem_insert_iff.mp hm2 with h21 | h22
      · exact absurd (h11.trans h21.symm) hne
      · exact Or.inl ⟨h11, Set.mem_singleton_iff.mp h22⟩
    · rcases Set.mem_insert_iff.mp hm2 with h21 | h22
      · exact Or.inr ⟨Set.mem_singleton_iff.mp h12, h21⟩
      · exact absurd ((Set.mem_singleton_iff.mp h12).trans (Set.mem_singleton_iff.mp h22).symm) hne
  rcases hterm a ha with ⟨ha0, ha1⟩ | ⟨p₁, ha_eq, hp₁I, ha1⟩ |
    ⟨u₁, v₁, huv₁, ha_eq, hu₁I, hv₁I, ha1⟩ <;>
    rcases hterm b hb with ⟨hb0, hb1⟩ | ⟨p₂, hb_eq, hp₂I, hb1⟩ |
      ⟨u₂, v₂, huv₂, hb_eq, hu₂I, hv₂I, hb1⟩
  · rw [ha0, hb0]
  · rw [ha1, hb1] at hprod_eq
    exact absurd ⟨g p₂, ht_mem p₂, hprod_eq.symm⟩ (h.one_notMem_powerSet hp₂I)
  · rw [ha1, hb1] at hprod_eq
    exact absurd ⟨g u₂, ht_mem u₂, g v₂, ht_mem v₂, fun h' ↦ huv₂ (hg_inj h'), hprod_eq.symm⟩
      (h.one_notMem_pairPowerSet hu₂I hv₂I)
  · rw [ha1, hb1] at hprod_eq
    exact absurd ⟨g p₁, ht_mem p₁, hprod_eq⟩ (h.one_notMem_powerSet hp₁I)
  · rw [ha1, hb1] at hprod_eq
    by_cases hexp12 : a p₁ = b p₂
    · have hp12 : p₁ = p₂ := hg_inj (h.injOn_zpow hp₁I (ht_mem p₁) (ht_mem p₂)
        (by rw [← hexp12] at hprod_eq; exact hprod_eq))
      subst hp12; rw [ha_eq, hb_eq, hexp12]
    · exact absurd ⟨g p₂, ht_mem p₂, hprod_eq.symm⟩
        (Set.disjoint_left.mp (h.disjoint_powerSet hp₁I hp₂I hexp12) ⟨g p₁, ht_mem p₁, rfl⟩)
  · rw [ha1, hb1] at hprod_eq
    exact absurd ⟨g u₂, ht_mem u₂, g v₂, ht_mem v₂, fun h' ↦ huv₂ (hg_inj h'), hprod_eq.symm⟩
      (Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hp₁I hu₂I hv₂I)
        ⟨g p₁, ht_mem p₁, rfl⟩)
  · rw [ha1, hb1] at hprod_eq
    exact absurd ⟨g u₁, ht_mem u₁, g v₁, ht_mem v₁, fun h' ↦ huv₁ (hg_inj h'), hprod_eq⟩
      (h.one_notMem_pairPowerSet hu₁I hv₁I)
  · rw [ha1, hb1] at hprod_eq
    exact absurd ⟨g u₁, ht_mem u₁, g v₁, ht_mem v₁, fun h' ↦ huv₁ (hg_inj h'), hprod_eq⟩
      (Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hp₂I hu₁I hv₁I)
        ⟨g p₂, ht_mem p₂, rfl⟩)
  · rw [ha1, hb1] at hprod_eq; rw [ha_eq, hb_eq]
    have hguv₁ : g u₁ ≠ g v₁ := fun h' ↦ huv₁ (hg_inj h')
    have hguv₂ : g u₂ ≠ g v₂ := fun h' ↦ huv₂ (hg_inj h')
    have hset_exp : ({a u₁, a v₁} : Set ℤ) = {b u₂, b v₂} := by
      by_contra hne_set
      have hnorm {x y : ℤ} : pairPowerSet T x y = pairPowerSet T (min x y) (max x y) := by
        rcases le_total x y with hxy | hyx
        · rw [min_eq_left hxy, max_eq_right hxy]
        · rw [min_eq_right hyx, max_eq_left hyx, pairPowerSet_comm]
      have hseq {x y : ℤ} : ({min x y, max x y} : Set ℤ) = {x, y} := by
        rcases le_total x y with hxy | hyx
        · rw [min_eq_left hxy, max_eq_right hxy]
        · rw [min_eq_right hyx, max_eq_left hyx, Set.pair_comm]
      have hdisj : Disjoint (pairPowerSet T (a u₁) (a v₁)) (pairPowerSet T (b u₂) (b v₂)) := by
        rw [@hnorm (a u₁) (a v₁), @hnorm (b u₂) (b v₂)]
        exact h.disjoint_pairPowerSet
          (by rcases min_cases (a u₁) (a v₁) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption)
          (by rcases max_cases (a u₁) (a v₁) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption)
          min_le_max
          (by rcases min_cases (b u₂) (b v₂) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption)
          (by rcases max_cases (b u₂) (b v₂) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption)
          min_le_max fun hpq ↦ hne_set <| by
            obtain ⟨e1, e2⟩ := Prod.mk.inj hpq
            rw [← @hseq (a u₁) (a v₁), ← @hseq (b u₂) (b v₂), e1, e2]
      exact Set.disjoint_left.mp hdisj
        ⟨g u₁, ht_mem u₁, g v₁, ht_mem v₁, hguv₁, rfl⟩
        ⟨g u₂, ht_mem u₂, g v₂, ht_mem v₂, hguv₂, hprod_eq.symm⟩
    by_cases heq_exp1 : a u₁ = a v₁
    · have hbu2 : b u₂ ∈ ({a u₁, a v₁} : Set ℤ) := hset_exp.symm ▸ by simp
      have hbv2 : b v₂ ∈ ({a u₁, a v₁} : Set ℤ) := hset_exp.symm ▸ by simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, heq_exp1, or_self] at hbu2 hbv2
      have hprod_eq' : g u₁ ^ a v₁ * g v₁ ^ a v₁ = g u₂ ^ a v₁ * g v₂ ^ a v₁ := by
        calc g u₁ ^ a v₁ * g v₁ ^ a v₁ = g u₁ ^ a u₁ * g v₁ ^ a v₁ := by rw [heq_exp1]
          _ = g u₂ ^ b u₂ * g v₂ ^ b v₂ := hprod_eq
          _ = g u₂ ^ a v₁ * g v₂ ^ a v₁ := by rw [hbu2, hbv2]
      rcases eq_or_swap hguv₁ (h.pairPowerSet_inj_unordered hv₁I (ht_mem u₁)
        (ht_mem v₁) (ht_mem u₂) (ht_mem v₂) hguv₁ hguv₂ hprod_eq') with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hu' := hg_inj hu; have hv' := hg_inj hv; subst hu'; subst hv'
        rw [heq_exp1, hbu2, hbv2]
      · have hu' := hg_inj hu; have hv' := hg_inj hv; subst hu'; subst hv'
        rw [heq_exp1, hbu2, hbv2, add_comm]
    · have heq_or_swap_int : ∀ {i0 j0 k0 l0 : ℤ}, i0 ≠ j0 → ({i0, j0} : Set ℤ) = {k0, l0} →
          (i0 = k0 ∧ j0 = l0) ∨ (i0 = l0 ∧ j0 = k0) := by
        intro i0 j0 k0 l0 hij hset
        have hm1 : i0 ∈ ({k0, l0} : Set ℤ) := by rw [← hset]; simp
        have hm2 : j0 ∈ ({k0, l0} : Set ℤ) := by rw [← hset]; simp
        rcases Set.mem_insert_iff.mp hm1 with h11 | h12
        · rcases Set.mem_insert_iff.mp hm2 with h21 | h22
          · exact absurd (h11.trans h21.symm) hij
          · exact Or.inl ⟨h11, Set.mem_singleton_iff.mp h22⟩
        · rcases Set.mem_insert_iff.mp hm2 with h21 | h22
          · exact Or.inr ⟨Set.mem_singleton_iff.mp h12, h21⟩
          · exact absurd ((Set.mem_singleton_iff.mp h12).trans
              (Set.mem_singleton_iff.mp h22).symm) hij
      rcases heq_or_swap_int heq_exp1 hset_exp with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2] at hprod_eq
        obtain ⟨hgu, hgv⟩ := h.pairPowerSet_inj_of_ne hu₂I hv₂I (by omega)
          (ht_mem u₁) (ht_mem v₁) (ht_mem u₂) (ht_mem v₂) hguv₁ hguv₂ hprod_eq
        have hu' := hg_inj hgu; have hv' := hg_inj hgv; subst hu'; subst hv'; rw [e1, e2]
      · rw [e1, e2, mul_comm (g u₂ ^ b u₂)] at hprod_eq
        obtain ⟨hgu, hgv⟩ := h.pairPowerSet_inj_of_ne hv₂I hu₂I (by omega)
          (ht_mem u₁) (ht_mem v₁) (ht_mem v₂) (ht_mem u₂) hguv₁ hguv₂.symm hprod_eq
        have hu' := hg_inj hgu; have hv' := hg_inj hgv; subst hu'; subst hv'; rw [e1, e2, add_comm]

private def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupNat xs

private theorem nodupNat_eq_true_iff (l : List ℕ) : nodupNat l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupNat]
  | cons x xs ih => simp [nodupNat, Bool.and_eq_true, List.nodup_cons, ih]

private def newElems67Nat (ts : List ℕ) (x : ℕ) : List ℕ :=
  [x % 67, (2 * x) % 67, (3 * x) % 67] ++ ts.flatMap fun tk ↦
    [(x + tk) % 67, (x + 2 * tk) % 67, (x + 3 * tk) % 67,
     (2 * x + tk) % 67, (2 * x + 2 * tk) % 67, (2 * x + 3 * tk) % 67,
     (3 * x + tk) % 67, (3 * x + 2 * tk) % 67, (3 * x + 3 * tk) % 67]

private def extendStates67Nat (states : List (List ℕ × List ℕ)) :
    List (List ℕ × List ℕ) :=
  states.flatMap fun (ts, seen) ↦
    let lastVal := ts.getLastD 0
    ((List.range 67).filter fun v ↦ lastVal < v).filterMap fun v ↦
      if seen.contains (v % 67) then none
      else
        let ne := newElems67Nat ts v
        if nodupNat ne && ne.all (fun y ↦ !seen.contains y) then
          some (ts ++ [v], seen ++ ne)
        else none

private def states67_1 : List (List ℕ × List ℕ) := extendStates67Nat [([1], [0, 1, 2, 3])]
private def states67_2 : List (List ℕ × List ℕ) := extendStates67Nat states67_1

private theorem extendStates67Nat_split {k : ℕ} {xs : List (List ℕ × List ℕ)}
    (h1 : extendStates67Nat (xs.take k) = []) (h2 : extendStates67Nat (xs.drop k) = []) :
    extendStates67Nat xs = [] := by
  rw [← List.take_append_drop k xs]; unfold extendStates67Nat
  rw [List.flatMap_append]; exact List.append_eq_nil_iff.mpr ⟨h1, h2⟩

private theorem states67_3_c0 : extendStates67Nat (states67_2.take 10) = [] := by decide
private theorem states67_3_c1 : extendStates67Nat ((states67_2.drop 10).take 10) = [] := by decide
private theorem states67_3_c2 : extendStates67Nat ((states67_2.drop 20).take 10) = [] := by decide
private theorem states67_3_c3 : extendStates67Nat ((states67_2.drop 30).take 10) = [] := by decide
private theorem states67_3_c4 : extendStates67Nat ((states67_2.drop 40).take 10) = [] := by decide
private theorem states67_3_c5 : extendStates67Nat ((states67_2.drop 50).take 10) = [] := by decide
private theorem states67_3_c6 : extendStates67Nat ((states67_2.drop 60).take 10) = [] := by decide
private theorem states67_3_c7 : extendStates67Nat ((states67_2.drop 70).take 10) = [] := by decide
private theorem states67_3_c8 : extendStates67Nat ((states67_2.drop 80).take 10) = [] := by decide
private theorem states67_3_c9 : extendStates67Nat (states67_2.drop 90) = [] := by decide

private theorem states67_3_eq_nil : extendStates67Nat states67_2 = [] := by
  refine extendStates67Nat_split (k := 10) states67_3_c0 ?_
  refine extendStates67Nat_split (k := 10) states67_3_c1 ?_
  refine extendStates67Nat_split (k := 10) states67_3_c2 ?_
  refine extendStates67Nat_split (k := 10) states67_3_c3 ?_
  refine extendStates67Nat_split (k := 10) states67_3_c4 ?_
  refine extendStates67Nat_split (k := 10) states67_3_c5 ?_
  refine extendStates67Nat_split (k := 10) states67_3_c6 ?_
  refine extendStates67Nat_split (k := 10) states67_3_c7 ?_
  exact extendStates67Nat_split (k := 10) states67_3_c8 states67_3_c9

private theorem mem_extendStates67Nat {ts seen : List ℕ} {v : ℕ}
    {states : List (List ℕ × List ℕ)}
    (hs : (ts, seen) ∈ states) (hv : v < 67) (hgt : ts.getLastD 0 < v)
    (hnd : (newElems67Nat ts v).Nodup)
    (hall : (newElems67Nat ts v).all (fun y ↦ !seen.contains y) = true) :
    (ts ++ [v], seen ++ newElems67Nat ts v) ∈ extendStates67Nat states := by
  have hnot0 : seen.contains (v % 67) = false := by
    simpa using List.all_eq_true.mp hall (v % 67) (by simp [newElems67Nat])
  simp only [extendStates67Nat, List.mem_flatMap, List.mem_filterMap, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  refine ⟨(ts, seen), hs, v, ⟨hv, hgt⟩, ?_⟩
  rw [hnot0, (nodupNat_eq_true_iff _).mpr hnd, hall]; rfl

private def vec4Nat (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℤ :=
  if k = 0 then c0 else if k = 1 then c1 else if k = 2 then c2 else c3

private def ballLayer0 : List (Fin 4 → ℤ) := [0, 1, 2, 3].map fun a ↦ vec4Nat a 0 0 0
private def ballLayer1 : List (Fin 4 → ℤ) :=
  [1, 2, 3].map (fun b ↦ vec4Nat 0 b 0 0) ++
    ([1, 2, 3].flatMap fun b ↦ [1, 2, 3].map fun a ↦ vec4Nat a b 0 0)
private def ballLayer2 : List (Fin 4 → ℤ) :=
  [1, 2, 3].map (fun c ↦ vec4Nat 0 0 c 0) ++
    ([1, 2, 3].flatMap fun c ↦ [1, 2, 3].map fun a ↦ vec4Nat a 0 c 0) ++
    ([1, 2, 3].flatMap fun c ↦ [1, 2, 3].map fun b ↦ vec4Nat 0 b c 0)
private def ballLayer3 : List (Fin 4 → ℤ) :=
  [1, 2, 3].map (fun d ↦ vec4Nat 0 0 0 d) ++
    ([1, 2, 3].flatMap fun d ↦ [1, 2, 3].map fun a ↦ vec4Nat a 0 0 d) ++
    ([1, 2, 3].flatMap fun d ↦ [1, 2, 3].map fun b ↦ vec4Nat 0 b 0 d) ++
    ([1, 2, 3].flatMap fun d ↦ [1, 2, 3].map fun c ↦ vec4Nat 0 0 c d)

private theorem ballLayers_mem_errorBall :
    ∀ v ∈ ballLayer0 ++ ballLayer1 ++ ballLayer2 ++ ballLayer3, v ∈ errorBall 4 2 3 0 := by
  have hmem : ∀ c0 c1 c2 c3 : ℕ, c0 ≤ 3 → c1 ≤ 3 → c2 ≤ 3 → c3 ≤ 3 →
      ((if c0 = 0 then 0 else 1) + (if c1 = 0 then 0 else 1) +
       (if c2 = 0 then 0 else 1) + (if c3 = 0 then 0 else 1) ≤ 2) →
      vec4Nat c0 c1 c2 c3 ∈ errorBall 4 2 3 0 := by
    intro c0 c1 c2 c3 h0 h1 h2 h3 hwt
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [vec4Nat] <;> omega
    · have hc : ∀ (q : Fin 4 → Prop) [DecidablePred q],
          (Finset.univ.filter q).card =
            (if q 0 then 1 else 0) + (if q 1 then 1 else 0) +
            (if q 2 then 1 else 0) + (if q 3 then 1 else 0) := by
        intro q _; simp only [Finset.card_filter, Fin.sum_univ_four]
      rw [hammingNorm_eq_card_filter, hc]
      simp only [vec4Nat, ne_eq, ite_not, Fin.reduceEq, ↓reduceIte, Int.natCast_eq_zero]; omega
  intro v hv
  simp only [ballLayer0, ballLayer1, ballLayer2, ballLayer3, List.mem_append, List.mem_map,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (((⟨a, ha, rfl⟩) | (⟨b, hb, rfl⟩ | ⟨b, hb, a, ha, rfl⟩)) |
    ((⟨c, hc, rfl⟩ | ⟨c, hc, a, ha, rfl⟩) | ⟨c, hc, b, hb, rfl⟩)) |
    (((⟨d, hd, rfl⟩ | ⟨d, hd, a, ha, rfl⟩) | ⟨d, hd, b, hb, rfl⟩) | ⟨d, hd, c, hc, rfl⟩) <;>
    (apply hmem; omega; omega; omega; omega; split_ifs <;> omega)

private theorem ballLayers_nodup :
    (ballLayer0 ++ ballLayer1 ++ ballLayer2 ++ ballLayer3).Nodup := by decide

private theorem zmod67_no_injOn (s : Fin 4 → ZMod 67)
    (hs0 : (s 0).val = 1) (hs01 : (s 0).val < (s 1).val)
    (hs12 : (s 1).val < (s 2).val) (hs23 : (s 2).val < (s 3).val)
    (hinj : Set.InjOn (fun a : Fin 4 → ℤ ↦ ∑ k : Fin 4, (a k : ZMod 67) * s k)
      (errorBall 4 2 3 0)) : False := by
  let f : (Fin 4 → ℤ) → ZMod 67 := fun a ↦ ∑ k : Fin 4, (a k : ZMod 67) * s k
  let fNat : (Fin 4 → ℤ) → ℕ := fun a ↦ (f a).val
  have hinjNat : Set.InjOn fNat (errorBall 4 2 3 0) := fun a ha b hb hab ↦
    hinj ha hb (ZMod.val_injective 67 hab)
  have hs0_eq : s 0 = 1 := by
    simpa [ZMod.natCast_zmod_val] using (congr_arg Nat.cast hs0 : ((s 0).val : ZMod 67) = (1 : ℕ))
  have hfNat_vec : ∀ c0 c1 c2 c3 : ℕ,
      fNat (vec4Nat c0 c1 c2 c3) =
        (c0 * 1 + c1 * (s 1).val + c2 * (s 2).val + c3 * (s 3).val) % 67 := by
    intro c0 c1 c2 c3
    have hf_eq : f (vec4Nat c0 c1 c2 c3) =
        ((c0 * 1 + c1 * (s 1).val + c2 * (s 2).val + c3 * (s 3).val : ℕ) : ZMod 67) := by
      simp only [f, vec4Nat, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
      norm_num; simp only [hs0_eq]; ring
    simp only [fNat, hf_eq, ZMod.val_natCast]
  have hmod_ring : ∀ x y : ℕ, x = y → x % 67 = y % 67 := fun _ _ h ↦ congr_arg (· % 67) h
  have hmap0 : ballLayer0.map fNat = [0, 1, 2, 3] := by
    simp only [ballLayer0, List.map_cons, List.map_nil, hfNat_vec, zero_mul, add_zero, mul_one]
  have hmap1 : ballLayer1.map fNat = newElems67Nat [1] (s 1).val := by
    simp only [ballLayer1, newElems67Nat, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hfNat_vec, mul_one, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
    repeat' refine congr_arg₂ List.cons (hmod_ring _ _ (by ring)) ?_
    rfl
  have hmap2 : ballLayer2.map fNat = newElems67Nat [1, (s 1).val] (s 2).val := by
    simp only [ballLayer2, newElems67Nat, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hfNat_vec, mul_one, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
    repeat' refine congr_arg₂ List.cons (hmod_ring _ _ (by ring)) ?_
    rfl
  have hmap3 : ballLayer3.map fNat = newElems67Nat [1, (s 1).val, (s 2).val] (s 3).val := by
    simp only [ballLayer3, newElems67Nat, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hfNat_vec, mul_one, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
    repeat' refine congr_arg₂ List.cons (hmod_ring _ _ (by ring)) ?_
    rfl
  have step_ok : ∀ (ts : List ℕ) (vecs : List (Fin 4 → ℤ)) (x : ℕ) (xvecs : List (Fin 4 → ℤ)),
      (vecs ++ xvecs).Nodup → (∀ v ∈ vecs ++ xvecs, v ∈ errorBall 4 2 3 0) →
      xvecs.map fNat = newElems67Nat ts x →
      (newElems67Nat ts x).Nodup ∧
        (newElems67Nat ts x).all (fun y ↦ !(vecs.map fNat).contains y) := by
    intro ts vecs x xvecs hnd hball hmap; rw [← hmap]
    obtain ⟨hnd1, hnd2, hdisj⟩ := List.nodup_append.mp hnd
    refine ⟨hnd2.map_on fun a ha b hb hab ↦
      hinjNat (hball a (List.mem_append_right _ ha)) (hball b (List.mem_append_right _ hb)) hab, ?_⟩
    rw [List.all_eq_true]; intro y hy; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    rintro hmem; obtain ⟨b, hb, hab⟩ := List.mem_map.mp hmem
    exact hdisj b hb a ha (hinjNat (hball a (List.mem_append_right _ ha))
      (hball b (List.mem_append_left _ hb)) hab.symm).symm
  have hnd012 : (ballLayer0 ++ ballLayer1 ++ ballLayer2).Nodup :=
    (List.nodup_append.mp ballLayers_nodup).1
  have hnd01 : (ballLayer0 ++ ballLayer1).Nodup := (List.nodup_append.mp hnd012).1
  have hst1 := step_ok [1] ballLayer0 (s 1).val ballLayer1 hnd01
    (fun v hv ↦ ballLayers_mem_errorBall v (List.mem_append_left _ (List.mem_append_left _ hv)))
    hmap1
  have hst2 := step_ok [1, (s 1).val] (ballLayer0 ++ ballLayer1) (s 2).val ballLayer2 hnd012
    (fun v hv ↦ ballLayers_mem_errorBall v (List.mem_append_left _ hv)) hmap2
  have hst3 := step_ok [1, (s 1).val, (s 2).val] (ballLayer0 ++ ballLayer1 ++ ballLayer2)
    (s 3).val ballLayer3 ballLayers_nodup ballLayers_mem_errorBall hmap3
  have hmem_s1 : ([1, (s 1).val], [0, 1, 2, 3] ++ newElems67Nat [1] (s 1).val) ∈ states67_1 :=
    mem_extendStates67Nat (List.mem_singleton.mpr rfl) (ZMod.val_lt _) (by simpa [hs0] using hs01)
      hst1.1 (by simpa [hmap0] using hst1.2)
  have hmem_s2 : ([1, (s 1).val, (s 2).val],
      [0, 1, 2, 3] ++ newElems67Nat [1] (s 1).val ++ newElems67Nat [1, (s 1).val] (s 2).val) ∈
      states67_2 :=
    mem_extendStates67Nat hmem_s1 (ZMod.val_lt _) (by simpa using hs12) hst2.1
      (by simpa [List.map_append, hmap0, hmap1] using hst2.2)
  have hmem_s3 : ([1, (s 1).val, (s 2).val, (s 3).val],
      [0, 1, 2, 3] ++ newElems67Nat [1] (s 1).val ++ newElems67Nat [1, (s 1).val] (s 2).val ++
        newElems67Nat [1, (s 1).val, (s 2).val] (s 3).val) ∈ extendStates67Nat states67_2 :=
    mem_extendStates67Nat hmem_s2 (ZMod.val_lt _) (by simpa using hs23) hst3.1
      (by simpa [List.map_append, hmap0, hmap1, hmap2] using hst3.2)
  rw [states67_3_eq_nil] at hmem_s3; exact List.not_mem_nil hmem_s3

private theorem ncard_ne_four_of_three_zero (h : IsBallTilingSet 3 0 T) (hn : T.ncard = 4) :
    False := by
  have hG : Finite G := h.finite_group
  have h67 : Nat.card G = 67 := by rw [h.card_group, hn]; decide
  obtain ⟨t, ht_inj, hinj⟩ := exists_zmod_injOn_of_three_zero h hn
    (zmodMulEquivOfCard h67
      (prime_dvd_exponent_of_dvd_card (by decide) (by rw [h67] : 67 ∣ Nat.card G)))
  have htk_ne : ∀ (f : Fin 4 → ZMod 67),
      Set.InjOn (fun a : Fin 4 → ℤ ↦ ∑ k : Fin 4, (a k : ZMod 67) * f k) (errorBall 4 2 3 0) →
      ∀ k : Fin 4, f k ≠ 0 := by
    intro f hf k hfk
    have heq : (∑ j : Fin 4, (((Pi.single k (1 : ℤ) : Fin 4 → ℤ) j : ZMod 67) * f j)) =
        ∑ j : Fin 4, (((0 : Fin 4 → ℤ) j : ZMod 67) * f j) :=
      (Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
        (fun hk' ↦ absurd (Finset.mem_univ k) hk')).trans (by simp [hfk])
    have hmem1 : Pi.single k (1 : ℤ) ∈ errorBall 4 2 3 0 :=
      ⟨fun i ↦ by by_cases hik : i = k <;> simp [hik],
        by rw [hammingNorm_single _ (by decide)]; omega⟩
    have hk1 := congr_fun (hf hmem1 (zero_mem_errorBall 4 2 3 0) heq) k; simp at hk1
  have ht0_ne : t 0 ≠ 0 := htk_ne t hinj 0
  have ht0_pos : 0 < (t 0).val := Nat.pos_of_ne_zero fun h0 ↦
    ht0_ne (ZMod.val_injective 67 (by simpa using h0))
  have ht0_cop : Nat.Coprime (t 0).val 67 := by
    have hlt := ZMod.val_lt (t 0); interval_cases hval : (t 0).val <;> decide
  let u : (ZMod 67)ˣ := ZMod.unitOfCoprime (t 0).val ht0_cop
  have hu_val : (u : ZMod 67) = t 0 := ZMod.natCast_zmod_val (t 0)
  let t' : Fin 4 → ZMod 67 := fun k ↦ (u⁻¹ : (ZMod 67)ˣ) * t k
  have ht'0 : t' 0 = 1 := by dsimp only [t']; rw [← hu_val, Units.inv_mul]
  have ht'_inj : Function.Injective t' := fun _ _ hij ↦ ht_inj ((Units.mul_right_inj u⁻¹).mp hij)
  have hinj' : Set.InjOn (fun a : Fin 4 → ℤ ↦ ∑ k : Fin 4, (a k : ZMod 67) * t' k)
      (errorBall 4 2 3 0) := by
    intro a ha b hb heq; apply hinj ha hb ((Units.mul_right_inj u⁻¹).mp ?_)
    have hmul_sum : ∀ x : Fin 4 → ℤ,
        (u⁻¹ : (ZMod 67)ˣ) * ∑ k : Fin 4, (x k : ZMod 67) * t k =
          ∑ k : Fin 4, (x k : ZMod 67) * t' k := fun x ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [t']; ring
    dsimp only at heq; rw [hmul_sum a, hmul_sum b, heq]
  have hval_gt1 : ∀ k : Fin 4, k ≠ 0 → 1 < (t' k).val := by
    intro k hk0
    have hne0 : (t' k).val ≠ 0 := fun h0 ↦
      htk_ne t' hinj' k (ZMod.val_injective 67 (by simpa using h0))
    have hne1 : (t' k).val ≠ 1 := fun h1 ↦
      hk0 (ht'_inj (ZMod.val_injective 67 (h1.trans (by rw [ht'0]; decide))))
    omega
  have h12 : (t' 1).val ≠ (t' 2).val := fun h ↦
    absurd (ht'_inj (ZMod.val_injective 67 h)) (by decide)
  have h13 : (t' 1).val ≠ (t' 3).val := fun h ↦
    absurd (ht'_inj (ZMod.val_injective 67 h)) (by decide)
  have h23 : (t' 2).val ≠ (t' 3).val := fun h ↦
    absurd (ht'_inj (ZMod.val_injective 67 h)) (by decide)
  have hgt1 := hval_gt1 1 (by decide); have hgt2 := hval_gt1 2 (by decide)
  have hgt3 := hval_gt1 3 (by decide)
  have hex_perm : ∃ σ : Equiv.Perm (Fin 4),
      (t' (σ 0)).val = 1 ∧ (t' (σ 0)).val < (t' (σ 1)).val ∧
        (t' (σ 1)).val < (t' (σ 2)).val ∧ (t' (σ 2)).val < (t' (σ 3)).val := by
    have ht0v : (t' 0).val = 1 := by rw [ht'0]; decide
    rcases lt_trichotomy (t' 1).val (t' 2).val with h1_2 | h1_2 | h2_1
    · rcases lt_trichotomy (t' 2).val (t' 3).val with h2_3 | h2_3 | h3_2
      · exact ⟨Equiv.refl _, by simp [ht0v, hgt1, h1_2, h2_3]⟩
      · exact absurd h2_3 h23
      · rcases lt_trichotomy (t' 1).val (t' 3).val with h1_3 | h1_3 | h3_1
        · exact ⟨Equiv.swap 2 3,
            by simp [Equiv.swap_apply_def, Fin.reduceEq, ht0v, hgt1, h1_3, h3_2]⟩
        · exact absurd h1_3 h13
        · exact ⟨Equiv.swap 1 3 * Equiv.swap 2 3, by
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.reduceEq,
              ht0v, hgt3, h3_1, h1_2]⟩
    · exact absurd h1_2 h12
    · rcases lt_trichotomy (t' 1).val (t' 3).val with h1_3 | h1_3 | h3_1
      · exact ⟨Equiv.swap 1 2,
          by simp [Equiv.swap_apply_def, Fin.reduceEq, ht0v, hgt2, h2_1, h1_3]⟩
      · exact absurd h1_3 h13
      · rcases lt_trichotomy (t' 2).val (t' 3).val with h2_3 | h2_3 | h3_2
        · exact ⟨Equiv.swap 2 3 * Equiv.swap 1 3, by
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.reduceEq,
              ht0v, hgt2, h2_3, h3_1]⟩
        · exact absurd h2_3 h23
        · exact ⟨Equiv.swap 1 3,
            by simp [Equiv.swap_apply_def, Fin.reduceEq, ht0v, hgt3, h3_2, h2_1]⟩
  obtain ⟨σ, hσ0, hσ01, hσ12, hσ23⟩ := hex_perm
  refine zmod67_no_injOn (fun k ↦ t' (σ k)) hσ0 hσ01 hσ12 hσ23 fun a ha b hb heq ↦ ?_
  have hperm_ball : ∀ x ∈ errorBall 4 2 3 0, (fun j ↦ x (σ.symm j)) ∈ errorBall 4 2 3 0 := by
    intro x hx; obtain ⟨hbnd, hwt⟩ := mem_errorBall.mp hx; refine ⟨fun j ↦ hbnd (σ.symm j), ?_⟩
    have hcard : (Finset.univ.filter fun j : Fin 4 ↦ x (σ.symm j) ≠ 0).card =
        (Finset.univ.filter fun k : Fin 4 ↦ x k ≠ 0).card :=
      Finset.card_bij (fun j _ ↦ σ.symm j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ σ.symm.injective h)
        (fun k hk ↦ ⟨σ k, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩)
    rwa [hammingNorm_eq_card_filter, hcard]
  have hsum_perm : ∀ x : Fin 4 → ℤ,
      (∑ k : Fin 4, (x k : ZMod 67) * t' (σ k)) = ∑ j : Fin 4, ((x (σ.symm j) : ZMod 67) * t' j) :=
    fun x ↦ (Equiv.sum_comp σ.symm (fun k ↦ (x k : ZMod 67) * t' (σ k))).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ by rw [Equiv.apply_symm_apply])
  have hab' := hinj' (hperm_ball a ha) (hperm_ball b hb)
    (by dsimp only at heq ⊢; rw [← hsum_perm a, ← hsum_perm b, heq])
  ext k; simpa using congr_fun hab' (σ k)

/-! ### 2. Parity contradiction and elimination of `n = 5, 6` -/

private theorem zmod_two_mul_half_cases {m : ℕ} [NeZero (2 * m)] (y : ZMod (2 * m)) :
    (m : ZMod (2 * m)) * y = 0 ∨ (m : ZMod (2 * m)) * y = m := by
  have h2m : (m : ZMod (2 * m)) * 2 = 0 := by
    have h : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self (2 * m)
    push_cast at h; exact (mul_comm (m : ZMod (2 * m)) 2).trans h
  have hprod : (m : ZMod (2 * m)) * y = (m : ZMod (2 * m)) * (y.val % 2 : ℕ) := by
    calc (m : ZMod (2 * m)) * y
        = (m : ZMod (2 * m)) * ((2 * (y.val / 2) + y.val % 2 : ℕ) : ZMod (2 * m)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val y, ← Nat.div_add_mod y.val 2]
      _ = ((m : ZMod (2 * m)) * 2) * (y.val / 2 : ℕ) + (m : ZMod (2 * m)) * (y.val % 2 : ℕ) := by
            push_cast; ring
      _ = (m : ZMod (2 * m)) * (y.val % 2 : ℕ) := by rw [h2m, zero_mul, zero_add]
  rcases Nat.mod_two_eq_zero_or_one y.val with h0 | h1
  · simp [hprod, h0]
  · simp [hprod, h1]

private theorem card_zmod_two_mul_half_eq_zero {m : ℕ} (hm : 0 < m) [NeZero (2 * m)] :
    ((Finset.univ : Finset (ZMod (2 * m))).filter fun x : ZMod (2 * m) ↦
      (m : ZMod (2 * m)) * x = 0).card = m := by
  have hbij : ((Finset.range m).image fun k : ℕ ↦ ((2 * k : ℕ) : ZMod (2 * m))) =
      (Finset.univ : Finset (ZMod (2 * m))).filter fun x : ZMod (2 * m) ↦
        (m : ZMod (2 * m)) * x = 0 := by
    ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, _, rfl⟩
      calc (m : ZMod (2 * m)) * ((2 * k : ℕ) : ZMod (2 * m))
          = ((2 * m : ℕ) : ZMod (2 * m)) * (k : ZMod (2 * m)) := by push_cast; ring
        _ = 0 := by rw [ZMod.natCast_self, zero_mul]
    · intro hx
      have h0 : ((m * x.val : ℕ) : ZMod (2 * m)) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val]; exact hx
      rw [ZMod.natCast_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ :=
        Nat.dvd_of_mul_dvd_mul_left hm (by simpa [mul_comm] using h0 : m * 2 ∣ m * x.val)
      refine ⟨k, ?_, by rw [← hk, ZMod.natCast_zmod_val]⟩
      have hlt : x.val < 2 * m := ZMod.val_lt x; rw [hk] at hlt; omega
  rw [← hbij, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha' : 2 * a < 2 * m := by simp only [Finset.coe_range, Set.mem_Iio] at ha; omega
  have hb' : 2 * b < 2 * m := by simp only [Finset.coe_range, Set.mem_Iio] at hb; omega
  have hv := congr_arg ZMod.val hab
  rw [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv; omega

private theorem card_mod_two_eq_filter_fixed_of_invol {α : Type*} [DecidableEq α]
    (S : Finset α) (τ : α → α)
    (hclosed : ∀ x ∈ S, τ x ∈ S) (hinvol : ∀ x ∈ S, τ (τ x) = x) :
    S.card % 2 = (S.filter fun x ↦ τ x = x).card % 2 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hall : ∀ x ∈ S, τ x = x
    · rw [Finset.filter_true_of_mem hall]
    · push Not at hall; obtain ⟨a, ha, hne⟩ := hall
      let S' := (S.erase a).erase (τ a); have hta : τ a ∈ S := hclosed a ha
      have hS'_sub : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), fun heq ↦
          Finset.notMem_erase _ _ (Finset.mem_of_mem_erase (heq ▸ ha))⟩
      have hclosed' : ∀ x ∈ S', τ x ∈ S' := by
        intro x hx; obtain ⟨hx1, hx2⟩ := Finset.mem_erase.mp hx
        obtain ⟨hx3, hxS⟩ := Finset.mem_erase.mp hx2
        refine Finset.mem_erase.mpr ⟨fun h ↦ hx3 (by rw [← hinvol x hxS, h, hinvol a ha]),
          Finset.mem_erase.mpr ⟨fun h ↦ hx1 (by rw [← hinvol x hxS, h]), hclosed x hxS⟩⟩
      have hcard : S.card = S'.card + 2 := by
        have h1 := Finset.card_erase_add_one ha
        have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne, hta⟩)
        dsimp only [S']; omega
      have hfilt_eq : (S.filter fun x ↦ τ x = x) = (S'.filter fun x ↦ τ x = x) := by
        ext x; simp only [S', Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨hxS, hfix⟩ ↦ ⟨⟨fun h ↦ ?_, fun h ↦ hne (h ▸ hfix), hxS⟩, hfix⟩,
          fun ⟨⟨_, _, hxS⟩, hfix⟩ ↦ ⟨hxS, hfix⟩⟩
        rw [h, hinvol a ha] at hfix; exact hne hfix.symm
      rw [hcard, Nat.add_mod_right, ih S' hS'_sub hclosed'
        (fun x hx ↦ hinvol x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))), hfilt_eq]

private def flip30 (z : ℤ) : ℤ := if z = 1 then 3 else if z = 3 then 1 else z

private theorem even_card_ball_half_filter_mod_two {n m : ℕ} (e : ℕ) :
    ((errorBallFinset n 2 3 0).filter fun a : Fin n → ℤ ↦
      (∑ k : Fin n, ((a k : ZMod (2 * m)) *
        (if k.1 < e then (0 : ZMod (2 * m)) else m))) = 0).card % 2 =
    ((Finset.univ : Finset (Finset (Fin n))).filter fun s : Finset (Fin n) ↦
      s.card ≤ 2).card % 2 := by
  let B := (errorBallFinset n 2 3 0).filter fun a : Fin n → ℤ ↦
    (∑ k : Fin n, ((a k : ZMod (2 * m)) * (if k.1 < e then (0 : ZMod (2 * m)) else m))) = 0
  let τ : (Fin n → ℤ) → (Fin n → ℤ) := fun a k ↦ flip30 (a k)
  have hflip_mul : ∀ z : ℤ, (flip30 z : ZMod (2 * m)) * m = (z : ZMod (2 * m)) * m := by
    intro z; simp only [flip30]; split_ifs with h1 h3
    · subst h1
      calc ((3 : ℤ) : ZMod (2 * m)) * m
          = ((2 * m : ℕ) : ZMod (2 * m)) + ((1 : ℤ) : ZMod (2 * m)) * m := by push_cast; ring
        _ = ((1 : ℤ) : ZMod (2 * m)) * m := by rw [ZMod.natCast_self, zero_add]
    · subst h3
      calc ((1 : ℤ) : ZMod (2 * m)) * m
          = ((3 : ℤ) : ZMod (2 * m)) * m - ((2 * m : ℕ) : ZMod (2 * m)) := by push_cast; ring
        _ = ((3 : ℤ) : ZMod (2 * m)) * m := by rw [ZMod.natCast_self, sub_zero]
    · rfl
  have hclosed : ∀ a ∈ B, τ a ∈ B := by
    intro a ha; obtain ⟨haB, hsum⟩ := Finset.mem_filter.mp ha; rw [mem_errorBallFinset] at haB
    refine Finset.mem_filter.mpr ⟨mem_errorBallFinset.mpr ⟨fun k ↦ ?_, ?_⟩, ?_⟩
    · have hk := haB.1 k; simp only [τ, flip30]; split_ifs <;> omega
    · have hfilt : (Finset.univ.filter fun k : Fin n ↦ τ a k ≠ 0) =
          Finset.univ.filter fun k : Fin n ↦ a k ≠ 0 := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [τ, flip30]; split_ifs <;> omega
      rw [hammingNorm_eq_card_filter, hfilt]; exact haB.2
    · have hsum' : (∑ k : Fin n, ((τ a k : ZMod (2 * m)) *
          (if k.1 < e then (0 : ZMod (2 * m)) else m))) =
          ∑ k : Fin n, ((a k : ZMod (2 * m)) * (if k.1 < e then (0 : ZMod (2 * m)) else m)) :=
        Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [τ, hflip_mul]
      rw [hsum']; exact hsum
  have hinvol : ∀ a ∈ B, τ (τ a) = a :=
    fun a _ ↦ funext fun k ↦ by simp only [τ, flip30]; split_ifs <;> omega
  rw [card_mod_two_eq_filter_fixed_of_invol B τ hclosed hinvol]; congr 1
  refine Finset.card_bij (fun a _ ↦ Finset.univ.filter fun k : Fin n ↦ a k ≠ 0) ?_ ?_ ?_
  · intro a ha; obtain ⟨haB, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
    rw [mem_errorBallFinset, hammingNorm_eq_card_filter] at haB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haB.2⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    obtain ⟨ha₁B, hfix₁⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨ha₂B, hfix₂⟩ := Finset.mem_filter.mp ha₂
    have hb1_all := (mem_errorBallFinset.mp (Finset.mem_filter.mp ha₁B).1).1
    have hb2_all := (mem_errorBallFinset.mp (Finset.mem_filter.mp ha₂B).1).1
    ext k; have hk₁ := congr_fun hfix₁ k; have hk₂ := congr_fun hfix₂ k
    have hb₁ := hb1_all k; have hb₂ := hb2_all k
    have hmem : (k ∈ Finset.univ.filter fun j : Fin n ↦ a₁ j ≠ 0) ↔
        (k ∈ Finset.univ.filter fun j : Fin n ↦ a₂ j ≠ 0) := by rw [heq]
    dsimp only [τ, flip30] at hk₁ hk₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    split_ifs at hk₁ hk₂ <;> omega
  · intro s hs; have hsc : s.card ≤ 2 := (Finset.mem_filter.mp hs).2
    let a : Fin n → ℤ := fun k ↦ if k ∈ s then 2 else 0
    have haB : a ∈ errorBallFinset n 2 3 0 := by
      refine mem_errorBallFinset.mpr ⟨fun k ↦ by dsimp only [a]; split_ifs <;> omega, ?_⟩
      have hfilt : (Finset.univ.filter fun k : Fin n ↦ a k ≠ 0) = s := by ext k; simp [a]
      rw [hammingNorm_eq_card_filter, hfilt]; exact hsc
    have ha_sum : (∑ k : Fin n, ((a k : ZMod (2 * m)) *
        (if k.1 < e then (0 : ZMod (2 * m)) else m))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_; dsimp only [a]; split_ifs with hks hke
      · simp
      · calc ((2 : ℤ) : ZMod (2 * m)) * (m : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) := by
              push_cast; ring
          _ = 0 := ZMod.natCast_self (2 * m)
      · simp
      · simp
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haB, ha_sum⟩,
      by ext k; simp only [τ, a, flip30]; split_ifs <;> omega⟩, by ext k; simp [a]⟩

private theorem parity_count_contradiction {n m : ℕ} (hm : 0 < m) [NeZero (2 * m)]
    (hcard_eq : (errorBallFinset n 2 3 0).card = Fintype.card (ZMod (2 * m)))
    (hodd_m : m % 2 = 1)
    (heven_fixed : ((Finset.univ : Finset (Finset (Fin n))).filter fun s ↦
      s.card ≤ 2).card % 2 = 0)
    (t : Fin n → ZMod (2 * m))
    (hinj : Set.InjOn (fun a : Fin n → ℤ ↦ ∑ k : Fin n, (a k : ZMod (2 * m)) * t k)
      (errorBall n 2 3 0)) : False := by
  classical
  let N := 2 * m; let half : ZMod N := m
  let f : (Fin n → ℤ) → ZMod N := fun a ↦ ∑ k : Fin n, (a k : ZMod N) * t k
  have hinj_fin : Set.InjOn f (errorBallFinset n 2 3 0 : Set (Fin n → ℤ)) := by
    rw [coe_errorBallFinset]; exact hinj
  have hsurj : ∀ x : ZMod N, ∃ a ∈ errorBallFinset n 2 3 0, f a = x := by
    have hbij : Function.Bijective ((errorBallFinset n 2 3 0 : Set (Fin n → ℤ)).domRestrict f) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Set.injOn_iff_injective.mp hinj_fin, by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard_eq]⟩
    intro x; obtain ⟨⟨a, ha⟩, hfa⟩ := hbij.2 x; exact ⟨a, Finset.mem_coe.mp ha, hfa⟩
  have hfilter_eq : ((errorBallFinset n 2 3 0).filter fun a ↦ half * f a = 0).card =
      ((Finset.univ : Finset (ZMod N)).filter fun x : ZMod N ↦ half * x = 0).card :=
    Finset.card_bij (fun a _ ↦ f a)
      (fun _ ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
      (fun _ ha₁ _ ha₂ heq ↦ hinj_fin (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₂).1 heq)
      (fun x hx ↦ let ⟨a, haB, hfa⟩ := hsurj x
        ⟨a, Finset.mem_filter.mpr ⟨haB, hfa ▸ (Finset.mem_filter.mp hx).2⟩, hfa⟩)
  let E := Finset.univ.filter fun k : Fin n ↦ half * t k = 0
  let O := Finset.univ.filter fun k : Fin n ↦ half * t k ≠ 0
  let e := E.card
  have hEO_card : E.card + O.card = n := by
    have hunion : E ∪ O = Finset.univ := by ext k; simp [E, O, em]
    have hdisj : Disjoint E O := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      dsimp only [E, O] at h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  let embE : Fin E.card ≃ (E : Set (Fin n)) :=
    ((Finset.finite_toSet E).equivFinOfCardEq (Set.ncard_coe_finset E)).symm
  let embO : Fin O.card ≃ (O : Set (Fin n)) :=
    ((Finset.finite_toSet O).equivFinOfCardEq (Set.ncard_coe_finset O)).symm
  let σ : Fin n → Fin n := fun k ↦
    if hk : k.1 < e then (embE ⟨k.1, hk⟩).1 else (embO ⟨k.1 - e, by omega⟩).1
  have hσ_inj : Function.Injective σ := by
    intro i j hij; dsimp only [σ] at hij; split_ifs at hij with hi hj hj
    · exact Fin.ext (Fin.mk.inj (embE.injective (Subtype.ext hij)))
    · exfalso; have h1 := Finset.mem_coe.mp (embE ⟨i.1, hi⟩).2
      have h2 := Finset.mem_coe.mp (embO ⟨j.1 - e, by omega⟩).2
      rw [hij] at h1; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    · exfalso; have h1 := Finset.mem_coe.mp (embO ⟨i.1 - e, by omega⟩).2
      have h2 := Finset.mem_coe.mp (embE ⟨j.1, hj⟩).2
      rw [hij] at h1; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    · exact Fin.ext (by have := Fin.mk.inj (embO.injective (Subtype.ext hij)); omega)
  let σe : Equiv.Perm (Fin n) := Equiv.ofBijective σ
    ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩)
  have hσ_val : ∀ k : Fin n, half * t (σe k) = if k.1 < e then (0 : ZMod N) else half := by
    intro k; change half * t (σ k) = _; dsimp only [σ]; split_ifs with hk
    · exact (Finset.mem_filter.mp (Finset.mem_coe.mp (embE ⟨k.1, hk⟩).2)).2
    · exact (zmod_two_mul_half_cases (t (embO ⟨k.1 - e, by omega⟩).1)).resolve_left
        (Finset.mem_filter.mp (Finset.mem_coe.mp (embO ⟨k.1 - e, by omega⟩).2)).2
  have hperm_ball : ∀ x : Fin n → ℤ, (fun j ↦ x (σe j)) ∈ errorBallFinset n 2 3 0 ↔
      x ∈ errorBallFinset n 2 3 0 := by
    suffices h1 : ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → ℤ),
        x ∈ errorBallFinset n 2 3 0 → (fun j ↦ x (π j)) ∈ errorBallFinset n 2 3 0 by
      intro x; refine ⟨fun hx ↦ ?_, h1 σe x⟩; simpa using h1 σe.symm (fun j ↦ x (σe j)) hx
    intro π x hx; rw [mem_errorBallFinset] at hx ⊢; refine ⟨fun j ↦ hx.1 (π j), ?_⟩
    have hc : (Finset.univ.filter fun j : Fin n ↦ x (π j) ≠ 0).card =
        (Finset.univ.filter fun k : Fin n ↦ x k ≠ 0).card :=
      Finset.card_bij (fun j _ ↦ π j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun k hk ↦ ⟨π.symm k, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩)
    rw [hammingNorm_eq_card_filter] at hx ⊢; rw [hc]; exact hx.2
  have hperm_card :
      ((errorBallFinset n 2 3 0).filter fun a ↦ half * f a = 0).card =
      ((errorBallFinset n 2 3 0).filter fun a : Fin n → ℤ ↦
        (∑ k : Fin n, ((a k : ZMod N) * (if k.1 < e then (0 : ZMod N) else half))) = 0).card := by
    refine Finset.card_bij (fun a _ j ↦ a (σe j))
      (fun a ha ↦ Finset.mem_filter.mpr ⟨(hperm_ball a).mpr (Finset.mem_filter.mp ha).1, ?_⟩)
      (fun _ _ _ _ heq ↦ funext fun k ↦ by simpa using congr_fun heq (σe.symm k))
      (fun b hb ↦ ⟨fun k ↦ b (σe.symm k), Finset.mem_filter.mpr
        ⟨(hperm_ball (fun k ↦ b (σe.symm k))).mp (by simpa using (Finset.mem_filter.mp hb).1), ?_⟩,
        by ext j; simp⟩)
    · have hsum : (∑ k : Fin n, ((a (σe k) : ZMod N) *
          (if k.1 < e then (0 : ZMod N) else half))) = half * f a := by
        simp_rw [← hσ_val]
        have h1 : (∑ k : Fin n, ((a (σe k) : ZMod N) * (half * t (σe k)))) =
            ∑ k : Fin n, half * ((a (σe k) : ZMod N) * t (σe k)) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1, ← Finset.mul_sum, Equiv.sum_comp σe (fun k ↦ (a k : ZMod N) * t k)]
      rw [hsum]; exact (Finset.mem_filter.mp ha).2
    · have hsum : half * f (fun k ↦ b (σe.symm k)) =
          ∑ k : Fin n, ((b k : ZMod N) * (if k.1 < e then (0 : ZMod N) else half)) := by
        dsimp only [f]; rw [Finset.mul_sum]
        have h1 : (∑ k : Fin n, half * ((b (σe.symm k) : ZMod N) * t k)) =
            ∑ k : Fin n, ((b k : ZMod N) * (half * t (σe k))) :=
          (Equiv.sum_comp σe (fun k ↦ half * ((b (σe.symm k) : ZMod N) * t k))).symm.trans
            (Finset.sum_congr rfl fun k _ ↦ by simp only [Equiv.symm_apply_apply]; ring)
        rw [h1]; simp_rw [hσ_val]
      rw [hsum]; exact (Finset.mem_filter.mp hb).2
  have hmod2 : ((errorBallFinset n 2 3 0).filter fun a : Fin n → ℤ ↦
      (∑ k : Fin n, ((a k : ZMod N) *
        (if k.1 < e then (0 : ZMod N) else half))) = 0).card % 2 = 0 :=
    (even_card_ball_half_filter_mod_two e).trans heven_fixed
  have hrhs := card_zmod_two_mul_half_eq_zero hm; rw [hfilter_eq, hrhs] at hperm_card; omega

private theorem ncard_ne_five_of_three_zero (h : IsBallTilingSet 3 0 T) (hn : T.ncard = 5) :
    False := by
  have hG : Finite G := h.finite_group
  have h106 : Nat.card G = 106 := by rw [h.card_group, hn]; decide
  have hdiv : 106 ∣ Monoid.exponent G :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 53)
      (prime_dvd_exponent_of_dvd_card Nat.prime_two (h106 ▸ by decide))
      (prime_dvd_exponent_of_dvd_card (by decide) (h106 ▸ by decide))
  obtain ⟨t, _, hinj⟩ := exists_zmod_injOn_of_three_zero h hn (zmodMulEquivOfCard h106 hdiv)
  have hcard_eq : (errorBallFinset 5 2 3 0).card = Fintype.card (ZMod 106) := by
    rw [card_errorBallFinset_two, ZMod.card]; decide
  exact parity_count_contradiction (m := 53) (by decide) hcard_eq (by decide) (by decide) t hinj

private theorem ncard_ne_six_of_three_zero (h : IsBallTilingSet 3 0 T) (hn : T.ncard = 6) :
    False := by
  have hG : Finite G := h.finite_group
  have h154 : Nat.card G = 154 := by rw [h.card_group, hn]; decide
  have hdiv77 : 77 ∣ Monoid.exponent G :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 7 11)
      (prime_dvd_exponent_of_dvd_card (by decide) (h154 ▸ by decide))
      (prime_dvd_exponent_of_dvd_card (by decide) (h154 ▸ by decide))
  have hdiv : 154 ∣ Monoid.exponent G :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 77)
      (prime_dvd_exponent_of_dvd_card Nat.prime_two (h154 ▸ by decide)) hdiv77
  obtain ⟨t, _, hinj⟩ := exists_zmod_injOn_of_three_zero h hn (zmodMulEquivOfCard h154 hdiv)
  have hcard_eq : (errorBallFinset 6 2 3 0).card = Fintype.card (ZMod 154) := by
    rw [card_errorBallFinset_two, ZMod.card]; decide
  exact parity_count_contradiction (m := 77) (by decide) hcard_eq (by decide) (by decide) t hinj

/-! ### 3. Cardinality upper bound `|T| ≤ 3`, exact equality at `j - i = 4`, and classification -/

/-- Any `IsBallTilingSet 3 0 T` satisfies `|T| ≤ 3`. -/
theorem ncard_le_three_of_three_zero (h : IsBallTilingSet 3 0 T) : T.ncard ≤ 3 := by
  have h6 := h.ncard_le_six_of_three_zero
  interval_cases hcard : T.ncard
  exacts [by omega, by omega, by omega, by omega,
    absurd hcard (ncard_ne_four_of_three_zero h),
    absurd hcard (ncard_ne_five_of_three_zero h),
    absurd hcard (ncard_ne_six_of_three_zero h)]

/-- Any `IsBallTilingSet 3 0 T` with `|T| ≥ 3` satisfies `|T| = 3`. -/
theorem ncard_eq_three_of_three_zero (h : IsBallTilingSet 3 0 T) (hn : 3 ≤ T.ncard) :
    T.ncard = 3 := by
  have h3 := h.ncard_le_three_of_three_zero; omega

/-- For `(i, j) ∈ threeZeroPairs` with `j - i = 4`,
`(pairPowerSet T i j).ncard =
T.ncard ^ 2 - T.ncard - (maxFiberCard T 4 - 1) * T.ncard / 2 - psi T 4 (-i) j`. -/
theorem ncard_pairPowerSet_three_zero_of_sub_eq_four (h : IsBallTilingSet 3 0 T)
    {i j : ℤ} (hp : (i, j) ∈ threeZeroPairs) (heq : j - i = 4) :
    (pairPowerSet T i j).ncard =
      T.ncard ^ 2 - T.ncard - (maxFiberCard T 4 - 1) * T.ncard / 2 - psi T 4 (-i) j := by
  have hG : Finite G := h.finite_group
  have hp' := mem_threeZeroPairs_iff.mp hp
  have hi : i ∈ puncturedIcc (-3) 0 := by rw [mem_puncturedIcc]; omega
  have hj : j ∈ puncturedIcc 0 3 := by rw [mem_puncturedIcc]; omega
  have h3 := h.ncard_le_three_of_three_zero
  interval_cases hcard : T.ncard
  · have hemp : T = ∅ := (Set.ncard_eq_zero h.finite_set).mp hcard
    subst hemp; simp [pairPowerSet_def]
  · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard; subst ha
    have hS : pairPowerSet ({a} : Set G) i j = ∅ := by
      ext x; simp [pairPowerSet_def]
    have hpsi : psi ({a} : Set G) 4 (-i) j = 0 := by
      rw [psi_def, Set.ncard_eq_zero (Set.toFinite _)]; ext x; simp [pairPowerSet_def]
    rw [hS, hpsi]; simp
  · obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hcard
    have hpsi0 : psi ({a, b} : Set G) 4 (-i) j = 0 := by
      rw [psi_def, Set.ncard_eq_zero (Set.toFinite _)]
      ext g
      simp only [Set.mem_ofPred_eq, mem_pairPowerSet, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hg ⟨x, hx, y, hy, hxy, hmul⟩
      rcases hg with hga | hgb <;> subst g <;>
        rcases hx with hxa | hxb <;> subst x <;>
        rcases hy with hya | hyb <;> subst y
      · exact hxy rfl
      · have hxj : a ^ j = b ^ j := by
          calc a ^ j = a ^ (4 + i) := by rw [show (4 : ℤ) + i = j by omega]
            _ = a ^ (4 : ℤ) * a ^ i := zpow_add a 4 i
            _ = (a ^ (-i) * b ^ j) * a ^ i := by rw [← hmul]
            _ = b ^ j := by rw [mul_right_comm, zpow_neg, inv_mul_cancel, one_mul]
        exact hxy (h.injOn_zpow hj (by simp) (by simp) hxj)
      · have hyi : a ^ (-i) = b ^ (-i) := by
          calc a ^ (-i) = a ^ ((4 : ℤ) - j) := by rw [show (4 : ℤ) - j = -i by omega]
            _ = a ^ (4 : ℤ) * a ^ (-j) := by rw [sub_eq_add_neg, zpow_add]
            _ = (b ^ (-i) * a ^ j) * a ^ (-j) := by rw [← hmul]
            _ = b ^ (-i) := by rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
        exact hxy (h.injOn_zpow (by rw [mem_puncturedIcc]; omega) (by simp) (by simp) hyi).symm
      · exact hxy rfl
      · exact hxy rfl
      · have hyi : b ^ (-i) = a ^ (-i) := by
          calc b ^ (-i) = b ^ ((4 : ℤ) - j) := by rw [show (4 : ℤ) - j = -i by omega]
            _ = b ^ (4 : ℤ) * b ^ (-j) := by rw [sub_eq_add_neg, zpow_add]
            _ = (a ^ (-i) * b ^ j) * b ^ (-j) := by rw [← hmul]
            _ = a ^ (-i) := by rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
        exact hxy (h.injOn_zpow (by rw [mem_puncturedIcc]; omega) (by simp) (by simp) hyi).symm
      · have hxj : b ^ j = a ^ j := by
          calc b ^ j = b ^ (4 + i) := by rw [show (4 : ℤ) + i = j by omega]
            _ = b ^ (4 : ℤ) * b ^ i := zpow_add b 4 i
            _ = (b ^ (-i) * a ^ j) * b ^ i := by rw [← hmul]
            _ = a ^ j := by rw [mul_right_comm, zpow_neg, inv_mul_cancel, one_mul]
        exact hxy (h.injOn_zpow hj (by simp) (by simp) hxj)
      · exact hxy rfl
    have hS_eq : pairPowerSet ({a, b} : Set G) i j = {a ^ i * b ^ j, b ^ i * a ^ j} := by
      ext x; simp only [mem_pairPowerSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, hg, k, hk, hgk, rfl⟩
        rcases hg with rfl | rfl <;> rcases hk with rfl | rfl
        exacts [absurd rfl hgk, Or.inl rfl, Or.inr rfl, absurd rfl hgk]
      · rintro (rfl | rfl)
        · exact ⟨a, by simp, b, by simp, hab, rfl⟩
        · exact ⟨b, by simp, a, by simp, hab.symm, rfl⟩
    have heq_iff : a ^ i * b ^ j = b ^ i * a ^ j ↔ a ^ (4 : ℤ) = b ^ (4 : ℤ) := by
      have hmul_ab : a ^ i * b ^ j = b ^ i * a ^ j ↔ a ^ (j - i) = b ^ (j - i) := by
        constructor
        · intro h1
          calc a ^ (j - i)
              = a ^ j * (a ^ i)⁻¹ := zpow_sub a j i
            _ = (b ^ i * a ^ j) * (b ^ i)⁻¹ * (a ^ i)⁻¹ := by
              rw [mul_right_comm (b ^ i), mul_inv_cancel, one_mul]
            _ = (a ^ i * b ^ j) * (b ^ i)⁻¹ * (a ^ i)⁻¹ := by rw [← h1]
            _ = b ^ j * (b ^ i)⁻¹ := by
              rw [mul_right_comm (a ^ i * b ^ j), mul_right_comm (a ^ i), mul_inv_cancel, one_mul]
            _ = b ^ (j - i) := (zpow_sub b j i).symm
        · intro h1
          calc a ^ i * b ^ j
              = a ^ i * (b ^ (j - i) * b ^ i) := by rw [← zpow_add, sub_add_cancel]
            _ = a ^ i * (a ^ (j - i) * b ^ i) := by rw [← h1]
            _ = b ^ i * a ^ j := by
              rw [← mul_assoc, ← zpow_add, add_sub_cancel, mul_comm]
      simpa [heq] using hmul_ab
    rw [hS_eq, hpsi0, Nat.sub_zero]
    by_cases h4 : a ^ (4 : ℤ) = b ^ (4 : ℤ)
    · have hC2 : maxFiberCard ({a, b} : Set G) 4 = 2 := by
        rw [maxFiberCard_def]
        have hfib_a : {x ∈ ({a, b} : Set G) | a ^ (4 : ℤ) = x ^ (4 : ℤ)} = {a, b} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by rcases hx with rfl | rfl <;> [rfl; exact h4]⟩⟩
        have hfib_b : {x ∈ ({a, b} : Set G) | b ^ (4 : ℤ) = x ^ (4 : ℤ)} = {a, b} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by rcases hx with rfl | rfl <;> [exact h4.symm; rfl]⟩⟩
        have hrange2 : (Set.range fun g : ({a, b} : Set G) ↦
            {x ∈ ({a, b} : Set G) | g.1 ^ (4 : ℤ) = x ^ (4 : ℤ)}.ncard) = {2} := by
          ext k; simp only [Set.mem_range, Set.mem_singleton_iff, Subtype.exists]
          constructor
          · rintro ⟨g, hg, rfl⟩
            rcases Set.mem_insert_iff.mp hg with hga | hgb
            · rw [hga, hfib_a, Set.ncard_pair hab]
            · rw [Set.mem_singleton_iff.mp hgb, hfib_b, Set.ncard_pair hab]
          · rintro rfl; exact ⟨a, by simp, by rw [hfib_a, Set.ncard_pair hab]⟩
        rw [hrange2, csSup_singleton]
      rw [heq_iff.mpr h4, Set.pair_eq_singleton, Set.ncard_singleton, hC2]; norm_num
    · have hC1 : maxFiberCard ({a, b} : Set G) 4 = 1 := by
        rw [maxFiberCard_def]
        have hfib_a : {x ∈ ({a, b} : Set G) | a ^ (4 : ℤ) = x ^ (4 : ℤ)} = {a} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, heq4⟩ ↦ hx.resolve_right (fun hx ↦ h4 (hx ▸ heq4)),
            fun hx ↦ ⟨Or.inl hx, hx ▸ rfl⟩⟩
        have hfib_b : {x ∈ ({a, b} : Set G) | b ^ (4 : ℤ) = x ^ (4 : ℤ)} = {b} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, heq4⟩ ↦ hx.resolve_left (fun hx ↦ h4 (hx ▸ heq4.symm)),
            fun hx ↦ ⟨Or.inr hx, hx ▸ rfl⟩⟩
        have hrange1 : (Set.range fun g : ({a, b} : Set G) ↦
            {x ∈ ({a, b} : Set G) | g.1 ^ (4 : ℤ) = x ^ (4 : ℤ)}.ncard) = {1} := by
          ext k; simp only [Set.mem_range, Set.mem_singleton_iff, Subtype.exists]
          constructor
          · rintro ⟨g, hg, rfl⟩
            rcases Set.mem_insert_iff.mp hg with hga | hgb
            · rw [hga, hfib_a, Set.ncard_singleton]
            · rw [Set.mem_singleton_iff.mp hgb, hfib_b, Set.ncard_singleton]
          · rintro rfl; exact ⟨a, by simp, by rw [hfib_a, Set.ncard_singleton]⟩
        rw [hrange1, csSup_singleton]
      have hne_pair : a ^ i * b ^ j ≠ b ^ i * a ^ j := fun heq_ab ↦ h4 (heq_iff.mp heq_ab)
      rw [Set.ncard_pair hne_pair, hC1]; norm_num
  · have h37 : Nat.card G = 37 := by rw [h.card_group, hcard]; decide
    have hcop4 : Nat.Coprime (j - i).natAbs (Nat.card G) := by rw [heq, h37]; decide
    have hcop_cyc : Nat.Coprime (i ^ 2 - i * j + j ^ 2).natAbs (Nat.card G) := by
      rw [h37]
      have : -3 ≤ i ∧ i ≤ -1 ∧ 1 ≤ j ∧ j ≤ 3 ∧ j - i ≤ 5 := mem_threeZeroPairs_iff.mp hp
      rcases (by omega : (i = -3 ∧ j = 1) ∨ (i = -2 ∧ j = 2) ∨ (i = -1 ∧ j = 3)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hC1 : maxFiberCard T 4 = 1 := by
      obtain ⟨g₀, hg₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : T.ncard ≠ 0)
      have hcop4' : Nat.Coprime (4 : ℤ).natAbs (Nat.card G) := by rw [h37]; decide
      have hfib1 : ∀ g ∈ T, {x ∈ T | g ^ (4 : ℤ) = x ^ (4 : ℤ)}.ncard = 1 := fun g hg ↦ by
        have hsub : {x ∈ T | g ^ (4 : ℤ) = x ^ (4 : ℤ)} = {g} := by
          ext x; simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, heq4⟩ ↦ (eq_of_zpow_eq_of_coprime hcop4' heq4).symm,
            fun hx ↦ ⟨hx ▸ hg, hx ▸ rfl⟩⟩
        rw [hsub, Set.ncard_singleton]
      rw [maxFiberCard_def]
      have hrange1 : (Set.range fun g : T ↦ {x ∈ T | g.1 ^ (4 : ℤ) = x ^ (4 : ℤ)}.ncard) = {1} := by
        ext k; simp only [Set.mem_range, Set.mem_singleton_iff, Subtype.exists]
        exact ⟨fun ⟨g, hg, hk⟩ ↦ hk ▸ hfib1 g hg, fun hk ↦ ⟨g₀, hg₀, (hfib1 g₀ hg₀).trans hk.symm⟩⟩
      rw [hrange1, csSup_singleton]
    have hformula := h.ncard_pairPowerSet_eq_of_coprime hi hj (Or.inr hcop4) hcop_cyc
    rw [hC1, Nat.sub_self, zero_mul, Nat.zero_div, Nat.sub_zero]
    rcases (by omega : (i = -3 ∧ j = 1) ∨ (i = -2 ∧ j = 2) ∨ (i = -1 ∧ j = 3)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num [hcard] at hformula ⊢; exact hformula
    · have hpsi0 : psi T 4 2 2 = 0 := by
        rw [psi_def, Set.ncard_eq_zero (Set.toFinite _)]
        ext g
        simp only [Set.mem_ofPred_eq, mem_pairPowerSet, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro hg ⟨a, ha, b, hb, hab, hpow⟩
        have hsq : (g ^ (2 : ℤ)) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) := by
          rw [← zpow_mul, mul_zpow]
          change g ^ (4 : ℤ) = a ^ (2 : ℤ) * b ^ (2 : ℤ)
          exact hpow.symm
        have hcop2 : Nat.Coprime (2 : ℤ).natAbs (Nat.card G) := by rw [h37]; decide
        have hg2 : g ^ (2 : ℤ) = a * b := eq_of_zpow_eq_of_coprime hcop2 hsq
        have h1I : (1 : ℤ) ∈ puncturedIcc 0 3 := by rw [mem_puncturedIcc]; omega
        have h2I : (2 : ℤ) ∈ puncturedIcc 0 3 := by rw [mem_puncturedIcc]; omega
        exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet h2I h1I h1I)
          ⟨g, hg, rfl⟩ ⟨a, ha, b, hb, hab, by dsimp only; rw [zpow_one, zpow_one, hg2]⟩
      norm_num [hcard, hpsi0] at hformula ⊢; exact hformula
    · norm_num [hcard] at hformula ⊢; exact hformula

end ThreeZero

end IsBallTilingSet

/-- For `n ≥ 3`, a lattice tiling of `ℤⁿ` by the two-coordinate limited-magnitude error ball
`𝓑(n, 2, 3, 0)` exists if and only if `n = 3`. -/
theorem hasLatticeTiling_errorBall_three_zero_iff {n : ℕ} (hn : 3 ≤ n) :
    HasLatticeTiling (errorBall n 2 3 0) ↔ n = 3 := by
  constructor
  · intro htiling
    obtain ⟨G, _, _, T, hcard, hT⟩ :=
      (hasLatticeTiling_errorBall_two_iff_isBallTilingSet (by decide : 0 < 3 + 0)).mp htiling
    rw [← hcard] at hn ⊢; exact hT.ncard_eq_three_of_three_zero hn
  · rintro rfl; exact hasLatticeTiling_errorBall_three_three_zero

end Papers.arxiv_2505_08495

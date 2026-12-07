module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, "Computing the Elementary
   Symmetric Polynomials in Positive Characteristics", arXiv:2509.05009v3,
   https://arxiv.org/abs/2509.05009v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05009.OrderTwoEsymm

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous

/-!
# Order-2 Zero Space Upper Bounds and Formula Lower Bounds for `e_d^n`

Continuation of `Papers.arxiv_2509_05009.OrderTwoEsymm`, formalizing Claims 2.8, 2.9, and 2.10,
Lemma 1.7 (`lem:order_two_esp`), Conjecture 2.11 (literal refutation and repaired statement;
proved unconditionally in `Papers.arxiv_2509_05009.OrderTwoConjecture`), and **Theorem 1.1**
(`thm:alg_formulas`) of Ian Orzel, *"Computing the Elementary Symmetric Polynomials in Positive
Characteristics"* (`arXiv:2509.05009v3`).
-/

public section

namespace Papers.arxiv_2509_05009

open MvPolynomial Cslib.Circuits

/-! ### Claim 2.8 (`n - d + 1 ≢ 0 mod p`) -/

/-- **Claim 2.8** (`main.tex`, L507–561):
if `2 ≤ d ≤ n` and `((n - d + 1 : ℕ) : F) ≠ 0` (i.e., `char F = 0` or `char F ∤ (n - d + 1)`),
then `orderTwoDim (esymm (Fin n) F d) = d - 2`. -/
theorem orderTwoDim_esymm_eq_of_not_dvd {F : Type*} [Field F] {n d : ℕ}
    (hd : 2 ≤ d) (hdn : d ≤ n) (hnd : ((n - d + 1 : ℕ) : F) ≠ 0) :
    orderTwoDim (esymm (Fin n) F d) = (d - 2 : ℕ) := by
  refine le_antisymm ?_ (orderTwoDim_esymm_ge_sub_two hd hdn)
  -- Pass to `K = AlgebraicClosure F` where `orderTwoDim = affineDim (orderTwoZeroSet _)`.
  let K := AlgebraicClosure F
  have hndK : ((n - d + 1 : ℕ) : K) ≠ 0 := by
    have : ((n - d + 1 : ℕ) : K) = algebraMap F K ((n - d + 1 : ℕ) : F) := by simp
    rw [this]
    exact fun h ↦ hnd ((algebraMap F K).injective (by simpa using h))
  rw [← orderTwoDim_map_eq (K := K), map_esymm, ← affineDim_orderTwoZeroSet_eq_orderTwoDim]
  classical
  -- Cover `V₂(e_d^n)` by finitely many coordinate-partition subspaces of dimension `≤ d - 2`.
  let ι := Σ I : Finset (Fin n), Option (Finset (Finset (Fin n)))
  let W : ι → Set (Fin n → K) := fun ⟨I, opt⟩ ↦
    match opt with
    | none => if Iᶜ.card ≤ d - 2 then {a | ∀ i ∈ I, a i = 0} else ∅
    | some π =>
      if π.card = d - 2 ∧ ∅ ∉ π ∧ π.biUnion id = Iᶜ ∧
          (π : Set (Finset (Fin n))).PairwiseDisjoint id then
        {a | (∀ i ∈ I, a i = 0) ∧ ∀ S ∈ π, ∀ i ∈ S, ∀ j ∈ S, a i = a j}
      else ∅
  have hcover : orderTwoZeroSet (esymm (Fin n) K d) ⊆ ⋃ x : ι, W x := by
    intro a ha
    rw [mem_orderTwoZeroSet_iff] at ha
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    -- `0 = ∑ i, ∂_i e_{d'+1}^n(a) = (n - d') * e_{d'}^n(a)`, so `e_{d'}^n(a) = 0`.
    have hsum_pd : eval a (∑ i : Fin n, pderiv i (esymm (Fin n) K (d' + 1))) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ ha.2 i
    rw [sum_pderiv_esymm, Fintype.card_fin, MvPolynomial.smul_eq_C_mul, map_mul, eval_C] at hsum_pd
    have hnd_eq : ((n : K) - (d' : K)) = ((n - (d' + 1) + 1 : ℕ) : K) := by
      have : n - (d' + 1) + 1 = n - d' := by omega
      rw [this, Nat.cast_sub (by omega)]
    rw [hnd_eq] at hsum_pd
    have hed0 : eval a (esymm (Fin n) K d') = 0 := (mul_eq_zero.mp hsum_pd).resolve_left hndK
    have hpd_d' : ∀ i : Fin n, a i ≠ 0 → eval a (pderiv i (esymm (Fin n) K d')) = 0 := by
      intro i hai
      have hrec := congrArg (eval a) (pderiv_esymm_add_X_mul_pderiv (σ := Fin n) (R := K) i d')
      rw [map_add, map_mul, eval_X, ha.2 i, zero_add, hed0] at hrec
      exact (mul_eq_zero.mp hrec).resolve_left hai
    let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i = 0
    have haI : ∀ i ∈ I, a i = 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
    by_cases hIc : Iᶜ.card ≤ d' + 1 - 2
    · refine Set.mem_iUnion.mpr ⟨⟨I, none⟩, ?_⟩
      simp only [W, Nat.succ_eq_add_one, hIc, ↓reduceIte]
      exact haI
    · -- `Iᶜ.card ≥ d'`. Restrict `a` to `Iᶜ` and apply Lemma 2.3!
      have hIc_ge : d' ≤ Iᶜ.card := by omega
      let e : Fin Iᶜ.card ≃ {i : Fin n // i ∈ Iᶜ} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe Iᶜ)).symm
      let a' : Fin Iᶜ.card → K := fun u ↦ a (e u).1
      have ha'_nz : ∀ u : Fin Iᶜ.card, a' u ≠ 0 := by
        intro u
        have hni : (e u).1 ∉ I := Finset.mem_compl.mp (e u).2
        simpa [I] using hni
      -- Case `d' = 1`: impossible since `∂_u e_1^{|Iᶜ|}(a') = 1 ≠ 0`.
      rcases eq_or_lt_of_le (show 1 ≤ d' by omega) with rfl | hd'2
      · exfalso
        have hu0 : 0 < Iᶜ.card := by omega
        have hp := hpd_d' (e ⟨0, hu0⟩).1 (ha'_nz ⟨0, hu0⟩)
        rw [esymm_one, map_sum] at hp
        have h1 : eval a (∑ j : Fin n, pderiv (e ⟨0, hu0⟩).1 (X j : MvPolynomial (Fin n) K)) =
            1 := by
          simp [pderiv_X, Pi.single_apply]
        rw [h1] at hp
        exact one_ne_zero hp
      · -- Case `d' ≥ 2`: `a' ∈ V₂(e_{d'}^{|Iᶜ|}) ⊆ distinctCoordSet K |Iᶜ| (d' - 1)`.
        let fI : Fin Iᶜ.card → Fin n := fun v ↦ (e v).1
        have hfI_inj : Function.Injective fI := fun v₁ v₂ h ↦ e.injective (Subtype.ext h)
        let embI : Fin Iᶜ.card ↪ Fin n := ⟨fI, hfI_inj⟩
        have ha'_V2 : a' ∈ orderTwoZeroSet (esymm (Fin Iᶜ.card) K d') := by
          rw [mem_orderTwoZeroSet_iff]
          refine ⟨?_, fun u ↦ ?_⟩
          · -- `e_{d'}^{|Iᶜ|}(a') = e_{d'}^n(a) = 0`.
            have h1 : eval a' (esymm (Fin Iᶜ.card) K d') = eval a (esymm (Fin n) K d') := by
              simp only [esymm, map_sum, map_prod, eval_X]
              symm
              rw [← Finset.sum_subset (s₁ := Iᶜ.powersetCard d')
                (Finset.powersetCard_mono (Finset.subset_univ Iᶜ))]
              · refine Finset.sum_bij (fun t _ ↦ t.preimage fI hfI_inj.injOn) ?_ ?_ ?_ ?_
                · intro t ht
                  rw [Finset.mem_powersetCard] at ht ⊢
                  refine ⟨Finset.subset_univ _, ?_⟩
                  rw [← ht.2]
                  refine Finset.card_bij (fun u _ ↦ fI u)
                    (fun _ hu ↦ Finset.mem_preimage.mp hu)
                    (fun _ _ _ _ h ↦ hfI_inj h) ?_
                  intro j hjt
                  refine ⟨e.symm ⟨j, ht.1 hjt⟩, ?_, ?_⟩
                  · rw [Finset.mem_preimage]; dsimp only [fI]
                    rw [Equiv.apply_symm_apply]; exact hjt
                  · dsimp only [fI]; rw [Equiv.apply_symm_apply]
                · intro t₁ ht₁ t₂ ht₂ heq
                  ext j
                  constructor <;> intro hj
                  · have hjS := (Finset.mem_powersetCard.mp ht₁).1 hj
                    have hu : e.symm ⟨j, hjS⟩ ∈ t₁.preimage fI hfI_inj.injOn := by
                      rw [Finset.mem_preimage]; dsimp only [fI]
                      rw [Equiv.apply_symm_apply]; exact hj
                    rw [heq, Finset.mem_preimage] at hu
                    dsimp only [fI] at hu; rw [Equiv.apply_symm_apply] at hu; exact hu
                  · have hjS := (Finset.mem_powersetCard.mp ht₂).1 hj
                    have hu : e.symm ⟨j, hjS⟩ ∈ t₂.preimage fI hfI_inj.injOn := by
                      rw [Finset.mem_preimage]; dsimp only [fI]
                      rw [Equiv.apply_symm_apply]; exact hj
                    rw [← heq, Finset.mem_preimage] at hu
                    dsimp only [fI] at hu; rw [Equiv.apply_symm_apply] at hu; exact hu
                · intro s hs
                  rw [Finset.mem_powersetCard] at hs
                  refine ⟨s.map embI, ?_, ?_⟩
                  · rw [Finset.mem_powersetCard]
                    exact ⟨fun j hj ↦ by
                        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj; exact (e u).2,
                      by rw [Finset.card_map, hs.2]⟩
                  · ext u
                    rw [Finset.mem_preimage, Finset.mem_map]
                    exact ⟨fun ⟨w, hw, heq⟩ ↦ (hfI_inj heq) ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩
                · intro t ht
                  have hsub := (Finset.mem_powersetCard.mp ht).1
                  symm
                  refine Finset.prod_bij (fun u _ ↦ fI u)
                    (fun _ hu ↦ Finset.mem_preimage.mp hu)
                    (fun _ _ _ _ h ↦ hfI_inj h) ?_ (fun _ _ ↦ rfl)
                  intro j hjt
                  refine ⟨e.symm ⟨j, hsub hjt⟩, ?_, ?_⟩
                  · rw [Finset.mem_preimage]; dsimp only [fI]
                    rw [Equiv.apply_symm_apply]; exact hjt
                  · dsimp only [fI]; rw [Equiv.apply_symm_apply]
              · intro t ht htS
                rw [Finset.mem_powersetCard] at ht htS
                have hnot : ¬ t ⊆ Iᶜ := fun hsub ↦ htS ⟨hsub, ht.2⟩
                obtain ⟨j, hjt, hjS⟩ := Finset.not_subset.mp hnot
                exact Finset.prod_eq_zero hjt (haI j (by simpa using hjS))
            rw [h1, hed0]
          · obtain ⟨d'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d' ≠ 0)
            have hpd_eq : eval a' (pderiv u (esymm (Fin Iᶜ.card) K (d'' + 1))) =
                eval a (pderiv (e u).1 (esymm (Fin n) K (d'' + 1))) := by
              rw [pderiv_esymm_eq_sum_erase, pderiv_esymm_eq_sum_erase, map_sum, map_sum]
              symm
              rw [← Finset.sum_subset (s₁ := (Iᶜ.erase (e u).1).powersetCard d'')
                (Finset.powersetCard_mono (Finset.erase_subset_erase _ (Finset.subset_univ Iᶜ)))]
              · refine Finset.sum_bij (fun t _ ↦ t.preimage fI hfI_inj.injOn) ?_ ?_ ?_ ?_
                · intro t ht
                  rw [Finset.mem_powersetCard] at ht ⊢
                  refine ⟨fun v hv ↦ Finset.mem_erase.mpr ⟨fun hvu ↦ ?_, Finset.mem_univ v⟩, ?_⟩
                  · have hv' : fI v ∈ t := Finset.mem_preimage.mp hv
                    exact (Finset.notMem_erase (e u).1 Iᶜ) (ht.1 (hvu ▸ hv'))
                  rw [← ht.2]
                  refine Finset.card_bij (fun v _ ↦ fI v)
                    (fun _ hv ↦ Finset.mem_preimage.mp hv)
                    (fun _ _ _ _ h ↦ hfI_inj h) ?_
                  intro j hjt
                  refine ⟨e.symm ⟨j, Finset.mem_of_mem_erase (ht.1 hjt)⟩, ?_, ?_⟩
                  · rw [Finset.mem_preimage]; dsimp only [fI]
                    rw [Equiv.apply_symm_apply]; exact hjt
                  · dsimp only [fI]; rw [Equiv.apply_symm_apply]
                · intro t₁ ht₁ t₂ ht₂ heq
                  ext j
                  constructor <;> intro hj
                  · have hjS := Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp ht₁).1 hj)
                    have hv : e.symm ⟨j, hjS⟩ ∈ t₁.preimage fI hfI_inj.injOn := by
                      rw [Finset.mem_preimage]; dsimp only [fI]
                      rw [Equiv.apply_symm_apply]; exact hj
                    rw [heq, Finset.mem_preimage] at hv
                    dsimp only [fI] at hv; rw [Equiv.apply_symm_apply] at hv; exact hv
                  · have hjS := Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp ht₂).1 hj)
                    have hv : e.symm ⟨j, hjS⟩ ∈ t₂.preimage fI hfI_inj.injOn := by
                      rw [Finset.mem_preimage]; dsimp only [fI]
                      rw [Equiv.apply_symm_apply]; exact hj
                    rw [← heq, Finset.mem_preimage] at hv
                    dsimp only [fI] at hv; rw [Equiv.apply_symm_apply] at hv; exact hv
                · intro s hs
                  rw [Finset.mem_powersetCard] at hs
                  refine ⟨s.map embI, ?_, ?_⟩
                  · rw [Finset.mem_powersetCard]
                    refine ⟨fun j hj ↦ ?_, by rw [Finset.card_map, hs.2]⟩
                    obtain ⟨v, hvs, rfl⟩ := Finset.mem_map.mp hj
                    have hvu : v ≠ u := (Finset.mem_erase.mp (hs.1 hvs)).1
                    exact Finset.mem_erase.mpr ⟨fun h ↦ hvu (hfI_inj h), (e v).2⟩
                  · ext v
                    rw [Finset.mem_preimage, Finset.mem_map]
                    exact ⟨fun ⟨w, hw, heq⟩ ↦ (hfI_inj heq) ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
                · intro t ht
                  have hsub := (Finset.mem_powersetCard.mp ht).1
                  simp only [map_prod, eval_X]
                  symm
                  refine Finset.prod_bij (fun v _ ↦ fI v)
                    (fun _ hv ↦ Finset.mem_preimage.mp hv)
                    (fun _ _ _ _ h ↦ hfI_inj h) ?_ (fun _ _ ↦ rfl)
                  intro j hjt
                  refine ⟨e.symm ⟨j, Finset.mem_of_mem_erase (hsub hjt)⟩, ?_, ?_⟩
                  · rw [Finset.mem_preimage]; dsimp only [fI]
                    rw [Equiv.apply_symm_apply]; exact hjt
                  · dsimp only [fI]; rw [Equiv.apply_symm_apply]
              · intro t ht htS
                rw [Finset.mem_powersetCard] at ht htS
                have hnot : ¬ t ⊆ Iᶜ.erase (e u).1 := fun hsub ↦ htS ⟨hsub, ht.2⟩
                obtain ⟨j, hjt, hjS⟩ := Finset.not_subset.mp hnot
                have hju : j ≠ (e u).1 := (Finset.mem_erase.mp (ht.1 hjt)).1
                have hjI : j ∈ I := by
                  by_contra hni
                  exact hjS (Finset.mem_erase.mpr ⟨hju, Finset.mem_compl.mpr hni⟩)
                simp only [map_prod, eval_X]
                exact Finset.prod_eq_zero hjt (haI j hjI)
            rw [hpd_eq]
            exact hpd_d' (e u).1 (ha'_nz u)
        have ha'_dist := orderTwoZeroSet_esymm_subset_distinctCoordSet (by omega) hIc_ge ha'_V2
        rw [mem_distinctCoordSet_iff] at ha'_dist
        obtain ⟨π', ⟨hπ'_card, hπ'_ne, hπ'_cov, hπ'_disj⟩, ha'_mem⟩ := ha'_dist
        let emb : Fin Iᶜ.card ↪ Fin n :=
          ⟨fun u ↦ (e u).1, fun u₁ u₂ h ↦ e.injective (Subtype.ext h)⟩
        let π : Finset (Finset (Fin n)) := π'.image (Finset.map emb)
        refine Set.mem_iUnion.mpr ⟨⟨I, some π⟩, ?_⟩
        have hπ_card : π.card = d' + 1 - 2 := by
          rw [Finset.card_image_of_injective _ (Finset.map_injective emb), hπ'_card]
          omega
        have hπ_ne : ∅ ∉ π := by
          intro hemp
          obtain ⟨S', hS'π, hS'eq⟩ := Finset.mem_image.mp hemp
          have : S' = ∅ := by
            ext u
            simp only [Finset.notMem_empty, iff_false]
            intro hu
            have : emb u ∈ S'.map emb := Finset.mem_map_of_mem emb hu
            rw [hS'eq] at this
            exact Finset.notMem_empty _ this
          exact hπ'_ne (this ▸ hS'π)
        have hπ_cov : π.biUnion id = Iᶜ := by
          ext j
          simp only [π, Finset.mem_biUnion, Finset.mem_image, id_eq]
          constructor
          · rintro ⟨_, ⟨S', _, rfl⟩, hj⟩
            obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj
            exact (e u).2
          · intro hj
            have hu : e.symm ⟨j, hj⟩ ∈ π'.biUnion id := by rw [hπ'_cov]; exact Finset.mem_univ _
            obtain ⟨S', hS', huS'⟩ := Finset.mem_biUnion.mp hu
            exact ⟨S'.map emb, ⟨S', hS', rfl⟩,
              Finset.mem_map.mpr ⟨e.symm ⟨j, hj⟩, huS', by
                change (e (e.symm ⟨j, hj⟩)).1 = j
                rw [Equiv.apply_symm_apply]⟩⟩
        have hπ_disj : (π : Set (Finset (Fin n))).PairwiseDisjoint id := by
          intro U hU V hV hUV
          obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hU
          obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hV
          have hne : S₁ ≠ S₂ := fun h ↦ hUV (h ▸ rfl)
          change Disjoint (S₁.map emb) (S₂.map emb)
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hj₁
          obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_map.mp hj₂
          have hu : u₁ = u₂ := emb.injective heq.symm
          exact Finset.disjoint_left.mp (hπ'_disj hS₁ hS₂ hne) hu₁ (hu ▸ hu₂)
        have hcond : π.card = d' + 1 - 2 ∧ ∅ ∉ π ∧ π.biUnion id = Iᶜ ∧
            (π : Set (Finset (Fin n))).PairwiseDisjoint id :=
          ⟨hπ_card, hπ_ne, hπ_cov, hπ_disj⟩
        dsimp only [W]
        split_ifs with hc
        · refine ⟨haI, fun S hS i hi j hj ↦ ?_⟩
          obtain ⟨S', hS', rfl⟩ := Finset.mem_image.mp hS
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
          exact ha'_mem S' hS' u hu v hv
        · exact (hc hcond).elim
  refine (affineDim_mono hcover).trans ((affineDim_iUnion_le W).trans (iSup_le fun x ↦ ?_))
  rcases x with ⟨I, opt⟩
  cases opt with
  | none =>
    dsimp [W]
    split_ifs with hIc
    · calc affineDim {a : Fin n → K | ∀ i ∈ I, a i = 0}
          ≤ (n - I.card : ℕ) := affineDim_coordSubspace_le I
        _ ≤ (d - 2 : ℕ) := by
            have h1 : Iᶜ.card = n - I.card := by
              rw [Finset.card_compl, Fintype.card_fin]
            exact_mod_cast (h1 ▸ hIc)
    · rw [affineDim_empty]
      exact bot_le
  | some π =>
    dsimp [W]
    split_ifs with hcond
    · exact affineDim_coordPartitionSubspace_le I π hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
    · rw [affineDim_empty]
      exact bot_le

/-- Characteristic-0 dimension corollary of Claim 2.8 (`clm:char_zero_esp_sing`). -/
theorem orderTwoDim_esymm_charZero {F : Type*} [Field F] [CharZero F] {n d : ℕ}
    (hd : 2 ≤ d) (hdn : d ≤ n) :
    orderTwoDim (esymm (Fin n) F d) = (d - 2 : ℕ) :=
  orderTwoDim_esymm_eq_of_not_dvd hd hdn (by rw [Nat.cast_ne_zero]; omega)

/-! ### Claim 2.9 and Claim 2.10 (`n < 2d - 1`) -/

/-- **Claim 2.10** (`main.tex`, L595–603):
if `L₁, …, L_k ≥ 1` sum to at most `2k` and `N` is the number of indices with `L_i = 1`, then
`L_i ≤ N + 2` for every `i`. -/
theorem partition_singletons_ge {k : ℕ} (L : Fin k → ℕ)
    (hpos : ∀ i, 1 ≤ L i) (hsum : ∑ i : Fin k, L i ≤ 2 * k) :
    let N := (Finset.univ.filter fun i : Fin k ↦ L i = 1).card
    ∀ i : Fin k, L i ≤ N + 2 := by
  intro N i
  by_cases hi1 : L i = 1
  · omega
  · have hi2 : 2 ≤ L i := by have := hpos i; omega
    let ones := Finset.univ.filter fun j : Fin k ↦ L j = 1
    let rest := (Finset.univ.erase i).filter fun j : Fin k ↦ L j ≠ 1
    have hi_nmem : i ∉ ones := by simp [ones, hi1]
    have hdisj1 : Disjoint ones rest := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      exact (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
    have hdisj2 : Disjoint (insert i ones) rest := by
      rw [Finset.disjoint_insert_left]
      exact ⟨by simp [rest], hdisj1⟩
    have hunion : insert i ones ∪ rest = Finset.univ := by
      ext j
      simp only [ones, rest, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_erase, Finset.mem_univ, true_and, and_true, iff_true]
      by_cases hji : j = i
      · exact Or.inl (Or.inl hji)
      · by_cases hj1 : L j = 1
        · exact Or.inl (Or.inr hj1)
        · exact Or.inr ⟨hji, hj1⟩
    have hcards : 1 + N + rest.card = k := by
      have hc := Finset.card_union_of_disjoint hdisj2
      rw [hunion, Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hi_nmem] at hc
      change 1 + ones.card + rest.card = k
      omega
    have hlb : L i + N + 2 * rest.card ≤ ∑ j : Fin k, L j := by
      rw [← hunion, Finset.sum_union hdisj2, Finset.sum_insert hi_nmem]
      have h1 : ∑ j ∈ ones, L j = N := by
        calc ∑ j ∈ ones, L j = ∑ _j ∈ ones, 1 :=
              Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
          _ = N := by simp [ones, N]
      have h2 : 2 * rest.card ≤ ∑ j ∈ rest, L j := by
        calc 2 * rest.card = ∑ _j ∈ rest, 2 := by simp [mul_comm]
          _ ≤ ∑ j ∈ rest, L j := Finset.sum_le_sum fun j hj ↦ by
              have hjp := hpos j
              have hjne := (Finset.mem_filter.mp hj).2
              omega
      omega
    omega

/-- Greedy subset-sum lemma used in Claim 2.9: if `L₁,…,L_{d-1} ≥ 1` satisfy
`d ≤ ∑ L_i ≤ 2(d - 1)`, then there exists a subset `T ⊆ Fin (d - 1)` whose sum is `d - 1` or `d`. -/
private theorem exists_subset_sum_eq_sub_one_or_eq {d : ℕ} (hd : 2 ≤ d)
    (L : Fin (d - 1) → ℕ) (hpos : ∀ i, 1 ≤ L i)
    (hge : d ≤ ∑ i : Fin (d - 1), L i) (hle : ∑ i : Fin (d - 1), L i ≤ 2 * (d - 1)) :
    ∃ T : Finset (Fin (d - 1)), ∑ i ∈ T, L i = d - 1 ∨ ∑ i ∈ T, L i = d := by
  classical
  let A : Finset (Fin (d - 1)) := Finset.univ.filter fun i ↦ L i = 1
  let B : Finset (Fin (d - 1)) := Finset.univ.filter fun i ↦ L i ≠ 1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro i hiA hiB
    exact (Finset.mem_filter.mp hiB).2 (Finset.mem_filter.mp hiA).2
  have hunion : A ∪ B = Finset.univ := by
    ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hsumA : ∑ i ∈ A, L i = A.card := by
    calc ∑ i ∈ A, L i = ∑ _i ∈ A, 1 := Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = A.card := by simp
  have htotal : A.card + ∑ i ∈ B, L i = ∑ i : Fin (d - 1), L i := by
    rw [← hunion, Finset.sum_union hdisj, hsumA]
  -- Take a maximal subset `T₀ ⊆ B` with `∑ i ∈ T₀, L i ≤ d`.
  let cands : Finset (Finset (Fin (d - 1))) := B.powerset.filter fun T ↦ ∑ i ∈ T, L i ≤ d
  have hcands_ne : cands.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset B, by simp⟩⟩
  obtain ⟨T₀, hT₀_mem, hT₀_max⟩ := Finset.exists_max_image cands (fun T ↦ ∑ i ∈ T, L i) hcands_ne
  have hT₀_sub : T₀ ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₀_mem).1
  have hT₀_le : ∑ i ∈ T₀, L i ≤ d := (Finset.mem_filter.mp hT₀_mem).2
  by_cases hT₀_eq : T₀ = B
  · -- All of `B` fits inside `d`, so add `d - ∑_{B} L` elements of `A`.
    have hneed : d - ∑ i ∈ T₀, L i ≤ A.card := by rw [hT₀_eq]; omega
    obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hneed
    have hdisj' : Disjoint T₀ A' := (hdisj.symm.mono_left hT₀_sub).mono_right hA'sub
    refine ⟨T₀ ∪ A', Or.inr ?_⟩
    rw [Finset.sum_union hdisj']
    have hsumA' : ∑ i ∈ A', L i = A'.card := by
      calc ∑ i ∈ A', L i = ∑ _i ∈ A', 1 :=
            Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp (hA'sub hi)).2
        _ = A'.card := by simp
    rw [hsumA', hA'card]
    omega
  · -- Some `b ∈ B \ T₀` cannot be added, so `d < ∑_{T₀} L + L b`.
    have hex : ∃ b ∈ B, b ∉ T₀ := by
      by_contra hall; push Not at hall
      exact hT₀_eq (Finset.Subset.antisymm hT₀_sub hall)
    obtain ⟨b, hbB, hbT₀⟩ := hex
    have hgt : d < ∑ i ∈ T₀, L i + L b := by
      by_contra hle'
      push Not at hle'
      have hmem' : insert b T₀ ∈ cands := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset_iff.mpr ⟨hbB, hT₀_sub⟩, ?_⟩
        rw [Finset.sum_insert hbT₀]; omega
      have hmax := hT₀_max (insert b T₀) hmem'
      rw [Finset.sum_insert hbT₀] at hmax
      have hb_pos := hpos b
      omega
    by_cases heqd : ∑ i ∈ T₀, L i = d
    · exact ⟨T₀, Or.inr heqd⟩
    · have hsing := partition_singletons_ge L hpos hle b
      change L b ≤ A.card + 2 at hsing
      have hneed : (d - 1) - ∑ i ∈ T₀, L i ≤ A.card := by omega
      obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hneed
      have hdisj' : Disjoint T₀ A' := (hdisj.symm.mono_left hT₀_sub).mono_right hA'sub
      refine ⟨T₀ ∪ A', Or.inl ?_⟩
      rw [Finset.sum_union hdisj']
      have hsumA' : ∑ i ∈ A', L i = A'.card := by
        calc ∑ i ∈ A', L i = ∑ _i ∈ A', 1 :=
              Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp (hA'sub hi)).2
          _ = A'.card := by simp
      rw [hsumA', hA'card]
      omega

/-- Non-vanishing generator lemma for Claim 2.9: for a `(d - 1)`-block partition `π` of `Fin n`
with `2 ≤ d ≤ n < 2 * d - 1`, there exists `g ∈ orderTwoIdeal (esymm (Fin n) K d)` whose image
under the block-collapsing rename `blockIdx : Fin n → Fin (d - 1)` is nonzero. -/
private theorem exists_orderTwoIdeal_rename_ne_zero {K : Type*} [Field K] {n d : ℕ}
    (hd : 2 ≤ d) (hdn : d ≤ n) (hlt : n < 2 * d - 1)
    (π : Finset (Finset (Fin n))) (hπ : IsPartitionOf (d - 1) π)
    (eBlock : Fin (d - 1) ≃ {S : Finset (Fin n) // S ∈ π})
    (blockIdx : Fin n → Fin (d - 1))
    (hmem_blockIdx : ∀ i : Fin n, i ∈ (eBlock (blockIdx i)).1)
    (hblockIdx_eq : ∀ (r : Fin (d - 1)) (i : Fin n), i ∈ (eBlock r).1 → blockIdx i = r) :
    ∃ g ∈ orderTwoIdeal (esymm (Fin n) K d), MvPolynomial.rename blockIdx g ≠ 0 := by
  classical
  obtain ⟨_, hne, hcov, hdisj⟩ := hπ
  let L : Fin (d - 1) → ℕ := fun r ↦ (eBlock r).1.card
  have hL_pos : ∀ r, 1 ≤ L r := fun r ↦
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h ↦ hne (h ▸ (eBlock r).2))
  have hL_sum : ∑ r : Fin (d - 1), L r = n := by
    have hbi := Finset.card_biUnion hdisj
    rw [hcov, Finset.card_univ, Fintype.card_fin] at hbi
    rw [hbi]
    refine Finset.sum_bij (fun r _ ↦ (eBlock r).1) (fun r _ ↦ (eBlock r).2)
      (fun r₁ _ r₂ _ h ↦ eBlock.injective (Subtype.ext h))
      (fun S hS ↦ ⟨eBlock.symm ⟨S, hS⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
  obtain ⟨T, hT⟩ := exists_subset_sum_eq_sub_one_or_eq hd L hL_pos (hL_sum ▸ hdn) (by omega)
  let mT : Fin (d - 1) →₀ ℕ := ∑ r ∈ T, Finsupp.single r (L r)
  have hmT_apply : ∀ r : Fin (d - 1), mT r = if r ∈ T then L r else 0 := by
    intro r
    simp [mT, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have huniq_subset : ∀ (s : Finset (Fin n)),
      (∑ i ∈ s, Finsupp.single (blockIdx i) 1) = mT ↔ s = T.biUnion (fun r ↦ (eBlock r).1) := by
    intro s
    have hsum_apply : ∀ r : Fin (d - 1),
        (∑ i ∈ s, Finsupp.single (blockIdx i) 1) r = (s ∩ (eBlock r).1).card := by
      intro r
      rw [Finsupp.finsetSum_apply]
      simp_rw [Finsupp.single_apply]
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨his, hr⟩ ↦ ⟨his, hr ▸ hmem_blockIdx i⟩,
        fun ⟨his, hir⟩ ↦ ⟨his, hblockIdx_eq r i hir⟩⟩
    constructor
    · intro heq
      ext i
      rw [Finset.mem_biUnion]
      have hr := congrArg (fun f : Fin (d - 1) →₀ ℕ ↦ f (blockIdx i)) heq
      rw [hsum_apply, hmT_apply] at hr
      constructor
      · intro his
        by_cases hTmem : blockIdx i ∈ T
        · exact ⟨blockIdx i, hTmem, hmem_blockIdx i⟩
        · simp only [hTmem, ↓reduceIte] at hr
          have hpos' : 0 < (s ∩ (eBlock (blockIdx i)).1).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨his, hmem_blockIdx i⟩⟩
          omega
      · rintro ⟨r, hrT, hir⟩
        have hbr : blockIdx i = r := hblockIdx_eq r i hir
        simp only [hbr, hrT, ↓reduceIte] at hr
        have hfull : s ∩ (eBlock r).1 = (eBlock r).1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hr])
        exact (Finset.mem_inter.mp (hfull ▸ hir)).1
    · rintro rfl
      ext r
      rw [hsum_apply, hmT_apply]
      by_cases hrT : r ∈ T
      · simp only [hrT, ↓reduceIte]
        have hinter : T.biUnion (fun r' ↦ (eBlock r').1) ∩ (eBlock r).1 = (eBlock r).1 := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_biUnion, and_iff_right_iff_imp]
          intro hir
          exact ⟨r, hrT, hir⟩
        rw [hinter]
      · simp only [hrT, ↓reduceIte]
        have hinter : T.biUnion (fun r' ↦ (eBlock r').1) ∩ (eBlock r).1 = ∅ := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨r', hr'T, hir'⟩ hir
          have hrr' : r' = r := by
            rw [← hblockIdx_eq r' i hir', hblockIdx_eq r i hir]
          exact hrT (hrr' ▸ hr'T)
        rw [hinter, Finset.card_empty]
  have hT_card : (T.biUnion fun r ↦ (eBlock r).1).card = ∑ r ∈ T, L r := by
    rw [Finset.card_biUnion]
    intro r₁ _ r₂ _ hne'
    exact hdisj (eBlock r₁).2 (eBlock r₂).2 fun h ↦ hne' (eBlock.injective (Subtype.ext h))
  rcases hT with hTd1 | hTd
  · -- Sum is `d - 1 < n`, so pick `r₀ ∉ T` and `i₀ ∈ S_{r₀}`, and use `∂_{i₀} e_d^n`.
    have hex_r0 : ∃ r₀ : Fin (d - 1), r₀ ∉ T := by
      by_contra hall; push Not at hall
      have hTU : T = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [hTU, hL_sum] at hTd1
      omega
    obtain ⟨r₀, hr₀T⟩ := hex_r0
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hL_pos r₀)
    refine ⟨pderiv i₀ (esymm (Fin n) K d), pderiv_mem_orderTwoIdeal _ i₀, ?_⟩
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin (d' + 1 - 1)) K ↦ p.coeff mT) h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    have hprod_X : ∀ s : Finset (Fin n),
        (∏ i ∈ s, (X (blockIdx i) : MvPolynomial (Fin (d' + 1 - 1)) K)) =
          monomial (∑ i ∈ s, Finsupp.single (blockIdx i) 1) (1 : K) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
    have hrename_pderiv : MvPolynomial.rename blockIdx (pderiv i₀ (esymm (Fin n) K (d' + 1))) =
        ∑ t ∈ (Finset.univ.erase i₀).powersetCard d',
          monomial (∑ i ∈ t, Finsupp.single (blockIdx i) 1) (1 : K) := by
      rw [pderiv_esymm_eq_sum_erase, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_prod]
      simp_rw [rename_X]
      exact hprod_X t
    rw [hrename_pderiv, coeff_sum] at hcoeff
    let t₀ : Finset (Fin n) := T.biUnion fun r ↦ (eBlock r).1
    have ht₀_mem : t₀ ∈ (Finset.univ.erase i₀).powersetCard d' := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun i hi ↦ Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ i⟩, ?_⟩
      · rw [heq] at hi
        obtain ⟨r, hrT, hir⟩ := Finset.mem_biUnion.mp hi
        have : r = r₀ := by rw [← hblockIdx_eq r i₀ hir, hblockIdx_eq r₀ i₀ hi₀]
        exact hr₀T (this ▸ hrT)
      · rw [hT_card, hTd1]; omega
    rw [Finset.sum_eq_single t₀] at hcoeff
    · have hm : (∑ i ∈ t₀, Finsupp.single (blockIdx i) 1) = mT := (huniq_subset t₀).mpr rfl
      simp only [coeff_monomial, hm, ↓reduceIte] at hcoeff
      exact one_ne_zero hcoeff
    · intro t _ htne
      have hne' : (∑ i ∈ t, Finsupp.single (blockIdx i) 1) ≠ mT :=
        fun h ↦ htne ((huniq_subset t).mp h)
      simp only [coeff_monomial, hne', ↓reduceIte]
    · intro hnot; exact (hnot ht₀_mem).elim
  · -- Sum is `d`, so use `g = e_d^n` itself.
    refine ⟨esymm (Fin n) K d, self_mem_orderTwoIdeal _, ?_⟩
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin (d - 1)) K ↦ p.coeff mT) h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    have hmapDom : ∀ s : Finset (Fin n),
        Finsupp.mapDomain blockIdx (∑ i ∈ s, Finsupp.single i 1) =
          ∑ i ∈ s, Finsupp.single (blockIdx i) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.mapDomain_add,
          Finsupp.mapDomain_single, ih]
    have hrename_esymm : MvPolynomial.rename blockIdx (esymm (Fin n) K d) =
        ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          monomial (∑ i ∈ t, Finsupp.single (blockIdx i) 1) (1 : K) := by
      rw [esymm_eq_sum_monomial, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [rename_monomial, hmapDom t]
    rw [hrename_esymm, coeff_sum] at hcoeff
    let t₀ : Finset (Fin n) := T.biUnion fun r ↦ (eBlock r).1
    have ht₀_mem : t₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard d := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [hT_card, hTd]⟩
    rw [Finset.sum_eq_single t₀] at hcoeff
    · have hm : (∑ i ∈ t₀, Finsupp.single (blockIdx i) 1) = mT := (huniq_subset t₀).mpr rfl
      simp only [coeff_monomial, hm, ↓reduceIte] at hcoeff
      exact one_ne_zero hcoeff
    · intro t _ htne
      have hne' : (∑ i ∈ t, Finsupp.single (blockIdx i) 1) ≠ mT :=
        fun h ↦ htne ((huniq_subset t).mp h)
      simp only [coeff_monomial, hne', ↓reduceIte]
    · intro hnot; exact (hnot ht₀_mem).elim

/-- Any nonzero ideal `J` in `K[y₁,…,y_m]` drops the Krull dimension by at least `1`. -/
private theorem ringKrullDim_mvPolynomial_quotient_le_sub_one {K : Type*} [Field K] {m : ℕ}
    {J : Ideal (MvPolynomial (Fin m) K)} (hJ_gt : (⊥ : Ideal _) < J) :
    ringKrullDim (MvPolynomial (Fin m) K ⧸ J) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := by
  by_cases hne : Nonempty (PrimeSpectrum (MvPolynomial (Fin m) K ⧸ J))
  · have hdim : ringKrullDim (MvPolynomial (Fin m) K) = (m : WithBot ℕ∞) :=
      ringKrullDim_mvPolynomial_fin K m
    have hbot_prime : (⊥ : Ideal (MvPolynomial (Fin m) K)).IsPrime :=
      ⟨by simp, fun h ↦ by simpa [Ideal.mem_bot] using mul_eq_zero.mp h⟩
    have hneR : Nonempty (PrimeSpectrum (MvPolynomial (Fin m) K)) := ⟨⟨⊥, hbot_prime⟩⟩
    rw [ringKrullDim, Order.krullDim_eq_iSup_length] at hdim ⊢
    have hsupR :
        (⨆ s : LTSeries (PrimeSpectrum (MvPolynomial (Fin m) K)), (s.length : ℕ∞)) = m :=
      WithBot.coe_injective hdim
    rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
    refine iSup_le fun l ↦ ?_
    let f : PrimeSpectrum (MvPolynomial (Fin m) K ⧸ J) → PrimeSpectrum (MvPolynomial (Fin m) K) :=
      PrimeSpectrum.comap (Ideal.Quotient.mk J)
    have hf_strict : StrictMono f := fun p q hpq ↦ by
      refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun heq ↦ hpq.ne ?_
      ext y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal heq) x
    let botP : PrimeSpectrum (MvPolynomial (Fin m) K) := ⟨⊥, hbot_prime⟩
    have hbot_lt : botP < f (l 0) := by
      change (⊥ : Ideal (MvPolynomial (Fin m) K)) <
        Ideal.comap (Ideal.Quotient.mk J) (l 0).asIdeal
      refine lt_of_lt_of_le hJ_gt fun x hx ↦ ?_
      change Ideal.Quotient.mk J x ∈ (l 0).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact (l 0).asIdeal.zero_mem
    let l' : LTSeries (PrimeSpectrum (MvPolynomial (Fin m) K)) :=
      { length := l.length + 1
        toFun := Fin.cons botP fun i ↦ f (l i)
        step := fun i ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simpa using hbot_lt
          · simpa using hf_strict (l.step j) }
    have hle : (l'.length : ℕ∞) ≤ m := by
      rw [← hsupR]
      exact le_iSup (fun s : LTSeries _ ↦ (s.length : ℕ∞)) l'
    have hnat : l.length + 1 ≤ m := by exact_mod_cast hle
    exact_mod_cast (by omega : l.length ≤ m - 1)
  · have : IsEmpty (PrimeSpectrum (MvPolynomial (Fin m) K ⧸ J)) := not_nonempty_iff.mp hne
    rw [ringKrullDim, Order.krullDim_eq_bot]
    exact bot_le

/-- Per-partition dimension drop helper: given any `(d - 1)`-block partition `π` of `Fin n` and a
witness generator `g ∈ orderTwoIdeal (esymm (Fin n) K d)` whose block-collapsing rename is
nonzero, the slice `V₂(e_d^n) ∩ P_π` has affine dimension at most `d - 2`. -/
theorem affineDim_esymm_inter_partitionSubspace_le_of_exists {K : Type*} [Field K]
    {n d : ℕ} (hd : 2 ≤ d) (π : Finset (Finset (Fin n))) (hπ : IsPartitionOf (d - 1) π)
    (hgen : ∀ (eBlock : Fin (d - 1) ≃ {S : Finset (Fin n) // S ∈ π})
      (blockIdx : Fin n → Fin (d - 1)),
      (∀ i : Fin n, i ∈ (eBlock (blockIdx i)).1) →
      (∀ (r : Fin (d - 1)) (i : Fin n), i ∈ (eBlock r).1 → blockIdx i = r) →
      ∃ g ∈ orderTwoIdeal (esymm (Fin n) K d), MvPolynomial.rename blockIdx g ≠ 0) :
    affineDim (orderTwoZeroSet (esymm (Fin n) K d) ∩ partitionSubspace (F := K) π) ≤
      (d - 2 : ℕ) := by
  classical
  obtain ⟨hcard, hne, hcov, hdisj⟩ := hπ
  let eBlock : Fin (d - 1) ≃ {S : Finset (Fin n) // S ∈ π} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  have hL_pos : ∀ r : Fin (d - 1), 1 ≤ (eBlock r).1.card := fun r ↦
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h ↦ hne (h ▸ (eBlock r).2))
  have hmem_idx : ∀ i : Fin n, ∃ r : Fin (d - 1), i ∈ (eBlock r).1 := fun i ↦ by
    have hi : i ∈ π.biUnion id := by rw [hcov]; exact Finset.mem_univ i
    obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.mp hi
    exact ⟨eBlock.symm ⟨S, hS⟩, by simpa using hiS⟩
  let blockIdx : Fin n → Fin (d - 1) := fun i ↦ (hmem_idx i).choose
  have hmem_blockIdx : ∀ i : Fin n, i ∈ (eBlock (blockIdx i)).1 := fun i ↦ (hmem_idx i).choose_spec
  have hblockIdx_eq : ∀ (r : Fin (d - 1)) (i : Fin n), i ∈ (eBlock r).1 → blockIdx i = r := by
    intro r i hir
    by_contra hne_r
    have hneS : (eBlock (blockIdx i)).1 ≠ (eBlock r).1 := fun h ↦
      hne_r (eBlock.injective (Subtype.ext h))
    exact Finset.disjoint_left.mp (hdisj (eBlock (blockIdx i)).2 (eBlock r).2 hneS)
      (hmem_blockIdx i) hir
  let φ : MvPolynomial (Fin n) K →+* MvPolynomial (Fin (d - 1)) K :=
    (MvPolynomial.rename blockIdx).toRingHom
  have hsurj : Function.Surjective φ := by
    refine MvPolynomial.rename_surjective blockIdx fun r ↦ ?_
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (hL_pos r)
    exact ⟨i, hblockIdx_eq r i hi⟩
  let V := orderTwoZeroSet (esymm (Fin n) K d) ∩ partitionSubspace (F := K) π
  have hker_le : RingHom.ker φ ≤ MvPolynomial.vanishingIdeal K V := by
    intro p hp
    rw [RingHom.mem_ker] at hp
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro a ha
    let rep : Fin (d - 1) → K := fun r ↦ a (Finset.card_pos.mp (hL_pos r)).choose
    have ha_eq : a = rep ∘ blockIdx := by
      funext i
      exact ha.2 (eBlock (blockIdx i)).1 (eBlock (blockIdx i)).2 i (hmem_blockIdx i) _
        (Finset.card_pos.mp (hL_pos (blockIdx i))).choose_spec
    rw [ha_eq]
    have hcomp : aeval (rep ∘ blockIdx) p = aeval rep (φ p) := by
      change aeval (rep ∘ blockIdx) p = aeval rep (MvPolynomial.rename blockIdx p)
      rw [aeval_rename]
    rw [hcomp, hp, map_zero]
  obtain ⟨g, hgI, hφg_ne⟩ := hgen eBlock blockIdx hmem_blockIdx hblockIdx_eq
  -- `g ∈ vanishingIdeal K V` and `ker φ ≤ vanishingIdeal K V`, so `vanishingIdeal K V` maps to a
  -- nonzero ideal `J` in the domain `K[y₀,…,y_{d-2}]`, dropping dimension by at least `1`.
  have hgV : g ∈ MvPolynomial.vanishingIdeal K V :=
    MvPolynomial.vanishingIdeal_anti_mono Set.inter_subset_left
      (MvPolynomial.le_vanishingIdeal_zeroLocus (orderTwoIdeal (esymm (Fin n) K d)) hgI)
  let J : Ideal (MvPolynomial (Fin (d - 1)) K) :=
    (MvPolynomial.vanishingIdeal K V).map φ
  have hJ_gt : (⊥ : Ideal (MvPolynomial (Fin (d - 1)) K)) < J :=
    bot_lt_iff_ne_bot.mpr fun hbot ↦
      hφg_ne (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem φ hgV))
  have hdim_iso : affineDim V = ringKrullDim (MvPolynomial (Fin (d - 1)) K ⧸ J) := by
    let compHom : MvPolynomial (Fin n) K →+* MvPolynomial (Fin (d - 1)) K ⧸ J :=
      (Ideal.Quotient.mk J).comp φ
    have hcomp_surj : Function.Surjective compHom := Ideal.Quotient.mk_surjective.comp hsurj
    have hcomp_ker : RingHom.ker compHom = MvPolynomial.vanishingIdeal K V := by
      refine le_antisymm ?_ ?_
      · intro p hp
        have hmem : p ∈ J.comap φ := by
          simpa [compHom, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] using hp
        rw [Ideal.comap_map_of_surjective φ hsurj] at hmem
        exact (sup_le le_rfl hker_le) hmem
      · intro p hp
        rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem φ hp
    rw [affineDim_eq_ringKrullDim_quotient, ← hcomp_ker]
    exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hcomp_surj)
  rw [hdim_iso]
  have hle := ringKrullDim_mvPolynomial_quotient_le_sub_one hJ_gt
  have hsub : d - 1 - 1 = d - 2 := by omega
  simpa [hsub] using hle

/-- **Claim 2.9** (`main.tex`, L564–605):
over any field `F`, if `d ≤ n` and `n < 2 * d - 1`, then
`orderTwoDim (esymm (Fin n) F d) = d - 2`. -/
theorem orderTwoDim_esymm_eq_of_lt_two_mul {F : Type*} [Field F] {n d : ℕ}
    (hdn : d ≤ n) (hlt : n < 2 * d - 1) :
    orderTwoDim (esymm (Fin n) F d) = (d - 2 : ℕ) := by
  have hd : 2 ≤ d := by omega
  refine le_antisymm ?_ (orderTwoDim_esymm_ge_sub_two hd hdn)
  let K := AlgebraicClosure F
  rw [← orderTwoDim_map_eq (K := K), map_esymm, ← affineDim_orderTwoZeroSet_eq_orderTwoDim]
  classical
  let ι := {π : Finset (Finset (Fin n)) // IsPartitionOf (d - 1) π}
  have hcover : orderTwoZeroSet (esymm (Fin n) K d) =
      ⋃ π : ι, (orderTwoZeroSet (esymm (Fin n) K d) ∩ partitionSubspace (F := K) π.1) := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro ha
      have hdist := orderTwoZeroSet_esymm_subset_distinctCoordSet (by omega) hdn ha
      rw [mem_distinctCoordSet_iff] at hdist
      obtain ⟨π, hπ, haπ⟩ := hdist
      exact ⟨⟨π, hπ⟩, ha, haπ⟩
    · rintro ⟨_, ha, _⟩; exact ha
  rw [hcover]
  refine (affineDim_iUnion_le _).trans (iSup_le fun ⟨π, hπ⟩ ↦ ?_)
  exact affineDim_esymm_inter_partitionSubspace_le_of_exists hd π hπ
    fun eBlock blockIdx hmem hbeq ↦
      exists_orderTwoIdeal_rename_ne_zero hd hdn hlt π hπ eBlock blockIdx hmem hbeq

/-! ### Lemma 1.7 (`lem:order_two_esp`) and Conjecture 2.11 -/

/-- **Counterexample to the literal `≡ 0` typo in the second half of Lemma 1.7** (`main.tex:260`):
at `p = 2, d = 2, n = 5`, `2 ∣ (5 - 2 + 1) = 4`, yet `orderTwoDim (esymm (Fin 5) F 2) = 1 ≠ 0`. -/
theorem order_two_esp_second_half_counterexample {F : Type*} [Field F] [CharP F 2] :
    2 ∣ (5 - 2 + 1) ∧ orderTwoDim (esymm (Fin 5) F 2) = 1 := by
  refine ⟨by norm_num, le_antisymm ?_ example_esymm_five_two_char_two.2⟩
  simpa using orderTwoDim_esymm_le (F := F) (n := 5) (d := 2) (by omega) (by omega)

/-- **Lemma 1.7** (`lem:order_two_esp`, `main.tex`, L249–264, repaired):
for any field `F` and `2 ≤ d ≤ n`:
1. `d - 2 ≤ orderTwoDim (esymm (Fin n) F d) ≤ d - 1`.
2. If `char F = p` is prime, `p ^ (Nat.log p d + 1) ∣ (n - d + 1)`, and `2 * d - 1 ≤ n`, then
   `orderTwoDim (esymm (Fin n) F d) = d - 1`.
3. If `char F = 0`, `¬ char F ∣ (n - d + 1)`, or `n < 2 * d - 1`, then
   `orderTwoDim (esymm (Fin n) F d) = d - 2`. -/
theorem order_two_esp {F : Type*} [Field F] {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    (((d - 2 : ℕ) : WithBot ℕ∞) ≤ orderTwoDim (esymm (Fin n) F d) ∧
      orderTwoDim (esymm (Fin n) F d) ≤ (d - 1 : ℕ)) ∧
    ((∀ p : ℕ, [Fact p.Prime] → [CharP F p] →
        p ^ (Nat.log p d + 1) ∣ (n - d + 1) → 2 * d - 1 ≤ n →
        orderTwoDim (esymm (Fin n) F d) = (d - 1 : ℕ))) ∧
    (((ringChar F = 0 ∨ ¬ ringChar F ∣ (n - d + 1)) ∨ n < 2 * d - 1) →
      orderTwoDim (esymm (Fin n) F d) = (d - 2 : ℕ)) := by
  refine ⟨⟨orderTwoDim_esymm_ge_sub_two hd hdn, orderTwoDim_esymm_le (by omega) hdn⟩,
    fun p _ _ hdvd hn ↦
      le_antisymm (orderTwoDim_esymm_le (by omega) hdn)
        (orderTwoDim_esymm_ge_sub_one hd hn hdvd),
    fun h ↦ ?_⟩
  rcases h with (h0 | hndvd) | hlt
  · have : CharP F 0 := ⟨by simpa [h0] using ringChar.spec F⟩
    have : CharZero F := CharP.charP_to_charZero F
    exact orderTwoDim_esymm_charZero hd hdn
  · have hne : ((n - d + 1 : ℕ) : F) ≠ 0 := fun hz ↦
      hndvd ((ringChar.spec F (n - d + 1)).mp hz)
    exact orderTwoDim_esymm_eq_of_not_dvd hd hdn hne
  · exact orderTwoDim_esymm_eq_of_lt_two_mul hdn hlt

/-- Literal statement of Conjecture 2.11 (`main.tex`, L610–618), using `p ^ ⌈log_p d⌉`
(represented by `p ^ Nat.clog p d`). -/
@[expose] def orderTwoEsymmDimConjectureLiteral : Prop :=
  ∀ (p n d : ℕ) [Fact p.Prime], 1 ≤ d → d ≤ n →
    ∀ (F : Type) [Field F] [CharP F p],
      (orderTwoDim (esymm (Fin n) F d) = (d - 1 : ℕ) ↔
        2 * d - 1 ≤ n ∧ p ^ Nat.clog p d ∣ (n - d + 1)) ∧
      (¬ (2 * d - 1 ≤ n ∧ p ^ Nat.clog p d ∣ (n - d + 1)) →
        orderTwoDim (esymm (Fin n) F d) = (d - 2 : ℕ))

/-- The literal statement of Conjecture 2.11 is false at `p = 2, d = 2, n = 3`
(where `2 ^ Nat.clog 2 2 = 2 ∣ 2` and `3 ≥ 2 · 2 - 1`, yet `orderTwoDim = 0 ≠ 1`). -/
theorem not_orderTwoEsymmDimConjectureLiteral : ¬ orderTwoEsymmDimConjectureLiteral := by
  intro hconj
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hinst := (hconj 2 3 2 (by omega) (by omega) (ZMod 2)).1
  have hclog : Nat.clog 2 2 = 1 := by decide
  have hdim1 : orderTwoDim (esymm (Fin 3) (ZMod 2) 2) = (1 : ℕ) :=
    hinst.mpr ⟨by omega, by rw [hclog]; norm_num⟩
  have hdim0 : orderTwoDim (esymm (Fin 3) (ZMod 2) 2) = 0 :=
    (esp_sing_lower_counterexample_prime_pow (F := ZMod 2)).2.2.2
  rw [hdim0] at hdim1
  norm_cast at hdim1

/-- Repaired statement of Conjecture 2.11 (`main.tex`, L610–618) with `2 ≤ d` and the sharp
exponent `Nat.log p d + 1`. -/
@[expose] def orderTwoEsymmDimConjectureRepaired : Prop :=
  ∀ (p n d : ℕ) [Fact p.Prime], 2 ≤ d → d ≤ n →
    ∀ (F : Type) [Field F] [CharP F p],
      (orderTwoDim (esymm (Fin n) F d) = (d - 1 : ℕ) ↔
        2 * d - 1 ≤ n ∧ p ^ (Nat.log p d + 1) ∣ (n - d + 1)) ∧
      (¬ (2 * d - 1 ≤ n ∧ p ^ (Nat.log p d + 1) ∣ (n - d + 1)) →
        orderTwoDim (esymm (Fin n) F d) = (d - 2 : ℕ))

/-- Public introduction lemma for `orderTwoEsymmDimConjectureRepaired`. -/
theorem orderTwoEsymmDimConjectureRepaired_of
    (h : ∀ (p n d : ℕ) [Fact p.Prime], 2 ≤ d → d ≤ n →
      ∀ (F : Type) [Field F] [CharP F p],
        (orderTwoDim (esymm (Fin n) F d) = (d - 1 : ℕ) ↔
          2 * d - 1 ≤ n ∧ p ^ (Nat.log p d + 1) ∣ (n - d + 1)) ∧
        (¬ (2 * d - 1 ≤ n ∧ p ^ (Nat.log p d + 1) ∣ (n - d + 1)) →
          orderTwoDim (esymm (Fin n) F d) = (d - 2 : ℕ))) :
    orderTwoEsymmDimConjectureRepaired := h

/-! ### Theorem 1.1 (`thm:alg_formulas`) -/

/-- **Theorem 1.1** (`thm:alg_formulas`, `main.tex`, L172–174):
over an arbitrary field `F` (of zero or positive characteristic), any algebraic formula `Φ`
computing the elementary symmetric polynomial `e_d^n` has non-constant leaf size at least
`d * (n - d) / 6`, i.e., `d * (n - d) ≤ 6 * Φ.leafSize`. -/
theorem alg_formulas_esymm_lower_bound {F : Type*} [Field F] (n d : ℕ)
    (Φ : Formula (arithSignature F) n) (hΦ : formulaPoly Φ = esymm (Fin n) F d) :
    d * (n - d) ≤ 6 * Φ.leafSize := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  by_cases hdn : n < d
  · have : n - d = 0 := Nat.sub_eq_zero_of_le hdn.le
    simp [this]
  have hdn' : d ≤ n := not_lt.mp hdn
  by_cases hd3 : 3 ≤ d
  · have hdim := orderTwoDim_esymm_le (F := F) (by omega : 1 ≤ d) hdn'
    have hlb := formula_lower_bound (isHomogeneous_esymm d) hd3 Φ hΦ hdim
    calc d * (n - d) ≤ d * (n - (d - 1)) := Nat.mul_le_mul_left d (by omega)
      _ ≤ 6 * Φ.leafSize := hlb
  · -- Remaining cases `d = 1` and `d = 2`: every variable has nonzero partial derivative in
    -- `e_d^n`, so `n ≤ Φ.leafSize`, hence `d * (n - d) ≤ 6 * Φ.leafSize`.
    classical
    have hcard_le := card_filter_pderiv_ne_zero_le_leafSize Φ
    rw [hΦ] at hcard_le
    have hall : ∀ i : Fin n, pderiv i (esymm (Fin n) F d) ≠ 0 := by
      intro i
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
      intro hzero
      -- Pick one subset `t₀ ⊆ univ.erase i` of size `d'` (exists since `d' ≤ n - 1`).
      obtain ⟨t₀, ht₀sub, ht₀card⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
        (n := d') (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]; omega)
      let m₀ : Fin n →₀ ℕ := ∑ j ∈ t₀, Finsupp.single j 1
      have hc0 := congrArg (fun p : MvPolynomial (Fin n) F ↦ p.coeff m₀) hzero
      rw [pderiv_esymm_eq_sum_erase, coeff_sum] at hc0
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
      have hprod_mon : ∀ t : Finset (Fin n),
          (∏ j ∈ t, (X j : MvPolynomial (Fin n) F)) =
            monomial (∑ j ∈ t, Finsupp.single j 1) 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [monomial_zero']
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
      simp_rw [hprod_mon, coeff_monomial] at hc0
      have hinj : ∀ t : Finset (Fin n),
          (∑ j ∈ t, Finsupp.single j 1) = m₀ ↔ t = t₀ := by
        intro t
        constructor
        · intro heq
          ext j
          have hj := congrArg (fun f : Fin n →₀ ℕ ↦ f j) heq
          simp only [m₀, Finsupp.finsetSum_apply, Finsupp.single_apply,
            Finset.sum_boole, Nat.cast_id] at hj
          by_cases h1 : j ∈ t <;> by_cases h2 : j ∈ t₀
          · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
          · simp only [Finset.filter_eq', h1, h2, ↓reduceIte, Finset.card_singleton,
              Finset.card_empty] at hj
            omega
          · simp only [Finset.filter_eq', h1, h2, ↓reduceIte, Finset.card_singleton,
              Finset.card_empty] at hj
            omega
          · exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
        · rintro rfl; rfl
      rw [Finset.sum_eq_single t₀] at hc0
      · have hm₀ : (∑ j ∈ t₀, Finsupp.single j 1) = m₀ := rfl
        simp only [hm₀, ↓reduceIte] at hc0
        exact one_ne_zero hc0
      · intro t _ hne
        have hne' : (∑ j ∈ t, Finsupp.single j 1) ≠ m₀ := fun h ↦ hne ((hinj t).mp h)
        simp only [hne', ↓reduceIte]
      · intro hnot
        exact (hnot (Finset.mem_powersetCard.mpr ⟨ht₀sub, ht₀card⟩)).elim
    have hfull : (Finset.univ.filter fun i : Fin n ↦ pderiv i (esymm (Fin n) F d) ≠ 0) =
        Finset.univ := Finset.filter_eq_self.mpr fun i _ ↦ hall i
    rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard_le
    have hdle2 : d ≤ 2 := by omega
    calc d * (n - d) ≤ 2 * n := Nat.mul_le_mul hdle2 (Nat.sub_le n d)
      _ ≤ 6 * Φ.leafSize := by omega

end Papers.arxiv_2509_05009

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

public import Papers.arxiv_2509_05009.FormulaLowerBound

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous

/-!
# Order-2 Zero Space of Elementary Symmetric Polynomials and Formula Lower Bounds

Formalization of Section 2, Lemma 1.7 (`lem:order_two_esp`), and Theorem 1.1 (`thm:alg_formulas`)
of Ian Orzel, *"Computing the Elementary Symmetric Polynomials in Positive Characteristics"*
(`arXiv:2509.05009v3`):

* Example 2.3 (`example_esymm_five_two_char_two`).
* Claim 2.2 (`clm:char_zero_esp_sing`, `orderTwoZeroSet_esymm_charZero`, and
  `orderTwoDim_esymm_charZero` in `OrderTwoEsymmUpper.lean`) plus counterexample to the literal
  `i ∈ I` typo at `main.tex:347`.
* Lemma 2.4 (`lem:esp_sing_nonzero`, `orderTwoDim_esymm_le`) and Claim 2.5
  (`card_image_le_of_sum_esymm_erase_eq_zero`).
* Proposition 2.6 (`prop:esp_sing_lower`, `orderTwoDim_esymm_ge_sub_one`) via Lucas's Theorem
  (Theorem 2.7, `lucas_theorem_recall`), plus concrete counterexamples at `d = 1` and `d = p^r`
  showing the repaired hypotheses `2 ≤ d` and `p ^ (Nat.log p d + 1) ∣ (n - d + 1)` are sharp.
* Claim 2.8 (`orderTwoDim_esymm_eq_of_not_dvd`): `dim V₂(e_d^n) = d - 2` when `p = 0` or
  `p ∤ (n - d + 1)`.
* Claim 2.9 (`orderTwoDim_esymm_eq_of_lt_two_mul`) and Claim 2.10 (`partition_singletons_ge`):
  `dim V₂(e_d^n) = d - 2` when `n < 2d - 1`.
* Lemma 1.7 (`lem:order_two_esp`, `order_two_esp`) plus counterexample to the `≡ 0` typo at
  `main.tex:260`, and Conjecture 2.11 (`orderTwoEsymmDimConjectureLiteral` disproved at
  `p = 2, d = 2, n = 3`, `orderTwoEsymmDimConjectureRepaired`, and its proof
  `orderTwoEsymmDimConjectureRepaired_holds` in `OrderTwoConjecture.lean`).
* **Theorem 1.1** (`thm:alg_formulas`, `alg_formulas_esymm_lower_bound`): over any field `F`,
  any algebraic formula computing `e_d^n` has non-constant leaf size at least `d(n - d) / 6`.
-/

public section

namespace Papers.arxiv_2509_05009

open MvPolynomial Cslib.Circuits

/-! ### Helper identities for `Multiset.esymm` -/

section MultisetHelpers

private theorem multiset_esymm_replicate {R : Type*} [CommSemiring R] (k : ℕ) (a : R) (j : ℕ) :
    (Multiset.replicate k a).esymm j = (k.choose j : R) * a ^ j := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Multiset.replicate_zero, Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
      exact Multiset.esymm_of_card_lt (by rw [Multiset.card_zero (α := R)]; exact Nat.succ_pos j)
  | succ k ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Multiset.replicate_succ, Multiset.esymm_cons, ih (j + 1), ih j,
        Nat.choose_succ_succ, Nat.cast_add, add_mul, pow_succ']
      ring

private theorem finset_union_val_of_disjoint {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  rw [← Finset.disjUnion_eq_union s t h, Finset.disjUnion_val]

private theorem multiset_esymm_erase_sub_erase {R : Type*} [CommRing R] {σ : Type*}
    [Fintype σ] [DecidableEq σ] (a : σ → R) {r s : σ} (hrs : r ≠ s) (k : ℕ) :
    ((Finset.univ.erase s).val.map a).esymm k - ((Finset.univ.erase r).val.map a).esymm k =
      if k = 0 then 0 else
        (a r - a s) * (((Finset.univ.erase r).erase s).val.map a).esymm (k - 1) := by
  have hr_mem : r ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hrs, Finset.mem_univ r⟩
  have hs_mem : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
  have h1 : (Finset.univ.erase s).val =
      r ::ₘ ((Finset.univ.erase r).erase s).val := by
    have heq : Finset.univ.erase s = insert r ((Finset.univ.erase r).erase s) := by
      rw [Finset.erase_right_comm, Finset.insert_erase hr_mem]
    have hnot : r ∉ (Finset.univ.erase r).erase s := fun h ↦
      (Finset.notMem_erase r Finset.univ) (Finset.mem_of_mem_erase h)
    conv_lhs => rw [heq]
    rw [Finset.insert_val_of_notMem hnot]
  have h2 : (Finset.univ.erase r).val =
      s ::ₘ ((Finset.univ.erase r).erase s).val := by
    have heq : Finset.univ.erase r = insert s ((Finset.univ.erase r).erase s) := by
      rw [Finset.insert_erase hs_mem]
    have hnot : s ∉ (Finset.univ.erase r).erase s := Finset.notMem_erase s _
    conv_lhs => rw [heq]
    rw [Finset.insert_val_of_notMem hnot]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [h1, h2, Multiset.map_cons, Multiset.map_cons, Multiset.esymm_cons, Multiset.esymm_cons]
    ring

end MultisetHelpers

/-! ### Example 2.3 and Lemma 2.4 (`lem:esp_sing_nonzero`) -/

/-- **Example 2.3** (`main.tex`, L354–361): in characteristic 2, every constant vector
`(α, α, α, α, α)` lies in `V₂(e₂⁵)`, and `1 ≤ orderTwoDim (esymm (Fin 5) F 2)`. -/
theorem example_esymm_five_two_char_two {F : Type*} [Field F] [CharP F 2] :
    (∀ α : F, (fun _ : Fin 5 ↦ α) ∈ orderTwoZeroSet (esymm (Fin 5) F 2)) ∧
      (1 : WithBot ℕ∞) ≤ orderTwoDim (esymm (Fin 5) F 2) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hmem : ∀ α : F, (fun _ : Fin 5 ↦ α) ∈ orderTwoZeroSet (esymm (Fin 5) F 2) := by
    intro α
    rw [mem_orderTwoZeroSet_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [← aeval_eq_eval, aeval_esymm_eq_multiset_esymm]
      have hmap : (Finset.univ : Finset (Fin 5)).val.map (fun _ ↦ α) = Multiset.replicate 5 α := by
        simp [Multiset.map_const']
      rw [hmap, multiset_esymm_replicate]
      have h10 : ((Nat.choose 5 2 : ℕ) : F) = 0 := by
        have h52 : Nat.choose 5 2 = 5 * 2 := by decide
        simp only [h52, Nat.cast_mul, Nat.cast_ofNat, h2, mul_zero]
      rw [h10, zero_mul]
    · rw [eval_pderiv_esymm]
      have hmap : ((Finset.univ : Finset (Fin 5)).erase i).val.map (fun _ ↦ α) =
          Multiset.replicate 4 α := by
        have hc : ((Finset.univ : Finset (Fin 5)).erase i).card = 4 := by simp
        rw [Multiset.map_const', ← Finset.card_def, hc]
      rw [hmap, multiset_esymm_replicate]
      have h4 : ((Nat.choose 4 1 : ℕ) : F) = 0 := by
        have h41 : Nat.choose 4 1 = 2 * 2 := by decide
        simp only [h41, Nat.cast_mul, Nat.cast_ofNat, h2, mul_zero]
      rw [h4, zero_mul]
  refine ⟨hmem, ?_⟩
  let φ : MvPolynomial (Fin 5) F →+* MvPolynomial (Fin 1) F :=
    (MvPolynomial.aeval fun _ : Fin 5 ↦ (X 0 : MvPolynomial (Fin 1) F)).toRingHom
  have hsurj : Function.Surjective φ := by
    intro q
    refine ⟨MvPolynomial.rename (fun _ : Fin 1 ↦ (0 : Fin 5)) q, ?_⟩
    change aeval (fun _ : Fin 5 ↦ (X 0 : MvPolynomial (Fin 1) F))
      (MvPolynomial.rename (fun _ : Fin 1 ↦ (0 : Fin 5)) q) = q
    rw [aeval_rename]
    have hfun : ((fun _ : Fin 5 ↦ (X 0 : MvPolynomial (Fin 1) F)) ∘ fun _ : Fin 1 ↦ (0 : Fin 5)) =
        X := by
      funext j
      rw [Fin.eq_zero j]
      rfl
    rw [hfun, aeval_X_left, AlgHom.id_apply]
  have hker : orderTwoIdeal (esymm (Fin 5) F 2) ≤ RingHom.ker φ := by
    rw [orderTwoIdeal_le_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [RingHom.mem_ker]
      change aeval (fun _ : Fin 5 ↦ (X 0 : MvPolynomial (Fin 1) F)) (esymm (Fin 5) F 2) = 0
      rw [aeval_esymm_eq_multiset_esymm]
      have hmap : (Finset.univ : Finset (Fin 5)).val.map (fun _ ↦ (X 0 : MvPolynomial (Fin 1) F)) =
          Multiset.replicate 5 (X 0) := by
        simp [Multiset.map_const']
      rw [hmap, multiset_esymm_replicate]
      have h10 : ((Nat.choose 5 2 : ℕ) : MvPolynomial (Fin 1) F) = 0 := by
        have h52 : Nat.choose 5 2 = 5 * 2 := by decide
        rw [h52, ← map_natCast C]
        simp only [Nat.cast_mul, Nat.cast_ofNat, h2, mul_zero, map_zero]
      rw [h10, zero_mul]
    · rw [RingHom.mem_ker]
      change aeval (fun _ : Fin 5 ↦ (X 0 : MvPolynomial (Fin 1) F))
        (pderiv i (esymm (Fin 5) F 2)) = 0
      rw [pderiv_esymm_eq_sum_erase, map_sum]
      have hsum : ∑ t ∈ ((Finset.univ : Finset (Fin 5)).erase i).powersetCard 1,
          (aeval fun _ : Fin 5 ↦ (X 0 : MvPolynomial (Fin 1) F))
            (∏ j ∈ t, (X j : MvPolynomial (Fin 5) F)) =
          (4 : MvPolynomial (Fin 1) F) * X 0 := by
        have hterm : ∀ t ∈ ((Finset.univ : Finset (Fin 5)).erase i).powersetCard 1,
            (aeval fun _ : Fin 5 ↦ (X 0 : MvPolynomial (Fin 1) F))
              (∏ j ∈ t, (X j : MvPolynomial (Fin 5) F)) = X 0 := by
          intro t ht
          obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp ht).2
          simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard]
        have hc : ((Finset.univ : Finset (Fin 5)).erase i).card = 4 := by simp
        rw [hc, Nat.choose_one_right, nsmul_eq_mul]
        norm_num
      rw [hsum]
      have h4 : (4 : MvPolynomial (Fin 1) F) = 0 := by
        have h4C : (4 : MvPolynomial (Fin 1) F) = C (4 : F) := (map_ofNat C 4).symm
        have h4F : (4 : F) = 2 * 2 := by norm_num
        rw [h4C, h4F, h2, mul_zero, map_zero]
      rw [h4, zero_mul]
  exact natCast_le_ringKrullDim_quotient_of_surjective φ hsurj hker

/-- **Inductive sub-claim in Lemma 2.4** (`main.tex`, L397–403):
for `d < m`, `α : Fin (d + 1) → F` with `α_d = 1`, if `a : Fin m → F` satisfies
`∑_{k=0}^d α_k e_k^{m-1}(a_{-i}) = 0` for every `i : Fin m`, then `a` takes at most `d` distinct
coordinate values (and hence `a ∈ distinctCoordSet F m d`). -/
theorem card_image_le_of_sum_esymm_erase_eq_zero {F : Type*} [Field F] [DecidableEq F] :
    ∀ (d : ℕ) {m : ℕ}, d < m → ∀ (α : Fin (d + 1) → F),
      α ⟨d, Nat.lt_succ_self d⟩ = 1 →
      ∀ (a : Fin m → F),
        (∀ i : Fin m,
          ∑ k : Fin (d + 1), α k * ((Finset.univ.erase i).val.map a).esymm k.val = 0) →
        (Finset.univ.image a).card ≤ d := by
  intro d
  induction d with
  | zero =>
    intro m hm α hα a ha
    have h0 := ha ⟨0, hm⟩
    rw [Fin.sum_univ_one] at h0
    simp only [Fin.val_zero, Multiset.esymm_zero, mul_one] at h0
    have hα0 : α 0 = 1 := hα
    exact absurd (hα0.symm.trans h0) one_ne_zero
  | succ d ih =>
    intro m hm α hα a ha
    -- Step 1: For any `r ≠ s`, `(a r - a s) * ∑_{k=0}^d α_{k+1} e_k(a_{-\{r,s\}}) = 0`.
    have hdiff : ∀ r s : Fin m, r ≠ s → a r ≠ a s →
        ∑ k : Fin (d + 1),
          α k.succ * (((Finset.univ.erase r).erase s).val.map a).esymm k.val = 0 := by
      intro r s hrs hars
      have hsub : (∑ k : Fin (d + 2), α k * ((Finset.univ.erase s).val.map a).esymm k.val) -
          (∑ k : Fin (d + 2), α k * ((Finset.univ.erase r).val.map a).esymm k.val) = 0 := by
        rw [ha s, ha r, sub_self]
      rw [← Finset.sum_sub_distrib] at hsub
      have hfac : ∑ k : Fin (d + 2),
          (α k * ((Finset.univ.erase s).val.map a).esymm k.val -
            α k * ((Finset.univ.erase r).val.map a).esymm k.val) =
          (a r - a s) * ∑ k : Fin (d + 1),
            α k.succ * (((Finset.univ.erase r).erase s).val.map a).esymm k.val := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Multiset.esymm_zero, sub_self, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_sub, Fin.val_succ, multiset_esymm_erase_sub_erase a hrs (k.val + 1)]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        ring
      rw [hfac] at hsub
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hars)
    -- Step 2: Fix `m0 := ⟨m - 1, _⟩` and split `[m] \ {m0}` into `I = {j | a j = a m0}` and `J`.
    let m0 : Fin m := ⟨m - 1, by omega⟩
    let I : Finset (Fin m) := (Finset.univ.erase m0).filter fun j ↦ a j = a m0
    let J : Finset (Fin m) := (Finset.univ.erase m0).filter fun j ↦ a j ≠ a m0
    have hIJ_disj : Disjoint I J := by
      rw [Finset.disjoint_left]
      intro j hjI hjJ
      exact (Finset.mem_filter.mp hjJ).2 (Finset.mem_filter.mp hjI).2
    have hIJ_union : I ∪ J = Finset.univ.erase m0 := by
      ext j
      simp only [I, J, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun h ↦ by by_cases heq : a j = a m0 <;> simp [h, heq]⟩
    have himg : Finset.univ.image a ⊆ insert (a m0) (J.image a) := by
      intro v hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      by_cases hjm : a j = a m0
      · exact Finset.mem_insert.mpr (Or.inl hjm)
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, ?_, rfl⟩))
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h ↦ hjm (h ▸ rfl), Finset.mem_univ j⟩, hjm⟩
    by_cases hJcard : J.card ≤ d
    · calc (Finset.univ.image a).card
          ≤ (insert (a m0) (J.image a)).card := Finset.card_le_card himg
        _ ≤ (J.image a).card + 1 := Finset.card_insert_le _ _
        _ ≤ J.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ d + 1 := Nat.add_le_add_right hJcard 1
    · -- Otherwise `J.card ≥ d + 1 > d`, so apply the induction hypothesis to `a|_J`.
      have hJgt : d < J.card := not_le.mp hJcard
      let e : Fin J.card ≃ {j : Fin m // j ∈ J} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
      let a' : Fin J.card → F := fun u ↦ a (e u).1
      -- Define shifted coefficients `α'_j = ∑_{i=j}^d α_{i+1} * C(|I|, i - j) * (a m0)^(i - j)`.
      let α' : Fin (d + 1) → F := fun j ↦
        ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ j.val ≤ i.val),
          α i.succ * ((I.card.choose (i.val - j.val) : ℕ) : F) * a m0 ^ (i.val - j.val)
      have hα'_last : α' ⟨d, Nat.lt_succ_self d⟩ = 1 := by
        dsimp [α']
        rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
        · simp [hα]
        · intro i hi hne
          have hle : d ≤ i.val := (Finset.mem_filter.mp hi).2
          have hi_lt : i.val < d + 1 := i.isLt
          exact (hne (Fin.ext (by dsimp only; omega))).elim
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)).elim
      have ha' : ∀ u : Fin J.card,
          ∑ j : Fin (d + 1), α' j * ((Finset.univ.erase u).val.map a').esymm j.val = 0 := by
        intro u
        let k := (e u).1
        have hkJ : k ∈ J := (e u).2
        have hkm : k ≠ m0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hkJ).1).1
        have hakm : a k ≠ a m0 := (Finset.mem_filter.mp hkJ).2
        have hzero := hdiff k m0 hkm hakm
        -- Split `(Finset.univ.erase k).erase m0 = I ∪ (J.erase k)`.
        have hsplit_set : (Finset.univ.erase k).erase m0 = I ∪ J.erase k := by
          rw [Finset.erase_right_comm, ← hIJ_union, Finset.erase_union_distrib]
          have hk_nmem_I : k ∉ I := Finset.disjoint_right.mp hIJ_disj hkJ
          rw [Finset.erase_eq_of_notMem hk_nmem_I]
        have hdisj_k : Disjoint I (J.erase k) := hIJ_disj.mono_right (Finset.erase_subset k J)
        have hI_map : I.val.map a = Multiset.replicate I.card (a m0) := by
          have hconst : I.val.map a = I.val.map (fun _ ↦ a m0) :=
            Multiset.map_congr rfl fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2
          rw [hconst, Multiset.map_const', Finset.card_def]
        have hJk_map : (J.erase k).val.map a = (Finset.univ.erase u).val.map a' := by
          let embJ : Fin J.card ↪ Fin m :=
            ⟨fun v ↦ (e v).1, fun v₁ v₂ hv ↦ e.injective (Subtype.ext hv)⟩
          have he_bij : (J.erase k) = (Finset.univ.erase u).map embJ := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_univ, and_true]
            constructor
            · rintro ⟨hxk, hxJ⟩
              refine ⟨e.symm ⟨x, hxJ⟩, ?_, ?_⟩
              · intro heq
                apply hxk
                have := congrArg (fun v ↦ (e v).1) heq
                simpa [k] using this
              · change (e (e.symm ⟨x, hxJ⟩)).1 = x
                rw [Equiv.apply_symm_apply]
            · rintro ⟨v, hvu, rfl⟩
              exact ⟨fun h ↦ hvu (e.injective (Subtype.ext h)), (e v).2⟩
          rw [he_bij, Finset.map_val, Multiset.map_map]
          rfl
        have hsum_eq : ∑ i : Fin (d + 1),
            α i.succ * (((Finset.univ.erase k).erase m0).val.map a).esymm i.val =
            ∑ j : Fin (d + 1), α' j * ((Finset.univ.erase u).val.map a').esymm j.val := by
          have hexp : ∀ i : Fin (d + 1),
              (((Finset.univ.erase k).erase m0).val.map a).esymm i.val =
                ∑ j : Fin (d + 1), if j.val ≤ i.val then
                  ((I.card.choose (i.val - j.val) : ℕ) : F) * a m0 ^ (i.val - j.val) *
                    ((Finset.univ.erase u).val.map a').esymm j.val
                else 0 := by
            intro i
            rw [hsplit_set, finset_union_val_of_disjoint hdisj_k, Multiset.map_add,
              multiset_esymm_add, hI_map, hJk_map]
            -- Reindex `range (i.val + 1)` by `j = i.val - r`.
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun r hr ↦ ⟨i.val - r, by
                have := Finset.mem_range.mp hr; omega⟩) ?_ ?_ ?_ ?_
            · intro r hr
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, Nat.sub_le _ _⟩
            · intro r₁ hr₁ r₂ hr₂ heq
              have h1 := Finset.mem_range.mp hr₁
              have h2 := Finset.mem_range.mp hr₂
              have hv := congrArg Fin.val heq
              dsimp at hv
              omega
            · intro j hj
              have hji : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
              refine ⟨i.val - j.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
            · intro r hr
              have hrle : r ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              have hsub : i.val - (i.val - r) = r := Nat.sub_sub_self hrle
              rw [multiset_esymm_replicate]
              simp only [hsub]
          simp_rw [hexp, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [α', Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        rw [← hsum_eq]
        exact hzero
      have hcard_a' := ih hJgt α' hα'_last a' ha'
      have himg_J : J.image a = Finset.univ.image a' := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, a']
        constructor
        · rintro ⟨j, hjJ, rfl⟩
          exact ⟨e.symm ⟨j, hjJ⟩, by simp⟩
        · rintro ⟨u, rfl⟩
          exact ⟨(e u).1, (e u).2, rfl⟩
      calc (Finset.univ.image a).card
          ≤ (insert (a m0) (J.image a)).card := Finset.card_le_card himg
        _ ≤ (J.image a).card + 1 := Finset.card_insert_le _ _
        _ = (Finset.univ.image a').card + 1 := by rw [himg_J]
        _ ≤ d + 1 := Nat.add_le_add_right hcard_a' 1

/-- Every point in `V₂(e_d^n)` (for `1 ≤ d ≤ n`) has at most `d - 1` distinct coordinates and
hence lies in `distinctCoordSet F n (d - 1)` (`main.tex`, proof of Lemma 2.4). -/
theorem orderTwoZeroSet_esymm_subset_distinctCoordSet {F : Type*} [Field F] {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) :
    orderTwoZeroSet (esymm (Fin n) F d) ⊆ distinctCoordSet F n (d - 1) := by
  classical
  intro a ha
  rw [mem_orderTwoZeroSet_iff] at ha
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_sub_one]
  let α : Fin (d' + 1) → F := fun k ↦ if k.val = d' then 1 else 0
  have hα : α ⟨d', Nat.lt_succ_self d'⟩ = 1 := by simp [α]
  have hsum : ∀ i : Fin n,
      ∑ k : Fin (d' + 1), α k * ((Finset.univ.erase i).val.map a).esymm k.val = 0 := by
    intro i
    rw [Finset.sum_eq_single ⟨d', Nat.lt_succ_self d'⟩]
    · simp only [α, ↓reduceIte, one_mul]
      rw [← eval_pderiv_esymm]
      exact ha.2 i
    · intro k _ hne
      have hk : k.val ≠ d' := fun h ↦ hne (Fin.ext h)
      simp [α, hk]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hcard := card_image_le_of_sum_esymm_erase_eq_zero d' (by omega) α hα a hsum
  exact mem_distinctCoordSet_of_card_image_le hcard (by omega)

/-- **Lemma 2.4** (`lem:esp_sing_nonzero`, `main.tex`, L375–433):
over any field `F`, if `1 ≤ d ≤ n`, then `orderTwoDim (esymm (Fin n) F d) ≤ d - 1` (and
`affineDim (orderTwoZeroSet (esymm (Fin n) F d)) ≤ d - 1`). -/
theorem orderTwoDim_esymm_le {F : Type*} [Field F] {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    orderTwoDim (esymm (Fin n) F d) ≤ (d - 1 : ℕ) := by
  let K := AlgebraicClosure F
  rw [← orderTwoDim_map_eq (K := K), map_esymm, ← affineDim_orderTwoZeroSet_eq_orderTwoDim]
  exact (affineDim_mono (orderTwoZeroSet_esymm_subset_distinctCoordSet hd hdn)).trans
    (affineDim_distinctCoordSet_le K n (d - 1))

/-- Classical affine dimension version of Lemma 2.4 over any field `F`. -/
theorem affineDim_orderTwoZeroSet_esymm_le {F : Type*} [Field F] {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) :
    affineDim (orderTwoZeroSet (esymm (Fin n) F d)) ≤ (d - 1 : ℕ) :=
  (affineDim_orderTwoZeroSet_le_orderTwoDim _).trans (orderTwoDim_esymm_le hd hdn)

/-! ### Universal lower bound `d - 2 ≤ orderTwoDim (esymm (Fin n) F d)` -/

/-- For any field `F` and `2 ≤ d ≤ n`, `d - 2 ≤ orderTwoDim (esymm (Fin n) F d)` (witnessed by
the `(d - 2)`-dimensional coordinate subspace setting the last `n - (d - 2)` variables to `0`). -/
theorem orderTwoDim_esymm_ge_sub_two {F : Type*} [Field F] {n d : ℕ}
    (hd : 2 ≤ d) (hdn : d ≤ n) :
    ((d - 2 : ℕ) : WithBot ℕ∞) ≤ orderTwoDim (esymm (Fin n) F d) := by
  let φ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin (d - 2)) F :=
    (MvPolynomial.aeval fun i : Fin n ↦
      if h : i.val < d - 2 then (X ⟨i.val, h⟩ : MvPolynomial (Fin (d - 2)) F) else 0).toRingHom
  have hsurj : Function.Surjective φ := by
    intro q
    refine ⟨MvPolynomial.rename (fun j : Fin (d - 2) ↦ ⟨j.val, by omega⟩) q, ?_⟩
    change aeval _ (MvPolynomial.rename _ q) = q
    rw [aeval_rename]
    have hfun : ((fun i : Fin n ↦
        if h : i.val < d - 2 then (X ⟨i.val, h⟩ : MvPolynomial (Fin (d - 2)) F) else 0) ∘
        fun j : Fin (d - 2) ↦ ⟨j.val, by omega⟩) = X := by
      funext j
      simp [j.isLt]
    rw [hfun, aeval_X_left, AlgHom.id_apply]
  have hker : orderTwoIdeal (esymm (Fin n) F d) ≤ RingHom.ker φ := by
    rw [orderTwoIdeal_le_iff]
    -- Helper: any product over a subset `t ⊆ Fin n` of size `> d - 2` vanishes under `φ`.
    have hprod_zero : ∀ t : Finset (Fin n), d - 2 < t.card →
        φ (∏ j ∈ t, X j) = 0 := by
      intro t ht
      have hex : ∃ j ∈ t, ¬ j.val < d - 2 := by
        by_contra hall
        push Not at hall
        have hsub : t ⊆ Finset.univ.filter fun j : Fin n ↦ j.val < d - 2 := fun j hj ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hall j hj⟩
        have hcard_lt : (Finset.univ.filter fun j : Fin n ↦ j.val < d - 2).card ≤ d - 2 := by
          have hinj : Function.Injective (fun j : {j : Fin n // j.val < d - 2} ↦
              (⟨j.1.val, j.2⟩ : Fin (d - 2))) := fun a b h ↦
            Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))
          have hc := Fintype.card_le_of_injective _ hinj
          rw [Fintype.card_fin] at hc
          simpa [Fintype.card_subtype] using hc
        exact absurd ((Finset.card_le_card hsub).trans hcard_lt) (not_le.mpr ht)
      obtain ⟨j, hjt, hjnot⟩ := hex
      rw [map_prod]
      refine Finset.prod_eq_zero hjt ?_
      change aeval _ (X j) = 0
      simp [hjnot]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [RingHom.mem_ker, esymm, map_sum]
      refine Finset.sum_eq_zero fun t ht ↦ hprod_zero t ?_
      rw [(Finset.mem_powersetCard.mp ht).2]; omega
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      rw [RingHom.mem_ker, pderiv_esymm_eq_sum_erase, map_sum]
      refine Finset.sum_eq_zero fun t ht ↦ hprod_zero t ?_
      rw [(Finset.mem_powersetCard.mp ht).2]; omega
  exact natCast_le_ringKrullDim_quotient_of_surjective φ hsurj hker

/-! ### Claim 2.2 (`clm:char_zero_esp_sing`) and literal `i ∈ I` counterexample -/

/-- **Counterexample to the literal `i ∈ I` typo in Claim 2.2** (`main.tex`, L347):
for `n = 3, d = 2` over `ℚ`, the empty set `I = ∅` has cardinality `d - 2 = 0` and `(1, 1, 1)`
trivially satisfies `∀ i ∈ I, a i = 0`, yet `(1, 1, 1) ∉ V₂(e₂³)`. -/
theorem char_zero_esp_sing_literal_counterexample :
    let a : Fin 3 → ℚ := fun _ ↦ 1
    (∃ I : Finset (Fin 3), I.card = 2 - 2 ∧ ∀ i ∈ I, a i = 0) ∧
      a ∉ orderTwoZeroSet (esymm (Fin 3) ℚ 2) := by
  intro a
  refine ⟨⟨∅, by simp, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩, ?_⟩
  rw [mem_orderTwoZeroSet_iff]
  rintro ⟨h0, _⟩
  rw [← aeval_eq_eval, aeval_esymm_eq_multiset_esymm] at h0
  have hmap : (Finset.univ : Finset (Fin 3)).val.map a = Multiset.replicate 3 (1 : ℚ) := by
    simp [a, Multiset.map_const']
  rw [hmap, multiset_esymm_replicate] at h0
  norm_num at h0

/-- **Claim 2.2** (`clm:char_zero_esp_sing`, `main.tex`, L344–348, repaired with `∀ i ∉ I`):
over any field `F` of characteristic `0`, for `2 ≤ d ≤ n`,
`V₂(e_d^n) = ⋃_{|I| = d - 2} {a | ∀ i ∉ I, a i = 0}` (i.e. vectors with at most `d - 2` nonzero
coordinates), and `orderTwoDim (esymm (Fin n) F d) = d - 2`. -/
theorem orderTwoZeroSet_esymm_charZero {F : Type*} [Field F] [CharZero F] {n d : ℕ}
    (hd : 2 ≤ d) (hdn : d ≤ n) :
    orderTwoZeroSet (esymm (Fin n) F d) =
      ⋃ (I : Finset (Fin n)) (_ : I.card = d - 2), {a : Fin n → F | ∀ i ∉ I, a i = 0} := by
  classical
  -- Prove by induction on `d` that `a ∈ V₂(e_d^n)` implies `|{i | a i ≠ 0}| ≤ d - 2`.
  have hsupp_le : ∀ (d : ℕ) {n : ℕ}, 2 ≤ d → d ≤ n → ∀ a : Fin n → F,
      a ∈ orderTwoZeroSet (esymm (Fin n) F d) →
      (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card ≤ d - 2 := by
    intro d
    induction d with
    | zero => intro _ h; omega
    | succ d ih =>
      intro n hd hdn a ha
      rw [mem_orderTwoZeroSet_iff] at ha
      -- `∑ i, ∂_i e_{d+1}^n(a) = (n - d) * e_d^n(a) = 0`, and `n - d ≠ 0` in char 0.
      have hsum_pd : eval a (∑ i : Fin n, pderiv i (esymm (Fin n) F (d + 1))) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ ha.2 i
      rw [sum_pderiv_esymm, Fintype.card_fin, smul_eq_C_mul, map_mul, eval_C] at hsum_pd
      have hnd_ne : ((n : F) - (d : F)) ≠ 0 := by
        have hcast : ((n : F) - (d : F)) = ((n - d : ℕ) : F) := by
          rw [Nat.cast_sub (by omega)]
        rw [hcast, Nat.cast_ne_zero]
        omega
      have hed0 : eval a (esymm (Fin n) F d) = 0 := (mul_eq_zero.mp hsum_pd).resolve_left hnd_ne
      -- For every `i`, `a i * ∂_i e_d^n(a) = e_d^n(a) - ∂_i e_{d+1}^n(a) = 0`.
      have hpd_d : ∀ i : Fin n, a i ≠ 0 → eval a (pderiv i (esymm (Fin n) F d)) = 0 := by
        intro i hai
        have hrec := congrArg (eval a) (pderiv_esymm_add_X_mul_pderiv (σ := Fin n) (R := F) i d)
        rw [map_add, map_mul, eval_X, ha.2 i, zero_add, hed0] at hrec
        exact (mul_eq_zero.mp hrec).resolve_left hai
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≠ 0
      by_cases hS : S.card ≤ d - 1
      · simpa using hS
      · exfalso
        have hSgt : d ≤ S.card := by omega
        -- Restrict `a` to its nonzero support `S`.
        let e : Fin S.card ≃ {i : Fin n // i ∈ S} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
        let a' : Fin S.card → F := fun u ↦ a (e u).1
        -- `a'` has all coordinates nonzero, so `S' = univ` has size `S.card ≥ d`.
        have ha'_nz : ∀ u : Fin S.card, a' u ≠ 0 := fun u ↦ (Finset.mem_filter.mp (e u).2).2
        have he_eval : eval a' (esymm (Fin S.card) F d) = 0 := by
          let fS : Fin S.card → Fin n := fun u ↦ (e u).1
          have hfS_inj : Function.Injective fS := fun u₁ u₂ h ↦ e.injective (Subtype.ext h)
          let embS : Fin S.card ↪ Fin n := ⟨fS, hfS_inj⟩
          have h1 : eval a' (esymm (Fin S.card) F d) = eval a (esymm (Fin n) F d) := by
            simp only [esymm, map_sum, map_prod, eval_X]
            symm
            rw [← Finset.sum_subset (s₁ := S.powersetCard d)
              (Finset.powersetCard_mono (Finset.subset_univ S))]
            · refine Finset.sum_bij (fun t _ ↦ t.preimage fS hfS_inj.injOn) ?_ ?_ ?_ ?_
              · intro t ht
                rw [Finset.mem_powersetCard] at ht ⊢
                refine ⟨Finset.subset_univ _, ?_⟩
                rw [← ht.2]
                refine Finset.card_bij (fun u _ ↦ fS u)
                  (fun _ hu ↦ Finset.mem_preimage.mp hu)
                  (fun _ _ _ _ h ↦ hfS_inj h) ?_
                intro j hjt
                refine ⟨e.symm ⟨j, ht.1 hjt⟩, ?_, ?_⟩
                · rw [Finset.mem_preimage]; dsimp only [fS]; rw [Equiv.apply_symm_apply]; exact hjt
                · dsimp only [fS]; rw [Equiv.apply_symm_apply]
              · intro t₁ ht₁ t₂ ht₂ heq
                ext j
                constructor <;> intro hj
                · have hjS : j ∈ S := (Finset.mem_powersetCard.mp ht₁).1 hj
                  have hu : e.symm ⟨j, hjS⟩ ∈ t₁.preimage fS hfS_inj.injOn := by
                    rw [Finset.mem_preimage]; dsimp only [fS]; rw [Equiv.apply_symm_apply]; exact hj
                  rw [heq, Finset.mem_preimage] at hu
                  dsimp only [fS] at hu; rw [Equiv.apply_symm_apply] at hu; exact hu
                · have hjS : j ∈ S := (Finset.mem_powersetCard.mp ht₂).1 hj
                  have hu : e.symm ⟨j, hjS⟩ ∈ t₂.preimage fS hfS_inj.injOn := by
                    rw [Finset.mem_preimage]; dsimp only [fS]; rw [Equiv.apply_symm_apply]; exact hj
                  rw [← heq, Finset.mem_preimage] at hu
                  dsimp only [fS] at hu; rw [Equiv.apply_symm_apply] at hu; exact hu
              · intro s hs
                rw [Finset.mem_powersetCard] at hs
                refine ⟨s.map embS, ?_, ?_⟩
                · rw [Finset.mem_powersetCard]
                  exact ⟨fun j hj ↦ by
                      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj; exact (e u).2,
                    by rw [Finset.card_map, hs.2]⟩
                · ext u
                  rw [Finset.mem_preimage, Finset.mem_map]
                  exact ⟨fun ⟨v, hv, heq⟩ ↦ (hfS_inj heq) ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
              · intro t ht
                have hsub : t ⊆ S := (Finset.mem_powersetCard.mp ht).1
                symm
                refine Finset.prod_bij (fun u _ ↦ fS u)
                  (fun _ hu ↦ Finset.mem_preimage.mp hu)
                  (fun _ _ _ _ h ↦ hfS_inj h)
                  (fun j hjt ↦ ⟨e.symm ⟨j, hsub hjt⟩, by
                      rw [Finset.mem_preimage]; dsimp only [fS]; rw [Equiv.apply_symm_apply]
                      exact hjt,
                    by dsimp only [fS]; rw [Equiv.apply_symm_apply]⟩)
                  (fun _ _ ↦ rfl)
            · intro t ht htS
              rw [Finset.mem_powersetCard] at ht htS
              have hnot : ¬ t ⊆ S := fun hsub ↦ htS ⟨hsub, ht.2⟩
              obtain ⟨j, hjt, hjS⟩ := Finset.not_subset.mp hnot
              have haj : a j = 0 := by
                by_contra hne
                exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
              exact Finset.prod_eq_zero hjt haj
          rw [h1, hed0]
        -- Case `d = 1`: `e_1^{|S|}(a') = 0` and `∂_u e_1^{|S|}(a') = 1 ≠ 0`!
        rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
        · have hu0 : 0 < S.card := by omega
          have hp := hpd_d (e ⟨0, hu0⟩).1 (ha'_nz ⟨0, hu0⟩)
          rw [esymm_one, map_sum] at hp
          have h1 : eval a (∑ j : Fin n, pderiv (e ⟨0, hu0⟩).1 (X j : MvPolynomial (Fin n) F)) =
              1 := by
            simp [pderiv_X, Pi.single_apply]
          rw [h1] at hp
          exact one_ne_zero hp
        · -- Case `d ≥ 2`: `a' ∈ V₂(e_d^{|S|})`; IH gives `|S| ≤ d - 2`, contradicting `|S| ≥ d`.
          let fS : Fin S.card → Fin n := fun v ↦ (e v).1
          have hfS_inj : Function.Injective fS := fun v₁ v₂ h ↦ e.injective (Subtype.ext h)
          let embS : Fin S.card ↪ Fin n := ⟨fS, hfS_inj⟩
          have ha'_V2 : a' ∈ orderTwoZeroSet (esymm (Fin S.card) F d) := by
            rw [mem_orderTwoZeroSet_iff]
            refine ⟨he_eval, fun u ↦ ?_⟩
            obtain ⟨d'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
            have hpd_eq : eval a' (pderiv u (esymm (Fin S.card) F (d'' + 1))) =
                eval a (pderiv (e u).1 (esymm (Fin n) F (d'' + 1))) := by
              rw [pderiv_esymm_eq_sum_erase, pderiv_esymm_eq_sum_erase, map_sum, map_sum]
              symm
              rw [← Finset.sum_subset (s₁ := (S.erase (e u).1).powersetCard d'')
                (Finset.powersetCard_mono (Finset.erase_subset_erase _ (Finset.subset_univ S)))]
              · refine Finset.sum_bij (fun t _ ↦ t.preimage fS hfS_inj.injOn) ?_ ?_ ?_ ?_
                · intro t ht
                  rw [Finset.mem_powersetCard] at ht ⊢
                  refine ⟨fun v hv ↦ Finset.mem_erase.mpr ⟨fun hvu ↦ ?_, Finset.mem_univ v⟩, ?_⟩
                  · have hv' : fS v ∈ t := Finset.mem_preimage.mp hv
                    exact (Finset.notMem_erase (e u).1 S) (ht.1 (hvu ▸ hv'))
                  rw [← ht.2]
                  refine Finset.card_bij (fun v _ ↦ fS v)
                    (fun _ hv ↦ Finset.mem_preimage.mp hv)
                    (fun _ _ _ _ h ↦ hfS_inj h) ?_
                  intro j hjt
                  refine ⟨e.symm ⟨j, Finset.mem_of_mem_erase (ht.1 hjt)⟩, ?_, ?_⟩
                  · rw [Finset.mem_preimage]; dsimp only [fS]
                    rw [Equiv.apply_symm_apply]; exact hjt
                  · dsimp only [fS]; rw [Equiv.apply_symm_apply]
                · intro t₁ ht₁ t₂ ht₂ heq
                  ext j
                  constructor <;> intro hj
                  · have hjS := Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp ht₁).1 hj)
                    have hv : e.symm ⟨j, hjS⟩ ∈ t₁.preimage fS hfS_inj.injOn := by
                      rw [Finset.mem_preimage]; dsimp only [fS]
                      rw [Equiv.apply_symm_apply]; exact hj
                    rw [heq, Finset.mem_preimage] at hv
                    dsimp only [fS] at hv; rw [Equiv.apply_symm_apply] at hv; exact hv
                  · have hjS := Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp ht₂).1 hj)
                    have hv : e.symm ⟨j, hjS⟩ ∈ t₂.preimage fS hfS_inj.injOn := by
                      rw [Finset.mem_preimage]; dsimp only [fS]
                      rw [Equiv.apply_symm_apply]; exact hj
                    rw [← heq, Finset.mem_preimage] at hv
                    dsimp only [fS] at hv; rw [Equiv.apply_symm_apply] at hv; exact hv
                · intro s hs
                  rw [Finset.mem_powersetCard] at hs
                  refine ⟨s.map embS, ?_, ?_⟩
                  · rw [Finset.mem_powersetCard]
                    refine ⟨fun j hj ↦ ?_, by rw [Finset.card_map, hs.2]⟩
                    obtain ⟨v, hvs, rfl⟩ := Finset.mem_map.mp hj
                    have hvu : v ≠ u := (Finset.mem_erase.mp (hs.1 hvs)).1
                    exact Finset.mem_erase.mpr ⟨fun h ↦ hvu (hfS_inj h), (e v).2⟩
                  · ext v
                    rw [Finset.mem_preimage, Finset.mem_map]
                    exact ⟨fun ⟨w, hw, heq⟩ ↦ (hfS_inj heq) ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
                · intro t ht
                  have hsub := (Finset.mem_powersetCard.mp ht).1
                  simp only [map_prod, eval_X]
                  symm
                  refine Finset.prod_bij (fun v _ ↦ fS v)
                    (fun _ hv ↦ Finset.mem_preimage.mp hv)
                    (fun _ _ _ _ h ↦ hfS_inj h)
                    (fun j hjt ↦ ⟨e.symm ⟨j, Finset.mem_of_mem_erase (hsub hjt)⟩, by
                        rw [Finset.mem_preimage]; dsimp only [fS]; rw [Equiv.apply_symm_apply]
                        exact hjt,
                      by dsimp only [fS]; rw [Equiv.apply_symm_apply]⟩)
                    (fun _ _ ↦ rfl)
              · intro t ht htS
                rw [Finset.mem_powersetCard] at ht htS
                have hnot : ¬ t ⊆ S.erase (e u).1 := fun hsub ↦ htS ⟨hsub, ht.2⟩
                obtain ⟨j, hjt, hjS⟩ := Finset.not_subset.mp hnot
                have hju : j ≠ (e u).1 := (Finset.mem_erase.mp (ht.1 hjt)).1
                have hjS' : j ∉ S := fun h ↦ hjS (Finset.mem_erase.mpr ⟨hju, h⟩)
                have haj : a j = 0 := by
                  by_contra hne
                  exact hjS' (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
                simp only [map_prod, eval_X]
                exact Finset.prod_eq_zero hjt haj
            rw [hpd_eq]
            exact hpd_d (e u).1 (ha'_nz u)
          have hcard_le := ih hd2 hSgt a' ha'_V2
          have hfull : (Finset.univ.filter fun u : Fin S.card ↦ a' u ≠ 0) = Finset.univ := by
            ext u; simp [ha'_nz u]
          rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard_le
          omega
  ext a
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro ha
    have hcard := hsupp_le d hd hdn a ha
    let S := Finset.univ.filter fun i : Fin n ↦ a i ≠ 0
    have hScard : S.card ≤ d - 2 := hcard
    -- Extend `S` to a finset `I ⊇ S` of size `d - 2`.
    obtain ⟨T, hTsub, hTcard⟩ :=
      Finset.exists_subset_card_eq (s := Sᶜ) (n := (d - 2) - S.card) (by
        rw [Finset.card_compl, Fintype.card_fin]; omega)
    refine ⟨S ∪ T, ?_, fun i hi ↦ ?_⟩
    · have hdisj : Disjoint S T :=
        Finset.disjoint_left.mpr fun x hxS hxT ↦ (Finset.mem_compl.mp (hTsub hxT)) hxS
      rw [Finset.card_union_of_disjoint hdisj, hTcard]
      omega
    · by_contra hne
      exact hi (Finset.mem_union_left T (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
  · rintro ⟨I, hIcard, haI⟩
    rw [mem_orderTwoZeroSet_iff]
    have hprod0 : ∀ t : Finset (Fin n), d - 2 < t.card → ∏ j ∈ t, a j = 0 := by
      intro t ht
      have hnot : ¬ t ⊆ I := fun hsub ↦
        (not_le.mpr ht) ((Finset.card_le_card hsub).trans_eq hIcard)
      obtain ⟨j, hjt, hjI⟩ := Finset.not_subset.mp hnot
      exact Finset.prod_eq_zero hjt (haI j hjI)
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [esymm, map_sum]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      simp only [map_prod, eval_X]
      exact hprod0 t (by rw [(Finset.mem_powersetCard.mp ht).2]; omega)
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      rw [pderiv_esymm_eq_sum_erase, map_sum]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      simp only [map_prod, eval_X]
      exact hprod0 t (by rw [(Finset.mem_powersetCard.mp ht).2]; omega)

/-! ### Lucas's Theorem and Proposition 2.6 (`prop:esp_sing_lower`) -/

/-- **Lucas's Theorem** (`main.tex`, L474–480; recall from Mathlib `Choose.lucas_theorem_nat`). -/
theorem lucas_theorem_recall {p a b k : ℕ} [Fact p.Prime] (ha : a < p ^ k) (hb : b < p ^ k) :
    a.choose b ≡ ∏ i ∈ Finset.range k, (a / p ^ i % p).choose (b / p ^ i % p) [MOD p] :=
  Choose.choose_modEq_prod_range_choose_nat ha hb

/-- **Counterexample 1 to literal Proposition 2.6** (`main.tex`, L440–442):
over any field `F` (in particular of any positive characteristic `p`), at `d = 1, n = 2`,
`n - d + 1 = 2 ≡ 0 mod p^0` and `n ≥ 2d - 1`, yet `V₂(e₁²) = ∅` and
`orderTwoDim (esymm (Fin 2) F 1) = ⊥` (strictly less than `0 = d - 1`). -/
theorem esp_sing_lower_counterexample_d_eq_one {F : Type*} [Field F] :
    orderTwoZeroSet (esymm (Fin 2) F 1) = ∅ ∧
      orderTwoDim (esymm (Fin 2) F 1) = ⊥ := by
  have hpd0 : pderiv (0 : Fin 2) (esymm (Fin 2) F 1) = 1 := by
    rw [pderiv_esymm_eq_sum_erase]
    simp
  have htop : orderTwoIdeal (esymm (Fin 2) F 1) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (hpd0 ▸ pderiv_mem_orderTwoIdeal _ 0) isUnit_one
  refine ⟨?_, ?_⟩
  · rw [orderTwoZeroSet_eq_zeroLocus, htop, MvPolynomial.zeroLocus_top]; rfl
  · exact orderTwoDim_eq_bot_of_orderTwoIdeal_eq_top htop

/-- **Counterexample 2 to literal Proposition 2.6** (`main.tex`, L440–442):
at `p = 2, d = 2, n = 3`, `2 ^ ⌈log₂ 2⌉ = 2 ∣ (3 - 2 + 1) = 2` and `3 ≥ 2 · 2 - 1`, yet
`V₂(e₂³) = {0}` and `orderTwoDim (esymm (Fin 3) F 2) = 0 < 1 = d - 1`. -/
theorem esp_sing_lower_counterexample_prime_pow.{u} {F : Type u} [Field F] [CharP F 2] :
    2 ^ 1 ∣ (3 - 2 + 1) ∧ 2 * 2 - 1 ≤ 3 ∧
      orderTwoZeroSet (esymm (Fin 3) F 2) = {0} ∧
      orderTwoDim (esymm (Fin 3) F 2) = 0 := by
  have hV2 : ∀ (K : Type u) [Field K] [CharP K 2],
      orderTwoZeroSet (esymm (Fin 3) K 2) = {0} := by
    intro K _ _
    have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
    ext a
    rw [mem_orderTwoZeroSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hf0, hpd⟩
      have heq01 : a 0 = a 1 := by
        have h0 := hpd 0
        have h1 := hpd 1
        rw [eval_pderiv_esymm] at h0 h1
        have hsub : ((Finset.univ.erase (0 : Fin 3)).val.map a).esymm 1 -
            ((Finset.univ.erase (1 : Fin 3)).val.map a).esymm 1 = 0 := by rw [h0, h1, sub_self]
        rw [multiset_esymm_erase_sub_erase a (by decide : (1 : Fin 3) ≠ 0) 1] at hsub
        simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Multiset.esymm_zero, mul_one] at hsub
        exact (sub_eq_zero.mp hsub).symm
      have heq02 : a 0 = a 2 := by
        have h0 := hpd 0
        have h2' := hpd 2
        rw [eval_pderiv_esymm] at h0 h2'
        have hsub : ((Finset.univ.erase (0 : Fin 3)).val.map a).esymm 1 -
            ((Finset.univ.erase (2 : Fin 3)).val.map a).esymm 1 = 0 := by rw [h0, h2', sub_self]
        rw [multiset_esymm_erase_sub_erase a (by decide : (2 : Fin 3) ≠ 0) 1] at hsub
        simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Multiset.esymm_zero, mul_one] at hsub
        exact (sub_eq_zero.mp hsub).symm
      have hall : a = fun _ : Fin 3 ↦ a 0 := by
        funext i
        fin_cases i
        · rfl
        · exact heq01.symm
        · exact heq02.symm
      rw [hall] at hf0
      rw [← aeval_eq_eval, aeval_esymm_eq_multiset_esymm] at hf0
      have hmap : (Finset.univ : Finset (Fin 3)).val.map (fun _ ↦ a 0) =
          Multiset.replicate 3 (a 0) := by
        simp [Multiset.map_const']
      rw [hmap, multiset_esymm_replicate] at hf0
      have h3 : ((Nat.choose 3 2 : ℕ) : K) = 1 := by
        have h32 : Nat.choose 3 2 = 2 + 1 := by decide
        rw [h32, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, h2K, zero_add]
      rw [h3, one_mul] at hf0
      have ha0 : a 0 = 0 := sq_eq_zero_iff.mp hf0
      rw [hall, ha0]; rfl
    · rintro rfl
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [← aeval_eq_eval, aeval_esymm_eq_multiset_esymm]
        change ((Finset.univ : Finset (Fin 3)).val.map (fun _ ↦ (0 : K))).esymm 2 = 0
        have hmap : (Finset.univ : Finset (Fin 3)).val.map (fun _ ↦ (0 : K)) =
            Multiset.replicate 3 (0 : K) := by
          simp [Multiset.map_const']
        rw [hmap, multiset_esymm_replicate]
        simp
      · rw [eval_pderiv_esymm]
        change (((Finset.univ : Finset (Fin 3)).erase i).val.map (fun _ ↦ (0 : K))).esymm 1 = 0
        have hmap : ((Finset.univ : Finset (Fin 3)).erase i).val.map (fun _ ↦ (0 : K)) =
            Multiset.replicate 2 (0 : K) := by
          have hc : ((Finset.univ : Finset (Fin 3)).erase i).card = 2 := by simp
          rw [Multiset.map_const', ← Finset.card_def, hc]
        rw [hmap, multiset_esymm_replicate]
        simp
  refine ⟨by norm_num, by omega, hV2 F, ?_⟩
  let K := AlgebraicClosure F
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  rw [← orderTwoDim_map_eq (K := K), map_esymm, ← affineDim_orderTwoZeroSet_eq_orderTwoDim,
    hV2 K, affineDim_eq_ringKrullDim_quotient]
  have hvan : MvPolynomial.vanishingIdeal K ({(0 : Fin 3 → K)} : Set (Fin 3 → K)) =
      RingHom.ker (MvPolynomial.eval (0 : Fin 3 → K)) := by
    ext p
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker, MvPolynomial.aeval_def,
      Algebra.algebraMap_self, MvPolynomial.eval₂_id]
  rw [hvan]
  have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin 3 → K)) :=
    fun r ↦ ⟨C r, eval_C r⟩
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj),
    ringKrullDim_eq_zero_of_field]

/-- **Proposition 2.6** (`prop:esp_sing_lower`, `main.tex`, L440–499, repaired):
in characteristic `p` (prime), if `2 ≤ d`, `2 * d - 1 ≤ n`, and
`p ^ (Nat.log p d + 1) ∣ (n - d + 1)`, then `d - 1 ≤ orderTwoDim (esymm (Fin n) F d)`
(hence `orderTwoDim (esymm (Fin n) F d) = d - 1`).

Note: `Nat.log p d + 1 = ⌊log_p d⌋ + 1 = ⌈log_p(d + 1)⌉` agrees with `⌈log_p d⌉` whenever `d` is
not a power of `p`, and is required when `d = p^r` (see `esp_sing_lower_counterexample_prime_pow`).
-/
theorem orderTwoDim_esymm_ge_sub_one {F : Type*} [Field F] {p n d : ℕ}
    [hp : Fact p.Prime] [CharP F p] (hd : 2 ≤ d) (hn : 2 * d - 1 ≤ n)
    (hdvd : p ^ (Nat.log p d + 1) ∣ (n - d + 1)) :
    ((d - 1 : ℕ) : WithBot ℕ∞) ≤ orderTwoDim (esymm (Fin n) F d) := by
  let r := Nat.log p d + 1
  have hr_gt : d < p ^ r := Nat.lt_pow_succ_log_self hp.out.one_lt d
  let M := n - d + 1
  -- Lucas's theorem consequences for `M` and `M + 1`:
  have hchoose_M : ∀ i : ℕ, 1 ≤ i → i ≤ d - 1 → ((M.choose i : ℕ) : F) = 0 := by
    intro i hi1 hid
    have hi_lt : i < p ^ r := by omega
    have hmod := Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := M) (k := i) r
    have hzero : ∏ j ∈ Finset.range r, (M / p ^ j % p).choose (i / p ^ j % p) = 0 := by
      -- Since `1 ≤ i < p ^ r`, some base-`p` digit of `i` in `range r` is nonzero.
      have hex : ∃ j ∈ Finset.range r, 0 < i / p ^ j % p := by
        by_contra hall
        push Not at hall
        have hdiv : ∀ k ≤ r, p ^ k ∣ i := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            obtain ⟨q, hq⟩ := ih (by omega)
            have hdig : i / p ^ k % p = 0 :=
              Nat.eq_zero_of_le_zero (hall k (Finset.mem_range.mpr (by omega)))
            rw [hq, Nat.mul_div_cancel_left q (pow_pos hp.out.pos k)] at hdig
            obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hdig
            exact ⟨q', by rw [hq, hq', pow_succ]; ring⟩
        have hpr : p ^ r ∣ i := hdiv r le_rfl
        have hle := Nat.le_of_dvd (by omega) hpr
        omega
      obtain ⟨j, hjr, hpos⟩ := hex
      refine Finset.prod_eq_zero hjr ?_
      have hMj : M / p ^ j % p = 0 := by
        have hdiv : p ^ (j + 1) ∣ M :=
          (Nat.pow_dvd_pow p (Nat.succ_le_of_lt (Finset.mem_range.mp hjr))).trans hdvd
        obtain ⟨q, hq⟩ := hdiv
        rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos j),
          Nat.mul_mod_right]
      rw [hMj]
      exact Nat.choose_eq_zero_of_lt hpos
    rw [hzero, Nat.cast_zero, mul_zero] at hmod
    have hp_dvd : p ∣ M.choose i := by
      have hnat : M.choose i ≡ 0 [MOD p] := by
        rw [← Int.natCast_modEq_iff]
        exact hmod
      exact Nat.dvd_of_mod_eq_zero hnat
    exact (CharP.cast_eq_zero_iff F p _).mpr hp_dvd
  have hchoose_M1 : ∀ i : ℕ, 2 ≤ i → i ≤ d → (((M + 1).choose i : ℕ) : F) = 0 := by
    intro i hi2 hid
    have hi_lt : i < p ^ r := by omega
    have hmod := Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := M + 1) (k := i) r
    have hzero : ∏ j ∈ Finset.range r, ((M + 1) / p ^ j % p).choose (i / p ^ j % p) = 0 := by
      by_cases h0 : 2 ≤ i % p
      · refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < r)) ?_
        have hM1_0 : (M + 1) / p ^ 0 % p = 1 := by
          have hpM : p ∣ M := (pow_one p ▸ Nat.pow_dvd_pow p (by omega : 1 ≤ r)).trans hdvd
          obtain ⟨q, hq⟩ := hpM
          simp only [pow_zero, Nat.div_one, hq]
          rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt hp.out.one_lt]
        rw [hM1_0, pow_zero, Nat.div_one]
        exact Nat.choose_eq_zero_of_lt (by omega)
      · -- Since `i ≥ 2` and `i % p ≤ 1`, `i / p ≥ 1`, so some digit `j ∈ [1, r)` of `i` is `> 0`.
        have hdivp_pos : 0 < i / p := by
          have hdm := Nat.div_add_mod i p
          by_contra h0'
          have h00 : i / p = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0')
          rw [h00, mul_zero, zero_add] at hdm
          omega
        have hex : ∃ j ∈ Finset.range r, 1 ≤ j ∧ 0 < i / p ^ j % p := by
          by_contra hall
          push Not at hall
          have hdiv : ∀ k ≤ r, 1 ≤ k → p ^ k ∣ (i - i % p) := by
            intro k hk hk1
            induction k with
            | zero => omega
            | succ k ih =>
              cases k with
              | zero =>
                rw [pow_one]
                exact ⟨i / p, by have := Nat.div_add_mod i p; omega⟩
              | succ k =>
                obtain ⟨q, hq⟩ := ih (by omega) (by omega)
                have hdig : i / p ^ (k + 1) % p = 0 :=
                  Nat.eq_zero_of_le_zero (hall (k + 1) (Finset.mem_range.mpr (by omega)) (by omega))
                have hquot : (i - i % p) / p ^ (k + 1) = i / p ^ (k + 1) := by
                  have h1 : i = (i - i % p) + i % p := by omega
                  have h2 : p ^ (k + 1) ∣ i - i % p := ⟨q, hq⟩
                  have h3 : i % p < p ^ (k + 1) :=
                    lt_of_lt_of_le (Nat.mod_lt i hp.out.pos)
                      (by calc p = p ^ 1 := (pow_one p).symm
                        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.out.pos (by omega))
                  conv_rhs => rw [h1]
                  rw [Nat.add_div_of_dvd_right h2, Nat.div_eq_of_lt h3, add_zero]
                rw [← hquot, hq, Nat.mul_div_cancel_left q (pow_pos hp.out.pos (k + 1))] at hdig
                obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hdig
                exact ⟨q', by rw [hq, hq', pow_succ]; ring⟩
          have hpr : p ^ r ∣ (i - i % p) := hdiv r le_rfl (by omega)
          have hpos_sub : 0 < i - i % p := by omega
          have hle := Nat.le_of_dvd hpos_sub hpr
          omega
        obtain ⟨j, hjr, hj1, hpos⟩ := hex
        refine Finset.prod_eq_zero hjr ?_
        have hM1j : (M + 1) / p ^ j % p = 0 := by
          have hdiv : p ^ (j + 1) ∣ M :=
            (Nat.pow_dvd_pow p (Nat.succ_le_of_lt (Finset.mem_range.mp hjr))).trans hdvd
          have hdivj : p ^ j ∣ M := (Nat.pow_dvd_pow p (Nat.le_succ j)).trans hdiv
          have h1lt : 1 < p ^ j := one_lt_pow₀ hp.out.one_lt (by omega)
          rw [Nat.add_div_of_dvd_right hdivj, Nat.div_eq_of_lt h1lt, add_zero]
          obtain ⟨q, hq⟩ := hdiv
          rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos j),
            Nat.mul_mod_right]
        rw [hM1j]
        exact Nat.choose_eq_zero_of_lt hpos
    rw [hzero, Nat.cast_zero, mul_zero] at hmod
    have hp_dvd : p ∣ (M + 1).choose i := by
      have hnat : (M + 1).choose i ≡ 0 [MOD p] := by
        rw [← Int.natCast_modEq_iff]
        exact hmod
      exact Nat.dvd_of_mod_eq_zero hnat
    exact (CharP.cast_eq_zero_iff F p _).mpr hp_dvd
  -- Map `F[x₀,…,x_{n-1}] →+* F[y₀,…,y_{d-2}]`: `x_i ↦ y_i` (`i < d - 2`) and `y_{d-2}` otherwise.
  let φ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin (d - 1)) F :=
    (MvPolynomial.aeval fun i : Fin n ↦
      if h : i.val < d - 2 then (X ⟨i.val, by omega⟩ : MvPolynomial (Fin (d - 1)) F)
      else X ⟨d - 2, by omega⟩).toRingHom
  have hsurj : Function.Surjective φ := by
    intro q
    refine ⟨MvPolynomial.rename (fun j : Fin (d - 1) ↦ ⟨j.val, by omega⟩) q, ?_⟩
    change aeval _ (MvPolynomial.rename _ q) = q
    rw [aeval_rename]
    have hfun : ((fun i : Fin n ↦
        if h : i.val < d - 2 then (X ⟨i.val, by omega⟩ : MvPolynomial (Fin (d - 1)) F)
        else X ⟨d - 2, by omega⟩) ∘ fun j : Fin (d - 1) ↦ ⟨j.val, by omega⟩) = X := by
      funext j
      dsimp
      split_ifs with hj
      · rfl
      · congr 1; apply Fin.ext; dsimp; omega
    rw [hfun, aeval_X_left, AlgHom.id_apply]
  -- Show `orderTwoIdeal (esymm (Fin n) F d) ≤ RingHom.ker φ`.
  let y : Fin n → MvPolynomial (Fin (d - 1)) F := fun i ↦
    if h : i.val < d - 2 then X ⟨i.val, by omega⟩ else X ⟨d - 2, by omega⟩
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < d - 2
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ¬ i.val < d - 2
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro i hiA hiB
    exact (Finset.mem_filter.mp hiB).2 (Finset.mem_filter.mp hiA).2
  have hAB_union : A ∪ B = Finset.univ := by
    ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hA_card : A.card = d - 2 := by
    let embA : Fin (d - 2) ↪ Fin n :=
      ⟨fun j : Fin (d - 2) ↦ (⟨j.val, by omega⟩ : Fin n),
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have heq : A = (Finset.univ : Finset (Fin (d - 2))).map embA := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hB_card : B.card = M + 1 := by
    have hsum := Finset.card_union_of_disjoint hAB_disj
    rw [hAB_union, Finset.card_univ, Fintype.card_fin, hA_card] at hsum
    omega
  have hB_map : B.val.map y = Multiset.replicate (M + 1) (X ⟨d - 2, by omega⟩) := by
    have hconst : B.val.map y = B.val.map (fun _ ↦ X ⟨d - 2, by omega⟩) :=
      Multiset.map_congr rfl fun i hi ↦ by simp [y, (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2]
    rw [hconst, Multiset.map_const', ← Finset.card_def, hB_card]
  have hker : orderTwoIdeal (esymm (Fin n) F d) ≤ RingHom.ker φ := by
    rw [orderTwoIdeal_le_iff]
    refine ⟨?_, fun k ↦ ?_⟩
    · rw [RingHom.mem_ker]
      change aeval y (esymm (Fin n) F d) = 0
      rw [aeval_esymm_eq_multiset_esymm, ← hAB_union, finset_union_val_of_disjoint hAB_disj,
        Multiset.map_add, multiset_esymm_add, hB_map]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjd : d - 2 < j
      · have h0 : (A.val.map y).esymm j = 0 :=
          Multiset.esymm_of_card_lt
            (by rw [Multiset.card_map, ← Finset.card_def, hA_card]; exact hjd)
        rw [h0, zero_mul]
      · rw [multiset_esymm_replicate]
        have hch : (((M + 1).choose (d - j) : ℕ) : MvPolynomial (Fin (d - 1)) F) = 0 := by
          rw [← map_natCast C, hchoose_M1 (d - j) (by omega) (by omega), map_zero]
        rw [hch, zero_mul, mul_zero]
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      rw [RingHom.mem_ker]
      change aeval y (pderiv k (esymm (Fin n) F (d' + 1))) = 0
      have hpd_aeval : aeval y (pderiv k (esymm (Fin n) F (d' + 1))) =
          ((Finset.univ.erase k).val.map y).esymm d' := by
        rw [pderiv_esymm_eq_sum_erase, map_sum, Finset.esymm_map_val]
        refine Finset.sum_congr rfl fun t _ ↦ by simp [map_prod]
      rw [hpd_aeval]
      by_cases hkA : k ∈ A
      · have hd'2 : 2 ≤ d' := by
          have hklt : k.val < d'.succ - 2 := (Finset.mem_filter.mp hkA).2
          omega
        have hsplit : Finset.univ.erase k = A.erase k ∪ B := by
          rw [← hAB_union, Finset.erase_union_distrib,
            Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hAB_disj hkA)]
        rw [hsplit, finset_union_val_of_disjoint (hAB_disj.mono_left (Finset.erase_subset k A)),
          Multiset.map_add, multiset_esymm_add, hB_map]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_le : j ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hAk_card : (A.erase k).card = d' - 2 := by
          rw [Finset.card_erase_of_mem hkA, hA_card]; omega
        by_cases hjd : d' - 2 < j
        · have h0 : ((A.erase k).val.map y).esymm j = 0 :=
            Multiset.esymm_of_card_lt
              (by rw [Multiset.card_map, ← Finset.card_def, hAk_card]; exact hjd)
          rw [h0, zero_mul]
        · rw [multiset_esymm_replicate]
          have hch : (((M + 1).choose (d' - j) : ℕ) : MvPolynomial (Fin (d' + 1 - 1)) F) = 0 := by
            rw [← map_natCast C, hchoose_M1 (d' - j) (by omega) (by omega), map_zero]
          rw [hch, zero_mul, mul_zero]
      · have hkB : k ∈ B := by
          have hkU : k ∈ A ∪ B := by rw [hAB_union]; exact Finset.mem_univ k
          exact (Finset.mem_union.mp hkU).resolve_left hkA
        have hsplit : Finset.univ.erase k = A ∪ B.erase k := by
          rw [← hAB_union, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hkA]
        have hBk_card : (B.erase k).card = M := by
          rw [Finset.card_erase_of_mem hkB, hB_card, Nat.add_sub_cancel]
        have hBk_map : (B.erase k).val.map y = Multiset.replicate M (X ⟨d' + 1 - 2, by omega⟩) := by
          have hconst : (B.erase k).val.map y =
              (B.erase k).val.map (fun _ ↦ X ⟨d' + 1 - 2, by omega⟩) :=
            Multiset.map_congr rfl fun i hi ↦ by
              have hni : ¬ i.val < d'.succ - 2 :=
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_val.mp hi))).2
              simp only [y, hni, ↓reduceDIte]
          rw [hconst, Multiset.map_const', ← Finset.card_def, hBk_card]
        rw [hsplit, finset_union_val_of_disjoint (hAB_disj.mono_right (Finset.erase_subset k B)),
          Multiset.map_add, multiset_esymm_add, hBk_map]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_le : j ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjd : d' - 1 < j
        · have h0 : (A.val.map y).esymm j = 0 :=
            Multiset.esymm_of_card_lt
              (by rw [Multiset.card_map, ← Finset.card_def, hA_card]; omega)
          rw [h0, zero_mul]
        · rw [multiset_esymm_replicate]
          have hch : ((M.choose (d' - j) : ℕ) : MvPolynomial (Fin (d' + 1 - 1)) F) = 0 := by
            rw [← map_natCast C, hchoose_M (d' - j) (by omega) (by omega), map_zero]
          rw [hch, zero_mul, mul_zero]
  exact natCast_le_ringKrullDim_quotient_of_surjective φ hsurj hker

end Papers.arxiv_2509_05009

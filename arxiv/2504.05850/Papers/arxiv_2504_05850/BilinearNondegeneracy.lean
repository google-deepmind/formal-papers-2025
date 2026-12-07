module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.BilinearPositivity

/-!
# Nondegeneracy of the Spin-Partition Bilinear Forms

Proves the three bilinear-form nondegeneracy lemmas of `arXiv:2504.05850v2`:
* Lemma `lemnondeg1` (`gft2.tex:491`): $\langle \cdot, \cdot \rangle_0$ is nondegenerate over
  $\mathbb{Q}(D)$ (and strictly positive definite on $\mathbb{R}^D$ when $2 + |I|/2 \le D$).
* Lemma `lemnondeg2` (`gft2.tex:619`): $\langle \cdot, \cdot \rangle_1$ is nondegenerate over
  $\mathbb{Q}(D)$ (and strictly positive definite on $\mathbb{R}^D$ when $2 + |I|/2 \le D$).
* Three-point nondegeneracy lemma (`gft2.tex:751`): $\langle \cdot, \cdot \rangle_2$ is
  nondegenerate over $\mathbb{Q}(D, z, \bar z)$ (and strictly positive definite when
  $2 + |I|/2 \le D$ and $\mathrm{Im}\, z \neq 0$).

## Main declarations

* `pairTensor2_linearIndependent`, `evalPairBilinMatrix2_posDef`, `evalPairBilinMatrix2Real_posDef`,
  `evalPairBilinForm2_nondegenerate`, `evalPairBilinForm2Real_nondegenerate`.
* `evalPairBilinMatrix1_posDef`, `evalPairBilinForm1_nondegenerate`,
  `evalPairBilinMatrix0_posDef`, `evalPairBilinForm0_nondegenerate`.
* `pairBilinMatrix0_det_ne_zero`, `pairBilinForm0_nondegenerate`.
* `pairBilinMatrix1_det_ne_zero`, `pairBilinForm1_nondegenerate`.
* `pairBilinMatrix2_det_ne_zero`, `pairBilinForm2_nondegenerate`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Lemma
`\label{lemnondeg1}` (lines 491--500), Lemma `\label{lemnondeg2}` (lines 619--636), and the
three-point nondegeneracy lemma (lines 751--758).
-/

@[expose] public section

namespace Papers.arxiv_2504_05850

open scoped Matrix ComplexOrder

section PositivityAndUpperHalfPlane

variable {I : Type*}

private theorem pairTensor2_mulVec_injective (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) {z : ℂ} (hz : z.im ≠ 0) :
    Function.Injective (pairTensorMatrix2 I (by omega : 2 ≤ D) z).mulVec := by
  classical
  have hD2 : 2 ≤ D := by omega
  let e0 : Fin D := ⟨0, by omega⟩
  let e1 : Fin D := ⟨1, by omega⟩
  let v : Fin 2 → EuclideanSpace ℂ (Fin D) := ![z1Vec D hD2, z2Vec D hD2 z]
  have him : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  let u : Fin 2 → Fin D → ℂ := fun b μ =>
    if b = 0 then
      if μ = e0 then 1 else if μ = e1 then -(z.re : ℂ) / (z.im : ℂ) else 0
    else
      if μ = e1 then 1 / (z.im : ℂ) else 0
  have hdual : ∀ a b : Fin 2, (∑ μ : Fin D, v a μ * u b μ) = if a = b then 1 else 0 := by
    intro a b
    have h01 : e0 ≠ e1 := Fin.ne_of_val_ne (by simp [e0, e1])
    have h10 : e1 ≠ e0 := h01.symm
    fin_cases a <;> fin_cases b
    · change (∑ μ : Fin D, z1Vec D hD2 μ *
          (if μ = e0 then 1 else if μ = e1 then -(z.re : ℂ) / (z.im : ℂ) else 0)) = 1
      rw [Finset.sum_eq_single e0]
      · simp [z1Vec_apply, e0]
      · intro μ _ hμ
        simp [z1Vec_apply, e0, hμ]
      · simp
    · change (∑ μ : Fin D, z1Vec D hD2 μ * (if μ = e1 then 1 / (z.im : ℂ) else 0)) = 0
      rw [Finset.sum_eq_single e0]
      · simp [z1Vec_apply, e0, h01]
      · intro μ _ hμ
        simp [z1Vec_apply, e0, hμ]
      · simp
    · change (∑ μ : Fin D, z2Vec D hD2 z μ *
          (if μ = e0 then 1 else if μ = e1 then -(z.re : ℂ) / (z.im : ℂ) else 0)) = 0
      simp only [z2Vec_apply]
      change (∑ μ : Fin D,
          ((if μ = e0 then (z.re : ℂ) else 0) + (if μ = e1 then (z.im : ℂ) else 0)) *
          (if μ = e0 then 1 else if μ = e1 then -(z.re : ℂ) / (z.im : ℂ) else 0)) = 0
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e0)]
      have h1mem : e1 ∈ Finset.univ.erase e0 :=
        Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩
      rw [← Finset.sum_erase_add _ _ h1mem]
      have hrest : (∑ μ ∈ (Finset.univ.erase e0).erase e1,
          ((if μ = e0 then (z.re : ℂ) else 0) + (if μ = e1 then (z.im : ℂ) else 0)) *
          (if μ = e0 then 1 else if μ = e1 then -(z.re : ℂ) / (z.im : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun μ hμ => ?_
        have hμ1 : μ ≠ e1 := (Finset.mem_erase.mp hμ).1
        have hμ0 : μ ≠ e0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
        simp [hμ0, hμ1]
      simp only [hrest, zero_add, ↓reduceIte, h10, h01, add_zero]
      field_simp [him]
      ring
    · change (∑ μ : Fin D, z2Vec D hD2 z μ * (if μ = e1 then 1 / (z.im : ℂ) else 0)) = 1
      rw [Finset.sum_eq_single e1]
      · simp [z2Vec_apply, e0, e1, h10, him]
      · intro μ _ hμ
        simp [hμ]
      · simp
  intro c₁ c₂ hc_eq
  suffices hzero : c₁ - c₂ = 0 from sub_eq_zero.mp hzero
  set c := c₁ - c₂
  have hc : (pairTensorMatrix2 I (by omega : 2 ≤ D) z).mulVec c = 0 := by
    rw [Matrix.mulVec_sub, hc_eq, sub_self]
  have hc_eval : ∀ α : I → Fin D, (∑ π : PairPartition2 I, c π * pairTensor2 ℂ v π α) = 0 := by
    intro α
    have hrow := congr_fun hc α
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hrow
  have hclaim : ∀ n : ℕ, ∀ π₀ : PairPartition2 I,
      Fintype.card I - pairCount π₀.pair = n → c π₀ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro π₀ hn
      have hgt : ∀ π : PairPartition2 I, pairCount π₀.pair < pairCount π.pair → c π = 0 := by
        intro π hlt
        have hle : pairCount π.pair ≤ Fintype.card I := by
          have := two_mul_pairCount_eq_card_ne π.involutive
          have hsub : (Finset.univ.filter fun x => π.pair x ≠ x).card ≤ Fintype.card I :=
            Finset.card_filter_le _ _
          omega
        exact ih (Fintype.card I - pairCount π.pair) (by omega) π rfl
      set σ := π₀.pair
      set hσ := π₀.involutive
      set k := pairCount σ
      have hk_le : 2 * k ≤ Fintype.card I := by
        rw [two_mul_pairCount_eq_card_ne hσ]
        exact Finset.card_filter_le _ _
      have hkD : 2 + k ≤ D := by omega
      let fI := Fintype.equivFin I
      let rep : I → I := fun x => if (fI x).1 < (fI (σ x)).1 then x else σ x
      have hrep_props : ∀ x : I, σ x ≠ x →
          rep (σ x) = rep x ∧ (rep x = x ∨ rep x = σ x) ∧ σ (rep x) ≠ rep x ∧
            rep (rep x) = rep x ∧ (fI (rep x)).1 < (fI (σ (rep x))).1 := by
        intro x hx
        have hne : (fI x).1 ≠ (fI (σ x)).1 := fun h => hx.symm (fI.injective (Fin.ext h))
        rcases lt_trichotomy (fI x).1 (fI (σ x)).1 with hlt | heq | hlt
        · have hnot : ¬ (fI (σ x)).1 < (fI x).1 := by omega
          have hr1 : rep x = x := ite_eq_left hlt
          have hr2 : rep (σ x) = x := by
            dsimp only [rep]
            rw [hσ x]
            exact ite_eq_right hnot
          exact ⟨hr2.trans hr1.symm, Or.inl hr1, by rwa [hr1],
            by rw [hr1]; exact hr1, by rwa [hr1]⟩
        · exact False.elim (hne heq)
        · have hnot : ¬ (fI x).1 < (fI (σ x)).1 := by omega
          have hr1 : rep x = σ x := ite_eq_right hnot
          have hr2 : rep (σ x) = σ x := by
            dsimp only [rep]
            rw [hσ x]
            exact ite_eq_left hlt
          exact ⟨hr2.trans hr1.symm, Or.inr hr1,
            by rw [hr1, hσ x]; exact hx.symm,
            by rw [hr1, hr2],
            by rw [hr1, hσ x]; exact hlt⟩
      let S : Finset I := Finset.univ.filter fun x => σ x ≠ x
      let R : Finset I := S.image rep
      have hR_mem : ∀ r ∈ R, r ∈ S ∧ rep r = r ∧ (fI r).1 < (fI (σ r)).1 := by
        intro r hr
        rw [Finset.mem_image] at hr
        rcases hr with ⟨x, hx, rfl⟩
        have hxS : σ x ≠ x := (Finset.mem_filter.mp hx).2
        rcases hrep_props x hxS with ⟨_, _, hsne, hrr, hlt⟩
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsne⟩, hrr, hlt⟩
      have hSunion : S = R ∪ R.image σ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, R]
        constructor
        · intro hx
          have hxS : σ x ≠ x := (Finset.mem_filter.mp hx).2
          rcases (hrep_props x hxS).2.1 with hrx | hrx
          · left
            exact ⟨x, hx, hrx⟩
          · right
            refine ⟨rep x, ⟨x, hx, rfl⟩, ?_⟩
            rw [hrx, hσ x]
        · rintro (⟨y, hy, rfl⟩ | ⟨r, ⟨y, hy, rfl⟩, rfl⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hrep_props y (Finset.mem_filter.mp hy).2).2.2.1⟩
          · have hyS : σ y ≠ y := (Finset.mem_filter.mp hy).2
            have hsne : σ (σ (rep y)) ≠ σ (rep y) := by
              rw [hσ (rep y)]
              exact (hrep_props y hyS).2.2.1.symm
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsne⟩
      have hRdisj : Disjoint R (R.image σ) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        rw [Finset.mem_image] at hr2
        rcases hr2 with ⟨r', hr', rfl⟩
        have hlt1 := (hR_mem (σ r') hr1).2.2
        have hlt2 := (hR_mem r' hr').2.2
        rw [hσ r'] at hlt1
        omega
      have hRcard : R.card = k := by
        have hScard : S.card = R.card + (R.image σ).card := by
          rw [hSunion, Finset.card_union_of_disjoint hRdisj]
        have himg_card : (R.image σ).card = R.card :=
          Finset.card_image_of_injective R σ.injective
        have h2k : 2 * k = S.card := two_mul_pairCount_eq_card_ne hσ
        omega
      let eR : R ≃ Fin k := R.equivFinOfCardEq hRcard
      let Sfix := {x : I // σ x = x}
      let mkAlpha : (Sfix → Fin 2) → (I → Fin D) := fun β x =>
        if hx : σ x = x then ⟨(β ⟨x, hx⟩).1, by omega⟩
        else ⟨2 + (eR ⟨rep x, Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩⟩).1, by omega⟩
      have hmkAlpha_fix : ∀ (β : Sfix → Fin 2) (x : Sfix),
          mkAlpha β x.1 = ⟨(β x).1, by omega⟩ := by
        intro β x
        simp [mkAlpha, x.2]
      have hmkAlpha_ne : ∀ (β : Sfix → Fin 2) (x : I) (hx : σ x ≠ x),
          2 ≤ (mkAlpha β x).1 := by
        intro β x hx
        simp [mkAlpha, hx]
      have hmkAlpha_eq_iff : ∀ (β : Sfix → Fin 2) (x y : I) (hx : σ x ≠ x),
          mkAlpha β y = mkAlpha β x ↔ y = x ∨ y = σ x := by
        intro β x y hx
        by_cases hy : σ y = y
        · constructor
          · intro heq
            have hlt1 : (mkAlpha β y).1 < 2 := by
              dsimp only [mkAlpha]
              rw [dite_eq_left hy]
              exact (β ⟨y, hy⟩).2
            have hge2 : 2 ≤ (mkAlpha β x).1 := hmkAlpha_ne β x hx
            exact False.elim (by rw [heq] at hlt1; omega)
          · rintro (rfl | rfl)
            · exact False.elim (hx hy)
            · exact False.elim (hx (by rw [← hy, hσ x]))
        · dsimp only [mkAlpha]
          rw [dite_eq_right hy, dite_eq_right hx]
          simp only [Fin.ext_iff, Nat.add_left_cancel_iff]
          rw [Fin.ext_iff.symm, eR.apply_eq_iff_eq, Subtype.ext_iff]
          constructor
          · intro hrep
            rcases (hrep_props x hx).2.1 with hrx | hrx <;>
              rcases (hrep_props y hy).2.1 with hry | hry
            · exact Or.inl (hry.symm.trans (hrep.trans hrx))
            · have := congrArg σ (hry.symm.trans (hrep.trans hrx))
              rw [hσ y] at this
              exact Or.inr this
            · exact Or.inr (hry.symm.trans (hrep.trans hrx))
            · have := congrArg σ (hry.symm.trans (hrep.trans hrx))
              rw [hσ y, hσ x] at this
              exact Or.inl this
          · rintro (rfl | rfl)
            · rfl
            · exact (hrep_props x hx).1
      have hzero_other : ∀ (β : Sfix → Fin 2) (π : PairPartition2 I),
          π.pair ≠ σ → c π * pairTensor2 ℂ v π (mkAlpha β) = 0 := by
        intro β π hne_pair
        by_cases hgt_k : k < pairCount π.pair
        · rw [hgt π hgt_k, zero_mul]
        · have hle_k : pairCount π.pair ≤ pairCount σ := by omega
          have hex : ∃ x₀ : I, σ x₀ ≠ x₀ ∧ π.pair x₀ ≠ σ x₀ := by
            by_contra hall
            push Not at hall
            have hsub : (Finset.univ.filter fun x => σ x ≠ x) ⊂
                Finset.univ.filter fun x => π.pair x ≠ x := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun x hx => ?_, fun heq => hne_pair (Equiv.ext fun x => ?_)⟩
              · rw [Finset.mem_filter] at hx ⊢
                exact ⟨Finset.mem_univ _, fun hp => hx.2 (by rw [← hall x hx.2, hp])⟩
              · by_cases hx : σ x = x
                · have hx' : x ∉ Finset.univ.filter fun y => π.pair y ≠ y := by
                    rw [← heq]
                    simp [hx]
                  rw [Finset.mem_filter, not_and, not_ne_iff] at hx'
                  rw [hx, hx' (Finset.mem_univ _)]
                · exact hall x hx
            have hcard_lt := Finset.card_lt_card hsub
            rw [← two_mul_pairCount_eq_card_ne hσ,
              ← two_mul_pairCount_eq_card_ne π.involutive] at hcard_lt
            dsimp only [σ] at hle_k
            omega
          rcases hex with ⟨x₀, hx₀_ne, hpi_ne⟩
          by_cases hpi_fix : π.pair x₀ = x₀
          · have hzero_t : pairTensor2 ℂ v π (mkAlpha β) = 0 := by
              classical
              rw [pairTensor2_def]
              have hprod0 : (@Finset.prod I ℂ _
                  (@Finset.filter I (fun x => π.pair x = x) (by classical infer_instance)
                    Finset.univ)
                  (fun x => by
                    classical
                    exact if hx : π.pair x = x then v (fixedSlot π ⟨x, hx⟩) (mkAlpha β x) else 1)) =
                  0 := by
                refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi_fix⟩) ?_
                dsimp only
                rw [dite_eq_left hpi_fix]
                have hge2 : 2 ≤ (mkAlpha β x₀).1 := hmkAlpha_ne β x₀ hx₀_ne
                have hne0 : mkAlpha β x₀ ≠ e0 := Fin.ne_of_val_ne (by dsimp [e0]; omega)
                have hne1 : mkAlpha β x₀ ≠ e1 := Fin.ne_of_val_ne (by dsimp [e1]; omega)
                match fixedSlot π ⟨x₀, hpi_fix⟩ with
                | ⟨0, _⟩ =>
                  simp [v, z1Vec_apply, e0, hne0]
                | ⟨1, _⟩ =>
                  simp [v, z2Vec_apply, e0, e1, hne0, hne1]
              rw [hprod0, mul_zero]
            rw [hzero_t, mul_zero]
          · have hne_alpha : mkAlpha β (π.pair x₀) ≠ mkAlpha β x₀ := by
              rw [ne_eq, hmkAlpha_eq_iff β x₀ (π.pair x₀) hx₀_ne]
              rintro (h1 | h2)
              · exact hpi_fix h1
              · exact hpi_ne h2
            have hzero_t : pairTensor2 ℂ v π (mkAlpha β) = 0 := by
              rw [pairTensor2_def, pairTensor_eq_ite, ite_eq_right (fun h => hne_alpha (h x₀)),
                zero_mul]
            rw [hzero_t, mul_zero]
      have hterm_same : ∀ (β : Sfix → Fin 2) (π : PairPartition2 I) (hp : π.pair = σ),
          pairTensor2 ℂ v π (mkAlpha β) =
            ∏ x : Sfix, v (fixedSlot π ⟨x.1, by rw [hp]; exact x.2⟩) ⟨(β x).1, by omega⟩ := by
        intro β π hp
        classical
        rw [pairTensor2_def, pairTensor_eq_ite]
        have hall_eq : ∀ x, mkAlpha β (π.pair x) = mkAlpha β x := by
          intro x
          rw [hp]
          by_cases hx : σ x = x
          · rw [hx]
          · exact (hmkAlpha_eq_iff β x (σ x) hx).mpr (Or.inr rfl)
        rw [ite_eq_left hall_eq, one_mul]
        refine Finset.prod_bij
          (fun x hx => ⟨x, by rw [← hp]; exact (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hp]; exact x.2⟩, rfl⟩)
          (fun x hx => ?_)
        have hfx : π.pair x = x := (Finset.mem_filter.mp hx).2
        dsimp only
        rw [dite_eq_left hfx]
        have hsx : σ x = x := by rw [← hp]; exact hfx
        rw [hmkAlpha_fix β ⟨x, hsx⟩]
      have htotal :
          (∑ β : Sfix → Fin 2,
            (∏ x : Sfix, u (fixedSlot π₀ x) ⟨(β x).1, by omega⟩) *
              (∑ π : PairPartition2 I, c π * pairTensor2 ℂ v π (mkAlpha β))) = 0 := by
        refine Finset.sum_eq_zero fun β _ => ?_
        rw [hc_eval (mkAlpha β), mul_zero]
      have hswap :
          (∑ β : Sfix → Fin 2,
            (∏ x : Sfix, u (fixedSlot π₀ x) ⟨(β x).1, by omega⟩) *
              (∑ π : PairPartition2 I, c π * pairTensor2 ℂ v π (mkAlpha β))) =
          ∑ π : PairPartition2 I,
            if hp : π.pair = σ then
              c π * ∏ x : Sfix,
                (∑ b : Fin 2,
                  u (fixedSlot π₀ x) ⟨b.1, by omega⟩ *
                  v (fixedSlot π ⟨x.1, by rw [hp]; exact x.2⟩) ⟨b.1, by omega⟩)
            else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        by_cases hp : π.pair = σ
        · rw [dite_eq_left hp]
          simp_rw [hterm_same _ π hp]
          have hpull :
              (∑ β : Sfix → Fin 2,
                (∏ x : Sfix, u (fixedSlot π₀ x) ⟨(β x).1, by omega⟩) *
                  (c π * ∏ x : Sfix,
                    v (fixedSlot π ⟨x.1, by rw [hp]; exact x.2⟩) ⟨(β x).1, by omega⟩)) =
              c π * ∑ β : Sfix → Fin 2,
                ∏ x : Sfix,
                  (u (fixedSlot π₀ x) ⟨(β x).1, by omega⟩ *
                    v (fixedSlot π ⟨x.1, by rw [hp]; exact x.2⟩) ⟨(β x).1, by omega⟩) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.prod_mul_distrib]
            ring
          rw [hpull]
          congr 1
          exact (Fintype.prod_sum (fun (x : Sfix) (b : Fin 2) =>
            u (fixedSlot π₀ x) ⟨b.1, by omega⟩ *
              v (fixedSlot π ⟨x.1, by rw [hp]; exact x.2⟩) ⟨b.1, by omega⟩)).symm
        · rw [dite_eq_right hp]
          refine Finset.sum_eq_zero fun β _ => ?_
          rw [hzero_other β π hp, mul_zero]
      rw [hswap] at htotal
      have htwo_sum : ∀ a b : Fin 2,
          (∑ j : Fin 2, u b ⟨j.1, by omega⟩ * v a ⟨j.1, by omega⟩) = if a = b then 1 else 0 := by
        intro a b
        have h01 : e0 ≠ e1 := Fin.ne_of_val_ne (by simp [e0, e1])
        have h10 : e1 ≠ e0 := h01.symm
        have hd := hdual a b
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e0)] at hd
        have h1mem : e1 ∈ Finset.univ.erase e0 := Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩
        rw [← Finset.sum_erase_add _ _ h1mem] at hd
        have hrest0 : (∑ μ ∈ (Finset.univ.erase e0).erase e1, v a μ * u b μ) = 0 := by
          refine Finset.sum_eq_zero fun μ hμ => ?_
          have hμ1 : μ ≠ e1 := (Finset.mem_erase.mp hμ).1
          have hμ0 : μ ≠ e0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
          fin_cases b <;> simp [u, hμ0, hμ1]
        rw [hrest0, zero_add] at hd
        rw [Fin.sum_univ_two]
        change u b e0 * v a e0 + u b e1 * v a e1 = if a = b then 1 else 0
        rw [← hd]
        ring
      have hsingle :
          (∑ π : PairPartition2 I,
            if hp : π.pair = σ then
              c π * ∏ x : Sfix,
                (∑ b : Fin 2,
                  u (fixedSlot π₀ x) ⟨b.1, by omega⟩ *
                  v (fixedSlot π ⟨x.1, by rw [hp]; exact x.2⟩) ⟨b.1, by omega⟩)
            else 0) = c π₀ := by
        rw [Finset.sum_eq_single π₀]
        · dsimp only
          rw [dite_eq_left rfl]
          have hprod1 :
              (∏ x : Sfix,
                (∑ b : Fin 2,
                  u (fixedSlot π₀ x) ⟨b.1, by omega⟩ *
                  v (fixedSlot π₀ x) ⟨b.1, by omega⟩)) = 1 := by
            refine Finset.prod_eq_one fun x _ => ?_
            rw [htwo_sum, ite_eq_left rfl]
          rw [hprod1, mul_one]
        · intro π _ hne
          dsimp only
          by_cases hp : π.pair = σ
          · rw [dite_eq_left hp]
            have hslot_ne :
                ∃ x : Sfix, fixedSlot π ⟨x.1, by rw [hp]; exact x.2⟩ ≠ fixedSlot π₀ x := by
              by_contra hall
              push Not at hall
              apply hne
              refine PairPartition2.ext hp (funext fun x => ?_)
              by_cases hx : σ x = x
              · have hs1 : π.slot x = some (fixedSlot π ⟨x, by rw [hp]; exact hx⟩) := by
                  rw [fixedSlot_def, Option.some_get]
                have hs0 : π₀.slot x = some (fixedSlot π₀ ⟨x, hx⟩) := by
                  rw [fixedSlot_def, Option.some_get]
                rw [hs1, hs0, hall ⟨x, hx⟩]
              · have h1 : π.slot x = none := (π.slot_eq_none_iff x).mpr (by rwa [hp])
                have h0 : π₀.slot x = none := (π₀.slot_eq_none_iff x).mpr hx
                rw [h1, h0]
            rcases hslot_ne with ⟨x, hne_x⟩
            have hfac0 :
                (∑ b : Fin 2,
                  u (fixedSlot π₀ x) ⟨b.1, by omega⟩ *
                  v (fixedSlot π ⟨x.1, by rw [hp]; exact x.2⟩) ⟨b.1, by omega⟩) = 0 := by
              rw [htwo_sum, ite_eq_right hne_x]
            rw [Finset.prod_eq_zero (Finset.mem_univ x) hfac0, mul_zero]
          · rw [dite_eq_right hp]
        · exact fun hnot => False.elim (hnot (Finset.mem_univ _))
      rw [hsingle] at htotal
      exact htotal
  ext π
  exact hclaim (Fintype.card I - pairCount π.pair) π rfl

/-- Linear independence over `ℂ` of the index-labeled pair tensors
`pairTensor2 ℂ ![z1Vec D hD, z2Vec D hD z] π` whenever `2 + Fintype.card I / 2 ≤ D` and
`z.im ≠ 0`. -/
theorem pairTensor2_linearIndependent (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) {z : ℂ} (hz : z.im ≠ 0) :
    LinearIndependent ℂ
      (fun π : PairPartition2 I => fun α : I → Fin D =>
        pairTensor2 ℂ ![z1Vec D (by omega), z2Vec D (by omega) z] π α) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hinj := pairTensor2_mulVec_injective I hD hz
  have hzero : (pairTensorMatrix2 I (by omega : 2 ≤ D) z).mulVec c = 0 := by
    ext α
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hc α
  exact congr_fun (hinj (hzero.trans (Matrix.mulVec_zero _).symm))

private theorem toBilin'_nondegenerate_of_det_ne_zero {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι K} (hdet : M.det ≠ 0) :
    (Matrix.toBilin' M).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hmul : M.transpose *ᵥ x = 0 := by
      ext i
      have h := hx (Pi.single i 1)
      rw [Matrix.toBilin'_apply', Matrix.mulVec_single_one] at h
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h
    have hdetT : M.transpose.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hdet
    exact Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
  · have hmul : M *ᵥ y = 0 := by
      ext i
      have h := hy (Pi.single i 1)
      rw [Matrix.toBilin'_apply', single_dotProduct, one_mul] at h
      exact h
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet hmul

private theorem det_ne_zero_of_posDef {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) : M.det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

/-- `evalPairBilinMatrix2 I (D : ℂ) z` is positive definite whenever
`2 + Fintype.card I / 2 ≤ D` and `z.im ≠ 0` (in particular for `0 < z.im`). -/
theorem evalPairBilinMatrix2_posDef (I : Type*) [Fintype I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) {z : ℂ} (hz : z.im ≠ 0) :
    (evalPairBilinMatrix2 I (D : ℂ) z).PosDef := by
  classical
  rw [evalPairBilinMatrix2_eq_conjTranspose_mul_self I (by omega : 2 ≤ D) z]
  exact Matrix.PosDef.conjTranspose_mul_self (pairTensorMatrix2 I (by omega : 2 ≤ D) z)
    (pairTensor2_mulVec_injective I hD hz)

/-- `evalPairBilinMatrix2Real I D z` is real positive definite whenever
`2 + Fintype.card I / 2 ≤ D` and `z.im ≠ 0` (in particular for `0 < z.im`). -/
theorem evalPairBilinMatrix2Real_posDef (I : Type*) [Fintype I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) {z : ℂ} (hz : z.im ≠ 0) :
    (evalPairBilinMatrix2Real I D z).PosDef := by
  have hC := evalPairBilinMatrix2_posDef I hD hz
  have hH : (evalPairBilinMatrix2Real I D z).IsHermitian := by
    ext i j
    simp [evalPairBilin2_symm (D : ℂ) z j i]
  refine ⟨hH, fun x hx => ?_⟩
  have hx_ne : x.mapRange Complex.ofReal Complex.ofReal_zero ≠ 0 := by
    intro hzero
    apply hx
    ext i
    have := congrArg (fun f : PairPartition2 I →₀ ℂ => (f i).re) hzero
    simpa using this
  have hxC := hC.2 hx_ne
  have hsum : ((x.mapRange Complex.ofReal Complex.ofReal_zero).sum fun i xi =>
      (x.mapRange Complex.ofReal Complex.ofReal_zero).sum fun j xj =>
        star xi * evalPairBilinMatrix2 I (D : ℂ) z i j * xj) =
      ((x.sum fun i xi => x.sum fun j xj =>
        star xi * evalPairBilinMatrix2Real I D z i j * xj : ℝ) : ℂ) := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    simp only [Complex.ofReal_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finsupp.sum, Finsupp.sum_mapRange_index (by simp), Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ofReal_evalPairBilinMatrix2Real, -evalPairBilinMatrix2Real_apply]
  rw [hsum, Complex.zero_lt_real] at hxC
  exact hxC

/-- For `2 + Fintype.card I / 2 ≤ D` and `z.im ≠ 0`, `evalPairBilinForm2 I (D : ℂ) z` is
nondegenerate. -/
theorem evalPairBilinForm2_nondegenerate (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) {z : ℂ} (hz : z.im ≠ 0) :
    (evalPairBilinForm2 I (D : ℂ) z).Nondegenerate := by
  rw [evalPairBilinForm2_def]
  exact toBilin'_nondegenerate_of_det_ne_zero
    (det_ne_zero_of_posDef (evalPairBilinMatrix2_posDef I hD hz))

/-- For `2 + Fintype.card I / 2 ≤ D` and `z.im ≠ 0`, the quadratic form of
`evalPairBilinForm2Real I D z` is positive definite. -/
theorem evalPairBilinForm2Real_posDef (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) {z : ℂ} (hz : z.im ≠ 0) :
    (evalPairBilinForm2Real I D z).toQuadraticMap.PosDef := by
  rw [evalPairBilinForm2Real_def]
  exact (evalPairBilinMatrix2Real_posDef I hD hz).toQuadraticForm'

/-- For `2 + Fintype.card I / 2 ≤ D` and `z.im ≠ 0`, `evalPairBilinForm2Real I D z` is
nondegenerate. -/
theorem evalPairBilinForm2Real_nondegenerate (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) {z : ℂ} (hz : z.im ≠ 0) :
    (evalPairBilinForm2Real I D z).Nondegenerate := by
  rw [evalPairBilinForm2Real_def]
  exact toBilin'_nondegenerate_of_det_ne_zero
    (det_ne_zero_of_posDef (evalPairBilinMatrix2Real_posDef I hD hz))

/-- Real-evaluated Gram matrix of `pairBilin1` at `D : ℕ`. -/
noncomputable def evalPairBilinMatrix1Real (I : Type*) [Fintype I] (D : ℕ) :
    Matrix (PairPartition1 I) (PairPartition1 I) ℝ :=
  fun π₁ π₂ => evalPairBilin1Real (D : ℝ) π₁ π₂

/-- Matrix entries of `evalPairBilinMatrix1Real`. -/
@[simp]
theorem evalPairBilinMatrix1Real_apply (I : Type*) [Fintype I] (D : ℕ)
    (π₁ π₂ : PairPartition1 I) :
    evalPairBilinMatrix1Real I D π₁ π₂ = evalPairBilin1Real (D : ℝ) π₁ π₂ := rfl

/-- Real bilinear form on `PairPartition1 I → ℝ` at `D : ℕ`. -/
noncomputable def evalPairBilinForm1Real (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ) :
    LinearMap.BilinForm ℝ (PairPartition1 I → ℝ) :=
  Matrix.toBilin' (evalPairBilinMatrix1Real I D)

/-- Unfolding `evalPairBilinForm1Real`. -/
theorem evalPairBilinForm1Real_def (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ) :
    evalPairBilinForm1Real I D = Matrix.toBilin' (evalPairBilinMatrix1Real I D) := rfl

private theorem evalPairBilinMatrix1Real_eq_submatrix (I : Type*) [Fintype I] (D : ℕ) :
    evalPairBilinMatrix1Real I D =
      (evalPairBilinMatrix2Real I D Complex.I).submatrix
        (pairPartition1To2 I) (pairPartition1To2 I) := by
  ext π₁ π₂
  rw [evalPairBilinMatrix1Real_apply, Matrix.submatrix_apply, evalPairBilinMatrix2Real_apply,
    evalPairBilin2_def, pairBilinPoly2_pairPartition1To2, evalPairBilin1Real_def]
  simp only [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Matrix.cons_val_zero]
  norm_cast

/-- `evalPairBilinMatrix1Real I D` is positive definite for `2 + Fintype.card I / 2 ≤ D`. -/
theorem evalPairBilinMatrix1Real_posDef (I : Type*) [Fintype I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) :
    (evalPairBilinMatrix1Real I D).PosDef := by
  rw [evalPairBilinMatrix1Real_eq_submatrix]
  exact (evalPairBilinMatrix2Real_posDef I hD (by simp)).submatrix
    (pairPartition1To2 I).injective

/-- `evalPairBilinForm1Real I D` is nondegenerate for `2 + Fintype.card I / 2 ≤ D`. -/
theorem evalPairBilinForm1Real_nondegenerate (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) :
    (evalPairBilinForm1Real I D).Nondegenerate := by
  rw [evalPairBilinForm1Real_def]
  exact toBilin'_nondegenerate_of_det_ne_zero
    (det_ne_zero_of_posDef (evalPairBilinMatrix1Real_posDef I hD))

/-- Real-evaluated Gram matrix of `pairBilin0` at `D : ℕ`. -/
noncomputable def evalPairBilinMatrix0Real (I : Type*) [Fintype I] (D : ℕ) :
    Matrix (PairPartition0 I) (PairPartition0 I) ℝ :=
  fun π₁ π₂ => evalPairBilin0Real (D : ℝ) π₁ π₂

/-- Matrix entries of `evalPairBilinMatrix0Real`. -/
@[simp]
theorem evalPairBilinMatrix0Real_apply (I : Type*) [Fintype I] (D : ℕ)
    (π₁ π₂ : PairPartition0 I) :
    evalPairBilinMatrix0Real I D π₁ π₂ = evalPairBilin0Real (D : ℝ) π₁ π₂ := rfl

/-- Real bilinear form on `PairPartition0 I → ℝ` at `D : ℕ`. -/
noncomputable def evalPairBilinForm0Real (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ) :
    LinearMap.BilinForm ℝ (PairPartition0 I → ℝ) :=
  Matrix.toBilin' (evalPairBilinMatrix0Real I D)

/-- Unfolding `evalPairBilinForm0Real`. -/
theorem evalPairBilinForm0Real_def (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ) :
    evalPairBilinForm0Real I D = Matrix.toBilin' (evalPairBilinMatrix0Real I D) := rfl

private theorem evalPairBilinMatrix0Real_eq_submatrix (I : Type*) [Fintype I] (D : ℕ) :
    evalPairBilinMatrix0Real I D =
      (evalPairBilinMatrix1Real I D).submatrix (pairPartition0To1 I) (pairPartition0To1 I) := by
  ext π₁ π₂
  rw [evalPairBilinMatrix0Real_apply, Matrix.submatrix_apply, evalPairBilinMatrix1Real_apply,
    evalPairBilin1Real_def, evalPairBilin0Real_def, pairPartition0To1_apply_pair,
    pairPartition0To1_apply_pair]

/-- `evalPairBilinMatrix0Real I D` is positive definite for `2 + Fintype.card I / 2 ≤ D`. -/
theorem evalPairBilinMatrix0Real_posDef (I : Type*) [Fintype I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) :
    (evalPairBilinMatrix0Real I D).PosDef := by
  rw [evalPairBilinMatrix0Real_eq_submatrix]
  exact (evalPairBilinMatrix1Real_posDef I hD).submatrix (pairPartition0To1 I).injective

/-- `evalPairBilinForm0Real I D` is nondegenerate for `2 + Fintype.card I / 2 ≤ D`. -/
theorem evalPairBilinForm0Real_nondegenerate (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) :
    (evalPairBilinForm0Real I D).Nondegenerate := by
  rw [evalPairBilinForm0Real_def]
  exact toBilin'_nondegenerate_of_det_ne_zero
    (det_ne_zero_of_posDef (evalPairBilinMatrix0Real_posDef I hD))

end PositivityAndUpperHalfPlane

section RationalNondegeneracy

variable {I : Type*}

private theorem det_map_algebraMap_ne_zero {n A K : Type*} [Fintype n] [DecidableEq n]
    [CommRing A] [CommRing K] (f : A →+* K) (hf : Function.Injective f) (M : Matrix n n A)
    (hdet : M.det ≠ 0) :
    (M.map f).det ≠ 0 := by
  change (f.mapMatrix M).det ≠ 0
  rw [← RingHom.map_det f M]
  intro hzero
  exact hdet (hf (hzero.trans f.map_zero.symm))

private theorem det_ne_zero_of_map_ne_zero {n A K : Type*} [Fintype n] [DecidableEq n]
    [CommRing A] [CommRing K] (ev : A →+* K) (M : Matrix n n A)
    (hdet : (M.map ev).det ≠ 0) :
    M.det ≠ 0 := by
  intro hzero
  apply hdet
  change (ev.mapMatrix M).det = 0
  rw [← RingHom.map_det ev M, hzero, ev.map_zero]

/-- Over `RatFunc ℚ`, the Gram matrix `pairBilinMatrix0 I` has nonzero determinant. -/
theorem pairBilinMatrix0_det_ne_zero (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinMatrix0 I).det ≠ 0 := by
  classical
  let D : ℕ := 2 + Fintype.card I / 2
  let M : Matrix (PairPartition0 I) (PairPartition0 I) (Polynomial ℚ) :=
    fun π₁ π₂ => pairBilinPoly0 π₁ π₂
  let ev : Polynomial ℚ →+* ℝ := Polynomial.eval₂RingHom (algebraMap ℚ ℝ) (D : ℝ)
  have hev : M.map ev = evalPairBilinMatrix0Real I D := by
    ext π₁ π₂
    change ev (M π₁ π₂) = evalPairBilinMatrix0Real I D π₁ π₂
    simp [M, ev, evalPairBilinMatrix0Real_apply, evalPairBilin0Real_def, pairBilinPoly0_def]
  have hM : M.det ≠ 0 := by
    refine det_ne_zero_of_map_ne_zero ev M ?_
    rw [hev]
    exact det_ne_zero_of_posDef (evalPairBilinMatrix0Real_posDef I (le_refl D))
  have hmap : M.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) = pairBilinMatrix0 I := by
    ext π₁ π₂
    change algebraMap (Polynomial ℚ) (RatFunc ℚ) (M π₁ π₂) = pairBilinMatrix0 I π₁ π₂
    simp [M, pairBilinMatrix0_apply, pairBilin0_def]
  rw [← hmap]
  exact det_map_algebraMap_ne_zero (algebraMap (Polynomial ℚ) (RatFunc ℚ))
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)) M hM

/-- Over `RatFunc ℚ`, the bilinear form `pairBilinForm0 I` is nondegenerate. -/
theorem pairBilinForm0_nondegenerate (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinForm0 I).Nondegenerate := by
  rw [pairBilinForm0_def]
  exact toBilin'_nondegenerate_of_det_ne_zero (pairBilinMatrix0_det_ne_zero I)

/-- Over `RatFunc ℚ`, the Gram matrix `pairBilinMatrix1 I` has nonzero determinant. -/
theorem pairBilinMatrix1_det_ne_zero (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinMatrix1 I).det ≠ 0 := by
  classical
  let D : ℕ := 2 + Fintype.card I / 2
  let M : Matrix (PairPartition1 I) (PairPartition1 I) (Polynomial ℚ) :=
    fun π₁ π₂ => pairBilinPoly1 π₁ π₂
  let ev : Polynomial ℚ →+* ℝ := Polynomial.eval₂RingHom (algebraMap ℚ ℝ) (D : ℝ)
  have hev : M.map ev = evalPairBilinMatrix1Real I D := by
    ext π₁ π₂
    change ev (M π₁ π₂) = evalPairBilinMatrix1Real I D π₁ π₂
    simp [M, ev, evalPairBilinMatrix1Real_apply, evalPairBilin1Real_def, pairBilinPoly1_def]
  have hM : M.det ≠ 0 := by
    refine det_ne_zero_of_map_ne_zero ev M ?_
    rw [hev]
    exact det_ne_zero_of_posDef (evalPairBilinMatrix1Real_posDef I (le_refl D))
  have hmap : M.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) = pairBilinMatrix1 I := by
    ext π₁ π₂
    change algebraMap (Polynomial ℚ) (RatFunc ℚ) (M π₁ π₂) = pairBilinMatrix1 I π₁ π₂
    simp [M, pairBilinMatrix1_apply, pairBilin1_def]
  rw [← hmap]
  exact det_map_algebraMap_ne_zero (algebraMap (Polynomial ℚ) (RatFunc ℚ))
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)) M hM

/-- Over `RatFunc ℚ`, the bilinear form `pairBilinForm1 I` is nondegenerate. -/
theorem pairBilinForm1_nondegenerate (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinForm1 I).Nondegenerate := by
  rw [pairBilinForm1_def]
  exact toBilin'_nondegenerate_of_det_ne_zero (pairBilinMatrix1_det_ne_zero I)

/-- Over `FractionRing (MvPolynomial (Fin 3) ℚ)`, the Gram matrix `pairBilinMatrix2 I` has
nonzero determinant. -/
theorem pairBilinMatrix2_det_ne_zero (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinMatrix2 I).det ≠ 0 := by
  classical
  let D : ℕ := 2 + Fintype.card I / 2
  let M : Matrix (PairPartition2 I) (PairPartition2 I) (MvPolynomial (Fin 3) ℚ) :=
    fun π₁ π₂ => pairBilinPoly2 π₁ π₂
  let ev : MvPolynomial (Fin 3) ℚ →+* ℂ :=
    MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![(D : ℂ), Complex.I, starRingEnd ℂ Complex.I]
  have hev : M.map ev = evalPairBilinMatrix2 I (D : ℂ) Complex.I := by
    ext π₁ π₂
    change ev (M π₁ π₂) = evalPairBilinMatrix2 I (D : ℂ) Complex.I π₁ π₂
    simp [M, ev, evalPairBilinMatrix2_apply, evalPairBilin2_def]
  have hM : M.det ≠ 0 := by
    refine det_ne_zero_of_map_ne_zero ev M ?_
    rw [hev]
    exact det_ne_zero_of_posDef
      (evalPairBilinMatrix2_posDef I (le_refl D) (z := Complex.I) (by simp))
  have hmap :
      M.map (algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))) =
        pairBilinMatrix2 I := by
    ext π₁ π₂
    change algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ)) (M π₁ π₂) =
      pairBilinMatrix2 I π₁ π₂
    simp [M, pairBilinMatrix2_apply, pairBilin2_def]
  rw [← hmap]
  exact det_map_algebraMap_ne_zero
    (algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ)))
    (IsFractionRing.injective (MvPolynomial (Fin 3) ℚ)
      (FractionRing (MvPolynomial (Fin 3) ℚ))) M hM

/-- Over `FractionRing (MvPolynomial (Fin 3) ℚ)`, the bilinear form `pairBilinForm2 I` is
nondegenerate. -/
theorem pairBilinForm2_nondegenerate (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinForm2 I).Nondegenerate := by
  rw [pairBilinForm2_def]
  exact toBilin'_nondegenerate_of_det_ne_zero (pairBilinMatrix2_det_ne_zero I)

end RationalNondegeneracy

end Papers.arxiv_2504_05850

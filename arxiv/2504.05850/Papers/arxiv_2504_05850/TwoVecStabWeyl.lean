module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.CanonicalFrame

/-!
# Two-Vector Stabilizer Weyl Theorem for Three-Point Spin Tensors

Section 6 of `arXiv:2504.05850v2` (`gft2.tex:713--744`): every $O(D)_{\hat z_1, \hat z_2}$-invariant
real spin tensor $T : (I \to \mathrm{Fin}\, D) \to \mathbb{R}$ ($2 \le D$, $\mathrm{Im}\, z \ne 0$)
decomposes in the three-point pair-partition basis `pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z]`.

## Main declarations

* `twoVecStabInvariant_eq_sum_pairTensor2`: two-vector stabilizer Weyl expansion (`\label{fGcomps}`,
  `\label{FG}`).

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 6
(`\label{fGcomps}`, `\label{FG}`, lines 713--744).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open scoped RealInnerProductSpace

private def mkTwoVecStabPair {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (π' : PairPartition1 {j : I // j ∉ S}) (Q : Finset {j : I // j ∉ S}) :
    PairPartition2 I := by
  let P_half := Finset.univ.filter fun p ↦
    Fintype.equivFin _ p < Fintype.equivFin _ (π'.pair p)
  let M' := π'.pair
  let Q' : Finset {j : I // j ∉ S} := P_half ∩ Q
  let M_Q : Equiv.Perm {j : I // j ∉ S} :=
    { toFun := fun k ↦ if k ∈ Q' ∨ M' k ∈ Q' then M' k else k
      invFun := fun k ↦ if k ∈ Q' ∨ M' k ∈ Q' then M' k else k
      left_inv := fun k ↦ by
        dsimp only
        by_cases hk : k ∈ Q' ∨ M' k ∈ Q'
        · have hk' : M' k ∈ Q' ∨ M' (M' k) ∈ Q' := by rw [π'.apply_apply k]; exact hk.symm
          rw [ite_eq_left hk, ite_eq_left hk', π'.apply_apply k]
        · rw [ite_eq_right hk, ite_eq_right hk]
      right_inv := fun k ↦ by
        dsimp only
        by_cases hk : k ∈ Q' ∨ M' k ∈ Q'
        · have hk' : M' k ∈ Q' ∨ M' (M' k) ∈ Q' := by rw [π'.apply_apply k]; exact hk.symm
          rw [ite_eq_left hk, ite_eq_left hk', π'.apply_apply k]
        · rw [ite_eq_right hk, ite_eq_right hk] }
  let pair : Equiv.Perm I :=
    { toFun := fun i ↦ if hi : i ∈ S then i else (M_Q ⟨i, hi⟩).1
      invFun := fun i ↦ if hi : i ∈ S then i else (M_Q ⟨i, hi⟩).1
      left_inv := fun i ↦ by
        dsimp only
        by_cases hi : i ∈ S
        · simp [hi]
        · rw [dite_eq_right hi, dite_eq_right (M_Q ⟨i, hi⟩).2]
          exact congrArg Subtype.val (M_Q.left_inv ⟨i, hi⟩)
      right_inv := fun i ↦ by
        dsimp only
        by_cases hi : i ∈ S
        · simp [hi]
        · rw [dite_eq_right hi, dite_eq_right (M_Q ⟨i, hi⟩).2]
          exact congrArg Subtype.val (M_Q.right_inv ⟨i, hi⟩) }
  exact
    { pair := pair
      pair_involutive := fun i ↦ by
        by_cases hi : i ∈ S
        · simp [pair, hi]
        · simp only [pair, Equiv.coe_fn_mk, dite_eq_right hi, dite_eq_right (M_Q ⟨i, hi⟩).2]
          exact congrArg Subtype.val (M_Q.left_inv ⟨i, hi⟩)
      slot := fun i ↦ if hi : i ∈ S then some 0 else
        if kq : ⟨i, hi⟩ ∈ Q' ∨ M' ⟨i, hi⟩ ∈ Q' then none else
        if M' ⟨i, hi⟩ = ⟨i, hi⟩ then some 1 else some 0
      slot_isSome_iff := fun i ↦ by
        by_cases hi : i ∈ S
        · simp [pair, hi]
        · have hpair_eq : pair i = if ⟨i, hi⟩ ∈ Q' ∨ M' ⟨i, hi⟩ ∈ Q' then
              (M' ⟨i, hi⟩).1 else i := by
            change (if hi' : i ∈ S then i else (M_Q ⟨i, hi'⟩).1) = _
            rw [dite_eq_right hi]
            dsimp only [M_Q, Equiv.coe_fn_mk]; split_ifs <;> rfl
          by_cases hq : ⟨i, hi⟩ ∈ Q' ∨ M' ⟨i, hi⟩ ∈ Q'
          · have hne : M' ⟨i, hi⟩ ≠ ⟨i, hi⟩ := fun h ↦ by
              rcases hq with hmem | hmem
              · have hp := (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).1).2
                rw [h] at hp; exact lt_irrefl _ hp
              · have hp := (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).1).2
                rw [h, h] at hp; exact lt_irrefl _ hp
            have hne' : (M' ⟨i, hi⟩).1 ≠ i := fun h ↦ hne (Subtype.ext h)
            simp [hi, hq, hpair_eq, hne']
          · rw [dite_eq_right hi, dite_eq_right hq]
            by_cases hfix : M' ⟨i, hi⟩ = ⟨i, hi⟩ <;> simp [hfix, hpair_eq, hq] }

private lemma pairTensor2_mkTwoVecStabPair {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (u₀ u₁ : EuclideanSpace ℝ (Fin D)) (S : Finset I) (π' : PairPartition1 {j : I // j ∉ S})
    (Q : Finset {j : I // j ∉ S})
    (hQ : Q ⊆ Finset.univ.filter fun p ↦ Fintype.equivFin _ p < Fintype.equivFin _ (π'.pair p))
    (α : I → Fin D) :
    pairTensor2 ℝ ![u₀, u₁] (mkTwoVecStabPair S π' Q) α =
      (∏ p ∈ Q, if α p.1 = α (π'.pair p).1 then (1 : ℝ) else 0) *
      ((∏ j ∈ S, u₀ (α j)) *
        (∏ p ∈ (Finset.univ.filter fun p ↦
            Fintype.equivFin _ p < Fintype.equivFin _ (π'.pair p)) \ Q,
          u₀ (α p.1) * u₀ (α (π'.pair p).1)) *
        ∏ q ∈ Finset.univ.filter fun q ↦ π'.pair q = q, u₁ (α q.1)) := by
  let eK := Fintype.equivFin {j : I // j ∉ S}
  let M' := π'.pair
  let P_half := Finset.univ.filter fun p ↦ eK p < eK (M' p)
  let F_fix := Finset.univ.filter fun q ↦ M' q = q
  have hQ_sub : Q ⊆ P_half := hQ
  have hM_inv : ∀ x, M' (M' x) = x := π'.apply_apply
  have hmem_iff : ∀ x : {j : I // j ∉ S}, x ∉ F_fix → (M' x ∈ P_half ↔ x ∉ P_half) :=
    fun x hxF ↦ by
      have hne : M' x ≠ x := by simpa [F_fix] using hxF
      simp only [P_half, Finset.mem_filter, Finset.mem_univ, true_and, hM_inv x, not_lt]
      exact ⟨fun h ↦ le_of_lt h, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hne (eK.injective heq)⟩
  have hQ_notF : ∀ p ∈ Q, p ∉ F_fix := fun p hp hF ↦ by
    have hlt := (Finset.mem_filter.mp (hQ_sub hp)).2
    have hfix : M' p = p := (Finset.mem_filter.mp hF).2
    rw [hfix] at hlt; exact lt_irrefl _ hlt
  have hpair_apply : ∀ (k : {j : I // j ∉ S}),
      (mkTwoVecStabPair S π' Q).pair k.1 =
        if k ∈ Q ∨ M' k ∈ Q then (M' k).1 else k.1 := fun k ↦ by
    dsimp only [mkTwoVecStabPair]
    change (if hi : k.1 ∈ S then k.1 else _) = _
    rw [dite_eq_right k.2]; dsimp only [Equiv.coe_fn_mk]
    simp only [Subtype.coe_eta, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hkQ : k ∈ Q <;> by_cases hMkQ : M' k ∈ Q
    · have hkP : eK k < eK (M' k) := (Finset.mem_filter.mp (hQ_sub hkQ)).2
      simp [M', hkQ, hMkQ, hkP, eK]
    · have hkP : eK k < eK (M' k) := (Finset.mem_filter.mp (hQ_sub hkQ)).2
      simp [M', hkQ, hMkQ, hkP, eK]
    · have hMkP : eK (M' k) < eK (M' (M' k)) := (Finset.mem_filter.mp (hQ_sub hMkQ)).2
      rw [hM_inv k] at hMkP
      simp [M', hkQ, hMkQ, hMkP, eK]
    · simp [M', hkQ, hMkQ]
  have htensor : pairTensor ℝ (mkTwoVecStabPair S π' Q).pair
      (mkTwoVecStabPair S π' Q).involutive D α =
      ∏ p ∈ Q, if α p.1 = α (M' p).1 then (1 : ℝ) else 0 := by
    rw [pairTensor_eq_ite]; split_ifs with hα
    · symm; refine Finset.prod_eq_one fun p hp ↦ ?_
      have hp_eq := hα p.1
      rw [hpair_apply p, ite_eq_left (Or.inl hp)] at hp_eq
      exact ite_eq_left hp_eq.symm
    · symm; by_cases hall : ∀ p ∈ Q, α p.1 = α (M' p).1
      · exfalso; apply hα; intro x
        by_cases hx : x ∈ S
        · have hs : (mkTwoVecStabPair S π' Q).pair x = x := by
            dsimp only [mkTwoVecStabPair]; change (if hi : x ∈ S then x else _) = x
            rw [dite_eq_left hx]
          rw [hs]
        · let k : {j : I // j ∉ S} := ⟨x, hx⟩
          rw [show x = k.1 from rfl, hpair_apply k]; split_ifs with hk
          · rcases hk with hk | hk
            · exact (hall k hk).symm
            · have h1 := hall (M' k) hk; rw [hM_inv k] at h1; exact h1
          · rfl
      · obtain ⟨p, hp⟩ := not_forall.mp hall; obtain ⟨hpQ, hpne⟩ := not_imp.mp hp
        exact Finset.prod_eq_zero hpQ (ite_eq_right hpne)
  have hfix : Finset.univ.filter (fun i : I ↦ (mkTwoVecStabPair S π' Q).pair i = i) =
      S ∪ (P_half \ Q).image (fun p ↦ p.1) ∪
        (P_half \ Q).image (fun p ↦ (M' p).1) ∪ F_fix.image (fun q ↦ q.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_sdiff]
    constructor
    · intro hi
      by_cases hS : i ∈ S
      · exact Or.inl (Or.inl (Or.inl hS))
      · let k : {j : I // j ∉ S} := ⟨i, hS⟩
        rw [show i = k.1 from rfl, hpair_apply k] at hi
        by_cases hkF : k ∈ F_fix
        · exact Or.inr ⟨k, hkF, rfl⟩
        · have hne : M' k ≠ k := by simpa [F_fix] using hkF
          have hnotQ : ¬(k ∈ Q ∨ M' k ∈ Q) := by
            intro h; rw [ite_eq_left h] at hi; exact hne (Subtype.ext hi)
          by_cases hkP : k ∈ P_half
          · exact Or.inl (Or.inl (Or.inr ⟨k, ⟨hkP, fun hq ↦ hnotQ (Or.inl hq)⟩, rfl⟩))
          · exact Or.inl (Or.inr ⟨M' k,
              ⟨(hmem_iff k hkF).mpr hkP, fun hq ↦ hnotQ (Or.inr hq)⟩, by rw [hM_inv k]⟩)
    · rintro (((hS | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨q, hq, rfl⟩)
      · dsimp only [mkTwoVecStabPair]; change (if hi : i ∈ S then i else _) = i
        rw [dite_eq_left hS]
      · have hpF : p ∉ F_fix := fun hF ↦ by
          have hlt := (Finset.mem_filter.mp hp.1).2
          rw [(Finset.mem_filter.mp hF).2] at hlt; exact lt_irrefl _ hlt
        rw [hpair_apply p]; refine ite_eq_right ?_; rintro (h | h)
        · exact hp.2 h
        · exact (hmem_iff p hpF).mp (hQ_sub h) hp.1
      · have hpF : p ∉ F_fix := fun hF ↦ by
          have hlt := (Finset.mem_filter.mp hp.1).2
          rw [(Finset.mem_filter.mp hF).2] at hlt; exact lt_irrefl _ hlt
        rw [hpair_apply (M' p)]; refine ite_eq_right ?_; rintro (h | h)
        · exact (hmem_iff p hpF).mp (hQ_sub h) hp.1
        · rw [hM_inv p] at h; exact hp.2 h
      · have hqfix : M' q = q := (Finset.mem_filter.mp hq).2
        have hnotQ : ¬(q ∈ Q ∨ M' q ∈ Q) := by
          rw [hqfix, or_self]; exact fun h ↦ hQ_notF q h hq
        rw [hpair_apply q, ite_eq_right hnotQ]
  have hP_notF : ∀ p ∈ P_half, p ∉ F_fix := fun p hp hF ↦ by
    have hlt := (Finset.mem_filter.mp hp).2
    rw [(Finset.mem_filter.mp hF).2] at hlt; exact lt_irrefl _ hlt
  have hMp_notF : ∀ p ∈ P_half, M' p ∉ F_fix := fun p hp hF ↦ by
    have hlt := (Finset.mem_filter.mp hp).2
    have hm : M' (M' p) = M' p := (Finset.mem_filter.mp hF).2
    rw [hM_inv p] at hm; rw [← hm] at hlt; exact lt_irrefl _ hlt
  have hdisj1 : Disjoint S ((P_half \ Q).image (fun p : {j : I // j ∉ S} ↦ p.1)) := by
    rw [Finset.disjoint_left]; intro x hxS hxIm
    rcases Finset.mem_image.mp hxIm with ⟨p, _, rfl⟩; exact p.2 hxS
  have hdisj2 : Disjoint (S ∪ (P_half \ Q).image (fun p : {j : I // j ∉ S} ↦ p.1))
      ((P_half \ Q).image (fun p : {j : I // j ∉ S} ↦ (M' p).1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨q, hq, rfl⟩
    rcases Finset.mem_union.mp hx1 with hxS | hx1'
    · exact (M' q).2 hxS
    · rcases Finset.mem_image.mp hx1' with ⟨p, hp, hpq⟩
      have hq' := (Finset.mem_sdiff.mp hq).1; have hp' := (Finset.mem_sdiff.mp hp).1
      exact (hmem_iff q (hP_notF q hq')).mp
        (by rw [← Subtype.ext hpq]; exact hp') hq'
  have hdisj3 : Disjoint (S ∪ (P_half \ Q).image (fun p : {j : I // j ∉ S} ↦ p.1) ∪
      (P_half \ Q).image (fun p : {j : I // j ∉ S} ↦ (M' p).1))
      (F_fix.image (fun q : {j : I // j ∉ S} ↦ q.1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨q, hq, rfl⟩
    rcases Finset.mem_union.mp hx1 with h1 | hxM
    · rcases Finset.mem_union.mp h1 with hxS | hxP
      · exact q.2 hxS
      · rcases Finset.mem_image.mp hxP with ⟨p, hp, hpq⟩
        exact hP_notF p (Finset.mem_sdiff.mp hp).1 (by rwa [Subtype.ext hpq.symm] at hq)
    · rcases Finset.mem_image.mp hxM with ⟨p, hp, hpq⟩
      exact hMp_notF p (Finset.mem_sdiff.mp hp).1 (by rwa [Subtype.ext hpq.symm] at hq)
  have hslot_val : ∀ x : I, (mkTwoVecStabPair S π' Q).pair x = x →
      (if hx : (mkTwoVecStabPair S π' Q).pair x = x then
        (![u₀, u₁] : Fin 2 → EuclideanSpace ℝ (Fin D))
          (fixedSlot (mkTwoVecStabPair S π' Q) ⟨x, hx⟩) (α x) else 1) =
      if x ∈ F_fix.image (fun q ↦ q.1) then u₁ (α x) else u₀ (α x) := by
    intro x hx
    rw [dite_eq_left hx, fixedSlot_def]
    by_cases hS : x ∈ S
    · have hs0 : (mkTwoVecStabPair S π' Q).slot x = some 0 := by
        dsimp only [mkTwoVecStabPair]; simp [hS]
      have hnotF : x ∉ F_fix.image (fun q ↦ q.1) := by
        rintro h; rcases Finset.mem_image.mp h with ⟨q, _, rfl⟩; exact q.2 hS
      simp [hs0, hnotF]
    · have hnotQ : ¬(⟨x, hS⟩ ∈ P_half ∩ Q ∨ M' ⟨x, hS⟩ ∈ P_half ∩ Q) := by
        have hpa := hpair_apply ⟨x, hS⟩
        rw [hx] at hpa
        intro hq
        have hq' : ⟨x, hS⟩ ∈ Q ∨ M' ⟨x, hS⟩ ∈ Q := by
          rcases hq with h | h <;> [exact Or.inl (Finset.mem_inter.mp h).2;
            exact Or.inr (Finset.mem_inter.mp h).2]
        rw [ite_eq_left hq'] at hpa
        have hm : M' ⟨x, hS⟩ = ⟨x, hS⟩ := Subtype.ext hpa.symm
        rcases hq with h | h
        · have hlt := (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
          rw [hm] at hlt; exact lt_irrefl _ hlt
        · have hlt := (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
          rw [hm, hm] at hlt; exact lt_irrefl _ hlt
      by_cases hfx : ⟨x, hS⟩ ∈ F_fix
      · have hmf : M' ⟨x, hS⟩ = ⟨x, hS⟩ := (Finset.mem_filter.mp hfx).2
        have hs1 : (mkTwoVecStabPair S π' Q).slot x = some 1 := by
          change (if hi : x ∈ S then some 0 else
            if kq : ⟨x, hi⟩ ∈ P_half ∩ Q ∨ M' ⟨x, hi⟩ ∈ P_half ∩ Q then none else
            if M' ⟨x, hi⟩ = ⟨x, hi⟩ then some 1 else some 0) = some 1
          rw [dite_eq_right hS, dite_eq_right hnotQ, ite_eq_left hmf]
        have hinF : x ∈ F_fix.image (fun q ↦ q.1) := Finset.mem_image.mpr ⟨⟨x, hS⟩, hfx, rfl⟩
        simp [hs1, hinF]
      · have hmf : M' ⟨x, hS⟩ ≠ ⟨x, hS⟩ := by simpa [F_fix] using hfx
        have hs0 : (mkTwoVecStabPair S π' Q).slot x = some 0 := by
          change (if hi : x ∈ S then some 0 else
            if kq : ⟨x, hi⟩ ∈ P_half ∩ Q ∨ M' ⟨x, hi⟩ ∈ P_half ∩ Q then none else
            if M' ⟨x, hi⟩ = ⟨x, hi⟩ then some 1 else some 0) = some 0
          rw [dite_eq_right hS, dite_eq_right hnotQ, ite_eq_right hmf]
        have hnotF : x ∉ F_fix.image (fun q ↦ q.1) := by
          rintro h; rcases Finset.mem_image.mp h with ⟨q, hq, hqx⟩
          exact hfx (by rwa [show (⟨x, hS⟩ : {j : I // j ∉ S}) = q from Subtype.ext hqx.symm])
        simp [hs0, hnotF]
  rw [pairTensor2_def, htensor]; congr 1
  rw [Finset.prod_congr rfl fun x hx ↦ hslot_val x (Finset.mem_filter.mp hx).2]
  rw [hfix, Finset.prod_union hdisj3, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
  have hS_prod : (∏ x ∈ S, if x ∈ F_fix.image (fun q ↦ q.1) then u₁ (α x) else u₀ (α x)) =
      ∏ j ∈ S, u₀ (α j) := Finset.prod_congr rfl fun x hx ↦ by
    have hnot : x ∉ F_fix.image (fun q ↦ q.1) := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨q, _, rfl⟩; exact q.2 hx
    rw [ite_eq_right hnot]
  have hP_prod : (∏ x ∈ (P_half \ Q).image (fun p ↦ p.1),
      if x ∈ F_fix.image (fun q ↦ q.1) then u₁ (α x) else u₀ (α x)) =
      ∏ p ∈ P_half \ Q, u₀ (α p.1) := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : p.1 ∉ F_fix.image (fun q ↦ q.1) := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨q, hq, hqp⟩
      exact hP_notF p (Finset.mem_sdiff.mp hp).1 (by rwa [Subtype.ext hqp] at hq)
    rw [ite_eq_right hnot]
  have hM_prod : (∏ x ∈ (P_half \ Q).image (fun p ↦ (M' p).1),
      if x ∈ F_fix.image (fun q ↦ q.1) then u₁ (α x) else u₀ (α x)) =
      ∏ p ∈ P_half \ Q, u₀ (α (M' p).1) := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ π'.pair.injective (Subtype.ext h))]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : (M' p).1 ∉ F_fix.image (fun q ↦ q.1) := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨q, hq, hqp⟩
      exact hMp_notF p (Finset.mem_sdiff.mp hp).1 (by rwa [Subtype.ext hqp] at hq)
    rw [ite_eq_right hnot]
  have hF_prod : (∏ x ∈ F_fix.image (fun q ↦ q.1),
      if x ∈ F_fix.image (fun q ↦ q.1) then u₁ (α x) else u₀ (α x)) =
      ∏ q ∈ F_fix, u₁ (α q.1) := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [ite_eq_left (Finset.mem_image.mpr ⟨q, hq, rfl⟩)]
  rw [hS_prod, hP_prod, hM_prod, hF_prod, mul_assoc (∏ j ∈ S, u₀ (α j)), ← Finset.prod_mul_distrib]

private lemma twoVecStabInvariant_eq_sum_pairTensor2_orth {I : Type*} [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 ≤ D) {T : (I → Fin D) → ℝ}
    (hT : IsTwoVecStabInvariant (frameZ1 D hD) (frameZ2 D hD Complex.I) T) :
    ∃ c : PairPartition2 I → ℝ, ∀ α : I → Fin D,
      T α = ∑ π : PairPartition2 I,
        c π * pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD Complex.I] π α := by
  classical
  have h1D : 1 ≤ D := by omega
  let u₀ : EuclideanSpace ℝ (Fin D) := frameZ1 D hD
  let u₁ : EuclideanSpace ℝ (Fin D) := frameZ2 D hD Complex.I
  let u₀' : EuclideanSpace ℝ (Fin (D - 1)) := projPerp0 h1D u₁
  have hI0 : u₁ ⟨0, h1D⟩ = 0 := by simp [u₁]
  have hemb_u₀' : embPerp0 h1D u₀' = u₁ := by
    conv_rhs => rw [eq_single0_add_embPerp0 h1D u₁, hI0, zero_smul, zero_add]
  have hu₀' : ‖u₀'‖ = 1 := by
    have h1 : ‖u₀'‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_embPerp0 h1D, hemb_u₀', inner_frameZ2]
      simp
    nlinarith [norm_nonneg u₀']
  let subTS : (S : Finset I) → ({j : I // j ∉ S} → Fin (D - 1)) → ℝ := fun S β ↦
    multilinEval T fun i ↦ if hs : i ∈ S then u₀ else
      embPerp0 h1D (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ))
  have hsub_inv : ∀ S : Finset I, IsStabInvariant u₀' (subTS S) := fun S ↦ by
    rw [isStabInvariant_def]; intro W hWu β
    let V := liftOrthPerp0 h1D W
    have hVu₀ : V u₀ = u₀ := by
      dsimp only [V, u₀]; rw [frameZ1_def]; exact liftOrthPerp0_single0 h1D W
    have hVu₁ : V u₁ = u₁ := by
      dsimp only [V]
      rw [← hemb_u₀', liftOrthPerp0_embPerp0 h1D W, hWu]
    have hL : (∑ γ : {j : I // j ∉ S} → Fin (D - 1),
          (∏ k : {j : I // j ∉ S}, W (EuclideanSpace.single (γ k) (1 : ℝ)) (β k)) *
            subTS S γ) =
        multilinEval T (fun i ↦ if hs : i ∈ S then u₀ else
          embPerp0 h1D (W.symm (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ)))) := by
      let w : {j : I // j ∉ S} → EuclideanSpace ℝ (Fin (D - 1)) :=
        fun k ↦ W.symm (EuclideanSpace.single (β k) (1 : ℝ))
      rw [multilinEval_sub_perp2 h1D T u₀ S (subTS S) (fun _ ↦ rfl) w, multilinEval_def]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
      have h1 : ⟪W (EuclideanSpace.single (γ k) (1 : ℝ)), EuclideanSpace.single (β k) (1 : ℝ)⟫ =
          W (EuclideanSpace.single (γ k) (1 : ℝ)) (β k) := by
        rw [EuclideanSpace.inner_single_right]; simp
      have h2 : ⟪EuclideanSpace.single (γ k) (1 : ℝ),
          W.symm (EuclideanSpace.single (β k) (1 : ℝ))⟫ = w k (γ k) := by
        rw [EuclideanSpace.inner_single_left]; simp [w]
      have hiso := W.symm.inner_map_map (W (EuclideanSpace.single (γ k) (1 : ℝ)))
        (EuclideanSpace.single (β k) (1 : ℝ))
      rw [W.symm_apply_apply] at hiso; exact h1.symm.trans (hiso.symm.trans h2)
    have hfn : (fun i ↦ if hs : i ∈ S then u₀ else
          embPerp0 h1D (W.symm (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ)))) =
        fun i ↦ V.symm (if hs : i ∈ S then u₀ else
          embPerp0 h1D (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ))) := by
      funext i; by_cases hs : i ∈ S
      · rw [dite_eq_left hs, dite_eq_left hs]
        exact ((V.symm_apply_eq).mpr hVu₀.symm).symm
      · rw [dite_eq_right hs, dite_eq_right hs]
        exact ((V.symm_apply_eq).mpr (by
          have hlift := liftOrthPerp0_embPerp0 h1D W
            (W.symm (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ)))
          rw [W.apply_symm_apply] at hlift; exact hlift.symm)).symm
    have hVsu₀ : V.symm u₀ = u₀ := (V.symm_apply_eq).mpr hVu₀.symm
    have hVsu₁ : V.symm u₁ = u₁ := (V.symm_apply_eq).mpr hVu₁.symm
    rw [hL, hfn, multilinEval_stab2_orth hT V.symm hVsu₀ hVsu₁]
  have hsub_ih : ∀ S : Finset I, ∃ cS : PairPartition1 {j : I // j ∉ S} → ℝ,
      ∀ β, subTS S β = ∑ π' : PairPartition1 {j : I // j ∉ S},
        cS π' * pairTensor1 ℝ u₀' π' β :=
    fun S ↦ stabInvariant_eq_sum_pairTensor1 (Nat.le_sub_of_add_le (by omega)) hu₀' (hsub_inv S)
  let cS := fun S ↦ (hsub_ih S).choose
  let hcS := fun S ↦ (hsub_ih S).choose_spec
  let P_half := fun (S : Finset I) (π' : PairPartition1 {j : I // j ∉ S}) ↦
    Finset.univ.filter fun p ↦ Fintype.equivFin _ p < Fintype.equivFin _ (π'.pair p)
  have hT_exp : ∀ α : I → Fin D, T α =
      ∑ S : Finset I, ∑ π' : PairPartition1 {j : I // j ∉ S},
        ∑ Q ∈ (P_half S π').powerset,
          (cS S π' * (-1 : ℝ) ^ ((P_half S π').card - Q.card)) *
            pairTensor2 ℝ ![u₀, u₁] (mkTwoVecStabPair S π' Q) α := fun α ↦ by
    let y : I → EuclideanSpace ℝ (Fin D) := fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)
    have hT_eval : T α = multilinEval T y := by
      rw [multilinEval_def, Finset.sum_eq_single α]
      · have hp : (∏ i : I, y i (α i)) = 1 := Finset.prod_eq_one fun i _ ↦ by simp [y]
        rw [hp, one_mul]
      · intro β _ hne; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [y, Ne.symm hi₀]), zero_mul]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    have hdecomp := multilinEval_decomp_vec T u₀ y
      (fun j ↦ (y j) ⟨0, h1D⟩) (fun j ↦ embPerp0 h1D (projPerp0 h1D (y j)))
      (fun j ↦ by dsimp only [u₀]; rw [frameZ1_def]; exact eq_single0_add_embPerp0 h1D (y j))
    rw [hT_eval, hdecomp]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hfn_eq : (fun i : I ↦ if i ∈ S then u₀ else embPerp0 h1D (projPerp0 h1D (y i))) =
        fun i : I ↦ if hs : i ∈ S then u₀ else
          embPerp0 h1D (projPerp0 h1D (y (⟨i, hs⟩ : {j : I // j ∉ S}).1)) := by
      funext i; by_cases hs : i ∈ S
      · rw [ite_eq_left hs, dite_eq_left hs]
      · rw [ite_eq_right hs, dite_eq_right hs]
    rw [hfn_eq, multilinEval_sub_perp2 h1D T u₀ S (subTS S) (fun _ ↦ rfl)
      (fun k ↦ projPerp0 h1D (y k.1))]
    have hsub_eval : multilinEval (subTS S) (fun k ↦ projPerp0 h1D (y k.1)) =
        ∑ π' : PairPartition1 {j : I // j ∉ S}, cS S π' *
          multilinEval (pairTensor1 ℝ u₀' π') (fun k ↦ projPerp0 h1D (y k.1)) := by
      rw [multilinEval_def]; simp_rw [hcS S, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π' _ ↦ ?_
      rw [multilinEval_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hsub_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π' _ ↦ ?_
    have hP_eq := multilinEval_pairTensor1_eq u₀' π' (fun k ↦ projPerp0 h1D (y k.1))
    have ha_val : ∀ j : I, (y j) ⟨0, h1D⟩ = u₀ (α j) := fun j ↦ by
      simp [y, u₀, frameZ1_apply, PiLp.single_apply, eq_comm]
    have hfix_val : ∀ q : {j : I // j ∉ S}, ⟪projPerp0 h1D (y q.1), u₀'⟫ = u₁ (α q.1) := fun q ↦ by
      have hiso : ⟪projPerp0 h1D (y q.1), u₀'⟫ =
          ⟪embPerp0 h1D (projPerp0 h1D (y q.1)), embPerp0 h1D u₀'⟫ := (inner_embPerp0 h1D _ _).symm
      rw [hiso, hemb_u₀']
      have horth : ⟪(y q.1) ⟨0, h1D⟩ • u₀, u₁⟫ = 0 := by
        dsimp only [u₀]
        rw [real_inner_smul_left, frameZ1_def, EuclideanSpace.inner_single_left]
        simp [u₁]
      have hsum : ⟪y q.1, u₁⟫ = ⟪(y q.1) ⟨0, h1D⟩ • u₀, u₁⟫ +
          ⟪embPerp0 h1D (projPerp0 h1D (y q.1)), u₁⟫ := by
        conv_lhs => rw [eq_single0_add_embPerp0 h1D (y q.1)]
        rw [inner_add_left]; dsimp only [u₀]; rw [frameZ1_def]
      rw [horth, zero_add] at hsum
      rw [← hsum]
      simp [y, EuclideanSpace.inner_single_left, u₁]
    have hpair_val : ∀ p : {j : I // j ∉ S},
        ⟪projPerp0 h1D (y p.1), projPerp0 h1D (y (π'.pair p).1)⟫ =
        (if α p.1 = α (π'.pair p).1 then 1 else 0) +
          (-(u₀ (α p.1) * u₀ (α (π'.pair p).1))) := fun p ↦ by
      rw [inner_projPerp0, ha_val, ha_val]
      have hy_in : ⟪y p.1, y (π'.pair p).1⟫ = if α p.1 = α (π'.pair p).1 then 1 else 0 := by
        simp [y, EuclideanSpace.inner_single_left, PiLp.single_apply]
      rw [hy_in]; ring
    rw [hP_eq]
    simp_rw [ha_val, hpair_val, hfix_val]
    rw [Finset.prod_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    have hneg : (∏ p ∈ P_half S π' \ Q, -(u₀ (α p.1) * u₀ (α (π'.pair p).1))) =
        (-1 : ℝ) ^ ((P_half S π').card - Q.card) *
          ∏ p ∈ P_half S π' \ Q, u₀ (α p.1) * u₀ (α (π'.pair p).1) := by
      have h1 : ∀ p, -(u₀ (α p.1) * u₀ (α (π'.pair p).1)) =
          (-1 : ℝ) * (u₀ (α p.1) * u₀ (α (π'.pair p).1)) := fun _ ↦ by ring
      simp_rw [h1]
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_sdiff_of_subset (show Q ⊆ P_half S π' from Finset.mem_powerset.mp hQ)]
    rw [hneg, pairTensor2_mkTwoVecStabPair u₀ u₁ S π' Q (Finset.mem_powerset.mp hQ) α]; ring
  let W := (S : Finset I) × (π' : PairPartition1 {j : I // j ∉ S}) ×
    {Q : Finset {j : I // j ∉ S} // Q ⊆ P_half S π'}
  let coeffW : W → ℝ := fun w ↦
    cS w.1 w.2.1 * (-1 : ℝ) ^ ((P_half w.1 w.2.1).card - w.2.2.1.card)
  let partW : W → PairPartition2 I := fun w ↦ mkTwoVecStabPair w.1 w.2.1 w.2.2.1
  refine ⟨fun π ↦ ∑ w ∈ Finset.univ.filter (fun w : W ↦ partW w = π), coeffW w, fun α ↦ ?_⟩
  rw [hT_exp α]
  have hsumW : (∑ S : Finset I, ∑ π' : PairPartition1 {j : I // j ∉ S},
      ∑ Q ∈ (P_half S π').powerset,
        (cS S π' * (-1 : ℝ) ^ ((P_half S π').card - Q.card)) *
          pairTensor2 ℝ ![u₀, u₁] (mkTwoVecStabPair S π' Q) α) =
      ∑ w : W, coeffW w * pairTensor2 ℝ ![u₀, u₁] (partW w) α := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun π' _ ↦ ?_
    rw [← Finset.sum_coe_sort (P_half S π').powerset]
    refine Finset.sum_bij (fun Q _ ↦ ⟨Q.1, Finset.mem_powerset.mp Q.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext
        (congrArg (fun x : {Q : Finset {j : I // j ∉ S} // Q ⊆ P_half S π'} ↦ x.1) h))
      (fun Q _ ↦ ⟨⟨Q.1, Finset.mem_powerset.mpr Q.2⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  rw [hsumW, ← Finset.sum_fiberwise Finset.univ partW
    (fun w ↦ coeffW w * pairTensor2 ℝ ![u₀, u₁] (partW w) α)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [(Finset.mem_filter.mp hw).2]

private def flipSlot1To0 {I : Type*} [DecidableEq I] (π : PairPartition2 I) (Q : Finset I) :
    PairPartition2 I where
  pair := π.pair
  pair_involutive := π.pair_involutive
  slot x := if π.slot x = some 1 ∧ x ∉ Q then some 0 else π.slot x
  slot_isSome_iff x := by
    by_cases h : π.slot x = some 1 ∧ x ∉ Q
    · rw [ite_eq_left h]
      simp [π.pair_eq_self_of_slot_eq_some h.1]
    · rw [ite_eq_right h]; exact π.slot_isSome_iff x

private lemma pairTensor2_linear_second {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (u₀ u₂ : EuclideanSpace ℝ (Fin D)) (a b : ℝ) (π : PairPartition2 I) (α : I → Fin D) :
    pairTensor2 ℝ ![u₀, a • u₀ + b • u₂] π α =
      ∑ Q ∈ (Finset.univ.filter fun x : I ↦ π.slot x = some 1).powerset,
        (a ^ ((Finset.univ.filter fun x : I ↦ π.slot x = some 1).card - Q.card) * b ^ Q.card) *
          pairTensor2 ℝ ![u₀, u₂] (flipSlot1To0 π Q) α := by
  let F₀ := Finset.univ.filter fun x : I ↦ π.slot x = some 0
  let F₁ := Finset.univ.filter fun x : I ↦ π.slot x = some 1
  have hF_part : Finset.univ.filter (fun x : I ↦ π.pair x = x) = F₀ ∪ F₁ := by
    ext x; simp only [F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hx; exact π.slot_eq_some_zero_or_one hx
    · rintro (h | h) <;> [exact π.pair_eq_self_of_slot_eq_some h;
        exact π.pair_eq_self_of_slot_eq_some h]
  have hF_disj : Disjoint F₀ F₁ := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    simp only [F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hx1
    rw [hx0] at hx1; simp at hx1
  have hval_split : ∀ (v₁ : EuclideanSpace ℝ (Fin D)),
      (∏ x ∈ Finset.univ.filter (fun x : I ↦ π.pair x = x),
        if hx : π.pair x = x then (![u₀, v₁] : Fin 2 → EuclideanSpace ℝ (Fin D))
          (fixedSlot π ⟨x, hx⟩) (α x) else 1) =
      (∏ x ∈ F₀, u₀ (α x)) * ∏ x ∈ F₁, v₁ (α x) := fun v₁ ↦ by
    rw [hF_part, Finset.prod_union hF_disj]; congr 1
    · refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hs0 : π.slot x = some 0 := (Finset.mem_filter.mp hx).2
      have hfix : π.pair x = x := π.pair_eq_self_of_slot_eq_some hs0
      rw [dite_eq_left hfix, fixedSlot_def]; simp [hs0]
    · refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hs1 : π.slot x = some 1 := (Finset.mem_filter.mp hx).2
      have hfix : π.pair x = x := π.pair_eq_self_of_slot_eq_some hs1
      rw [dite_eq_left hfix, fixedSlot_def]; simp [hs1]
  have hLHS : pairTensor2 ℝ ![u₀, a • u₀ + b • u₂] π α =
      pairTensor ℝ π.pair π.involutive D α * (∏ x ∈ F₀, u₀ (α x)) *
        ∑ Q ∈ F₁.powerset, (a ^ (F₁.card - Q.card) * b ^ Q.card) *
          ((∏ x ∈ F₁ \ Q, u₀ (α x)) * ∏ x ∈ Q, u₂ (α x)) := by
    rw [pairTensor2_def, hval_split (a • u₀ + b • u₂)]
    have hF1 : (∏ x ∈ F₁, (a • u₀ + b • u₂) (α x)) =
        ∏ x ∈ F₁, (b * u₂ (α x) + a * u₀ (α x)) :=
      Finset.prod_congr rfl fun _ _ ↦ by
        change a * u₀ (α _) + b * u₂ (α _) = _; ring
    rw [hF1, Finset.prod_add]
    have hsum_add : (∑ Q ∈ F₁.powerset,
          (∏ x ∈ Q, b * u₂ (α x)) * ∏ x ∈ F₁ \ Q, a * u₀ (α x)) =
        ∑ Q ∈ F₁.powerset, (a ^ (F₁.card - Q.card) * b ^ Q.card) *
          ((∏ x ∈ F₁ \ Q, u₀ (α x)) * ∏ x ∈ Q, u₂ (α x)) := by
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hQ)]
      ring
    rw [hsum_add]; ring
  have hRHS : ∀ Q ∈ F₁.powerset, pairTensor2 ℝ ![u₀, u₂] (flipSlot1To0 π Q) α =
      pairTensor ℝ π.pair π.involutive D α * (∏ x ∈ F₀, u₀ (α x)) *
        ((∏ x ∈ F₁ \ Q, u₀ (α x)) * ∏ x ∈ Q, u₂ (α x)) := fun Q hQ ↦ by
    have hQF₁ : Q ⊆ F₁ := Finset.mem_powerset.mp hQ
    have hF0_flip : (Finset.univ.filter fun x : I ↦ (flipSlot1To0 π Q).slot x = some 0) =
        F₀ ∪ (F₁ \ Q) := by
      ext x; simp only [F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_sdiff]
      change (if π.slot x = some 1 ∧ x ∉ Q then some 0 else π.slot x) = some 0 ↔ _
      split_ifs with h
      · exact ⟨fun _ ↦ Or.inr ⟨h.1, h.2⟩, fun _ ↦ rfl⟩
      · simp only [not_and, not_not] at h
        exact ⟨fun hx0 ↦ Or.inl hx0, fun hr ↦ hr.elim id fun ⟨hx1, hnq⟩ ↦ False.elim (hnq (h hx1))⟩
    have hF1_flip : (Finset.univ.filter fun x : I ↦ (flipSlot1To0 π Q).slot x = some 1) = Q := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (if π.slot x = some 1 ∧ x ∉ Q then some 0 else π.slot x) = some 1 ↔ x ∈ Q
      split_ifs with h
      · exact ⟨fun hs ↦ by contradiction, fun hxQ ↦ absurd hxQ h.2⟩
      · simp only [not_and, not_not] at h
        exact ⟨fun hx1 ↦ h hx1, fun hxQ ↦ (Finset.mem_filter.mp (hQF₁ hxQ)).2⟩
    have hpart_flip : Finset.univ.filter (fun x : I ↦ (flipSlot1To0 π Q).pair x = x) =
        (F₀ ∪ (F₁ \ Q)) ∪ Q := by
      conv_rhs =>
        arg 1
        rw [← hF0_flip]
      conv_rhs =>
        arg 2
        rw [← hF1_flip]
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hx; exact (flipSlot1To0 π Q).slot_eq_some_zero_or_one hx
      · rintro (h | h) <;> [exact (flipSlot1To0 π Q).pair_eq_self_of_slot_eq_some h;
          exact (flipSlot1To0 π Q).pair_eq_self_of_slot_eq_some h]
    have hdisjA : Disjoint (F₀ ∪ (F₁ \ Q)) Q := by
      rw [Finset.disjoint_left]; intro x hx hxQ
      rcases Finset.mem_union.mp hx with hx0 | hxs
      · exact Finset.disjoint_left.mp hF_disj hx0 (hQF₁ hxQ)
      · exact (Finset.mem_sdiff.mp hxs).2 hxQ
    have hdisjB : Disjoint F₀ (F₁ \ Q) :=
      Finset.disjoint_of_subset_right Finset.sdiff_subset hF_disj
    rw [pairTensor2_def]
    change pairTensor ℝ π.pair π.involutive D α * _ = _
    rw [hpart_flip, Finset.prod_union hdisjA, Finset.prod_union hdisjB]
    have p0 : (∏ x ∈ F₀, if hx : (flipSlot1To0 π Q).pair x = x then
          (![u₀, u₂] : Fin 2 → EuclideanSpace ℝ (Fin D))
            (fixedSlot (flipSlot1To0 π Q) ⟨x, hx⟩) (α x) else 1) =
        ∏ x ∈ F₀, u₀ (α x) := Finset.prod_congr rfl fun x hx ↦ by
      have hmem : x ∈ Finset.univ.filter fun y : I ↦ (flipSlot1To0 π Q).slot y = some 0 := by
        rw [hF0_flip]; exact Finset.mem_union_left (F₁ \ Q) hx
      have hs0 : (flipSlot1To0 π Q).slot x = some 0 := (Finset.mem_filter.mp hmem).2
      have hfix : (flipSlot1To0 π Q).pair x = x :=
        (flipSlot1To0 π Q).pair_eq_self_of_slot_eq_some hs0
      rw [dite_eq_left hfix, fixedSlot_def]; simp [hs0]
    have p1 : (∏ x ∈ F₁ \ Q, if hx : (flipSlot1To0 π Q).pair x = x then
          (![u₀, u₂] : Fin 2 → EuclideanSpace ℝ (Fin D))
            (fixedSlot (flipSlot1To0 π Q) ⟨x, hx⟩) (α x) else 1) =
        ∏ x ∈ F₁ \ Q, u₀ (α x) := Finset.prod_congr rfl fun x hx ↦ by
      have hmem : x ∈ Finset.univ.filter fun y : I ↦ (flipSlot1To0 π Q).slot y = some 0 := by
        rw [hF0_flip]; exact Finset.mem_union_right F₀ hx
      have hs0 : (flipSlot1To0 π Q).slot x = some 0 := (Finset.mem_filter.mp hmem).2
      have hfix : (flipSlot1To0 π Q).pair x = x :=
        (flipSlot1To0 π Q).pair_eq_self_of_slot_eq_some hs0
      rw [dite_eq_left hfix, fixedSlot_def]; simp [hs0]
    have p2 : (∏ x ∈ Q, if hx : (flipSlot1To0 π Q).pair x = x then
          (![u₀, u₂] : Fin 2 → EuclideanSpace ℝ (Fin D))
            (fixedSlot (flipSlot1To0 π Q) ⟨x, hx⟩) (α x) else 1) =
        ∏ x ∈ Q, u₂ (α x) := Finset.prod_congr rfl fun x hx ↦ by
      have hmem : x ∈ Finset.univ.filter fun y : I ↦ (flipSlot1To0 π Q).slot y = some 1 := by
        rw [hF1_flip]; exact hx
      have hs1 : (flipSlot1To0 π Q).slot x = some 1 := (Finset.mem_filter.mp hmem).2
      have hfix : (flipSlot1To0 π Q).pair x = x :=
        (flipSlot1To0 π Q).pair_eq_self_of_slot_eq_some hs1
      rw [dite_eq_left hfix, fixedSlot_def]; simp [hs1]
    rw [p0, p1, p2]; ring
  rw [hLHS, Finset.mul_sum]; refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  rw [hRHS Q hQ]; ring

/-- Two-vector stabilizer Weyl theorem (`\label{fGcomps}`, `\label{FG}`, `gft2.tex:713--744`):
for $2 \le D$ and $\mathrm{Im}\, z \ne 0$, every $O(D)_{\hat z_1, \hat z_2}$-invariant real index
tensor expands in `pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z]`. -/
theorem twoVecStabInvariant_eq_sum_pairTensor2 {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (hD : 2 ≤ D) {z : ℂ} (hz : z.im ≠ 0) {T : (I → Fin D) → ℝ}
    (hT : IsTwoVecStabInvariant (frameZ1 D hD) (frameZ2 D hD z) T) :
    ∃ c : PairPartition2 I → ℝ, ∀ α : I → Fin D,
      T α = ∑ π : PairPartition2 I,
        c π * pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] π α := by
  classical
  let u₀ := frameZ1 D hD
  let u₁ := frameZ2 D hD Complex.I
  let u₂ := frameZ2 D hD z
  have hT_orth : IsTwoVecStabInvariant u₀ u₁ T := by
    rw [isTwoVecStabInvariant_def]; intro U hU₀ hU₁ α
    have hU₂ : U u₂ = u₂ := by
      have hu2_eq : u₂ = z.re • u₀ + z.im • u₁ := frameZ2_eq_add_smul D hD z
      rw [hu2_eq, U.map_add, U.map_smul, U.map_smul, hU₀, hU₁]
    exact (isTwoVecStabInvariant_def u₀ u₂ T).mp hT U hU₀ hU₂ α
  obtain ⟨c₀, hc₀⟩ := twoVecStabInvariant_eq_sum_pairTensor2_orth hD hT_orth
  have hu1_eq : u₁ = (-z.re / z.im) • u₀ + z.im⁻¹ • u₂ := by
    ext μ; simp [u₀, u₁, u₂, frameZ1_apply, frameZ2_apply]
    split_ifs <;> field_simp [hz] <;> ring
  let W := (π : PairPartition2 I) ×
    {Q : Finset I // Q ⊆ Finset.univ.filter fun x : I ↦ π.slot x = some 1}
  let F₁ := fun π : PairPartition2 I ↦ Finset.univ.filter fun x : I ↦ π.slot x = some 1
  let coeffW : W → ℝ := fun w ↦
    c₀ w.1 * ((-z.re / z.im) ^ ((F₁ w.1).card - w.2.1.card) * z.im⁻¹ ^ w.2.1.card)
  let partW : W → PairPartition2 I := fun w ↦ flipSlot1To0 w.1 w.2.1
  refine ⟨fun ρ ↦ ∑ w ∈ Finset.univ.filter (fun w : W ↦ partW w = ρ), coeffW w, fun α ↦ ?_⟩
  have hlin : ∀ π : PairPartition2 I,
      pairTensor2 ℝ ![u₀, u₁] π α =
        ∑ Q ∈ (F₁ π).powerset,
          ((-z.re / z.im) ^ ((F₁ π).card - Q.card) * z.im⁻¹ ^ Q.card) *
            pairTensor2 ℝ ![u₀, u₂] (flipSlot1To0 π Q) α := fun π ↦ by
    rw [hu1_eq]; exact pairTensor2_linear_second u₀ u₂ (-z.re / z.im) z.im⁻¹ π α
  have hc₀' : T α = ∑ π : PairPartition2 I, c₀ π * pairTensor2 ℝ ![u₀, u₁] π α := hc₀ α
  rw [hc₀']; simp_rw [hlin]; simp_rw [Finset.mul_sum]
  have hsumW : (∑ π : PairPartition2 I, ∑ Q ∈ (F₁ π).powerset,
        c₀ π * (((-z.re / z.im) ^ ((F₁ π).card - Q.card) * z.im⁻¹ ^ Q.card) *
          pairTensor2 ℝ ![u₀, u₂] (flipSlot1To0 π Q) α)) =
      ∑ w : W, coeffW w * pairTensor2 ℝ ![u₀, u₂] (partW w) α := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [← Finset.sum_coe_sort (F₁ π).powerset]
    refine Finset.sum_bij (fun Q _ ↦ ⟨Q.1, Finset.mem_powerset.mp Q.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : {Q : Finset I // Q ⊆ F₁ π} ↦ x.1) h))
      (fun Q _ ↦ ⟨⟨Q.1, Finset.mem_powerset.mpr Q.2⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ by dsimp only [coeffW, partW]; ring
  rw [hsumW, ← Finset.sum_fiberwise Finset.univ partW
    (fun w ↦ coeffW w * pairTensor2 ℝ ![u₀, u₂] (partW w) α)]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [(Finset.mem_filter.mp hw).2]

end Papers.arxiv_2504_05850
end

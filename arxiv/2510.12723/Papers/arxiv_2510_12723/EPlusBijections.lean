module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12723.BarTableaux
public import Papers.arxiv_2510_12723.BarListOps
public import Papers.arxiv_2510_12723.HEPStackSlash
public import Papers.arxiv_2510_12723.EPlusRecursions

/-!
# Direct Bijective Proofs for `E`- and `H`-Expansions of `E^+` (`ssec:U-E`, `ssec:U-H`)

Formalizes Sections 4.3 and 4.4 (`psymTM_draft7.tex`, lines 967–1042) of `arXiv:2510.12723v1`
inside `namespace Papers.arxiv_2510_12723` under standard Lean axioms:

- Section 4.3 (`ssec:U-E`): `typeEPSBTInv` ($\sigma^{E^+}_E$), `typeEPSBTInvFixedEquiv` to `SBT d`,
  and `EPlusGen_eq_sum_typeE_EGen_involution`.
- Section 4.4 (`ssec:U-H`): `typeHPWBTInv` ($\sigma^{E^+}_H$), `typeHPWBTInvFixedEquiv` to `SBT d`,
  and `EPlusGen_eq_sum_typeH_HGen_involution`.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset

/-! ### Private Unified Type-`P` Layer Splitting and Decomposition Engine -/

private theorem getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl
private theorem fun_heq_of_idx {ι : Type*} {F : ι → Sort*} (f : ∀ i, F i) {a b : ι}
    (h : a = b) : HEq (f a) (f b) := by subst h; rfl
private theorem neg_one_pow_two_mul_add (R : Type*) [CommRing R] (a b : ℕ) :
    (-1 : R) ^ (a + (a + b)) = (-1 : R) ^ b := by
  rw [← add_assoc, ← two_mul, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
private theorem filter_one_append_two_eq :
    ∀ l : List PolyBlock, (l.map PolyBlock.mult).Pairwise (· ≤ ·) →
      (∀ b ∈ l, b.mult = 1 ∨ b.mult = 2) → l.filter (·.mult == 1) ++ l.filter (·.mult == 2) = l
  | [], _, _ => rfl
  | b :: bs, hs, h => by
    have hps := List.pairwise_cons.mp (by simpa only [List.map_cons] using hs)
    have ih := filter_one_append_two_eq bs hps.2 fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons, List.filter_cons]; rcases h b List.mem_cons_self with h1 | h2
    · rw [beq_iff_eq.mpr h1, beq_false_of_ne (by rw [h1]; decide), ite_eq_left rfl,
        ite_eq_right (by decide), List.cons_append, ih]
    · have hbs2 : ∀ x ∈ bs, x.mult = 2 := fun x hx ↦ (h x (List.mem_cons_of_mem _ hx)).resolve_left
        fun hx1 ↦ absurd (hx1 ▸ h2 ▸ hps.1 x.mult (List.mem_map_of_mem hx)) (by decide)
      rw [beq_false_of_ne (by rw [h2]; decide), beq_iff_eq.mpr h2, ite_eq_right (by decide),
        ite_eq_left rfl, List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [hbs2 x hx],
        List.filter_eq_self.mpr fun x hx ↦ by simp [hbs2 x hx], List.nil_append]
private theorem ofComp_blocks_eq_filter {n : ℕ} (c : Composition n) {l : List PolyBlock}
    (hc : c.blocks = l.map fun b ↦ (b.deg : ℕ)) (hm : ∀ b ∈ l, b.mult = 1) :
    (PolyComp.ofComposition c).blocks = l := by
  refine List.ext_getElem (by simp [PolyComp.ofComposition_blocks, hc]) fun i hi1 hi2 ↦ ?_
  have hg := congrArg (fun x : List ℕ ↦ x[i]?) hc
  rw [List.getElem?_eq_getElem (by simpa [PolyComp.ofComposition_blocks] using hi1),
    List.getElem?_map, List.getElem?_eq_getElem hi2, Option.map_some] at hg
  simp only [PolyComp.ofComposition_blocks, List.getElem_pmap]
  exact PolyBlock.ext (PNat.eq (Option.some.inj hg)) (hm _ (List.getElem_mem hi2)).symm
private theorem polyCompOfTypeP_reconstruct {d : ℕ} {δ : PolyComp d} (hP : δ.IsTypeP)
    {k : {k : ℕ // 2 * k ≤ d}} {α : Composition (d - 2 * k.1)} (hα : α.blocks = δ.layerList 1)
    {β : Composition k.1} (hβ : β.blocks = δ.layerList 2) : polyCompOfTypeP d k α β = δ := by
  ext1; rw [polyCompOfTypeP_blocks]
  have h1 := ofComp_blocks_eq_filter α (hα.trans (PolyComp.layerList_def δ 1)) fun _ hb ↦
    beq_iff_eq.mp (List.mem_filter.mp hb).2
  have h2a := ofComp_blocks_eq_filter β (l := (δ.blocks.filter (·.mult == 2)).map fun b ↦
      ⟨b.deg, 1⟩) (by rw [hβ, PolyComp.layerList_def, List.map_map]; rfl) fun _ hb ↦ by
    rcases List.mem_map.mp hb with ⟨_, _, rfl⟩; rfl
  have h2 : ((PolyComp.ofComposition β).adams 2).blocks = δ.blocks.filter (·.mult == 2) := by
    rw [PolyComp.adams_blocks, h2a, List.map_map]
    refine List.ext_getElem (by simp) fun i _ hi2 ↦ ?_; simp only [List.getElem_map, Function.comp]
    exact PolyBlock.ext rfl (beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem hi2)).2).symm
  rw [h1, h2]; exact filter_one_append_two_eq δ.blocks δ.mult_sorted hP
private theorem polyComp_append_len {m₁ m₂ : ℕ} {α : Composition m₁} {β : Composition m₂}
    {l : List PolyBlock} (hb : (PolyComp.ofComposition α).blocks ++
      ((PolyComp.ofComposition β).adams 2).blocks = l) : α.length + β.length = l.length := by
  subst hb; simp [PolyComp.adams_blocks, PolyComp.ofComposition_blocks, Composition.length]
private theorem polyComp_append_left {m₁ m₂ : ℕ} {α : Composition m₁} {β : Composition m₂}
    {l : List PolyBlock} (hb : (PolyComp.ofComposition α).blocks ++
      ((PolyComp.ofComposition β).adams 2).blocks = l) {i : ℕ} (hi : i < α.length)
    (hl : i < l.length) : ((l[i]'hl).deg : ℕ) = α.blocks[i]'hi ∧ (l[i]'hl).mult = 1 := by
  subst hb; rw [List.getElem_append_left
    (by simpa [PolyComp.ofComposition_blocks, Composition.length] using hi)]
  simp [PolyComp.ofComposition_blocks]
private theorem polyComp_append_right {m₁ m₂ : ℕ} {α : Composition m₁} {β : Composition m₂}
    {l : List PolyBlock} (hb : (PolyComp.ofComposition α).blocks ++
      ((PolyComp.ofComposition β).adams 2).blocks = l) {j : ℕ} (hj : j < β.length)
    (hl : α.length + j < l.length) :
    ((l[α.length + j]'hl).deg : ℕ) = β.blocks[j]'hj ∧ (l[α.length + j]'hl).mult = 2 := by
  subst hb
  have hlen : (PolyComp.ofComposition α).blocks.length = α.length := by
    simp [PolyComp.ofComposition_blocks, Composition.length]
  rw [List.getElem_append_right (by omega)]; simp only [hlen, Nat.add_sub_cancel_left]
  simp [PolyComp.adams_blocks, PolyComp.ofComposition_blocks]

private abbrev CompTab (Tab : ℕ → Type) (m : ℕ) : Type :=
  Σ α : Composition m, (i : Fin α.length) → Tab α.blocks[i.1]
private abbrev TypePCompTabState (Tab : ℕ → Type) (d : ℕ) : Type :=
  Σ k : {k : ℕ // 2 * k ≤ d}, CompTab Tab (d - 2 * k.1) × CompTab Tab k.1
private theorem polyCompTab_heq {Tab : ℕ → Type} {d : ℕ}
    {a b : Σ δ : {δ : PolyComp d // δ.IsTypeP}, (i : Fin δ.1.blocks.length) →
      Tab (δ.1.blocks[i.1].deg : ℕ)} (hc : a.1.1.blocks = b.1.1.blocks)
    (ht : ∀ (i₁ : Fin a.1.1.blocks.length) (i₂ : Fin b.1.1.blocks.length), i₁.1 = i₂.1 →
      HEq (a.2 i₁) (b.2 i₂)) : HEq a b := by
  rcases a with ⟨⟨δ₁, _⟩, _⟩; rcases b with ⟨⟨δ₂, _⟩, _⟩; dsimp only at hc
  obtain rfl : δ₁ = δ₂ := PolyComp.ext hc
  exact heq_of_eq (Sigma.ext rfl (heq_of_eq (funext fun i ↦ eq_of_heq (ht i i rfl))))
private theorem compTab_heq {Tab : ℕ → Type} {m : ℕ} {a b : CompTab Tab m}
    (hc : a.1.blocks = b.1.blocks) (ht : ∀ (i₁ : Fin a.1.length) (i₂ : Fin b.1.length),
      i₁.1 = i₂.1 → HEq (a.2 i₁) (b.2 i₂)) : a = b := by
  rcases a with ⟨α₁, _⟩; rcases b with ⟨α₂, _⟩; dsimp only at hc
  obtain rfl : α₁ = α₂ := Composition.ext hc
  exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ eq_of_heq (ht i i rfl)))
private theorem typePCompTabState_ext {Tab : ℕ → Type} {d : ℕ} {s₁ s₂ : TypePCompTabState Tab d}
    (hk : s₁.1.1 = s₂.1.1) (hc₁ : s₁.2.1.1.blocks = s₂.2.1.1.blocks)
    (ht₁ : ∀ (i₁ : Fin s₁.2.1.1.length) (i₂ : Fin s₂.2.1.1.length),
      i₁.1 = i₂.1 → HEq (s₁.2.1.2 i₁) (s₂.2.1.2 i₂)) (hc₂ : s₁.2.2.1.blocks = s₂.2.2.1.blocks)
    (ht₂ : ∀ (j₁ : Fin s₁.2.2.1.length) (j₂ : Fin s₂.2.2.1.length),
      j₁.1 = j₂.1 → HEq (s₁.2.2.2 j₁) (s₂.2.2.2 j₂)) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨k₁, _⟩, _⟩; rcases s₂ with ⟨⟨k₂, _⟩, _⟩; dsimp only at hk hc₁ hc₂; subst hk
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (compTab_heq hc₁ ht₁) (compTab_heq hc₂ ht₂)))
private def typePTabToFun (Tab : ℕ → Type) (castTab : ∀ {a b : ℕ}, a = b → Tab a → Tab b) (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsTypeP},
      (i : Fin δ.1.blocks.length) → Tab (δ.1.blocks[i.1].deg : ℕ)) : TypePCompTabState Tab d :=
  have hs := isTypeP_layerSum_eq p.1.2
  let k : {k : ℕ // 2 * k ≤ d} := ⟨p.1.1.layerSum 2, by omega⟩
  let α : Composition (d - 2 * k.1) := (p.1.1.layer 1).cast (by dsimp [k]; omega)
  have hb := (polyCompOfTypeP_blocks d k α (p.1.1.layer 2)).symm.trans (congrArg PolyComp.blocks
    (polyCompOfTypeP_reconstruct p.1.2 (Composition.cast_blocks _ _) rfl))
  have hsp : α.length + (p.1.1.layer 2).length = p.1.1.blocks.length := polyComp_append_len hb
  ⟨k, ⟨α, fun i ↦ castTab (polyComp_append_left hb i.2 (by have := i.2; omega)).1
      (p.2 ⟨i.1, by have := i.2; omega⟩)⟩, ⟨p.1.1.layer 2, fun j ↦ castTab
      (polyComp_append_right hb j.2 (by have := j.2; omega)).1
      (p.2 ⟨α.length + j.1, by have := j.2; omega⟩)⟩⟩
private def typePTabInvFun (Tab : ℕ → Type) (castTab : ∀ {a b : ℕ}, a = b → Tab a → Tab b) (d : ℕ)
    (s : TypePCompTabState Tab d) :
    Σ δ : {δ : PolyComp d // δ.IsTypeP},
      (i : Fin δ.1.blocks.length) → Tab (δ.1.blocks[i.1].deg : ℕ) :=
  let δ := polyCompOfTypeP d s.1 s.2.1.1 s.2.2.1
  have hb := (polyCompOfTypeP_blocks d s.1 s.2.1.1 s.2.2.1).symm
  have hbl : s.2.1.1.length + s.2.2.1.length = δ.blocks.length := polyComp_append_len hb
  ⟨⟨δ, polyCompOfTypeP_isTypeP d s.1 s.2.1.1 s.2.2.1⟩, fun i ↦ if hi : i.1 < s.2.1.1.length then
      castTab (polyComp_append_left hb hi i.2).1.symm (s.2.1.2 ⟨i.1, hi⟩)
    else have hi' : i.1 < δ.blocks.length := i.2
      have hj : i.1 - s.2.1.1.length < s.2.2.1.length := by omega
      have hbj : s.2.1.1.length + (i.1 - s.2.1.1.length) < δ.blocks.length := by omega
      castTab ((polyComp_append_right hb hj hbj).1.symm.trans (congrArg
        (fun b : PolyBlock ↦ (b.deg : ℕ)) (getElem_congr_idx _ hbj hi' (by omega))))
        (s.2.2.2 ⟨i.1 - s.2.1.1.length, hj⟩)⟩
private def typePTabEquiv (Tab : ℕ → Type) (castTab : ∀ {a b : ℕ}, a = b → Tab a → Tab b)
    (cast_heq : ∀ {a b : ℕ} (h : a = b) (x : Tab a), HEq (castTab h x) x) (d : ℕ) :
    (Σ δ : {δ : PolyComp d // δ.IsTypeP},
      (i : Fin δ.1.blocks.length) → Tab (δ.1.blocks[i.1].deg : ℕ)) ≃ TypePCompTabState Tab d where
  toFun := typePTabToFun Tab castTab d; invFun := typePTabInvFun Tab castTab d
  left_inv p := by
    rcases p with ⟨δ, T⟩; dsimp only [typePTabToFun, typePTabInvFun]
    have hs := isTypeP_layerSum_eq δ.2
    refine eq_of_heq (polyCompTab_heq (congrArg PolyComp.blocks (polyCompOfTypeP_reconstruct δ.2
      (k := ⟨δ.1.layerSum 2, by omega⟩) (Composition.cast_blocks _ _) rfl)) fun i₁ i₂ hi ↦ ?_)
    dsimp only; split_ifs with hlt
    exacts [(cast_heq _ _).trans ((cast_heq _ _).trans (fun_heq_of_idx T (Fin.ext hi))),
      (cast_heq _ _).trans ((cast_heq _ _).trans
        (fun_heq_of_idx T (Fin.ext (by dsimp only; omega))))]
  right_inv s := by
    rcases s with ⟨⟨k, hk⟩, ⟨α, f₁⟩, ⟨β, f₂⟩⟩; dsimp only [typePTabToFun, typePTabInvFun]
    have hsum : (polyCompOfTypeP d ⟨k, hk⟩ α β).layerSum 1 +
        2 * (polyCompOfTypeP d ⟨k, hk⟩ α β).layerSum 2 = d :=
      isTypeP_layerSum_eq (polyCompOfTypeP_isTypeP d ⟨k, hk⟩ α β)
    have hk' : (polyCompOfTypeP d ⟨k, hk⟩ α β).layerSum 2 = k := by
      rw [PolyComp.layerSum_def, polyCompOfTypeP_layerList_two]; exact β.blocks_sum
    have hlen1 : ∀ {m : ℕ} (h : (polyCompOfTypeP d ⟨k, hk⟩ α β).layerSum 1 = m),
        (((polyCompOfTypeP d ⟨k, hk⟩ α β).layer 1).cast h).length = α.length := fun _ ↦ by
      rw [Composition.length, Composition.cast_blocks, ← Composition.length,
        polyCompOfTypeP_layer_one_length]
    refine typePCompTabState_ext hk'
      (by rw [Composition.cast_blocks, PolyComp.layer_blocks, polyCompOfTypeP_layerList_one])
      (fun i₁ i₂ hi ↦ by
        dsimp only; split_ifs with hlt
        · exact (cast_heq _ _).trans ((cast_heq _ _).trans (fun_heq_of_idx f₁ (Fin.ext hi)))
        · exact absurd (lt_of_lt_of_eq i₁.2 (hlen1 (by dsimp only; omega))) hlt)
      (by rw [PolyComp.layer_blocks, polyCompOfTypeP_layerList_two])
      (fun j₁ j₂ hj ↦ by
        dsimp only; split_ifs with hlt
        · rw [hlen1 (by omega)] at hlt; omega
        · exact (cast_heq _ _).trans ((cast_heq _ _).trans
            (fun_heq_of_idx f₂ (Fin.ext (by dsimp only; rw [hlen1 (by omega)]; omega)))))
private theorem typePTabEquiv_weighted_sum {Tab : ℕ → Type}
    (castTab : ∀ {a b : ℕ}, a = b → Tab a → Tab b)
    (cast_heq : ∀ {a b : ℕ} (h : a = b) (x : Tab a), HEq (castTab h x) x) {M : Type*}
    [AddCommMonoid M] (wt : ℕ+ → ∀ {n : ℕ}, Tab n → M)
    (hwt : ∀ (r : ℕ+) {a b : ℕ} (h : a = b) (x : Tab a), wt r (castTab h x) = wt r x) {d : ℕ}
    (p : Σ δ : {δ : PolyComp d // δ.IsTypeP},
      (i : Fin δ.1.blocks.length) → Tab (δ.1.blocks[i.1].deg : ℕ)) :
    (∑ i : Fin p.1.1.blocks.length, wt p.1.1.blocks[i.1].mult (p.2 i)) =
      (∑ i : Fin (typePTabEquiv Tab castTab cast_heq d p).2.1.1.length,
          wt 1 ((typePTabEquiv Tab castTab cast_heq d p).2.1.2 i)) +
        ∑ j : Fin (typePTabEquiv Tab castTab cast_heq d p).2.2.1.length,
          wt 2 ((typePTabEquiv Tab castTab cast_heq d p).2.2.2 j) := by
  rcases p with ⟨δ, T⟩; have hs := isTypeP_layerSum_eq δ.2
  let k : {k : ℕ // 2 * k ≤ d} := ⟨δ.1.layerSum 2, by omega⟩
  let α : Composition (d - 2 * k.1) := (δ.1.layer 1).cast (by dsimp [k]; omega)
  have hb := (polyCompOfTypeP_blocks d k α (δ.1.layer 2)).symm.trans
    (congrArg PolyComp.blocks (polyCompOfTypeP_reconstruct δ.2 (Composition.cast_blocks _ _) rfl))
  have hsp : α.length + (δ.1.layer 2).length = δ.1.blocks.length := polyComp_append_len hb
  have hlhs : (∑ i : Fin δ.1.blocks.length, wt δ.1.blocks[i.1].mult (T i)) =
      (∑ i : Fin α.length, wt 1 (T ⟨i.1, by have := i.2; omega⟩)) +
        ∑ j : Fin (δ.1.layer 2).length, wt 2 (T ⟨α.length + j.1, by have := j.2; omega⟩) := by
    refine (Fintype.sum_equiv (Fin.castOrderIso hsp.symm).toEquiv
      (fun i ↦ wt δ.1.blocks[i.1].mult (T i))
      (fun x ↦ wt (δ.1.blocks[x.1]'(by have := x.2; omega)).mult
        (T ⟨x.1, by have := x.2; omega⟩)) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · dsimp only [Fin.castAdd, Fin.castLE]
      rw [(polyComp_append_left hb i.2 (by have := i.2; omega)).2]
    · dsimp only [Fin.natAdd]
      rw [(polyComp_append_right hb i.2 (by have := i.2; omega)).2]
  have hr1 : (∑ i : Fin (typePTabEquiv Tab castTab cast_heq d ⟨δ, T⟩).2.1.1.length,
      wt 1 ((typePTabEquiv Tab castTab cast_heq d ⟨δ, T⟩).2.1.2 i)) =
      ∑ i : Fin α.length, wt 1 (T ⟨i.1, by have := i.2; omega⟩) := by
    dsimp only [typePTabEquiv, typePTabToFun, Equiv.coe_fn_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hwt 1]
  have hr2 : (∑ j : Fin (typePTabEquiv Tab castTab cast_heq d ⟨δ, T⟩).2.2.1.length,
      wt 2 ((typePTabEquiv Tab castTab cast_heq d ⟨δ, T⟩).2.2.2 j)) =
      ∑ j : Fin (δ.1.layer 2).length, wt 2 (T ⟨α.length + j.1, by have := j.2; omega⟩) := by
    dsimp only [typePTabEquiv, typePTabToFun, Equiv.coe_fn_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hwt 2]
  exact hlhs.trans (congrArg₂ (· + ·) hr1.symm hr2.symm)
private def unitComp (m : ℕ) : Composition m :=
  ⟨if 0 < m then [m] else [], fun {i} hx ↦ by by_cases hm : 0 < m <;> simp_all,
    by by_cases hm : 0 < m <;> simp [hm, Nat.eq_zero_of_not_pos]⟩
private theorem unitComp_length_le_one (m : ℕ) : (unitComp m).length ≤ 1 := by
  by_cases hm : 0 < m <;> simp [unitComp, hm, Composition.length]
private theorem eq_unitComp_of_length_le_one {m : ℕ} (c : Composition m) (h : c.length ≤ 1) :
    c = unitComp m := by
  ext1; by_cases hm : 0 < m
  · have h0 := (Composition.length_pos_iff c).mpr hm
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (c.blocks_length.trans (by omega))
    have hs := c.blocks_sum; rw [ha, List.sum_singleton] at hs; simp [unitComp, hm, ha, hs]
  · obtain rfl := Nat.eq_zero_of_not_pos hm; simp [unitComp, c.blocks_eq_nil.mpr rfl]
private def unitCompTabEquiv (Tab : ℕ → Type) (castTab : ∀ {a b : ℕ}, a = b → Tab a → Tab b)
    (cast_heq : ∀ {a b : ℕ} (h : a = b) (x : Tab a), HEq (castTab h x) x)
    (def0 : Tab 0) (uniq0 : ∀ x : Tab 0, x = def0) (m : ℕ) :
    {L : CompTab Tab m // L.1.length ≤ 1} ≃ Tab m where
  toFun L := if hm : 0 < m then
      have h0 : 0 < L.1.1.length := (Composition.length_pos_iff L.1.1).mpr hm
      have h1 : L.1.1.blocks.length = 1 := by have := L.2; rw [L.1.1.blocks_length]; omega
      have hdeg : L.1.1.blocks[0]'(by rw [h1]; exact Nat.one_pos) = m := by
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
        have hs := L.1.1.blocks_sum; rw [ha, List.sum_singleton] at hs; simp [ha, hs]
      castTab hdeg (L.1.2 ⟨0, h0⟩)
    else castTab (Nat.eq_zero_of_not_pos hm).symm def0
  invFun T := ⟨⟨unitComp m, fun j ↦ if hm : 0 < m then
      have hb : (unitComp m).blocks = [m] := by simp [unitComp, hm]
      have hj0 : j.1 = 0 := by
        have hlt : j.1 < (unitComp m).blocks.length := (unitComp m).blocks_length.symm ▸ j.2
        rw [hb, List.length_singleton] at hlt; omega
      castTab (by rw [getElem_congr_idx _ ((unitComp m).blocks_length.symm ▸ j.2)
        (by rw [hb]; exact Nat.one_pos) hj0]; simp [hb]) T
    else absurd j.2 (by
      obtain rfl := Nat.eq_zero_of_not_pos hm; simp [unitComp, Composition.length])⟩,
    unitComp_length_le_one m⟩
  left_inv L := Subtype.ext (compTab_heq (congrArg Composition.blocks
    (eq_unitComp_of_length_le_one L.1.1 L.2).symm) fun i₁ i₂ _ ↦ by
    dsimp only; by_cases hm : 0 < m
    · rw [dite_eq_left hm, dite_eq_left hm]
      have hlen1 : L.1.1.length = 1 := by
        have := (Composition.length_pos_iff L.1.1).mpr hm; have := L.2; omega
      exact (cast_heq _ _).trans ((cast_heq _ _).trans
        (fun_heq_of_idx L.1.2 (Fin.ext (by have := i₂.2; omega))))
    · exfalso; obtain rfl := Nat.eq_zero_of_not_pos hm; have hi1 := i₁.2
      simp [unitComp, Composition.length] at hi1)
  right_inv T := by
    dsimp only; by_cases hm : 0 < m
    · rw [dite_eq_left hm, dite_eq_left hm]; exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ T))
    · rw [dite_eq_right hm]; obtain rfl := Nat.eq_zero_of_not_pos hm
      exact (eq_of_heq (cast_heq _ def0)).trans (uniq0 T).symm
private theorem unitCompTabEquiv_sum {Tab : ℕ → Type} (castTab : ∀ {a b : ℕ}, a = b → Tab a → Tab b)
    (cast_heq : ∀ {a b : ℕ} (h : a = b) (x : Tab a), HEq (castTab h x) x)
    (def0 : Tab 0) (uniq0 : ∀ x : Tab 0, x = def0) {M : Type*} [AddCommMonoid M]
    (wt : ∀ {n : ℕ}, Tab n → M) (hwt : ∀ {a b : ℕ} (h : a = b) (x : Tab a), wt (castTab h x) = wt x)
    (hwt0 : wt def0 = 0) {m : ℕ} (L : {L : CompTab Tab m // L.1.length ≤ 1}) :
    (∑ j : Fin L.1.1.length, wt (L.1.2 j)) =
      wt (unitCompTabEquiv Tab castTab cast_heq def0 uniq0 m L) := by
  dsimp only [unitCompTabEquiv, Equiv.coe_fn_mk]; by_cases hm : 0 < m
  · rw [dite_eq_left hm, hwt]
    have h0 : 0 < L.1.1.length := (Composition.length_pos_iff L.1.1).mpr hm
    have hlen1 : L.1.1.length = 1 := by have := L.2; omega
    exact Finset.sum_eq_single_of_mem (f := fun j ↦ wt (L.1.2 j)) ⟨0, h0⟩ (Finset.mem_univ _)
      fun j _ hj ↦ absurd (Fin.ext (by have := j.2; omega)) hj
  · rw [dite_eq_right hm, hwt, hwt0]; obtain rfl := Nat.eq_zero_of_not_pos hm
    have hlen0 : L.1.1.length = 0 := L.1.1.length_eq_zero.mpr rfl
    exact Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega)

/-! ### Section 4.3: Sign-Reversing Involution $\sigma^{E^+}_E$ (`ssec:U-E`) -/

private abbrev TypeEPSBTState (d : ℕ) : Type :=
  Σ k : {k : ℕ // 2 * k ≤ d}, CompSBT (d - 2 * k.1) × SBT k.1
private abbrev fixedWbt {m : ℕ} (C : CompSBT m) (h : strictStackOrSlash C = C) : WBT m :=
  strictStackOrSlashFixedEquiv m ⟨C, h⟩
private abbrev sbtPTab (d : ℕ) :=
  typePTabEquiv SBT (fun h x ↦ x.cast h) (fun h x ↦ by subst h; exact heq_of_eq (SBT.cast_rfl x)) d
private def sbtUnit (m : ℕ) :=
  unitCompTabEquiv SBT (fun h x ↦ x.cast h)
    (fun h x ↦ by subst h; exact heq_of_eq (SBT.cast_rfl x))
    SBT.empty (fun x ↦ Subsingleton.elim x SBT.empty) m
private def typeEEquiv1 (d : ℕ) :
    (Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1) ≃
      {p : Σ δ : {δ : PolyComp d // δ.IsTypeP}, (i : Fin δ.1.blocks.length) →
        SBT (δ.1.blocks[i.1].deg : ℕ) // (p.1.1.layer 2).length ≤ 1} where
  toFun p := ⟨⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩, by
    simpa [Composition.length, PolyComp.layerList_def] using p.1.2.2⟩
  invFun q := ⟨⟨q.1.1.1, q.1.1.2, by
    simpa [Composition.length, PolyComp.layerList_def] using q.2⟩, ⟨q.1.2⟩⟩
  left_inv _ := rfl; right_inv _ := rfl
private def typeEEquiv2 (d : ℕ) :
    {s : TypePCompTabState SBT d // s.2.2.1.length ≤ 1} ≃ TypeEPSBTState d where
  toFun s := ⟨s.1.1, ⟨s.1.2.1.1, s.1.2.1.2⟩, sbtUnit s.1.1.1 ⟨s.1.2.2, s.2⟩⟩
  invFun t := ⟨⟨t.1, ⟨t.2.1.comp, t.2.1.tabs⟩, ((sbtUnit t.1.1).symm t.2.2).1⟩,
    ((sbtUnit t.1.1).symm t.2.2).2⟩
  left_inv := fun ⟨⟨k, _, L₂⟩, hs⟩ ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq (Prod.ext rfl
    (congrArg Subtype.val ((sbtUnit k.1).left_inv ⟨L₂, hs⟩)))))
  right_inv := fun ⟨k, _, T₂⟩ ↦
    Sigma.ext rfl (heq_of_eq (Prod.ext rfl ((sbtUnit k.1).right_inv T₂)))
private def typeEPairEquiv (d : ℕ) :
    (Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1) ≃ TypeEPSBTState d :=
  (typeEEquiv1 d).trans ((Equiv.subtypeEquiv (sbtPTab d)
    (p := fun x ↦ (x.1.1.layer 2).length ≤ 1) (q := fun s ↦ s.2.2.1.length ≤ 1)
    fun _ ↦ Iff.rfl).trans (typeEEquiv2 d))
private theorem typeEPairEquiv_monom (d : ℕ) (p : Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1) :
    (typeEPairEquiv d p).2.1.monom + 2 • (typeEPairEquiv d p).2.2.monom = p.2.monom := by
  have hm := typePTabEquiv_weighted_sum (fun h (x : SBT _) ↦ x.cast h)
    (fun h x ↦ by subst h; exact heq_of_eq (SBT.cast_rfl x)) (fun r {_} T ↦ (r : ℕ) • T.monom)
    (fun r _ _ h x ↦ by simp [SBT.monom_cast]) ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩
  simp only [one_smul, PNat.val_ofNat] at hm
  rw [PSBT.monom_def, hm]
  have h1 : (typeEPairEquiv d p).2.1.monom =
      ∑ i : Fin (sbtPTab d ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩).2.1.1.length,
        ((sbtPTab d ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩).2.1.2 i).monom := by
    rw [CompSBT.monom_def]; rfl
  have h2 : (typeEPairEquiv d p).2.2.monom =
      ∑ j : Fin (sbtPTab d ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩).2.2.1.length,
        ((sbtPTab d ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩).2.2.2 j).monom := by
    change (sbtUnit _ ⟨_, _⟩).monom = _
    rw [sbtUnit]
    exact (unitCompTabEquiv_sum _ (fun h x ↦ by subst h; exact heq_of_eq (SBT.cast_rfl x))
      _ _ SBT.monom (fun h x ↦ SBT.monom_cast h x) SBT.monom_empty _).symm
  rw [h1, h2, ← Finset.smul_sum]
private theorem typeEPairEquiv_totalBars (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1) :
    (typeEPairEquiv d p).2.1.totalBars + (typeEPairEquiv d p).2.2.numRows = p.2.totalBars := by
  have hs := typePTabEquiv_weighted_sum (fun h (x : SBT _) ↦ x.cast h)
    (fun h x ↦ by subst h; exact heq_of_eq (SBT.cast_rfl x)) (fun _ {_} T ↦ T.numRows)
    (fun _ _ _ h x ↦ by simp [SBT.numRows_apply]) ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩
  rw [PSBT.totalBars_def, hs]
  have h1 : (typeEPairEquiv d p).2.1.totalBars =
      ∑ i : Fin (sbtPTab d ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩).2.1.1.length,
        ((sbtPTab d ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩).2.1.2 i).numRows := by
    rw [CompSBT.totalBars_def]; rfl
  have h2 : (typeEPairEquiv d p).2.2.numRows =
      ∑ j : Fin (sbtPTab d ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩).2.2.1.length,
        ((sbtPTab d ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩).2.2.2 j).numRows := by
    change (sbtUnit _ ⟨_, _⟩).numRows = _
    rw [sbtUnit]
    exact (unitCompTabEquiv_sum _ (fun h x ↦ by subst h; exact heq_of_eq (SBT.cast_rfl x))
      _ _ SBT.numRows (fun h x ↦ by simp [SBT.numRows_apply])
      (by rw [SBT.numRows_apply, SBT.empty_toWBT, WBT.empty_bars, List.length_nil]) _).symm
  rw [h1, h2]
private theorem typeEPairEquiv_layer1_length (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1) :
    (typeEPairEquiv d p).2.1.length = (p.1.1.layer 1).length := by
  rw [CompSBT.length_apply]; rfl
private theorem typeEPSBTState_ext {d : ℕ} {s₁ s₂ : TypeEPSBTState d}
    (h1 : s₁.2.1.toGroups = s₂.2.1.toGroups) (h2 : s₁.2.2.toWBT.bars = s₂.2.2.toWBT.bars) :
    s₁ = s₂ := by
  rcases s₁ with ⟨⟨k₁, _⟩, _, T₁⟩; rcases s₂ with ⟨⟨k₂, _⟩, _, T₂⟩; dsimp only at h1 h2
  have hk : k₁ = k₂ := by
    have hs := congrArg (fun l : List Bar ↦ (l.map Bar.lenNat).sum) h2
    rwa [T₁.toWBT.sum_len, T₂.toWBT.sum_len] at hs
  subst hk
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (CompSBT.ext_toGroups h1) (SBT.ext (WBT.ext h2))))
private theorem fixed_compSBT_toGroups_eq {m₁ m₂ : ℕ} {C : CompSBT m₁}
    (hfix : strictStackOrSlash C = C) {W : WBT m₂} (hb : W.bars = (fixedWbt C hfix).bars) :
    ((strictStackOrSlashFixedEquiv m₂).symm W).1.toGroups = C.toGroups := by
  have hm : m₂ = m₁ := by
    have h := congrArg (fun l : List Bar ↦ (l.map Bar.lenNat).sum) hb
    rwa [W.sum_len, (fixedWbt C hfix).sum_len] at h
  subst hm; rw [WBT.ext hb, (strictStackOrSlashFixedEquiv m₂).symm_apply_apply]
private theorem fixed_symm_bars {m₁ m₂ : ℕ} (h : m₁ = m₂) (W : WBT m₁)
    (hfix : strictStackOrSlash ((strictStackOrSlashFixedEquiv m₂).symm (W.cast h)).1 =
      ((strictStackOrSlashFixedEquiv m₂).symm (W.cast h)).1) :
    (fixedWbt ((strictStackOrSlashFixedEquiv m₂).symm (W.cast h)).1 hfix).bars = W.bars :=
  (congrArg WBT.bars ((strictStackOrSlashFixedEquiv m₂).apply_symm_apply (W.cast h))).trans
    (WBT.cast_bars h W)
private def typeE_movePair {d : ℕ} (s : TypeEPSBTState d) (hfix : strictStackOrSlash s.2.1 = s.2.1)
    (B : Bar) (hB : 2 ≤ (fixedWbt s.2.1 hfix).bars.count B)
    (hV : ∀ hne : s.2.2.toWBT.bars ≠ [], B < s.2.2.toWBT.bars.head hne) : TypeEPSBTState d :=
  have h2B : 2 * B.lenNat ≤ d - 2 * s.1.1 := wbt_len_twice_le_of_count (fixedWbt s.2.1 hfix) hB
  let k' : {k : ℕ // 2 * k ≤ d} := ⟨s.1.1 + B.lenNat, by have := s.1.2; omega⟩
  have hnd : (wbtInsert B s.2.2.toWBT).bars.Nodup := by
    by_cases hne : s.2.2.toWBT.bars = []
    · rw [wbt_insert_bars, hne, insertSortedWeak_nil]; exact List.nodup_singleton B
    · exact wbt_insert_head_lt_nodup s.2.2.toWBT hne ((WBT.isStrict_iff_nodup _).mp s.2.2.strict)
        (hV hne)
  ⟨k', ((strictStackOrSlashFixedEquiv (d - 2 * k'.1)).symm
    ((wbtErasePair B (fixedWbt s.2.1 hfix) hB).cast (by dsimp [k']; omega))).1,
    ⟨wbtInsert B s.2.2.toWBT, (WBT.isStrict_iff_nodup _).mpr hnd⟩⟩
private def typeE_moveHead {d : ℕ} (s : TypeEPSBTState d) (hfix : strictStackOrSlash s.2.1 = s.2.1)
    (hV : s.2.2.toWBT.bars ≠ []) : TypeEPSBTState d :=
  let C := s.2.2.toWBT.bars.head hV
  have hClen : C.lenNat ≤ s.1.1 := wbt_erase_head_nodup_len s.2.2.toWBT hV
  have hs1 := s.1.2; let k' : {k : ℕ // 2 * k ≤ d} := ⟨s.1.1 - C.lenNat, by omega⟩
  ⟨k', ((strictStackOrSlashFixedEquiv (d - 2 * k'.1)).symm
    ((wbtInsertTwice C (fixedWbt s.2.1 hfix)).cast
      (by dsimp [k']; have := Bar.lenNat_apply C; omega))).1,
    ⟨wbtEraseHeadNodup s.2.2.toWBT hV, (WBT.isStrict_iff_nodup _).mpr
      (wbt_erase_head_nodup_flag s.2.2.toWBT hV ((WBT.isStrict_iff_nodup _).mp s.2.2.strict))⟩⟩
private def typeEStateInv {d : ℕ} (s : TypeEPSBTState d) : TypeEPSBTState d :=
  if hfix : strictStackOrSlash s.2.1 = s.2.1 then
    match hpair : firstAdjPair? (fixedWbt s.2.1 hfix).bars with
    | none => if hV : s.2.2.toWBT.bars = [] then s else typeE_moveHead s hfix hV
    | some B => if hV : s.2.2.toWBT.bars = [] then
        typeE_movePair s hfix B (firstAdjPair_some_count_ge_two hpair) (fun hne ↦ absurd hV hne)
      else if hlt : B < s.2.2.toWBT.bars.head hV then
        typeE_movePair s hfix B (firstAdjPair_some_count_ge_two hpair) (fun _ ↦ hlt)
      else typeE_moveHead s hfix hV
  else ⟨s.1, strictStackOrSlash s.2.1, s.2.2⟩
private theorem typeEStateInv_of_pair {d : ℕ} (s : TypeEPSBTState d)
    (hfix : strictStackOrSlash s.2.1 = s.2.1) {B : Bar}
    (hpair : firstAdjPair? (fixedWbt s.2.1 hfix).bars = some B)
    (hlt : ∀ hne : s.2.2.toWBT.bars ≠ [], B < s.2.2.toWBT.bars.head hne) :
    typeEStateInv s = typeE_movePair s hfix B (firstAdjPair_some_count_ge_two hpair) hlt := by
  dsimp only [typeEStateInv]; rw [dite_eq_left hfix]; split
  · rename_i h'; rw [hpair] at h'; cases h'
  · rename_i B' h'; obtain rfl := Option.some.inj (h'.symm.trans hpair)
    by_cases hV : s.2.2.toWBT.bars = []
    exacts [dite_eq_left hV, by rw [dite_eq_right hV, dite_eq_left (hlt hV)]]
private theorem typeEStateInv_of_head {d : ℕ} (s : TypeEPSBTState d)
    (hfix : strictStackOrSlash s.2.1 = s.2.1) (hV : s.2.2.toWBT.bars ≠ [])
    (hle : ∀ B, firstAdjPair? (fixedWbt s.2.1 hfix).bars = some B → s.2.2.toWBT.bars.head hV ≤ B) :
    typeEStateInv s = typeE_moveHead s hfix hV := by
  dsimp only [typeEStateInv]; rw [dite_eq_left hfix]; split
  · exact dite_eq_right hV
  · rename_i B hpair; rw [dite_eq_right hV, dite_eq_right (not_lt.mpr (hle B hpair))]
private theorem typeEStateInv_cases {d : ℕ} (s : TypeEPSBTState d) :
    (strictStackOrSlash s.2.1 ≠ s.2.1 ∧ typeEStateInv s = ⟨s.1, strictStackOrSlash s.2.1, s.2.2⟩) ∨
    (∃ hfix : strictStackOrSlash s.2.1 = s.2.1, firstAdjPair? (fixedWbt s.2.1 hfix).bars = none ∧
      s.2.2.toWBT.bars = [] ∧ typeEStateInv s = s) ∨
    (∃ (hfix : strictStackOrSlash s.2.1 = s.2.1) (B : Bar)
      (hB : 2 ≤ (fixedWbt s.2.1 hfix).bars.count B)
      (hlt : ∀ hne : s.2.2.toWBT.bars ≠ [], B < s.2.2.toWBT.bars.head hne),
      firstAdjPair? (fixedWbt s.2.1 hfix).bars = some B ∧
      typeEStateInv s = typeE_movePair s hfix B hB hlt) ∨
    (∃ (hfix : strictStackOrSlash s.2.1 = s.2.1) (hV : s.2.2.toWBT.bars ≠ []),
      (∀ B, firstAdjPair? (fixedWbt s.2.1 hfix).bars = some B → s.2.2.toWBT.bars.head hV ≤ B) ∧
      typeEStateInv s = typeE_moveHead s hfix hV) := by
  by_cases hfix : strictStackOrSlash s.2.1 = s.2.1
  swap; · exact Or.inl ⟨hfix, by dsimp only [typeEStateInv]; exact dite_eq_right hfix⟩
  cases hpair : firstAdjPair? (fixedWbt s.2.1 hfix).bars with
  | none =>
    by_cases hV : s.2.2.toWBT.bars = []
    · refine Or.inr (Or.inl ⟨hfix, hpair, hV, ?_⟩)
      dsimp only [typeEStateInv]; rw [dite_eq_left hfix]; split
      · exact dite_eq_left hV
      · next _ h' => rw [hpair] at h'; cases h'
    · have hnone : ∀ B, firstAdjPair? (fixedWbt s.2.1 hfix).bars = some B →
          s.2.2.toWBT.bars.head hV ≤ B := fun _ h ↦ by rw [hpair] at h; cases h
      exact Or.inr (Or.inr (Or.inr ⟨hfix, hV, hnone, typeEStateInv_of_head s hfix hV hnone⟩))
  | some B =>
    by_cases hlt : ∀ hne : s.2.2.toWBT.bars ≠ [], B < s.2.2.toWBT.bars.head hne
    · exact Or.inr (Or.inr (Or.inl ⟨hfix, B, firstAdjPair_some_count_ge_two hpair, hlt, hpair,
        typeEStateInv_of_pair s hfix hpair hlt⟩))
    · obtain ⟨hV, hnot⟩ := not_forall.mp hlt
      have hle : ∀ B', firstAdjPair? (fixedWbt s.2.1 hfix).bars = some B' →
          s.2.2.toWBT.bars.head hV ≤ B' := fun B' hB' ↦
        (Option.some.inj (hB'.symm.trans hpair)) ▸ not_lt.mp hnot
      exact Or.inr (Or.inr (Or.inr ⟨hfix, hV, hle, typeEStateInv_of_head s hfix hV hle⟩))
private theorem typeEStateInv_involutive {d : ℕ} (s : TypeEPSBTState d) :
    typeEStateInv (typeEStateInv s) = s := by
  rcases typeEStateInv_cases s with ⟨hnf, heq⟩ | ⟨_, _, _, hfix⟩ |
      ⟨hfix, B, hB, hlt, hpair, heq⟩ | ⟨hfix, hV, hle, heq⟩
  · rw [heq]; dsimp only [typeEStateInv]
    rw [dite_eq_right (by rw [strictStackOrSlash_involutive]; exact hnf.symm)]
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (strictStackOrSlash_involutive _) rfl))
  · rw [hfix, hfix]
  · rw [heq]; set q := typeE_movePair s hfix B hB hlt; set W₁ := fixedWbt s.2.1 hfix
    have hq_fix : strictStackOrSlash q.2.1 = q.2.1 := ((strictStackOrSlashFixedEquiv _).symm _).2
    have hq_W : (fixedWbt q.2.1 hq_fix).bars = erasePairOnce B W₁.bars :=
      (fixed_symm_bars _ _ hq_fix).trans (wbt_erase_pair_bars B W₁ hB)
    have hq_V : q.2.2.toWBT.bars = B :: s.2.2.toWBT.bars := by
      dsimp only [q, typeE_movePair]; by_cases hV : s.2.2.toWBT.bars = []
      exacts [by rw [wbt_insert_bars, hV, insertSortedWeak_nil],
        wbt_insert_head_lt_bars s.2.2.toWBT hV (hlt hV)]
    have hq_ne : q.2.2.toWBT.bars ≠ [] := by rw [hq_V]; exact List.cons_ne_nil _ _
    have hq_head : q.2.2.toWBT.bars.head hq_ne = B := by simp only [hq_V, List.head_cons]
    have hq_le : ∀ U, firstAdjPair? (fixedWbt q.2.1 hq_fix).bars = some U →
        q.2.2.toWBT.bars.head hq_ne ≤ U := fun U hU ↦ by
      rw [hq_head]; rw [hq_W] at hU; have hU2 := firstAdjPair_some_count_ge_two hU
      exact firstAdjPair_some_min_dup W₁.sorted hpair U (if hUB : U = B then hUB ▸ hB else by
        rwa [erasePairOnce_count_of_ne hUB] at hU2)
    rw [typeEStateInv_of_head q hq_fix hq_ne hq_le]
    refine typeEPSBTState_ext (fixed_compSBT_toGroups_eq hfix (by
        dsimp only [typeE_moveHead]; rw [WBT.cast_bars, wbt_insert_twice_bars, hq_head, hq_W]
        exact insertSortedWeak_twice_erasePairOnce W₁.sorted hB))
      (by dsimp only [typeE_moveHead]; rw [wbt_erase_head_nodup_bars, hq_V, List.tail_cons])
  · rw [heq]; set q := typeE_moveHead s hfix hV; set W₁ := fixedWbt s.2.1 hfix
    set C := s.2.2.toWBT.bars.head hV
    have hq_fix : strictStackOrSlash q.2.1 = q.2.1 := ((strictStackOrSlashFixedEquiv _).symm _).2
    have hq_W : (fixedWbt q.2.1 hq_fix).bars = insertSortedWeak C (insertSortedWeak C W₁.bars) :=
      (fixed_symm_bars _ _ hq_fix).trans (wbt_insert_twice_bars C W₁)
    have hq_pair : firstAdjPair? (fixedWbt q.2.1 hq_fix).bars = some C := by
      rw [hq_W]; refine wbt_insert_twice_firstAdjPair W₁.sorted ?_
      cases h : firstAdjPair? W₁.bars with
      | none => exact Or.inl rfl | some U => exact Or.inr ⟨U, rfl, hle U h⟩
    have hq_V : q.2.2.toWBT.bars = s.2.2.toWBT.bars.tail := by
      dsimp only [q, typeE_moveHead]; rw [wbt_erase_head_nodup_bars]
    rw [typeEStateInv_of_pair q hq_fix hq_pair fun hne ↦ wbt_bars_head_lt_of_nodup s.2.2.toWBT hV
      ((WBT.isStrict_iff_nodup _).mp s.2.2.strict) (hq_V ▸ List.head_mem hne)]
    refine typeEPSBTState_ext (fixed_compSBT_toGroups_eq hfix (by
        dsimp only [typeE_movePair]; rw [WBT.cast_bars, wbt_erase_pair_bars, hq_W]
        exact erasePairOnce_insertSortedWeak_twice C W₁.bars))
      (by dsimp only [typeE_movePair]; rw [wbt_insert_bars, hq_V]
          exact wbt_insert_head_erase_head s.2.2.toWBT hV)
private theorem typeEStateInv_monom {d : ℕ} (s : TypeEPSBTState d) :
    (typeEStateInv s).2.1.monom + 2 • (typeEStateInv s).2.2.monom =
      s.2.1.monom + 2 • s.2.2.monom := by
  rcases typeEStateInv_cases s with ⟨_, heq⟩ | ⟨_, _, _, hfix⟩ |
      ⟨hfix, B, hB, _, _, heq⟩ | ⟨hfix, hV, _, heq⟩
  · rw [heq]; dsimp only; rw [strictStackOrSlash_monom]
  · rw [hfix]
  · rw [heq]; dsimp only [typeE_movePair]
    rw [strictStackOrSlashFixedEquiv_symm_monom, WBT.monom_cast, SBT.monom_def, wbt_insert_monom,
      SBT.monom_toWBT, smul_add, ← add_assoc, wbt_erase_pair_monom B _ hB,
      strictStackOrSlashFixedEquiv_monom]
  · rw [heq]; dsimp only [typeE_moveHead]
    rw [strictStackOrSlashFixedEquiv_symm_monom, WBT.monom_cast, wbt_insert_twice_monom,
      strictStackOrSlashFixedEquiv_monom, SBT.monom_def, add_right_comm, ← smul_add,
      add_comm _ s.2.1.monom, wbt_erase_head_nodup_monom _ hV, SBT.monom_toWBT]
private theorem typeEStateInv_sgn_neg (R : Type*) [CommRing R] {d : ℕ} (s : TypeEPSBTState d)
    (hne : typeEStateInv s ≠ s) : (-1 : R) ^ ((typeEStateInv s).2.1.length +
      ((typeEStateInv s).2.1.totalBars + (typeEStateInv s).2.2.numRows)) =
      -(-1 : R) ^ (s.2.1.length + (s.2.1.totalBars + s.2.2.numRows)) := by
  rcases typeEStateInv_cases s with ⟨hnf, heq⟩ | ⟨_, _, _, hfix⟩ |
      ⟨hfix, _, _, _, _, heq⟩ | ⟨hfix, hV, _, heq⟩
  · rw [heq]; dsimp only; rw [strictStackOrSlash_totalBars, pow_add, pow_add, pow_add, pow_add,
      strictStackOrSlash_neg_pow_length R hnf, neg_mul]
  · exact absurd hfix hne
  · rw [heq]; dsimp only [typeE_movePair]
    rw [strictStackOrSlashFixedEquiv_symm_totalBars, strictStackOrSlashFixedEquiv_symm_length,
      neg_one_pow_two_mul_add, strictStackOrSlash_fixed_length_eq_totalBars hfix,
      neg_one_pow_two_mul_add, SBT.numRows_apply, ← WBT.numRows_apply, wbt_insert_numRows,
      SBT.numRows_apply, WBT.numRows_apply, pow_succ, mul_neg_one]
  · rw [heq]; dsimp only [typeE_moveHead]
    rw [strictStackOrSlashFixedEquiv_symm_totalBars, strictStackOrSlashFixedEquiv_symm_length,
      neg_one_pow_two_mul_add, strictStackOrSlash_fixed_length_eq_totalBars hfix,
      neg_one_pow_two_mul_add, SBT.numRows_apply, wbt_erase_head_nodup_bars]
    conv_rhs => rw [SBT.numRows_apply, ← List.cons_head_tail hV, List.length_cons, pow_succ,
      mul_neg_one]
    rw [neg_neg]
private theorem typeEStateInv_fixed_iff {d : ℕ} (s : TypeEPSBTState d) :
    typeEStateInv s = s ↔
      ∃ hfix : strictStackOrSlash s.2.1 = s.2.1, (fixedWbt s.2.1 hfix).IsStrict ∧ s.1.1 = 0 := by
  constructor
  · intro hfix_eq; rcases typeEStateInv_cases s with ⟨hnf, heq⟩ | ⟨hfix, hpair, hV, _⟩ |
        ⟨_, B, _, _, _, heq⟩ | ⟨_, hV, _, heq⟩
    · have hc := congrArg (fun x : TypeEPSBTState d ↦ x.2.1.length) (heq.symm.trans hfix_eq)
      dsimp only at hc; rcases strictStackOrSlash_length_ne hnf with h1 | h2 <;> omega
    · refine ⟨hfix, (WBT.isStrict_iff_nodup _).mpr
        ((firstAdjPair_none_iff_nodup _ (fixedWbt s.2.1 hfix).sorted).mp hpair), ?_⟩
      have hs := s.2.2.toWBT.sum_len; rw [hV, List.map_nil, List.sum_nil] at hs; exact hs.symm
    · have hk := congrArg (fun x : TypeEPSBTState d ↦ x.1.1) (heq.symm.trans hfix_eq)
      dsimp only [typeE_movePair] at hk; have := B.lenNat_pos; omega
    · have hk := congrArg (fun x : TypeEPSBTState d ↦ x.1.1) (heq.symm.trans hfix_eq)
      dsimp only [typeE_moveHead] at hk; have := wbt_erase_head_nodup_len s.2.2.toWBT hV
      have := (s.2.2.toWBT.bars.head hV).lenNat_pos; omega
  · rintro ⟨hfix, hstr, hk0⟩
    have hpair := (firstAdjPair_none_iff_nodup _ (fixedWbt s.2.1 hfix).sorted).mpr
      ((WBT.isStrict_iff_nodup _).mp hstr)
    dsimp only [typeEStateInv]; rw [dite_eq_left hfix]; split
    · exact dite_eq_left (wbt_bars_eq_nil_of_zero hk0 s.2.2.toWBT)
    · next _ h' => rw [hpair] at h'; cases h'
private def typeEStateInvFixedEquiv (d : ℕ) :
    {s : TypeEPSBTState d // typeEStateInv s = s} ≃ SBT d where
  toFun s := have h := (typeEStateInv_fixed_iff s.1).mp s.2
    ⟨(fixedWbt s.1.2.1 h.1).cast (by rw [h.2.2, mul_zero, Nat.sub_zero]),
      (WBT.isStrict_iff _).mpr (by rw [WBT.cast_bars]; exact (WBT.isStrict_iff _).mp h.2.1)⟩
  invFun T := ⟨⟨⟨0, Nat.zero_le _⟩, ((strictStackOrSlashFixedEquiv (d - 2 * 0)).symm
      (T.toWBT.cast (by simp))).1, SBT.empty⟩,
    (typeEStateInv_fixed_iff _).mpr ⟨((strictStackOrSlashFixedEquiv _).symm _).2, by
      have hW := congrArg WBT.bars
        ((strictStackOrSlashFixedEquiv (d - 2 * 0)).apply_symm_apply (T.toWBT.cast (by simp)))
      dsimp only [fixedWbt]; rw [WBT.isStrict_iff]
      change ((strictStackOrSlashFixedEquiv (d - 2 * 0))
        ((strictStackOrSlashFixedEquiv (d - 2 * 0)).symm (T.toWBT.cast _))).bars.Pairwise (· < ·)
      rw [hW, WBT.cast_bars]; exact (WBT.isStrict_iff _).mp T.strict, rfl⟩⟩
  left_inv s := Subtype.ext <| typeEPSBTState_ext
    (by have h := (typeEStateInv_fixed_iff s.1).mp s.2
        refine fixed_compSBT_toGroups_eq h.1 ?_; rw [WBT.cast_bars, WBT.cast_bars])
    (by have h := (typeEStateInv_fixed_iff s.1).mp s.2
        rw [SBT.empty_toWBT, WBT.empty_bars]; exact (wbt_bars_eq_nil_of_zero h.2.2 _).symm)
  right_inv T := SBT.ext <| WBT.ext <| by
    have hW := congrArg WBT.bars
      ((strictStackOrSlashFixedEquiv (d - 2 * 0)).apply_symm_apply (T.toWBT.cast (by simp)))
    dsimp only [fixedWbt]; rw [WBT.cast_bars]; exact hW.trans (WBT.cast_bars _ _)

/-- Direct sign-reversing involution $\sigma^{E^+}_E$ on
`Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1` (`ssec:U-E`). -/
def typeEPSBTInv (d : ℕ) (p : Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1) :
    Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1 :=
  (typeEPairEquiv d).symm (typeEStateInv (typeEPairEquiv d p))

theorem typeEPSBTInv_involutive (d : ℕ) (p : Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1) :
    typeEPSBTInv d (typeEPSBTInv d p) = p := by simp [typeEPSBTInv, typeEStateInv_involutive]

theorem typeEPSBTInv_monom (d : ℕ) (p : Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1) :
    (typeEPSBTInv d p).2.monom = p.2.monom := by
  have hm := typeEPairEquiv_monom d (typeEPSBTInv d p)
  rw [typeEPSBTInv, (typeEPairEquiv d).apply_symm_apply, typeEStateInv_monom,
    typeEPairEquiv_monom] at hm; exact hm.symm

theorem typeEPSBTInv_neg_pow_length (R : Type*) [CommRing R] (d : ℕ)
    {p : Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1} (h : typeEPSBTInv d p ≠ p) :
    (-1 : R) ^ ((typeEPSBTInv d p).1.1.layer 1).length * (typeEPSBTInv d p).2.psgn R =
      -((-1 : R) ^ (p.1.1.layer 1).length * p.2.psgn R) := by
  have hne : typeEStateInv (typeEPairEquiv d p) ≠ typeEPairEquiv d p := fun heq ↦ h <| by
    rw [typeEPSBTInv, heq, Equiv.symm_apply_apply]
  rw [PSBT.psgn_def, PSBT.psgn_def, ← pow_add, ← pow_add, ← typeEPairEquiv_layer1_length d p,
    ← typeEPairEquiv_totalBars d p, ← typeEPairEquiv_layer1_length d (typeEPSBTInv d p),
    ← typeEPairEquiv_totalBars d (typeEPSBTInv d p), typeEPSBTInv,
    (typeEPairEquiv d).apply_symm_apply]
  exact typeEStateInv_sgn_neg R (typeEPairEquiv d p) hne

/-- Fixed-point bijection between `{p // typeEPSBTInv d p = p}` and `SBT d` (`ssec:U-E`). -/
def typeEPSBTInvFixedEquiv (d : ℕ) :
    {p : Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1 // typeEPSBTInv d p = p} ≃ SBT d :=
  (Equiv.subtypeEquiv (typeEPairEquiv d) fun p ↦ by
    rw [typeEPSBTInv, Equiv.symm_apply_eq]).trans (typeEStateInvFixedEquiv d)

theorem typeEPSBTInvFixedEquiv_monom (d : ℕ)
    (p : {p : Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1 // typeEPSBTInv d p = p}) :
    (typeEPSBTInvFixedEquiv d p).monom = p.1.2.monom := by
  have hp : typeEStateInv (typeEPairEquiv d p.1) = typeEPairEquiv d p.1 := by
    simpa [typeEPSBTInv, Equiv.symm_apply_eq] using p.2
  change (typeEStateInvFixedEquiv d ⟨typeEPairEquiv d p.1, hp⟩).monom = p.1.2.monom
  dsimp only [typeEStateInvFixedEquiv, Equiv.coe_fn_mk]
  rw [SBT.monom_def, WBT.monom_cast, strictStackOrSlashFixedEquiv_monom,
    ← typeEPairEquiv_monom d p.1, SBT.monom_def, WBT.monom_def,
    wbt_bars_eq_nil_of_zero ((typeEStateInv_fixed_iff (typeEPairEquiv d p.1)).mp hp).2.2]
  simp

theorem typeEPSBTInvFixedEquiv_sgn_eq (R : Type*) [CommRing R] (d : ℕ)
    (p : {p : Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1 // typeEPSBTInv d p = p}) :
    (-1 : R) ^ (p.1.1.1.layer 1).length * p.1.2.psgn R = 1 := by
  have h := (typeEStateInv_fixed_iff (typeEPairEquiv d p.1)).mp
    (by simpa [typeEPSBTInv, Equiv.symm_apply_eq] using p.2)
  have hv : (typeEPairEquiv d p.1).2.2.numRows = 0 := by
    rw [SBT.numRows_apply, wbt_bars_eq_nil_of_zero h.2.2, List.length_nil]
  rw [PSBT.psgn_def, ← pow_add, ← typeEPairEquiv_layer1_length d p.1,
    ← typeEPairEquiv_totalBars d p.1, strictStackOrSlash_fixed_length_eq_totalBars h.1, hv,
    add_zero, ← two_mul, pow_mul, neg_one_sq, one_pow]

private noncomputable def typeEPsbtFiber (d : ℕ) (e : MonoExp) :
    Finset (Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1) :=
  (Finset.univ : Finset {δ : PolyComp d // δ.IsTypeE}).sigma fun δ ↦ psbtFiber δ.1 e
private theorem mem_typeEPsbtFiber_iff {d : ℕ}
    {p : Σ δ : {δ : PolyComp d // δ.IsTypeE}, PSBT δ.1} {e : MonoExp} :
    p ∈ typeEPsbtFiber d e ↔ p.2.monom = e := by simp [typeEPsbtFiber]

/-- Direct bijective proof of `prop:E+-HEP` (1) (`ssec:U-E`):
`E^+_d = ∑_{δ ∈ PCom_E(d)} (-1)^{ℓ(δ|^1)} E_δ`. -/
theorem EPlusGen_eq_sum_typeE_EGen_involution (R : Type*) [CommRing R] (d : ℕ) :
    EPlusGen R d = ∑ δ : {δ : PolyComp d // δ.IsTypeE},
      (-1 : R) ^ (δ.1.layer 1).length • evalComp (EGen R) δ.1 :=
  (PSym.eq_of_fiber_involution_equiv (typeEPsbtFiber d) (sbtFiber d)
    (fun _ _ ↦ mem_typeEPsbtFiber_iff) (fun _ _ ↦ mem_sbtFiber_iff)
    (fun p ↦ (-1 : R) ^ (p.1.1.layer 1).length * p.2.psgn R) (fun _ ↦ (1 : R))
    (fun e ↦ by
      rw [← Subalgebra.val_apply (PSym R), map_sum, map_sum]
      simp_rw [Subalgebra.val_apply, SetLike.val_smul, MvPowerSeries.coeff_smul,
        coeff_evalComp_EGen_eq_sum_psbtFiber, Finset.mul_sum]
      rw [typeEPsbtFiber, Finset.sum_sigma])
    (coeff_EPlusGen_eq_sum_sbtFiber d) (typeEPSBTInv d) (typeEPSBTInv_involutive d)
    (typeEPSBTInv_monom d) (fun _ h ↦ typeEPSBTInv_neg_pow_length R d h)
    (typeEPSBTInvFixedEquiv d) (typeEPSBTInvFixedEquiv_monom d)
    (fun p ↦ (typeEPSBTInvFixedEquiv_sgn_eq R d p).symm)).symm

/-! ### Section 4.4: Sign-Reversing Involution $\sigma^{E^+}_H$ (`ssec:U-H`) -/

private abbrev TypeHPWBTState (d : ℕ) : Type :=
  Σ k : {k : ℕ // 2 * k ≤ d}, WBT (d - 2 * k.1) × CompWBT k.1
private abbrev wbtPTab (d : ℕ) :=
  typePTabEquiv WBT (fun h x ↦ x.cast h) (fun h x ↦ by subst h; exact heq_of_eq (WBT.cast_rfl x)) d
private def wbtUnit (m : ℕ) :=
  unitCompTabEquiv WBT (fun h x ↦ x.cast h)
    (fun h x ↦ by subst h; exact heq_of_eq (WBT.cast_rfl x))
    WBT.empty (fun x ↦ Subsingleton.elim x WBT.empty) m
private def typeHEquiv1 (d : ℕ) :
    (Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1) ≃
      {p : Σ δ : {δ : PolyComp d // δ.IsTypeP}, (i : Fin δ.1.blocks.length) →
        WBT (δ.1.blocks[i.1].deg : ℕ) // (p.1.1.layer 1).length ≤ 1} where
  toFun p := ⟨⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩, by
    simpa [Composition.length, PolyComp.layerList_def] using p.1.2.2⟩
  invFun q := ⟨⟨q.1.1.1, q.1.1.2, by
    simpa [Composition.length, PolyComp.layerList_def] using q.2⟩, ⟨q.1.2⟩⟩
  left_inv _ := rfl; right_inv _ := rfl
private def typeHEquiv2 (d : ℕ) :
    {s : TypePCompTabState WBT d // s.2.1.1.length ≤ 1} ≃ TypeHPWBTState d where
  toFun s := ⟨s.1.1, wbtUnit (d - 2 * s.1.1.1) ⟨s.1.2.1, s.2⟩, ⟨s.1.2.2.1, s.1.2.2.2⟩⟩
  invFun t := ⟨⟨t.1, ((wbtUnit (d - 2 * t.1.1)).symm t.2.1).1, ⟨t.2.2.comp, t.2.2.tabs⟩⟩,
    ((wbtUnit (d - 2 * t.1.1)).symm t.2.1).2⟩
  left_inv := fun ⟨⟨k, L₁, _⟩, hs⟩ ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq (Prod.ext
    (congrArg Subtype.val ((wbtUnit (d - 2 * k.1)).left_inv ⟨L₁, hs⟩)) rfl)))
  right_inv := fun ⟨k, T₁, _⟩ ↦ Sigma.ext rfl (heq_of_eq (Prod.ext
    ((wbtUnit (d - 2 * k.1)).right_inv T₁) rfl))
private def typeHPairEquiv (d : ℕ) :
    (Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1) ≃ TypeHPWBTState d :=
  (typeHEquiv1 d).trans ((Equiv.subtypeEquiv (wbtPTab d)
    (p := fun x ↦ (x.1.1.layer 1).length ≤ 1) (q := fun s ↦ s.2.1.1.length ≤ 1)
    fun _ ↦ Iff.rfl).trans (typeHEquiv2 d))
private theorem typeHPairEquiv_monom (d : ℕ) (p : Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1) :
    (typeHPairEquiv d p).2.1.monom + 2 • (typeHPairEquiv d p).2.2.monom = p.2.monom := by
  have hm := typePTabEquiv_weighted_sum (fun h (x : WBT _) ↦ x.cast h)
    (fun h x ↦ by subst h; exact heq_of_eq (WBT.cast_rfl x)) (fun r {_} T ↦ (r : ℕ) • T.monom)
    (fun r _ _ h x ↦ by simp [WBT.monom_cast]) ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩
  simp only [one_smul, PNat.val_ofNat] at hm
  rw [PWBT.monom_def, hm]
  have h1 : (typeHPairEquiv d p).2.1.monom =
      ∑ i : Fin (wbtPTab d ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩).2.1.1.length,
        ((wbtPTab d ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩).2.1.2 i).monom := by
    change (wbtUnit _ ⟨_, _⟩).monom = _
    rw [wbtUnit]
    exact (unitCompTabEquiv_sum _ (fun h x ↦ by subst h; exact heq_of_eq (WBT.cast_rfl x))
      _ _ WBT.monom (fun h x ↦ WBT.monom_cast h x) WBT.monom_empty _).symm
  have h2 : (typeHPairEquiv d p).2.2.monom =
      ∑ j : Fin (wbtPTab d ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩).2.2.1.length,
        ((wbtPTab d ⟨⟨p.1.1, p.1.2.1⟩, p.2.tabs⟩).2.2.2 j).monom := by
    rw [CompWBT.monom_def]; rfl
  rw [h1, h2, ← Finset.smul_sum]
private theorem typeHPairEquiv_layer2_length (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1) :
    (typeHPairEquiv d p).2.2.length = (p.1.1.layer 2).length := by
  rw [CompWBT.length_apply]; rfl
private theorem typeHPWBTState_ext {d : ℕ} {s₁ s₂ : TypeHPWBTState d}
    (h1 : s₁.2.1.bars = s₂.2.1.bars) (h2 : s₁.2.2.toGroups = s₂.2.2.toGroups) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨k₁, _⟩, _, C₁⟩; rcases s₂ with ⟨⟨k₂, _⟩, _, C₂⟩; dsimp only at h1 h2
  have hk : k₁ = k₂ := by
    have hs := congrArg (fun gs : List (List Bar) ↦ (gs.flatten.map Bar.lenNat).sum) h2
    rwa [C₁.toGroups_sum_len, C₂.toGroups_sum_len] at hs
  subst hk; exact Sigma.ext rfl (heq_of_eq (Prod.ext (WBT.ext h1) (CompWBT.ext_toGroups h2)))
private def compWbtCons {m k k' : ℕ} (hm : 0 < m) (hk' : m + k = k') (F : WBT m)
    (C : CompWBT k) : CompWBT k' :=
  CompWBT.ofGroups k' (F.bars :: C.toGroups)
    (fun _ hg ↦ (List.mem_cons.mp hg).elim (· ▸ F.bars_nonempty_of_pos hm) C.toGroups_ne_nil)
    (fun _ hg ↦ (List.mem_cons.mp hg).elim (· ▸ F.sorted) C.toGroups_sorted) (by
      rw [List.flatten_cons, List.map_append, List.sum_append, F.sum_len, C.toGroups_sum_len, hk'])
private theorem compWbtCons_length {m k k' : ℕ} (hm : 0 < m) (hk' : m + k = k') (F : WBT m)
    (C : CompWBT k) : (compWbtCons hm hk' F C).length = C.length + 1 := by
  rw [CompWBT.length_apply, CompWBT.length_apply, ← CompWBT.toGroups_length,
    ← CompWBT.toGroups_length C, compWbtCons, CompWBT.toGroups_ofGroups, List.length_cons]
private theorem compWbtCons_monom {m k k' : ℕ} (hm : 0 < m) (hk' : m + k = k') (F : WBT m)
    (C : CompWBT k) : (compWbtCons hm hk' F C).monom = F.monom + C.monom := by
  rw [CompWBT.monom_eq_scanBars, ← CompWBT.toGroups_flatten, compWbtCons, CompWBT.toGroups_ofGroups,
    List.flatten_cons, List.map_append, List.sum_append, ← WBT.monom_def,
    CompWBT.toGroups_flatten, ← CompWBT.monom_eq_scanBars]
private theorem compWbt_toGroups_ne_nil {k : ℕ} (hk : 0 < k) (C : CompWBT k) : C.toGroups ≠ [] :=
  List.ne_nil_of_length_pos
    (by rw [CompWBT.toGroups_length]; exact (Composition.length_pos_iff C.comp).mpr hk)
private def compWbtHead {k : ℕ} (hk : 0 < k) (C : CompWBT k) :
    WBT ((C.toGroups.head (compWbt_toGroups_ne_nil hk C)).map Bar.lenNat).sum :=
  ⟨C.toGroups.head (compWbt_toGroups_ne_nil hk C), C.toGroups_sorted (List.head_mem _), rfl⟩
private theorem compWbtHeadLen_pos_le {k : ℕ} (hk : 0 < k) (C : CompWBT k) :
    0 < ((C.toGroups.head (compWbt_toGroups_ne_nil hk C)).map Bar.lenNat).sum ∧
      ((C.toGroups.head (compWbt_toGroups_ne_nil hk C)).map Bar.lenNat).sum ≤ k := by
  obtain ⟨b, _, hb⟩ := List.exists_cons_of_ne_nil
    (C.toGroups_ne_nil (List.head_mem (compWbt_toGroups_ne_nil hk C)))
  have hs := C.toGroups_sum_len; rw [← List.cons_head_tail (compWbt_toGroups_ne_nil hk C),
    List.flatten_cons, List.map_append, List.sum_append] at hs
  exact ⟨by rw [hb, List.map_cons, List.sum_cons]; exact Nat.add_pos_left b.lenNat_pos _, by omega⟩
private def compWbtTail {k : ℕ} (hk : 0 < k) (C : CompWBT k) :
    CompWBT (k - ((C.toGroups.head (compWbt_toGroups_ne_nil hk C)).map Bar.lenNat).sum) :=
  CompWBT.ofGroups _ C.toGroups.tail (fun _ hg ↦ C.toGroups_ne_nil (List.tail_subset _ hg))
    (fun _ hg ↦ C.toGroups_sorted (List.tail_subset _ hg))
    (by have hs := C.toGroups_sum_len; rw [← List.cons_head_tail (compWbt_toGroups_ne_nil hk C),
          List.flatten_cons, List.map_append, List.sum_append] at hs; omega)
private theorem compWbtTail_length {k : ℕ} (hk : 0 < k) (C : CompWBT k) :
    (compWbtTail hk C).length + 1 = C.length := by
  rw [CompWBT.length_apply, CompWBT.length_apply, ← CompWBT.toGroups_length,
    ← CompWBT.toGroups_length C, compWbtTail, CompWBT.toGroups_ofGroups, ← List.length_cons,
    List.cons_head_tail (compWbt_toGroups_ne_nil hk C)]
private theorem compWbtTail_monom {k : ℕ} (hk : 0 < k) (C : CompWBT k) :
    (compWbtHead hk C).monom + (compWbtTail hk C).monom = C.monom := by
  rw [WBT.monom_def, CompWBT.monom_eq_scanBars, CompWBT.monom_eq_scanBars,
    ← CompWBT.toGroups_flatten, ← CompWBT.toGroups_flatten, compWbtTail, CompWBT.toGroups_ofGroups]
  conv_rhs => rw [← List.cons_head_tail (compWbt_toGroups_ne_nil hk C), List.flatten_cons,
    List.map_append, List.sum_append]
  rfl
private theorem wbtPairSplit_symm_heq {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {p₁ : Σ m : {m : ℕ // 2 * m ≤ d₁}, WBT m.1 × SBT (d₁ - 2 * m.1)}
    {p₂ : Σ m : {m : ℕ // 2 * m ≤ d₂}, WBT m.1 × SBT (d₂ - 2 * m.1)}
    (hm : p₁.1.1 = p₂.1.1) (h1 : p₁.2.1.bars = p₂.2.1.bars)
    (h2 : p₁.2.2.toWBT.bars = p₂.2.2.toWBT.bars) :
    ((wbtPairSplit d₁).symm p₁).bars = ((wbtPairSplit d₂).symm p₂).bars := by
  subst hd; rcases p₁ with ⟨⟨m₁, _⟩, _, _⟩; rcases p₂ with ⟨⟨m₂, _⟩, _, _⟩
  dsimp only at hm h1 h2; subst hm; rw [WBT.ext h1, SBT.ext (WBT.ext h2)]
private def typeH_moveToTwo {d : ℕ} (s : TypeHPWBTState d) (hns : ¬ s.2.1.IsStrict) :
    TypeHPWBTState d :=
  let sp := wbtPairSplit (d - 2 * s.1.1) s.2.1
  let k' : {k : ℕ // 2 * k ≤ d} := ⟨s.1.1 + sp.1.1, by have := s.1.2; have := sp.1.2; omega⟩
  ⟨k', sp.2.2.toWBT.cast (by dsimp [k']; omega),
    compWbtCons ((wbtPairSplit_pos_fst_iff _ _).mpr hns) (by dsimp [k']; ring) sp.2.1 s.2.2⟩
private def typeH_moveToOne {d : ℕ} (s : TypeHPWBTState d) (hst : s.2.1.IsStrict) (hk : 0 < s.1.1) :
    TypeHPWBTState d :=
  let m := ((s.2.2.toGroups.head (compWbt_toGroups_ne_nil hk s.2.2)).map Bar.lenNat).sum
  have hm_le : m ≤ s.1.1 := (compWbtHeadLen_pos_le hk s.2.2).2
  let k' : {k : ℕ // 2 * k ≤ d} := ⟨s.1.1 - m, by have := s.1.2; omega⟩
  ⟨k', (wbtPairSplit (d - 2 * k'.1)).symm ⟨⟨m, by dsimp [k']; have := s.1.2; omega⟩,
      compWbtHead hk s.2.2, ⟨s.2.1.cast (by dsimp [k']; omega), (WBT.isStrict_iff _).mpr (by
        rw [WBT.cast_bars]; exact (WBT.isStrict_iff _).mp hst)⟩⟩, compWbtTail hk s.2.2⟩
private def typeHStateInv {d : ℕ} (s : TypeHPWBTState d) : TypeHPWBTState d :=
  if hst : s.2.1.IsStrict then
    if hk : 0 < s.1.1 then typeH_moveToOne s hst hk else s
  else typeH_moveToTwo s hst
private theorem typeHStateInv_of_strict_pos {d : ℕ} {s : TypeHPWBTState d} (hst : s.2.1.IsStrict)
    (hk : 0 < s.1.1) : typeHStateInv s = typeH_moveToOne s hst hk := by
  dsimp only [typeHStateInv]; rw [dite_eq_left hst, dite_eq_left hk]
private theorem typeHStateInv_of_not_strict {d : ℕ} {s : TypeHPWBTState d}
    (hns : ¬ s.2.1.IsStrict) : typeHStateInv s = typeH_moveToTwo s hns := by
  dsimp only [typeHStateInv]; exact dite_eq_right hns
private theorem typeHStateInv_involutive {d : ℕ} (s : TypeHPWBTState d) :
    typeHStateInv (typeHStateInv s) = s := by
  by_cases hst : s.2.1.IsStrict
  · by_cases hk : 0 < s.1.1
    · rw [typeHStateInv_of_strict_pos hst hk]; set q := typeH_moveToOne s hst hk
      have hq_ns : ¬ q.2.1.IsStrict := by
        dsimp only [q, typeH_moveToOne]; rw [wbtPairSplit_symm_isStrict_iff]
        exact Nat.ne_of_gt (compWbtHeadLen_pos_le hk s.2.2).1
      rw [typeHStateInv_of_not_strict hq_ns]; dsimp only [typeH_moveToTwo]
      set m := ((s.2.2.toGroups.head (compWbt_toGroups_ne_nil hk s.2.2)).map Bar.lenNat).sum
      have hm_le : m ≤ s.1.1 := (compWbtHeadLen_pos_le hk s.2.2).2; have hs1 := s.1.2
      have hq_sp : (wbtPairSplit (d - 2 * q.1.1) q.2.1).2.1.bars = (compWbtHead hk s.2.2).bars ∧
          (wbtPairSplit (d - 2 * q.1.1) q.2.1).2.2.toWBT.bars = s.2.1.bars := by
        dsimp only [q, typeH_moveToOne]
        have hsp := (wbtPairSplit (d - 2 * (s.1.1 - m))).apply_symm_apply
          ⟨⟨m, by omega⟩, compWbtHead hk s.2.2, ⟨s.2.1.cast (by dsimp only; omega),
            (WBT.isStrict_iff _).mpr (by rw [WBT.cast_bars]; exact (WBT.isStrict_iff _).mp hst)⟩⟩
        exact ⟨congrArg (·.2.1.bars) hsp,
          (congrArg (·.2.2.toWBT.bars) hsp).trans (WBT.cast_bars _ _)⟩
      refine typeHPWBTState_ext (by rw [WBT.cast_bars, hq_sp.2]) ?_
      rw [compWbtCons, CompWBT.toGroups_ofGroups, hq_sp.1]; dsimp only [q, typeH_moveToOne]
      rw [compWbtTail, CompWBT.toGroups_ofGroups]
      exact List.cons_head_tail (compWbt_toGroups_ne_nil hk s.2.2)
    · have h1 : typeHStateInv s = s := by
        dsimp only [typeHStateInv]; rw [dite_eq_left hst, dite_eq_right hk]
      rw [h1, h1]
  · rw [typeHStateInv_of_not_strict hst]; set q := typeH_moveToTwo s hst
    have hq_st : q.2.1.IsStrict := by
      dsimp only [q, typeH_moveToTwo]; rw [WBT.isStrict_iff, WBT.cast_bars]
      exact (WBT.isStrict_iff _).mp (wbtPairSplit (d - 2 * s.1.1) s.2.1).2.2.strict
    have hq_k : 0 < q.1.1 := by
      have := (wbtPairSplit_pos_fst_iff _ _).mpr hst; dsimp only [q, typeH_moveToTwo]; omega
    rw [typeHStateInv_of_strict_pos hq_st hq_k]
    have hc : q.2.2.toGroups = (wbtPairSplit (d - 2 * s.1.1) s.2.1).2.1.bars :: s.2.2.toGroups := by
      dsimp only [q, typeH_moveToTwo]; rw [compWbtCons, CompWBT.toGroups_ofGroups]
    have hG : q.2.1.bars = (wbtPairSplit (d - 2 * s.1.1) s.2.1).2.2.toWBT.bars := by
      dsimp only [q, typeH_moveToTwo]; rw [WBT.cast_bars]
    have hsp := (List.cons_head_tail (compWbt_toGroups_ne_nil hq_k q.2.2)).trans hc
    have hF : (compWbtHead hq_k q.2.2).bars = (wbtPairSplit (d - 2 * s.1.1) s.2.1).2.1.bars :=
      (List.cons.inj hsp).1
    have hlen : ((q.2.2.toGroups.head (compWbt_toGroups_ne_nil hq_k q.2.2)).map Bar.lenNat).sum =
        (wbtPairSplit (d - 2 * s.1.1) s.2.1).1.1 := by
      have hs1 := congrArg (fun l : List Bar ↦ (l.map Bar.lenNat).sum) hF
      rwa [(compWbtHead hq_k q.2.2).sum_len, (wbtPairSplit (d - 2 * s.1.1) s.2.1).2.1.sum_len]
        at hs1
    dsimp only [typeH_moveToOne]
    refine typeHPWBTState_ext ?_
      (by rw [compWbtTail, CompWBT.toGroups_ofGroups]; exact (List.cons.inj hsp).2)
    rw [← congrArg WBT.bars ((wbtPairSplit (d - 2 * s.1.1)).left_inv s.2.1)]
    refine wbtPairSplit_symm_heq (by
      change d - 2 * (q.1.1 - _) = d - 2 * s.1.1; rw [hlen]; dsimp only [q, typeH_moveToTwo]; omega)
      hlen hF (by rw [WBT.cast_bars, hG]; rfl)
private theorem typeHStateInv_monom {d : ℕ} (s : TypeHPWBTState d) :
    (typeHStateInv s).2.1.monom + 2 • (typeHStateInv s).2.2.monom =
      s.2.1.monom + 2 • s.2.2.monom := by
  by_cases hst : s.2.1.IsStrict
  · by_cases hk : 0 < s.1.1
    · rw [typeHStateInv_of_strict_pos hst hk]; dsimp only [typeH_moveToOne]
      rw [wbtPairSplit_symm_monom, SBT.monom_def, WBT.monom_cast, add_comm (2 • _), add_assoc,
        ← smul_add, compWbtTail_monom hk s.2.2]
    · dsimp only [typeHStateInv]; rw [dite_eq_left hst, dite_eq_right hk]
  · rw [typeHStateInv_of_not_strict hst]; dsimp only [typeH_moveToTwo]
    rw [WBT.monom_cast, compWbtCons_monom, smul_add, add_left_comm, ← add_assoc,
      add_comm _ (2 • _), SBT.monom_toWBT, wbtPairSplit_monom, add_comm]
private theorem typeHStateInv_neg_pow_length (R : Type*) [CommRing R] {d : ℕ}
    (s : TypeHPWBTState d) (hne : typeHStateInv s ≠ s) :
    (-1 : R) ^ (typeHStateInv s).2.2.length = -(-1 : R) ^ s.2.2.length := by
  by_cases hst : s.2.1.IsStrict
  · by_cases hk : 0 < s.1.1
    · rw [typeHStateInv_of_strict_pos hst hk]; dsimp only [typeH_moveToOne]
      rw [← compWbtTail_length hk s.2.2, pow_succ, mul_neg_one, neg_neg]
    · dsimp only [typeHStateInv] at hne; rw [dite_eq_left hst, dite_eq_right hk] at hne
      exact absurd rfl hne
  · rw [typeHStateInv_of_not_strict hst]; dsimp only [typeH_moveToTwo]
    rw [compWbtCons_length, pow_succ, mul_neg_one]
private theorem typeHStateInv_fixed_iff {d : ℕ} (s : TypeHPWBTState d) :
    typeHStateInv s = s ↔ s.2.1.IsStrict ∧ s.1.1 = 0 := by
  constructor
  · intro hfix; by_cases hst : s.2.1.IsStrict
    · by_cases hk : 0 < s.1.1
      · rw [typeHStateInv_of_strict_pos hst hk] at hfix
        have hk' := congrArg (fun x : TypeHPWBTState d ↦ x.1.1) hfix
        dsimp only [typeH_moveToOne] at hk'; have := (compWbtHeadLen_pos_le hk s.2.2).1; omega
      · exact ⟨hst, Nat.eq_zero_of_not_pos hk⟩
    · rw [typeHStateInv_of_not_strict hst] at hfix
      have hk' := congrArg (fun x : TypeHPWBTState d ↦ x.1.1) hfix
      dsimp only [typeH_moveToTwo] at hk'; have := (wbtPairSplit_pos_fst_iff _ _).mpr hst; omega
  · rintro ⟨hst, hk0⟩; dsimp only [typeHStateInv]; rw [dite_eq_left hst, dite_eq_right (by omega)]
private def typeHStateInvFixedEquiv (d : ℕ) :
    {s : TypeHPWBTState d // typeHStateInv s = s} ≃ SBT d where
  toFun s := have h := (typeHStateInv_fixed_iff s.1).mp s.2
    ⟨s.1.2.1.cast (by rw [h.2, mul_zero, Nat.sub_zero]),
      (WBT.isStrict_iff _).mpr (by rw [WBT.cast_bars]; exact (WBT.isStrict_iff _).mp h.1)⟩
  invFun T := ⟨⟨⟨0, Nat.zero_le _⟩, T.toWBT.cast (by simp), CompWBT.empty⟩,
    (typeHStateInv_fixed_iff _).mpr ⟨(WBT.isStrict_iff _).mpr (by
      rw [WBT.cast_bars]; exact (WBT.isStrict_iff _).mp T.strict), rfl⟩⟩
  left_inv s := Subtype.ext <| typeHPWBTState_ext (by rw [WBT.cast_bars, WBT.cast_bars]) (by
    have hm := ((typeHStateInv_fixed_iff s.1).mp s.2).2
    rcases s with ⟨⟨⟨k, _⟩, _, C⟩, _⟩; dsimp only at hm ⊢; subst hm
    rw [Subsingleton.elim C CompWBT.empty])
  right_inv T := SBT.ext (WBT.ext (by simp))

/-- Direct sign-reversing involution $\sigma^{E^+}_H$ on
`Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1` (`ssec:U-H`). -/
def typeHPWBTInv (d : ℕ) (p : Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1) :
    Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1 :=
  (typeHPairEquiv d).symm (typeHStateInv (typeHPairEquiv d p))

theorem typeHPWBTInv_involutive (d : ℕ) (p : Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1) :
    typeHPWBTInv d (typeHPWBTInv d p) = p := by simp [typeHPWBTInv, typeHStateInv_involutive]

theorem typeHPWBTInv_monom (d : ℕ) (p : Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1) :
    (typeHPWBTInv d p).2.monom = p.2.monom := by
  have hm := typeHPairEquiv_monom d (typeHPWBTInv d p)
  rw [typeHPWBTInv, (typeHPairEquiv d).apply_symm_apply, typeHStateInv_monom,
    typeHPairEquiv_monom] at hm; exact hm.symm

theorem typeHPWBTInv_neg_pow_length (R : Type*) [CommRing R] (d : ℕ)
    {p : Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1} (h : typeHPWBTInv d p ≠ p) :
    (-1 : R) ^ ((typeHPWBTInv d p).1.1.layer 2).length = -(-1 : R) ^ (p.1.1.layer 2).length := by
  have hne : typeHStateInv (typeHPairEquiv d p) ≠ typeHPairEquiv d p := fun heq ↦ h <| by
    rw [typeHPWBTInv, heq, Equiv.symm_apply_apply]
  rw [← typeHPairEquiv_layer2_length d p, ← typeHPairEquiv_layer2_length d (typeHPWBTInv d p),
    typeHPWBTInv, (typeHPairEquiv d).apply_symm_apply]
  exact typeHStateInv_neg_pow_length R (typeHPairEquiv d p) hne

/-- Fixed-point bijection between `{p // typeHPWBTInv d p = p}` and `SBT d` (`ssec:U-H`). -/
def typeHPWBTInvFixedEquiv (d : ℕ) :
    {p : Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1 // typeHPWBTInv d p = p} ≃ SBT d :=
  (Equiv.subtypeEquiv (typeHPairEquiv d) fun p ↦ by
    rw [typeHPWBTInv, Equiv.symm_apply_eq]).trans (typeHStateInvFixedEquiv d)

theorem typeHPWBTInvFixedEquiv_monom (d : ℕ)
    (p : {p : Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1 // typeHPWBTInv d p = p}) :
    (typeHPWBTInvFixedEquiv d p).monom = p.1.2.monom := by
  have hp : typeHStateInv (typeHPairEquiv d p.1) = typeHPairEquiv d p.1 := by
    simpa [typeHPWBTInv, Equiv.symm_apply_eq] using p.2
  change (typeHStateInvFixedEquiv d ⟨typeHPairEquiv d p.1, hp⟩).monom = p.1.2.monom
  dsimp only [typeHStateInvFixedEquiv, Equiv.coe_fn_mk]
  have hk0 := ((typeHStateInv_fixed_iff (typeHPairEquiv d p.1)).mp hp).2
  have hcm : (typeHPairEquiv d p.1).2.2.monom = 0 :=
    monoDeg_eq_zero_iff.mp ((typeHPairEquiv d p.1).2.2.monoDeg_monom.trans hk0)
  rw [SBT.monom_def, WBT.monom_cast, ← typeHPairEquiv_monom d p.1, hcm, smul_zero, add_zero]

theorem typeHPWBTInvFixedEquiv_sgn_eq (R : Type*) [CommRing R] (d : ℕ)
    (p : {p : Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1 // typeHPWBTInv d p = p}) :
    (-1 : R) ^ (p.1.1.1.layer 2).length = 1 := by
  have hk0 := ((typeHStateInv_fixed_iff (typeHPairEquiv d p.1)).mp
    (by simpa [typeHPWBTInv, Equiv.symm_apply_eq] using p.2)).2
  rw [← typeHPairEquiv_layer2_length d p.1,
    ((typeHPairEquiv d p.1).2.2.length_eq_zero_iff).mpr hk0, pow_zero]

private noncomputable def typeHPwbtFiber (d : ℕ) (e : MonoExp) :
    Finset (Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1) :=
  (Finset.univ : Finset {δ : PolyComp d // δ.IsTypeH}).sigma fun δ ↦ pwbtFiber δ.1 e
private theorem mem_typeHPwbtFiber_iff {d : ℕ}
    {p : Σ δ : {δ : PolyComp d // δ.IsTypeH}, PWBT δ.1} {e : MonoExp} :
    p ∈ typeHPwbtFiber d e ↔ p.2.monom = e := by simp [typeHPwbtFiber]

/-- Direct bijective proof of `prop:E+-HEP` (2) (`ssec:U-H`):
`E^+_d = ∑_{δ ∈ PCom_H(d)} (-1)^{ℓ(δ|^2)} H_δ`. -/
theorem EPlusGen_eq_sum_typeH_HGen_involution (R : Type*) [CommRing R] (d : ℕ) :
    EPlusGen R d = ∑ δ : {δ : PolyComp d // δ.IsTypeH},
      (-1 : R) ^ (δ.1.layer 2).length • evalComp (HGen R) δ.1 :=
  (PSym.eq_of_fiber_involution_equiv (typeHPwbtFiber d) (sbtFiber d)
    (fun _ _ ↦ mem_typeHPwbtFiber_iff) (fun _ _ ↦ mem_sbtFiber_iff)
    (fun p ↦ (-1 : R) ^ (p.1.1.layer 2).length) (fun _ ↦ (1 : R))
    (fun e ↦ by
      rw [← Subalgebra.val_apply (PSym R), map_sum, map_sum]
      simp_rw [Subalgebra.val_apply, SetLike.val_smul, MvPowerSeries.coeff_smul,
        coeff_evalComp_HGen_eq_sum_pwbtFiber, Finset.mul_sum, mul_one]
      rw [typeHPwbtFiber, Finset.sum_sigma])
    (coeff_EPlusGen_eq_sum_sbtFiber d) (typeHPWBTInv d) (typeHPWBTInv_involutive d)
    (typeHPWBTInv_monom d) (fun _ h ↦ typeHPWBTInv_neg_pow_length R d h)
    (typeHPWBTInvFixedEquiv d) (typeHPWBTInvFixedEquiv_monom d)
    (fun p ↦ (typeHPWBTInvFixedEquiv_sgn_eq R d p).symm)).symm

end Papers.arxiv_2510_12723

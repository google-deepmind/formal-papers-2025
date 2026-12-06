module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Türkü Özlüm Çelik, Pierre A. Haas,
   Georgy Scholten, Kexin Wang, Giulio Zucal, "Strata of Ecological Coexistence via
   Grassmannians", arXiv:2509.00165, https://arxiv.org/abs/2509.00165. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00165.Networks

import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Fast Canonical Bitmask Grassmann–Plücker and Valid-Completion Checker

This module provides a fast canonical `Nat`-bitmask validator (`checkGP3Mask` and
`checkValidCompletionMask`) for verifying complete sign assignments `chiOfPosMask posMask` against
`SatisfiesGrassmannPlucker3` and `IsValidSignCompletion` in dimensions `n = 3` (`30` canonical
triples) and `n = 4` (`420` canonical triples).

## Main declarations

- `chiOfPosMask`: bitmask-encoded complete sign assignment `PluckerBasis n → ℤˣ`.
- `gp3MaskTripleOK`, `checkGP3Mask`: canonical `Nat`-bitmask checker over strictly increasing
  disjoint `(g, a < b < c < d)` tuples.
- `checkValidCompletionMask`: full bitmask checker for `IsValidSignCompletion`.
- `checkGP3Mask_sound`, `checkValidCompletionMask_sound`: soundness proofs via `S_4` invariance of
  3-term Grassmann–Plücker non-agreement and sorting of `(a, b, c, d)`.
-/

public section

namespace Papers.arxiv_2509_00165

/-- Sign assignment `PluckerBasis n → ℤˣ` encoded by a `posMask : ℕ` (`1` iff bit `basisMask S` is
set). -/
@[expose] def chiOfPosMask {n : ℕ} (posMask : ℕ) (S : PluckerBasis n) : ℤˣ :=
  if posMask.testBit (basisMask S) then 1 else -1

/-- Check whether `chiOfPosMask posMask` avoids all-same-sign on the canonical 3-term GP triple
`(a, b, c, d, g)`. -/
@[expose] def gp3MaskTripleOK (posMask a b c d : ℕ) (g : List ℕ) : Bool :=
  match gp3MaskTerms a b c d g with
  | some (t₁, t₂, t₃) =>
    let s (m : ℕ) : ℤˣ := if posMask.testBit m then 1 else -1
    let v₁ := t₁.2.2 * s t₁.1 * s t₁.2.1
    let v₂ := t₂.2.2 * s t₂.1 * s t₂.2.1
    let v₃ := t₃.2.2 * s t₃.1 * s t₃.2.1
    !(decide (v₁ = v₂ ∧ v₁ = v₃))
  | none => false

/-- Canonical `Nat`-bitmask GP3 validator checking only strictly increasing `(g, a < b < c < d)`
disjoint pairs (`30` triples for `n = 3`, `420` triples for `n = 4`). -/
@[expose] def checkGP3Mask (n : ℕ) (posMask : ℕ) : Bool :=
  if n < 2 then true
  else
    (List.sublistsLen (n - 2) (List.range (n + n))).all fun g ↦
      (List.sublistsLen 4 ((List.range (n + n)).filter (· ∉ g))).all fun q ↦
        match q with
        | [a, b, c, d] => gp3MaskTripleOK posMask a b c d g
        | _ => false

/-- Fast bitmask validator for `IsValidSignCompletion σ (chiOfPosMask posMask)`. -/
@[expose] def checkValidCompletionMask (n : ℕ) (σ : EcologySignPattern n) (posMask : ℕ) : Bool :=
  let s (m : ℕ) : ℤˣ := if posMask.testBit m then 1 else -1
  let hpart :=
    decide (s (listMask (List.range n)) = ∏ i : Fin n, σ.a i) &&
    (List.finRange n).all fun i ↦
      (List.finRange n).all fun k ↦
        let m := listMask (((List.range n).filter (· ≠ i.val)) ++ [n + k.val])
        decide (s m = (-1 : ℤˣ) ^ (n - 1 - i.val) * σ.B i k * ∏ r ∈ Finset.univ.erase i, σ.a r)
  let hfeas :=
    (List.finRange n).all fun i ↦
      (List.finRange n).any fun j ↦
        decide ((-1 : ℤˣ) ^ i.val * s (listMask (j.val :: ((List.range n).filter (· ≠ i.val)).map
          (· + n))) = 1)
  let hstab :=
    (List.finRange n).all fun i ↦
      (List.sublistsLen i.val (List.range n)).any fun l ↦
        let m := listMask (l ++ ((List.range n).filter (· ∉ l)).map (· + n))
        let prodI : ℤˣ := (List.finRange n).foldl
          (fun acc r ↦ if r.val ∈ l then acc * σ.a r else acc) 1
        let shuf : ℤˣ := (-1 : ℤˣ) ^ (l.sum + l.length.choose 2)
        decide (shuf * prodI * s m = 1)
  hpart && hfeas && hstab && checkGP3Mask n posMask

private lemma list_ofFn_prependTwo {n : ℕ} (hn : 2 ≤ n) (x y : Fin (n + n))
    (γ : Fin (n - 2) → Fin (n + n)) :
    (List.ofFn fun r : Fin n ↦ (OrientedMatroid.prependTwo x y γ r).val) =
      x.val :: y.val :: List.ofFn fun r : Fin (n - 2) ↦ (γ r).val := by
  apply List.ext_getElem (by simp; omega)
  intro k hk1 hk2
  rcases k with _ | _ | k
  · simp [OrientedMatroid.prependTwo_def]
  · simp [OrientedMatroid.prependTwo_def]
  · simp only [List.getElem_ofFn, List.getElem_cons_succ, OrientedMatroid.prependTwo_def,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      show ¬ k + 1 + 1 = 1 by omega]
    apply congrArg (fun idx ↦ (γ idx).val)
    exact Fin.ext (by dsimp; omega)

private lemma list_map_val_finRange (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma foldl_prod_eq_finset_prod {n : ℕ} (f : Fin n → ℤˣ) (I : Finset (Fin n))
    (l : List ℕ) (hmem_I : ∀ r : Fin n, r.val ∈ l ↔ r ∈ I) :
    (List.finRange n).foldl (fun acc r ↦ if r.val ∈ l then acc * f r else acc) (1 : ℤˣ) =
      ∏ r ∈ I, f r := by
  have hcongr : ∀ acc (xs : List (Fin n)),
      xs.foldl (fun a r ↦ if r.val ∈ l then a * f r else a) acc =
        acc * ((xs.filter (· ∈ I)).map f).prod := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.filter_cons, hmem_I x]
      by_cases hx : x ∈ I
      · simp only [hx, decide_true, ↓reduceIte, List.map_cons, List.prod_cons]
        rw [ih (acc * f x), mul_assoc]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih acc
  rw [hcongr 1 (List.finRange n), one_mul]
  have hperm : ((List.finRange n).filter (· ∈ I)).Perm I.toList :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
      (Finset.nodup_toList I)).mpr fun x ↦ by simp
  rw [(hperm.map f).prod_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma list_sum_filter_finRange_eq {n : ℕ} (I : Finset (Fin n)) :
    (((List.finRange n).filter (· ∈ I)).map Fin.val).sum = ∑ x ∈ I, x.val := by
  have hperm : ((List.finRange n).filter (· ∈ I)).Perm I.toList :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
      (Finset.nodup_toList I)).mpr fun x ↦ by simp
  rw [(hperm.map Fin.val).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma extendSignToTuple_comp_perm {n : ℕ} (χ : PluckerBasis n → ℤˣ)
    (f : Fin n → Fin (n + n)) (τ : Equiv.Perm (Fin n)) :
    extendSignToTuple χ (f ∘ τ) =
      SignType.sign (Equiv.Perm.sign τ : ℤ) * extendSignToTuple χ f := by
  rw [← evalTupleSign_eq_extendSignToTuple, ← evalTupleSign_eq_extendSignToTuple]
  have hfs : ((List.finRange n).map (f ∘ τ)).toFinset = ((List.finRange n).map f).toFinset := by
    ext x; simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply]
    exact ⟨fun ⟨_, hr⟩ ↦ ⟨_, hr⟩, fun ⟨r, hr⟩ ↦ ⟨τ.symm r, by simpa using hr⟩⟩
  simp only [evalTupleSign_def, tupleBasisSign_def, hfs]
  split_ifs with hcard
  · have hf : Function.Injective f := fun x y hxy ↦ Finset.injOn_of_card_image_eq
      (by rw [show Finset.univ.image f = ((List.finRange n).map f).toFinset by ext z; simp,
        hcard, Finset.card_fin]) (Finset.mem_univ x) (Finset.mem_univ y) hxy
    have hpow := Finset.neg_one_pow_card_inversions_comp (R := ℤˣ) τ.toEmbedding hf Finset.univ
    rw [show Finset.univ.map τ.toEmbedding = Finset.univ by ext x; simp,
      Equiv.coe_toEmbedding, ← TauCeti.sign_eq_neg_one_pow_card_inversion] at hpow
    change unitToSignType ((-1 : ℤˣ) ^ (Finset.univ.inversions (f ∘ τ)).card * χ ⟨_, hcard⟩) = _
    rw [hpow, mul_assoc, unitToSignType_mul]
    rfl
  · simp

private lemma extendSignToTuple_eq_zero_of_not_inj {n : ℕ} (χ : PluckerBasis n → ℤˣ)
    {f : Fin n → Fin (n + n)} (hf : ¬ Function.Injective f) :
    extendSignToTuple χ f = 0 := by
  rw [extendSignToTuple_def]; simp [hf]

private lemma extendSignToTuple_eq_one_or_neg_one {n : ℕ} (χ : PluckerBasis n → ℤˣ)
    {f : Fin n → Fin (n + n)} (hf : Function.Injective f) :
    extendSignToTuple χ f = 1 ∨ extendSignToTuple χ f = -1 := by
  have hdef : extendSignToTuple χ f =
      SignType.sign (Equiv.Perm.sign
        (Equiv.ofBijective
          (fun r ↦ ((Finset.univ.image f).orderIsoOfFin
            (by rw [Finset.card_image_of_injective _ hf, Finset.card_fin])).symm
            ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
          ((Finite.injective_iff_bijective).mp fun _ _ heq ↦ hf (by
            simpa using congrArg (fun x ↦ (((Finset.univ.image f).orderIsoOfFin
              (by rw [Finset.card_image_of_injective _ hf, Finset.card_fin])) x).1) heq))) : ℤ) *
        unitToSignType (χ ⟨Finset.univ.image f,
          by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩) := by
    rw [extendSignToTuple_def]; simp only [hf, ↓reduceDIte]
  rw [hdef]
  generalize Equiv.Perm.sign (α := Fin n) _ = s; generalize χ _ = u
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma extendSignToTuple_prependTwo_permGamma {n : ℕ} (hn : 2 ≤ n)
    (χ : PluckerBasis n → ℤˣ) (x y : Fin (n + n)) (γ : Fin (n - 2) → Fin (n + n))
    (σ : Equiv.Perm (Fin (n - 2))) :
    extendSignToTuple χ (OrientedMatroid.prependTwo x y (γ ∘ σ)) =
      SignType.sign (Equiv.Perm.sign σ : ℤ) *
        extendSignToTuple χ (OrientedMatroid.prependTwo x y γ) := by
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + (n - 2) = n))
  let τ : Equiv.Perm (Fin n) := Equiv.permCongr e (Equiv.Perm.sumCongr 1 σ)
  have hcomp : OrientedMatroid.prependTwo x y (γ ∘ σ) =
      OrientedMatroid.prependTwo x y γ ∘ τ := by
    funext r
    have hr : r = e (e.symm r) := (e.apply_symm_apply r).symm
    rw [hr]
    have hτ : τ (e (e.symm r)) = e (Equiv.Perm.sumCongr 1 σ (e.symm r)) := by
      simp [τ, Equiv.permCongr_apply]
    rw [Function.comp_apply, hτ]
    cases hs : e.symm r with
    | inl i =>
      fin_cases i <;> simp [e, OrientedMatroid.prependTwo_def]
    | inr k =>
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, e, Equiv.trans_apply,
        finSumFinEquiv_apply_right, finCongr_apply, OrientedMatroid.prependTwo_def, Fin.val_cast,
        Fin.val_natAdd, Function.comp_apply]
      have hk1 : ¬ (2 + k.val = 0) := by omega
      have hk2 : ¬ (2 + k.val = 1) := by omega
      have hs1 : ¬ (2 + (σ k).val = 0) := by omega
      have hs2 : ¬ (2 + (σ k).val = 1) := by omega
      simp only [hk1, hk2, hs1, hs2, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
  rw [hcomp, extendSignToTuple_comp_perm]
  congr 2
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, one_mul]

private lemma strictly_increasing_sublist_range' :
    ∀ (t s : ℕ) (l : List ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, s ≤ x ∧ x < s + t) →
      List.Sublist l (List.range' s t)
  | 0, s, l, _, h => by
    cases l with
    | nil => exact List.Sublist.refl _
    | cons x _ => have := h x List.mem_cons_self; omega
  | t + 1, s, l, hp, h => by
    rw [List.range'_succ]
    cases l with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      rw [List.pairwise_cons] at hp
      have hx := h x List.mem_cons_self
      by_cases hxs : x = s
      · subst hxs
        exact List.Sublist.cons_cons x (strictly_increasing_sublist_range' t (x + 1) xs hp.2
          fun y hy ↦ ⟨Nat.succ_le_of_lt (hp.1 y hy),
            by have := h y (List.mem_cons_of_mem _ hy); omega⟩)
      · exact List.Sublist.cons s (strictly_increasing_sublist_range' t (s + 1) (x :: xs)
          (List.pairwise_cons.mpr hp) fun y hy ↦ by
            have hyb := h y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · omega
            · have := hp.1 y hy'; omega)

private lemma list_ofFn_mem_sublistsLen_range {k m : ℕ} {g : Fin k → Fin m} (hg : StrictMono g) :
    (List.ofFn fun r ↦ (g r).val) ∈ List.sublistsLen k (List.range m) := by
  rw [List.mem_sublistsLen]
  refine ⟨?_, by simp⟩
  rw [List.range_eq_range']
  refine strictly_increasing_sublist_range' m 0 _ ?_ fun x hx ↦ ?_
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hg (Fin.mk_lt_mk.mpr hij)
  · rw [List.mem_ofFn] at hx; rcases hx with ⟨r, rfl⟩
    exact ⟨Nat.zero_le _, by simp⟩

private lemma exists_strictMono_perm {k m : ℕ} {f : Fin k → Fin m} (hf : Function.Injective f) :
    ∃ (g : Fin k → Fin m) (σ : Equiv.Perm (Fin k)), StrictMono g ∧ f ∘ σ = g := by
  let S : Finset (Fin m) := Finset.univ.image f
  have hS : S.card = k := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let g : Fin k → Fin m := fun r ↦ S.orderEmbOfFin hS r
  let σ₀ : Fin k ≃ Fin k := Equiv.ofBijective
    (fun r ↦ (S.orderIsoOfFin hS).symm ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
    ((Finite.injective_iff_bijective).mp fun a b hab ↦
      hf (by simpa using congrArg (fun x ↦ ((S.orderIsoOfFin hS) x).1) hab))
  refine ⟨g, σ₀.symm, (S.orderEmbOfFin hS).strictMono, ?_⟩
  funext r
  have h1 : σ₀ (σ₀.symm r) = r := σ₀.apply_symm_apply r
  have h2 : ((S.orderIsoOfFin hS) (σ₀ (σ₀.symm r))).1 = f (σ₀.symm r) := by
    change ((S.orderIsoOfFin hS) ((S.orderIsoOfFin hS).symm
      ⟨f (σ₀.symm r), Finset.mem_image_of_mem f (Finset.mem_univ _)⟩)).1 = f (σ₀.symm r)
    rw [OrderIso.apply_symm_apply]
  rw [Function.comp_apply, ← h2, h1]; rfl

private lemma prependTwo_injective {n : ℕ} {x y : Fin (n + n)} {γ : Fin (n - 2) → Fin (n + n)}
    (hxy : x ≠ y) (hgx : ∀ k, γ k ≠ x) (hgy : ∀ k, γ k ≠ y) (hγ : Function.Injective γ) :
    Function.Injective (OrientedMatroid.prependTwo x y γ) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  rcases i with _ | _ | i <;> rcases j with _ | _ | j
  · rfl
  · exact absurd (by simpa [OrientedMatroid.prependTwo_def] using hij) hxy
  · exact absurd (by simpa [OrientedMatroid.prependTwo_def] using hij.symm) (hgx _)
  · exact absurd (by simpa [OrientedMatroid.prependTwo_def] using hij.symm) hxy
  · rfl
  · exact absurd (by simpa [OrientedMatroid.prependTwo_def] using hij.symm) (hgy _)
  · exact absurd (by simpa [OrientedMatroid.prependTwo_def] using hij) (hgx _)
  · exact absurd (by simpa [OrientedMatroid.prependTwo_def] using hij) (hgy _)
  · have hsub := hγ (by simpa [OrientedMatroid.prependTwo_def] using hij)
    simp only [Fin.ext_iff] at hsub
    exact Fin.ext (by dsimp at hsub ⊢; omega)

private def GP3NotAllEq {n : ℕ} (χ : PluckerBasis n → ℤˣ) (a b c d : Fin (n + n))
    (γ : Fin (n - 2) → Fin (n + n)) : Prop :=
  ¬ (extendSignToTuple χ (OrientedMatroid.prependTwo a d γ) *
        extendSignToTuple χ (OrientedMatroid.prependTwo b c γ) =
      extendSignToTuple χ (OrientedMatroid.prependTwo c d γ) *
        extendSignToTuple χ (OrientedMatroid.prependTwo a b γ) ∧
    extendSignToTuple χ (OrientedMatroid.prependTwo a d γ) *
        extendSignToTuple χ (OrientedMatroid.prependTwo b c γ) =
      -(extendSignToTuple χ (OrientedMatroid.prependTwo a c γ) *
        extendSignToTuple χ (OrientedMatroid.prependTwo b d γ)))

private lemma gp3NotAllEq_neg {x y : SignType} (h : x = -y) : y = -x := by
  rw [h, neg_neg]

private lemma gp3NotAllEq_swap_ab {n : ℕ} (hn : 2 ≤ n) (χ : PluckerBasis n → ℤˣ)
    (a b c d : Fin (n + n)) (γ : Fin (n - 2) → Fin (n + n)) :
    GP3NotAllEq χ b a c d γ → GP3NotAllEq χ a b c d γ := fun h ⟨h1, h2⟩ ↦ h <| by
  rw [extendSignToTuple_prependTwo_swap hn χ a b γ, mul_neg, mul_comm
      (extendSignToTuple χ (OrientedMatroid.prependTwo b d γ)), gp3NotAllEq_neg h2, ← h1,
    mul_comm (extendSignToTuple χ (OrientedMatroid.prependTwo b c γ))]
  exact ⟨rfl, rfl⟩

private lemma gp3NotAllEq_swap_bc {n : ℕ} (hn : 2 ≤ n) (χ : PluckerBasis n → ℤˣ)
    (a b c d : Fin (n + n)) (γ : Fin (n - 2) → Fin (n + n)) :
    GP3NotAllEq χ a c b d γ → GP3NotAllEq χ a b c d γ := fun h ⟨h1, h2⟩ ↦ h <| by
  rw [extendSignToTuple_prependTwo_swap hn χ b c γ, mul_neg,
    mul_comm (extendSignToTuple χ (OrientedMatroid.prependTwo b d γ)), gp3NotAllEq_neg h2,
    mul_comm (extendSignToTuple χ (OrientedMatroid.prependTwo a b γ)), ← h1]
  exact ⟨rfl, rfl⟩

private lemma gp3NotAllEq_swap_cd {n : ℕ} (hn : 2 ≤ n) (χ : PluckerBasis n → ℤˣ)
    (a b c d : Fin (n + n)) (γ : Fin (n - 2) → Fin (n + n)) :
    GP3NotAllEq χ a b d c γ → GP3NotAllEq χ a b c d γ := fun h ⟨h1, h2⟩ ↦ h <| by
  rw [extendSignToTuple_prependTwo_swap hn χ c d γ, neg_mul, gp3NotAllEq_neg h2, ← h1]
  exact ⟨rfl, rfl⟩

private lemma gp3NotAllEq_sort4 {n : ℕ} (hn : 2 ≤ n) (χ : PluckerBasis n → ℤˣ)
    {a b c d : Fin (n + n)} {γ : Fin (n - 2) → Fin (n + n)}
    (hsorted : ∀ w x y z : Fin (n + n), w ≤ x → x ≤ y → y ≤ z →
      ({w, x, y, z} : Finset (Fin (n + n))) = {a, b, c, d} → GP3NotAllEq χ w x y z γ) :
    GP3NotAllEq χ a b c d γ := by
  let S : Finset (Fin (n + n)) := {a, b, c, d}
  let P : Fin (n + n) → Fin (n + n) → Fin (n + n) → Fin (n + n) → Prop :=
    fun w x y z ↦ ({w, x, y, z} : Finset (Fin (n + n))) = S → GP3NotAllEq χ w x y z γ
  have h12 : ∀ w x y z, P (min w x) (max w x) y z → P w x y z := fun w x y z h hS ↦ by
    rcases le_total w x with hle | hle
    · exact h (by simpa [min_eq_left hle, max_eq_right hle] using hS) |>
        fun h' ↦ by simpa [min_eq_left hle, max_eq_right hle] using h'
    · apply gp3NotAllEq_swap_ab hn χ w x y z γ
      have hset : ({x, w, y, z} : Finset (Fin (n + n))) = S := by
        rw [← hS]; ext u; simp; tauto
      simpa [min_eq_right hle, max_eq_left hle] using
        h (by simpa [min_eq_right hle, max_eq_left hle] using hset)
  have h23 : ∀ w x y z, P w (min x y) (max x y) z → P w x y z := fun w x y z h hS ↦ by
    rcases le_total x y with hle | hle
    · exact h (by simpa [min_eq_left hle, max_eq_right hle] using hS) |>
        fun h' ↦ by simpa [min_eq_left hle, max_eq_right hle] using h'
    · apply gp3NotAllEq_swap_bc hn χ w x y z γ
      have hset : ({w, y, x, z} : Finset (Fin (n + n))) = S := by
        rw [← hS]; ext u; simp; tauto
      simpa [min_eq_right hle, max_eq_left hle] using
        h (by simpa [min_eq_right hle, max_eq_left hle] using hset)
  have h34 : ∀ w x y z, P w x (min y z) (max y z) → P w x y z := fun w x y z h hS ↦ by
    rcases le_total y z with hle | hle
    · exact h (by simpa [min_eq_left hle, max_eq_right hle] using hS) |>
        fun h' ↦ by simpa [min_eq_left hle, max_eq_right hle] using h'
    · apply gp3NotAllEq_swap_cd hn χ w x y z γ
      have hset : ({w, x, z, y} : Finset (Fin (n + n))) = S := by
        rw [← hS]; ext u; simp; tauto
      simpa [min_eq_right hle, max_eq_left hle] using
        h (by simpa [min_eq_right hle, max_eq_left hle] using hset)
  suffices hP : P a b c d from hP rfl
  apply h12; apply h23; apply h34; apply h12; apply h23; apply h12
  intro hS
  refine hsorted _ _ _ _ ?_ ?_ ?_ hS
  · exact min_le_max
  · simp only [Fin.le_def, Fin.val_min, Fin.val_max]; omega
  · simp only [Fin.le_def, Fin.val_min, Fin.val_max]; omega

private lemma card_four_strict_lt {α : Type*} [LinearOrder α] {w x y z : α}
    (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hcard : ({w, x, y, z} : Finset α).card = 4) : w < x ∧ x < y ∧ y < z := by
  have h1 : w ≠ x := fun h ↦ by
    subst h
    have hle : ({w, w, y, z} : Finset α).card ≤ 3 := by
      rw [show ({w, w, y, z} : Finset α) = {w, y, z} by ext u; simp]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
    omega
  have h2 : x ≠ y := fun h ↦ by
    subst h
    have hle : ({w, x, x, z} : Finset α).card ≤ 3 := by
      rw [show ({w, x, x, z} : Finset α) = {w, x, z} by ext u; simp]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
    omega
  have h3 : y ≠ z := fun h ↦ by
    subst h
    have hle : ({w, x, y, y} : Finset α).card ≤ 3 := by
      rw [show ({w, x, y, y} : Finset α) = {w, x, y} by ext u; simp]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
    omega
  exact ⟨lt_of_le_of_ne hwx h1, lt_of_le_of_ne hxy h2, lt_of_le_of_ne hyz h3⟩

private lemma gp3NotAllEq_of_sorted_check {n : ℕ} (hn : 2 ≤ n) (posMask : ℕ)
    (hcheck : checkGP3Mask n posMask = true) {w x y z : Fin (n + n)}
    {γ' : Fin (n - 2) → Fin (n + n)} (hwx' : w < x) (hxy' : x < y) (hyz' : y < z)
    (hγ'mono : StrictMono γ')
    (hdisj : ∀ u ∈ ({w, x, y, z} : Finset (Fin (n + n))), ∀ k, γ' k ≠ u) :
    GP3NotAllEq (chiOfPosMask posMask) w x y z γ' := by
  set χ := chiOfPosMask (n := n) posMask
  have hlt_n : ¬ n < 2 := by omega
  simp only [checkGP3Mask, hlt_n, ↓reduceIte, List.all_eq_true] at hcheck
  let gList : List ℕ := List.ofFn fun r : Fin (n - 2) ↦ (γ' r).val
  have hg_mem : gList ∈ List.sublistsLen (n - 2) (List.range (n + n)) :=
    list_ofFn_mem_sublistsLen_range hγ'mono
  have hq_not_g : ∀ u ∈ [w.val, x.val, y.val, z.val], u ∉ gList := by
    intro u hu hmem
    rw [List.mem_ofFn] at hmem; rcases hmem with ⟨k, hk⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hdisj w (by simp) k (Fin.ext hk)
    · exact hdisj x (by simp) k (Fin.ext hk)
    · exact hdisj y (by simp) k (Fin.ext hk)
    · exact hdisj z (by simp) k (Fin.ext hk)
  have hq_sub : List.Sublist [w.val, x.val, y.val, z.val]
      ((List.range (n + n)).filter (· ∉ gList)) := by
    have hsub_rng : List.Sublist [w.val, x.val, y.val, z.val] (List.range (n + n)) := by
      rw [List.range_eq_range']
      refine strictly_increasing_sublist_range' (n + n) 0 _ ?_ ?_
      · have h1 : w.val < x.val := hwx'
        have h2 : x.val < y.val := hxy'
        have h3 : y.val < z.val := hyz'
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.Pairwise.nil, and_true]
        exact ⟨fun u hu ↦ by rcases hu with rfl | rfl | rfl <;> omega,
          fun u hu ↦ by rcases hu with rfl | rfl <;> omega,
          fun u hu ↦ by subst hu; omega,
          fun _ h ↦ False.elim h⟩
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨Nat.zero_le _, by simp⟩
        · exact ⟨Nat.zero_le _, by simp⟩
        · exact ⟨Nat.zero_le _, by simp⟩
        · exact ⟨Nat.zero_le _, by simp⟩
    have hfil : [w.val, x.val, y.val, z.val].filter (· ∉ gList) = [w.val, x.val, y.val, z.val] :=
      List.filter_eq_self.mpr fun u hu ↦ by simpa using hq_not_g u hu
    exact hfil ▸ hsub_rng.filter (fun u ↦ decide (u ∉ gList))
  have hq_mem : [w.val, x.val, y.val, z.val] ∈
      List.sublistsLen 4 ((List.range (n + n)).filter (· ∉ gList)) :=
    List.mem_sublistsLen.mpr ⟨hq_sub, rfl⟩
  have hok := hcheck gList hg_mem [w.val, x.val, y.val, z.val] hq_mem
  dsimp only at hok
  unfold gp3MaskTripleOK at hok
  cases hgp : gp3MaskTerms w.val x.val y.val z.val gList with
  | none => simp [hgp] at hok
  | some triple =>
    rcases triple with ⟨t₁, t₂, t₃⟩
    simp only [hgp, Bool.not_eq_true', decide_eq_false_iff_not] at hok
    have hbr : ∀ p q : Fin (n + n),
        listMaskSign (p.val :: q.val :: gList) =
          match tupleBasisSign (OrientedMatroid.prependTwo p q γ') with
          | some (S, s) => some (basisMask S, s)
          | none => none := fun p q ↦ by
      rw [← list_ofFn_prependTwo hn p q γ', listMaskSign_ofFn_eq]; rfl
    rw [gp3MaskTerms_def] at hgp
    rw [hbr w z, hbr x y, hbr y z, hbr w x, hbr w y, hbr x z] at hgp
    cases hm1 : tupleBasisSign (OrientedMatroid.prependTwo w z γ') with
    | none => simp [hm1] at hgp
    | some p1 =>
      rcases p1 with ⟨s11, u1⟩
      cases hm2 : tupleBasisSign (OrientedMatroid.prependTwo x y γ') with
      | none => simp [hm1, hm2] at hgp
      | some p2 =>
        rcases p2 with ⟨s12, u2⟩
        cases hm3 : tupleBasisSign (OrientedMatroid.prependTwo y z γ') with
        | none => simp [hm1, hm2, hm3] at hgp
        | some p3 =>
          rcases p3 with ⟨s21, u3⟩
          cases hm4 : tupleBasisSign (OrientedMatroid.prependTwo w x γ') with
          | none => simp [hm1, hm2, hm3, hm4] at hgp
          | some p4 =>
            rcases p4 with ⟨s22, u4⟩
            cases hm5 : tupleBasisSign (OrientedMatroid.prependTwo w y γ') with
            | none => simp [hm1, hm2, hm3, hm4, hm5] at hgp
            | some p5 =>
              rcases p5 with ⟨s31, u5⟩
              cases hm6 : tupleBasisSign (OrientedMatroid.prependTwo x z γ') with
              | none => simp [hm1, hm2, hm3, hm4, hm5, hm6] at hgp
              | some p6 =>
                rcases p6 with ⟨s32, u6⟩
                simp only [hm1, hm2, hm3, hm4, hm5, hm6, Option.some.injEq, Prod.mk.injEq] at hgp
                rcases hgp with ⟨rfl, rfl, rfl⟩
                intro ⟨heq1, heq2⟩
                apply hok
                have hu : ∀ {f g S₁ S₂ v₁ v₂},
                    tupleBasisSign f = some (S₁, v₁) → tupleBasisSign g = some (S₂, v₂) →
                    extendSignToTuple χ f * extendSignToTuple χ g =
                      unitToSignType (v₁ * v₂ * χ S₁ * χ S₂) := fun hf hg ↦ by
                  rw [extendSignToTuple_eq_of_tupleBasisSign χ hf,
                    extendSignToTuple_eq_of_tupleBasisSign χ hg, ← unitToSignType_mul]
                  congr 1; ac_rfl
                rw [hu hm1 hm2, hu hm3 hm4] at heq1
                rw [hu hm1 hm2, hu hm5 hm6] at heq2
                have hneg3 : -unitToSignType (u5 * u6 * χ s31 * χ s32) =
                    unitToSignType (-(u5 * u6) * χ s31 * χ s32) := by
                  rcases Int.units_eq_one_or (u5 * u6 * χ s31 * χ s32) with hv | hv
                  · have hv' : -(u5 * u6) * χ s31 * χ s32 = -1 := by rw [neg_mul, neg_mul, hv]
                    rw [hv, hv']; rfl
                  · have hv' : -(u5 * u6) * χ s31 * χ s32 = 1 := by rw [neg_mul, neg_mul, hv]; rfl
                    rw [hv, hv']; rfl
                rw [hneg3] at heq2
                have h1' := unitToSignType_injective heq1
                have h2' := unitToSignType_injective heq2
                exact ⟨h1', h2'⟩

/-- Soundness of canonical bitmask GP3 checking: `checkGP3Mask n posMask = true` implies full
`SatisfiesGrassmannPlucker3 (chiOfPosMask (n := n) posMask)`. -/
theorem checkGP3Mask_sound {n : ℕ} (posMask : ℕ) (hcheck : checkGP3Mask n posMask = true) :
    SatisfiesGrassmannPlucker3 (chiOfPosMask (n := n) posMask) := by
  set χ := chiOfPosMask (n := n) posMask
  intro hn a b c d γ h1 h2
  have hzero_left : ∀ {x y : Fin (n + n)}, ¬ Function.Injective (OrientedMatroid.prependTwo x y γ) →
      extendSignToTuple χ (OrientedMatroid.prependTwo x y γ) = 0 :=
    fun h ↦ extendSignToTuple_eq_zero_of_not_inj χ h
  by_cases hγ : Function.Injective γ
  · by_cases hγa : ∀ k, γ k ≠ a
    · by_cases hγb : ∀ k, γ k ≠ b
      · by_cases hγc : ∀ k, γ k ≠ c
        · by_cases hγd : ∀ k, γ k ≠ d
          · by_cases hac : a = c
            · subst hac
              have hni : ¬ Function.Injective (OrientedMatroid.prependTwo a a γ) := fun hinj ↦ by
                have := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩)
                  (by simp [OrientedMatroid.prependTwo_def])
                simp [Fin.ext_iff] at this
              rw [hzero_left hni, zero_mul]
            · by_cases hbd : b = d
              · subst hbd
                have hni : ¬ Function.Injective (OrientedMatroid.prependTwo b b γ) := fun hinj ↦ by
                  have := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩)
                    (by simp [OrientedMatroid.prependTwo_def])
                  simp [Fin.ext_iff] at this
                rw [hzero_left hni, mul_zero]
              · by_cases hab : a = b
                · subst hab; simpa [mul_comm] using h1
                · by_cases hcd : c = d
                  · subst hcd; exact h1
                  · by_cases had : a = d
                    · subst had
                      rw [extendSignToTuple_prependTwo_swap hn χ a c γ, neg_mul] at h2
                      rw [extendSignToTuple_prependTwo_swap hn χ a b γ, mul_neg]
                      exact h2
                    · by_cases hbc : b = c
                      · subst hbc; simpa [mul_comm] using h2
                      · have hnotAll : GP3NotAllEq χ a b c d γ := by
                          obtain ⟨γ', σ, hγ'mono, hγσ⟩ := exists_strictMono_perm hγ
                          have hγeq : γ = γ' ∘ σ.symm := by funext k; simp [← hγσ]
                          have hγ'_not : ∀ x : Fin (n + n), (∀ k, γ k ≠ x) → ∀ k, γ' k ≠ x :=
                            fun x hx k ↦ by rw [← hγσ]; exact hx (σ k)
                          have hsq : SignType.sign (Equiv.Perm.sign σ.symm : ℤ) *
                              SignType.sign (Equiv.Perm.sign σ.symm : ℤ) = 1 := by
                            rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with hs | hs <;>
                              simp [hs]
                          have hmul_eq : ∀ x y z w : Fin (n + n),
                              extendSignToTuple χ (OrientedMatroid.prependTwo x y γ) *
                                extendSignToTuple χ (OrientedMatroid.prependTwo z w γ) =
                              extendSignToTuple χ (OrientedMatroid.prependTwo x y γ') *
                                extendSignToTuple χ (OrientedMatroid.prependTwo z w γ') := by
                            intro x y z w
                            rw [hγeq, extendSignToTuple_prependTwo_permGamma hn χ x y γ' σ.symm,
                              extendSignToTuple_prependTwo_permGamma hn χ z w γ' σ.symm]
                            calc _ = (SignType.sign (Equiv.Perm.sign σ.symm : ℤ) *
                                    SignType.sign (Equiv.Perm.sign σ.symm : ℤ)) *
                                  (extendSignToTuple χ (OrientedMatroid.prependTwo x y γ') *
                                    extendSignToTuple χ (OrientedMatroid.prependTwo z w γ')) := by
                                    ac_rfl
                              _ = _ := by rw [hsq, one_mul]
                          suffices h' : GP3NotAllEq χ a b c d γ' by
                            simpa [GP3NotAllEq, hmul_eq] using h'
                          have hcard4 : ({a, b, c, d} : Finset (Fin (n + n))).card = 4 := by
                            rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
                              Finset.card_insert_of_notMem (by simp [hbc, hbd]),
                              Finset.card_insert_of_notMem (by simp [hcd]),
                              Finset.card_singleton]
                          apply gp3NotAllEq_sort4 hn χ
                          intro w x y z hwx hxy hyz hS
                          obtain ⟨hwx', hxy', hyz'⟩ := card_four_strict_lt hwx hxy hyz
                            (hS.symm ▸ hcard4)
                          have hdisj : ∀ u ∈ ({w, x, y, z} : Finset (Fin (n + n))),
                              ∀ k, γ' k ≠ u := by
                            intro u hu k
                            rw [hS] at hu
                            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                            rcases hu with hu | hu | hu | hu <;> rw [hu]
                            · exact hγ'_not a hγa k
                            · exact hγ'_not b hγb k
                            · exact hγ'_not c hγc k
                            · exact hγ'_not d hγd k
                          exact gp3NotAllEq_of_sorted_check hn posMask hcheck hwx' hxy' hyz'
                            hγ'mono hdisj
                        have hnz : ∀ p q : Fin (n + n), p ≠ q → (∀ k, γ k ≠ p) → (∀ k, γ k ≠ q) →
                            extendSignToTuple χ (OrientedMatroid.prependTwo p q γ) = 1 ∨
                            extendSignToTuple χ (OrientedMatroid.prependTwo p q γ) = -1 :=
                          fun p q hpq hgp hgq ↦
                            extendSignToTuple_eq_one_or_neg_one χ
                              (prependTwo_injective hpq hgp hgq hγ)
                        rcases hnz a d had hγa hγd with h_ad | h_ad <;>
                          rcases hnz b c hbc hγb hγc with h_bc | h_bc <;>
                          rcases hnz c d hcd hγc hγd with h_cd | h_cd <;>
                          rcases hnz a b hab hγa hγb with h_ab | h_ab <;>
                          rcases hnz a c hac hγa hγc with h_ac | h_ac <;>
                          rcases hnz b d hbd hγb hγd with h_bd | h_bd <;>
                          simp only [GP3NotAllEq, h_ad, h_bc, h_cd, h_ab, h_ac, h_bd]
                            at h1 h2 hnotAll ⊢ <;>
                          first | decide | (exfalso; exact absurd h1 (by decide)) |
                            (exfalso; exact absurd h2 (by decide)) |
                            (exfalso; exact hnotAll (by decide))
          · push Not at hγd; rcases hγd with ⟨k, hk⟩
            have hni : ¬ Function.Injective (OrientedMatroid.prependTwo b d γ) := fun hinj ↦ by
              have := hinj (a₁ := ⟨1, by omega⟩) (a₂ := ⟨k.val + 2, by omega⟩)
                (by simp [OrientedMatroid.prependTwo_def, hk])
              simp [Fin.ext_iff] at this
            rw [hzero_left hni, mul_zero]
        · push Not at hγc; rcases hγc with ⟨k, hk⟩
          have hni : ¬ Function.Injective (OrientedMatroid.prependTwo a c γ) := fun hinj ↦ by
            have := hinj (a₁ := ⟨1, by omega⟩) (a₂ := ⟨k.val + 2, by omega⟩)
              (by simp [OrientedMatroid.prependTwo_def, hk])
            simp [Fin.ext_iff] at this
          rw [hzero_left hni, zero_mul]
      · push Not at hγb; rcases hγb with ⟨k, hk⟩
        have hni : ¬ Function.Injective (OrientedMatroid.prependTwo b d γ) := fun hinj ↦ by
          have := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨k.val + 2, by omega⟩)
            (by simp [OrientedMatroid.prependTwo_def, hk])
          simp [Fin.ext_iff] at this
        rw [hzero_left hni, mul_zero]
    · push Not at hγa; rcases hγa with ⟨k, hk⟩
      have hni : ¬ Function.Injective (OrientedMatroid.prependTwo a c γ) := fun hinj ↦ by
        have := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨k.val + 2, by omega⟩)
          (by simp [OrientedMatroid.prependTwo_def, hk])
        simp [Fin.ext_iff] at this
      rw [hzero_left hni, zero_mul]
  · have hni : ¬ Function.Injective (OrientedMatroid.prependTwo a c γ) := fun hinj ↦ hγ
      fun i j hij ↦ by
        have := hinj (a₁ := ⟨i.val + 2, by omega⟩) (a₂ := ⟨j.val + 2, by omega⟩)
          (by simp [OrientedMatroid.prependTwo_def, hij])
        exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
    rw [hzero_left hni, zero_mul]

private lemma filter_mem_of_sublist_nodup {α : Type*} [DecidableEq α] :
    ∀ {l L : List α}, L.Nodup → List.Sublist l L → L.filter (· ∈ l) = l
  | [], [], _, _ => rfl
  | l, a :: L, hnd, List.Sublist.cons _ hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∉ l := fun hm ↦ hnd.1 (hsub.subset hm)
    simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact filter_mem_of_sublist_nodup hnd.2 hsub
  | _ :: l, a :: L, hnd, List.Sublist.cons_cons _ hsub => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons, List.mem_cons, true_or, decide_true, ↓reduceIte,
      List.cons.injEq, true_and]
    have hcongr : L.filter (fun x ↦ decide (x = a ∨ x ∈ l)) = L.filter (· ∈ l) := by
      apply List.filter_congr
      intro x hx
      have hxa : x ≠ a := fun h ↦ hnd.1 (h ▸ hx)
      simp [hxa]
    rw [hcongr]
    exact filter_mem_of_sublist_nodup hnd.2 hsub

/-- Soundness of `checkValidCompletionMask`: if it returns `true`, then `chiOfPosMask posMask` is
a valid sign completion of `σ`. -/
theorem checkValidCompletionMask_sound {n : ℕ} (σ : EcologySignPattern n) (posMask : ℕ)
    (h : checkValidCompletionMask n σ posMask = true) :
    IsValidSignCompletion σ (chiOfPosMask posMask) := by
  simp only [checkValidCompletionMask, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, forall_const] at h
  rcases h with ⟨⟨⟨⟨hleft, hsr⟩, hfeas⟩, hstab⟩, hgp⟩
  have hchi_left : chiOfPosMask posMask (leftBasis n) = ∏ i : Fin n, σ.a i := by
    simpa [chiOfPosMask, basisMask_leftBasis] using hleft
  refine ⟨?_, ?_, ?_, checkGP3Mask_sound posMask hgp⟩
  · intro S u hu
    rcases (partialSignAssignment_eq_some_iff σ S u).mp hu with ⟨rfl, rfl⟩ | ⟨i, k, rfl, rfl⟩
    · exact hchi_left
    · simpa [chiOfPosMask, basisMask_singleReplaceBasis] using hsr i k
  · intro i
    obtain ⟨j, _, hj⟩ := hfeas i
    exact ⟨j, by simpa [chiOfPosMask, basisMask_feasBasis] using hj⟩
  · intro i
    obtain ⟨l, hl_mem, hl_eq⟩ := hstab i
    rcases List.mem_sublistsLen.mp hl_mem with ⟨hl_sub, hl_len⟩
    let I : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r.val ∈ l
    have hmem_I : ∀ r : Fin n, r.val ∈ l ↔ r ∈ I := fun r ↦ by simp [I]
    have hl_eq_map : ((List.finRange n).filter (· ∈ I)).map Fin.val = l := by
      have hfil : ((List.finRange n).filter (· ∈ I)).map Fin.val =
          ((List.finRange n).map Fin.val).filter (· ∈ l) := by
        rw [List.filter_map]
        congr 1; apply List.filter_congr; intro r _; simp [I]
      rw [hfil, list_map_val_finRange]
      exact filter_mem_of_sublist_nodup List.nodup_range hl_sub
    have hI_card : I.card = i.val := by
      have h1 : I.card = ((List.finRange n).filter (· ∈ I)).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
        congr 1; ext x; simp
      rw [h1, ← List.length_map (f := Fin.val), hl_eq_map, hl_len]
    refine ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI_card⟩, ?_⟩
    have hfold := foldl_prod_eq_finset_prod σ.a I l hmem_I
    have hsum : l.sum = ∑ x ∈ I, x.val := by
      rw [← hl_eq_map]; exact list_sum_filter_finRange_eq I
    have hmask : listMask (l ++ ((List.range n).filter (· ∉ l)).map (· + n)) =
        basisMask (mixedBasis I) := by
      rw [← hl_eq_map]; exact (basisMask_mixedBasis I).symm
    have hsh : (-1 : ℤˣ) ^ (l.sum + l.length.choose 2) = Equiv.Perm.sign (shufflePerm I) := by
      rw [hsum, hl_len, ← hI_card, ← shuffleSign_eq_sign_shufflePerm]; rfl
    have hsq : ∀ u : ℤˣ, u * u = 1 := fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
    have hprod : (∏ j ∈ Iᶜ, σ.a j) * (∏ j : Fin n, σ.a j) = ∏ j ∈ I, σ.a j := by
      rw [← Finset.prod_mul_prod_compl I σ.a, mul_left_comm, hsq, mul_one]
    rw [hfold, hsh, hmask] at hl_eq
    change Equiv.Perm.sign (shufflePerm I) * (∏ r ∈ I, σ.a r) *
        chiOfPosMask posMask (mixedBasis I) = 1 at hl_eq
    rw [← hl_eq, hchi_left, ← hprod]
    ac_rfl

/-- Check that verified propagation `steps` starting from `initMaskEnv n σ` force every `n`-subset
Plücker basis to take the sign encoded in `posMask`. -/
@[expose] def checkStepsDeterminePosMask (n : ℕ) (σ : EcologySignPattern n) (posMask : ℕ)
    (steps : List MaskStep) : Bool :=
  match verifyMaskSteps n σ (initMaskEnv n σ) steps with
  | none => false
  | some e =>
    (List.sublistsLen n (List.range (n + n))).all fun l ↦
      let m := listMask l
      decide (lookupMask e m = some (if posMask.testBit m then (1 : ℤˣ) else -1))

/-- Soundness of `checkStepsDeterminePosMask`: every valid sign completion of `σ` equals
`chiOfPosMask posMask`. -/
theorem eq_chiOfPosMask_of_checkStepsDeterminePosMask {n : ℕ} (hn : 2 ≤ n)
    (σ : EcologySignPattern n) (posMask : ℕ) (steps : List MaskStep)
    (h : checkStepsDeterminePosMask n σ posMask steps = true)
    {χ : PluckerBasis n → ℤˣ} (hχ : IsValidSignCompletion σ χ) :
    χ = chiOfPosMask posMask := by
  unfold checkStepsDeterminePosMask at h
  cases hv : verifyMaskSteps n σ (initMaskEnv n σ) steps with
  | none => simp [hv] at h
  | some e =>
    simp only [hv, List.all_eq_true, decide_eq_true_eq] at h
    funext S
    let f : Fin n → Fin (n + n) := S.1.orderEmbOfFin S.2
    have hmem := list_ofFn_mem_sublistsLen_range (S.1.orderEmbOfFin S.2).strictMono
    have hlu := h (List.ofFn fun r ↦ (f r).val) hmem
    have hImg : Finset.univ.image f = S.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩; exact S.1.orderEmbOfFin_mem S.2 r
      · intro hx
        refine ⟨(S.1.orderIsoOfFin S.2).symm ⟨x, hx⟩, ?_⟩
        exact congrArg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply ⟨x, hx⟩)
    have hmask : listMask (List.ofFn fun r ↦ (f r).val) = basisMask S := by
      rw [listMask_ofFn_eq_basisMask (S.1.orderEmbOfFin S.2).injective]
      congr 1; exact Subtype.ext hImg
    rw [hmask] at hlu
    exact lookupMask_eq_of_verifyMaskSteps hn hv hχ hlu

end Papers.arxiv_2509_00165

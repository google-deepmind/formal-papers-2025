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

public import Papers.arxiv_2509_00165.SignCompletion

import Mathlib.Data.Finset.Powerset
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Effective Sign Pattern Completion, Termination, and Verified Refutation Trees

Formalizes Section 4 of `arXiv:2509.00165` (`main_update.tex`: Equation (21) `eq:sign_assignement`,
Problem 4.1 `prob:signcompletion`, Algorithm 1 `alg:propagate_sign`, two-phase search, and
Theorem 4.2 `thm:termination`), plus a kernel-checkable `RefutationTree` certificate verifier for
impossibility and uniqueness proofs.
-/

public section

namespace Papers.arxiv_2509_00165

/-! ### 1. Partial Sign Assignments and Basis Enumeration -/

/-- Partial sign assignment `χ : C([2n], n) → {?, -, +}` on Plücker bases. -/
abbrev PartialSignMap (n : ℕ) := PluckerBasis n → Option ℤˣ
/-- Initial partial sign map induced by an ecological sign pattern `σ`. -/
def initialPartialSignMap {n : ℕ} (σ : EcologySignPattern n) : PartialSignMap n :=
  partialSignAssignment σ
/-- Complete sign map `χ` extends `φ` when it agrees on all assigned bases. -/
def ExtendsPartial {n : ℕ} (φ : PartialSignMap n) (χ : PluckerBasis n → ℤˣ) : Prop :=
  ∀ S s, φ S = some s → χ S = s
/-- Set `U = {B | φ(B) = ?}` of bases with undetermined signs. -/
def unknownBases {n : ℕ} (φ : PartialSignMap n) : Finset (PluckerBasis n) :=
  Finset.univ.filter fun S ↦ φ S = none
/-- Number `|U|` of bases with undetermined signs. -/
def unknownCount {n : ℕ} (φ : PartialSignMap n) : ℕ := (unknownBases φ).card
/-- Assign sign `s` to basis `S` in `φ`. -/
def updatePartial {n : ℕ} (φ : PartialSignMap n) (S : PluckerBasis n) (s : ℤˣ) :
    PartialSignMap n := fun T ↦ if T = S then some s else φ T

/-- The basis search space has cardinality `N = C(2n, n)`. -/
theorem card_pluckerBasis (n : ℕ) : Fintype.card (PluckerBasis n) = Nat.choose (n + n) n := by
  let e : PluckerBasis n ≃ Finset.univ.powersetCard n :=
    ⟨fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩,
     fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Assigning an unknown basis strictly decreases `unknownCount`. -/
theorem unknownCount_updatePartial_lt {n : ℕ} {φ : PartialSignMap n} {S : PluckerBasis n}
    (h : φ S = none) (s : ℤˣ) : unknownCount (updatePartial φ S s) < unknownCount φ := by
  have heq : unknownBases (updatePartial φ S s) = (unknownBases φ).erase S := by
    ext T; simp only [unknownBases, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hT : T = S <;> simp [updatePartial, hT]
  rw [unknownCount, unknownCount, heq]
  exact Finset.card_erase_lt_of_mem (by simp [unknownBases, h])

private lemma extendsPartial_updatePartial_of {n : ℕ} {φ : PartialSignMap n} {S : PluckerBasis n}
    {s : ℤˣ} {χ : PluckerBasis n → ℤˣ} (hφ : ExtendsPartial φ χ) (hS : χ S = s) :
    ExtendsPartial (updatePartial φ S s) χ := fun T t ht ↦ by
  by_cases hT : T = S
  · subst hT; simp only [updatePartial, ↓reduceIte, Option.some.injEq] at ht; exact hS.trans ht
  · simp only [updatePartial, hT, ↓reduceIte] at ht; exact hφ T t ht

/-- Characterization of `ExtendsPartial` after updating an unknown basis `S`. -/
theorem extendsPartial_updatePartial_iff {n : ℕ} {φ : PartialSignMap n} {S : PluckerBasis n}
    {s : ℤˣ} {χ : PluckerBasis n → ℤˣ} (h : φ S = none) :
    ExtendsPartial (updatePartial φ S s) χ ↔ ExtendsPartial φ χ ∧ χ S = s :=
  ⟨fun hext ↦ ⟨fun T t ht ↦ hext T t (by
      have hne : T ≠ S := fun hTS ↦ by rw [hTS, h] at ht; simp at ht
      simp [updatePartial, hne, ht]), hext S s (by simp [updatePartial])⟩,
   fun ⟨hφ, hS⟩ ↦ extendsPartial_updatePartial_of hφ hS⟩

/-- Every valid sign completion extends `initialPartialSignMap σ`. -/
theorem extendsPartial_initial_of_valid {n : ℕ} {σ : EcologySignPattern n}
    {χ : PluckerBasis n → ℤˣ} (h : IsValidSignCompletion σ χ) :
    ExtendsPartial (initialPartialSignMap σ) χ := h.1

private lemma mem_sublistsLen_finRange_iff {m k : ℕ} (I : Finset (Fin m)) :
    (∃ t ∈ List.sublistsLen k (List.finRange m), t.toFinset = I) ↔
      I ∈ Finset.univ.powersetCard k :=
  ⟨fun ⟨_, ht, htf⟩ ↦ let ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp ht
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [← htf, List.toFinset_card_of_nodup ((List.nodup_finRange m).sublist hsub), hlen]⟩,
   fun hI ↦ ⟨(List.finRange m).filter (· ∈ I), List.mem_sublistsLen.mpr ⟨List.filter_sublist, by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _),
        show ((List.finRange m).filter (· ∈ I)).toFinset = I by ext x; simp,
        (Finset.mem_powersetCard.mp hI).2]⟩, by ext x; simp⟩⟩

/-- Computable enumeration of all `C(2n, n)` Plücker bases of `Gr(n, 2n)`. -/
def allPluckerBases (n : ℕ) : List (PluckerBasis n) :=
  (List.sublistsLen n (List.finRange (n + n))).pmap (fun t ht ↦
    ⟨t.toFinset, let ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp ht
      by rw [List.toFinset_card_of_nodup ((List.nodup_finRange (n + n)).sublist hsub), hlen]⟩)
    fun _ h ↦ h
/-- Select the first undetermined basis in `φ`, or `none` if `φ` is complete. -/
def findUnknown {n : ℕ} (φ : PartialSignMap n) : Option (PluckerBasis n) :=
  (allPluckerBases n).find? fun S ↦ (φ S).isNone
/-- Any basis returned by `findUnknown φ` is unassigned in `φ`. -/
theorem findUnknown_some {n : ℕ} {φ : PartialSignMap n} {B : PluckerBasis n}
    (h : findUnknown φ = some B) : φ B = none := by
  simpa [Option.isNone_iff_eq_none] using List.find?_some h
private lemma findUnknown_none {n : ℕ} {φ : PartialSignMap n}
    (h : findUnknown φ = none) (S : PluckerBasis n) : (φ S).isSome := by
  obtain ⟨t, ht, htf⟩ := (mem_sublistsLen_finRange_iff S.1).mpr
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩)
  have hp := List.find?_eq_none.mp h S (List.mem_pmap.mpr ⟨t, ht, Subtype.ext htf⟩)
  cases hS : φ S with | none => simp [hS] at hp | some _ => rfl

/-! ### 2. Computable Alternating Signs, Shuffle Signs, and 3-Term GP Rules -/

/-- Computable extraction of the `PluckerBasis n` and alternating parity sign `±1` of a tuple. -/
@[expose] def tupleBasisSign {n : ℕ} (f : Fin n → Fin (n + n)) :
    Option (PluckerBasis n × ℤˣ) :=
  let S : Finset (Fin (n + n)) := ((List.finRange n).map f).toFinset
  if h : S.card = n then some (⟨S, h⟩, (-1 : ℤˣ) ^ (Finset.univ.inversions f).card) else none

theorem tupleBasisSign_def {n : ℕ} (f : Fin n → Fin (n + n)) :
    tupleBasisSign f =
      if h : ((List.finRange n).map f).toFinset.card = n then
        some (⟨((List.finRange n).map f).toFinset, h⟩,
          (-1 : ℤˣ) ^ (Finset.univ.inversions f).card)
      else none := rfl

/-- Bridge between computable `tupleBasisSign` and `extendSignToTuple` on injective tuples. -/
theorem extendSignToTuple_eq_of_tupleBasisSign {n : ℕ} (χ : PluckerBasis n → ℤˣ)
    {f : Fin n → Fin (n + n)} {S : PluckerBasis n} {s : ℤˣ}
    (h : tupleBasisSign f = some (S, s)) : extendSignToTuple χ f = unitToSignType (s * χ S) := by
  simp only [tupleBasisSign] at h; split_ifs at h with hcard
  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨hS, hs⟩
  have himg : Finset.univ.image f = S.1 := by rw [← hS]; ext x; simp
  have hf : Function.Injective f := fun a b hab ↦ Finset.injOn_of_card_image_eq
    (by rw [himg, S.2, Finset.card_fin]) (Finset.mem_univ a) (Finset.mem_univ b) hab
  let S' : PluckerBasis n :=
    ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective
    (fun r ↦ (S'.1.orderIsoOfFin S'.2).symm ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
    ((Finite.injective_iff_bijective).mp fun _ _ heq ↦
      hf (by simpa using congrArg (fun x ↦ ((S'.1.orderIsoOfFin S'.2) x).1) heq))
  have hext : extendSignToTuple χ f =
      SignType.sign (Equiv.Perm.sign τ : ℤ) * unitToSignType (χ S') := by
    rw [extendSignToTuple_def]; simp only [hf, ↓reduceDIte]; rfl
  have hinv : Finset.univ.inversions τ = Finset.univ.inversions f := by
    ext ⟨i, j⟩; simp only [Finset.mem_inversions, Finset.mem_univ, true_and, and_congr_right_iff]
    exact fun _ ↦ (S'.1.orderIsoOfFin S'.2).symm.lt_iff_lt
  rw [hext, TauCeti.sign_eq_neg_one_pow_card_inversion, hinv, hs,
    show S' = S from Subtype.ext himg, unitToSignType_mul]; rfl

/-- Computable evaluator agreeing with `extendSignToTuple` on all tuples. -/
def evalTupleSign {n : ℕ} (χ : PluckerBasis n → ℤˣ) (f : Fin n → Fin (n + n)) : SignType :=
  match tupleBasisSign f with | some (S, s) => unitToSignType (s * χ S) | none => 0

theorem evalTupleSign_def {n : ℕ} (χ : PluckerBasis n → ℤˣ) (f : Fin n → Fin (n + n)) :
    evalTupleSign χ f =
      match tupleBasisSign f with | some (S, s) => unitToSignType (s * χ S) | none => 0 := by
  rfl

/-- Exact agreement between computable `evalTupleSign` and `extendSignToTuple`. -/
theorem evalTupleSign_eq_extendSignToTuple {n : ℕ} (χ : PluckerBasis n → ℤˣ)
    (f : Fin n → Fin (n + n)) : evalTupleSign χ f = extendSignToTuple χ f := by
  unfold evalTupleSign; cases h : tupleBasisSign f with
  | some p => exact (extendSignToTuple_eq_of_tupleBasisSign χ h).symm
  | none =>
    simp only [tupleBasisSign] at h; split_ifs at h with hcard
    have hnot : ¬ Function.Injective f := fun hf ↦ hcard (by
      rw [show ((List.finRange n).map f).toFinset = Finset.univ.image f by ext x; simp,
        Finset.card_image_of_injective _ hf, Finset.card_fin])
    symm; rw [extendSignToTuple_def]; simp only [hnot, ↓reduceDIte]

/-- Swapping the first two entries of `OrientedMatroid.prependTwo` negates `extendSignToTuple`. -/
theorem extendSignToTuple_prependTwo_swap {n : ℕ} (hn : 2 ≤ n) (χ : PluckerBasis n → ℤˣ)
    (a b : Fin (n + n)) (γ : Fin (n - 2) → Fin (n + n)) :
    extendSignToTuple χ (OrientedMatroid.prependTwo b a γ) =
      -extendSignToTuple χ (OrientedMatroid.prependTwo a b γ) := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hcomp : OrientedMatroid.prependTwo b a γ =
      OrientedMatroid.prependTwo a b γ ∘ Equiv.swap i0 i1 := by
    funext ⟨k, hk⟩; rcases k with _ | _ | k <;>
      simp [OrientedMatroid.prependTwo_def, i0, i1, Equiv.swap_apply_def, Fin.ext_iff]
  rw [← evalTupleSign_eq_extendSignToTuple, ← evalTupleSign_eq_extendSignToTuple, hcomp]
  set f := OrientedMatroid.prependTwo a b γ
  have hfs : ((List.finRange n).map (f ∘ Equiv.swap i0 i1)).toFinset =
      ((List.finRange n).map f).toFinset := by
    ext x; simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply]
    exact ⟨fun ⟨_, hr⟩ ↦ ⟨_, hr⟩, fun ⟨r, hr⟩ ↦ ⟨Equiv.swap i0 i1 r, by simpa⟩⟩
  simp only [evalTupleSign, tupleBasisSign, hfs]; split_ifs with hcard
  · have hf : Function.Injective f := fun x y hxy ↦ Finset.injOn_of_card_image_eq
      (by rw [show Finset.univ.image f = ((List.finRange n).map f).toFinset by ext z; simp, hcard,
        Finset.card_fin]) (Finset.mem_univ x) (Finset.mem_univ y) hxy
    have hpow := Finset.neg_one_pow_card_inversions_comp (R := ℤˣ)
      (Equiv.swap i0 i1).toEmbedding hf Finset.univ
    have hsw : (-1 : ℤˣ) ^ (Finset.univ.inversions (Equiv.swap i0 i1)).card = -1 := by
      rw [← TauCeti.sign_eq_neg_one_pow_card_inversion,
        Equiv.Perm.sign_swap (by simp [i0, i1, Fin.ext_iff])]
    rw [show Finset.univ.map (Equiv.swap i0 i1).toEmbedding = Finset.univ by ext x; simp,
      Equiv.coe_toEmbedding, hsw, neg_one_mul] at hpow
    dsimp only; rw [hpow, neg_mul]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (Finset.univ.inversions f).card * χ ⟨_, hcard⟩) with
      hu | hu <;> simp [hu]
  · simp

/-- Computable 3-term GP triple `(a,d,γ)(b,c,γ)`, `(c,d,γ)(a,b,γ)`, `-(a,c,γ)(b,d,γ)`. -/
@[expose] def gp3Terms {n : ℕ} (hn : 2 ≤ n) (a b c d : Fin (n + n))
    (γ : Fin (n - 2) → Fin (n + n)) :
    Option ((PluckerBasis n × PluckerBasis n × ℤˣ) × (PluckerBasis n × PluckerBasis n × ℤˣ) ×
      (PluckerBasis n × PluckerBasis n × ℤˣ)) :=
  have _hpos : 0 < n := by omega
  match tupleBasisSign (OrientedMatroid.prependTwo a d γ),
        tupleBasisSign (OrientedMatroid.prependTwo b c γ),
        tupleBasisSign (OrientedMatroid.prependTwo c d γ),
        tupleBasisSign (OrientedMatroid.prependTwo a b γ),
        tupleBasisSign (OrientedMatroid.prependTwo a c γ),
        tupleBasisSign (OrientedMatroid.prependTwo b d γ) with
  | some (b₁, s₁), some (b₂, s₂), some (b₃, s₃), some (b₄, s₄), some (b₅, s₅), some (b₆, s₆) =>
    some ((b₁, b₂, s₁ * s₂), (b₃, b₄, s₃ * s₄), (b₅, b₆, -(s₅ * s₆)))
  | _, _, _, _, _, _ => none

theorem gp3Terms_def {n : ℕ} (hn : 2 ≤ n) (a b c d : Fin (n + n))
    (γ : Fin (n - 2) → Fin (n + n)) :
    gp3Terms hn a b c d γ =
      match tupleBasisSign (OrientedMatroid.prependTwo a d γ),
            tupleBasisSign (OrientedMatroid.prependTwo b c γ),
            tupleBasisSign (OrientedMatroid.prependTwo c d γ),
            tupleBasisSign (OrientedMatroid.prependTwo a b γ),
            tupleBasisSign (OrientedMatroid.prependTwo a c γ),
            tupleBasisSign (OrientedMatroid.prependTwo b d γ) with
      | some (b₁, s₁), some (b₂, s₂), some (b₃, s₃), some (b₄, s₄), some (b₅, s₅), some (b₆, s₆) =>
        some ((b₁, b₂, s₁ * s₂), (b₃, b₄, s₃ * s₄), (b₅, b₆, -(s₅ * s₆)))
      | _, _, _, _, _, _ => none := rfl

/-- Under `SatisfiesGrassmannPlucker3 χ`, the three `gp3Terms` products cannot all agree. -/
theorem gp3_not_all_same_sign {n : ℕ} (hn : 2 ≤ n) {χ : PluckerBasis n → ℤˣ}
    (hgp : SatisfiesGrassmannPlucker3 χ) {a b c d : Fin (n + n)}
    {γ : Fin (n - 2) → Fin (n + n)} {t₁ t₂ t₃ : PluckerBasis n × PluckerBasis n × ℤˣ}
    (h : gp3Terms hn a b c d γ = some (t₁, t₂, t₃)) :
    ¬ (t₁.2.2 * χ t₁.1 * χ t₁.2.1 = t₂.2.2 * χ t₂.1 * χ t₂.2.1 ∧
       t₁.2.2 * χ t₁.1 * χ t₁.2.1 = t₃.2.2 * χ t₃.1 * χ t₃.2.1) := by
  simp only [gp3Terms] at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    rename_i b₁ s₁ b₂ s₂ b₃ s₃ b₄ s₄ b₅ s₅ b₆ s₆ h₁ h₂ h₃ h₄ h₅ h₆
    have hmul : ∀ {f g x y u v}, tupleBasisSign f = some (x, u) → tupleBasisSign g = some (y, v) →
        extendSignToTuple χ f * extendSignToTuple χ g = unitToSignType (u * v * χ x * χ y) :=
      fun hf hg ↦ by
        rw [extendSignToTuple_eq_of_tupleBasisSign χ hf,
          extendSignToTuple_eq_of_tupleBasisSign χ hg, ← unitToSignType_mul]; congr 1; ac_rfl
    have hp1 := hmul h₁ h₂; have hp2 := hmul h₃ h₄; have hp3 := hmul h₅ h₆
    rw [show s₅ * s₆ * χ b₅ * χ b₆ = -(-(s₅ * s₆) * χ b₅ * χ b₆) by
      rw [neg_mul, neg_mul, neg_neg]] at hp3
    rintro ⟨h12, h13⟩
    rcases Int.units_eq_one_or (s₁ * s₂ * χ b₁ * χ b₂) with hpos | hneg
    · have hs := hgp hn a b c d γ (by rw [hp1, hpos]; decide) (by rw [hp2, ← h12, hpos]; decide)
      rw [hp3, ← h13, hpos] at hs; exact absurd hs (by decide)
    · have hs := hgp hn b a c d γ (by rw [mul_comm, hp3, ← h13, hneg]; decide)
        (by rw [extendSignToTuple_prependTwo_swap hn χ a b γ, mul_neg, hp2, ← h12, hneg]; decide)
      rw [mul_comm, hp1, hneg] at hs; exact absurd hs (by decide)
  · cases h

/-- Computable sign `(-1)^(∑_{x ∈ I} x + C(|I|, 2))` of `shufflePerm I`. -/
@[expose] def shuffleSign {n : ℕ} (I : Finset (Fin n)) : ℤˣ :=
  (-1 : ℤˣ) ^ ((∑ x ∈ I, x.val) + I.card.choose 2)
/-- Exact agreement between computable `shuffleSign I` and `Equiv.Perm.sign (shufflePerm I)`. -/
theorem shuffleSign_eq_sign_shufflePerm {n : ℕ} (I : Finset (Fin n)) :
    shuffleSign I = Equiv.Perm.sign (shufflePerm I) := by
  have hshuf := TauCeti.sign_shuffle
    (by rw [Finset.card_add_card_compl, Fintype.card_fin] : I.card + Iᶜ.card = n)
    (shuffleSumEquiv I) (I.orderEmbOfFin rfl).strictMono (Iᶜ.orderEmbOfFin rfl).strictMono
  have hsumI : ∑ a : Fin I.card, ((shuffleSumEquiv I (.inl a) : Fin n) : ℕ) = ∑ x ∈ I, x.val :=
    Finset.sum_bij (fun r _ ↦ I.orderEmbOfFin rfl r) (fun r _ ↦ Finset.orderEmbOfFin_mem I rfl r)
      (fun _ _ _ _ h ↦ (I.orderEmbOfFin rfl).injective h)
      (fun x hx ↦ ⟨(I.orderIsoOfFin rfl).symm ⟨x, hx⟩, Finset.mem_univ _,
        congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)⟩) fun _ _ ↦ rfl
  rw [shuffleSign, ← hsumI, show I.card.choose 2 = ∑ a : Fin I.card, (a : ℕ) by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id, Nat.choose_two_right]]
  exact hshuf.symm

/-! ### 3. Propagation, Two-Phase Completion Search, and Termination Bounds -/

/-- Output of single-basis Grassmann–Plücker sign propagation for a target basis `B_u`. -/
inductive InferResult where
  /-- Unique consistent sign inferred for `B_u`. -/ | inferred (s : ℤˣ)
  /-- Contradictory inferences or GP conflict detected. -/ | conflict
  /-- No inference could be drawn. -/ | noInference
  deriving DecidableEq

/-- Aggregation of `InferResult` values across Grassmann–Plücker relations. -/
def combineInfer : InferResult → InferResult → InferResult
  | .conflict, _ => .conflict | _, .conflict => .conflict
  | .noInference, r => r | r, .noInference => r
  | .inferred s₁, .inferred s₂ => if s₁ = s₂ then .inferred s₁ else .conflict

/-- Check whether all three signed terms of a 3-term GP triple evaluate to the same sign. -/
def gp3Conflicts {n : ℕ} (φ : PartialSignMap n)
    (t₁ t₂ t₃ : PluckerBasis n × PluckerBasis n × ℤˣ) : Bool :=
  match φ t₁.1, φ t₁.2.1, φ t₂.1, φ t₂.2.1, φ t₃.1, φ t₃.2.1 with
  | some u₁, some v₁, some u₂, some v₂, some u₃, some v₃ =>
    decide (t₁.2.2 * u₁ * v₁ = t₂.2.2 * u₂ * v₂ ∧ t₁.2.2 * u₁ * v₁ = t₃.2.2 * u₃ * v₃)
  | _, _, _, _, _, _ => false

/-- Infer the sign of `target` (or detect a conflict) from a 3-term GP triple by testing `±1`. -/
def inferFromGP3 {n : ℕ} (φ : PartialSignMap n) (target : PluckerBasis n)
    (terms : Option ((PluckerBasis n × PluckerBasis n × ℤˣ) ×
      (PluckerBasis n × PluckerBasis n × ℤˣ) × (PluckerBasis n × PluckerBasis n × ℤˣ))) :
    InferResult :=
  match terms with
  | none => .noInference
  | some (t₁, t₂, t₃) =>
    match gp3Conflicts (updatePartial φ target 1) t₁ t₂ t₃,
          gp3Conflicts (updatePartial φ target (-1)) t₁ t₂ t₃ with
    | true, true => .conflict | true, false => .inferred (-1)
    | false, true => .inferred 1 | false, false => .noInference

private lemma gp3Conflicts_false {n : ℕ} (hn : 2 ≤ n) {φ : PartialSignMap n}
    {χ : PluckerBasis n → ℤˣ} (hext : ExtendsPartial φ χ) (hgp : SatisfiesGrassmannPlucker3 χ)
    {a b c d : Fin (n + n)} {γ : Fin (n - 2) → Fin (n + n)}
    {t₁ t₂ t₃ : PluckerBasis n × PluckerBasis n × ℤˣ}
    (h : gp3Terms hn a b c d γ = some (t₁, t₂, t₃)) : gp3Conflicts φ t₁ t₂ t₃ = false := by
  unfold gp3Conflicts; split
  · rename_i h1 h2 h3 h4 h5 h6; simp only [decide_eq_false_iff_not]
    rw [← hext _ _ h1, ← hext _ _ h2, ← hext _ _ h3, ← hext _ _ h4, ← hext _ _ h5, ← hext _ _ h6]
    exact gp3_not_all_same_sign hn hgp h
  · rfl

private lemma inferFromGP3_sound {n : ℕ} (hn : 2 ≤ n) {φ : PartialSignMap n}
    {χ : PluckerBasis n → ℤˣ} (hext : ExtendsPartial φ χ) (hgp : SatisfiesGrassmannPlucker3 χ)
    (target : PluckerBasis n) (a b c d : Fin (n + n)) (γ : Fin (n - 2) → Fin (n + n)) :
    inferFromGP3 φ target (gp3Terms hn a b c d γ) ≠ .conflict ∧
      ∀ s, inferFromGP3 φ target (gp3Terms hn a b c d γ) = .inferred s → χ target = s := by
  unfold inferFromGP3; cases h : gp3Terms hn a b c d γ with
  | none => simp
  | some triple =>
    rcases triple with ⟨t₁, t₂, t₃⟩; dsimp only
    rcases Int.units_eq_one_or (χ target) with h1 | h1 <;>
      rw [gp3Conflicts_false hn (extendsPartial_updatePartial_of hext h1) hgp h]
    · cases gp3Conflicts (updatePartial φ target (-1)) t₁ t₂ t₃ <;> simp [h1]
    · cases gp3Conflicts (updatePartial φ target 1) t₁ t₂ t₃ <;> simp [h1]

private lemma foldl_combineInfer_sound {α : Type*} {u : ℤˣ} (l : List α) (f : α → InferResult)
    (init : InferResult) (hinit : init ≠ .conflict ∧ ∀ s, init = .inferred s → u = s)
    (hf : ∀ a ∈ l, f a ≠ .conflict ∧ ∀ s, f a = .inferred s → u = s) :
    l.foldl (fun acc a ↦ combineInfer acc (f a)) init ≠ .conflict ∧
      ∀ s, l.foldl (fun acc a ↦ combineInfer acc (f a)) init = .inferred s → u = s := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    refine ih _ ?_ fun a ha ↦ hf a (List.mem_cons_of_mem x ha)
    have hx := hf x List.mem_cons_self; cases init <;> cases hfx : f x <;> simp_all [combineInfer]

/-- Single-basis Grassmann–Plücker sign propagation (`PropagateSignForBasis`): examine every
2-element subset `Y = {y₁, y₂} ⊆ B_u` and compatible known basis `B_c` with `B_u \ Y ⊆ B_c`,
`Y ∩ B_c = ∅`. -/
def propagateSignForBasis {n : ℕ} (hn : 2 ≤ n) (φ : PartialSignMap n) (B_u : PluckerBasis n) :
    InferResult :=
  ((List.finRange n).flatMap fun i ↦
      ((List.finRange n).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)).foldl
    (fun acc ij ↦ combineInfer acc <|
      let y₁ := B_u.emb ij.1; let y₂ := B_u.emb ij.2
      let Y : Finset (Fin (n + n)) := {y₁, y₂}; let B_rem := B_u.1 \ Y
      if hrem : B_rem.card = n - 2 then
        (allPluckerBases n).foldl (fun acc' B_c ↦ combineInfer acc' <|
          if hcomp : (φ B_c).isSome ∧ B_rem ⊆ B_c.1 ∧ Disjoint Y B_c.1 then
            let X := B_c.1 \ B_rem
            have hX : X.card = 2 := by
              rw [Finset.card_sdiff_of_subset hcomp.2.1, B_c.2, hrem]; omega
            inferFromGP3 φ B_u (gp3Terms hn y₁ y₂ (X.orderEmbOfFin hX ⟨0, by omega⟩)
              (X.orderEmbOfFin hX ⟨1, by omega⟩) (B_rem.orderEmbOfFin hrem))
          else .noInference) .noInference
      else .noInference) .noInference

/-- Soundness of single-basis Grassmann–Plücker sign propagation (`propagateSignForBasis`). -/
theorem propagateSignForBasis_sound {n : ℕ} (hn : 2 ≤ n) {φ : PartialSignMap n}
    {χ : PluckerBasis n → ℤˣ} (hext : ExtendsPartial φ χ) (hgp : SatisfiesGrassmannPlucker3 χ)
    (B_u : PluckerBasis n) :
    propagateSignForBasis hn φ B_u ≠ .conflict ∧
      ∀ s, propagateSignForBasis hn φ B_u = .inferred s → χ B_u = s := by
  refine foldl_combineInfer_sound _ _ .noInference (by simp) fun ij _ ↦ ?_
  dsimp only; split_ifs with hrem
  · refine foldl_combineInfer_sound _ _ .noInference (by simp) fun B_c _ ↦ ?_
    split_ifs with hcomp; · exact inferFromGP3_sound hn hext hgp B_u _ _ _ _ _
    · simp
  · simp

/-- Single sweep over a list of candidate bases, applying `propagateSignForBasis` to unknowns. -/
def propagatePass {n : ℕ} (hn : 2 ≤ n) :
    List (PluckerBasis n) → PartialSignMap n → Bool → Option (PartialSignMap n × Bool)
  | [], φ, ch => some (φ, ch)
  | B :: bs, φ, ch =>
    if φ B = none then
      match propagateSignForBasis hn φ B with
      | .conflict => none | .inferred s => propagatePass hn bs (updatePartial φ B s) true
      | .noInference => propagatePass hn bs φ ch
    else propagatePass hn bs φ ch

private lemma propagatePass_spec {n : ℕ} (hn : 2 ≤ n) :
    ∀ (bs : List (PluckerBasis n)) (φ : PartialSignMap n) (ch : Bool),
      (∀ φ' ch', propagatePass hn bs φ ch = some (φ', ch') →
        unknownCount φ' ≤ unknownCount φ ∧
        (ch = false → ch' = true → unknownCount φ' < unknownCount φ) ∧
        ∀ χ, ExtendsPartial φ' χ → ExtendsPartial φ χ) ∧
      (∀ χ, ExtendsPartial φ χ → SatisfiesGrassmannPlucker3 χ →
        ∃ φ' ch', propagatePass hn bs φ ch = some (φ', ch') ∧ ExtendsPartial φ' χ)
  | [], φ, ch => ⟨fun _ _ h ↦ by
      simp only [propagatePass, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨le_rfl, fun h1 h2 ↦ by simp [h1] at h2, fun _ hx ↦ hx⟩,
    fun _ hext _ ↦ ⟨φ, ch, rfl, hext⟩⟩
  | B :: bs, φ, ch => by
    by_cases hB : φ B = none
    · cases hp : propagateSignForBasis hn φ B with
      | conflict =>
        exact ⟨fun _ _ h ↦ by simp [propagatePass, hB, hp] at h, fun χ hext hgp ↦
          absurd hp (propagateSignForBasis_sound hn hext hgp B).1⟩
      | noInference =>
        simpa only [propagatePass, hB, ↓reduceIte, hp] using propagatePass_spec hn bs φ ch
      | inferred s =>
        have hlt := unknownCount_updatePartial_lt hB s
        refine ⟨fun φ' ch' h ↦ ?_, fun χ hext hgp ↦ ?_⟩
        · simp only [propagatePass, hB, ↓reduceIte, hp] at h
          obtain ⟨hle, _, hback⟩ := (propagatePass_spec hn bs _ true).1 _ _ h
          exact ⟨hle.trans hlt.le, fun _ _ ↦ hle.trans_lt hlt,
            fun χ hx ↦ ((extendsPartial_updatePartial_iff hB).mp (hback χ hx)).1⟩
        · simp only [propagatePass, hB, ↓reduceIte, hp]
          exact (propagatePass_spec hn bs _ true).2 χ (extendsPartial_updatePartial_of hext
            ((propagateSignForBasis_sound hn hext hgp B).2 s hp)) hgp
    · simpa only [propagatePass, hB, ↓reduceIte] using propagatePass_spec hn bs φ ch

/-- One full sweep of Phase 1 (`Propagation`) over all unknown bases. -/
def propagateRound {n : ℕ} (hn : 2 ≤ n) (φ : PartialSignMap n) :
    Option (PartialSignMap n × Bool) := propagatePass hn (allPluckerBases n) φ false
/-- Strict decrease of `unknownCount` whenever `propagateRound` infers at least one sign. -/
theorem propagateRound_unknownCount_lt {n : ℕ} {hn : 2 ≤ n} {φ φ' : PartialSignMap n}
    (h : propagateRound hn φ = some (φ', true)) : unknownCount φ' < unknownCount φ :=
  ((propagatePass_spec hn (allPluckerBases n) φ false).1 φ' true h).2.1 rfl rfl

/-- Phase 1 (`Propagation`): iterate `propagateRound` until a fixed point or conflict. -/
def propagate {n : ℕ} (φ : PartialSignMap n) : Option (PartialSignMap n) :=
  if hn : 2 ≤ n then
    match h : propagateRound hn φ with
    | none => none
    | some (φ', true) => have _hlt := propagateRound_unknownCount_lt h; propagate φ'
    | some (φ', false) => some φ'
  else some φ
termination_by unknownCount φ

private lemma propagate_spec {n : ℕ} (φ : PartialSignMap n) :
    (∀ φ', propagate φ = some φ' →
      unknownCount φ' ≤ unknownCount φ ∧ ∀ χ, ExtendsPartial φ' χ → ExtendsPartial φ χ) ∧
    (∀ χ, ExtendsPartial φ χ → SatisfiesGrassmannPlucker3 χ →
      ∃ φ', propagate φ = some φ' ∧ ExtendsPartial φ' χ) := by
  induction hk : unknownCount φ using Nat.strong_induction_on generalizing φ with
  | ind k ih =>
    subst hk; by_cases hn : 2 ≤ n
    · refine ⟨fun φ' h ↦ ?_, fun χ hext hgp ↦ ?_⟩
      · rw [propagate] at h; simp only [hn, ↓reduceDIte] at h; split at h
        · cases h
        · rename_i ψ hr; have hlt := propagateRound_unknownCount_lt hr
          obtain ⟨hle, hback⟩ := (ih _ hlt ψ rfl).1 φ' h
          exact ⟨hle.trans hlt.le,
            fun χ hx ↦ ((propagatePass_spec hn _ _ _).1 _ _ hr).2.2 χ (hback χ hx)⟩
        · rename_i ψ hr; simp only [Option.some.injEq] at h; subst h
          have hs := (propagatePass_spec hn _ _ _).1 _ _ hr; exact ⟨hs.1, hs.2.2⟩
      · obtain ⟨ψ, ch, hr, hext'⟩ :=
          (propagatePass_spec hn (allPluckerBases n) φ false).2 χ hext hgp
        change propagateRound hn φ = some (ψ, ch) at hr
        cases ch with
        | true =>
          have hlt := propagateRound_unknownCount_lt hr
          obtain ⟨φ', hloop, hext''⟩ := (ih _ hlt ψ rfl).2 χ hext' hgp
          exact ⟨φ', by rw [propagate]; simp only [hn, ↓reduceDIte]; split <;> simp_all, hext''⟩
        | false =>
          exact ⟨ψ, by rw [propagate]; simp only [hn, ↓reduceDIte]; split <;> simp_all, hext'⟩
    · refine ⟨fun φ' h ↦ ?_, fun χ hext _ ↦ ⟨φ, by rw [propagate]; simp [hn], hext⟩⟩
      rw [propagate] at h; simp only [hn, ↓reduceDIte, Option.some.injEq] at h; subst h
      exact ⟨le_rfl, fun _ hx ↦ hx⟩

/-- Monotonicity and termination bound for Phase 1 (`propagate`). -/
theorem propagate_terminates {n : ℕ} {φ φ' : PartialSignMap n} (h : propagate φ = some φ') :
    unknownCount φ' ≤ unknownCount φ := ((propagate_spec φ).1 φ' h).1
/-- Soundness of `propagate`: every complete assignment extending `propagate φ` extends `φ`. -/
theorem propagate_sound {n : ℕ} {φ φ' : PartialSignMap n} (h : propagate φ = some φ')
    {χ : PluckerBasis n → ℤˣ} (hext : ExtendsPartial φ' χ) : ExtendsPartial φ χ :=
  ((propagate_spec φ).1 φ' h).2 χ hext
/-- Completeness of `propagate`: every valid GP3 completion extending `φ` survives propagation. -/
theorem propagate_complete {n : ℕ} {φ : PartialSignMap n} {χ : PluckerBasis n → ℤˣ}
    (hext : ExtendsPartial φ χ) (hgp : SatisfiesGrassmannPlucker3 χ) :
    ∃ φ', propagate φ = some φ' ∧ ExtendsPartial φ' χ := (propagate_spec φ).2 χ hext hgp

/-- Computable validator for `SatisfiesFeasibilitySigns`. -/
def checkFeasibilitySigns {n : ℕ} (χ : PluckerBasis n → ℤˣ) : Bool :=
  (List.finRange n).all fun i ↦
    (List.finRange n).any fun j ↦ decide ((-1 : ℤˣ) ^ i.val * χ (feasBasis j i) = 1)
/-- Exact equivalence between `checkFeasibilitySigns` and `SatisfiesFeasibilitySigns`. -/
theorem checkFeasibilitySigns_eq_true_iff {n : ℕ} (χ : PluckerBasis n → ℤˣ) :
    checkFeasibilitySigns χ = true ↔ SatisfiesFeasibilitySigns χ := by
  simp [checkFeasibilitySigns, List.all_eq_true, List.any_eq_true]; rfl

/-- Computable validator for `SatisfiesStabilitySigns`. -/
def checkStabilitySigns {n : ℕ} (σ : EcologySignPattern n) (χ : PluckerBasis n → ℤˣ) : Bool :=
  (List.finRange n).all fun i ↦ (List.sublistsLen i.val (List.finRange n)).any fun l ↦
    let I := l.toFinset
    decide (shuffleSign I * (∏ j ∈ Iᶜ, σ.a j) * χ (mixedBasis I) * χ (leftBasis n) = 1)
/-- Exact equivalence between `checkStabilitySigns` and `SatisfiesStabilitySigns`. -/
theorem checkStabilitySigns_eq_true_iff {n : ℕ} (σ : EcologySignPattern n)
    (χ : PluckerBasis n → ℤˣ) : checkStabilitySigns σ χ = true ↔ SatisfiesStabilitySigns σ χ := by
  simp only [checkStabilitySigns, List.all_eq_true, List.mem_finRange, forall_const,
    List.any_eq_true, decide_eq_true_eq, shuffleSign_eq_sign_shufflePerm]
  exact ⟨fun h i ↦ let ⟨l, hl, hc⟩ := h i
      ⟨l.toFinset, (mem_sublistsLen_finRange_iff l.toFinset).mp ⟨l, hl, rfl⟩, hc⟩,
    fun h i ↦ let ⟨I, hI, hc⟩ := h i
      let ⟨l, hl, hlf⟩ := (mem_sublistsLen_finRange_iff I).mpr hI; ⟨l, hl, hlf ▸ hc⟩⟩

/-- Computable validator for `SatisfiesGrassmannPlucker3`. -/
def checkGP3 {n : ℕ} (χ : PluckerBasis n → ℤˣ) : Bool :=
  decide (2 ≤ n → ∀ (a b c d : Fin (n + n)) (γ : Fin (n - 2) → Fin (n + n)),
    0 ≤ evalTupleSign χ (OrientedMatroid.prependTwo a d γ) *
        evalTupleSign χ (OrientedMatroid.prependTwo b c γ) →
    0 ≤ evalTupleSign χ (OrientedMatroid.prependTwo c d γ) *
        evalTupleSign χ (OrientedMatroid.prependTwo a b γ) →
    0 ≤ evalTupleSign χ (OrientedMatroid.prependTwo a c γ) *
        evalTupleSign χ (OrientedMatroid.prependTwo b d γ))
/-- Exact equivalence between `checkGP3` and `SatisfiesGrassmannPlucker3`. -/
theorem checkGP3_eq_true_iff {n : ℕ} (χ : PluckerBasis n → ℤˣ) :
    checkGP3 χ = true ↔ SatisfiesGrassmannPlucker3 χ := by
  simp only [checkGP3, decide_eq_true_eq, evalTupleSign_eq_extendSignToTuple]; rfl

/-- Strict decrease of `unknownCount` across propagation followed by branching on an unknown. -/
theorem propagate_update_lt {n : ℕ} {φ φ' : PartialSignMap n} {B : PluckerBasis n}
    (hp : propagate φ = some φ') (hf : findUnknown φ' = some B) (s : ℤˣ) :
    unknownCount (updatePartial φ' B s) < unknownCount φ :=
  (unknownCount_updatePartial_lt (findUnknown_some hf) s).trans_le (propagate_terminates hp)

/-- Phase 2 (`Branching with Ecological Constraints`): propagate, branch on unknowns, and
validate complete leaves against feasibility, stability, and 3-term GP relations. -/
def branchAndComplete {n : ℕ} (σ : EcologySignPattern n) (φ : PartialSignMap n) :
    List (PluckerBasis n → ℤˣ) :=
  match hprop : propagate φ with
  | none => []
  | some φ' =>
    match hfind : findUnknown φ' with
    | none =>
      let χ : PluckerBasis n → ℤˣ := fun S ↦ (φ' S).getD 1
      if checkFeasibilitySigns χ && checkStabilitySigns σ χ && checkGP3 χ then [χ] else []
    | some B =>
      have _h1 := propagate_update_lt hprop hfind 1
      have _h2 := propagate_update_lt hprop hfind (-1)
      branchAndComplete σ (updatePartial φ' B 1) ++ branchAndComplete σ (updatePartial φ' B (-1))
termination_by unknownCount φ

/-- Recursion depth of the two-phase branching tree rooted at `φ`. -/
def searchDepth {n : ℕ} (φ : PartialSignMap n) : ℕ :=
  match hprop : propagate φ with
  | none => 0
  | some φ' =>
    match hfind : findUnknown φ' with
    | none => 0
    | some B =>
      have _h1 := propagate_update_lt hprop hfind 1
      have _h2 := propagate_update_lt hprop hfind (-1)
      1 + max (searchDepth (updatePartial φ' B 1)) (searchDepth (updatePartial φ' B (-1)))
termination_by unknownCount φ

/-- Complete two-phase sign-pattern completion algorithm for `σ`. -/
def completeSignPattern {n : ℕ} (σ : EcologySignPattern n) : List (PluckerBasis n → ℤˣ) :=
  branchAndComplete σ (initialPartialSignMap σ)

/-- Termination depth bound: the recursion depth from `φ` is at most `unknownCount φ`. -/
theorem termination_depth_le {n : ℕ} (φ : PartialSignMap n) : searchDepth φ ≤ unknownCount φ := by
  induction hk : unknownCount φ using Nat.strong_induction_on generalizing φ with
  | ind k ih =>
    subst hk; rw [searchDepth]; split
    · exact Nat.zero_le _
    · rename_i φ' hprop; split
      · exact Nat.zero_le _
      · rename_i B hfind
        have h1 := propagate_update_lt hprop hfind 1
        have h2 := propagate_update_lt hprop hfind (-1)
        have ih1 := ih _ h1 _ rfl; have ih2 := ih _ h2 _ rfl; dsimp only; omega

/-- Global termination bound: from `initialPartialSignMap σ`, recursion depth is at most
`Nat.choose (n + n) n`. -/
theorem termination_depth_le_choose {n : ℕ} (σ : EcologySignPattern n) :
    searchDepth (initialPartialSignMap σ) ≤ Nat.choose (n + n) n :=
  (termination_depth_le _).trans <| by
    rw [unknownCount, ← card_pluckerBasis]; exact Finset.card_le_univ _

private lemma mem_branchAndComplete_iff {n : ℕ} (σ : EcologySignPattern n)
    (φ : PartialSignMap n) (χ : PluckerBasis n → ℤˣ) :
    χ ∈ branchAndComplete σ φ ↔
      ExtendsPartial φ χ ∧ SatisfiesFeasibilitySigns χ ∧
        SatisfiesStabilitySigns σ χ ∧ SatisfiesGrassmannPlucker3 χ := by
  induction hk : unknownCount φ using Nat.strong_induction_on generalizing φ with
  | ind k ih =>
    subst hk; rw [branchAndComplete]; split
    · rename_i hprop; simp only [List.not_mem_nil, false_iff]
      rintro ⟨hext, _, _, hgp⟩; obtain ⟨_, hs, _⟩ := propagate_complete hext hgp; simp [hprop] at hs
    · rename_i φ' hprop; split
      · rename_i hfind; set χ₀ : PluckerBasis n → ℤˣ := fun S ↦ (φ' S).getD 1
        have hext_iff : ExtendsPartial φ' χ ↔ χ = χ₀ :=
          ⟨fun h ↦ funext fun S ↦ by
              obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (findUnknown_none hfind S)
              simp [χ₀, hs, h S s hs], by rintro rfl S s hs; simp [χ₀, hs]⟩
        dsimp only; rw [List.mem_ite_nil_right, List.mem_singleton]
        simp only [Bool.and_eq_true, checkFeasibilitySigns_eq_true_iff,
          checkStabilitySigns_eq_true_iff, checkGP3_eq_true_iff]
        refine ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, hEq⟩ ↦
            ⟨propagate_sound hprop (hext_iff.mpr hEq), hEq ▸ h1, hEq ▸ h2, hEq ▸ h3⟩,
          fun ⟨hext, h1, h2, h3⟩ ↦ ?_⟩
        obtain ⟨_, hs, hext'⟩ := propagate_complete hext h3
        rw [hprop, Option.some.injEq] at hs; have hEq := hext_iff.mp (hs ▸ hext')
        exact ⟨⟨⟨hEq ▸ h1, hEq ▸ h2⟩, hEq ▸ h3⟩, hEq⟩
      · rename_i B hfind; have hB := findUnknown_some hfind
        dsimp only; rw [List.mem_append, ih _ (propagate_update_lt hprop hfind 1) _ rfl,
          ih _ (propagate_update_lt hprop hfind (-1)) _ rfl,
          extendsPartial_updatePartial_iff hB, extendsPartial_updatePartial_iff hB]
        refine ⟨by rintro (⟨⟨hext', _⟩, h1, h2, h3⟩ | ⟨⟨hext', _⟩, h1, h2, h3⟩) <;>
            exact ⟨propagate_sound hprop hext', h1, h2, h3⟩, fun ⟨hext, h1, h2, h3⟩ ↦ ?_⟩
        obtain ⟨_, hs, hext'⟩ := propagate_complete hext h3; rw [hprop, Option.some.injEq] at hs
        rcases Int.units_eq_one_or (χ B) with hpos | hneg
        · exact Or.inl ⟨⟨hs ▸ hext', hpos⟩, h1, h2, h3⟩
        · exact Or.inr ⟨⟨hs ▸ hext', hneg⟩, h1, h2, h3⟩

/-- **Soundness and Completeness of the Two-Phase Algorithm**: `completeSignPattern σ` enumerates
precisely the valid sign completions of `σ`. -/
theorem mem_completeSignPattern_iff {n : ℕ} (σ : EcologySignPattern n)
    (χ : PluckerBasis n → ℤˣ) : χ ∈ completeSignPattern σ ↔ IsValidSignCompletion σ χ :=
  mem_branchAndComplete_iff σ (initialPartialSignMap σ) χ

/-- If `completeSignPattern σ = []`, then `σ` is an impossible ecology (`S_n(σ) = ∅`). -/
theorem isImpossibleEcology_of_completeSignPattern_nil {n : ℕ} {σ : EcologySignPattern n}
    (h : completeSignPattern σ = []) : IsImpossibleEcology σ :=
  isImpossibleEcology_of_no_validSignCompletion fun χ hχ ↦ by
    have hmem := (mem_completeSignPattern_iff σ χ).mpr hχ
    rw [h] at hmem; exact List.not_mem_nil hmem

/-! ### 4. Compact Kernel-Checkable `RefutationTree` Certificate Verifier -/

/-- A single certified propagation step in a refutation or uniqueness proof. -/
inductive PropStep (n : ℕ) where
  /-- Infer `χ(target) = s` from the 3-term GP relation on `(a, b, c, d, γ)`. -/
  | gpInfer (a b c d : Fin (n + n)) (γ : Fin (n - 2) → Fin (n + n))
      (target : PluckerBasis n) (s : ℤˣ)
  /-- Infer `χ(feasBasis j i) = s` when every `j' ≠ j` fails feasibility at species `i`. -/
  | feasUnit (i : Fin n) (j : Fin n) (s : ℤˣ)
  /-- Infer `χ(mixedBasis I) = s` when `|I| = i` and every other `I'` fails stability. -/
  | stabUnit (i : Fin n) (I : Finset (Fin n)) (s : ℤˣ)

/-- A leaf contradiction certificate ruling out any valid sign completion. -/
inductive ConflictCert (n : ℕ) where
  /-- All three terms of the 3-term GP relation on `(a, b, c, d, γ)` have the same sign. -/
  | gpConflict (a b c d : Fin (n + n)) (γ : Fin (n - 2) → Fin (n + n))
  /-- All `n` summands in the feasibility constraint for species `i` are negative. -/
  | feasConflict (i : Fin n)
  /-- All summands in the `i`-th characteristic-polynomial stability constraint are negative. -/
  | stabConflict (i : Fin n)

/-- A compact branching refutation tree of propagation steps and leaf conflicts. -/
inductive RefutationTree (n : ℕ) where
  /-- Propagate `steps` and close the branch with `conflict`. -/
  | leaf (steps : List (PropStep n)) (conflict : ConflictCert n)
  /-- Propagate `steps`, then split on `χ(b) = +1` vs. `χ(b) = -1`. -/
  | branch (steps : List (PropStep n)) (b : PluckerBasis n) (posBranch negBranch : RefutationTree n)

/-- Basis targeted by a `PropStep`. -/
def PropStep.target {n : ℕ} : PropStep n → PluckerBasis n
  | .gpInfer _ _ _ _ _ target _ => target | .feasUnit i j _ => feasBasis j i
  | .stabUnit _ I _ => mixedBasis I
/-- Sign inferred by a `PropStep`. -/
def PropStep.sign {n : ℕ} : PropStep n → ℤˣ
  | .gpInfer _ _ _ _ _ _ s => s | .feasUnit _ _ s => s | .stabUnit _ _ s => s
/-- Underlying contradiction certificate refuted when `target` takes the negated sign `-sign`. -/
def PropStep.cert {n : ℕ} : PropStep n → ConflictCert n
  | .gpInfer a b c d γ _ _ => .gpConflict a b c d γ
  | .feasUnit i _ _ => .feasConflict i | .stabUnit i _ _ => .stabConflict i
/-- Apply a list of propagation steps to a `PartialSignMap`. -/
def applyPropSteps {n : ℕ} (φ : PartialSignMap n) (steps : List (PropStep n)) : PartialSignMap n :=
  steps.foldl (fun ψ st ↦ updatePartial ψ st.target st.sign) φ
/-- Stability sign coefficient `sign(shufflePerm I) * ∏_{j ∈ I} σ.a j`. -/
def stabCoeff {n : ℕ} (σ : EcologySignPattern n) (I : Finset (Fin n)) : ℤˣ :=
  shuffleSign I * ∏ j ∈ I, σ.a j
/-- Check whether `φ` assigns `S` to a sign `v` with `c * v ≠ 1`. -/
def refutesAt {n : ℕ} (φ : PartialSignMap n) (S : PluckerBasis n) (c : ℤˣ) : Bool :=
  match φ S with | some v => decide (c * v ≠ 1) | none => false

/-- Verify a leaf `ConflictCert` against `φ`. -/
def verifyConflict {n : ℕ} (hn : 2 ≤ n) (σ : EcologySignPattern n) (φ : PartialSignMap n) :
    ConflictCert n → Bool
  | .gpConflict a b c d γ =>
    match gp3Terms hn a b c d γ with
    | some (t₁, t₂, t₃) => gp3Conflicts φ t₁ t₂ t₃ | none => false
  | .feasConflict i =>
    (List.finRange n).all fun j ↦ refutesAt φ (feasBasis j i) ((-1 : ℤˣ) ^ i.val)
  | .stabConflict i =>
    (List.sublistsLen i.val (List.finRange n)).all fun l ↦
      refutesAt φ (mixedBasis l.toFinset) (stabCoeff σ l.toFinset)

/-- Verify a sequence of propagation steps starting from `φ`, returning the updated map. -/
def verifySteps {n : ℕ} (hn : 2 ≤ n) (σ : EcologySignPattern n) :
    PartialSignMap n → List (PropStep n) → Option (PartialSignMap n)
  | φ, [] => some φ
  | φ, st :: rest =>
    if verifyConflict hn σ (updatePartial φ st.target (-st.sign)) st.cert then
      verifySteps hn σ (updatePartial φ st.target st.sign) rest
    else none

/-- Recursively verify a `RefutationTree` against `φ`. -/
def verifyTree {n : ℕ} (hn : 2 ≤ n) (σ : EcologySignPattern n) (φ : PartialSignMap n) :
    RefutationTree n → Bool
  | .leaf steps conflict =>
    match verifySteps hn σ φ steps with | some φ' => verifyConflict hn σ φ' conflict | none => false
  | .branch steps b posBranch negBranch =>
    match verifySteps hn σ φ steps with
    | some φ' =>
      verifyTree hn σ (updatePartial φ' b 1) posBranch &&
        verifyTree hn σ (updatePartial φ' b (-1)) negBranch
    | none => false

/-- Kernel-checkable verifier for a list of propagation steps starting from `σ`. -/
def verifyPropSteps {n : ℕ} (hn : 2 ≤ n) (σ : EcologySignPattern n)
    (steps : List (PropStep n)) : Bool := (verifySteps hn σ (initialPartialSignMap σ) steps).isSome
/-- Kernel-checkable verifier for a `RefutationTree` certificate of impossibility. -/
def verifyRefutationTree {n : ℕ} (hn : 2 ≤ n) (σ : EcologySignPattern n)
    (t : RefutationTree n) : Bool := verifyTree hn σ (initialPartialSignMap σ) t

private lemma refutesAt_sound {n : ℕ} {φ : PartialSignMap n} {χ : PluckerBasis n → ℤˣ}
    (hφ : ExtendsPartial φ χ) {S : PluckerBasis n} {c : ℤˣ}
    (h : refutesAt φ S c = true) : c * χ S ≠ 1 := by
  unfold refutesAt at h; cases hlu : φ S with
  | none => simp [hlu] at h | some v => simp only [hlu, decide_eq_true_eq] at h; rwa [hφ _ _ hlu]

private lemma verifyConflict_sound {n : ℕ} (hn : 2 ≤ n) {σ : EcologySignPattern n}
    {φ : PartialSignMap n} {c : ConflictCert n} {χ : PluckerBasis n → ℤˣ}
    (hχ : IsValidSignCompletion σ χ) (hφ : ExtendsPartial φ χ)
    (hc : verifyConflict hn σ φ c = true) : False := by
  cases c with
  | gpConflict a b c d γ =>
    simp only [verifyConflict] at hc; cases hgp : gp3Terms hn a b c d γ with
    | none => simp [hgp] at hc
    | some triple =>
      rcases triple with ⟨t₁, t₂, t₃⟩; simp only [hgp] at hc
      have hf := gp3Conflicts_false hn hφ hχ.2.2.2 hgp; rw [hc] at hf; cases hf
  | feasConflict i =>
    simp only [verifyConflict, List.all_eq_true, List.mem_finRange, forall_const] at hc
    obtain ⟨j, hj⟩ := hχ.2.1 i; exact refutesAt_sound hφ (hc j) hj
  | stabConflict i =>
    simp only [verifyConflict, List.all_eq_true] at hc
    obtain ⟨I, hI_mem, hI_pos⟩ := hχ.2.2.1 i
    have hsq : ∀ u : ℤˣ, u * u = 1 := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
    have hprod : (∏ j ∈ Iᶜ, σ.a j) * (∏ j : Fin n, σ.a j) = ∏ j ∈ I, σ.a j := by
      rw [← Finset.prod_mul_prod_compl I σ.a, mul_left_comm, hsq, mul_one]
    have hst : stabCoeff σ I * χ (mixedBasis I) = 1 := by
      rw [← hI_pos, hχ.1 _ _ (partialSignAssignment_leftBasis σ), stabCoeff,
        shuffleSign_eq_sign_shufflePerm, ← hprod]; ac_rfl
    obtain ⟨l, hl, rfl⟩ := (mem_sublistsLen_finRange_iff I).mpr hI_mem
    exact refutesAt_sound hφ (hc l hl) hst

private lemma verifySteps_sound {n : ℕ} (hn : 2 ≤ n) {σ : EcologySignPattern n}
    {χ : PluckerBasis n → ℤˣ} (hχ : IsValidSignCompletion σ χ) :
    ∀ (steps : List (PropStep n)) (φ φ' : PartialSignMap n),
      ExtendsPartial φ χ → verifySteps hn σ φ steps = some φ' →
      φ' = applyPropSteps φ steps ∧ ExtendsPartial φ' χ
  | [], _, _, hφ, h => by simp only [verifySteps, Option.some.injEq] at h; subst h; exact ⟨rfl, hφ⟩
  | st :: rest, φ, φ', hφ, h => by
    simp only [verifySteps] at h; split_ifs at h with hchk
    have hst : χ st.target = st.sign := by
      by_contra hne
      have hneg : χ st.target = -st.sign := by
        rcases Int.units_eq_one_or (χ st.target) with h1 | h1 <;>
          rcases Int.units_eq_one_or st.sign with h2 | h2 <;> simp_all
      exact verifyConflict_sound hn hχ (extendsPartial_updatePartial_of hφ hneg) hchk
    exact verifySteps_sound hn hχ rest _ φ' (extendsPartial_updatePartial_of hφ hst) h

private lemma verifyTree_sound {n : ℕ} (hn : 2 ≤ n) {σ : EcologySignPattern n}
    {χ : PluckerBasis n → ℤˣ} (hχ : IsValidSignCompletion σ χ) :
    ∀ (t : RefutationTree n) (φ : PartialSignMap n),
      ExtendsPartial φ χ → verifyTree hn σ φ t = true → False
  | .leaf steps conflict, φ, hφ, h => by
    simp only [verifyTree] at h; cases hs : verifySteps hn σ φ steps with
    | none => simp [hs] at h
    | some φ' =>
      simp only [hs] at h
      exact verifyConflict_sound hn hχ (verifySteps_sound hn hχ steps φ φ' hφ hs).2 h
  | .branch steps b posBranch negBranch, φ, hφ, h => by
    simp only [verifyTree] at h; cases hs : verifySteps hn σ φ steps with
    | none => simp [hs] at h
    | some φ' =>
      simp only [hs, Bool.and_eq_true] at h
      have hφ' := (verifySteps_sound hn hχ steps φ φ' hφ hs).2
      rcases Int.units_eq_one_or (χ b) with hb | hb
      · exact verifyTree_sound hn hχ posBranch _ (extendsPartial_updatePartial_of hφ' hb) h.1
      · exact verifyTree_sound hn hχ negBranch _ (extendsPartial_updatePartial_of hφ' hb) h.2

/-- Soundness of certified propagation steps: every valid sign completion of `σ` extends the
partial sign map obtained by applying verified propagation steps. -/
theorem extendsPartial_of_verifyPropSteps {n : ℕ} (hn : 2 ≤ n) (σ : EcologySignPattern n)
    (steps : List (PropStep n)) (h : verifyPropSteps hn σ steps = true)
    {χ : PluckerBasis n → ℤˣ} (hχ : IsValidSignCompletion σ χ) :
    ExtendsPartial (applyPropSteps (initialPartialSignMap σ) steps) χ := by
  unfold verifyPropSteps at h; obtain ⟨φ', hφ'⟩ := Option.isSome_iff_exists.mp h
  exact (verifySteps_sound hn hχ steps _ φ' (extendsPartial_initial_of_valid hχ) hφ').1 ▸
    (verifySteps_sound hn hχ steps _ φ' (extendsPartial_initial_of_valid hχ) hφ').2

/-- Soundness of a verified `RefutationTree`: no valid sign completion of `σ` exists. -/
theorem no_validSignCompletion_of_verifyRefutationTree {n : ℕ} (hn : 2 ≤ n)
    (σ : EcologySignPattern n) (t : RefutationTree n) (h : verifyRefutationTree hn σ t = true) :
    ∀ χ : PluckerBasis n → ℤˣ, ¬ IsValidSignCompletion σ χ :=
  fun _ hχ ↦ verifyTree_sound hn hχ t _ (extendsPartial_initial_of_valid hχ) h

/-- Unconditional ecological impossibility from a verified `RefutationTree` certificate. -/
theorem isImpossibleEcology_of_verifyRefutationTree {n : ℕ} (hn : 2 ≤ n)
    (σ : EcologySignPattern n) (t : RefutationTree n) (h : verifyRefutationTree hn σ t = true) :
    IsImpossibleEcology σ :=
  isImpossibleEcology_of_no_validSignCompletion
    (no_validSignCompletion_of_verifyRefutationTree hn σ t h)

end Papers.arxiv_2509_00165

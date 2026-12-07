module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TOM HUTCHCROFT, NICOLAS MONOD, OMER TAMUZ,
   "A fixed-point theorem for face maps, or deletion-tolerant random finite sets",
   arXiv:2505.21484v2 (arXiv:2505.21484), https://arxiv.org/abs/2505.21484, DOI:
   https://doi.org/10.1017/s0305004126101868. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21484.RandomSets
public import Mathlib.Data.PNat.Find
public import Mathlib.Data.PNat.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field

/-!
# Pin-Headed Finite Sets, Complementation, and Hole-Filling Invariant Means

Formalization of Section 3 (`\label{sec:up-down}`, lines 292--385) of Tom Hutchcroft, Nicolas
Monod, and Omer Tamuz, *A fixed-point theorem for face maps, or deletion-tolerant random finite
sets*, `arXiv:2505.21484v2` (`arXiv:2505.21484`; compiled source
`sums.tex`).

We define pin-headed finite subsets `IsPinHeaded` (`PinHeadedSet`) of `ℕ+`, construct the
interval-complementation bijection `deleteFillEquiv : PinHeadedSet ≃ Finset ℕ+`, define the
hole-filling operations `holeFill i : Finset ℕ+ → Finset ℕ+` adjoining the `i`-th smallest element
of `ℕ+ \ F`, prove that `alphaFinset i` preserves `IsPinHeaded` on sets of size at least `i + 1`
and intertwines with `holeFill i` under `deleteFillEquiv`, show that the recursive Arens walk means
of an additively idempotent mean on `ℕ+` concentrate on `PinHeadedSet`, and deduce the existence of
hole-filling equivariant sequences of means and a mean on `Finset ℕ+` invariant under all
`holeFill i`. All results in this module are proved under standard Lean axioms.

## Main declarations and source correspondence

- Lemma 3.1 (`\label{lemma:delete-fill}`, `sums.tex`, lines 308--325): `IsPinHeaded`,
  `PinHeadedSet`, `deleteFillEquiv`.
- Hole-filling & preservation (`\label{eq_alpha_i}`, `sums.tex`, lines 327--337): `nthHole`,
  `holeFill`, `card_holeFill`, `holeFill_one`, `IsPinHeaded.alphaFinset`.
- Lemma 3.2 (`\label{lem:alpha-sigma}`, `sums.tex`, lines 339--341): `deleteFillEquiv_alphaFinset`.
- Proposition 3.3 (`sums.tex`, lines 345--355): `setMeasure_isPinHeaded_arensFinsetMean`,
  `setMeasure_isPinHeaded_arensFinsetCardMean`.
- Corollary 3.4 (`\label{cor:alpha-invariant}`, `sums.tex`, lines 360--362): `arensPinCardMean`,
  `map_alphaFinset_arensPinCardMean_toCard`, `map_alphaFinset_arensPinCardMean`,
  `map_alphaFinset_arensPinMean`.
- Corollary 3.5 (`\label{cor:sigma-equivariant}`, `sums.tex`, lines 366--372): `holeFillWalkMean`,
  `map_holeFill_holeFillWalkMean`, `exists_holeFill_equivariant_means`.
- Corollary 3.6 (`\label{cor:sigma-invariant}`, `sums.tex`, lines 376--382):
  `exists_holeFill_invariant_mean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21484

open Filter Finset Function Topology
open scoped lp ENNReal NNReal

/-! ## Pin-Headed Finite Sets and the Complementation Bijection -/

/-- A finite subset `E` of `ℕ+` is **pin-headed** if it is nonempty and `max(E) - 1 ∉ E` (with
`{1}` pin-headed since `1 - 1 = 0 ∉ ℕ+`). -/
def IsPinHeaded (E : Finset ℕ+) : Prop :=
  ∃ hE : E.Nonempty, ∀ m : ℕ+, m + 1 = E.max' hE → m ∉ E
/-- Unapplied definitional equation for `IsPinHeaded`. -/
theorem isPinHeaded_def :
    IsPinHeaded = fun E : Finset ℕ+ ↦ ∃ hE : E.Nonempty, ∀ m : ℕ+, m + 1 = E.max' hE → m ∉ E := by
  rfl
/-- Characterization of `IsPinHeaded`. -/
@[simp, grind =] theorem isPinHeaded_iff {E : Finset ℕ+} :
    IsPinHeaded E ↔ ∃ hE : E.Nonempty, ∀ m : ℕ+, m + 1 = E.max' hE → m ∉ E := by rfl
/-- Every pin-headed finite set is nonempty. -/
theorem IsPinHeaded.nonempty {E : Finset ℕ+} (hE : IsPinHeaded E) : E.Nonempty := hE.1
/-- If `E` is pin-headed and `m + 1 = E.max' _`, then `m ∉ E`. -/
theorem IsPinHeaded.notMem_of_add_one_eq_max' {E : Finset ℕ+} (hE : IsPinHeaded E) {m : ℕ+}
    (hm : m + 1 = E.max' hE.nonempty) : m ∉ E := hE.2 m hm
/-- Equivalent formulation of `IsPinHeaded` via `ℕ`-subtraction `(E.max' hE : ℕ) - 1`. -/
theorem isPinHeaded_iff_nat_sub_notMem (E : Finset ℕ+) :
    IsPinHeaded E ↔ ∃ hE : E.Nonempty, (E.max' hE : ℕ) - 1 ∉ E.image PNat.val := by
  rw [isPinHeaded_iff]
  refine ⟨fun ⟨hE, h⟩ ↦ ⟨hE, fun hmem ↦ ?_⟩, fun ⟨hE, hnot⟩ ↦ ⟨hE, fun m hm hmE ↦ hnot ?_⟩⟩
  · obtain ⟨m, hmE, hval⟩ := Finset.mem_image.1 hmem
    refine h m (PNat.eq ?_) hmE
    have hpos : 1 ≤ (E.max' hE : ℕ) := (E.max' hE).pos
    simp only [PNat.add_coe, PNat.val_ofNat]; omega
  · have hc := congrArg PNat.val hm
    simp only [PNat.add_coe, PNat.val_ofNat] at hc
    rw [show (E.max' hE : ℕ) - 1 = (m : ℕ) by omega]; exact Finset.mem_image_of_mem _ hmE
/-- The empty set is not pin-headed. -/
theorem not_isPinHeaded_empty : ¬ IsPinHeaded ∅ := fun ⟨hE, _⟩ ↦ Finset.not_nonempty_empty hE
/-- Every singleton `{x}` in `ℕ+` is pin-headed. -/
theorem isPinHeaded_singleton (x : ℕ+) : IsPinHeaded {x} :=
  ⟨Finset.singleton_nonempty x, fun m hm hmem ↦ by
    rw [Finset.max'_singleton] at hm; rw [Finset.mem_singleton] at hmem; subst hmem
    exact (PNat.lt_add_right m 1).ne hm.symm⟩
/-- The subtype of pin-headed finite subsets of `ℕ+`. -/
abbrev PinHeadedSet : Type := {E : Finset ℕ+ // IsPinHeaded E}

private theorem sdiff_Icc_nonempty_max' {F : Finset ℕ+} (hF : F.Nonempty) :
    ∃ hne : (Finset.Icc 1 (F.max' hF + 1) \ F).Nonempty,
      (Finset.Icc 1 (F.max' hF + 1) \ F).max' hne = F.max' hF + 1 := by
  let M := F.max' hF
  have hM1 : M + 1 ∈ Finset.Icc 1 (M + 1) \ F :=
    Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨one_le, le_rfl⟩,
      fun hmem ↦ (PNat.lt_add_right M 1).not_ge (Finset.le_max' F _ hmem)⟩
  exact ⟨⟨M + 1, hM1⟩, le_antisymm
    (Finset.max'_le _ _ _ fun x hx ↦ (Finset.mem_Icc.1 (Finset.mem_sdiff.1 hx).1).2)
    (Finset.le_max' _ _ hM1)⟩

private theorem isPinHeaded_sdiff_Icc_of_nonempty {F : Finset ℕ+} (hF : F.Nonempty) :
    IsPinHeaded (Finset.Icc 1 (F.max' hF + 1) \ F) := by
  obtain ⟨hne, hmax⟩ := sdiff_Icc_nonempty_max' hF
  refine ⟨hne, fun m hm hmem ↦ ?_⟩
  rw [hmax] at hm
  have hmM : m = F.max' hF := PNat.eq <| by
    have hc := congrArg PNat.val hm; simp only [PNat.add_coe, PNat.val_ofNat] at hc; omega
  subst hmM; exact (Finset.mem_sdiff.1 hmem).2 (Finset.max'_mem F hF)

/-- Explicit inverse of `deleteFillEquiv`, sending `∅` to `{1}` and nonempty `F` to
`[1, max(F) + 1] \ F`. -/
def deleteFillInv (F : Finset ℕ+) : PinHeadedSet :=
  if hF : F.Nonempty then ⟨Finset.Icc 1 (F.max' hF + 1) \ F, isPinHeaded_sdiff_Icc_of_nonempty hF⟩
  else ⟨{1}, isPinHeaded_singleton 1⟩

/-- Bijection between pin-headed finite subsets of `ℕ+` and all finite subsets of `ℕ+` given by
`E ↦ [1, max(E)] \ E`. -/
def deleteFillEquiv : PinHeadedSet ≃ Finset ℕ+ where
  toFun E := Finset.Icc 1 (E.1.max' E.2.nonempty) \ E.1
  invFun := deleteFillInv
  left_inv := fun ⟨E, hE⟩ ↦ by
    apply Subtype.ext
    let M := E.max' hE.nonempty
    have hsub : E ⊆ Finset.Icc 1 M := fun x hx ↦ Finset.mem_Icc.2 ⟨one_le, Finset.le_max' E x hx⟩
    by_cases hM1 : M = 1
    · have hE1 : E = {1} := by
        obtain ⟨x₀, hx₀⟩ := hE.nonempty
        ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ le_antisymm (hM1 ▸ Finset.le_max' E x hx) one_le, ?_⟩
        rintro rfl; have hx01 : x₀ = 1 := le_antisymm (hM1 ▸ Finset.le_max' E x₀ hx₀) one_le
        exact hx01 ▸ hx₀
      have hempty : Finset.Icc 1 M \ E = ∅ := by rw [hM1, hE1, Finset.Icc_self, Finset.sdiff_self]
      change (deleteFillInv (Finset.Icc 1 M \ E)).1 = E
      rw [hempty]; simp only [deleteFillInv, Finset.not_nonempty_empty, ↓reduceDIte, hE1]
    · have hMgt : 1 < (M : ℕ) := by
        have h1 : 1 ≤ (M : ℕ) := M.pos; have hne : (M : ℕ) ≠ 1 := fun h ↦ hM1 (PNat.eq h); omega
      let m : ℕ+ := ⟨(M : ℕ) - 1, by omega⟩
      have hmc : (m : ℕ) = (M : ℕ) - 1 := rfl
      have hm1 : m + 1 = M := PNat.eq (by simp only [PNat.add_coe, PNat.val_ofNat, hmc]; omega)
      have hmF : m ∈ Finset.Icc 1 M \ E := Finset.mem_sdiff.2
        ⟨Finset.mem_Icc.2 ⟨one_le, (PNat.coe_le_coe m M).1 (by rw [hmc]; omega)⟩,
          hE.notMem_of_add_one_eq_max' hm1⟩
      have hFne : (Finset.Icc 1 M \ E).Nonempty := ⟨m, hmF⟩
      have hFmax : (Finset.Icc 1 M \ E).max' hFne = m := by
        refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ _ hmF)
        have hxM : x ≤ M := (Finset.mem_Icc.1 (Finset.mem_sdiff.1 hx).1).2
        have hxne : x ≠ M := fun h ↦ (Finset.mem_sdiff.1 hx).2 (h ▸ Finset.max'_mem E hE.nonempty)
        have hlt : x < M := lt_of_le_of_ne hxM hxne
        have hlt' : (x : ℕ) < (M : ℕ) := hlt
        exact (PNat.coe_le_coe x m).1 (by rw [hmc]; omega)
      change (deleteFillInv (Finset.Icc 1 M \ E)).1 = E
      simp only [deleteFillInv, hFne, ↓reduceDIte]
      rw [hFmax, hm1]; exact Finset.sdiff_sdiff_eq_self hsub
  right_inv F := by
    by_cases hF : F.Nonempty
    · have hinv : deleteFillInv F =
          ⟨Finset.Icc 1 (F.max' hF + 1) \ F, isPinHeaded_sdiff_Icc_of_nonempty hF⟩ := by
        simp only [deleteFillInv, hF, ↓reduceDIte]
      change Finset.Icc 1 ((deleteFillInv F).1.max' (deleteFillInv F).2.nonempty) \
        (deleteFillInv F).1 = F
      rw [hinv, (sdiff_Icc_nonempty_max' hF).2]
      exact Finset.sdiff_sdiff_eq_self fun x hx ↦ Finset.mem_Icc.2
        ⟨one_le, (Finset.le_max' F x hx).trans (le_of_lt (PNat.lt_add_right _ 1))⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hF]
      have hinv : deleteFillInv ∅ = ⟨{1}, isPinHeaded_singleton 1⟩ := by
        simp only [deleteFillInv, Finset.not_nonempty_empty, ↓reduceDIte]
      change Finset.Icc 1 ((deleteFillInv ∅).1.max' (deleteFillInv ∅).2.nonempty) \
        (deleteFillInv ∅).1 = ∅
      rw [hinv]; simp [Finset.Icc_self]
/-- Forward formula for `deleteFillEquiv`. -/
@[simp, grind =] theorem deleteFillEquiv_apply (E : PinHeadedSet) :
    deleteFillEquiv E = Finset.Icc 1 (E.1.max' E.2.nonempty) \ E.1 := by rfl
/-- Value of `deleteFillEquiv.symm` on `∅`. -/
@[simp, grind =] theorem deleteFillEquiv_symm_empty :
    deleteFillEquiv.symm ∅ = ⟨{1}, isPinHeaded_singleton 1⟩ := by
  change deleteFillInv ∅ = _; simp only [deleteFillInv, Finset.not_nonempty_empty, ↓reduceDIte]
/-- Underlying finset of `deleteFillEquiv.symm ∅`. -/
@[grind =] theorem coe_deleteFillEquiv_symm_empty :
    (deleteFillEquiv.symm ∅).1 = {1} := by rw [deleteFillEquiv_symm_empty]
/-- Underlying finset of `deleteFillEquiv.symm F` for nonempty `F`. -/
@[simp, grind =] theorem coe_deleteFillEquiv_symm_of_nonempty {F : Finset ℕ+} (hF : F.Nonempty) :
    (deleteFillEquiv.symm F).1 = Finset.Icc 1 (F.max' hF + 1) \ F := by
  change (deleteFillInv F).1 = _; simp only [deleteFillInv, hF, ↓reduceDIte]

/-! ## Hole-Filling Operations and Intertwining with Deletion -/

private theorem card_filter_lt_orderEmbOfFin (S : Finset ℕ+) (j : Fin S.card) :
    (S.filter (· < S.orderEmbOfFin rfl j)).card = j.1 := by
  let emb : Fin j.1 ↪ ℕ+ :=
    ⟨fun r ↦ S.orderEmbOfFin rfl ⟨r.1, r.2.trans j.2⟩, fun r₁ r₂ h ↦
      Fin.ext (congrArg (Fin.val : Fin S.card → ℕ) ((S.orderEmbOfFin rfl).injective h))⟩
  have heq : S.filter (· < S.orderEmbOfFin rfl j) = Finset.univ.map emb := by
    ext x; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, emb]
    refine ⟨fun ⟨hxS, hlt⟩ ↦ ?_, ?_⟩
    · obtain ⟨r, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hxS
      exact ⟨⟨r.1, (S.orderEmbOfFin rfl).lt_iff_lt.1 hlt⟩, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S rfl _,
        (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_of_lt_val r.2)⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
private def holeWindow (i : ℕ+) (F : Finset ℕ+) : Finset ℕ+ :=
  Finset.Icc 1 ⟨F.card + (i : ℕ), Nat.add_pos_right F.card i.pos⟩ \ F
private theorem le_card_holeWindow (i : ℕ+) (F : Finset ℕ+) :
    (i : ℕ) ≤ (holeWindow i F).card := by
  let N : ℕ+ := ⟨F.card + (i : ℕ), Nat.add_pos_right F.card i.pos⟩
  have hle : (Finset.Icc 1 N).card - F.card ≤ (holeWindow i F).card := Finset.le_card_sdiff F _
  have hcard : (Finset.Icc 1 N).card = (N : ℕ) + 1 - 1 := PNat.card_Icc 1 N
  have hN : (N : ℕ) = F.card + (i : ℕ) := rfl
  omega
/-- The `i`-th smallest element of `ℕ+ \ F`. -/
def nthHole (i : ℕ+) (F : Finset ℕ+) : ℕ+ :=
  (holeWindow i F).orderEmbOfFin rfl
    ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos (le_card_holeWindow i F)⟩
/-- `nthHole i F` lies outside `F`. -/
@[simp] theorem nthHole_notMem (i : ℕ+) (F : Finset ℕ+) : nthHole i F ∉ F :=
  (Finset.mem_sdiff.1 (Finset.orderEmbOfFin_mem (holeWindow i F) rfl _)).2
/-- Exactly `(i : ℕ) - 1` elements strictly below `nthHole i F` lie outside `F`. -/
@[simp, grind =] theorem card_Ico_sdiff_nthHole (i : ℕ+) (F : Finset ℕ+) :
    (Finset.Ico 1 (nthHole i F) \ F).card = (i : ℕ) - 1 := by
  let N : ℕ+ := ⟨F.card + (i : ℕ), Nat.add_pos_right F.card i.pos⟩
  let idx : Fin (holeWindow i F).card :=
    ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos (le_card_holeWindow i F)⟩
  have hxH : nthHole i F ∈ holeWindow i F := Finset.orderEmbOfFin_mem (holeWindow i F) rfl idx
  have hxle : nthHole i F ≤ N := (Finset.mem_Icc.1 (Finset.mem_sdiff.1 hxH).1).2
  have hset : Finset.Ico 1 (nthHole i F) \ F = (holeWindow i F).filter (· < nthHole i F) := by
    ext y
    have hyH : y ∈ holeWindow i F ↔ (1 ≤ y ∧ y ≤ N) ∧ y ∉ F := by
      change y ∈ Finset.Icc 1 N \ F ↔ _; rw [Finset.mem_sdiff, Finset.mem_Icc]
    rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_filter, hyH]
    exact ⟨fun ⟨⟨h1, hlt⟩, hyF⟩ ↦ ⟨⟨⟨h1, (le_of_lt hlt).trans hxle⟩, hyF⟩, hlt⟩,
      fun ⟨⟨⟨h1, _⟩, hyF⟩, hlt⟩ ↦ ⟨⟨h1, hlt⟩, hyF⟩⟩
  rw [hset]; exact card_filter_lt_orderEmbOfFin (holeWindow i F) idx
private theorem card_Ico_sdiff_lt_of_lt {F : Finset ℕ+} {a b : ℕ+} (hab : a < b) (ha : a ∉ F) :
    (Finset.Ico 1 a \ F).card < (Finset.Ico 1 b \ F).card := by
  have hsub : insert a (Finset.Ico 1 a \ F) ⊆ Finset.Ico 1 b \ F := fun y hy ↦ by
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact Finset.mem_sdiff.2 ⟨Finset.mem_Ico.2 ⟨one_le, hab⟩, ha⟩
    · obtain ⟨hy1, hyF⟩ := Finset.mem_sdiff.1 hy'
      exact Finset.mem_sdiff.2
        ⟨Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hy1).1, (Finset.mem_Ico.1 hy1).2.trans hab⟩, hyF⟩
  have hnot : a ∉ Finset.Ico 1 a \ F := fun h ↦ (Finset.mem_Ico.1 (Finset.mem_sdiff.1 h).1).2.false
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hle; omega
/-- Intrinsic characterization of `nthHole i F` as the unique element outside `F` preceded by
`(i : ℕ) - 1` holes. -/
theorem nthHole_eq_iff {i : ℕ+} {F : Finset ℕ+} {z : ℕ+} :
    nthHole i F = z ↔ z ∉ F ∧ (Finset.Ico 1 z \ F).card = (i : ℕ) - 1 := by
  refine ⟨fun h ↦ h ▸ ⟨nthHole_notMem i F, card_Ico_sdiff_nthHole i F⟩, fun ⟨hzF, hcard⟩ ↦ ?_⟩
  rcases lt_trichotomy (nthHole i F) z with hlt | heq | hgt
  · exact absurd (card_Ico_sdiff_lt_of_lt hlt (nthHole_notMem i F))
      (by rw [card_Ico_sdiff_nthHole, hcard]; exact lt_irrefl _)
  · exact heq
  · exact absurd (card_Ico_sdiff_lt_of_lt hgt hzF)
      (by rw [hcard, card_Ico_sdiff_nthHole]; exact lt_irrefl _)
/-- Hole-filling transformation `holeFill i F` adjoining the `i`-th smallest element of `ℕ+ \ F`. -/
def holeFill (i : ℕ+) (F : Finset ℕ+) : Finset ℕ+ := insert (nthHole i F) F
/-- Unapplied definitional equation for `holeFill`. -/
theorem holeFill_def (i : ℕ+) : holeFill i = fun F : Finset ℕ+ ↦ insert (nthHole i F) F := by rfl
/-- Evaluation formula for `holeFill`. -/
@[simp, grind =] theorem holeFill_apply (i : ℕ+) (F : Finset ℕ+) :
    holeFill i F = insert (nthHole i F) F := by rfl
/-- Adjoining the `i`-th hole increases cardinality by `1`. -/
@[grind =] theorem card_holeFill (i : ℕ+) (F : Finset ℕ+) :
    (holeFill i F).card = F.card + 1 := by
  rw [holeFill_apply, Finset.card_insert_of_notMem (nthHole_notMem i F)]
/-- Every finite subset `F : Finset ℕ+` omits at least one positive integer. -/
theorem exists_notMem_finset (F : Finset ℕ+) : ∃ n : ℕ+, n ∉ F := ⟨nthHole 1 F, nthHole_notMem 1 F⟩
/-- `nthHole 1 F` is the least element of `(F : Set ℕ+)ᶜ`. -/
theorem isLeast_nthHole_one (F : Finset ℕ+) : IsLeast ((F : Set ℕ+)ᶜ) (nthHole 1 F) := by
  refine ⟨nthHole_notMem 1 F, fun y hy ↦ ?_⟩
  by_contra hlt
  have hyIco : y ∈ Finset.Ico 1 (nthHole 1 F) \ F :=
    Finset.mem_sdiff.2 ⟨Finset.mem_Ico.2 ⟨one_le, not_le.1 hlt⟩, hy⟩
  have hcard := card_Ico_sdiff_nthHole 1 F
  simp only [PNat.val_ofNat, Nat.sub_self, Finset.card_eq_zero] at hcard
  rw [hcard] at hyIco; exact Finset.notMem_empty y hyIco
/-- Formula `holeFill 1 F = F ∪ {min(ℕ+ \ F)}` via `PNat.find`. -/
theorem holeFill_one (F : Finset ℕ+) :
    holeFill 1 F = insert (PNat.find (exists_notMem_finset F)) F := by
  rw [holeFill_apply]; congr 1; symm; rw [PNat.find_eq_iff]
  exact ⟨nthHole_notMem 1 F, fun n hn hnF ↦ hn.not_ge ((isLeast_nthHole_one F).2 hnF)⟩
private theorem orderEmbOfFin_lt_max'_of_add_one_le {E : Finset ℕ+} (hE : E.Nonempty) {i : ℕ+}
    (hi : (i : ℕ) + 1 ≤ E.card) :
    E.orderEmbOfFin rfl ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos (by omega)⟩ < E.max' hE := by
  have hpos : 0 < E.card := Finset.card_pos.2 hE
  have hipos : 0 < (i : ℕ) := i.pos
  let lastIdx : Fin E.card := ⟨E.card - 1, Nat.sub_one_lt_of_le hpos le_rfl⟩
  have hlt : (⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos (by omega)⟩ : Fin E.card) < lastIdx := by
    change (i : ℕ) - 1 < E.card - 1; omega
  exact ((E.orderEmbOfFin rfl).strictMono hlt).trans_le
    (Finset.le_max' E _ (Finset.orderEmbOfFin_mem E rfl lastIdx))
private theorem max'_alphaFinset_eq {E : Finset ℕ+} (hE : E.Nonempty) {i : ℕ+}
    (hi : (i : ℕ) + 1 ≤ E.card) :
    ∃ hne : (alphaFinset i E).Nonempty, (alphaFinset i E).max' hne = E.max' hE := by
  have hle : (i : ℕ) ≤ E.card := by omega
  have hlt := orderEmbOfFin_lt_max'_of_add_one_le hE hi
  have hmem : E.max' hE ∈ alphaFinset i E := by
    rw [alphaFinset_of_le hle]; exact Finset.mem_erase.2 ⟨hlt.ne', Finset.max'_mem E hE⟩
  refine ⟨⟨E.max' hE, hmem⟩, le_antisymm ?_ (Finset.le_max' _ _ hmem)⟩
  exact Finset.max'_le _ _ _ fun x hx ↦ Finset.le_max' E x (alphaFinset_subset i E hx)
/-- `alphaFinset i` preserves `IsPinHeaded` on sets of cardinality at least `i + 1`. -/
theorem IsPinHeaded.alphaFinset {E : Finset ℕ+} (hE : IsPinHeaded E) {i : ℕ+}
    (hi : (i : ℕ) + 1 ≤ E.card) : IsPinHeaded (alphaFinset i E) := by
  obtain ⟨hne, hmax⟩ := max'_alphaFinset_eq hE.nonempty hi
  refine ⟨hne, fun m hm hmE ↦ ?_⟩
  rw [hmax] at hm; exact hE.notMem_of_add_one_eq_max' hm (alphaFinset_subset i E hmE)
/-- Intertwining of entry deletion `alphaFinset i` and hole filling `holeFill i` under
`deleteFillEquiv` on pin-headed sets of cardinality at least `i + 1`. -/
theorem deleteFillEquiv_alphaFinset {E : Finset ℕ+} (hE : IsPinHeaded E) {i : ℕ+}
    (hi : (i : ℕ) + 1 ≤ E.card) :
    deleteFillEquiv ⟨alphaFinset i E, hE.alphaFinset hi⟩ =
      holeFill i (deleteFillEquiv ⟨E, hE⟩) := by
  have hle : (i : ℕ) ≤ E.card := by omega
  obtain ⟨_, hmax⟩ := max'_alphaFinset_eq hE.nonempty hi
  let M := E.max' hE.nonempty
  let F := deleteFillEquiv ⟨E, hE⟩
  let idx : Fin E.card := ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos hle⟩
  let x := E.orderEmbOfFin rfl idx
  have hxE : x ∈ E := Finset.orderEmbOfFin_mem E rfl idx
  have hxM : x < M := orderEmbOfFin_lt_max'_of_add_one_le hE.nonempty hi
  have hlhs : deleteFillEquiv ⟨alphaFinset i E, hE.alphaFinset hi⟩ = insert x F := by
    rw [deleteFillEquiv_apply]
    change Finset.Icc 1 ((alphaFinset i E).max' _) \ alphaFinset i E = insert x (Finset.Icc 1 M \ E)
    rw [hmax, alphaFinset_of_le hle]
    ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_Icc]
    refine ⟨fun ⟨hyI, hyE⟩ ↦ ?_, ?_⟩
    · by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hyI, fun h ↦ hyE ⟨hyx, h⟩⟩
    · rintro (rfl | ⟨hyI, hyE⟩)
      · exact ⟨⟨one_le, le_of_lt hxM⟩, fun h ↦ h.1 rfl⟩
      · exact ⟨hyI, fun h ↦ hyE h.2⟩
  have hxHole : nthHole i F = x := by
    rw [nthHole_eq_iff]
    refine ⟨fun hxF ↦ (Finset.mem_sdiff.1 hxF).2 hxE, ?_⟩
    have hset : Finset.Ico 1 x \ F = E.filter (· < x) := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_filter, F,
        deleteFillEquiv_apply, Finset.mem_Icc]
      refine ⟨fun ⟨⟨h1, hyx⟩, hnot⟩ ↦ ⟨?_, hyx⟩, fun ⟨hyE, hyx⟩ ↦ ?_⟩
      · by_contra hynotE
        exact hnot ⟨⟨h1, (le_of_lt hyx).trans (le_of_lt hxM)⟩, hynotE⟩
      · exact ⟨⟨one_le, hyx⟩, fun h ↦ h.2 hyE⟩
    rw [hset]; exact card_filter_lt_orderEmbOfFin E idx
  rw [hlhs, holeFill_apply, hxHole]

/-! ## Concentration of Walk Means on Pin-Headed Sets and Invariant Means -/

/-- For `y : IncrSeq (k + 1)` and `x : ℕ+`, the finite set attached to `incrAppendStep x y` is
pin-headed iff `x ≠ 1`. -/
theorem isPinHeaded_incrSeqEquivFinsetCard_incrAppendStep_iff {k : ℕ} (x : ℕ+)
    (y : IncrSeq (k + 1)) :
    IsPinHeaded (incrSeqEquivFinsetCard (k + 2) (incrAppendStep x y)).1 ↔ x ≠ 1 := by
  let z := incrAppendStep x y
  let E := (incrSeqEquivFinsetCard (k + 2) z).1
  have hzlast : z.1 (Fin.last (k + 1)) ∈ E :=
    (mem_incrSeqEquivFinsetCard_iff z _).2 ⟨Fin.last (k + 1), rfl⟩
  have hEne : E.Nonempty := ⟨z.1 (Fin.last (k + 1)), hzlast⟩
  have hmax : E.max' hEne = y.1 (Fin.last k) + x := by
    have h1 : E.max' hEne = z.1 (Fin.last (k + 1)) := by
      refine le_antisymm (Finset.max'_le _ _ _ fun u hu ↦ ?_) (Finset.le_max' _ _ hzlast)
      obtain ⟨j, rfl⟩ := (mem_incrSeqEquivFinsetCard_iff z u).1 hu
      exact z.2.monotone (Fin.le_last j)
    rw [h1, incrAppendStep_last]
  refine ⟨fun hpin hx1 ↦ ?_, fun hx1 ↦ ⟨hEne, fun m hm hmE ↦ ?_⟩⟩
  · subst hx1
    have hmem : y.1 (Fin.last k) ∈ E :=
      (mem_incrSeqEquivFinsetCard_iff z _).2
        ⟨(Fin.last k).castSucc, incrAppendStep_castSucc 1 y (Fin.last k)⟩
    exact hpin.notMem_of_add_one_eq_max' hmax.symm hmem
  · rw [hmax] at hm
    obtain ⟨j, hj⟩ := (mem_incrSeqEquivFinsetCard_iff z m).1 hmE
    refine Fin.lastCases (fun hlast ↦ ?_) (fun j₀ hj₀ ↦ ?_) j hj
    · rw [incrAppendStep_last] at hlast
      have hc := congrArg PNat.val (hlast.symm.trans hm.symm)
      simp only [PNat.add_coe, PNat.val_ofNat] at hc; omega
    · rw [incrAppendStep_castSucc] at hj₀
      have hle : (m : ℕ) ≤ (y.1 (Fin.last k) : ℕ) := by
        rw [← hj₀]; exact y.2.monotone (Fin.le_last j₀)
      have hxgt : 1 < (x : ℕ) := by
        have h1 : 1 ≤ (x : ℕ) := x.pos
        have hne : (x : ℕ) ≠ 1 := fun h ↦ hx1 (PNat.eq h)
        omega
      have hc := congrArg PNat.val hm
      simp only [PNat.add_coe, PNat.val_ofNat] at hc; omega
/-- Every walk mean `arensFinsetMean ν k` of an additively idempotent mean `ν : lp.DiscreteMean ℕ+`
assigns measure `1` to `{E : Finset ℕ+ | IsPinHeaded E}`. -/
theorem setMeasure_isPinHeaded_arensFinsetMean {ν : lp.DiscreteMean ℕ+} (hν : ν.IsAddIdempotent)
    (k : ℕ) : (arensFinsetMean ν k).setMeasure {E : Finset ℕ+ | IsPinHeaded E} = 1 := by
  have hdiff : ν.IsDiffuse := hν.isDiffuse_pnat
  rw [arensFinsetMean_def, arensFinsetCardMean_def, lp.DiscreteMean.setMeasure_map,
    lp.DiscreteMean.setMeasure_map]
  cases k with
  | zero =>
    have huniv : ((incrSeqEquivFinsetCard 1) ⁻¹'
        ((Subtype.val : {E : Finset ℕ+ // E.card = 1} → Finset ℕ+) ⁻¹'
          {E : Finset ℕ+ | IsPinHeaded E})) = Set.univ := by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred, Set.mem_univ, iff_true]
      have hsing : (incrSeqEquivFinsetCard 1 y).1 = {y.1 0} := by
        ext x; simp [Fin.exists_fin_one, eq_comm]
      rw [hsing]; exact isPinHeaded_singleton (y.1 0)
    rw [huniv, lp.DiscreteMean.setMeasure_univ]
  | succ k =>
    let S : Set (IncrSeq (k + 2)) := {y | IsPinHeaded (incrSeqEquivFinsetCard (k + 2) y).1}
    change (arensWalkMean ν (k + 1)).setMeasure S = 1
    have hcompl : (arensWalkMean ν (k + 1)).setMeasure Sᶜ = 0 := by
      rw [lp.DiscreteMean.setMeasure_def, arensWalkMean_succ_apply]
      have hslice : arensStepIntrovert (arensWalkMean ν k)
          (lp.DiscreteMean.indicatorInfty Sᶜ) = lp.DiscreteMean.indicatorInfty {1} :=
        lp.ext <| funext fun x ↦ by
          rw [arensStepIntrovert_apply, lp.DiscreteMean.compRightInfty_indicatorInfty,
            lp.DiscreteMean.indicatorInfty_apply]
          by_cases hx1 : x = 1
          · subst hx1
            have hpre : incrAppendStep 1 ⁻¹' Sᶜ = Set.univ := by
              ext y; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred, S,
                isPinHeaded_incrSeqEquivFinsetCard_incrAppendStep_iff, ne_eq, not_not, Set.mem_univ]
            rw [hpre, lp.DiscreteMean.indicatorInfty_univ, lp.DiscreteMean.map_one,
              Set.indicator_of_mem (Set.mem_singleton 1), Pi.one_apply]
          · have hpre : incrAppendStep x ⁻¹' Sᶜ = ∅ := by
              ext y; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred, S,
                isPinHeaded_incrSeqEquivFinsetCard_incrAppendStep_iff, ne_eq, hx1,
                not_false_eq_true, not_true_eq_false, Set.mem_empty_iff_false]
            rw [hpre, lp.DiscreteMean.indicatorInfty_empty, map_zero, Set.indicator_of_notMem hx1]
      rw [hslice, ← lp.DiscreteMean.setMeasure_def]; exact hdiff.setMeasure_singleton 1
    linarith [(arensWalkMean ν (k + 1)).setMeasure_compl S]
/-- `arensFinsetCardMean ν k` assigns measure `1` to pin-headed `(k + 1)`-element subsets. -/
theorem setMeasure_isPinHeaded_arensFinsetCardMean {ν : lp.DiscreteMean ℕ+}
    (hν : ν.IsAddIdempotent) (k : ℕ) :
    (arensFinsetCardMean ν k).setMeasure
      {E : {E : Finset ℕ+ // E.card = k + 1} | IsPinHeaded E.1} = 1 := by
  have h := setMeasure_isPinHeaded_arensFinsetMean hν k
  rwa [arensFinsetMean_def, lp.DiscreteMean.setMeasure_map] at h
private def cardPinSubtypeEquiv (m : ℕ) :
    {E : {E : Finset ℕ+ // E.card = m} // IsPinHeaded E.1} ≃
      {E : Finset ℕ+ // E.card = m ∧ IsPinHeaded E} where
  toFun E := ⟨E.1.1, E.1.2, E.2⟩
  invFun E := ⟨⟨E.1, E.2.1⟩, E.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Restriction of `arensFinsetCardMean ν k` to `{E : Finset ℕ+ // E.card = k + 1 ∧ IsPinHeaded E}`
for additively idempotent `ν`. -/
noncomputable def arensPinCardMean {ν : lp.DiscreteMean ℕ+} (hν : ν.IsAddIdempotent) (k : ℕ) :
    lp.DiscreteMean {E : Finset ℕ+ // E.card = k + 1 ∧ IsPinHeaded E} :=
  (meanSubtypeEquiv {E : {E : Finset ℕ+ // E.card = k + 1} | IsPinHeaded E.1}
    ⟨arensFinsetCardMean ν k, setMeasure_isPinHeaded_arensFinsetCardMean hν k⟩).map
      (cardPinSubtypeEquiv (k + 1))
/-- Forgetting `IsPinHeaded` from `arensPinCardMean hν k` recovers `arensFinsetCardMean ν k`. -/
@[simp, grind =] theorem map_toCard_arensPinCardMean {ν : lp.DiscreteMean ℕ+}
    (hν : ν.IsAddIdempotent) (k : ℕ) :
    (arensPinCardMean hν k).map (fun E ↦ ⟨E.1, E.2.1⟩) = arensFinsetCardMean ν k := by
  let S : Set {E : Finset ℕ+ // E.card = k + 1} := {E | IsPinHeaded E.1}
  let m₀ : {μ : lp.DiscreteMean {E : Finset ℕ+ // E.card = k + 1} // μ.setMeasure S = 1} :=
    ⟨arensFinsetCardMean ν k, setMeasure_isPinHeaded_arensFinsetCardMean hν k⟩
  change ((meanSubtypeEquiv S m₀).map (cardPinSubtypeEquiv (k + 1))).map
    (fun E ↦ ⟨E.1, E.2.1⟩) = m₀.1
  rw [lp.DiscreteMean.map_comp]
  have hcomp : (fun E : {E : Finset ℕ+ // E.card = k + 1 ∧ IsPinHeaded E} ↦
      (⟨E.1, E.2.1⟩ : {E : Finset ℕ+ // E.card = k + 1})) ∘ cardPinSubtypeEquiv (k + 1) =
        Subtype.val := rfl
  rw [hcomp]
  exact (meanSubtypeEquiv_symm_coe S (meanSubtypeEquiv S m₀)).symm.trans
    (congrArg Subtype.val ((meanSubtypeEquiv S).symm_apply_apply m₀))
/-- Pushforward of `arensPinCardMean hν k` to `PinHeadedSet`. -/
noncomputable def arensPinMean {ν : lp.DiscreteMean ℕ+} (hν : ν.IsAddIdempotent) (k : ℕ) :
    lp.DiscreteMean PinHeadedSet :=
  (arensPinCardMean hν k).map fun E ↦ ⟨E.1, E.2.2⟩
/-- Definitional equation for `arensPinMean`. -/
theorem arensPinMean_def {ν : lp.DiscreteMean ℕ+} (hν : ν.IsAddIdempotent) (k : ℕ) :
    arensPinMean hν k = (arensPinCardMean hν k).map fun E ↦ ⟨E.1, E.2.2⟩ := by rfl
/-- Restricted deletion invariance as means on `{E : Finset ℕ+ // E.card = k + 1}` for all
`1 ≤ i ≤ k + 2`. -/
theorem map_alphaFinset_arensPinCardMean_toCard {ν : lp.DiscreteMean ℕ+} (hν : ν.IsAddIdempotent)
    (k : ℕ) {i : ℕ+} (hi : (i : ℕ) ≤ k + 2) :
    (arensPinCardMean hν (k + 1)).map
      (fun E ↦ (⟨alphaFinset i E.1, by
        rw [card_alphaFinset_of_le (by rw [E.2.1]; exact hi), E.2.1]; omega⟩ :
          {E : Finset ℕ+ // E.card = k + 1})) =
      (arensPinCardMean hν k).map (fun E ↦ ⟨E.1, E.2.1⟩) := by
  rw [map_toCard_arensPinCardMean]
  let delCard : {E : Finset ℕ+ // E.card = k + 2} → {E : Finset ℕ+ // E.card = k + 1} :=
    fun E ↦ ⟨alphaFinset i E.1, by rw [card_alphaFinset_of_le (by rw [E.2]; exact hi), E.2]; omega⟩
  have hfactor : (fun E : {E : Finset ℕ+ // E.card = k + 2 ∧ IsPinHeaded E} ↦
      (⟨alphaFinset i E.1, by
        rw [card_alphaFinset_of_le (by rw [E.2.1]; exact hi), E.2.1]; omega⟩ :
          {E : Finset ℕ+ // E.card = k + 1})) = delCard ∘ fun E ↦ ⟨E.1, E.2.1⟩ := rfl
  rw [hfactor, ← lp.DiscreteMean.map_comp, map_toCard_arensPinCardMean]
  have hval : ((arensFinsetCardMean ν (k + 1)).map delCard).map Subtype.val =
      (arensFinsetCardMean ν k).map Subtype.val := by
    rw [lp.DiscreteMean.map_comp, show Subtype.val ∘ delCard = alphaFinset i ∘ Subtype.val from rfl,
      ← lp.DiscreteMean.map_comp, ← arensFinsetMean_def, ← arensFinsetMean_def]
    exact map_alphaFinset_arensFinsetMean hν k hi
  refine lp.DiscreteMean.ext fun f ↦ ?_
  let extf := lp.DiscreteMean.extendZeroInfty {E : Finset ℕ+ | E.card = k + 1} f
  have hret : lp.compRightInfty Subtype.val extf = f :=
    lp.DiscreteMean.compRightInfty_val_extendZeroInfty {E : Finset ℕ+ | E.card = k + 1} f
  calc (arensFinsetCardMean ν (k + 1)).map delCard f
      = (((arensFinsetCardMean ν (k + 1)).map delCard).map Subtype.val) extf := by
        rw [lp.DiscreteMean.map_apply Subtype.val, hret]
    _ = ((arensFinsetCardMean ν k).map Subtype.val) extf := by rw [hval]
    _ = arensFinsetCardMean ν k f := by rw [lp.DiscreteMean.map_apply Subtype.val, hret]
/-- Restricted deletion invariance on `{E : Finset ℕ+ // E.card = k + 1 ∧ IsPinHeaded E}` for all
`1 ≤ i ≤ k + 1`. -/
theorem map_alphaFinset_arensPinCardMean {ν : lp.DiscreteMean ℕ+} (hν : ν.IsAddIdempotent)
    (k : ℕ) {i : ℕ+} (hi : (i : ℕ) ≤ k + 1) :
    (arensPinCardMean hν (k + 1)).map
      (fun E ↦ (⟨alphaFinset i E.1, by
        rw [card_alphaFinset_of_le (by rw [E.2.1]; omega), E.2.1]; omega,
        E.2.2.alphaFinset (by rw [E.2.1]; omega)⟩ :
          {E : Finset ℕ+ // E.card = k + 1 ∧ IsPinHeaded E})) =
      arensPinCardMean hν k := by
  let S : Set {E : Finset ℕ+ // E.card = k + 1} := {E | IsPinHeaded E.1}
  let proj : {E : Finset ℕ+ // E.card = k + 1 ∧ IsPinHeaded E} →
      {E : Finset ℕ+ // E.card = k + 1} := fun E ↦ ⟨E.1, E.2.1⟩
  let delPin : {E : Finset ℕ+ // E.card = k + 2 ∧ IsPinHeaded E} →
      {E : Finset ℕ+ // E.card = k + 1 ∧ IsPinHeaded E} := fun E ↦
    ⟨alphaFinset i E.1, by rw [card_alphaFinset_of_le (by rw [E.2.1]; omega), E.2.1]; omega,
      E.2.2.alphaFinset (by rw [E.2.1]; omega)⟩
  have hproj : ((arensPinCardMean hν (k + 1)).map delPin).map proj =
      (arensPinCardMean hν k).map proj := by
    rw [lp.DiscreteMean.map_comp]; exact map_alphaFinset_arensPinCardMean_toCard hν k (by omega)
  refine lp.DiscreteMean.ext fun f ↦ ?_
  let g := lp.DiscreteMean.extendZeroInfty S (lp.compRightInfty (cardPinSubtypeEquiv (k + 1)) f)
  have hret : lp.compRightInfty proj g = f := lp.ext <| funext fun ⟨E, hcard, hpin⟩ ↦ by
    have hmem : (⟨E, hcard⟩ : {E : Finset ℕ+ // E.card = k + 1}) ∈ S := hpin
    rw [lp.compRightInfty_apply, lp.DiscreteMean.extendZeroInfty_apply_of_mem _ hmem,
      lp.compRightInfty_apply]; rfl
  calc (arensPinCardMean hν (k + 1)).map delPin f
      = (((arensPinCardMean hν (k + 1)).map delPin).map proj) g := by
        rw [lp.DiscreteMean.map_apply proj, hret]
    _ = ((arensPinCardMean hν k).map proj) g := by rw [hproj]
    _ = arensPinCardMean hν k f := by rw [lp.DiscreteMean.map_apply proj, hret]
/-- Restricted deletion invariance landing in `PinHeadedSet` for `1 ≤ i ≤ k + 1`. -/
theorem map_alphaFinset_arensPinMean {ν : lp.DiscreteMean ℕ+} (hν : ν.IsAddIdempotent)
    (k : ℕ) {i : ℕ+} (hi : (i : ℕ) ≤ k + 1) :
    (arensPinCardMean hν (k + 1)).map
      (fun E ↦ (⟨alphaFinset i E.1, E.2.2.alphaFinset (by rw [E.2.1]; omega)⟩ : PinHeadedSet)) =
      arensPinMean hν k := by
  rw [arensPinMean_def, ← map_alphaFinset_arensPinCardMean hν k hi, lp.DiscreteMean.map_comp]; rfl
/-- Pushforward of `arensPinMean hν k` to `Finset ℕ+` along `deleteFillEquiv`. -/
noncomputable def holeFillWalkMean {ν : lp.DiscreteMean ℕ+} (hν : ν.IsAddIdempotent) (k : ℕ) :
    lp.DiscreteMean (Finset ℕ+) :=
  (arensPinMean hν k).map deleteFillEquiv
/-- Definitional equation for `holeFillWalkMean`. -/
theorem holeFillWalkMean_def {ν : lp.DiscreteMean ℕ+} (hν : ν.IsAddIdempotent) (k : ℕ) :
    holeFillWalkMean hν k = (arensPinMean hν k).map deleteFillEquiv := by rfl
/-- Hole-filling equivariance `(holeFillWalkMean hν (k + 1)).map (holeFill i) =
holeFillWalkMean hν k` for all `1 ≤ i ≤ k + 1`. -/
theorem map_holeFill_holeFillWalkMean {ν : lp.DiscreteMean ℕ+} (hν : ν.IsAddIdempotent)
    (k : ℕ) {i : ℕ+} (hi : (i : ℕ) ≤ k + 1) :
    (holeFillWalkMean hν (k + 1)).map (holeFill i) = holeFillWalkMean hν k := by
  rw [holeFillWalkMean_def, arensPinMean_def, lp.DiscreteMean.map_comp, lp.DiscreteMean.map_comp,
    holeFillWalkMean_def, ← map_alphaFinset_arensPinMean hν k hi, lp.DiscreteMean.map_comp]
  congr 1; funext E; exact (deleteFillEquiv_alphaFinset E.2.2 (by rw [E.2.1]; omega)).symm
/-- Existence of a sequence of discrete means `μ : ℕ → lp.DiscreteMean (Finset ℕ+)` satisfying
`(μ (k + 1)).map (holeFill i) = μ k` whenever `(i : ℕ) ≤ k + 1`. -/
theorem exists_holeFill_equivariant_means :
    ∃ μ : ℕ → lp.DiscreteMean (Finset ℕ+),
      ∀ k : ℕ, ∀ i : ℕ+, (i : ℕ) ≤ k + 1 → (μ (k + 1)).map (holeFill i) = μ k := by
  obtain ⟨ν, -, hν, -⟩ := lp.DiscreteMean.exists_shiftInvariant_pnat
  exact ⟨holeFillWalkMean hν, fun k _ hi ↦ map_holeFill_holeFillWalkMean hν k hi⟩
/-- Existence of a discrete mean on `Finset ℕ+` invariant under every hole-filling operation
`holeFill i` (`i : ℕ+`). -/
theorem exists_holeFill_invariant_mean :
    ∃ μ : lp.DiscreteMean (Finset ℕ+), ∀ i : ℕ+, μ.map (holeFill i) = μ := by
  obtain ⟨μs, hμs⟩ := exists_holeFill_equivariant_means
  let barMean (n : ℕ) : lp.DiscreteMean (Finset ℕ+) :=
    lp.DiscreteMean.finsetAvg (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero n)) μs
  have htend (i : ℕ+) (f : ℓ^∞(Finset ℕ+, ℝ)) :
      Tendsto (fun n : ℕ ↦ (barMean n).map (holeFill i) f - (barMean n).map id f)
        atTop (𝓝 0) := by
    let m : ℕ := (i : ℕ) - 1
    let C : ℝ := (2 * ((m + 2 : ℕ) : ℝ)) * ‖f‖
    have hterm_le (k : ℕ) : |(μs k).map (holeFill i) f - μs k f| ≤ 2 * ‖f‖ :=
      (abs_sub _ _).trans
        (by linarith [((μs k).map (holeFill i)).abs_apply_le_norm f, (μs k).abs_apply_le_norm f])
    have htele (r : ℕ) :
        ∑ k ∈ Finset.range (m + 1 + r), ((μs k).map (holeFill i) f - μs k f) =
          (∑ k ∈ Finset.range (m + 1), ((μs k).map (holeFill i) f - μs k f)) +
            (μs m f - μs (m + r) f) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [← Nat.add_assoc, Finset.sum_range_succ, ih, show m + 1 + r = (m + r) + 1 by omega,
          hμs (m + r) i (by have := i.pos; omega), ← Nat.add_assoc]
        ring
    have hsum_le (n : ℕ) :
        |∑ k ∈ Finset.range (n + 1), ((μs k).map (holeFill i) f - μs k f)| ≤ C := by
      by_cases hnm : n ≤ m
      · have hle1 : |∑ k ∈ Finset.range (n + 1), ((μs k).map (holeFill i) f - μs k f)| ≤
            ((n + 1 : ℕ) : ℝ) * (2 * ‖f‖) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq (by simp)
        have hle2 : ((n + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        dsimp only [C]; nlinarith [norm_nonneg f]
      · rw [show n + 1 = m + 1 + (n - m) by omega, htele (n - m)]
        have hhead : |∑ k ∈ Finset.range (m + 1), ((μs k).map (holeFill i) f - μs k f)| ≤
            ((m + 1 : ℕ) : ℝ) * (2 * ‖f‖) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq (by simp)
        have htail : |μs m f - μs (m + (n - m)) f| ≤ 2 * ‖f‖ := (abs_sub _ _).trans
          (by linarith [(μs m).abs_apply_le_norm f, (μs (m + (n - m))).abs_apply_le_norm f])
        refine (abs_add_le _ _).trans ?_
        dsimp only [C]; push_cast at hhead ⊢; linarith
    have hbound (n : ℕ) : ‖(barMean n).map (holeFill i) f - (barMean n).map id f‖ ≤
        C * ((n + 1 : ℝ))⁻¹ := by
      rw [lp.DiscreteMean.map_id, lp.DiscreteMean.map_apply, lp.DiscreteMean.finsetAvg_apply,
        lp.DiscreteMean.finsetAvg_apply, Finset.card_range]
      push_cast; rw [← mul_sub, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity), mul_comm]
      gcongr; simpa only [lp.DiscreteMean.map_apply] using hsum_le n
    refine squeeze_zero_norm hbound ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [mul_zero] using hinv.const_mul C
  obtain ⟨μ, -, hμ⟩ := lp.DiscreteMean.exists_mapClusterPt_map_eq (l := (atTop : Filter ℕ))
    (ms := barMean) (g := holeFill) (h := fun _ ↦ id) htend
  exact ⟨μ, fun i ↦ (hμ i).trans μ.map_id⟩

end Papers.arxiv_2505_21484

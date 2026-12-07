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

public import PaperLib.GroupTheory.Amenable.DayFixedPoint
public import Papers.arxiv_2505_21484.FacialMonoid
public import Papers.arxiv_2505_21484.MonotoneCore
import PaperLib.GroupTheory.Amenable.ArensDayMazur
import PaperLib.GroupTheory.Amenable.DiscreteMean
import Mathlib.Algebra.Group.Opposite
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Data.PNat.Find
import Mathlib.Data.PNat.Interval
import Mathlib.Tactic.Linarith
import Papers.arxiv_2505_21484.DeletingFilling

/-!
# Monotone Monoid Representations, Amenability, and Simplicial Factorization

Representations of $S$ and $S^{\mathrm{op}}$ inside $\mathrm{End}_\le^{\mathrm{tr}}(\mathbf{N})$,
the Galois pseudo-inverse diagram (Proposition B.5), the amenability
dichotomy for countable submonoids (Corollary B.7) and Polish monotone monoids (Theorem B.1),
and $\mathrm{End}_\le^{\mathrm{tr}}(\mathbf{N}) = S \, S^{\mathrm{op}}$
(Epilogue) from Appendix B (`\label{sec:related}`, lines 792--993) of Tom Hutchcroft, Nicolas
Monod, and Omer Tamuz, `arXiv:2505.21484v2` (`arXiv:2505.21484`; compiled source
`sums.tex`), proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21484

open Filter Function Set Topology
open scoped lp ENNReal NNReal

private theorem coe_le_coe_iff {a b : ℕ+} : (a : ℕ) ≤ (b : ℕ) ↔ a ≤ b := Iff.rfl
private theorem coe_lt_coe_iff {a b : ℕ+} : (a : ℕ) < (b : ℕ) ↔ a < b := Iff.rfl
private theorem submonoid_ext {S : Submonoid PNatSelfMap} {f g : ↥S} (h : ∀ n : ℕ+, f n = g n) :
    f = g := DFunLike.ext f g h
private def pnatOfSucc (m : ℕ) : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
@[simp] private theorem coe_pnatOfSucc (m : ℕ) : (pnatOfSucc m : ℕ) = m + 1 := rfl

/-! ## Representations of $S$ and $S^{\mathrm{op}}$ on $\mathbf{N}$ -/

/-- Facial relation $s_j s_i = s_i s_{j + 1}$ ($i \le j$) in $\mathrm{Epi}_\le^{\mathrm{tr}}$. -/
theorem monoFaceMapTr_mul_monoFaceMapTr {i j : ℕ+} (hij : i ≤ j) :
    monoFaceMapTr j * monoFaceMapTr i = monoFaceMapTr i * monoFaceMapTr (j + 1) :=
  Subtype.ext (by rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_monoFaceMapTr, coe_monoFaceMapTr,
    coe_monoFaceMapTr, monoFaceMap_mul_monoFaceMap hij])
/-- Representation $S \to \mathrm{Epi}_\le^{\mathrm{tr}}$ sending $s_i$ to `monoFaceMapTr i`. -/
def facialToEpiLeTr : FacialMonoid →* ↥epiLeTr :=
  facialLift monoFaceMapTr fun _ _ hij ↦ monoFaceMapTr_mul_monoFaceMapTr hij
/-- Unapplied definitional equation for `facialToEpiLeTr`. -/
theorem facialToEpiLeTr_def : facialToEpiLeTr =
    facialLift monoFaceMapTr fun _ _ hij ↦ monoFaceMapTr_mul_monoFaceMapTr hij := by rfl
/-- `facialToEpiLeTr` sends `facialGen i` to `monoFaceMapTr i`. -/
@[simp, grind =] theorem facialToEpiLeTr_facialGen (i : ℕ+) :
    facialToEpiLeTr (facialGen i) = monoFaceMapTr i := facialLift_facialGen _ _ i
/-- Coercion to `PNatSelfMap` of `facialToEpiLeTr (facialGen i)`. -/
theorem coe_facialToEpiLeTr_facialGen (i : ℕ+) :
    (facialToEpiLeTr (facialGen i) : PNatSelfMap) = monoFaceMap i := by
  rw [facialToEpiLeTr_facialGen, coe_monoFaceMapTr]
/-- Coface relation $t_i t_j = t_{j + 1} t_i$ ($i \le j$) in $\mathrm{Emb}_\le^{\mathrm{tr}}$. -/
theorem monoCofaceMapTr_mul_monoCofaceMapTr {i j : ℕ+} (hij : i ≤ j) :
    monoCofaceMapTr i * monoCofaceMapTr j = monoCofaceMapTr (j + 1) * monoCofaceMapTr i :=
  Subtype.ext (by rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_monoCofaceMapTr,
    coe_monoCofaceMapTr, coe_monoCofaceMapTr, monoCofaceMap_mul_monoCofaceMap hij])
/-- Representation $S^{\mathrm{op}} \to \mathrm{Emb}_\le^{\mathrm{tr}}$ via `monoCofaceMapTr`. -/
def facialOpToEmbLeTr : FacialMonoidᵐᵒᵖ →* ↥embLeTr where
  toFun x := ((facialLift (fun i ↦ MulOpposite.op (monoCofaceMapTr i)) fun _ _ hij ↦ by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul,
      monoCofaceMapTr_mul_monoCofaceMapTr hij]) x.unop).unop
  map_one' := by simp
  map_mul' x y := by rw [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]
/-- Pointwise definitional equation for `facialOpToEmbLeTr`. -/
theorem facialOpToEmbLeTr_def (x : FacialMonoidᵐᵒᵖ) : facialOpToEmbLeTr x =
    ((facialLift (fun i ↦ MulOpposite.op (monoCofaceMapTr i)) fun _ _ hij ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul,
        monoCofaceMapTr_mul_monoCofaceMapTr hij]) x.unop).unop := by rfl
/-- `facialOpToEmbLeTr` sends `MulOpposite.op (facialGen i)` to `monoCofaceMapTr i`. -/
@[simp, grind =] theorem facialOpToEmbLeTr_op_facialGen (i : ℕ+) :
    facialOpToEmbLeTr (MulOpposite.op (facialGen i)) = monoCofaceMapTr i := by
  rw [facialOpToEmbLeTr_def, MulOpposite.unop_op, facialLift_facialGen, MulOpposite.unop_op]
/-- Coercion to `PNatSelfMap` of `facialOpToEmbLeTr (MulOpposite.op (facialGen i))`. -/
theorem coe_facialOpToEmbLeTr_op_facialGen (i : ℕ+) :
    (facialOpToEmbLeTr (MulOpposite.op (facialGen i)) : PNatSelfMap) = monoCofaceMap i := by
  rw [facialOpToEmbLeTr_op_facialGen, coe_monoCofaceMapTr]

/-! ## Fiber Multiplicities and Isomorphism $S \cong \mathrm{Epi}_\le^{\mathrm{tr}}$ -/

private noncomputable def epiFiber (f : ↥epiLe) (j : ℕ+) : Finset ℕ+ :=
  (finite_preimage_singleton_of_mem_epiLe f.2 j).toFinset
@[simp] private theorem mem_epiFiber (f : ↥epiLe) (j n : ℕ+) : n ∈ epiFiber f j ↔ f n = j := by
  simp [epiFiber]
private theorem monoFaceMap_eq_iff_of_lt {i j : ℕ+} (hji : j < i) (y : ℕ+) :
    monoFaceMap i y = j ↔ y = j := by
  simp only [← PNat.coe_inj, coe_monoFaceMap_apply]; have := coe_lt_coe_iff.mpr hji; have := y.pos
  split_ifs with hyi; · omega
  have := coe_lt_coe_iff.mpr (not_le.mp hyi); omega
private theorem monoFaceMap_eq_self_iff (i y : ℕ+) :
    monoFaceMap i y = i ↔ y = i ∨ y = i + 1 := by
  simp only [← PNat.coe_inj, coe_monoFaceMap_apply, PNat.add_coe, PNat.one_coe]
  have := i.pos; have := y.pos; split_ifs with hyi
  · have := coe_le_coe_iff.mpr hyi; omega
  · have := coe_lt_coe_iff.mpr (not_le.mp hyi); omega
private theorem monoFaceMap_eq_iff_of_gt {i j : ℕ+} (hij : i < j) (y : ℕ+) :
    monoFaceMap i y = j ↔ y = j + 1 := by
  simp only [← PNat.coe_inj, coe_monoFaceMap_apply, PNat.add_coe, PNat.one_coe]
  have := coe_lt_coe_iff.mpr hij; have := y.pos; split_ifs with hyi
  · have := coe_le_coe_iff.mpr hyi; omega
  · have := coe_lt_coe_iff.mpr (not_le.mp hyi); omega
private theorem mem_le_of_isChain_ge {i : ℕ+} {l : List ℕ+} (h : List.IsChain (· ≥ ·) (i :: l)) :
    l.IsChain (· ≥ ·) ∧ ∀ x ∈ l, x ≤ i := by
  have hp := List.isChain_iff_pairwise.mp h; rw [List.pairwise_cons] at hp
  exact ⟨List.isChain_iff_pairwise.mpr hp.2, fun x hx ↦ hp.1 x hx⟩
private theorem card_epiFiber_facialToEpiLeTr_ofList :
    ∀ (l : List ℕ+), l.IsChain (· ≥ ·) → ∀ j : ℕ+,
      (epiFiber (Submonoid.inclusion epiLeTr_le_epiLe
        (facialToEpiLeTr (PresentedMonoid.mk facialRel (FreeMonoid.ofList l)))) j).card =
        l.count j + 1
  | [], _, j => by
    rw [show epiFiber (Submonoid.inclusion epiLeTr_le_epiLe (facialToEpiLeTr
      (PresentedMonoid.mk facialRel (FreeMonoid.ofList [])))) j = {j} by
      ext n; simp [submonoid_one_apply], Finset.card_singleton]; rfl
  | i :: l, hchain, j => by
    obtain ⟨hl_chain, hl_le⟩ := mem_le_of_isChain_ge hchain
    let g := facialToEpiLeTr (PresentedMonoid.mk facialRel (FreeMonoid.ofList l))
    let gE := Submonoid.inclusion epiLeTr_le_epiLe g
    have hmul : facialToEpiLeTr (PresentedMonoid.mk facialRel (FreeMonoid.ofList (i :: l))) =
        monoFaceMapTr i * g := by
      change facialToEpiLeTr (PresentedMonoid.mk facialRel (.of i * FreeMonoid.ofList l)) = _
      rw [map_mul, map_mul, ← facialGen_eq_mk_of, facialToEpiLeTr_facialGen]
    have happly (n : ℕ+) :
        Submonoid.inclusion epiLeTr_le_epiLe (monoFaceMapTr i * g) n = monoFaceMap i (gE n) := by
      rw [submonoid_inclusion_apply, submonoid_mul_apply, ← coe_submonoid_apply,
        coe_monoFaceMapTr, submonoid_inclusion_apply]
    rw [hmul]; rcases lt_trichotomy j i with hji | rfl | hij
    · rw [show epiFiber (Submonoid.inclusion epiLeTr_le_epiLe (monoFaceMapTr i * g)) j =
          epiFiber gE j by ext n; rw [mem_epiFiber, mem_epiFiber, happly,
            monoFaceMap_eq_iff_of_lt hji],
        card_epiFiber_facialToEpiLeTr_ofList l hl_chain j,
        List.count_cons_of_ne (ne_of_lt hji).symm]
    · have hfib : epiFiber (Submonoid.inclusion epiLeTr_le_epiLe (monoFaceMapTr j * g)) j =
          epiFiber gE j ∪ epiFiber gE (j + 1) := by
        ext n; rw [mem_epiFiber, Finset.mem_union, mem_epiFiber, mem_epiFiber, happly,
          monoFaceMap_eq_self_iff]
      have hdisj : Disjoint (epiFiber gE j) (epiFiber gE (j + 1)) :=
        Finset.disjoint_left.mpr fun n h1 h2 ↦ by
          rw [mem_epiFiber] at h1 h2; have := congrArg PNat.val (h1.symm.trans h2); simp at this
      have hnotMem : j + 1 ∉ l := fun hmem ↦ by
        have := coe_le_coe_iff.mpr (hl_le _ hmem); simp at this
      rw [hfib, Finset.card_union_of_disjoint hdisj,
        card_epiFiber_facialToEpiLeTr_ofList l hl_chain j,
        card_epiFiber_facialToEpiLeTr_ofList l hl_chain (j + 1),
        List.count_eq_zero.mpr hnotMem, List.count_cons_self]
    · have hnotMem_j : j ∉ l := fun hmem ↦ not_lt_of_ge (hl_le _ hmem) hij
      have hnotMem_j1 : j + 1 ∉ l := fun hmem ↦ by
        have := coe_le_coe_iff.mpr (hl_le _ hmem); have := coe_lt_coe_iff.mpr hij
        simp only [PNat.add_coe, PNat.one_coe] at *; omega
      rw [show epiFiber (Submonoid.inclusion epiLeTr_le_epiLe (monoFaceMapTr i * g)) j =
          epiFiber gE (j + 1) by ext n; rw [mem_epiFiber, mem_epiFiber, happly,
            monoFaceMap_eq_iff_of_gt hij],
        card_epiFiber_facialToEpiLeTr_ofList l hl_chain (j + 1),
        List.count_eq_zero.mpr hnotMem_j1, List.count_cons_of_ne (ne_of_gt hij).symm,
        List.count_eq_zero.mpr hnotMem_j]
private theorem eq_of_isChain_ge_of_count_eq :
    ∀ {u v : List ℕ+}, u.IsChain (· ≥ ·) → v.IsChain (· ≥ ·) →
      (∀ j : ℕ+, u.count j = v.count j) → u = v
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hcnt => by have := hcnt b; simp at this
  | a :: _, [], _, _, hcnt => by have := hcnt a; simp at this
  | a :: u, b :: v, hu, hv, hcnt => by
    obtain ⟨hu', hu_le⟩ := mem_le_of_isChain_ge hu; obtain ⟨hv', hv_le⟩ := mem_le_of_isChain_ge hv
    have hle {x y : ℕ+} {w : List ℕ+} (hw : ∀ z ∈ w, z ≤ y) (hpos : 0 < (y :: w).count x) :
        x ≤ y := (List.mem_cons.mp (List.count_pos_iff.mp hpos)).elim le_of_eq (hw x)
    obtain rfl : a = b := le_antisymm (hle hv_le (by rw [← hcnt a]; simp))
      (hle hu_le (by rw [hcnt b]; simp))
    congr 1; refine eq_of_isChain_ge_of_count_eq hu' hv' fun j ↦ ?_
    have hj := hcnt j; by_cases hja : j = a
    · subst hja; simp only [List.count_cons_self] at hj; omega
    · simp only [List.count_cons_of_ne (Ne.symm hja)] at hj; exact hj

/-- The canonical representation `facialToEpiLeTr` of `FacialMonoid` is injective. -/
theorem injective_facialToEpiLeTr : Injective facialToEpiLeTr := fun x y hxy ↦ by
  obtain ⟨u, ⟨hu_desc, rfl⟩, _⟩ := existsUnique_descendingNormalForm x
  obtain ⟨v, ⟨hv_desc, rfl⟩, _⟩ := existsUnique_descendingNormalForm y
  let hu := isDescendingNormalForm_iff.mp hu_desc; let hv := isDescendingNormalForm_iff.mp hv_desc
  have hcnt (j : ℕ+) : u.toList.count j = v.toList.count j := by
    have h1 := card_epiFiber_facialToEpiLeTr_ofList u.toList hu j
    have h2 := card_epiFiber_facialToEpiLeTr_ofList v.toList hv j
    simp only [FreeMonoid.ofList_toList] at h1 h2; rw [hxy] at h1; omega
  exact congrArg _ (FreeMonoid.ext (eq_of_isChain_ge_of_count_eq hu hv hcnt))

private theorem card_pnat_Ico_one (M : ℕ+) : (Finset.Ico 1 M).card = (M : ℕ) - 1 := by
  have himg : (Finset.Ico (1 : ℕ+) M).image PNat.val = Finset.Ico 1 (M : ℕ) := by
    ext k; simp only [Finset.mem_image, Finset.mem_Ico]
    exact ⟨fun ⟨x, ⟨_, hxM⟩, hxk⟩ ↦ ⟨hxk ▸ x.pos, hxk ▸ coe_lt_coe_iff.mpr hxM⟩,
      fun ⟨hk1, hkM⟩ ↦ ⟨⟨k, hk1⟩, ⟨one_le, coe_lt_coe_iff.mp hkM⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ PNat.coe_injective, himg, Nat.card_Ico]
private theorem epiLe_eq_of_card_epiFiber_eq {f g : ↥epiLe}
    (hcard : ∀ j : ℕ+, (epiFiber f j).card = (epiFiber g j).card) : f = g := by
  apply injective_epiToEmbPseudoInv; refine submonoid_ext fun x ↦ ?_; by_cases hx1 : x = 1
  · subst hx1
    exact (le_antisymm ((epiToEmbPseudoInv_apply_le_iff f 1 1).mpr one_le) one_le).trans
      (le_antisymm ((epiToEmbPseudoInv_apply_le_iff g 1 1).mpr one_le) one_le).symm
  · have hx_gt : 1 < (x : ℕ) :=
      Nat.lt_of_le_of_ne x.pos (Ne.symm fun h ↦ hx1 (PNat.eq (by rw [PNat.one_coe]; exact h)))
    let j : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
    rw [← show j + 1 = x from PNat.eq (by change (x : ℕ) - 1 + 1 = (x : ℕ); omega)]
    have hsum (h : ↥epiLe) : (epiToEmbPseudoInv h (j + 1) : ℕ) - 1 =
        ∑ i ∈ Finset.Icc 1 j, (epiFiber h i).card := by
      have hbi : Finset.Ico 1 (epiToEmbPseudoInv h (j + 1)) =
          (Finset.Icc 1 j).biUnion (epiFiber h) := by
        ext y; simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_Icc, mem_epiFiber,
          one_le, true_and]
        rw [← not_le, epiToEmbPseudoInv_apply_le_iff, PNat.add_one_le_iff, not_lt]
        exact ⟨fun hy ↦ ⟨h y, hy, rfl⟩, fun ⟨i, hij, hyi⟩ ↦ hyi ▸ hij⟩
      have hdisj : (Finset.Icc 1 j : Set ℕ+).PairwiseDisjoint (epiFiber h) := fun _ _ _ _ hne ↦
        Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦ hne ((mem_epiFiber _ _ _).mp hy₁ |>.symm.trans
          ((mem_epiFiber _ _ _).mp hy₂))
      rw [← card_pnat_Ico_one, hbi, Finset.card_biUnion hdisj]
    have hgt (h : ↥epiLe) : 1 < (epiToEmbPseudoInv h (j + 1) : ℕ) := by
      by_contra hle
      have hle1 := (epiToEmbPseudoInv_apply_le_iff h (j + 1) 1).mp
        (coe_le_coe_iff.mp (by rw [PNat.one_coe]; omega))
      rw [show (h 1 : ℕ+) = 1 from epiLe_apply_one h.2] at hle1
      have hle1' := coe_le_coe_iff.mpr hle1
      simp only [PNat.add_coe, PNat.one_coe] at hle1'; have := j.pos; omega
    have heq : (epiToEmbPseudoInv f (j + 1) : ℕ) - 1 = (epiToEmbPseudoInv g (j + 1) : ℕ) - 1 := by
      rw [hsum f, hsum g]; exact Finset.sum_congr rfl fun i _ ↦ hcard i
    have := hgt f; have := hgt g; exact PNat.eq (by omega)
private def descWordFromMult : ℕ → (ℕ+ → ℕ) → List ℕ+
  | 0, _ => []
  | m + 1, c => List.replicate (c (pnatOfSucc m)) (pnatOfSucc m) ++ descWordFromMult m c
private theorem mem_descWordFromMult_le :
    ∀ (m : ℕ) (c : ℕ+ → ℕ) {x : ℕ+}, x ∈ descWordFromMult m c → (x : ℕ) ≤ m
  | 0, _, _, hx => by simp [descWordFromMult] at hx
  | m + 1, c, _, hx => by
    rw [descWordFromMult, List.mem_append] at hx; rcases hx with hrep | hx'
    · rw [(List.mem_replicate.mp hrep).2, coe_pnatOfSucc]
    · exact (mem_descWordFromMult_le m c hx').trans (Nat.le_succ m)
private theorem isChain_ge_descWordFromMult :
    ∀ (m : ℕ) (c : ℕ+ → ℕ), (descWordFromMult m c).IsChain (· ≥ ·)
  | 0, _ => List.isChain_nil
  | m + 1, c => by
    rw [List.isChain_iff_pairwise, descWordFromMult, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      List.isChain_iff_pairwise.mp (isChain_ge_descWordFromMult m c), fun _ hx _ hy ↦ ?_⟩
    rw [(List.mem_replicate.mp hx).2]
    exact coe_le_coe_iff.mp ((mem_descWordFromMult_le m c hy).trans (Nat.le_succ m))
private theorem count_descWordFromMult :
    ∀ (m : ℕ) (c : ℕ+ → ℕ) (j : ℕ+),
      (descWordFromMult m c).count j = if (j : ℕ) ≤ m then c j else 0
  | 0, _, j => by simp [descWordFromMult, Nat.not_le.mpr j.pos]
  | m + 1, c, j => by
    rw [descWordFromMult, List.count_append, List.count_replicate, count_descWordFromMult m c j]
    simp only [beq_iff_eq]; by_cases hjp : pnatOfSucc m = j
    · subst hjp; simp
    · simp only [hjp, ↓reduceIte, zero_add]; split_ifs with hjm hjm1 <;> first | rfl | exfalso
      · omega
      · exact hjp (PNat.eq (show m + 1 = (j : ℕ) by omega))
/-- `facialToEpiLeTr` is surjective onto `↥epiLeTr`. -/
theorem surjective_facialToEpiLeTr : Surjective facialToEpiLeTr := fun f ↦ by
  obtain ⟨hf_epi, hf_tr⟩ := mem_epiLeTr_iff.mp f.2
  obtain ⟨hf_mono, N, k, hNk⟩ := mem_endLeTr_iff.mp hf_tr; simp only [coe_submonoid_apply] at hNk
  let fE : ↥epiLe := Submonoid.inclusion epiLeTr_le_epiLe f; let M : ℕ := (f N : ℕ)
  let c : ℕ+ → ℕ := fun j ↦ (epiFiber fE j).card - 1; let l : List ℕ+ := descWordFromMult M c
  let x : FacialMonoid := PresentedMonoid.mk facialRel (FreeMonoid.ofList l); refine ⟨x, ?_⟩
  have hepi_eq : Submonoid.inclusion epiLeTr_le_epiLe (facialToEpiLeTr x) = fE := by
    refine epiLe_eq_of_card_epiFiber_eq fun j ↦ ?_
    rw [card_epiFiber_facialToEpiLeTr_ofList l (isChain_ge_descWordFromMult M c) j,
      count_descWordFromMult M c j]
    obtain ⟨n₀, hn₀⟩ := (mem_epiLe_iff.mp hf_epi).2 j; rw [coe_submonoid_apply] at hn₀
    have hpos : 0 < (epiFiber fE j).card := Finset.card_pos.mpr ⟨n₀, by simp [fE, hn₀]⟩
    split_ifs with hjM; · dsimp only [c]; omega
    have hgt : f N < j := coe_lt_coe_iff.mp (Nat.lt_of_not_ge hjM)
    have hsub : epiFiber fE j = {n₀} := by
      ext n; simp only [mem_epiFiber, Finset.mem_singleton, submonoid_inclusion_apply, fE]
      refine ⟨fun hfn ↦ ?_, fun hnn ↦ hnn ▸ hn₀⟩
      have hge {m : ℕ+} (hm : f m = j) : N ≤ m := by
        by_contra hlt; exact absurd (hm ▸ hf_mono (le_of_lt (not_le.mp hlt))) (not_le.mpr hgt)
      have h1 := hNk n (hge hfn); have h2 := hNk n₀ (hge hn₀); rw [hfn] at h1; rw [hn₀] at h2
      have hnn_int : ((n : ℕ) : ℤ) = ((n₀ : ℕ) : ℤ) := by
        change ((j : ℕ) : ℤ) = ((n : ℕ) : ℤ) + k at h1
        change ((j : ℕ) : ℤ) = ((n₀ : ℕ) : ℤ) + k at h2; omega
      exact PNat.eq (Int.ofNat.inj hnn_int)
    rw [hsub, Finset.card_singleton]
  exact submonoid_ext fun n ↦ congrArg (fun g : ↥epiLe ↦ g n) hepi_eq
/-- `facialToEpiLeTr` is a bijection between `FacialMonoid` and `↥epiLeTr`. -/
theorem bijective_facialToEpiLeTr : Bijective facialToEpiLeTr :=
  ⟨injective_facialToEpiLeTr, surjective_facialToEpiLeTr⟩
/-- Canonical monoid isomorphism $S \cong \mathrm{Epi}_\le^{\mathrm{tr}}(\mathbf{N})$. -/
noncomputable def facialMulEquivEpiLeTr : FacialMonoid ≃* ↥epiLeTr :=
  MulEquiv.ofBijective facialToEpiLeTr bijective_facialToEpiLeTr
/-- Unapplied definitional equation for `facialMulEquivEpiLeTr`. -/
theorem facialMulEquivEpiLeTr_def : facialMulEquivEpiLeTr =
    MulEquiv.ofBijective facialToEpiLeTr bijective_facialToEpiLeTr := by rfl
/-- Evaluation of `facialMulEquivEpiLeTr` agrees with `facialToEpiLeTr`. -/
@[simp, grind =] theorem facialMulEquivEpiLeTr_apply (x : FacialMonoid) :
    facialMulEquivEpiLeTr x = facialToEpiLeTr x := by rfl
/-- `facialMulEquivEpiLeTr` maps `facialGen i` to `monoFaceMapTr i`. -/
theorem facialMulEquivEpiLeTr_facialGen (i : ℕ+) :
    facialMulEquivEpiLeTr (facialGen i) = monoFaceMapTr i := facialToEpiLeTr_facialGen i

/-! ## Pseudo-Inverse Diagram and Isomorphism $S^{\mathrm{op}} \cong \mathrm{Emb}_\le$ -/

private theorem embTrToEpiTrPseudoInv_one : embTrToEpiTrPseudoInv 1 = 1 := by
  refine submonoid_ext fun n ↦ ?_
  rw [← submonoid_inclusion_apply epiLeTr_le_epiLe, inclusion_embTrToEpiTrPseudoInv, map_one,
    ← coe_submonoid_apply, coe_embToEpiPseudoInv, map_one, pseudoInv_one]; rfl
private theorem embTrToEpiTrPseudoInv_mul (f g : ↥embLeTr) :
    embTrToEpiTrPseudoInv (f * g) = embTrToEpiTrPseudoInv g * embTrToEpiTrPseudoInv f := by
  refine submonoid_ext fun n ↦ ?_; have h := inclusion_embTrToEpiTrPseudoInv (f * g)
  rw [map_mul, embToEpiPseudoInv_mul, ← inclusion_embTrToEpiTrPseudoInv,
    ← inclusion_embTrToEpiTrPseudoInv, ← map_mul] at h
  exact congrArg (fun k : ↥epiLe ↦ k n) h
/-- `embTrToEpiTrPseudoInv` intertwines `facialOpToEmbLeTr` with `facialToEpiLeTr`. -/
@[simp, grind =] theorem embTrToEpiTrPseudoInv_facialOpToEmbLeTr (x : FacialMonoidᵐᵒᵖ) :
    embTrToEpiTrPseudoInv (facialOpToEmbLeTr x) = facialToEpiLeTr x.unop := by
  let ψ : FacialMonoid →* ↥epiLeTr :=
    { toFun := fun y ↦ embTrToEpiTrPseudoInv (facialOpToEmbLeTr (MulOpposite.op y))
      map_one' := by rw [MulOpposite.op_one, map_one, embTrToEpiTrPseudoInv_one]
      map_mul' := fun a b ↦ by rw [MulOpposite.op_mul, map_mul, embTrToEpiTrPseudoInv_mul] }
  have hψ : ψ = facialToEpiLeTr := facialMonoid_hom_ext fun i ↦ by
    change embTrToEpiTrPseudoInv (facialOpToEmbLeTr (MulOpposite.op (facialGen i))) =
      facialToEpiLeTr (facialGen i)
    rw [facialOpToEmbLeTr_op_facialGen, facialToEpiLeTr_facialGen]
    refine submonoid_ext fun n ↦ ?_
    have hincl : Submonoid.inclusion embLe_le_endLeInfty
        (Submonoid.inclusion embLeTr_le_embLe (monoCofaceMapTr i)) = monoCofaceMapInfty i :=
      Subtype.ext ((coe_monoCofaceMapTr i).trans (coe_monoCofaceMapInfty i).symm)
    rw [← submonoid_inclusion_apply epiLeTr_le_epiLe, inclusion_embTrToEpiTrPseudoInv,
      ← coe_submonoid_apply, coe_embToEpiPseudoInv, hincl, pseudoInv_monoCofaceMapInfty,
      coe_monoFaceMapInfty, ← coe_monoFaceMapTr, coe_submonoid_apply]
  exact congrArg (fun h : FacialMonoid →* ↥epiLeTr ↦ h x.unop) hψ
/-- The canonical representation `facialOpToEmbLeTr` of `FacialMonoidᵐᵒᵖ` is injective. -/
theorem injective_facialOpToEmbLeTr : Injective facialOpToEmbLeTr := fun x y hxy ↦ by
  have h1 := congrArg embTrToEpiTrPseudoInv hxy
  rw [embTrToEpiTrPseudoInv_facialOpToEmbLeTr, embTrToEpiTrPseudoInv_facialOpToEmbLeTr] at h1
  exact MulOpposite.unop_injective (injective_facialToEpiLeTr h1)
private theorem add_le_add_of_mem_embLe {f : PNatSelfMap} (hf : f ∈ embLe) {a b : ℕ+}
    (hab : a ≤ b) : (f a : ℕ) + (b : ℕ) ≤ (f b : ℕ) + (a : ℕ) := by
  have hsm := mem_embLe_iff_strictMono.mp hf
  have hnat (d : ℕ) : ∀ b : ℕ+, (b : ℕ) = (a : ℕ) + d →
      (f a : ℕ) + (b : ℕ) ≤ (f b : ℕ) + (a : ℕ) := by
    induction d with
    | zero => intro b hb; obtain rfl : b = a := PNat.eq (by omega); omega
    | succ d ih =>
      intro b hb; let b' : ℕ+ := ⟨(a : ℕ) + d, Nat.add_pos_left a.pos d⟩
      have hb' : b = b' + 1 := PNat.eq (by change (b : ℕ) = (a : ℕ) + d + 1; omega)
      have := coe_lt_coe_iff.mpr (hsm (hb' ▸ PNat.lt_add_one_iff.mpr le_rfl))
      have hih := ih b' rfl; change (f a : ℕ) + ((a : ℕ) + d) ≤ (f b' : ℕ) + (a : ℕ) at hih; omega
  exact hnat ((b : ℕ) - (a : ℕ)) b (by have := coe_le_coe_iff.mpr hab; omega)
private theorem exists_facialOp_of_offset :
    ∀ (m : ℕ) (f : ↥embLeTr) (N : ℕ+), (∀ n : ℕ+, N ≤ n → (f n : ℕ) = (n : ℕ) + m) →
      ∃ x : FacialMonoidᵐᵒᵖ, facialOpToEmbLeTr x = f
  | 0, f, N, hN => by
    refine ⟨1, ?_⟩; rw [map_one]; refine submonoid_ext fun n ↦ ?_
    have hf_emb : (f : PNatSelfMap) ∈ embLe := (mem_embLeTr_iff.mp f.2).1
    have hge : (n : ℕ) ≤ (f n : ℕ) := coe_le_coe_iff.mpr (id_le_of_mem_embLe hf_emb n)
    let M : ℕ+ := max n N
    have hM_eq : (f M : ℕ) = (M : ℕ) := (hN M (le_max_right n N)).trans (Nat.add_zero _)
    have hle : ((f : PNatSelfMap) n : ℕ) + (M : ℕ) ≤ ((f : PNatSelfMap) M : ℕ) + (n : ℕ) :=
      add_le_add_of_mem_embLe hf_emb (le_max_left n N)
    rw [coe_submonoid_apply, coe_submonoid_apply, hM_eq] at hle
    rw [submonoid_one_apply]; exact PNat.eq (by omega)
  | m + 1, f, N, hN => by
    have hf_emb : (f : PNatSelfMap) ∈ embLe := (mem_embLeTr_iff.mp f.2).1
    have hf_mono : Monotone f := (mem_embLe_iff.mp hf_emb).1
    have hex : ∃ n : ℕ+, f n ≠ n := ⟨N, fun h ↦ by have := hN N le_rfl; rw [h] at this; omega⟩
    let a : ℕ+ := PNat.find hex
    have ha_gt : a < f a :=
      lt_of_le_of_ne (id_le_of_mem_embLe hf_emb a) (Ne.symm (PNat.find_spec hex))
    let f'Raw : PNatSelfMap := monoFaceMap a * (f : PNatSelfMap)
    have hfactor : monoCofaceMap a * f'Raw = (f : PNatSelfMap) := by
      ext n; change monoCofaceMap a (monoFaceMap a (f n)) = f n
      rcases lt_or_ge n a with hna | han
      · rw [not_not.mp (PNat.find_min hex hna), monoFaceMap_apply_of_le (le_of_lt hna),
          monoCofaceMap_apply_of_lt hna]
      · have hfn_gt : a < f n := ha_gt.trans_le (hf_mono han)
        have hs_val : (monoFaceMap a (f n) : ℕ) = (f n : ℕ) - 1 := by
          rw [coe_monoFaceMap_apply,
            ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hfn_gt)]
        have := coe_lt_coe_iff.mpr hfn_gt
        rw [monoCofaceMap_apply_of_le (coe_le_coe_iff.mp (by rw [hs_val]; omega))]
        exact PNat.eq (by rw [PNat.add_coe, PNat.one_coe, hs_val]; omega)
    have hf'_inj : Injective f'Raw := fun x y hxy ↦ (mem_embLe_iff.mp hf_emb).2 (by
      have := congrArg (monoCofaceMap a) hxy
      rwa [← PNatSelfMap.mul_apply, ← PNatSelfMap.mul_apply, hfactor] at this)
    have hs_mono : Monotone (monoFaceMap a) :=
      mem_endLe_iff.mp (endLeTr_le_endLe (mem_epiLeTr_iff.mp (monoFaceMap_mem_epiLeTr a)).2)
    have hf'_mono : Monotone f'Raw := hs_mono.comp hf_mono; let N' : ℕ+ := max N a
    have hf'_off (n : ℕ+) (hn : N' ≤ n) : (f'Raw n : ℕ) = (n : ℕ) + m := by
      have hfn_gt : a < f n := ha_gt.trans_le (hf_mono ((le_max_right N a).trans hn))
      change (monoFaceMap a (f n) : ℕ) = (n : ℕ) + m
      rw [coe_monoFaceMap_apply, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hfn_gt),
        hN n ((le_max_left N a).trans hn)]; omega
    have hf'_tr : f'Raw ∈ embLeTr := mem_embLeTr_iff.mpr ⟨mem_embLe_iff.mpr ⟨hf'_mono, hf'_inj⟩,
      mem_endLeTr_iff.mpr ⟨hf'_mono, N', (m : ℤ), fun n hn ↦ by exact_mod_cast hf'_off n hn⟩⟩
    obtain ⟨y, hy⟩ := exists_facialOp_of_offset m ⟨f'Raw, hf'_tr⟩ N' hf'_off
    refine ⟨MulOpposite.op (facialGen a) * y, ?_⟩
    rw [map_mul, facialOpToEmbLeTr_op_facialGen, hy]
    exact Subtype.ext (by rw [Submonoid.coe_mul, coe_monoCofaceMapTr]; exact hfactor)
/-- `facialOpToEmbLeTr` is surjective onto `↥embLeTr`. -/
theorem surjective_facialOpToEmbLeTr : Surjective facialOpToEmbLeTr := fun f ↦ by
  obtain ⟨hf_emb, hf_tr⟩ := mem_embLeTr_iff.mp f.2
  obtain ⟨_, N, k, hNk⟩ := mem_endLeTr_iff.mp hf_tr; simp only [coe_submonoid_apply] at hNk
  have hk_nonneg : 0 ≤ k := by
    have hle : ((N : ℕ) : ℤ) ≤ ((f N : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (coe_le_coe_iff.mpr (id_le_of_mem_embLe hf_emb N))
    have hN' : ((f N : ℕ) : ℤ) = ((N : ℕ) : ℤ) + k := hNk N le_rfl; omega
  refine exists_facialOp_of_offset k.toNat f N fun n hn ↦ ?_
  have h : ((f n : ℕ) : ℤ) = ((n : ℕ) : ℤ) + k := hNk n hn; omega
/-- `facialOpToEmbLeTr` is a bijection between `FacialMonoidᵐᵒᵖ` and `↥embLeTr`. -/
theorem bijective_facialOpToEmbLeTr : Bijective facialOpToEmbLeTr :=
  ⟨injective_facialOpToEmbLeTr, surjective_facialOpToEmbLeTr⟩
/-- Canonical monoid isomorphism $S^{\mathrm{op}} \cong \mathrm{Emb}_\le^{\mathrm{tr}}$. -/
noncomputable def facialOpMulEquivEmbLeTr : FacialMonoidᵐᵒᵖ ≃* ↥embLeTr :=
  MulEquiv.ofBijective facialOpToEmbLeTr bijective_facialOpToEmbLeTr
/-- Unapplied definitional equation for `facialOpMulEquivEmbLeTr`. -/
theorem facialOpMulEquivEmbLeTr_def : facialOpMulEquivEmbLeTr =
    MulEquiv.ofBijective facialOpToEmbLeTr bijective_facialOpToEmbLeTr := by rfl
/-- Evaluation of `facialOpMulEquivEmbLeTr` agrees with `facialOpToEmbLeTr`. -/
@[simp, grind =] theorem facialOpMulEquivEmbLeTr_apply (x : FacialMonoidᵐᵒᵖ) :
    facialOpMulEquivEmbLeTr x = facialOpToEmbLeTr x := by rfl
/-- `facialOpMulEquivEmbLeTr` maps `MulOpposite.op (facialGen i)` to `monoCofaceMapTr i`. -/
theorem facialOpMulEquivEmbLeTr_op_facialGen (i : ℕ+) :
    facialOpMulEquivEmbLeTr (MulOpposite.op (facialGen i)) = monoCofaceMapTr i :=
  facialOpToEmbLeTr_op_facialGen i
/-- Both representations $S \cong \mathrm{Epi}_\le^{\mathrm{tr}}$ and
$S^{\mathrm{op}} \cong \mathrm{Emb}_\le^{\mathrm{tr}}$ commute with inclusions and `pseudoInv`. -/
theorem bigPicture_diagram_commutes :
    Bijective facialToEpiLeTr ∧ Bijective facialOpToEmbLeTr ∧
    embTrToEpiTrPseudoInv ∘ facialOpToEmbLeTr = facialToEpiLeTr ∘ MulOpposite.unop ∧
    Submonoid.inclusion epiLeTr_le_epiLe ∘ embTrToEpiTrPseudoInv =
      embToEpiPseudoInv ∘ Submonoid.inclusion embLeTr_le_embLe :=
  ⟨bijective_facialToEpiLeTr, bijective_facialOpToEmbLeTr,
   funext embTrToEpiTrPseudoInv_facialOpToEmbLeTr, funext inclusion_embTrToEpiTrPseudoInv⟩

/-! ## Amenability of Countable Submonoids and $\mathrm{End}_\le^{\mathrm{fin}}$ -/

private lemma isLeftAmenable_facialMonoid_aux : Semigroup.IsLeftAmenable FacialMonoid := by
  obtain ⟨μ, hμ⟩ := exists_holeFill_invariant_mean
  let m : lp.DiscreteMean FacialMonoid := μ.map facialFlatNormalEquiv.symm
  rw [Semigroup.isLeftAmenable_iff]; refine ⟨m, Semigroup.isLeftInvariantMean_iff.mpr ?_⟩
  have hgen (i : ℕ+) : m.map (facialGen i * ·) = m := by
    have hcomp : (facialGen i * ·) ∘ facialFlatNormalEquiv.symm =
        facialFlatNormalEquiv.symm ∘ holeFill i := by
      ext F; apply facialFlatNormalEquiv.injective
      rw [Function.comp_apply, Function.comp_apply, facialFlatNormalEquiv.apply_symm_apply,
        facialFlatNormalEquiv_facialGen_mul, facialFlatNormalEquiv.apply_symm_apply,
        holeFill_apply,
        nthHole_eq_iff.mpr ⟨facialLeftHole_notMem i F, card_Ico_sdiff_facialLeftHole i F⟩]
    dsimp only [m]; rw [lp.DiscreteMean.map_comp, hcomp, ← lp.DiscreteMean.map_comp, hμ i]
  intro x; refine Submonoid.closure_induction (fun _ hy ↦ ?_)
    (by simp [one_mul, lp.DiscreteMean.map_id']) (fun a b _ _ ha hb ↦ ?_)
    (closure_range_facialGen ▸ trivial : x ∈ Submonoid.closure (Set.range facialGen))
  · obtain ⟨i, rfl⟩ := hy; exact hgen i
  · rw [show ((a * b) * ·) = (a * ·) ∘ (b * ·) from funext fun z ↦ mul_assoc a b z,
      ← lp.DiscreteMean.map_comp, hb, ha]

/-- The countable submonoid $\mathrm{Epi}_\le^{\mathrm{tr}}(\mathbf{N})$ is left-amenable. -/
theorem isLeftAmenable_epiLeTr : Semigroup.IsLeftAmenable ↥epiLeTr :=
  (Semigroup.IsLeftAmenable.congr facialMulEquivEpiLeTr).mp isLeftAmenable_facialMonoid_aux
/-- $\mathrm{End}_\le^{\mathrm{tr}}(\mathbf{N})$ is left-amenable via `monoCofaceMap 1`. -/
theorem isLeftAmenable_endLeTr : Semigroup.IsLeftAmenable ↥endLeTr := by
  let t₁ : ↥endLeTr := ⟨monoCofaceMap 1, (mem_embLeTr_iff.mp (monoCofaceMap_mem_embLeTr 1)).2⟩
  refine Monoid.isLeftAmenable_of_rightAbsorbing_pow ⟨t₁, fun f ↦ ?_⟩
  obtain ⟨_, N, k, hNk⟩ := mem_endLeTr_iff.mp f.2
  refine ⟨(N : ℕ), Int.toNat ((N : ℤ) + k), Subtype.ext ?_⟩
  rw [Submonoid.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
  exact (mul_monoCofaceMap_one_pow hNk (m := (N : ℕ)) (by omega)).2
/-- $\mathrm{Emb}_\le^{\mathrm{tr}}(\mathbf{N})$ is left-amenable via `monoCofaceMapTr 1`. -/
theorem isLeftAmenable_embLeTr : Semigroup.IsLeftAmenable ↥embLeTr := by
  refine Monoid.isLeftAmenable_of_rightAbsorbing_pow ⟨monoCofaceMapTr 1, fun f ↦ ?_⟩
  obtain ⟨_, N, k, hNk⟩ := mem_endLeTr_iff.mp (mem_embLeTr_iff.mp f.2).2
  refine ⟨(N : ℕ), Int.toNat ((N : ℤ) + k), Subtype.ext ?_⟩
  rw [Submonoid.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, coe_monoCofaceMapTr]
  exact (mul_monoCofaceMap_one_pow hNk (m := (N : ℕ)) (by omega)).2
/-- $\mathrm{End}_\le^{\mathrm{fin}}(\mathbf{N})$ is not left-amenable (constant left-zeros). -/
theorem not_isLeftAmenable_endLeFin : ¬ Semigroup.IsLeftAmenable ↥endLeFin := by
  let c (k : ℕ+) : ↥endLeFin := ⟨⟨fun _ ↦ k⟩, mem_endLeFin_iff.mpr
    ⟨monotone_const, (Set.finite_singleton k).subset (by rintro _ ⟨_, rfl⟩; rfl)⟩⟩
  refine Semigroup.not_isLeftAmenable_of_leftZero_pair (e₁ := c 1) (e₂ := c 2)
    (fun h ↦ absurd (congrArg (fun f : ↥endLeFin ↦ ((f : PNatSelfMap) 1 : ℕ)) h) (by decide))
    (fun _ ↦ Subtype.ext (PNatSelfMap.ext fun _ ↦ rfl))
    (fun _ ↦ Subtype.ext (PNatSelfMap.ext fun _ ↦ rfl))
/-- Amenability classification for $\mathrm{Epi}_\le^{\mathrm{tr}}$,
$\mathrm{Emb}_\le^{\mathrm{tr}}$, $\mathrm{End}_\le^{\mathrm{tr}}$, and
$\mathrm{End}_\le^{\mathrm{fin}}$. -/
theorem countableSubmonoids_amenability :
    Semigroup.IsLeftAmenable ↥epiLeTr ∧ Semigroup.IsLeftAmenable ↥embLeTr ∧
    Semigroup.IsLeftAmenable ↥endLeTr ∧ ¬ Semigroup.IsLeftAmenable ↥endLeFin :=
  ⟨isLeftAmenable_epiLeTr, isLeftAmenable_embLeTr, isLeftAmenable_endLeTr,
   not_isLeftAmenable_endLeFin⟩

/-! ## Topological Amenability vs. Abstract Non-Amenability of the Four Polish Monoids -/

/-- The Polish monoid $\mathrm{Epi}_\le(\mathbf{N})$ is topologically amenable. -/
theorem isTopologicallyAmenable_epiLe : Monoid.IsTopologicallyAmenable ↥epiLe :=
  Monoid.IsTopologicallyAmenable.of_isLeftAmenable_denseRange isLeftAmenable_epiLeTr
    denseRange_inclusion_epiLeTr_epiLe
/-- The Polish monoid $\mathrm{Emb}_\le(\mathbf{N})$ is topologically amenable. -/
theorem isTopologicallyAmenable_embLe : Monoid.IsTopologicallyAmenable ↥embLe :=
  Monoid.IsTopologicallyAmenable.of_isLeftAmenable_denseRange isLeftAmenable_embLeTr
    denseRange_inclusion_embLeTr_embLe
/-- The Polish monoid $\mathrm{End}_\le(\mathbf{N})$ is topologically amenable. -/
theorem isTopologicallyAmenable_endLe : Monoid.IsTopologicallyAmenable ↥endLe :=
  Monoid.IsTopologicallyAmenable.of_isLeftAmenable_denseRange isLeftAmenable_endLeTr
    denseRange_inclusion_endLeTr_endLe
/-- The Polish monoid $\mathrm{End}_\le^\infty(\mathbf{N})$ is topologically amenable. -/
theorem isTopologicallyAmenable_endLeInfty : Monoid.IsTopologicallyAmenable ↥endLeInfty :=
  Monoid.IsTopologicallyAmenable.of_isLeftAmenable_denseRange isLeftAmenable_endLeTr
    denseRange_inclusion_endLeTr_endLeInfty
/-- Evaluation action of a submonoid of `PNatSelfMap` on `ℕ+`. -/
local instance instMulActionSubmonoidPNat (S : Submonoid PNatSelfMap) : MulAction ↥S ℕ+ where
  smul f n := f n; one_smul _ := rfl; mul_smul _ _ _ := rfl
private def doubleMap : PNatSelfMap := ⟨fun n ↦ ⟨2 * (n : ℕ), Nat.mul_pos (by decide) n.pos⟩⟩
private def doubleAddOneMap : PNatSelfMap := ⟨fun n ↦ ⟨2 * (n : ℕ) + 1, Nat.succ_pos _⟩⟩
private theorem doubleMap_mem_embLe : doubleMap ∈ embLe :=
  mem_embLe_iff_strictMono.mpr fun a b hab ↦
    coe_lt_coe_iff.mp (by change 2 * (a : ℕ) < 2 * (b : ℕ); have := coe_lt_coe_iff.mpr hab; omega)
private theorem doubleAddOneMap_mem_embLe : doubleAddOneMap ∈ embLe :=
  mem_embLe_iff_strictMono.mpr fun a b hab ↦ coe_lt_coe_iff.mp (by
    change 2 * (a : ℕ) + 1 < 2 * (b : ℕ) + 1; have := coe_lt_coe_iff.mpr hab; omega)
private theorem not_isLeftAmenable_of_embLe_le {S : Submonoid PNatSelfMap} (hS : embLe ≤ S) :
    ¬ Semigroup.IsLeftAmenable ↥S := by
  refine Monoid.not_isLeftAmenable_of_disjoint_smul_range (X := ℕ+)
    ⟨⟨doubleMap, hS doubleMap_mem_embLe⟩, ⟨doubleAddOneMap, hS doubleAddOneMap_mem_embLe⟩, ?_⟩
  refine Set.disjoint_left.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
  have hval : 2 * (b : ℕ) + 1 = 2 * (a : ℕ) := congrArg PNat.val (hb.trans ha.symm); omega
/-- $\mathrm{Emb}_\le(\mathbf{N})$ is not left-amenable as an abstract monoid. -/
theorem not_isLeftAmenable_embLe : ¬ Semigroup.IsLeftAmenable ↥embLe :=
  not_isLeftAmenable_of_embLe_le le_rfl
/-- $\mathrm{End}_\le^\infty(\mathbf{N})$ is not left-amenable as an abstract monoid. -/
theorem not_isLeftAmenable_endLeInfty : ¬ Semigroup.IsLeftAmenable ↥endLeInfty :=
  not_isLeftAmenable_of_embLe_le embLe_le_endLeInfty
/-- $\mathrm{End}_\le(\mathbf{N})$ is not left-amenable as an abstract monoid. -/
theorem not_isLeftAmenable_endLe : ¬ Semigroup.IsLeftAmenable ↥endLe :=
  not_isLeftAmenable_of_embLe_le (embLe_le_endLeInfty.trans endLeInfty_le_endLe)

private noncomputable def pnatCompRightCLM (g : ℕ+ → ℕ+) : ℓ^∞(ℕ+, ℝ) →L[ℝ] ℓ^∞(ℕ+, ℝ) :=
  { toFun := lp.compRightInfty g, map_add' := lp.compRightInfty_add g,
    map_smul' := lp.compRightInfty_smul g,
    cont := (LipschitzWith.of_dist_le_mul (K := 1) fun f₁ f₂ ↦ by
      simpa only [dist_eq_norm, ← lp.compRightInfty_sub, NNReal.coe_one, one_mul] using
        lp.norm_compRightInfty_le g (f₁ - f₂)).continuous }
private noncomputable def pnatWeakDualPush (g : ℕ+ → ℕ+) :
    WeakDual ℝ ℓ^∞(ℕ+, ℝ) →ᵃ[ℝ] WeakDual ℝ ℓ^∞(ℕ+, ℝ) :=
  ({ toFun := fun φ ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp (pnatCompRightCLM g))
     map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ by simp [pnatCompRightCLM]
     map_smul' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ by simp [pnatCompRightCLM] } :
    WeakDual ℝ ℓ^∞(ℕ+, ℝ) →ₗ[ℝ] WeakDual ℝ ℓ^∞(ℕ+, ℝ)).toAffineMap
private theorem pnatWeakDualPush_apply (g : ℕ+ → ℕ+) (φ : WeakDual ℝ ℓ^∞(ℕ+, ℝ))
    (f : ℓ^∞(ℕ+, ℝ)) : pnatWeakDualPush g φ f = φ (lp.compRightInfty g f) := by
  simp [pnatWeakDualPush, pnatCompRightCLM]
private theorem continuous_pnatWeakDualPush (g : ℕ+ → ℕ+) : Continuous (pnatWeakDualPush g) :=
  WeakBilin.continuous_of_continuous_eval (B := topDualPairing ℝ ℓ^∞(ℕ+, ℝ)) fun f ↦
    (funext fun φ ↦ pnatWeakDualPush_apply g φ f) ▸
      WeakDual.eval_continuous (lp.compRightInfty g f)
private theorem exists_epiLe_invariant_diffuse_mean (hEpi : Semigroup.IsLeftAmenable ↥epiLe) :
    ∃ μ : lp.DiscreteMean ℕ+, μ.IsDiffuse ∧ ∀ f : ↥epiLe, μ.map f = μ := by
  let K : Set (WeakDual ℝ ℓ^∞(ℕ+, ℝ)) :=
    lp.DiscreteMean.toWeakDual '' {m : lp.DiscreteMean ℕ+ | m.IsDiffuse}
  obtain ⟨ν, _, _, hν_diff⟩ := lp.DiscreteMean.exists_shiftInvariant_pnat
  have hKne : K.Nonempty := ⟨ν.toWeakDual, ν, hν_diff, rfl⟩
  have hKcomp : IsCompact K :=
    lp.DiscreteMean.isCompact_setOf_isDiffuse.image lp.DiscreteMean.continuous_toWeakDual
  have hKconv : Convex ℝ K := by
    rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩ a b ha hb hab
    refine ⟨m₁.combo m₂ ha hb hab, ?_, DFunLike.ext _ _ fun f ↦ ?_⟩
    · change m₁.IsDiffuse at hm₁; change m₂.IsDiffuse at hm₂
      change (m₁.combo m₂ ha hb hab).IsDiffuse; rw [lp.DiscreteMean.isDiffuse_iff] at hm₁ hm₂ ⊢
      intro E; rw [lp.DiscreteMean.setMeasure_def, lp.DiscreteMean.combo_apply,
        ← lp.DiscreteMean.setMeasure_def, ← lp.DiscreteMean.setMeasure_def, hm₁ E, hm₂ E]; ring
    · change (m₁.combo m₂ ha hb hab).toWeakDual f = a * m₁.toWeakDual f + b * m₂.toWeakDual f
      simp [lp.DiscreteMean.toWeakDual_apply]
  let A : ↥epiLe → WeakDual ℝ ℓ^∞(ℕ+, ℝ) →ᵃ[ℝ] WeakDual ℝ ℓ^∞(ℕ+, ℝ) := fun f ↦ pnatWeakDualPush f
  have hA : Semigroup.IsAmbientAffineAction K A := Semigroup.isAmbientAffineAction_iff.mpr
    ⟨fun _ _ _ ↦ DFunLike.ext _ _ fun _ ↦ by
      simp only [A, pnatWeakDualPush_apply]; congr 1
      exact Subtype.ext (funext fun n ↦ by simp [lp.compRightInfty_apply]),
     fun f ↦ continuous_pnatWeakDualPush f, fun f ↦ by
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨m.map f, hm.map_of_finite_preimage (finite_preimage_singleton_of_mem_epiLe f.2),
        DFunLike.ext _ _ fun h ↦ by
          simp [A, pnatWeakDualPush_apply, lp.DiscreteMean.toWeakDual_apply]⟩⟩
  obtain ⟨_, ⟨μ, hμ_diff, rfl⟩, hfix⟩ :=
    hEpi.exists_fixedPoint_ambientAffineAction hKne hKcomp hKconv hA
  refine ⟨μ, hμ_diff, fun f ↦ lp.DiscreteMean.toWeakDual_injective (DFunLike.ext _ _ fun h ↦ ?_)⟩
  simpa [A, pnatWeakDualPush_apply, lp.DiscreteMean.toWeakDual_apply] using
    DFunLike.congr_fun (hfix f) h
private def modClassPNat (p : ℕ+) (r : ℕ) : Set ℕ+ := {n : ℕ+ | (n : ℕ) % (p : ℕ) = r}
private theorem setMeasure_eq_of_diff_one {μ : lp.DiscreteMean ℕ+} (hμ : μ.IsDiffuse)
    {A B : Set ℕ+} (h : A \ {1} = B \ {1}) : μ.setMeasure A = μ.setMeasure B := by
  have hsplit (S : Set ℕ+) : μ.setMeasure S = μ.setMeasure (S \ {1}) := by
    have hunion : S = (S \ {1}) ∪ (S ∩ {1}) := (Set.sdiff_union_inter S {1}).symm
    have hfin : (S ∩ ({1} : Set ℕ+)).Finite :=
      (Set.finite_singleton 1).subset Set.inter_subset_right
    conv_lhs => rw [hunion]
    rw [μ.setMeasure_union_disjoint Set.disjoint_sdiff_inter, hμ.setMeasure_of_finite hfin,
      add_zero]
  rw [hsplit A, hsplit B, h]
private theorem setMeasure_modClassPNat {μ : lp.DiscreteMean ℕ+} (hμ : μ.IsDiffuse)
    (hfix : ∀ f : ↥epiLe, μ.map f = μ) (p : ℕ+) {r : ℕ} (hr : r < (p : ℕ)) :
    μ.setMeasure (modClassPNat p r) = 1 / (p : ℝ) := by
  let s₁ : ↥epiLe := ⟨monoFaceMap 1, epiLeTr_le_epiLe (monoFaceMap_mem_epiLeTr 1)⟩
  have hstep {q : ℕ} (hq : q + 1 < (p : ℕ)) :
      μ.setMeasure (modClassPNat p q) = μ.setMeasure (modClassPNat p (q + 1)) := by
    rw [show μ.setMeasure (modClassPNat p q) = μ.setMeasure (⇑s₁ ⁻¹' modClassPNat p q) by
      rw [← lp.DiscreteMean.setMeasure_map, hfix s₁]]
    refine setMeasure_eq_of_diff_one hμ ?_; ext n
    simp only [Set.mem_sdiff, mem_preimage, modClassPNat, Set.mem_ofPred, mem_singleton_iff]
    have hs_of_ne (hn1 : n ≠ 1) : (s₁ n : ℕ) = (n : ℕ) - 1 := by
      change (monoFaceMap 1 n : ℕ) = (n : ℕ) - 1
      rw [coe_monoFaceMap_apply,
        ite_eq_right_iff.mpr fun hle ↦ absurd (le_antisymm hle one_le) hn1]
    refine ⟨fun ⟨hn_mod, hn1⟩ ↦ ⟨?_, hn1⟩, fun ⟨hn_mod, hn1⟩ ↦ ⟨?_, hn1⟩⟩
    · rw [hs_of_ne hn1] at hn_mod
      have hn_ge2 : 2 ≤ (n : ℕ) :=
        Nat.lt_of_le_of_ne n.pos fun h ↦ hn1 (PNat.eq (by rw [PNat.one_coe]; exact h.symm))
      have hdiv := (Nat.div_add_mod ((n : ℕ) - 1) (p : ℕ)).symm; rw [hn_mod] at hdiv
      rw [show (n : ℕ) = (q + 1) + (p : ℕ) * (((n : ℕ) - 1) / (p : ℕ)) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
    · rw [hs_of_ne hn1]
      have hdiv := (Nat.div_add_mod (n : ℕ) (p : ℕ)).symm; rw [hn_mod] at hdiv
      rw [show (n : ℕ) - 1 = q + (p : ℕ) * ((n : ℕ) / (p : ℕ)) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hq)]
  have hall (q : ℕ) : q < (p : ℕ) →
      μ.setMeasure (modClassPNat p q) = μ.setMeasure (modClassPNat p 0) := by
    induction q with
    | zero => intro _; rfl
    | succ q ih => intro hq; rw [← hstep hq, ih (Nat.lt_of_succ_lt hq)]
  have huniv : (⋃ q ∈ Finset.range (p : ℕ), modClassPNat p q) = Set.univ := by
    ext n; simp only [mem_iUnion, Finset.mem_range, modClassPNat, Set.mem_ofPred, mem_univ,
      iff_true]; exact ⟨(n : ℕ) % (p : ℕ), Nat.mod_lt _ p.pos, rfl⟩
  have hdisj : (Finset.range (p : ℕ) : Set ℕ).PairwiseDisjoint (modClassPNat p) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hsum := μ.setMeasure_biUnion_finset_disjoint (Finset.range (p : ℕ)) (modClassPNat p) hdisj
  rw [huniv, μ.setMeasure_univ, Finset.sum_congr rfl fun q hq ↦ hall q (Finset.mem_range.mp hq),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [hall r hr]; exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr p.ne_zero) (by linarith)
/-- $\mathrm{Epi}_\le(\mathbf{N})$ is not left-amenable as an abstract monoid. -/
theorem not_isLeftAmenable_epiLe : ¬ Semigroup.IsLeftAmenable ↥epiLe := by
  intro hEpi; obtain ⟨μ, hμ_diff, hfix⟩ := exists_epiLe_invariant_diffuse_mean hEpi
  have h2 := setMeasure_modClassPNat hμ_diff hfix 2 (r := 0) (by decide)
  have h3 := setMeasure_modClassPNat hμ_diff hfix 3 (r := 0) (by decide)
  have hw_pre : ⇑waltzMap ⁻¹' modClassPNat 2 0 = modClassPNat 3 0 := by
    ext n; simp only [mem_preimage, modClassPNat, Set.mem_ofPred, PNat.val_ofNat,
      ← Nat.dvd_iff_mod_eq_zero, ← even_iff_two_dvd]; exact even_waltzMap_iff n
  have hw_inv : μ.setMeasure (modClassPNat 2 0) = μ.setMeasure (modClassPNat 3 0) := by
    rw [← hw_pre, ← lp.DiscreteMean.setMeasure_map, hfix waltzMap]
  rw [h2, h3] at hw_inv; norm_num at hw_inv
/-- All four Polish monoids $\mathrm{End}_\le$, $\mathrm{Emb}_\le$, $\mathrm{Epi}_\le$, and
$\mathrm{End}_\le^\infty$ are topologically amenable, whereas none is abstractly left-amenable. -/
theorem polishMonoids_topologicallyAmenable_and_not_leftAmenable :
    (Monoid.IsTopologicallyAmenable ↥endLe ∧ Monoid.IsTopologicallyAmenable ↥embLe ∧
     Monoid.IsTopologicallyAmenable ↥epiLe ∧ Monoid.IsTopologicallyAmenable ↥endLeInfty) ∧
    (¬ Semigroup.IsLeftAmenable ↥endLe ∧ ¬ Semigroup.IsLeftAmenable ↥embLe ∧
     ¬ Semigroup.IsLeftAmenable ↥epiLe ∧ ¬ Semigroup.IsLeftAmenable ↥endLeInfty) :=
  ⟨⟨isTopologicallyAmenable_endLe, isTopologicallyAmenable_embLe,
    isTopologicallyAmenable_epiLe, isTopologicallyAmenable_endLeInfty⟩,
   ⟨not_isLeftAmenable_endLe, not_isLeftAmenable_embLe,
    not_isLeftAmenable_epiLe, not_isLeftAmenable_endLeInfty⟩⟩

/-! ## Epilogue: Factorization $\mathrm{End}_\le^{\mathrm{tr}} = S \, S^{\mathrm{op}}$ -/

private def factorEmbSeq (f : PNatSelfMap) : ℕ → ℕ
  | 0 => 0 | 1 => (f 1 : ℕ)
  | n + 2 =>
    factorEmbSeq f (n + 1) + max 1 ((f (pnatOfSucc (n + 1)) : ℕ) - (f (pnatOfSucc n) : ℕ))
private theorem factorEmbSeq_lt_succ (f : PNatSelfMap) :
    ∀ n : ℕ, factorEmbSeq f n < factorEmbSeq f (n + 1)
  | 0 => (f 1).pos
  | n + 1 => by change factorEmbSeq f (n + 1) < factorEmbSeq f (n + 1) + max 1 _; omega
private theorem strictMono_factorEmbSeq (f : PNatSelfMap) : StrictMono (factorEmbSeq f) :=
  strictMono_nat_of_lt_succ (factorEmbSeq_lt_succ f)
private theorem le_factorEmbSeq (f : PNatSelfMap) (n : ℕ) : n ≤ factorEmbSeq f n :=
  (strictMono_factorEmbSeq f).id_le n
private theorem factorEmbSeq_pnat_add_one (f : PNatSelfMap) (n : ℕ+) :
    factorEmbSeq f ((n : ℕ) + 1) =
      factorEmbSeq f (n : ℕ) + max 1 ((f (n + 1) : ℕ) - (f n : ℕ)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero n.ne_zero
  rw [show n + 1 = pnatOfSucc (m + 1) from PNat.eq (by simp [PNat.add_coe, hm]),
    show n = pnatOfSucc m from PNat.eq hm]; rfl
private noncomputable def factorEpiSeq (f : PNatSelfMap) : ℕ → ℕ
  | 0 => 0
  | y + 1 => @ite _ (∃ n : ℕ+, y = factorEmbSeq f (n : ℕ) ∧ f (n + 1) = f n)
      (Classical.propDecidable _) (factorEpiSeq f y) (factorEpiSeq f y + 1)
private theorem factorEpiSeq_one (f : PNatSelfMap) : factorEpiSeq f 1 = 1 := by
  have hno : ¬ (∃ n : ℕ+, 0 = factorEmbSeq f (n : ℕ) ∧ f (n + 1) = f n) := by
    rintro ⟨n, h0, _⟩; have := n.pos.trans_le (le_factorEmbSeq f (n : ℕ)); omega
  dsimp only [factorEpiSeq]; split_ifs with h <;> [exact absurd h hno; rfl]
private theorem factorEpiSeq_step_bounds (f : PNatSelfMap) (y : ℕ) :
    factorEpiSeq f y ≤ factorEpiSeq f (y + 1) ∧ factorEpiSeq f (y + 1) ≤ factorEpiSeq f y + 1 :=
  by dsimp only [factorEpiSeq]; split_ifs <;> omega
private theorem monotone_factorEpiSeq (f : PNatSelfMap) : Monotone (factorEpiSeq f) :=
  monotone_nat_of_le_succ fun y ↦ (factorEpiSeq_step_bounds f y).1
private theorem pos_factorEpiSeq (f : PNatSelfMap) {y : ℕ} (hy : 1 ≤ y) : 0 < factorEpiSeq f y :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (factorEpiSeq_one f ▸ monotone_factorEpiSeq f hy)
private theorem factorEpiSeq_add_of_not_flat (f : PNatSelfMap) (y₀ : ℕ) :
    ∀ d : ℕ, (∀ y : ℕ, y₀ ≤ y → y < y₀ + d →
        ¬ (∃ n : ℕ+, y = factorEmbSeq f (n : ℕ) ∧ f (n + 1) = f n)) →
      factorEpiSeq f (y₀ + d) = factorEpiSeq f y₀ + d
  | 0, _ => by simp
  | d + 1, hno => by
    have hnot := hno (y₀ + d) (Nat.le_add_right y₀ d) (by omega)
    have hstep : factorEpiSeq f ((y₀ + d) + 1) = factorEpiSeq f (y₀ + d) + 1 := by
      dsimp only [factorEpiSeq]; split_ifs with h <;> [exact absurd h hnot; rfl]
    rw [← Nat.add_assoc, hstep,
      factorEpiSeq_add_of_not_flat f y₀ d fun y hy1 hy2 ↦ hno y hy1 (by omega), Nat.add_assoc]
private theorem factorEpiSeq_comp_factorEmbSeq {f : PNatSelfMap} (hf : Monotone f) :
    ∀ k : ℕ, factorEpiSeq f (factorEmbSeq f (k + 1)) = (f (pnatOfSucc k) : ℕ)
  | 0 => by
    have h := factorEpiSeq_add_of_not_flat f 0 (factorEmbSeq f 1) fun y _ hy ⟨n, hyn, _⟩ ↦ by
      have hle := (strictMono_factorEmbSeq f).monotone (show (1 : ℕ) ≤ (n : ℕ) from n.pos); omega
    rw [Nat.zero_add] at h; rw [show pnatOfSucc 0 = 1 from rfl]
    simpa [factorEpiSeq, factorEmbSeq] using h
  | m + 1 => by
    let p := pnatOfSucc m
    have ih : factorEpiSeq f (factorEmbSeq f (p : ℕ)) = (f p : ℕ) :=
      factorEpiSeq_comp_factorEmbSeq hf m
    rw [show pnatOfSucc (m + 1) = p + 1 from PNat.eq (by simp [p, PNat.add_coe])]
    change factorEpiSeq f (factorEmbSeq f ((p : ℕ) + 1)) = (f (p + 1) : ℕ)
    rw [factorEmbSeq_pnat_add_one]; by_cases hflat : f (p + 1) = f p
    · rw [show max 1 ((f (p + 1) : ℕ) - (f p : ℕ)) = 1 by rw [hflat, Nat.sub_self]; rfl]
      have hstep : factorEpiSeq f (factorEmbSeq f (p : ℕ) + 1) =
          factorEpiSeq f (factorEmbSeq f (p : ℕ)) := by
        dsimp only [factorEpiSeq]; split_ifs with h <;> [rfl; exact absurd ⟨p, rfl, hflat⟩ h]
      rw [hstep, ih, hflat]
    · have hlt_coe : (f p : ℕ) < (f (p + 1) : ℕ) := coe_lt_coe_iff.mpr
        (lt_of_le_of_ne (hf (PNat.lt_add_one_iff.mpr le_rfl).le) (Ne.symm hflat))
      let d : ℕ := (f (p + 1) : ℕ) - (f p : ℕ)
      have hmax : max 1 ((f (p + 1) : ℕ) - (f p : ℕ)) = d := Nat.max_eq_right (by omega)
      rw [hmax, factorEpiSeq_add_of_not_flat f (factorEmbSeq f (p : ℕ)) d
        fun y hy1 hy2 ⟨n, hyn, hnflat⟩ ↦ by
          rcases lt_trichotomy n p with hnp | rfl | hpn
          · have := strictMono_factorEmbSeq f (coe_lt_coe_iff.mpr hnp); omega
          · exact hflat hnflat
          · have hle := (strictMono_factorEmbSeq f).monotone (coe_lt_coe_iff.mpr hpn : _ + 1 ≤ _)
            rw [factorEmbSeq_pnat_add_one, hmax] at hle; omega, ih]; omega
private theorem exists_epiLeTr_mul_embLeTr_of_mem_endLeTr (f : ↥endLeTr) :
    ∃ (s : ↥epiLeTr) (t : ↥embLeTr),
      (f : PNatSelfMap) = (s : PNatSelfMap) * (t : PNatSelfMap) := by
  obtain ⟨hf_mono, N, k, hNk⟩ := mem_endLeTr_iff.mp f.2; simp only [coe_submonoid_apply] at hNk
  let tRaw : PNatSelfMap := ⟨fun n ↦ ⟨factorEmbSeq f (n : ℕ),
    Nat.lt_of_lt_of_le n.pos (le_factorEmbSeq f (n : ℕ))⟩⟩
  let sRaw : PNatSelfMap := ⟨fun y ↦ ⟨factorEpiSeq f (y : ℕ), pos_factorEpiSeq f y.pos⟩⟩
  have ht_emb : tRaw ∈ embLe := mem_embLe_iff_strictMono.mpr fun a b hab ↦
    coe_lt_coe_iff.mp (strictMono_factorEmbSeq f (coe_lt_coe_iff.mpr hab))
  have ht_tr_add (d : ℕ) : factorEmbSeq f ((N : ℕ) + d) = factorEmbSeq f (N : ℕ) + d := by
    induction d with
    | zero => simp
    | succ d ih =>
      let p : ℕ+ := ⟨(N : ℕ) + d, Nat.add_pos_left N.pos d⟩
      have hpN : N ≤ p := coe_le_coe_iff.mp (Nat.le_add_right (N : ℕ) d)
      have h1 : ((f p : ℕ) : ℤ) = ((p : ℕ) : ℤ) + k := hNk p hpN
      have h2 : ((f (p + 1) : ℕ) : ℤ) = (((p + 1 : ℕ+) : ℕ) : ℤ) + k :=
        hNk (p + 1) (hpN.trans (PNat.lt_add_one_iff.mpr le_rfl).le)
      rw [PNat.add_coe, PNat.one_coe] at h2; push_cast at h2
      have hstep := factorEmbSeq_pnat_add_one f p
      change factorEmbSeq f (((N : ℕ) + d) + 1) =
        factorEmbSeq f ((N : ℕ) + d) + max 1 ((f (p + 1) : ℕ) - (f p : ℕ)) at hstep
      rw [show (f (p + 1) : ℕ) - (f p : ℕ) = 1 by omega, ih] at hstep
      simpa [Nat.add_assoc] using hstep
  have ht_tr : tRaw ∈ endLeTr := mem_endLeTr_iff.mpr
    ⟨(mem_embLe_iff.mp ht_emb).1, N, (factorEmbSeq f (N : ℕ) : ℤ) - (N : ℕ), fun n hn ↦ by
      have hn' : (N : ℕ) ≤ (n : ℕ) := coe_le_coe_iff.mpr hn
      have h := ht_tr_add ((n : ℕ) - (N : ℕ)); rw [Nat.add_sub_of_le hn'] at h
      change ((factorEmbSeq f (n : ℕ) : ℕ) : ℤ) =
        ((n : ℕ) : ℤ) + ((factorEmbSeq f (N : ℕ) : ℤ) - ((N : ℕ) : ℤ)); omega⟩
  let M : ℕ+ := ⟨factorEmbSeq f (N : ℕ), Nat.lt_of_lt_of_le N.pos (le_factorEmbSeq f (N : ℕ))⟩
  have hs_no_flat (y : ℕ) (hy : (M : ℕ) ≤ y) :
      ¬ (∃ n : ℕ+, y = factorEmbSeq f (n : ℕ) ∧ f (n + 1) = f n) := by
    rintro ⟨n, rfl, hflat⟩
    have hnN : N ≤ n := by
      by_contra hlt
      exact not_le.mpr (strictMono_factorEmbSeq f (coe_lt_coe_iff.mpr (not_le.mp hlt))) hy
    have h1 : ((f n : ℕ) : ℤ) = ((n : ℕ) : ℤ) + k := hNk n hnN
    have h2 : ((f (n + 1) : ℕ) : ℤ) = (((n + 1 : ℕ+) : ℕ) : ℤ) + k :=
      hNk (n + 1) (hnN.trans (PNat.lt_add_one_iff.mpr le_rfl).le)
    rw [hflat, PNat.add_coe, PNat.one_coe] at h2; push_cast at h2; omega
  have hs_mono : Monotone sRaw := fun a b hab ↦
    coe_le_coe_iff.mp (monotone_factorEpiSeq f (coe_le_coe_iff.mpr hab))
  have hs_tr : sRaw ∈ endLeTr := mem_endLeTr_iff.mpr
    ⟨hs_mono, M, (factorEpiSeq f (M : ℕ) : ℤ) - (M : ℕ), fun y hy ↦ by
      have hy' : (M : ℕ) ≤ (y : ℕ) := coe_le_coe_iff.mpr hy
      have h := factorEpiSeq_add_of_not_flat f (M : ℕ) ((y : ℕ) - (M : ℕ))
        fun z hz _ ↦ hs_no_flat z hz
      rw [Nat.add_sub_of_le hy'] at h
      change ((factorEpiSeq f (y : ℕ) : ℕ) : ℤ) =
        ((y : ℕ) : ℤ) + ((factorEpiSeq f (M : ℕ) : ℤ) - ((M : ℕ) : ℤ)); omega⟩
  have hs_surj : Surjective sRaw := by
    have hs_reach (z : ℕ) (hz : 1 ≤ z) (B : ℕ) :
        z ≤ factorEpiSeq f B → ∃ y : ℕ, 1 ≤ y ∧ y ≤ B ∧ factorEpiSeq f y = z := by
      induction B with
      | zero => intro hB; change z ≤ 0 at hB; omega
      | succ B ih =>
        intro hB; rcases eq_or_ne B 0 with rfl | _
        · rw [factorEpiSeq_one] at hB; exact ⟨1, le_rfl, le_rfl, by rw [factorEpiSeq_one]; omega⟩
        · by_cases hle : z ≤ factorEpiSeq f B
          · obtain ⟨y, hy1, hyB, hyz⟩ := ih hle; exact ⟨y, hy1, hyB.trans (Nat.le_succ B), hyz⟩
          · have hstep := (factorEpiSeq_step_bounds f B).2
            exact ⟨B + 1, Nat.succ_pos B, le_rfl, by omega⟩
    intro z; have hbig : (z : ℕ) ≤ factorEpiSeq f ((M : ℕ) + (z : ℕ)) := by
      rw [factorEpiSeq_add_of_not_flat f (M : ℕ) (z : ℕ) fun w hw _ ↦ hs_no_flat w hw]; omega
    obtain ⟨y, hy1, _, hyz⟩ := hs_reach (z : ℕ) z.pos ((M : ℕ) + (z : ℕ)) hbig
    exact ⟨⟨y, hy1⟩, PNat.eq hyz⟩
  refine ⟨⟨sRaw, mem_epiLeTr_iff.mpr ⟨mem_epiLe_iff.mpr ⟨hs_mono, hs_surj⟩, hs_tr⟩⟩,
    ⟨tRaw, mem_embLeTr_iff.mpr ⟨ht_emb, ht_tr⟩⟩, ?_⟩
  ext n; obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero n.ne_zero
  rw [show n = pnatOfSucc k₀ from PNat.eq hk₀]
  exact PNat.eq (factorEpiSeq_comp_factorEmbSeq hf_mono k₀).symm
/-- Simplicial factorization $\mathrm{End}_\le^{\mathrm{tr}}(\mathbf{N}) = S \, S^{\mathrm{op}}$:
every element of `endLeTr` factors as `(facialToEpiLeTr s) * (facialOpToEmbLeTr t)`. -/
theorem endLeTr_eq_epiLeTr_mul_embLeTr (f : ↥endLeTr) :
    ∃ (s : FacialMonoid) (t : FacialMonoidᵐᵒᵖ),
      (f : PNatSelfMap) =
        (facialToEpiLeTr s : PNatSelfMap) * (facialOpToEmbLeTr t : PNatSelfMap) := by
  obtain ⟨sTr, tTr, hst⟩ := exists_epiLeTr_mul_embLeTr_of_mem_endLeTr f
  obtain ⟨s, rfl⟩ := surjective_facialToEpiLeTr sTr
  obtain ⟨t, rfl⟩ := surjective_facialOpToEmbLeTr tTr; exact ⟨s, t, hst⟩
/-- Exact carrier characterization $\mathrm{End}_\le^{\mathrm{tr}} = S \, S^{\mathrm{op}}$ inside
`PNatSelfMap`. -/
theorem mem_endLeTr_iff_exists_facial_mul_facialOp (f : PNatSelfMap) :
    f ∈ endLeTr ↔ ∃ (s : FacialMonoid) (t : FacialMonoidᵐᵒᵖ),
      f = (facialToEpiLeTr s : PNatSelfMap) * (facialOpToEmbLeTr t : PNatSelfMap) := by
  refine ⟨fun hf ↦ endLeTr_eq_epiLeTr_mul_embLeTr ⟨f, hf⟩, fun ⟨s, t, h⟩ ↦ h ▸ ?_⟩
  exact endLeTr.mul_mem (mem_epiLeTr_iff.mp (facialToEpiLeTr s).2).2
    (mem_embLeTr_iff.mp (facialOpToEmbLeTr t).2).2

end Papers.arxiv_2505_21484

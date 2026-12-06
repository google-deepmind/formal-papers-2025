module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_12723.BrickTabloids
public import Papers.arxiv_2510_12723.PlethysticBases
public import Papers.arxiv_2510_12723.PinEPlus
import Mathlib.Data.Nat.Log

/-!
# Dyadic Polybrick Tabloids and `E^+`-Expansions of `E`, `H`, and `P`

Formalizes Section 6.4 (`psymTM_draft7.tex`, lines 2691–3139) of `arXiv:2510.12723v1` inside
`namespace Papers.arxiv_2510_12723` under standard Lean axioms:

- Row and tabloid bijections `dyadicPolybrickEquiv`, `distinctDyadicPolybrickEquiv`, and
  `singularDyadicPolybrickEquiv` identifying `DyadicPolybrick σ τ` (and its `IsDistinct` and
  `IsSingular` refinements) with row-indexed dyadic polycomposition fibers.
- **Theorem (`thm:EinE+`, lines 2754–2759)**: the coefficient of `E^+_τ` in `E_σ` equals
  `(-1)^{ℓ(τ)} |pt^{dya}(σ, τ)|` (`evalType_EGen_eq_sum_dyadicPolybrick_EPlusGen`,
  `basisEPlus_repr_E`).
- **Theorem (lines 2899–2904)**: the coefficient of `E^+_τ` in `H_σ` equals
  `|pt^{dya}_{dis}(σ, τ)|` (`evalType_HGen_eq_sum_distinctDyadic_EPlusGen`,
  `basisEPlus_repr_H`).
- **Theorem (lines 2984–2990)**: the coefficient of `E^+_τ` in `P_σ` equals
  `∑_{T ∈ pt^{dya}_{sing}(σ, τ)} (-1)^{ℓ(τ) - ℓ(σ)} L*(T)`
  (`evalType_PGen_eq_sum_singularDyadic_EPlusGen`, `basisEPlus_repr_P`).

## Formalization notes

None in Section 6.4. -/

public section

namespace Papers.arxiv_2510_12723

open Finset

/-! ### Row and Tabloid Bijections for Dyadic Polybricks -/

private theorem two_pow_inj {a b : ℕ} (h : 2 ^ a = 2 ^ b) : a = b := by
  have hlog := congrArg (Nat.log 2) h
  rwa [Nat.log_pow (by decide : 1 < 2), Nat.log_pow (by decide : 1 < 2)] at hlog

private theorem toPolyBlock_deg (r : ℕ+) (b : DyadicBrick) :
    (b.toPolyBlock r).deg = b.deg :=
  congrArg PolyBlock.deg (DyadicBrick.toPolyBlock_def r b)

private theorem toPolyBlock_mult_val (r : ℕ+) (b : DyadicBrick) :
    ((b.toPolyBlock r).mult : ℕ) = 2 ^ b.mark * (r : ℕ) := by
  rw [DyadicBrick.toPolyBlock_def]
  rfl

private theorem toPolyBlock_one_mult_val (b : DyadicBrick) :
    ((b.toPolyBlock 1).mult : ℕ) = 2 ^ b.mark := by
  rw [toPolyBlock_mult_val]
  simp

private def dyadicBrickOfBlock (x : PolyBlock) : DyadicBrick :=
  ⟨x.deg, Nat.log 2 (x.mult : ℕ)⟩

private theorem dyadicBrickOfBlock_toPolyBlock_one (b : DyadicBrick) :
    dyadicBrickOfBlock (b.toPolyBlock 1) = b := by
  dsimp only [dyadicBrickOfBlock]
  rw [toPolyBlock_deg, toPolyBlock_one_mult_val, Nat.log_pow (by decide : 1 < 2)]

private theorem toPolyBlock_one_dyadicBrickOfBlock {x : PolyBlock}
    (hx : ∃ k : ℕ, (x.mult : ℕ) = 2 ^ k) : (dyadicBrickOfBlock x).toPolyBlock 1 = x := by
  rcases hx with ⟨k, hk⟩
  apply PolyBlock.ext
  · rw [toPolyBlock_deg]; rfl
  · apply PNat.eq
    rw [toPolyBlock_one_mult_val]
    dsimp only [dyadicBrickOfBlock]
    rw [hk, Nat.log_pow (by decide : 1 < 2)]

private theorem dyadicBrick_toPolyBlock_one_size (b : DyadicBrick) :
    (b.toPolyBlock 1).size = b.width := by
  rw [PolyBlock.size_def, toPolyBlock_deg, toPolyBlock_one_mult_val, DyadicBrick.width_def,
    mul_comm]

private def dyadicRowToPolyComp {d : ℕ} (bs : List DyadicBrick)
    (hmark : (bs.map DyadicBrick.mark).Pairwise (· ≤ ·))
    (hsum : (bs.map DyadicBrick.width).sum = d) : { δ : PolyComp d // δ.IsDyadic } :=
  ⟨{ blocks := bs.map (DyadicBrick.toPolyBlock 1)
     mult_sorted := by
       rw [List.map_map, List.pairwise_iff_getElem]
       have hm := List.pairwise_iff_getElem.mp hmark
       intro i j hi hj hij
       simp only [List.length_map] at hi hj
       have hle := hm i j (by simpa using hi) (by simpa using hj) hij
       simp only [List.getElem_map] at hle
       simp only [List.getElem_map, Function.comp_apply]
       change ((bs[i].toPolyBlock 1).mult : ℕ) ≤ ((bs[j].toPolyBlock 1).mult : ℕ)
       rw [toPolyBlock_one_mult_val, toPolyBlock_one_mult_val]
       exact Nat.pow_le_pow_right (by decide : 0 < 2) hle
     sum_size := by
       rw [List.map_map,
         show (PolyBlock.size ∘ DyadicBrick.toPolyBlock 1) = DyadicBrick.width from
           funext dyadicBrick_toPolyBlock_one_size,
         hsum] },
   PolyComp.isDyadic_iff_exists_pow.mpr fun x hx ↦ by
     rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
     exact ⟨b.mark, toPolyBlock_one_mult_val b⟩⟩

private def dyadicPolyCompToRow {d : ℕ} (δ : { δ : PolyComp d // δ.IsDyadic }) :
    { bs : List DyadicBrick //
      (bs.map DyadicBrick.mark).Pairwise (· ≤ ·) ∧ (bs.map DyadicBrick.width).sum = d } :=
  ⟨δ.1.blocks.map dyadicBrickOfBlock, by
    have hdya := PolyComp.isDyadic_iff_exists_pow.mp δ.2
    refine ⟨?_, ?_⟩
    · rw [List.map_map, List.pairwise_iff_getElem]
      have hm := List.pairwise_iff_getElem.mp δ.1.mult_sorted
      intro i j hi hj hij
      simp only [List.length_map] at hi hj
      have hle := hm i j (by simpa using hi) (by simpa using hj) hij
      simp only [List.getElem_map] at hle
      simp only [List.getElem_map, Function.comp_apply, dyadicBrickOfBlock]
      exact Nat.log_mono_right (show (δ.1.blocks[i].mult : ℕ) ≤ (δ.1.blocks[j].mult : ℕ) from hle)
    · have hw : (δ.1.blocks.map dyadicBrickOfBlock).map DyadicBrick.width =
          δ.1.blocks.map PolyBlock.size := by
        refine List.ext_getElem (by simp) fun i _ hi2 ↦ ?_
        have hi : i < δ.1.blocks.length := by simpa using hi2
        simp only [List.getElem_map]
        rw [← dyadicBrick_toPolyBlock_one_size,
          toPolyBlock_one_dyadicBrickOfBlock (hdya _ (List.getElem_mem hi))]
      rw [hw, δ.1.sum_size]⟩

private def dyadicRowEquiv (d : ℕ) :
    { bs : List DyadicBrick //
        (bs.map DyadicBrick.mark).Pairwise (· ≤ ·) ∧ (bs.map DyadicBrick.width).sum = d } ≃
      { δ : PolyComp d // δ.IsDyadic } where
  toFun bs := dyadicRowToPolyComp bs.1 bs.2.1 bs.2.2
  invFun := dyadicPolyCompToRow
  left_inv bs := Subtype.ext <| by
    dsimp only [dyadicRowToPolyComp, dyadicPolyCompToRow]
    rw [List.map_map]
    exact List.map_id'' dyadicBrickOfBlock_toPolyBlock_one bs.1
  right_inv δ := Subtype.ext <| PolyComp.ext <| by
    have hdya := PolyComp.isDyadic_iff_exists_pow.mp δ.2
    dsimp only [dyadicRowToPolyComp, dyadicPolyCompToRow]
    refine List.ext_getElem (by simp) fun i _ hi ↦ ?_
    simp only [List.getElem_map]
    exact toPolyBlock_one_dyadicBrickOfBlock (hdya _ (List.getElem_mem hi))

private theorem dyadicRowEquiv_adams_blocks {d : ℕ} (r : ℕ+)
    (bs : { bs : List DyadicBrick //
      (bs.map DyadicBrick.mark).Pairwise (· ≤ ·) ∧ (bs.map DyadicBrick.width).sum = d }) :
    (((dyadicRowEquiv d bs).1.adams r).blocks) = bs.1.map (DyadicBrick.toPolyBlock r) := by
  change ((bs.1.map (DyadicBrick.toPolyBlock 1)).map fun x ↦ (⟨x.deg, r * x.mult⟩ : PolyBlock)) = _
  rw [List.map_map]
  refine List.map_congr_left fun b _ ↦ ?_
  dsimp only [Function.comp_apply]
  refine PolyBlock.ext ?_ ?_
  · rw [toPolyBlock_deg, toPolyBlock_deg]
  · apply PNat.eq
    rw [PNat.mul_coe, toPolyBlock_one_mult_val, toPolyBlock_mult_val, mul_comm]

/-- Bijection between `DyadicPolybrick σ τ` and row-indexed dyadic polycompositions sorting
to `τ`. -/
def dyadicPolybrickEquiv {n : ℕ} (σ τ : PolyType n) :
    DyadicPolybrick σ τ ≃
      { f : (i : Fin σ.toPolyComp.blocks.length) →
          { δ : PolyComp (σ.toPolyComp.blocks[i].deg : ℕ) // δ.IsDyadic } //
        psort (concatRowComps σ fun i ↦ (f i).1) = τ } where
  toFun T :=
    ⟨fun i ↦ dyadicRowEquiv _ ⟨T.rows i, T.mark_sorted i, T.row_sum i⟩, by
      rw [psort_concatRowComps_eq_iff]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans T.content_eq
      rw [dyadicRowEquiv_adams_blocks]⟩
  invFun f :=
    { rows := fun i ↦ ((dyadicRowEquiv _).symm (f.1 i)).1
      mark_sorted := fun i ↦ ((dyadicRowEquiv _).symm (f.1 i)).2.1
      row_sum := fun i ↦ ((dyadicRowEquiv _).symm (f.1 i)).2.2
      content_eq := by
        have hps := (psort_concatRowComps_eq_iff σ τ (fun i ↦ (f.1 i).1)).mp f.2
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hps
        have hrow := dyadicRowEquiv_adams_blocks σ.toPolyComp.blocks[i].mult
          ((dyadicRowEquiv _).symm (f.1 i))
        rw [(dyadicRowEquiv _).apply_symm_apply] at hrow
        rw [← hrow] }
  left_inv T := DyadicPolybrick.ext <| funext fun i ↦
    congrArg Subtype.val
      ((dyadicRowEquiv _).symm_apply_apply ⟨T.rows i, T.mark_sorted i, T.row_sum i⟩)
  right_inv f := Subtype.ext <| funext fun i ↦ (dyadicRowEquiv _).apply_symm_apply (f.1 i)

@[simp]
theorem dyadicPolybrickEquiv_length {n : ℕ} {σ τ : PolyType n} (T : DyadicPolybrick σ τ)
    (i : Fin σ.toPolyComp.blocks.length) :
    (((dyadicPolybrickEquiv σ τ T).1 i).1).length = (T.rows i).length := by
  change (List.map (DyadicBrick.toPolyBlock 1) (T.rows i)).length = _
  exact List.length_map _

private theorem dyadicRow_isDistinct_iff {d : ℕ}
    (bs : { bs : List DyadicBrick //
      (bs.map DyadicBrick.mark).Pairwise (· ≤ ·) ∧ (bs.map DyadicBrick.width).sum = d }) :
    (bs.1.map DyadicBrick.mark).Pairwise (· < ·) ↔ (dyadicRowEquiv d bs).1.IsDyadicPrime := by
  rw [PolyComp.isDyadicPrime_iff_forall_layer]
  refine ⟨fun hlt ↦ ⟨(dyadicRowEquiv d bs).2, fun r ↦ ?_⟩, fun ⟨_, hlen⟩ ↦ ?_⟩
  · rw [PolyComp.layerList_def, List.length_map]
    change (((bs.1.map (DyadicBrick.toPolyBlock 1)).filter (·.mult == r)).length) ≤ 1
    by_contra hgt
    have hmap : ((bs.1.map (DyadicBrick.toPolyBlock 1)).filter (·.mult == r)).length =
        ((List.finRange bs.1.length).filter fun u : Fin bs.1.length ↦
          (bs.1[u.1].toPolyBlock 1).mult == r).length := by
      conv_lhs => rw [← List.ofFn_getElem_eq_map bs.1 (DyadicBrick.toPolyBlock 1),
        List.ofFn_eq_map, List.filter_map, List.length_map]
      rfl
    have hge : 2 ≤ ((List.finRange bs.1.length).filter fun u : Fin bs.1.length ↦
        (bs.1[u.1].toPolyBlock 1).mult == r).length := by omega
    set flt := (List.finRange bs.1.length).filter fun u : Fin bs.1.length ↦
      (bs.1[u.1].toPolyBlock 1).mult == r with hflt_def
    have hflt_lt : flt.Pairwise (· < ·) := (List.pairwise_lt_finRange bs.1.length).filter _
    rcases hflt : flt with _ | ⟨u, _ | ⟨v, rest⟩⟩
    · simp [hflt] at hge
    · simp [hflt] at hge
    · rw [hflt] at hflt_lt
      have huv : u < v := (List.pairwise_cons.mp hflt_lt).1 v List.mem_cons_self
      have hu_mem : u ∈ (List.finRange bs.1.length).filter
          (fun w : Fin bs.1.length ↦ (bs.1[w.1].toPolyBlock 1).mult == r) := by
        rw [← hflt_def, hflt]; exact List.mem_cons_self
      have hv_mem : v ∈ (List.finRange bs.1.length).filter
          (fun w : Fin bs.1.length ↦ (bs.1[w.1].toPolyBlock 1).mult == r) := by
        rw [← hflt_def, hflt]; exact List.mem_cons_of_mem u List.mem_cons_self
      have hu : (bs.1[u.1].toPolyBlock 1).mult = r := beq_iff_eq.mp (List.mem_filter.mp hu_mem).2
      have hv : (bs.1[v.1].toPolyBlock 1).mult = r := beq_iff_eq.mp (List.mem_filter.mp hv_mem).2
      have hmk_lt := List.pairwise_iff_getElem.mp hlt u.1 v.1 (by simp) (by simp) huv
      simp only [List.getElem_map] at hmk_lt
      have heq_pow : 2 ^ bs.1[u.1].mark = 2 ^ bs.1[v.1].mark := by
        have h1 : 2 ^ bs.1[u.1].mark = (r : ℕ) :=
          (toPolyBlock_one_mult_val bs.1[u.1]).symm.trans (congrArg PNat.val hu)
        have h2 : 2 ^ bs.1[v.1].mark = (r : ℕ) :=
          (toPolyBlock_one_mult_val bs.1[v.1]).symm.trans (congrArg PNat.val hv)
        exact h1.trans h2.symm
      exact hmk_lt.ne (two_pow_inj heq_pow)
  · rw [List.pairwise_iff_getElem]
    have hle := List.pairwise_iff_getElem.mp bs.2.1
    intro u v hu hv huv
    have h_uv_le := hle u v hu hv huv
    simp only [List.getElem_map] at h_uv_le ⊢
    have hu' : u < bs.1.length := by simpa using hu
    have hv' : v < bs.1.length := by simpa using hv
    refine lt_of_le_of_ne h_uv_le fun h_eq ↦ ?_
    let r : ℕ+ := ⟨2 ^ bs.1[u].mark, Nat.two_pow_pos _⟩
    have hr_len := hlen r
    rw [PolyComp.layerList_def, List.length_map] at hr_len
    change (((bs.1.map (DyadicBrick.toPolyBlock 1)).filter (·.mult == r)).length) ≤ 1 at hr_len
    have hmap : ((bs.1.map (DyadicBrick.toPolyBlock 1)).filter (·.mult == r)).length =
        ((List.finRange bs.1.length).filter fun w : Fin bs.1.length ↦
          (bs.1[w.1].toPolyBlock 1).mult == r).length := by
      conv_lhs => rw [← List.ofFn_getElem_eq_map bs.1 (DyadicBrick.toPolyBlock 1),
        List.ofFn_eq_map, List.filter_map, List.length_map]
      rfl
    rw [hmap] at hr_len
    set s := (Finset.univ : Finset (Fin bs.1.length)).filter fun w ↦
      (bs.1[w.1].toPolyBlock 1).mult = r
    have hcard_eq : s.card = ((List.finRange bs.1.length).filter fun w : Fin bs.1.length ↦
        (bs.1[w.1].toPolyBlock 1).mult == r).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext w; simp [s, Fin.univ_def]
    have hmem_u : (⟨u, hu'⟩ : Fin bs.1.length) ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, PNat.eq (toPolyBlock_one_mult_val bs.1[u])⟩
    have hmem_v : (⟨v, hv'⟩ : Fin bs.1.length) ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, PNat.eq <| by
        rw [toPolyBlock_one_mult_val, ← h_eq]; rfl⟩
    have htwo : 1 < s.card := Finset.one_lt_card.mpr
      ⟨⟨u, hu'⟩, hmem_u, ⟨v, hv'⟩, hmem_v, fun h ↦ huv.ne (congrArg Fin.val h)⟩
    omega

/-- Bijection between distinct dyadic polybrick tabloids
`{ T : DyadicPolybrick σ τ // T.IsDistinct }` and row-indexed `IsDyadicPrime` polycomposition
fibers. -/
def distinctDyadicPolybrickEquiv {n : ℕ} (σ τ : PolyType n) :
    { T : DyadicPolybrick σ τ // T.IsDistinct } ≃
      { f : (i : Fin σ.toPolyComp.blocks.length) →
          { δ : PolyComp (σ.toPolyComp.blocks[i].deg : ℕ) // δ.IsDyadicPrime } //
        psort (concatRowComps σ fun i ↦ (f i).1) = τ } where
  toFun T :=
    ⟨fun i ↦ ⟨((dyadicPolybrickEquiv σ τ T.1).1 i).1,
        (dyadicRow_isDistinct_iff _).mp (DyadicPolybrick.isDistinct_iff.mp T.2 i)⟩,
      (dyadicPolybrickEquiv σ τ T.1).2⟩
  invFun f :=
    let f' : { g : (i : Fin σ.toPolyComp.blocks.length) →
        { δ : PolyComp (σ.toPolyComp.blocks[i].deg : ℕ) // δ.IsDyadic } //
        psort (concatRowComps σ fun i ↦ (g i).1) = τ } :=
      ⟨fun i ↦ ⟨(f.1 i).1, (f.1 i).2.isDyadic⟩, f.2⟩
    ⟨(dyadicPolybrickEquiv σ τ).symm f', DyadicPolybrick.isDistinct_iff.mpr fun i ↦ by
      have heq : (⟨((dyadicPolybrickEquiv σ τ).symm f').rows i,
          ((dyadicPolybrickEquiv σ τ).symm f').mark_sorted i,
          ((dyadicPolybrickEquiv σ τ).symm f').row_sum i⟩ :
          { bs : List DyadicBrick // _ }) =
          (dyadicRowEquiv _).symm ⟨(f.1 i).1, (f.1 i).2.isDyadic⟩ := rfl
      have hpr : (dyadicRowEquiv _ ⟨((dyadicPolybrickEquiv σ τ).symm f').rows i,
          ((dyadicPolybrickEquiv σ τ).symm f').mark_sorted i,
          ((dyadicPolybrickEquiv σ τ).symm f').row_sum i⟩).1.IsDyadicPrime := by
        rw [heq, (dyadicRowEquiv _).apply_symm_apply]; exact (f.1 i).2
      exact (dyadicRow_isDistinct_iff _).mpr hpr⟩
  left_inv T := Subtype.ext ((dyadicPolybrickEquiv σ τ).symm_apply_apply T.1)
  right_inv f := Subtype.ext <| funext fun i ↦ Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val (congrFun (congrArg Subtype.val
      ((dyadicPolybrickEquiv σ τ).apply_symm_apply
        ⟨fun j ↦ ⟨(f.1 j).1, (f.1 j).2.isDyadic⟩, f.2⟩)) i)

private theorem dyadicRow_isSingular_iff {d : ℕ} (hd : 0 < d)
    (bs : { bs : List DyadicBrick //
      (bs.map DyadicBrick.mark).Pairwise (· ≤ ·) ∧ (bs.map DyadicBrick.width).sum = d }) :
    (∃ k : ℕ, ∀ b ∈ bs.1, b.mark = k) ↔ (dyadicRowEquiv d bs).1.IsDyadicStar := by
  rw [PolyComp.isDyadicStar_iff_exists_pow]
  have hne : (dyadicRowEquiv d bs).1.blocks ≠ [] :=
    PolyComp.blocks_nonempty_of_pos hd (dyadicRowEquiv d bs).1
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨hne, k, fun x hx ↦ ?_⟩, fun ⟨_, k, hk⟩ ↦ ⟨k, fun b hb ↦ ?_⟩⟩
  · change x ∈ bs.1.map (DyadicBrick.toPolyBlock 1) at hx
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    rw [toPolyBlock_one_mult_val, hk b hb]
  · have hx : b.toPolyBlock 1 ∈ (dyadicRowEquiv d bs).1.blocks := List.mem_map_of_mem hb
    have hpow : 2 ^ b.mark = 2 ^ k :=
      (toPolyBlock_one_mult_val b).symm.trans (hk (b.toPolyBlock 1) hx)
    exact two_pow_inj hpow

/-- Bijection between singular dyadic polybrick tabloids
`{ T : DyadicPolybrick σ τ // T.IsSingular }` and row-indexed `IsDyadicStar` polycomposition
fibers. -/
def singularDyadicPolybrickEquiv {n : ℕ} (σ τ : PolyType n) :
    { T : DyadicPolybrick σ τ // T.IsSingular } ≃
      { f : (i : Fin σ.toPolyComp.blocks.length) →
          { δ : PolyComp (σ.toPolyComp.blocks[i].deg : ℕ) // δ.IsDyadicStar } //
        psort (concatRowComps σ fun i ↦ (f i).1) = τ } where
  toFun T :=
    ⟨fun i ↦ ⟨((dyadicPolybrickEquiv σ τ T.1).1 i).1,
        (dyadicRow_isSingular_iff σ.toPolyComp.blocks[i].deg.pos _).mp
          (DyadicPolybrick.isSingular_iff.mp T.2 i)⟩,
      (dyadicPolybrickEquiv σ τ T.1).2⟩
  invFun f :=
    let f' : { g : (i : Fin σ.toPolyComp.blocks.length) →
        { δ : PolyComp (σ.toPolyComp.blocks[i].deg : ℕ) // δ.IsDyadic } //
        psort (concatRowComps σ fun i ↦ (g i).1) = τ } :=
      ⟨fun i ↦ ⟨(f.1 i).1, (f.1 i).2.isDyadic⟩, f.2⟩
    ⟨(dyadicPolybrickEquiv σ τ).symm f', DyadicPolybrick.isSingular_iff.mpr fun i ↦ by
      have heq : (⟨((dyadicPolybrickEquiv σ τ).symm f').rows i,
          ((dyadicPolybrickEquiv σ τ).symm f').mark_sorted i,
          ((dyadicPolybrickEquiv σ τ).symm f').row_sum i⟩ :
          { bs : List DyadicBrick // _ }) =
          (dyadicRowEquiv _).symm ⟨(f.1 i).1, (f.1 i).2.isDyadic⟩ := rfl
      have hst : (dyadicRowEquiv _ ⟨((dyadicPolybrickEquiv σ τ).symm f').rows i,
          ((dyadicPolybrickEquiv σ τ).symm f').mark_sorted i,
          ((dyadicPolybrickEquiv σ τ).symm f').row_sum i⟩).1.IsDyadicStar := by
        rw [heq, (dyadicRowEquiv _).apply_symm_apply]; exact (f.1 i).2
      exact (dyadicRow_isSingular_iff σ.toPolyComp.blocks[i].deg.pos _).mpr hst⟩
  left_inv T := Subtype.ext ((dyadicPolybrickEquiv σ τ).symm_apply_apply T.1)
  right_inv f := Subtype.ext <| funext fun i ↦ Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val (congrFun (congrArg Subtype.val
      ((dyadicPolybrickEquiv σ τ).apply_symm_apply
        ⟨fun j ↦ ⟨(f.1 j).1, (f.1 j).2.isDyadic⟩, f.2⟩)) i)

private theorem singularDyadic_prod_weight {R : Type*} [CommRing R] {n : ℕ} {σ τ : PolyType n}
    (T : { T : DyadicPolybrick σ τ // T.IsSingular }) :
    (∏ i : Fin σ.toPolyComp.blocks.length,
        ((-1 : R) ^ ((((singularDyadicPolybrickEquiv σ τ T).1 i).1).length - 1) *
          ((((singularDyadicPolybrickEquiv σ τ T).1 i).1).lastSize : R))) =
      (-1 : R) ^ (τ.toPolyComp.length - σ.toPolyComp.length) * (T.1.lastProd : R) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsum_len : (∑ i : Fin σ.toPolyComp.blocks.length,
        (((singularDyadicPolybrickEquiv σ τ T).1 i).1).length) = τ.toPolyComp.length :=
      sum_length_eq_of_psort_concatRowComps (singularDyadicPolybrickEquiv σ τ T).2
    have hpos : ∀ i : Fin σ.toPolyComp.blocks.length,
        1 ≤ (((singularDyadicPolybrickEquiv σ τ T).1 i).1).length := fun i ↦ by
      change 1 ≤ ((dyadicPolybrickEquiv σ τ T.1).1 i).1.length
      rw [dyadicPolybrickEquiv_length]
      exact List.length_pos_of_ne_nil (T.1.rows_ne_nil i)
    have h1 : (∑ _i : Fin σ.toPolyComp.blocks.length, 1) = σ.toPolyComp.length := by
      simp [PolyComp.length_def]
    have hadd : (∑ i : Fin σ.toPolyComp.blocks.length,
        ((((singularDyadicPolybrickEquiv σ τ T).1 i).1).length - 1)) +
        σ.toPolyComp.length = τ.toPolyComp.length := by
      rw [← h1, ← Finset.sum_add_distrib, ← hsum_len]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hpos i)
    omega
  · rw [DyadicPolybrick.lastProd_def, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ congrArg Nat.cast ?_
    have hne : ((T.1.rows i).map (DyadicBrick.toPolyBlock 1)) ≠ [] := by
      simp [T.1.rows_ne_nil i]
    change (((dyadicRowEquiv _ ⟨T.1.rows i, T.1.mark_sorted i, T.1.row_sum i⟩).1).lastSize) = _
    rw [PolyComp.lastSize_eq_getLast _ hne]
    change (((T.1.rows i).map (DyadicBrick.toPolyBlock 1)).getLast hne).size = _
    rw [List.getLast_map hne, dyadicBrick_toPolyBlock_one_size]

/-! ### Section 6.4 Main Theorems (`E`, `H`, and `P` in `E^+`) -/

/-- **Theorem (`thm:EinE+`, sum expansion)**: over any commutative ring `R`,
`E_σ = ∑_{τ ∈ Typ(n)} ((-1)^{ℓ(τ)} |pt^{dya}(σ, τ)|) • E^+_τ`. -/
theorem evalType_EGen_eq_sum_dyadicPolybrick_EPlusGen (R : Type*) [CommRing R] {n : ℕ}
    (σ : PolyType n) :
    evalType (EGen R) σ = ∑ τ : PolyType n,
      ((-1 : R) ^ τ.toPolyComp.length * (Fintype.card (DyadicPolybrick σ τ) : R)) •
        evalType (EPlusGen R) τ := by
  rw [evalType_prod_sum_adams (EGen R) (EPlusGen R)
    (fun _ (δ : { δ : PolyComp _ // δ.IsDyadic }) ↦ (-1 : R) ^ δ.1.length)
    (fun _ δ ↦ δ.1) (evalBlock_EGen_eq_sum_dyadic_EPlusGen R) σ]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· • evalType (EPlusGen R) τ) ?_
  rw [← Fintype.sum_equiv (dyadicPolybrickEquiv σ τ) _ _ fun _ ↦ rfl]
  have hterm : ∀ T : DyadicPolybrick σ τ,
      (∏ i : Fin σ.toPolyComp.blocks.length,
        (-1 : R) ^ (((dyadicPolybrickEquiv σ τ T).1 i).1).length) =
        (-1 : R) ^ τ.toPolyComp.length := fun T ↦ by
    rw [Finset.prod_pow_eq_pow_sum,
      sum_length_eq_of_psort_concatRowComps (dyadicPolybrickEquiv σ τ T).2]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **Theorem (`thm:EinE+`)**: for `σ, τ ∈ Typ(n)` over a `ℚ`-algebra `R`, the coefficient of
`E^+_τ` in `E_σ` is `(-1)^{ℓ(τ)} |pt^{dya}(σ, τ)|`. -/
theorem basisEPlus_repr_E (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (σ τ : PolyType n) :
    (basisEPlus R n).repr (basisE R n σ) τ =
      (-1 : R) ^ τ.toPolyComp.length * (Fintype.card (DyadicPolybrick σ τ) : R) := by
  refine basis_repr_eq_of_eq_sum (basisEPlus R n) (basisE R n σ)
    (fun τ' ↦ (-1 : R) ^ τ'.toPolyComp.length * (Fintype.card (DyadicPolybrick σ τ') : R)) ?_ τ
  rw [basisE_apply, evalType_EGen_eq_sum_dyadicPolybrick_EPlusGen R σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [basisEPlus_apply]

/-- **Theorem (`H` in `E^+`, sum expansion)**: over any commutative ring `R`,
`H_σ = ∑_{τ ∈ Typ(n)} |pt^{dya}_{dis}(σ, τ)| • E^+_τ`. -/
theorem evalType_HGen_eq_sum_distinctDyadic_EPlusGen (R : Type*) [CommRing R] {n : ℕ}
    (σ : PolyType n) :
    evalType (HGen R) σ = ∑ τ : PolyType n,
      (Fintype.card { T : DyadicPolybrick σ τ // T.IsDistinct } : R) •
        evalType (EPlusGen R) τ := by
  rw [evalType_prod_sum_adams (HGen R) (EPlusGen R)
    (fun _ (_ : { δ : PolyComp _ // δ.IsDyadicPrime }) ↦ (1 : R))
    (fun _ δ ↦ δ.1)
    (fun b ↦ by simpa using evalBlock_HGen_eq_sum_dyadicPrime_EPlusGen R b) σ]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· • evalType (EPlusGen R) τ) ?_
  rw [← Fintype.sum_equiv (distinctDyadicPolybrickEquiv σ τ) _ _ fun _ ↦ rfl]
  simp

/-- **Theorem (`H` in `E^+`)**: for `σ, τ ∈ Typ(n)` over a `ℚ`-algebra `R`, the coefficient of
`E^+_τ` in `H_σ` is `|pt^{dya}_{dis}(σ, τ)|`. -/
theorem basisEPlus_repr_H (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (σ τ : PolyType n) :
    (basisEPlus R n).repr (basisH R n σ) τ =
      (Fintype.card { T : DyadicPolybrick σ τ // T.IsDistinct } : R) := by
  refine basis_repr_eq_of_eq_sum (basisEPlus R n) (basisH R n σ)
    (fun τ' ↦ (Fintype.card { T : DyadicPolybrick σ τ' // T.IsDistinct } : R)) ?_ τ
  rw [basisH_apply, evalType_HGen_eq_sum_distinctDyadic_EPlusGen R σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [basisEPlus_apply]

/-- **Theorem (`P` in `E^+`, sum expansion)**: over any commutative ring `R`,
`P_σ = ∑_{τ ∈ Typ(n)} (∑_{T ∈ pt^{dya}_{sing}(σ, τ)} (-1)^{ℓ(τ) - ℓ(σ)} L*(T)) • E^+_τ`. -/
theorem evalType_PGen_eq_sum_singularDyadic_EPlusGen (R : Type*) [CommRing R] {n : ℕ}
    (σ : PolyType n) :
    evalType (PGen R) σ = ∑ τ : PolyType n,
      (∑ T : { T : DyadicPolybrick σ τ // T.IsSingular },
        (-1 : R) ^ (τ.toPolyComp.length - σ.toPolyComp.length) * (T.1.lastProd : R)) •
        evalType (EPlusGen R) τ := by
  rw [evalType_prod_sum_adams (PGen R) (EPlusGen R)
    (fun _ (δ : { δ : PolyComp _ // δ.IsDyadicStar }) ↦
      (-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R))
    (fun _ δ ↦ δ.1) (evalBlock_PGen_eq_sum_dyadicStar_lastSize_EPlusGen R) σ]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· • evalType (EPlusGen R) τ) ?_
  rw [← Fintype.sum_equiv (singularDyadicPolybrickEquiv σ τ) _ _ fun _ ↦ rfl]
  exact Finset.sum_congr rfl fun T _ ↦ singularDyadic_prod_weight T

/-- **Theorem (`P` in `E^+`)**: for `σ, τ ∈ Typ(n)` over a `ℚ`-algebra `R`, the coefficient of
`E^+_τ` in `P_σ` is `∑_{T ∈ pt^{dya}_{sing}(σ, τ)} (-1)^{ℓ(τ) - ℓ(σ)} L*(T)`. -/
theorem basisEPlus_repr_P (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (σ τ : PolyType n) :
    (basisEPlus R n).repr (basisP R n σ) τ =
      ∑ T : { T : DyadicPolybrick σ τ // T.IsSingular },
        (-1 : R) ^ (τ.toPolyComp.length - σ.toPolyComp.length) * (T.1.lastProd : R) := by
  refine basis_repr_eq_of_eq_sum (basisEPlus R n) (basisP R n σ)
    (fun τ' ↦ ∑ T : { T : DyadicPolybrick σ τ' // T.IsSingular },
      (-1 : R) ^ (τ'.toPolyComp.length - σ.toPolyComp.length) * (T.1.lastProd : R)) ?_ τ
  rw [basisP_apply, evalType_PGen_eq_sum_singularDyadic_EPlusGen R σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [basisEPlus_apply]

end Papers.arxiv_2510_12723

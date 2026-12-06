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
public import Papers.arxiv_2510_12723.PolybrickSimple
public import Papers.arxiv_2510_12723.EPlusRecursions

/-!
# Double Polybrick Tabloids and Expansions of `E^+` in `E`, `H`, and `P`

Formalizes Section 6.3 (`psymTM_draft7.tex`, lines 2359–2690) of `arXiv:2510.12723v1` inside
`namespace Papers.arxiv_2510_12723` under standard Lean axioms:

- Row and tabloid bijections `doublePolybrickEquiv`, `eDoublePolybrickEquiv`, and
  `hDoublePolybrickEquiv` identifying `DoublePolybrick σ τ` (and its `IsEDouble` and `IsHDouble`
  refinements) with row-indexed `IsTypeP`, `IsTypeE`, and `IsTypeH` polycomposition fibers.
- **Theorem (`thm:E+inE`, lines 2444–2449)**: the coefficient of `E_τ` in `E^+_σ` equals
  `∑_{T ∈ pt_E^{doub}(σ, τ)} (-1)^{ℓ_1(T)}` (`evalType_EPlusGen_eq_sum_eDouble_EGen`,
  `basisE_repr_EPlus`).
- **Theorem (lines 2518–2523)**: the coefficient of `H_τ` in `E^+_σ` equals
  `∑_{T ∈ pt_H^{doub}(σ, τ)} (-1)^{ℓ_2(T)}` (`evalType_EPlusGen_eq_sum_hDouble_HGen`,
  `basisH_repr_EPlus`).
- **Theorem (`thm:E+inP`, lines 2574–2579)**: the coefficient of `P_τ` in `E^+_σ` equals
  `∑_{T ∈ pt^{odoub}(σ, τ)} (-1)^{ℓ_2(T)} / z^⊗_τ`
  (`evalType_EPlusGen_eq_sum_orderedDoublePolybrick_PGen`, `basisP_repr_EPlus`).

## Formalization notes

None in Section 6.3. -/

public section

namespace Papers.arxiv_2510_12723

open Finset

/-! ### 1. Double Polybrick Bijections and `thm:E+inE` / `E^+` in `H` -/

private def doubleBrickOfBlock (x : PolyBlock) : DoubleBrick :=
  ⟨x.deg, x.mult == 2⟩

private theorem doubleBrickOfBlock_toPolyBlock_one (b : DoubleBrick) :
    doubleBrickOfBlock (b.toPolyBlock 1) = b := by
  cases hb : b.isDouble <;> ext <;> simp [doubleBrickOfBlock, hb]

private theorem toPolyBlock_one_doubleBrickOfBlock {x : PolyBlock}
    (hx : x.mult = 1 ∨ x.mult = 2) : (doubleBrickOfBlock x).toPolyBlock 1 = x := by
  rcases hx with h1 | h2
  · apply PolyBlock.ext <;> simp [doubleBrickOfBlock, h1]
  · apply PolyBlock.ext <;> simp [doubleBrickOfBlock, h2]

private theorem doubleBrick_toPolyBlock_one_size (b : DoubleBrick) :
    (b.toPolyBlock 1).size = b.width := by
  rw [PolyBlock.size_def, DoubleBrick.width_def]
  have h := DoubleBrick.toPolyBlock_def 1 b
  rw [h]
  cases b.isDouble <;> simp [mul_comm]

private def doubleRowToPolyComp {d : ℕ} (bs : List DoubleBrick)
    (hsort : (bs.map DoubleBrick.isDouble).Pairwise (· ≤ ·))
    (hsum : (bs.map DoubleBrick.width).sum = d) : { δ : PolyComp d // δ.IsTypeP } :=
  ⟨{ blocks := bs.map (DoubleBrick.toPolyBlock 1)
     mult_sorted := by
       rw [List.map_map, List.pairwise_iff_getElem]
       have hs := List.pairwise_iff_getElem.mp hsort
       intro i j hi hj hij
       simp only [List.length_map] at hi hj
       have hle := hs i j (by simpa using hi) (by simpa using hj) hij
       simp only [List.getElem_map, Function.comp_apply, DoubleBrick.toPolyBlock_def] at hle ⊢
       cases hbi : bs[i].isDouble <;> cases hbj : bs[j].isDouble
       · simp
       · simp
       · rw [hbi, hbj] at hle; exact absurd hle (by decide)
       · simp
     sum_size := by
       rw [List.map_map,
         show (PolyBlock.size ∘ DoubleBrick.toPolyBlock 1) = DoubleBrick.width from
           funext doubleBrick_toPolyBlock_one_size,
         hsum] },
   PolyComp.isTypeP_iff.mpr fun x hx ↦ by
     rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
     cases b.isDouble <;> simp⟩

private def typePPolyCompToRow {d : ℕ} (δ : { δ : PolyComp d // δ.IsTypeP }) :
    { bs : List DoubleBrick //
      (bs.map DoubleBrick.isDouble).Pairwise (· ≤ ·) ∧ (bs.map DoubleBrick.width).sum = d } :=
  ⟨δ.1.blocks.map doubleBrickOfBlock, by
    have htp := PolyComp.isTypeP_iff.mp δ.2
    refine ⟨?_, ?_⟩
    · rw [List.map_map, List.pairwise_iff_getElem]
      have hm := List.pairwise_iff_getElem.mp δ.1.mult_sorted
      intro i j hi hj hij
      simp only [List.length_map] at hi hj
      have hi' : i < δ.1.blocks.length := by simpa using hi
      have hj' : j < δ.1.blocks.length := by simpa using hj
      have hle := hm i j (by simpa using hi) (by simpa using hj) hij
      simp only [List.getElem_map] at hle
      simp only [List.getElem_map, Function.comp_apply, doubleBrickOfBlock]
      rcases htp _ (List.getElem_mem hi') with h1 | h2 <;>
        rcases htp _ (List.getElem_mem hj') with h3 | h4 <;> simp_all
    · have hw : (δ.1.blocks.map doubleBrickOfBlock).map DoubleBrick.width =
          δ.1.blocks.map PolyBlock.size := by
        refine List.ext_getElem (by simp) fun i _ hi2 ↦ ?_
        have hi : i < δ.1.blocks.length := by simpa using hi2
        simp only [List.getElem_map]
        rw [← doubleBrick_toPolyBlock_one_size,
          toPolyBlock_one_doubleBrickOfBlock (htp _ (List.getElem_mem hi))]
      rw [hw, δ.1.sum_size]⟩

private def doubleRowEquiv (d : ℕ) :
    { bs : List DoubleBrick //
        (bs.map DoubleBrick.isDouble).Pairwise (· ≤ ·) ∧ (bs.map DoubleBrick.width).sum = d } ≃
      { δ : PolyComp d // δ.IsTypeP } where
  toFun bs := doubleRowToPolyComp bs.1 bs.2.1 bs.2.2
  invFun := typePPolyCompToRow
  left_inv bs := Subtype.ext <| by
    dsimp only [doubleRowToPolyComp, typePPolyCompToRow]
    rw [List.map_map]
    exact List.map_id'' doubleBrickOfBlock_toPolyBlock_one bs.1
  right_inv δ := Subtype.ext <| PolyComp.ext <| by
    have htp := PolyComp.isTypeP_iff.mp δ.2
    dsimp only [doubleRowToPolyComp, typePPolyCompToRow]
    refine List.ext_getElem (by simp) fun i _ hi ↦ ?_
    simp only [List.getElem_map]
    exact toPolyBlock_one_doubleBrickOfBlock (htp _ (List.getElem_mem hi))

private theorem doubleRowEquiv_adams_blocks {d : ℕ} (r : ℕ+)
    (bs : { bs : List DoubleBrick //
      (bs.map DoubleBrick.isDouble).Pairwise (· ≤ ·) ∧ (bs.map DoubleBrick.width).sum = d }) :
    (((doubleRowEquiv d bs).1.adams r).blocks) = bs.1.map (DoubleBrick.toPolyBlock r) := by
  change ((bs.1.map (DoubleBrick.toPolyBlock 1)).map fun x ↦ (⟨x.deg, r * x.mult⟩ : PolyBlock)) = _
  rw [List.map_map]
  refine List.map_congr_left fun b _ ↦ ?_
  cases hb : b.isDouble <;> apply PolyBlock.ext <;> simp [hb, mul_comm]

private theorem doubleRowEquiv_filter_one {d : ℕ}
    (bs : { bs : List DoubleBrick //
      (bs.map DoubleBrick.isDouble).Pairwise (· ≤ ·) ∧ (bs.map DoubleBrick.width).sum = d }) :
    (((doubleRowEquiv d bs).1.blocks.filter (·.mult == 1)).length) =
      (bs.1.filter (!·.isDouble)).length := by
  change (((bs.1.map (DoubleBrick.toPolyBlock 1)).filter (·.mult == 1)).length) = _
  rw [List.filter_map, List.length_map]
  congr 2
  funext b
  cases hb : b.isDouble <;> simp [hb]

private theorem doubleRowEquiv_filter_two {d : ℕ}
    (bs : { bs : List DoubleBrick //
      (bs.map DoubleBrick.isDouble).Pairwise (· ≤ ·) ∧ (bs.map DoubleBrick.width).sum = d }) :
    (((doubleRowEquiv d bs).1.blocks.filter (·.mult == 2)).length) =
      (bs.1.filter (·.isDouble)).length := by
  change (((bs.1.map (DoubleBrick.toPolyBlock 1)).filter (·.mult == 2)).length) = _
  rw [List.filter_map, List.length_map]
  congr 2
  funext b
  cases hb : b.isDouble <;> simp [hb]

/-- Bijection between `DoublePolybrick σ τ` and row-indexed `IsTypeP` polycompositions sorting
to `τ`. -/
def doublePolybrickEquiv {n : ℕ} (σ τ : PolyType n) :
    DoublePolybrick σ τ ≃
      { f : (i : Fin σ.toPolyComp.blocks.length) →
          { δ : PolyComp (σ.toPolyComp.blocks[i].deg : ℕ) // δ.IsTypeP } //
        psort (concatRowComps σ fun i ↦ (f i).1) = τ } where
  toFun T :=
    ⟨fun i ↦ doubleRowEquiv _ ⟨T.rows i, T.isDouble_sorted i, T.row_sum i⟩, by
      rw [psort_concatRowComps_eq_iff]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans T.content_eq
      rw [doubleRowEquiv_adams_blocks]⟩
  invFun f :=
    { rows := fun i ↦ ((doubleRowEquiv _).symm (f.1 i)).1
      isDouble_sorted := fun i ↦ ((doubleRowEquiv _).symm (f.1 i)).2.1
      row_sum := fun i ↦ ((doubleRowEquiv _).symm (f.1 i)).2.2
      content_eq := by
        have hps := (psort_concatRowComps_eq_iff σ τ (fun i ↦ (f.1 i).1)).mp f.2
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hps
        have hrow := doubleRowEquiv_adams_blocks σ.toPolyComp.blocks[i].mult
          ((doubleRowEquiv _).symm (f.1 i))
        rw [(doubleRowEquiv _).apply_symm_apply] at hrow
        rw [← hrow] }
  left_inv T := DoublePolybrick.ext <| funext fun i ↦
    congrArg Subtype.val
      ((doubleRowEquiv _).symm_apply_apply ⟨T.rows i, T.isDouble_sorted i, T.row_sum i⟩)
  right_inv f := Subtype.ext <| funext fun i ↦ (doubleRowEquiv _).apply_symm_apply (f.1 i)

/-- Bijection between `E`-double polybrick tabloids `{ T : DoublePolybrick σ τ // T.IsEDouble }`
and row-indexed `IsTypeE` polycomposition fibers. -/
def eDoublePolybrickEquiv {n : ℕ} (σ τ : PolyType n) :
    { T : DoublePolybrick σ τ // T.IsEDouble } ≃
      { f : (i : Fin σ.toPolyComp.blocks.length) →
          { δ : PolyComp (σ.toPolyComp.blocks[i].deg : ℕ) // δ.IsTypeE } //
        psort (concatRowComps σ fun i ↦ (f i).1) = τ } where
  toFun T :=
    ⟨fun i ↦ ⟨((doublePolybrickEquiv σ τ T.1).1 i).1,
        PolyComp.isTypeE_iff.mpr ⟨((doublePolybrickEquiv σ τ T.1).1 i).2, by
          change (((doubleRowEquiv _
            ⟨T.1.rows i, T.1.isDouble_sorted i, T.1.row_sum i⟩).1.blocks.filter
              (·.mult == 2)).length) ≤ 1
          rw [doubleRowEquiv_filter_two]
          exact DoublePolybrick.isEDouble_iff.mp T.2 i⟩⟩,
      (doublePolybrickEquiv σ τ T.1).2⟩
  invFun f :=
    let f' : { g : (i : Fin σ.toPolyComp.blocks.length) →
        { δ : PolyComp (σ.toPolyComp.blocks[i].deg : ℕ) // δ.IsTypeP } //
        psort (concatRowComps σ fun i ↦ (g i).1) = τ } :=
      ⟨fun i ↦ ⟨(f.1 i).1, (f.1 i).2.isTypeP⟩, f.2⟩
    ⟨(doublePolybrickEquiv σ τ).symm f', DoublePolybrick.isEDouble_iff.mpr fun i ↦ by
      have heq : (⟨((doublePolybrickEquiv σ τ).symm f').rows i,
          ((doublePolybrickEquiv σ τ).symm f').isDouble_sorted i,
          ((doublePolybrickEquiv σ τ).symm f').row_sum i⟩ :
          { bs : List DoubleBrick // _ }) =
          (doubleRowEquiv _).symm ⟨(f.1 i).1, (f.1 i).2.isTypeP⟩ := rfl
      rw [← doubleRowEquiv_filter_two ⟨((doublePolybrickEquiv σ τ).symm f').rows i,
        ((doublePolybrickEquiv σ τ).symm f').isDouble_sorted i,
        ((doublePolybrickEquiv σ τ).symm f').row_sum i⟩, heq,
        (doubleRowEquiv _).apply_symm_apply]
      exact (PolyComp.isTypeE_iff.mp (f.1 i).2).2⟩
  left_inv T := Subtype.ext ((doublePolybrickEquiv σ τ).symm_apply_apply T.1)
  right_inv f := Subtype.ext <| funext fun i ↦ Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val (congrFun (congrArg Subtype.val
      ((doublePolybrickEquiv σ τ).apply_symm_apply
        ⟨fun j ↦ ⟨(f.1 j).1, (f.1 j).2.isTypeP⟩, f.2⟩)) i)

/-- Bijection between `H`-double polybrick tabloids `{ T : DoublePolybrick σ τ // T.IsHDouble }`
and row-indexed `IsTypeH` polycomposition fibers. -/
def hDoublePolybrickEquiv {n : ℕ} (σ τ : PolyType n) :
    { T : DoublePolybrick σ τ // T.IsHDouble } ≃
      { f : (i : Fin σ.toPolyComp.blocks.length) →
          { δ : PolyComp (σ.toPolyComp.blocks[i].deg : ℕ) // δ.IsTypeH } //
        psort (concatRowComps σ fun i ↦ (f i).1) = τ } where
  toFun T :=
    ⟨fun i ↦ ⟨((doublePolybrickEquiv σ τ T.1).1 i).1,
        PolyComp.isTypeH_iff.mpr ⟨((doublePolybrickEquiv σ τ T.1).1 i).2, by
          change (((doubleRowEquiv _
            ⟨T.1.rows i, T.1.isDouble_sorted i, T.1.row_sum i⟩).1.blocks.filter
              (·.mult == 1)).length) ≤ 1
          rw [doubleRowEquiv_filter_one]
          exact DoublePolybrick.isHDouble_iff.mp T.2 i⟩⟩,
      (doublePolybrickEquiv σ τ T.1).2⟩
  invFun f :=
    let f' : { g : (i : Fin σ.toPolyComp.blocks.length) →
        { δ : PolyComp (σ.toPolyComp.blocks[i].deg : ℕ) // δ.IsTypeP } //
        psort (concatRowComps σ fun i ↦ (g i).1) = τ } :=
      ⟨fun i ↦ ⟨(f.1 i).1, (f.1 i).2.isTypeP⟩, f.2⟩
    ⟨(doublePolybrickEquiv σ τ).symm f', DoublePolybrick.isHDouble_iff.mpr fun i ↦ by
      have heq : (⟨((doublePolybrickEquiv σ τ).symm f').rows i,
          ((doublePolybrickEquiv σ τ).symm f').isDouble_sorted i,
          ((doublePolybrickEquiv σ τ).symm f').row_sum i⟩ :
          { bs : List DoubleBrick // _ }) =
          (doubleRowEquiv _).symm ⟨(f.1 i).1, (f.1 i).2.isTypeP⟩ := rfl
      rw [← doubleRowEquiv_filter_one ⟨((doublePolybrickEquiv σ τ).symm f').rows i,
        ((doublePolybrickEquiv σ τ).symm f').isDouble_sorted i,
        ((doublePolybrickEquiv σ τ).symm f').row_sum i⟩, heq,
        (doubleRowEquiv _).apply_symm_apply]
      exact (PolyComp.isTypeH_iff.mp (f.1 i).2).2⟩
  left_inv T := Subtype.ext ((doublePolybrickEquiv σ τ).symm_apply_apply T.1)
  right_inv f := Subtype.ext <| funext fun i ↦ Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val (congrFun (congrArg Subtype.val
      ((doublePolybrickEquiv σ τ).apply_symm_apply
        ⟨fun j ↦ ⟨(f.1 j).1, (f.1 j).2.isTypeP⟩, f.2⟩)) i)

/-- **Theorem (`thm:E+inE`, sum expansion)**: over any commutative ring `R`,
`E^+_σ = ∑_{τ ∈ Typ(n)} (∑_{T ∈ pt_E^{doub}(σ, τ)} (-1)^{ℓ_1(T)}) • E_τ`. -/
theorem evalType_EPlusGen_eq_sum_eDouble_EGen (R : Type*) [CommRing R] {n : ℕ}
    (σ : PolyType n) :
    evalType (EPlusGen R) σ = ∑ τ : PolyType n,
      (∑ T : { T : DoublePolybrick σ τ // T.IsEDouble }, (-1 : R) ^ T.1.ell1) •
        evalType (EGen R) τ := by
  rw [evalType_prod_sum_adams (EPlusGen R) (EGen R)
    (fun _ (δ : { δ : PolyComp _ // δ.IsTypeE }) ↦ (-1 : R) ^ (δ.1.layer 1).length)
    (fun _ δ ↦ δ.1) (evalBlock_EPlusGen_eq_sum_typeE_EGen R) σ]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· • evalType (EGen R) τ) ?_
  rw [← Fintype.sum_equiv (eDoublePolybrickEquiv σ τ) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, DoublePolybrick.ell1_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Composition.length, PolyComp.layer_blocks, PolyComp.layerList_def, List.length_map]
  exact doubleRowEquiv_filter_one ⟨T.1.rows i, T.1.isDouble_sorted i, T.1.row_sum i⟩

/-- **Theorem (`thm:E+inE`)**: for `σ, τ ∈ Typ(n)` over a `ℚ`-algebra `R`, the coefficient of
`E_τ` in `E^+_σ` is `∑_{T ∈ pt_E^{doub}(σ, τ)} (-1)^{ℓ_1(T)}`. -/
theorem basisE_repr_EPlus (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (σ τ : PolyType n) :
    (basisE R n).repr (basisEPlus R n σ) τ =
      ∑ T : { T : DoublePolybrick σ τ // T.IsEDouble }, (-1 : R) ^ T.1.ell1 := by
  refine basis_repr_eq_of_eq_sum (basisE R n) (basisEPlus R n σ)
    (fun τ' ↦ ∑ T : { T : DoublePolybrick σ τ' // T.IsEDouble }, (-1 : R) ^ T.1.ell1) ?_ τ
  rw [basisEPlus_apply, evalType_EPlusGen_eq_sum_eDouble_EGen R σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [basisE_apply]

/-- **Theorem (`E^+` in `H`, sum expansion)**: over any commutative ring `R`,
`E^+_σ = ∑_{τ ∈ Typ(n)} (∑_{T ∈ pt_H^{doub}(σ, τ)} (-1)^{ℓ_2(T)}) • H_τ`. -/
theorem evalType_EPlusGen_eq_sum_hDouble_HGen (R : Type*) [CommRing R] {n : ℕ}
    (σ : PolyType n) :
    evalType (EPlusGen R) σ = ∑ τ : PolyType n,
      (∑ T : { T : DoublePolybrick σ τ // T.IsHDouble }, (-1 : R) ^ T.1.ell2) •
        evalType (HGen R) τ := by
  rw [evalType_prod_sum_adams (EPlusGen R) (HGen R)
    (fun _ (δ : { δ : PolyComp _ // δ.IsTypeH }) ↦ (-1 : R) ^ (δ.1.layer 2).length)
    (fun _ δ ↦ δ.1) (evalBlock_EPlusGen_eq_sum_typeH_HGen R) σ]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· • evalType (HGen R) τ) ?_
  rw [← Fintype.sum_equiv (hDoublePolybrickEquiv σ τ) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, DoublePolybrick.ell2_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Composition.length, PolyComp.layer_blocks, PolyComp.layerList_def, List.length_map]
  exact doubleRowEquiv_filter_two ⟨T.1.rows i, T.1.isDouble_sorted i, T.1.row_sum i⟩

/-- **Theorem (`E^+` in `H`)**: for `σ, τ ∈ Typ(n)` over a `ℚ`-algebra `R`, the coefficient of
`H_τ` in `E^+_σ` is `∑_{T ∈ pt_H^{doub}(σ, τ)} (-1)^{ℓ_2(T)}`. -/
theorem basisH_repr_EPlus (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (σ τ : PolyType n) :
    (basisH R n).repr (basisEPlus R n σ) τ =
      ∑ T : { T : DoublePolybrick σ τ // T.IsHDouble }, (-1 : R) ^ T.1.ell2 := by
  refine basis_repr_eq_of_eq_sum (basisH R n) (basisEPlus R n σ)
    (fun τ' ↦ ∑ T : { T : DoublePolybrick σ τ' // T.IsHDouble }, (-1 : R) ^ T.1.ell2) ?_ τ
  rw [basisEPlus_apply, evalType_EPlusGen_eq_sum_hDouble_HGen R σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [basisH_apply]

/-! ### 2. Ordered Double Polybrick Theorem (`thm:E+inP`) -/

private abbrev DoublePartIdx (d : ℕ) : Type :=
  Σ k : Fin (d / 2 + 1), Nat.Partition (d - 2 * k.1) × Nat.Partition k.1

private def doublePartComp (d : ℕ) (p : DoublePartIdx d) : PolyComp d :=
  mulPolyComp (by have := p.1.isLt; simp; omega :
    (d - 2 * p.1.1) + ((2 : ℕ+) : ℕ) * p.1.1 = d)
    (polyTypeOfPartition p.2.1).toPolyComp ((polyTypeOfPartition p.2.2).toPolyComp.adams 2)

private def doublePartRowBlocks {d : ℕ} (p : DoublePartIdx d) (r : ℕ+) : Multiset PolyBlock :=
  pmapPartitionBlocks p.2.1 r + pmapPartitionBlocks p.2.2 (2 * r)

private theorem pnat_ne_two_mul (r : ℕ+) : r ≠ 2 * r := fun h ↦ by
  have hv := congrArg PNat.val h
  have hp := r.pos
  simp only [PNat.mul_coe, PNat.val_ofNat] at hv
  omega

private theorem doublePartComp_adams_blocks_coe {d : ℕ} (p : DoublePartIdx d) (r : ℕ+) :
    (((doublePartComp d p).adams r).blocks : Multiset PolyBlock) = doublePartRowBlocks p r := by
  dsimp only [doublePartComp, doublePartRowBlocks]
  rw [PolyComp.adams_blocks, ← Multiset.map_coe, mulPolyComp_blocks_coe, Multiset.map_add,
    Multiset.map_coe, ← PolyComp.adams_blocks, polyTypeOfPartition_adams_blocks_coe]
  congr 1
  have hadams2 : (((polyTypeOfPartition p.2.2).toPolyComp.adams 2).adams r).blocks =
      ((polyTypeOfPartition p.2.2).toPolyComp.adams (2 * r)).blocks := by
    rw [PolyComp.adams_blocks, PolyComp.adams_blocks, PolyComp.adams_blocks, List.map_map]
    refine List.map_congr_left fun b _ ↦ ?_
    dsimp only [Function.comp_apply]
    exact PolyBlock.ext rfl (by rw [← mul_assoc, mul_comm r 2])
  rw [Multiset.map_coe, ← PolyComp.adams_blocks, hadams2, polyTypeOfPartition_adams_blocks_coe]

private theorem filter_doublePartRowBlocks_one {d : ℕ} (p : DoublePartIdx d) (r : ℕ+) :
    ((doublePartRowBlocks p r).filter (·.mult = r)).map (fun b : PolyBlock ↦ (b.deg : ℕ)) =
      p.2.1.parts := by
  have hr_ne := pnat_ne_two_mul r
  dsimp only [doublePartRowBlocks]
  rw [Multiset.filter_add,
    Multiset.filter_eq_self.mpr fun _ hb ↦ mem_pmapPartitionBlocks_mult hb,
    Multiset.filter_eq_nil.mpr fun _ hb hm ↦
      hr_ne (hm.symm.trans (mem_pmapPartitionBlocks_mult hb)),
    add_zero, pmapPartitionBlocks_def]
  have haux : ∀ (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x),
      (s.pmap (fun x hx ↦ (⟨⟨x, hx⟩, r⟩ : PolyBlock)) hs).map
        (fun b : PolyBlock ↦ (b.deg : ℕ)) = s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih => intro hs; simp [ih]
  exact haux p.2.1.parts _

private theorem filter_doublePartRowBlocks_two {d : ℕ} (p : DoublePartIdx d) (r : ℕ+) :
    ((doublePartRowBlocks p r).filter (·.mult = 2 * r)).map (fun b : PolyBlock ↦ (b.deg : ℕ)) =
      p.2.2.parts := by
  have hr_ne := pnat_ne_two_mul r
  dsimp only [doublePartRowBlocks]
  rw [Multiset.filter_add,
    Multiset.filter_eq_nil.mpr fun _ hb hm ↦
      hr_ne ((mem_pmapPartitionBlocks_mult hb).symm.trans hm),
    Multiset.filter_eq_self.mpr fun _ hb ↦ mem_pmapPartitionBlocks_mult hb,
    zero_add, pmapPartitionBlocks_def]
  have haux : ∀ (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x),
      (s.pmap (fun x hx ↦ (⟨⟨x, hx⟩, 2 * r⟩ : PolyBlock)) hs).map
        (fun b : PolyBlock ↦ (b.deg : ℕ)) = s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih => intro hs; simp [ih]
  exact haux p.2.2.parts _

private theorem doublePartRow_weighted_sum {d : ℕ} (p : DoublePartIdx d) (r : ℕ+) :
    ((doublePartRowBlocks p r).map fun b : PolyBlock ↦
        if b.mult = r then (b.deg : ℕ) else 2 * (b.deg : ℕ)).sum = d := by
  have hr_ne := pnat_ne_two_mul r
  dsimp only [doublePartRowBlocks]
  rw [Multiset.map_add, Multiset.sum_add]
  have h1 : ((pmapPartitionBlocks p.2.1 r).map fun b : PolyBlock ↦
      if b.mult = r then (b.deg : ℕ) else 2 * (b.deg : ℕ)) =
      (pmapPartitionBlocks p.2.1 r).map fun b : PolyBlock ↦ (b.deg : ℕ) :=
    Multiset.map_congr rfl fun b hb ↦ by simp [mem_pmapPartitionBlocks_mult hb]
  have h2 : ((pmapPartitionBlocks p.2.2 (2 * r)).map fun b : PolyBlock ↦
      if b.mult = r then (b.deg : ℕ) else 2 * (b.deg : ℕ)) =
      (pmapPartitionBlocks p.2.2 (2 * r)).map fun b : PolyBlock ↦ 2 * (b.deg : ℕ) :=
    Multiset.map_congr rfl fun b hb ↦ by
      simp [show b.mult ≠ r from fun h ↦ hr_ne (h.symm.trans (mem_pmapPartitionBlocks_mult hb))]
  have hdeg_sum : ∀ {m : ℕ} (μ : Nat.Partition m) (q : ℕ+),
      ((pmapPartitionBlocks μ q).map fun b : PolyBlock ↦ (b.deg : ℕ)).sum = m := fun μ q ↦ by
    rw [pmapPartitionBlocks_def]
    have haux : ∀ (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x),
        ((s.pmap (fun x hx ↦ (⟨⟨x, hx⟩, q⟩ : PolyBlock)) hs).map
          (fun b : PolyBlock ↦ (b.deg : ℕ))).sum = s.sum := by
      intro s; induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih => intro hs; simp [ih]
    exact (haux μ.parts _).trans μ.parts_sum
  rw [h1, hdeg_sum p.2.1 r, h2,
    show (fun b : PolyBlock ↦ 2 * (b.deg : ℕ)) = (2 * ·) ∘ (fun b : PolyBlock ↦ (b.deg : ℕ))
      from rfl,
    ← Multiset.map_map, Multiset.sum_map_mul_left, Multiset.map_id', hdeg_sum p.2.2 (2 * r)]
  have hk := p.1.isLt
  omega

private theorem row_list_split_sum {n : ℕ} {τ : PolyType n} (r : ℕ+)
    (l : List (Fin τ.toPolyComp.blocks.length))
    (hm : ∀ x ∈ l, τ.toPolyComp.blocks[x].mult = r ∨ τ.toPolyComp.blocks[x].mult = 2 * r) :
    ((l.filter fun x ↦ decide (τ.toPolyComp.blocks[x].mult = r)).map
        fun x ↦ (τ.toPolyComp.blocks[x].deg : ℕ)).sum +
      2 * ((l.filter fun x ↦ decide (τ.toPolyComp.blocks[x].mult = 2 * r)).map
        fun x ↦ (τ.toPolyComp.blocks[x].deg : ℕ)).sum =
      (l.map fun x ↦ if τ.toPolyComp.blocks[x].mult = r
        then (τ.toPolyComp.blocks[x].deg : ℕ)
        else 2 * (τ.toPolyComp.blocks[x].deg : ℕ)).sum := by
  have hr_ne := pnat_ne_two_mul r
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs := ih fun y hy ↦ hm y (List.mem_cons_of_mem x hy)
    rcases hm x List.mem_cons_self with h1 | h2
    · have hf1 : (x :: xs).filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = r)) =
          x :: xs.filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = r)) :=
        List.filter_cons_of_pos (decide_eq_true h1)
      have hf2 : (x :: xs).filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = 2 * r)) =
          xs.filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = 2 * r)) :=
        List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact h1 ▸ hr_ne)
      rw [hf1, hf2]
      simp only [List.map_cons, List.sum_cons, h1, ↓reduceIte]
      omega
    · have hf1 : (x :: xs).filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = r)) =
          xs.filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = r)) :=
        List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact h2 ▸ hr_ne.symm)
      have hf2 : (x :: xs).filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = 2 * r)) =
          x :: xs.filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = 2 * r)) :=
        List.filter_cons_of_pos (decide_eq_true h2)
      have hnot1 : τ.toPolyComp.blocks[x].mult ≠ r := fun h ↦ hr_ne (h.symm.trans h2)
      rw [hf1, hf2]
      simp only [List.map_cons, List.sum_cons, hnot1, ↓reduceIte]
      omega

private theorem row_list_to_doublePartRowBlocks {n : ℕ} {τ : PolyType n} (r : ℕ+)
    (l : List (Fin τ.toPolyComp.blocks.length))
    (hm : ∀ x ∈ l, τ.toPolyComp.blocks[x].mult = r ∨ τ.toPolyComp.blocks[x].mult = 2 * r)
    {m₁ m₂ : ℕ} (μ : Nat.Partition m₁) (ν : Nat.Partition m₂)
    (hμ : μ.parts = ↑((l.filter fun x ↦ decide (τ.toPolyComp.blocks[x].mult = r)).map
      fun x ↦ (τ.toPolyComp.blocks[x].deg : ℕ)))
    (hν : ν.parts = ↑((l.filter fun x ↦ decide (τ.toPolyComp.blocks[x].mult = 2 * r)).map
      fun x ↦ (τ.toPolyComp.blocks[x].deg : ℕ))) :
    (l.map (fun x ↦ τ.toPolyComp.blocks[x]) : Multiset PolyBlock) =
      pmapPartitionBlocks μ r + pmapPartitionBlocks ν (2 * r) := by
  have hr_ne := pnat_ne_two_mul r
  have hp1 : pmapPartitionBlocks μ r =
      (((l.filter fun x ↦ decide (τ.toPolyComp.blocks[x].mult = r)).map
        fun x ↦ τ.toPolyComp.blocks[x]) : Multiset PolyBlock) := by
    rw [pmapPartitionBlocks_def]
    have haux : ∀ (s : Multiset ℕ) (hs : ∀ d ∈ s, 0 < d),
        s = ↑((l.filter fun x ↦ decide (τ.toPolyComp.blocks[x].mult = r)).map
          fun x ↦ (τ.toPolyComp.blocks[x].deg : ℕ)) →
        s.pmap (fun d hd ↦ (⟨⟨d, hd⟩, r⟩ : PolyBlock)) hs =
          ↑((l.filter fun x ↦ decide (τ.toPolyComp.blocks[x].mult = r)).map
            fun x ↦ τ.toPolyComp.blocks[x]) := by
      rintro _ hs rfl
      refine (Multiset.coe_pmap (fun d hd ↦ (⟨⟨d, hd⟩, r⟩ : PolyBlock)) _
        (fun d hd ↦ hs d (Multiset.mem_coe.mpr hd))).trans ?_
      refine congrArg Multiset.ofList (List.ext_getElem (by simp) fun j _ hj2 ↦ ?_)
      have hj_flt : j < (l.filter fun x ↦ decide (τ.toPolyComp.blocks[x].mult = r)).length := by
        simpa using hj2
      simp only [List.getElem_pmap, List.getElem_map]
      have hmr : τ.toPolyComp.blocks[(l.filter _)[j]].mult = r :=
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hj_flt)).2
      exact PolyBlock.ext rfl hmr.symm
    exact haux _ _ hμ
  have hp2 : pmapPartitionBlocks ν (2 * r) =
      (((l.filter fun x ↦ decide (τ.toPolyComp.blocks[x].mult = 2 * r)).map
        fun x ↦ τ.toPolyComp.blocks[x]) : Multiset PolyBlock) := by
    rw [pmapPartitionBlocks_def]
    have haux : ∀ (s : Multiset ℕ) (hs : ∀ d ∈ s, 0 < d),
        s = ↑((l.filter fun x ↦ decide (τ.toPolyComp.blocks[x].mult = 2 * r)).map
          fun x ↦ (τ.toPolyComp.blocks[x].deg : ℕ)) →
        s.pmap (fun d hd ↦ (⟨⟨d, hd⟩, 2 * r⟩ : PolyBlock)) hs =
          ↑((l.filter fun x ↦ decide (τ.toPolyComp.blocks[x].mult = 2 * r)).map
            fun x ↦ τ.toPolyComp.blocks[x]) := by
      rintro _ hs rfl
      refine (Multiset.coe_pmap (fun d hd ↦ (⟨⟨d, hd⟩, 2 * r⟩ : PolyBlock)) _
        (fun d hd ↦ hs d (Multiset.mem_coe.mpr hd))).trans ?_
      refine congrArg Multiset.ofList (List.ext_getElem (by simp) fun j _ hj2 ↦ ?_)
      have hj_flt :
          j < (l.filter fun x ↦ decide (τ.toPolyComp.blocks[x].mult = 2 * r)).length := by
        simpa using hj2
      simp only [List.getElem_pmap, List.getElem_map]
      have hmr : τ.toPolyComp.blocks[(l.filter _)[j]].mult = 2 * r :=
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hj_flt)).2
      exact PolyBlock.ext rfl hmr.symm
    exact haux _ _ hν
  rw [hp1, hp2]
  clear hp1 hp2 hμ hν μ ν m₁ m₂
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs := ih fun y hy ↦ hm y (List.mem_cons_of_mem x hy)
    rcases hm x List.mem_cons_self with h1 | h2
    · have hf1 : (x :: xs).filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = r)) =
          x :: xs.filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = r)) :=
        List.filter_cons_of_pos (decide_eq_true h1)
      have hf2 : (x :: xs).filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = 2 * r)) =
          xs.filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = 2 * r)) :=
        List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact h1 ▸ hr_ne)
      rw [hf1, hf2, List.map_cons, List.map_cons, ← Multiset.cons_coe, ← Multiset.cons_coe,
        hxs, Multiset.cons_add]
    · have hf1 : (x :: xs).filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = r)) =
          xs.filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = r)) :=
        List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact h2 ▸ hr_ne.symm)
      have hf2 : (x :: xs).filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = 2 * r)) =
          x :: xs.filter (fun y ↦ decide (τ.toPolyComp.blocks[y].mult = 2 * r)) :=
        List.filter_cons_of_pos (decide_eq_true h2)
      rw [hf1, hf2, List.map_cons, List.map_cons, ← Multiset.cons_coe, ← Multiset.cons_coe,
        hxs, ← Multiset.singleton_add, ← Multiset.singleton_add, add_left_comm]

private def orderedDoubleRowPart {n : ℕ} {σ τ : PolyType n} (T : OrderedDoublePolybrick σ τ)
    (i : Fin σ.toPolyComp.blocks.length) : DoublePartIdx (σ.toPolyComp.blocks[i].deg : ℕ) :=
  let r := σ.toPolyComp.blocks[i].mult
  let d := (σ.toPolyComp.blocks[i].deg : ℕ)
  let l1 := ((T.rows i).filter fun l ↦ decide (τ.toPolyComp.blocks[l].mult = r)).map
    fun l ↦ (τ.toPolyComp.blocks[l].deg : ℕ)
  let l2 := ((T.rows i).filter fun l ↦ decide (τ.toPolyComp.blocks[l].mult = 2 * r)).map
    fun l ↦ (τ.toPolyComp.blocks[l].deg : ℕ)
  have hsplit : l1.sum + 2 * l2.sum = d :=
    (row_list_split_sum r (T.rows i) (T.row_mult i)).trans (T.row_sum i)
  ⟨⟨l2.sum, by omega⟩,
    Nat.Partition.ofComposition (d - 2 * l2.sum)
      { blocks := l1
        blocks_pos := fun hx ↦ by
          rcases List.mem_map.mp hx with ⟨l, _, rfl⟩; exact τ.toPolyComp.blocks[l].deg.pos
        blocks_sum := by omega },
    Nat.Partition.ofComposition l2.sum
      { blocks := l2
        blocks_pos := fun hx ↦ by
          rcases List.mem_map.mp hx with ⟨l, _, rfl⟩; exact τ.toPolyComp.blocks[l].deg.pos
        blocks_sum := rfl }⟩

private theorem orderedDouble_psort_iff {n : ℕ} (σ τ : PolyType n)
    (p : (i : Fin σ.toPolyComp.blocks.length) → DoublePartIdx (σ.toPolyComp.blocks[i].deg : ℕ)) :
    psort (concatRowComps σ fun i ↦ doublePartComp _ (p i)) = τ ↔
      (∑ i : Fin σ.toPolyComp.blocks.length,
        doublePartRowBlocks (p i) σ.toPolyComp.blocks[i].mult) =
        (τ.toPolyComp.blocks : Multiset PolyBlock) := by
  rw [psort_concatRowComps_eq_iff]
  simp_rw [doublePartComp_adams_blocks_coe]

private theorem doublePartIdx_ext {d : ℕ} {p q : DoublePartIdx d}
    (h1 : p.2.1.parts = q.2.1.parts) (h2 : p.2.2.parts = q.2.2.parts) : p = q := by
  rcases p with ⟨⟨k₁, hk₁⟩, μ₁, ν₁⟩
  rcases q with ⟨⟨k₂, hk₂⟩, μ₂, ν₂⟩
  dsimp only at h1 h2
  have hk : k₁ = k₂ := ν₁.parts_sum.symm.trans ((congrArg Multiset.sum h2).trans ν₂.parts_sum)
  subst hk
  rw [Nat.Partition.ext h1, Nat.Partition.ext h2]

private def orderedDoubleSigmaEquiv {n : ℕ} (σ τ : PolyType n) :
    OrderedDoublePolybrick σ τ ≃
      Σ p : { p : (i : Fin σ.toPolyComp.blocks.length) →
          DoublePartIdx (σ.toPolyComp.blocks[i].deg : ℕ) //
          psort (concatRowComps σ fun i ↦ doublePartComp _ (p i)) = τ },
        { a : Fin τ.toPolyComp.blocks.length → Fin σ.toPolyComp.blocks.length //
          ∀ i, (Finset.univ.filter (a · = i)).val.map (fun l ↦ τ.toPolyComp.blocks[l]) =
            doublePartRowBlocks (p.1 i) σ.toPolyComp.blocks[i].mult } where
  toFun T :=
    have hrow : ∀ i : Fin σ.toPolyComp.blocks.length,
        (Finset.univ.filter ((OrderedDoublePolybrick.assignEquiv σ τ T).1 · = i)).val.map
          (fun l ↦ τ.toPolyComp.blocks[l]) =
          doublePartRowBlocks (orderedDoubleRowPart T i) σ.toPolyComp.blocks[i].mult := fun i ↦ by
      rw [T.filter_assignEquiv_val i, Multiset.map_coe]
      exact row_list_to_doublePartRowBlocks σ.toPolyComp.blocks[i].mult (T.rows i)
        (T.row_mult i) (orderedDoubleRowPart T i).2.1 (orderedDoubleRowPart T i).2.2
        (Nat.Partition.ofComposition_parts _ _) (Nat.Partition.ofComposition_parts _ _)
    ⟨⟨orderedDoubleRowPart T, (orderedDouble_psort_iff σ τ _).mpr <| by
        simp_rw [← hrow]
        rw [Finset.sum_eq_multiset_sum]
        have hpart : (Finset.univ.val.bind fun i : Fin σ.toPolyComp.blocks.length ↦
            (Finset.univ.filter ((OrderedDoublePolybrick.assignEquiv σ τ T).1 · = i)).val.map
              (fun l ↦ τ.toPolyComp.blocks[l])) =
            (Finset.univ.val.map fun l : Fin τ.toPolyComp.blocks.length ↦
              τ.toPolyComp.blocks[l]) := by
          refine Multiset.ext.mpr fun b ↦ ?_
          rw [Multiset.count_bind, ← Finset.sum_eq_multiset_sum, Multiset.count_map]
          simp_rw [Multiset.count_map]
          change (∑ i : Fin σ.toPolyComp.blocks.length,
            ((Finset.univ.filter ((OrderedDoublePolybrick.assignEquiv σ τ T).1 · = i)).filter
              (fun l ↦ b = τ.toPolyComp.blocks[l])).card) =
            (Finset.univ.filter (fun l : Fin τ.toPolyComp.blocks.length ↦
              b = τ.toPolyComp.blocks[l])).card
          rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun l hli hlj ↦
            hij (((Finset.mem_filter.mp (Finset.mem_filter.mp hli).1).2).symm.trans
              (Finset.mem_filter.mp (Finset.mem_filter.mp hlj).1).2))]
          congr 1; ext l; simp
        refine hpart.trans ?_
        have huniv : (Finset.univ.val : Multiset (Fin τ.toPolyComp.blocks.length)) =
            ↑(List.finRange τ.toPolyComp.blocks.length) := by ext l; simp [Fin.univ_def]
        rw [huniv, Multiset.map_coe]
        exact congrArg Multiset.ofList (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)⟩,
      ⟨(OrderedDoublePolybrick.assignEquiv σ τ T).1, hrow⟩⟩
  invFun q :=
    (OrderedDoublePolybrick.assignEquiv σ τ).symm ⟨q.2.1,
      ⟨fun l ↦ by
        have hmem : τ.toPolyComp.blocks[l] ∈
            doublePartRowBlocks (q.1.1 (q.2.1 l)) σ.toPolyComp.blocks[q.2.1 l].mult := by
          rw [← q.2.2 (q.2.1 l)]
          exact Multiset.mem_map_of_mem _ (by simp)
        rcases Multiset.mem_add.mp hmem with h1 | h2
        · exact Or.inl (mem_pmapPartitionBlocks_mult h1)
        · exact Or.inr (mem_pmapPartitionBlocks_mult h2),
       fun i ↦ by
        rw [Finset.sum_eq_multiset_sum,
          show (fun l : Fin τ.toPolyComp.blocks.length ↦
            if τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[i].mult
            then (τ.toPolyComp.blocks[l].deg : ℕ)
            else 2 * (τ.toPolyComp.blocks[l].deg : ℕ)) =
            (fun b : PolyBlock ↦ if b.mult = σ.toPolyComp.blocks[i].mult
              then (b.deg : ℕ) else 2 * (b.deg : ℕ)) ∘ (fun l ↦ τ.toPolyComp.blocks[l]) from rfl,
          ← Multiset.map_map, q.2.2 i, doublePartRow_weighted_sum]⟩⟩
  left_inv T := (OrderedDoublePolybrick.assignEquiv σ τ).symm_apply_apply T
  right_inv q := by
    rcases q with ⟨⟨p, hp⟩, ⟨a, ha⟩⟩
    have ha_prop : (∀ l, τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[a l].mult ∨
          τ.toPolyComp.blocks[l].mult = 2 * σ.toPolyComp.blocks[a l].mult) ∧
        (∀ i, (∑ l ∈ Finset.univ.filter (a · = i),
          if τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[i].mult
          then (τ.toPolyComp.blocks[l].deg : ℕ)
          else 2 * (τ.toPolyComp.blocks[l].deg : ℕ)) =
          (σ.toPolyComp.blocks[i].deg : ℕ)) :=
      ⟨fun l ↦ by
        have hmem : τ.toPolyComp.blocks[l] ∈
            doublePartRowBlocks (p (a l)) σ.toPolyComp.blocks[a l].mult := by
          rw [← ha (a l)]
          exact Multiset.mem_map_of_mem _ (by simp)
        rcases Multiset.mem_add.mp hmem with h1 | h2
        · exact Or.inl (mem_pmapPartitionBlocks_mult h1)
        · exact Or.inr (mem_pmapPartitionBlocks_mult h2),
       fun i ↦ by
        rw [Finset.sum_eq_multiset_sum,
          show (fun l : Fin τ.toPolyComp.blocks.length ↦
            if τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[i].mult
            then (τ.toPolyComp.blocks[l].deg : ℕ)
            else 2 * (τ.toPolyComp.blocks[l].deg : ℕ)) =
            (fun b : PolyBlock ↦ if b.mult = σ.toPolyComp.blocks[i].mult
              then (b.deg : ℕ) else 2 * (b.deg : ℕ)) ∘ (fun l ↦ τ.toPolyComp.blocks[l]) from rfl,
          ← Multiset.map_map, ha i, doublePartRow_weighted_sum]⟩
    let T := (OrderedDoublePolybrick.assignEquiv σ τ).symm ⟨a, ha_prop⟩
    have haT : (OrderedDoublePolybrick.assignEquiv σ τ T).1 = a :=
      congrArg Subtype.val ((OrderedDoublePolybrick.assignEquiv σ τ).apply_symm_apply ⟨a, ha_prop⟩)
    have hp_eq : orderedDoubleRowPart T = p := funext fun i ↦ by
      have hmT :
          ((T.rows i : Multiset (Fin τ.toPolyComp.blocks.length)).map
            fun l ↦ τ.toPolyComp.blocks[l]) =
          doublePartRowBlocks (p i) σ.toPolyComp.blocks[i].mult := by
        rw [← T.filter_assignEquiv_val i, haT, ha i]
      refine doublePartIdx_ext ?_ ?_
      · rw [show (orderedDoubleRowPart T i).2.1.parts = _ from
          Nat.Partition.ofComposition_parts _ _]
        rw [← filter_doublePartRowBlocks_one (p i) σ.toPolyComp.blocks[i].mult, ← hmT,
          Multiset.map_coe, Multiset.filter_coe, Multiset.map_coe, List.filter_map, List.map_map]
        rfl
      · rw [show (orderedDoubleRowPart T i).2.2.parts = _ from
          Nat.Partition.ofComposition_parts _ _]
        rw [← filter_doublePartRowBlocks_two (p i) σ.toPolyComp.blocks[i].mult, ← hmT,
          Multiset.map_coe, Multiset.filter_coe, Multiset.map_coe, List.filter_map, List.map_map]
        rfl
    refine Sigma.ext (Subtype.ext hp_eq) ?_
    refine (Subtype.heq_iff_coe_eq (fun _ ↦ ?_)).mpr haT
    change (∀ i, _ = doublePartRowBlocks (orderedDoubleRowPart T i) _) ↔ _
    rw [hp_eq]

private theorem orderedDouble_ell2_eq {n : ℕ} {σ τ : PolyType n} (T : OrderedDoublePolybrick σ τ) :
    T.ell2 = ∑ i : Fin σ.toPolyComp.blocks.length,
      ((orderedDoubleRowPart T i).2.2).parts.card := by
  rw [OrderedDoublePolybrick.ell2_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ((orderedDoubleRowPart T i).2.2).parts = _ from Nat.Partition.ofComposition_parts _ _]
  simp

/-- **Theorem (`thm:E+inP`, sum expansion)**: over any `ℚ`-algebra `R`,
`E^+_σ = ∑_{τ ∈ Typ(n)} (∑_{T ∈ pt^{odoub}(σ, τ)} (-1)^{ℓ_2(T)} / z^⊗_τ) • P_τ`. -/
theorem evalType_EPlusGen_eq_sum_orderedDoublePolybrick_PGen (R : Type*) [CommRing R]
    [Algebra ℚ R] {n : ℕ} (σ : PolyType n) :
    evalType (EPlusGen R) σ = ∑ τ : PolyType n,
      (∑ T : OrderedDoublePolybrick σ τ,
        (-1 : R) ^ T.ell2 * algebraMap ℚ R ((zTensor τ : ℚ)⁻¹)) • evalType (PGen R) τ := by
  have hblock := evalBlock_eq_sum_of_sum_mul_adamsTwo (EPlusGen R) (HGen R) (EGen R) (PGen R)
    (fun _ (μ : Nat.Partition _) ↦ algebraMap ℚ R ((TauCeti.zPart μ : ℚ)⁻¹))
    (fun _ μ ↦ polyTypeOfPartition μ)
    (fun _ (ν : Nat.Partition _) ↦
      (-1 : R) ^ ν.parts.card * algebraMap ℚ R ((TauCeti.zPart ν : ℚ)⁻¹))
    (fun _ ν ↦ polyTypeOfPartition ν)
    (EPlusGen_eq_sum_HGen_mul_adams_EGen R)
    (HGen_eq_sum_partition_PGen R) (EGen_eq_sum_partition_PGen R)
  rw [evalType_prod_sum_adams (EPlusGen R) (PGen R)
    (fun _ (p : DoublePartIdx _) ↦
      algebraMap ℚ R ((TauCeti.zPart p.2.1 : ℚ)⁻¹) *
        ((-1 : R) ^ p.2.2.parts.card * algebraMap ℚ R ((TauCeti.zPart p.2.2 : ℚ)⁻¹)))
    doublePartComp hblock σ]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· • evalType (PGen R) τ) ?_
  symm
  rw [Fintype.sum_equiv (orderedDoubleSigmaEquiv σ τ) _
    (fun q ↦ (-1 : R) ^ (∑ i : Fin σ.toPolyComp.blocks.length, ((q.1.1 i).2.2).parts.card) *
      algebraMap ℚ R ((zTensor τ : ℚ)⁻¹))
    (fun T ↦ by rw [orderedDouble_ell2_eq T]; rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hM : (∑ i : Fin σ.toPolyComp.blocks.length,
      doublePartRowBlocks (p.1 i) σ.toPolyComp.blocks[i].mult) =
      (τ.toPolyComp.blocks : Multiset PolyBlock) := (orderedDouble_psort_iff σ τ p.1).mp p.2
  have hprodZ := prod_inv_multisetBlockZ_eq τ
    (fun i ↦ doublePartRowBlocks (p.1 i) σ.toPolyComp.blocks[i].mult) hM
  simp_rw [doublePartRowBlocks, multisetBlockZ_pmapPartitionBlocks_add, Nat.cast_mul, mul_inv]
    at hprodZ
  have hcast :
      (Fintype.card { a : Fin τ.toPolyComp.blocks.length → Fin σ.toPolyComp.blocks.length //
        ∀ i, (Finset.univ.filter (a · = i)).val.map (fun l ↦ τ.toPolyComp.blocks[l]) =
          doublePartRowBlocks (p.1 i) σ.toPolyComp.blocks[i].mult } : R) *
        ((-1 : R) ^ (∑ i : Fin σ.toPolyComp.blocks.length, ((p.1 i).2.2).parts.card) *
          algebraMap ℚ R ((zTensor τ : ℚ)⁻¹)) =
      (-1 : R) ^ (∑ i : Fin σ.toPolyComp.blocks.length, ((p.1 i).2.2).parts.card) *
        algebraMap ℚ R (∏ i : Fin σ.toPolyComp.blocks.length,
          ((TauCeti.zPart (p.1 i).2.1 : ℚ)⁻¹ * (TauCeti.zPart (p.1 i).2.2 : ℚ)⁻¹)) := by
    dsimp only [doublePartRowBlocks]
    rw [hprodZ, map_mul, map_natCast, mul_left_comm]
  rw [hcast, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_mul]
  ring

/-- **Theorem (`thm:E+inP`)**: for `σ, τ ∈ Typ(n)` over a `ℚ`-algebra `R`, the coefficient of
`P_τ` in `E^+_σ` is `∑_{T ∈ pt^{odoub}(σ, τ)} (-1)^{ℓ_2(T)} / z^⊗_τ`. -/
theorem basisP_repr_EPlus (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (σ τ : PolyType n) :
    (basisP R n).repr (basisEPlus R n σ) τ =
      ∑ T : OrderedDoublePolybrick σ τ,
        (-1 : R) ^ T.ell2 * algebraMap ℚ R ((zTensor τ : ℚ)⁻¹) := by
  refine basis_repr_eq_of_eq_sum (basisP R n) (basisEPlus R n σ)
    (fun τ' ↦ ∑ T : OrderedDoublePolybrick σ τ',
      (-1 : R) ^ T.ell2 * algebraMap ℚ R ((zTensor τ' : ℚ)⁻¹)) ?_ τ
  rw [basisEPlus_apply, evalType_EPlusGen_eq_sum_orderedDoublePolybrick_PGen R σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [basisP_apply]

end Papers.arxiv_2510_12723

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "A study of a family of
   self-referential sequences", arXiv:2506.18103 (v2), https://arxiv.org/abs/2506.18103.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2506_18103.VanishingDiscriminant

/-!
# Outward Square Spiral on $\mathbb{Z}^2$ and Vertex Minimality (`fig:spiral`)

Formalizes the combinatorial interpretation of Theorem 5.2 (`thm:thumbtacks`) and Figure 2
(`fig:spiral`) from Benoit Cloitre, *A study of a family of self-referential sequences*
(`arXiv:2506.18103v2`):
- `gridUnionVertices`: total grid vertices occupied by a collection of unit squares
  $[i, i+1] \times [j, j+1]$ indexed by their bottom-left corners $(i, j) \in \mathbb{Z}^2$,
- `spiralSquares`: the outward counterclockwise spiral placement of $n$ unit squares starting from
  $(0, 0)$ (reproducing Figure 2 for $n = 1, 2, 3, 4$),
- `spiral_gridUnionVertices_card`: $|V(\mathrm{spiralSquares}\; n)| = S(4, 1, 2)(n)$ for $n \ge 1$,
- `spiral_vertex_minimality`: every $n$-element set $S \subset \mathbb{Z}^2$ of unit squares
  spans at least $S(4, 1, 2)(n)$ vertices.
-/

public section

namespace Papers.arxiv_2506_18103

/-- The four integer corner vertices of the unit square $[p_1, p_1 + 1] \times [p_2, p_2 + 1]$. -/
@[expose] def squareVertices (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1, p.2), (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)}

/-- The total vertex set spanned by a finite collection `S` of unit squares on $\mathbb{Z}^2$. -/
@[expose] def gridUnionVertices (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.biUnion squareVertices

@[simp]
theorem mem_gridUnionVertices_iff {S : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ gridUnionVertices S ↔ ∃ p ∈ S,
      v = (p.1, p.2) ∨ v = (p.1 + 1, p.2) ∨ v = (p.1, p.2 + 1) ∨ v = (p.1 + 1, p.2 + 1) := by
  simp [gridUnionVertices, squareVertices]

section PrivateHelpers

private theorem card_union_add_one_ge {T : Finset ℤ} (hT : T.Nonempty) :
    T.card + 1 ≤ (T ∪ T.image (· + 1)).card := by
  let M := T.max' hT
  have hM : M ∈ T := Finset.max'_mem T hT
  have hM1_not : M + 1 ∉ T := fun h ↦ by
    have := Finset.le_max' T (M + 1) h
    omega
  have hM1_img : M + 1 ∈ T.image (· + 1) := Finset.mem_image.mpr ⟨M, hM, rfl⟩
  have hsub : insert (M + 1) T ⊆ T ∪ T.image (· + 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact Finset.mem_union_right _ hM1_img
    · exact Finset.mem_union_left _ hxT
  calc T.card + 1 = (insert (M + 1) T).card := (Finset.card_insert_of_notMem hM1_not).symm
    _ ≤ (T ∪ T.image (· + 1)).card := Finset.card_le_card hsub

private theorem gridUnionVertices_eq_add_row_col (S : Finset (ℤ × ℤ)) :
    let A := S ∪ S.image (fun p ↦ (p.1 + 1, p.2))
    gridUnionVertices S = A ∪ A.image (fun p ↦ (p.1, p.2 + 1)) := by
  intro A
  ext v
  simp only [mem_gridUnionVertices_iff, Finset.mem_union, Finset.mem_image, A]
  constructor
  · rintro ⟨p, hp, rfl | rfl | rfl | rfl⟩
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
    · exact Or.inr ⟨p, Or.inl hp, rfl⟩
    · exact Or.inr ⟨(p.1 + 1, p.2), Or.inr ⟨p, hp, rfl⟩, rfl⟩
  · rintro ((hv | ⟨p, hp, rfl⟩) | ⟨q, (hq | ⟨p, hp, rfl⟩), rfl⟩)
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr (Or.inl rfl)⟩
    · exact ⟨q, hq, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨p, hp, Or.inr (Or.inr (Or.inr rfl))⟩

private theorem card_gridUnionVertices_ge_add_proj {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) :
    S.card + (S.image Prod.fst).card + (S.image Prod.snd).card + 1 ≤
      (gridUnionVertices S).card := by
  let X := S.image Prod.fst
  let Y := S.image Prod.snd
  let A := S ∪ S.image (fun p ↦ (p.1 + 1, p.2))
  have hV_eq : gridUnionVertices S = A ∪ A.image (fun p ↦ (p.1, p.2 + 1)) :=
    gridUnionVertices_eq_add_row_col S
  have hA_card : S.card + Y.card ≤ A.card := by
    let rowS (y : ℤ) : Finset ℤ := (S.filter fun p ↦ p.2 = y).image Prod.fst
    let rowA (y : ℤ) : Finset ℤ := (A.filter fun p ↦ p.2 = y).image Prod.fst
    have hS_eq : S.card = ∑ y ∈ Y, (rowS y).card := by
      have hfib : S.card = ∑ y ∈ Y, (S.filter fun p ↦ p.2 = y).card :=
        Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
          (fun p hp ↦ Finset.mem_image_of_mem _ hp)
      rw [hfib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.card_image_of_injOn]
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext hpq (hp.2.trans hq.2.symm)
    have hA_eq : A.card = ∑ y ∈ Y, (rowA y).card := by
      have hYA : A.image Prod.snd = Y := by
        ext y
        simp only [Finset.mem_image, Prod.exists, A, Y, Finset.mem_union]
        constructor
        · rintro ⟨a, b, (hab | ⟨c, d, hcd, hcd_eq⟩), rfl⟩
          · exact ⟨a, b, hab, rfl⟩
          · have : d = b := (Prod.ext_iff.mp hcd_eq).2
            exact ⟨c, d, hcd, this⟩
        · rintro ⟨a, b, hab, rfl⟩
          exact ⟨a, b, Or.inl hab, rfl⟩
      have hfib : A.card = ∑ y ∈ Y, (A.filter fun p ↦ p.2 = y).card :=
        Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
          (fun p hp ↦ hYA ▸ Finset.mem_image_of_mem _ hp)
      rw [hfib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.card_image_of_injOn]
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext hpq (hp.2.trans hq.2.symm)
    have hrow_eq : ∀ y ∈ Y, rowA y = rowS y ∪ (rowS y).image (· + 1) := by
      intro y _
      ext x
      simp only [rowA, rowS, Finset.mem_image, Finset.mem_filter, Prod.exists,
        Finset.mem_union, A]
      constructor
      · rintro ⟨a, b, ⟨(hab | ⟨c, d, hcd, hcd_eq⟩), rfl⟩, rfl⟩
        · exact Or.inl ⟨a, b, ⟨hab, rfl⟩, rfl⟩
        · have heq := Prod.ext_iff.mp hcd_eq
          exact Or.inr ⟨c, ⟨c, d, ⟨hcd, heq.2⟩, rfl⟩, heq.1⟩
      · rintro (⟨a, b, ⟨hab, rfl⟩, rfl⟩ | ⟨u, ⟨a, b, ⟨hab, rfl⟩, rfl⟩, rfl⟩)
        · exact ⟨a, b, ⟨Or.inl hab, rfl⟩, rfl⟩
        · exact ⟨a + 1, b, ⟨Or.inr ⟨a, b, hab, rfl⟩, rfl⟩, rfl⟩
    rw [hS_eq, hA_eq]
    calc ∑ y ∈ Y, (rowS y).card + Y.card
        = ∑ y ∈ Y, ((rowS y).card + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ y ∈ Y, (rowA y).card := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            rw [hrow_eq y hy]
            obtain ⟨p, hpS, hpy⟩ := Finset.mem_image.mp hy
            exact card_union_add_one_ge ⟨p.1, Finset.mem_image.mpr
              ⟨p, Finset.mem_filter.mpr ⟨hpS, hpy⟩, rfl⟩⟩
  let XA := A.image Prod.fst
  have hXA_eq : XA = X ∪ X.image (· + 1) := by
    ext x
    simp only [XA, X, Finset.mem_image, Finset.mem_union, Prod.exists, A]
    constructor
    · rintro ⟨a, b, (hab | ⟨c, d, hcd, hcd_eq⟩), rfl⟩
      · exact Or.inl ⟨a, b, hab, rfl⟩
      · exact Or.inr ⟨c, ⟨c, d, hcd, rfl⟩, (Prod.ext_iff.mp hcd_eq).1⟩
    · rintro (⟨a, b, hab, rfl⟩ | ⟨u, ⟨a, b, hab, rfl⟩, rfl⟩)
      · exact ⟨a, b, Or.inl hab, rfl⟩
      · exact ⟨a + 1, b, Or.inr ⟨a, b, hab, rfl⟩, rfl⟩
  have hXA_card : X.card + 1 ≤ XA.card := by
    rw [hXA_eq]
    exact card_union_add_one_ge (hS.image Prod.fst)
  have hV_card : A.card + XA.card ≤ (gridUnionVertices S).card := by
    let colA (x : ℤ) : Finset ℤ := (A.filter fun p ↦ p.1 = x).image Prod.snd
    let colV (x : ℤ) : Finset ℤ := ((gridUnionVertices S).filter fun p ↦ p.1 = x).image Prod.snd
    have hA_eq : A.card = ∑ x ∈ XA, (colA x).card := by
      have hfib : A.card = ∑ x ∈ XA, (A.filter fun p ↦ p.1 = x).card :=
        Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (fun p hp ↦ Finset.mem_image_of_mem _ hp)
      rw [hfib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_image_of_injOn]
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) hpq
    have hV_eq' : (gridUnionVertices S).card = ∑ x ∈ XA, (colV x).card := by
      have hXV : (gridUnionVertices S).image Prod.fst = XA := by
        rw [hV_eq]
        ext x
        simp only [Finset.mem_image, Finset.mem_union, Prod.exists, XA]
        constructor
        · rintro ⟨a, b, (hab | ⟨c, d, hcd, hcd_eq⟩), rfl⟩
          · exact ⟨a, b, hab, rfl⟩
          · exact ⟨c, d, hcd, (Prod.ext_iff.mp hcd_eq).1⟩
        · rintro ⟨a, b, hab, rfl⟩
          exact ⟨a, b, Or.inl hab, rfl⟩
      have hfib : (gridUnionVertices S).card =
          ∑ x ∈ XA, ((gridUnionVertices S).filter fun p ↦ p.1 = x).card :=
        Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (fun p hp ↦ hXV ▸ Finset.mem_image_of_mem _ hp)
      rw [hfib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_image_of_injOn]
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) hpq
    have hcol_eq : ∀ x ∈ XA, colV x = colA x ∪ (colA x).image (· + 1) := by
      intro x _
      dsimp only [colV, colA]
      rw [hV_eq]
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Prod.exists, Finset.mem_union]
      constructor
      · rintro ⟨a, b, ⟨(hab | ⟨c, d, hcd, hcd_eq⟩), rfl⟩, rfl⟩
        · exact Or.inl ⟨a, b, ⟨hab, rfl⟩, rfl⟩
        · have heq := Prod.ext_iff.mp hcd_eq
          exact Or.inr ⟨d, ⟨c, d, ⟨hcd, heq.1⟩, rfl⟩, heq.2⟩
      · rintro (⟨a, b, ⟨hab, rfl⟩, rfl⟩ | ⟨u, ⟨a, b, ⟨hab, rfl⟩, rfl⟩, rfl⟩)
        · exact ⟨a, b, ⟨Or.inl hab, rfl⟩, rfl⟩
        · exact ⟨a, b + 1, ⟨Or.inr ⟨a, b, hab, rfl⟩, rfl⟩, rfl⟩
    rw [hA_eq, hV_eq']
    calc ∑ x ∈ XA, (colA x).card + XA.card
        = ∑ x ∈ XA, ((colA x).card + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ x ∈ XA, (colV x).card := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rw [hcol_eq x hx]
            obtain ⟨p, hpA, hpx⟩ := Finset.mem_image.mp hx
            exact card_union_add_one_ge ⟨p.2, Finset.mem_image.mpr
              ⟨p, Finset.mem_filter.mpr ⟨hpA, hpx⟩, rfl⟩⟩
  change S.card + X.card + Y.card + 1 ≤ (gridUnionVertices S).card
  omega

private theorem sq_mod_four_le_one' (m : ℕ) : m ^ 2 % 4 ≤ 1 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega

private theorem exists_quarter_sq_interval' {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ^ 2 / 4 + 1 ≤ n ∧ n < (m + 1) ^ 2 / 4 + 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, le_rfl, by norm_num, by norm_num⟩
  | succ k hk ih =>
    obtain ⟨m, hm1, hlo, hhi⟩ := ih
    by_cases hlt : k + 1 < (m + 1) ^ 2 / 4 + 1
    · exact ⟨m, hm1, by omega, hlt⟩
    · have hid : (m + 1 + 1) ^ 2 = (m + 1) ^ 2 + 2 * m + 3 := by ring
      exact ⟨m + 1, by omega, by omega, by omega⟩

private noncomputable def spiralShell (k : ℕ) : ℕ :=
  Int.toNat ⌊Real.sqrt (4 * (k : ℝ) - 3)⌋

private theorem spiralShell_eq_of_bounds {k m : ℕ}
    (hlo : m ^ 2 / 4 + 1 ≤ k) (hhi : k < (m + 1) ^ 2 / 4 + 1) :
    spiralShell k = m := by
  have h1 := thumbtackClosedForm_eq_of_bounds hlo hhi
  rw [thumbtackClosedForm_apply] at h1
  have hfl : ⌊Real.sqrt (4 * (k : ℝ) - 3)⌋ = (m : ℤ) := by omega
  dsimp [spiralShell]
  rw [hfl, Int.toNat_natCast]

private def rectXLo (m : ℕ) : ℤ := -((m / 4 : ℕ) : ℤ)
private def rectYLo (m : ℕ) : ℤ := -(((m - 1) / 4 : ℕ) : ℤ)
private def rectW (m : ℕ) : ℕ := m / 2 + 1
private def rectH (m : ℕ) : ℕ := (m + 1) / 2

private theorem rectW_mul_rectH (m : ℕ) : rectW m * rectH m = (m + 1) ^ 2 / 4 := by
  dsimp [rectW, rectH]
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h1 : (q + q) / 2 = q := by omega
    have h2 : (q + q + 1) / 2 = q := by omega
    have h3 : (q + q + 1) ^ 2 = 4 * ((q + 1) * q) + 1 := by ring
    rw [h1, h2]; omega
  · have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    have h3 : (2 * q + 1 + 1) ^ 2 = 4 * ((q + 1) * (q + 1)) := by ring
    rw [h1, h2]; omega

private theorem rectW_add_rectH (m : ℕ) : rectW m + rectH m = m + 1 := by
  dsimp [rectW, rectH]; omega

private theorem rect_step_params {m : ℕ} (hm : 2 ≤ m) :
    (m % 4 = 2 →
      rectXLo m = rectXLo (m - 1) ∧ rectYLo m = rectYLo (m - 1) ∧
      rectW m = rectW (m - 1) + 1 ∧ rectH m = rectH (m - 1)) ∧
    (m % 4 = 3 →
      rectXLo m = rectXLo (m - 1) ∧ rectYLo m = rectYLo (m - 1) ∧
      rectW m = rectW (m - 1) ∧ rectH m = rectH (m - 1) + 1) ∧
    (m % 4 = 0 →
      rectXLo m = rectXLo (m - 1) - 1 ∧ rectYLo m = rectYLo (m - 1) ∧
      rectW m = rectW (m - 1) + 1 ∧ rectH m = rectH (m - 1)) ∧
    (m % 4 = 1 →
      rectXLo m = rectXLo (m - 1) ∧ rectYLo m = rectYLo (m - 1) - 1 ∧
      rectW m = rectW (m - 1) ∧ rectH m = rectH (m - 1) + 1) := by
  dsimp [rectXLo, rectYLo, rectW, rectH]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> omega

private def spiralBox (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (rectXLo m) (rectXLo m + (rectW m : ℤ)) ×ˢ
    Finset.Ico (rectYLo m) (rectYLo m + (rectH m : ℤ))

private theorem card_spiralBox (m : ℕ) : (spiralBox m).card = (m + 1) ^ 2 / 4 := by
  dsimp [spiralBox]
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico]
  have hw : (rectXLo m + (rectW m : ℤ) - rectXLo m).toNat = rectW m := by omega
  have hh : (rectYLo m + (rectH m : ℤ) - rectYLo m).toNat = rectH m := by omega
  rw [hw, hh, rectW_mul_rectH]

private noncomputable def spiralEdgeCoord (m r : ℕ) : ℤ × ℤ :=
  if m % 4 = 2 then
    (rectXLo (m - 1) + (rectW (m - 1) : ℤ), rectYLo (m - 1) + (r : ℤ))
  else if m % 4 = 3 then
    (rectXLo (m - 1) + (rectW (m - 1) : ℤ) - 1 - (r : ℤ),
      rectYLo (m - 1) + (rectH (m - 1) : ℤ))
  else if m % 4 = 0 then
    (rectXLo (m - 1) - 1,
      rectYLo (m - 1) + (rectH (m - 1) : ℤ) - 1 - (r : ℤ))
  else
    (rectXLo (m - 1) + (r : ℤ), rectYLo (m - 1) - 1)

end PrivateHelpers

/-- The $k$-th unit square (1-indexed, bottom-left corner in $\mathbb{Z}^2$) placed along the
outward counterclockwise spiral starting from `(0, 0)` (Figure 2, `fig:spiral`):
$k = 1 \mapsto (0, 0)$, $k = 2 \mapsto (1, 0)$, $k = 3 \mapsto (1, 1)$, $k = 4 \mapsto (0, 1)$,
and so on. -/
noncomputable def spiralSquare (k : ℕ) : ℤ × ℤ :=
  if k ≤ 1 then (0, 0)
  else
    let m := spiralShell k
    spiralEdgeCoord m (k - (m ^ 2 / 4 + 1))

/-- The collection of the first `n` unit squares along the outward counterclockwise spiral. -/
noncomputable def spiralSquares (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 n).image spiralSquare

/-- Exact Figure 2 (`fig:spiral`) placements for $n = 1, 2, 3, 4$:
`(0, 0)`, `(1, 0)`, `(1, 1)`, and `(0, 1)`. -/
theorem spiralSquare_initial_values :
    spiralSquare 1 = (0, 0) ∧ spiralSquare 2 = (1, 0) ∧
      spiralSquare 3 = (1, 1) ∧ spiralSquare 4 = (0, 1) := by
  have hm2 : spiralShell 2 = 2 := spiralShell_eq_of_bounds (by norm_num) (by norm_num)
  have hm3 : spiralShell 3 = 3 := spiralShell_eq_of_bounds (by norm_num) (by norm_num)
  have hm4 : spiralShell 4 = 3 := spiralShell_eq_of_bounds (by norm_num) (by norm_num)
  refine ⟨by simp [spiralSquare], ?_, ?_, ?_⟩
  · dsimp [spiralSquare]; rw [hm2]
    norm_num [spiralEdgeCoord, rectXLo, rectYLo, rectW, rectH]
  · dsimp [spiralSquare]; rw [hm3]
    norm_num [spiralEdgeCoord, rectXLo, rectYLo, rectW, rectH]
  · dsimp [spiralSquare]; rw [hm4]
    norm_num [spiralEdgeCoord, rectXLo, rectYLo, rectW, rectH]

section SpiralProofHelpers

private theorem spiralEdgeCoord_notMem_spiralBox {m r : ℕ} :
    spiralEdgeCoord m r ∉ spiralBox (m - 1) := by
  dsimp [spiralEdgeCoord, spiralBox]
  simp only [Finset.mem_product, Finset.mem_Ico]
  rcases Nat.mod_lt m (by norm_num : 0 < 4) with hmod
  split_ifs with h2 h3 h0 <;> omega

private theorem spiralEdgeCoord_injOn (m : ℕ) :
    Set.InjOn (spiralEdgeCoord m) Set.univ := by
  intro r₁ _ r₂ _ h
  dsimp [spiralEdgeCoord] at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem spiralEdgeCoord_mem_spiralBox {m r : ℕ} (hm : 2 ≤ m)
    (hr : r < (m + 1) ^ 2 / 4 - m ^ 2 / 4) :
    spiralEdgeCoord m r ∈ spiralBox m := by
  have hm1 : 1 ≤ m := by omega
  have hlen_w : m % 4 = 3 ∨ m % 4 = 1 → (m + 1) ^ 2 / 4 - m ^ 2 / 4 = rectW (m - 1) := by
    intro _; have h1 := rectW_mul_rectH m; have h2 := rectW_mul_rectH (m - 1)
    rw [Nat.sub_add_cancel hm1] at h2
    obtain ⟨_, h3, _, h1'⟩ := rect_step_params hm
    rcases ‹m % 4 = 3 ∨ m % 4 = 1› with hm3 | hm1'
    · obtain ⟨_, _, hw, hh⟩ := h3 hm3; rw [← h1, ← h2, hw, hh]; ring_nf; omega
    · obtain ⟨_, _, hw, hh⟩ := h1' hm1'; rw [← h1, ← h2, hw, hh]; ring_nf; omega
  have hlen_h : m % 4 = 2 ∨ m % 4 = 0 → (m + 1) ^ 2 / 4 - m ^ 2 / 4 = rectH (m - 1) := by
    intro _; have h1 := rectW_mul_rectH m; have h2 := rectW_mul_rectH (m - 1)
    rw [Nat.sub_add_cancel hm1] at h2
    obtain ⟨h2', _, h0', _⟩ := rect_step_params hm
    rcases ‹m % 4 = 2 ∨ m % 4 = 0› with hm2 | hm0
    · obtain ⟨_, _, hw, hh⟩ := h2' hm2; rw [← h1, ← h2, hw, hh]; ring_nf; omega
    · obtain ⟨_, _, hw, hh⟩ := h0' hm0; rw [← h1, ← h2, hw, hh]; ring_nf; omega
  obtain ⟨h2, h3, h0, h1⟩ := rect_step_params hm
  dsimp [spiralEdgeCoord, spiralBox]
  simp only [Finset.mem_product, Finset.mem_Ico]
  split_ifs with hm2 hm3 hm0
  · obtain ⟨hx, hy, hw, hh⟩ := h2 hm2
    have hrl := hlen_h (Or.inl hm2)
    have hWpos : 0 < rectW (m - 1) := by dsimp [rectW]; omega
    omega
  · obtain ⟨hx, hy, hw, hh⟩ := h3 hm3
    have hrl := hlen_w (Or.inl hm3)
    have hHpos : 0 < rectH (m - 1) := by dsimp [rectH]; omega
    omega
  · obtain ⟨hx, hy, hw, hh⟩ := h0 hm0
    have hrl := hlen_h (Or.inr hm0)
    have hWpos : 0 < rectW (m - 1) := by dsimp [rectW]; omega
    omega
  · have hm1' : m % 4 = 1 := by omega
    obtain ⟨hx, hy, hw, hh⟩ := h1 hm1'
    have hrl := hlen_w (Or.inr hm1')
    have hHpos : 0 < rectH (m - 1) := by dsimp [rectH]; omega
    omega

private theorem spiralSquares_complete_shell (m : ℕ) (hm : 1 ≤ m) :
    spiralSquares ((m + 1) ^ 2 / 4) = spiralBox m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show (1 + 1) ^ 2 / 4 = 1 by norm_num]
    dsimp [spiralSquares, spiralBox, rectXLo, rectYLo, rectW, rectH]
    ext p
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_product, Finset.mem_Ico]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have : k = 1 := by omega
      subst this; simp [spiralSquare]
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      refine ⟨1, ⟨le_rfl, le_rfl⟩, ?_⟩
      ext <;> simp [spiralSquare] <;> omega
  | succ m hm ih =>
    have hm1 : 2 ≤ m + 1 := by omega
    let n₀ := (m + 1) ^ 2 / 4
    let n₁ := (m + 1 + 1) ^ 2 / 4
    have hmod := sq_mod_four_le_one' (m + 1)
    have hm2_sq : 4 ≤ (m + 1) ^ 2 := by nlinarith
    have hn_lt : n₀ < n₁ := by
      have hid : (m + 1 + 1) ^ 2 = (m + 1) ^ 2 + 2 * m + 3 := by ring
      dsimp [n₀, n₁]; omega
    have hsplit : Finset.Icc 1 n₁ = Finset.Icc 1 n₀ ∪ Finset.Icc (n₀ + 1) n₁ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hpart1 : (Finset.Icc 1 n₀).image spiralSquare = spiralBox m := ih
    have hpart2 : (Finset.Icc (n₀ + 1) n₁).image spiralSquare =
        (Finset.range (n₁ - n₀)).image (spiralEdgeCoord (m + 1)) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        have hk2' : 2 ≤ k := by dsimp [n₀] at hk1; omega
        have hsh : spiralShell k = m + 1 :=
          spiralShell_eq_of_bounds hk1 (by omega)
        refine ⟨k - (n₀ + 1), by omega, ?_⟩
        dsimp [spiralSquare]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hsh]
      · rintro ⟨r, hr, rfl⟩
        refine ⟨n₀ + 1 + r, ⟨by omega, by omega⟩, ?_⟩
        have hk2' : 2 ≤ n₀ + 1 + r := by dsimp [n₀]; omega
        have hsh : spiralShell (n₀ + 1 + r) = m + 1 :=
          spiralShell_eq_of_bounds (by omega) (by omega)
        dsimp [spiralSquare]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hsh,
          show n₀ + 1 + r - ((m + 1) ^ 2 / 4 + 1) = r by dsimp [n₀]; omega]
    have hunion : spiralSquares n₁ =
        spiralBox m ∪ (Finset.range (n₁ - n₀)).image (spiralEdgeCoord (m + 1)) := by
      rw [spiralSquares, hsplit, Finset.image_union, hpart1, hpart2]
    have hsub : spiralBox m ∪ (Finset.range (n₁ - n₀)).image (spiralEdgeCoord (m + 1)) ⊆
        spiralBox (m + 1) := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp_box | hp_edge
      · obtain ⟨h2, h3, h0, h1⟩ := rect_step_params hm1
        rw [Nat.add_sub_cancel] at h2 h3 h0 h1
        dsimp [spiralBox] at hp_box ⊢
        simp only [Finset.mem_product, Finset.mem_Ico] at hp_box ⊢
        rcases Nat.mod_lt (m + 1) (by norm_num : 0 < 4) with hlt4
        rcases (by omega : (m + 1) % 4 = 2 ∨ (m + 1) % 4 = 3 ∨
            (m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1) with hm2 | hm3 | hm0 | hm1'
        · obtain ⟨hx, hy, hw, hh⟩ := h2 hm2; omega
        · obtain ⟨hx, hy, hw, hh⟩ := h3 hm3; omega
        · obtain ⟨hx, hy, hw, hh⟩ := h0 hm0; omega
        · obtain ⟨hx, hy, hw, hh⟩ := h1 hm1'; omega
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp_edge
        exact spiralEdgeCoord_mem_spiralBox hm1 (by simp only [Finset.mem_range] at hr; exact hr)
    have hdisj : Disjoint (spiralBox m)
        ((Finset.range (n₁ - n₀)).image (spiralEdgeCoord (m + 1))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp2
      have := spiralEdgeCoord_notMem_spiralBox (m := m + 1) (r := r)
      rw [Nat.add_sub_cancel] at this
      exact this hp1
    have hcard_eq : (spiralBox m ∪ (Finset.range (n₁ - n₀)).image (spiralEdgeCoord (m + 1))).card =
        (spiralBox (m + 1)).card := by
      rw [Finset.card_union_of_disjoint hdisj, card_spiralBox m, card_spiralBox (m + 1),
        Finset.card_image_of_injOn
          (fun x _ y _ h ↦ spiralEdgeCoord_injOn (m + 1) trivial trivial h),
        Finset.card_range]
      dsimp [n₀, n₁]
      omega
    rw [hunion]
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

private theorem spiralSquares_decomp {m n : ℕ} (hm : 2 ≤ m)
    (hlo : m ^ 2 / 4 + 1 ≤ n) (hhi : n < (m + 1) ^ 2 / 4 + 1) :
    spiralSquares n =
      spiralBox (m - 1) ∪ (Finset.range (n - m ^ 2 / 4)).image (spiralEdgeCoord m) := by
  let n₀ := m ^ 2 / 4
  have h1n₀ : 1 ≤ n₀ := by
    have : 4 ≤ m ^ 2 := by nlinarith
    dsimp [n₀]; omega
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 n₀ ∪ Finset.Icc (n₀ + 1) n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hpart1 : (Finset.Icc 1 n₀).image spiralSquare = spiralBox (m - 1) := by
    have h1 := spiralSquares_complete_shell (m - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h1
  have hpart2 : (Finset.Icc (n₀ + 1) n).image spiralSquare =
      (Finset.range (n - n₀)).image (spiralEdgeCoord m) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have hsh : spiralShell k = m := spiralShell_eq_of_bounds hk1 (by omega)
      refine ⟨k - (n₀ + 1), by omega, ?_⟩
      dsimp [spiralSquare]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hsh]
    · rintro ⟨r, hr, rfl⟩
      refine ⟨n₀ + 1 + r, ⟨by omega, by omega⟩, ?_⟩
      have hsh : spiralShell (n₀ + 1 + r) = m :=
        spiralShell_eq_of_bounds (by omega) (by omega)
      dsimp [spiralSquare]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hsh,
        show n₀ + 1 + r - (m ^ 2 / 4 + 1) = r by dsimp [n₀]; omega]
  rw [spiralSquares, hsplit, Finset.image_union, hpart1, hpart2]

private def boxVertices (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (rectXLo m) (rectXLo m + (rectW m : ℤ) + 1) ×ˢ
    Finset.Ico (rectYLo m) (rectYLo m + (rectH m : ℤ) + 1)

private theorem gridUnionVertices_spiralBox {m : ℕ} (hm : 1 ≤ m) :
    gridUnionVertices (spiralBox m) = boxVertices m := by
  have hW : 1 ≤ rectW m := by dsimp [rectW]; omega
  have hH : 1 ≤ rectH m := by dsimp [rectH]; omega
  ext ⟨vx, vy⟩
  simp only [mem_gridUnionVertices_iff, spiralBox, boxVertices, Finset.mem_product, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, h | h | h | h⟩ <;>
      rcases h with ⟨rfl, rfl⟩ <;> omega
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    by_cases hxr : vx < rectXLo m + (rectW m : ℤ)
    · by_cases hyr : vy < rectYLo m + (rectH m : ℤ)
      · exact ⟨(vx, vy), ⟨⟨hx1, hxr⟩, ⟨hy1, hyr⟩⟩, Or.inl rfl⟩
      · exact ⟨(vx, vy - 1), ⟨⟨hx1, hxr⟩, ⟨by omega, by omega⟩⟩,
          Or.inr (Or.inr (Or.inl (Prod.ext rfl (by ring))))⟩
    · by_cases hyr : vy < rectYLo m + (rectH m : ℤ)
      · exact ⟨(vx - 1, vy), ⟨⟨by omega, by omega⟩, ⟨hy1, hyr⟩⟩,
          Or.inr (Or.inl (Prod.ext (by ring) rfl))⟩
      · exact ⟨(vx - 1, vy - 1), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
          Or.inr (Or.inr (Or.inr (Prod.ext (by ring) (by ring))))⟩

private theorem card_boxVertices (m : ℕ) :
    (boxVertices m).card = (m + 1) ^ 2 / 4 + m + 2 := by
  dsimp [boxVertices]
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico]
  have hw : (rectXLo m + (rectW m : ℤ) + 1 - rectXLo m).toNat = rectW m + 1 := by omega
  have hh : (rectYLo m + (rectH m : ℤ) + 1 - rectYLo m).toNat = rectH m + 1 := by omega
  rw [hw, hh]
  have hmul := rectW_mul_rectH m
  have hadd := rectW_add_rectH m
  calc (rectW m + 1) * (rectH m + 1)
      = rectW m * rectH m + (rectW m + rectH m) + 1 := by ring
    _ = (m + 1) ^ 2 / 4 + m + 2 := by omega

private def edgeNewVertices (m r : ℕ) : Finset (ℤ × ℤ) :=
  if m % 4 = 2 then
    {rectXLo (m - 1) + (rectW (m - 1) : ℤ) + 1} ×ˢ
      Finset.Ico (rectYLo (m - 1)) (rectYLo (m - 1) + (r : ℤ) + 1)
  else if m % 4 = 3 then
    Finset.Ico (rectXLo (m - 1) + (rectW (m - 1) : ℤ) - (r : ℤ))
        (rectXLo (m - 1) + (rectW (m - 1) : ℤ) + 1) ×ˢ
      {rectYLo (m - 1) + (rectH (m - 1) : ℤ) + 1}
  else if m % 4 = 0 then
    {rectXLo (m - 1) - 1} ×ˢ
      Finset.Ico (rectYLo (m - 1) + (rectH (m - 1) : ℤ) - (r : ℤ))
        (rectYLo (m - 1) + (rectH (m - 1) : ℤ) + 1)
  else
    Finset.Ico (rectXLo (m - 1)) (rectXLo (m - 1) + (r : ℤ) + 1) ×ˢ
      {rectYLo (m - 1) - 1}

private theorem card_edgeNewVertices {m r : ℕ} (hr : 1 ≤ r) :
    (edgeNewVertices m r).card = r + 1 := by
  dsimp [edgeNewVertices]
  split_ifs <;> rw [Finset.card_product] <;> simp only [Finset.card_singleton, Int.card_Ico] <;>
    omega

private theorem disjoint_boxVertices_edgeNewVertices (m r : ℕ) :
    Disjoint (boxVertices (m - 1)) (edgeNewVertices m r) := by
  rw [Finset.disjoint_left]
  intro ⟨vx, vy⟩ hv1 hv2
  dsimp [boxVertices] at hv1
  dsimp [edgeNewVertices] at hv2
  simp only [Finset.mem_product, Finset.mem_Ico] at hv1
  split_ifs at hv2 <;>
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at hv2 <;> omega

private theorem gridUnionVertices_spiralSquares_of_shell {m n : ℕ} (hm : 2 ≤ m)
    (hlo : m ^ 2 / 4 + 1 ≤ n) (hhi : n < (m + 1) ^ 2 / 4 + 1) :
    gridUnionVertices (spiralSquares n) =
      boxVertices (m - 1) ∪ edgeNewVertices m (n - m ^ 2 / 4) := by
  have hm1 : 1 ≤ m := by omega
  have hr1 : 1 ≤ n - m ^ 2 / 4 := by omega
  have hlen_w : m % 4 = 3 ∨ m % 4 = 1 → n - m ^ 2 / 4 ≤ rectW (m - 1) := by
    intro hmod; have h1 := rectW_mul_rectH m; have h2 := rectW_mul_rectH (m - 1)
    rw [Nat.sub_add_cancel hm1] at h2
    obtain ⟨_, h3, _, h1'⟩ := rect_step_params hm
    rcases hmod with hm3 | hm1'
    · obtain ⟨_, _, hw, hh⟩ := h3 hm3
      have hhi' : n < rectW m * rectH m + 1 := by rwa [h1]
      rw [hw, hh] at hhi'; rw [← h2]; ring_nf at hhi'; omega
    · obtain ⟨_, _, hw, hh⟩ := h1' hm1'
      have hhi' : n < rectW m * rectH m + 1 := by rwa [h1]
      rw [hw, hh] at hhi'; rw [← h2]; ring_nf at hhi'; omega
  have hlen_h : m % 4 = 2 ∨ m % 4 = 0 → n - m ^ 2 / 4 ≤ rectH (m - 1) := by
    intro hmod; have h1 := rectW_mul_rectH m; have h2 := rectW_mul_rectH (m - 1)
    rw [Nat.sub_add_cancel hm1] at h2
    obtain ⟨h2', _, h0', _⟩ := rect_step_params hm
    rcases hmod with hm2 | hm0
    · obtain ⟨_, _, hw, hh⟩ := h2' hm2
      have hhi' : n < rectW m * rectH m + 1 := by rwa [h1]
      rw [hw, hh] at hhi'; rw [← h2]; ring_nf at hhi'; omega
    · obtain ⟨_, _, hw, hh⟩ := h0' hm0
      have hhi' : n < rectW m * rectH m + 1 := by rwa [h1]
      rw [hw, hh] at hhi'; rw [← h2]; ring_nf at hhi'; omega
  rw [spiralSquares_decomp hm hlo hhi, gridUnionVertices, Finset.union_biUnion,
    ← gridUnionVertices, gridUnionVertices_spiralBox (by omega), Finset.image_biUnion]
  ext ⟨vx, vy⟩
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro (hv | ⟨t, ht, hvt⟩)
    · exact Or.inl hv
    · have ht' : t < n - m ^ 2 / 4 := ht
      dsimp [spiralEdgeCoord, squareVertices] at hvt
      dsimp [boxVertices]
      dsimp [edgeNewVertices]
      split_ifs at hvt ⊢ with hm2 hm3 hm0
      · have hlim := hlen_h (Or.inl hm2)
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_product, Finset.mem_Ico]
          at hvt ⊢
        rcases hvt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · have hlim := hlen_w (Or.inl hm3)
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_product, Finset.mem_Ico]
          at hvt ⊢
        rcases hvt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · have hlim := hlen_h (Or.inr hm0)
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_product, Finset.mem_Ico]
          at hvt ⊢
        rcases hvt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · have hm1' : m % 4 = 1 := by omega
        have hlim := hlen_w (Or.inr hm1')
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_product, Finset.mem_Ico]
          at hvt ⊢
        rcases hvt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rintro (hv | hv)
    · exact Or.inl hv
    · right
      dsimp [edgeNewVertices] at hv
      split_ifs at hv with hm2 hm3 hm0
      · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at hv
        rcases hv with ⟨rfl, hvy1, hvy2⟩
        by_cases htop : vy - rectYLo (m - 1) < ((n - m ^ 2 / 4 : ℕ) : ℤ)
        · refine ⟨(vy - rectYLo (m - 1)).toNat, by omega, ?_⟩
          dsimp [spiralEdgeCoord, squareVertices]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm2 h)]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; left; ext <;> omega
        · refine ⟨n - m ^ 2 / 4 - 1, by omega, ?_⟩
          dsimp [spiralEdgeCoord, squareVertices]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm2 h)]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; right; right; ext <;> omega
      · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at hv
        rcases hv with ⟨⟨hvx1, hvx2⟩, rfl⟩
        let off := rectXLo (m - 1) + (rectW (m - 1) : ℤ) - vx
        by_cases hleft : off < ((n - m ^ 2 / 4 : ℕ) : ℤ)
        · refine ⟨off.toNat, by omega, ?_⟩
          dsimp [spiralEdgeCoord, squareVertices]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm2),
            ite_eq_left_iff.mpr (fun h ↦ absurd hm3 h)]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; right; right; ext <;> omega
        · refine ⟨n - m ^ 2 / 4 - 1, by omega, ?_⟩
          dsimp [spiralEdgeCoord, squareVertices]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm2),
            ite_eq_left_iff.mpr (fun h ↦ absurd hm3 h)]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; right; left; ext <;> omega
      · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at hv
        rcases hv with ⟨rfl, hvy1, hvy2⟩
        let off := rectYLo (m - 1) + (rectH (m - 1) : ℤ) - vy
        by_cases hbot : off < ((n - m ^ 2 / 4 : ℕ) : ℤ)
        · refine ⟨off.toNat, by omega, ?_⟩
          dsimp [spiralEdgeCoord, squareVertices]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm3),
            ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h)]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; right; left; ext <;> omega
        · refine ⟨n - m ^ 2 / 4 - 1, by omega, ?_⟩
          dsimp [spiralEdgeCoord, squareVertices]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm3),
            ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h)]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          left; ext <;> omega
      · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at hv
        rcases hv with ⟨⟨hvx1, hvx2⟩, rfl⟩
        by_cases hright : vx - rectXLo (m - 1) < ((n - m ^ 2 / 4 : ℕ) : ℤ)
        · refine ⟨(vx - rectXLo (m - 1)).toNat, by omega, ?_⟩
          dsimp [spiralEdgeCoord, squareVertices]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm3),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          left; ext <;> omega
        · refine ⟨n - m ^ 2 / 4 - 1, by omega, ?_⟩
          dsimp [spiralEdgeCoord, squareVertices]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm3),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; left; ext <;> omega

end SpiralProofHelpers

/-- For $n \ge 1$, the outward spiral `spiralSquares n` has cardinality `n`. -/
theorem spiralSquares_card {n : ℕ} (hn : 1 ≤ n) : (spiralSquares n).card = n := by
  obtain ⟨m, hm1, hlo, hhi⟩ := exists_quarter_sq_interval' hn
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hn1 : n = 1 := by norm_num at hhi; omega
    subst hn1
    have hsp : spiralSquares 1 = {(0, 0)} := by
      ext p; simp [spiralSquares, spiralSquare]
    rw [hsp, Finset.card_singleton]
  · rw [spiralSquares_decomp hm2 hlo hhi, Finset.card_union_of_disjoint, card_spiralBox (m - 1),
      Finset.card_image_of_injOn (fun x _ y _ h ↦ spiralEdgeCoord_injOn m trivial trivial h),
      Finset.card_range, Nat.sub_add_cancel (by omega)]
    · omega
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp2
      exact spiralEdgeCoord_notMem_spiralBox hp1

/-- **Theorem 5.2 (`thm:thumbtacks`) and Figure 2 (`fig:spiral`), spiral vertex count**:
For every $n \ge 1$, the $n$ unit squares placed along the outward spiral span exactly
$S(4, 1, 2)(n) = n + \lfloor \sqrt{4n - 3} \rfloor + 2$ distinct vertices on $\mathbb{Z}^2$. -/
theorem spiral_gridUnionVertices_card {n : ℕ} (hn : 1 ≤ n) :
    ((gridUnionVertices (spiralSquares n)).card : ℤ) = cloitreSeq 4 1 2 n := by
  obtain ⟨m, hm1, hlo, hhi⟩ := exists_quarter_sq_interval' hn
  rw [cloitreSeq_thumbtack_eq hn, thumbtackClosedForm_eq_of_bounds hlo hhi]
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hn1 : n = 1 := by norm_num at hhi; omega
    subst hn1
    have hsp : spiralSquares 1 = {(0, 0)} := by
      ext p; simp [spiralSquares, spiralSquare]
    rw [hsp]
    have hv : gridUnionVertices {(0, 0)} = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
      ext ⟨x, y⟩; simp
    rw [hv]
    norm_num
  · rw [gridUnionVertices_spiralSquares_of_shell hm2 hlo hhi,
      Finset.card_union_of_disjoint (disjoint_boxVertices_edgeNewVertices m (n - m ^ 2 / 4)),
      card_boxVertices (m - 1), card_edgeNewVertices (by omega),
      Nat.sub_add_cancel (by omega)]
    omega

/-- **Theorem 5.2 (`thm:thumbtacks`), vertex minimality on $\mathbb{Z}^2$**:
Any collection `S` of $n \ge 1$ unit squares on $\mathbb{Z}^2$ spans at least $S(4, 1, 2)(n)$
distinct grid vertices; equality is achieved by `spiralSquares n`. -/
theorem spiral_vertex_minimality {n : ℕ} (hn : 1 ≤ n) (S : Finset (ℤ × ℤ)) (hcard : S.card = n) :
    cloitreSeq 4 1 2 n ≤ ((gridUnionVertices S).card : ℤ) := by
  obtain ⟨m, hm1, hlo, hhi⟩ := exists_quarter_sq_interval' hn
  rw [cloitreSeq_thumbtack_eq hn, thumbtackClosedForm_eq_of_bounds hlo hhi]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hbound := card_gridUnionVertices_ge_add_proj hS_ne
  let X := S.image Prod.fst
  let Y := S.image Prod.snd
  have hsub : S ⊆ X ×ˢ Y := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hprod : n ≤ X.card * Y.card := by
    calc n = S.card := hcard.symm
      _ ≤ (X ×ˢ Y).card := Finset.card_le_card hsub
      _ = X.card * Y.card := Finset.card_product X Y
  have hm_le : m + 1 ≤ X.card + Y.card := by
    by_contra! hlt
    have hle : X.card + Y.card ≤ m := by omega
    have h4 : 4 * (X.card * Y.card) ≤ (X.card + Y.card) ^ 2 := by
      zify; nlinarith [sq_nonneg ((X.card : ℤ) - (Y.card : ℤ))]
    have hsq : (X.card + Y.card) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hm_le' : m + 1 ≤ (S.image Prod.fst).card + (S.image Prod.snd).card := hm_le
  omega

end Papers.arxiv_2506_18103

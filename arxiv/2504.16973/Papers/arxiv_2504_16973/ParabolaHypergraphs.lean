module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jozsef Solymosi, "On the Turán number of the $G_{3\times 3}$ in linear hypergraphs",
arXiv:2504.16973v3, https://arxiv.org/abs/2504.16973. Original paper copyright (c) 2025 Jozsef
Solymosi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Grid
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2504_16973.ParabolaConics

/-!
# Pascal Grid Exclusion and Two-Parabola Hypergraph Constructions

Formalization of the Pascal-theorem $G_{3\times 3}$-exclusion argument, collinear `(2, 1)`-split
linearity criterion, secant-root intersection sets, and two-parabola `3`-uniform hypergraphs from
Section 2 of József Solymosi, *On the Turán number of the $G_{3\times 3}$ in linear hypergraphs*
(`arXiv:2504.16973v3`):

1. **Pascal grid-exclusion theorem**: in characteristic $\ne 2$, any `3`-uniform hypergraph on
   `F ⊕ F` whose edges are collinear under `twoParabolaPt` with uniform `(2, 1)` or `(1, 2)`
   parabola split avoids `gridHypergraph 3` (`EuclideanGeometry.pascal_theorem`).
2. **Collinear linearity criterion**: `isLinear_of_two_inl_collinear` derives linearity from unique
   secant-parabola intersections.
3. **Secant roots and two-parabola hypergraphs**: `secantRoots`, `secantEdge`,
   `parabolaHypergraph`, `parabolaTwoPointHypergraph`, and the `2`-graph `secantPairsOnV2` on $V_2$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2504_16973`:

- `embeds_mapEquiv_iff`, `not_embeds_gridHypergraph_three_of_two_inl`,
  `not_embeds_gridHypergraph_three_of_two_inr`, `not_embeds_gridHypergraph_three_of_collinear`
- `isLinear_of_two_inl_collinear`
- `secantRoots`, `mem_secantRoots_iff`, `mem_secantRoots_pair_iff`, `nonempty_secantRoots_pair_iff`,
  `card_secantRoots_pair`, `card_secantRoots_pair_eq_two_iff`, `eq_of_secantRoots_eq`
- `secantEdge`, `filter_isLeft_secantEdge`, `card_secantEdge`, `collinear_secantEdge`
- `parabolaHypergraph`, `parabolaTwoPointHypergraph`, `secantPairsOnV2`

## Source correspondence

- `main.tex` (Section 2, lines 113--137, part of `\label{main}`):
  - Construction of `parabolaHypergraph`, `parabolaTwoPointHypergraph`, and `secantPairsOnV2`.
  - Pascal's theorem exclusion of $G_{3\times 3}$ (`not_embeds_gridHypergraph_three_of_two_inl`,
    `not_embeds_gridHypergraph_three_of_collinear`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_16973

open Finset Matrix TauCeti
open scoped Matrix

/-! ### Pascal's theorem and $G_{3\times 3}$-freeness of two-parabola hypergraphs -/

section PascalGridExclusion

variable {F : Type*} [Field F]

private lemma dotProduct_cross_eq_det (u v w : Fin 3 → F) :
    dotProduct (u ⨯₃ v) w = Matrix.det ![u, v, w] := by
  rw [det_vec3]; simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val]; ring

private lemma det_smul_rows (c₁ c₂ c₃ : F) (v₁ v₂ v₃ : Fin 3 → F) :
    Matrix.det ![c₁ • v₁, c₂ • v₂, c₃ • v₃] = c₁ * c₂ * c₃ * Matrix.det ![v₁, v₂, v₃] := by
  rw [det_vec3, det_vec3]; simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma crossProduct_eq_smul_toProj {l₁ l₂ : Fin 3 → F} {B : F × F}
    (h₁ : dotProduct l₁ (toProj B) = 0) (h₂ : dotProduct l₂ (toProj B) = 0) :
    l₁ ⨯₃ l₂ = ((l₁ ⨯₃ l₂) 2) • toProj B := by
  simp only [dotProduct, Fin.sum_univ_three, toProj_zero, toProj_one, toProj_two, mul_one] at h₁ h₂
  ext i
  match i with
  | 0 =>
    simp only [Pi.smul_apply, smul_eq_mul, toProj_zero, cross_apply, Matrix.cons_val]
    linear_combination l₁ 1 * h₂ - l₂ 1 * h₁
  | 1 =>
    simp only [Pi.smul_apply, smul_eq_mul, toProj_one, cross_apply, Matrix.cons_val]
    linear_combination l₂ 0 * h₁ - l₁ 0 * h₂
  | 2 =>
    simp only [Pi.smul_apply, smul_eq_mul, toProj_two, mul_one]

private lemma crossProduct_two_ne_zero_of_shiftedParabola (c : F)
    {u₁ u₂ v₁ v₂ : F} (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (huv₁ : u₁ ≠ v₁) (huv₂ : u₁ ≠ v₂) {B : F × F}
    (hB₁ : Collinear F ({(u₁, u₁ ^ 2 + c), (u₂, u₂ ^ 2 + c), B} : Set (F × F)))
    (hB₂ : Collinear F ({(v₁, v₁ ^ 2 + c), (v₂, v₂ ^ 2 + c), B} : Set (F × F))) :
    let l₁ := toProj (u₁, u₁ ^ 2 + c) ⨯₃ toProj (u₂, u₂ ^ 2 + c)
    let l₂ := toProj (v₁, v₁ ^ 2 + c) ⨯₃ toProj (v₂, v₂ ^ 2 + c)
    (l₁ ⨯₃ l₂) 2 ≠ 0 ∧ l₁ ⨯₃ l₂ = ((l₁ ⨯₃ l₂) 2) • toProj B := by
  intro l₁ l₂
  have hdet₁ := (collinear_iff_det_toProj_eq_zero _ _ _).mp hB₁
  have hdet₂ := (collinear_iff_det_toProj_eq_zero _ _ _).mp hB₂
  refine ⟨fun hzero ↦ ?_, crossProduct_eq_smul_toProj
    (by rw [dotProduct_cross_eq_det]; exact hdet₁) (by rw [dotProduct_cross_eq_det]; exact hdet₂)⟩
  have hcross2 : (l₁ ⨯₃ l₂) 2 = (u₂ - u₁) * (v₂ - v₁) * ((v₁ + v₂) - (u₁ + u₂)) := by
    simp only [l₁, l₂, cross_apply, toProj_def, Matrix.cons_val]; ring
  rw [hcross2] at hzero
  have hsum : u₁ + u₂ = v₁ + v₂ := (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hu.symm) (sub_ne_zero.mpr hv.symm)))).symm
  have heq₁ : B.2 - (u₁ + u₂) * B.1 + u₁ * u₂ - c = 0 := (mul_eq_zero.mp (by
    rw [det_toProj] at hdet₁; linear_combination hdet₁ :
      (u₂ - u₁) * (B.2 - (u₁ + u₂) * B.1 + u₁ * u₂ - c) = 0)).resolve_left
    (sub_ne_zero.mpr hu.symm)
  have heq₂ : B.2 - (v₁ + v₂) * B.1 + v₁ * v₂ - c = 0 := (mul_eq_zero.mp (by
    rw [det_toProj] at hdet₂; linear_combination hdet₂ :
      (v₂ - v₁) * (B.2 - (v₁ + v₂) * B.1 + v₁ * v₂ - c) = 0)).resolve_left
    (sub_ne_zero.mpr hv.symm)
  rcases mul_eq_zero.mp (by linear_combination u₁ * hsum - B.1 * hsum - (heq₁ - heq₂) :
      (u₁ - v₁) * (u₁ - v₂) = 0) with h | h
  · exact huv₁ (sub_eq_zero.mp h)
  · exact huv₂ (sub_eq_zero.mp h)

private lemma filter_isLeft_add_isRight {α : Type*} (e : Finset (α ⊕ α)) :
    #(e.filter (fun v ↦ v.isLeft = true)) + #(e.filter (fun v ↦ v.isRight = true)) = #e := by
  have hEq : e.filter (fun v ↦ v.isRight = true) = e.filter (fun v ↦ ¬ (v.isLeft = true)) := by
    ext x; cases x <;> simp
  rw [hEq, Finset.card_filter_add_card_filter_not]

variable [DecidableEq F]

private lemma not_embeds_gridHypergraph_three_of_parabolas (h2 : (2 : F) ≠ 0)
    {c₁ c₂ : F} (M : Matrix (Fin 3) (Fin 3) F) (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    (hM : ∀ x : F, EuclideanGeometry.IsOnConic M (toProj (x, x ^ 2 + c₁)))
    {H : UniformHypergraph 3 (F ⊕ F)}
    (hcol : ∀ e ∈ H.edges,
      Collinear F (Sum.elim (fun x : F ↦ (x, x ^ 2 + c₁))
        (fun y : F ↦ (y, y ^ 2 + c₂)) '' (e : Set (F ⊕ F))))
    (hleft : ∀ e ∈ H.edges, #(e.filter (fun v ↦ v.isLeft = true)) = 2) :
    ¬ (UniformHypergraph.gridHypergraph 3).Embeds H := by
  intro hemb
  rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hhom : ∀ {e}, e ∈ (UniformHypergraph.gridHypergraph 3).edges → e.image f ∈ H.edges :=
    fun he ↦ (UniformHypergraph.isHom_iff.mp hfhom) _ he
  have hR_edge : ∀ i : Fin 3, (UniformHypergraph.rowEdge 3 i).image f ∈ H.edges :=
    fun i ↦ hhom (UniformHypergraph.mem_edges_gridHypergraph_iff.mpr (Or.inl ⟨i, rfl⟩))
  have hC_edge : ∀ j : Fin 3, (UniformHypergraph.colEdge 3 j).image f ∈ H.edges :=
    fun j ↦ hhom (UniformHypergraph.mem_edges_gridHypergraph_iff.mpr (Or.inr ⟨j, rfl⟩))
  have hright : ∀ e ∈ H.edges, #(e.filter (fun v ↦ v.isRight = true)) = 1 := fun e he ↦ by
    have := filter_isLeft_add_isRight e; have := hleft e he; have := H.edge_card e he; omega
  have hrow_ex : ∀ i : Fin 3, ∃ j : Fin 3, (f (i, j)).isRight = true := fun i ↦ by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hright _ (hR_edge i)]; decide : 0 < _)
    rcases Finset.mem_filter.mp hv with ⟨hvim, hvr⟩
    rcases Finset.mem_image.mp hvim with ⟨⟨i', j⟩, hij, rfl⟩
    rw [UniformHypergraph.mem_rowEdge_iff] at hij; subst hij; exact ⟨j, hvr⟩
  choose π hπ using hrow_ex
  have hcol_uniq : ∀ j i₁ i₂ : Fin 3,
      (f (i₁, j)).isRight = true → (f (i₂, j)).isRight = true → i₁ = i₂ := fun j i₁ i₂ hi₁ hi₂ ↦ by
    have hc := Finset.card_le_one.mp (hright _ (hC_edge j)).le
      (f (i₁, j)) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f
        (UniformHypergraph.mem_colEdge_iff.mpr rfl), hi₁⟩)
      (f (i₂, j)) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f
        (UniformHypergraph.mem_colEdge_iff.mpr rfl), hi₂⟩)
    exact (Prod.mk.injEq .. |>.mp (hfinj hc)).1
  have hπ_inj : Function.Injective π := fun i₁ i₂ hEq ↦ hcol_uniq (π i₁) i₁ i₂ (hπ i₁) (hEq ▸ hπ i₂)
  have hrow_uniq : ∀ i j₁ j₂ : Fin 3,
      (f (i, j₁)).isRight = true → (f (i, j₂)).isRight = true → j₁ = j₂ := fun i j₁ j₂ hj₁ hj₂ ↦ by
    have hc := Finset.card_le_one.mp (hright _ (hR_edge i)).le
      (f (i, j₁)) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f
        (UniformHypergraph.mem_rowEdge_iff.mpr rfl), hj₁⟩)
      (f (i, j₂)) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f
        (UniformHypergraph.mem_rowEdge_iff.mpr rfl), hj₂⟩)
    exact (Prod.mk.injEq .. |>.mp (hfinj hc)).2
  have hex_inr : ∀ i : Fin 3, ∃ y : F, f (i, π i) = Sum.inr y := fun i ↦ by
    cases hfv : f (i, π i) with
    | inl _ => have hr := hπ i; simp [hfv] at hr
    | inr y => exact ⟨y, rfl⟩
  have hex_inl : ∀ {i k : Fin 3}, i ≠ k → ∃ x : F, f (i, π k) = Sum.inl x := by
    intro i k hik
    cases hfv : f (i, π k) with
    | inl x => exact ⟨x, rfl⟩
    | inr _ =>
      exact absurd (hrow_uniq i (π k) (π i) (by simp [hfv]) (hπ i))
        (fun h ↦ hik (hπ_inj h).symm)
  obtain ⟨y₀, hy₀⟩ := hex_inr 0; obtain ⟨y₁, hy₁⟩ := hex_inr 1; obtain ⟨y₂, hy₂⟩ := hex_inr 2
  obtain ⟨x₁, hx₁⟩ := hex_inl (by decide : (0 : Fin 3) ≠ 1)
  obtain ⟨x₂, hx₂⟩ := hex_inl (by decide : (2 : Fin 3) ≠ 1)
  obtain ⟨x₃, hx₃⟩ := hex_inl (by decide : (2 : Fin 3) ≠ 0)
  obtain ⟨x₄, hx₄⟩ := hex_inl (by decide : (1 : Fin 3) ≠ 0)
  obtain ⟨x₅, hx₅⟩ := hex_inl (by decide : (1 : Fin 3) ≠ 2)
  obtain ⟨x₆, hx₆⟩ := hex_inl (by decide : (0 : Fin 3) ≠ 2)
  have hinl_ne : ∀ {p q : Fin 3 × Fin 3} {a b : F},
      p ≠ q → f p = Sum.inl a → f q = Sum.inl b → a ≠ b := fun hpq ha hb hab ↦
    hpq (hfinj (ha.trans (congrArg Sum.inl hab |>.trans hb.symm)))
  have hy_ne : ∀ {i j : Fin 3} {a b : F}, i ≠ j → f (i, π i) = Sum.inr a →
      f (j, π j) = Sum.inr b → a ≠ b := fun hij ha hb hab ↦
    hij (Prod.mk.injEq .. |>.mp (hfinj (ha.trans (congrArg Sum.inr hab |>.trans hb.symm)))).1
  let g : F ⊕ F → F × F :=
    Sum.elim (fun x : F ↦ (x, x ^ 2 + c₁)) (fun y : F ↦ (y, y ^ 2 + c₂))
  have hcol_sub : ∀ {e : Finset (F ⊕ F)}, e ∈ H.edges →
      ∀ {v₁ v₂ v₃ : F ⊕ F}, v₁ ∈ e → v₂ ∈ e → v₃ ∈ e →
      Collinear F ({g v₁, g v₂, g v₃} : Set (F × F)) := by
    intro e he v₁ v₂ v₃ hv₁ hv₂ hv₃
    refine (hcol _ he).subset fun _ hp ↦ ?_
    rcases hp with rfl | rfl | rfl
    · exact ⟨v₁, hv₁, rfl⟩
    · exact ⟨v₂, hv₂, rfl⟩
    · exact ⟨v₃, hv₃, rfl⟩
  have hrm := fun i j ↦ Finset.mem_image_of_mem f
    ((UniformHypergraph.mem_rowEdge_iff (r := 3) (i := i) (v := (i, j))).mpr rfl)
  have hcm := fun i j ↦ Finset.mem_image_of_mem f
    ((UniformHypergraph.mem_colEdge_iff (r := 3) (j := j) (v := (i, j))).mpr rfl)
  have hpair_ne : ∀ {i₁ k₁ i₂ k₂ : Fin 3}, (i₁ ≠ i₂ ∨ k₁ ≠ k₂) → (i₁, π k₁) ≠ (i₂, π k₂) :=
    fun hik hEq ↦ let h := Prod.mk.injEq .. |>.mp hEq; hik.elim (· h.1) (· (hπ_inj h.2))
  obtain ⟨hk₁_ne, hk₁_eq⟩ := crossProduct_two_ne_zero_of_shiftedParabola c₁
    (hinl_ne (hpair_ne (Or.inl (by decide))) hx₁ hx₂)
    (hinl_ne (hpair_ne (Or.inr (by decide))) hx₄ hx₅)
    (hinl_ne (hpair_ne (Or.inl (by decide))) hx₁ hx₄)
    (hinl_ne (hpair_ne (Or.inl (by decide))) hx₁ hx₅)
    (by simpa [g, hx₁, hx₂, hy₁] using
      hcol_sub (hC_edge (π 1)) (hcm 0 (π 1)) (hcm 2 (π 1)) (hcm 1 (π 1)))
    (by simpa [g, hx₄, hx₅, hy₁] using
      hcol_sub (hR_edge 1) (hrm 1 (π 0)) (hrm 1 (π 2)) (hrm 1 (π 1)))
  obtain ⟨hk₂_ne, hk₂_eq⟩ := crossProduct_two_ne_zero_of_shiftedParabola c₁
    (hinl_ne (hpair_ne (Or.inr (by decide))) hx₂ hx₃)
    (hinl_ne (hpair_ne (Or.inl (by decide))) hx₅ hx₆)
    (hinl_ne (hpair_ne (Or.inl (by decide))) hx₂ hx₅)
    (hinl_ne (hpair_ne (Or.inl (by decide))) hx₂ hx₆)
    (by simpa [g, hx₂, hx₃, hy₂] using
      hcol_sub (hR_edge 2) (hrm 2 (π 1)) (hrm 2 (π 0)) (hrm 2 (π 2)))
    (by simpa [g, hx₅, hx₆, hy₂] using
      hcol_sub (hC_edge (π 2)) (hcm 1 (π 2)) (hcm 0 (π 2)) (hcm 2 (π 2)))
  obtain ⟨hk₃_ne, hk₃_eq⟩ := crossProduct_two_ne_zero_of_shiftedParabola c₁
    (hinl_ne (hpair_ne (Or.inl (by decide))) hx₃ hx₄)
    (hinl_ne (hpair_ne (Or.inr (by decide))) hx₆ hx₁)
    (hinl_ne (hpair_ne (Or.inl (by decide))) hx₃ hx₆)
    (hinl_ne (hpair_ne (Or.inl (by decide))) hx₃ hx₁)
    (by simpa [g, hx₃, hx₄, hy₀] using
      hcol_sub (hC_edge (π 0)) (hcm 2 (π 0)) (hcm 1 (π 0)) (hcm 0 (π 0)))
    (by simpa [g, hx₆, hx₁, hy₀] using
      hcol_sub (hR_edge 0) (hrm 0 (π 2)) (hrm 0 (π 1)) (hrm 0 (π 0)))
  have hpas := EuclideanGeometry.pascal_theorem h2 hMsym hMdet
    (hM x₁) (hM x₂) (hM x₃) (hM x₄) (hM x₅) (hM x₆)
  rw [hk₁_eq, hk₂_eq, hk₃_eq, det_smul_rows, det_toProj_shiftedParabola c₂ y₁ y₂ y₀] at hpas
  have hnz : (y₂ - y₁) * (y₀ - y₁) * (y₀ - y₂) ≠ 0 := mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (hy_ne (by decide) hy₂ hy₁))
      (sub_ne_zero.mpr (hy_ne (by decide) hy₀ hy₁)))
    (sub_ne_zero.mpr (hy_ne (by decide) hy₀ hy₂))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hk₁_ne hk₂_ne) hk₃_ne) hnz hpas

/-- **Pascal grid-exclusion theorem (`(2, 1)` orientation)**: over any field `F` with
`(2 : F) ≠ 0`, no `3`-uniform hypergraph on `F ⊕ F` whose hyperedges are collinear under
`twoParabolaPt` and each contain two `Sum.inl` vertices embeds `gridHypergraph 3`. -/
theorem not_embeds_gridHypergraph_three_of_two_inl (h2 : (2 : F) ≠ 0)
    {H : UniformHypergraph 3 (F ⊕ F)}
    (hcol : ∀ e ∈ H.edges, Collinear F (twoParabolaPt '' (e : Set (F ⊕ F))))
    (hleft : ∀ e ∈ H.edges, #(e.filter (fun v ↦ v.isLeft = true)) = 2) :
    ¬ (UniformHypergraph.gridHypergraph 3).Embeds H := by
  have himg : ∀ e : Finset (F ⊕ F),
      Sum.elim (fun x : F ↦ (x, x ^ 2 + 0)) (fun y : F ↦ (y, y ^ 2 + 1)) '' (e : Set (F ⊕ F)) =
        twoParabolaPt '' (e : Set (F ⊕ F)) := fun e ↦ by
    ext p; simp only [Set.mem_image, Finset.mem_coe]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    cases v <;> simp [parabolaPt_def, shiftedParabolaPt_def]
  exact not_embeds_gridHypergraph_three_of_parabolas h2 parabolaConicMatrix
    parabolaConicMatrix_isSymm (by rw [parabolaConicMatrix_det]; exact neg_ne_zero.mpr h2)
    (fun x ↦ by simpa [parabolaPt_def] using isOnConic_parabolaConicMatrix x)
    (fun e he ↦ (himg e).symm ▸ hcol e he) hleft

private lemma embeds_mapEquiv_mp {r : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (σ : V ≃ W)
    (hemb : F.Embeds H) : F.Embeds (H.mapEquiv σ) := by
  rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  refine UniformHypergraph.embeds_iff.mpr ⟨σ ∘ f,
    UniformHypergraph.isEmbed_iff.mpr ⟨σ.injective.comp hinj,
    UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have himg : e.image (σ ∘ f) = (e.image f).map σ.toEmbedding := by
    ext v; simp only [Finset.mem_image, Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨f a, ⟨a, ha, rfl⟩, h⟩,
      fun ⟨_, ⟨a, ha, ha'⟩, h⟩ ↦ ⟨a, ha, ha' ▸ h⟩⟩
  rw [himg, UniformHypergraph.map_mem_mapEquiv_edges_iff]
  exact (UniformHypergraph.isHom_iff.mp hhom) e he

/-- Target isomorphism invariance for `UniformHypergraph.Embeds`: pushing the target hypergraph
forward along `σ : V ≃ W` preserves and reflects embeddings. -/
theorem embeds_mapEquiv_iff {r : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (σ : V ≃ W) :
    F.Embeds (H.mapEquiv σ) ↔ F.Embeds H := by
  refine ⟨fun hemb ↦ ?_, embeds_mapEquiv_mp σ⟩
  have h := embeds_mapEquiv_mp σ.symm hemb
  rwa [UniformHypergraph.mapEquiv_trans, Equiv.self_trans_symm,
    UniformHypergraph.mapEquiv_id] at h

/-- **Pascal grid-exclusion theorem (`(1, 2)` orientation)**: over any field `F` with
`(2 : F) ≠ 0`, no `3`-uniform hypergraph on `F ⊕ F` whose hyperedges are collinear under
`twoParabolaPt` and each contain two `Sum.inr` vertices embeds `gridHypergraph 3`. -/
theorem not_embeds_gridHypergraph_three_of_two_inr (h2 : (2 : F) ≠ 0)
    {H : UniformHypergraph 3 (F ⊕ F)}
    (hcol : ∀ e ∈ H.edges, Collinear F (twoParabolaPt '' (e : Set (F ⊕ F))))
    (hright : ∀ e ∈ H.edges, #(e.filter (fun v ↦ v.isRight = true)) = 2) :
    ¬ (UniformHypergraph.gridHypergraph 3).Embeds H := by
  let σ : F ⊕ F ≃ F ⊕ F := Equiv.sumComm F F
  rw [← embeds_mapEquiv_iff σ]
  refine not_embeds_gridHypergraph_three_of_parabolas h2 (c₂ := 0) shiftedParabolaConicMatrix
    shiftedParabolaConicMatrix_isSymm
    (by rw [shiftedParabolaConicMatrix_det]; exact neg_ne_zero.mpr h2)
    (fun y ↦ by simpa [shiftedParabolaPt_def] using isOnConic_shiftedParabolaConicMatrix y)
    (fun e' he' ↦ ?_) (fun e' he' ↦ ?_)
  · rw [UniformHypergraph.mem_mapEquiv_edges_iff] at he'
    have himg : Sum.elim (fun x : F ↦ (x, x ^ 2 + 1)) (fun y : F ↦ (y, y ^ 2 + 0)) ''
        (e' : Set (F ⊕ F)) =
          twoParabolaPt '' ((e'.map σ.symm.toEmbedding : Finset (F ⊕ F)) : Set (F ⊕ F)) := by
      ext p; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨fun ⟨v, hv, hp⟩ ↦ ⟨σ.symm v, ⟨v, hv, rfl⟩, ?_⟩,
        fun ⟨w, ⟨v, hv, hw⟩, hp⟩ ↦ ⟨v, hv, ?_⟩⟩
      · rw [← hp]; cases v <;> simp [σ, parabolaPt_def, shiftedParabolaPt_def]
      · rw [← hp, ← hw]; cases v <;> simp [σ, parabolaPt_def, shiftedParabolaPt_def]
    rw [himg]; exact hcol _ he'
  · rw [UniformHypergraph.mem_mapEquiv_edges_iff] at he'
    have hmap : e'.filter (fun v ↦ v.isLeft = true) =
        ((e'.map σ.symm.toEmbedding).filter (fun v ↦ v.isRight = true)).map σ.toEmbedding := by
      ext v; simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨hv, hvL⟩
        refine ⟨σ.symm v, ⟨⟨v, hv, rfl⟩, ?_⟩, σ.apply_symm_apply v⟩
        cases v <;> simp [σ] at hvL ⊢
      · rintro ⟨w, ⟨⟨v, hv, hvw⟩, hwR⟩, rfl⟩
        exact ⟨by rw [← hvw, σ.apply_symm_apply] at *; exact hv,
          by cases w <;> simp [σ] at hwR ⊢⟩
    rw [hmap, Finset.card_map]; exact hright _ he'

/-- **Unified Pascal grid-exclusion theorem**: over any field `F` with `(2 : F) ≠ 0`, any
`3`-uniform hypergraph on `F ⊕ F` whose hyperedges are collinear under `twoParabolaPt` and have
uniform `(2, 1)` or `(1, 2)` parabola-split avoids `gridHypergraph 3`. -/
theorem not_embeds_gridHypergraph_three_of_collinear (h2 : (2 : F) ≠ 0)
    {H : UniformHypergraph 3 (F ⊕ F)}
    (hcol : ∀ e ∈ H.edges, Collinear F (twoParabolaPt '' (e : Set (F ⊕ F))))
    (hsplit : (∀ e ∈ H.edges, #(e.filter (fun v ↦ v.isLeft = true)) = 2) ∨
      (∀ e ∈ H.edges, #(e.filter (fun v ↦ v.isRight = true)) = 2)) :
    ¬ (UniformHypergraph.gridHypergraph 3).Embeds H :=
  hsplit.elim (not_embeds_gridHypergraph_three_of_two_inl h2 hcol)
    (not_embeds_gridHypergraph_three_of_two_inr h2 hcol)

end PascalGridExclusion

/-! ### Collinear `(2, 1)`-split linearity criterion -/

section FieldLinearity

variable {F : Type*} [Field F]

/-- Any `3`-uniform hypergraph on `F ⊕ F` whose edges are collinear under `twoParabolaPt`, each
contain two `Sum.inl` vertices, and have distinct `Sum.inl` projections is linear. -/
theorem isLinear_of_two_inl_collinear {H : UniformHypergraph 3 (F ⊕ F)}
    (hcol : ∀ e ∈ H.edges, Collinear F (twoParabolaPt '' (e : Set (F ⊕ F))))
    (hleft : ∀ e ∈ H.edges, #(e.filter (fun v ↦ v.isLeft = true)) = 2)
    (huniq : ∀ ⦃e₁ e₂ : Finset (F ⊕ F)⦄, e₁ ∈ H.edges → e₂ ∈ H.edges →
      e₁.filter (fun v ↦ v.isLeft = true) = e₂.filter (fun v ↦ v.isLeft = true) → e₁ = e₂) :
    H.IsLinear := by
  classical
  rw [UniformHypergraph.isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  by_contra hlt
  have hge : 2 ≤ #(e₁ ∩ e₂) := by omega
  have h12 : #(e₁.filter (fun v ↦ v.isLeft = true) ∩ e₂.filter (fun v ↦ v.isLeft = true)) ≤ 1 := by
    by_contra hL2
    have hLge : 2 ≤ #(e₁.filter (fun v ↦ v.isLeft = true) ∩
        e₂.filter (fun v ↦ v.isLeft = true)) := by omega
    have hL1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [hleft e₁ he₁]; exact hLge)
    have hL2' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [hleft e₂ he₂]; exact hLge)
    exact hne (huniq he₁ he₂ (hL1.symm.trans hL2'))
  have hright : ∀ e ∈ H.edges, #(e.filter (fun v ↦ v.isRight = true)) = 1 := fun e he ↦ by
    have := filter_isLeft_add_isRight e; have := hleft e he; have := H.edge_card e he; omega
  have hpart : e₁ ∩ e₂ = (e₁.filter (fun v ↦ v.isLeft = true) ∩
      e₂.filter (fun v ↦ v.isLeft = true)) ∪
      (e₁.filter (fun v ↦ v.isRight = true) ∩ e₂.filter (fun v ↦ v.isRight = true)) := by
    ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
    cases v <;> simp
  have hu := Finset.card_union_le
    (e₁.filter (fun v ↦ v.isLeft = true) ∩ e₂.filter (fun v ↦ v.isLeft = true))
    (e₁.filter (fun v ↦ v.isRight = true) ∩ e₂.filter (fun v ↦ v.isRight = true))
  rw [← hpart] at hu
  have hR_le : #(e₁.filter (fun v ↦ v.isRight = true) ∩
      e₂.filter (fun v ↦ v.isRight = true)) ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (hright e₁ he₁).le
  obtain ⟨u, hu'⟩ := Finset.card_pos.mp (by omega : 0 <
    #(e₁.filter (fun v ↦ v.isLeft = true) ∩ e₂.filter (fun v ↦ v.isLeft = true)))
  obtain ⟨w, hw'⟩ := Finset.card_pos.mp (by omega : 0 <
    #(e₁.filter (fun v ↦ v.isRight = true) ∩ e₂.filter (fun v ↦ v.isRight = true)))
  rcases Finset.mem_inter.mp hu' with ⟨hu₁, hu₂⟩
  rcases Finset.mem_inter.mp hw' with ⟨hw₁, hw₂⟩
  rcases Finset.mem_filter.mp hu₁ with ⟨hue₁, huL⟩
  have hue₂ : u ∈ e₂ := (Finset.mem_filter.mp hu₂).1
  rcases Finset.mem_filter.mp hw₁ with ⟨hwe₁, hwR⟩
  have hwe₂ : w ∈ e₂ := (Finset.mem_filter.mp hw₂).1
  cases hu_eq : u with
  | inr _ => simp [hu_eq] at huL
  | inl a =>
    cases hw_eq : w with
    | inl _ => simp [hw_eq] at hwR
    | inr c =>
      subst hu_eq; subst hw_eq
      have hother : ∀ {e : Finset (F ⊕ F)}, e ∈ H.edges → Sum.inl a ∈ e →
          ∃ b : F, a ≠ b ∧ Sum.inl b ∈ e := fun {e} he hae ↦ by
        have haF : Sum.inl a ∈ e.filter (fun v ↦ v.isLeft = true) :=
          Finset.mem_filter.mpr ⟨hae, rfl⟩
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem haF, hleft e he]; decide)
        rcases Finset.mem_erase.mp hv with ⟨hvne, hvF⟩
        rcases Finset.mem_filter.mp hvF with ⟨hve, hvL⟩
        cases hv_eq : v with
        | inr _ => simp [hv_eq] at hvL
        | inl b => subst hv_eq; exact ⟨b, fun h ↦ hvne (by rw [h]), hve⟩
      obtain ⟨b₁, hab₁, hb₁⟩ := hother he₁ hue₁
      obtain ⟨b₂, hab₂, hb₂⟩ := hother he₂ hue₂
      have mkCol : ∀ {e : Finset (F ⊕ F)} {b : F}, e ∈ H.edges → Sum.inl a ∈ e →
          Sum.inl b ∈ e → Sum.inr c ∈ e →
          Collinear F ({parabolaPt a, parabolaPt b, shiftedParabolaPt c} : Set (F × F)) :=
        fun {e b} he hae hbe hce ↦ (hcol e he).subset (fun _ hp ↦ by
          rcases hp with rfl | rfl | rfl
          exacts [⟨Sum.inl a, hae, twoParabolaPt_inl a⟩,
            ⟨Sum.inl b, hbe, twoParabolaPt_inl b⟩,
            ⟨Sum.inr c, hce, twoParabolaPt_inr c⟩])
      have hb_eq := eq_of_collinear_parabolaPt_shiftedParabolaPt hab₁ hab₂
        (mkCol he₁ hue₁ hb₁ hwe₁) (mkCol he₂ hue₂ hb₂ hwe₂)
      have hsub_eq : ∀ {e : Finset (F ⊕ F)} {b : F}, e ∈ H.edges → Sum.inl a ∈ e →
          Sum.inl b ∈ e → a ≠ b →
          e.filter (fun v ↦ v.isLeft = true) = {Sum.inl a, Sum.inl b} :=
        fun {e b} he hae hbe hab ↦ by
          have haF : Sum.inl a ∈ e.filter (fun v ↦ v.isLeft = true) :=
            Finset.mem_filter.mpr ⟨hae, rfl⟩
          have hbF : Sum.inl b ∈ e.filter (fun v ↦ v.isLeft = true) :=
            Finset.mem_filter.mpr ⟨hbe, rfl⟩
          exact (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨haF, Finset.singleton_subset_iff.mpr hbF⟩)
            (by rw [hleft e he, Finset.card_pair (fun h ↦ hab (Sum.inl_injective h))])).symm
      exact hne (huniq he₁ he₂ (by
        rw [hsub_eq he₁ hue₁ hb₁ hab₁, hsub_eq he₂ hue₂ hb₂ hab₂, hb_eq]))

end FieldLinearity

/-! ### Finite-field secant roots and the two-parabola hypergraphs -/

section SecantRoots

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The set of coordinates `x ∈ F` such that `(x, x^2 + 1) ∈ V_2` lies on the secant line through
`{(a, a^2), (b, b^2)}` (`p = {a, b}`). -/
def secantRoots (p : Finset F) : Finset F :=
  Finset.univ.filter fun x : F ↦ x ^ 2 - (p.sum id) * x + (p.prod id + 1) = 0

/-- Definitional unfolding of `secantRoots`. -/
lemma secantRoots_def (p : Finset F) :
    secantRoots p = Finset.univ.filter fun x : F ↦ x ^ 2 - (p.sum id) * x + (p.prod id + 1) = 0 :=
  by rfl

/-- Membership characterization for `secantRoots p`. -/
@[simp, grind =]
theorem mem_secantRoots_iff {p : Finset F} {x : F} :
    x ∈ secantRoots p ↔ x ^ 2 - (p.sum id) * x + (p.prod id + 1) = 0 := by
  rw [secantRoots_def, Finset.mem_filter]; simp

/-- For distinct `a ≠ b`, `x ∈ secantRoots {a, b}` iff `{parabolaPt a, parabolaPt b,
shiftedParabolaPt x}` is collinear. -/
theorem mem_secantRoots_pair_iff {a b : F} (hab : a ≠ b) (x : F) :
    x ∈ secantRoots {a, b} ↔
      Collinear F ({parabolaPt a, parabolaPt b, shiftedParabolaPt x} : Set (F × F)) := by
  rw [mem_secantRoots_iff, Finset.sum_pair hab, Finset.prod_pair hab]
  simp only [id_eq]
  exact (collinear_parabolaPt_shiftedParabolaPt_iff hab x).symm

/-- In characteristic $\ne 2$, `(secantRoots {a, b}).Nonempty ↔ IsSquare ((a - b)^2 - 4)` for
distinct `a ≠ b`. -/
theorem nonempty_secantRoots_pair_iff (h2 : (2 : F) ≠ 0) {a b : F} (hab : a ≠ b) :
    (secantRoots {a, b}).Nonempty ↔ IsSquare ((a - b) ^ 2 - 4) := by
  simp_rw [Finset.Nonempty, mem_secantRoots_pair_iff hab]
  exact exists_collinear_parabolaPt_shiftedParabolaPt_iff h2 hab

/-- In characteristic $\ne 2$, `#(secantRoots {a, b}) = quadraticChar F ((a - b)^2 - 4) + 1` for
distinct `a ≠ b`. -/
theorem card_secantRoots_pair (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    (#(secantRoots {a, b}) : ℤ) = quadraticChar F ((a - b) ^ 2 - 4) + 1 := by
  let σ : F ≃ F := (Equiv.mulLeft₀ (2 : F) (Ring.two_ne_zero hF)).trans (Equiv.subRight (a + b))
  have hbij : #(secantRoots {a, b}) = #{y : F | y ^ 2 = (a - b) ^ 2 - 4}.toFinset := by
    refine Finset.card_bij (fun x _ ↦ σ x) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
    · intro x hx
      rw [mem_secantRoots_iff, Finset.sum_pair hab, Finset.prod_pair hab] at hx
      simp only [id_eq] at hx
      rw [secant_quadratic_iff_sq_eq (Ring.two_ne_zero hF)] at hx
      simpa [σ] using hx
    · intro y hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      rw [mem_secantRoots_iff, Finset.sum_pair hab, Finset.prod_pair hab]
      simp only [id_eq]
      rw [secant_quadratic_iff_sq_eq (Ring.two_ne_zero hF)]
      have hy' : y ^ 2 = (a - b) ^ 2 - 4 := by simpa using hy
      have hσ : 2 * σ.symm y - (a + b) = σ (σ.symm y) := rfl
      rw [hσ, σ.apply_symm_apply]; exact hy'
  rw [hbij]; exact quadraticChar_card_sqrts hF ((a - b) ^ 2 - 4)

/-- In characteristic $\ne 2$, `#(secantRoots {a, b}) = 2` iff
`quadraticChar F ((a - b)^2 - 4) = 1`. -/
theorem card_secantRoots_pair_eq_two_iff (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    #(secantRoots {a, b}) = 2 ↔ quadraticChar F ((a - b) ^ 2 - 4) = 1 := by
  have hc := card_secantRoots_pair hF hab
  exact ⟨fun h2 ↦ by omega, fun h1 ↦ by omega⟩

/-- A secant line meeting $V_2$ in at least two distinct points uniquely determines its
`2`-element intersection pair on $V_1$. -/
theorem eq_of_secantRoots_eq {p₁ p₂ : Finset F}
    (hp₁ : #p₁ = 2) (hp₂ : #p₂ = 2) (hroots : 2 ≤ #(secantRoots p₁))
    (heq : secantRoots p₁ = secantRoots p₂) : p₁ = p₂ := by
  rcases Finset.card_eq_two.mp hp₁ with ⟨a₁, b₁, hab₁, rfl⟩
  rcases Finset.card_eq_two.mp hp₂ with ⟨a₂, b₂, hab₂, rfl⟩
  rcases Finset.one_lt_card.mp (by omega : 1 < #(secantRoots {a₁, b₁})) with
    ⟨c₁, hc₁, c₂, hc₂, hcne⟩
  have hc₁' : c₁ ∈ secantRoots {a₂, b₂} := heq ▸ hc₁
  have hc₂' : c₂ ∈ secantRoots {a₂, b₂} := heq ▸ hc₂
  rw [mem_secantRoots_pair_iff hab₁] at hc₁ hc₂
  rw [mem_secantRoots_pair_iff hab₂] at hc₁' hc₂'
  rcases pair_eq_of_collinear_two_shiftedParabolaPt hab₁ hab₂ hcne hc₁ hc₂ hc₁' hc₂' with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.pair_comm a₁ b₁

/-- Hyperedge attached to a `2`-element subset `p ⊆ F` when `secantRoots p` is nonempty:
`{Sum.inl a, Sum.inl b, Sum.inr c}` for a chosen intersection `c ∈ secantRoots p`. -/
noncomputable def secantEdge (p : Finset F) : Finset (F ⊕ F) :=
  if hp : (secantRoots p).Nonempty then insert (Sum.inr hp.choose) (p.image Sum.inl) else ∅

/-- Definitional unfolding of `secantEdge`. -/
lemma secantEdge_def (p : Finset F) :
    secantEdge p =
      if hp : (secantRoots p).Nonempty then insert (Sum.inr hp.choose) (p.image Sum.inl) else ∅ :=
  by rfl

/-- Left-projection filter of `secantEdge p` when `secantRoots p` is nonempty. -/
theorem filter_isLeft_secantEdge {p : Finset F} (hp : (secantRoots p).Nonempty) :
    (secantEdge p).filter (fun v ↦ v.isLeft = true) = p.image Sum.inl := by
  rw [secantEdge_def]
  split_ifs
  ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨rfl | ⟨a, ha, rfl⟩, hv⟩
    · simp at hv
    · exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Or.inr ⟨a, ha, rfl⟩, rfl⟩

/-- When `#p = 2` and `(secantRoots p).Nonempty`, `secantEdge p` has cardinality `3`. -/
theorem card_secantEdge {p : Finset F} (hp2 : #p = 2) (hp : (secantRoots p).Nonempty) :
    #(secantEdge p) = 3 := by
  rw [secantEdge_def]
  split_ifs
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Sum.inl_injective, hp2]

/-- The three points of `secantEdge p` under `twoParabolaPt` are collinear in `F × F`. -/
theorem collinear_secantEdge {p : Finset F} (hp2 : #p = 2) (hp : (secantRoots p).Nonempty) :
    Collinear F (twoParabolaPt '' (secantEdge p : Set (F ⊕ F))) := by
  rcases Finset.card_eq_two.mp hp2 with ⟨a, b, hab, rfl⟩
  have hcol := (mem_secantRoots_pair_iff hab hp.choose).mp hp.choose_spec
  have himg : twoParabolaPt '' (secantEdge {a, b} : Set (F ⊕ F)) =
      {parabolaPt a, parabolaPt b, shiftedParabolaPt hp.choose} := by
    rw [secantEdge_def]
    split_ifs
    ext q
    simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton, twoParabolaPt_inr, twoParabolaPt_inl,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [himg]; exact hcol

end SecantRoots

section ParabolaHypergraphDefs

/-- The **two-parabola `3`-uniform hypergraph** on `F ⊕ F` (Section 2 of Solymosi): vertices are
$V_1 \sqcup V_2$, and each secant of $V_1$ meeting $V_2$ contributes one collinear triple
`{Sum.inl a, Sum.inl b, Sum.inr c}`. -/
noncomputable def parabolaHypergraph (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    UniformHypergraph 3 (F ⊕ F) where
  edges :=
    (((Finset.univ : Finset F).powersetCard 2).filter fun p ↦ (secantRoots p).Nonempty).image
      secantEdge
  edge_card e he := by
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hp2, hne⟩
    exact card_secantEdge (Finset.mem_powersetCard.mp hp2).2 hne

/-- Definitional unfolding of `parabolaHypergraph`. -/
lemma parabolaHypergraph_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (parabolaHypergraph F).edges =
      (((Finset.univ : Finset F).powersetCard 2).filter
        fun p ↦ (secantRoots p).Nonempty).image secantEdge := by rfl

/-- Subhypergraph of `parabolaHypergraph F` retaining only the secants of $V_1$ that intersect
$V_2$ in two distinct points. -/
noncomputable def parabolaTwoPointHypergraph (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    UniformHypergraph 3 (F ⊕ F) where
  edges :=
    (((Finset.univ : Finset F).powersetCard 2).filter fun p ↦ #(secantRoots p) = 2).image
      secantEdge
  edge_card e he := by
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hp2, hcard⟩
    exact card_secantEdge (Finset.mem_powersetCard.mp hp2).2 (Finset.card_pos.mp (by omega))

/-- Definitional unfolding of `parabolaTwoPointHypergraph`. -/
lemma parabolaTwoPointHypergraph_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (parabolaTwoPointHypergraph F).edges =
      (((Finset.univ : Finset F).powersetCard 2).filter
        fun p ↦ #(secantRoots p) = 2).image secantEdge := by rfl

/-- The `2`-element subsets of $V_2$ (`F`) carved out by the two-intersection secants of $V_1$
(the graph $H \subset \binom{[q]}{2}$ in Section 2 of Solymosi). -/
def secantPairsOnV2 (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (Finset F) :=
  (((Finset.univ : Finset F).powersetCard 2).filter fun p ↦ #(secantRoots p) = 2).image secantRoots

/-- Definitional unfolding of `secantPairsOnV2`. -/
lemma secantPairsOnV2_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    secantPairsOnV2 F =
      (((Finset.univ : Finset F).powersetCard 2).filter
        fun p ↦ #(secantRoots p) = 2).image secantRoots := by rfl

end ParabolaHypergraphDefs

end Papers.arxiv_2504_16973

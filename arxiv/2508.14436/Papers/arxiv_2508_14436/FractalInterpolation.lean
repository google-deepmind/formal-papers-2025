module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asheesh Kumar Yadav, Himanshu Kumar,
Saurabh Verma, and Bilel Selmi, "Barnsley-Navascués fractal operators on Banach spaces on the
Sierpiński gasket", arXiv:2508.14436 (v2), https://arxiv.org/abs/2508.14436.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.ReadBajraktarevic
public import Papers.arxiv_2508_14436.SierpinskiGasket

/-!
# Fractal Interpolation Functions and $\alpha$-Fractal Functions on the Sierpiński Gasket

This module formalizes continuous fractal interpolation functions (FIFs), their skew-product
graph self-similarity, and Navascués $\alpha$-fractal functions
$f^\alpha_{N,b} \in C(SG, \mathbb{R})$ on the Sierpiński gasket from Section 2 of Asheesh Kumar
Yadav, Himanshu Kumar, Saurabh Verma, and Bilel Selmi, *Barnsley-Navascués fractal operators on
Banach spaces on the Sierpiński gasket* (`arXiv:2508.14436v2`).

## Main declarations

- **Scaling sup-norm and continuous fractal interpolation functions**:
  `Papers.arxiv_2508_14436.sgSupNorm`, `Papers.arxiv_2508_14436.existsUnique_sgFIF`,
  `Papers.arxiv_2508_14436.sgFIF`, `Papers.arxiv_2508_14436.sgFIF_sgVertexSet`,
  `Papers.arxiv_2508_14436.sgFIF_eq_on_sgCell`, `Papers.arxiv_2508_14436.sgFIF_sgSubMap`,
  `Papers.arxiv_2508_14436.sgSkewMap`, `Papers.arxiv_2508_14436.sgFIFGraph`,
  `Papers.arxiv_2508_14436.iUnion_sgSkewMap_sgFIFGraph_eq`,
  `Papers.arxiv_2508_14436.eq_sgFIF_of_selfReferential`.
- **Navascués $\alpha$-fractal functions on $C(SG, \mathbb{R})$**:
  `Papers.arxiv_2508_14436.existsUnique_sgAlphaFractal`,
  `Papers.arxiv_2508_14436.sgAlphaFractal`,
  `Papers.arxiv_2508_14436.sgAlphaFractal_sgVertexSet`,
  `Papers.arxiv_2508_14436.sgAlphaFractal_sgVertexPt`,
  `Papers.arxiv_2508_14436.sgAlphaFractal_sgSubMap`,
  `Papers.arxiv_2508_14436.sgAlphaFractal_eq_on_sgCell`,
  `Papers.arxiv_2508_14436.eq_sgAlphaFractal_of_selfReferential`,
  `Papers.arxiv_2508_14436.eq_sgAlphaFractal_of_sgSubMap`,
  `Papers.arxiv_2508_14436.sgAlphaFractal_add`, `Papers.arxiv_2508_14436.sgAlphaFractal_smul`,
  `Papers.arxiv_2508_14436.sgAlphaFractal_sub`, `Papers.arxiv_2508_14436.sgAlphaFractal_zero`,
  `Papers.arxiv_2508_14436.sgAlphaFractal_eq_self_of_eq`,
  `Papers.arxiv_2508_14436.sgAlphaFractal_self`,
  `Papers.arxiv_2508_14436.sgAlphaFractal_zero_scale`,
  `Papers.arxiv_2508_14436.norm_sgAlphaFractal_sub_le_mul`,
  `Papers.arxiv_2508_14436.norm_sgAlphaFractal_sub_le`.

## Source correspondence

- Skew-product IFS $W_w(x, z) = (L_w(x), \alpha_w(x) z + q_w(x))$ and existence and uniqueness of
  the fractal interpolation function $g_* : SG \to \mathbb{R}$ matching $B : V_N \to \mathbb{R}$
  (`main2.tex`, Section 2, lines 153–180, Theorem 2.1,
  `arXiv:2508.14436v2`): `sgSupNorm`, `sgSkewMap`, `existsUnique_sgFIF`, `sgFIF`,
  `sgFIF_sgVertexSet`, `sgFIF_eq_on_sgCell`, `sgFIF_sgSubMap`, `sgFIFGraph`,
  `iUnion_sgSkewMap_sgFIFGraph_eq`.
- Navascués $\alpha$-fractal function $f^\alpha_{N,b} : SG \to \mathbb{R}$ and self-referential
  equation (`main2.tex`, Section 2, lines 181–185,
  `arXiv:2508.14436v2`): `existsUnique_sgAlphaFractal`, `sgAlphaFractal`,
  `sgAlphaFractal_sgVertexSet`, `sgAlphaFractal_eq_on_sgCell`, `sgAlphaFractal_sgSubMap`,
  `eq_sgAlphaFractal_of_selfReferential`, `sgAlphaFractal_add`, `sgAlphaFractal_smul`,
  `norm_sgAlphaFractal_sub_le_mul`, `norm_sgAlphaFractal_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_14436

open Dynamics Set TopologicalSpace
open scoped NNReal

section FractalInterpolationAndAlphaFractal

/-- Maximum uniform norm $\|\alpha\|_\infty := \max_{w \in (\mathrm{Fin}\,3)^N} \|\alpha_w\|_\infty$
of a family of continuous scaling functions $\alpha : (\mathrm{Fin}\,3)^N \to C(SG, \mathbb{R})$. -/
noncomputable def sgSupNorm {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w ↦ ‖α w‖)

lemma sgSupNorm_def {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) :
    sgSupNorm α = Finset.univ.sup' Finset.univ_nonempty (fun w ↦ ‖α w‖) := rfl

/-- Each component uniform norm $\|\alpha_w\|_\infty$ is bounded above by `sgSupNorm α`. -/
theorem norm_le_sgSupNorm {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ))
    (w : Fin N → Fin 3) : ‖α w‖ ≤ sgSupNorm α :=
  Finset.le_sup' (fun u ↦ ‖α u‖) (Finset.mem_univ w)

/-- Pointwise bound $|\alpha_w(x)| \le \|\alpha\|_\infty$ on $SG$. -/
theorem abs_apply_le_sgSupNorm {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ))
    (w : Fin N → Fin 3) (x : sierpinskiGasket) : |α w x| ≤ sgSupNorm α :=
  (Real.norm_eq_abs (α w x) ▸ (α w).norm_coe_le_norm x).trans (norm_le_sgSupNorm α w)

/-- Nonnegativity $0 \le \|\alpha\|_\infty$ of `sgSupNorm`. -/
theorem sgSupNorm_nonneg {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) :
    0 ≤ sgSupNorm α :=
  (norm_nonneg (α (fun _ ↦ 0))).trans (norm_le_sgSupNorm α (fun _ ↦ 0))

/-- Upper-bound characterization of `sgSupNorm`:
$\max_w \|\alpha_w\|_\infty < C \iff \forall w,\, \|\alpha_w\|_\infty < C$. -/
@[simp, grind =] theorem sgSupNorm_lt_iff {N : ℕ} {α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)}
    {C : ℝ} : sgSupNorm α < C ↔ ∀ w : Fin N → Fin 3, ‖α w‖ < C := by
  rw [sgSupNorm_def, Finset.sup'_lt_iff]; simp

@[simp, grind =] lemma sgSupNorm_zero (N : ℕ) :
    sgSupNorm (0 : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) = 0 := by
  rw [sgSupNorm_def]
  exact le_antisymm ((Finset.sup'_le_iff _ _).mpr fun _ _ ↦ by simp)
    ((by simp : (0 : ℝ) ≤ ‖(0 : C(sierpinskiGasket, ℝ))‖).trans
      (Finset.le_sup' (fun w : Fin N → Fin 3 ↦ ‖(0 : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) w‖)
        (Finset.mem_univ (fun _ ↦ 0))))

/-- Every point $x \in SG$ lies in at least one level-$N$ cell $L_w(SG)$. -/
theorem exists_mem_sgCell {N : ℕ} (x : sierpinskiGasket) :
    ∃ w : Fin N → Fin 3, x.1 ∈ sgCell w := by
  have hx : x.1 ∈ ⋃ w : Fin N → Fin 3, sgCell w := by
    rw [← sierpinskiGasket_eq_iUnion_sgCell N]; exact x.2
  exact mem_iUnion.mp hx

private noncomputable def sgLocalBranch {N : ℕ}
    (α q : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) (g : C(sierpinskiGasket, ℝ))
    (w : Fin N → Fin 3) (x : sierpinskiGasket) : ℝ := by
  classical
  exact if hx : x.1 ∈ sgCell w then
    let u : sierpinskiGasket := ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩
    α w u * g u + q w u
  else 0

private lemma sgLocalBranch_of_mem {N : ℕ}
    (α q : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) (g : C(sierpinskiGasket, ℝ))
    {w : Fin N → Fin 3} {x : sierpinskiGasket} (hx : x.1 ∈ sgCell w) :
    sgLocalBranch α q g w x =
      α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
        g ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ +
      q w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ := by
  classical simp [sgLocalBranch, hx]

private lemma continuousOn_sgLocalBranch {N : ℕ}
    (α q : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) (g : C(sierpinskiGasket, ℝ))
    (w : Fin N → Fin 3) :
    ContinuousOn (sgLocalBranch α q g w) {x : sierpinskiGasket | x.1 ∈ sgCell w} := by
  let S : Set sierpinskiGasket := {x : sierpinskiGasket | x.1 ∈ sgCell w}
  rw [continuousOn_iff_continuous_domRestrict]
  let inv : S → sierpinskiGasket :=
    fun y ↦ ⟨sgTupleInvMap w y.1.1, sgTupleInvMap_mem_sierpinskiGasket y.2⟩
  have hinv : Continuous inv :=
    ((continuous_sgTupleInvMap w).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have heq : S.domRestrict (sgLocalBranch α q g w) =
      fun y : S ↦ α w (inv y) * g (inv y) + q w (inv y) :=
    funext fun y ↦ sgLocalBranch_of_mem α q g y.2
  rw [heq]
  exact (((α w).continuous.comp hinv).mul (g.continuous.comp hinv)).add
    ((q w).continuous.comp hinv)

private theorem exists_sgFIF_and_unique_selfReferential {N : ℕ} (B : sgVertexSet N → ℝ)
    (α q : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) (hα : sgSupNorm α < 1)
    (hq : ∀ (w : Fin N → Fin 3) (i : Fin 3),
      q w (sgVertexPt i) =
        B ⟨sgTupleMap w (sgVertex i), sgTupleMap_sgVertex_mem_sgVertexSet w i⟩ -
          α w (sgVertexPt i) * B ⟨sgVertex i, sgBoundarySet_subset_sgVertexSet N ⟨i, rfl⟩⟩) :
    ∃ g₀ : C(sierpinskiGasket, ℝ),
      (∀ v : sgVertexSet N, g₀ ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩ = B v) ∧
      (∀ (w : Fin N → Fin 3) (x : sierpinskiGasket) (hx : x.1 ∈ sgCell w),
        g₀ x = α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
            g₀ ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ +
          q w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩) ∧
      (∀ g : C(sierpinskiGasket, ℝ),
        (∀ (w : Fin N → Fin 3) (x : sierpinskiGasket) (hx : x.1 ∈ sgCell w),
          g x = α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
              g ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ +
            q w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩) → g = g₀) := by
  have := (ContinuousMap.isometryEquivBoundedOfCompact sierpinskiGasket ℝ).completeSpace
  let S : (Fin N → Fin 3) → Set sierpinskiGasket := fun w ↦ {x | x.1 ∈ sgCell w}
  have hS_closed : ∀ w, IsClosed (S w) := fun w ↦
    (isCompact_sgCell w).isClosed.preimage continuous_subtype_val
  have hS_cov : (⋃ w, S w) = Set.univ :=
    eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr (exists_mem_sgCell x)
  let M : Set C(sierpinskiGasket, ℝ) := {g | ∀ i : Fin 3,
    g (sgVertexPt i) = B ⟨sgVertex i, sgBoundarySet_subset_sgVertexSet N ⟨i, rfl⟩⟩}
  have hM_closed : IsClosed M := by
    have heq : M = ⋂ i : Fin 3, {g : C(sierpinskiGasket, ℝ) |
        g (sgVertexPt i) = B ⟨sgVertex i, sgBoundarySet_subset_sgVertexSet N ⟨i, rfl⟩⟩} := by
      ext g; simp [M]
    rw [heq]; exact isClosed_iInter fun i ↦
      isClosed_eq (continuous_eval_const (sgVertexPt i)) continuous_const
  let : CompleteSpace M := hM_closed.completeSpace_coe
  let : Nonempty M :=
    ⟨⟨sgAffineInterp (fun i ↦ B ⟨sgVertex i, sgBoundarySet_subset_sgVertexSet N ⟨i, rfl⟩⟩),
      fun i ↦ sgAffineInterp_sgVertexPt _ i⟩⟩
  have hpt_val : ∀ {g : C(sierpinskiGasket, ℝ)} (_ : g ∈ M) (w : Fin N → Fin 3) (i : Fin 3),
      sgLocalBranch α q g w (sgSubMap w (sgVertexPt i)) =
        B ⟨sgTupleMap w (sgVertex i), sgTupleMap_sgVertex_mem_sgVertexSet w i⟩ := by
    intro g hg w i
    have hmem : (sgSubMap w (sgVertexPt i)).1 ∈ sgCell w :=
      ⟨sgVertex i, sgVertex_mem_sierpinskiGasket i, rfl⟩
    rw [sgLocalBranch_of_mem α q g hmem]
    have hu : (⟨sgTupleInvMap w (sgSubMap w (sgVertexPt i)).1,
        sgTupleInvMap_mem_sierpinskiGasket hmem⟩ : sierpinskiGasket) = sgVertexPt i := by
      ext1; simp
    rw [hu, hg i, hq w i]; ring
  have hoverlap : ∀ {g : C(sierpinskiGasket, ℝ)} (_ : g ∈ M) ⦃w₁ w₂ : Fin N → Fin 3⦄
      ⦃x : sierpinskiGasket⦄, x ∈ S w₁ → x ∈ S w₂ →
      sgLocalBranch α q g w₁ x = sgLocalBranch α q g w₂ x := by
    intro g hg w₁ w₂ x hx₁ hx₂
    rcases eq_or_ne w₁ w₂ with rfl | hne
    · rfl
    · have hinter : x.1 ∈ sgTupleMap w₁ '' sgBoundarySet ∩ sgTupleMap w₂ '' sgBoundarySet := by
        rw [← sgCell_inter_sgCell_eq_of_ne hne]; exact ⟨hx₁, hx₂⟩
      rcases hinter with ⟨⟨_, ⟨i₁, rfl⟩, hx_eq₁⟩, ⟨_, ⟨i₂, rfl⟩, hx_eq₂⟩⟩
      have hpt₁ : x = sgSubMap w₁ (sgVertexPt i₁) := Subtype.ext hx_eq₁.symm
      have hpt₂ : x = sgSubMap w₂ (sgVertexPt i₂) := Subtype.ext hx_eq₂.symm
      calc sgLocalBranch α q g w₁ x
          = sgLocalBranch α q g w₁ (sgSubMap w₁ (sgVertexPt i₁)) := by rw [← hpt₁]
        _ = B ⟨sgTupleMap w₁ (sgVertex i₁), sgTupleMap_sgVertex_mem_sgVertexSet w₁ i₁⟩ :=
            hpt_val hg w₁ i₁
        _ = B ⟨sgTupleMap w₂ (sgVertex i₂), sgTupleMap_sgVertex_mem_sgVertexSet w₂ i₂⟩ :=
            congr_arg B (Subtype.ext (hx_eq₁.trans hx_eq₂.symm))
        _ = sgLocalBranch α q g w₂ (sgSubMap w₂ (sgVertexPt i₂)) := (hpt_val hg w₂ i₂).symm
        _ = sgLocalBranch α q g w₂ x := by rw [← hpt₂]
  let T : M → M := fun g ↦ by
    refine ⟨⟨Set.piecewiseCover S (sgLocalBranch α q g.1) g.1,
      Set.continuous_piecewiseCover_of_iUnion_eq_univ hS_closed hS_cov
        (hoverlap g.2) (continuousOn_sgLocalBranch α q g.1)⟩, fun i ↦ ?_⟩
    let w₀ : Fin N → Fin 3 := fun _ ↦ i
    have hmem : sgVertexPt i ∈ S w₀ :=
      ⟨sgVertex i, sgVertex_mem_sierpinskiGasket i, sgTupleMap_const_sgVertex N i⟩
    change Set.piecewiseCover S (sgLocalBranch α q g.1) g.1 (sgVertexPt i) = _
    rw [Set.piecewiseCover_of_mem (hoverlap g.2) hmem,
      ← sgSubMap_const_sgVertexPt N i, hpt_val g.2 w₀ i]
    exact congr_arg B (Subtype.ext (sgTupleMap_const_sgVertex N i))
  have hT_branch : ∀ (g : M) {w : Fin N → Fin 3} {x : sierpinskiGasket} (_ : x.1 ∈ sgCell w),
      (T g).1 x = sgLocalBranch α q g.1 w x := fun g {_} {_} hx ↦
    Set.piecewiseCover_of_mem (hoverlap g.2) hx
  have hT_contr : ContractingWith ⟨sgSupNorm α, sgSupNorm_nonneg α⟩ T := by
    refine ⟨Subtype.mk_lt_mk.mpr hα, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    refine (ContinuousMap.dist_le (mul_nonneg (sgSupNorm_nonneg α) dist_nonneg)).mpr fun x ↦ ?_
    rcases exists_mem_sgCell (N := N) x with ⟨w, hx⟩
    rw [hT_branch g₁ hx, hT_branch g₂ hx, sgLocalBranch_of_mem α q g₁.1 hx,
      sgLocalBranch_of_mem α q g₂.1 hx, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub,
      abs_mul, ← Real.dist_eq]
    let u : sierpinskiGasket := ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩
    exact (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist u) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (abs_apply_le_sgSupNorm α w u) dist_nonneg)
  let fp := ContractingWith.fixedPoint T hT_contr
  have hfp_fix : T fp = fp := ContractingWith.fixedPoint_isFixedPt hT_contr
  refine ⟨fp.1, fun v ↦ ?_, fun w x hx ↦ ?_, fun g hself ↦ ?_⟩
  · have hv : v.1 ∈ ⋃ w : Fin N → Fin 3, sgTupleMap w '' sgBoundarySet :=
      (sgVertexSet_eq_iUnion_sgTupleMap N).subset v.2
    rcases mem_iUnion.mp hv with ⟨w, _, ⟨i, rfl⟩, hv_eq⟩
    have hpt : (⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩ : sierpinskiGasket) =
        sgSubMap w (sgVertexPt i) := Subtype.ext hv_eq.symm
    have hmem : (sgSubMap w (sgVertexPt i)).1 ∈ sgCell w :=
      ⟨sgVertex i, sgVertex_mem_sierpinskiGasket i, rfl⟩
    have hval := hT_branch fp hmem
    rw [hfp_fix] at hval; rw [hpt, hval, hpt_val fp.2 w i]
    exact congr_arg B (Subtype.ext hv_eq)
  · have hval := hT_branch fp hx
    rw [hfp_fix, sgLocalBranch_of_mem α q fp.1 hx] at hval; exact hval
  · have hg_mem : g ∈ M := fun i ↦ by
      let w₀ : Fin N → Fin 3 := fun _ ↦ i
      have hx₀ : (sgVertexPt i).1 ∈ sgCell w₀ :=
        ⟨sgVertex i, sgVertex_mem_sierpinskiGasket i, sgTupleMap_const_sgVertex N i⟩
      have heq := hself w₀ (sgVertexPt i) hx₀
      have hinv : (⟨sgTupleInvMap w₀ (sgVertexPt i).1, sgTupleInvMap_mem_sierpinskiGasket hx₀⟩ :
          sierpinskiGasket) = sgVertexPt i := Subtype.ext <| by
        calc sgTupleInvMap w₀ (sgVertex i)
            = sgTupleInvMap w₀ (sgTupleMap w₀ (sgVertex i)) := by rw [sgTupleMap_const_sgVertex]
          _ = sgVertex i := sgTupleInvMap_sgTupleMap w₀ (sgVertex i)
      rw [hinv, hq w₀ i,
        show (⟨sgTupleMap w₀ (sgVertex i), sgTupleMap_sgVertex_mem_sgVertexSet w₀ i⟩ :
          sgVertexSet N) = ⟨sgVertex i, sgBoundarySet_subset_sgVertexSet N ⟨i, rfl⟩⟩ from
          Subtype.ext (sgTupleMap_const_sgVertex N i)] at heq
      have hlt1 : α w₀ (sgVertexPt i) < 1 :=
        (le_abs_self _).trans_lt ((abs_apply_le_sgSupNorm α w₀ (sgVertexPt i)).trans_lt hα)
      nlinarith
    have hfix : T ⟨g, hg_mem⟩ = ⟨g, hg_mem⟩ := by
      ext x; rcases exists_mem_sgCell (N := N) x with ⟨w, hx⟩
      rw [hT_branch ⟨g, hg_mem⟩ hx, sgLocalBranch_of_mem α q g hx, ← hself w x hx]
    exact congr_arg Subtype.val (ContractingWith.fixedPoint_unique hT_contr hfix)

section FIFAPI

variable {N : ℕ} (B : sgVertexSet N → ℝ) (α q : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ))
  (hα : sgSupNorm α < 1)
  (hq : ∀ (w : Fin N → Fin 3) (i : Fin 3),
    q w (sgVertexPt i) =
      B ⟨sgTupleMap w (sgVertex i), sgTupleMap_sgVertex_mem_sgVertexSet w i⟩ -
        α w (sgVertexPt i) * B ⟨sgVertex i, sgBoundarySet_subset_sgVertexSet N ⟨i, rfl⟩⟩)

/-- Existence and uniqueness of the continuous fractal interpolation function $g_* : SG \to
\mathbb{R}$ matching prescribed data $B : V_N \to \mathbb{R}$ and satisfying the cellwise
self-referential equation on $SG$. -/
theorem existsUnique_sgFIF {N : ℕ} (B : sgVertexSet N → ℝ)
    (α q : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) (hα : sgSupNorm α < 1)
    (hq : ∀ (w : Fin N → Fin 3) (i : Fin 3),
      q w (sgVertexPt i) =
        B ⟨sgTupleMap w (sgVertex i), sgTupleMap_sgVertex_mem_sgVertexSet w i⟩ -
          α w (sgVertexPt i) * B ⟨sgVertex i, sgBoundarySet_subset_sgVertexSet N ⟨i, rfl⟩⟩) :
    ∃! g : C(sierpinskiGasket, ℝ),
      (∀ v : sgVertexSet N, g ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩ = B v) ∧
      (∀ (w : Fin N → Fin 3) (x : sierpinskiGasket) (hx : x.1 ∈ sgCell w),
        g x = α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
            g ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ +
          q w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩) := by
  rcases exists_sgFIF_and_unique_selfReferential B α q hα hq with ⟨g₀, hB, hself, huniq⟩
  exact ⟨g₀, ⟨hB, hself⟩, fun _ ⟨_, hg⟩ ↦ huniq _ hg⟩

/-- The unique continuous fractal interpolation function $g_* \in C(SG, \mathbb{R})$ interpolating
$B : V_N \to \mathbb{R}$ and satisfying $g_*(x) = \alpha_w(L_w^{-1}(x))\, g_*(L_w^{-1}(x)) +
q_w(L_w^{-1}(x))$ on every cell $L_w(SG)$. -/
noncomputable def sgFIF {N : ℕ} (B : sgVertexSet N → ℝ)
    (α q : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) (hα : sgSupNorm α < 1)
    (hq : ∀ (w : Fin N → Fin 3) (i : Fin 3),
      q w (sgVertexPt i) =
        B ⟨sgTupleMap w (sgVertex i), sgTupleMap_sgVertex_mem_sgVertexSet w i⟩ -
          α w (sgVertexPt i) * B ⟨sgVertex i, sgBoundarySet_subset_sgVertexSet N ⟨i, rfl⟩⟩) :
    C(sierpinskiGasket, ℝ) :=
  (existsUnique_sgFIF B α q hα hq).choose

lemma sgFIF_def : sgFIF B α q hα hq = (existsUnique_sgFIF B α q hα hq).choose := rfl

/-- The fractal interpolation function `sgFIF` matches $B$ at every vertex of $V_N$. -/
theorem sgFIF_sgVertexSet (v : sgVertexSet N) :
    sgFIF B α q hα hq ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩ = B v :=
  (existsUnique_sgFIF B α q hα hq).choose_spec.1.1 v

/-- Cellwise self-referential equation $g_*(x) = \alpha_w(L_w^{-1}(x))\, g_*(L_w^{-1}(x)) +
q_w(L_w^{-1}(x))$ for `sgFIF` on $L_w(SG)$. -/
theorem sgFIF_eq_on_sgCell (w : Fin N → Fin 3) (x : sierpinskiGasket) (hx : x.1 ∈ sgCell w) :
    sgFIF B α q hα hq x =
      α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
        sgFIF B α q hα hq ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ +
      q w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ :=
  (existsUnique_sgFIF B α q hα hq).choose_spec.1.2 w x hx

/-- Composition form $g_*(L_w(u)) = \alpha_w(u)\, g_*(u) + q_w(u)$ of the self-referential equation
for `sgFIF`. -/
@[simp, grind =] theorem sgFIF_sgSubMap (w : Fin N → Fin 3) (u : sierpinskiGasket) :
    sgFIF B α q hα hq (sgSubMap w u) = α w u * sgFIF B α q hα hq u + q w u := by
  have hx : (sgSubMap w u).1 ∈ sgCell w := ⟨u.1, u.2, rfl⟩
  rw [sgFIF_eq_on_sgCell B α q hα hq w (sgSubMap w u) hx]
  have hinv : (⟨sgTupleInvMap w (sgSubMap w u).1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ :
      sierpinskiGasket) = u := by ext1; simp
  rw [hinv]

/-- Skew-product branch map $W_w(x, z) = (L_w(x), \alpha_w(x) z + q_w(x))$ on
$\mathbb{R}^2 \times \mathbb{R}$ for $x \in SG$ (preserving $z$ outside $SG$). -/
noncomputable def sgSkewMap (w : Fin N → Fin 3) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ := by
  classical
  exact (sgTupleMap w p.1,
    if hx : p.1 ∈ sierpinskiGasket then α w ⟨p.1, hx⟩ * p.2 + q w ⟨p.1, hx⟩ else p.2)

@[simp, grind =] lemma sgSkewMap_coe_apply (w : Fin N → Fin 3) (x : sierpinskiGasket) (z : ℝ) :
    sgSkewMap α q w (x.1, z) = (sgTupleMap w x.1, α w x * z + q w x) := by
  classical simp [sgSkewMap, x.2]

/-- The graph $\{(x, g_*(x)) \mid x \in SG\} \subset \mathbb{R}^2 \times \mathbb{R}$ of the fractal
interpolation function `sgFIF`. -/
noncomputable def sgFIFGraph {N : ℕ} (B : sgVertexSet N → ℝ)
    (α q : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) (hα : sgSupNorm α < 1)
    (hq : ∀ (w : Fin N → Fin 3) (i : Fin 3),
      q w (sgVertexPt i) =
        B ⟨sgTupleMap w (sgVertex i), sgTupleMap_sgVertex_mem_sgVertexSet w i⟩ -
          α w (sgVertexPt i) * B ⟨sgVertex i, sgBoundarySet_subset_sgVertexSet N ⟨i, rfl⟩⟩) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  Set.range (fun x : sierpinskiGasket ↦ (x.1, sgFIF B α q hα hq x))

lemma sgFIFGraph_def :
    sgFIFGraph B α q hα hq = Set.range (fun x : sierpinskiGasket ↦ (x.1, sgFIF B α q hα hq x)) :=
  rfl

/-- Graph self-similarity $\bigcup_{w \in (\mathrm{Fin}\,3)^N} W_w(G) = G$ of
`sgFIFGraph` under `sgSkewMap`. -/
theorem iUnion_sgSkewMap_sgFIFGraph_eq :
    (⋃ w : Fin N → Fin 3, sgSkewMap α q w '' sgFIFGraph B α q hα hq) = sgFIFGraph B α q hα hq := by
  ext ⟨x, z⟩
  simp only [mem_iUnion, mem_image, sgFIFGraph_def, mem_range, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨w, _, _, ⟨u, rfl, rfl⟩, hxz⟩
    rw [sgSkewMap_coe_apply] at hxz; rcases Prod.mk.inj hxz with ⟨rfl, rfl⟩
    exact ⟨sgSubMap w u, rfl, sgFIF_sgSubMap B α q hα hq w u⟩
  · rintro ⟨x₀, rfl, rfl⟩
    rcases exists_mem_sgCell (N := N) x₀ with ⟨w, y, hy, hyx⟩
    let u : sierpinskiGasket := ⟨y, hy⟩
    have hsub : sgSubMap w u = x₀ := Subtype.ext hyx
    refine ⟨w, u.1, sgFIF B α q hα hq u, ⟨u, rfl, rfl⟩, ?_⟩
    rw [sgSkewMap_coe_apply, ← sgFIF_sgSubMap B α q hα hq w u, hsub]; exact Prod.ext hyx rfl

end FIFAPI

/-- Uniqueness of `sgFIF` from the self-referential equation alone: any continuous
$g : C(SG, \mathbb{R})$ satisfying $g(x) = \alpha_w(L_w^{-1}(x))\, g(L_w^{-1}(x)) +
q_w(L_w^{-1}(x))$ on every cell $L_w(SG)$ coincides with `sgFIF`. -/
theorem eq_sgFIF_of_selfReferential {N : ℕ} {B : sgVertexSet N → ℝ}
    {α q : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)} (hα : sgSupNorm α < 1)
    (hq : ∀ (w : Fin N → Fin 3) (i : Fin 3),
      q w (sgVertexPt i) =
        B ⟨sgTupleMap w (sgVertex i), sgTupleMap_sgVertex_mem_sgVertexSet w i⟩ -
          α w (sgVertexPt i) * B ⟨sgVertex i, sgBoundarySet_subset_sgVertexSet N ⟨i, rfl⟩⟩)
    {g : C(sierpinskiGasket, ℝ)}
    (hself : ∀ (w : Fin N → Fin 3) (x : sierpinskiGasket) (hx : x.1 ∈ sgCell w),
      g x = α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
          g ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ +
        q w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩) :
    g = sgFIF B α q hα hq := by
  rcases exists_sgFIF_and_unique_selfReferential B α q hα hq with ⟨_, _, _, huniq⟩
  exact (huniq g hself).trans (huniq _ (sgFIF_eq_on_sgCell B α q hα hq)).symm

section AlphaFractalAPI

variable {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)) (hα : sgSupNorm α < 1)
  (f b : C(sierpinskiGasket, ℝ)) (hfb : ∀ i : Fin 3, b (sgVertexPt i) = f (sgVertexPt i))

/-- Navascués $\alpha$-fractal function $f^\alpha_{N,b} \in C(SG, \mathbb{R})$ associated with a
continuous target $f$, continuous base $b$ matching $f$ on $V_0$, and scaling family $\alpha$ with
$\|\alpha\|_\infty < 1$. -/
noncomputable def sgAlphaFractal {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ))
    (hα : sgSupNorm α < 1) (f b : C(sierpinskiGasket, ℝ))
    (hfb : ∀ i : Fin 3, b (sgVertexPt i) = f (sgVertexPt i)) : C(sierpinskiGasket, ℝ) :=
  sgFIF (fun v ↦ f ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩) α
    (fun w ↦ f.comp (sgSubMap w) - α w * b) hα fun _ i ↦ by
      simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.mul_apply, hfb i]
      rfl

lemma sgAlphaFractal_def :
    sgAlphaFractal α hα f b hfb =
      sgFIF (fun v ↦ f ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩) α
        (fun w ↦ f.comp (sgSubMap w) - α w * b) hα (fun _ i ↦ by
          simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.mul_apply,
            hfb i]; rfl) := rfl

/-- The $\alpha$-fractal function $f^\alpha_{N,b}$ agrees with $f$ at every level-$N$ vertex in
$V_N$. -/
theorem sgAlphaFractal_sgVertexSet (v : sgVertexSet N) :
    sgAlphaFractal α hα f b hfb ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩ =
      f ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩ :=
  sgFIF_sgVertexSet _ α _ hα _ v

/-- At every boundary vertex $p_i \in V_0$, $f^\alpha_{N,b}(p_i) = f(p_i)$. -/
@[simp, grind =] theorem sgAlphaFractal_sgVertexPt (i : Fin 3) :
    sgAlphaFractal α hα f b hfb (sgVertexPt i) = f (sgVertexPt i) :=
  sgAlphaFractal_sgVertexSet α hα f b hfb ⟨sgVertex i, sgBoundarySet_subset_sgVertexSet N ⟨i, rfl⟩⟩

/-- Composition self-referential equation $f^\alpha_{N,b}(L_w(u)) = f(L_w(u)) +
\alpha_w(u)(f^\alpha_{N,b}(u) - b(u))$ on $SG$. -/
@[simp, grind =] theorem sgAlphaFractal_sgSubMap (w : Fin N → Fin 3) (u : sierpinskiGasket) :
    sgAlphaFractal α hα f b hfb (sgSubMap w u) =
      f (sgSubMap w u) + α w u * (sgAlphaFractal α hα f b hfb u - b u) := by
  rw [sgAlphaFractal_def, sgFIF_sgSubMap]
  simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.mul_apply]; ring

/-- Cellwise self-referential equation $f^\alpha_{N,b}(x) = f(x) +
\alpha_w(L_w^{-1}(x))\, f^\alpha_{N,b}(L_w^{-1}(x)) - \alpha_w(L_w^{-1}(x))\, b(L_w^{-1}(x))$ for
$x \in L_w(SG)$. -/
theorem sgAlphaFractal_eq_on_sgCell (w : Fin N → Fin 3) (x : sierpinskiGasket)
    (hx : x.1 ∈ sgCell w) :
    sgAlphaFractal α hα f b hfb x =
      f x +
        α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
          sgAlphaFractal α hα f b hfb
            ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ -
        α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
          b ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ := by
  let u : sierpinskiGasket := ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩
  have hsub : sgSubMap w u = x := Subtype.ext (sgTupleMap_sgTupleInvMap w x.1)
  have h := sgAlphaFractal_sgSubMap α hα f b hfb w u; rw [hsub] at h; linarith

/-- Implicit uniform-norm error bound $\|f^\alpha_{N,b} - f\|_\infty \le \|\alpha\|_\infty\,
\|f^\alpha_{N,b} - b\|_\infty$ on $C(SG, \mathbb{R})$. -/
theorem norm_sgAlphaFractal_sub_le_mul :
    ‖sgAlphaFractal α hα f b hfb - f‖ ≤
      sgSupNorm α * ‖sgAlphaFractal α hα f b hfb - b‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (sgSupNorm_nonneg α) (norm_nonneg _))).mpr fun x ↦ ?_
  rcases exists_mem_sgCell (N := N) x with ⟨w, y, hy, hyx⟩
  let u : sierpinskiGasket := ⟨y, hy⟩
  have hsub : sgSubMap w u = x := Subtype.ext hyx
  rw [← hsub, ContinuousMap.sub_apply, sgAlphaFractal_sgSubMap, add_sub_cancel_left,
    Real.norm_eq_abs, abs_mul]
  have hdiff : |sgAlphaFractal α hα f b hfb u - b u| ≤ ‖sgAlphaFractal α hα f b hfb - b‖ := by
    simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
      (sgAlphaFractal α hα f b hfb - b).norm_coe_le_norm u
  exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (abs_apply_le_sgSupNorm α w u) (norm_nonneg _))

/-- Explicit uniform-norm approximation bound $\|f^\alpha_{N,b} - f\|_\infty \le
\frac{\|\alpha\|_\infty}{1 - \|\alpha\|_\infty}\, \|f - b\|_\infty$ on $C(SG, \mathbb{R})$. -/
theorem norm_sgAlphaFractal_sub_le :
    ‖sgAlphaFractal α hα f b hfb - f‖ ≤ (sgSupNorm α / (1 - sgSupNorm α)) * ‖f - b‖ := by
  set g := sgAlphaFractal α hα f b hfb
  set c := sgSupNorm α
  have hc0 : 0 ≤ c := sgSupNorm_nonneg α
  have hc1 : 0 < 1 - c := sub_pos.mpr hα
  have htri : ‖g - b‖ ≤ ‖g - f‖ + ‖f - b‖ := by
    have heq : g - b = (g - f) + (f - b) := by abel
    rw [heq]; exact norm_add_le (g - f) (f - b)
  have hstep : ‖g - f‖ ≤ c * (‖g - f‖ + ‖f - b‖) :=
    (norm_sgAlphaFractal_sub_le_mul α hα f b hfb).trans (mul_le_mul_of_nonneg_left htri hc0)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc1]; linarith

end AlphaFractalAPI

/-- Uniqueness of `sgAlphaFractal` from the cellwise self-referential equation alone
(without assuming prior agreement on $V_N$). -/
theorem eq_sgAlphaFractal_of_selfReferential {N : ℕ}
    {α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)} (hα : sgSupNorm α < 1)
    {f b : C(sierpinskiGasket, ℝ)} (hfb : ∀ i : Fin 3, b (sgVertexPt i) = f (sgVertexPt i))
    {g : C(sierpinskiGasket, ℝ)}
    (hself : ∀ (w : Fin N → Fin 3) (x : sierpinskiGasket) (hx : x.1 ∈ sgCell w),
      g x = f x +
        α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
          g ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ -
        α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
          b ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩) :
    g = sgAlphaFractal α hα f b hfb := by
  rw [sgAlphaFractal_def]
  refine eq_sgFIF_of_selfReferential hα _ fun w x hx ↦ ?_
  rw [hself w x hx]
  let u : sierpinskiGasket := ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩
  have hsub : sgSubMap w u = x := Subtype.ext (sgTupleMap_sgTupleInvMap w x.1)
  simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.mul_apply, u, hsub]
  ring

/-- Uniqueness of `sgAlphaFractal` from the composition form $g(L_w(u)) = f(L_w(u)) +
\alpha_w(u)(g(u) - b(u))$ of the self-referential equation. -/
theorem eq_sgAlphaFractal_of_sgSubMap {N : ℕ}
    {α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)} (hα : sgSupNorm α < 1)
    {f b : C(sierpinskiGasket, ℝ)} (hfb : ∀ i : Fin 3, b (sgVertexPt i) = f (sgVertexPt i))
    {g : C(sierpinskiGasket, ℝ)}
    (hself : ∀ (w : Fin N → Fin 3) (u : sierpinskiGasket),
      g (sgSubMap w u) = f (sgSubMap w u) + α w u * (g u - b u)) :
    g = sgAlphaFractal α hα f b hfb := by
  refine eq_sgAlphaFractal_of_selfReferential hα hfb fun w x hx ↦ ?_
  let u : sierpinskiGasket := ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩
  have hsub : sgSubMap w u = x := Subtype.ext (sgTupleMap_sgTupleInvMap w x.1)
  have h := hself w u; rw [hsub] at h; linarith

/-- Existence and uniqueness of Navascués's $\alpha$-fractal function $f^\alpha_{N,b} \in
C(SG, \mathbb{R})$ agreeing with $f$ on $V_N$ and satisfying the cellwise self-referential equation
on $SG$. -/
theorem existsUnique_sgAlphaFractal {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ))
    (hα : sgSupNorm α < 1) (f b : C(sierpinskiGasket, ℝ))
    (hfb : ∀ i : Fin 3, b (sgVertexPt i) = f (sgVertexPt i)) :
    ∃! g : C(sierpinskiGasket, ℝ),
      (∀ v : sgVertexSet N,
        g ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩ =
          f ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩) ∧
      (∀ (w : Fin N → Fin 3) (x : sierpinskiGasket) (hx : x.1 ∈ sgCell w),
        g x = f x +
          α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
            g ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ -
          α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
            b ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩) :=
  ⟨sgAlphaFractal α hα f b hfb,
    ⟨sgAlphaFractal_sgVertexSet α hα f b hfb, sgAlphaFractal_eq_on_sgCell α hα f b hfb⟩,
    fun _ ⟨_, hself⟩ ↦ eq_sgAlphaFractal_of_selfReferential hα hfb hself⟩

/-- Joint additivity $(f_1 + f_2)^\alpha_{N, b_1 + b_2} = (f_1)^\alpha_{N, b_1} +
(f_2)^\alpha_{N, b_2}$ of `sgAlphaFractal` in $(f, b)$. -/
theorem sgAlphaFractal_add {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ))
    (hα : sgSupNorm α < 1) (f₁ b₁ f₂ b₂ : C(sierpinskiGasket, ℝ))
    (hfb₁ : ∀ i : Fin 3, b₁ (sgVertexPt i) = f₁ (sgVertexPt i))
    (hfb₂ : ∀ i : Fin 3, b₂ (sgVertexPt i) = f₂ (sgVertexPt i)) :
    sgAlphaFractal α hα (f₁ + f₂) (b₁ + b₂) (fun i ↦ by simp [hfb₁ i, hfb₂ i]) =
      sgAlphaFractal α hα f₁ b₁ hfb₁ + sgAlphaFractal α hα f₂ b₂ hfb₂ := by
  symm; refine eq_sgAlphaFractal_of_sgSubMap hα _ fun w u ↦ ?_
  simp only [ContinuousMap.add_apply, sgAlphaFractal_sgSubMap]; ring

/-- Joint real scalar homogeneity $(c f)^\alpha_{N, c b} = c\, f^\alpha_{N, b}$ of
`sgAlphaFractal` in $(f, b)$. -/
theorem sgAlphaFractal_smul {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ))
    (hα : sgSupNorm α < 1) (c : ℝ) (f b : C(sierpinskiGasket, ℝ))
    (hfb : ∀ i : Fin 3, b (sgVertexPt i) = f (sgVertexPt i)) :
    sgAlphaFractal α hα (c • f) (c • b) (fun i ↦ by simp [hfb i]) =
      c • sgAlphaFractal α hα f b hfb := by
  symm; refine eq_sgAlphaFractal_of_sgSubMap hα _ fun w u ↦ ?_
  simp only [ContinuousMap.smul_apply, smul_eq_mul, sgAlphaFractal_sgSubMap]; ring

/-- Joint subtraction compatibility $(f_1 - f_2)^\alpha_{N, b_1 - b_2} = (f_1)^\alpha_{N, b_1} -
(f_2)^\alpha_{N, b_2}$ of `sgAlphaFractal` in $(f, b)$. -/
theorem sgAlphaFractal_sub {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ))
    (hα : sgSupNorm α < 1) (f₁ b₁ f₂ b₂ : C(sierpinskiGasket, ℝ))
    (hfb₁ : ∀ i : Fin 3, b₁ (sgVertexPt i) = f₁ (sgVertexPt i))
    (hfb₂ : ∀ i : Fin 3, b₂ (sgVertexPt i) = f₂ (sgVertexPt i)) :
    sgAlphaFractal α hα (f₁ - f₂) (b₁ - b₂) (fun i ↦ by simp [hfb₁ i, hfb₂ i]) =
      sgAlphaFractal α hα f₁ b₁ hfb₁ - sgAlphaFractal α hα f₂ b₂ hfb₂ := by
  symm; refine eq_sgAlphaFractal_of_sgSubMap hα _ fun w u ↦ ?_
  simp only [ContinuousMap.sub_apply, sgAlphaFractal_sgSubMap]; ring

/-- Vanishing at zero: $0^\alpha_{N, 0} = 0$. -/
theorem sgAlphaFractal_zero {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ))
    (hα : sgSupNorm α < 1) : sgAlphaFractal α hα 0 0 (fun _ ↦ rfl) = 0 := by
  symm; exact eq_sgAlphaFractal_of_sgSubMap hα _ fun _ _ ↦ by simp

/-- Fixed-point reproduction when the base function equals the target ($b = f \implies
f^\alpha_{N,b} = f$). -/
theorem sgAlphaFractal_eq_self_of_eq {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ))
    (hα : sgSupNorm α < 1) (f b : C(sierpinskiGasket, ℝ))
    (hfb : ∀ i : Fin 3, b (sgVertexPt i) = f (sgVertexPt i)) (hb : b = f) :
    sgAlphaFractal α hα f b hfb = f := by
  symm; exact eq_sgAlphaFractal_of_sgSubMap hα hfb fun _ _ ↦ by simp [hb]

@[simp, grind =] lemma sgAlphaFractal_self {N : ℕ} (α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ))
    (hα : sgSupNorm α < 1) (f : C(sierpinskiGasket, ℝ)) :
    sgAlphaFractal α hα f f (fun _ ↦ rfl) = f :=
  sgAlphaFractal_eq_self_of_eq α hα f f (fun _ ↦ rfl) rfl

/-- Exact reproduction $f^0_{N,b} = f$ when the scaling family $\alpha$ vanishes identically. -/
theorem sgAlphaFractal_zero_scale {N : ℕ} {α : (Fin N → Fin 3) → C(sierpinskiGasket, ℝ)}
    (hα : sgSupNorm α < 1) (f b : C(sierpinskiGasket, ℝ))
    (hfb : ∀ i : Fin 3, b (sgVertexPt i) = f (sgVertexPt i)) (h0 : α = 0) :
    sgAlphaFractal α hα f b hfb = f := by
  symm; exact eq_sgAlphaFractal_of_sgSubMap hα hfb fun _ _ ↦ by simp [h0]

end FractalInterpolationAndAlphaFractal

end Papers.arxiv_2508_14436

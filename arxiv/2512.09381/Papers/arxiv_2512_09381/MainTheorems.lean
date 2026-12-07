module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guram Bezhanishvili and Mashiath Khan, "Finite axiomatization of GL x S5 and Grz x S5",
arXiv:2512.09381 (v4), https://arxiv.org/abs/2512.09381v4. Original paper copyright (c) 2025
Guram Bezhanishvili and Mashiath Khan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_09381.Syntax
public import Papers.arxiv_2512_09381.Frames
public import Papers.arxiv_2512_09381.Semantics
public import Papers.arxiv_2512_09381.LocalTabularity
public import Papers.arxiv_2512_09381.HornProductMatching
public import Papers.arxiv_2512_09381.FmpDecidability
public import Papers.arxiv_2512_09381.PredicateBundles

/-!
# Main Axiomatization, Faithful Embedding, and One-Variable Fragments (`arXiv:2512.09381`)

Assembles the main results of Section 5 of Bezhanishvili and Khan (`arXiv:2512.09381v4`):

- Finite axiomatizations of the product logics $\mathbf{GL} \times \mathbf{S5}$ (product matching:
  $\mathbf{GL} \times \mathbf{S5} = \mathbf{MGLB}$) and $\mathbf{Grz} \times \mathbf{S5}$
  ($\mathbf{Grz} \times \mathbf{S5} = \mathbf{M}^+\mathbf{GrzB}$), universe-polymorphic in the
  frame universe.
- Faithfulness of the lifted splitting translation $(-)^+$ from $\mathbf{M}^+\mathbf{GrzB}$ into
  $\mathbf{MGLB}$.
- Axiomatization of the one-variable fragments of the predicate modal logics
  $\mathbf{Q}^+\mathbf{GrzB}$, $\mathbf{QGLB}$, $\mathbf{Q}^+\mathbf{GrzB}[n]$, and
  $\mathbf{QGLB}[n]$.
- Intended-domain non-triviality checks witnessing separation and consistency of the formalized
  logics.

## Main declarations

- `isProductMatching_gl`, `productLogic_gl_eq_mglb`: Theorem 5.5(1),
  $\mathbf{GL} \times \mathbf{S5}$ is product matching ($\mathbf{GL} \times \mathbf{S5} =
  \mathbf{MGLB}$).
- `productLogic_grz_eq_mplusgrzb`: Theorem 5.5(2),
  $\mathbf{Grz} \times \mathbf{S5} = \mathbf{M}^+\mathbf{GrzB}$.
- `mem_mplusgrzb_iff_splitTrans_mem_mglb`, `derives_mplusgrzb_iff_derives_mglb_splitTrans`,
  `mem_productLogic_grz_iff_splitTrans_mem_productLogic_gl`: Theorem 5.6.
- `axiomatizesOneVarFragment_mplusgrzb_qPlusGrzB`, `axiomatizesOneVarFragment_mglb_qGLB`,
  `axiomatizesOneVarFragment_mplusgrzb_withDepth`, `axiomatizesOneVarFragment_mglb_withDepth`,
  `axiomatizesOneVarFragment_prodGrz_qPlusGrzB`, `axiomatizesOneVarFragment_prodGL_qGLB`:
  Theorem 5.9.

## Source correspondence

Corresponds to `Product_Logics/Product_Logics.tex`
(`arXiv:2512.09381v4`):

- Theorem 5.5 (`\label{main}`,
  lines 2151–2168): `isProductMatching_gl`, `productLogic_gl_eq_mglb`,
  `productLogic_grz_eq_mplusgrzb`.
- Theorem 5.6 (`\label{embedding}`, lines 2181–2189): `mem_mplusgrzb_iff_splitTrans_mem_mglb`,
  `derives_mplusgrzb_iff_derives_mglb_splitTrans`.
- Theorem 5.9 (`\label{fragments}`, lines 2242–2263):
  `axiomatizesOneVarFragment_mplusgrzb_qPlusGrzB`,
  `axiomatizesOneVarFragment_mglb_qGLB`, `axiomatizesOneVarFragment_mplusgrzb_withDepth`,
  `axiomatizesOneVarFragment_mglb_withDepth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_09381

universe u

/-! ### Finite Axiomatizations (Theorem 5.5) -/

section MainAxiomatization

private lemma pos_of_hasDepth_of_not_validOnFrame {F : TwoFrame.{0}} {n : ℕ}
    (hDepth : F.HasDepth n) {φ : Formula ℕ} (href : ¬ φ.ValidOnFrame F) : 1 ≤ n := by
  have hne : Nonempty F.World := by
    by_contra h
    exact href fun v x ↦ False.elim (h ⟨x⟩)
  obtain ⟨x⟩ := hne
  have hchain : F.toKripkeFrame.IsStrictChain (fun _ : Fin 1 ↦ x) := fun _ hi ↦
    False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
  exact hDepth.2 1 (fun _ ↦ x) hchain

private lemma not_mem_withDepth_of_finite_mglb_refute {F : TwoFrame.{0}} [Finite F.World]
    (hF : F.IsMGLBFrame) {φ : Formula ℕ} (href : ¬ φ.ValidOnFrame F) :
    ∃ n : ℕ, 1 ≤ n ∧ φ ∉ NormalLogic (withDepth MGLBAxioms n) := by
  obtain ⟨n, hDepth⟩ := TwoFrame.exists_hasDepth_of_finite_trans hF.2.1
  have hn : 1 ≤ n := pos_of_hasDepth_of_not_validOnFrame hDepth href
  refine ⟨n, hn, fun hmem ↦ href ?_⟩
  have hVal : F.Validates (withDepth MGLBAxioms n) := by
    intro χ hχ
    rw [withDepth_def, Set.mem_union, Set.mem_singleton_iff] at hχ
    rcases hχ with hAx | rfl
    · exact ((validates_mglb_iff F).mpr hF) χ (Derives.ax hAx)
    · exact (validOnFrame_bd_iff F n).mpr hDepth.2
  exact Derives.validOnFrame hVal hmem

private lemma not_mem_withDepth_of_finite_mplusgrzb_refute {F : TwoFrame.{0}} [Finite F.World]
    (hF : F.IsMPlusGrzBFrame) {φ : Formula ℕ} (href : ¬ φ.ValidOnFrame F) :
    ∃ n : ℕ, 1 ≤ n ∧ φ ∉ NormalLogic (withDepth MPlusGrzBAxioms n) := by
  obtain ⟨n, hDepth⟩ := TwoFrame.exists_hasDepth_of_finite_trans hF.1.2.2.1
  have hn : 1 ≤ n := pos_of_hasDepth_of_not_validOnFrame hDepth href
  refine ⟨n, hn, fun hmem ↦ href ?_⟩
  have hVal : F.Validates (withDepth MPlusGrzBAxioms n) := by
    intro χ hχ
    rw [withDepth_def, Set.mem_union, Set.mem_singleton_iff] at hχ
    rcases hχ with hAx | rfl
    · exact ((validates_mplusgrzb_iff F).mpr hF) χ (Derives.ax hAx)
    · exact (validOnFrame_bd_iff F n).mpr hDepth.2
  exact Derives.validOnFrame hVal hmem

/-- Theorem 5.5(1): the product logic
$\mathbf{GL} \times \mathbf{S5}$ is product matching in every universe `u`. -/
theorem isProductMatching_gl : IsProductMatching.{u} (UnimodalLogic GLAxioms) := by
  rw [isProductMatching_iff, monadicBarcanExt_gl]
  apply Set.Subset.antisymm
  · intro φ hφ
    by_contra hnot
    obtain ⟨G, hfin, _, hG, href⟩ := exists_finite_countermodel_mglb hnot
    have : Finite G.World := Finite.of_fintype G.World
    obtain ⟨n, hn, hnotn⟩ := not_mem_withDepth_of_finite_mglb_refute hG href
    have hsub : UnimodalLogic GLAxioms ⊆ UnimodalLogic (unimodalWithDepth GLAxioms n) :=
      fun _ h ↦ UnimodalDerives.mono (by rw [unimodalWithDepth_def]; exact Set.subset_union_left) h
    have hprodn : φ ∈ productLogic.{u} (UnimodalLogic (unimodalWithDepth GLAxioms n)) :=
      productLogic_mono hsub hφ
    rw [productLogic_gl_withDepth_eq_mglb.{u} hn] at hprodn
    exact hnotn hprodn
  · rw [← monadicBarcanExt_gl]
    exact monadicBarcanExt_subset_productLogic.{u} (UnimodalLogic GLAxioms)

/-- Explicit finite axiomatization of $\mathbf{GL} \times \mathbf{S5}$ (Theorem 5.5(1)):
$\mathbf{GL} \times \mathbf{S5} = \mathbf{MGLB}$. -/
theorem productLogic_gl_eq_mglb :
    productLogic.{u} (UnimodalLogic GLAxioms) = NormalLogic MGLBAxioms := by
  rw [isProductMatching_gl.{u}, monadicBarcanExt_gl]

/-- Theorem 5.5(2): the product logic
$\mathbf{Grz} \times \mathbf{S5}$ is finitely axiomatized by $\mathbf{M}^+\mathbf{GrzB}$
in every universe `u`. -/
theorem productLogic_grz_eq_mplusgrzb :
    productLogic.{u} (UnimodalLogic GrzAxioms) = NormalLogic MPlusGrzBAxioms := by
  apply Set.Subset.antisymm
  · intro φ hφ
    by_contra hnot
    obtain ⟨G, hfin, _, hG, href⟩ := exists_finite_countermodel_mplusgrzb hnot
    have : Finite G.World := Finite.of_fintype G.World
    obtain ⟨n, hn, hnotn⟩ := not_mem_withDepth_of_finite_mplusgrzb_refute hG href
    have hsub : UnimodalLogic GrzAxioms ⊆ UnimodalLogic (unimodalWithDepth GrzAxioms n) :=
      fun _ h ↦ UnimodalDerives.mono (by rw [unimodalWithDepth_def]; exact Set.subset_union_left) h
    have hprodn : φ ∈ productLogic.{u} (UnimodalLogic (unimodalWithDepth GrzAxioms n)) :=
      productLogic_mono hsub hφ
    rw [productLogic_grz_withDepth_eq_mplusgrzb.{u} hn] at hprodn
    exact hnotn hprodn
  · intro φ hφ F G hE hF
    have hGrz : F.IsGrzFrame := (kripkeFrame_validates_grz_iff F).mp hF
    have hProd : (F.prod G hE).IsMPlusGrzBFrame := prod_isMPlusGrzBFrame hGrz G hE
    exact ((validates_mplusgrzb_iff (F.prod G hE)).mpr hProd) φ hφ

end MainAxiomatization

/-! ### Faithful Splitting Embedding $\mathbf{M}^+\mathbf{GrzB} \hookrightarrow \mathbf{MGLB}$ -/

section FaithfulEmbedding

/-- Theorem 5.6: the splitting translation $(-)^+$ faithfully embeds
$\mathbf{M}^+\mathbf{GrzB}$ into $\mathbf{MGLB}$. -/
theorem mem_mplusgrzb_iff_splitTrans_mem_mglb (φ : Formula ℕ) :
    φ ∈ NormalLogic MPlusGrzBAxioms ↔ φ.splitTrans ∈ NormalLogic MGLBAxioms := by
  constructor
  · intro hφ
    by_contra hnot
    obtain ⟨G, hfin, _, hG, href⟩ := exists_finite_countermodel_mglb hnot
    have : Finite G.World := Finite.of_fintype G.World
    obtain ⟨n, hn, hnotn⟩ := not_mem_withDepth_of_finite_mglb_refute hG href
    have hφn : φ ∈ NormalLogic (withDepth MPlusGrzBAxioms n) :=
      Derives.mono (by rw [withDepth_def]; exact Set.subset_union_left) hφ
    exact hnotn (splitTrans_mem_mglb_withDepth_of_mem_mplusgrzb_withDepth hn hφn)
  · intro hφ
    by_contra hnot
    obtain ⟨G, hfin, _, hG, href⟩ := exists_finite_countermodel_mplusgrzb hnot
    have : Finite G.World := Finite.of_fintype G.World
    obtain ⟨n, hn, hnotn⟩ := not_mem_withDepth_of_finite_mplusgrzb_refute hG href
    have hφn : φ.splitTrans ∈ NormalLogic (withDepth MGLBAxioms n) :=
      Derives.mono (by rw [withDepth_def]; exact Set.subset_union_left) hφ
    exact hnotn (mem_mplusgrzb_withDepth_of_splitTrans_mem_mglb_withDepth hn hφn)

/-- Derivability form of Theorem 5.6:
`Derives MPlusGrzBAxioms φ ↔ Derives MGLBAxioms φ.splitTrans`. -/
theorem derives_mplusgrzb_iff_derives_mglb_splitTrans (φ : Formula ℕ) :
    Derives MPlusGrzBAxioms φ ↔ Derives MGLBAxioms φ.splitTrans :=
  mem_mplusgrzb_iff_splitTrans_mem_mglb φ

/-- Product-logic form of Theorem 5.6: the splitting translation faithfully embeds
$\mathbf{Grz} \times \mathbf{S5}$ into $\mathbf{GL} \times \mathbf{S5}$. -/
theorem mem_productLogic_grz_iff_splitTrans_mem_productLogic_gl (φ : Formula ℕ) :
    φ ∈ productLogic.{u} (UnimodalLogic GrzAxioms) ↔
      φ.splitTrans ∈ productLogic.{u} (UnimodalLogic GLAxioms) := by
  rw [productLogic_grz_eq_mplusgrzb.{u}, productLogic_gl_eq_mglb.{u}]
  exact mem_mplusgrzb_iff_splitTrans_mem_mglb φ

end FaithfulEmbedding

/-! ### One-Variable Fragments of Predicate Modal Logics (Theorem 5.9) -/

section OneVariableFragments

/-- Theorem 5.9(1): $\mathbf{M}^+\mathbf{GrzB}$ axiomatizes the one-variable
fragment of $\mathbf{Q}^+\mathbf{GrzB}$. -/
theorem axiomatizesOneVarFragment_mplusgrzb_qPlusGrzB :
    AxiomatizesOneVarFragment (NormalLogic MPlusGrzBAxioms) QPlusGrzB := by
  rw [← productLogic_grz_eq_mplusgrzb.{0}]
  refine axiomatizesOneVarFragment_of_criterion.{0} (fun φ hφ ↦ ?_) (fun F D _ hF ψ hψ ↦ ?_)
  · rw [productLogic_grz_eq_mplusgrzb.{0}] at hφ
    exact wajsbergTrans_mem_qPlusGrzB_of_derives hφ
  · exact sound_qPlusGrzB_prodBundle F D hF hψ

/-- Theorem 5.9(2): $\mathbf{MGLB}$ axiomatizes the one-variable fragment of
$\mathbf{QGLB}$. -/
theorem axiomatizesOneVarFragment_mglb_qGLB :
    AxiomatizesOneVarFragment (NormalLogic MGLBAxioms) QGLB := by
  rw [← productLogic_gl_eq_mglb.{0}]
  refine axiomatizesOneVarFragment_of_criterion.{0} (fun φ hφ ↦ ?_) (fun F D _ hF ψ hψ ↦ ?_)
  · rw [productLogic_gl_eq_mglb.{0}] at hφ
    exact wajsbergTrans_mem_qGLB_of_derives hφ
  · exact sound_qGLB_prodBundle F D hF hψ

/-- Theorem 5.9(3): $\mathbf{M}^+\mathbf{GrzB}[n]$ axiomatizes the
one-variable fragment of $\mathbf{Q}^+\mathbf{GrzB}[n]$ for every $n \ge 1$. -/
theorem axiomatizesOneVarFragment_mplusgrzb_withDepth {n : ℕ} (hn : 1 ≤ n) :
    AxiomatizesOneVarFragment (NormalLogic (withDepth MPlusGrzBAxioms n)) (QPlusGrzBDepth n) := by
  rw [← productLogic_grz_withDepth_eq_mplusgrzb.{0} hn]
  refine axiomatizesOneVarFragment_of_criterion.{0} (fun φ hφ ↦ ?_) (fun F D _ hF ψ hψ ↦ ?_)
  · rw [productLogic_grz_withDepth_eq_mplusgrzb.{0} hn] at hφ
    exact wajsbergTrans_mem_qPlusGrzBDepth_of_derives hφ
  · exact sound_qPlusGrzBDepth_prodBundle n F D hF hψ

/-- Theorem 5.9(4): $\mathbf{MGLB}[n]$ axiomatizes the one-variable fragment of
$\mathbf{QGLB}[n]$ for every $n \ge 1$. -/
theorem axiomatizesOneVarFragment_mglb_withDepth {n : ℕ} (hn : 1 ≤ n) :
    AxiomatizesOneVarFragment (NormalLogic (withDepth MGLBAxioms n)) (QGLBDepth n) := by
  rw [← productLogic_gl_withDepth_eq_mglb.{0} hn]
  refine axiomatizesOneVarFragment_of_criterion.{0} (fun φ hφ ↦ ?_) (fun F D _ hF ψ hψ ↦ ?_)
  · rw [productLogic_gl_withDepth_eq_mglb.{0} hn] at hφ
    exact wajsbergTrans_mem_qGLBDepth_of_derives hφ
  · exact sound_qGLBDepth_prodBundle n F D hF hψ

/-- Product-logic corollary of Theorem 5.9(1): $\mathbf{Grz} \times \mathbf{S5}$ axiomatizes the
one-variable fragment of $\mathbf{Q}^+\mathbf{GrzB}$. -/
theorem axiomatizesOneVarFragment_prodGrz_qPlusGrzB :
    AxiomatizesOneVarFragment (productLogic.{u} (UnimodalLogic GrzAxioms)) QPlusGrzB := by
  rw [productLogic_grz_eq_mplusgrzb.{u}]
  exact axiomatizesOneVarFragment_mplusgrzb_qPlusGrzB

/-- Product-logic corollary of Theorem 5.9(2): $\mathbf{GL} \times \mathbf{S5}$ axiomatizes the
one-variable fragment of $\mathbf{QGLB}$. -/
theorem axiomatizesOneVarFragment_prodGL_qGLB :
    AxiomatizesOneVarFragment (productLogic.{u} (UnimodalLogic GLAxioms)) QGLB := by
  rw [productLogic_gl_eq_mglb.{u}]
  exact axiomatizesOneVarFragment_mglb_qGLB

end OneVariableFragments

/-! ### Intended-Domain Non-Triviality Witnesses -/

section NonTriviality

/-- Non-triviality witness: `casariFormula 0` belongs to $\mathbf{Grz} \times \mathbf{S5}$
(and $\mathbf{M}^+\mathbf{GrzB}$) while remaining unprovable in $\mathbf{MGrzB}$, and its
Wajsberg translation belongs to $\mathbf{Q}^+\mathbf{GrzB}$. -/
theorem intended_domain_casari_separation :
    casariFormula 0 ∈ productLogic.{u} (UnimodalLogic GrzAxioms) ∧
      casariFormula 0 ∉ NormalLogic MGrzBAxioms ∧
      wajsbergTrans (casariFormula 0) ∈ QPlusGrzB := by
  refine ⟨?_, not_derives_mgrzb_casariFormula, ?_⟩
  · rw [productLogic_grz_eq_mplusgrzb.{u}]
    exact Derives.ax (by rw [MPlusGrzBAxioms_def]; exact Or.inl rfl)
  · exact (axiomatizesOneVarFragment_mplusgrzb_qPlusGrzB (casariFormula 0)).mp
      (Derives.ax (by rw [MPlusGrzBAxioms_def]; exact Or.inl rfl))

/-- Non-triviality witness: propositional variable `0` is outside both
$\mathbf{Grz} \times \mathbf{S5}$ and $\mathbf{GL} \times \mathbf{S5}$. -/
theorem intended_domain_var0_not_mem_products :
    Formula.var 0 ∉ productLogic.{u} (UnimodalLogic GrzAxioms) ∧
      Formula.var 0 ∉ productLogic.{u} (UnimodalLogic GLAxioms) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact not_mem_qPlusGrzB_atom0
      ((axiomatizesOneVarFragment_prodGrz_qPlusGrzB.{u} (.var 0)).mp h)
  · exact not_mem_qGLB_atom0
      ((axiomatizesOneVarFragment_prodGL_qGLB.{u} (.var 0)).mp h)

end NonTriviality

end Papers.arxiv_2512_09381

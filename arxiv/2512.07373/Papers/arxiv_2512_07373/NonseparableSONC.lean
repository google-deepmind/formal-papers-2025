module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L. Telek,
   "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.DecompSystem

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Papers.arxiv_2512_07373.WangLemma
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Nonnegative Barycentric Solutions for Nonseparable Signed Supports (Lemma 3.14)

Existence of a nonnegative solution $\delta \in \mathcal{Z}(\Lambda(\mathcal{A}_+, D), c)$
for every full-dimensional nonseparable signomial
$f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$ with $\mathbbm{1} \in \mathrm{Sing}_{>0}(f)$
(Lemma 3.14, `arXiv:2512.07373v3`,
`main.tex:1767-1884`), formalized under standard Lean axioms.

## Main declarations

- `exists_nonneg_mem_decompSolSet`: Lemma 3.14 in injective-family form.
- `exists_nonneg_mem_decompSolSet_equiv`: Lemma 3.14 indexed by an equivalence
  $e \colon \mathrm{Fin}\,r \simeq \Lambda(\mathcal{A}_+, D)$.

## Source correspondence

Source: E. Feliu, J. Ferrer, M. L. Telek, *Copositivity, discriminants and nonseparable signed
supports*, `arXiv:2512.07373v3` (`main.tex`).

- Lemma 3.14 (`main.tex:1767-1884`):
  `exists_nonneg_mem_decompSolSet`, `exists_nonneg_mem_decompSolSet_equiv`.

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

section Lemma314

private lemma sum_subtype_coe {α E : Type*} [AddCommMonoid E] (s : Finset α) (f : α → E) :
    ∑ a : ↥s, f a.1 = ∑ a ∈ s, f a := Finset.sum_attach s f

private lemma nonsignedCoeff_pos_of_mem {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) :
    nonsignedCoeff Apos Aneg f ∈ posCoeffOrthant ↑(Apos ∪ Aneg) := by
  have hs := hasSignedSupport_iff.mp (mem_signomialSet_iff.mp hf)
  refine mem_posCoeffOrthant_iff.mpr fun a ↦ ?_
  rw [nonsignedCoeff_apply, abs_pos]
  rcases Finset.mem_union.mp a.2 with ha | hb
  · exact (hs.2.1 a.1 ha).ne'
  · exact (hs.2.2.1 a.1 hb).ne

private lemma exists_nonneg_mem_decompSolSet_no_facet {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hfull : IsFullDim (Apos ∪ Aneg))
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos) (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D)
    (hno_facet : ¬ ∃ Γ_D : Set (Fin n → ℝ), Convex.IsFacet D Γ_D ∧ (Aneg : Set (Fin n → ℝ)) ⊆ Γ_D)
    {Δ : Fin r → Set (Fin n → ℝ)} (hΔ_inj : Function.Injective Δ)
    (hΔ_rng : Set.range Δ = (containingSimplices Apos D : Set (Set (Fin n → ℝ))))
    (hr1 : 1 < r) {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg)
    (h1 : (1 : Fin n → ℝ) ∈ posSingSet f) :
    ∃ δ, δ ∈ decompSolSet Apos Aneg Δ (nonsignedCoeff Apos Aneg f) := by
  classical
  set c := nonsignedCoeff Apos Aneg f
  have hf_supp := mem_signomialSet_iff.mp hf
  have hdisj := hf_supp.disjoint
  have hAne : Aneg.Nonempty := neg_nonempty_of_one_mem_posSingSet hns.apos_nonempty hf h1
  have hAneg_hull : (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos :=
    (isNonseparable_iff.mp hns).2.1
  have hfull_pos : IsFullDim Apos := by
    rw [isFullDim_iff, ← supportDim_union_eq_left hAneg_hull]
    exact isFullDim_iff.mp hfull
  have hn_pos : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0
    obtain ⟨a₀, ha₀⟩ := hns.apos_nonempty; obtain ⟨b₀, hb₀⟩ := hAne
    exact Finset.disjoint_left.mp hdisj ha₀ (Subsingleton.elim a₀ b₀ ▸ hb₀)
  have hΔ_cont : ∀ k : Fin r, Δ k ∈ containingSimplices Apos D := fun k ↦ by
    rw [← Finset.mem_coe, ← hΔ_rng]; exact ⟨k, rfl⟩
  have hΔ_simp : ∀ k : Fin r, Δ k ∈ dSimplices Apos :=
    fun k ↦ (mem_containingSimplices_iff.mp (hΔ_cont k)).1
  have hΔ_sub : ∀ k : Fin r, (Aneg : Set (Fin n → ℝ)) ⊆ Δ k :=
    fun k ↦ hns.subset_of_mem_containingSimplices hD hAnegD (hΔ_cont k)
  have hno_simp_facet : ∀ k : Fin r, ∀ Γ : Set (Fin n → ℝ),
      Convex.IsFacet (Δ k) Γ → ¬ (Aneg : Set (Fin n → ℝ)) ⊆ Γ := by
    intro k Γ hΓ hsub
    exact hno_facet ((exists_facet_of_cell_superset_iff_exists_simplex_facet hns hD hAnegD).mpr
      ⟨Δ k, hΔ_cont k, Γ, hΓ, hsub⟩)
  let j₀ : Fin r := ⟨0, Nat.zero_lt_of_lt hr1⟩
  have hApos_card : n + 1 < Apos.card := by
    have hk0 : j₀ ≠ ⟨1, hr1⟩ := by simp [j₀, Fin.ext_iff]
    have hΔ_ne : Δ j₀ ≠ Δ ⟨1, hr1⟩ := fun h ↦ hk0 (hΔ_inj h)
    have hsub0 := polytopeVerticesFinset_subset_of_mem_dSimplices (hΔ_simp j₀)
    have hsub1 := polytopeVerticesFinset_subset_of_mem_dSimplices (hΔ_simp ⟨1, hr1⟩)
    have hcard0 : (polytopeVerticesFinset (Δ j₀)).card = n + 1 := by
      rw [card_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp j₀), isFullDim_iff.mp hfull_pos]
    have hcard1 : (polytopeVerticesFinset (Δ ⟨1, hr1⟩)).card = n + 1 := by
      rw [card_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp ⟨1, hr1⟩),
        isFullDim_iff.mp hfull_pos]
    by_contra hle; have hle' : Apos.card ≤ n + 1 := by omega
    have heq0 := Finset.eq_of_subset_of_card_le hsub0 (by omega)
    have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    apply hΔ_ne
    rw [← supportHull_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp j₀),
      ← supportHull_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp ⟨1, hr1⟩), heq0, heq1]
  let M : Matrix ↥Apos (Fin r) ℝ := decompMatrix Apos Aneg Δ c
  let cplus : ↥Apos → ℝ := fun a ↦ c ⟨a.1, Finset.mem_union_left _ a.2⟩
  have hc_pos : ∀ x, 0 < c x := mem_posCoeffOrthant_iff.mp (nonsignedCoeff_pos_of_mem hf)
  have hM_nn : ∀ a k, 0 ≤ M a k := fun a k ↦ by
    dsimp [M]; rw [decompMatrix_apply]
    exact Finset.sum_nonneg fun b _ ↦
      mul_nonneg (simplexBarycentricCoord_nonneg (hΔ_simp k) (hΔ_sub k b.2) a.1) (hc_pos _).le
  have hM_pos_iff : ∀ a : ↥Apos, ∀ k : Fin r,
      0 < M a k ↔ a.1 ∈ polytopeVerticesFinset (Δ k) := by
    intro a k; refine ⟨fun hpos ↦ by_contra fun ha_not ↦ ?_, fun haV ↦ ?_⟩
    · dsimp [M] at hpos
      rw [decompMatrix_apply_eq_zero_of_notMem Apos Aneg Δ c ha_not] at hpos
      exact lt_irrefl 0 hpos
    · by_contra hle
      have hM0 : M a k = 0 := le_antisymm (not_lt.mp hle) (hM_nn a k)
      dsimp [M] at hM0; rw [decompMatrix_apply] at hM0
      have hlam0 : ∀ b ∈ Aneg, simplexBarycentricCoord (Δ k) b a.1 = 0 := fun b hb ↦ by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun (b' : ↥Aneg) _ ↦
          mul_nonneg (simplexBarycentricCoord_nonneg (hΔ_simp k) (hΔ_sub k b'.2) a.1)
            (hc_pos _).le).mp hM0 ⟨b, hb⟩ (Finset.mem_univ _)
        exact (mul_eq_zero.mp hterm).resolve_right (hc_pos _).ne'
      have hVcard2 : 2 ≤ (polytopeVerticesFinset (Δ k)).card := by
        rw [card_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp k),
          isFullDim_iff.mp hfull_pos]; omega
      have hfac : Convex.IsFacet (Δ k)
          (supportHull ((polytopeVerticesFinset (Δ k)).erase a.1)) := by
        nth_rw 1 [← supportHull_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp k)]
        exact isFacet_supportHull_erase
          (affineIndependent_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp k)) hVcard2 haV
      refine hno_simp_facet k _ hfac fun b hb ↦ ?_
      have hbΔ := hΔ_sub k hb
      have hsum1 : ∑ u ∈ (polytopeVerticesFinset (Δ k)).erase a.1,
          simplexBarycentricCoord (Δ k) b u = 1 := by
        rw [← sum_simplexBarycentricCoord (hΔ_simp k) hbΔ]
        exact Finset.sum_subset (Finset.erase_subset _ _) fun u huV hu ↦ by
          have : u = a.1 := by_contra fun hne ↦ hu (Finset.mem_erase.mpr ⟨hne, huV⟩)
          subst this; exact hlam0 b hb
      have hcomb : ∑ u ∈ (polytopeVerticesFinset (Δ k)).erase a.1,
          simplexBarycentricCoord (Δ k) b u • u = b := by
        nth_rw 2 [← sum_simplexBarycentricCoord_smul (hΔ_simp k) hbΔ]
        exact Finset.sum_subset (Finset.erase_subset _ _) fun u huV hu ↦ by
          have : u = a.1 := by_contra fun hne ↦ hu (Finset.mem_erase.mpr ⟨hne, huV⟩)
          subst this; rw [hlam0 b hb, zero_smul]
      rw [← hcomb, supportHull_def]
      exact (convex_convexHull ℝ _).sum_mem
        (fun u _ ↦ simplexBarycentricCoord_nonneg (hΔ_simp k) hbΔ u) hsum1
        fun u hu ↦ subset_convexHull ℝ _ hu
  have hM_zero_iff : ∀ a : ↥Apos, ∀ k : Fin r,
      M a k = 0 ↔ a.1 ∉ polytopeVerticesFinset (Δ k) := fun a k ↦ by
    refine ⟨fun hz hV ↦ ((hM_pos_iff a k).mpr hV).ne' hz,
      fun hnot ↦ decompMatrix_apply_eq_zero_of_notMem Apos Aneg Δ c hnot⟩
  have hcorr : ∀ j : Fin r,
      ∃ ψ : {a : ↥Apos // M a j = 0} → {k : Fin r // k ≠ j},
        Function.Injective ψ ∧
        (∀ a, a.1.1 ∈ polytopeVerticesFinset (Δ (ψ a).1)) ∧
        (∀ a a', a ≠ a' → M a.1 (ψ a').1 = 0) := by
    intro j
    let hΔj := hΔ_cont j
    let hΔjpoly := isPolytope_of_mem_dSimplices (hΔ_simp j)
    let φ := simplexCorrespondence hD hΔj
    have hmap : ∀ a : {a : ↥Apos // M a j = 0},
        ∃ k : Fin r, k ≠ j ∧ Δ k = (φ ⟨a.1.1, Finset.mem_sdiff.mpr ⟨a.1.2,
          fun hV ↦ ((hM_pos_iff a.1 j).mpr hV).ne' a.2⟩⟩ : Set (Fin n → ℝ)) := by
      intro a
      let x : ↥(Apos \ polytopeVerticesFinset (Δ j)) := ⟨a.1.1, Finset.mem_sdiff.mpr ⟨a.1.2,
        fun hV ↦ ((hM_pos_iff a.1 j).mpr hV).ne' a.2⟩⟩
      have hx_mem : (φ x : Set (Fin n → ℝ)) ∈ (containingSimplices Apos D : Set _) :=
        Finset.mem_coe.mpr (Finset.mem_of_mem_erase (φ x).2)
      rw [← hΔ_rng] at hx_mem
      obtain ⟨k, hk⟩ := hx_mem
      have hkj : k ≠ j := fun h ↦
        (Finset.mem_erase.mp (φ x).2).1 (hk.symm.trans (congrArg Δ h))
      exact ⟨k, hkj, hk⟩
    choose k hk_ne hk_eq using hmap
    refine ⟨fun a ↦ ⟨k a, hk_ne a⟩, fun a₁ a₂ heq ↦ ?_, fun a ↦ ?_, fun a a' hne ↦ ?_⟩
    · have hk12 : k a₁ = k a₂ := congrArg Subtype.val heq
      have hφeq : φ ⟨a₁.1.1, _⟩ = φ ⟨a₂.1.1, _⟩ :=
        Subtype.ext (by rw [← hk_eq a₁, ← hk_eq a₂, hk12])
      have hinj := injective_simplexCorrespondence hD hΔj hφeq
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj hinj))
    · have hspec := (simplexCorrespondence_spec hD hΔj
        ⟨a.1.1, Finset.mem_sdiff.mpr ⟨a.1.2,
          fun hV ↦ ((hM_pos_iff a.1 j).mpr hV).ne' a.2⟩⟩).2
      rw [← hk_eq a] at hspec
      exact (mem_polytopeVerticesFinset_iff_of_isPolytope
        (isPolytope_of_mem_dSimplices (hΔ_simp (k a)))).mpr hspec
    · rw [hM_zero_iff]
      intro hmem
      have hmem' := (mem_polytopeVerticesFinset_iff_of_isPolytope
        (isPolytope_of_mem_dSimplices (hΔ_simp (k a')))).mp hmem
      rw [hk_eq a'] at hmem'
      have hsub := polytopeVertices_simplexCorrespondence_subset hD hΔj
        ⟨a'.1.1, Finset.mem_sdiff.mpr ⟨a'.1.2,
          fun hV ↦ ((hM_pos_iff a'.1 j).mpr hV).ne' a'.2⟩⟩ hmem'
      rcases Set.mem_insert_iff.mp hsub with heq | hmemΔj
      · exact hne (Subtype.ext (Subtype.ext heq))
      · have hV := (mem_polytopeVerticesFinset_iff_of_isPolytope hΔjpoly).mpr hmemΔj
        exact ((hM_zero_iff a.1 j).mp a.2) hV
  have hsub_rank : ∀ j : Fin r,
      (M.submatrix (Subtype.val : {a : ↥Apos // M a j = 0} → ↥Apos)
        (Subtype.val : {k : Fin r // k ≠ j} → Fin r)).rank = Apos.card - (n + 1) := by
    intro j
    let Mj := M.submatrix (Subtype.val : {a : ↥Apos // M a j = 0} → ↥Apos)
      (Subtype.val : {k : Fin r // k ≠ j} → Fin r)
    obtain ⟨ψ, _, hψ_vert, hψ_zero⟩ := hcorr j
    have hcard_rows : Fintype.card {a : ↥Apos // M a j = 0} = Apos.card - (n + 1) := by
      let e : {a : ↥Apos // M a j = 0} ≃ ↥(Apos \ polytopeVerticesFinset (Δ j)) :=
        { toFun := fun a ↦ ⟨a.1.1, Finset.mem_sdiff.mpr ⟨a.1.2, (hM_zero_iff a.1 j).mp a.2⟩⟩
          invFun := fun b ↦ ⟨⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩,
            (hM_zero_iff ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩ j).mpr
              (Finset.mem_sdiff.mp b.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_coe,
        Finset.card_sdiff_of_subset (polytopeVerticesFinset_subset_of_mem_dSimplices (hΔ_simp j)),
        card_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp j), isFullDim_iff.mp hfull_pos]
    have hle : Mj.rank ≤ Fintype.card {a : ↥Apos // M a j = 0} := Mj.rank_le_card_height
    let D_diag := Mj.submatrix id ψ
    have hdiag_eq :
        D_diag = Matrix.diagonal (fun a : {a : ↥Apos // M a j = 0} ↦ M a.1 (ψ a).1) := by
      ext a a'; by_cases h : a = a'
      · subst h; simp [D_diag, Mj]
      · simp [D_diag, Mj, h, hψ_zero a a' h]
    have hD_rank : D_diag.rank = Fintype.card {a : ↥Apos // M a j = 0} := by
      rw [hdiag_eq, Matrix.rank_diagonal]
      have hall : ∀ a : {a : ↥Apos // M a j = 0}, M a.1 (ψ a).1 ≠ 0 :=
        fun a ↦ ((hM_pos_iff a.1 (ψ a).1).mpr (hψ_vert a)).ne'
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a ↦ hall a)
    have hge : Fintype.card {a : ↥Apos // M a j = 0} ≤ Mj.rank :=
      hD_rank.symm.trans_le (Mj.rank_submatrix_le id ψ)
    exact (le_antisymm hle hge).trans hcard_rows
  have hM_rank_ge : ∀ j : Fin r, Apos.card - (n + 1) + 1 ≤ M.rank := by
    intro j
    obtain ⟨ψ, _, hψ_vert, hψ_zero⟩ := hcorr j
    let cols : Option {a : ↥Apos // M a j = 0} → (↥Apos → ℝ) := fun x ↦ match x with
      | none => M.col j
      | some a => M.col (ψ a).1
    have hli : LinearIndependent ℝ cols := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hgsome : ∀ a : {a : ↥Apos // M a j = 0}, g (some a) = 0 := fun a ↦ by
        have ha := congrFun hg a.1
        rw [Finset.sum_apply, Fintype.sum_option] at ha
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cols, Matrix.col_apply] at ha
        have hrest : ∑ a' : {a : ↥Apos // M a j = 0}, g (some a') * M a.1 (ψ a').1 =
            g (some a) * M a.1 (ψ a).1 := Finset.sum_eq_single a
          (fun a' _ hne ↦ by rw [hψ_zero a a' hne.symm, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ a) h)
        rw [a.2, mul_zero, zero_add, hrest] at ha
        exact (mul_eq_zero.mp ha).resolve_right ((hM_pos_iff a.1 (ψ a).1).mpr (hψ_vert a)).ne'
      have hgnone : g none = 0 := by
        obtain ⟨v₀, hv₀⟩ := polytopeVerticesFinset_nonempty_of_mem_dSimplices (hΔ_simp j)
        let v₀' : ↥Apos := ⟨v₀, polytopeVerticesFinset_subset_of_mem_dSimplices (hΔ_simp j) hv₀⟩
        have hv := congrFun hg v₀'
        rw [Finset.sum_apply, Fintype.sum_option] at hv
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cols, Matrix.col_apply, hgsome,
          zero_mul, Finset.sum_const_zero, add_zero] at hv
        exact (mul_eq_zero.mp hv).resolve_right ((hM_pos_iff v₀' j).mpr hv₀).ne'
      intro x; cases x with
      | none => exact hgnone
      | some a => exact hgsome a
    have hspan_le : Submodule.span ℝ (Set.range cols) ≤ LinearMap.range M.mulVecLin := by
      rw [Matrix.range_mulVecLin]; refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩; cases x with
      | none => exact Submodule.subset_span ⟨j, rfl⟩
      | some a => exact Submodule.subset_span ⟨(ψ a).1, rfl⟩
    have hfin := Submodule.finrank_mono hspan_le
    rw [finrank_span_eq_card hli] at hfin
    change Fintype.card (Option {a : ↥Apos // M a j = 0}) ≤ M.rank at hfin
    have hcard_opt : Fintype.card (Option {a : ↥Apos // M a j = 0}) =
        Fintype.card {a : ↥Apos // M a j = 0} + 1 := Fintype.card_option
    have hcard_rows : Fintype.card {a : ↥Apos // M a j = 0} = Apos.card - (n + 1) := by
      let e : {a : ↥Apos // M a j = 0} ≃ ↥(Apos \ polytopeVerticesFinset (Δ j)) :=
        { toFun := fun a ↦ ⟨a.1.1, Finset.mem_sdiff.mpr ⟨a.1.2, (hM_zero_iff a.1 j).mp a.2⟩⟩
          invFun := fun b ↦ ⟨⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩,
            (hM_zero_iff ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩ j).mpr
              (Finset.mem_sdiff.mp b.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_coe,
        Finset.card_sdiff_of_subset (polytopeVerticesFinset_subset_of_mem_dSimplices (hΔ_simp j)),
        card_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp j), isFullDim_iff.mp hfull_pos]
    omega
  let Cneg : ℝ := ∑ b : ↥Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩
  have hCneg_pos : 0 < Cneg := Finset.sum_pos (fun b _ ↦ hc_pos _)
    (let ⟨b₀, hb₀⟩ := hAne; ⟨⟨b₀, hb₀⟩, Finset.mem_univ _⟩)
  let bbar : Fin n → ℝ := Cneg⁻¹ • ∑ b : ↥Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ • b.1
  let N : Matrix (Fin n) ↥Apos ℝ := Matrix.of fun i a ↦ a.1 i - bbar i
  have hNM : ∀ k : Fin r, N *ᵥ (fun a ↦ M a k) = 0 := fun k ↦ by
    ext i; simp only [Matrix.mulVec, dotProduct, N, Matrix.of_apply, Pi.zero_apply, M,
      decompMatrix_apply]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∑ b : ↥Aneg, ∑ a : ↥Apos, (a.1 i - bbar i) *
          (simplexBarycentricCoord (Δ k) b.1 a.1 * c ⟨b.1, Finset.mem_union_right _ b.2⟩) =
        ∑ b : ↥Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ * (b.1 i - bbar i) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsum_1 : ∑ a : ↥Apos, simplexBarycentricCoord (Δ k) b.1 a.1 = 1 := by
        rw [sum_subtype_coe Apos (fun a ↦ simplexBarycentricCoord (Δ k) b.1 a)]
        exact sum_simplexBarycentricCoord_apos (hΔ_simp k) (hΔ_sub k b.2)
      have hsum_i : ∑ a : ↥Apos, simplexBarycentricCoord (Δ k) b.1 a.1 * a.1 i = b.1 i := by
        have hc := congrFun (sum_simplexBarycentricCoord_smul_apos (hΔ_simp k) (hΔ_sub k b.2)) i
        rw [sum_subtype_coe Apos (fun a ↦ simplexBarycentricCoord (Δ k) b.1 a * a i)]
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc
      calc ∑ a : ↥Apos, (a.1 i - bbar i) *
              (simplexBarycentricCoord (Δ k) b.1 a.1 * c ⟨b.1, Finset.mem_union_right _ b.2⟩)
          = c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
              ((∑ a : ↥Apos, simplexBarycentricCoord (Δ k) b.1 a.1 * a.1 i) -
                bbar i * ∑ a : ↥Apos, simplexBarycentricCoord (Δ k) b.1 a.1) := by
            rw [Finset.mul_sum, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = c ⟨b.1, Finset.mem_union_right _ b.2⟩ * (b.1 i - bbar i) := by
            rw [hsum_i, hsum_1, mul_one]
    rw [hinner]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change (∑ b : ↥Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ * b.1 i) - Cneg * bbar i = 0
    have hbbar_i : Cneg * bbar i =
        ∑ b : ↥Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ * b.1 i := by
      simp only [bbar, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_inv_cancel_left₀
        hCneg_pos.ne']
    rw [hbbar_i, sub_self]
  have hNc : N *ᵥ cplus = 0 := by
    obtain ⟨hsum_f, hlin_f⟩ := (one_mem_posSingSet_iff_of_hasSignedSupport hf_supp).mp h1
    have hs := hasSignedSupport_iff.mp hf_supp
    have hc_sum : ∑ a : ↥Apos, cplus a = Cneg := by
      have hA : ∑ a : ↥Apos, cplus a = ∑ a ∈ Apos, f a := by
        rw [← sum_subtype_coe Apos f]
        exact Finset.sum_congr rfl fun a _ ↦ by
          dsimp [cplus, c]; rw [nonsignedCoeff_apply, abs_of_pos (hs.2.1 a.1 a.2)]
      have hB : Cneg = ∑ b ∈ Aneg, (-f b) := by
        rw [← sum_subtype_coe Aneg fun b ↦ -f b]
        exact Finset.sum_congr rfl fun b _ ↦ by
          dsimp [c]; rw [nonsignedCoeff_apply, abs_of_neg (hs.2.2.1 b.1 b.2)]
      rw [hA, hB, hsum_f]
    have hc_lin : ∑ a : ↥Apos, cplus a • a.1 =
        ∑ b : ↥Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ • b.1 := by
      have hA : ∑ a : ↥Apos, cplus a • a.1 = ∑ a ∈ Apos, f a • a := by
        rw [← sum_subtype_coe Apos fun a ↦ f a • a]
        exact Finset.sum_congr rfl fun a _ ↦ by
          dsimp [cplus, c]; rw [nonsignedCoeff_apply, abs_of_pos (hs.2.1 a.1 a.2)]
      have hB : ∑ b : ↥Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ • b.1 =
          ∑ b ∈ Aneg, (-f b) • b := by
        rw [← sum_subtype_coe Aneg fun b ↦ (-f b) • b]
        exact Finset.sum_congr rfl fun b _ ↦ by
          dsimp [c]; rw [nonsignedCoeff_apply, abs_of_neg (hs.2.2.1 b.1 b.2)]
      rw [hA, hB, hlin_f]
    ext i; simp only [Matrix.mulVec, dotProduct, N, Matrix.of_apply, Pi.zero_apply]
    have hlin_i : ∑ a : ↥Apos, cplus a * a.1 i = Cneg * bbar i := by
      have h := congrFun hc_lin i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [h]; simp only [bbar, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        mul_inv_cancel_left₀ hCneg_pos.ne']
    calc ∑ a : ↥Apos, (a.1 i - bbar i) * cplus a
        = (∑ a : ↥Apos, cplus a * a.1 i) - (∑ a : ↥Apos, cplus a) * bbar i := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          rw [Finset.sum_mul]
          congr 1 <;> exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      _ = 0 := by rw [hlin_i, hc_sum, sub_self]
  have hN_surj : LinearMap.range N.mulVecLin = ⊤ := by
    have hvec_top : vectorSpan ℝ (Apos : Set (Fin n → ℝ)) = ⊤ := by
      rw [← direction_affineSpan, ← affineSpan_convexHull, ← supportHull_def]
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [direction_affineSpan, ← Convex.affineDim_def, ← supportDim_def,
        isFullDim_iff.mp hfull_pos, Module.finrank_fin_fun]
    rw [eq_top_iff, ← hvec_top]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    refine ⟨Pi.single ⟨a₁, ha₁⟩ 1 - Pi.single ⟨a₂, ha₂⟩ 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_sub]
    ext i
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, N, Matrix.of_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, vsub_eq_sub, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  have hkerN_dim : Module.finrank ℝ (LinearMap.ker N.mulVecLin) = Apos.card - n := by
    have h := N.mulVecLin.finrank_range_add_finrank_ker
    rw [hN_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at h
    omega
  have hrange_le_ker : LinearMap.range M.mulVecLin ≤ LinearMap.ker N.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    have hx : M *ᵥ x = ∑ k : Fin r, x k • (fun a ↦ M a k) := by
      ext a; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hx, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [Matrix.mulVec_smul, hNM k, smul_zero]
  have hM_rank_le : M.rank ≤ Apos.card - n :=
    (Submodule.finrank_mono hrange_le_ker).trans_eq hkerN_dim
  have hM_rank_eq : M.rank = Apos.card - n := by
    have h0 := hM_rank_ge j₀; omega
  have hrange_eq_ker : LinearMap.range M.mulVecLin = LinearMap.ker N.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hrange_le_ker
      (by change M.rank = _; rw [hkerN_dim]; exact hM_rank_eq)
  have hc_mem_range : cplus ∈ LinearMap.range M.mulVecLin := by
    rw [hrange_eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hNc
  obtain ⟨δ, hδnn, hδeq⟩ := exists_nonneg_mulVec_eq_of_submatrix_conditions M cplus
    (by have := hM_rank_ge j₀; omega) (fun j ↦ by rw [hsub_rank j, hM_rank_eq]; omega)
    (let ⟨δ₀, hδ₀⟩ := hc_mem_range; ⟨δ₀, hδ₀⟩)
    (fun j ↦ by
      obtain ⟨ψ, hψ_inj, hψ_vert, hψ_zero⟩ := hcorr j
      let δhat : {k : Fin r // k ≠ j} → ℝ := fun k ↦
        if hk : ∃ a : {a : ↥Apos // M a j = 0}, ψ a = k then
          cplus hk.choose.1 / M hk.choose.1 k.1
        else 0
      refine ⟨δhat, fun k ↦ ?_, ?_⟩
      · dsimp only [δhat]; split_ifs with hk
        · exact div_nonneg (hc_pos _).le (hM_nn _ _)
        · exact le_rfl
      · ext a
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        have hsum_single :
            ∑ k : {k : Fin r // k ≠ j}, M a.1 k.1 * δhat k = M a.1 (ψ a).1 * δhat (ψ a) :=
          Finset.sum_eq_single (ψ a)
            (fun k _ hne ↦ by
              dsimp only [δhat]; split_ifs with hk
              · have hk_eq : k.1 = (ψ hk.choose).1 := congrArg Subtype.val hk.choose_spec.symm
                rw [hk_eq, hψ_zero a hk.choose
                  (fun h ↦ hne (hk.choose_spec ▸ congrArg ψ h.symm)), zero_mul]
              · rw [mul_zero])
            (fun h ↦ absurd (Finset.mem_univ _) h)
        rw [hsum_single]
        have hδa : δhat (ψ a) = cplus a.1 / M a.1 (ψ a).1 := by
          dsimp only [δhat]; split_ifs with hk
          · rw [hψ_inj hk.choose_spec]
          · exact absurd ⟨a, rfl⟩ hk
        rw [hδa, mul_div_cancel₀ _ ((hM_pos_iff a.1 (ψ a).1).mpr (hψ_vert a)).ne'])
  exact ⟨δ, mem_decompSolSet_iff_mulVec.mpr ⟨hδnn, hδeq⟩⟩

private lemma convex_combo_mem_interior_of_mem_interior {n : ℕ} {D : Set (Fin n → ℝ)}
    (hDconv : Convex ℝ D) {x y : Fin n → ℝ} (hx : x ∈ D) (hy : y ∈ interior D)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : (1 - t) • x + t • y ∈ interior D := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨t * ρ, mul_pos ht0 hρ, ?_⟩)
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let y' : Fin n → ℝ := y + t⁻¹ • (z - ((1 - t) • x + t • y))
  have hy' : y' ∈ D := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr ht0.le)]
    calc t⁻¹ * ‖z - ((1 - t) • x + t • y)‖ < t⁻¹ * (t * ρ) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
      _ = ρ := inv_mul_cancel_left₀ ht0.ne' _)
  have hz_eq : z = (1 - t) • x + t • y' := by
    dsimp [y']; rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel
  rw [hz_eq]
  exact hDconv hx hy' (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)

/-- **Lemma 3.14** (`main.tex:1767-1884`):
for a full-dimensional nonseparable pair $(\mathcal{A}_+, \mathcal{A}_-)$ with
$\mathcal{A}_- \subseteq D \in \mathcal{F}_n(\mathcal{A}_+)$, any
$f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$ with $\mathbbm{1} \in \mathrm{Sing}_{>0}(f)$
admits a nonnegative barycentric solution $\delta \in \mathcal{Z}(\Lambda(\mathcal{A}_+, D), c)$,
formalized under standard Lean axioms. -/
theorem exists_nonneg_mem_decompSolSet {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hfull : IsFullDim (Apos ∪ Aneg))
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D)
    {Δ : Fin r → Set (Fin n → ℝ)} (hΔ_inj : Function.Injective Δ)
    (hΔ_rng : Set.range Δ = (containingSimplices Apos D : Set (Set (Fin n → ℝ))))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg)
    (h1 : (1 : Fin n → ℝ) ∈ posSingSet f) :
    ∃ δ, δ ∈ decompSolSet Apos Aneg Δ (nonsignedCoeff Apos Aneg f) := by
  classical
  set c := nonsignedCoeff Apos Aneg f
  have hf_supp := mem_signomialSet_iff.mp hf
  have hdisj := hf_supp.disjoint
  have hAne : Aneg.Nonempty := neg_nonempty_of_one_mem_posSingSet hns.apos_nonempty hf h1
  have hAneg_hull : (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos :=
    (isNonseparable_iff.mp hns).2.1
  have hfull_pos : IsFullDim Apos := by
    rw [isFullDim_iff, ← supportDim_union_eq_left hAneg_hull]
    exact isFullDim_iff.mp hfull
  have hn_pos : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0
    obtain ⟨a₀, ha₀⟩ := hns.apos_nonempty; obtain ⟨b₀, hb₀⟩ := hAne
    exact Finset.disjoint_left.mp hdisj ha₀ (Subsingleton.elim a₀ b₀ ▸ hb₀)
  have hΔ_cont : ∀ k : Fin r, Δ k ∈ containingSimplices Apos D := fun k ↦ by
    rw [← Finset.mem_coe, ← hΔ_rng]; exact ⟨k, rfl⟩
  have hΔ_simp : ∀ k : Fin r, Δ k ∈ dSimplices Apos :=
    fun k ↦ (mem_containingSimplices_iff.mp (hΔ_cont k)).1
  have hΔ_sub : ∀ k : Fin r, (Aneg : Set (Fin n → ℝ)) ⊆ Δ k :=
    fun k ↦ hns.subset_of_mem_containingSimplices hD hAnegD (hΔ_cont k)
  have hr_pos : 0 < r := by
    obtain ⟨S, hS⟩ := containingSimplices_nonempty hD
    have hS' : S ∈ Set.range Δ := hΔ_rng ▸ Finset.mem_coe.mpr hS
    obtain ⟨k, _⟩ := hS'; exact Fin.pos k
  rcases Nat.lt_trichotomy r 1 with hlt | rfl | hr1
  · omega
  · have hApos_sub : Apos ⊆ polytopeVerticesFinset (Δ 0) := fun a ha ↦ by
      by_contra ha_not
      let hΔ0 := hΔ_cont 0
      let S := (simplexCorrespondence hD hΔ0
        ⟨a, Finset.mem_sdiff.mpr ⟨ha, ha_not⟩⟩ : Set (Fin n → ℝ))
      have hS_ne : S ≠ Δ 0 :=
        (Finset.mem_erase.mp (simplexCorrespondence hD hΔ0 _).2).1
      have hS_rng : S ∈ Set.range Δ := hΔ_rng ▸ Finset.mem_coe.mpr
        (Finset.mem_of_mem_erase (simplexCorrespondence hD hΔ0 _).2)
      obtain ⟨k, hk⟩ := hS_rng
      have hk0 : k = 0 := Subsingleton.elim k 0
      exact hS_ne (hk.symm.trans (congrArg Δ hk0))
    have hVeq : polytopeVerticesFinset (Δ 0) = Apos :=
      Finset.Subset.antisymm (polytopeVerticesFinset_subset_of_mem_dSimplices (hΔ_simp 0)) hApos_sub
    have hext : IsExtendedCircuit Apos Aneg := isExtendedCircuit_iff.mpr ⟨hdisj, hns.apos_nonempty,
      hVeq ▸ affineIndependent_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp 0),
      by rw [← hVeq, supportHull_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp 0)]
         exact hΔ_sub 0⟩
    have hbary := (one_mem_posSingSet_iff_vertexBarycentricCoord hext hf).mp h1
    refine ⟨fun _ ↦ 1, mem_decompSolSet_iff.mpr ⟨fun _ ↦ zero_le_one, fun a ↦ ?_⟩⟩
    rw [Fin.sum_univ_one, one_mul]
    simpa [simplexBarycentricCoord_def, hVeq, c] using hbary a
  · by_cases hfac :
        ∃ Γ_D : Set (Fin n → ℝ), Convex.IsFacet D Γ_D ∧ (Aneg : Set (Fin n → ℝ)) ⊆ Γ_D
    · obtain ⟨Γ_D, hΓD, hAnegΓ⟩ := hfac
      let j₀ : Fin r := ⟨0, Nat.zero_lt_of_lt hr1⟩
      obtain ⟨hDconv, hDne, hDsub, hDdim, _, _⟩ := mem_topRegularCells_iff_simplex_chamber.mp hD
      have hDpoly := (isPolyhedralSubdivision_commonRegularRefinement Apos).isPolytope_of_mem
        (mem_topRegularCells_iff.mp hD).1
      have hDn : Convex.affineDim D = n := hDdim.trans (isFullDim_iff.mp hfull_pos)
      have hint_eq : interior D = intrinsicInterior ℝ D := by
        ext x; rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds]
        have htop : affineSpan ℝ D = ⊤ := by
          obtain ⟨y, hy⟩ := hDne
          refine AffineSubspace.ext_of_direction_eq ?_ ⟨y, subset_affineSpan ℝ D hy, trivial⟩
          rw [direction_affineSpan, AffineSubspace.direction_top]
          exact Submodule.eq_top_of_finrank_eq
            (by rw [← Convex.affineDim_def, Module.finrank_fin_fun]; exact hDn)
        rw [htop]
        exact ⟨fun hx ↦ ⟨trivial, Filter.Eventually.mono hx fun _ h _ ↦ h⟩,
          fun ⟨_, h⟩ ↦ h.mono fun _ h' ↦ h' trivial⟩
      obtain ⟨x_int, hx_int⟩ := hDne.intrinsicInterior hDpoly.convex
      rw [← hint_eq] at hx_int
      obtain ⟨b', hb'⟩ := hAne
      let v₀ : Fin n → ℝ := x_int - b'
      let c_pert : ℝ → ↥Apos → ℝ := fun t a ↦
        c ⟨a.1, Finset.mem_union_left _ a.2⟩ +
          (simplexBarycentricCoord (Δ j₀) (b' + t • v₀) a.1 -
            simplexBarycentricCoord (Δ j₀) b' a.1) * c ⟨b', Finset.mem_union_right _ hb'⟩
      have hc_pert_cont : ∀ a : ↥Apos, Continuous (fun t : ℝ ↦ c_pert t a) := fun a ↦ by
        refine continuous_const.add ((Continuous.sub ?_ continuous_const).mul continuous_const)
        exact (continuous_simplexBarycentricCoord hfull_pos (hΔ_simp j₀) a.1).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      have hev_pos : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ a : ↥Apos, 0 < c_pert t a :=
        Filter.eventually_all.mpr fun a ↦ continuousAt_const.eventually_lt
          (hc_pert_cont a).continuousAt (by
            dsimp [c_pert]
            rw [zero_smul, add_zero, sub_self, zero_mul, add_zero]
            exact mem_posCoeffOrthant_iff.mp (nonsignedCoeff_pos_of_mem hf)
              ⟨a.1, Finset.mem_union_left _ a.2⟩)
      have hev_not : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), b' + t • v₀ ∉ Aneg.erase b' := by
        have hopen : IsOpen ((Aneg.erase b' : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))ᶜ :=
          (Aneg.erase b').finite_toSet.isClosed.isOpen_compl
        have hc : ContinuousAt (fun t : ℝ ↦ b' + t • v₀) (0 : ℝ) :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        filter_upwards [hc.preimage_mem_nhds (hopen.mem_nhds (by simp))] with t ht
        exact ht
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (hev_pos.and hev_not)
      let s : ℝ := min 1 (δ₀ / 2)
      have hs_pos : 0 < s := lt_min zero_lt_one (half_pos hδ₀_pos)
      have hs_le1 : s ≤ 1 := min_le_left 1 _
      have hs_lt : s < δ₀ := (min_le_right 1 _).trans_lt (half_lt_self hδ₀_pos)
      let ε : ℕ → ℝ := fun k ↦ s / (k + 1 : ℕ)
      have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ div_pos hs_pos (by positivity)
      have hε_le : ∀ k : ℕ, ε k ≤ s := fun k ↦
        div_le_self hs_pos.le (by exact_mod_cast Nat.succ_pos k)
      have hε_ball : ∀ k : ℕ, dist (ε k) 0 < δ₀ := fun k ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos k)]; exact (hε_le k).trans_lt hs_lt
      have hδ_seq : ∀ k : ℕ, ∃ δ : Fin r → ℝ, (∀ j, 0 ≤ δ j) ∧ ∑ j, δ j = 1 ∧
          ∀ a : ↥Apos, c_pert (ε k) a =
            ∑ j : Fin r, δ j * (simplexBarycentricCoord (Δ j) (b' + ε k • v₀) a.1 *
              c ⟨b', Finset.mem_union_right _ hb'⟩ +
              ∑ b ∈ (Aneg.erase b').attach, simplexBarycentricCoord (Δ j) b.1 a.1 *
                c ⟨b.1, Finset.mem_union_right _ (Finset.mem_of_mem_erase b.2)⟩) := by
        intro k
        let bk : Fin n → ℝ := b' + ε k • v₀
        let Aneg_k : Finset (Fin n → ℝ) := insert bk (Aneg.erase b')
        have hbk_intD : bk ∈ interior D := by
          have heq : bk = (1 - ε k) • b' + ε k • x_int := by
            dsimp [bk, v₀]; rw [sub_smul, one_smul, smul_sub]; abel
          rw [heq]
          exact convex_combo_mem_interior_of_mem_interior hDconv (hAnegD hb') hx_int
            (hε_pos k) ((hε_le k).trans hs_le1)
        have hbk_notA : bk ∉ Apos := fun ha ↦
          notMem_intrinsicInterior_of_mem_topRegularCells hD
            (by rw [isFullDim_iff.mp hfull_pos]; exact hn_pos) ha (hint_eq ▸ hbk_intD)
        have hdisj_k : Disjoint Apos Aneg_k := Finset.disjoint_right.mpr fun b hb ↦ by
          rcases Finset.mem_insert.mp hb with rfl | hb_er
          · exact hbk_notA
          · exact Finset.disjoint_right.mp hdisj (Finset.mem_of_mem_erase hb_er)
        have hAneg_D_k : (Aneg_k : Set (Fin n → ℝ)) ⊆ D := by
          intro b hb; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb_er
          · exact interior_subset hbk_intD
          · exact hAnegD (Finset.mem_of_mem_erase hb_er)
        have hAneg_hull_k : (Aneg_k : Set (Fin n → ℝ)) ⊆ supportHull Apos :=
          hAneg_D_k.trans hDsub
        have hns_k : IsNonseparable Apos Aneg_k :=
          isNonseparable_iff.mpr ⟨hdisj_k, hAneg_hull_k, D, hD, hAneg_D_k⟩
        have hfull_k : IsFullDim (Apos ∪ Aneg_k) := by
          rw [isFullDim_iff, supportDim_union_eq_left hAneg_hull_k]
          exact isFullDim_iff.mp hfull_pos
        have hno_facet_k : ¬ ∃ Γ : Set (Fin n → ℝ),
            Convex.IsFacet D Γ ∧ (Aneg_k : Set (Fin n → ℝ)) ⊆ Γ := by
          rintro ⟨Γ, hΓ, hsubΓ⟩
          exact hΓ.2.2.1 (IsExposed.eq_of_mem_intrinsicInterior hΓ.1
            (hsubΓ (Finset.mem_coe.mpr (Finset.mem_insert_self bk _))) (hint_eq ▸ hbk_intD))
        have hbk_not_er : bk ∉ Aneg.erase b' := (hδ₀ (hε_ball k)).2
        have hc_pos : ∀ x, 0 < c x := mem_posCoeffOrthant_iff.mp (nonsignedCoeff_pos_of_mem hf)
        let cb' : ℝ := c ⟨b', Finset.mem_union_right _ hb'⟩
        let ck : ↑(Apos ∪ Aneg_k) → ℝ := fun x ↦
          if hxa : x.1 ∈ Apos then c_pert (ε k) ⟨x.1, hxa⟩
          else if hxb : x.1 = bk then cb'
          else c ⟨x.1, Finset.mem_union_right _ (Finset.mem_of_mem_erase
            ((Finset.mem_insert.mp ((Finset.mem_union.mp x.2).resolve_left hxa)).resolve_left
              hxb))⟩
        have hck_pos : ck ∈ posCoeffOrthant ↑(Apos ∪ Aneg_k) :=
          mem_posCoeffOrthant_iff.mpr fun x ↦ by
            dsimp only [ck]; split_ifs with hxa hxb
            · exact (hδ₀ (hε_ball k)).1 ⟨x.1, hxa⟩
            · exact hc_pos _
            · exact hc_pos _
        let fk := signomialOfNonsigned Apos Aneg_k ck
        have hfk_supp : fk ∈ signomialSet Apos Aneg_k :=
          mem_signomialSet_iff.mpr (hasSignedSupport_signomialOfNonsigned hdisj_k hck_pos)
        have hck_eq : nonsignedCoeff Apos Aneg_k fk = ck :=
          nonsignedCoeff_signomialOfNonsigned Apos Aneg_k
            (fun x ↦ (mem_posCoeffOrthant_iff.mp hck_pos x).le)
        have hck_pos_val : ∀ a : ↥Apos, ck ⟨a.1, Finset.mem_union_left _ a.2⟩ = c_pert (ε k) a :=
          fun a ↦ by simp [ck, a.2]
        have hck_bk_val :
            ck ⟨bk, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩ = cb' := by
          simp [ck, hbk_notA]
        have hck_er_val : ∀ (b : Fin n → ℝ) (hb_er : b ∈ Aneg.erase b'),
            ck ⟨b, Finset.mem_union_right _ (Finset.mem_insert_of_mem hb_er)⟩ =
              c ⟨b, Finset.mem_union_right _ (Finset.mem_of_mem_erase hb_er)⟩ :=
          fun b hb_er ↦ by
            have hb_notA : b ∉ Apos :=
              Finset.disjoint_right.mp hdisj (Finset.mem_of_mem_erase hb_er)
            have hb_ne : b ≠ bk := fun h ↦ hbk_not_er (h ▸ hb_er)
            simp [ck, hb_notA, hb_ne]
        have hbk_Δ : ∀ j : Fin r, bk ∈ Δ j := fun j ↦
          subset_of_mem_containingSimplices hDpoly (hΔ_cont j) (interior_subset hbk_intD)
        have hfk_sing : (1 : Fin n → ℝ) ∈ posSingSet fk := by
          have hfk_hss := mem_signomialSet_iff.mp hfk_supp
          obtain ⟨hsum_f, hlin_f⟩ := (one_mem_posSingSet_iff_of_hasSignedSupport hf_supp).mp h1
          have hs := hasSignedSupport_iff.mp hf_supp
          have hneg_coeff : ∀ b ∈ Aneg_k, -fk b =
              if b = bk then cb' else -f b := fun b hb ↦ by
            have hrb := signomialOfNonsigned_apply_of_mem_right hdisj_k ck hb
            rw [hrb, neg_neg]
            rcases Finset.mem_insert.mp hb with rfl | hb_er
            · simp [hck_bk_val]
            · have hb_ne : b ≠ bk := fun h ↦ hbk_not_er (h ▸ hb_er)
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb_ne), hck_er_val b hb_er]
              simp only [c, nonsignedCoeff_apply,
                abs_of_neg (hs.2.2.1 b (Finset.mem_of_mem_erase hb_er))]
          have hcb'_eq : cb' = -f b' := by
            simp [cb', c, nonsignedCoeff_apply, abs_of_neg (hs.2.2.1 b' hb')]
          have hsum_neg_eq : ∑ b ∈ Aneg_k, (-fk b) = ∑ b ∈ Aneg, (-f b) := by
            rw [Finset.sum_congr rfl hneg_coeff, Finset.sum_insert hbk_not_er,
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            have her : ∑ b ∈ Aneg.erase b', (if b = bk then cb' else -f b) =
                ∑ b ∈ Aneg.erase b', (-f b) := Finset.sum_congr rfl fun b hb_er ↦
              ite_eq_right_iff.mpr (fun h ↦ absurd h (fun h' ↦ hbk_not_er (h' ▸ hb_er)))
            rw [her, hcb'_eq, Finset.add_sum_erase Aneg (fun b ↦ -f b) hb']
          have hlin_neg_eq : ∑ b ∈ Aneg_k, (-fk b) • b =
              (∑ b ∈ Aneg, (-f b) • b) + cb' • (bk - b') := by
            have hcongr : ∑ b ∈ Aneg_k, (-fk b) • b =
                ∑ b ∈ Aneg_k, (if b = bk then cb' else -f b) • b :=
              Finset.sum_congr rfl fun b hb ↦ congrArg (· • b) (hneg_coeff b hb)
            rw [hcongr, Finset.sum_insert hbk_not_er, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            have her : ∑ b ∈ Aneg.erase b', (if b = bk then cb' else -f b) • b =
                ∑ b ∈ Aneg.erase b', (-f b) • b := Finset.sum_congr rfl fun b hb_er ↦
              congrArg (· • b)
                (ite_eq_right_iff.mpr (fun h ↦ absurd h (fun h' ↦ hbk_not_er (h' ▸ hb_er))))
            rw [her, ← Finset.add_sum_erase Aneg (fun b ↦ (-f b) • b) hb', ← hcb'_eq, smul_sub]
            abel
          have hpos_coeff : ∀ a ∈ Apos, fk a = f a +
              (simplexBarycentricCoord (Δ j₀) bk a - simplexBarycentricCoord (Δ j₀) b' a) * cb' :=
            fun a ha ↦ by
              rw [signomialOfNonsigned_apply_of_mem_left ck ha, hck_pos_val ⟨a, ha⟩]
              simp [c_pert, c, nonsignedCoeff_apply, abs_of_pos (hs.2.1 a ha), cb', bk]
          have hlam1_bk := sum_simplexBarycentricCoord_apos (hΔ_simp j₀) (hbk_Δ j₀)
          have hlam1_b' := sum_simplexBarycentricCoord_apos (hΔ_simp j₀) (hΔ_sub j₀ hb')
          have hlam_bk_smul := sum_simplexBarycentricCoord_smul_apos (hΔ_simp j₀) (hbk_Δ j₀)
          have hlam_b'_smul := sum_simplexBarycentricCoord_smul_apos (hΔ_simp j₀) (hΔ_sub j₀ hb')
          rw [one_mem_posSingSet_iff_of_hasSignedSupport hfk_hss]
          refine ⟨?_, ?_⟩
          · rw [Finset.sum_congr rfl hpos_coeff, Finset.sum_add_distrib, ← Finset.sum_mul,
              Finset.sum_sub_distrib, hlam1_bk, hlam1_b', sub_self, zero_mul, add_zero, hsum_f,
              hsum_neg_eq]
          · have hpos_smul : ∑ a ∈ Apos, fk a • a = ∑ a ∈ Apos, (f a • a +
                ((simplexBarycentricCoord (Δ j₀) bk a -
                  simplexBarycentricCoord (Δ j₀) b' a) * cb') • a) :=
              Finset.sum_congr rfl fun a ha ↦ by rw [hpos_coeff a ha, add_smul]
            rw [hpos_smul, Finset.sum_add_distrib]
            have hdiff_smul : ∑ a ∈ Apos, ((simplexBarycentricCoord (Δ j₀) bk a -
                  simplexBarycentricCoord (Δ j₀) b' a) * cb') • a = cb' • (bk - b') := by
              simp_rw [mul_comm _ cb', mul_smul, ← Finset.smul_sum, sub_smul,
                Finset.sum_sub_distrib, hlam_bk_smul, hlam_b'_smul]
            rw [hdiff_smul, hlin_f, hlin_neg_eq]
        obtain ⟨δk, hδk_sol⟩ := exists_nonneg_mem_decompSolSet_no_facet hns_k hfull_k hD
          hAneg_D_k hno_facet_k hΔ_inj hΔ_rng hr1 hfk_supp hfk_sing
        have hδk_nn : ∀ j : Fin r, 0 ≤ δk j := nonneg_of_mem_decompSolSet hδk_sol
        have hΔk_sub : ∀ j : Fin r, (Aneg_k : Set (Fin n → ℝ)) ⊆ Δ j := fun j b hb ↦
          subset_of_mem_containingSimplices hDpoly (hΔ_cont j) (hAneg_D_k hb)
        have hδk_sum : ∑ j : Fin r, δk j = 1 :=
          sum_eq_one_of_mem_decompSolSet hns.apos_nonempty hΔ_simp hΔk_sub hfk_supp hfk_sing
            hδk_sol
        refine ⟨δk, hδk_nn, hδk_sum, fun a ↦ ?_⟩
        have ha_eq := (mem_decompSolSet_iff.mp hδk_sol).2 a
        rw [hck_eq, hck_pos_val a] at ha_eq
        rw [ha_eq]; refine Finset.sum_congr rfl fun j _ ↦ congrArg (δk j * ·) ?_
        have hsub_sum :
            ∑ b : ↥Aneg_k, simplexBarycentricCoord (Δ j) b.1 a.1 *
                ck ⟨b.1, Finset.mem_union_right _ b.2⟩ =
              ∑ b ∈ Aneg_k, if hb : b ∈ Aneg_k then
                simplexBarycentricCoord (Δ j) b a.1 * ck ⟨b, Finset.mem_union_right _ hb⟩
              else 0 := by
          rw [← sum_subtype_coe Aneg_k (fun b ↦ if hb : b ∈ Aneg_k then
            simplexBarycentricCoord (Δ j) b a.1 * ck ⟨b, Finset.mem_union_right _ hb⟩ else 0)]
          exact Finset.sum_congr rfl fun b _ ↦ by
            split_ifs with h'
            · rfl
            · exact absurd b.2 h'
        have hbk_term : (if hb : bk ∈ Aneg_k then simplexBarycentricCoord (Δ j) bk a.1 *
            ck ⟨bk, Finset.mem_union_right _ hb⟩ else 0) =
              simplexBarycentricCoord (Δ j) bk a.1 * cb' := by
          split_ifs with h'
          · rw [hck_bk_val]
          · exact absurd (Finset.mem_insert_self _ _) h'
        rw [hsub_sum, Finset.sum_insert hbk_not_er, hbk_term]
        congr 1
        rw [← Finset.sum_attach (Aneg.erase b') (fun b ↦ if hb : b ∈ Aneg_k then
          simplexBarycentricCoord (Δ j) b a.1 * ck ⟨b, Finset.mem_union_right _ hb⟩ else 0)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hmemk : b.1 ∈ Aneg_k := Finset.mem_insert_of_mem b.2
        split_ifs
        rw [hck_er_val b.1 b.2]
      choose δ_seq hδ_seq_nn hδ_seq_sum hδ_seq_eq using hδ_seq
      let S : Set (Fin r → ℝ) := {δ | (∀ j, 0 ≤ δ j) ∧ ∑ j : Fin r, δ j = 1}
      have hS_sub : S ⊆ Set.pi Set.univ (fun _ : Fin r ↦ Set.Icc (0 : ℝ) 1) := by
        intro δ ⟨hnn, hsum⟩ j _
        exact ⟨hnn j, hsum ▸ Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)⟩
      have hS_closed : IsClosed S := by
        have h1 : IsClosed {δ : Fin r → ℝ | ∀ j, 0 ≤ δ j} := by
          rw [show {δ : Fin r → ℝ | ∀ j, 0 ≤ δ j} = ⋂ j : Fin r, {δ | 0 ≤ δ j} by
            ext; simp]
          exact isClosed_iInter fun j ↦ isClosed_Ici.preimage (continuous_apply j)
        have h2 : IsClosed {δ : Fin r → ℝ | ∑ j : Fin r, δ j = 1} :=
          isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const
        exact h1.inter h2
      have hS_compact : IsCompact S :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
      obtain ⟨δ_lim, ⟨hδ_lim_nn, _⟩, φ, hφ_mono, hφ_lim⟩ :=
        hS_compact.tendsto_subseq fun k ↦ ⟨hδ_seq_nn k, hδ_seq_sum k⟩
      have hε_lim : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 (0 : ℝ)) :=
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat 1))).comp
          hφ_mono.tendsto_atTop
      refine ⟨δ_lim, mem_decompSolSet_iff.mpr ⟨hδ_lim_nn, fun a ↦ ?_⟩⟩
      have hlhs : Tendsto (fun k ↦ c_pert (ε (φ k)) a) atTop
          (𝓝 (c ⟨a.1, Finset.mem_union_left _ a.2⟩)) := by
        have hc0 : c_pert 0 a = c ⟨a.1, Finset.mem_union_left _ a.2⟩ := by simp [c_pert]
        rw [← hc0]; exact (hc_pert_cont a).continuousAt.tendsto.comp hε_lim
      let rhsFn : (ℝ × (Fin r → ℝ)) → ℝ := fun p ↦
        ∑ j : Fin r, p.2 j * (simplexBarycentricCoord (Δ j) (b' + p.1 • v₀) a.1 *
          c ⟨b', Finset.mem_union_right _ hb'⟩ +
          ∑ b ∈ (Aneg.erase b').attach, simplexBarycentricCoord (Δ j) b.1 a.1 *
            c ⟨b.1, Finset.mem_union_right _ (Finset.mem_of_mem_erase b.2)⟩)
      have hrhs_cont : Continuous rhsFn := by
        refine continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp continuous_snd |>.mul ?_
        refine Continuous.add ?_ continuous_const
        exact ((continuous_simplexBarycentricCoord hfull_pos (hΔ_simp j) a.1).comp
          (continuous_const.add ((continuous_fst.smul continuous_const)))).mul continuous_const
      have hrhs : Tendsto (fun k ↦ rhsFn (ε (φ k), δ_seq (φ k))) atTop
          (𝓝 (rhsFn (0, δ_lim))) :=
        hrhs_cont.continuousAt.tendsto.comp (hε_lim.prodMk_nhds hφ_lim)
      have hlhs_eq : (fun k ↦ c_pert (ε (φ k)) a) = fun k ↦ rhsFn (ε (φ k), δ_seq (φ k)) :=
        funext fun k ↦ hδ_seq_eq (φ k) a
      have hrhs_at_0 : rhsFn (0, δ_lim) = ∑ j : Fin r, δ_lim j *
          ∑ b : ↥Aneg, simplexBarycentricCoord (Δ j) b.1 a.1 *
            c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (δ_lim j * ·) ?_
        simp only [zero_smul, add_zero]
        have hsum_neg : ∑ b : ↥Aneg, simplexBarycentricCoord (Δ j) b.1 a.1 *
              c ⟨b.1, Finset.mem_union_right _ b.2⟩ =
            ∑ b ∈ Aneg, if hb : b ∈ Aneg then simplexBarycentricCoord (Δ j) b a.1 *
              c ⟨b, Finset.mem_union_right _ hb⟩ else 0 := by
          rw [← sum_subtype_coe Aneg (fun b ↦ if hb : b ∈ Aneg then
            simplexBarycentricCoord (Δ j) b a.1 * c ⟨b, Finset.mem_union_right _ hb⟩ else 0)]
          exact Finset.sum_congr rfl fun b _ ↦ by
            split_ifs with h'
            · rfl
            · exact absurd b.2 h'
        have hb'_term : (if hb : b' ∈ Aneg then simplexBarycentricCoord (Δ j) b' a.1 *
            c ⟨b', Finset.mem_union_right _ hb⟩ else 0) =
              simplexBarycentricCoord (Δ j) b' a.1 * c ⟨b', Finset.mem_union_right _ hb'⟩ := by
          split_ifs; rfl
        rw [hsum_neg, ← Finset.add_sum_erase Aneg _ hb', hb'_term]
        congr 1
        rw [← Finset.sum_attach (Aneg.erase b') (fun b ↦ if hb : b ∈ Aneg then
          simplexBarycentricCoord (Δ j) b a.1 * c ⟨b, Finset.mem_union_right _ hb⟩ else 0)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs with h'
        · rfl
        · exact absurd (Finset.mem_of_mem_erase b.2) h'
      rw [← hrhs_at_0]
      exact tendsto_nhds_unique hlhs (hlhs_eq ▸ hrhs)
    · exact exists_nonneg_mem_decompSolSet_no_facet hns hfull hD hAnegD hfac hΔ_inj hΔ_rng hr1 hf h1

/-- Convenience form of `exists_nonneg_mem_decompSolSet` indexed by an equivalence
$e \colon \mathrm{Fin}\,r \simeq \Lambda(\mathcal{A}_+, D)$, formalized under standard Lean
axioms. -/
theorem exists_nonneg_mem_decompSolSet_equiv {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hfull : IsFullDim (Apos ∪ Aneg))
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D)
    (e : Fin r ≃ ↥(containingSimplices Apos D))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg)
    (h1 : (1 : Fin n → ℝ) ∈ posSingSet f) :
    ∃ δ, δ ∈ decompSolSet Apos Aneg (fun k ↦ (e k).1) (nonsignedCoeff Apos Aneg f) :=
  exists_nonneg_mem_decompSolSet hns hfull hD hAnegD (Subtype.val_injective.comp e.injective)
    (by ext S; simp only [Set.mem_range, Finset.mem_coe]
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2,
          fun hS ↦ ⟨e.symm ⟨S, hS⟩, by simp⟩⟩) hf h1

end Lemma314

end Papers.arxiv_2512_07373

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Fung, Johnny Lim, "On the spectrum
   and energy of digraphs with self-loops", arXiv:2508.07004 (arXiv:2508.07004v2),
   https://arxiv.org/abs/2508.07004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07004.McClellandExtremal

import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Complete Equality Classification for the McClelland-Type Digraph Energy Bound

Converse necessity and complete equivalence characterization of all finite nonempty digraphs with
self-loops attaining equality in `energy_le_mcclelland_bound`.

## Main declarations

- `Papers.«arxiv-2508.07004».isMcClellandExtremal_of_energy_eq`
- `Papers.«arxiv-2508.07004».energy_eq_mcclellandBound_iff`

## Source correspondence

- `v4_Digraph_loop.tex` (`arXiv:2508.07004v2`):
  `\label{E(D_S)_leq_sqrt}` and proof (lines 782–914): `isMcClellandExtremal_of_energy_eq`,
  `energy_eq_mcclellandBound_iff`.

## Formalization notes

In `arXiv:2508.07004v2`, Theorem 4.1 omits $n\widetilde{K_1}$
(`Digraph.diagDigraph`) and $\frac{n}{4}\widetilde{K_1} \sqcup \frac{n}{4}\overrightarrow{C_3}$;
both are included in `IsMcClellandExtremal` and proved necessary and sufficient here.
-/

public section

namespace Papers.arxiv_2508_07004

open Finset Function Polynomial Relation
open scoped Matrix

/-! ### 1. Arc-Deletion Rigidity, Cauchy–Schwarz Equality, and Block Normality -/

section StructuralReduction

variable {V : Type*}

private lemma toSCC_eq_of_adj_of_energy_eq [Fintype V] [Nonempty V] {D : Digraph V}
    (heq : energy D = mcclellandBound D) {u v : V} (huv : D.Adj u v) : D.toSCC u = D.toSCC v := by
  classical
  let D' := cycleArcSubdigraph D
  have hle : D' ≤ D := fun _ _ h ↦ ((cycleArcSubdigraph_adj D _ _).mp h).1
  obtain ⟨-, hsl, hc2, -, hE⟩ := invariants_arc_deletion hle (le_rfl : D' ≤ D')
  have hsq := pow_le_pow_left₀ (mcclellandBound_nonneg D)
    (by linarith [heq, hE, energy_le_mcclelland_bound D'] : _ ≤ mcclellandBound D') 2
  rw [mcclellandBound_def, mcclellandBound_def, Real.sq_sqrt (mcclellandRadicand_nonneg D),
    Real.sq_sqrt (mcclellandRadicand_nonneg D'), hsl, hc2] at hsq
  have hinner := le_of_mul_le_mul_left hsq (by positivity : (0 : ℝ) < 1 / 2 * Fintype.card V)
  have hnl : nonLoopArcCount D ≤ nonLoopArcCount D' := by
    exact_mod_cast (by linarith : (nonLoopArcCount D : ℝ) ≤ nonLoopArcCount D')
  have harc : D'.arcCount = D.arcCount := le_antisymm (Digraph.arcCount_mono hle) (by
    have := nonLoopArcCount_add_loopCount_eq_arcCount D'
    linarith [nonLoopArcCount_add_loopCount_eq_arcCount D])
  have hS : univ.filter (fun p : V × V ↦ D'.Adj p.1 p.2) =
      univ.filter (fun p ↦ D.Adj p.1 p.2) :=
    eq_of_subset_of_card_le (fun _ hp ↦ mem_filter.mpr ⟨mem_univ _, hle (mem_filter.mp hp).2⟩)
      (by rw [← D.arcCount_eq_card_filter, ← D'.arcCount_eq_card_filter, harc])
  have hmem : (u, v) ∈ univ.filter fun p : V × V ↦ D'.Adj p.1 p.2 :=
    hS ▸ mem_filter.mpr ⟨mem_univ _, huv⟩
  exact ((cycleArcSubdigraph_adj D u v).mp (mem_filter.mp hmem).2).2

private lemma isStarNormal_induce_scc [Fintype V] {D : Digraph V}
    (hscc : ∀ u v, D.Adj u v → D.toSCC u = D.toSCC v) (hN : IsStarNormal (D.adjMatrix ℂ))
    (C : D.SCC) : IsStarNormal ((D.induce (C.finset : Set V)).adjMatrix ℂ) := by
  classical
  let W := (C.finset : Set V); let A := D.adjMatrix ℂ; let B := (D.induce W).adjMatrix ℂ
  have hsum (f : V → ℂ) (hf : ∀ w ∉ C.finset, f w = 0) : (∑ z : W, f z.1) = ∑ w : V, f w :=
    (sum_subtype C.finset (fun _ ↦ mem_coe.symm) f).symm.trans
      (sum_subset (subset_univ C.finset) fun w _ hw ↦ hf w hw)
  have hout (x : W) {w : V} (hw : w ∉ C.finset) : A x.1 w = 0 ∧ A w x.1 = 0 := by
    have hC : D.toSCC w ≠ D.toSCC x.1 :=
      fun h ↦ hw (Digraph.SCC.mem_finset.mpr (h.trans (Digraph.SCC.mem_finset.mp x.2)))
    simp only [A, Digraph.adjMatrix_apply, ite_eq_right_iff, one_ne_zero]
    exact ⟨fun h ↦ hC (hscc _ _ h).symm, fun h ↦ hC (hscc _ _ h)⟩
  refine ⟨?_⟩; change star B * B = B * star B; ext x y
  simp only [Matrix.mul_apply, Matrix.star_apply,
    show ∀ a b : W, B a b = A a.1 b.1 by intro a b; simp [B, A, Digraph.adjMatrix_apply]]
  rw [hsum (fun w ↦ star (A w x.1) * A w y.1) fun w hw ↦ by rw [(hout x hw).2]; simp,
    hsum (fun w ↦ A x.1 w * star (A y.1 w)) fun w hw ↦ by rw [(hout x hw).1]; simp]
  exact congrFun (congrFun (star_comm_self' A) x.1) y.1

private lemma equality_conditions_of_energy_eq [Fintype V] [Nonempty V] {D : Digraph V}
    (heq : energy D = mcclellandBound D) : ∃ r : ℝ, 0 ≤ r ∧ energy D = (Fintype.card V : ℝ) * r ∧
      (∀ z ∈ eigenvaluesC D, |z.re - (D.loopCount : ℝ) / (Fintype.card V : ℝ)| = r) ∧
      (0 < r → IsStarNormal (D.adjMatrix ℂ)) := by
  let n : ℝ := (Fintype.card V : ℝ); let σ : ℝ := (D.loopCount : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let s : Multiset ℝ := (eigenvaluesC D).map fun z : ℂ ↦ |z.re - σ / n|
  have hcard : (s.card : ℝ) = n := by simp [s, n]
  have hmap_sq : (s.map (· ^ 2)).sum =
      ((eigenvaluesC D).map fun z : ℂ ↦ (z.re - σ / n) ^ 2).sum := by simp [s, Multiset.map_map]
  have hcs1 := (multiset_sum_sq_le_and_eq s).1
  rw [hcard, hmap_sq, sum_centered_re_sq_eigenvaluesC, ← energy_def] at hcs1
  have hB_sq : mcclellandBound D ^ 2 =
      n * (((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) + 2 * σ) / 2 - σ ^ 2 / n) := by
    rw [mcclellandBound_def, Real.sq_sqrt (mcclellandRadicand_nonneg D)]; ring
  have hmid_le : n * (((eigenvaluesC D).map fun z : ℂ ↦ z.re ^ 2).sum - σ ^ 2 / n) ≤
      mcclellandBound D ^ 2 :=
    hB_sq ▸ mul_le_mul_of_nonneg_left (sub_le_sub_right (sum_re_sq_le D) _) hn.le
  have hcs_eq : s.sum ^ 2 = (s.card : ℝ) * (s.map (· ^ 2)).sum := by
    rw [hcard, hmap_sq, sum_centered_re_sq_eigenvaluesC, ← energy_def]
    linarith [show energy D ^ 2 = mcclellandBound D ^ 2 by rw [heq]]
  refine ⟨energy D / n, div_nonneg (energy_nonneg D) hn.le, by dsimp [n]; field_simp [hn.ne'],
    fun z hz ↦ ?_, fun _ ↦ (sum_re_sq_eq_iff_isStarNormal D).mp (mul_left_cancel₀ hn.ne'
      (by linarith [show energy D ^ 2 = mcclellandBound D ^ 2 by rw [heq], hB_sq]))⟩
  have hrig := (multiset_sum_sq_le_and_eq s).2
    (Multiset.card_pos.mp (by simp [s, Fintype.card_pos])) hcs_eq _ (Multiset.mem_map_of_mem _ hz)
  rwa [hcard, ← energy_def] at hrig

end StructuralReduction

/-! ### 2. Perron Multiplicity Across Strong Components and SCC Isomorphism Assembly -/

section PerronAndAssembly

variable {V : Type*}

private lemma count_spectralRadius_induce_scc_le_one [Fintype V] (D : Digraph V) (C : D.SCC) :
    (eigenvaluesC (D.induce (C.finset : Set V))).count (spectralRadius D : ℂ) ≤ 1 := by
  classical
  let W := (C.finset : Set V); let H := D.induce W; have hposW := C.card_finset_pos
  have hcardW : Fintype.card W = C.finset.card := Fintype.card_coe C.finset
  by_cases h1 : C.finset.card = 1
  · exact (Multiset.count_le_card _ _).trans (by rw [card_eigenvaluesC, hcardW, h1])
  · have h2 : 2 ≤ Fintype.card W := by omega
    have hρ_le : spectralRadius H ≤ spectralRadius D := by
      rw [spectralRadius_def, spectralRadius_def, show H.adjMatrix ℝ =
        Matrix.submatrixClass (D.adjMatrix ℝ) W by ext x y; simp [H, Matrix.submatrixClass_apply]]
      exact Matrix.perronRoot_submatrixClass_le (adjMatrix_nonneg D) W
    rcases lt_or_eq_of_le hρ_le with hlt | heq_ρ
    · refine (Multiset.count_eq_zero_of_notMem fun hmem ↦ ?_).le.trans zero_le_one
      have hle := norm_le_spectralRadius_of_mem_eigenvaluesC hmem
      rw [Complex.norm_real, Real.norm_of_nonneg (spectralRadius_nonneg D)] at hle; linarith
    · have hsc : H.IsStronglyConnected := by
        change (D.induce (C.finset : Set V)).IsStronglyConnected
        rw [C.coe_finset]; exact Digraph.isStronglyConnected_induce_scc C
      have hpos {x y : W} (h : H.Adj x y) : Matrix.HasAccess (H.adjMatrix ℝ) x y :=
        Matrix.hasAccess_of_pos (by simp [Digraph.adjMatrix_apply, h])
      have hne {x y : W} (h : x ≠ y) : Matrix.HasAccess (H.adjMatrix ℝ) x y := by
        have ht : ∀ {a b : W}, TransGen H.Adj a b → Matrix.HasAccess (H.adjMatrix ℝ) a b := by
          intro a b hab; induction hab with
          | single hxy => exact hpos hxy
          | tail _ hzy ih => exact ih.trans (adjMatrix_nonneg H) (hpos hzy)
        exact ht ((reflTransGen_iff_eq_or_transGen.mp (hsc x y)).resolve_left h.symm)
      have hirr : (H.adjMatrix ℝ).IsIrreducible :=
        (Matrix.isIrreducible_iff_forall_hasAccess (adjMatrix_nonneg H)).mpr fun i j ↦ by
          by_cases hij : i = j
          · subst hij; obtain ⟨k, hki⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
            exact (hne hki.symm).trans (adjMatrix_nonneg H) (hne hki)
          · exact hne hij
      have _ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨r, hr_pos, v, hv_pos, hAv⟩ := hirr.exists_mulVec_eq_smul
      have hmult : (H.adjMatrix ℝ).charpoly.rootMultiplicity (spectralRadius D) = 1 := by
        rw [← heq_ρ, (spectralRadius_def H).trans
          (Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr_pos.le hv_pos hAv)]
        exact hirr.rootMultiplicity_charpoly_eq_one hv_pos hAv
      have hmap :
          (H.adjMatrix ℂ).charpoly = ((H.adjMatrix ℝ).charpoly).map (algebraMap ℝ ℂ) := by
        rw [← H.map_adjMatrix (algebraMap ℝ ℂ) (map_zero _) (map_one _), Matrix.charpoly_map]
      refine le_of_eq ?_; rw [eigenvaluesC_def, count_roots, hmap]
      exact (eq_rootMultiplicity_map
        (RingHom.injective (algebraMap ℝ ℂ)) (spectralRadius D)).symm.trans hmult

private lemma iso_disjointCopies_of_scc [Fintype V] {D : Digraph V} [Fintype D.SCC]
    {W : Type*} {H : Digraph W} (hscc : ∀ u v, D.Adj u v → D.toSCC u = D.toSCC v)
    (hiso : ∀ C : D.SCC, Nonempty ((D.induce (C.finset : Set V)).Iso H)) :
    Nonempty (D.Iso (Digraph.disjointCopies (Fin (Fintype.card D.SCC)) H)) := by
  let eC := Fintype.equivFin D.SCC
  let φ : ∀ C : D.SCC, (D.induce (C.finset : Set V)).Iso H :=
    fun C ↦ Classical.choice (hiso C)
  let eW (C : D.SCC) := (φ C).toEquiv
  have heW (C : D.SCC) {a b : (C.finset : Set V)} :
      H.Adj (eW C a) (eW C b) ↔ (D.induce (C.finset : Set V)).Adj a b := (φ C).map_rel_iff
  let mem (u : V) : u ∈ (D.toSCC u).finset := Digraph.SCC.mem_finset.mpr rfl
  let sccEq : V ≃ Σ C : D.SCC, (C.finset : Set V) := ⟨fun u ↦ ⟨D.toSCC u, ⟨u, mem u⟩⟩,
    fun p ↦ p.2.1, fun _ ↦ rfl, fun ⟨C, ⟨u, hu⟩⟩ ↦ by
      have h : D.toSCC u = C := Digraph.SCC.mem_finset.mp hu; subst h; rfl⟩
  refine ⟨⟨(sccEq.trans (Equiv.sigmaCongr eC eW)).trans (Equiv.sigmaEquivProd _ _),
    fun {u v} ↦ ?_⟩⟩
  change (Digraph.disjointCopies (Fin (Fintype.card D.SCC)) H).Adj
    (eC (D.toSCC u), eW (D.toSCC u) ⟨u, mem u⟩) (eC (D.toSCC v), eW (D.toSCC v) ⟨v, mem v⟩) ↔
    D.Adj u v
  rw [Digraph.disjointCopies_adj, eC.apply_eq_iff_eq]; by_cases hC : D.toSCC u = D.toSCC v
  · have htr : ∀ C', D.toSCC u = C' → ∀ hv : v ∈ C'.finset,
        H.Adj (eW (D.toSCC u) ⟨u, mem u⟩) (eW C' ⟨v, hv⟩) ↔ D.Adj u v := by
      rintro _ rfl hv; simpa [Digraph.induce_adj] using heW (D.toSCC u)
    simp [hC, htr _ hC (mem v)]
  · exact ⟨fun ⟨h, _⟩ ↦ (hC h).elim, fun huv ↦ (hC (hscc u v huv)).elim⟩

private lemma iso_loop_and_copies_of_scc [Fintype V] {D : Digraph V} [Fintype D.SCC]
    {W : Type*} {H : Digraph W} (hscc : ∀ u v, D.Adj u v → D.toSCC u = D.toSCC v) {q : ℕ}
    (hq1 : Fintype.card {C : D.SCC // C.finset.card = 1} = q)
    (hq2 : Fintype.card {C : D.SCC // C.finset.card ≠ 1} = q)
    (h1 : ∀ C : D.SCC, C.finset.card = 1 → ∀ v ∈ C.finset, D.Adj v v)
    (h2 : ∀ C : D.SCC, C.finset.card ≠ 1 → Nonempty ((D.induce (C.finset : Set V)).Iso H)) :
    Nonempty (D.Iso ((Digraph.diagDigraph (Fin q)).sum (Digraph.disjointCopies (Fin q) H))) := by
  classical
  let P : D.SCC → Prop := fun C ↦ C.finset.card = 1; let e1 := Fintype.equivFinOfCardEq hq1
  let e2 := Fintype.equivFinOfCardEq hq2
  let mem (u : V) : u ∈ (D.toSCC u).finset := Digraph.SCC.mem_finset.mpr rfl
  let φ : ∀ c : {C : D.SCC // ¬ P C}, (D.induce (c.1.finset : Set V)).Iso H :=
    fun c ↦ Classical.choice (h2 c.1 c.2)
  let eH (c : {C : D.SCC // ¬ P C}) := (φ c).toEquiv
  have heH (c : {C : D.SCC // ¬ P C}) {a b : (c.1.finset : Set V)} :
      H.Adj (eH c a) (eH c b) ↔ (D.induce (c.1.finset : Set V)).Adj a b := (φ c).map_rel_iff
  let f : V → Fin q ⊕ (Fin q × W) := fun u ↦ if hP : P (D.toSCC u) then Sum.inl (e1 ⟨_, hP⟩)
    else Sum.inr (e2 ⟨_, hP⟩, eH ⟨_, hP⟩ ⟨u, mem u⟩)
  have hf_inj : Injective f := fun u v huv ↦ by
    dsimp only [f] at huv; by_cases hPu : P (D.toSCC u) <;> by_cases hPv : P (D.toSCC v) <;>
      simp only [hPu, hPv, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        e1.apply_eq_iff_eq, e2.apply_eq_iff_eq, Subtype.mk.injEq, reduceCtorEq] at huv
    · exact card_le_one.mp hPu.le u (mem u) v (Digraph.SCC.mem_finset.mpr huv.symm)
    · have htr : ∀ C', D.toSCC u = C' → ∀ (hP' : ¬ P C') (hv : v ∈ C'.finset),
          eH ⟨_, hPu⟩ ⟨u, mem u⟩ = eH ⟨_, hP'⟩ ⟨v, hv⟩ → u = v := by
        rintro _ rfl _ hv he; exact congrArg Subtype.val ((eH _).injective he)
      exact htr _ huv.1 hPv (mem v) huv.2
  have hf_surj : Surjective f := by
    rintro (i | ⟨j, w⟩)
    · rcases hc : e1.symm i with ⟨C, hC⟩; obtain ⟨u, hu⟩ := C.finset_nonempty
      obtain rfl := Digraph.SCC.mem_finset.mp hu
      exact ⟨u, by simp [f, show P (D.toSCC u) from hC, ← hc]⟩
    · rcases hc : e2.symm j with ⟨C, hC⟩; rcases hw : (eH ⟨C, hC⟩).symm w with ⟨u, hu⟩
      obtain rfl := Digraph.SCC.mem_finset.mp hu; have hP : ¬ P (D.toSCC u) := hC
      exact ⟨u, by
        simp [f, hP, ← hc, show eH ⟨_, hP⟩ ⟨u, hu⟩ = w by rw [← hw, (eH _).apply_symm_apply]]⟩
  refine ⟨⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun {u v} ↦ ?_⟩⟩
  simp only [Equiv.ofBijective_apply, f]; by_cases hC : D.toSCC u = D.toSCC v
  · by_cases hPu : P (D.toSCC u)
    · have hPv : P (D.toSCC v) := hC ▸ hPu
      simp only [hPu, hPv, ↓reduceDIte, Digraph.sum_adj_inl_inl, Digraph.diagDigraph_adj]
      obtain rfl : u = v :=
        card_le_one.mp hPu.le u (mem u) v (Digraph.SCC.mem_finset.mpr hC.symm)
      exact ⟨fun _ ↦ h1 _ hPu u (mem u), fun _ ↦ rfl⟩
    · have hPv : ¬ P (D.toSCC v) := hC ▸ hPu
      simp only [hPv, ↓reduceDIte, Digraph.sum_adj_inr_inr, Digraph.disjointCopies_adj,
        hC, true_and]
      have htr : ∀ C', D.toSCC u = C' → ∀ (hP' : ¬ P C') (hv : v ∈ C'.finset),
          H.Adj (eH ⟨_, hPu⟩ ⟨u, mem u⟩) (eH ⟨_, hP'⟩ ⟨v, hv⟩) ↔ D.Adj u v := by
        rintro _ rfl _ hv; simpa [Digraph.induce_adj] using heH ⟨D.toSCC u, hPu⟩
      exact htr _ hC hPv (mem v)
  · suffices ¬ ((Digraph.diagDigraph (Fin q)).sum (Digraph.disjointCopies (Fin q) H)).Adj
        (f u) (f v) from iff_of_false this (fun huv ↦ hC (hscc u v huv))
    dsimp only [f]
    by_cases hPu : P (D.toSCC u) <;> by_cases hPv : P (D.toSCC v) <;>
      simp [hPu, hPv, e1.apply_eq_iff_eq, e2.apply_eq_iff_eq, hC, Digraph.sum_adj_inl_inl,
        Digraph.sum_adj_inr_inr, Digraph.sum_adj_inl_inr, Digraph.sum_adj_inr_inl,
        Digraph.disjointCopies_adj]

end PerronAndAssembly

/-! ### 3. Component Classification Helpers (`card = 1`, `card = 2`, and Directed `d`-Cycles) -/

section ComponentClassification

private lemma eigenvaluesC_of_card_eq_one {W : Type*} [Fintype W] (H : Digraph W)
    (h1 : Fintype.card W = 1) (w₀ : W) :
    (H.Adj w₀ w₀ → eigenvaluesC H = {1}) ∧ (¬ H.Adj w₀ w₀ → eigenvaluesC H = {0}) := by
  classical
  have hall (x : W) : x = w₀ := Fintype.card_le_one_iff.mp h1.le x w₀
  have hmat : H.adjMatrix ℂ =
      Matrix.diagonal (fun _ : W ↦ if H.Adj w₀ w₀ then (1 : ℂ) else 0) :=
    by ext x y; rw [hall x, hall y]; simp [Digraph.adjMatrix_apply]
  have heig : eigenvaluesC H = {if H.Adj w₀ w₀ then (1 : ℂ) else 0} := by
    rw [eigenvaluesC_def, hmat, Matrix.charpoly_diagonal,
      show (Finset.univ : Finset W) = {w₀} by ext x; simp [hall x]]
    simpa using Polynomial.roots_multiset_prod_X_sub_C
      ({if H.Adj w₀ w₀ then (1 : ℂ) else 0} : Multiset ℂ)
  exact ⟨fun h ↦ by simp [heig, h], fun h ↦ by simp [heig, h]⟩

private lemma exists_int_of_rat_mem_eigenvaluesC {V : Type*} [Fintype V] (D : Digraph V) {q : ℚ}
    (hq : ((q : ℝ) : ℂ) ∈ eigenvaluesC D) : ∃ k : ℤ, q = k := by
  classical
  have hpR : ((D.adjMatrix ℤ).charpoly).map (algebraMap ℤ ℝ) = (D.adjMatrix ℝ).charpoly := by
    rw [← D.map_adjMatrix (algebraMap ℤ ℝ) (map_zero _) (map_one _), Matrix.charpoly_map]
  have hpC : ((D.adjMatrix ℝ).charpoly).map (algebraMap ℝ ℂ) = (D.adjMatrix ℂ).charpoly := by
    rw [← D.map_adjMatrix (algebraMap ℝ ℂ) (map_zero _) (map_one _), Matrix.charpoly_map]
  have hevR : ((D.adjMatrix ℝ).charpoly).eval (q : ℝ) = 0 := by
    have hhom := ((D.adjMatrix ℝ).charpoly).hom_eval₂ (RingHom.id ℝ) (algebraMap ℝ ℂ) (q : ℝ)
    rw [Polynomial.eval₂_id, RingHom.comp_id, ← Polynomial.eval_map] at hhom
    exact Complex.ofReal_eq_zero.mp
      (hhom.trans (hpC ▸ (mem_eigenvaluesC_iff_eval_charpoly_eq_zero D _).mp hq))
  exact exists_int_eq_of_isRoot_monic_real (Matrix.charpoly_monic (D.adjMatrix ℤ)) (hpR ▸ hevR)

private lemma iso_two_vertex_scc {V : Type*} [Fintype V] {D : Digraph V} (C : D.SCC)
    (hcard : C.finset.card = 2) :
    ((D.induce (C.finset : Set V)).loopCount = 0 →
      Nonempty ((D.induce (C.finset : Set V)).Iso Digraph.directedCycleTwo)) ∧
    ((D.induce (C.finset : Set V)).loopCount = 1 →
      Nonempty ((D.induce (C.finset : Set V)).Iso exampleK2Plus)) ∧
    ((D.induce (C.finset : Set V)).loopCount = 2 →
      Nonempty ((D.induce (C.finset : Set V)).Iso (⊤ : Digraph (Fin 2)))) := by
  classical
  let W := (C.finset : Set V); let H := D.induce W
  have hcardW : Fintype.card W = 2 := (Fintype.card_coe C.finset).trans hcard
  have hoff (x y : W) (hne : x ≠ y) : D.Adj x.1 y.1 :=
    Digraph.isCompleteOn_of_card_finset_le_two hcard.le (C.coe_finset ▸ (x.2 : x.1 ∈ W))
      (C.coe_finset ▸ (y.2 : y.1 ∈ W)) fun h ↦ hne (Subtype.ext h)
  let e0 : W ≃ Fin 2 := Fintype.equivFinOfCardEq hcardW
  refine ⟨fun hs0 ↦ ⟨⟨e0, fun {u v} ↦ ?_⟩⟩, fun hs1 ↦ ?_,
    fun hs2 ↦ ⟨⟨e0, fun {u v} ↦ ?_⟩⟩⟩
  · by_cases huv : u = v
    · subst huv
      have hnl : ¬ D.Adj u.1 u.1 :=
        fun h ↦ (loopCount_eq_zero_iff_isLoopless H).mp hs0 u (Digraph.induce_adj.mpr h)
      simp [Digraph.induce_adj, hnl, Digraph.directedCycleTwo_adj]
    · simp [Digraph.induce_adj, hoff u v huv, Digraph.directedCycleTwo_adj,
        e0.injective.ne huv]
  · obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp ((loopCount_eq_card_selfLoopSet H).symm.trans hs1)
    obtain ⟨y₁, hy₁₀⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card W) y₀
    have hcov (x : W) : x = y₀ ∨ x = y₁ := by
      by_contra! hne; have hc3 : ({x, y₀, y₁} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2]), Finset.card_pair hy₁₀.symm]
      have := Finset.card_le_univ ({x, y₀, y₁} : Finset W); omega
    let e1 : W ≃ Fin 2 := ⟨fun x ↦ if x = y₀ then 0 else 1, fun i ↦ if i = 0 then y₀ else y₁,
      fun x ↦ by rcases hcov x with rfl | rfl <;> simp [hy₁₀],
      fun i ↦ by fin_cases i <;> simp [hy₁₀]⟩
    refine ⟨⟨e1, fun {u v} ↦ ?_⟩⟩; by_cases huv : u = v
    · subst huv; have hl : D.Adj u.1 u.1 ↔ u = y₀ := by
        rw [← (Digraph.induce_adj : H.Adj u u ↔ D.Adj u.1 u.1), ← mem_selfLoopSet_iff, hy₀_eq,
          Finset.mem_singleton]
      by_cases hu : u = y₀ <;> [subst hu; skip] <;>
        simp [Digraph.induce_adj, exampleK2Plus_def, toDigraphWithLoops_adj, e1, *]
    · simp [Digraph.induce_adj, exampleK2Plus_def, toDigraphWithLoops_adj, SimpleGraph.top_adj,
        hoff u v huv, e1.injective.ne huv]
  · have hrefl := Digraph.loopCount_eq_card_iff.mp (hs2.trans hcardW.symm)
    by_cases huv : u = v
    · subst huv; simp [Digraph.induce_adj.mp (hrefl u)]
    · simp [Digraph.induce_adj, hoff u v huv]

private lemma exp_mem_eigenvaluesC_directedCycle {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    Complex.exp ((2 * Real.pi * (m : ℝ) / (d : ℝ) : ℝ) * Complex.I) ∈
      eigenvaluesC (Digraph.directedCycle d) := by
  classical
  let θ : ℝ := 2 * Real.pi * (m : ℝ) / (d : ℝ); let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let w : Fin d → ℂ := fun i ↦ Complex.exp ((i.1 : ℂ) * (θ : ℂ) * Complex.I)
  have hd_pos : 0 < d := by omega
  have hd_exp : Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) = 1 := by
    have hdR : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [show (d : ℂ) * (θ : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) by
        dsimp [θ]; push_cast; field_simp [hdR],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hmul : (Digraph.directedCycle d).adjMatrix ℂ *ᵥ w = ζ • w := by
    ext i; let j : Fin d := ⟨(i.1 + 1) % d, Nat.mod_lt _ hd_pos⟩
    have hadj (u : Fin d) :
        (Digraph.directedCycle d).adjMatrix ℂ i u = if u = j then 1 else 0 := by
      rw [Digraph.adjMatrix_apply]; by_cases h : u = j <;> [subst h; skip]
      · simp [Digraph.directedCycle_adj, j]
      · simp [Digraph.directedCycle_adj, h,
          show (i.1 + 1) % d ≠ u.1 from fun he ↦ h (Fin.ext he.symm)]
    simp only [Matrix.mulVec, dotProduct, hadj, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    by_cases hlt : i.1 + 1 < d
    · dsimp [w, ζ]; rw [show (j.1 : ℕ) = i.1 + 1 from Nat.mod_eq_of_lt hlt, Nat.cast_add,
        Nat.cast_one, ← Complex.exp_add]; congr 1; ring
    · have heq_d : i.1 + 1 = d := by omega
      have harg : (θ : ℂ) * Complex.I + (i.1 : ℂ) * (θ : ℂ) * Complex.I =
          (d : ℂ) * (θ : ℂ) * Complex.I := by
        linear_combination (by exact_mod_cast heq_d : (i.1 : ℂ) + 1 = d) * ((θ : ℂ) * Complex.I)
      dsimp [w, ζ]; rw [show (j.1 : ℕ) = 0 by dsimp [j]; rw [heq_d, Nat.mod_self], Nat.cast_zero,
        zero_mul, zero_mul, Complex.exp_zero, ← Complex.exp_add, harg, hd_exp]
  exact (mem_eigenvaluesC_iff_mem_spectrum _ _).mpr
    (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨w, fun h ↦ by have h0 := congrFun h ⟨0, hd_pos⟩; simp [w] at h0, hmul⟩)

private lemma iso_directedCycle_of_isStarNormal_scc {V : Type*} [Fintype V] {D : Digraph V}
    (hscc : ∀ u v, D.Adj u v → D.toSCC u = D.toSCC v) (hN : IsStarNormal (D.adjMatrix ℂ))
    (C : D.SCC) (hge2 : 2 ≤ C.finset.card)
    (hle_one : ∀ z ∈ eigenvaluesC (D.induce (C.finset : Set V)), ‖z‖ ≤ 1) :
    Nonempty ((Digraph.directedCycle C.finset.card).Iso (D.induce (C.finset : Set V))) := by
  classical
  let W := (C.finset : Set V); let H := D.induce W; let d := Fintype.card W
  have hd_card : d = C.finset.card := Fintype.card_coe C.finset
  have harc_le : H.arcCount ≤ d := by
    have hnorm :=
      (sum_norm_sq_eigenvaluesC_eq_iff_isStarNormal H).mpr (isStarNormal_induce_scc hscc hN C)
    have hsum_le : ((eigenvaluesC H).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum ≤ d :=
      (Multiset.sum_le_card_nsmul _ 1 fun _ hx ↦ by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
        nlinarith [hle_one z hz, norm_nonneg z]).trans_eq (by simp [d])
    exact_mod_cast (show (H.arcCount : ℝ) ≤ d by
      rw [← nonLoopArcCount_add_loopCount_eq_arcCount H]; push_cast; linarith)
  have hsc : H.IsStronglyConnected := by
    change (D.induce (C.finset : Set V)).IsStronglyConnected
    rw [C.coe_finset]; exact Digraph.isStronglyConnected_induce_scc C
  have hdeg_eq {deg : W → ℕ} (h1 : ∀ u, 1 ≤ deg u) (hs : ∑ u, deg u ≤ d) (u : W) : deg u = 1 :=
    ((sum_eq_sum_iff_of_le fun x _ ↦ h1 x).mp
      (le_antisymm (sum_le_sum fun x _ ↦ h1 x) (by simpa [d] using hs)) u (mem_univ u)).symm
  have hout : ∀ u, H.outDegree u = 1 := hdeg_eq (fun u ↦ by
    obtain ⟨v, hvu⟩ := Fintype.exists_ne_of_one_lt_card (by omega) u
    rcases (hsc u v).cases_head with rfl | ⟨w, huw, -⟩ <;>
      [exact (hvu rfl).elim; exact Digraph.outDegree_pos_iff.mpr ⟨w, huw⟩])
    (H.sum_outDegree_eq_arcCount.symm ▸ harc_le)
  have hin : ∀ u, H.inDegree u = 1 := hdeg_eq (fun u ↦ by
    obtain ⟨v, hvu⟩ := Fintype.exists_ne_of_one_lt_card (by omega) u
    cases hsc v u with
    | refl => exact (hvu rfl).elim | tail _ hwu => exact Digraph.inDegree_pos_iff.mpr ⟨_, hwu⟩)
    (H.sum_inDegree_eq_arcCount.symm ▸ harc_le)
  choose f hf using fun u : W ↦ Digraph.outDegree_pos_iff.mp (by rw [hout u]; exact zero_lt_one)
  have hadj_iff (u v : W) : H.Adj u v ↔ v = f u := by
    refine ⟨fun huv ↦ ?_, fun h ↦ h ▸ hf u⟩; by_contra hne
    have hle := card_le_card (show ({v, f u} : Finset W) ⊆ univ.filter (H.Adj u ·) from
      fun w hw ↦ by rcases mem_insert.mp hw with rfl | hw' <;>
        [simp [huv]; simp [mem_singleton.mp hw', hf u]])
    rw [card_pair hne, ← H.outDegree_eq_card_filter u, hout u] at hle; omega
  have hf_inj : Injective f := Finite.injective_iff_surjective.mpr fun y ↦ by
    obtain ⟨x, hxy⟩ := Digraph.inDegree_pos_iff.mp (by rw [hin y]; exact zero_lt_one)
    exact ⟨x, ((hadj_iff x y).mp hxy).symm⟩
  obtain ⟨x₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hreach (y : W) : ∃ k : ℕ, f^[k] x₀ = y := by
    induction hsc x₀ y with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih => obtain ⟨k, rfl⟩ := ih
                       exact ⟨k + 1, by rw [iterate_succ_apply', ((hadj_iff _ _).mp hbc).symm]⟩
  have hno_short {m : ℕ} (hm1 : 1 ≤ m) (hmd : m < d) : f^[m] x₀ ≠ x₀ := fun hper ↦ by
    have hmod (k : ℕ) : f^[k] x₀ = f^[k % m] x₀ := by
      conv_lhs => rw [(Nat.div_add_mod k m).symm, add_comm, iterate_add_apply, iterate_mul]
      have hfix : (f^[m])^[k / m] x₀ = x₀ := by
        induction (k / m) with | zero => rfl | succ _ ih => rw [iterate_succ_apply', ih, hper]
      rw [hfix]
    have hle := (Finset.card_le_card (show (Finset.univ : Finset W) ⊆ Finset.univ.image
        (fun r : Fin m ↦ f^[r.1] x₀) from fun y _ ↦ by
      obtain ⟨k, rfl⟩ := hreach y; exact Finset.mem_image.mpr
        ⟨⟨k % m, Nat.mod_lt k (by omega)⟩, Finset.mem_univ _, (hmod k).symm⟩)).trans
      Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
  let g : Fin d → W := fun i ↦ f^[i.1] x₀
  have hlt_ne {i j : Fin d} (hlt : i.1 < j.1) : g i ≠ g j := fun hij ↦ by
    have hj : j.1 < d := j.isLt
    exact hno_short (Nat.sub_pos_of_lt hlt) ((Nat.sub_le _ _).trans_lt hj) (hf_inj.iterate i.1 (by
      rw [← iterate_add_apply, show i.1 + (j.1 - i.1) = j.1 by omega]; exact hij.symm))
  have hg_inj : Injective g := fun i j hij ↦ by
    rcases lt_trichotomy i.1 j.1 with h | h | h <;>
      [exact (hlt_ne h hij).elim; exact Fin.ext h; exact (hlt_ne h hij.symm).elim]
  let e : Fin d ≃ W := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, Fintype.card_fin d⟩)
  have hfd : f^[d] x₀ = x₀ := by
    obtain ⟨k, hk⟩ := e.surjective (f^[d] x₀); change f^[k.1] x₀ = f^[d] x₀ at hk
    by_cases hk0 : k.1 = 0
    · simpa [hk0] using hk.symm
    · exact (hno_short (by omega : 1 ≤ d - k.1) (by have := k.isLt; omega) (hf_inj.iterate k.1
        (by rw [← iterate_add_apply, show k.1 + (d - k.1) = d by omega, hk]))).elim
  have hstep (i : Fin d) : f (g i) = g ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
    change f (f^[i.1] x₀) = f^[((i.1 + 1) % d)] x₀
    rw [← iterate_succ_apply' f i.1 x₀]; by_cases hlt : i.1 + 1 < d
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq_d : i.1 + 1 = d := by omega
      change f^[i.1 + 1] x₀ = f^[((i.1 + 1) % d)] x₀; rw [heq_d, Nat.mod_self, hfd]; rfl
  rw [← hd_card]; refine ⟨⟨e, fun {i j} ↦ ?_⟩⟩
  rw [Digraph.directedCycle_adj]; change H.Adj (g i) (g j) ↔ (i.1 + 1) % d = j.1
  rw [hadj_iff, hstep i]
  exact ⟨fun h ↦ (congrArg Fin.val (hg_inj h)).symm, fun hij ↦ congrArg g (Fin.ext hij.symm)⟩

end ComponentClassification

/-! ### 4. Main Necessity Proof and Complete Equality Characterization -/

section MainTheorem

variable {V : Type*}

private lemma mem_eigenvaluesC_of_scc [Fintype V] {D : Digraph V} {C : D.SCC}
    {z : ℂ} (hz : z ∈ eigenvaluesC (D.induce (C.finset : Set V))) : z ∈ eigenvaluesC D :=
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  (eigenvaluesC_eq_sum_scc D).symm ▸ Multiset.mem_sum.mpr ⟨C, Finset.mem_univ C, hz⟩

private lemma loopless_eq_bot_of_half_loops [Fintype V] [Nonempty V] {D : Digraph V}
    (hB : mcclellandBound D = (Fintype.card V : ℝ) * (1 / 2))
    (h2σ : 2 * D.loopCount = Fintype.card V) : D.loopless = ⊥ := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h2σR : 2 * (D.loopCount : ℝ) = Fintype.card V := by exact_mod_cast h2σ
  have hsq : mcclellandBound D ^ 2 = ((Fintype.card V : ℝ) / 2) ^ 2 := by rw [hB]; ring
  rw [mcclellandBound_def, Real.sq_sqrt (mcclellandRadicand_nonneg D)] at hsq
  have h1 : 2 * (D.loopCount : ℝ) - 2 * (D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ) =
      (Fintype.card V : ℝ) / 2 := by field_simp [hn.ne']; nlinarith
  exact Digraph.arcCount_eq_zero_iff.mp (nonLoopArcCount_def D ▸ (by exact_mod_cast
    (show (nonLoopArcCount D : ℝ) = 0 by
      nlinarith [Nat.cast_nonneg (α := ℝ) (nonLoopArcCount D),
        Nat.cast_nonneg (α := ℝ) (twoCycleCount D)])))

private lemma cycle_scc_three_of_nonreal [Fintype V] [Nonempty V] {D : Digraph V}
    (hscc : ∀ u v, D.Adj u v → D.toSCC u = D.toSCC v) (hN : IsStarNormal (D.adjMatrix ℂ))
    (hρ_one : spectralRadius D = 1) (hσ_pos : 1 ≤ D.loopCount)
    (hre_dich' : ∀ z ∈ eigenvaluesC D,
      z.re = 1 ∨ z.re = 2 * ((D.loopCount : ℝ) / (Fintype.card V : ℝ)) - 1)
    (C : D.SCC) (hge2 : 2 ≤ C.finset.card) :
    C.finset.card = 3 ∧ (D.induce (C.finset : Set V)).loopCount = 0 ∧
      Nonempty ((D.induce (C.finset : Set V)).Iso Digraph.cycleFinThree) ∧
      4 * D.loopCount = Fintype.card V := by
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  let n : ℝ := (Fintype.card V : ℝ); let σ : ℝ := (D.loopCount : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let H := D.induce (C.finset : Set V); let d := C.finset.card
  have hiso_cyc : Nonempty ((Digraph.directedCycle d).Iso H) :=
    iso_directedCycle_of_isStarNormal_scc hscc hN C hge2 fun z hz ↦
      hρ_one ▸ norm_le_spectralRadius_of_mem_eigenvaluesC (mem_eigenvaluesC_of_scc hz)
  have hexp_mem (m : ℕ) :
      Complex.exp ((2 * Real.pi * (m : ℝ) / (d : ℝ) : ℝ) * Complex.I) ∈ eigenvaluesC D :=
    mem_eigenvaluesC_of_scc
      (iso_eigenvaluesC_eq hiso_cyc ▸ exp_mem_eigenvaluesC_directedCycle hge2 m)
  have hd_ne2 : d ≠ 2 := fun hd2 ↦ by
    have hm1 : (-1 : ℂ) ∈ eigenvaluesC D := by
      have h := hexp_mem 1
      rw [show (2 * Real.pi * ((1 : ℕ) : ℝ) / (d : ℝ) : ℝ) = Real.pi by
        rw [hd2]; push_cast; ring] at h; simpa [Complex.exp_pi_mul_I] using h
    rcases hre_dich' (-1) hm1 with h | h
    · norm_num at h
    · have h0 : σ / n = 0 := by simp only [Complex.neg_re, Complex.one_re] at h; linarith
      linarith [(div_eq_zero_iff.mp h0).resolve_right hn_pos.ne',
        show (1 : ℝ) ≤ σ from Nat.one_le_cast.mpr hσ_pos]
  have hd_lt4 : d < 4 := by
    by_contra hge4; push Not at hge4
    have hd_posR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hge4
    let θ₁ : ℝ := 2 * Real.pi * ((1 : ℕ) : ℝ) / (d : ℝ)
    let θ₂ : ℝ := 2 * Real.pi * ((2 : ℕ) : ℝ) / (d : ℝ)
    have hθ₁_pos : 0 < θ₁ := div_pos (by positivity) hd_posR
    have hθ₁_lt : θ₁ < θ₂ :=
      (div_lt_div_iff_of_pos_right hd_posR).mpr (by push_cast; linarith [Real.pi_pos])
    have hθ₂_le : θ₂ ≤ Real.pi :=
      (div_le_iff₀ hd_posR).mpr (by push_cast; nlinarith [Real.pi_pos])
    have hc1 : Real.cos θ₁ < 1 := Real.cos_zero ▸
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ₁_pos.le, by linarith⟩ hθ₁_pos
    have hc2 : Real.cos θ₂ < Real.cos θ₁ :=
      Real.strictAntiOn_cos ⟨hθ₁_pos.le, by linarith⟩ ⟨by linarith, hθ₂_le⟩ hθ₁_lt
    have hre1 : Real.cos θ₁ = 2 * (σ / n) - 1 := (hre_dich' _ (hexp_mem 1)).elim
      (fun h ↦ by rw [Complex.exp_ofReal_mul_I_re] at h; dsimp only [θ₁] at hc1; linarith)
      fun h ↦ by rwa [Complex.exp_ofReal_mul_I_re] at h
    have hre2 : Real.cos θ₂ = 2 * (σ / n) - 1 := (hre_dich' _ (hexp_mem 2)).elim
      (fun h ↦ by rw [Complex.exp_ofReal_mul_I_re] at h; dsimp only [θ₂] at hc2; linarith)
      fun h ↦ by rwa [Complex.exp_ofReal_mul_I_re] at h
    linarith
  have hd3 : d = 3 := by omega
  have hiso3 : Nonempty (H.Iso Digraph.cycleFinThree) := by
    have h3 : Digraph.directedCycle 3 = Digraph.cycleFinThree := by
      ext i j; rw [Digraph.directedCycle_adj, Digraph.cycleFinThree_adj]
      fin_cases i <;> fin_cases j <;> decide
    obtain ⟨φ⟩ := hiso_cyc; rw [hd3, h3] at φ; exact ⟨φ.symm⟩
  have hloop3 : H.loopCount = 0 := by
    rw [iso_loopCount_eq hiso3, loopCount_eq_zero_iff_isLoopless]
    intro v hv; rw [Digraph.cycleFinThree_adj] at hv; fin_cases v <;> simp at hv
  refine ⟨hd3, hloop3, hiso3, ?_⟩
  have hcos3 : Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (d : ℝ)) = -1 / 2 := by
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / (d : ℝ) = Real.pi - Real.pi / 3 by
      rw [hd3]; push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  rcases hre_dich' _ (hexp_mem 1) with h | h <;> rw [Complex.exp_ofReal_mul_I_re, hcos3] at h
  · linarith
  · have h1 : σ / n = 1 / 4 := by dsimp [σ, n] at h ⊢; linarith
    have h2 : 4 * σ = n := by rw [div_eq_iff hn_pos.ne'] at h1; linarith
    dsimp [σ, n] at h2; exact_mod_cast h2

private lemma extremal_of_nonreal_eigenvalue [Fintype V] [Nonempty V] {D : Digraph V}
    [Fintype D.SCC] (heq : energy D = mcclellandBound D)
    (hscc : ∀ u v, D.Adj u v → D.toSCC u = D.toSCC v) (hN : IsStarNormal (D.adjMatrix ℂ))
    {r : ℝ} (hE_eq : energy D = (Fintype.card V : ℝ) * r) {l : ℕ} (h2l : 2 * l = Fintype.card V)
    (hre_dich : ∀ z ∈ eigenvaluesC D, z.re = (D.loopCount : ℝ) / (Fintype.card V : ℝ) + r ∨
      z.re = (D.loopCount : ℝ) / (Fintype.card V : ℝ) - r)
    (hρ_eq : spectralRadius D = (D.loopCount : ℝ) / (Fintype.card V : ℝ) + r)
    (hρ_pos : 0 < spectralRadius D) (hsum_count_scc :
      ∑ C : D.SCC, (eigenvaluesC (D.induce (C.finset : Set V))).count (spectralRadius D : ℂ) = l)
    {z₀ : ℂ} (hz₀_D : z₀ ∈ eigenvaluesC D) (hz₀_im : z₀.im ≠ 0) : IsMcClellandExtremal D := by
  classical
  rw [isMcClellandExtremal_def]
  let n : ℝ := (Fintype.card V : ℝ); let σ : ℝ := (D.loopCount : ℝ); let ρ := spectralRadius D
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : 0 < nonLoopArcCount D := by
    have him := (sum_im_sq_eq_iff_isStarNormal D).mpr hN
    have hle : z₀.im ^ 2 ≤ ((eigenvaluesC D).map fun z : ℂ ↦ z.im ^ 2).sum :=
      Multiset.single_le_sum (fun _ hy ↦ by
        obtain ⟨_, -, rfl⟩ := Multiset.mem_map.mp hy; exact sq_nonneg _)
        (z₀.im ^ 2) (Multiset.mem_map_of_mem _ hz₀_D)
    exact_mod_cast (show (0 : ℝ) < nonLoopArcCount D by
      linarith [sq_pos_of_ne_zero hz₀_im, Nat.cast_nonneg (α := ℝ) (twoCycleCount D)])
  obtain ⟨C₀, -, hz₀_C₀⟩ := Multiset.mem_sum.mp ((eigenvaluesC_eq_sum_scc D) ▸ hz₀_D)
  have hC₀_ge3 : 3 ≤ C₀.finset.card := by
    let H₀ := D.induce (C₀.finset : Set V)
    have _ : Nonempty (C₀.finset : Set V) := C₀.finset_nonempty.to_subtype
    let w₂ : ℂ := starRingEnd ℂ z₀; let w₃ : ℂ := (spectralRadius H₀ : ℂ)
    have hw₂ : w₂ ∈ eigenvaluesC H₀ :=
      (eigenvaluesC_map_conj H₀) ▸ Multiset.mem_map_of_mem _ hz₀_C₀
    have hw₃ : w₃ ∈ eigenvaluesC H₀ := spectralRadius_mem_eigenvaluesC H₀
    have h12 : z₀ ≠ w₂ := fun h ↦ hz₀_im (by
      have := congrArg Complex.im h; simp [w₂] at this; linarith)
    have h13 : z₀ ≠ w₃ := fun h ↦ hz₀_im (by simpa [w₃] using congrArg Complex.im h)
    have h23 : w₂ ≠ w₃ := fun h ↦ hz₀_im (by simpa [w₂, w₃] using congrArg Complex.im h)
    have hsub : ({z₀, w₂, w₃} : Finset ℂ) ⊆ (eigenvaluesC H₀).toFinset := fun x hx ↦ by
      simp only [mem_insert, mem_singleton, Multiset.mem_toFinset] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> [exact hz₀_C₀; exact hw₂; exact hw₃]
    have hc3 : ({z₀, w₂, w₃} : Finset ℂ).card = 3 := by
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    have hle := (hc3 ▸ card_le_card hsub).trans (Multiset.toFinset_card_le _)
    rw [card_eigenvaluesC] at hle; exact hle.trans_eq (Fintype.card_coe _)
  have hcnt_le (C : D.SCC) := count_spectralRadius_induce_scc_le_one D C
  have hex_C₁ : ∃ C₁ : D.SCC, C₁.finset.card = 1 ∧
      (eigenvaluesC (D.induce (C₁.finset : Set V))).count (ρ : ℂ) = 1 := by
    by_contra hno; push Not at hno
    have hle_all (C : D.SCC) :
        2 * (eigenvaluesC (D.induce (C.finset : Set V))).count (ρ : ℂ) ≤ C.finset.card := by
      have hpos := C.card_finset_pos; have hc := hcnt_le C
      change (eigenvaluesC (D.induce (C.finset : Set V))).count (ρ : ℂ) ≤ 1 at hc
      by_cases h1 : C.finset.card = 1 <;> [have := hno C h1; skip] <;> omega
    have heq_sum : ∑ C : D.SCC, 2 * (eigenvaluesC (D.induce (C.finset : Set V))).count (ρ : ℂ) =
        ∑ C : D.SCC, C.finset.card := by
      rw [← mul_sum]; dsimp only [ρ]; rw [hsum_count_scc, h2l, Digraph.SCC.sum_card_finset]
    have hC₀ := (sum_eq_sum_iff_of_le fun C _ ↦ hle_all C).mp heq_sum C₀ (mem_univ C₀)
    have hc₀ := hcnt_le C₀; change (eigenvaluesC _).count (ρ : ℂ) ≤ 1 at hc₀; omega
  obtain ⟨C₁, hC₁_card, hC₁_cnt⟩ := hex_C₁; obtain ⟨v₁, hv₁_eq⟩ := card_eq_one.mp hC₁_card
  obtain ⟨heig1_pos, heig1_neg⟩ := eigenvaluesC_of_card_eq_one (D.induce (C₁.finset : Set V))
    ((Fintype.card_coe _).trans hC₁_card) ⟨v₁, by simp [hv₁_eq]⟩
  have hρ_in_C₁ : (ρ : ℂ) ∈ eigenvaluesC (D.induce (C₁.finset : Set V)) :=
    Multiset.count_pos.mp (by rw [hC₁_cnt]; decide)
  have hv₁_loop : D.Adj v₁ v₁ := by
    by_contra hn
    rw [heig1_neg (by simpa [Digraph.induce_adj] using hn), Multiset.mem_singleton] at hρ_in_C₁
    exact hρ_pos.ne' (Complex.ofReal_eq_zero.mp hρ_in_C₁)
  have hρ_one : ρ = 1 := by
    rw [heig1_pos (Digraph.induce_adj.mpr hv₁_loop), Multiset.mem_singleton] at hρ_in_C₁
    exact Complex.ofReal_eq_one.mp hρ_in_C₁
  have hσ_pos : 1 ≤ D.loopCount := by
    rw [loopCount_eq_card_selfLoopSet]; exact card_pos.mpr ⟨v₁, mem_selfLoopSet_iff.mpr hv₁_loop⟩
  have hre_dich' (z : ℂ) (hz : z ∈ eigenvaluesC D) : z.re = 1 ∨ z.re = 2 * (σ / n) - 1 := by
    rcases hre_dich z hz with h | h <;>
      [exact Or.inl (by dsimp [σ, n] at *; linarith [hρ_eq, hρ_one]);
       exact Or.inr (by dsimp [σ, n] at *; linarith [hρ_eq, hρ_one])]
  have hloop_of_card1 (C : D.SCC) (hC : C.finset.card = 1) (v : V) (hv : v ∈ C.finset) :
      D.Adj v v := by
    by_contra hn
    have heig0 := (eigenvaluesC_of_card_eq_one (D.induce (C.finset : Set V))
      ((Fintype.card_coe _).trans hC) ⟨v, hv⟩).2 (by simpa [Digraph.induce_adj] using hn)
    have h0_eq : (0 : ℝ) = 2 * (σ / n) - 1 := (hre_dich' 0 (mem_eigenvaluesC_of_scc (by
      rw [heig0]; simp))).elim (fun h ↦ by norm_num at h) fun h ↦ by simpa using h
    have h2σR : 2 * σ = n := by
      have : σ / n = 1 / 2 := by linarith
      rw [div_eq_iff hn_pos.ne'] at this; linarith
    have hr_half : r = 1 / 2 := by dsimp [σ, n, ρ] at *; linarith [hρ_eq, hρ_one]
    have hbot := loopless_eq_bot_of_half_loops (heq.symm.trans (hr_half ▸ hE_eq))
      (by dsimp [σ, n] at h2σR; exact_mod_cast h2σR)
    rw [nonLoopArcCount_def, hbot] at hm_pos; simp at hm_pos
  have hscc_ge2 (C : D.SCC) (hge2 : 2 ≤ C.finset.card) :=
    cycle_scc_three_of_nonreal hscc hN hρ_one hσ_pos hre_dich' C hge2
  have hne1_ge2 (C : D.SCC) (hne : C.finset.card ≠ 1) : 2 ≤ C.finset.card := by
    have := C.card_finset_pos; omega
  have h4σ : 4 * D.loopCount = Fintype.card V := (hscc_ge2 C₀ (by omega)).2.2.2
  let S₁ := univ.filter fun C : D.SCC ↦ C.finset.card = 1
  let S₃ := univ.filter fun C : D.SCC ↦ ¬ C.finset.card = 1
  have hσ_eq_S₁ : D.loopCount = S₁.card := by
    have hsl1 (C : D.SCC) (hC : C.finset.card = 1) :
        (D.induce (C.finset : Set V)).loopCount = 1 :=
      (Digraph.loopCount_eq_card_iff.mpr fun x ↦ Digraph.induce_adj.mpr
        (hloop_of_card1 C hC x.1 x.2)).trans ((Fintype.card_coe _).trans hC)
    rw [loopCount_eq_sum_scc D, ← sum_filter_add_sum_filter_not univ
      (fun C : D.SCC ↦ C.finset.card = 1) (fun C ↦ (D.induce (C.finset : Set V)).loopCount)]
    change (∑ C ∈ S₁, _) + (∑ C ∈ S₃, _) = S₁.card
    rw [sum_congr rfl fun C hC ↦ hsl1 C (mem_filter.mp hC).2, sum_eq_zero
      fun C hC ↦ (hscc_ge2 C (hne1_ge2 C (mem_filter.mp hC).2)).2.1]; simp [S₁]
  have hn_eq_S₁_S₃ : Fintype.card V = S₁.card + 3 * S₃.card := by
    rw [← Digraph.SCC.sum_card_finset (D := D), ← sum_filter_add_sum_filter_not univ
      (fun C : D.SCC ↦ C.finset.card = 1) (fun C ↦ C.finset.card)]
    change (∑ C ∈ S₁, _) + (∑ C ∈ S₃, _) = _
    rw [sum_congr rfl fun C hC ↦ (mem_filter.mp hC).2,
      sum_congr rfl fun C hC ↦ (hscc_ge2 C (hne1_ge2 C (mem_filter.mp hC).2)).1]
    simp [S₁, S₃, mul_comm]
  exact Or.inr (Or.inr ⟨S₁.card, iso_loop_and_copies_of_scc hscc (Fintype.card_subtype _)
    ((Fintype.card_subtype _).trans (by omega : S₃.card = S₁.card)) hloop_of_card1
    fun C hne ↦ (hscc_ge2 C (hne1_ge2 C hne)).2.2.1⟩)

private lemma extremal_of_real_eigenvalues [Fintype V] [Nonempty V] {D : Digraph V}
    [Fintype D.SCC] (heq : energy D = mcclellandBound D)
    (hscc : ∀ u v, D.Adj u v → D.toSCC u = D.toSCC v)
    {r : ℝ} (hr_pos : 0 < r) (hE_eq : energy D = (Fintype.card V : ℝ) * r) {l : ℕ}
    (h2l : 2 * l = Fintype.card V) {z_neg : ℂ} (hz_neg_D : z_neg ∈ eigenvaluesC D)
    (hz_neg_re : z_neg.re = (D.loopCount : ℝ) / (Fintype.card V : ℝ) - r)
    (hre_dich : ∀ z ∈ eigenvaluesC D, z.re = (D.loopCount : ℝ) / (Fintype.card V : ℝ) + r ∨
      z.re = (D.loopCount : ℝ) / (Fintype.card V : ℝ) - r)
    (hρ_eq : spectralRadius D = (D.loopCount : ℝ) / (Fintype.card V : ℝ) + r)
    (hsPos_eq_ρ : ∀ z ∈ eigenvaluesC D,
      z.re = (D.loopCount : ℝ) / (Fintype.card V : ℝ) + r ↔ z = (spectralRadius D : ℂ))
    (hsum_count_scc :
      ∑ C : D.SCC, (eigenvaluesC (D.induce (C.finset : Set V))).count (spectralRadius D : ℂ) = l)
    (hreal : ∀ z ∈ eigenvaluesC D, z.im = 0) : IsMcClellandExtremal D := by
  rw [isMcClellandExtremal_def, isPaperMcClellandFamily_def]
  let n : ℝ := (Fintype.card V : ℝ); let σ : ℝ := (D.loopCount : ℝ); let ρ := spectralRadius D
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hσ_le : σ ≤ n := Nat.cast_le.mpr D.loopCount_le_card
  by_cases hex1 : ∃ C : D.SCC, C.finset.card = 1
  · obtain ⟨C₁, hC₁⟩ := hex1; obtain ⟨v₁, hv₁_eq⟩ := card_eq_one.mp hC₁
    obtain ⟨heig_pos, heig_neg⟩ := eigenvaluesC_of_card_eq_one (D.induce (C₁.finset : Set V))
      ((Fintype.card_coe C₁.finset).trans hC₁) ⟨v₁, by simp [hv₁_eq]⟩
    let q : ℚ := 2 * (D.loopCount : ℚ) / (Fintype.card V : ℚ)
    have hqR : (q : ℝ) = 2 * (σ / n) := by dsimp [q, σ, n]; push_cast; ring
    have hq_facts : (∃ m : ℤ, q = m) ∧ 0 < (q : ℝ) ∧ (q : ℝ) < 2 ∧
        (σ / n + r = 1 ∨ σ / n - r = 0) := by
      by_cases hloop : D.Adj v₁ v₁
      · have hρ1 : σ / n + r = 1 := (hre_dich 1 (mem_eigenvaluesC_of_scc (by
          rw [heig_pos (Digraph.induce_adj.mpr hloop)]; simp))).elim (·.symm) fun h ↦ by
            simp only [Complex.one_re] at h; linarith [(div_le_one hn_pos).mpr hσ_le]
        have hz_eq : z_neg = (((q - 1 : ℚ) : ℝ) : ℂ) := Complex.ext
          (by simp [Rat.cast_sub, hqR]; linarith [hz_neg_re]) (by simp [hreal z_neg hz_neg_D])
        obtain ⟨k, hk⟩ := exists_int_of_rat_mem_eigenvaluesC D (hz_eq ▸ hz_neg_D)
        have hσ_pos : 0 < D.loopCount :=
          loopCount_eq_card_selfLoopSet D ▸ card_pos.mpr ⟨v₁, mem_selfLoopSet_iff.mpr hloop⟩
        have hposR : 0 < σ / n := div_pos (Nat.cast_pos.mpr hσ_pos : 0 < σ) hn_pos
        exact ⟨⟨k + 1, by push_cast; linarith⟩, by rw [hqR]; linarith,
          by rw [hqR]; linarith, Or.inl hρ1⟩
      · have hσ_nn : (0 : ℝ) ≤ σ := Nat.cast_nonneg _
        have hneg0 : σ / n - r = 0 := (hre_dich 0 (mem_eigenvaluesC_of_scc (by
          rw [heig_neg (by simpa [Digraph.induce_adj] using hloop)]; simp))).elim
            (fun h ↦ by simp only [Complex.zero_re] at h; linarith [div_nonneg hσ_nn hn_pos.le])
            fun h ↦ by simp only [Complex.zero_re] at h; linarith
        have hq_mem : ((q : ℝ) : ℂ) ∈ eigenvaluesC D := by
          have hq_eq_ρ : (q : ℝ) = ρ := by linarith [hρ_eq]
          simpa [hq_eq_ρ] using spectralRadius_mem_eigenvaluesC D
        have hσ_lt : σ / n < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr (lt_of_le_of_ne
          D.loopCount_le_card fun hc ↦ hloop (Digraph.loopCount_eq_card_iff.mp hc v₁)))
        exact ⟨exists_int_of_rat_mem_eigenvaluesC D hq_mem, by rw [hqR]; linarith,
          by rw [hqR]; linarith, Or.inr hneg0⟩
    obtain ⟨⟨m, hm⟩, hq_pos, hq_lt2, hrad_branch⟩ := hq_facts
    have hm1 : m = 1 := by
      have hmR : (m : ℝ) = (q : ℝ) := by exact_mod_cast hm.symm
      have : (0 : ℤ) < m := by exact_mod_cast (hmR ▸ hq_pos)
      have : m < (2 : ℤ) := by exact_mod_cast (hmR ▸ hq_lt2)
      omega
    have hq1 : (q : ℝ) = 1 := by simp [hm, hm1]
    have hσ_half : σ / n = 1 / 2 := by linarith
    have h2σ : 2 * D.loopCount = Fintype.card V := by
      have h2σR : 2 * σ = n := by rw [div_eq_iff hn_pos.ne'] at hσ_half; linarith
      dsimp [σ, n] at h2σR; exact_mod_cast h2σR
    have hr_half : r = 1 / 2 := by rcases hrad_branch with h | h <;> linarith
    exact Or.inl (Or.inr (Or.inr (Or.inl
      ⟨loopless_eq_bot_of_half_loops (heq.symm.trans (hr_half ▸ hE_eq)) h2σ, h2σ⟩)))
  · have hge2 (C : D.SCC) : 2 ≤ C.finset.card := by
      have := C.card_finset_pos; by_contra hlt; exact hex1 ⟨C, by omega⟩
    have hcnt_le (C : D.SCC) := count_spectralRadius_induce_scc_le_one D C
    have hl_le_scc : l ≤ Fintype.card D.SCC :=
      hsum_count_scc.symm.trans_le ((sum_le_sum fun C _ ↦ hcnt_le C).trans_eq (by simp))
    have hsum_card := Digraph.SCC.sum_card_finset (D := D)
    have hscc_le_l : 2 * Fintype.card D.SCC ≤ Fintype.card V :=
      (by simp [mul_comm] : 2 * Fintype.card D.SCC = ∑ _C : D.SCC, 2).trans_le
        ((sum_le_sum fun C _ ↦ hge2 C).trans_eq hsum_card)
    have hscc_eq_l : Fintype.card D.SCC = l := by omega
    have hcard2 (C : D.SCC) : C.finset.card = 2 := ((sum_eq_sum_iff_of_le fun C' _ ↦
      hge2 C').mp (by rw [hsum_card]; simp [hscc_eq_l]; omega) C (mem_univ C)).symm
    have hcnt_eq1 (C : D.SCC) :
        (eigenvaluesC (D.induce (C.finset : Set V))).count (ρ : ℂ) = 1 :=
      (sum_eq_sum_iff_of_le fun C' _ ↦ hcnt_le C').mp
        (by rw [hsum_count_scc]; simp [hscc_eq_l]) C (mem_univ C)
    have hsl_scc (C : D.SCC) :
        Fintype.card V * (D.induce (C.finset : Set V)).loopCount = 2 * D.loopCount := by
      let H := D.induce (C.finset : Set V)
      have hcH : Fintype.card (C.finset : Set V) = 2 := (Fintype.card_coe _).trans (hcard2 C)
      obtain ⟨t, ht⟩ :=
        Multiset.exists_cons_of_mem (Multiset.count_pos.mp (by rw [hcnt_eq1 C]; decide))
      have ht_card : t.card = 1 := by
        have hc := card_eigenvaluesC H; rw [ht, Multiset.card_cons, hcH] at hc; omega
      obtain ⟨μ, rfl⟩ := Multiset.card_eq_one.mp ht_card
      have hμ_ne : μ ≠ (ρ : ℂ) := fun h ↦ by
        have hc := hcnt_eq1 C; change (eigenvaluesC H).count (ρ : ℂ) = 1 at hc
        rw [ht, h] at hc; simp at hc
      have hμ_D : μ ∈ eigenvaluesC D := mem_eigenvaluesC_of_scc (by rw [ht]; simp)
      have hμ_re : μ.re = σ / n - r :=
        (hre_dich μ hμ_D).resolve_left fun hre ↦ hμ_ne ((hsPos_eq_ρ μ hμ_D).mp hre)
      have htr := sum_re_eigenvaluesC_eq_loopCount H
      rw [ht, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton, Complex.ofReal_re] at htr
      dsimp only [ρ] at htr; rw [hρ_eq, hμ_re] at htr
      have hmul : n * (H.loopCount : ℝ) = 2 * σ := by
        dsimp [n, σ] at htr ⊢; rw [← htr]; field_simp [hn_pos.ne']; ring
      dsimp [n, σ] at hmul; exact_mod_cast hmul
    obtain ⟨v₀⟩ := ‹Nonempty V›; let C₀ := D.toSCC v₀
    let s₀ := (D.induce (C₀.finset : Set V)).loopCount
    have hs₀_le : s₀ ≤ 2 :=
      (Digraph.loopCount_le_card _).trans ((Fintype.card_coe _).trans (hcard2 C₀)).le
    have hsl_const (C : D.SCC) : (D.induce (C.finset : Set V)).loopCount = s₀ :=
      Nat.eq_of_mul_eq_mul_left Fintype.card_pos ((hsl_scc C).trans (hsl_scc C₀).symm)
    interval_cases s₀
    · exact Or.inl (Or.inr (Or.inl ⟨Fintype.card D.SCC, iso_disjointCopies_of_scc hscc
        fun C ↦ (iso_two_vertex_scc C (hcard2 C)).1 (hsl_const C)⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fintype.card D.SCC,
        iso_disjointCopies_of_scc hscc fun C ↦
          (iso_two_vertex_scc C (hcard2 C)).2.1 (hsl_const C)⟩))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨Fintype.card D.SCC,
        iso_disjointCopies_of_scc hscc fun C ↦
          (iso_two_vertex_scc C (hcard2 C)).2.2 (hsl_const C)⟩))))

private lemma extremal_of_energy_zero [Fintype V] [Nonempty V] {D : Digraph V}
    (hE0 : energy D = 0) (heq : energy D = mcclellandBound D) : IsMcClellandExtremal D := by
  rw [isMcClellandExtremal_def, isPaperMcClellandFamily_def]
  let n : ℝ := (Fintype.card V : ℝ); let σ : ℝ := (D.loopCount : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : mcclellandBound D ^ 2 = 0 := by rw [← heq, hE0]; norm_num
  rw [mcclellandBound_def, Real.sq_sqrt (mcclellandRadicand_nonneg D)] at hsq
  have hinner0 : (nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) +
      (2 * σ - 2 * σ ^ 2 / n) = 0 :=
    by have := (mul_eq_zero.mp hsq).resolve_left (by positivity); linarith
  have hσ_le : σ ≤ n := Nat.cast_le.mpr D.loopCount_le_card
  have hloop_nn : 0 ≤ 2 * σ - 2 * σ ^ 2 / n := by
    rw [le_sub_iff_add_le, zero_add, div_le_iff₀ hn_pos]; nlinarith
  have hm_nn : (0 : ℝ) ≤ nonLoopArcCount D := Nat.cast_nonneg _
  have hc_nn : (0 : ℝ) ≤ twoCycleCount D := Nat.cast_nonneg _
  have hm0 : nonLoopArcCount D = 0 := by
    exact_mod_cast (show (nonLoopArcCount D : ℝ) = 0 by linarith)
  have hloop0 : 2 * σ * (n - σ) = 0 := by
    have h1 : (2 * σ - 2 * σ ^ 2 / n) * n = 0 := by
      rw [show 2 * σ - 2 * σ ^ 2 / n = 0 by linarith, zero_mul]
    field_simp [hn_pos.ne'] at h1; linarith
  rcases mul_eq_zero.mp hloop0 with h2σ | hnσ
  · have hσ0 : D.loopCount = 0 := by exact_mod_cast (show (D.loopCount : ℝ) = 0 by linarith)
    exact Or.inl (Or.inl (Digraph.arcCount_eq_zero_iff.mp
      (by linarith [nonLoopArcCount_add_loopCount_eq_arcCount D])))
  · have hσn : D.loopCount = Fintype.card V := by
      exact_mod_cast (show (D.loopCount : ℝ) = Fintype.card V by linarith)
    have hrefl := Digraph.loopCount_eq_card_iff.mp hσn
    have hbot : D.loopless = ⊥ := Digraph.arcCount_eq_zero_iff.mp (nonLoopArcCount_def D ▸ hm0)
    refine Or.inr (Or.inl ?_); ext u v; by_cases huv : u = v <;> [subst huv; skip]
    · simp [hrefl u]
    · exact iff_of_false (fun h ↦ by
        have hl : D.loopless.Adj u v := by rw [Digraph.loopless_adj]; exact ⟨h, huv⟩
        rw [hbot] at hl; exact hl) (by simp [huv])

/-- **Necessity for McClelland equality**: every nonempty finite digraph attaining
`energy D = mcclellandBound D` belongs to one of the seven families
in `IsMcClellandExtremal D`. -/
theorem isMcClellandExtremal_of_energy_eq [Fintype V] [Nonempty V] {D : Digraph V}
    (heq : energy D = mcclellandBound D) : IsMcClellandExtremal D := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  have hscc : ∀ u v, D.Adj u v → D.toSCC u = D.toSCC v :=
    fun _ _ h ↦ toSCC_eq_of_adj_of_energy_eq heq h
  obtain ⟨r, hr_nn, hE_eq, hall_abs, hN_of_pos⟩ := equality_conditions_of_energy_eq heq
  let n : ℝ := (Fintype.card V : ℝ); let σ : ℝ := (D.loopCount : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_lt_of_le hr_nn with rfl | hr_pos
  · exact extremal_of_energy_zero (by simpa using hE_eq) heq
  · have hre_dich (z : ℂ) (hz : z ∈ eigenvaluesC D) :
        z.re = σ / n + r ∨ z.re = σ / n - r := by
      rcases (abs_eq hr_pos.le).mp (hall_abs z hz) with h | h <;>
        [exact Or.inl (by linarith); exact Or.inr (by linarith)]
    let sPos := (eigenvaluesC D).filter fun z : ℂ ↦ z.re = σ / n + r
    let sNeg := (eigenvaluesC D).filter fun z : ℂ ↦ z.re ≠ σ / n + r
    have hsNeg_eq : ∀ z ∈ sNeg, z.re = σ / n - r := fun z hz ↦
      (hre_dich z (Multiset.mem_filter.mp hz).1).resolve_left (Multiset.mem_filter.mp hz).2
    have hsplit : eigenvaluesC D = sPos + sNeg := (Multiset.filter_add_not _ _).symm
    have hcard_sum : sPos.card + sNeg.card = Fintype.card V := by
      rw [← Multiset.card_add, ← hsplit, card_eigenvaluesC]
    have hsum_pos : (sPos.map Complex.re).sum = (sPos.card : ℝ) * (σ / n + r) := by
      rw [Multiset.map_congr rfl fun z hz ↦ (Multiset.mem_filter.mp hz).2]; simp [sPos]; ring
    have hsum_neg : (sNeg.map Complex.re).sum = (sNeg.card : ℝ) * (σ / n - r) := by
      rw [Multiset.map_congr rfl hsNeg_eq]; simp
    have hl_eq : sPos.card = sNeg.card := by
      have hre_tot := sum_re_eigenvaluesC_eq_loopCount D
      rw [hsplit, Multiset.map_add, Multiset.sum_add, hsum_pos, hsum_neg] at hre_tot
      have hcardR : (sPos.card : ℝ) + (sNeg.card : ℝ) = n := by
        dsimp [n]; exact_mod_cast hcard_sum
      have h1 : ((sPos.card : ℝ) + (sNeg.card : ℝ)) * (σ / n) = σ := by
        rw [hcardR]; field_simp [hn_pos.ne']
      have hdiff : ((sPos.card : ℝ) - (sNeg.card : ℝ)) * r = 0 := by linarith
      exact_mod_cast (show (sPos.card : ℝ) = sNeg.card by
        linarith [(mul_eq_zero.mp hdiff).resolve_right hr_pos.ne'])
    let l := sPos.card; have h2l : 2 * l = Fintype.card V := by omega
    have hl_pos : 0 < sPos.card := by have := Fintype.card_pos (α := V); omega
    obtain ⟨z_pos, hz_pos_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hl_pos
    obtain ⟨z_neg, hz_neg_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (hl_eq ▸ hl_pos)
    let ρ := spectralRadius D
    have hρ_eq : ρ = σ / n + r := by
      have hle : σ / n + r ≤ ρ := ((Multiset.mem_filter.mp hz_pos_mem).2.symm.trans_le
        (Complex.re_le_norm z_pos)).trans
        (norm_le_spectralRadius_of_mem_eigenvaluesC (Multiset.mem_filter.mp hz_pos_mem).1)
      rcases hre_dich (ρ : ℂ) (spectralRadius_mem_eigenvaluesC D) with h1 | h2 <;>
        [simpa using h1; (simp only [Complex.ofReal_re] at h2; linarith)]
    have hρ_pos : 0 < ρ := by rw [hρ_eq]; positivity
    have hsPos_eq_ρ (z : ℂ) (hz : z ∈ eigenvaluesC D) : z.re = σ / n + r ↔ z = (ρ : ℂ) := by
      refine ⟨fun hre ↦ ?_, fun h ↦ by subst h; simp [hρ_eq]⟩
      have h1 := pow_le_pow_left₀ (norm_nonneg z)
        (norm_le_spectralRadius_of_mem_eigenvaluesC hz) 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
      have him0 : z.im = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hre, hρ_eq]) (sq_nonneg _))
      exact Complex.ext (by simp [hre, hρ_eq]) (by simp [him0])
    have hcount_ρ : (eigenvaluesC D).count (ρ : ℂ) = l := by
      have hfil : sPos = Multiset.replicate ((eigenvaluesC D).count (ρ : ℂ)) (ρ : ℂ) := by
        dsimp only [sPos]
        rw [Multiset.filter_congr fun z hz ↦ hsPos_eq_ρ z hz, Multiset.filter_eq']
      simpa [l] using (congrArg Multiset.card hfil).symm
    have hsum_count_scc :
        ∑ C : D.SCC, (eigenvaluesC (D.induce (C.finset : Set V))).count (ρ : ℂ) = l := by
      rw [← Multiset.count_sum', ← eigenvaluesC_eq_sum_scc D, hcount_ρ]
    by_cases hreal : ∀ z ∈ eigenvaluesC D, z.im = 0
    · exact extremal_of_real_eigenvalues heq hscc hr_pos hE_eq h2l
        (Multiset.mem_filter.mp hz_neg_mem).1 (hsNeg_eq z_neg hz_neg_mem) hre_dich hρ_eq
        hsPos_eq_ρ hsum_count_scc hreal
    · push Not at hreal; obtain ⟨z₀, hz₀_D, hz₀_im⟩ := hreal
      exact extremal_of_nonreal_eigenvalue heq hscc (hN_of_pos hr_pos) hE_eq h2l hre_dich hρ_eq
        hρ_pos hsum_count_scc hz₀_D hz₀_im

/-- **Complete McClelland equality characterization**: on any nonempty finite vertex type `V`,
`energy D = mcclellandBound D` holds if and only if `IsMcClellandExtremal D`. -/
theorem energy_eq_mcclellandBound_iff [Fintype V] [Nonempty V] (D : Digraph V) :
    energy D = mcclellandBound D ↔ IsMcClellandExtremal D :=
  ⟨isMcClellandExtremal_of_energy_eq, energy_eq_mcclellandBound_of_isMcClellandExtremal⟩

end MainTheorem

end Papers.arxiv_2508_07004

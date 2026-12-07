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

public import PaperLib.LinearAlgebra.Matrix.GeometricSymmetrization
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2508_07004.EnergyProperties

import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Radius Bounds, Lower Energy Bound, and Extremal Families for Digraphs with Self-Loops

First half of Section 5 of *On the Spectrum and Energy of Digraphs with Self-Loops*
(`arXiv:2508.07004v2`, `v4_Digraph_loop.tex` lines 920–1103):
- `\label{A_diagonal similar_SA}` & `\label{lemmalowerbound_p}`: diagonal-similarity symmetry,
  $\rho(D_S) \ge (c_2 + \sigma)/n$, and equality characterizations.
- `\label{lemma_lower_bound_E(D_S)_c_2}` & formalization notes (`README.md#formalization-notes`):
  $E(D_S) \ge 2 c_2 / n$, $2\overleftrightarrow{K_2}$ and $\overleftrightarrow{C_6}$
  counterexamples, and repaired characterization.
- Extremal families ($\overleftrightarrow{K_{a \times b}}$, $\overleftrightarrow{K_n}$,
  $\widetilde{K}_{a \times b}$, $\widetilde{K_n}$) & `\label{lemma_ub_rho}` upper bound on $\rho$.
-/

public section

namespace Papers.arxiv_2508_07004

open Finset Function Polynomial
open scoped Matrix InnerProductSpace

variable {V : Type*}

/-! ### 1. Zero-One Diagonal Similarity and Adjacency Geometric Symmetrization -/

/-- A `(0, 1)`-matrix over `ℝ` diagonally similar to its geometric symmetrization is symmetric. -/
theorem isSymm_of_zero_one_isDiagSimilar_geometricSymmetrization {ι : Type*} {A : Matrix ι ι ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (hsim : A.IsDiagSimilar A.geometricSymmetrization) :
    A.IsSymm := hsim.isSymm_of_zero_one h01 (Matrix.isSymm_geometricSymmetrization A)

private lemma adjMatrix_zero_or_one (D : Digraph V) (u v : V) :
    D.adjMatrix ℝ u v = 0 ∨ D.adjMatrix ℝ u v = 1 := by classical
  rw [Digraph.adjMatrix_apply]; split_ifs <;> simp
private lemma isSymm_adjMatrix_of_isSymmetric {D : Digraph V} (hsymm : D.IsSymmetric) :
    (D.adjMatrix ℝ).IsSymm := by classical
  ext u v; simp [Matrix.transpose_apply, Digraph.adjMatrix_apply,
    show D.Adj v u ↔ D.Adj u v from ⟨fun h ↦ hsymm h, fun h ↦ hsymm h⟩]
private lemma cycleArcSubdigraph_eq_self_of_isSymmetric {D : Digraph V} (hsymm : D.IsSymmetric) :
    cycleArcSubdigraph D = D := by
  ext u v; rw [cycleArcSubdigraph_adj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Digraph.toSCC_eq_iff.mpr ⟨.single h, .single (hsymm h)⟩⟩⟩
private lemma selfLoopSet_toDigraphWithLoops_empty [Fintype V] (G : SimpleGraph V) :
    selfLoopSet (toDigraphWithLoops G ∅) = ∅ := by simp [← Finset.coe_empty]
private lemma loopCount_toDigraphWithLoops_empty (G : SimpleGraph V) :
    (toDigraphWithLoops G ∅).loopCount = 0 := by
  rw [← Finset.coe_empty, loopCount_toDigraphWithLoops]; simp
private lemma loopCount_toDigraphWithLoops_univ [Fintype V] (G : SimpleGraph V) :
    (toDigraphWithLoops G Set.univ).loopCount = Fintype.card V := by
  rw [← Finset.coe_univ, loopCount_toDigraphWithLoops]; simp
private lemma isRegularOfDegree_toDigraphWithLoops_empty_iff [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    (toDigraphWithLoops G ∅).IsRegularOfDegree r ↔ ∀ v : V, G.degree v = r := by classical
  rw [← Finset.coe_empty, isRegularOfDegree_toDigraphWithLoops_iff]; simp
private lemma geometricSymmetrization_adjMatrix_apply (D : Digraph V) [DecidableRel D.Adj]
    (u v : V) :
    (D.adjMatrix ℝ).geometricSymmetrization u v = if D.Adj u v ∧ D.Adj v u then 1 else 0 := by
  rw [Matrix.geometricSymmetrization_apply, Digraph.adjMatrix_apply, Digraph.adjMatrix_apply]
  by_cases h1 : D.Adj u v <;> by_cases h2 : D.Adj v u <;> simp [h1, h2]
private lemma sum_geometricSymmetrization_adjMatrix [Fintype V] (D : Digraph V) :
    (∑ u : V, ∑ v : V, (D.adjMatrix ℝ).geometricSymmetrization u v) =
      (twoCycleCount D : ℝ) + (D.loopCount : ℝ) := by classical
  rw [← trace_adjMatrix_sq D ℝ]; simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [geometricSymmetrization_adjMatrix_apply, Digraph.adjMatrix_apply, Digraph.adjMatrix_apply]
  by_cases h1 : D.Adj u v <;> by_cases h2 : D.Adj v u <;> simp [h1, h2]

/-! ### 2. Spectral Radius Lower Bound and Equality Characterization -/

private lemma isHermitian_of_isSymm_real {S : Matrix V V ℝ} (hS : S.IsSymm) : S.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hS.eq]
private lemma ones_dot_mulVec [Fintype V] (S : Matrix V V ℝ) :
    (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (S *ᵥ fun _ ↦ 1) = ∑ u : V, ∑ v : V, S u v ∧
      (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = Fintype.card V := by
  simp [dotProduct, Matrix.mulVec]
private lemma div_le_perronRoot_geometricSymmetrization [Fintype V] [Nonempty V] (D : Digraph V) :
    ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ≤
      Matrix.perronRoot (D.adjMatrix ℝ).geometricSymmetrization := by
  set S := (D.adjMatrix ℝ).geometricSymmetrization
  have hS : S.IsHermitian := isHermitian_of_isSymm_real (Matrix.isSymm_geometricSymmetrization _)
  have hle := hS.dotProduct_mulVec_le_perronRoot_mul_dotProduct (fun _ ↦ 1)
  rw [(ones_dot_mulVec S).1, (ones_dot_mulVec S).2, sum_geometricSymmetrization_adjMatrix] at hle
  rwa [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]

/-- **Spectral radius lower bound**: `(twoCycleCount D + D.loopCount) / card V ≤ ρ(D)`. -/
theorem spectralRadius_ge_twoCycleCount_add_loopCount_div [Fintype V] (D : Digraph V) :
    ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ≤
      spectralRadius D := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [Fintype.card_eq_zero, Nat.cast_zero, div_zero]; exact spectralRadius_nonneg D
  · rw [spectralRadius_def]; exact (div_le_perronRoot_geometricSymmetrization D).trans
      (Matrix.perronRoot_geometricSymmetrization_le (adjMatrix_nonneg D))

/-- Any `G` representing `cycleArcSubdigraph D` via `toDigraphWithLoops` equals
`D.toSimpleGraphStrict`. -/
theorem eq_toSimpleGraphStrict_of_cycleArcSubdigraph_eq [Fintype V] {D : Digraph V}
    {G : SimpleGraph V}
    (hcyc : cycleArcSubdigraph D = toDigraphWithLoops G (selfLoopSet D : Set V)) :
    G = D.toSimpleGraphStrict := by
  ext u v; have h1 := congrArg (fun E : Digraph V ↦ E.Adj u v) hcyc
  have h2 := congrArg (fun E : Digraph V ↦ E.Adj v u) hcyc
  simp only [cycleArcSubdigraph_adj, toDigraphWithLoops_adj, Finset.mem_coe,
    mem_selfLoopSet_iff] at h1 h2; change G.Adj u v ↔ u ≠ v ∧ D.Adj u v ∧ D.Adj v u
  refine ⟨fun hg ↦ ⟨hg.ne, (h1.mpr (Or.inl hg)).1, (h2.mpr (Or.inl hg.symm)).1⟩, ?_⟩
  exact fun ⟨hne, h, h'⟩ ↦
    (h1.mp ⟨h, Digraph.toSCC_eq_iff.mpr ⟨.single h, .single h'⟩⟩).resolve_right fun hc ↦ hne hc.1

/-- Equality in the spectral radius lower bound holds iff `cycleArcSubdigraph D` is symmetric and
`r`-regular with `r = (twoCycleCount D + D.loopCount) / Fintype.card V`. -/
theorem spectralRadius_eq_twoCycleCount_add_loopCount_div_iff_isSymmetric
    [Fintype V] [Nonempty V] (D : Digraph V) :
    spectralRadius D = ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ↔
      (cycleArcSubdigraph D).IsSymmetric ∧ ∃ r : ℕ,
        (r : ℝ) = ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ∧
        (cycleArcSubdigraph D).IsRegularOfDegree r := by classical
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  set D' := cycleArcSubdigraph D
  obtain ⟨-, hσ, hc2, hρ, -⟩ := invariants_arc_deletion (D := D) (D' := D')
    (fun _ _ h ↦ ((cycleArcSubdigraph_adj D _ _).mp h).1) (fun _ _ h ↦ h)
  refine ⟨fun heq ↦ ?_, fun ⟨_, r, hr_eq, hreg⟩ ↦ by
    rw [← hρ, spectralRadius_eq_of_isRegularOfDegree hreg, hr_eq]⟩
  rw [← hρ, ← hc2, ← hσ] at heq; set A' := D'.adjMatrix ℝ; set S := A'.geometricSymmetrization
  have hS : S.IsHermitian := isHermitian_of_isSymm_real (Matrix.isSymm_geometricSymmetrization A')
  have hρS_eq : Matrix.perronRoot S = spectralRadius D' := le_antisymm
    (spectralRadius_def D' ▸ Matrix.perronRoot_geometricSymmetrization_le (adjMatrix_nonneg D'))
    (heq ▸ div_le_perronRoot_geometricSymmetrization D')
  have hS_ones : S *ᵥ (fun _ : V ↦ (1 : ℝ)) = spectralRadius D' • fun _ ↦ 1 := by
    rw [← hρS_eq]; refine (hS.mulVec_eq_perronRoot_smul_iff_dotProduct_mulVec_eq _).mpr ?_
    rw [(ones_dot_mulVec S).1, (ones_dot_mulVec S).2, sum_geometricSymmetrization_adjMatrix D',
      hρS_eq, heq, div_mul_cancel₀ _ hcard_pos.ne']
  have hsymm_D' : D'.IsSymmetric := by
    intro u v huv; have hscc : D.toSCC u = D.toSCC v := ((cycleArcSubdigraph_adj D u v).mp huv).2
    set C : D.SCC := D.toSCC u; let _ : Fintype C.carrier := Fintype.ofFinite C.carrier
    have _ : Nonempty C.carrier := ⟨⟨u, rfl⟩⟩
    set AC := Matrix.submatrixClass A' C.carrier; set SC := AC.geometricSymmetrization
    have hS_off (x : C.carrier) (w : V) (hw : w ∉ C.carrier) : S x.1 w = 0 := by
      have hnot : ¬ (D'.Adj x.1 w ∧ D'.Adj w x.1) := fun hb ↦
        hw (((cycleArcSubdigraph_adj D x.1 w).mp hb.1).2.symm.trans x.2)
      exact (geometricSymmetrization_adjMatrix_apply D' x.1 w).trans (by simp [hnot])
    have hSC_ones : SC *ᵥ (fun _ : C.carrier ↦ (1 : ℝ)) = spectralRadius D' • fun _ ↦ 1 := by
      ext x; have hx := congrFun hS_ones x.1
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at hx ⊢
      have hmap : ∑ y : C.carrier, SC x y =
          ∑ w ∈ (Finset.univ : Finset C.carrier).map ⟨Subtype.val, Subtype.coe_injective⟩,
            S x.1 w := by
        rw [Finset.sum_map]; exact Finset.sum_congr rfl fun y _ ↦ by
          simp [SC, AC, S, Matrix.geometricSymmetrization_submatrixClass]
      rw [← hx, hmap]; exact Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ hS_off x w
        fun hwC ↦ hw (Finset.mem_map.mpr ⟨⟨w, hwC⟩, Finset.mem_univ _, rfl⟩)
    have hρ_SC : Matrix.perronRoot SC = spectralRadius D' := by
      rw [Matrix.perronRoot_def, Matrix.spectralRadius_eq_of_mulVec_eq_smul
        (Matrix.geometricSymmetrization_nonneg AC) (fun _ ↦ one_pos) hSC_ones,
        ENNReal.toReal_ofReal (spectralRadius_nonneg D')]
    have hρ_AC : Matrix.perronRoot SC = Matrix.perronRoot AC := le_antisymm
      (Matrix.perronRoot_geometricSymmetrization_le
        fun a b : C.carrier ↦ adjMatrix_nonneg D' a.1 b.1)
      (hρ_SC ▸ spectralRadius_def D' ▸
        Matrix.perronRoot_submatrixClass_le (adjMatrix_nonneg D') C.carrier)
    have hAC_symm : AC.IsSymm := by
      rcases subsingleton_or_nontrivial C.carrier with _ | _
      · ext a b; rw [Matrix.transpose_apply, Subsingleton.elim a b]
      · have hIrr_AC : AC.IsIrreducible := by
          have hsc := Digraph.isStronglyConnected_induce_scc C
          rw [Matrix.isIrreducible_iff_forall_hasAccess (A := AC)
            (fun a b : C.carrier ↦ adjMatrix_nonneg D' a.1 b.1)]
          have hwalk : ∀ {p q : C.carrier},
              Relation.ReflTransGen (D.induce C.carrier).Adj p q → p ≠ q →
              Matrix.HasAccess AC p q := fun {p q} hw hpq ↦ by
            induction hw with
            | refl => exact absurd rfl hpq
            | @tail x y _ hxy ih =>
              have hdy : D'.Adj x.1 y.1 := (cycleArcSubdigraph_adj D x.1 y.1).mpr
                ⟨Digraph.induce_adj.mp hxy, x.2.trans y.2.symm⟩
              have hpos : 0 < AC x y := by
                simp [AC, Matrix.submatrixClass_apply, A', Digraph.adjMatrix_apply, hdy]
              by_cases hpx : p = x
              · exact hpx ▸ Matrix.hasAccess_of_pos hpos
              · exact (ih hpx).trans (fun a b : C.carrier ↦ adjMatrix_nonneg D' a.1 b.1)
                  (Matrix.hasAccess_of_pos hpos)
          intro a b; by_cases hab : a = b
          · subst hab; obtain ⟨c, hca⟩ := exists_ne a
            exact (hwalk (hsc a c) hca.symm).trans
              (fun x y : C.carrier ↦ adjMatrix_nonneg D' x.1 y.1) (hwalk (hsc c a) hca)
          · exact hwalk (hsc a b) hab
        exact isSymm_of_zero_one_isDiagSimilar_geometricSymmetrization
          (fun a b ↦ adjMatrix_zero_or_one D' a.1 b.1)
          ((hIrr_AC.perronRoot_geometricSymmetrization_eq_iff_isDiagSimilar).mp hρ_AC)
    have hentry := hAC_symm.apply ⟨u, rfl⟩ ⟨v, hscc.symm⟩; by_contra hnot
    simp [AC, Matrix.submatrixClass_apply, A', Digraph.adjMatrix_apply, huv, hnot] at hentry
  have hA'_eq_S : A' = S := (Matrix.geometricSymmetrization_eq_self_of_isSymm
    (adjMatrix_nonneg D') (isSymm_adjMatrix_of_isSymmetric hsymm_D')).symm
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hrow (w : V) : (D'.outDegree w : ℝ) = spectralRadius D' := by
    have hw := congrFun hS_ones w; rw [← hA'_eq_S] at hw
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul,
      A', Digraph.sum_adjMatrix_row] at hw; exact hw
  refine ⟨hsymm_D', D'.outDegree u₀, by rw [hrow u₀, heq, hc2, hσ], fun v ↦ ?_⟩
  have hout : D'.outDegree v = D'.outDegree u₀ :=
    Nat.cast_injective (R := ℝ) ((hrow v).trans (hrow u₀).symm)
  have hin : D'.inDegree v = D'.outDegree v := by
    rw [← Digraph.outDegree_reverse, Digraph.isSymmetric_iff_reverse_eq.mp hsymm_D']
  exact ⟨hout, hin.trans hout⟩

/-- **Spectral radius lower-bound equality characterization** via `(D.toSimpleGraphStrict, S)`. -/
theorem spectralRadius_eq_twoCycleCount_add_loopCount_div_iff
    [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    [DecidableRel D.toSimpleGraphStrict.Adj] :
    spectralRadius D = ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ↔
      ∃ r : ℕ,
        (r : ℝ) = ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ∧
        cycleArcSubdigraph D = toDigraphWithLoops D.toSimpleGraphStrict (selfLoopSet D : Set V) ∧
        IsSelfLoopBidegreed D.toSimpleGraphStrict (selfLoopSet D) r (r + 1) ∧
        ∀ v : V, selfLoopDegree D.toSimpleGraphStrict (selfLoopSet D) v =
          if v ∈ selfLoopSet D then r + 1 else r := by
  rw [spectralRadius_eq_twoCycleCount_add_loopCount_div_iff_isSymmetric]
  refine ⟨?_, fun ⟨r, hr_eq, hcyc, _, hdeg⟩ ↦ ⟨hcyc ▸ isSymmetric_toDigraphWithLoops _ _,
    r, hr_eq, hcyc ▸ (isRegularOfDegree_toDigraphWithLoops_iff _ (selfLoopSet D) r).mpr hdeg⟩⟩
  rintro ⟨hsymm, r, hr_eq, hreg⟩
  have hcyc : cycleArcSubdigraph D =
      toDigraphWithLoops D.toSimpleGraphStrict (selfLoopSet D : Set V) := by
    ext u v; rw [toDigraphWithLoops_adj, Finset.mem_coe, mem_selfLoopSet_iff]
    change (cycleArcSubdigraph D).Adj u v ↔
      (u ≠ v ∧ D.Adj u v ∧ D.Adj v u) ∨ (u = v ∧ D.Adj u u)
    by_cases huv : u = v
    · subst huv; simp [cycleArcSubdigraph_adj]
    · refine ⟨fun h ↦ Or.inl ⟨huv, ((cycleArcSubdigraph_adj D u v).mp h).1,
        ((cycleArcSubdigraph_adj D v u).mp (hsymm h)).1⟩, fun h ↦ ?_⟩
      rcases h with ⟨_, h1, h2⟩ | ⟨heq, _⟩
      · exact (cycleArcSubdigraph_adj D u v).mpr
          ⟨h1, Digraph.toSCC_eq_iff.mpr ⟨.single h1, .single h2⟩⟩
      · exact absurd heq huv
  have hdeg := (isRegularOfDegree_toDigraphWithLoops_iff D.toSimpleGraphStrict
    (selfLoopSet D) r).mp (hcyc ▸ hreg)
  refine ⟨r, hr_eq, hcyc, isSelfLoopBidegreed_iff.mpr fun v ↦ ?_, hdeg⟩
  rw [hdeg v]; split_ifs <;> simp

/-! ### 3. Energy Lower Bound, Counterexamples, and Repaired Characterization -/

private lemma multiset_cons_sum_abs_ge_two_mul {t : Multiset ℝ} {x : ℝ}
    (hsum : (x ::ₘ t).sum = 0) (hx : 0 ≤ x) :
    2 * x ≤ ((x ::ₘ t).map abs).sum ∧ (((x ::ₘ t).map abs).sum = 2 * x ↔ ∀ y ∈ t, y ≤ 0) := by
  have h0 : ∀ s : Multiset ℝ, 0 ≤ (s.map fun y ↦ |y| + y).sum ∧
      ((s.map fun y ↦ |y| + y).sum = 0 ↔ ∀ y ∈ s, y ≤ 0) := fun s ↦
    Multiset.induction_on s (by simp) fun a s ⟨ih1, ih2⟩ ↦ by
      have ha : 0 ≤ |a| + a := by linarith [neg_le_abs a]
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.mem_cons, forall_eq_or_imp]
      exact ⟨by linarith, ⟨fun h ↦ ⟨by cases abs_cases a <;> linarith, ih2.mp (by linarith)⟩,
        fun ⟨h1, h2⟩ ↦ by rw [abs_of_nonpos h1, ih2.mpr h2]; ring⟩⟩
  have hid := Multiset.sum_map_add (m := t) (f := abs) (g := fun y ↦ y)
  rw [Multiset.map_id'] at hid; rw [Multiset.sum_cons] at hsum
  simp only [Multiset.map_cons, Multiset.sum_cons, abs_of_nonneg hx]
  exact ⟨by linarith [(h0 t).1], ⟨fun h ↦ (h0 t).2.mp (by linarith),
    fun h ↦ by linarith [(h0 t).2.mpr h]⟩⟩

/-- Lower bound $E(D_S) \ge 2(\rho(D_S) - \sigma / n)$ and equality criterion. -/
theorem energy_ge_two_mul_spectralRadius_sub [Fintype V] [Nonempty V] (D : Digraph V) :
    2 * (spectralRadius D - (D.loopCount : ℝ) / (Fintype.card V : ℝ)) ≤ energy D ∧
      (energy D = 2 * (spectralRadius D - (D.loopCount : ℝ) / (Fintype.card V : ℝ)) ↔
        ∀ z ∈ (eigenvaluesC D).erase (spectralRadius D : ℂ),
          z.re ≤ (D.loopCount : ℝ) / (Fintype.card V : ℝ)) := by
  set μ : ℝ := (D.loopCount : ℝ) / (Fintype.card V : ℝ); set f : ℂ → ℝ := fun z ↦ z.re - μ
  set E : Multiset ℂ := (eigenvaluesC D).erase (spectralRadius D : ℂ)
  have hcons := Multiset.cons_erase (spectralRadius_mem_eigenvaluesC D)
  have hx_nn : 0 ≤ f (spectralRadius D : ℂ) := sub_nonneg.mpr <|
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)).trans (spectralRadius_ge_twoCycleCount_add_loopCount_div D)
  have hsum0 : (f (spectralRadius D : ℂ) ::ₘ E.map f).sum = 0 := by
    rw [← Multiset.map_cons, hcons]
    have h1 (M : Multiset ℂ) : (M.map f).sum = (M.map Complex.re).sum - M.card • μ :=
      Multiset.induction_on M (by simp) fun _ _ ih ↦ by simp [f, ih]; ring
    rw [h1, sum_re_eigenvaluesC_eq_loopCount, card_eigenvaluesC, nsmul_eq_mul]
    dsimp [μ]; rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne', sub_self]
  obtain ⟨hge, heq_iff⟩ := multiset_cons_sum_abs_ge_two_mul hsum0 hx_nn
  rw [show ((f (spectralRadius D : ℂ) ::ₘ E.map f).map abs).sum = energy D by
    rw [← Multiset.map_cons, hcons, Multiset.map_map, energy_def]; rfl] at hge heq_iff
  simp only [f, Complex.ofReal_re, Multiset.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, sub_nonpos] at hge heq_iff; exact ⟨hge, heq_iff⟩

/-- **Energy lower bound**: $2 c_2 / n \le E(D_S)$. -/
theorem energy_ge_two_mul_twoCycleCount_div [Fintype V] (D : Digraph V) :
    2 * (twoCycleCount D : ℝ) / (Fintype.card V : ℝ) ≤ energy D := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [Fintype.card_eq_zero, Nat.cast_zero, div_zero]; exact energy_nonneg D
  · have h := (energy_ge_two_mul_spectralRadius_sub D).1
    have hρ := spectralRadius_ge_twoCycleCount_add_loopCount_div D
    linarith [show 2 * (((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card V : ℝ) -
      (D.loopCount : ℝ) / (Fintype.card V : ℝ)) =
      2 * (twoCycleCount D : ℝ) / (Fintype.card V : ℝ) by ring]

/-- **Repaired energy lower-bound equality characterization** on a nonempty finite vertex set. -/
theorem energy_eq_two_mul_twoCycleCount_div_iff [Fintype V] [Nonempty V] (D : Digraph V) :
    energy D = 2 * (twoCycleCount D : ℝ) / (Fintype.card V : ℝ) ↔
      spectralRadius D = ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ∧
      ∀ z ∈ (eigenvaluesC D).erase (spectralRadius D : ℂ),
        z.re ≤ (D.loopCount : ℝ) / (Fintype.card V : ℝ) := by
  obtain ⟨hE_ge, hE_eq_iff⟩ := energy_ge_two_mul_spectralRadius_sub D
  have hρ_ge := spectralRadius_ge_twoCycleCount_add_loopCount_div D
  have hsplit : 2 * (((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card V : ℝ) -
      (D.loopCount : ℝ) / (Fintype.card V : ℝ)) =
      2 * (twoCycleCount D : ℝ) / (Fintype.card V : ℝ) := by ring
  exact ⟨fun hEq ↦ ⟨by linarith, hE_eq_iff.mp (by linarith)⟩, fun ⟨_, h⟩ ↦ by
    linarith [hE_eq_iff.mpr h]⟩

/-- **Repaired bidegreed energy equality characterization**. -/
theorem energy_eq_two_mul_twoCycleCount_div_iff_bidegreed [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V) [DecidableRel D.toSimpleGraphStrict.Adj] :
    energy D = 2 * (twoCycleCount D : ℝ) / (Fintype.card V : ℝ) ↔
      (∃ r : ℕ,
        (r : ℝ) = ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ∧
        cycleArcSubdigraph D = toDigraphWithLoops D.toSimpleGraphStrict (selfLoopSet D : Set V) ∧
        IsSelfLoopBidegreed D.toSimpleGraphStrict (selfLoopSet D) r (r + 1) ∧
        ∀ v : V, selfLoopDegree D.toSimpleGraphStrict (selfLoopSet D) v =
          if v ∈ selfLoopSet D then r + 1 else r) ∧
      ∀ z ∈ (eigenvaluesC D).erase (spectralRadius D : ℂ),
        z.re ≤ (D.loopCount : ℝ) / (Fintype.card V : ℝ) := by
  rw [energy_eq_two_mul_twoCycleCount_div_iff,
    spectralRadius_eq_twoCycleCount_add_loopCount_div_iff]

private lemma loopless_reg_bidegreed_eigen {W : Type*} [Fintype W] [DecidableEq W]
    (hn : 0 < Fintype.card W) (G : SimpleGraph W) [DecidableRel G.Adj] {r : ℕ}
    (hdegG : ∀ v : W, G.degree v = r)
    {P Q : Matrix W W ℂ} {d : W → ℂ} (hQP : Q * P = 1)
    (hAP : (toDigraphWithLoops G ∅).adjMatrix ℂ * P = P * Matrix.diagonal d) :
    let D := toDigraphWithLoops G ∅
    cycleArcSubdigraph D = toDigraphWithLoops G (selfLoopSet D : Set W) ∧
      (r : ℝ) = ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card W : ℝ) ∧
      IsSelfLoopBidegreed G (selfLoopSet D) r (r + 1) ∧
      (∀ v : W, selfLoopDegree G (selfLoopSet D) v =
        if v ∈ selfLoopSet D then r + 1 else r) ∧
      twoCycleCount D = r * Fintype.card W ∧ eigenvaluesC D = Multiset.map d Finset.univ.val := by
  intro D; have hS := selfLoopSet_toDigraphWithLoops_empty G
  have hσ := loopCount_toDigraphWithLoops_empty G
  have hreg := (isRegularOfDegree_toDigraphWithLoops_empty_iff G r).mpr hdegG
  have hc2 : twoCycleCount D = r * Fintype.card W := by
    have h1 := nonLoopArcCount_add_loopCount_eq_arcCount D
    rwa [hσ, add_zero, ← (twoCycleCount_eq_nonLoopArcCount_iff_isSymmetric D).mpr
      (isSymmetric_toDigraphWithLoops G ∅), hreg.arcCount_eq, mul_comm] at h1
  have hcyc : cycleArcSubdigraph D = toDigraphWithLoops G (selfLoopSet D : Set W) := by
    rw [hS, Finset.coe_empty,
      cycleArcSubdigraph_eq_self_of_isSymmetric (isSymmetric_toDigraphWithLoops G ∅)]
  have hdeg (v : W) : selfLoopDegree G (selfLoopSet D) v =
      if v ∈ selfLoopSet D then r + 1 else r := by rw [hS]; simp [hdegG v]
  have hPQ : P * Q = 1 := (Matrix.mul_eq_one_comm_of_equiv (.refl _)).mp hQP
  have hQAP : Q * D.adjMatrix ℂ * P = Matrix.diagonal d := by
    rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  have hcp : (D.adjMatrix ℂ).charpoly = (Matrix.diagonal d).charpoly := by
    rw [← hQAP, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have heig : eigenvaluesC D = Multiset.map d Finset.univ.val := by
    rw [eigenvaluesC_def, hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  refine ⟨hcyc, ?_, isSelfLoopBidegreed_iff.mpr fun v ↦ by rw [hdeg v, hS]; simp, hdeg, hc2, heig⟩
  rw [hc2, hσ]; push_cast
  field_simp [(Nat.cast_pos.mpr hn : (0 : ℝ) < Fintype.card W).ne']; ring

/-- Disconnected counterexample on `Fin 2 ⊕ Fin 2` ($2 \overleftrightarrow{K_2}$): $E = 4 \neq 2$.
-/
theorem counterexample_disconnected_bidegreed_energy_ne :
    let G : SimpleGraph (Fin 2 ⊕ Fin 2) :=
      (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    let dec : DecidableRel G.Adj := fun
      | .inl u, .inl v => decidable_of_iff ((⊤ : SimpleGraph (Fin 2)).Adj u v)
          SimpleGraph.sum_adj_inl.symm
      | .inr u, .inr v => decidable_of_iff ((⊤ : SimpleGraph (Fin 2)).Adj u v)
          SimpleGraph.sum_adj_inr.symm
      | .inl u, .inr v => isFalse (SimpleGraph.not_adj_sum_inl_inr u v)
      | .inr u, .inl v => isFalse fun h ↦ SimpleGraph.not_adj_sum_inl_inr v u h.symm
    let D := toDigraphWithLoops G ∅
    cycleArcSubdigraph D = toDigraphWithLoops G (selfLoopSet D : Set (Fin 2 ⊕ Fin 2)) ∧
      (1 : ℝ) = ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) /
        (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) ∧
      @IsSelfLoopBidegreed (Fin 2 ⊕ Fin 2) _ _ G dec (selfLoopSet D) 1 2 ∧
      (∀ v : Fin 2 ⊕ Fin 2,
        @selfLoopDegree (Fin 2 ⊕ Fin 2) _ _ G dec (selfLoopSet D) v =
          if v ∈ selfLoopSet D then 2 else 1) ∧
      energy D = 4 ∧
      energy D ≠ 2 * (twoCycleCount D : ℝ) / (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) := by
  intro G dec D
  let P₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, -1]]
  let P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks P₂ 0 0 P₂
  let Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := (2⁻¹ : ℂ) • Pᵀ
  let d : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, -1] ![1, -1]
  have hQP : Q * P = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [Q, P, P₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hAP : D.adjMatrix ℂ * P = P * Matrix.diagonal d := by classical
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [D, G, Digraph.adjMatrix_apply, toDigraphWithLoops_adj, P, P₂, d,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  obtain ⟨hcyc, hr, hbi, hdeg, hc2, heig⟩ :=
    @loopless_reg_bidegreed_eigen (Fin 2 ⊕ Fin 2) _ _ (by simp) G dec 1 (fun v ↦ by
      rw [← SimpleGraph.ncard_neighborSet]
      rcases v with x | x
      · rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
          SimpleGraph.ncard_neighborSet]; simp
      · rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
          SimpleGraph.ncard_neighborSet]; simp)
      P Q d hQP hAP
  have hE : energy D = 4 := by
    rw [energy_def, heig, loopCount_toDigraphWithLoops_empty, Multiset.map_map]
    simp only [Nat.cast_zero, zero_div, sub_zero, Function.comp_apply]
    change (∑ v : Fin 2 ⊕ Fin 2, |(d v).re|) = 4
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [d]
  exact ⟨hcyc, by exact_mod_cast hr, hbi, hdeg, hE,
    by rw [hE, hc2, Fintype.card_sum, Fintype.card_fin]; norm_num⟩

/-- Connected counterexample on `Fin 6` ($\overleftrightarrow{C_6}$): $E = 8 \neq 4$. -/
theorem counterexample_connected_bidegreed_energy_ne :
    let G := SimpleGraph.cycleGraph 6
    let D := toDigraphWithLoops G ∅
    G.Connected ∧
      cycleArcSubdigraph D =
        toDigraphWithLoops G (selfLoopSet D : Set (Fin 6)) ∧
      (2 : ℝ) = ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card (Fin 6) : ℝ) ∧
      IsSelfLoopBidegreed G (selfLoopSet D) 2 3 ∧
      (∀ v : Fin 6, selfLoopDegree G (selfLoopSet D) v =
        if v ∈ selfLoopSet D then 3 else 2) ∧
      energy D = 8 ∧ energy D ≠ 2 * (twoCycleCount D : ℝ) / (Fintype.card (Fin 6) : ℝ) := by
  intro G D
  let P : Matrix (Fin 6) (Fin 6) ℂ :=
    (Matrix.of ![![1, 1, 1, 1, 1, 1], ![1, 1, 0, -1, -1, 0], ![1, -1, -2, -1, 1, 2],
      ![1, -1, 0, 1, -1, 0], ![1, 1, -2, 1, 1, -2], ![1, -1, 1, -1, 1, -1]])ᵀ
  let Q : Matrix (Fin 6) (Fin 6) ℂ :=
    Matrix.diagonal ![(6⁻¹ : ℂ), 4⁻¹, 12⁻¹, 4⁻¹, 12⁻¹, 6⁻¹] * Pᵀ
  let d : Fin 6 → ℂ := ![2, 1, 1, -1, -1, -2]
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Q, P, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_six]
  have hadj (i j : Fin 6) : (SimpleGraph.cycleGraph 6).Adj i j ↔
      ((i : ℕ) + 1) % 6 = j ∨ ((j : ℕ) + 1) % 6 = i := by revert i j; decide
  have hAP : D.adjMatrix ℂ * P = P * Matrix.diagonal d := by classical
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [D, G, Digraph.adjMatrix_apply,
      toDigraphWithLoops_adj, hadj, P, d, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_six]
  have hdegG (v : Fin 6) : G.degree v = 2 :=
    SimpleGraph.cycleGraph_degree_three_le (n := 3)
  obtain ⟨hcyc, hr, hbi, hdeg, hc2, heig⟩ :=
    loopless_reg_bidegreed_eigen (by simp) G hdegG hQP hAP
  have hE : energy D = 8 := by
    rw [energy_def, heig, loopCount_toDigraphWithLoops_empty]; norm_num [Fin.univ_val_map, d]
  exact ⟨SimpleGraph.connected_cycleGraph_add_one (n := 5), hcyc, by exact_mod_cast hr, hbi, hdeg,
    hE, by rw [hE, hc2, Fintype.card_fin]; norm_num⟩

/-! ### 4. Canonical Extremal Families Attaining $E(D_S) = 2 c_2 / n$ -/

private lemma energy_toDigraphWithLoops_univ_eq_empty [Fintype V] (G : SimpleGraph V) :
    energy (toDigraphWithLoops G Set.univ) = energy (toDigraphWithLoops G ∅) := by
  rw [energy_eq_looplessEnergy_of_zero_or_full _
      (Or.inr (loopCount_toDigraphWithLoops_univ G)),
    energy_eq_looplessEnergy_of_zero_or_full _
      (Or.inl (loopCount_toDigraphWithLoops_empty G)),
    looplessEnergy_def, looplessEnergy_def, loopless_toDigraphWithLoops,
    loopless_toDigraphWithLoops]
private lemma inner_toLp_eq_dotProduct [Fintype V] (x y : EuclideanSpace ℝ V) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by simp [PiLp.inner_apply, dotProduct, mul_comm]
private lemma energy_toDigraphWithLoops_empty_of_quad_nonpos [Fintype V] (G : SimpleGraph V)
    (r : ℕ) (hreg : (toDigraphWithLoops G ∅).IsRegularOfDegree r)
    (hquad : ∀ v : V → ℝ, (∑ u : V, v u = 0) →
      v ⬝ᵥ ((toDigraphWithLoops G ∅).adjMatrix ℝ *ᵥ v) ≤ 0) :
    energy (toDigraphWithLoops G ∅) =
      2 * (twoCycleCount (toDigraphWithLoops G ∅) : ℝ) / (Fintype.card V : ℝ) := by classical
  set D := toDigraphWithLoops G ∅
  rcases isEmpty_or_nonempty V with _ | _
  · have h0 : eigenvaluesC D = 0 := Multiset.card_eq_zero.mp (by simp)
    simp [energy_def, h0, Fintype.card_eq_zero]
  · have hσ : D.loopCount = 0 := loopCount_toDigraphWithLoops_empty G
    have hsymm_D : D.IsSymmetric := isSymmetric_toDigraphWithLoops G ∅
    have hc2_arc : twoCycleCount D = D.arcCount := by
      rw [(twoCycleCount_eq_nonLoopArcCount_iff_isSymmetric D).mpr hsymm_D]
      have h := nonLoopArcCount_add_loopCount_eq_arcCount D; omega
    have hρ_eq : spectralRadius D =
        ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card V : ℝ) := by
      rw [spectralRadius_eq_of_isRegularOfDegree hreg, hσ, hc2_arc, hreg.arcCount_eq]; push_cast
      field_simp [(Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card V).ne']; ring
    rw [energy_eq_two_mul_twoCycleCount_div_iff]; refine ⟨hρ_eq, ?_⟩; set A := D.adjMatrix ℝ
    have hA : A.IsHermitian :=
      isHermitian_of_isSymm_real (isSymm_adjMatrix_of_isSymmetric hsymm_D)
    have hroots : eigenvaluesC D =
        Multiset.map (Complex.ofReal ∘ hA.eigenvalues) Finset.univ.val := by
      have hmap : A.map (algebraMap ℝ ℂ) = D.adjMatrix ℂ :=
        D.map_adjMatrix (algebraMap ℝ ℂ) (map_zero _) (map_one _)
      have hp : (D.adjMatrix ℂ).charpoly = ∏ i : V, (X - C (hA.eigenvalues i : ℂ)) := by
        rw [← hmap, Matrix.charpoly_map, hA.charpoly_eq, ← Polynomial.coe_mapRingHom, map_prod]
        exact Finset.prod_congr rfl fun i _ ↦ by simp
      rw [eigenvaluesC_def, hp, Polynomial.roots_prod] <;>
        simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    rw [hσ, Nat.cast_zero, zero_div]; set b := hA.eigenvectorBasis
    have hdot (i : V) : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
      rw [← inner_toLp_eq_dotProduct, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    have hsum_ne (i : V) (hi : 0 < hA.eigenvalues i) : ∑ u : V, (b i).ofLp u ≠ 0 := fun hs0 ↦ by
      have hq := hquad (b i).ofLp hs0
      rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hdot i, mul_one] at hq
      linarith
    have huniq : ∀ {i₁ i₂ : V}, 0 < hA.eigenvalues i₁ → 0 < hA.eigenvalues i₂ → i₁ = i₂ := by
      intro i₁ i₂ h1 h2; by_contra hne
      set w₁ : V → ℝ := (b i₁).ofLp; set w₂ : V → ℝ := (b i₂).ofLp
      set s₁ : ℝ := ∑ u : V, w₁ u; set s₂ : ℝ := ∑ u : V, w₂ u; set v : V → ℝ := s₂ • w₁ - s₁ • w₂
      have hv_sum : ∑ u : V, v u = 0 := by
        simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, s₁, s₂]; ring
      have hw11 : w₁ ⬝ᵥ w₁ = 1 := hdot i₁; have hw22 : w₂ ⬝ᵥ w₂ = 1 := hdot i₂
      have hw12 : w₁ ⬝ᵥ w₂ = 0 := by
        have ho : ⟪b i₁, b i₂⟫_ℝ = 0 := b.orthonormal.2 hne; rwa [inner_toLp_eq_dotProduct] at ho
      have hw21 : w₂ ⬝ᵥ w₁ = 0 := by rw [dotProduct_comm, hw12]
      have hq := hquad v hv_sum
      have hAw₁ : A *ᵥ w₁ = hA.eigenvalues i₁ • w₁ := hA.mulVec_eigenvectorBasis i₁
      have hAw₂ : A *ᵥ w₂ = hA.eigenvalues i₂ • w₂ := hA.mulVec_eigenvectorBasis i₂
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, hAw₁, hAw₂, sub_dotProduct,
        dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hw11, hw22, hw12, hw21,
        mul_one, mul_zero, sub_zero, zero_sub] at hq
      nlinarith [sq_pos_of_ne_zero (hsum_ne i₁ h1), sq_nonneg s₂]
    obtain ⟨i₀, -, hi₀_eq⟩ := Multiset.mem_map.mp (hroots ▸ spectralRadius_mem_eigenvaluesC D)
    have hval : Finset.univ.val = i₀ ::ₘ (Finset.univ.erase i₀).val := by
      rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ_val i₀)]
    rw [show (eigenvaluesC D).erase (spectralRadius D : ℂ) =
        Multiset.map (Complex.ofReal ∘ hA.eigenvalues) (Finset.univ.erase i₀).val by
      rw [hroots, ← hi₀_eq, hval, Multiset.map_cons, Multiset.erase_cons_head]]
    intro z hz; obtain ⟨i, hi_mem, rfl⟩ := Multiset.mem_map.mp hz
    simp only [Function.comp_apply, Complex.ofReal_re]; by_contra hgt
    have hi_pos : 0 < hA.eigenvalues i := not_le.mp hgt
    have hi₀_pos : 0 < hA.eigenvalues i₀ := hi_pos.trans_le <| by
      rw [Complex.ofReal_injective hi₀_eq]
      have hle := norm_le_spectralRadius_of_mem_eigenvaluesC
        (hroots ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
      rw [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] at hle
      exact (le_abs_self _).trans hle
    exact (Finset.mem_erase.mp hi_mem).1 (huniq hi_pos hi₀_pos)
private lemma quad_nonpos_of_completeMultipartite_proj {α : Type*} [Fintype V] [Finite α]
    (G : SimpleGraph V) (π : V → α) (hG : ∀ p q : V, G.Adj p q ↔ π p ≠ π q)
    (v : V → ℝ) (hv : ∑ p : V, v p = 0) :
    v ⬝ᵥ ((toDigraphWithLoops G ∅).adjMatrix ℝ *ᵥ v) ≤ 0 := by classical
  cases nonempty_fintype α
  have hentry (p q : V) : (toDigraphWithLoops G ∅).adjMatrix ℝ p q =
      1 - if π p = π q then 1 else 0 := by
    rw [Digraph.adjMatrix_apply, toDigraphWithLoops_adj, hG]; by_cases h : π p = π q <;> simp [h]
  have h1 : v ⬝ᵥ ((toDigraphWithLoops G ∅).adjMatrix ℝ *ᵥ v) =
      (∑ p : V, v p) ^ 2 - ∑ i : α, (∑ p : V with π p = i, v p) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, hentry, Finset.mul_sum]
    have hsplit : (∑ p : V, ∑ q : V, v p * ((1 - if π p = π q then (1 : ℝ) else 0) * v q)) =
        (∑ p : V, ∑ q : V, v p * v q) - ∑ p : V, ∑ q : V, if π p = π q then v p * v q else 0 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
    rw [hsplit]; congr 1
    · rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
    · rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : π q = i
      · simp [hq]
      · simp [hq, Ne.symm hq]
  rw [h1, hv, zero_pow two_ne_zero, zero_sub, neg_nonpos]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Extremal energy equality for $\overleftrightarrow{K_{a \times b}}$**. -/
theorem energy_toDigraphWithLoops_completeEquipartiteGraph_empty (a b : ℕ) :
    let D := toDigraphWithLoops (SimpleGraph.completeEquipartiteGraph a b) ∅
    energy D = 2 * (twoCycleCount D : ℝ) / (Fintype.card (Fin a × Fin b) : ℝ) := by classical
  refine energy_toDigraphWithLoops_empty_of_quad_nonpos
    (SimpleGraph.completeEquipartiteGraph a b) ((a - 1) * b) ?_ fun v hv ↦
    quad_nonpos_of_completeMultipartite_proj _ Prod.fst
      (fun _ _ ↦ SimpleGraph.completeEquipartiteGraph_adj) v hv
  rw [isRegularOfDegree_toDigraphWithLoops_empty_iff]
  intro v; simp [SimpleGraph.degree_completeEquipartiteGraph]

/-- **Extremal energy equality for $\overleftrightarrow{K_n}$**. -/
theorem energy_toDigraphWithLoops_top_empty [Fintype V] :
    let D := toDigraphWithLoops (⊤ : SimpleGraph V) ∅
    energy D = 2 * (twoCycleCount D : ℝ) / (Fintype.card V : ℝ) := by classical
  refine energy_toDigraphWithLoops_empty_of_quad_nonpos (⊤ : SimpleGraph V)
    (Fintype.card V - 1) ?_ fun v hv ↦
    quad_nonpos_of_completeMultipartite_proj _ id SimpleGraph.top_adj v hv
  rw [isRegularOfDegree_toDigraphWithLoops_empty_iff]; intro v; simp

/-- **Extremal energy equality for $\widetilde{K}_{a \times b}$**. -/
theorem energy_toDigraphWithLoops_completeEquipartiteGraph_univ (a b : ℕ) :
    let D := toDigraphWithLoops (SimpleGraph.completeEquipartiteGraph a b) Set.univ
    energy D = 2 * (twoCycleCount D : ℝ) / (Fintype.card (Fin a × Fin b) : ℝ) := by classical
  dsimp only; rw [energy_toDigraphWithLoops_univ_eq_empty, twoCycleCount_toDigraphWithLoops,
    ← twoCycleCount_toDigraphWithLoops _ ∅]
  exact energy_toDigraphWithLoops_completeEquipartiteGraph_empty a b

/-- **Extremal energy equality for $\widetilde{K_n}$**. -/
theorem energy_toDigraphWithLoops_top_univ [Fintype V] :
    let D := toDigraphWithLoops (⊤ : SimpleGraph V) Set.univ
    energy D = 2 * (twoCycleCount D : ℝ) / (Fintype.card V : ℝ) := by classical
  dsimp only; rw [energy_toDigraphWithLoops_univ_eq_empty, twoCycleCount_toDigraphWithLoops,
    ← twoCycleCount_toDigraphWithLoops _ ∅]
  exact energy_toDigraphWithLoops_top_empty

/-- Parameter identification `(n / (n - ρ)) × (n - ρ)` for `completeEquipartiteGraph a b`. -/
theorem parameters_completeEquipartiteGraph_empty {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let D := toDigraphWithLoops (SimpleGraph.completeEquipartiteGraph a b) ∅
    let n : ℝ := Fintype.card (Fin a × Fin b); let ρ : ℝ := spectralRadius D
    ρ = (twoCycleCount D : ℝ) / n ∧ n - ρ = b ∧ n / (n - ρ) = a := by classical
  intro D n ρ; have _ : Nonempty (Fin a × Fin b) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hreg : D.IsRegularOfDegree ((a - 1) * b) :=
    (isRegularOfDegree_toDigraphWithLoops_empty_iff _ _).mpr fun _ ↦ by
      simp [SimpleGraph.degree_completeEquipartiteGraph]
  have hn : n = (a : ℝ) * b := by simp [n]
  have hρ : ρ = ((a - 1 : ℕ) : ℝ) * b := by
    simpa [ρ] using spectralRadius_eq_of_isRegularOfDegree hreg
  have ha_sub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by simp [Nat.cast_sub ha]
  have hb_ne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hc2 : (twoCycleCount D : ℝ) = n * ρ := by
    have h1 := nonLoopArcCount_add_loopCount_eq_arcCount D
    rw [loopCount_toDigraphWithLoops_empty, add_zero,
      ← (twoCycleCount_eq_nonLoopArcCount_iff_isSymmetric D).mpr
        (isSymmetric_toDigraphWithLoops _ ∅), hreg.arcCount_eq] at h1
    rw [h1, Nat.cast_mul, Nat.cast_mul, hρ]
  have hsub : n - ρ = b := by rw [hn, hρ, ha_sub]; ring
  exact ⟨by rw [hc2, mul_div_cancel_left₀ _ (by rw [hn]; positivity)], hsub,
    by rw [hsub, hn, mul_div_cancel_right₀ _ hb_ne]⟩

/-! ### 5. Spectral Radius Upper Bound and Sharpness -/

private lemma multiset_sq_sum_le_card_mul_sum_sq (t : Multiset ℝ) :
    t.sum ^ 2 ≤ (t.card : ℝ) * (t.map (· ^ 2)).sum := by
  rcases Nat.eq_zero_or_pos t.card with h0 | hpos
  · rw [Multiset.card_eq_zero.mp h0]; simp
  · have hc_pos : (0 : ℝ) < t.card := Nat.cast_pos.mpr hpos; set μ : ℝ := t.sum / (t.card : ℝ)
    have hnn : 0 ≤ (t.map fun x ↦ (x - μ) ^ 2).sum := Multiset.sum_nonneg fun y hy ↦ by
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hy; exact sq_nonneg _
    have hexp (M : Multiset ℝ) : (M.map fun x ↦ (x - μ) ^ 2).sum =
        (M.map (· ^ 2)).sum - 2 * μ * M.sum + (M.card : ℝ) * μ ^ 2 :=
      Multiset.induction_on M (by simp) fun _ _ ih ↦ by simp [ih]; ring
    rw [hexp t] at hnn
    have halg : (t.card : ℝ) * ((t.map (· ^ 2)).sum - 2 * μ * t.sum + (t.card : ℝ) * μ ^ 2) =
        (t.card : ℝ) * (t.map (· ^ 2)).sum - t.sum ^ 2 := by
      dsimp [μ]; field_simp [hc_pos.ne']; ring
    nlinarith

/-- **Spectral radius upper bound** for digraphs with self-loops of order $n \ge 2$. -/
theorem spectralRadius_le_upper_bound [Fintype V] (D : Digraph V) (hn : 2 ≤ Fintype.card V) :
    spectralRadius D ≤ (D.loopCount : ℝ) / (Fintype.card V : ℝ) +
      Real.sqrt ((D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 -
        (D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ) + ((Fintype.card V : ℝ) - 1) *
          ((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) + 2 * (D.loopCount : ℝ)) /
          (2 * (Fintype.card V : ℝ))) := by classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set n : ℝ := (Fintype.card V : ℝ); set m : ℝ := (nonLoopArcCount D : ℝ)
  set c₂ : ℝ := (twoCycleCount D : ℝ); set σ : ℝ := (D.loopCount : ℝ)
  set ρ : ℝ := spectralRadius D; have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  set E : Multiset ℂ := (eigenvaluesC D).erase (ρ : ℂ)
  have hcons : (ρ : ℂ) ::ₘ E = eigenvaluesC D :=
    Multiset.cons_erase (spectralRadius_mem_eigenvaluesC D)
  have hcardE : (E.card : ℝ) = n - 1 := by
    have hc := congrArg Multiset.card hcons; rw [Multiset.card_cons, card_eigenvaluesC] at hc
    rw [show E.card = Fintype.card V - 1 by omega]
    simp [n, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
  have hsum_re : (E.map Complex.re).sum = -(ρ - σ) := by
    have h1 := sum_re_eigenvaluesC_eq_loopCount D
    rw [← hcons, Multiset.map_cons, Multiset.sum_cons, Complex.ofReal_re] at h1; linarith
  have hcs : (ρ - σ) ^ 2 ≤ (n - 1) * (E.map fun z : ℂ ↦ z.re ^ 2).sum := by
    have h := multiset_sq_sum_le_card_mul_sum_sq (E.map Complex.re)
    rwa [Multiset.card_map, hcardE, hsum_re, neg_sq, Multiset.map_map] at h
  have hre2 := sum_re_sq_le D
  rw [← hcons, Multiset.map_cons, Multiset.sum_cons, Complex.ofReal_re] at hre2
  have hquad : 2 * n * ρ ^ 2 - 4 * σ * ρ + 2 * σ ^ 2 - (n - 1) * (m + c₂ + 2 * σ) ≤ 0 := by
    have h1 : (1 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    nlinarith [hcs, hre2]
  set Δ : ℝ := σ ^ 2 / n ^ 2 - σ ^ 2 / n + (n - 1) * (m + c₂ + 2 * σ) / (2 * n)
  have hsq_le : (ρ - σ / n) ^ 2 ≤ Δ := by
    have hid : 2 * n ^ 2 * ((ρ - σ / n) ^ 2 - Δ) =
        n * (2 * n * ρ ^ 2 - 4 * σ * ρ + 2 * σ ^ 2 - (n - 1) * (m + c₂ + 2 * σ)) := by
      dsimp [Δ]; field_simp [hn_pos.ne']; ring
    linarith [nonpos_of_mul_nonpos_right (hid ▸ mul_nonpos_of_nonneg_of_nonpos hn_pos.le hquad)
      (by positivity : 0 < 2 * n ^ 2)]
  linarith [(le_abs_self (ρ - σ / n)).trans
    ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt hsq_le)]

private lemma top_arc_and_twoCycle [Fintype V] (S : Set V) :
    nonLoopArcCount (toDigraphWithLoops (⊤ : SimpleGraph V) S) =
      Fintype.card V * (Fintype.card V - 1) ∧
    twoCycleCount (toDigraphWithLoops (⊤ : SimpleGraph V) S) =
      Fintype.card V * (Fintype.card V - 1) := by classical
  have hreg : (toDigraphWithLoops (⊤ : SimpleGraph V) ∅).IsRegularOfDegree (Fintype.card V - 1) :=
    (isRegularOfDegree_toDigraphWithLoops_empty_iff _ _).mpr fun _ ↦ by simp
  have hm0 : nonLoopArcCount (toDigraphWithLoops (⊤ : SimpleGraph V) ∅) =
      Fintype.card V * (Fintype.card V - 1) := by
    have h := nonLoopArcCount_add_loopCount_eq_arcCount
      (toDigraphWithLoops (⊤ : SimpleGraph V) ∅)
    rwa [loopCount_toDigraphWithLoops_empty, add_zero, hreg.arcCount_eq] at h
  have hm : nonLoopArcCount (toDigraphWithLoops (⊤ : SimpleGraph V) S) =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [nonLoopArcCount_toDigraphWithLoops, ← nonLoopArcCount_toDigraphWithLoops _ ∅, hm0]
  exact ⟨hm, ((twoCycleCount_eq_nonLoopArcCount_iff_isSymmetric _).mpr
    (isSymmetric_toDigraphWithLoops _ _)).trans hm⟩

/-- Equality in the spectral radius upper bound on $\overleftrightarrow{K_n}$ ($n \ge 2$). -/
theorem spectralRadius_toDigraphWithLoops_top_empty_eq_upper_bound [Fintype V]
    (hn : 2 ≤ Fintype.card V) :
    let D := toDigraphWithLoops (⊤ : SimpleGraph V) ∅
    spectralRadius D = (D.loopCount : ℝ) / (Fintype.card V : ℝ) +
      Real.sqrt ((D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 -
        (D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ) + ((Fintype.card V : ℝ) - 1) *
          ((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) + 2 * (D.loopCount : ℝ)) /
          (2 * (Fintype.card V : ℝ))) := by classical
  intro D; have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hreg : D.IsRegularOfDegree (Fintype.card V - 1) :=
    (isRegularOfDegree_toDigraphWithLoops_empty_iff _ _).mpr fun _ ↦ by simp
  have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ); have hn_pos : 0 < n := by linarith
  have hsub : ((Fintype.card V - 1 : ℕ) : ℝ) = n - 1 := by
    simp [n, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
  rw [spectralRadius_eq_of_isRegularOfDegree hreg, hsub, loopCount_toDigraphWithLoops_empty,
    (top_arc_and_twoCycle ∅).1, (top_arc_and_twoCycle ∅).2]; push_cast; rw [hsub]
  rw [show (0 : ℝ) ^ 2 / n ^ 2 - 0 ^ 2 / n +
      (n - 1) * (n * (n - 1) + n * (n - 1) + 2 * 0) / (2 * n) = (n - 1) ^ 2 by
      field_simp [hn_pos.ne']; ring, Real.sqrt_sq (by linarith : 0 ≤ n - 1)]; ring

/-- Equality in the spectral radius upper bound on $\widetilde{K_n}$ ($n \ge 2$). -/
theorem spectralRadius_toDigraphWithLoops_top_univ_eq_upper_bound [Fintype V]
    (hn : 2 ≤ Fintype.card V) :
    let D := toDigraphWithLoops (⊤ : SimpleGraph V) Set.univ
    spectralRadius D = (D.loopCount : ℝ) / (Fintype.card V : ℝ) +
      Real.sqrt ((D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 -
        (D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ) + ((Fintype.card V : ℝ) - 1) *
          ((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) + 2 * (D.loopCount : ℝ)) /
          (2 * (Fintype.card V : ℝ))) := by classical
  intro D; have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hD_top : D = (⊤ : Digraph V) := by
    ext u v; simp only [D, toDigraphWithLoops_adj, SimpleGraph.top_adj, Set.mem_univ, and_true]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ne_or_eq u v⟩
  have hreg : D.IsRegularOfDegree (Fintype.card V) := hD_top ▸ Digraph.isRegularOfDegree_top
  have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ); have hn_pos : 0 < n := by linarith
  have hsub : ((Fintype.card V - 1 : ℕ) : ℝ) = n - 1 := by
    simp [n, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
  rw [spectralRadius_eq_of_isRegularOfDegree hreg, loopCount_toDigraphWithLoops_univ,
    (top_arc_and_twoCycle Set.univ).1, (top_arc_and_twoCycle Set.univ).2]; push_cast; rw [hsub]
  rw [div_self hn_pos.ne', show n ^ 2 / n ^ 2 - n ^ 2 / n +
      (n - 1) * (n * (n - 1) + n * (n - 1) + 2 * n) / (2 * n) = (n - 1) ^ 2 by
      field_simp [hn_pos.ne']; ring, Real.sqrt_sq (by linarith : 0 ≤ n - 1)]; ring

end Papers.arxiv_2508_07004

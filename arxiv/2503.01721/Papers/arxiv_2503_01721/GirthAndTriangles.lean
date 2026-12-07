module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Lorenz, Marc Christian Zimmermann,
   "Diameter and Girth of Representation Graphs of Quadratic Forms", arXiv:2503.01721v1,
   https://arxiv.org/abs/2503.01721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2503_01721.StructureAndHyperbolic

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basis

/-!
# Girth and Triangles in Representation Graphs of Quadratic Forms

Formalization of Section 4.1 and Proposition 4.3 & Lemma 4.4 (Section 4.2) of Nico Lorenz and
Marc Christian Zimmermann, *Diameter and Girth of Representation Graphs of Quadratic Forms*
(`arXiv:2503.01721v1`).

## Main declarations

* `repGraph_isTriangle_at_zero_iff`, `egirth_repGraph_eq_three_iff`,
  `egirth_eq_three_iff_not_cliqueFree`: triangle and clique girth-`3` characterizations.
* `isTriangle_zero_iff_totallyIsotropic`, `exists_spanning_triangle_iff`,
  `exists_triangle_in_span_iff`, `equivalent_binaryQuadForm_weightedSumSquares_three`:
  Lemma 4.1 (`lem:triangle`) and its `char(F) ≠ 2` remark (`main.tex:941–962`).
* `egirth_repGraph_zero_of_finite`, `egirth_repGraph_dim_one_of_finite`,
  `egirth_repGraph_dim_two_of_finite`, `egirth_repGraph_dim_ge_three_of_finite`,
  `egirth_repGraph_table_of_finite`: Theorem 4.2 (`thm:girth`, Table 5).
* `triangleSpanDim`, `trianglesAtZeroOfDim`, `cCount`, `IsTrianglePairAtZero`,
  `repGraphCyclesOfLengthAtThreeZeroEquiv`, `cycleCountAt_three_zero_eq_add_cCount`,
  `three_mul_cycleCount_three_eq`, `cycleCount_three_eq_div`: Proposition 4.3.
* `totallyIsotropicSubspaces`, `tCount`, `cCount_zero_one_eq`, `cCount_zero_two_eq`: Lemma 4.4.

## Formalization Notes (`arXiv:2503.01721v1`)

1. In Lemma 4.1 (`a ≠ 0`), when `char(F) = 3` and `dim(span(v, w)) = 2`, `(0, v, -v, 0)` is a
   triangle in `W = span(v, w)` even though `q|_W` is isometric neither to `[a, a⁻¹]` nor `⟨a⟩`.
2. In Theorem 4.2 (Table 5, `a ≠ 0`, `dim(q) = 2`), the girth-`3` row holds whenever `char(F) = 3`
   (not only `F = 𝔽_3`), via `(0, v, -v, 0)`.
-/

public section

open QuadraticMap QuadraticForm SimpleGraph

namespace Papers.arxiv_2503_01721

local instance instFactPrimeTwo_GirthAndTriangles : Fact (Nat.Prime 2) := ⟨by decide⟩

/-! ### 1. Triangle, Clique, and Girth Characterizations -/

section TriangleAndGirthHelpers

/-- In any simple graph `G`, `G.egirth = 3` if and only if `G` contains a `3`-clique. -/
theorem egirth_eq_three_iff_exists_isNClique_three {V : Type*} (G : SimpleGraph V) :
    G.egirth = 3 ↔ ∃ s : Finset V, G.IsNClique 3 s := by
  rw [SimpleGraph.is3Clique_iff_exists_cycle_length_three]
  refine ⟨fun h ↦ ?_, fun ⟨u, w, hw, hlen⟩ ↦ le_antisymm
    (hw.egirth_le_length.trans_eq (by rw [hlen]; rfl)) SimpleGraph.three_le_egirth⟩
  obtain ⟨u, w, hw, hlen⟩ := SimpleGraph.exists_egirth_eq_length.mpr fun ha ↦
    (by decide : (3 : ℕ∞) ≠ ⊤) (h ▸ SimpleGraph.egirth_eq_top.mpr ha)
  rw [h] at hlen; exact ⟨u, w, hw, (Nat.cast_inj.mp hlen).symm⟩
/-- Clique-number remark (`main.tex:1024–1025`): `G.egirth = 3 ↔ ¬ G.CliqueFree 3`. -/
theorem egirth_eq_three_iff_not_cliqueFree {V : Type*} (G : SimpleGraph V) :
    G.egirth = 3 ↔ ¬ G.CliqueFree 3 := by
  rw [egirth_eq_three_iff_exists_isNClique_three, SimpleGraph.CliqueFree]; push Not; rfl
lemma isCycle_three_walk {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    (Walk.cons hxy (Walk.cons hyz (Walk.cons hzx .nil))).IsCycle := by
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, List.nodup_nil, and_true, Walk.edges_cons, Walk.edges_nil, not_or]
  refine ⟨⟨⟨hyz.ne, hxy.ne.symm⟩, hzx.ne, not_false⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hxy.ne h1; exact hzx.ne h1.symm]
  · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact hxy.ne h2.symm; exact hyz.ne h2]
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
/-- Algebraic characterization of a triangle `(0, v, w, 0)` at `0` in `repGraph q a`. -/
theorem repGraph_isTriangle_at_zero_iff (q : QuadraticForm F V) (a : F) (v w : V) :
    (v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w ∧ q v = a ∧ q w = a ∧ q (v - w) = a) ↔
      (v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w ∧ q v = a ∧ q w = a ∧ QuadraticMap.polar q v w = a) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hv ↦ and_congr_right fun hw ↦ ?_
  have hsub : q (v - w) = q v + q w - QuadraticMap.polar q v w := by
    rw [sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_neg,
      QuadraticMap.polar_neg_right, sub_eq_add_neg]
  rw [hsub, hv, hw]; exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
/-- `G_{q, a}` has girth `3` iff distinct nonzero `v, w` satisfy `q v = q w = polar q v w = a`. -/
theorem egirth_repGraph_eq_three_iff (q : QuadraticForm F V) (a : F) :
    (repGraph q a).egirth = 3 ↔
      ∃ v w : V, v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w ∧ q v = a ∧ q w = a ∧ QuadraticMap.polar q v w = a := by
  rw [egirth_eq_three_iff_exists_isNClique_three]; classical
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨v, w, hv0, hw0, hvw, hv, hw, hpol⟩ ↦ ?_⟩
  · obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    rw [repGraph_adj] at hxy hxz hyz
    refine ⟨y - x, z - x, (repGraph_isTriangle_at_zero_iff q a _ _).mp
      ⟨sub_ne_zero.mpr hxy.1.symm, sub_ne_zero.mpr hxz.1.symm, fun h ↦ hyz.1 (sub_left_inj.mp h),
       by rw [← neg_sub, QuadraticMap.map_neg]; exact hxy.2,
       by rw [← neg_sub, QuadraticMap.map_neg]; exact hxz.2,
       by rw [sub_sub_sub_cancel_right]; exact hyz.2⟩⟩
  · have htri := (repGraph_isTriangle_at_zero_iff q a v w).mpr ⟨hv0, hw0, hvw, hv, hw, hpol⟩
    exact ⟨{0, v, w}, SimpleGraph.is3Clique_iff.mpr ⟨0, v, w,
      repGraph_adj.mpr ⟨hv0.symm, by rw [zero_sub, QuadraticMap.map_neg]; exact hv⟩,
      repGraph_adj.mpr ⟨hw0.symm, by rw [zero_sub, QuadraticMap.map_neg]; exact hw⟩,
      repGraph_adj.mpr ⟨hvw, htri.2.2.2.2.2⟩, rfl⟩⟩
end TriangleAndGirthHelpers

/-! ### 2. Lemma 4.1 (`lem:triangle`) and Binary Form Equivalence Remark -/
section Lemma41
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
private lemma ringChar_eq_three_iff (K : Type*) [Field K] : ringChar K = 3 ↔ (3 : K) = 0 := by
  rw [ringChar.eq_iff]; exact ⟨fun _ ↦ CharP.cast_eq_zero K 3,
    fun h3 ↦ (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by simpa using h3)⟩
private lemma charP_two_of_two_eq_zero' {K : Type*} [Field K] (h2 : (2 : K) = 0) : CharP K 2 :=
  (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr (by simpa using h2)

/-- **Lemma 4.1 (`lem:triangle`, `a = 0` case)**: for distinct nonzero isotropic vectors `v, w`,
`(0, v, w, 0)` forms a triangle in `G_{q, 0}` iff `span(v, w)` is totally isotropic. -/
theorem isTriangle_zero_iff_totallyIsotropic {q : QuadraticForm F V} {v w : V}
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : v ≠ w) (hv : q v = 0) (hw : q w = 0) :
    q (v - w) = 0 ↔ ∀ x ∈ Submodule.span F ({v, w} : Set V), q x = 0 := by
  have hsub : q (v - w) = 0 ↔ QuadraticMap.polar q v w = 0 := by
    have h := repGraph_isTriangle_at_zero_iff q 0 v w; tauto
  rw [hsub]; refine ⟨fun hpol x hx ↦ ?_, fun htot ↦ ?_⟩
  · rcases Submodule.mem_span_pair.mp hx with ⟨r, s, rfl⟩
    simp [QuadraticMap.map_add (⇑q), q.map_smul, hv, hw,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hpol]
  · have hqadd := htot (v + w) (Submodule.add_mem _ (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp)))
    rwa [QuadraticMap.map_add (⇑q), hv, hw, zero_add, zero_add] at hqadd

/-- **Lemma 4.1 (`lem:triangle`, `a ≠ 0` spanning-triangle characterization)**: for `a ≠ 0` and
subspace `W`, a triangle `(0, x, y, 0)` spans `W` iff `q|_W ≅ [a, a⁻¹]` or
(`q|_W ≅ ⟨a⟩` and `char(F) = 3`). -/
theorem exists_spanning_triangle_iff {q : QuadraticForm F V} {a : F} (ha : a ≠ 0)
    (W : Submodule F V) :
    (∃ x y : V, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ q x = a ∧ q y = a ∧ q (x - y) = a ∧
        Submodule.span F ({x, y} : Set V) = W) ↔
      (q.restrict W).Equivalent (binaryQuadForm a a⁻¹) ∨
        ((q.restrict W).Equivalent (QuadraticMap.weightedSumSquares F ![a]) ∧ ringChar F = 3) := by
  constructor
  · rintro ⟨x, y, hx0, hy0, hxy, hqx, hqy, hqxy, hspan⟩
    have hpol : QuadraticMap.polar q x y = a :=
      ((repGraph_isTriangle_at_zero_iff q a x y).mp ⟨hx0, hy0, hxy, hqx, hqy, hqxy⟩).2.2.2.2.2
    by_cases hli : LinearIndependent F ![x, y]
    · left
      have hW_eq : Submodule.span F (Set.range (![x, y] : Fin 2 → V)) = W := by
        simpa [Matrix.range_cons, Matrix.range_empty, Set.pair_comm] using hspan
      let eW : (Fin 2 → F) ≃ₗ[F] W :=
        (Module.Basis.span hli).equivFun.symm.trans (LinearEquiv.ofEq _ _ hW_eq)
      have heW : ∀ z : Fin 2 → F, (eW z : V) = z 0 • x + z 1 • y := fun z ↦ by
        simp only [eW, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
          Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, Module.Basis.span_apply]; rfl
      refine ⟨QuadraticMap.IsometryEquiv.symm
        { toLinearEquiv :=
            { toFun := fun z ↦ eW ![z 0, a⁻¹ * z 1]
              invFun := fun u ↦ ![eW.symm u 0, a * eW.symm u 1]
              map_add' := fun _ _ ↦ by
                rw [← map_add]; congr 1; ext i; fin_cases i <;> simp [mul_add]
              map_smul' := fun _ _ ↦ by
                rw [← map_smul]; congr 1; ext i; fin_cases i <;> simp [mul_left_comm]
              left_inv := fun _ ↦ by ext i; fin_cases i <;> simp [← mul_assoc, mul_inv_cancel₀ ha]
              right_inv := fun u ↦ by
                have h : (![eW.symm u 0, a⁻¹ * (a * eW.symm u 1)] : Fin 2 → F) = eW.symm u := by
                  ext i; fin_cases i <;> simp [← mul_assoc, inv_mul_cancel₀ ha]
                simp [h] }
          map_app' := fun z ↦ by
            change q (eW ![z 0, a⁻¹ * z 1] : V) = binaryQuadForm a a⁻¹ z
            rw [heW]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              QuadraticMap.map_add (⇑q), q.map_smul, hqx, hqy, QuadraticMap.polar_smul_left,
              QuadraticMap.polar_smul_right, hpol, binaryQuadForm_apply, smul_eq_mul]
            linear_combination (z 0 * z 1 + a⁻¹ * z 1 ^ 2) * inv_mul_cancel₀ ha }⟩
    · right
      rw [Fintype.linearIndependent_iff] at hli; push Not at hli; obtain ⟨g, hgs, i₀, hi₀⟩ := hli
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hgs
      have hg1 : g 1 ≠ 0 := fun h1 ↦ by
        rw [h1, zero_smul, add_zero] at hgs
        have := (smul_eq_zero.mp hgs).resolve_right hx0; fin_cases i₀ <;> contradiction
      let lam : F := -(g 1)⁻¹ * g 0
      have hy_eq : y = lam • x := by
        calc y = (g 1)⁻¹ • (g 1 • y) := (inv_smul_smul₀ hg1 y).symm
          _ = (g 1)⁻¹ • (-(g 0 • x)) := by rw [eq_neg_of_add_eq_zero_right hgs]
          _ = lam • x := by simp [lam, smul_neg, ← mul_smul]
      have hlam_sq : lam ^ 2 = 1 := by
        rw [hy_eq, q.map_smul, hqx, smul_eq_mul, ← _root_.sq] at hqy
        exact sub_eq_zero.mp
          ((mul_eq_zero.mp (by linear_combination hqy : (lam ^ 2 - 1) * a = 0)).resolve_right ha)
      have hy_neg : y = -x := by
        rw [hy_eq, (sq_eq_one_iff.mp hlam_sq).resolve_left
          fun h1 ↦ hxy (by rw [hy_eq, h1, one_smul]), neg_one_smul]
      have hchar3 : ringChar F = 3 := by
        rw [ringChar_eq_three_iff]
        rw [hy_neg, QuadraticMap.polar_neg_right, QuadraticMap.polar_self, hqx, nsmul_eq_mul,
          Nat.cast_ofNat] at hpol
        exact (mul_eq_zero.mp (by linear_combination -hpol : (3 : F) * a = 0)).resolve_right ha
      have hW_eq : Submodule.span F (Set.range (![x] : Fin 1 → V)) = W := by
        rw [Matrix.range_cons, Matrix.range_empty, ← hspan, hy_neg]
        refine le_antisymm (Submodule.span_mono (by simp)) (Submodule.span_le.mpr ?_)
        rintro z (rfl | rfl) <;> [exact Submodule.subset_span (by simp);
          exact neg_mem (Submodule.subset_span (by simp))]
      have hli1 : LinearIndependent F ![x] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        fin_cases i; simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right hx0
      let eW : (Fin 1 → F) ≃ₗ[F] W :=
        (Module.Basis.span hli1).equivFun.symm.trans (LinearEquiv.ofEq _ _ hW_eq)
      refine ⟨⟨QuadraticMap.IsometryEquiv.symm
        { toLinearEquiv := eW
          map_app' := fun z ↦ by
            have hz : (eW z : V) = z 0 • x := by
              simp [eW, Module.Basis.equivFun_symm_apply, Module.Basis.span_apply]
            change q (eW z : V) = QuadraticMap.weightedSumSquares F ![a] z
            rw [hz]; simp [q.map_smul, hqx, QuadraticMap.weightedSumSquares_apply]; ring }⟩, hchar3⟩
  · rintro (heq1 | ⟨heq2, hchar3⟩)
    · obtain ⟨iso⟩ := heq1; let x : V := (iso.symm ![1, 0] : V); let y : V := (iso.symm ![0, a] : V)
      have hinv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
      have hqx : q x = a := by
        have h : q x = binaryQuadForm a a⁻¹ ![1, 0] := iso.symm.map_app ![1, 0]; simpa using h
      have hqy : q y = a := by
        have h : q y = binaryQuadForm a a⁻¹ ![0, a] := iso.symm.map_app ![0, a]
        rw [h]; simp only [binaryQuadForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination a * hinv
      have hqxy : q (x - y) = a := by
        have hsub : (iso.symm ![1, -a] : V) = x - y := by
          rw [show (![1, -a] : Fin 2 → F) = ![1, 0] - ![0, a] by ext i; fin_cases i <;> simp,
            map_sub]; rfl
        have h : q (iso.symm ![1, -a] : V) = binaryQuadForm a a⁻¹ ![1, -a] :=
          iso.symm.map_app ![1, -a]
        rw [← hsub, h]; simp only [binaryQuadForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination a * hinv
      have hspan : Submodule.span F ({x, y} : Set V) = W := by
        refine le_antisymm (Submodule.span_le.mpr ?_) fun z hz ↦ ?_
        · rintro z (rfl | rfl) <;> [exact (iso.symm ![1, 0]).2; exact (iso.symm ![0, a]).2]
        · let u : Fin 2 → F := iso ⟨z, hz⟩
          have hu_eq : u = u 0 • ![1, 0] + (u 1 * a⁻¹) • ![0, a] := by
            ext i; fin_cases i <;> simp [mul_assoc, hinv]
          have hzw : z = u 0 • x + (u 1 * a⁻¹) • y := by
            have h2 := congrArg Subtype.val ((iso.symm_apply_apply ⟨z, hz⟩).symm.trans
              ((congrArg iso.symm hu_eq).trans (by rw [map_add, map_smul, map_smul])))
            rwa [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul] at h2
          rw [hzw]; exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      exact ⟨x, y, fun h ↦ by rw [h, map_zero] at hqx; exact ha hqx.symm,
        fun h ↦ by rw [h, map_zero] at hqy; exact ha hqy.symm,
        fun h ↦ by rw [h, sub_self, map_zero] at hqxy; exact ha hqxy.symm, hqx, hqy, hqxy, hspan⟩
    · obtain ⟨iso⟩ := heq2; have h3 : (3 : F) = 0 := (ringChar_eq_three_iff F).mp hchar3
      have h2ne : (2 : F) ≠ 0 := fun h2 ↦ one_ne_zero (by linear_combination h3 - h2 : (1 : F) = 0)
      let x : V := (iso.symm ![1] : V)
      have hqx : q x = a := by
        have h : q x = QuadraticMap.weightedSumSquares F ![a] ![1] := iso.symm.map_app ![1]
        simpa [QuadraticMap.weightedSumSquares_apply] using h
      have hx0 : x ≠ 0 := fun h ↦ by rw [h, map_zero] at hqx; exact ha hqx.symm
      have hne : x ≠ -x := fun h ↦ hx0 ((smul_eq_zero.mp
        (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h : (2 : F) • x = 0)).resolve_left h2ne)
      have hspan : Submodule.span F ({x, -x} : Set V) = W := by
        refine le_antisymm (Submodule.span_le.mpr ?_) fun z hz ↦ ?_
        · rintro z (rfl | rfl) <;> [exact (iso.symm ![1]).2; exact neg_mem (iso.symm ![1]).2]
        · have hu_eq : iso ⟨z, hz⟩ = (iso ⟨z, hz⟩ 0) • ![1] := by ext i; fin_cases i; simp
          have hzw : z = (iso ⟨z, hz⟩ 0) • x := by
            have h2 := congrArg Subtype.val
              ((iso.symm_apply_apply ⟨z, hz⟩).symm.trans (by rw [hu_eq, map_smul]))
            rwa [Submodule.coe_smul] at h2
          rw [hzw]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      exact ⟨x, -x, hx0, neg_ne_zero.mpr hx0, hne, hqx, by simpa using hqx,
        by rw [sub_neg_eq_add, ← two_smul F, q.map_smul, hqx, smul_eq_mul]
           linear_combination a * h3, hspan⟩

/-- **Lemma 4.1 (`lem:triangle`, `a ≠ 0` arbitrary triangle in `W`, repaired for `char(F) = 3`)**:
for `a ≠ 0`, `q v = a`, and `W = span(v, w)`, there is a triangle in `G_{q, a}` with vertices in `W`
iff `q|_W ≅ [a, a⁻¹]` or `char(F) = 3`. -/
theorem exists_triangle_in_span_iff {q : QuadraticForm F V} {a : F} (ha : a ≠ 0)
    {v : V} (hv : q v = a) (w : V) :
    let W := Submodule.span F ({v, w} : Set V); (∃ x y z : V, x ∈ W ∧ y ∈ W ∧ z ∈ W ∧
        (repGraph q a).Adj x y ∧ (repGraph q a).Adj y z ∧ (repGraph q a).Adj z x) ↔
      (q.restrict W).Equivalent (binaryQuadForm a a⁻¹) ∨ ringChar F = 3 := by
  intro W; have hW_fin : FiniteDimensional F W :=
    FiniteDimensional.span_of_finite F (Set.toFinite ({v, w} : Set V))
  have hW_le2 : Module.finrank F W ≤ 2 :=
    (finrank_span_le_ncard _ (Set.toFinite _)).trans (by simpa using Set.ncard_insert_le v {w})
  constructor
  · rintro ⟨x, y, z, hxW, hyW, hzW, hxy, hyz, hzx⟩
    rw [repGraph_adj] at hxy hyz hzx; let U := Submodule.span F ({y - x, z - x} : Set V)
    have hUW : U ≤ W := Submodule.span_le.mpr
      (by rintro t (rfl | rfl) <;> exact Submodule.sub_mem W ‹_› hxW)
    rcases (exists_spanning_triangle_iff ha U).mp
        ⟨y - x, z - x, sub_ne_zero.mpr hxy.1.symm, sub_ne_zero.mpr hzx.1,
         fun h ↦ hyz.1 (sub_left_inj.mp h),
         by rw [← neg_sub, QuadraticMap.map_neg]; exact hxy.2, hzx.2,
         by rw [sub_sub_sub_cancel_right]; exact hyz.2, rfl⟩ with heqU | ⟨_, hchar3⟩
    · left
      have hU_dim : Module.finrank F U = 2 := by
        obtain ⟨e⟩ := heqU; exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun F)
      have hUW_eq : U = W := Submodule.eq_of_le_of_finrank_eq hUW
        (hU_dim.trans (le_antisymm hW_le2 (hU_dim ▸ Submodule.finrank_mono hUW)).symm)
      exact QuadraticMap.Equivalent.trans
        ⟨({ toLinearEquiv := LinearEquiv.ofEq W U hUW_eq.symm,
            map_app' := fun _ ↦ rfl } : QuadraticMap.IsometryEquiv _ _)⟩ heqU
    · exact Or.inr hchar3
  · rintro (heq | hchar3)
    · obtain ⟨x, y, hx0, hy0, hxy, hqx, hqy, hqxy, hspan⟩ :=
        (exists_spanning_triangle_iff ha W).mpr (Or.inl heq)
      refine ⟨0, x, y, zero_mem W, hspan ▸ Submodule.subset_span (by simp),
        hspan ▸ Submodule.subset_span (by simp),
        repGraph_adj.mpr ⟨hx0.symm, by rw [zero_sub, QuadraticMap.map_neg]; exact hqx⟩,
        repGraph_adj.mpr ⟨hxy, hqxy⟩,
        repGraph_adj.mpr ⟨hy0, by rw [sub_zero]; exact hqy⟩⟩
    · have h3 : (3 : F) = 0 := (ringChar_eq_three_iff F).mp hchar3
      have h2ne : (2 : F) ≠ 0 := fun h2 ↦ one_ne_zero (by linear_combination h3 - h2 : (1 : F) = 0)
      have hv0 : v ≠ 0 := fun h ↦ by rw [h, map_zero] at hv; exact ha hv.symm
      have hvW : v ∈ W := Submodule.subset_span (by simp)
      refine ⟨0, v, -v, zero_mem W, hvW, neg_mem hvW,
        repGraph_adj.mpr ⟨hv0.symm, by rw [zero_sub, QuadraticMap.map_neg]; exact hv⟩,
        repGraph_adj.mpr ⟨fun h ↦ hv0 ((smul_eq_zero.mp
          (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left h2ne),
          by rw [sub_neg_eq_add, ← two_smul F, q.map_smul, hv, smul_eq_mul]
             linear_combination a * h3⟩,
        repGraph_adj.mpr ⟨neg_ne_zero.mpr hv0, by rw [sub_zero, QuadraticMap.map_neg]; exact hv⟩⟩

/-- **Remark (`main.tex:962`)**: when `2` is invertible and `a ≠ 0`, `[a, a⁻¹] ≅ ⟨a, 3a⟩`. -/
theorem equivalent_binaryQuadForm_weightedSumSquares_three [Invertible (2 : F)]
    {a : F} (ha : a ≠ 0) :
    (binaryQuadForm a a⁻¹).Equivalent (QuadraticMap.weightedSumSquares F ![a, 3 * a]) := by
  have h2a : (2 : F) * a ≠ 0 := mul_ne_zero (Invertible.ne_zero 2) ha
  refine ⟨QuadraticMap.IsometryEquiv.symm
    { toLinearEquiv :=
        { toFun := fun y ↦ ![y 0 - y 1, 2 * a * y 1]
          invFun := fun x ↦ ![x 0 + (2 * a)⁻¹ * x 1, (2 * a)⁻¹ * x 1]
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> (simp; ring)
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> (simp [smul_eq_mul]; ring)
          left_inv := fun y ↦ by
            ext i; fin_cases i
            · change (y 0 - y 1) + (2 * a)⁻¹ * (2 * a * y 1) = y 0
              rw [inv_mul_cancel_left₀ h2a, sub_add_cancel]
            · change (2 * a)⁻¹ * (2 * a * y 1) = y 1; rw [inv_mul_cancel_left₀ h2a]
          right_inv := fun x ↦ by
            ext i; fin_cases i
            · change (x 0 + (2 * a)⁻¹ * x 1) - (2 * a)⁻¹ * x 1 = x 0; rw [add_sub_cancel_right]
            · change (2 * a) * ((2 * a)⁻¹ * x 1) = x 1; rw [mul_inv_cancel_left₀ h2a] }
      map_app' := fun y ↦ by
        simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, binaryQuadForm_apply]
        linear_combination 4 * a * y 1 ^ 2 * inv_mul_cancel₀ ha }⟩

end Lemma41

/-! ### 3. Theorem 4.2 (`thm:girth`, Table 5): Girth of Representation Graphs over Finite Fields -/

section Theorem42Girth

private lemma four_le_egirth_of_ne_three {V : Type*} {G : SimpleGraph V} (hne : G.egirth ≠ 3) :
    (4 : ℕ∞) ≤ G.egirth := by
  cases hG : G.egirth with
  | top => exact le_top
  | coe n =>
    have h3 : 3 ≤ n := Nat.cast_le.mp (hG ▸ SimpleGraph.three_le_egirth)
    have hn3 : n ≠ 3 := fun h ↦ hne (hG.trans (congrArg Nat.cast h))
    exact Nat.cast_le.mpr (show 4 ≤ n by omega)
private lemma isCycle_four_walk {V : Type*} {G : SimpleGraph V} {x y z w : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w) (hwx : G.Adj w x)
    (hxz : x ≠ z) (hyw : y ≠ w) :
    (Walk.cons hxy (Walk.cons hyz (Walk.cons hzw (Walk.cons hwx .nil)))).IsCycle := by
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, List.nodup_nil, and_true, Walk.edges_cons, Walk.edges_nil, not_or]
  refine ⟨⟨⟨hyz.ne, hyw, hxy.ne.symm⟩, ⟨hzw.ne, hxz.symm⟩, hwx.ne, not_false⟩,
    fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hxy.ne h1; exact hxz h1]
  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hxz h1; exact hwx.ne.symm h1]
  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hwx.ne.symm h1; exact hyw h2]
private lemma egirth_repGraph_hyperbolicPlane₂_zero_zmod_two :
    (repGraph (hyperbolicPlane₂ (ZMod 2)) 0).egirth = 4 := by
  set q := hyperbolicPlane₂ (ZMod 2)
  have hno_tri : ∀ u v : Fin 2 → ZMod 2,
      u ≠ 0 → v ≠ 0 → u ≠ v → q u = 0 → q v = 0 → QuadraticMap.polar q u v ≠ 0 := by decide
  refine le_antisymm (by simpa using
    (isCycle_four_walk (G := repGraph q 0) (x := 0) (y := ![1, 0]) (z := ![1, 1]) (w := ![0, 1])
      (repGraph_adj.mpr ⟨by decide, by decide⟩) (repGraph_adj.mpr ⟨by decide, by decide⟩)
      (repGraph_adj.mpr ⟨by decide, by decide⟩) (repGraph_adj.mpr ⟨by decide, by decide⟩)
      (by decide) (by decide)).egirth_le_length) (four_le_egirth_of_ne_three fun h3 ↦ ?_)
  obtain ⟨u, v, hu0, hv0, huv, hqu, hqv, hpol⟩ := (egirth_repGraph_eq_three_iff q 0).mp h3
  exact hno_tri u v hu0 hv0 huv hqu hqv hpol
private lemma egirth_repGraph_prod_hyperbolicPlane₂_binaryOneOne_zero_zmod_two :
    (repGraph ((hyperbolicPlane₂ (ZMod 2)).prod (binaryQuadForm (1 : ZMod 2) 1)) 0).egirth = 4 := by
  set q := (hyperbolicPlane₂ (ZMod 2)).prod (binaryQuadForm (1 : ZMod 2) 1)
  have hno_tri_fin4 : ∀ u v : Fin 4 → ZMod 2, u ≠ 0 → v ≠ 0 → u ≠ v →
      u 0 * u 1 + (u 2 * u 2 + u 2 * u 3 + u 3 * u 3) = 0 →
      v 0 * v 1 + (v 2 * v 2 + v 2 * v 3 + v 3 * v 3) = 0 →
      (u 0 - v 0) * (u 1 - v 1) + ((u 2 - v 2) * (u 2 - v 2) +
        (u 2 - v 2) * (u 3 - v 3) + (u 3 - v 3) * (u 3 - v 3)) ≠ 0 := by decide
  let toFin4 : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) → Fin 4 → ZMod 2 :=
    fun p ↦ ![p.1 0, p.1 1, p.2 0, p.2 1]
  have htoFin4_inj : Function.Injective toFin4 := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (funext fun i ↦ by fin_cases i <;> [exact congrFun h 0; exact congrFun h 1])
      (funext fun i ↦ by fin_cases i <;> [exact congrFun h 2; exact congrFun h 3])
  refine le_antisymm (by simpa using
    (isCycle_four_walk (G := repGraph q 0)
      (x := (0, 0)) (y := (![1, 0], 0)) (z := (![1, 1], 0)) (w := (![0, 1], 0))
      (repGraph_adj.mpr ⟨by decide, by decide⟩) (repGraph_adj.mpr ⟨by decide, by decide⟩)
      (repGraph_adj.mpr ⟨by decide, by decide⟩) (repGraph_adj.mpr ⟨by decide, by decide⟩)
      (by decide) (by decide)).egirth_le_length) (four_le_egirth_of_ne_three fun h3 ↦ ?_)
  obtain ⟨u, v, hu0, hv0, huv, hqu, hqv, hpol⟩ := (egirth_repGraph_eq_three_iff q 0).mp h3
  have htri := (repGraph_isTriangle_at_zero_iff q 0 u v).mpr ⟨hu0, hv0, huv, hqu, hqv, hpol⟩
  simp only [q, QuadraticMap.prod_apply, hyperbolicPlane₂_apply, binaryQuadForm_apply,
    one_mul, _root_.sq] at hqu hqv htri
  exact hno_tri_fin4 (toFin4 u) (toFin4 v) (fun h ↦ hu0 (htoFin4_inj (h.trans (by decide))))
    (fun h ↦ hv0 (htoFin4_inj (h.trans (by decide))))
    (fun h ↦ huv (htoFin4_inj h)) hqu hqv htri.2.2.2.2.2
private lemma egirth_repGraph_hyperbolicPlane₂_one_zmod_two :
    (repGraph (hyperbolicPlane₂ (ZMod 2)) 1).egirth = ⊤ := by
  rw [SimpleGraph.egirth_eq_top]; intro x c hc
  have hadj : ∀ u v : Fin 2 → ZMod 2,
      (repGraph (hyperbolicPlane₂ (ZMod 2)) 1).Adj u v → v = u + ![1, 1] := by
    have hdec : ∀ u v : Fin 2 → ZMod 2,
        u ≠ v → (u 0 - v 0) * (u 1 - v 1) = 1 → v = u + ![1, 1] := by decide
    intro u v h; rw [repGraph_adj, hyperbolicPlane₂_apply] at h; exact hdec u v h.1 h.2
  have hlen := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ y _ h01 c1 => cases c1 with
    | nil => simp at hlen
    | @cons _ z _ h12 c2 =>
      have hzx : z = x := by
        rw [hadj y z h12, hadj x y h01, add_assoc,
          (by decide : (![1, 1] : Fin 2 → ZMod 2) + ![1, 1] = 0), add_zero]
      have hed := hc.edges_nodup
      simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hed
      exact hed.1 (Or.inl (by rw [hzx, Sym2.eq_swap]))
private def fin2RingAddEquiv {F K : Type*} [Field F] [Field K] (e : F ≃+* K) :
    (Fin 2 → F) ≃+ (Fin 2 → K) where
  toFun x i := e (x i); invFun y i := e.symm (y i)
  left_inv x := funext fun i ↦ e.symm_apply_apply (x i)
  right_inv y := funext fun i ↦ e.apply_symm_apply (y i)
  map_add' x y := funext fun i ↦ map_add e (x i) (y i)
private def repGraphIso_ringEquiv_hyperbolicPlane₂ {F K : Type*} [Field F] [Field K]
    (e : F ≃+* K) (a : F) :
    repGraph (hyperbolicPlane₂ F) a ≃g repGraph (hyperbolicPlane₂ K) (e a) := by
  refine SimpleGraph.addCayleyIsoOfImageEq (fin2RingAddEquiv e) ?_
  ext y; simp only [Set.mem_image, mem_valueSet, hyperbolicPlane₂_apply, fin2RingAddEquiv,
    AddEquiv.coe_mk, Equiv.coe_fn_mk]
  refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun hy ↦ ⟨fun i ↦ e.symm (y i),
    e.injective (by simpa [map_mul] using hy), funext fun i ↦ e.apply_symm_apply (y i)⟩⟩
  rw [← hEq]; change e (x 0) * e (x 1) = e a; rw [← map_mul, hx]
private def repGraphIso_ringEquiv_prod_hyp_binaryOneOne {F K : Type*} [Field F] [Field K]
    (e : F ≃+* K) (a : F) :
    repGraph ((hyperbolicPlane₂ F).prod (binaryQuadForm (1 : F) 1)) a ≃g
      repGraph ((hyperbolicPlane₂ K).prod (binaryQuadForm (1 : K) 1)) (e a) := by
  refine SimpleGraph.addCayleyIsoOfImageEq ((fin2RingAddEquiv e).prodCongr (fin2RingAddEquiv e)) ?_
  ext ⟨y₁, y₂⟩; simp only [Set.mem_image, mem_valueSet, QuadraticMap.prod_apply,
    hyperbolicPlane₂_apply, binaryQuadForm_apply, one_mul, fin2RingAddEquiv]
  refine ⟨fun ⟨⟨x₁, x₂⟩, hx, hEq⟩ ↦ ?_, fun hy ↦
    ⟨(fun i ↦ e.symm (y₁ i), fun i ↦ e.symm (y₂ i)),
     e.injective (by simpa [map_add, map_mul, map_pow] using hy),
     Prod.ext (funext fun i ↦ e.apply_symm_apply _) (funext fun i ↦ e.apply_symm_apply _)⟩⟩
  rw [(Prod.mk.inj hEq).1.symm, (Prod.mk.inj hEq).2.symm]
  simpa [map_add, map_mul, map_pow] using congrArg e hx
private lemma exists_two_isotropic_iteratedHyperbolic {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k) :
    ∃ u₁ u₂ : Fin k → (Fin 2 → F), u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₁ ≠ u₂ ∧
      iteratedHyperbolic F k u₁ = 0 ∧ iteratedHyperbolic F k u₂ = 0 ∧
      QuadraticMap.polar (iteratedHyperbolic F k) u₁ u₂ = 0 := by
  let u₁ : Fin k → (Fin 2 → F) := Pi.single ⟨0, by omega⟩ ![1, 0]
  let u₂ : Fin k → (Fin 2 → F) := Pi.single ⟨1, by omega⟩ ![1, 0]
  refine ⟨u₁, u₂,
    fun h ↦ by have := congrFun (congrFun h ⟨0, by omega⟩) 0; simp [u₁] at this,
    fun h ↦ by have := congrFun (congrFun h ⟨1, by omega⟩) 0; simp [u₂] at this,
    fun h ↦ by have := congrFun (congrFun h ⟨0, by omega⟩) 0; simp [u₁, u₂] at this,
    by rw [iteratedHyperbolic_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
         by_cases hi : i = ⟨0, by omega⟩ <;> simp [u₁, hi],
    by rw [iteratedHyperbolic_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
         by_cases hi : i = ⟨1, by omega⟩ <;> simp [u₂, hi],
    by rw [polar_iteratedHyperbolic]; exact Finset.sum_eq_zero fun i _ ↦ by
         by_cases hi : i = ⟨0, by omega⟩ <;> simp [u₁, u₂, hi]⟩
private lemma exists_triangle_prod_binaryQuadForm {F W : Type*} [Field F] [AddCommGroup W]
    [Module F W] {a : F} (ha : a ≠ 0) (R : QuadraticForm F W) :
    ∃ v w : (Fin 2 → F) × W, v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w ∧
      ((binaryQuadForm a a⁻¹).prod R) v = a ∧
      ((binaryQuadForm a a⁻¹).prod R) w = a ∧
      QuadraticMap.polar ((binaryQuadForm a a⁻¹).prod R) v w = a := by
  refine ⟨(![1, 0], 0), (![0, a], 0),
    fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 0),
    fun h ↦ ha (congrFun (congrArg Prod.fst h) 1),
    fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 0),
    by simp [QuadraticMap.prod_apply], ?_, by simp [QuadraticMap.polar_prod]⟩
  simp only [QuadraticMap.prod_apply, map_zero, add_zero, binaryQuadForm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination a * inv_mul_cancel₀ ha
private lemma linearIndependent_pair_of_not_mem_span {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {v w : V} (hv0 : v ≠ 0) (hw : w ∉ Submodule.span F ({v} : Set V)) :
    LinearIndependent F ![v, w] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra hg1_ne; apply hw; refine Submodule.mem_span_singleton.mpr ⟨-(g 1)⁻¹ * g 0, ?_⟩
    calc (-(g 1)⁻¹ * g 0) • v = (g 1)⁻¹ • (-(g 0 • v)) := by
          rw [neg_mul, neg_smul, smul_neg, mul_smul]
      _ = (g 1)⁻¹ • (g 1 • w) := by rw [← eq_neg_of_add_eq_zero_right hg]
      _ = w := inv_smul_smul₀ hg1_ne w
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero] at hg; exact (smul_eq_zero.mp hg).resolve_right hv0
  intro i; fin_cases i <;> assumption
private lemma egirth_repGraph_le_four_of_linearIndependent {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {q : QuadraticForm F V} {a : F} {v w : V}
    (hv : q v = a) (hw : q w = a) (hli : LinearIndependent F ![v, w]) :
    (repGraph q a).egirth ≤ 4 := by
  have hcoeff : ∀ c₀ c₁ : F, c₀ • v + c₁ • w = 0 → c₀ = 0 ∧ c₁ = 0 := fun c₀ c₁ hc ↦ by
    have h := Fintype.linearIndependent_iff.mp hli ![c₀, c₁] (by simpa [Fin.sum_univ_two] using hc)
    exact ⟨h 0, h 1⟩
  have hv0 : v ≠ 0 := fun h ↦ one_ne_zero (hcoeff 1 0 (by simp [h])).1
  have hw0 : w ≠ 0 := fun h ↦ one_ne_zero (hcoeff 0 1 (by simp [h])).2
  have hvpw0 : v + w ≠ 0 := fun h ↦ one_ne_zero (hcoeff 1 1 (by simp [h])).1
  have hq1 : q (v - (v + w)) = a := by
    rw [show v - (v + w) = -w by abel, QuadraticMap.map_neg]; exact hw
  have hq2 : q ((v + w) - w) = a := by rw [show (v + w) - w = v by abel]; exact hv
  exact (isCycle_four_walk
    (repGraph_adj.mpr ⟨hv0.symm, by rw [zero_sub, QuadraticMap.map_neg]; exact hv⟩)
    (repGraph_adj.mpr ⟨fun h ↦ hw0 (by simpa using congrArg (· - v) h.symm), hq1⟩)
    (repGraph_adj.mpr ⟨fun h ↦ hv0 (by simpa using congrArg (· - w) h), hq2⟩)
    (repGraph_adj.mpr ⟨hw0, by rw [sub_zero]; exact hw⟩)
    hvpw0.symm (fun h ↦ one_ne_zero (hcoeff 1 (-1) (by simp [h])).1)).egirth_le_length
private lemma transport_isotropic_pair {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {q : QuadraticForm F V} {q' : QuadraticForm F W}
    (eIso : q.IsometryEquiv q') {u₁ u₂ : W} (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0) (hu₁₂ : u₁ ≠ u₂)
    (hqu₁ : q' u₁ = 0) (hqu₂ : q' u₂ = 0) (hpol : QuadraticMap.polar q' u₁ u₂ = 0) :
    ∃ v w : V, v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w ∧ q v = 0 ∧ q w = 0 ∧ QuadraticMap.polar q v w = 0 := by
  refine ⟨eIso.symm u₁, eIso.symm u₂,
    fun h ↦ hu₁0 (eIso.symm.injective (h.trans (map_zero eIso.symm).symm)),
    fun h ↦ hu₂0 (eIso.symm.injective (h.trans (map_zero eIso.symm).symm)),
    fun h ↦ hu₁₂ (eIso.symm.injective h),
    by rw [eIso.symm.map_app]; exact hqu₁, by rw [eIso.symm.map_app]; exact hqu₂, ?_⟩
  simp only [QuadraticMap.polar]
  rw [← map_add, eIso.symm.map_app, eIso.symm.map_app, eIso.symm.map_app]; exact hpol
private lemma egirth_eq_three_of_char_three {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} {a : F} (ha : a ≠ 0) (harep : a ∈ nonzeroRepSet q)
    (hchar3 : ringChar F = 3) :
    (repGraph q a).egirth = 3 := by
  obtain ⟨v, _, hvq⟩ := mem_nonzeroRepSet.mp harep
  obtain ⟨x, y, z, _, _, _, hxy, hyz, hzx⟩ :=
    (exists_triangle_in_span_iff ha hvq v).mpr (Or.inr hchar3)
  classical
  rw [egirth_eq_three_iff_exists_isNClique_three]
  exact ⟨{x, y, z}, SimpleGraph.is3Clique_iff.mpr ⟨x, y, z, hxy, hzx.symm, hyz, rfl⟩⟩

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private lemma charP_of_natCard_eq_prime_pow {p m : ℕ} [Fact p.Prime] (hcard : Nat.card F = p ^ m) :
    CharP F p := by
  cases nonempty_fintype F
  obtain ⟨r, hcharr, n, hr_prime, hcardr⟩ := FiniteField.card' F
  have hpow_eq : r ^ (n : ℕ) = p ^ m := by rw [← hcardr, ← Nat.card_eq_fintype_card, hcard]
  have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime Fact.out).mp
    (hr_prime.dvd_of_dvd_pow (by rw [← hpow_eq]; exact dvd_pow_self r n.ne_zero))
  rwa [← hrp]

/-- **Theorem 4.2 (`thm:girth`, Table 5, `a = 0` rows)**: over a finite field `F`, for a
polar-nondegenerate isotropic quadratic form `q` (`0 ∈ D̃(q)`), `egirth(G_{q, 0}) = 4` if
`|F| = 2` and `q ≅ ℍ` or `q ≅ ℍ ⊥ [1, 1]`, and `egirth(G_{q, 0}) = 3` otherwise. -/
theorem egirth_repGraph_zero_of_finite [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (h0 : (0 : F) ∈ nonzeroRepSet q) :
    (Nat.card F = 2 ∧
        (q.Equivalent (hyperbolicPlane₂ F) ∨
          q.Equivalent ((hyperbolicPlane₂ F).prod (binaryQuadForm (1 : F) 1))) →
      (repGraph q 0).egirth = 4) ∧
    (¬ (Nat.card F = 2 ∧
        (q.Equivalent (hyperbolicPlane₂ F) ∨
          q.Equivalent ((hyperbolicPlane₂ F).prod (binaryQuadForm (1 : F) 1)))) →
      (repGraph q 0).egirth = 3) := by
  cases nonempty_fintype F
  refine ⟨?_, ?_⟩
  · rintro ⟨hcard2, hH | hH4⟩ <;>
    let e : ZMod 2 ≃+* F :=
      FiniteField.ringEquivOfCardEq (by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard2])
    · obtain ⟨iso⟩ := nonempty_repGraphIso_of_equivalent hH 0
      rw [iso.egirth_eq, ← (show repGraph (hyperbolicPlane₂ (ZMod 2)) 0 ≃g
        repGraph (hyperbolicPlane₂ F) 0 by
          simpa [map_zero] using repGraphIso_ringEquiv_hyperbolicPlane₂ e 0).egirth_eq]
      exact egirth_repGraph_hyperbolicPlane₂_zero_zmod_two
    · obtain ⟨iso⟩ := nonempty_repGraphIso_of_equivalent hH4 0
      rw [iso.egirth_eq, ← (show repGraph ((hyperbolicPlane₂ (ZMod 2)).prod (binaryQuadForm 1 1)) 0
        ≃g repGraph ((hyperbolicPlane₂ F).prod (binaryQuadForm (1 : F) 1)) 0 by
          simpa [map_zero] using repGraphIso_ringEquiv_prod_hyp_binaryOneOne e 0).egirth_eq]
      exact egirth_repGraph_prod_hyperbolicPlane₂_binaryOneOne_zero_zmod_two
  · intro hnot; by_cases hcard2 : Nat.card F = 2
    · have hnot_forms : ¬ (q.Equivalent (hyperbolicPlane₂ F) ∨
          q.Equivalent ((hyperbolicPlane₂ F).prod (binaryQuadForm (1 : F) 1))) :=
        fun h ↦ hnot ⟨hcard2, h⟩
      have hchar2 : CharP F 2 :=
        charP_of_natCard_eq_prime_pow (by simpa using hcard2 : Nat.card F = 2 ^ 1)
      have hsq2 : ∀ t : F, t ^ 2 = t := fun t ↦ by
        simpa [Nat.card_eq_fintype_card.symm.trans hcard2] using FiniteField.pow_card t
      obtain ⟨k, hk⟩ := even_finrank_of_nondegeneratePolar_of_charTwo hq
      obtain ⟨v0, hv0_ne, hv0_q⟩ := mem_nonzeroRepSet.mp h0
      have hk1 : 1 ≤ k := by
        by_contra! hk0; interval_cases k
        have _ : Subsingleton V := Module.finrank_zero_iff.mp (by omega)
        exact hv0_ne (Subsingleton.elim v0 0)
      have h1_not_as : (1 : F) ∉ (ExpChar.artinSchreierHom F 2).range := by
        rintro ⟨r, hr⟩; rw [ExpChar.artinSchreierHom_apply, hsq2 r, sub_self] at hr
        exact zero_ne_one hr
      have hcls := (classification_finite_even_dim_of_charTwo hq hk1 (by omega) h1_not_as).1
      have h1H : (iteratedHyperbolic F 1).Equivalent (hyperbolicPlane₂ F) :=
        (equivalent_iteratedHyperbolic_succ F 0).trans ⟨{
          toLinearEquiv :=
            { toFun := Prod.fst, invFun := fun x ↦ (x, 0)
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
              left_inv := fun p ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
              right_inv := fun _ ↦ rfl }
          map_app' := fun p ↦ by simp [QuadraticMap.prod_apply, iteratedHyperbolic_apply] }⟩
      rw [egirth_repGraph_eq_three_iff]
      rcases hcls with hhyp | haniso
      · have hk2 : 2 ≤ k := by
          by_contra! hlt; obtain rfl : k = 1 := by omega
          exact hnot_forms (Or.inl (hhyp.trans h1H))
        obtain ⟨iso⟩ := hhyp
        obtain ⟨u₁, u₂, hu₁0, hu₂0, hu₁₂, hqu₁, hqu₂, hpol⟩ :=
          exists_two_isotropic_iteratedHyperbolic (F := F) hk2
        exact transport_isotropic_pair iso hu₁0 hu₂0 hu₁₂ hqu₁ hqu₂ hpol
      · have hk3 : 3 ≤ k := by
          by_contra! hlt; rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
          · obtain ⟨iso⟩ := haniso; let x : Fin 2 → F := (iso v0).2
            have hx_ne : x ≠ 0 := fun h ↦ hv0_ne <| iso.injective <|
              (Prod.ext (funext fun i ↦ Fin.elim0 i) h).trans (map_zero iso).symm
            have hq0 : x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 = 0 := by
              have h := (iso.map_app v0).trans hv0_q
              simp only [evenModelCharTwoAniso_def, QuadraticMap.prod_apply,
                iteratedHyperbolic_apply] at h
              have hsum0 : ∑ i : Fin (1 - 1), (iso v0).1 i 0 * (iso v0).1 i 1 = 0 :=
                Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
              simpa [x, binaryQuadForm_apply] using
                (show (binaryQuadForm (1 : F) 1) (iso v0).2 = 0 by linear_combination h - hsum0)
            have ht01 : ∀ t : F, t = 0 ∨ t = 1 := fun t ↦
              (mul_eq_zero.mp (by linear_combination hsq2 t : t * (t - 1) = 0)).imp
                id sub_eq_zero.mp
            rcases ht01 (x 0) with h0' | h0' <;> rcases ht01 (x 1) with h1' | h1'
            · exact hx_ne (funext fun i ↦ by fin_cases i <;> assumption)
            · rw [h0', h1'] at hq0; norm_num at hq0
            · rw [h0', h1'] at hq0; norm_num at hq0
            · rw [h0', h1'] at hq0
              exact one_ne_zero (by linear_combination hq0 - (CharTwo.two_eq_zero : (2 : F) = 0))
          · exact hnot_forms (Or.inr (haniso.trans
              (Equivalent.prod h1H (QuadraticMap.Equivalent.refl _))))
        obtain ⟨iso⟩ := haniso
        obtain ⟨u₁, u₂, hu₁0, hu₂0, hu₁₂, hqu₁, hqu₂, hpol⟩ :=
          exists_two_isotropic_iteratedHyperbolic (F := F) (by omega : 2 ≤ k - 1)
        exact transport_isotropic_pair iso (u₁ := (u₁, 0)) (u₂ := (u₂, 0))
          (fun h ↦ hu₁0 (congrArg Prod.fst h)) (fun h ↦ hu₂0 (congrArg Prod.fst h))
          (fun h ↦ hu₁₂ (congrArg Prod.fst h))
          (by simpa [evenModelCharTwoAniso_def, QuadraticMap.prod_apply] using hqu₁)
          (by simpa [evenModelCharTwoAniso_def, QuadraticMap.prod_apply] using hqu₂)
          (by simpa [evenModelCharTwoAniso_def, QuadraticMap.polar_prod] using hpol)
    · obtain ⟨v, hv0, hvq⟩ := mem_nonzeroRepSet.mp h0
      have hcard3 : 3 ≤ Fintype.card F := by
        have := Fintype.one_lt_card (α := F); rw [Nat.card_eq_fintype_card] at hcard2; omega
      obtain ⟨lam, hlam0, hlam1⟩ : ∃ lam : F, lam ≠ 0 ∧ lam ≠ 1 := by
        classical
        by_contra! hall
        have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := fun x _ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hx : x = 0 <;> [exact Or.inl hx; exact Or.inr (hall x hx)]
        have := (Finset.card_le_card hsub).trans Finset.card_le_two; rw [Finset.card_univ] at this
        omega
      rw [egirth_repGraph_eq_three_iff]
      refine ⟨v, lam • v, hv0, smul_ne_zero hlam0 hv0,
        fun h ↦ hlam1 (smul_left_injective F hv0 ((one_smul F v).trans h)).symm, hvq,
        by rw [q.map_smul, hvq, smul_zero],
        by rw [QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hvq, smul_zero, smul_zero]⟩

/-- **Theorem 4.2 (`thm:girth`, Table 5, `a ≠ 0`, `dim(q) = 1` row)**: `egirth(G_{q, a}) = p`. -/
theorem egirth_repGraph_dim_one_of_finite [FiniteDimensional F V]
    {p m : ℕ} [Fact p.Prime] (hcard : Nat.card F = p ^ m)
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 1)
    {a : F} (ha : a ≠ 0) (harep : a ∈ nonzeroRepSet q) : (repGraph q a).egirth = p := by
  cases nonempty_fintype F
  have hp_prime : p.Prime := Fact.out
  have hchar : CharP F p := charP_of_natCard_eq_prime_pow hcard
  have hp_ne2 : p ≠ 2 := by
    rintro rfl; have heven := even_finrank_of_nondegeneratePolar_of_charTwo hq
    rw [hdim] at heven; exact (by decide : ¬ Even 1) heven
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  obtain ⟨v, hv0, hvq⟩ := mem_nonzeroRepSet.mp harep
  have hv_span : Submodule.span F ({v} : Set V) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv0, hdim])
  have hval : valueSet q a = {v, -v} := by
    ext x; simp only [mem_valueSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> [exact hvq; simpa using hvq]⟩
    rcases Submodule.mem_span_singleton.mp
        (hv_span ▸ Submodule.mem_top : x ∈ Submodule.span F ({v} : Set V)) with ⟨c, rfl⟩
    rw [q.map_smul, hvq, smul_eq_mul, ← _root_.sq] at hx
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination hx : (c ^ 2 - 1) * a = 0)).resolve_right ha))
      with rfl | rfl <;> [exact Or.inl (one_smul F v); exact Or.inr (neg_one_smul F v)]
  refine le_antisymm ?_ ?_
  · have hinj : Function.Injective (fun k : Fin p ↦ (k.val : F) • v) := fun k₁ k₂ h ↦ by
      have hmod := congrArg ZMod.val (ZMod.castHom_injective (R := F)
        (by simpa using smul_left_injective F hv0 h) : (k₁.val : ZMod p) = (k₂.val : ZMod p))
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.isLt,
        Nat.mod_eq_of_lt k₂.isLt, ← Fin.ext_iff] at hmod
    have hcast : ∀ i j : Fin p,
        (i.val : F) • v - (j.val : F) • v = ((i - j).val : F) • v := fun i j ↦ by
      rw [← sub_smul]; congr 1
      have := congrArg (ZMod.castHom dvd_rfl F)
        (show ((i - j).val : ZMod p) = (i.val : ZMod p) - (j.val : ZMod p) by
          have heq : ((i - j).val : ZMod p) = ((i.val + (p - j.val)) % p : ℕ) :=
            congrArg Nat.cast (by rw [Fin.val_sub, Nat.add_comm])
          rw [heq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (le_of_lt j.isLt),
            ZMod.natCast_self, zero_sub, sub_eq_add_neg])
      simpa [map_sub] using this.symm
    have hval1 : ∀ u : Fin p, (u.val : F) = 1 ↔ u.val = 1 := fun u ↦
      ⟨fun h ↦ by
        have hv' := congrArg ZMod.val (ZMod.castHom_injective (R := F) (by simpa using h) :
          (u.val : ZMod p) = ((1 : ℕ) : ZMod p))
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt u.isLt,
          Nat.mod_eq_of_lt hp_prime.one_lt] at hv', fun h ↦ by simp [h]⟩
    let emb : cycleGraph p ↪g repGraph q a :=
      { toFun := fun k ↦ (k.val : F) • v, inj' := hinj
        map_rel_iff' := fun {k₁ k₂} ↦ by
          change (repGraph q a).Adj ((k₁.val : F) • v) ((k₂.val : F) • v) ↔
            (cycleGraph p).Adj k₁ k₂
          rw [repGraph_adj]
          have hvalm1 : ((k₁ - k₂).val : F) = -1 ↔ (k₂ - k₁).val = 1 := by
            have h3 : (((k₁ - k₂).val : F) + ((k₂ - k₁).val : F)) • v = 0 := by
              rw [add_smul, ← hcast k₁ k₂, ← hcast k₂ k₁]; abel
            rw [eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h3).resolve_right hv0),
              neg_inj, hval1 (k₂ - k₁)]
          rw [hinj.ne_iff, hcast k₁ k₂, q.map_smul, hvq, smul_eq_mul, ← _root_.sq,
            SimpleGraph.cycleGraph_adj']
          have hsq_iff : ((k₁ - k₂).val : F) ^ 2 * a = a ↔
              ((k₁ - k₂).val : F) = 1 ∨ ((k₁ - k₂).val : F) = -1 := by
            rw [← sq_eq_one_iff]; exact ⟨fun h ↦ sub_eq_zero.mp
              ((mul_eq_zero.mp (by linear_combination h)).resolve_right ha),
              fun h ↦ by rw [h, one_mul]⟩
          rw [hsq_iff, hval1 (k₁ - k₂), hvalm1]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by subst heq; simp at h, h⟩⟩ }
    exact emb.isContained.egirth_le.trans_eq (SimpleGraph.egirth_cycleGraph_of_three_le hp3)
  · rw [SimpleGraph.le_egirth]; intro u w hw
    have hadj_diff : ∀ {x y : V}, (repGraph q a).Adj x y → y - x = v ∨ y - x = -v := by
      intro x y h
      have hm : y - x ∈ valueSet q a := by
        rw [mem_valueSet, ← neg_sub, QuadraticMap.map_neg]; exact (repGraph_adj.mp h).2
      rwa [hval] at hm
    have hdir : ∀ {x y : V} (P : (repGraph q a).Walk x y), P.IsTrail → ¬ P.Nil →
        ∃ d : V, (d = v ∨ d = -v) ∧ P.getVert 1 - x = d ∧ y - x = P.length • d := by
      intro x y P htr hnn
      induction P with
      | nil => exact (hnn Walk.Nil.nil).elim
      | @cons a₀ b c hab Q ih => cases Q with
        | nil => exact ⟨b - a₀, hadj_diff hab, by simp, by simp⟩
        | @cons _ e _ hbe R =>
          obtain ⟨d, hd, hfirst, htot⟩ := ih (Walk.IsTrail.of_cons htr) (by simp)
          simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hfirst
          have he_ne_a : e ≠ a₀ := fun hea ↦ by
            subst hea; have hnodup := htr.edges_nodup
            simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
            exact hnodup.1 (Or.inl Sym2.eq_swap)
          have hba_eq_d : b - a₀ = d := by
            rw [← hfirst]; rcases hadj_diff hab with h1 | h1 <;> rcases hadj_diff hbe with h2 | h2
            · exact h1.trans h2.symm
            · exact absurd (sub_eq_zero.mp (by calc e - a₀ = (e - b) + (b - a₀) := by abel
                _ = -v + v := by rw [h2, h1]
                _ = 0 := neg_add_cancel v)) he_ne_a
            · exact absurd (sub_eq_zero.mp (by calc e - a₀ = (e - b) + (b - a₀) := by abel
                _ = v + -v := by rw [h2, h1]
                _ = 0 := add_neg_cancel v)) he_ne_a
            · exact h1.trans h2.symm
          refine ⟨d, hd, by simpa using hba_eq_d, ?_⟩
          calc c - a₀ = (b - a₀) + (c - b) := by abel
            _ = d + (Walk.cons hbe R).length • d := by rw [hba_eq_d, htot]
            _ = (Walk.cons hab (Walk.cons hbe R)).length • d := by
              simp only [Walk.length_cons, add_nsmul, one_nsmul]; abel
    obtain ⟨d, hd, _, htot⟩ := hdir w hw.isTrail hw.not_nil; rw [sub_self] at htot
    have hd0 : d ≠ 0 := by rcases hd with rfl | rfl <;> [exact hv0; exact neg_ne_zero.mpr hv0]
    have hdvd : p ∣ w.length := (CharP.cast_eq_zero_iff F p w.length).mp
      ((smul_eq_zero.mp (by simpa [Nat.cast_smul_eq_nsmul] using htot.symm :
        (w.length : F) • d = 0)).resolve_right hd0)
    exact Nat.cast_le.mpr (Nat.le_of_dvd (by have := hw.three_le_length; omega) hdvd)

/-- **Theorem 4.2 (`thm:girth`, Table 5, `a ≠ 0`, `dim(q) = 2` rows)**: `egirth(G_{q, a})` is
`⊤` when `|F| = 2` and `q ≅ ℍ`, `3` when `char(F) = 3` or `q ≅ [a, a⁻¹]`, and `4` otherwise. -/
theorem egirth_repGraph_dim_two_of_finite [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2)
    {a : F} (ha : a ≠ 0) (harep : a ∈ nonzeroRepSet q) :
    (Nat.card F = 2 ∧ q.Equivalent (hyperbolicPlane₂ F) → (repGraph q a).egirth = ⊤) ∧
    (¬ (Nat.card F = 2 ∧ q.Equivalent (hyperbolicPlane₂ F)) ∧
        (ringChar F = 3 ∨ q.Equivalent (binaryQuadForm a a⁻¹)) → (repGraph q a).egirth = 3) ∧
    (¬ (Nat.card F = 2 ∧ q.Equivalent (hyperbolicPlane₂ F)) ∧
        ¬ (ringChar F = 3 ∨ q.Equivalent (binaryQuadForm a a⁻¹)) → (repGraph q a).egirth = 4) := by
  cases nonempty_fintype F
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hcard2, hH⟩
    let e : ZMod 2 ≃+* F :=
      FiniteField.ringEquivOfCardEq (by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard2])
    have ha1 : e 1 = a := by
      have hne0 : e.symm a ≠ 0 := fun h ↦ ha (e.symm.injective (h.trans (map_zero e.symm).symm))
      simpa using congrArg e ((by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hne0).symm
    obtain ⟨iso⟩ := nonempty_repGraphIso_of_equivalent hH a
    rw [iso.egirth_eq, ← (show repGraph (hyperbolicPlane₂ (ZMod 2)) 1 ≃g
      repGraph (hyperbolicPlane₂ F) a by
        simpa [ha1] using repGraphIso_ringEquiv_hyperbolicPlane₂ e 1).egirth_eq]
    exact egirth_repGraph_hyperbolicPlane₂_one_zmod_two
  · rintro ⟨_, hchar3 | heq⟩
    · exact egirth_eq_three_of_char_three ha harep hchar3
    · have htop_eq : (q.restrict (⊤ : Submodule F V)).Equivalent q :=
        ⟨({ toLinearEquiv := LinearEquiv.ofTop (⊤ : Submodule F V) rfl,
            map_app' := fun _ ↦ rfl } : QuadraticMap.IsometryEquiv _ _)⟩
      obtain ⟨x, y, hx0, hy0, hxy, hqx, hqy, hqxy, _⟩ :=
        (exists_spanning_triangle_iff ha ⊤).mpr (Or.inl (htop_eq.trans heq))
      rw [egirth_repGraph_eq_three_iff]
      exact ⟨x, y, (repGraph_isTriangle_at_zero_iff q a x y).mp ⟨hx0, hy0, hxy, hqx, hqy, hqxy⟩⟩
  · rintro ⟨hnot1, hnot2⟩
    have hchar_ne3 : ringChar F ≠ 3 := fun h ↦ hnot2 (Or.inl h)
    have hnot_bin : ¬ q.Equivalent (binaryQuadForm a a⁻¹) := fun h ↦ hnot2 (Or.inr h)
    have hf2 : 2 ≤ Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have hva3 : 3 ≤ Nat.card (valueSet q a) := by
      rcases (binary_dichotomy_and_isRound_of_finite hq hdim).1 with haniso | hhyp
      · rw [(natCard_valueSet_anisotropic_dim_two hq haniso hdim).2 a ha]; omega
      · have hcard_ne2 : Nat.card F ≠ 2 := fun h ↦ hnot1 ⟨h, hhyp⟩
        have hcard_ne3 : Nat.card F ≠ 3 := fun h ↦ hchar_ne3 <| by
          have := charP_of_natCard_eq_prime_pow (F := F) (p := 3) (m := 1) (by simpa using h)
          exact ringChar.eq F 3
        rw [natCard_valueSet_eq_of_equivalent hhyp a, (natCard_valueSet_hyperbolicPlane₂ F).2 a ha]
        omega
    obtain ⟨v, hv0, hvq⟩ := mem_nonzeroRepSet.mp harep
    have hfinV : Finite V := Module.finite_of_finite F
    cases nonempty_fintype V; classical
    let S : Finset V := Finset.univ.filter fun x : V ↦ q x = a
    have hScard : 3 ≤ S.card := by
      have : Nat.card (valueSet q a) = S.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
      omega
    obtain ⟨w, hwS, hw_not_pair⟩ : ∃ w ∈ S, w ∉ ({v, -v} : Finset V) := by
      by_contra! hall; have := (Finset.card_le_card hall).trans Finset.card_le_two; omega
    have hwq : q w = a := (Finset.mem_filter.mp hwS).2
    have hw_not_span : w ∉ Submodule.span F ({v} : Set V) := fun hmem ↦ by
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
      rw [q.map_smul, hvq, smul_eq_mul, ← _root_.sq] at hwq
      apply hw_not_pair; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp
        ((mul_eq_zero.mp (by linear_combination hwq : (c ^ 2 - 1) * a = 0)).resolve_right ha))
        with rfl | rfl <;> [exact Or.inl (one_smul F v); exact Or.inr (neg_one_smul F v)]
    refine le_antisymm (egirth_repGraph_le_four_of_linearIndependent hvq hwq
        (linearIndependent_pair_of_not_mem_span hv0 hw_not_span))
      (four_le_egirth_of_ne_three fun h3 ↦ ?_)
    obtain ⟨x, y, hx0, hy0, hxy, hqx, hqy, hpol⟩ := (egirth_repGraph_eq_three_iff q a).mp h3
    have htri := (repGraph_isTriangle_at_zero_iff q a x y).mpr ⟨hx0, hy0, hxy, hqx, hqy, hpol⟩
    let W := Submodule.span F ({x, y} : Set V)
    have heqW : (q.restrict W).Equivalent (binaryQuadForm a a⁻¹) :=
      ((exists_triangle_in_span_iff ha hqx y).mp
        ⟨0, x, y, zero_mem W, Submodule.subset_span (by simp), Submodule.subset_span (by simp),
         repGraph_adj.mpr ⟨hx0.symm, by rw [zero_sub, QuadraticMap.map_neg]; exact hqx⟩,
         repGraph_adj.mpr ⟨hxy, htri.2.2.2.2.2⟩,
         repGraph_adj.mpr ⟨hy0, by rw [sub_zero]; exact hqy⟩⟩).resolve_right hchar_ne3
    have hW_dim : Module.finrank F W = 2 := by
      obtain ⟨eW⟩ := heqW; exact eW.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun F)
    exact hnot_bin (QuadraticMap.Equivalent.trans
      ⟨({ toLinearEquiv := (LinearEquiv.ofTop (⊤ : Submodule F V) rfl).symm.trans
            (LinearEquiv.ofEq ⊤ W (Submodule.eq_top_of_finrank_eq (hW_dim.trans hdim.symm)).symm),
          map_app' := fun _ ↦ rfl } : QuadraticMap.IsometryEquiv _ _)⟩ heqW)

/-- **Theorem 4.2 (`thm:girth`, Table 5, `a ≠ 0`, `dim(q) ≥ 3` row)**: `egirth(G_{q, a}) = 3`. -/
theorem egirth_repGraph_dim_ge_three_of_finite [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : 3 ≤ Module.finrank F V)
    {a : F} (ha : a ≠ 0) (harep : a ∈ nonzeroRepSet q) : (repGraph q a).egirth = 3 := by
  cases nonempty_fintype F
  by_cases hchar3 : ringChar F = 3
  · exact egirth_eq_three_of_char_three ha harep hchar3
  · by_cases h2 : (2 : F) ≠ 0
    · let _ : Invertible (2 : F) := invertibleOfNonzero h2
      have h3 : (3 : F) ≠ 0 := fun h ↦ hchar3 ((ringChar_eq_three_iff F).mpr h)
      have hreg : q.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp hq
      let n := Module.finrank F V; let u3 : Fˣ := Units.mk0 (3 : F) h3
      let target : TauCeti.SquareClassGroup F :=
        TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) - TauCeti.squareClass u3
      obtain ⟨uc, huc⟩ : ∃ uc : Fˣ, TauCeti.squareClass uc = target :=
        ⟨_, TauCeti.squareClass_toMul_out target⟩
      let q1 := binaryQuadForm a a⁻¹; let q2 := QuadraticMap.weightedSumSquares F ![(uc : F)]
      let q3 := QuadraticMap.weightedSumSquares F (fun _ : Fin (n - 3) ↦ (1 : F))
      let M := q1.prod (q2.prod q3)
      have hq1_eq := equivalent_binaryQuadForm_weightedSumSquares_three ha
      have hq1_nd : q1.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp
        ((Equivalent.isNondegeneratePolar_iff hq1_eq).mpr
          (isNondegeneratePolar_weightedSumSquares_two (mul_ne_zero h2 ha)
            (mul_ne_zero h2 (mul_ne_zero h3 ha))))
      have hq2_nd : q2.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp
        (isNondegeneratePolar_weightedSumSquares_one (mul_ne_zero h2 uc.ne_zero))
      have hq3_nd : q3.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp
        (isNondegeneratePolar_iff.mpr fun x hx ↦ by
          ext i; let ei : Fin (n - 3) → F := Pi.single i (1 : F)
          have hi := hx ei; dsimp only [q3] at hi
          have hsum : ∀ j : Fin (n - 3), (x + ei) j * (x + ei) j - x j * x j - ei j * ei j =
              if j = i then 2 * x i else 0 := fun j ↦ by
            by_cases hji : j = i
            · subst hji; simp [ei]; ring
            · simp [ei, hji]
          simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
            one_mul, ← Finset.sum_sub_distrib, hsum, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true] at hi
          exact (mul_eq_zero.mp hi).resolve_left h2)
      have hM_nd : M.Nondegenerate := hq1_nd.prod (hq2_nd.prod hq3_nd)
      have hM_dim : Module.finrank F ((Fin 2 → F) × ((Fin 1 → F) × (Fin (n - 3) → F))) = n := by
        simp only [Module.finrank_prod, Module.finrank_fin_fun]; omega
      have hd1 : TauCeti.RegularFormClass.discr (TauCeti.formClass q1 hq1_nd) =
          TauCeti.squareClass u3 := by
        let w2 : Fin 2 → Fˣ := ![Units.mk0 a ha, Units.mk0 (3 * a) (mul_ne_zero h3 ha)]
        have heq_w : (fun i : Fin 2 ↦ ((w2 i : Fˣ) : F)) = ![a, 3 * a] := by
          ext i; fin_cases i <;> rfl
        have hnd2' : (QuadraticMap.weightedSumSquares F
            (fun i : Fin 2 ↦ ((w2 i : Fˣ) : F))).Nondegenerate :=
          heq_w ▸ isNondegeneratePolar_iff_nondegenerate.mp
            (isNondegeneratePolar_weightedSumSquares_two (mul_ne_zero h2 ha)
              (mul_ne_zero h2 (mul_ne_zero h3 ha)))
        rw [(TauCeti.formClass_eq_iff _ hq1_nd _ hnd2').mpr (by rw [heq_w]; exact hq1_eq),
          TauCeti.discr_formClass_weightedSumSquares, Fin.prod_univ_two,
          show w2 0 * w2 1 = u3 * (Units.mk0 a ha) ^ 2 from
            Units.ext (by simp [w2, u3, _root_.sq]; ring),
          TauCeti.squareClass_mul,
          (TauCeti.squareClass_eq_zero_iff _).mpr ⟨Units.mk0 a ha, sq _⟩, add_zero]
      have hM_discr : TauCeti.RegularFormClass.discr (TauCeti.formClass M hM_nd) =
          TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) := by
        have hd2 : TauCeti.RegularFormClass.discr (TauCeti.formClass q2 hq2_nd) = target := by
          simpa [q2, huc] using discr_formClass_weightedSumSquares_one uc.ne_zero hq2_nd
        have hd3 : TauCeti.RegularFormClass.discr (TauCeti.formClass q3 hq3_nd) = 0 := by
          rw [(TauCeti.formClass_eq_iff _ hq3_nd
            (QuadraticMap.weightedSumSquares F (fun _ : Fin (n - 3) ↦ ((1 : Fˣ) : F))) hq3_nd).mpr
            (QuadraticMap.Equivalent.refl _), TauCeti.discr_formClass_weightedSumSquares]; simp
        dsimp only [M]; rw [TauCeti.formClass_prod _ hq1_nd _ (hq2_nd.prod hq3_nd),
          TauCeti.RegularFormClass.discr_add, TauCeti.formClass_prod _ hq2_nd _ hq3_nd,
          TauCeti.RegularFormClass.discr_add, hd1, hd2, hd3, add_zero, add_sub_cancel]
      obtain ⟨iso⟩ := nonempty_repGraphIso_of_equivalent
        ((QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite q hreg M hM_nd).mpr
          ⟨hM_dim.symm, hM_discr.symm⟩) a
      rw [iso.egirth_eq, egirth_repGraph_eq_three_iff]
      exact exists_triangle_prod_binaryQuadForm ha (q2.prod q3)
    · push Not at h2; have hchar2 : CharP F 2 := charP_two_of_two_eq_zero' h2
      obtain ⟨k, hk⟩ := even_finrank_of_nondegeneratePolar_of_charTwo hq
      have h4_ne : ∀ c d : F, (4 : F) * c * d ≠ 1 := fun c d ↦ by
        rw [show (4 : F) = 0 by linear_combination 2 * h2, zero_mul, zero_mul]; exact zero_ne_one
      have hB1 := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
        (isNondegeneratePolar_binaryQuadForm (h4_ne a a⁻¹))
      have hq_basis := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate hq
      obtain ⟨b, hb⟩ := QuotientAddGroup.mk'_surjective (ExpChar.artinSchreierHom F 2).range
        (QuadraticForm.arfInvariant q hq_basis -
          QuadraticForm.arfInvariant (binaryQuadForm a a⁻¹) hB1)
      let R := (binaryQuadForm (1 : F) b).prod (iteratedHyperbolic F (k - 2))
      let M := (binaryQuadForm a a⁻¹).prod R
      have hM_nd : IsNondegeneratePolar M :=
        isNondegeneratePolar_prod (isNondegeneratePolar_binaryQuadForm (h4_ne a a⁻¹))
          (isNondegeneratePolar_prod (isNondegeneratePolar_binaryQuadForm (h4_ne 1 b))
            (isNondegeneratePolar_iteratedHyperbolic F (k - 2)))
      have hM_dim : Module.finrank F ((Fin 2 → F) × ((Fin 2 → F) × (Fin (k - 2) → (Fin 2 → F)))) =
          Module.finrank F V := by
        rw [Module.finrank_prod, Module.finrank_prod,
          Module.finrank_pi_fintype (R := F) (M := fun _ : Fin (k - 2) ↦ (Fin 2 → F))]
        simp only [Module.finrank_fin_fun F, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]; omega
      have hM_arf : QuadraticForm.arfInvariant M
          (QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate hM_nd) =
          QuadraticForm.arfInvariant q hq_basis := by
        have hB2 := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
          (isNondegeneratePolar_binaryQuadForm (h4_ne 1 b))
        have hH := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
          (isNondegeneratePolar_iteratedHyperbolic F (k - 2))
        rw [QuadraticForm.arfInvariant_eq_of_isometryEquiv _ (hB1.prod (hB2.prod hH))
          (QuadraticMap.IsometryEquiv.refl M)]
        change QuadraticForm.arfInvariant ((binaryQuadForm a a⁻¹).prod R)
          (hB1.prod (hB2.prod hH)) = _
        rw [QuadraticForm.arfInvariant_prod hB1 (hB2.prod hH),
          QuadraticForm.arfInvariant_prod hB2 hH, arfInvariant_iteratedHyperbolic (k - 2) hH,
          add_zero, arfInvariant_binaryQuadForm 1 b hB2, one_mul, hb, add_sub_cancel]
      obtain ⟨iso⟩ := nonempty_repGraphIso_of_equivalent
        ((equivalent_iff_finrank_eq_and_arfInvariant_eq_of_finite_charTwo hq hM_nd).mpr
          ⟨hM_dim.symm, hM_arf.symm⟩) a
      rw [iso.egirth_eq, egirth_repGraph_eq_three_iff]
      exact exists_triangle_prod_binaryQuadForm ha R

/-- **Theorem 4.2 (`thm:girth`, Table 5 — unified statement)**: complete girth classification of
`G_{q, a}` for polar-nondegenerate `q` over a finite field `F` of cardinality `p ^ m`. -/
theorem egirth_repGraph_table_of_finite [FiniteDimensional F V]
    {p m : ℕ} [Fact p.Prime] (hcard : Nat.card F = p ^ m)
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) {a : F} (harep : a ∈ nonzeroRepSet q) :
    (a = 0 →
      (Nat.card F = 2 ∧ (q.Equivalent (hyperbolicPlane₂ F) ∨
            q.Equivalent ((hyperbolicPlane₂ F).prod (binaryQuadForm (1 : F) 1))) →
        (repGraph q a).egirth = 4) ∧
      (¬ (Nat.card F = 2 ∧ (q.Equivalent (hyperbolicPlane₂ F) ∨
            q.Equivalent ((hyperbolicPlane₂ F).prod (binaryQuadForm (1 : F) 1)))) →
        (repGraph q a).egirth = 3)) ∧
    (a ≠ 0 → Module.finrank F V = 1 → (repGraph q a).egirth = p) ∧
    (a ≠ 0 → Module.finrank F V = 2 →
      (Nat.card F = 2 ∧ q.Equivalent (hyperbolicPlane₂ F) → (repGraph q a).egirth = ⊤) ∧
      (¬ (Nat.card F = 2 ∧ q.Equivalent (hyperbolicPlane₂ F)) ∧
          (ringChar F = 3 ∨ q.Equivalent (binaryQuadForm a a⁻¹)) → (repGraph q a).egirth = 3) ∧
      (¬ (Nat.card F = 2 ∧ q.Equivalent (hyperbolicPlane₂ F)) ∧
          ¬ (ringChar F = 3 ∨ q.Equivalent (binaryQuadForm a a⁻¹)) → (repGraph q a).egirth = 4)) ∧
    (a ≠ 0 → 3 ≤ Module.finrank F V → (repGraph q a).egirth = 3) :=
  ⟨fun ha0 ↦ ha0 ▸ egirth_repGraph_zero_of_finite hq (ha0 ▸ harep),
   fun ha hdim ↦ egirth_repGraph_dim_one_of_finite hcard hq hdim ha harep,
   fun ha hdim ↦ egirth_repGraph_dim_two_of_finite hq hdim ha harep,
   fun ha hdim ↦ egirth_repGraph_dim_ge_three_of_finite hq hdim ha harep⟩

end Theorem42Girth

/-! ### 4. Section 4.2: Cycles of Length 3 (`prop:CyclesLength3`, `lem:CyclesLength3a=0`) -/

section CyclesLength3
/-- Dimension of the linear span of the vertices of an unoriented simple cycle `γ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def triangleSpanDim (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {G : SimpleGraph V} (γ : SimpleGraph.SimpleCycle G) : ℕ :=
  Module.finrank F (Submodule.span F {v : V | γ.HasVert v})
lemma triangleSpanDim_def (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {G : SimpleGraph V} (γ : SimpleGraph.SimpleCycle G) :
    triangleSpanDim F γ = Module.finrank F (Submodule.span F {v : V | γ.HasVert v}) := rfl
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
/-- Unoriented `3`-cycles through `0` in `repGraph q a` whose vertex span has dimension `k`. -/
@[nolint defsWithUnderscore]
noncomputable def trianglesAtZeroOfDim (q : QuadraticForm F V) (a : F) (k : ℕ) [Fintype V] :
    Finset (SimpleGraph.SimpleCycle (repGraph q a)) := by
  classical
  exact ((repGraph q a).cyclesOfLengthAt 3 0).filter fun γ ↦ triangleSpanDim F γ = k
lemma trianglesAtZeroOfDim_def (q : QuadraticForm F V) (a : F) (k : ℕ) [Fintype V]
    [DecidablePred fun γ : SimpleGraph.SimpleCycle (repGraph q a) ↦ triangleSpanDim F γ = k] :
    trianglesAtZeroOfDim q a k =
      ((repGraph q a).cyclesOfLengthAt 3 0).filter fun γ ↦ triangleSpanDim F γ = k := by
  unfold trianglesAtZeroOfDim; apply Finset.filter_congr_decidable
@[simp, grind =]
theorem mem_trianglesAtZeroOfDim (q : QuadraticForm F V) (a : F) (k : ℕ) [Fintype V]
    (γ : SimpleGraph.SimpleCycle (repGraph q a)) :
    γ ∈ trianglesAtZeroOfDim q a k ↔
      γ.length = 3 ∧ γ.HasVert 0 ∧ triangleSpanDim F γ = k := by
  classical
  rw [trianglesAtZeroOfDim_def, Finset.mem_filter, SimpleGraph.mem_cyclesOfLengthAt, and_assoc]
/-- `c_k`: number of unoriented `3`-cycles `(0, v, w, 0)` in `repGraph q a` with
`dim(span(v, w)) = k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cCount (q : QuadraticForm F V) (a : F) (k : ℕ) [Fintype V] : ℕ :=
  (trianglesAtZeroOfDim q a k).card
lemma cCount_def (q : QuadraticForm F V) (a : F) (k : ℕ) [Fintype V] :
    cCount q a k = (trianglesAtZeroOfDim q a k).card := rfl
/-- Predicate characterizing `2`-element sets `{v, w}` forming a triangle `(0, v, w, 0)` in
`repGraph q a`. -/
@[expose, nolint defsWithUnderscore]
def IsTrianglePairAtZero (q : QuadraticForm F V) (a : F) (p : Finset V) : Prop :=
  p.card = 2 ∧ ∀ v ∈ p, ∀ w ∈ p, v ≠ w → v ≠ 0 ∧ w ≠ 0 ∧ q v = a ∧ q w = a ∧ q (v - w) = a
lemma isTrianglePairAtZero_def (q : QuadraticForm F V) (a : F) (p : Finset V) :
    IsTrianglePairAtZero q a p ↔
      p.card = 2 ∧ ∀ v ∈ p, ∀ w ∈ p, v ≠ w → v ≠ 0 ∧ w ≠ 0 ∧ q v = a ∧ q w = a ∧ q (v - w) = a :=
  Iff.rfl
private lemma three_walk_support_props {W : Type*} {G : SimpleGraph W} {u : W} (w : G.Walk u u)
    (hlen : w.length = 3) :
    (∀ x y : W, x ∈ w.support → y ∈ w.support → x ≠ y → G.Adj x y) ∧
    (∀ x y : W, x ∈ w.support → y ∈ w.support → x ≠ y → s(x, y) ∈ w.edges) := by
  cases w with
  | nil => cases hlen
  | @cons _ _ _ h01 c1 => cases c1 with
    | nil => cases hlen
    | @cons _ _ _ h12 c2 => cases c2 with
      | nil => cases hlen
      | @cons _ _ _ h20 c3 => cases c3 with
        | nil =>
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false, Walk.edges_cons, Walk.edges_nil]
          refine ⟨fun x y hx hy hxy ↦ ?_, fun x y hx hy hxy ↦ ?_⟩
          · rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
              (try exact absurd rfl hxy) <;> (try exact h01) <;> (try exact h01.symm) <;>
              (try exact h12) <;> (try exact h12.symm) <;> (try exact h20) <;> exact h20.symm
          · rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
              (try exact absurd rfl hxy) <;> (try exact Or.inl rfl) <;>
              (try exact Or.inl Sym2.eq_swap) <;> (try exact Or.inr (Or.inl rfl)) <;>
              (try exact Or.inr (Or.inl Sym2.eq_swap)) <;>
              (try exact Or.inr (Or.inr rfl)) <;> exact Or.inr (Or.inr Sym2.eq_swap)
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega
lemma adj_of_length_three_of_hasVert {W : Type*} {G : SimpleGraph W}
    {γ : SimpleGraph.SimpleCycle G} (hlen : γ.length = 3)
    {x y : W} (hx : γ.HasVert x) (hy : γ.HasVert y) (hxy : x ≠ y) : G.Adj x y := by
  obtain ⟨u, c, _, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleGraph.SimpleCycle.length_ofWalk] at hlen
  rw [SimpleGraph.SimpleCycle.hasVert_ofWalk_iff] at hx hy
  exact (three_walk_support_props c hlen).1 x y hx hy hxy
/-- Unoriented `3`-cycle `(0, v, w, 0)` in `repGraph q a` attached to a triangle pair `{v, w}`. -/
@[nolint defsWithUnderscore]
noncomputable def cycleOfTrianglePair (q : QuadraticForm F V) (a : F) (p : Finset V)
    (hp : IsTrianglePairAtZero q a p) : SimpleGraph.SimpleCycle (repGraph q a) := by
  classical
  have hex := Finset.card_eq_two.mp hp.1
  let v := Classical.choose hex; let w := Classical.choose (Classical.choose_spec hex)
  have hvw : v ≠ w := (Classical.choose_spec (Classical.choose_spec hex)).1
  have hp_eq : p = {v, w} := (Classical.choose_spec (Classical.choose_spec hex)).2
  obtain ⟨hv0, hw0, hqv, hqw, hqvw⟩ := hp.2 v (by rw [hp_eq]; simp) w (by rw [hp_eq]; simp) hvw
  have h0v : (repGraph q a).Adj 0 v :=
    repGraph_adj.mpr ⟨hv0.symm, by rw [zero_sub, QuadraticMap.map_neg]; exact hqv⟩
  have hvw_adj : (repGraph q a).Adj v w := repGraph_adj.mpr ⟨hvw, hqvw⟩
  have hw0_adj : (repGraph q a).Adj w 0 := repGraph_adj.mpr ⟨hw0, by rw [sub_zero]; exact hqw⟩
  exact SimpleGraph.SimpleCycle.ofWalk (Walk.cons h0v (Walk.cons hvw_adj (Walk.cons hw0_adj .nil)))
    (isCycle_three_walk h0v hvw_adj hw0_adj)
private lemma setOf_hasVert_cycleOfTrianglePair (q : QuadraticForm F V) (a : F) (p : Finset V)
    (hp : IsTrianglePairAtZero q a p) :
    {x : V | (cycleOfTrianglePair q a p hp).HasVert x} = insert 0 (p : Set V) := by
  classical
  ext x; have hex := Finset.card_eq_two.mp hp.1
  have hp_eq : p = {Classical.choose hex, Classical.choose (Classical.choose_spec hex)} :=
    (Classical.choose_spec (Classical.choose_spec hex)).2
  have hmem : x = 0 ∨ x = Classical.choose hex ∨
      x = Classical.choose (Classical.choose_spec hex) ∨ x = 0 ↔ x = 0 ∨ x ∈ (p : Set V) := by
    conv_rhs => rw [hp_eq]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; tauto
  change (cycleOfTrianglePair q a p hp).HasVert x ↔ x = 0 ∨ x ∈ (p : Set V)
  rw [← hmem]; dsimp only [cycleOfTrianglePair]
  simp only [SimpleGraph.SimpleCycle.hasVert_ofWalk_iff, Walk.support_cons, Walk.support_nil,
    List.mem_cons, List.not_mem_nil, or_false]
/-- Canonical bijection between unoriented `3`-cycles through `0` in `repGraph q a` and
`2`-element sets `{v, w}` of nonzero vectors forming a triangle `(0, v, w, 0)`. -/
@[nolint defsWithUnderscore]
noncomputable def repGraphCyclesOfLengthAtThreeZeroEquiv
    (q : QuadraticForm F V) (a : F) [Fintype V] :
    ((repGraph q a).cyclesOfLengthAt 3 0) ≃ {p : Finset V // IsTrianglePairAtZero q a p} := by
  classical
  let toSet (γ : (repGraph q a).cyclesOfLengthAt 3 0) : Finset V :=
    (Finset.univ.filter γ.1.HasVert).erase 0
  have hp_toSet : ∀ γ : (repGraph q a).cyclesOfLengthAt 3 0,
      IsTrianglePairAtZero q a (toSet γ) := by
    intro γ; obtain ⟨hlen, h0⟩ := (SimpleGraph.mem_cyclesOfLengthAt (repGraph q a) 3 0 γ.1).mp γ.2
    have h0mem : (0 : V) ∈ Finset.univ.filter γ.1.HasVert :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩
    refine ⟨by simp [toSet, Finset.card_erase_of_mem h0mem, γ.1.card_filter_hasVert, hlen], ?_⟩
    intro v hv w hw hvw
    simp only [toSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
    refine ⟨hv.1, hw.1, ?_, ?_,
      (repGraph_adj.mp (adj_of_length_three_of_hasVert hlen hv.2 hw.2 hvw)).2⟩
    · have := adj_of_length_three_of_hasVert hlen h0 hv.2 hv.1.symm
      rw [repGraph_adj, zero_sub, QuadraticMap.map_neg] at this; exact this.2
    · have := adj_of_length_three_of_hasVert hlen h0 hw.2 hw.1.symm
      rw [repGraph_adj, zero_sub, QuadraticMap.map_neg] at this; exact this.2
  refine
    { toFun := fun γ ↦ ⟨toSet γ, hp_toSet γ⟩
      invFun := fun p ↦ ⟨cycleOfTrianglePair q a p.1 p.2,
        (SimpleGraph.mem_cyclesOfLengthAt _ 3 0 _).mpr
          ⟨by dsimp only [cycleOfTrianglePair]; rw [SimpleGraph.SimpleCycle.length_ofWalk]; rfl,
           by change 0 ∈ {x : V | (cycleOfTrianglePair q a p.1 p.2).HasVert x}
              rw [setOf_hasVert_cycleOfTrianglePair]; exact Set.mem_insert 0 _⟩⟩
      left_inv := fun γ ↦ by
        apply Subtype.ext
        obtain ⟨hlen, h0⟩ := (SimpleGraph.mem_cyclesOfLengthAt (repGraph q a) 3 0 γ.1).mp γ.2
        have hp_sets : ∀ x : V, (cycleOfTrianglePair q a (toSet γ) (hp_toSet γ)).HasVert x ↔
            γ.1.HasVert x := fun x ↦ by
          have hs := congrArg (x ∈ ·) (setOf_hasVert_cycleOfTrianglePair q a (toSet γ) (hp_toSet γ))
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, toSet, Finset.mem_coe,
            Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          rw [hs]; by_cases hx0 : x = 0 <;> simp [hx0, h0]
        apply SimpleGraph.SimpleCycle.ext
        refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
        · change e ∈ (cycleOfTrianglePair q a (toSet γ) (hp_toSet γ)).edges at he
          obtain ⟨_, w_walk, hcyc, heq⟩ :=
            (cycleOfTrianglePair q a (toSet γ) (hp_toSet γ)).exists_ofWalk_eq
          rw [← heq, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff w_walk hcyc] at he
          induction e using Sym2.ind with
          | _ x y =>
            have hne : x ≠ y := (repGraph q a).ne_of_adj (w_walk.adj_of_mem_edges he)
            have hxγ : γ.1.HasVert x := (hp_sets x).mp (heq ▸
              ⟨s(x, y), (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff w_walk hcyc s(x, y)).mpr he,
               Sym2.mem_mk_left x y⟩)
            have hyγ : γ.1.HasVert y := (hp_sets y).mp (heq ▸
              ⟨s(x, y), (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff w_walk hcyc s(x, y)).mpr he,
               Sym2.mem_mk_right x y⟩)
            obtain ⟨_, w', hcyc', heq'⟩ := γ.1.exists_ofWalk_eq
            rw [← heq', SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff w' hcyc']
            rw [← heq', SimpleGraph.SimpleCycle.length_ofWalk] at hlen
            rw [← heq', SimpleGraph.SimpleCycle.hasVert_ofWalk_iff] at hxγ hyγ
            exact (three_walk_support_props w' hlen).2 x y hxγ hyγ hne
        · rw [← SimpleGraph.SimpleCycle.length_def, ← SimpleGraph.SimpleCycle.length_def, hlen]
          dsimp only [cycleOfTrianglePair]; rw [SimpleGraph.SimpleCycle.length_ofWalk]; rfl
      right_inv := fun p ↦ by
        apply Subtype.ext; ext x
        simp only [toSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        change x ≠ 0 ∧ x ∈ {y : V | (cycleOfTrianglePair q a p.1 p.2).HasVert y} ↔ x ∈ p.1
        rw [setOf_hasVert_cycleOfTrianglePair, Set.mem_insert_iff, Finset.mem_coe]
        refine ⟨fun ⟨hx0, h⟩ ↦ h.elim (fun h0 ↦ absurd h0 hx0) id, fun hx ↦ ⟨?_, Or.inr hx⟩⟩
        obtain ⟨v, w, hvw, hp_eq⟩ := Finset.card_eq_two.mp p.2.1
        rw [hp_eq, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (p.2.2 x (by rw [hp_eq]; simp) w (by rw [hp_eq]; simp) hvw).1
        · exact (p.2.2 v (by rw [hp_eq]; simp) x (by rw [hp_eq]; simp) hvw).2.1 }
/-- Under `repGraphCyclesOfLengthAtThreeZeroEquiv`, `triangleSpanDim F γ` equals
`finrank F (span F (p : Set V))`. -/
theorem triangleSpanDim_eq_finrank_span_equiv (q : QuadraticForm F V) (a : F) [Fintype V]
    (γ : (repGraph q a).cyclesOfLengthAt 3 0) :
    triangleSpanDim F γ.1 =
      Module.finrank F
        (Submodule.span F ((repGraphCyclesOfLengthAtThreeZeroEquiv q a γ).1 : Set V)) := by
  rw [triangleSpanDim_def]
  have hset : Submodule.span F {x : V | γ.1.HasVert x} =
      Submodule.span F
        (insert 0 ((repGraphCyclesOfLengthAtThreeZeroEquiv q a γ).1 : Set V)) := by
    congr 1; ext x
    simp only [repGraphCyclesOfLengthAtThreeZeroEquiv, Equiv.coe_fn_mk, Finset.coe_erase,
      Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_insert_iff]
    change γ.1.HasVert x ↔ x = 0 ∨ γ.1.HasVert x ∧ x ≠ 0
    obtain ⟨_, h0⟩ := (SimpleGraph.mem_cyclesOfLengthAt (repGraph q a) 3 0 γ.1).mp γ.2
    by_cases hx0 : x = 0 <;> simp [hx0, h0]
  rw [hset, Submodule.span_insert_zero]
/-- **Proposition 4.3 (`prop:CyclesLength3`)**:
`(repGraph q a).cycleCountAt 3 0 = cCount q a 1 + cCount q a 2`. -/
theorem cycleCountAt_three_zero_eq_add_cCount (q : QuadraticForm F V) (a : F) [Fintype V] :
    (repGraph q a).cycleCountAt 3 0 = cCount q a 1 + cCount q a 2 := by
  classical
  rw [SimpleGraph.cycleCountAt_def, cCount_def, cCount_def, trianglesAtZeroOfDim_def,
    trianglesAtZeroOfDim_def,
    ← Finset.card_filter_add_card_filter_not (s := (repGraph q a).cyclesOfLengthAt 3 0)
      (fun γ : SimpleGraph.SimpleCycle (repGraph q a) ↦ triangleSpanDim F γ = 1)]
  congr 2; ext γ; simp only [Finset.mem_filter]; refine and_congr_right fun hγ ↦ ?_
  have hdim := triangleSpanDim_eq_finrank_span_equiv q a ⟨γ, hγ⟩
  have hp := (repGraphCyclesOfLengthAtThreeZeroEquiv q a ⟨γ, hγ⟩).2
  set p := (repGraphCyclesOfLengthAtThreeZeroEquiv q a ⟨γ, hγ⟩).1
  obtain ⟨v, w, hvw, hp_eq⟩ := Finset.card_eq_two.mp hp.1
  have hv0 : v ≠ 0 := (hp.2 v (by rw [hp_eq]; simp) w (by rw [hp_eq]; simp) hvw).1
  have hpos : 0 < Module.finrank F (Submodule.span F (p : Set V)) :=
    have : Nontrivial (Submodule.span F (p : Set V)) :=
      ⟨⟨⟨v, Submodule.subset_span (by rw [hp_eq]; simp)⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩
    Module.finrank_pos
  have hle2 : Module.finrank F (Submodule.span F (p : Set V)) ≤ 2 :=
    (finrank_span_le_ncard _ (Finset.finite_toSet p)).trans (by rw [Set.ncard_coe_finset, hp.1])
  rw [hdim]; omega
/-- **Proposition 4.3 (`prop:CyclesLength3`, double-counting form)**. -/
theorem three_mul_cycleCount_three_eq (q : QuadraticForm F V) (a : F) [Fintype V] :
    3 * (repGraph q a).cycleCount 3 = (cCount q a 1 + cCount q a 2) * Fintype.card V := by
  change 3 * (SimpleGraph.addCayley (valueSet q a)).cycleCount 3 = _
  rw [SimpleGraph.mul_cycleCount_addCayley, mul_comm, ← cycleCountAt_three_zero_eq_add_cCount]; rfl
/-- **Proposition 4.3 (`prop:CyclesLength3`, division form)**. -/
theorem cycleCount_three_eq_div (q : QuadraticForm F V) (a : F) [Fintype V] :
    (repGraph q a).cycleCount 3 = (cCount q a 1 + cCount q a 2) * Fintype.card V / 3 := by
  change (SimpleGraph.addCayley (valueSet q a)).cycleCount 3 = _
  rw [SimpleGraph.cycleCount_addCayley_eq_div (valueSet q a) (by decide : 0 < 3),
    ← cycleCountAt_three_zero_eq_add_cCount]; rfl
/-- Set of `i`-dimensional totally isotropic subspaces of `q`. -/
@[expose, nolint defsWithUnderscore]
def totallyIsotropicSubspaces (q : QuadraticForm F V) (i : ℕ) : Set (Submodule F V) :=
  {W | Module.finrank F W = i ∧ ∀ x ∈ W, q x = 0}
lemma totallyIsotropicSubspaces_def (q : QuadraticForm F V) (i : ℕ) :
    totallyIsotropicSubspaces q i =
      {W : Submodule F V | Module.finrank F W = i ∧ ∀ x ∈ W, q x = 0} := rfl
@[simp, grind =]
theorem mem_totallyIsotropicSubspaces (q : QuadraticForm F V) (i : ℕ) (W : Submodule F V) :
    W ∈ totallyIsotropicSubspaces q i ↔ Module.finrank F W = i ∧ ∀ x ∈ W, q x = 0 := Iff.rfl
/-- `t_i`: the number of `i`-dimensional totally isotropic subspaces of `q`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tCount (q : QuadraticForm F V) (i : ℕ) : ℕ :=
  Nat.card (totallyIsotropicSubspaces q i)
lemma tCount_def (q : QuadraticForm F V) (i : ℕ) :
    tCount q i = Nat.card (totallyIsotropicSubspaces q i) := rfl
private lemma isTrianglePairAtZero_zero_iff (q : QuadraticForm F V) (p : Finset V) :
    IsTrianglePairAtZero q 0 p ↔
      p.card = 2 ∧ (0 : V) ∉ p ∧ ∀ x ∈ Submodule.span F (p : Set V), q x = 0 := by
  classical
  refine ⟨fun ⟨hcard, hpair⟩ ↦ ?_, fun ⟨hcard, h0not, htot⟩ ↦ ⟨hcard, fun v hv w hw hvw ↦
    ⟨fun h ↦ h0not (h ▸ hv), fun h ↦ h0not (h ▸ hw), htot v (Submodule.subset_span hv),
     htot w (Submodule.subset_span hw),
     htot (v - w) (Submodule.sub_mem _ (Submodule.subset_span hv) (Submodule.subset_span hw))⟩⟩⟩
  obtain ⟨v, w, hvw, hp_eq⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨hv0, hw0, hqv, hqw, hqvw⟩ := hpair v (by rw [hp_eq]; simp) w (by rw [hp_eq]; simp) hvw
  refine ⟨hcard, ?_, ?_⟩
  · rw [hp_eq, Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hv0.symm, hw0.symm⟩
  · rw [hp_eq, Finset.coe_insert, Finset.coe_singleton]
    exact (isTriangle_zero_iff_totallyIsotropic hv0 hw0 hvw hqv hqw).mp hqvw
private lemma cCount_zero_eq_tCount_mul_of_fiber [Finite F]
    (q : QuadraticForm F V) [Fintype V] (k m : ℕ)
    (hm : ∀ W : totallyIsotropicSubspaces q k,
      Nat.card {p : Finset V // IsTrianglePairAtZero q 0 p ∧
        Module.finrank F (Submodule.span F (p : Set V)) = k ∧
        Submodule.span F (p : Set V) = W.1} = m) :
    cCount q 0 k = tCount q k * m := by
  cases nonempty_fintype F; classical
  let Pk := {p : Finset V // IsTrianglePairAtZero q 0 p ∧
    Module.finrank F (Submodule.span F (p : Set V)) = k}
  have hcardPk : (trianglesAtZeroOfDim q 0 k).card = Fintype.card Pk := by
    rw [trianglesAtZeroOfDim_def, ← Finset.card_univ]
    refine Finset.card_bij
      (fun γ hγ ↦ (⟨(repGraphCyclesOfLengthAtThreeZeroEquiv q 0
          ⟨γ, (Finset.mem_filter.mp hγ).1⟩).1,
        (repGraphCyclesOfLengthAtThreeZeroEquiv q 0 ⟨γ, (Finset.mem_filter.mp hγ).1⟩).2, by
          rw [← triangleSpanDim_eq_finrank_span_equiv q 0 ⟨γ, (Finset.mem_filter.mp hγ).1⟩]
          exact (Finset.mem_filter.mp hγ).2⟩ : Pk))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val
        ((repGraphCyclesOfLengthAtThreeZeroEquiv q 0).injective
          (Subtype.ext (congrArg (fun x : Pk ↦ x.1) h)))) fun ⟨p, hp, hdim⟩ _ ↦ ?_
    let γ := (repGraphCyclesOfLengthAtThreeZeroEquiv q 0).symm ⟨p, hp⟩
    have heq := (repGraphCyclesOfLengthAtThreeZeroEquiv q 0).apply_symm_apply ⟨p, hp⟩
    exact ⟨γ.1, Finset.mem_filter.mpr ⟨γ.2, (triangleSpanDim_eq_finrank_span_equiv q 0 γ).trans
      (by rw [heq]; exact hdim)⟩,
      Subtype.ext (congrArg (fun x : {p : Finset V // IsTrianglePairAtZero q 0 p} ↦ x.1) heq)⟩
  let proj : Pk → totallyIsotropicSubspaces q k := fun p ↦
    ⟨Submodule.span F (p.1 : Set V), ⟨p.2.2, ((isTrianglePairAtZero_zero_iff q p.1).mp p.2.1).2.2⟩⟩
  have hfib : ∀ W : totallyIsotropicSubspaces q k,
      ((Finset.univ : Finset Pk).filter fun p ↦ proj p = W).card = m := fun W ↦ by
    rw [← hm W, Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun p hp ↦ ⟨p.1, p.2.1, p.2.2,
        congrArg Subtype.val (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      fun ⟨p, hp1, hp2, hp3⟩ _ ↦ ⟨⟨p, hp1, hp2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hp3⟩, rfl⟩
  rw [cCount_def, hcardPk, tCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ (α := Pk),
    ← Finset.card_univ (α := totallyIsotropicSubspaces q k),
    Finset.card_eq_sum_card_fiberwise (f := proj) (fun _ _ ↦ Finset.mem_univ _),
    Finset.sum_congr rfl fun W _ ↦ hfib W, Finset.sum_const, Finset.card_univ, smul_eq_mul]
/-- **Lemma 4.4 (`lem:CyclesLength3a=0`, `k = 1` case)**: `c_1 = t_1 * (f - 1).choose 2`. -/
theorem cCount_zero_one_eq [Finite F] [FiniteDimensional F V] (q : QuadraticForm F V) [Fintype V] :
    cCount q 0 1 = tCount q 1 * (Nat.card F - 1).choose 2 := by
  cases nonempty_fintype F; classical
  rw [Nat.card_eq_fintype_card]; refine cCount_zero_eq_tCount_mul_of_fiber q 1 _ fun W ↦ ?_
  let Wnz : Finset V := (Finset.univ.filter fun x : V ↦ x ∈ W.1).erase 0
  have hWnz_card : Wnz.card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, zero_mem W.1⟩),
      (Fintype.card_subtype fun x : V ↦ x ∈ W.1).symm,
      Module.card_eq_pow_finrank (K := F), W.2.1, pow_one]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hWnz_card, ← Finset.card_powersetCard 2 Wnz]
  refine Finset.card_bij (fun p _ ↦ p.1)
    (fun p _ ↦ Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hx0 ↦ ((isTrianglePairAtZero_zero_iff q p.1).mp p.2.1).2.1 (hx0 ▸ hx),
       Finset.mem_filter.mpr ⟨Finset.mem_univ x,
         p.2.2.2 ▸ Submodule.subset_span hx⟩⟩, p.2.1.1⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun s hs ↦ ?_
  rw [Finset.mem_powersetCard] at hs
  have hsW : Submodule.span F (s : Set V) ≤ W.1 := Submodule.span_le.mpr fun x hx ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hs.1 hx))).2
  obtain ⟨v, _, _, hs_eq⟩ := Finset.card_eq_two.mp hs.2
  have hv0 : v ≠ 0 := (Finset.mem_erase.mp (hs.1 (by rw [hs_eq]; simp))).1
  have hdim_pos : 0 < Module.finrank F (Submodule.span F (s : Set V)) :=
    have : Nontrivial (Submodule.span F (s : Set V)) :=
      ⟨⟨⟨v, Submodule.subset_span (by rw [hs_eq]; simp)⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩
    Module.finrank_pos
  have hdim_eq : Module.finrank F (Submodule.span F (s : Set V)) = 1 :=
    le_antisymm ((Submodule.finrank_mono hsW).trans (le_of_eq W.2.1)) hdim_pos
  have hspan_eq : Submodule.span F (s : Set V) = W.1 :=
    Submodule.eq_of_le_of_finrank_eq hsW (hdim_eq.trans W.2.1.symm)
  exact ⟨⟨s, (isTrianglePairAtZero_zero_iff q s).mpr
    ⟨hs.2, fun h0 ↦ (Finset.mem_erase.mp (hs.1 h0)).1 rfl, fun x hx ↦ W.2.2 x (hspan_eq ▸ hx)⟩,
    hdim_eq, hspan_eq⟩, Finset.mem_univ _, rfl⟩
/-- Divisibility witness for Lemma 4.4: `2 ∣ (f ^ 2 - 1) * (f ^ 2 - f)`. -/
theorem two_dvd_card_sq_sub_one_mul_sub (f : ℕ) : 2 ∣ (f ^ 2 - 1) * (f ^ 2 - f) := by
  rcases Nat.even_or_odd f with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases k with _ | k
    · simp
    · refine dvd_mul_of_dvd_right ⟨(k + 1) * (2 * k + 1), ?_⟩ _
      have : (k + 1 + (k + 1)) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
      have : 2 * ((k + 1) * (2 * k + 1)) = 4 * k ^ 2 + 6 * k + 2 := by ring
      omega
  · refine dvd_mul_of_dvd_left ⟨2 * k * (k + 1), ?_⟩ _
    have : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
    have : 2 * (2 * k * (k + 1)) = 4 * k ^ 2 + 4 * k := by ring
    omega
private lemma card_linearIndependent_pairs_finrank_two {U : Type*} [Fintype F]
    [AddCommGroup U] [Module F U] [Finite U] (hdim : Module.finrank F U = 2) :
    Nat.card {vw : U × U // LinearIndependent F ![vw.1, vw.2]} =
      (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) := by
  cases nonempty_fintype U; classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let bases := (Finset.univ : Finset (U × U)).filter
    fun vw : U × U ↦ LinearIndependent F ![vw.1, vw.2]
  have hU : Fintype.card U = Fintype.card F ^ 2 := by rw [Module.card_eq_pow_finrank (K := F), hdim]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := bases) (t := (Finset.univ : Finset U).erase 0) (f := Prod.fst)
    (fun vw hvw ↦ Finset.mem_erase.mpr ⟨fun hv0 ↦ one_ne_zero
      (Fintype.linearIndependent_iff.mp (Finset.mem_filter.mp hvw).2 ![1, 0]
        (by simp [Fin.sum_univ_two, hv0]) 0), Finset.mem_univ _⟩)]
  have hinner : ∀ v ∈ (Finset.univ : Finset U).erase 0,
      (bases.filter fun vw : U × U ↦ vw.1 = v).card = Fintype.card F ^ 2 - Fintype.card F := by
    intro v hv; have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    let line : Finset U := Finset.univ.filter fun w : U ↦ w ∈ Submodule.span F ({v} : Set U)
    have hline : line.card = Fintype.card F := by
      rw [(Fintype.card_subtype _).symm, Module.card_eq_pow_finrank (K := F),
        finrank_span_singleton hv0, pow_one]
    have hbij : (bases.filter fun vw : U × U ↦ vw.1 = v).card =
        ((Finset.univ : Finset U) \ line).card := by
      refine Finset.card_bij (fun vw _ ↦ vw.2) (fun vw hvw ↦ ?_)
        (fun vw₁ h1 vw₂ h2 h ↦
          Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) h)
        fun w hw ↦ ?_
      · obtain ⟨hvw_b, rfl⟩ := Finset.mem_filter.mp hvw
        rw [Finset.mem_sdiff, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun ⟨_, hm⟩ ↦ ?_⟩
        rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
        simpa using Fintype.linearIndependent_iff.mp (Finset.mem_filter.mp hvw_b).2 ![c, -1]
          (by simp [Fin.sum_univ_two, hc]) 1
      · rw [Finset.mem_sdiff, Finset.mem_filter] at hw
        exact ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          linearIndependent_pair_of_not_mem_span hv0 fun hm ↦ hw.2 ⟨Finset.mem_univ _, hm⟩⟩,
          rfl⟩, rfl⟩
    rw [hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      hU, hline]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hU, smul_eq_mul]
private lemma card_generating_pairs_finrank_two {U : Type*} [Fintype F]
    [AddCommGroup U] [Module F U] [Finite U] (hdim : Module.finrank F U = 2) :
    Nat.card {s : Finset U // s.card = 2 ∧ Submodule.span F (s : Set U) = ⊤} =
      (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) / 2 := by
  cases nonempty_fintype U; classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let G := (Finset.univ : Finset (Finset U)).filter fun s : Finset U ↦
    s.card = 2 ∧ Submodule.span F (s : Set U) = ⊤
  let B := (Finset.univ : Finset (U × U)).filter
    fun vw : U × U ↦ LinearIndependent F ![vw.1, vw.2]
  have hrange : ∀ a b : U, Set.range (![a, b] : Fin 2 → U) = (({a, b} : Finset U) : Set U) :=
    fun a b ↦ by ext y; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hmaps : ∀ vw ∈ B, ({vw.1, vw.2} : Finset U) ∈ G := fun vw hvw ↦ by
    have hli : LinearIndependent F ![vw.1, vw.2] := (Finset.mem_filter.mp hvw).2
    have hne : vw.1 ≠ vw.2 := fun h ↦ one_ne_zero
      (Fintype.linearIndependent_iff.mp hli ![1, -1] (by simp [Fin.sum_univ_two, h]) 0)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne,
      Submodule.eq_top_of_finrank_eq ?_⟩
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin, hdim]
  have hfib : ∀ s ∈ G, (B.filter fun vw : U × U ↦ ({vw.1, vw.2} : Finset U) = s).card = 2 := by
    intro s hs; obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hs).2.1
    have hli_of_eq : ∀ a b : U, ({a, b} : Finset U) = {u, v} → LinearIndependent F ![a, b] :=
      fun a b hab ↦ linearIndependent_iff_card_eq_finrank_span.mpr (by
        rw [Set.finrank, hrange, hab, (Finset.mem_filter.mp hs).2.2, finrank_top, hdim,
          Fintype.card_fin])
    have heq_set : (B.filter fun vw : U × U ↦ ({vw.1, vw.2} : Finset U) = {u, v}) =
        ({(u, v), (v, u)} : Finset (U × U)) := by
      ext ⟨a, b⟩; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨_, hab⟩ ↦ ?_, fun h ↦ ?_⟩
      · have ha : a = u ∨ a = v := by simpa using congrArg (a ∈ ·) hab
        have hb : b = u ∨ b = v := by simpa using congrArg (b ∈ ·) hab
        have hab_ne : a ≠ b := fun h ↦ by
          subst h; rw [Finset.pair_eq_singleton] at hab
          exact huv ((Finset.mem_singleton.mp (hab ▸ Finset.mem_insert_self u {v})).trans
            (Finset.mem_singleton.mp
              (hab ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self v)))).symm)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hli_of_eq a b rfl, rfl⟩
        · exact ⟨hli_of_eq a b (Finset.pair_comm a b), Finset.pair_comm a b⟩
    rw [heq_set, Finset.card_pair fun h ↦ huv (congrArg Prod.fst h)]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun vw : U × U ↦ ({vw.1, vw.2} : Finset U))
    hmaps
  have hB : B.card = (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) := by
    simpa [B, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      card_linearIndependent_pairs_finrank_two (F := F) hdim
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hB] at hsum
  exact Nat.eq_div_of_mul_eq_left (by decide) hsum.symm
/-- **Lemma 4.4 (`lem:CyclesLength3a=0`, `k = 2` case)**:
`c_2 = t_2 * ((f ^ 2 - 1) * (f ^ 2 - f) / 2)` for `G_{q, 0}`. -/
theorem cCount_zero_two_eq [Finite F] [FiniteDimensional F V] (q : QuadraticForm F V) [Fintype V] :
    cCount q 0 2 = tCount q 2 * ((Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F) / 2) := by
  cases nonempty_fintype F; classical
  rw [Nat.card_eq_fintype_card]; refine cCount_zero_eq_tCount_mul_of_fiber q 2 _ fun W ↦ ?_
  rw [← card_generating_pairs_finrank_two (F := F) (U := W.1) W.2.1,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_univ]
  let embW : W.1 ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let pSub (p : {p : Finset V // IsTrianglePairAtZero q 0 p ∧
      Module.finrank F (Submodule.span F (p : Set V)) = 2 ∧
      Submodule.span F (p : Set V) = W.1}) : Finset W.1 :=
    Finset.subtype (fun x : V ↦ x ∈ W.1) p.1
  have hpSub_map : ∀ p, (pSub p).map embW = p.1 := fun p ↦ by
    ext x; simp only [pSub, embW, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨p.2.2.2 ▸ Submodule.subset_span hx, hx⟩⟩
  refine Finset.card_bij (fun p _ ↦ ⟨pSub p,
      by rw [← Finset.card_map embW, hpSub_map p, p.2.1.1],
      Submodule.eq_top_of_finrank_eq (by
        have hmap : (Submodule.span F ((pSub p : Finset W.1) : Set W.1)).map
            (Submodule.subtype W.1) = Submodule.span F (p.1 : Set V) := by
          rw [Submodule.map_span]; congr 1
          simpa [embW] using congrArg (fun s : Finset V ↦ (s : Set V)) (hpSub_map p)
        rw [← Submodule.finrank_map_subtype_eq W.1 _, hmap, p.2.2.2])⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ _ p₂ _ h ↦ Subtype.ext ((hpSub_map p₁).symm.trans
      ((congrArg (Finset.map embW) (congrArg Subtype.val h)).trans (hpSub_map p₂))))
    fun ⟨s, hs_card, hs_span⟩ _ ↦ ?_
  let pV : Finset V := s.map embW
  have hspan_eq : Submodule.span F (pV : Set V) = W.1 := by
    have hmap : (Submodule.span F (s : Set W.1)).map (Submodule.subtype W.1) =
        Submodule.span F (pV : Set V) := by
      rw [Submodule.map_span]; congr 1; ext z; simp [pV, embW]
    rw [← hmap, hs_span, Submodule.map_top, Submodule.range_subtype]
  refine ⟨⟨pV, (isTrianglePairAtZero_zero_iff q pV).mpr
    ⟨by simp [pV, hs_card], fun h0 ↦ by
       rcases Finset.mem_map.mp h0 with ⟨x, hx, hx0⟩
       have h0s : (0 : W.1) ∈ s := (Subtype.ext hx0 : x = 0) ▸ hx
       have hsp0 : Submodule.span F ((s.erase 0 : Finset W.1) : Set W.1) = ⊤ := by
         rwa [← Finset.insert_erase h0s, Finset.coe_insert, Submodule.span_insert_zero] at hs_span
       have hle1 : Module.finrank F (⊤ : Submodule F W.1) ≤ 1 := by
         rw [← hsp0]; exact (finrank_span_le_ncard _ (Finset.finite_toSet _)).trans
           (by rw [Set.ncard_coe_finset, Finset.card_erase_of_mem h0s, hs_card])
       rw [finrank_top, W.2.1] at hle1; omega,
     fun x hx ↦ W.2.2 x (hspan_eq ▸ hx)⟩, by rw [hspan_eq]; exact W.2.1, hspan_eq⟩,
    Finset.mem_univ _, Subtype.ext (by ext x; simp [pSub, pV, embW])⟩
end CyclesLength3

end Papers.arxiv_2503_01721

end

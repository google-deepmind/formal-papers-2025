module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Buslov, "Splitting a graph by a
   given partition of the set of vertices based on the minimum weight of the induced trees",
   arXiv:2507.11909 (v2), https://arxiv.org/abs/2507.11909v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11909.UndirectedPrincipals

/-!
# Undirected Minimal Principal Theorems 1'–3' (§3.3)

Formalization of Theorems 1'–3' and Equation `(ffp)` from Subsection 3.3 of V. A. Buslov,
*Splitting a graph by a given partition of the set of vertices based on the minimum weight of the
induced trees* (`Splitting.tex`, `arXiv:2507.11909v2`):

* **Theorem 1'** (`undirected_isMinimalPrincipal_iff`, repaired): `F` is a minimal principal
  of `F' in F^k(Phi|aleph)` iff `Upsilon^F_X = nu_X` for every `X in aleph` and
  `nu_X + phi_{xy} = nu_{XY}` (equivalently `Upsilon^F_X + phi_{xy} = nu_{XY}` or
  `phi_{xy} = phi^aleph_{XY}`) for every edge `(X, Y)` of `F'` with unique cross-edge `(x, y)`
  of `F`.
* **Concrete `Fin 3` source-discrepancy counterexample**
  (`theorem1'_literal_counterexample_finThree`) disproving the literal equation `f_{xy} = nu_{XY}`
  in `Splitting.tex` line 968.
* **Theorem 2'** (`undirected_minimalPrincipal_splittingWeight_eq`, `Eq. ffp`): for a minimal
  principal `F` of `F'`, `phi^aleph_{XY} = phi_{xy} = f^aleph_{XY}`.
* **Theorem 3'** (`mem_minDivisibleKSimpleForests_iff`): `F in tilde F^{*k}(Phi, P)` iff
  `F' in tilde F^k(Phi|aleph)`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2507_11909

section UndirectedTheorems

variable {V : Type*}

/-- **Theorem 1'** (§3.3 lines 964–971, repaired): Let `F' ∈ F^k(Φ|ℵ)` and let `F` be a
principal of `F'`. Then `F` is a minimal principal of `F'` if and only if:
1. `Υ^F_X = ν_X` for every `X ∈ ℵ`, and
2. `ν_X + φ_{xy} = ν_{XY}` (equivalently `Υ^F_X + φ_{xy} = ν_{XY}` or `φ_{xy} = φ^ℵ_{XY}`) for
   every edge `(X, Y)` of `F'` with unique cross-edge `(x, y)` of `F` between `X` and `Y`. -/
theorem undirected_isMinimalPrincipal_iff [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u)
    {P : Finpartition (Finset.univ : Finset V)} (hdivΦ : IsUndirectedTreeDivisibleBy Φ P)
    {k : ℕ} {F' : (undirectedSplittingGraph Φ P).Subgraph}
    (hF' : F' ∈ kSimpleForests (undirectedSplittingGraph Φ P) k)
    {F : Φ.Subgraph} (hprin : IsUndirectedPrincipal Φ P F' F) :
    IsUndirectedMinimalPrincipal Φ φ P F' F ↔
      (∀ X : P.parts,
        (undirectedEdgeWeight F φ (X.1 : Set V) : WithTop ℝ) =
          undirectedSubsetTreeWeight Φ φ (X.1 : Set V)) ∧
      (∀ (X Y : P.parts) (x y : V), F'.Adj X Y → x ∈ X.1 → y ∈ Y.1 → F.Adj x y →
        undirectedSubsetTreeWeight Φ φ (X.1 : Set V) + (φ x y : WithTop ℝ) =
          undirectedPartitionEdgeTreeWeight Φ φ (X.1 : Set V) (Y.1 : Set V)) := by
  obtain ⟨F₀, hmin₀, hwt₀⟩ := exists_undirectedMinimalPrincipal hφ hdivΦ hF'
  obtain ⟨hge, heq_iff⟩ := hprin.totalWeight_ge_and_eq_iff hφ hdivΦ
  have hmin_iff_eq : IsUndirectedMinimalPrincipal Φ φ P F' F ↔
      undirectedTotalWeight F φ =
        (∑ X : P.parts,
          (undirectedSubsetTreeWeight Φ φ (X.1 : Set V)).untop
            (undirectedSubsetTreeWeight_ne_top hdivΦ X)) +
          undirectedTotalWeight F' (undirectedSplittingWeight Φ φ P) := by
    constructor
    · intro hmin
      exact le_antisymm (hwt₀ ▸ hmin.2 F₀ hmin₀.1) hge
    · intro heq
      refine ⟨hprin, fun G hGprin ↦ ?_⟩
      rw [heq]
      exact (hGprin.totalWeight_ge_and_eq_iff hφ hdivΦ).1
  rw [hmin_iff_eq, heq_iff]
  refine and_congr_right fun _ ↦ ?_
  refine forall₅_congr fun X Y x y hF'XY ↦ forall₃_congr fun _ _ _ ↦ ?_
  have hXY_Φ : (undirectedSplittingGraph Φ P).Adj X Y := F'.adj_sub hF'XY
  have hdisj : Disjoint (X.1 : Set V) (Y.1 : Set V) :=
    Finset.disjoint_coe.mpr (P.disjoint X.2 Y.2 (Subtype.coe_ne_coe.mpr hXY_Φ.1))
  rw [undirectedPartitionEdgeTreeWeight_eq Φ hφ hdisj,
    ← undirectedSplittingWeight_eq_inf hφ hdivΦ hXY_Φ,
    ← WithTop.coe_untop (undirectedSubsetTreeWeight Φ φ (X.1 : Set V))
      (undirectedSubsetTreeWeight_ne_top hdivΦ X),
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
  constructor <;> intro h <;> linarith

/-- **Theorem 2'** (§3.3 lines 974–980, `Eq. ffp`): For any minimal principal `F` of
`F' ∈ F^k(Φ|ℵ)`, any edge `(X, Y)` of `F'`, and the unique cross-edge `(x, y)` of `F` with
`x ∈ X` and `y ∈ Y`, we have `φ^ℵ_{XY} = φ_{xy} = f^ℵ_{XY}`. -/
theorem undirected_minimalPrincipal_splittingWeight_eq [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u)
    {P : Finpartition (Finset.univ : Finset V)} (hdivΦ : IsUndirectedTreeDivisibleBy Φ P)
    {k : ℕ} {F' : (undirectedSplittingGraph Φ P).Subgraph}
    (hF' : F' ∈ kSimpleForests (undirectedSplittingGraph Φ P) k)
    {F : Φ.Subgraph} (hmin : IsUndirectedMinimalPrincipal Φ φ P F' F)
    {X Y : P.parts} (hF'XY : F'.Adj X Y)
    {x y : V} (hxX : x ∈ X.1) (hyY : y ∈ Y.1) (hFxy : F.Adj x y) :
    undirectedSplittingWeight Φ φ P X Y = φ x y ∧
      φ x y = undirectedSplittingWeight F.spanningCoe φ P X Y := by
  have hth1 := ((undirected_isMinimalPrincipal_iff hφ hdivΦ hF' hmin.1).mp hmin).2
    X Y x y hF'XY hxX hyY hFxy
  have hXY_Φ : (undirectedSplittingGraph Φ P).Adj X Y := F'.adj_sub hF'XY
  have hdisj : Disjoint (X.1 : Set V) (Y.1 : Set V) :=
    Finset.disjoint_coe.mpr (P.disjoint X.2 Y.2 (Subtype.coe_ne_coe.mpr hXY_Φ.1))
  rw [undirectedPartitionEdgeTreeWeight_eq Φ hφ hdisj,
    ← undirectedSplittingWeight_eq_inf hφ hdivΦ hXY_Φ,
    ← WithTop.coe_untop (undirectedSubsetTreeWeight Φ φ (X.1 : Set V))
      (undirectedSubsetTreeWeight_ne_top hdivΦ X),
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj] at hth1
  refine ⟨by linarith, (hmin.1.1.splittingWeight_eq hφ (F'.adj_sub hF'XY).1 hxX hyY hFxy).symm⟩

/-- The set `F^{*k}(Φ, P)` of `P`-divisible spanning `k`-forests of an undirected graph `Φ`
(§3.3 line 986, §4.1 line 1005). -/
@[expose] def divisibleKSimpleForests [Fintype V] [DecidableEq V] (Φ : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) (k : ℕ) : Set Φ.Subgraph :=
  {F | F ∈ kSimpleForests Φ k ∧ IsDivisibleSimpleForest Φ F P}

/-- The set `tilde F^{*k}(Φ, P)` of minimum-weight `P`-divisible spanning `k`-forests of `Φ`
(§3.3 line 986). -/
@[expose] def minDivisibleKSimpleForests [Fintype V] [DecidableEq V] (Φ : SimpleGraph V)
    (φ : V → V → ℝ) (P : Finpartition (Finset.univ : Finset V)) (k : ℕ) : Set Φ.Subgraph :=
  {F | F ∈ divisibleKSimpleForests Φ P k ∧
    ∀ G ∈ divisibleKSimpleForests Φ P k, undirectedTotalWeight F φ ≤ undirectedTotalWeight G φ}

/-- Every `P`-divisible spanning forest `G` induces an acyclic splitting graph
`simpleForestSplitting G P` (§3.3). -/
theorem IsDivisibleSimpleForest.splitting_isAcyclic [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {G : Φ.Subgraph} {P : Finpartition (Finset.univ : Finset V)}
    (hGdiv : IsDivisibleSimpleForest Φ G P) :
    (simpleForestSplitting G P).IsAcyclic := by
  refine SimpleGraph.isAcyclic_iff_forall_not_isCycle.mpr fun A c hc ↦ ?_
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ B _ hAB rest =>
    have hAB_ne : A ≠ B := hAB.1
    obtain ⟨_, a, haA, b, hbB, hGab⟩ := hAB
    have ha_vert : a ∈ G.verts := hGdiv.1 ▸ Set.mem_univ a
    have hb_vert : b ∈ G.verts := hGdiv.1 ▸ Set.mem_univ b
    have hnot_mem : s(A, B) ∉ rest.edges := by
      have hnd := hc.isTrail.edges_nodup
      exact (List.nodup_cons.mp hnd).1
    have hex_walk : ∀ {X Y : P.parts} (r : (simpleForestSplitting G P).Walk X Y),
        s(A, B) ∉ r.edges →
        ∃ (x₀ y₀ : G.verts) (w : G.coe.Walk x₀ y₀),
          x₀.1 ∈ X.1 ∧ y₀.1 ∈ Y.1 ∧ s(⟨a, ha_vert⟩, ⟨b, hb_vert⟩) ∉ w.edges := by
      intro X Y r hr
      induction r with
      | nil =>
        rename_i X₀
        obtain ⟨x₀, hx₀⟩ := P.nonempty_of_mem_parts X₀.2
        exact ⟨⟨x₀, hGdiv.1 ▸ Set.mem_univ x₀⟩, ⟨x₀, hGdiv.1 ▸ Set.mem_univ x₀⟩,
          .nil, hx₀, hx₀, by simp⟩
      | @cons X Y Z hXY r' ih =>
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hr
        obtain ⟨_, x, hxX, y, hyY, hGxy⟩ := hXY
        obtain ⟨y₀, z₀, w', hy₀Y, hz₀Z, hw'_not⟩ := ih hr.2
        obtain ⟨wY⟩ := (hGdiv.2.2 Y.1 Y.2).2.connected ⟨y, hyY⟩ ⟨y₀, hy₀Y⟩
        let fY : (G.induce (Y.1 : Set V)).coe →g G.coe :=
          ⟨fun z ↦ ⟨z.1, hGdiv.1 ▸ Set.mem_univ z.1⟩, fun h ↦ h.2.2⟩
        let wY' : G.coe.Walk ⟨y, hGdiv.1 ▸ Set.mem_univ y⟩ y₀ := wY.map fY
        have hwY'_not : s(⟨a, ha_vert⟩, ⟨b, hb_vert⟩) ∉ wY'.edges := by
          intro hmem
          rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
          obtain ⟨e, _, heq⟩ := hmem
          induction e using Sym2.ind with
          | _ u v =>
            change s(fY u, fY v) = s(⟨a, ha_vert⟩, ⟨b, hb_vert⟩) at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hu_a, hv_b⟩ | ⟨hu_b, hv_a⟩
            · have haY : a ∈ Y.1 :=
                Eq.subst (motive := fun z ↦ z ∈ Y.1) (congrArg Subtype.val hu_a) u.2
              have hbY : b ∈ Y.1 :=
                Eq.subst (motive := fun z ↦ z ∈ Y.1) (congrArg Subtype.val hv_b) v.2
              exact hAB_ne (Subtype.ext
                ((P.part_eq_of_mem A.2 haA).symm.trans ((P.part_eq_of_mem Y.2 haY).trans
                  ((P.part_eq_of_mem Y.2 hbY).symm.trans (P.part_eq_of_mem B.2 hbB)))))
            · have hbY : b ∈ Y.1 :=
                Eq.subst (motive := fun z ↦ z ∈ Y.1) (congrArg Subtype.val hu_b) u.2
              have haY : a ∈ Y.1 :=
                Eq.subst (motive := fun z ↦ z ∈ Y.1) (congrArg Subtype.val hv_a) v.2
              exact hAB_ne (Subtype.ext
                ((P.part_eq_of_mem A.2 haA).symm.trans ((P.part_eq_of_mem Y.2 haY).trans
                  ((P.part_eq_of_mem Y.2 hbY).symm.trans (P.part_eq_of_mem B.2 hbB)))))
        have hstep_ne :
            (s(⟨x, hGdiv.1 ▸ Set.mem_univ x⟩, ⟨y, hGdiv.1 ▸ Set.mem_univ y⟩) : Sym2 G.verts) ≠
              s(⟨a, ha_vert⟩, ⟨b, hb_vert⟩) := by
          intro heq
          rw [Sym2.eq_iff] at heq
          apply hr.1
          rw [Sym2.eq_iff]
          rcases heq with ⟨hx_a, hy_b⟩ | ⟨hx_b, hy_a⟩
          · left
            refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
            · exact (P.part_eq_of_mem A.2 haA).symm.trans
                ((congrArg P.part (congrArg Subtype.val hx_a)).symm.trans
                  (P.part_eq_of_mem X.2 hxX))
            · exact (P.part_eq_of_mem B.2 hbB).symm.trans
                ((congrArg P.part (congrArg Subtype.val hy_b)).symm.trans
                  (P.part_eq_of_mem Y.2 hyY))
          · right
            refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
            · exact (P.part_eq_of_mem A.2 haA).symm.trans
                ((congrArg P.part (congrArg Subtype.val hy_a)).symm.trans
                  (P.part_eq_of_mem Y.2 hyY))
            · exact (P.part_eq_of_mem B.2 hbB).symm.trans
                ((congrArg P.part (congrArg Subtype.val hx_b)).symm.trans
                  (P.part_eq_of_mem X.2 hxX))
        have hGxy' : G.coe.Adj ⟨x, hGdiv.1 ▸ Set.mem_univ x⟩ ⟨y, hGdiv.1 ▸ Set.mem_univ y⟩ := hGxy
        refine ⟨⟨x, hGdiv.1 ▸ Set.mem_univ x⟩, z₀, .cons hGxy' (wY'.append w'), hxX, hz₀Z, ?_⟩
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append, List.mem_cons,
          List.mem_append, not_or]
        exact ⟨hstep_ne.symm, hwY'_not, hw'_not⟩
    obtain ⟨b₀, a₀, w, hb₀B, ha₀A, hw_not⟩ := hex_walk rest hnot_mem
    obtain ⟨wB⟩ := (hGdiv.2.2 B.1 B.2).2.connected ⟨b, hbB⟩ ⟨b₀, hb₀B⟩
    obtain ⟨wA⟩ := (hGdiv.2.2 A.1 A.2).2.connected ⟨a₀, ha₀A⟩ ⟨a, haA⟩
    let fB : (G.induce (B.1 : Set V)).coe →g G.coe :=
      ⟨fun z ↦ ⟨z.1, hGdiv.1 ▸ Set.mem_univ z.1⟩, fun h ↦ h.2.2⟩
    let fA : (G.induce (A.1 : Set V)).coe →g G.coe :=
      ⟨fun z ↦ ⟨z.1, hGdiv.1 ▸ Set.mem_univ z.1⟩, fun h ↦ h.2.2⟩
    let wB' : G.coe.Walk ⟨b, hb_vert⟩ b₀ := wB.map fB
    let wA' : G.coe.Walk a₀ ⟨a, ha_vert⟩ := wA.map fA
    have hwB'_not : s(⟨a, ha_vert⟩, ⟨b, hb_vert⟩) ∉ wB'.edges := by
      intro hmem
      rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
      obtain ⟨e, _, heq⟩ := hmem
      induction e using Sym2.ind with
      | _ u v =>
        change s(fB u, fB v) = s(⟨a, ha_vert⟩, ⟨b, hb_vert⟩) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hu_a, _⟩ | ⟨_, hv_a⟩
        · have haB : a ∈ B.1 :=
            Eq.subst (motive := fun x ↦ x ∈ B.1) (congrArg Subtype.val hu_a) u.2
          exact hAB_ne (Subtype.ext
            ((P.part_eq_of_mem A.2 haA).symm.trans (P.part_eq_of_mem B.2 haB)))
        · have haB : a ∈ B.1 :=
            Eq.subst (motive := fun x ↦ x ∈ B.1) (congrArg Subtype.val hv_a) v.2
          exact hAB_ne (Subtype.ext
            ((P.part_eq_of_mem A.2 haA).symm.trans (P.part_eq_of_mem B.2 haB)))
    have hwA'_not : s(⟨a, ha_vert⟩, ⟨b, hb_vert⟩) ∉ wA'.edges := by
      intro hmem
      rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
      obtain ⟨e, _, heq⟩ := hmem
      induction e using Sym2.ind with
      | _ u v =>
        change s(fA u, fA v) = s(⟨a, ha_vert⟩, ⟨b, hb_vert⟩) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hv_b⟩ | ⟨hu_b, _⟩
        · have hbA : b ∈ A.1 :=
            Eq.subst (motive := fun x ↦ x ∈ A.1) (congrArg Subtype.val hv_b) v.2
          exact hAB_ne (Subtype.ext
            ((P.part_eq_of_mem A.2 hbA).symm.trans (P.part_eq_of_mem B.2 hbB)))
        · have hbA : b ∈ A.1 :=
            Eq.subst (motive := fun x ↦ x ∈ A.1) (congrArg Subtype.val hu_b) u.2
          exact hAB_ne (Subtype.ext
            ((P.part_eq_of_mem A.2 hbA).symm.trans (P.part_eq_of_mem B.2 hbB)))
    let W : G.coe.Walk ⟨b, hb_vert⟩ ⟨a, ha_vert⟩ := wB'.append (w.append wA')
    have hW_not : s(⟨a, ha_vert⟩, ⟨b, hb_vert⟩) ∉ W.edges := by
      simp only [W, SimpleGraph.Walk.edges_append, List.mem_append, not_or]
      exact ⟨hwB'_not, hw_not, hwA'_not⟩
    have hadj_ab : G.coe.Adj ⟨a, ha_vert⟩ ⟨b, hb_vert⟩ := hGab
    let p₁ : G.coe.Path ⟨a, ha_vert⟩ ⟨b, hb_vert⟩ :=
      ⟨.cons hadj_ab .nil, SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
        intro h
        exact hAB_ne (Subtype.ext
          ((P.part_eq_of_mem A.2 haA).symm.trans
            ((congrArg P.part (congrArg Subtype.val h)).trans
              (P.part_eq_of_mem B.2 hbB)))))⟩
    let p₂ : G.coe.Path ⟨a, ha_vert⟩ ⟨b, hb_vert⟩ := W.toPath.reverse
    have hp_eq : p₁ = p₂ := (hGdiv.2.1.subsingleton_path _ _).elim _ _
    have hmem_p₁ : s(⟨a, ha_vert⟩, ⟨b, hb_vert⟩) ∈ p₁.1.edges := by simp [p₁]
    rw [hp_eq] at hmem_p₁
    change s(⟨a, ha_vert⟩, ⟨b, hb_vert⟩) ∈ W.toPath.1.reverse.edges at hmem_p₁
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem_p₁
    exact hW_not (SimpleGraph.Walk.edges_toPath_subset_edges W hmem_p₁)

/-- View the quotient splitting graph `simpleForestSplitting G P` of a `P`-divisible spanning
forest `G` as a spanning subgraph of `undirectedSplittingGraph Φ P` (§3.3). -/
@[expose] def IsDivisibleSimpleForest.splittingSubgraph [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {G : Φ.Subgraph} {P : Finpartition (Finset.univ : Finset V)}
    (hGdiv : IsDivisibleSimpleForest Φ G P) :
    (undirectedSplittingGraph Φ P).Subgraph where
  verts := Set.univ
  Adj X Y := (simpleForestSplitting G P).Adj X Y
  adj_sub {X Y} h := by
    obtain ⟨hXY_ne, x, hxX, y, hyY, hxy⟩ := h
    refine ⟨hXY_ne, Or.inl ?_⟩
    have hyX : y ∉ (X.1 : Set V) := fun hyX ↦
      Finset.disjoint_left.mp (P.disjoint X.2 Y.2 (Subtype.coe_ne_coe.mpr hXY_ne)) hyX hyY
    let TXY : Φ.Subgraph :=
      { verts := insert y (X.1 : Set V)
        Adj := fun u v ↦
          (u ∈ (X.1 : Set V) ∧ v ∈ (X.1 : Set V) ∧ G.Adj u v) ∨
          (u = x ∧ v = y) ∨ (u = y ∧ v = x)
        adj_sub := by
          rintro u v (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [G.adj_sub h.2.2, G.adj_sub hxy, (G.adj_sub hxy).symm]
        edge_vert := by
          rintro u v (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [Or.inr h.1, Or.inr hxX, Or.inl rfl]
        symm := ⟨by
          rintro u v (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [Or.inl ⟨h.2.1, h.1, h.2.2.symm⟩, Or.inr (Or.inr ⟨rfl, rfl⟩),
            Or.inr (Or.inl ⟨rfl, rfl⟩)]⟩ }
    have hiso_ind : (TXY.induce (X.1 : Set V)).coe ≃g (G.induce (X.1 : Set V)).coe :=
      { toFun := fun u ↦ ⟨u.1, u.2⟩
        invFun := fun u ↦ ⟨u.1, by simp only [TXY, SimpleGraph.Subgraph.induce_verts]; exact u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro a b
          change (a.1 ∈ (X.1 : Set V) ∧ b.1 ∈ (X.1 : Set V) ∧ G.Adj a.1 b.1) ↔
            (a.1 ∈ (X.1 : Set V) ∧ b.1 ∈ (X.1 : Set V) ∧
              ((a.1 ∈ (X.1 : Set V) ∧ b.1 ∈ (X.1 : Set V) ∧ G.Adj a.1 b.1) ∨
                (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)))
          constructor
          · rintro ⟨ha, hb, h⟩; exact ⟨ha, hb, Or.inl ⟨ha, hb, h⟩⟩
          · rintro ⟨ha, hb, h | ⟨_, h2⟩ | ⟨h1, _⟩⟩
            · exact h
            · exact (hyX (h2 ▸ hb)).elim
            · exact (hyX (h1 ▸ ha)).elim }
    have hTXY_acyc : TXY.coe.IsAcyclic := by
      let fTXY : TXY.coe →g G.coe :=
        { toFun := fun u ↦ ⟨u.1, hGdiv.1 ▸ Set.mem_univ u.1⟩
          map_rel' := by
            rintro _ _ (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact h.2.2
            · exact h1 ▸ h2 ▸ hxy
            · exact (h1 ▸ h2 ▸ hxy).symm }
      exact hGdiv.2.1.comap fTXY (fun _ _ h ↦ Subtype.ext (congrArg (fun z : G.verts ↦ z.1) h))
    have hTXY_conn : TXY.coe.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨x, Or.inr hxX⟩, fun u ↦ ?_⟩
      rcases u with ⟨u, hu⟩
      rcases hu with rfl | huX
      · exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · obtain ⟨w⟩ := (hGdiv.2.2 X.1 X.2).2.connected ⟨x, hxX⟩ ⟨u, huX⟩
        let fX : (G.induce (X.1 : Set V)).coe →g TXY.coe :=
          ⟨fun z ↦ ⟨z.1, Or.inr z.2⟩, fun h ↦ Or.inl ⟨h.1, h.2.1, h.2.2⟩⟩
        exact ⟨w.map fX⟩
    exact ⟨TXY, fun z hz ↦ Or.inr hz, ⟨by simp [SimpleGraph.Subgraph.induce_verts],
      hiso_ind.isTree_iff.mpr (hGdiv.2.2 X.1 X.2).2⟩,
      Set.ncard_insert_of_notMem hyX, ⟨y, Or.inl rfl, hyY⟩, ⟨hTXY_conn, hTXY_acyc⟩⟩
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ h.symm⟩

/-- Every principal `F` of a spanning `k`-forest `F'` of `undirectedSplittingGraph Φ P` is
itself a spanning `k`-forest of `Φ` (§3.3). -/
theorem IsUndirectedPrincipal.to_kSimpleForest [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {P : Finpartition (Finset.univ : Finset V)} {k : ℕ}
    {F' : (undirectedSplittingGraph Φ P).Subgraph} {F : Φ.Subgraph}
    (hprin : IsUndirectedPrincipal Φ P F' F)
    (hF' : F' ∈ kSimpleForests (undirectedSplittingGraph Φ P) k) :
    F ∈ kSimpleForests Φ k := by
  refine ⟨hprin.1.1, hprin.1.2.1, ?_⟩
  rw [hprin.1.card_connectedComponent_eq, hprin.2]
  have hiso : F'.coe ≃g F'.spanningCoe :=
    { toFun := fun u ↦ u.1
      invFun := fun X ↦ ⟨X, hF'.1 ▸ Set.mem_univ X⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := .rfl }
  rw [← Nat.card_congr hiso.connectedComponentEquiv]
  exact hF'.2.2

/-- For any `P`-divisible spanning `k`-forest `G` of `Φ`, its induced splitting subgraph
`hGdiv.splittingSubgraph` is a spanning `k`-forest of `undirectedSplittingGraph Φ P`. -/
theorem IsDivisibleSimpleForest.splitting_mem_kSimpleForests [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {G : Φ.Subgraph} {P : Finpartition (Finset.univ : Finset V)} {k : ℕ}
    (hG : G ∈ divisibleKSimpleForests Φ P k) :
    hG.2.splittingSubgraph ∈ kSimpleForests (undirectedSplittingGraph Φ P) k := by
  have hiso_sp : hG.2.splittingSubgraph.coe ≃g simpleForestSplitting G P :=
    { toFun := fun u ↦ u.1
      invFun := fun X ↦ ⟨X, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := .rfl }
  refine ⟨rfl, hiso_sp.isAcyclic_iff.mpr hG.2.splitting_isAcyclic, ?_⟩
  rw [Nat.card_congr hiso_sp.connectedComponentEquiv, ← hG.2.card_connectedComponent_eq]
  exact hG.1.2.2

/-- **Theorem 3'** (§3.3 lines 984–994): Let `Φ` be a `P`-tree-divisible undirected graph with
symmetric edge weights `φ`, and let `k : ℕ`. Then a subgraph `F : Φ.Subgraph` belongs to
`tilde F^{*k}(Φ, P)` (minimum-weight `P`-divisible spanning `k`-forests of `Φ`) if and only if
there exists `F' ∈ tilde F^k(Φ|P)` (minimum-weight spanning `k`-forests of the splitting graph
`Φ|P` under `φ^P`) such that `F` is a minimal principal of `F'`. -/
theorem mem_minDivisibleKSimpleForests_iff [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u)
    {P : Finpartition (Finset.univ : Finset V)} (hdivΦ : IsUndirectedTreeDivisibleBy Φ P)
    {k : ℕ} {F : Φ.Subgraph} :
    F ∈ minDivisibleKSimpleForests Φ φ P k ↔
      ∃ F' ∈ minKSimpleForests (undirectedSplittingGraph Φ P)
        (undirectedSplittingWeight Φ φ P) k,
        IsUndirectedMinimalPrincipal Φ φ P F' F := by
  let C : ℝ := ∑ X : P.parts,
    (undirectedSubsetTreeWeight Φ φ (X.1 : Set V)).untop
      (undirectedSubsetTreeWeight_ne_top hdivΦ X)
  constructor
  · rintro ⟨hF_div, hF_min⟩
    let F' := hF_div.2.splittingSubgraph
    have hF'_mem : F' ∈ kSimpleForests (undirectedSplittingGraph Φ P) k :=
      IsDivisibleSimpleForest.splitting_mem_kSimpleForests hF_div
    have hprin : IsUndirectedPrincipal Φ P F' F :=
      ⟨hF_div.2, (rfl : F'.spanningCoe = simpleForestSplitting F P)⟩
    obtain ⟨F₀, hmin₀, hwt₀⟩ := exists_undirectedMinimalPrincipal hφ hdivΦ hF'_mem
    have hF₀_div : F₀ ∈ divisibleKSimpleForests Φ P k :=
      ⟨hmin₀.1.to_kSimpleForest hF'_mem, hmin₀.1.1⟩
    have hF_le_F₀ := hF_min F₀ hF₀_div
    have hF_ge := (hprin.totalWeight_ge_and_eq_iff hφ hdivΦ).1
    have hF_eq : undirectedTotalWeight F φ =
        C + undirectedTotalWeight F' (undirectedSplittingWeight Φ φ P) :=
      le_antisymm (hwt₀ ▸ hF_le_F₀) hF_ge
    refine ⟨F', ⟨hF'_mem, fun G' hG' ↦ ?_⟩, ⟨hprin, fun G hGprin ↦ ?_⟩⟩
    · obtain ⟨G₀, hGmin₀, hGwt₀⟩ := exists_undirectedMinimalPrincipal hφ hdivΦ hG'
      have hG₀_div : G₀ ∈ divisibleKSimpleForests Φ P k :=
        ⟨hGmin₀.1.to_kSimpleForest hG', hGmin₀.1.1⟩
      have h1 := hF_min G₀ hG₀_div
      linarith
    · rw [hF_eq]
      exact (hGprin.totalWeight_ge_and_eq_iff hφ hdivΦ).1
  · rintro ⟨F', ⟨hF'_mem, hF'_min⟩, hF_min⟩
    obtain ⟨F₀, hmin₀, hwt₀⟩ := exists_undirectedMinimalPrincipal hφ hdivΦ hF'_mem
    have hF_eq : undirectedTotalWeight F φ =
        C + undirectedTotalWeight F' (undirectedSplittingWeight Φ φ P) :=
      le_antisymm (hwt₀ ▸ hF_min.2 F₀ hmin₀.1)
        ((hF_min.1.totalWeight_ge_and_eq_iff hφ hdivΦ).1)
    refine ⟨⟨hF_min.1.to_kSimpleForest hF'_mem, hF_min.1.1⟩, fun G hG_div ↦ ?_⟩
    let G' := hG_div.2.splittingSubgraph
    have hG'_mem : G' ∈ kSimpleForests (undirectedSplittingGraph Φ P) k :=
      IsDivisibleSimpleForest.splitting_mem_kSimpleForests hG_div
    have hGprin : IsUndirectedPrincipal Φ P G' G :=
      ⟨hG_div.2, (rfl : G'.spanningCoe = simpleForestSplitting G P)⟩
    have hG_ge := (hGprin.totalWeight_ge_and_eq_iff hφ hdivΦ).1
    have hF'_le_G' := hF'_min G' hG'_mem
    linarith

/-! ### Counterexample to the Literal Equation `f_{xy} = \nu_{XY}` in Theorem 1' -/

section Counterexample

/-- First part `X = {0, 1}` of the 2-part partition on `Fin 3`. -/
@[expose] def finThreePartX : Finset (Fin 3) := {0, 1}

/-- Second part `Y = {2}` of the 2-part partition on `Fin 3`. -/
@[expose] def finThreePartY : Finset (Fin 3) := {2}

/-- 2-part partition `{{0, 1}, {2}}` of `Fin 3`. -/
@[expose] def finThreePartition : Finpartition (Finset.univ : Finset (Fin 3)) where
  parts := Finset.cons finThreePartX {finThreePartY} (by decide)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_cons, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hAB rfl).elim
    · change Disjoint finThreePartX finThreePartY
      rw [Finset.disjoint_left]; intro x hx1 hx2
      fin_cases x <;> simp_all [finThreePartX, finThreePartY]
    · change Disjoint finThreePartY finThreePartX
      rw [Finset.disjoint_left]; intro x hx1 hx2
      fin_cases x <;> simp_all [finThreePartX, finThreePartY]
    · exact (hAB rfl).elim
  sup_parts := by
    ext x
    simp only [Finset.sup_cons, Finset.sup_singleton, Finset.mem_union, Finset.mem_univ, iff_true]
    fin_cases x <;> decide
  bot_notMem := by
    simp only [Finset.mem_cons, Finset.mem_singleton, not_or]
    exact ⟨by decide, by decide⟩

/-- Unit edge weight function on `Fin 3`. -/
@[expose] def finThreeUnitWeight : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else 1

private lemma finThreeUnitWeight_symm : ∀ u v : Fin 3,
    finThreeUnitWeight u v = finThreeUnitWeight v u := by
  intro u v; simp only [finThreeUnitWeight, eq_comm]

/-- Spanning path `0 — 1 — 2` on `K_3` (`Fin 3`). -/
@[expose] def finThreeTreeF : (⊤ : SimpleGraph (Fin 3)).Subgraph where
  verts := Set.univ
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  adj_sub h := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  edge_vert _ := Set.mem_univ _
  symm := ⟨by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩

lemma mem_finThreePartition_parts (Z : Finset (Fin 3)) :
    Z ∈ finThreePartition.parts ↔ Z = finThreePartX ∨ Z = finThreePartY := by
  change Z ∈ Finset.cons finThreePartX {finThreePartY} (by decide) ↔ _
  simp only [Finset.mem_cons, Finset.mem_singleton]

private lemma finThreeTreeF_induce_X_isTree :
    (finThreeTreeF.induce (finThreePartX : Set (Fin 3))).coe.IsTree := by
  have hne : Nonempty (finThreeTreeF.induce (finThreePartX : Set (Fin 3))).verts :=
    ⟨⟨0, Finset.mem_insert_self 0 {1}⟩⟩
  have hconn : (finThreeTreeF.induce (finThreePartX : Set (Fin 3))).coe.Connected :=
    { preconnected := fun u v ↦ by
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        fin_cases u <;> fin_cases v <;> simp [finThreePartX] at hu hv
        · exact ⟨.nil⟩
        · exact ⟨.cons ⟨Finset.mem_insert_self 0 {1},
            Finset.mem_insert_of_mem (Finset.mem_singleton_self 1), Or.inl ⟨rfl, rfl⟩⟩ .nil⟩
        · exact ⟨.cons ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self 1),
            Finset.mem_insert_self 0 {1}, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ .nil⟩
        · exact ⟨.nil⟩ }
  refine ⟨hconn, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro _ c hc
  have hnd_val : (c.support.tail.map Subtype.val).Nodup :=
    hc.support_nodup.map Subtype.val_injective
  have hsub : (c.support.tail.map Subtype.val).toFinset ⊆ finThreePartX := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact w.2
  have hlen_le : c.support.tail.length ≤ 2 := by
    rw [← List.length_map Subtype.val, ← List.toFinset_card_of_nodup hnd_val]
    exact (Finset.card_le_card hsub).trans (by decide)
  have hlen_ge := hc.three_le_length
  simp only [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel] at hlen_le
  omega

private lemma finThreeTreeF_induce_Y_isTree :
    (finThreeTreeF.induce (finThreePartY : Set (Fin 3))).coe.IsTree := by
  have hne : Nonempty (finThreeTreeF.induce (finThreePartY : Set (Fin 3))).verts :=
    ⟨⟨2, Finset.mem_singleton_self 2⟩⟩
  have hconn : (finThreeTreeF.induce (finThreePartY : Set (Fin 3))).coe.Connected :=
    { preconnected := fun u v ↦ by
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        fin_cases u <;> fin_cases v <;> simp [finThreePartY] at hu hv
        exact ⟨.nil⟩ }
  refine ⟨hconn, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro _ c hc
  have hnd_val : (c.support.tail.map Subtype.val).Nodup :=
    hc.support_nodup.map Subtype.val_injective
  have hsub : (c.support.tail.map Subtype.val).toFinset ⊆ finThreePartY := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact w.2
  have hlen_le : c.support.tail.length ≤ 1 := by
    rw [← List.length_map Subtype.val, ← List.toFinset_card_of_nodup hnd_val]
    exact (Finset.card_le_card hsub).trans (by decide)
  have hlen_ge := hc.three_le_length
  simp only [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel] at hlen_le
  omega

private lemma finThreeTreeF_induce_XY_isTree :
    (finThreeTreeF.induce
      ((finThreePartX : Set (Fin 3)) ∪ (finThreePartY : Set (Fin 3)))).coe.IsTree := by
  have hne : Nonempty (finThreeTreeF.induce
      ((finThreePartX : Set (Fin 3)) ∪ (finThreePartY : Set (Fin 3)))).verts :=
    ⟨⟨0, Or.inl (by decide)⟩⟩
  have hconn : (finThreeTreeF.induce
      ((finThreePartX : Set (Fin 3)) ∪ (finThreePartY : Set (Fin 3)))).coe.Connected :=
    { preconnected := fun u v ↦ by
        have h01 : (finThreeTreeF.induce
            ((finThreePartX : Set (Fin 3)) ∪ (finThreePartY : Set (Fin 3)))).coe.Adj
              ⟨0, Or.inl (by decide)⟩ ⟨1, Or.inl (by decide)⟩ :=
          ⟨Or.inl (by decide), Or.inl (by decide), Or.inl ⟨rfl, rfl⟩⟩
        have h12 : (finThreeTreeF.induce
            ((finThreePartX : Set (Fin 3)) ∪ (finThreePartY : Set (Fin 3)))).coe.Adj
              ⟨1, Or.inl (by decide)⟩ ⟨2, Or.inr (by decide)⟩ :=
          ⟨Or.inl (by decide), Or.inr (by decide), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        fin_cases u <;> fin_cases v
        · exact ⟨.nil⟩
        · exact ⟨.cons h01 .nil⟩
        · exact ⟨.cons h01 (.cons h12 .nil)⟩
        · exact ⟨.cons h01.symm .nil⟩
        · exact ⟨.nil⟩
        · exact ⟨.cons h12 .nil⟩
        · exact ⟨.cons h12.symm (.cons h01.symm .nil)⟩
        · exact ⟨.cons h12.symm .nil⟩
        · exact ⟨.nil⟩ }
  refine ⟨hconn, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro _ c hc
  have hlen_ge := hc.three_le_length
  have hnd := hc.isTrail.edges_nodup
  have hsub : c.edges.toFinset ⊆
      ({s((⟨0, Or.inl (by decide)⟩ : (finThreeTreeF.induce
            ((finThreePartX : Set (Fin 3)) ∪ (finThreePartY : Set (Fin 3)))).verts),
          ⟨1, Or.inl (by decide)⟩),
        s(⟨1, Or.inl (by decide)⟩, ⟨2, Or.inr (by decide)⟩)} : Finset _) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj := c.adj_of_mem_edges (List.mem_toFinset.mp he)
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      simp only [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.induce_adj,
        finThreeTreeF] at hadj
      have hadj' := hadj.2.2
      fin_cases a <;> fin_cases b
      all_goals first
        | exact absurd hadj' (by decide)
        | exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
        | exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr Sym2.eq_swap)
        | exact Finset.mem_insert_self _ _
        | exact Finset.mem_insert.mpr (Or.inl Sym2.eq_swap)
  have hcard_edges : c.edges.length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hlen_edges := SimpleGraph.Walk.length_edges c
  omega

private lemma finThree_divisible : IsUndirectedTreeDivisibleBy (⊤ : SimpleGraph (Fin 3))
    finThreePartition := by
  intro X hX
  rw [mem_finThreePartition_parts] at hX
  rcases hX with rfl | rfl
  · exact ⟨finThreeTreeF.induce (finThreePartX : Set (Fin 3)),
      by ext z; simp [finThreeTreeF], finThreeTreeF_induce_X_isTree⟩
  · exact ⟨finThreeTreeF.induce (finThreePartY : Set (Fin 3)),
      by ext z; simp [finThreeTreeF], finThreeTreeF_induce_Y_isTree⟩

private lemma finThree_wt_F : undirectedTotalWeight finThreeTreeF finThreeUnitWeight = 2 := by
  rw [undirectedTotalWeight_def, undirectedEdgeWeight_def]
  have hfilt : @Finset.filter (Sym2 (Fin 3))
      (fun e : Sym2 (Fin 3) ↦ e ∈ finThreeTreeF.edgeSet ∧ ∀ v ∈ e, v ∈ Set.univ)
      (Classical.decPred _) Finset.univ = {s((0 : Fin 3), 1), s(1, 2)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ, implies_true,
        and_true, SimpleGraph.Subgraph.mem_edgeSet, Finset.mem_insert, Finset.mem_singleton,
        Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> simp [finThreeTreeF]
  rw [hfilt, Finset.sum_pair (by decide)]
  simp only [symmEdgeFun_mk_of_symm finThreeUnitWeight_symm, finThreeUnitWeight]
  norm_num

private lemma finThree_two_le_partitionEdgeTreeWeight :
    (2 : ℝ) ≤ undirectedPartitionEdgeTreeWeight (⊤ : SimpleGraph (Fin 3)) finThreeUnitWeight
      (finThreePartX : Set (Fin 3)) (finThreePartY : Set (Fin 3)) := by
  rw [undirectedPartitionEdgeTreeWeight_def, Finset.le_inf_iff]
  intro T hT
  rw [mem_undirectedPartitionEdgeTreeFinset] at hT
  have hT_count := hT.2.2.2.2.isAcyclic.ncard_edgeSet_add_card_connectedComponent
  have hT_conn : Nat.card T.coe.ConnectedComponent = 1 := by
    have : Nonempty T.coe.ConnectedComponent :=
      ⟨T.coe.connectedComponentMk ⟨0, hT.1 (by decide : (0 : Fin 3) ∈ finThreePartX)⟩⟩
    have : Subsingleton T.coe.ConnectedComponent :=
      ⟨fun c₁ c₂ ↦ by
        obtain ⟨u, rfl⟩ := c₁.exists_rep; obtain ⟨v, rfl⟩ := c₂.exists_rep
        exact SimpleGraph.ConnectedComponent.sound (hT.2.2.2.2.connected u v)⟩
    exact Nat.card_unique
  rw [hT_conn, Nat.card_coe_set_eq, hT.2.2.1] at hT_count
  have hX_ncard : (finThreePartX : Set (Fin 3)).ncard = 2 := by
    have hset : (finThreePartX : Set (Fin 3)) = ({0, 1} : Set (Fin 3)) := by
      ext u; fin_cases u <;> decide
    rw [hset, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
  rw [hX_ncard] at hT_count
  have hT_edges : T.coe.edgeSet.ncard = 2 := by omega
  have hT_wt : undirectedTotalWeight T finThreeUnitWeight = 2 := by
    have h1 : undirectedTotalWeight T finThreeUnitWeight =
        ∑ e ∈ @Finset.filter (Sym2 (Fin 3))
          (fun e : Sym2 (Fin 3) ↦ e ∈ T.edgeSet ∧ ∀ v ∈ e, v ∈ Set.univ)
          (Classical.decPred _) Finset.univ, (1 : ℝ) := by
      rw [undirectedTotalWeight_def, undirectedEdgeWeight_def]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ, implies_true,
          and_true, SimpleGraph.Subgraph.mem_edgeSet] at he
        have huv : u ≠ v := (T.adj_sub he).ne
        simp only [symmEdgeFun_mk_of_symm finThreeUnitWeight_symm, finThreeUnitWeight, huv,
          ↓reduceIte]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hncard_fin : (@Finset.filter (Sym2 (Fin 3))
        (fun e : Sym2 (Fin 3) ↦ e ∈ T.edgeSet ∧ ∀ v ∈ e, v ∈ Set.univ)
        (Classical.decPred _) Finset.univ).card = T.coe.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset]
      symm
      refine Set.ncard_congr (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_univ,
          implies_true, and_true]
        induction e using Sym2.ind with | _ u v => exact he
      · intro e₁ e₂ _ _ hmap
        exact Sym2.map.injective Subtype.val_injective hmap
      · intro e he
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_univ,
          implies_true, and_true] at he
        induction e using Sym2.ind with
        | _ u v =>
          exact ⟨s(⟨u, T.edge_vert he⟩, ⟨v, T.edge_vert he.symm⟩), he, rfl⟩
    rw [hncard_fin, hT_edges]; norm_num
  rw [hT_wt]

/-- **Concrete Counterexample to the Literal Equation `f_{xy} = \nu_{XY}` in Theorem 1'**
(§3.3 line 968): On `K_3` (`Fin 3`) with unit edge weights (`φ_{uv} = 1` for `u ≠ v`) and the
2-part partition `X = {0, 1}`, `Y = {2}`, the spanning tree `F` with edges `{0, 1}` and `{1, 2}`
is a minimal principal of `F' = ⊤` on `{X, Y}` (`k = 1`). Its unique cross-edge `(1, 2)` has
weight `φ_{12} = 1 = φ^ℵ_{XY}`, whereas `ν_{XY} = 2 ≠ 1 = φ_{12}` (the correct relation is
`ν_X + φ_{xy} = ν_{XY}`, i.e. `1 + 1 = 2`). -/
theorem theorem1'_literal_counterexample_finThree :
    let X : finThreePartition.parts :=
      ⟨finThreePartX, (mem_finThreePartition_parts finThreePartX).mpr (Or.inl rfl)⟩
    let Y : finThreePartition.parts :=
      ⟨finThreePartY, (mem_finThreePartition_parts finThreePartY).mpr (Or.inr rfl)⟩
    ∃ F' : (undirectedSplittingGraph (⊤ : SimpleGraph (Fin 3)) finThreePartition).Subgraph,
      IsUndirectedMinimalPrincipal (⊤ : SimpleGraph (Fin 3)) finThreeUnitWeight
        finThreePartition F' finThreeTreeF ∧
      F'.Adj X Y ∧
      (1 : Fin 3) ∈ X.1 ∧ (2 : Fin 3) ∈ Y.1 ∧ finThreeTreeF.Adj 1 2 ∧
      (finThreeUnitWeight 1 2 : WithTop ℝ) ≠
        undirectedPartitionEdgeTreeWeight (⊤ : SimpleGraph (Fin 3)) finThreeUnitWeight
          (X.1 : Set (Fin 3)) (Y.1 : Set (Fin 3)) := by
  intro X Y
  have hF_acyc : finThreeTreeF.coe.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro ⟨u, hu⟩ c hc
    have hlen_ge := hc.three_le_length
    have hnd := hc.isTrail.edges_nodup
    have hsub : c.edges.toFinset ⊆
        ({s((⟨0, trivial⟩ : finThreeTreeF.verts), ⟨1, trivial⟩),
          s(⟨1, trivial⟩, ⟨2, trivial⟩)} : Finset _) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj := c.adj_of_mem_edges (List.mem_toFinset.mp he)
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        simp only [SimpleGraph.Subgraph.coe_adj, finThreeTreeF] at hadj
        fin_cases a <;> fin_cases b
        all_goals first
          | exact absurd hadj (by decide)
          | exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
          | exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr Sym2.eq_swap)
          | exact Finset.mem_insert_self _ _
          | exact Finset.mem_insert.mpr (Or.inl Sym2.eq_swap)
    have hcard_edges : c.edges.length ≤ 2 := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hlen_edges := SimpleGraph.Walk.length_edges c
    omega
  have hF_div :
      IsDivisibleSimpleForest (⊤ : SimpleGraph (Fin 3)) finThreeTreeF finThreePartition := by
    refine ⟨rfl, hF_acyc, fun Z hZ ↦ ?_⟩
    rw [mem_finThreePartition_parts] at hZ
    rcases hZ with rfl | rfl
    · exact ⟨by ext z; simp [finThreeTreeF], finThreeTreeF_induce_X_isTree⟩
    · exact ⟨by ext z; simp [finThreeTreeF], finThreeTreeF_induce_Y_isTree⟩
  let F' := hF_div.splittingSubgraph
  have hXY : F'.Adj X Y :=
    ⟨by decide, 1, by decide, 2, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have : Nonempty finThreeTreeF.verts := ⟨⟨0, trivial⟩⟩
  have hF_conn : finThreeTreeF.coe.Connected :=
    { preconnected := fun u v ↦ by
        have h01 : finThreeTreeF.coe.Adj ⟨0, trivial⟩ ⟨1, trivial⟩ := Or.inl ⟨rfl, rfl⟩
        have h12 : finThreeTreeF.coe.Adj ⟨1, trivial⟩ ⟨2, trivial⟩ :=
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        fin_cases u <;> fin_cases v
        · exact ⟨.nil⟩
        · exact ⟨.cons h01 .nil⟩
        · exact ⟨.cons h01 (.cons h12 .nil)⟩
        · exact ⟨.cons h01.symm .nil⟩
        · exact ⟨.nil⟩
        · exact ⟨.cons h12 .nil⟩
        · exact ⟨.cons h12.symm (.cons h01.symm .nil)⟩
        · exact ⟨.cons h12.symm .nil⟩
        · exact ⟨.nil⟩ }
  have hF_k1 : finThreeTreeF ∈ kSimpleForests (⊤ : SimpleGraph (Fin 3)) 1 := by
    refine ⟨rfl, hF_acyc, ?_⟩
    have : Nonempty finThreeTreeF.coe.ConnectedComponent :=
      ⟨finThreeTreeF.coe.connectedComponentMk ⟨0, trivial⟩⟩
    have : Subsingleton finThreeTreeF.coe.ConnectedComponent :=
      ⟨fun c₁ c₂ ↦ by
        obtain ⟨u, rfl⟩ := c₁.exists_rep; obtain ⟨v, rfl⟩ := c₂.exists_rep
        exact SimpleGraph.ConnectedComponent.sound (hF_conn u v)⟩
    exact Nat.card_unique
  have hF'_k1 : F' ∈
      kSimpleForests (undirectedSplittingGraph (⊤ : SimpleGraph (Fin 3)) finThreePartition) 1 :=
    IsDivisibleSimpleForest.splitting_mem_kSimpleForests ⟨hF_k1, hF_div⟩
  have hprin : IsUndirectedPrincipal (⊤ : SimpleGraph (Fin 3)) finThreePartition F' finThreeTreeF :=
    ⟨hF_div, (rfl : F'.spanningCoe = simpleForestSplitting finThreeTreeF finThreePartition)⟩
  have hmin : IsUndirectedMinimalPrincipal (⊤ : SimpleGraph (Fin 3)) finThreeUnitWeight
      finThreePartition F' finThreeTreeF := by
    refine ⟨hprin, fun G hGprin ↦ ?_⟩
    rw [finThree_wt_F]
    have hGk : G ∈ kSimpleForests (⊤ : SimpleGraph (Fin 3)) 1 := hGprin.to_kSimpleForest hF'_k1
    have hG_count := hGk.2.1.ncard_edgeSet_add_card_connectedComponent
    have hG_verts : Nat.card G.verts = 3 := by
      rw [hGk.1, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hGk.2.2, hG_verts] at hG_count
    have hG_edges : G.coe.edgeSet.ncard = 2 := by omega
    have hG_wt : undirectedTotalWeight G finThreeUnitWeight = 2 := by
      have h1 : undirectedTotalWeight G finThreeUnitWeight =
          ∑ e ∈ @Finset.filter (Sym2 (Fin 3))
            (fun e : Sym2 (Fin 3) ↦ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ Set.univ)
            (Classical.decPred _) Finset.univ, (1 : ℝ) := by
        rw [undirectedTotalWeight_def, undirectedEdgeWeight_def]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ, implies_true,
            and_true, SimpleGraph.Subgraph.mem_edgeSet] at he
          have huv : u ≠ v := (G.adj_sub he).ne
          simp only [symmEdgeFun_mk_of_symm finThreeUnitWeight_symm, finThreeUnitWeight, huv,
            ↓reduceIte]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hncard_fin : (@Finset.filter (Sym2 (Fin 3))
          (fun e : Sym2 (Fin 3) ↦ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ Set.univ)
          (Classical.decPred _) Finset.univ).card = G.coe.edgeSet.ncard := by
        rw [← Set.ncard_coe_finset]
        symm
        refine Set.ncard_congr (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
        · intro e he
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_univ,
            implies_true, and_true]
          induction e using Sym2.ind with | _ u v => exact he
        · intro e₁ e₂ _ _ hmap
          exact Sym2.map.injective Subtype.val_injective hmap
        · intro e he
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_univ,
            implies_true, and_true] at he
          induction e using Sym2.ind with
          | _ u v =>
            exact ⟨s(⟨u, G.edge_vert he⟩, ⟨v, G.edge_vert he.symm⟩), he, rfl⟩
      rw [hncard_fin, hG_edges]; norm_num
    linarith
  refine ⟨F', hmin, hXY, by decide, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
  change (finThreeUnitWeight 1 2 : WithTop ℝ) ≠
    undirectedPartitionEdgeTreeWeight (⊤ : SimpleGraph (Fin 3)) finThreeUnitWeight
      (finThreePartX : Set (Fin 3)) (finThreePartY : Set (Fin 3))
  have hw12 : finThreeUnitWeight 1 2 = 1 := by simp [finThreeUnitWeight]
  rw [hw12]
  intro heq
  have hle2 := heq ▸ finThree_two_le_partitionEdgeTreeWeight
  exact not_le.mpr (WithTop.coe_lt_coe.mpr (by norm_num : (1 : ℝ) < 2)) hle2

end Counterexample

end UndirectedTheorems

end Papers.arxiv_2507_11909

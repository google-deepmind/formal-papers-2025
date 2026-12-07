module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.StringAndIntegrateZ

/-!
# Constructible Graphs with Spin and the Cat-Eye Reduction Sequence

Formalizes Section 10 of `arXiv:2504.05850v2` (`gft2.tex:1574--1940`):

* **Graph isomorphism & logarithmic divergence** (`gft2.tex:1386--1387, 1908--1933`):
  - `SpinGraphIso`: isomorphism of spin Feynman graphs preserving all edge attributes AND spin
    index wiring (`wiring_eq`).
  - `IsLogDivergent`: period-level logarithmic scaling weight $N_G = 0$.
  - `IsLogDivergentThreePt`: three-point subgraph logarithmic-divergence criterion (no power-law
    internal UV, external-pair two-point UV, or internal IR subdivergences), invariant under
    $S_3$ external relabelings (`isLogDivergentThreePt_permuteExternal`).
* **Reduction steps `(R1)`--`(R4)` & irreducible kernels** (`\label{defconstructible}`,
  `gft2.tex:1914--1927`):
  - `(R1)` external edge detection and deletion (`isExternalEdge`, `deleteScalarEdge`);
  - `(R2)` nontrivial product factorization (`HasProductFactorization`,
    `hasProductFactorization_disjointUnionGraph`);
  - `(R3)` internal two-point subgraph cut (`TwoPointSubgraphCut`) and genuine two-point
    insertion (`insertTwoPtSubgraph`, `insertTwoPtSubgraph_twoPointCut`);
  - `(R4)` isolated external pendant of general spin $s$ and weight
    $1 - k/\lambda + s/(2\lambda)$ for $k \le (D - 4)/2 + 1$ (`IsReduciblePendant`,
    `appendPendantEdgeGraph`, `appendPendantEdgeGraph_isReduciblePendant`).
* **Recursive constructibility** (`\label{defconstructible}`, `gft2.tex:1928--1933`):
  mutual inductive `ConstructibleThreePt` / `ConstructibleScalarPeriod` together with
  `IsConstructibleGraphicalFunction`.
* **Worked examples**:
  - Figure `fig:GFreduction` (`gft2.tex:1578--1904`): explicit 9-step construction of the
    cat-eye $\phi^4$ three-point graph `catEye3Pt`, proving
    `IsConstructibleGraphicalFunction 4 catEye3Pt` and `catEye_counts` (`scalingWeight 4
    catEye2Pt = 1`).
  - Complete $K_4$ period witness `k4PeriodGraph`: `scalingWeight 4 (onePointGraph
    k4PeriodGraph 0) = 0` and `ConstructibleScalarPeriod 4 k4PeriodGraph` via `ofThreePt`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 10
(`\label{construct}`, `\label{fig:GFreduction}`, `\label{defconstructible}`, lines 1574--1940).
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Set
open scoped BigOperators

/-! ### 1. Graph isomorphism, logarithmic divergence, and $S_3$ relabeling -/

/-- Period-level logarithmic divergence $N_G = 0$ (`gft2.tex:426`). -/
def IsLogDivergent {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    (G : SpinFeynmanGraph Vext Vint E I C) : Prop :=
  scalingWeight D G = 0

theorem isLogDivergent_def {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    (G : SpinFeynmanGraph Vext Vint E I C) :
    IsLogDivergent D G ↔ scalingWeight D G = 0 := Iff.rfl

/-- Relabeling external vertices preserves `IsLogDivergent` (`gft2.tex:1908--1913`). -/
theorem isLogDivergent_permuteExternal {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint]
    [Fintype E] (G : SpinFeynmanGraph Vext Vint E I C) (σ : Equiv.Perm Vext) :
    IsLogDivergent D (permuteExternal G σ) ↔ IsLogDivergent D G := by
  simp only [isLogDivergent_def, scalingWeight_permuteExternal]

/-- Adding an edge of weight zero preserves `IsLogDivergent`. -/
theorem isLogDivergent_addExternalEdge_zero {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint]
    [Fintype E] (G : SpinFeynmanGraph Vext Vint E I C) (a b : Vext) (kind : PropagatorKind)
    (spin : ℕ) :
    IsLogDivergent D (addExternalEdge G a b 0 kind spin) ↔ IsLogDivergent D G := by
  simp only [isLogDivergent_def, scalingWeight_addExternalEdge, add_zero]

/-- Disjoint union of two graphs with $N = 0$ has $N = 0$. -/
theorem isLogDivergent_disjointUnionGraph {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (D : ℕ) [Fintype Vint₁] [Fintype Vint₂] [Fintype E₁] [Fintype E₂]
    {G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁} {G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂}
    (h₁ : IsLogDivergent D G₁) (h₂ : IsLogDivergent D G₂) :
    IsLogDivergent D (disjointUnionGraph G₁ G₂) := by
  rw [isLogDivergent_def, scalingWeight_disjointUnionGraph, (isLogDivergent_def D G₁).mp h₁,
    (isLogDivergent_def D G₂).mp h₂, add_zero]

/-- Pointwise isomorphism between two spin Feynman graphs preserving all edge attributes and
spin-index wiring (`gft2.tex:1908--1913`). -/
structure SpinGraphIso {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁)
    (G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂) where
  /-- Bijection on internal vertices. -/ vEquiv : Vint₁ ≃ Vint₂
  /-- Bijection on edges. -/ eEquiv : E₁ ≃ E₂
  /-- Bijection on open spin indices. -/ iEquiv : I₁ ≃ I₂
  /-- Bijection on internal contraction slots. -/ cEquiv : C₁ ≃ C₂
  /-- Preservation of edge source, target, weight, kind, and spin. -/
  edge_eq : ∀ e : E₁, G₂.edge (eEquiv e) =
    ⟨Sum.map id vEquiv (G₁.edge e).src, Sum.map id vEquiv (G₁.edge e).dst,
      (G₁.edge e).weight, (G₁.edge e).kind, (G₁.edge e).spin⟩
  /-- Preservation of spin-index wiring across `eEquiv`, `iEquiv`, and `cEquiv`. -/
  wiring_eq : ∀ (e : E₁) (j : Fin (G₁.edge e).spin),
    G₂.wiring ⟨eEquiv e, Fin.cast (congrArg SpinEdge.spin (edge_eq e)).symm j⟩ =
      Sum.map iEquiv (Prod.map cEquiv id) (G₁.wiring ⟨e, j⟩)

/-- Edges of `G` with both endpoints in the internal vertex subset `S`. -/
def internalEdgesInside {Vint E I C : Type*} [Fintype E] [DecidableEq Vint]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (S : Finset Vint) : Finset E :=
  Finset.univ.filter fun e ↦
    (∃ v ∈ S, (G.edge e).src = Sum.inr v) ∧ (∃ w ∈ S, (G.edge e).dst = Sum.inr w)

/-- Edges of `G` with both endpoints in `V ∪ {a, b}` for external vertices `a, b : Fin 3`. -/
def extPairEdgesInside {Vint E I C : Type*} [Fintype E] [DecidableEq Vint]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (a b : Fin 3) (V : Finset Vint) : Finset E :=
  Finset.univ.filter fun e ↦
    ((G.edge e).src = Sum.inl a ∨ (G.edge e).src = Sum.inl b ∨
      ∃ v ∈ V, (G.edge e).src = Sum.inr v) ∧
    ((G.edge e).dst = Sum.inl a ∨ (G.edge e).dst = Sum.inl b ∨
      ∃ w ∈ V, (G.edge e).dst = Sum.inr w)

/-- Edges of `G` with at least one endpoint in the internal vertex subset `S`. -/
def edgesTouching {Vint E I C : Type*} [Fintype E] [DecidableEq Vint]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (S : Finset Vint) : Finset E :=
  Finset.univ.filter fun e ↦
    (∃ v ∈ S, (G.edge e).src = Sum.inr v) ∨ (∃ w ∈ S, (G.edge e).dst = Sum.inr w)

/-- Logarithmic-divergence power-counting condition for a three-point graphical function
(`gft2.tex:1365--1388, 1930`):
1. Every nonempty internal vertex subset `S` has internal UV weight $\le 0$;
2. Every induced two-point subgraph $G[V \cup \{a, b\}]$ ($a \ne b \in \{0,1,z\}$) has scaling
   weight $\le 1 + 1/\lambda = (\lambda + 1)/\lambda$ (at worst logarithmic singularities as
   $z \to 0, 1, \infty$);
3. Every nonempty internal vertex subset `S` has IR weight $\ge 0$ at infinity. -/
def IsLogDivergentThreePt {Vint E I C : Type*} (D : ℕ) [Fintype E]
    [DecidableEq Vint] (G : SpinFeynmanGraph (Fin 3) Vint E I C) : Prop :=
  (∀ S : Finset Vint, S.Nonempty →
    (∑ e ∈ internalEdgesInside G S, (G.edge e).weight) -
      (lambdaDim D + 1) / lambdaDim D * ((S.card : ℝ) - 1) ≤ 0) ∧
  (∀ (a b : Fin 3), a ≠ b → ∀ V : Finset Vint,
    (∑ e ∈ extPairEdgesInside G a b V, (G.edge e).weight) -
      (lambdaDim D + 1) / lambdaDim D * (V.card : ℝ) ≤ (lambdaDim D + 1) / lambdaDim D) ∧
  (∀ S : Finset Vint, S.Nonempty →
    0 ≤ (∑ e ∈ edgesTouching G S, (G.edge e).weight) -
      (lambdaDim D + 1) / lambdaDim D * (S.card : ℝ))

private lemma internalEdgesInside_permuteExternal {Vint E I C : Type*} [Fintype E]
    [DecidableEq Vint] (G : SpinFeynmanGraph (Fin 3) Vint E I C) (σ : Equiv.Perm (Fin 3))
    (S : Finset Vint) :
    internalEdgesInside (permuteExternal G σ) S = internalEdgesInside G S := by
  ext e
  simp only [internalEdgesInside, Finset.mem_filter, Finset.mem_univ, true_and,
    permuteExternal_edge]
  constructor <;> rintro ⟨⟨v, hv, hsrc⟩, ⟨w, hw, hdst⟩⟩
  · refine ⟨⟨v, hv, ?_⟩, ⟨w, hw, ?_⟩⟩
    · rcases hx : (G.edge e).src with a | u
      · simp [hx] at hsrc
      · simp only [hx, Sum.map_inr, id_eq, Sum.inr.injEq] at hsrc
        exact congrArg Sum.inr hsrc
    · rcases hx : (G.edge e).dst with a | u
      · simp [hx] at hdst
      · simp only [hx, Sum.map_inr, id_eq, Sum.inr.injEq] at hdst
        exact congrArg Sum.inr hdst
  · exact ⟨⟨v, hv, by simp [hsrc]⟩, ⟨w, hw, by simp [hdst]⟩⟩

private lemma edgesTouching_permuteExternal {Vint E I C : Type*} [Fintype E] [DecidableEq Vint]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (σ : Equiv.Perm (Fin 3)) (S : Finset Vint) :
    edgesTouching (permuteExternal G σ) S = edgesTouching G S := by
  ext e
  simp only [edgesTouching, Finset.mem_filter, Finset.mem_univ, true_and, permuteExternal_edge]
  constructor
  · rintro (⟨v, hv, hsrc⟩ | ⟨w, hw, hdst⟩)
    · left; refine ⟨v, hv, ?_⟩
      rcases hx : (G.edge e).src with a | u
      · simp [hx] at hsrc
      · simp only [hx, Sum.map_inr, id_eq, Sum.inr.injEq] at hsrc
        exact congrArg Sum.inr hsrc
    · right; refine ⟨w, hw, ?_⟩
      rcases hx : (G.edge e).dst with a | u
      · simp [hx] at hdst
      · simp only [hx, Sum.map_inr, id_eq, Sum.inr.injEq] at hdst
        exact congrArg Sum.inr hdst
  · rintro (⟨v, hv, hsrc⟩ | ⟨w, hw, hdst⟩)
    · left; exact ⟨v, hv, by simp [hsrc]⟩
    · right; exact ⟨w, hw, by simp [hdst]⟩

private lemma extPairEdgesInside_permuteExternal {Vint E I C : Type*} [Fintype E]
    [DecidableEq Vint] (G : SpinFeynmanGraph (Fin 3) Vint E I C) (σ : Equiv.Perm (Fin 3))
    (a b : Fin 3) (V : Finset Vint) :
    extPairEdgesInside (permuteExternal G σ) a b V =
      extPairEdgesInside G (σ.symm a) (σ.symm b) V := by
  ext e
  simp only [extPairEdgesInside, Finset.mem_filter, Finset.mem_univ, true_and,
    permuteExternal_edge]
  have hmem : ∀ x : Fin 3 ⊕ Vint,
      (Sum.map σ id x = Sum.inl a ∨ Sum.map σ id x = Sum.inl b ∨
        ∃ v ∈ V, Sum.map σ id x = Sum.inr v) ↔
      (x = Sum.inl (σ.symm a) ∨ x = Sum.inl (σ.symm b) ∨ ∃ v ∈ V, x = Sum.inr v) := by
    rintro (c | u)
    · simp only [Sum.map_inl, Sum.inl.injEq, reduceCtorEq, ← Equiv.eq_symm_apply]
    · simp
  exact and_congr (hmem _) (hmem _)

/-- `IsLogDivergentThreePt` is invariant under all $S_3$ permutations of the external vertices
(`gft2.tex:1908--1913`). -/
theorem isLogDivergentThreePt_permuteExternal {Vint E I C : Type*} (D : ℕ)
    [Fintype E] [DecidableEq Vint] (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (σ : Equiv.Perm (Fin 3)) :
    IsLogDivergentThreePt D (permuteExternal G σ) ↔ IsLogDivergentThreePt D G := by
  have hw : ∀ e : E, ((permuteExternal G σ).edge e).weight = (G.edge e).weight := fun e ↦ by
    rw [permuteExternal_edge]
  constructor
  · rintro ⟨huv, h2pt, hir⟩
    refine ⟨fun S hS ↦ ?_, fun a b hab V ↦ ?_, fun S hS ↦ ?_⟩
    · have h := huv S hS
      simpa only [internalEdgesInside_permuteExternal, hw] using h
    · have h := h2pt (σ a) (σ b) (σ.injective.ne hab) V
      simpa only [extPairEdgesInside_permuteExternal, σ.symm_apply_apply, hw] using h
    · have h := hir S hS
      simpa only [edgesTouching_permuteExternal, hw] using h
  · rintro ⟨huv, h2pt, hir⟩
    refine ⟨fun S hS ↦ ?_, fun a b hab V ↦ ?_, fun S hS ↦ ?_⟩
    · simpa only [internalEdgesInside_permuteExternal, hw] using huv S hS
    · simpa only [extPairEdgesInside_permuteExternal, hw] using
        h2pt (σ.symm a) (σ.symm b) (σ.symm.injective.ne hab) V
    · simpa only [edgesTouching_permuteExternal, hw] using hir S hS

/-- Empty three-point graphical function (`Empty` internal vertices, `Empty` edges):
its graphical function equals identically `1` (`gft2.tex:1901, 1930`). -/
def emptyThreePtGraph : SpinFeynmanGraph (Fin 3) Empty Empty Empty Empty where
  edge := Empty.elim
  wiring :=
    { toFun := fun s ↦ s.1.elim
      invFun := fun s ↦ match s with | Sum.inl i => i.elim | Sum.inr (c, _) => c.elim
      left_inv := fun s ↦ s.1.elim
      right_inv := fun s ↦ match s with | Sum.inl i => i.elim | Sum.inr (c, _) => c.elim }

@[simp] theorem scalingWeight_emptyThreePtGraph (D : ℕ) :
    scalingWeight D emptyThreePtGraph = 0 := by
  rw [scalingWeight_def]
  simp

theorem isLogDivergentThreePt_empty {D : ℕ} (hD : 3 ≤ D) :
    IsLogDivergentThreePt D emptyThreePtGraph := by
  have hlam : 0 < lambdaDim D := by
    rw [lambdaDim_def]
    have hD' : (3 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  refine ⟨fun S hS ↦ False.elim (Empty.elim hS.choose), fun a b _ V ↦ ?_,
    fun S hS ↦ False.elim (Empty.elim hS.choose)⟩
  have hV : V = ∅ := Finset.eq_empty_of_forall_notMem fun x ↦ Empty.elim x
  have hE : extPairEdgesInside emptyThreePtGraph a b V = ∅ :=
    Finset.eq_empty_of_forall_notMem fun e ↦ Empty.elim e
  rw [hE, hV, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
  positivity

private lemma emptyThreePtGraph_volume_univ {D : ℕ} :
    (volume (Set.univ : Set (Empty → EuclideanSpace ℝ (Fin D)))) = 1 := by
  change Measure.pi (fun _ ↦ volume) Set.univ = 1
  rw [Measure.pi_univ]; simp

/-- The trivial empty graphical function equals `1` everywhere (`gft2.tex:1901`). -/
theorem graphicalFunction_emptyThreePtGraph {D : ℕ} (hD : 2 ≤ D) (z : ℂ) :
    graphicalFunction D hD emptyThreePtGraph z Empty.elim = 1 := by
  rw [graphicalFunction_def, threePointIntegral_def, feynmanIntegral_def, Fintype.card_empty,
    Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul]
  have hfn : feynmanIntegrand D emptyThreePtGraph ![0, frameZ1 D hD, frameZ2 D hD z]
      Empty.elim = fun _ ↦ (1 : ℝ) := by
    ext u; rw [feynmanIntegrand_def, Fintype.sum_unique, Fintype.prod_empty]
  rw [hfn, integral_const, Measure.real_def, emptyThreePtGraph_volume_univ,
    ENNReal.toReal_one, smul_eq_mul, mul_one]

/-- Fundamental two-vertex period graph (`defconstructible` rule 2, `gft2.tex:1931`): two
vertices `Fin 2`, one edge `(0, 1)` of weight `w`, kind `kind`, and spin `0`. -/
def twoVertexPeriodGraph (w : ℝ) (kind : PropagatorKind) :
    PeriodSpinGraph (Fin 2) Unit Empty Empty where
  edge _ := ⟨0, 1, w, kind, 0⟩
  wiring :=
    { toFun := fun s ↦ False.elim (Nat.not_lt_zero s.2.1 s.2.2)
      invFun := fun s ↦ match s with | Sum.inl i => i.elim | Sum.inr (c, _) => c.elim
      left_inv := fun s ↦ False.elim (Nat.not_lt_zero s.2.1 s.2.2)
      right_inv := fun s ↦ match s with | Sum.inl i => i.elim | Sum.inr (c, _) => c.elim }

/-! ### 2. Reduction steps `(R1)`--`(R4)` and recursive constructibility
(`\label{defconstructible}`) -/

/-- `(R1)` predicate: whether an edge joins two external vertices `Fin 3` (`gft2.tex:1917`). -/
def isExternalEdge {Vint : Type*} (e : SpinEdge (Fin 3 ⊕ Vint)) : Bool :=
  match e.src, e.dst with
  | Sum.inl _, Sum.inl _ => true
  | _, _ => false

theorem isExternalEdge_addExternalEdge_inr {Vint E I C : Type*}
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (a b : Fin 3) (w : ℝ) (kind : PropagatorKind)
    (spin : ℕ) (u : Unit) :
    isExternalEdge ((addExternalEdge G a b w kind spin).edge (Sum.inr u)) = true := by
  rw [addExternalEdge_edge_inr]; rfl

/-- Deleting an edge `e₀` from a three-point graph (`(R1)`, `gft2.tex:1917`), applicable when `e₀`
carries zero spin slots. -/
def deleteScalarEdge {Vint E I C : Type*} (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e₀ : E)
    (hsp : (G.edge e₀).spin = 0) :
    SpinFeynmanGraph (Fin 3) Vint {e : E // e ≠ e₀} I C where
  edge e := G.edge e.1
  wiring :=
    { toFun := fun s ↦ G.wiring ⟨s.1.1, s.2⟩
      invFun := fun s ↦
        let p := G.wiring.symm s
        have hp : p.1 ≠ e₀ := fun he ↦ Nat.not_lt_zero p.2.1 (lt_of_lt_of_eq p.2.2 (he ▸ hsp))
        ⟨⟨p.1, hp⟩, p.2⟩
      left_inv := fun s ↦ by
        rcases s with ⟨⟨e, he⟩, j⟩
        dsimp only
        rcases q : G.wiring.symm (G.wiring ⟨e, j⟩) with ⟨e', j'⟩
        have h' : (⟨e', j'⟩ : Σ x : E, Fin (G.edge x).spin) = ⟨e, j⟩ := by
          simpa [q] using G.wiring.symm_apply_apply ⟨e, j⟩
        have he' : e' = e := congrArg Sigma.fst h'
        subst he'
        have hj' : j' = j := eq_of_heq (Sigma.ext_iff.mp h').2
        subst hj'; rfl
      right_inv := fun s ↦ by dsimp only; exact G.wiring.apply_symm_apply s }

/-- `(R2)` nontrivial product factorization (`gft2.tex:1918`): `G` splits as a disjoint union of
two nonempty components meeting only at the external vertices `Fin 3`, with no edge or internal
spin contraction crossing between the two sides. -/
def HasProductFactorization {Vint E I C : Type*}
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) : Prop :=
  ∃ (S : Finset Vint) (F : Finset E),
    (S.Nonempty ∨ F.Nonempty) ∧
    ((∃ v : Vint, v ∉ S) ∨ (∃ e : E, e ∉ F)) ∧
    (∀ e : E,
      (∀ v : Vint, (G.edge e).src = Sum.inr v → (e ∈ F ↔ v ∈ S)) ∧
      (∀ v : Vint, (G.edge e).dst = Sum.inr v → (e ∈ F ↔ v ∈ S))) ∧
    (∀ (c : C) (e₁ e₂ : E) (j₁ : Fin (G.edge e₁).spin) (j₂ : Fin (G.edge e₂).spin),
      G.wiring ⟨e₁, j₁⟩ = Sum.inr (c, false) →
      G.wiring ⟨e₂, j₂⟩ = Sum.inr (c, true) →
      (e₁ ∈ F ↔ e₂ ∈ F))

/-- Any nontrivial disjoint union `disjointUnionGraph G₁ G₂` satisfies `(R2)` product
factorization (`gft2.tex:1918`). -/
theorem hasProductFactorization_disjointUnionGraph {Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    [Finite Vint₁] [Finite E₁]
    (G₁ : SpinFeynmanGraph (Fin 3) Vint₁ E₁ I₁ C₁)
    (G₂ : SpinFeynmanGraph (Fin 3) Vint₂ E₂ I₂ C₂)
    (h₁ : Nonempty Vint₁ ∨ Nonempty E₁) (h₂ : Nonempty Vint₂ ∨ Nonempty E₂) :
    HasProductFactorization (disjointUnionGraph G₁ G₂) := by
  classical
  have : Fintype Vint₁ := Fintype.ofFinite Vint₁
  have : Fintype E₁ := Fintype.ofFinite E₁
  refine ⟨Finset.univ.image Sum.inl, Finset.univ.image Sum.inl, ?_, ?_, ?_, ?_⟩
  · rcases h₁ with h₁ | h₁
    · obtain ⟨v⟩ := h₁
      exact Or.inl ⟨Sum.inl v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    · obtain ⟨e⟩ := h₁
      exact Or.inr ⟨Sum.inl e, Finset.mem_image_of_mem _ (Finset.mem_univ e)⟩
  · rcases h₂ with h₂ | h₂
    · obtain ⟨v⟩ := h₂
      exact Or.inl ⟨Sum.inr v, by simp⟩
    · obtain ⟨e⟩ := h₂
      exact Or.inr ⟨Sum.inr e, by simp⟩
  · intro e
    rcases e with e₁ | e₂
    · simp only [disjointUnionGraph_edge_inl, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro v hv
        rcases hsrc : (G₁.edge e₁).src with a | u
        · simp [hsrc] at hv
        · simp only [hsrc, Sum.elim_inr, Sum.inr.injEq] at hv
          exact ⟨fun _ ↦ ⟨u, hv⟩, fun _ ↦ ⟨e₁, rfl⟩⟩
      · intro v hv
        rcases hdst : (G₁.edge e₁).dst with a | u
        · simp [hdst] at hv
        · simp only [hdst, Sum.elim_inr, Sum.inr.injEq] at hv
          exact ⟨fun _ ↦ ⟨u, hv⟩, fun _ ↦ ⟨e₁, rfl⟩⟩
    · simp only [disjointUnionGraph_edge_inr, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro v hv
        rcases hsrc : (G₂.edge e₂).src with a | u
        · simp [hsrc] at hv
        · simp only [hsrc, Sum.elim_inr, Sum.inr.injEq] at hv
          subst hv; simp
      · intro v hv
        rcases hdst : (G₂.edge e₂).dst with a | u
        · simp [hdst] at hv
        · simp only [hdst, Sum.elim_inr, Sum.inr.injEq] at hv
          subst hv; simp
  · intro c e₁ e₂ j₁ j₂ h1 h2
    rcases c with c₁ | c₂
    · rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
      · simp
      · exfalso
        have h := disjointUnionGraph_wiring_inr G₁ G₂ e₂ j₂
        rw [h2] at h
        cases h' : G₂.wiring ⟨e₂, j₂.cast (disjointUnionGraph_spin_inr G₁ G₂ e₂)⟩ with
        | inl i => simp [h'] at h
        | inr cb => simp [h'] at h
      · exfalso
        have h := disjointUnionGraph_wiring_inr G₁ G₂ e₁ j₁
        rw [h1] at h
        cases h' : G₂.wiring ⟨e₁, j₁.cast (disjointUnionGraph_spin_inr G₁ G₂ e₁)⟩ with
        | inl i => simp [h'] at h
        | inr cb => simp [h'] at h
      · simp
    · rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
      · exfalso
        have h := disjointUnionGraph_wiring_inl G₁ G₂ e₁ j₁
        rw [h1] at h
        cases h' : G₁.wiring ⟨e₁, j₁.cast (disjointUnionGraph_spin_inl G₁ G₂ e₁)⟩ with
        | inl i => simp [h'] at h
        | inr cb => simp [h'] at h
      · exfalso
        have h := disjointUnionGraph_wiring_inl G₁ G₂ e₁ j₁
        rw [h1] at h
        cases h' : G₁.wiring ⟨e₁, j₁.cast (disjointUnionGraph_spin_inl G₁ G₂ e₁)⟩ with
        | inl i => simp [h'] at h
        | inr cb => simp [h'] at h
      · exfalso
        have h := disjointUnionGraph_wiring_inl G₁ G₂ e₂ j₂
        rw [h2] at h
        cases h' : G₁.wiring ⟨e₂, j₂.cast (disjointUnionGraph_spin_inl G₁ G₂ e₂)⟩ with
        | inl i => simp [h'] at h
        | inr cb => simp [h'] at h
      · simp

/-- `(R4)` isolated pendant predicate (`gft2.tex:1920`): external vertex `v_ext` has no incident
edge other than `e₀`, which connects `v_ext` to internal `v_int` with weight
$1 - k/\lambda + |\alpha|/(2\lambda)$ for some $k \le n + 1$. -/
def IsReduciblePendant {Vint E I C : Type*} (D : ℕ)
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (v_ext : Fin 3) (v_int : Vint) (e₀ : E)
    (n : ℕ) : Prop :=
  ((G.edge e₀).src = Sum.inl v_ext ∧ (G.edge e₀).dst = Sum.inr v_int ∨
   (G.edge e₀).src = Sum.inr v_int ∧ (G.edge e₀).dst = Sum.inl v_ext) ∧
  (∀ e : E, e ≠ e₀ → (G.edge e).src ≠ Sum.inl v_ext ∧ (G.edge e).dst ≠ Sum.inl v_ext) ∧
  ∃ k : ℕ, k ≤ n + 1 ∧
    (G.edge e₀).weight = 1 - (k : ℝ) / lambdaDim D + ((G.edge e₀).spin : ℝ) / (2 * lambdaDim D)

private def pendantVtxMap {Vint : Type*} : Fin 3 ⊕ Vint → Fin 3 ⊕ Option Vint
  | Sum.inl 0 => Sum.inl 0
  | Sum.inl 1 => Sum.inl 1
  | Sum.inl 2 => Sum.inr none
  | Sum.inr v => Sum.inr (some v)

private lemma pendantVtxMap_ne_inl_two {Vint : Type*} (x : Fin 3 ⊕ Vint) :
    pendantVtxMap x ≠ Sum.inl 2 := by
  rcases x with a | v
  · fin_cases a <;> simp [pendantVtxMap]
  · simp [pendantVtxMap]

/-- General `(R4)` pendant attachment with arbitrary spin `s : ℕ` (`gft2.tex:1395, 1920`):
converts external vertex `2` ($z$) into internal `none` and attaches an edge of spin `s` and
weight $1 - k/\lambda + s/(2\lambda)$ to the new external vertex `2`, adding `Fin s` open spin
indices. -/
def appendPendantEdgeGraph {Vint E I C : Type*} (D : ℕ) (k : ℕ)
    (kind : PropagatorKind) (s : ℕ) (G : SpinFeynmanGraph (Fin 3) Vint E I C) :
    SpinFeynmanGraph (Fin 3) (Option Vint) (E ⊕ Unit) (I ⊕ Fin s) C where
  edge e := match e with
    | Sum.inl e' => ⟨pendantVtxMap (G.edge e').src, pendantVtxMap (G.edge e').dst,
        (G.edge e').weight, (G.edge e').kind, (G.edge e').spin⟩
    | Sum.inr () => ⟨Sum.inr none, Sum.inl 2,
        1 - (k : ℝ) / lambdaDim D + (s : ℝ) / (2 * lambdaDim D), kind, s⟩
  wiring :=
    { toFun := fun p ↦ match p with
        | ⟨Sum.inl e', j⟩ => match G.wiring ⟨e', j⟩ with
            | Sum.inl i => Sum.inl (Sum.inl i)
            | Sum.inr cb => Sum.inr cb
        | ⟨Sum.inr (), j⟩ => Sum.inl (Sum.inr j)
      invFun := fun t ↦ match t with
        | Sum.inl (Sum.inl i) =>
            ⟨Sum.inl (G.wiring.symm (Sum.inl i)).1, (G.wiring.symm (Sum.inl i)).2⟩
        | Sum.inl (Sum.inr j) => ⟨Sum.inr (), j⟩
        | Sum.inr cb =>
            ⟨Sum.inl (G.wiring.symm (Sum.inr cb)).1, (G.wiring.symm (Sum.inr cb)).2⟩
      left_inv := fun p ↦ by
        rcases p with ⟨e | u, j⟩
        · dsimp only
          cases hw : G.wiring ⟨e, j⟩ with
          | inl i =>
            dsimp only
            rcases q : G.wiring.symm (Sum.inl i) with ⟨e', j'⟩
            have h' : (⟨e', j'⟩ : Σ x : E, Fin (G.edge x).spin) = ⟨e, j⟩ := by
              rw [← q, ← hw]; exact G.wiring.symm_apply_apply ⟨e, j⟩
            have he' : e' = e := congrArg Sigma.fst h'
            subst he'
            have hj' : j' = j := eq_of_heq (Sigma.ext_iff.mp h').2
            subst hj'; rfl
          | inr cb =>
            dsimp only
            rcases q : G.wiring.symm (Sum.inr cb) with ⟨e', j'⟩
            have h' : (⟨e', j'⟩ : Σ x : E, Fin (G.edge x).spin) = ⟨e, j⟩ := by
              rw [← q, ← hw]; exact G.wiring.symm_apply_apply ⟨e, j⟩
            have he' : e' = e := congrArg Sigma.fst h'
            subst he'
            have hj' : j' = j := eq_of_heq (Sigma.ext_iff.mp h').2
            subst hj'; rfl
        · cases u; rfl
      right_inv := fun t ↦ by
        rcases t with (i | j) | cb
        · dsimp only
          have h := G.wiring.apply_symm_apply (Sum.inl i)
          simp only [Sigma.eta, h]
        · rfl
        · dsimp only
          have h := G.wiring.apply_symm_apply (Sum.inr cb)
          simp only [Sigma.eta, h] }

/-- Every `appendPendantEdgeGraph D k kind s G` with `k ≤ n + 1` satisfies the `(R4)` isolated
pendant predicate at external vertex `2` ($z$) (`gft2.tex:1920`). -/
theorem appendPendantEdgeGraph_isReduciblePendant {Vint E I C : Type*} (D : ℕ)
    {n : ℕ} (k : ℕ) (hk : k ≤ n + 1) (kind : PropagatorKind) (s : ℕ)
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) :
    IsReduciblePendant D (appendPendantEdgeGraph D k kind s G) 2 none (Sum.inr ()) n := by
  refine ⟨Or.inr ⟨?_, ?_⟩, fun e he ↦ ?_, ⟨k, hk, ?_⟩⟩
  · unfold appendPendantEdgeGraph; rfl
  · unfold appendPendantEdgeGraph; rfl
  · rcases e with e' | u
    · refine ⟨?_, ?_⟩
      · unfold appendPendantEdgeGraph; exact pendantVtxMap_ne_inl_two (G.edge e').src
      · unfold appendPendantEdgeGraph; exact pendantVtxMap_ne_inl_two (G.edge e').dst
    · exact absurd rfl he
  · unfold appendPendantEdgeGraph; rfl

/-- `(R3)` internal two-point subgraph cut inside a three-point graph (`gft2.tex:1919, 1923--1924`):
a nonempty set `S` of internal vertices having exactly two boundary attachment vertices `a, b`
outside `S`, isolating a closed two-point insertion whose Feynman integral reduces to scalar
coefficients and metric tensors. -/
structure TwoPointSubgraphCut {Vint E I C : Type*} [Fintype Vint] [Fintype E]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) where
  /-- Set of internal vertices forming the two-point insertion. -/ S : Finset Vint
  /-- First attachment vertex outside `S`. -/ a : Fin 3 ⊕ Vint
  /-- Second attachment vertex outside `S`. -/ b : Fin 3 ⊕ Vint
  /-- Distinct attachment endpoints. -/ hab : a ≠ b
  /-- First endpoint lies outside `S`. -/ ha : ∀ v ∈ S, a ≠ Sum.inr v
  /-- Second endpoint lies outside `S`. -/ hb : ∀ v ∈ S, b ≠ Sum.inr v
  /-- Nonempty internal cut. -/ hS : S.Nonempty
  /-- All edges crossing between `S` and its complement hit only `{a, b}`. -/
  cut_boundary : ∀ e : E,
    ((∃ v ∈ S, (G.edge e).src = Sum.inr v) ∧ (∀ v ∈ S, (G.edge e).dst ≠ Sum.inr v) →
      (G.edge e).dst = a ∨ (G.edge e).dst = b) ∧
    ((∃ v ∈ S, (G.edge e).dst = Sum.inr v) ∧ (∀ v ∈ S, (G.edge e).src ≠ Sum.inr v) →
      (G.edge e).src = a ∨ (G.edge e).src = b)

/-- Genuine `(R3)` two-point subgraph insertion (`gft2.tex:1919, 1923--1924`): replaces a scalar
edge `e₀` of `G` connecting `(a, b)` by the two-point subgraph obtained by deleting a scalar
closing edge `eClose` from a period graph `P` and identifying vertices `(u₀, u₁)` of `P` with
the endpoints `(a, b)` of `e₀`. -/
def insertTwoPtSubgraph {Vint E I C V₀ E₀ I₀ C₀ : Type*} [DecidableEq V₀]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e₀ : E) (hsp : (G.edge e₀).spin = 0)
    (P : PeriodSpinGraph V₀ E₀ I₀ C₀) (u₀ u₁ : V₀) (eClose : E₀)
    (hspClose : (P.edge eClose).spin = 0) :
    SpinFeynmanGraph (Fin 3) (Vint ⊕ {v : V₀ // v ≠ u₀ ∧ v ≠ u₁})
      ({e : E // e ≠ e₀} ⊕ {e : E₀ // e ≠ eClose}) (I ⊕ I₀) (C ⊕ C₀) where
  edge e :=
    let mapG : Fin 3 ⊕ Vint → Fin 3 ⊕ (Vint ⊕ {v : V₀ // v ≠ u₀ ∧ v ≠ u₁}) :=
      Sum.map id Sum.inl
    let mapP (v : V₀) : Fin 3 ⊕ (Vint ⊕ {v : V₀ // v ≠ u₀ ∧ v ≠ u₁}) :=
      if h0 : v = u₀ then mapG (G.edge e₀).src
      else if h1 : v = u₁ then mapG (G.edge e₀).dst
      else Sum.inr (Sum.inr ⟨v, h0, h1⟩)
    match e with
    | Sum.inl ⟨e₁, _⟩ =>
        ⟨mapG (G.edge e₁).src, mapG (G.edge e₁).dst,
          (G.edge e₁).weight, (G.edge e₁).kind, (G.edge e₁).spin⟩
    | Sum.inr ⟨e₂, _⟩ =>
        ⟨mapP (P.edge e₂).src, mapP (P.edge e₂).dst,
          (P.edge e₂).weight, (P.edge e₂).kind, (P.edge e₂).spin⟩
  wiring :=
    { toFun := fun s ↦ match s with
        | ⟨Sum.inl ⟨e₁, _⟩, j⟩ =>
            Sum.map Sum.inl (Prod.map Sum.inl id) (G.wiring ⟨e₁, j⟩)
        | ⟨Sum.inr ⟨e₂, _⟩, j⟩ =>
            Sum.map Sum.inr (Prod.map Sum.inr id) (P.wiring ⟨e₂, j⟩)
      invFun := fun t ↦ match t with
        | Sum.inl (Sum.inl i) =>
            let p := G.wiring.symm (Sum.inl i)
            have hp : p.1 ≠ e₀ := fun he ↦
              Nat.not_lt_zero p.2.1 (lt_of_lt_of_eq p.2.2 (he ▸ hsp))
            ⟨Sum.inl ⟨p.1, hp⟩, p.2⟩
        | Sum.inl (Sum.inr i₀) =>
            let p := P.wiring.symm (Sum.inl i₀)
            have hp : p.1 ≠ eClose := fun he ↦
              Nat.not_lt_zero p.2.1 (lt_of_lt_of_eq p.2.2 (he ▸ hspClose))
            ⟨Sum.inr ⟨p.1, hp⟩, p.2⟩
        | Sum.inr (Sum.inl c, b) =>
            let p := G.wiring.symm (Sum.inr (c, b))
            have hp : p.1 ≠ e₀ := fun he ↦
              Nat.not_lt_zero p.2.1 (lt_of_lt_of_eq p.2.2 (he ▸ hsp))
            ⟨Sum.inl ⟨p.1, hp⟩, p.2⟩
        | Sum.inr (Sum.inr c₀, b) =>
            let p := P.wiring.symm (Sum.inr (c₀, b))
            have hp : p.1 ≠ eClose := fun he ↦
              Nat.not_lt_zero p.2.1 (lt_of_lt_of_eq p.2.2 (he ▸ hspClose))
            ⟨Sum.inr ⟨p.1, hp⟩, p.2⟩
      left_inv := fun s ↦ by
        rcases s with ⟨⟨e₁, he₁⟩ | ⟨e₂, he₂⟩, j⟩
        · dsimp only
          cases hw : G.wiring ⟨e₁, j⟩ with
          | inl i =>
            simp only [Sum.map_inl]
            rcases q : G.wiring.symm (Sum.inl i) with ⟨e', j'⟩
            have h' : (⟨e', j'⟩ : Σ x : E, Fin (G.edge x).spin) = ⟨e₁, j⟩ := by
              rw [← q, ← hw]; exact G.wiring.symm_apply_apply ⟨e₁, j⟩
            have he' : e' = e₁ := congrArg Sigma.fst h'
            subst he'
            have hj' : j' = j := eq_of_heq (Sigma.ext_iff.mp h').2
            subst hj'; rfl
          | inr cb =>
            rcases cb with ⟨c, b⟩
            simp only [Sum.map_inr, Prod.map_apply, id_eq]
            rcases q : G.wiring.symm (Sum.inr (c, b)) with ⟨e', j'⟩
            have h' : (⟨e', j'⟩ : Σ x : E, Fin (G.edge x).spin) = ⟨e₁, j⟩ := by
              rw [← q, ← hw]; exact G.wiring.symm_apply_apply ⟨e₁, j⟩
            have he' : e' = e₁ := congrArg Sigma.fst h'
            subst he'
            have hj' : j' = j := eq_of_heq (Sigma.ext_iff.mp h').2
            subst hj'; rfl
        · dsimp only
          cases hw : P.wiring ⟨e₂, j⟩ with
          | inl i₀ =>
            simp only [Sum.map_inl]
            rcases q : P.wiring.symm (Sum.inl i₀) with ⟨e', j'⟩
            have h' : (⟨e', j'⟩ : Σ x : E₀, Fin (P.edge x).spin) = ⟨e₂, j⟩ := by
              rw [← q, ← hw]; exact P.wiring.symm_apply_apply ⟨e₂, j⟩
            have he' : e' = e₂ := congrArg Sigma.fst h'
            subst he'
            have hj' : j' = j := eq_of_heq (Sigma.ext_iff.mp h').2
            subst hj'; rfl
          | inr cb =>
            rcases cb with ⟨c₀, b⟩
            simp only [Sum.map_inr, Prod.map_apply, id_eq]
            rcases q : P.wiring.symm (Sum.inr (c₀, b)) with ⟨e', j'⟩
            have h' : (⟨e', j'⟩ : Σ x : E₀, Fin (P.edge x).spin) = ⟨e₂, j⟩ := by
              rw [← q, ← hw]; exact P.wiring.symm_apply_apply ⟨e₂, j⟩
            have he' : e' = e₂ := congrArg Sigma.fst h'
            subst he'
            have hj' : j' = j := eq_of_heq (Sigma.ext_iff.mp h').2
            subst hj'; rfl
      right_inv := fun t ↦ by
        rcases t with (i | i₀) | ⟨c | c₀, b⟩
        · dsimp only
          have h := G.wiring.apply_symm_apply (Sum.inl i)
          simp only [Sigma.eta, h]; rfl
        · dsimp only
          have h := P.wiring.apply_symm_apply (Sum.inl i₀)
          simp only [Sigma.eta, h]; rfl
        · dsimp only
          have h := G.wiring.apply_symm_apply (Sum.inr (c, b))
          simp only [Sigma.eta, h]; rfl
        · dsimp only
          have h := P.wiring.apply_symm_apply (Sum.inr (c₀, b))
          simp only [Sigma.eta, h]; rfl }

/-- Inserting a nontrivial two-point subgraph (`∃ v, v ≠ u₀ ∧ v ≠ u₁`) in place of a non-loop
edge `e₀` canonically produces a `TwoPointSubgraphCut` (`(R3)`, `gft2.tex:1919, 1923--1924`). -/
def insertTwoPtSubgraph_twoPointCut {Vint E I C V₀ E₀ I₀ C₀ : Type*}
    [Fintype Vint] [Fintype E] [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E]
    [DecidableEq E₀]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e₀ : E) (hsp : (G.edge e₀).spin = 0)
    (hne : (G.edge e₀).src ≠ (G.edge e₀).dst)
    (P : PeriodSpinGraph V₀ E₀ I₀ C₀) (u₀ u₁ : V₀) (eClose : E₀)
    (hspClose : (P.edge eClose).spin = 0) (vMid : V₀) (hv0 : vMid ≠ u₀) (hv1 : vMid ≠ u₁) :
    TwoPointSubgraphCut (insertTwoPtSubgraph G e₀ hsp P u₀ u₁ eClose hspClose) where
  S := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  a := Sum.map id Sum.inl (G.edge e₀).src
  b := Sum.map id Sum.inl (G.edge e₀).dst
  hab := fun h ↦ hne ((Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) h)
  ha := by
    intro v hv hEq
    rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩
    rcases h : (G.edge e₀).src with x | x <;> simp [h] at hEq
  hb := by
    intro v hv hEq
    rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩
    rcases h : (G.edge e₀).dst with x | x <;> simp [h] at hEq
  hS := ⟨Sum.inr ⟨vMid, hv0, hv1⟩, Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  cut_boundary := by
    intro e
    rcases e with ⟨e₁, he₁⟩ | ⟨e₂, he₂⟩
    · constructor
      · rintro ⟨⟨v, hv, hsrc⟩, _⟩
        rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩
        unfold insertTwoPtSubgraph at hsrc
        dsimp only at hsrc
        rcases h : (G.edge e₁).src with x | x <;> simp [h] at hsrc
      · rintro ⟨⟨v, hv, hdst⟩, _⟩
        rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩
        unfold insertTwoPtSubgraph at hdst
        dsimp only at hdst
        rcases h : (G.edge e₁).dst with x | x <;> simp [h] at hdst
    · constructor
      · rintro ⟨_, hdst⟩
        unfold insertTwoPtSubgraph at hdst ⊢
        dsimp only at hdst ⊢
        by_cases h0 : (P.edge e₂).dst = u₀
        · left; simp only [h0, ↓reduceDIte]
        · by_cases h1 : (P.edge e₂).dst = u₁
          · right; simp only [h0, ↓reduceDIte]; simp only [h1, ↓reduceDIte]
          · exfalso
            have hmem : Sum.inr ⟨(P.edge e₂).dst, h0, h1⟩ ∈
                (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ :
                  Finset (Vint ⊕ {v : V₀ // v ≠ u₀ ∧ v ≠ u₁})) :=
              Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
            exact hdst _ hmem (by simp only [h0, ↓reduceDIte]; simp only [h1, ↓reduceDIte])
      · rintro ⟨_, hsrc⟩
        unfold insertTwoPtSubgraph at hsrc ⊢
        dsimp only at hsrc ⊢
        by_cases h0 : (P.edge e₂).src = u₀
        · left; simp only [h0, ↓reduceDIte]
        · by_cases h1 : (P.edge e₂).src = u₁
          · right; simp only [h0, ↓reduceDIte]; simp only [h1, ↓reduceDIte]
          · exfalso
            have hmem : Sum.inr ⟨(P.edge e₂).src, h0, h1⟩ ∈
                (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ :
                  Finset (Vint ⊕ {v : V₀ // v ≠ u₀ ∧ v ≠ u₁})) :=
              Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
            exact hsrc _ hmem (by simp only [h0, ↓reduceDIte]; simp only [h1, ↓reduceDIte])

/-- Irreducibility under all four reduction steps `(R1)`--`(R4)` (`gft2.tex:1916--1922`):
no external edge `(R1)`, no nontrivial product factorization `(R2)`, no two-point insertion
`(R3)`, and no reducible isolated pendant `(R4)`. -/
def IsIrreducibleThreePt {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (n : ℕ) : Prop :=
  (∀ e : E, isExternalEdge (G.edge e) = false) ∧
  ¬ HasProductFactorization G ∧
  IsEmpty (TwoPointSubgraphCut G) ∧
  ∀ v_ext v_int e₀, ¬ IsReduciblePendant D G v_ext v_int e₀ n

/-- Demote external vertex `2` ($z$) of a three-point graph into an internal vertex `none` to
obtain the two-point graph produced by integrating out $z$ (`\label{intz}`, `gft2.tex:1566`,
`1641`). -/
def demoteZToTwoPoint {Vint E I C : Type*} (G : SpinFeynmanGraph (Fin 3) Vint E I C) :
    SpinFeynmanGraph (Fin 2) (Option Vint) E I C where
  edge e :=
    let mapVtx : Fin 3 ⊕ Vint → Fin 2 ⊕ Option Vint
      | Sum.inl 0 => Sum.inl 0
      | Sum.inl 1 => Sum.inl 1
      | Sum.inl 2 => Sum.inr none
      | Sum.inr v => Sum.inr (some v)
    ⟨mapVtx (G.edge e).src, mapVtx (G.edge e).dst,
      (G.edge e).weight, (G.edge e).kind, (G.edge e).spin⟩
  wiring := G.wiring

theorem scalingWeight_demoteZToTwoPoint {Vint E I C : Type*} (D : ℕ) [Fintype Vint]
    [Fintype E] (G : SpinFeynmanGraph (Fin 3) Vint E I C) :
    scalingWeight D (demoteZToTwoPoint G) =
      scalingWeight D G - (lambdaDim D + 1) / lambdaDim D := by
  rw [scalingWeight_def, scalingWeight_def, Fintype.card_option]
  have hsum : (∑ e : E, ((demoteZToTwoPoint G).edge e).weight) = ∑ e : E, (G.edge e).weight := by
    unfold demoteZToTwoPoint; rfl
  rw [hsum, Nat.cast_add, Nat.cast_one]
  ring

/-- Promote three chosen vertices `a, b, c : V` of a period graph to external vertices `0, 1, z`
(`G|_{abc = 01z}`, `defconstructible` rule 2, `gft2.tex:1931`). -/
def restrictPeriodAtThreeVertices {V E I C : Type*} [DecidableEq V]
    (G : PeriodSpinGraph V E I C) (a b c : V) (_hab : a ≠ b) (_hbc : b ≠ c) (_hac : a ≠ c) :
    SpinFeynmanGraph (Fin 3) {v : V // v ≠ a ∧ v ≠ b ∧ v ≠ c} E I C where
  edge e :=
    let mapV (v : V) : Fin 3 ⊕ {v : V // v ≠ a ∧ v ≠ b ∧ v ≠ c} :=
      if ha : v = a then Sum.inl 0
      else if hb : v = b then Sum.inl 1
      else if hc : v = c then Sum.inl 2
      else Sum.inr ⟨v, ha, hb, hc⟩
    ⟨mapV (G.edge e).src, mapV (G.edge e).dst,
      (G.edge e).weight, (G.edge e).kind, (G.edge e).spin⟩
  wiring := G.wiring

mutual

/-- Recursive buildability under reduction steps `(R1)`--`(R4)` starting from the empty
graphical function (`\label{defconstructible}`, `gft2.tex:1915--1932`). -/
inductive ConstructibleThreePt (D : ℕ) :
    ∀ {Vint E I C : Type}, SpinFeynmanGraph (Fin 3) Vint E I C → Prop
  | empty : ConstructibleThreePt D emptyThreePtGraph
  | iso {Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type}
      {G₁ : SpinFeynmanGraph (Fin 3) Vint₁ E₁ I₁ C₁}
      {G₂ : SpinFeynmanGraph (Fin 3) Vint₂ E₂ I₂ C₂}
      (_e : SpinGraphIso G₁ G₂) :
      ConstructibleThreePt D G₁ → ConstructibleThreePt D G₂
  | permute {Vint E I C : Type} {G : SpinFeynmanGraph (Fin 3) Vint E I C}
      (σ : Equiv.Perm (Fin 3)) :
      ConstructibleThreePt D G → ConstructibleThreePt D (permuteExternal G σ)
  | addExtEdge {Vint E I C : Type} {G : SpinFeynmanGraph (Fin 3) Vint E I C}
      (a b : Fin 3) (w : ℝ) (kind : PropagatorKind) (spin : ℕ) :
      ConstructibleThreePt D G → ConstructibleThreePt D (addExternalEdge G a b w kind spin)
  | disjointUnion {Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type}
      {G₁ : SpinFeynmanGraph (Fin 3) Vint₁ E₁ I₁ C₁}
      {G₂ : SpinFeynmanGraph (Fin 3) Vint₂ E₂ I₂ C₂} :
      ConstructibleThreePt D G₁ → ConstructibleThreePt D G₂ →
      ConstructibleThreePt D (disjointUnionGraph G₁ G₂)
  | appendWeightOne {Vint E I C : Type} {G : SpinFeynmanGraph (Fin 3) Vint E I C} :
      ConstructibleThreePt D G → ConstructibleThreePt D (appendWeightOneEdgeGraph G)
  | appendPendant {Vint E I C : Type} {G : SpinFeynmanGraph (Fin 3) Vint E I C}
      (k : ℕ) (_hk : k ≤ (D - 4) / 2 + 1) (kind : PropagatorKind) (s : ℕ) :
      ConstructibleThreePt D G → ConstructibleThreePt D (appendPendantEdgeGraph D k kind s G)
  | twoPtFactor {Vint E I C V₀ E₀ I₀ C₀ : Type} [DecidableEq V₀] [Fintype V₀]
      [DecidableEq E₀] [Fintype E₀]
      {G : SpinFeynmanGraph (Fin 3) Vint E I C} (e₀ : E) (hsp : (G.edge e₀).spin = 0)
      (hne_e : (G.edge e₀).src ≠ (G.edge e₀).dst)
      (P : PeriodSpinGraph V₀ E₀ I₀ C₀) (u₀ u₁ : V₀) (hne_u : u₀ ≠ u₁) (eClose : E₀)
      (hspClose : (P.edge eClose).spin = 0)
      (hclose : ((P.edge eClose).src = u₀ ∧ (P.edge eClose).dst = u₁) ∨
        ((P.edge eClose).src = u₁ ∧ (P.edge eClose).dst = u₀))
      (hnontriv : ∃ v : V₀, v ≠ u₀ ∧ v ≠ u₁)
      (hwt : (G.edge e₀).weight =
        (∑ e : {e : E₀ // e ≠ eClose}, (P.edge e.1).weight) -
          (lambdaDim D + 1) / lambdaDim D *
            (Fintype.card {v : V₀ // v ≠ u₀ ∧ v ≠ u₁} : ℝ)) :
      ConstructibleThreePt D G → ConstructibleScalarPeriod D P →
      ConstructibleThreePt D (insertTwoPtSubgraph G e₀ hsp P u₀ u₁ eClose hspClose)

/-- Constructible scalar Feynman integrals $P_G$ (`\label{defconstructible}` item 2,
`gft2.tex:1931`): either a two-vertex graph of scaling weight zero or a period graph ($N_P = 0$)
whose restriction $G|_{abc=01z}$ is a constructible graphical function. -/
inductive ConstructibleScalarPeriod (D : ℕ) :
    ∀ {V E I C : Type}, PeriodSpinGraph V E I C → Prop
  | twoVertex (w : ℝ) (kind : PropagatorKind) (_hw : w = (lambdaDim D + 1) / lambdaDim D) :
      ConstructibleScalarPeriod D (twoVertexPeriodGraph w kind)
  | ofThreePt {V E I C : Type} [DecidableEq V] [Fintype V] [Fintype E]
      (P : PeriodSpinGraph V E I C)
      (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
      scalingWeight D (onePointGraph P a) = 0 →
      IsLogDivergentThreePt D (restrictPeriodAtThreeVertices P a b c hab hbc hac) →
      ConstructibleThreePt D (restrictPeriodAtThreeVertices P a b c hab hbc hac) →
      ConstructibleScalarPeriod D P

end

/-- Constructible graphical functions (`\label{defconstructible}` item 1, `gft2.tex:1930`):
logarithmically divergent (`IsLogDivergentThreePt D G`) and generated from the empty graphical
function by reduction steps `(R1)`--`(R4)` (including genuine `(R3)` two-point insertions). -/
def IsConstructibleGraphicalFunction (D : ℕ) {Vint E I C : Type} [Fintype E]
    [DecidableEq Vint] (G : SpinFeynmanGraph (Fin 3) Vint E I C) : Prop :=
  IsLogDivergentThreePt D G ∧ ConstructibleThreePt D G

theorem isConstructibleGraphicalFunction_empty {D : ℕ} (hD : 3 ≤ D) :
    IsConstructibleGraphicalFunction D emptyThreePtGraph :=
  ⟨isLogDivergentThreePt_empty hD, ConstructibleThreePt.empty⟩

/-- Constructibility of graphical functions is invariant under all $S_3$ permutations of the
external vertices `0, 1, z` (`gft2.tex:1908--1913`). -/
theorem isConstructibleGraphicalFunction_permute {D : ℕ} {Vint E I C : Type}
    [Fintype E] [DecidableEq Vint] {G : SpinFeynmanGraph (Fin 3) Vint E I C}
    (hG : IsConstructibleGraphicalFunction D G) (σ : Equiv.Perm (Fin 3)) :
    IsConstructibleGraphicalFunction D (permuteExternal G σ) :=
  ⟨(isLogDivergentThreePt_permuteExternal D G σ).mpr hG.1, ConstructibleThreePt.permute σ hG.2⟩

/-! ### 3. Figure `fig:GFreduction`: the cat-eye graph reduction (`gft2.tex:1578--1904`) -/

/-- Step 1 of `fig:GFreduction` (`one` → `cateyeredlr3`): add three external scalar weight-1
edges `(0, z), (0, z), (1, z)` to `emptyThreePtGraph`. -/
abbrev catEyeStep1 :=
  addExternalEdge
    (addExternalEdge (addExternalEdge emptyThreePtGraph 0 2 1 .numerator 0) 0 2 1 .numerator 0)
    1 2 1 .numerator 0

/-- Step 2 (`cateyeredlr3` → `cateyeredlr2`): apply $\Delta^{-1}$ (`appendWeightOneEdgeGraph`),
turning `z` into internal vertex `vm`. -/
abbrev catEyeStep2 := appendWeightOneEdgeGraph catEyeStep1

/-- Step 3 (`cateyeredlr2` → `cateyeredlr`): add external edges `(1, z)` and `(z, 0)`. -/
abbrev catEyeStep3 :=
  addExternalEdge (addExternalEdge catEyeStep2 1 2 1 .numerator 0) 2 0 1 .numerator 0

/-- Step 4 (`cateyeredlr` → `cateyeredl3`): apply $\Delta^{-1}$ (`appendWeightOneEdgeGraph`),
turning `z` (`vr`) internal and attaching `(vr, vrr=z)`. -/
abbrev catEyeStep4 := appendWeightOneEdgeGraph catEyeStep3

/-- Step 5 (`cateyeredl3` → `cateyeredl2`): swap external vertices `1 ↔ z`. -/
abbrev catEyeStep5 := permuteExternal catEyeStep4 (Equiv.swap (1 : Fin 3) 2)

/-- Step 6 (`cateyeredl2` → `cateyeredl`): add external edge `(z, 0)` (`vl -- vo`). -/
abbrev catEyeStep6 := addExternalEdge catEyeStep5 2 0 1 .numerator 0

/-- Step 7 (`cateyeredl` → `fullcateyez2`): apply $\Delta^{-1}$ (`appendWeightOneEdgeGraph`),
turning `z` (`vl`) internal and attaching `(vl, vll=z)`. -/
abbrev catEyeStep7 := appendWeightOneEdgeGraph catEyeStep6

/-- Final three-point cat-eye graph `fullcateyez` (`gft2.tex:1610--1639`): swap external
vertices `0 ↔ z`. -/
abbrev catEye3Pt := permuteExternal catEyeStep7 (Equiv.swap (0 : Fin 3) 2)

/-- The two-point $\phi^4$ cat-eye graph `fullcateye` (`gft2.tex:1580--1608`): 2 external
vertices (`0 = vll`, `1 = vrr`), 4 internal vertices (`vo, vl, vr, vm`), and 9 weight-1 scalar
edges obtained by integrating out external vertex `z` of `catEye3Pt`. -/
abbrev catEye2Pt := demoteZToTwoPoint catEye3Pt

/-- The three-point cat-eye graph `catEye3Pt` from `fig:GFreduction` is constructibly built from
the trivial empty graphical function via `(R1)`, `(R4)`, and external relabelings
(`gft2.tex:1578--1904, 1934`). -/
theorem catEye3Pt_constructible (D : ℕ) : ConstructibleThreePt D catEye3Pt := by
  refine ConstructibleThreePt.permute _ ?_
  refine ConstructibleThreePt.appendWeightOne ?_
  refine ConstructibleThreePt.addExtEdge _ _ _ _ _ ?_
  refine ConstructibleThreePt.permute _ ?_
  refine ConstructibleThreePt.appendWeightOne ?_
  refine ConstructibleThreePt.addExtEdge _ _ _ _ _ ?_
  refine ConstructibleThreePt.addExtEdge _ _ _ _ _ ?_
  refine ConstructibleThreePt.appendWeightOne ?_
  refine ConstructibleThreePt.addExtEdge _ _ _ _ _ ?_
  refine ConstructibleThreePt.addExtEdge _ _ _ _ _ ?_
  refine ConstructibleThreePt.addExtEdge _ _ _ _ _ ?_
  exact ConstructibleThreePt.empty

private abbrev CatEyeVint := Option (Option (Option Empty))

private abbrev catEyeVl : CatEyeVint := none
private abbrev catEyeVr : CatEyeVint := some none
private abbrev catEyeVm : CatEyeVint := some (some none)

private abbrev CatEyeE :=
  ((((((((Empty ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit

private def catEyeE0 : CatEyeE :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))
private def catEyeE1 : CatEyeE :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))
private def catEyeE2 : CatEyeE :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))
private def catEyeE3 : CatEyeE :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))
private def catEyeE4 : CatEyeE :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))
private def catEyeE5 : CatEyeE :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))
private def catEyeE6 : CatEyeE :=
  Sum.inl (Sum.inl (Sum.inr ()))
private def catEyeE7 : CatEyeE :=
  Sum.inl (Sum.inr ())
private def catEyeE8 : CatEyeE :=
  Sum.inr ()

private lemma catEye3Pt_edge_weight (e : CatEyeE) : (catEye3Pt.edge e).weight = 1 := by
  rcases e with ((((((((e | u) | u) | u) | u) | u) | u) | u) | u) | u
  · exact Empty.elim e
  all_goals simp [catEye3Pt, catEyeStep7, catEyeStep6, catEyeStep5, catEyeStep4, catEyeStep3,
    catEyeStep2, catEyeStep1]

private lemma catEye3Pt_edges_explicit :
    ((catEye3Pt.edge catEyeE0).src = Sum.inl 2 ∧ (catEye3Pt.edge catEyeE0).dst = Sum.inr catEyeVm) ∧
    ((catEye3Pt.edge catEyeE1).src = Sum.inl 2 ∧ (catEye3Pt.edge catEyeE1).dst = Sum.inr catEyeVm) ∧
    ((catEye3Pt.edge catEyeE2).src = Sum.inr catEyeVl ∧
      (catEye3Pt.edge catEyeE2).dst = Sum.inr catEyeVm) ∧
    ((catEye3Pt.edge catEyeE3).src = Sum.inr catEyeVm ∧
      (catEye3Pt.edge catEyeE3).dst = Sum.inr catEyeVr) ∧
    ((catEye3Pt.edge catEyeE4).src = Sum.inr catEyeVl ∧
      (catEye3Pt.edge catEyeE4).dst = Sum.inr catEyeVr) ∧
    ((catEye3Pt.edge catEyeE5).src = Sum.inr catEyeVr ∧ (catEye3Pt.edge catEyeE5).dst = Sum.inl 2) ∧
    ((catEye3Pt.edge catEyeE6).src = Sum.inr catEyeVr ∧ (catEye3Pt.edge catEyeE6).dst = Sum.inl 1) ∧
    ((catEye3Pt.edge catEyeE7).src = Sum.inr catEyeVl ∧ (catEye3Pt.edge catEyeE7).dst = Sum.inl 2) ∧
    ((catEye3Pt.edge catEyeE8).src = Sum.inr catEyeVl ∧
      (catEye3Pt.edge catEyeE8).dst = Sum.inl 0) := by
  simp [catEye3Pt, catEyeStep7, catEyeStep6, catEyeStep5, catEyeStep4, catEyeStep3, catEyeStep2,
    catEyeStep1, catEyeE0, catEyeE1, catEyeE2, catEyeE3, catEyeE4, catEyeE5, catEyeE6, catEyeE7,
    catEyeE8, catEyeVl, catEyeVr, catEyeVm, Equiv.swap_apply_def]

private lemma catEyeVint_eq_or (v : CatEyeVint) :
    v = catEyeVl ∨ v = catEyeVr ∨ v = catEyeVm := by
  rcases v with _ | (_ | (_ | e))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Empty.elim e

private lemma catEye_edge_sum_nine (f : CatEyeE → ℝ) :
    (∑ e : CatEyeE, f e) =
      f catEyeE0 + f catEyeE1 + f catEyeE2 + f catEyeE3 + f catEyeE4 +
      f catEyeE5 + f catEyeE6 + f catEyeE7 + f catEyeE8 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_empty, Fintype.sum_unique, zero_add]
  rfl

private lemma catEye_vint_card (S : Finset CatEyeVint) :
    (S.card : ℝ) =
      (if catEyeVl ∈ S then 1 else 0) + (if catEyeVr ∈ S then 1 else 0) +
      (if catEyeVm ∈ S then 1 else 0) := by
  have h : (S.card : ℝ) = ∑ v : CatEyeVint, if v ∈ S then (1 : ℝ) else 0 := by
    simp [Finset.sum_ite_mem]
  rw [h]
  simp only [Fintype.sum_option, Fintype.sum_empty, add_zero, catEyeVl, catEyeVr, catEyeVm]
  ring

private lemma exists_mem_inr_iff {α β : Type*} (S : Finset β) (x : β) :
    (∃ v ∈ S, (Sum.inr x : α ⊕ β) = Sum.inr v) ↔ x ∈ S := by
  simp

private lemma exists_mem_inl_false {α β : Type*} (S : Finset β) (a : α) :
    (∃ v ∈ S, (Sum.inl a : α ⊕ β) = Sum.inr v) ↔ False := by
  simp

private lemma catEye_h2pt_aux (a b : Fin 3) (hab : a ≠ b) (bl br bm : Bool) :
    (if (2 = a ∨ 2 = b) ∧ bm then (1 : ℝ) else 0) +
    (if (2 = a ∨ 2 = b) ∧ bm then 1 else 0) +
    (if bl ∧ bm then 1 else 0) + (if bm ∧ br then 1 else 0) + (if bl ∧ br then 1 else 0) +
    (if br ∧ (2 = a ∨ 2 = b) then 1 else 0) + (if br ∧ (1 = a ∨ 1 = b) then 1 else 0) +
    (if bl ∧ (2 = a ∨ 2 = b) then 1 else 0) + (if bl ∧ (0 = a ∨ 0 = b) then 1 else 0) -
    2 * ((if bl then 1 else 0) + (if br then 1 else 0) + (if bm then 1 else 0)) ≤ 2 := by
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | (cases bl <;> cases br <;> cases bm <;> norm_num)

/-- The three-point cat-eye graph `catEye3Pt` satisfies the logarithmic-divergence criterion
`IsLogDivergentThreePt 4 catEye3Pt` (`fig:GFreduction`, `gft2.tex:1580--1639, 1930--1934`). -/
theorem isLogDivergentThreePt_catEye3Pt : IsLogDivergentThreePt 4 catEye3Pt := by
  have hlam : (lambdaDim 4 + 1) / lambdaDim 4 = 2 := by rw [lambdaDim_def]; norm_num
  obtain ⟨⟨s0, d0⟩, ⟨s1, d1⟩, ⟨s2, d2⟩, ⟨s3, d3⟩, ⟨s4, d4⟩, ⟨s5, d5⟩, ⟨s6, d6⟩,
    ⟨s7, d7⟩, ⟨s8, d8⟩⟩ := catEye3Pt_edges_explicit
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rw [hlam, internalEdgesInside, Finset.sum_filter, catEye_edge_sum_nine, catEye_vint_card S]
    simp only [catEye3Pt_edge_weight, s0, d0, s1, d1, s2, d2, s3, d3, s4, d4, s5, d5, s6, d6,
      s7, d7, s8, d8, exists_mem_inr_iff, exists_mem_inl_false, and_false, false_and, ↓reduceIte]
    rcases hS with ⟨v, hv⟩
    rcases catEyeVint_eq_or v with rfl | rfl | rfl <;>
      by_cases hl : catEyeVl ∈ S <;> by_cases hr : catEyeVr ∈ S <;>
      by_cases hm : catEyeVm ∈ S <;>
      first | exact absurd hv hl | exact absurd hv hr | exact absurd hv hm
            | (simp only [hl, hr, hm, and_self, and_true, and_false, ↓reduceIte]; norm_num)
  · intro a b hab V
    rw [hlam, extPairEdgesInside, Finset.sum_filter, catEye_edge_sum_nine, catEye_vint_card V]
    simp only [catEye3Pt_edge_weight, s0, d0, s1, d1, s2, d2, s3, d3, s4, d4, s5, d5, s6, d6,
      s7, d7, s8, d8, exists_mem_inr_iff, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
      or_false, false_or]
    have haux := catEye_h2pt_aux a b hab (decide (catEyeVl ∈ V)) (decide (catEyeVr ∈ V))
      (decide (catEyeVm ∈ V))
    simpa only [decide_eq_true_eq] using haux
  · intro S hS
    rw [hlam, edgesTouching, Finset.sum_filter, catEye_edge_sum_nine, catEye_vint_card S]
    simp only [catEye3Pt_edge_weight, s0, d0, s1, d1, s2, d2, s3, d3, s4, d4, s5, d5, s6, d6,
      s7, d7, s8, d8, exists_mem_inr_iff, exists_mem_inl_false, or_false, false_or]
    rcases hS with ⟨v, hv⟩
    rcases catEyeVint_eq_or v with rfl | rfl | rfl <;>
      by_cases hl : catEyeVl ∈ S <;> by_cases hr : catEyeVr ∈ S <;>
      by_cases hm : catEyeVm ∈ S <;>
      first | exact absurd hv hl | exact absurd hv hr | exact absurd hv hm
            | (simp only [hl, hr, hm, or_self, or_true, or_false, ↓reduceIte]; norm_num)

/-- The cat-eye three-point graph `catEye3Pt` from `fig:GFreduction` is a constructible
graphical function in $D = 4$ (`gft2.tex:1578--1934`). -/
theorem isConstructibleGraphicalFunction_catEye3Pt :
    IsConstructibleGraphicalFunction 4 catEye3Pt :=
  ⟨isLogDivergentThreePt_catEye3Pt, catEye3Pt_constructible 4⟩

/-- Edge, internal-vertex, and $D=4$ scaling-weight counts for the cat-eye graphs in
`fig:GFreduction` (`gft2.tex:1580--1639`): `catEye3Pt` has 9 edges and 3 internal vertices, while
`catEye2Pt` has 9 edges, 4 internal vertices, and $D=4$ superficial scaling weight $1$. -/
theorem catEye_counts :
    Fintype.card (Option (Option (Option Empty))) = 3 ∧
    Fintype.card (Option (Option (Option (Option Empty)))) = 4 ∧
    scalingWeight 4 catEye2Pt = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [scalingWeight_demoteZToTwoPoint, scalingWeight_permuteExternal,
    scalingWeight_appendWeightOneEdgeGraph (D := 4) (by norm_num),
    scalingWeight_addExternalEdge, scalingWeight_permuteExternal,
    scalingWeight_appendWeightOneEdgeGraph (D := 4) (by norm_num),
    scalingWeight_addExternalEdge, scalingWeight_addExternalEdge,
    scalingWeight_appendWeightOneEdgeGraph (D := 4) (by norm_num),
    scalingWeight_addExternalEdge, scalingWeight_addExternalEdge,
    scalingWeight_addExternalEdge, scalingWeight_emptyThreePtGraph, lambdaDim_def]
  norm_num

/-! ### 4. Complete $K_4$ period witness (`ConstructibleScalarPeriod.ofThreePt`) -/

/-- Complete graph $K_4$ as a four-vertex, six-edge scalar period graph in $D = 4$:
all six edges carry weight `1` and spin `0`. -/
def k4PeriodGraph : PeriodSpinGraph (Fin 4) (Fin 6) Empty Empty where
  edge
    | 0 => ⟨0, 3, 1, .numerator, 0⟩
    | 1 => ⟨1, 3, 1, .numerator, 0⟩
    | 2 => ⟨3, 2, 1, .numerator, 0⟩
    | 3 => ⟨0, 1, 1, .numerator, 0⟩
    | 4 => ⟨0, 2, 1, .numerator, 0⟩
    | 5 => ⟨1, 2, 1, .numerator, 0⟩
  wiring :=
    { toFun := fun ⟨e, j⟩ ↦ match e, j with
        | 0, j => Fin.elim0 j
        | 1, j => Fin.elim0 j
        | 2, j => Fin.elim0 j
        | 3, j => Fin.elim0 j
        | 4, j => Fin.elim0 j
        | 5, j => Fin.elim0 j
      invFun := fun t ↦ match t with | Sum.inl i => i.elim | Sum.inr (c, _) => c.elim
      left_inv := fun ⟨e, j⟩ ↦ match e, j with
        | 0, j => Fin.elim0 j
        | 1, j => Fin.elim0 j
        | 2, j => Fin.elim0 j
        | 3, j => Fin.elim0 j
        | 4, j => Fin.elim0 j
        | 5, j => Fin.elim0 j
      right_inv := fun t ↦ match t with | Sum.inl i => i.elim | Sum.inr (c, _) => c.elim }

private abbrev k4BuiltThreePt :=
  addExternalEdge
    (addExternalEdge
      (addExternalEdge
        (appendWeightOneEdgeGraph
          (addExternalEdge (addExternalEdge emptyThreePtGraph 0 2 1 .numerator 0)
            1 2 1 .numerator 0))
        0 1 1 .numerator 0)
      0 2 1 .numerator 0)
    1 2 1 .numerator 0

private def k4BuiltIso :
    SpinGraphIso k4BuiltThreePt
      (restrictPeriodAtThreeVertices k4PeriodGraph 0 1 2
        (by decide) (by decide) (by decide)) where
  vEquiv :=
    { toFun := fun _ ↦ ⟨3, by decide, by decide, by decide⟩
      invFun := fun _ ↦ none
      left_inv := fun v ↦ by
        rcases v with _ | e
        · rfl
        · exact Empty.elim e
      right_inv := fun v ↦ by
        rcases v with ⟨x, h0, h1, h2⟩
        fin_cases x
        · exact absurd rfl h0
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rfl }
  eEquiv :=
    { toFun := fun e ↦ match e with
        | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl e'))))) => Empty.elim e'
        | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) => 0
        | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) => 1
        | Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))) => 2
        | Sum.inl (Sum.inl (Sum.inr ())) => 3
        | Sum.inl (Sum.inr ()) => 4
        | Sum.inr () => 5
      invFun := fun i ↦ match i with
        | 0 => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))
        | 1 => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))
        | 2 => Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))
        | 3 => Sum.inl (Sum.inl (Sum.inr ()))
        | 4 => Sum.inl (Sum.inr ())
        | 5 => Sum.inr ()
      left_inv := fun e ↦ by
        rcases e with (((((e' | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨⟩
        · exact Empty.elim e'
        all_goals rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  iEquiv := Equiv.equivOfIsEmpty _ Empty
  cEquiv := Equiv.refl Empty
  edge_eq := fun e ↦ by
    rcases e with (((((e' | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨⟩
    · exact Empty.elim e'
    all_goals
      simp only [k4BuiltThreePt, addExternalEdge_edge_inl, addExternalEdge_edge_inr,
        appendWeightOneEdgeGraph_edge_inl, appendWeightOneEdgeGraph_edge_inr,
        appendVtxMap_inl_zero, appendVtxMap_inl_one, appendVtxMap_inl_two,
        restrictPeriodAtThreeVertices, k4PeriodGraph]
      rfl
  wiring_eq := fun e j ↦ by
    have h0 : (k4BuiltThreePt.edge e).spin = 0 := by
      rcases e with (((((e' | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨⟩
      · exact Empty.elim e'
      all_goals simp [k4BuiltThreePt]
    exact False.elim (Nat.not_lt_zero j.1 (lt_of_lt_of_eq j.2 h0))

/-- The complete graph $K_4$ is a genuine $D = 4$ Feynman period ($N_{K_4} = 0$) and is a
constructible scalar period via `ConstructibleScalarPeriod.ofThreePt` (`gft2.tex:1931`). -/
theorem k4PeriodGraph_scalingWeight_and_constructible :
    scalingWeight 4 (onePointGraph k4PeriodGraph 0) = 0 ∧
    ConstructibleScalarPeriod 4 k4PeriodGraph := by
  have hlam : (lambdaDim 4 + 1) / lambdaDim 4 = 2 := by rw [lambdaDim_def]; norm_num
  have hsw : scalingWeight 4 (onePointGraph k4PeriodGraph 0) = 0 := by
    rw [scalingWeight_def, hlam]
    have hcard : Fintype.card {v : Fin 4 // v ≠ 0} = 3 := by decide
    have hsum : (∑ e : Fin 6, ((onePointGraph k4PeriodGraph 0).edge e).weight) = 6 := by
      simp only [onePointGraph_def, k4PeriodGraph, Fin.sum_univ_six]
      norm_num
    rw [hcard, hsum]; norm_num
  refine ⟨hsw, ?_⟩
  · refine ConstructibleScalarPeriod.ofThreePt k4PeriodGraph 0 1 2
      (by decide) (by decide) (by decide) hsw ?_ ?_
    · set G := restrictPeriodAtThreeVertices k4PeriodGraph 0 1 2
        (by decide) (by decide) (by decide)
      set v3 : {v : Fin 4 // v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 2} := ⟨3, by decide, by decide, by decide⟩
      have hv_eq : ∀ v : {v : Fin 4 // v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 2}, v = v3 := by
        rintro ⟨x, h0, h1, h2⟩
        fin_cases x
        · exact absurd rfl h0
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rfl
      have hedge_w : ∀ e : Fin 6, (G.edge e).weight = 1 := fun e ↦ by
        fin_cases e <;> rfl
      have hcardS : ∀ S : Finset {v : Fin 4 // v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 2},
          (S.card : ℝ) = if v3 ∈ S then 1 else 0 := fun S ↦ by
        by_cases h : v3 ∈ S
        · have hS : S = {v3} := by
            ext v; simp [hv_eq v, h]
          rw [hS]; simp
        · have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun v hv ↦ h (hv_eq v ▸ hv)
          rw [hS]; simp
      have hG0 : (G.edge 0).src = Sum.inl 0 ∧ (G.edge 0).dst = Sum.inr v3 := ⟨rfl, rfl⟩
      have hG1 : (G.edge 1).src = Sum.inl 1 ∧ (G.edge 1).dst = Sum.inr v3 := ⟨rfl, rfl⟩
      have hG2 : (G.edge 2).src = Sum.inr v3 ∧ (G.edge 2).dst = Sum.inl 2 := ⟨rfl, rfl⟩
      have hG3 : (G.edge 3).src = Sum.inl 0 ∧ (G.edge 3).dst = Sum.inl 1 := ⟨rfl, rfl⟩
      have hG4 : (G.edge 4).src = Sum.inl 0 ∧ (G.edge 4).dst = Sum.inl 2 := ⟨rfl, rfl⟩
      have hG5 : (G.edge 5).src = Sum.inl 1 ∧ (G.edge 5).dst = Sum.inl 2 := ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro S hS
        rw [hlam, internalEdgesInside, Finset.sum_filter, Fin.sum_univ_six, hcardS S]
        simp only [hG0, hG1, hG2, hG3, hG4, hG5, exists_mem_inr_iff, exists_mem_inl_false,
          and_false, false_and, ↓reduceIte]
        rcases hS with ⟨v, hv⟩
        rw [hv_eq v] at hv
        simp [hv]
      · intro a b hab V
        rw [hlam, extPairEdgesInside, Finset.sum_filter, Fin.sum_univ_six, hcardS V]
        simp only [hedge_w, hG0, hG1, hG2, hG3, hG4, hG5, exists_mem_inr_iff, Sum.inl.injEq,
          reduceCtorEq, and_false, exists_false, or_false, false_or]
        fin_cases a <;> fin_cases b <;> first
          | exact absurd rfl hab
          | (by_cases h : v3 ∈ V
             · simp [h]; norm_num
             · simp [h])
      · intro S hS
        rw [hlam, edgesTouching, Finset.sum_filter, Fin.sum_univ_six, hcardS S]
        simp only [hedge_w, hG0, hG1, hG2, hG3, hG4, hG5, exists_mem_inr_iff, exists_mem_inl_false,
          or_false, false_or]
        rcases hS with ⟨v, hv⟩
        rw [hv_eq v] at hv
        simp [hv]; norm_num
    · refine ConstructibleThreePt.iso k4BuiltIso ?_
      refine ConstructibleThreePt.addExtEdge _ _ _ _ _ ?_
      refine ConstructibleThreePt.addExtEdge _ _ _ _ _ ?_
      refine ConstructibleThreePt.addExtEdge _ _ _ _ _ ?_
      refine ConstructibleThreePt.appendWeightOne ?_
      refine ConstructibleThreePt.addExtEdge _ _ _ _ _ ?_
      refine ConstructibleThreePt.addExtEdge _ _ _ _ _ ?_
      exact ConstructibleThreePt.empty

end Papers.arxiv_2504_05850
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Varonka, Kazuki Watanabe, "On
   Piecewise Affine Reachability with Bellman Operators", arXiv:2502.19923 (v3),
   https://arxiv.org/abs/2502.19923v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Zonotope
public import Papers.arxiv_2502_19923.ArbitraryDim
public import Papers.arxiv_2502_19923.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polytope Epigraph Characterization and Mortality Equivalence for Bellman Operators

Formalization of Section 5 of Varonka and Watanabe (`arXiv:2502.19923v3`),
establishing:
1. The convex polytope epigraph characterization of maximum reachability Bellman operators
   $\Phi_{\max}$ on $[0, 1]^d$ (and the dual hypograph characterization of $\Phi_{\min}$),
   expressed via the canonical `TauCeti.IsConvexPolyhedron`, `Convex.IsCompactPolyhedron`, and
   `Convex.IsPolytope` predicates.
2. The equivalence between the universally quantified Bellman Operator Reachability (mortality)
   problem over $[0, 1]^d \cap \mathbb{Q}$ and the two extremal BOR instances at $\bm{0}$ and
   $\bm{1}$, yielding decidability of mortality in all dimensions.

## Main declarations

- `Papers.arxiv_2502_19923.cubeEpigraph`, `Papers.arxiv_2502_19923.cubeHypograph`: restricted
  epigraph and hypograph of coordinate `i` of `F` inside `[0, 1]^ι × [0, 1]`.
- `Papers.arxiv_2502_19923.IsRationalMaxBellmanOnCube`,
  `Papers.arxiv_2502_19923.HasSubstochasticPolytopeEpigraph`,
  `Papers.arxiv_2502_19923.isRationalMaxBellmanOnCube_iff_polytopeEpigraph`: polytope epigraph
  characterization of $\Phi_{\max}$ on $[0, 1]^d$ (`discussion.tex`, Proposition 1).
- `Papers.arxiv_2502_19923.IsRationalMinBellmanOnCube`,
  `Papers.arxiv_2502_19923.HasSubstochasticPolytopeHypograph`,
  `Papers.arxiv_2502_19923.isRationalMinBellmanOnCube_iff_polytopeHypograph`: dual polytope
  hypograph characterization of $\Phi_{\min}$ on $[0, 1]^d$ (`discussion.tex:27`).
- `Papers.arxiv_2502_19923.IsBORMortalityYes`,
  `Papers.arxiv_2502_19923.bellmanOp_fixed_of_isBORYes_zero_and_one`,
  `Papers.arxiv_2502_19923.isBORMortalityYes_iff_zero_and_one`,
  `Papers.arxiv_2502_19923.isBORMortalityYes_iff_uniform_iterate`,
  `Papers.arxiv_2502_19923.instDecidableIsBORMortalityYes`,
  `Papers.arxiv_2502_19923.decidableBORMortality`: mortality equivalence and arbitrary-dimension
  computable decidability for Bellman operators (`discussion.tex:37-43`).

## Source correspondence

Corresponds to `discussion.tex`, Section 5 (`\label{relatedwork}`,
lines 1–64):
- `discussion.tex:13-25` (Proposition 1, characterization of $\Phi_{\max}$):
  `cubeEpigraph`, `IsRationalMaxBellmanOnCube`, `HasSubstochasticPolytopeEpigraph`,
  `isRationalMaxBellmanOnCube_iff_polytopeEpigraph`.
- `discussion.tex:27` (Dual characterization of $\Phi_{\min}$):
  `cubeHypograph`, `IsRationalMinBellmanOnCube`, `HasSubstochasticPolytopeHypograph`,
  `isRationalMinBellmanOnCube_iff_polytopeHypograph`.
- `discussion.tex:37-43` (Mortality problem for Bellman operators):
  `IsBORMortalityYes`, `bellmanOp_fixed_of_isBORYes_zero_and_one`,
  `isBORMortalityYes_iff_zero_and_one`, `isBORMortalityYes_iff_uniform_iterate`,
  `instDecidableIsBORMortalityYes`, `decidableBORMortality`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2502_19923

/-! ### Polytope Epigraph and Hypograph Characterizations -/

section PolytopeCharacterization

/-- The restricted epigraph `epi(π_i ∘ F) ⊆ [0, 1]^ι × [0, 1]` of coordinate `i` of `F`. -/
def cubeEpigraph {ι : Type*} (F : (ι → ℝ) → (ι → ℝ)) (i : ι) : Set ((ι → ℝ) × ℝ) :=
  {p | p.1 ∈ unitCube ι ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ F p.1 i ≤ p.2}

/-- Membership characterization for `cubeEpigraph`. -/
@[simp, grind =]
lemma mem_cubeEpigraph_iff {ι : Type*} {F : (ι → ℝ) → (ι → ℝ)} {i : ι}
    {p : (ι → ℝ) × ℝ} :
    p ∈ cubeEpigraph F i ↔ p.1 ∈ unitCube ι ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ F p.1 i ≤ p.2 :=
  Iff.rfl

/-- The restricted hypograph `hypo(π_i ∘ F) ⊆ [0, 1]^ι × [0, 1]` of coordinate `i` of `F`. -/
def cubeHypograph {ι : Type*} (F : (ι → ℝ) → (ι → ℝ)) (i : ι) : Set ((ι → ℝ) × ℝ) :=
  {p | p.1 ∈ unitCube ι ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ≤ F p.1 i}

/-- Membership characterization for `cubeHypograph`. -/
@[simp, grind =]
lemma mem_cubeHypograph_iff {ι : Type*} {F : (ι → ℝ) → (ι → ℝ)} {i : ι}
    {p : (ι → ℝ) × ℝ} :
    p ∈ cubeHypograph F i ↔ p.1 ∈ unitCube ι ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ≤ F p.1 i :=
  Iff.rfl

/-- A map `F : (ι → ℝ) → (ι → ℝ)` is realized on `[0, 1]^ι` as the maximum reachability Bellman
operator `Φ_max` of some finite rational MDP `M` (up to a state-indexing bijection `e`). -/
def IsRationalMaxBellmanOnCube {ι : Type*} (F : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∃ (S : Type) (Act : S → Type) (_ : Fintype S) (_ : DecidableEq S)
    (_ : ∀ s, Fintype (Act s)) (M : ReachMDP S Act) (e : M.NonSink ≃ ι),
    ∀ x ∈ unitCube ι, ∀ i : ι, F x i = maxBellmanOp M (x ∘ e) (e.symm i)

/-- Definitional characterization of `IsRationalMaxBellmanOnCube`. -/
lemma isRationalMaxBellmanOnCube_iff {ι : Type*} (F : (ι → ℝ) → (ι → ℝ)) :
    IsRationalMaxBellmanOnCube F ↔
      ∃ (S : Type) (Act : S → Type) (_ : Fintype S) (_ : DecidableEq S)
        (_ : ∀ s, Fintype (Act s)) (M : ReachMDP S Act) (e : M.NonSink ≃ ι),
        ∀ x ∈ unitCube ι, ∀ i : ι, F x i = maxBellmanOp M (x ∘ e) (e.symm i) :=
  Iff.rfl

/-- Every map satisfying `IsRationalMaxBellmanOnCube` maps `unitCube ι` into `unitCube ι`. -/
lemma IsRationalMaxBellmanOnCube.mapsTo_unitCube {ι : Type*}
    {F : (ι → ℝ) → (ι → ℝ)} (hF : IsRationalMaxBellmanOnCube F) :
    Set.MapsTo F (unitCube ι) (unitCube ι) := by
  rcases hF with ⟨S, Act, _, _, _, M, e, hM⟩
  intro x hx
  rw [mem_unitCube_iff]
  intro i
  rw [hM x hx i]
  have hxe : x ∘ e ∈ unitCube M.NonSink :=
    (mem_unitCube_iff _).mpr fun s ↦ (mem_unitCube_iff x).mp hx (e s)
  simpa using (mem_unitCube_iff _).mp (bellmanOp_mapsTo_unitCube M .max hxe) (e.symm i)

/-- For each coordinate `i : ι`, the restricted epigraph `cubeEpigraph F i ⊆ [0, 1]^ι × [0, 1]`
is a convex polyhedron (`TauCeti.IsConvexPolyhedron`), compact polyhedron
(`Convex.IsCompactPolyhedron`), and convex polytope (`Convex.IsPolytope`) cut out by finitely many
affine inequalities `∑ j, a k j * x j + b k ≤ t` with rational substochastic coefficients
`a k j ≥ 0`, `b k ≥ 0`, and `b k + ∑ j, a k j ≤ 1`. -/
def HasSubstochasticPolytopeEpigraph {ι : Type*} [Fintype ι] (F : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ i : ι,
    TauCeti.IsConvexPolyhedron (cubeEpigraph F i) ∧
    Convex.IsCompactPolyhedron (cubeEpigraph F i) ∧
    Convex.IsPolytope (cubeEpigraph F i) ∧
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
      (a : I → ι → ℚ) (b : I → ℚ),
      ((∀ k j, 0 ≤ a k j) ∧ (∀ k, 0 ≤ b k) ∧ (∀ k, b k + ∑ j, a k j ≤ 1)) ∧
      cubeEpigraph F i =
        {p : (ι → ℝ) × ℝ | p.1 ∈ unitCube ι ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          ∀ k : I, ∑ j : ι, (a k j : ℝ) * p.1 j + (b k : ℝ) ≤ p.2}

/-- A map `F : (ι → ℝ) → (ι → ℝ)` is realized on `[0, 1]^ι` as the minimum reachability Bellman
operator `Φ_min` of some finite rational MDP `M` (up to a state-indexing bijection `e`). -/
def IsRationalMinBellmanOnCube {ι : Type*} (F : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∃ (S : Type) (Act : S → Type) (_ : Fintype S) (_ : DecidableEq S)
    (_ : ∀ s, Fintype (Act s)) (M : ReachMDP S Act) (e : M.NonSink ≃ ι),
    ∀ x ∈ unitCube ι, ∀ i : ι, F x i = minBellmanOp M (x ∘ e) (e.symm i)

/-- Definitional characterization of `IsRationalMinBellmanOnCube`. -/
lemma isRationalMinBellmanOnCube_iff {ι : Type*} (F : (ι → ℝ) → (ι → ℝ)) :
    IsRationalMinBellmanOnCube F ↔
      ∃ (S : Type) (Act : S → Type) (_ : Fintype S) (_ : DecidableEq S)
        (_ : ∀ s, Fintype (Act s)) (M : ReachMDP S Act) (e : M.NonSink ≃ ι),
        ∀ x ∈ unitCube ι, ∀ i : ι, F x i = minBellmanOp M (x ∘ e) (e.symm i) :=
  Iff.rfl

/-- Every map satisfying `IsRationalMinBellmanOnCube` maps `unitCube ι` into `unitCube ι`. -/
lemma IsRationalMinBellmanOnCube.mapsTo_unitCube {ι : Type*}
    {F : (ι → ℝ) → (ι → ℝ)} (hF : IsRationalMinBellmanOnCube F) :
    Set.MapsTo F (unitCube ι) (unitCube ι) := by
  rcases hF with ⟨S, Act, _, _, _, M, e, hM⟩
  intro x hx
  rw [mem_unitCube_iff]
  intro i
  rw [hM x hx i]
  have hxe : x ∘ e ∈ unitCube M.NonSink :=
    (mem_unitCube_iff _).mpr fun s ↦ (mem_unitCube_iff x).mp hx (e s)
  simpa using (mem_unitCube_iff _).mp (bellmanOp_mapsTo_unitCube M .min hxe) (e.symm i)

/-- For each coordinate `i : ι`, the restricted hypograph `cubeHypograph F i ⊆ [0, 1]^ι × [0, 1]`
is a convex polyhedron (`TauCeti.IsConvexPolyhedron`), compact polyhedron
(`Convex.IsCompactPolyhedron`), and convex polytope (`Convex.IsPolytope`) cut out by finitely many
affine inequalities `t ≤ ∑ j, a k j * x j + b k` with rational substochastic coefficients
`a k j ≥ 0`, `b k ≥ 0`, and `b k + ∑ j, a k j ≤ 1`. -/
def HasSubstochasticPolytopeHypograph {ι : Type*} [Fintype ι]
    (F : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ i : ι,
    TauCeti.IsConvexPolyhedron (cubeHypograph F i) ∧
    Convex.IsCompactPolyhedron (cubeHypograph F i) ∧
    Convex.IsPolytope (cubeHypograph F i) ∧
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
      (a : I → ι → ℚ) (b : I → ℚ),
      ((∀ k j, 0 ≤ a k j) ∧ (∀ k, 0 ≤ b k) ∧ (∀ k, b k + ∑ j, a k j ≤ 1)) ∧
      cubeHypograph F i =
        {p : (ι → ℝ) × ℝ | p.1 ∈ unitCube ι ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          ∀ k : I, p.2 ≤ ∑ j : ι, (a k j : ℝ) * p.1 j + (b k : ℝ)}

private abbrev PolytopeState (ι : Type*) [Fintype ι] : Type :=
  Option (Option (Fin (Fintype.card ι)))

private noncomputable abbrev PolytopeAct {ι : Type*} [Fintype ι] (I : ι → Type) :
    PolytopeState ι → Type
  | some (some c) => I ((Fintype.equivFin ι).symm c)
  | some none => PEmpty
  | none => PEmpty

private noncomputable instance instFintypePolytopeAct {ι : Type*} [Fintype ι] (I : ι → Type)
    [∀ i, Fintype (I i)] (s : PolytopeState ι) : Fintype (PolytopeAct I s) :=
  match s with
  | some (some c) => (inferInstance : Fintype (I ((Fintype.equivFin ι).symm c)))
  | some none => inferInstanceAs (Fintype PEmpty)
  | none => inferInstanceAs (Fintype PEmpty)

private noncomputable def polytopeProb {ι : Type*} [Fintype ι] (I : ι → Type)
    (a : ∀ i, I i → ι → ℚ) (b : ∀ i, I i → ℚ) :
    ∀ s : PolytopeState ι, PolytopeAct I s → PolytopeState ι → ℚ
  | some (some c), k, some (some d) =>
      a ((Fintype.equivFin ι).symm c) k ((Fintype.equivFin ι).symm d)
  | some (some c), k, some none =>
      b ((Fintype.equivFin ι).symm c) k
  | some (some c), k, none =>
      1 - (b ((Fintype.equivFin ι).symm c) k + ∑ j, a ((Fintype.equivFin ι).symm c) k j)
  | some none, k, _ => PEmpty.elim k
  | none, k, _ => PEmpty.elim k

private noncomputable def polytopeMDP {ι : Type*} [Fintype ι] (I : ι → Type)
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (a : ∀ i, I i → ι → ℚ) (b : ∀ i, I i → ℚ)
    (ha : ∀ i k j, 0 ≤ a i k j) (hb : ∀ i k, 0 ≤ b i k)
    (hab : ∀ i k, b i k + ∑ j, a i k j ≤ 1) :
    ReachMDP (PolytopeState ι) (PolytopeAct I) where
  target := some none
  fail := none
  target_ne_fail := by simp
  prob := polytopeProb I a b
  prob_nonneg s k s' := by
    cases s with
    | none => exact PEmpty.elim k
    | some s₀ =>
      cases s₀ with
      | none => exact PEmpty.elim k
      | some c =>
        cases s' with
        | none => exact sub_nonneg.mpr (hab _ k)
        | some s'₀ =>
          cases s'₀ with
          | none => exact hb _ k
          | some d => exact ha _ k _
  prob_sum_one s k := by
    cases s with
    | none => exact PEmpty.elim k
    | some s₀ =>
      cases s₀ with
      | none => exact PEmpty.elim k
      | some c =>
        rw [Fintype.sum_option, Fintype.sum_option]
        dsimp only [polytopeProb]
        have hsum :
            ∑ d : Fin (Fintype.card ι),
              a ((Fintype.equivFin ι).symm c) k ((Fintype.equivFin ι).symm d) =
            ∑ j : ι, a ((Fintype.equivFin ι).symm c) k j :=
          Equiv.sum_comp (Fintype.equivFin ι).symm (fun j ↦ a ((Fintype.equivFin ι).symm c) k j)
        rw [hsum]
        ring
  act_target_empty := inferInstanceAs (IsEmpty PEmpty)
  act_fail_empty := inferInstanceAs (IsEmpty PEmpty)
  act_nonempty s ht hf := by
    rcases s with _ | _ | c
    · exact absurd rfl hf
    · exact absurd rfl ht
    · dsimp only [PolytopeAct]
      infer_instance

private noncomputable abbrev polytopeNonSink {ι : Type*} [Fintype ι] (I : ι → Type)
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (a : ∀ i, I i → ι → ℚ) (b : ∀ i, I i → ℚ)
    (ha : ∀ i k j, 0 ≤ a i k j) (hb : ∀ i k, 0 ≤ b i k)
    (hab : ∀ i k, b i k + ∑ j, a i k j ≤ 1)
    (c : Fin (Fintype.card ι)) :
    (polytopeMDP I a b ha hb hab).NonSink :=
  ⟨some (some c), by simp [polytopeMDP], by simp [polytopeMDP]⟩

private noncomputable def polytopeNonSinkEquiv {ι : Type*} [Fintype ι]
    (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (a : ∀ i, I i → ι → ℚ) (b : ∀ i, I i → ℚ)
    (ha : ∀ i k j, 0 ≤ a i k j) (hb : ∀ i k, 0 ≤ b i k)
    (hab : ∀ i k, b i k + ∑ j, a i k j ≤ 1) :
    (polytopeMDP I a b ha hb hab).NonSink ≃ ι where
  toFun s :=
    match hs : s.1 with
    | some (some c) => (Fintype.equivFin ι).symm c
    | some none => absurd hs s.2.1
    | none => absurd hs s.2.2
  invFun i := polytopeNonSink I a b ha hb hab (Fintype.equivFin ι i)
  left_inv := by
    intro ⟨s, h1, h2⟩
    rcases s with _ | _ | c
    · exact absurd rfl h2
    · exact absurd rfl h1
    · ext
      simp
  right_inv i := by
    simp

private lemma polytopeMDP_actionVal {ι : Type*} [Fintype ι]
    (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (a : ∀ i, I i → ι → ℚ) (b : ∀ i, I i → ℚ)
    (ha : ∀ i k j, 0 ≤ a i k j) (hb : ∀ i k, 0 ≤ b i k)
    (hab : ∀ i k, b i k + ∑ j, a i k j ≤ 1)
    (c : Fin (Fintype.card ι)) (k : I ((Fintype.equivFin ι).symm c)) (x : ι → ℝ) :
    actionVal (polytopeMDP I a b ha hb hab)
      (polytopeNonSink I a b ha hb hab c) k
      (x ∘ polytopeNonSinkEquiv I a b ha hb hab) =
    ∑ j : ι, (a ((Fintype.equivFin ι).symm c) k j : ℝ) * x j +
      (b ((Fintype.equivFin ι).symm c) k : ℝ) := by
  rw [actionVal_def]
  let M := polytopeMDP I a b ha hb hab
  let e := polytopeNonSinkEquiv I a b ha hb hab
  let sc := polytopeNonSink I a b ha hb hab c
  change ∑ s' : M.NonSink, (M.prob sc.1 k s'.1 : ℝ) * (x ∘ e) s' + (M.prob sc.1 k M.target : ℝ) = _
  have hsum :
      ∑ s' : M.NonSink, (M.prob sc.1 k s'.1 : ℝ) * (x ∘ e) s' =
      ∑ j : ι, (M.prob sc.1 k (e.symm j).1 : ℝ) * x j := by
    refine (Equiv.sum_comp e.symm (fun s' ↦ (M.prob sc.1 k s'.1 : ℝ) * (x ∘ e) s')).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hsum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hej : (e.symm j).1 = some (some (Fintype.equivFin ι j)) := rfl
  rw [hej]
  dsimp only [M, sc, polytopeMDP, polytopeProb]
  rw [Equiv.symm_apply_apply]

private lemma bellman_forward_coeffs {ι : Type*} [Fintype ι]
    {S : Type} {Act : S → Type} [Fintype S] [DecidableEq S] [∀ s, Fintype (Act s)]
    (M : ReachMDP S Act) (e : M.NonSink ≃ ι) (i : ι) :
    ∃ (a : Act (e.symm i).1 → ι → ℚ) (b : Act (e.symm i).1 → ℚ),
      ((∀ k j, 0 ≤ a k j) ∧ (∀ k, 0 ≤ b k) ∧ (∀ k, b k + ∑ j, a k j ≤ 1)) ∧
      ∀ (x : ι → ℝ) (k : Act (e.symm i).1),
        ∑ j : ι, (a k j : ℝ) * x j + (b k : ℝ) = actionVal M (e.symm i) k (x ∘ e) := by
  let s : M.NonSink := e.symm i
  refine ⟨fun k j ↦ M.prob s.1 k (e.symm j).1, fun k ↦ M.prob s.1 k M.target,
    ⟨fun k j ↦ M.prob_nonneg _ _ _, fun k ↦ M.prob_nonneg _ _ _, fun k ↦ ?_⟩,
    fun x k ↦ ?_⟩
  · have hsum : ∑ j : ι, M.prob s.1 k (e.symm j).1 = ∑ s' : M.NonSink, M.prob s.1 k s'.1 :=
      Equiv.sum_comp e.symm (fun s' ↦ M.prob s.1 k s'.1)
    rw [hsum]
    linarith [M.sum_nonSink_prob_add_sinks s.1 k, M.prob_nonneg s.1 k M.fail]
  · rw [actionVal_def]
    have hsum :
        ∑ s' : M.NonSink, (M.prob s.1 k s'.1 : ℝ) * (x ∘ e) s' =
        ∑ j : ι, (M.prob s.1 k (e.symm j).1 : ℝ) * x j := by
      refine (Equiv.sum_comp e.symm
        (fun s' ↦ (M.prob s.1 k s'.1 : ℝ) * (x ∘ e) s')).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hsum]

private lemma unitCube_prod_Icc_isCompact (ι : Type*) :
    IsCompact ((unitCube ι) ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hcube : unitCube ι = Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [mem_unitCube_iff, Pi.le_def, forall_and]
  rw [hcube]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc

private lemma epigraphSet_polytope_triple {ι : Type*} [Fintype ι] {I : Type} [Finite I]
    {a : I → ι → ℚ} {b : I → ℚ} (ha : ∀ k j, 0 ≤ a k j) (hab : ∀ k, b k + ∑ j, a k j ≤ 1)
    {P : Set ((ι → ℝ) × ℝ)}
    (hP : P = {p : (ι → ℝ) × ℝ | p.1 ∈ unitCube ι ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ k : I, ∑ j : ι, (a k j : ℝ) * p.1 j + (b k : ℝ) ≤ p.2}) :
    TauCeti.IsConvexPolyhedron P ∧ Convex.IsCompactPolyhedron P ∧ Convex.IsPolytope P := by
  let fstL : ((ι → ℝ) × ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ
  let sndL : ((ι → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ
  let coordL : ι → ((ι → ℝ) × ℝ) →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp fstL
  let g : ι ⊕ ι ⊕ Bool ⊕ I → ((ι → ℝ) × ℝ) →ᴬ[ℝ] ℝ
    | .inl j => -(coordL j).toContinuousAffineMap
    | .inr (.inl j) => (coordL j).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1
    | .inr (.inr (.inl false)) => -sndL.toContinuousAffineMap
    | .inr (.inr (.inl true)) => sndL.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1
    | .inr (.inr (.inr k)) =>
        (∑ j : ι, (a k j : ℝ) • coordL j - sndL).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ _ (b k : ℝ)
  have hP_poly_eq : P = {p : (ι → ℝ) × ℝ | ∀ m, g m p ≤ 0} := by
    rw [hP]
    ext ⟨x, t⟩
    simp only [Set.mem_ofPred_eq, mem_unitCube_iff, Set.mem_Icc, Sum.forall, Bool.forall_bool]
    have hg_inr (k : I) :
        g (.inr (.inr (.inr k))) (x, t) = ∑ j : ι, (a k j : ℝ) * x j - t + (b k : ℝ) := by
      simp [g, coordL, fstL, sndL]
    have hcoord (j : ι) : coordL j (x, t) = x j := rfl
    have hsnd : sndL (x, t) = t := rfl
    constructor
    · rintro ⟨hx, ht, hk⟩
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, ⟨?_, ?_⟩, fun k ↦ ?_⟩
      · simpa [g, hcoord] using (hx j).1
      · simpa [g, hcoord, sub_nonpos] using (hx j).2
      · simpa [g, hsnd] using ht.1
      · simpa [g, hsnd, sub_nonpos] using ht.2
      · rw [hg_inr k]
        linarith [hk k]
    · rintro ⟨h0, h1, ⟨ht0, ht1⟩, hk⟩
      refine ⟨fun j ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun k ↦ ?_⟩
      · simpa [g, hcoord] using h0 j
      · simpa [g, hcoord, sub_nonpos] using h1 j
      · simpa [g, hsnd] using ht0
      · simpa [g, hsnd, sub_nonpos] using ht1
      · have hk' := hk k
        rw [hg_inr k] at hk'
        linarith
  have hpoly : TauCeti.IsConvexPolyhedron P := by
    rw [hP_poly_eq]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  have hne : P.Nonempty := by
    rw [hP]
    refine ⟨(0, 1), (mem_unitCube_iff _).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      ⟨zero_le_one, le_rfl⟩, fun k ↦ ?_⟩
    have hsum_nonneg : (0 : ℚ) ≤ ∑ j : ι, a k j := Finset.sum_nonneg fun j _ ↦ ha k j
    have hb_le : b k ≤ 1 := by linarith [hab k]
    have hb_le_real : (b k : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_mono hb_le
    simpa using hb_le_real
  have hsub : P ⊆ (unitCube ι) ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [hP]
    rintro ⟨x, t⟩ ⟨hx, ht, _⟩
    exact ⟨hx, ht⟩
  have hcomp : IsCompact P :=
    (unitCube_prod_Icc_isCompact ι).of_isClosed_subset hpoly.isClosed hsub
  have hcp : Convex.IsCompactPolyhedron P := Convex.isCompactPolyhedron_iff.mpr ⟨hne, hcomp, hpoly⟩
  exact ⟨hpoly, hcp, (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hcp).2⟩

private lemma hypographSet_polytope_triple {ι : Type*} [Fintype ι] {I : Type} [Finite I]
    {a : I → ι → ℚ} {b : I → ℚ} (hb : ∀ k, 0 ≤ b k)
    {P : Set ((ι → ℝ) × ℝ)}
    (hP : P = {p : (ι → ℝ) × ℝ | p.1 ∈ unitCube ι ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ k : I, p.2 ≤ ∑ j : ι, (a k j : ℝ) * p.1 j + (b k : ℝ)}) :
    TauCeti.IsConvexPolyhedron P ∧ Convex.IsCompactPolyhedron P ∧ Convex.IsPolytope P := by
  let fstL : ((ι → ℝ) × ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ
  let sndL : ((ι → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ
  let coordL : ι → ((ι → ℝ) × ℝ) →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp fstL
  let g : ι ⊕ ι ⊕ Bool ⊕ I → ((ι → ℝ) × ℝ) →ᴬ[ℝ] ℝ
    | .inl j => -(coordL j).toContinuousAffineMap
    | .inr (.inl j) => (coordL j).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1
    | .inr (.inr (.inl false)) => -sndL.toContinuousAffineMap
    | .inr (.inr (.inl true)) => sndL.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1
    | .inr (.inr (.inr k)) =>
        (sndL - ∑ j : ι, (a k j : ℝ) • coordL j).toContinuousAffineMap -
          ContinuousAffineMap.const ℝ _ (b k : ℝ)
  have hP_poly_eq : P = {p : (ι → ℝ) × ℝ | ∀ m, g m p ≤ 0} := by
    rw [hP]
    ext ⟨x, t⟩
    simp only [Set.mem_ofPred_eq, mem_unitCube_iff, Set.mem_Icc, Sum.forall, Bool.forall_bool]
    have hg_inr (k : I) :
        g (.inr (.inr (.inr k))) (x, t) = t - ∑ j : ι, (a k j : ℝ) * x j - (b k : ℝ) := by
      simp [g, coordL, fstL, sndL]
    have hcoord (j : ι) : coordL j (x, t) = x j := rfl
    have hsnd : sndL (x, t) = t := rfl
    constructor
    · rintro ⟨hx, ht, hk⟩
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, ⟨?_, ?_⟩, fun k ↦ ?_⟩
      · simpa [g, hcoord] using (hx j).1
      · simpa [g, hcoord, sub_nonpos] using (hx j).2
      · simpa [g, hsnd] using ht.1
      · simpa [g, hsnd, sub_nonpos] using ht.2
      · rw [hg_inr k]
        linarith [hk k]
    · rintro ⟨h0, h1, ⟨ht0, ht1⟩, hk⟩
      refine ⟨fun j ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun k ↦ ?_⟩
      · simpa [g, hcoord] using h0 j
      · simpa [g, hcoord, sub_nonpos] using h1 j
      · simpa [g, hsnd] using ht0
      · simpa [g, hsnd, sub_nonpos] using ht1
      · have hk' := hk k
        rw [hg_inr k] at hk'
        linarith
  have hpoly : TauCeti.IsConvexPolyhedron P := by
    rw [hP_poly_eq]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  have hne : P.Nonempty := by
    rw [hP]
    refine ⟨(0, 0), (mem_unitCube_iff _).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      ⟨le_rfl, zero_le_one⟩, fun k ↦ ?_⟩
    have hb0 : (0 : ℝ) ≤ (b k : ℝ) := Rat.cast_nonneg.mpr (hb k)
    simpa using hb0
  have hsub : P ⊆ (unitCube ι) ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [hP]
    rintro ⟨x, t⟩ ⟨hx, ht, _⟩
    exact ⟨hx, ht⟩
  have hcomp : IsCompact P :=
    (unitCube_prod_Icc_isCompact ι).of_isClosed_subset hpoly.isClosed hsub
  have hcp : Convex.IsCompactPolyhedron P := Convex.isCompactPolyhedron_iff.mpr ⟨hne, hcomp, hpoly⟩
  exact ⟨hpoly, hcp, (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hcp).2⟩

/-- **Polytope Epigraph Characterization of $\Phi_{\max}$** (`discussion.tex`, Proposition 1): a
self-map `F` of `[0, 1]^ι` is the maximum Bellman operator of a finite rational MDP if and only if
for every coordinate `i`, `cubeEpigraph F i` is a convex polyhedron/polytope in `[0, 1]^ι × [0, 1]`
cut out by finitely many substochastic rational linear inequalities. -/
theorem isRationalMaxBellmanOnCube_iff_polytopeEpigraph {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → (ι → ℝ)} (hF : Set.MapsTo F (unitCube ι) (unitCube ι)) :
    IsRationalMaxBellmanOnCube F ↔ HasSubstochasticPolytopeEpigraph F := by
  constructor
  · rintro ⟨S, Act, _, _, _, M, e, hM⟩ i
    obtain ⟨a, b, hcoeff, hact⟩ := bellman_forward_coeffs M e i
    have heq :
        cubeEpigraph F i =
          {p : (ι → ℝ) × ℝ | p.1 ∈ unitCube ι ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
            ∀ k : Act (e.symm i).1, ∑ j : ι, (a k j : ℝ) * p.1 j + (b k : ℝ) ≤ p.2} := by
      ext ⟨x, t⟩
      simp only [mem_cubeEpigraph_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, ht, hle⟩
        refine ⟨hx, ht, ?_⟩
        rw [hM x hx i, maxBellmanOp_apply, Finset.sup'_le_iff] at hle
        simpa only [Finset.mem_univ, forall_true_left, hact x] using hle
      · rintro ⟨hx, ht, hle⟩
        refine ⟨hx, ht, ?_⟩
        rw [hM x hx i, maxBellmanOp_apply, Finset.sup'_le_iff]
        simpa only [Finset.mem_univ, forall_true_left, hact x] using hle
    obtain ⟨hpoly, hcp, hpt⟩ := epigraphSet_polytope_triple hcoeff.1 hcoeff.2.2 heq
    exact ⟨hpoly, hcp, hpt, Act (e.symm i).1, inferInstance, M.nonemptyActNonSink (e.symm i),
      a, b, hcoeff, heq⟩
  · intro hEpi
    have hepi_spec : ∀ i : ι, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
        (a : I → ι → ℚ) (b : I → ℚ),
        ((∀ k j, 0 ≤ a k j) ∧ (∀ k, 0 ≤ b k) ∧ (∀ k, b k + ∑ j, a k j ≤ 1)) ∧
        ∀ x ∈ unitCube ι, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          F x i ≤ t ↔ ∀ k : I, ∑ j : ι, (a k j : ℝ) * x j + (b k : ℝ) ≤ t := by
      intro i
      obtain ⟨_, _, _, I, instFin, instNonempty, a, b, hcoeff, heq⟩ := hEpi i
      refine ⟨I, instFin, instNonempty, a, b, hcoeff, fun x hx t ht ↦ ?_⟩
      have hmem := Set.ext_iff.mp heq (x, t)
      simp only [mem_cubeEpigraph_iff, Set.mem_ofPred_eq] at hmem
      exact ⟨fun hle ↦ (hmem.mp ⟨hx, ht, hle⟩).2.2, fun hle ↦ (hmem.mpr ⟨hx, ht, hle⟩).2.2⟩
    choose I instFin instNonempty a b hcoeff hepi using hepi_spec
    have ha : ∀ i k j, 0 ≤ a i k j := fun i ↦ (hcoeff i).1
    have hb : ∀ i k, 0 ≤ b i k := fun i ↦ (hcoeff i).2.1
    have hab : ∀ i k, b i k + ∑ j, a i k j ≤ 1 := fun i ↦ (hcoeff i).2.2
    let M := polytopeMDP I a b ha hb hab
    let e := polytopeNonSinkEquiv I a b ha hb hab
    refine ⟨PolytopeState ι, PolytopeAct I, inferInstance, inferInstance,
      fun s ↦ instFintypePolytopeAct I s, M, e, fun x hx i ↦ ?_⟩
    let c : Fin (Fintype.card ι) := Fintype.equivFin ι i
    let i' : ι := (Fintype.equivFin ι).symm c
    have hi' : i' = i := (Fintype.equivFin ι).symm_apply_apply i
    have hxe : x ∘ e ∈ unitCube M.NonSink :=
      (mem_unitCube_iff _).mpr fun s ↦ (mem_unitCube_iff x).mp hx (e s)
    have hy_mem : maxBellmanOp M (x ∘ e) (e.symm i) ∈ Set.Icc (0 : ℝ) 1 := by
      simpa using (mem_unitCube_iff _).mp (bellmanOp_mapsTo_unitCube M .max hxe) (e.symm i)
    have hFx_mem : F x i' ∈ Set.Icc (0 : ℝ) 1 := (mem_unitCube_iff _).mp (hF hx) i'
    have hle1 : F x i' ≤ maxBellmanOp M (x ∘ e) (e.symm i) := by
      rw [hepi i' x hx _ hy_mem]
      intro k
      have hk_val := polytopeMDP_actionVal I a b ha hb hab c k x
      change actionVal M (e.symm i) k (x ∘ e) = _ at hk_val
      rw [← hk_val, maxBellmanOp_apply]
      exact Finset.le_sup' (fun a' ↦ actionVal M (e.symm i) a' (x ∘ e)) (Finset.mem_univ k)
    have hle2 : maxBellmanOp M (x ∘ e) (e.symm i) ≤ F x i' := by
      rw [maxBellmanOp_apply, Finset.sup'_le_iff]
      intro k _
      have hk_val := polytopeMDP_actionVal I a b ha hb hab c k x
      change actionVal M (e.symm i) k (x ∘ e) = _ at hk_val
      rw [hk_val]
      exact ((hepi i' x hx (F x i') hFx_mem).mp le_rfl) k
    have hFi : F x i = F x i' := by rw [hi']
    rw [hFi]
    exact le_antisymm hle1 hle2

/-- Each coordinate epigraph of a rational maximum Bellman operator is a
`TauCeti.IsConvexPolyhedron`, `Convex.IsCompactPolyhedron`, and `Convex.IsPolytope`. -/
lemma cubeEpigraph_isPolytope_of_isRationalMaxBellman {ι : Type*} [Finite ι]
    {F : (ι → ℝ) → (ι → ℝ)} (hF : IsRationalMaxBellmanOnCube F) (i : ι) :
    TauCeti.IsConvexPolyhedron (cubeEpigraph F i) ∧
    Convex.IsCompactPolyhedron (cubeEpigraph F i) ∧
    Convex.IsPolytope (cubeEpigraph F i) := by
  let := Fintype.ofFinite ι
  have hepi := (isRationalMaxBellmanOnCube_iff_polytopeEpigraph hF.mapsTo_unitCube).mp hF i
  exact ⟨hepi.1, hepi.2.1, hepi.2.2.1⟩

/-- **Polytope Hypograph Characterization of $\Phi_{\min}$** (`discussion.tex:27`): a self-map
`F` of `[0, 1]^ι` is the minimum Bellman operator of a finite rational MDP if and only if for every
coordinate `i`, `cubeHypograph F i` is a convex polyhedron/polytope in `[0, 1]^ι × [0, 1]` cut
out by finitely many substochastic rational linear inequalities. -/
theorem isRationalMinBellmanOnCube_iff_polytopeHypograph {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → (ι → ℝ)} (hF : Set.MapsTo F (unitCube ι) (unitCube ι)) :
    IsRationalMinBellmanOnCube F ↔ HasSubstochasticPolytopeHypograph F := by
  constructor
  · rintro ⟨S, Act, _, _, _, M, e, hM⟩ i
    obtain ⟨a, b, hcoeff, hact⟩ := bellman_forward_coeffs M e i
    have heq :
        cubeHypograph F i =
          {p : (ι → ℝ) × ℝ | p.1 ∈ unitCube ι ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
            ∀ k : Act (e.symm i).1, p.2 ≤ ∑ j : ι, (a k j : ℝ) * p.1 j + (b k : ℝ)} := by
      ext ⟨x, t⟩
      simp only [mem_cubeHypograph_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, ht, hle⟩
        refine ⟨hx, ht, ?_⟩
        rw [hM x hx i, minBellmanOp_apply, Finset.le_inf'_iff] at hle
        simpa only [Finset.mem_univ, forall_true_left, hact x] using hle
      · rintro ⟨hx, ht, hle⟩
        refine ⟨hx, ht, ?_⟩
        rw [hM x hx i, minBellmanOp_apply, Finset.le_inf'_iff]
        simpa only [Finset.mem_univ, forall_true_left, hact x] using hle
    obtain ⟨hpoly, hcp, hpt⟩ := hypographSet_polytope_triple hcoeff.2.1 heq
    exact ⟨hpoly, hcp, hpt, Act (e.symm i).1, inferInstance, M.nonemptyActNonSink (e.symm i),
      a, b, hcoeff, heq⟩
  · intro hHypo
    have hhypo_spec : ∀ i : ι, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
        (a : I → ι → ℚ) (b : I → ℚ),
        ((∀ k j, 0 ≤ a k j) ∧ (∀ k, 0 ≤ b k) ∧ (∀ k, b k + ∑ j, a k j ≤ 1)) ∧
        ∀ x ∈ unitCube ι, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          t ≤ F x i ↔ ∀ k : I, t ≤ ∑ j : ι, (a k j : ℝ) * x j + (b k : ℝ) := by
      intro i
      obtain ⟨_, _, _, I, instFin, instNonempty, a, b, hcoeff, heq⟩ := hHypo i
      refine ⟨I, instFin, instNonempty, a, b, hcoeff, fun x hx t ht ↦ ?_⟩
      have hmem := Set.ext_iff.mp heq (x, t)
      simp only [mem_cubeHypograph_iff, Set.mem_ofPred_eq] at hmem
      exact ⟨fun hle ↦ (hmem.mp ⟨hx, ht, hle⟩).2.2, fun hle ↦ (hmem.mpr ⟨hx, ht, hle⟩).2.2⟩
    choose I instFin instNonempty a b hcoeff hhypo using hhypo_spec
    have ha : ∀ i k j, 0 ≤ a i k j := fun i ↦ (hcoeff i).1
    have hb : ∀ i k, 0 ≤ b i k := fun i ↦ (hcoeff i).2.1
    have hab : ∀ i k, b i k + ∑ j, a i k j ≤ 1 := fun i ↦ (hcoeff i).2.2
    let M := polytopeMDP I a b ha hb hab
    let e := polytopeNonSinkEquiv I a b ha hb hab
    refine ⟨PolytopeState ι, PolytopeAct I, inferInstance, inferInstance,
      fun s ↦ instFintypePolytopeAct I s, M, e, fun x hx i ↦ ?_⟩
    let c : Fin (Fintype.card ι) := Fintype.equivFin ι i
    let i' : ι := (Fintype.equivFin ι).symm c
    have hi' : i' = i := (Fintype.equivFin ι).symm_apply_apply i
    have hxe : x ∘ e ∈ unitCube M.NonSink :=
      (mem_unitCube_iff _).mpr fun s ↦ (mem_unitCube_iff x).mp hx (e s)
    have hy_mem : minBellmanOp M (x ∘ e) (e.symm i) ∈ Set.Icc (0 : ℝ) 1 := by
      simpa using (mem_unitCube_iff _).mp (bellmanOp_mapsTo_unitCube M .min hxe) (e.symm i)
    have hFx_mem : F x i' ∈ Set.Icc (0 : ℝ) 1 := (mem_unitCube_iff _).mp (hF hx) i'
    have hle1 : F x i' ≤ minBellmanOp M (x ∘ e) (e.symm i) := by
      rw [minBellmanOp_apply, Finset.le_inf'_iff]
      intro k _
      have hk_val := polytopeMDP_actionVal I a b ha hb hab c k x
      change actionVal M (e.symm i) k (x ∘ e) = _ at hk_val
      rw [hk_val]
      exact ((hhypo i' x hx (F x i') hFx_mem).mp le_rfl) k
    have hle2 : minBellmanOp M (x ∘ e) (e.symm i) ≤ F x i' := by
      rw [hhypo i' x hx _ hy_mem]
      intro k
      have hk_val := polytopeMDP_actionVal I a b ha hb hab c k x
      change actionVal M (e.symm i) k (x ∘ e) = _ at hk_val
      rw [← hk_val, minBellmanOp_apply]
      exact Finset.inf'_le (fun a' ↦ actionVal M (e.symm i) a' (x ∘ e)) (Finset.mem_univ k)
    have hFi : F x i = F x i' := by rw [hi']
    rw [hFi]
    exact le_antisymm hle1 hle2

/-- Each coordinate hypograph of a rational minimum Bellman operator is a
`TauCeti.IsConvexPolyhedron`, `Convex.IsCompactPolyhedron`, and `Convex.IsPolytope`. -/
lemma cubeHypograph_isPolytope_of_isRationalMinBellman {ι : Type*} [Finite ι]
    {F : (ι → ℝ) → (ι → ℝ)} (hF : IsRationalMinBellmanOnCube F) (i : ι) :
    TauCeti.IsConvexPolyhedron (cubeHypograph F i) ∧
    Convex.IsCompactPolyhedron (cubeHypograph F i) ∧
    Convex.IsPolytope (cubeHypograph F i) := by
  let := Fintype.ofFinite ι
  have hhypo := (isRationalMinBellmanOnCube_iff_polytopeHypograph hF.mapsTo_unitCube).mp hF i
  exact ⟨hhypo.1, hhypo.2.1, hhypo.2.2.1⟩

end PolytopeCharacterization

/-! ### Bellman Operator Mortality Equivalence -/

section Mortality

variable {S : Type*} {Act : S → Type*} [Fintype S] [DecidableEq S] [∀ s, Fintype (Act s)]

/-- Universal (mortality) variant of the Bellman Operator Reachability problem: for every
rational initial vector `s ∈ [0, 1]^{S_d}`, there exists `n : ℕ` such that `Φ^[n] s = t`. -/
def IsBORMortalityYes (M : ReachMDP S Act) (kind : BellmanKind) (t : M.NonSink → ℚ) : Prop :=
  ∀ s : M.NonSink → ℚ, (∀ i, s i ∈ Set.Icc (0 : ℚ) 1) → IsBORYes M kind s t

/-- Definitional characterization of `IsBORMortalityYes`. -/
lemma isBORMortalityYes_iff (M : ReachMDP S Act) (kind : BellmanKind) (t : M.NonSink → ℚ) :
    IsBORMortalityYes M kind t ↔
      ∀ s : M.NonSink → ℚ, (∀ i, s i ∈ Set.Icc (0 : ℚ) 1) → IsBORYes M kind s t :=
  Iff.rfl

private lemma toRealVec_zero_mem_unitCube (M : ReachMDP S Act) :
    toRealVec (0 : M.NonSink → ℚ) ∈ unitCube M.NonSink := by
  rw [mem_unitCube_iff]
  intro i
  simp

private lemma toRealVec_one_mem_unitCube (M : ReachMDP S Act) :
    toRealVec (fun _ : M.NonSink ↦ (1 : ℚ)) ∈ unitCube M.NonSink := by
  rw [mem_unitCube_iff]
  intro i
  simp

/-- If `t` is reachable under `Φ` from both `0` and `1`, then `toRealVec t` is a fixed point of
`bellmanOp M kind`. -/
lemma bellmanOp_fixed_of_isBORYes_zero_and_one (M : ReachMDP S Act) (kind : BellmanKind)
    (t : M.NonSink → ℚ) (h0 : IsBORYes M kind 0 t) (h1 : IsBORYes M kind (fun _ ↦ 1) t) :
    bellmanOp M kind (toRealVec t) = toRealVec t := by
  rw [isBORYes_iff] at h0 h1
  rcases h0 with ⟨n₀, hn₀⟩
  rcases h1 with ⟨n₁, hn₁⟩
  have h0_le : toRealVec (0 : M.NonSink → ℚ) ≤ bellmanOp M kind (toRealVec 0) := by
    intro i
    have hmem := (mem_unitCube_iff _).mp
      (bellmanOp_mapsTo_unitCube M kind (toRealVec_zero_mem_unitCube M)) i
    simpa using hmem.1
  have h1_ge : bellmanOp M kind (toRealVec (fun _ : M.NonSink ↦ (1 : ℚ))) ≤
      toRealVec (fun _ : M.NonSink ↦ (1 : ℚ)) := by
    intro i
    have hmem := (mem_unitCube_iff _).mp
      (bellmanOp_mapsTo_unitCube M kind (toRealVec_one_mem_unitCube M)) i
    simpa using hmem.2
  have ht_le : toRealVec t ≤ bellmanOp M kind (toRealVec t) := by
    calc
      toRealVec t = (bellmanOp M kind)^[n₀] (toRealVec 0) := hn₀.symm
      _ ≤ (bellmanOp M kind)^[n₀] (bellmanOp M kind (toRealVec 0)) :=
          (bellmanOp_mono M kind).iterate n₀ h0_le
      _ = (bellmanOp M kind)^[n₀ + 1] (toRealVec 0) :=
          (Function.iterate_succ_apply (bellmanOp M kind) n₀ _).symm
      _ = bellmanOp M kind ((bellmanOp M kind)^[n₀] (toRealVec 0)) :=
          Function.iterate_succ_apply' (bellmanOp M kind) n₀ _
      _ = bellmanOp M kind (toRealVec t) := by rw [hn₀]
  have ht_ge : bellmanOp M kind (toRealVec t) ≤ toRealVec t := by
    calc
      bellmanOp M kind (toRealVec t) =
          bellmanOp M kind ((bellmanOp M kind)^[n₁] (toRealVec (fun _ ↦ 1))) := by rw [hn₁]
      _ = (bellmanOp M kind)^[n₁ + 1] (toRealVec (fun _ ↦ 1)) :=
          (Function.iterate_succ_apply' (bellmanOp M kind) n₁ _).symm
      _ = (bellmanOp M kind)^[n₁] (bellmanOp M kind (toRealVec (fun _ ↦ 1))) :=
          Function.iterate_succ_apply (bellmanOp M kind) n₁ _
      _ ≤ (bellmanOp M kind)^[n₁] (toRealVec (fun _ ↦ 1)) :=
          (bellmanOp_mono M kind).iterate n₁ h1_ge
      _ = toRealVec t := hn₁
  exact le_antisymm ht_ge ht_le

private lemma exists_uniform_iterate_of_isBORYes_zero_and_one (M : ReachMDP S Act)
    (kind : BellmanKind) (t : M.NonSink → ℚ)
    (h0 : IsBORYes M kind 0 t) (h1 : IsBORYes M kind (fun _ ↦ 1) t) :
    ∃ N : ℕ, ∀ s : M.NonSink → ℚ, (∀ i, s i ∈ Set.Icc (0 : ℚ) 1) →
      ((bellmanOp M kind)^[N]) (toRealVec s) = toRealVec t := by
  have hfix : bellmanOp M kind (toRealVec t) = toRealVec t :=
    bellmanOp_fixed_of_isBORYes_zero_and_one M kind t h0 h1
  have hiter : ∀ m : ℕ, ((bellmanOp M kind)^[m]) (toRealVec t) = toRealVec t := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
  rw [isBORYes_iff] at h0 h1
  rcases h0 with ⟨n₀, hn₀⟩
  rcases h1 with ⟨n₁, hn₁⟩
  refine ⟨max n₀ n₁, fun s hs ↦ ?_⟩
  have hN0 : ((bellmanOp M kind)^[max n₀ n₁]) (toRealVec 0) = toRealVec t := by
    have hsplit : max n₀ n₁ = (max n₀ n₁ - n₀) + n₀ := (Nat.sub_add_cancel (le_max_left n₀ n₁)).symm
    rw [hsplit, Function.iterate_add_apply, hn₀]
    exact hiter _
  have hN1 : ((bellmanOp M kind)^[max n₀ n₁]) (toRealVec (fun _ ↦ 1)) = toRealVec t := by
    have hsplit : max n₀ n₁ = (max n₀ n₁ - n₁) + n₁ :=
      (Nat.sub_add_cancel (le_max_right n₀ n₁)).symm
    rw [hsplit, Function.iterate_add_apply, hn₁]
    exact hiter _
  have h0s : toRealVec (0 : M.NonSink → ℚ) ≤ toRealVec s := fun i ↦ by
    simpa using (hs i).1
  have hs1 : toRealVec s ≤ toRealVec (fun _ : M.NonSink ↦ (1 : ℚ)) := fun i ↦ by
    simp only [toRealVec_apply]
    exact Rat.cast_mono (hs i).2
  have hlow : toRealVec t ≤ ((bellmanOp M kind)^[max n₀ n₁]) (toRealVec s) := by
    rw [← hN0]
    exact (bellmanOp_mono M kind).iterate (max n₀ n₁) h0s
  have hhigh : ((bellmanOp M kind)^[max n₀ n₁]) (toRealVec s) ≤ toRealVec t := by
    rw [← hN1]
    exact (bellmanOp_mono M kind).iterate (max n₀ n₁) hs1
  exact le_antisymm hhigh hlow

/-- **Uniform-Step Bellman Operator Mortality Equivalence** (`discussion.tex:39-42`):
`IsBORMortalityYes M kind t` holds if and only if there exists a single uniform iteration count
`N : ℕ` that maps every rational vector `s ∈ [0, 1]^{S_d}` to `t`. -/
theorem isBORMortalityYes_iff_uniform_iterate (M : ReachMDP S Act) (kind : BellmanKind)
    (t : M.NonSink → ℚ) :
    IsBORMortalityYes M kind t ↔
      ∃ N : ℕ, ∀ s : M.NonSink → ℚ, (∀ i, s i ∈ Set.Icc (0 : ℚ) 1) →
        ((bellmanOp M kind)^[N]) (toRealVec s) = toRealVec t := by
  constructor
  · intro hmort
    exact exists_uniform_iterate_of_isBORYes_zero_and_one M kind t
      (hmort 0 fun _ ↦ ⟨le_rfl, zero_le_one⟩)
      (hmort (fun _ ↦ 1) fun _ ↦ ⟨zero_le_one, le_rfl⟩)
  · rintro ⟨N, hN⟩ s hs
    rw [isBORYes_iff]
    exact ⟨N, hN s hs⟩

/-- **Bellman Operator Mortality Equivalence** (`discussion.tex:37-43`): every rational vector
`s ∈ [0, 1]^{S_d}` reaches `t` under iteration of `Φ` if and only if both extreme vectors `0` and
`1` reach `t`. -/
theorem isBORMortalityYes_iff_zero_and_one (M : ReachMDP S Act) (kind : BellmanKind)
    (t : M.NonSink → ℚ) :
    IsBORMortalityYes M kind t ↔ IsBORYes M kind 0 t ∧ IsBORYes M kind (fun _ ↦ 1) t := by
  constructor
  · intro hmort
    exact ⟨hmort 0 fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      hmort (fun _ ↦ 1) fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  · rintro ⟨h0, h1⟩
    rw [isBORMortalityYes_iff_uniform_iterate]
    exact exists_uniform_iterate_of_isBORYes_zero_and_one M kind t h0 h1

/-- Decidability of Bellman operator mortality given decision procedures for the two extreme
initial vectors `0` and `1` (`discussion.tex:43`). -/
instance instDecidableIsBORMortalityYes (M : ReachMDP S Act) (kind : BellmanKind)
    (t : M.NonSink → ℚ) [Decidable (IsBORYes M kind 0 t)]
    [Decidable (IsBORYes M kind (fun _ ↦ 1) t)] :
    Decidable (IsBORMortalityYes M kind t) :=
  decidable_of_iff
    (IsBORYes M kind 0 t ∧ IsBORYes M kind (fun _ ↦ 1) t)
    (isBORMortalityYes_iff_zero_and_one M kind t).symm

/-- Computable decision procedure for the universal Bellman Operator Reachability (mortality)
problem in arbitrary dimension (`discussion.tex:43`): checks whether `tRat` is the unique fixed
point of `bellmanOpRat M kind`; if so, uses `decidableIsBORYes_of_comparable` at `0` and `1`
(since `uniqueFixedPoint M kind ∈ [0, 1]^{S_d}`), and otherwise uses
`decidableIsBORYes_of_ne_fixedPoint`. -/
def decidableBORMortality (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) (tRat : M.NonSink → ℚ) :
    Decidable (IsBORMortalityYes M kind tRat) :=
  let : DecidableEq (M.NonSink → ℚ) :=
    fun x y ↦ decidable_of_iff (∀ s, x s = y s) funext_iff.symm
  if hfp : bellmanOpRat M kind tRat = tRat then
    have ht : toRealVec tRat = uniqueFixedPoint M kind :=
      eq_uniqueFixedPoint_of_bellmanOp_eq M hnec kind (by rw [bellmanOp_toRealVec, hfp])
    have hmem : ∀ s : M.NonSink, 0 ≤ tRat s ∧ tRat s ≤ 1 := by
      intro s
      have hs := (mem_unitCube_iff _).mp (uniqueFixedPoint_mem_unitCube M hnec kind) s
      rw [← ht, toRealVec_apply] at hs
      exact ⟨Rat.cast_nonneg.mp hs.1, by exact_mod_cast hs.2⟩
    have hcomp0 : VecComparable (0 : M.NonSink → ℚ) tRat :=
      (vecComparable_iff _ _).mpr (Or.inl fun s ↦ (hmem s).1)
    have hcomp1 : VecComparable (fun _ : M.NonSink ↦ (1 : ℚ)) tRat :=
      (vecComparable_iff _ _).mpr (Or.inr fun s ↦ (hmem s).2)
    @instDecidableIsBORMortalityYes _ _ _ _ _ M kind tRat
      (decidableIsBORYes_of_comparable M hnec kind ht hcomp0)
      (decidableIsBORYes_of_comparable M hnec kind ht hcomp1)
  else
    have hne : toRealVec tRat ≠ uniqueFixedPoint M kind := by
      intro ht
      apply hfp
      apply toRealVec_inj
      rw [← bellmanOp_toRealVec, ht, bellmanOp_uniqueFixedPoint M hnec kind]
    @instDecidableIsBORMortalityYes _ _ _ _ _ M kind tRat
      (decidableIsBORYes_of_ne_fixedPoint M hnec kind (fun _ ↦ ⟨le_rfl, zero_le_one⟩) hne)
      (decidableIsBORYes_of_ne_fixedPoint M hnec kind (fun _ ↦ ⟨zero_le_one, le_rfl⟩) hne)

end Mortality

end Papers.arxiv_2502_19923

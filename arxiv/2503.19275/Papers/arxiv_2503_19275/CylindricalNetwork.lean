module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19275.ColumnOperations
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cylindrical Networks, Boundary Measurements, and Network Cuts

This module formalizes Section 2 and Section 3.1–3.2 of David Whiting,
*Boundary measurements of positive networks on a cylinder of maximal rank 2 and 3*
(`arXiv:2503.19275`):

- `Papers.arxiv_2503_19275.CylindricalNetwork` (`Definition 2.1` & `Remark 2.3`): finite acyclic
  weighted directed networks embedded in a cylinder `S¹ × [a, b]` (`a < b`) with strictly axially
  monotone continuous edge arcs, sources on `S¹ × {a}`, sinks on `S¹ × {b}`, and non-source/
  non-sink vertices in `S¹ × (a, b)`.
- `Papers.arxiv_2503_19275.CylindricalNetwork.inDegree`, `outDegree`, `degree`
  (`Definition 2.2`), `exists_strict_axial_embedding` (`Remark 2.3`), and `IsPerfect`
  (`Definition 2.4`).
- `Papers.arxiv_2503_19275.DirectedWalk`, `DirectedWalk.weight` (`Definition 2.5`),
  `boundaryMeasurement`, `IsCoherentBoundaryOrder`, `boundaryMatrix`, and
  `IsBoundaryMeasurementMatrix` (`Definition 2.6`).
- `Papers.arxiv_2503_19275.exists_nonperfect_without_perfect_lift` showing necessity of
  non-isolation in `Lemma 2.7` (proved in `PerfectNetworks.lean`).
- `Papers.arxiv_2503_19275.identityNetwork` (`Remark 3.2`;
  network cuts and `Figure 1`/`Figure 2` are in `NetworkExamples.lean`).
-/

public section

namespace Papers.arxiv_2503_19275

section DirectedWalks

/-- A finite directed path (walk) in a directed graph `(V, E)` with endpoints `src, dst : E → V`. -/
inductive DirectedWalk {V E : Type} (src dst : E → V) : V → V → Type where
  | nil {v : V} : DirectedWalk src dst v v
  | cons (e : E) {w : V} : DirectedWalk src dst (dst e) w → DirectedWalk src dst (src e) w

/-- Number of edges in a directed walk (`Definition 2.5`). -/
@[expose]
def DirectedWalk.length {V E : Type} {src dst : E → V} {u v : V} :
    DirectedWalk src dst u v → ℕ
  | .nil => 0
  | .cons _ p => p.length + 1

@[simp]
theorem DirectedWalk.length_nil {V E : Type} {src dst : E → V} (v : V) :
    (DirectedWalk.nil (src := src) (dst := dst) (v := v)).length = 0 :=
  rfl

@[simp]
theorem DirectedWalk.length_cons {V E : Type} {src dst : E → V}
    (e : E) {w : V} (p : DirectedWalk src dst (dst e) w) :
    (DirectedWalk.cons e p).length = p.length + 1 :=
  rfl

/-- Multiplicative weight `w(p) := ∏ᵢ w(αᵢ)` of a directed walk (`Definition 2.5`). -/
@[expose]
def DirectedWalk.weight {V E : Type} {src dst : E → V} (w : E → {x : ℝ // 0 < x}) {u v : V} :
    DirectedWalk src dst u v → ℝ
  | .nil => 1
  | .cons e p => (w e : ℝ) * p.weight w

@[simp]
theorem DirectedWalk.weight_nil {V E : Type} {src dst : E → V}
    (w : E → {x : ℝ // 0 < x}) (v : V) :
    (DirectedWalk.nil (src := src) (dst := dst) (v := v)).weight w = 1 :=
  rfl

@[simp]
theorem DirectedWalk.weight_cons {V E : Type} {src dst : E → V}
    (w : E → {x : ℝ // 0 < x}) (e : E) {z : V} (p : DirectedWalk src dst (dst e) z) :
    (DirectedWalk.cons e p).weight w = (w e : ℝ) * p.weight w :=
  rfl

theorem DirectedWalk.weight_pos {V E : Type} {src dst : E → V}
    (w : E → {x : ℝ // 0 < x}) {u v : V} (p : DirectedWalk src dst u v) :
    0 < p.weight w := by
  induction p with
  | nil => exact zero_lt_one
  | cons e p ih => exact mul_pos (w e).2 ih

/-- Concatenation of two composable directed walks. -/
def DirectedWalk.append {V E : Type} {src dst : E → V} {u v z : V} :
    DirectedWalk src dst u v → DirectedWalk src dst v z → DirectedWalk src dst u z
  | .nil, q => q
  | .cons e p, q => .cons e (p.append q)

@[simp]
theorem DirectedWalk.length_append {V E : Type} {src dst : E → V} {u v z : V}
    (p : DirectedWalk src dst u v) (q : DirectedWalk src dst v z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [DirectedWalk.append, DirectedWalk.length]
  | cons e p ih => simp [DirectedWalk.append, DirectedWalk.length, ih]; omega

@[simp]
theorem DirectedWalk.weight_append {V E : Type} {src dst : E → V}
    (w : E → {x : ℝ // 0 < x}) {u v z : V}
    (p : DirectedWalk src dst u v) (q : DirectedWalk src dst v z) :
    (p.append q).weight w = p.weight w * q.weight w := by
  induction p with
  | nil => simp [DirectedWalk.append]
  | cons e p ih => simp [DirectedWalk.append, ih, mul_assoc]

/-- Prefix of length `k ≤ p.length` of a directed walk, returning the intermediate vertex and
prefix. -/
def DirectedWalk.take {V E : Type} {src dst : E → V} :
    ∀ {u v : V} (p : DirectedWalk src dst u v) (k : ℕ),
      k ≤ p.length → Σ z : V, DirectedWalk src dst u z
  | u, _, .nil, 0, _ => ⟨u, .nil⟩
  | _, _, .cons e _, 0, _ => ⟨src e, .nil⟩
  | _, _, .nil, _ + 1, hk => absurd hk (by simp [DirectedWalk.length])
  | _, _, .cons e p, k + 1, hk =>
      let ⟨z, q⟩ := p.take k (Nat.succ_le_succ_iff.mp hk)
      ⟨z, .cons e q⟩

/-- Suffix after `k ≤ p.length` steps of a directed walk. -/
def DirectedWalk.drop {V E : Type} {src dst : E → V} :
    ∀ {u v : V} (p : DirectedWalk src dst u v) (k : ℕ) (hk : k ≤ p.length),
      DirectedWalk src dst (p.take k hk).1 v
  | _, _, .nil, 0, _ => .nil
  | _, _, .cons e p, 0, _ => .cons e p
  | _, _, .nil, _ + 1, hk => absurd hk (by simp [DirectedWalk.length])
  | _, _, .cons _ p, k + 1, hk => p.drop k (Nat.succ_le_succ_iff.mp hk)

theorem DirectedWalk.take_append_drop {V E : Type} {src dst : E → V} :
    ∀ {u v : V} (p : DirectedWalk src dst u v) (k : ℕ) (hk : k ≤ p.length),
      (p.take k hk).2.append (p.drop k hk) = p
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .nil, _ + 1, hk => absurd hk (by simp [DirectedWalk.length])
  | _, _, .cons e p, k + 1, hk => by
      dsimp [DirectedWalk.take, DirectedWalk.drop, DirectedWalk.append]
      exact congrArg (DirectedWalk.cons e) (p.take_append_drop k (Nat.succ_le_succ_iff.mp hk))

private def DirectedWalk.subcycle {V E : Type} {src dst : E → V} :
    ∀ {u v : V} (p : DirectedWalk src dst u v) (i j : ℕ)
      (hi : i ≤ p.length) (hj : j ≤ p.length) (_hlt : i < j)
      (_heq : (p.take i hi).1 = (p.take j hj).1),
      Σ (z : V), {c : DirectedWalk src dst z z // 0 < c.length}
  | _, _, .nil, _, _, _, hj, _hlt, _heq => by
      simp [DirectedWalk.length] at hj; omega
  | _, _, .cons e q, 0, j + 1, _, hj, _, heq => by
      dsimp [DirectedWalk.take] at heq
      have hq : j ≤ q.length := Nat.succ_le_succ_iff.mp hj
      let q1 := (q.take j hq).2
      refine ⟨src e,
        .cons e (Eq.ndrec (motive := fun x ↦ DirectedWalk src dst (dst e) x) q1 heq.symm), ?_⟩
      simp [DirectedWalk.length]
  | _, _, .cons _ q, i + 1, j + 1, hi, hj, hlt, heq => by
      dsimp [DirectedWalk.take] at heq
      exact DirectedWalk.subcycle q i j
        (Nat.succ_le_succ_iff.mp hi) (Nat.succ_le_succ_iff.mp hj)
        (Nat.succ_lt_succ_iff.mp hlt) heq

/-- Every directed walk in an acyclic finite graph has length strictly less than
`Fintype.card V`. -/
theorem DirectedWalk.length_lt_card {V E : Type} [Fintype V] {src dst : E → V}
    (hacyc : ∀ (v : V) (c : DirectedWalk src dst v v), c = .nil)
    {u v : V} (p : DirectedWalk src dst u v) :
    p.length < Fintype.card V := by
  by_contra hle
  push Not at hle
  let f : Fin (Fintype.card V + 1) → V := fun i ↦
    (p.take i.val (by have := i.isLt; omega)).1
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp at hcard
  obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hnotinj
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (by omega)
  have hi_le : i.val ≤ p.length := by have := i.isLt; omega
  have hj_le : j.val ≤ p.length := by have := j.isLt; omega
  obtain ⟨z, c, hc_pos⟩ := DirectedWalk.subcycle p i.val j.val hi_le hj_le hlt hij_eq
  have hnil := hacyc z c
  subst hnil
  simp [DirectedWalk.length] at hc_pos

end DirectedWalks

section NetworkDefinition

/-- **Definition 2.1 & Remark 2.3**: A finite positive-weight directed network `N = (V, E, w)`
embedded in a cylinder `S¹ × [a, b]` (`a < b`) via continuous edge arcs `C([0, 1], S¹ × [a, b])`
such that vertices on `S¹ × {a}` are sources, vertices on `S¹ × {b}` are sinks, interior vertices in
`S¹ × (a, b)` are neither sources nor sinks, `(V, E)` contains no oriented cycle, and edges follow
the `Remark 2.3` strictly monotone axial orientation (`embedE_strictMono`). -/
structure CylindricalNetwork where
  /-- Finite vertex set `V`. -/
  V : Type
  /-- Fintype instance on `V`. -/
  [fintypeV : Fintype V]
  /-- Decidable equality on `V`. -/
  [decEqV : DecidableEq V]
  /-- Finite directed edge set `E`. -/
  E : Type
  /-- Fintype instance on `E`. -/
  [fintypeE : Fintype E]
  /-- Decidable equality on `E`. -/
  [decEqE : DecidableEq E]
  /-- Tail (source) endpoint of each edge. -/
  src : E → V
  /-- Head (target) endpoint of each edge. -/
  dst : E → V
  /-- Strictly positive real edge weight `w(e) > 0`. -/
  weight : E → {x : ℝ // 0 < x}
  /-- Lower axial boundary coordinate `a`. -/
  a : ℝ
  /-- Upper axial boundary coordinate `b` (`a < b`). -/
  b : ℝ
  hab : a < b
  /-- Topological embedding of vertices into `S¹ × [a, b]`. -/
  embedV : V ↪ Circle × Set.Icc a b
  /-- Continuous edge arcs in `S¹ × [a, b]` connecting `src e` to `dst e`. -/
  embedE : E → C(Set.Icc (0 : ℝ) 1, Circle × Set.Icc a b)
  embedE_zero : ∀ e : E, embedE e ⟨0, by norm_num⟩ = embedV (src e)
  embedE_one : ∀ e : E, embedE e ⟨1, by norm_num⟩ = embedV (dst e)
  embedE_interior : ∀ (e : E) (t : Set.Icc (0 : ℝ) 1),
    0 < (t : ℝ) → (t : ℝ) < 1 → embedE e t ∉ Set.range embedV
  embedE_disjoint : ∀ {e₁ e₂ : E}, e₁ ≠ e₂ →
    ∀ (t₁ t₂ : Set.Icc (0 : ℝ) 1),
      0 < (t₁ : ℝ) → (t₁ : ℝ) < 1 → 0 < (t₂ : ℝ) → (t₂ : ℝ) < 1 →
      embedE e₁ t₁ ≠ embedE e₂ t₂
  /-- Upward-embedding convention (`Remark 2.3`): edge arcs are strictly axially monotone. -/
  embedE_strictMono : ∀ (e : E) (s₁ s₂ : Set.Icc (0 : ℝ) 1),
    s₁ < s₂ → ((embedE e s₁).2 : ℝ) < ((embedE e s₂).2 : ℝ)
  boundary_in : ∀ v : V, ((embedV v).2 : ℝ) = a → ∀ e : E, dst e ≠ v
  boundary_out : ∀ v : V, ((embedV v).2 : ℝ) = b → ∀ e : E, src e ≠ v
  interior_in : ∀ v : V, a < ((embedV v).2 : ℝ) → ((embedV v).2 : ℝ) < b → ∃ e : E, dst e = v
  interior_out : ∀ v : V, a < ((embedV v).2 : ℝ) → ((embedV v).2 : ℝ) < b → ∃ e : E, src e = v
  acyclic : ∀ (v : V) (p : DirectedWalk src dst v v), p = .nil

instance {N : CylindricalNetwork} : Fintype N.V := N.fintypeV
instance {N : CylindricalNetwork} : DecidableEq N.V := N.decEqV
instance {N : CylindricalNetwork} : Fintype N.E := N.fintypeE
instance {N : CylindricalNetwork} : DecidableEq N.E := N.decEqE

namespace CylindricalNetwork

/-- A vertex `v` is a source (`v ∈ V ∩ (S¹ × {a})`). -/
@[expose]
def IsSource (N : CylindricalNetwork) (v : N.V) : Prop :=
  ((N.embedV v).2 : ℝ) = N.a

/-- Definitional unfolding of `IsSource`. -/
theorem IsSource_def (N : CylindricalNetwork) (v : N.V) :
    N.IsSource v = (((N.embedV v).2 : ℝ) = N.a) := rfl

/-- A vertex `v` is a sink (`v ∈ V ∩ (S¹ × {b})`). -/
@[expose]
def IsSink (N : CylindricalNetwork) (v : N.V) : Prop :=
  ((N.embedV v).2 : ℝ) = N.b

/-- Definitional unfolding of `IsSink`. -/
theorem IsSink_def (N : CylindricalNetwork) (v : N.V) :
    N.IsSink v = (((N.embedV v).2 : ℝ) = N.b) := rfl

/-- A vertex `v` is an interior vertex (`v ∈ V ∩ (S¹ × (a, b))`). -/
@[expose]
def IsInterior (N : CylindricalNetwork) (v : N.V) : Prop :=
  N.a < ((N.embedV v).2 : ℝ) ∧ ((N.embedV v).2 : ℝ) < N.b

noncomputable instance (N : CylindricalNetwork) : DecidablePred N.IsSource :=
  Classical.decPred _

noncomputable instance (N : CylindricalNetwork) : DecidablePred N.IsSink :=
  Classical.decPred _

noncomputable instance (N : CylindricalNetwork) : DecidablePred N.IsInterior :=
  Classical.decPred _

theorem src_ne_dst (N : CylindricalNetwork) (e : N.E) : N.src e ≠ N.dst e := by
  intro h
  let hloop : DirectedWalk N.src N.dst (N.src e) (N.src e) :=
    .cons e (Eq.ndrec (motive := fun x ↦ DirectedWalk N.src N.dst (N.dst e) x) .nil h.symm)
  have hnil := N.acyclic (N.src e) hloop
  have hlen := congrArg DirectedWalk.length hnil
  simp [hloop] at hlen

/-- Every edge arc `N.embedE e` is injective on `[0, 1]`. -/
theorem embedE_injective (N : CylindricalNetwork) (e : N.E) :
    Function.Injective (N.embedE e) := by
  intro s₁ s₂ heq
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact absurd (congrArg (fun p ↦ (p.2 : ℝ)) heq) (N.embedE_strictMono e s₁ s₂ hlt).ne
  · rfl
  · exact absurd (congrArg (fun p ↦ (p.2 : ℝ)) heq) (N.embedE_strictMono e s₂ s₁ hgt).ne'

/-- Every edge in `N` strictly increases the axial coordinate from `src e` to `dst e`. -/
theorem src_snd_lt_dst_snd (N : CylindricalNetwork) (e : N.E) :
    ((N.embedV (N.src e)).2 : ℝ) < ((N.embedV (N.dst e)).2 : ℝ) := by
  have hlt := N.embedE_strictMono e ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩
    (Subtype.mk_lt_mk.mpr zero_lt_one)
  rwa [N.embedE_zero e, N.embedE_one e] at hlt

/-- In-degree of `v` in `N`. -/
@[expose]
def inDegree (N : CylindricalNetwork) (v : N.V) : ℕ :=
  (Finset.univ.filter fun e : N.E ↦ N.dst e = v).card

/-- Definitional unfolding of `inDegree`. -/
theorem inDegree_def (N : CylindricalNetwork) (v : N.V) :
    N.inDegree v = (Finset.univ.filter fun e : N.E ↦ N.dst e = v).card := rfl

/-- Out-degree of `v` in `N`. -/
@[expose]
def outDegree (N : CylindricalNetwork) (v : N.V) : ℕ :=
  (Finset.univ.filter fun e : N.E ↦ N.src e = v).card

/-- Definitional unfolding of `outDegree`. -/
theorem outDegree_def (N : CylindricalNetwork) (v : N.V) :
    N.outDegree v = (Finset.univ.filter fun e : N.E ↦ N.src e = v).card := rfl

/-- **Definition 2.2**: Total degree (valency) `deg(v)` of `v` in `N`. -/
@[expose]
def degree (N : CylindricalNetwork) (v : N.V) : ℕ :=
  N.inDegree v + N.outDegree v

/-- Definitional unfolding of `degree`. -/
theorem degree_def (N : CylindricalNetwork) (v : N.V) :
    N.degree v = N.inDegree v + N.outDegree v := rfl

/-- **Definition 2.4**: `N` is perfect if every source and sink has degree `1` and every interior
vertex has degree `3`. -/
@[expose]
def IsPerfect (N : CylindricalNetwork) : Prop :=
  (∀ v : N.V, N.IsSource v → N.degree v = 1) ∧
  (∀ v : N.V, N.IsSink v → N.degree v = 1) ∧
  (∀ v : N.V, N.IsInterior v → N.degree v = 3)

private theorem exists_topological_rank {V E : Type}
    {src dst : E → V} (hacyc : ∀ (v : V) (p : DirectedWalk src dst v v), p = .nil) :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      ∃ rk : V → ℕ,
        (∀ v ∈ S, rk v < k) ∧
        (∀ u ∈ S, ∀ v ∈ S, (∃ e : E, src e = u ∧ dst e = v) → rk u < rk v)
  | 0, S, hcard => by
      have hemp : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hemp
      exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | k + 1, S, hcard => by
      classical
      have hsne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hex_max : ∃ vmax ∈ S, ∀ e : E, src e = vmax → dst e ∉ S := by
        by_contra hcon
        push Not at hcon
        obtain ⟨v₀, hv₀⟩ := hsne
        let SubV := {v : V // v ∈ S}
        have hstep : ∀ x : SubV, ∃ (y : SubV) (e : E), src e = x.1 ∧ dst e = y.1 := by
          intro x
          obtain ⟨e, hsrc, hdst⟩ := hcon x.1 x.2
          exact ⟨⟨dst e, hdst⟩, e, hsrc, rfl⟩
        let nextV : SubV → SubV := fun x ↦ (hstep x).choose
        let nextE : ∀ x : SubV, E := fun x ↦ (hstep x).choose_spec.choose
        have hnext_src : ∀ x : SubV, src (nextE x) = x.1 :=
          fun x ↦ (hstep x).choose_spec.choose_spec.1
        have hnext_dst : ∀ x : SubV, dst (nextE x) = (nextV x).1 :=
          fun x ↦ (hstep x).choose_spec.choose_spec.2
        let seq : ℕ → SubV := Nat.rec ⟨v₀, hv₀⟩ (fun _ cur ↦ nextV cur)
        have hcard_sub : Fintype.card SubV < Fintype.card (Fin (k + 2)) := by
          simp [SubV, Fintype.card_coe, hcard]
        obtain ⟨i, j, hij_ne, hij_eq⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun idx : Fin (k + 2) ↦ seq idx.val) hcard_sub
        wlog hlt : i.val < j.val generalizing i j
        · exact this j i hij_ne.symm hij_eq.symm (by omega)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
        let stepWalk : ∀ t : ℕ, DirectedWalk src dst (seq t).1 (seq (t + 1)).1 :=
          fun t ↦
            Eq.ndrec (motive := fun u ↦ DirectedWalk src dst u (seq (t + 1)).1)
              (Eq.ndrec (motive := fun v ↦ DirectedWalk src dst (src (nextE (seq t))) v)
                (.cons (nextE (seq t)) .nil) (hnext_dst (seq t)))
              (hnext_src (seq t))
        have hstepWalk_len : ∀ t : ℕ, (stepWalk t).length = 1 := by
          intro t
          have h1 : ∀ (v : V) (hv : dst (nextE (seq t)) = v),
              (Eq.ndrec (motive := fun x ↦ DirectedWalk src dst (src (nextE (seq t))) x)
                (.cons (nextE (seq t)) .nil) hv).length = 1 := by
            rintro _ rfl; rfl
          have h2 : ∀ (u : V) (hu : src (nextE (seq t)) = u)
              (q : DirectedWalk src dst (src (nextE (seq t))) (seq (t + 1)).1),
              (Eq.ndrec (motive := fun x ↦ DirectedWalk src dst x (seq (t + 1)).1)
                q hu).length = q.length := by
            rintro _ rfl _; rfl
          dsimp [stepWalk]
          rw [h2, h1]
        let walkSeq : ∀ (t d : ℕ), DirectedWalk src dst (seq t).1 (seq (t + d + 1)).1 :=
          fun t d ↦
            Nat.rec (motive := fun d ↦ DirectedWalk src dst (seq t).1 (seq (t + d + 1)).1)
              (stepWalk t)
              (fun d ih ↦
                have hidx : t + d + 1 + 1 = t + (d + 1) + 1 := by omega
                ih.append
                  (Eq.ndrec (motive := fun n ↦
                    DirectedWalk src dst (seq (t + d + 1)).1 (seq n).1)
                    (stepWalk (t + d + 1)) hidx))
              d
        have hwalk_len : ∀ (t d : ℕ), (walkSeq t d).length = d + 1 := by
          intro t d
          induction d with
          | zero => exact hstepWalk_len t
          | succ d ih =>
              dsimp [walkSeq]
              rw [DirectedWalk.length_append, hstepWalk_len (t + d + 1)]
              exact congrArg (· + 1) ih
        have hj_eq : i.val + d + 1 = j.val := by omega
        have hv_eq : (seq (i.val + d + 1)).1 = (seq i.val).1 := by
          rw [hj_eq]; exact congrArg Subtype.val hij_eq.symm
        let w₀ : DirectedWalk src dst (seq i.val).1 (seq i.val).1 :=
          Eq.ndrec (motive := fun x ↦ DirectedWalk src dst (seq i.val).1 x)
            (walkSeq i.val d) hv_eq
        have hw₀_len : w₀.length = d + 1 := by
          have hlen3 : ∀ (x : V) (hx : (seq (i.val + d + 1)).1 = x),
              (Eq.ndrec (motive := fun y ↦ DirectedWalk src dst (seq i.val).1 y)
                (walkSeq i.val d) hx).length = (walkSeq i.val d).length := by
            rintro _ rfl; rfl
          dsimp [w₀]
          rw [hlen3, hwalk_len]
        have hnil := hacyc (seq i.val).1 w₀
        rw [hnil] at hw₀_len
        simp [DirectedWalk.length] at hw₀_len
      obtain ⟨vmax, hvmax, hno_out⟩ := hex_max
      let S' := S.erase vmax
      have hcard' : S'.card = k := by
        rw [Finset.card_erase_of_mem hvmax, hcard]; omega
      obtain ⟨rk', hrk'_lt, hrk'_edge⟩ := exists_topological_rank hacyc k S' hcard'
      refine ⟨fun v ↦ if v = vmax then k else rk' v, ?_, ?_⟩
      · intro v hv
        by_cases hvm : v = vmax
        · simp [hvm]
        · simp only [hvm, ↓reduceIte]
          exact (hrk'_lt v (Finset.mem_erase.2 ⟨hvm, hv⟩)).trans (Nat.lt_succ_self k)
      · intro u hu v hv ⟨e, hsrc, hdst⟩
        have hu_ne : u ≠ vmax := fun h ↦ hno_out e (hsrc.trans h) (hdst ▸ hv)
        have hu' : u ∈ S' := Finset.mem_erase.2 ⟨hu_ne, hu⟩
        by_cases hvm : v = vmax
        · simp only [hu_ne, hvm, ↓reduceIte]
          exact hrk'_lt u hu'
        · simp only [hu_ne, hvm, ↓reduceIte]
          exact hrk'_edge u hu' v (Finset.mem_erase.2 ⟨hvm, hv⟩) ⟨e, hsrc, hdst⟩

/-- **Remark 2.3**: Every finite acyclic directed graph `(V, E)` with disjoint boundary predicates
`isSrc` (no incoming edges) and `isSnk` (no outgoing edges) admits a topological height assignment
`h : V → [a, b]` agreeing with `a` on sources and `b` on sinks, taking values in `(a, b)` on
interior vertices, and orienting every edge strictly forward (`h(src e) < h(dst e)`). -/
theorem exists_strict_axial_embedding {V E : Type} [Finite V]
    (src dst : E → V) (a b : ℝ) (hab : a < b) (isSrc isSnk : V → Prop)
    (hdisj : ∀ v : V, ¬ (isSrc v ∧ isSnk v))
    (hbound_in : ∀ v : V, isSrc v → ∀ e : E, dst e ≠ v)
    (hbound_out : ∀ v : V, isSnk v → ∀ e : E, src e ≠ v)
    (hacyc : ∀ (v : V) (p : DirectedWalk src dst v v), p = .nil) :
    ∃ h : V → Set.Icc a b,
      (∀ v : V, isSrc v → (h v : ℝ) = a) ∧
      (∀ v : V, isSnk v → (h v : ℝ) = b) ∧
      (∀ v : V, ¬ isSrc v → ¬ isSnk v → a < (h v : ℝ) ∧ (h v : ℝ) < b) ∧
      (∀ e : E, (h (src e) : ℝ) < (h (dst e) : ℝ)) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨rk, hrk_lt, hrk_edge⟩ :=
    exists_topological_rank hacyc (Fintype.card V) Finset.univ (Finset.card_univ)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) + 2 := by positivity
  let mid : V → ℝ := fun v ↦
    a + (b - a) * ((rk v : ℝ) + 1) / ((Fintype.card V : ℝ) + 2)
  have hmid_bounds : ∀ v : V, a < mid v ∧ mid v < b := by
    intro v
    have h1 : (0 : ℝ) < (rk v : ℝ) + 1 := by positivity
    have hrk_real : (rk v : ℝ) < (Fintype.card V : ℝ) :=
      Nat.cast_lt.mpr (hrk_lt v (Finset.mem_univ v))
    have h2 : (rk v : ℝ) + 1 < (Fintype.card V : ℝ) + 2 := by linarith
    refine ⟨?_, ?_⟩
    · dsimp [mid]
      have : 0 < (b - a) * ((rk v : ℝ) + 1) / ((Fintype.card V : ℝ) + 2) :=
        div_pos (mul_pos hba h1) hden_pos
      linarith
    · dsimp [mid]
      have hfrac : ((rk v : ℝ) + 1) / ((Fintype.card V : ℝ) + 2) < 1 :=
        (div_lt_one hden_pos).mpr h2
      have : (b - a) * ((rk v : ℝ) + 1) / ((Fintype.card V : ℝ) + 2) < b - a := by
        rw [mul_div_assoc]; exact mul_lt_of_lt_one_right hba hfrac
      linarith
  let h : V → Set.Icc a b := fun v ↦
    if isSrc v then ⟨a, le_rfl, hab.le⟩
    else if isSnk v then ⟨b, hab.le, le_rfl⟩
    else ⟨mid v, (hmid_bounds v).1.le, (hmid_bounds v).2.le⟩
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro v hv; simp [h, hv]
  · intro v hv
    have hns : ¬ isSrc v := fun hs ↦ hdisj v ⟨hs, hv⟩
    simp [h, hns, hv]
  · intro v hns hnt
    simp only [h, hns, hnt, ↓reduceIte]
    exact hmid_bounds v
  · intro e
    have hsrc_not_sink : ¬ isSnk (src e) := fun hs ↦ hbound_out (src e) hs e rfl
    have hdst_not_src : ¬ isSrc (dst e) := fun hs ↦ hbound_in (dst e) hs e rfl
    have hrk_e : (rk (src e) : ℝ) < (rk (dst e) : ℝ) :=
      Nat.cast_lt.mpr (hrk_edge (src e) (Finset.mem_univ _) (dst e) (Finset.mem_univ _)
        ⟨e, rfl, rfl⟩)
    by_cases hs_src : isSrc (src e)
    · simp only [h, hs_src, hdst_not_src, ↓reduceIte]
      split_ifs with hd_snk
      · exact hab
      · exact (hmid_bounds (dst e)).1
    · simp only [h, hs_src, hsrc_not_sink, hdst_not_src, ↓reduceIte]
      split_ifs with hd_snk
      · exact (hmid_bounds (src e)).2
      · dsimp [mid]
        have hlt_num : (b - a) * ((rk (src e) : ℝ) + 1) <
            (b - a) * ((rk (dst e) : ℝ) + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hba
        linarith [div_lt_div_of_pos_right hlt_num hden_pos]

/-- Sum of multiplicative weights `∏_{e ∈ p} w(e)` of all directed walks of length `k` from `u`
to `v` in `N` (`Definition 2.5`–`2.6`). -/
@[expose]
def walkWeightSumOfLen (N : CylindricalNetwork) : ℕ → N.V → N.V → ℝ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v =>
      ∑ e ∈ Finset.univ.filter (fun e : N.E ↦ N.src e = u),
        (N.weight e : ℝ) * walkWeightSumOfLen N k (N.dst e) v

@[simp]
theorem walkWeightSumOfLen_zero (N : CylindricalNetwork) (u v : N.V) :
    walkWeightSumOfLen N 0 u v = if u = v then 1 else 0 := rfl

theorem walkWeightSumOfLen_succ (N : CylindricalNetwork) (k : ℕ) (u v : N.V) :
    walkWeightSumOfLen N (k + 1) u v =
      ∑ e ∈ Finset.univ.filter (fun e : N.E ↦ N.src e = u),
        (N.weight e : ℝ) * walkWeightSumOfLen N k (N.dst e) v := rfl

theorem walkWeightSumOfLen_succ_dst (N : CylindricalNetwork) (k : ℕ) (u v : N.V) :
    walkWeightSumOfLen N (k + 1) u v =
      ∑ e ∈ Finset.univ.filter (fun e : N.E ↦ N.dst e = v),
        walkWeightSumOfLen N k u (N.src e) * (N.weight e : ℝ) := by
  induction k generalizing u with
  | zero =>
      simp only [walkWeightSumOfLen_succ, walkWeightSumOfLen_zero, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hs : N.src e = u
      · subst hs
        by_cases hd : N.dst e = v <;> simp [hd]
      · simp [hs, Ne.symm hs]
  | succ k ih =>
      rw [walkWeightSumOfLen_succ]
      simp_rw [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, ← walkWeightSumOfLen_succ]

theorem walkWeightSumOfLen_nonneg (N : CylindricalNetwork) (k : ℕ) (u v : N.V) :
    0 ≤ walkWeightSumOfLen N k u v := by
  induction k generalizing u with
  | zero =>
      dsimp [walkWeightSumOfLen]
      split_ifs <;> norm_num
  | succ k ih =>
      dsimp [walkWeightSumOfLen]
      refine Finset.sum_nonneg fun e _ ↦ ?_
      exact mul_nonneg (N.weight e).2.le (ih (N.dst e))

theorem weight_le_walkWeightSumOfLen (N : CylindricalNetwork) :
    ∀ {u v : N.V} (p : DirectedWalk N.src N.dst u v),
      p.weight N.weight ≤ walkWeightSumOfLen N p.length u v
  | u, _, .nil => by simp [DirectedWalk.weight]
  | _, v, .cons e q => by
      dsimp [DirectedWalk.length, DirectedWalk.weight, walkWeightSumOfLen]
      have hterm :
          (N.weight e : ℝ) * q.weight N.weight ≤
            (N.weight e : ℝ) * walkWeightSumOfLen N q.length (N.dst e) v :=
        mul_le_mul_of_nonneg_left (weight_le_walkWeightSumOfLen N q) (N.weight e).2.le
      have he_mem : e ∈ Finset.univ.filter (fun e' : N.E ↦ N.src e' = N.src e) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ e, rfl⟩
      have hsum := Finset.single_le_sum
        (fun e' _ ↦
          mul_nonneg (N.weight e').2.le (walkWeightSumOfLen_nonneg N q.length (N.dst e') v))
        he_mem
      exact hterm.trans hsum

/-- **Definition 2.6**: Boundary measurement `M_{ij} := ∑_{p ∈ P_{ij}} w(p)` between `u` and `v`. -/
@[expose]
def boundaryMeasurement (N : CylindricalNetwork) (u v : N.V) : ℝ :=
  ∑ k ∈ Finset.range (Fintype.card N.V), walkWeightSumOfLen N k u v

/-- Definitional unfolding of `boundaryMeasurement`. -/
theorem boundaryMeasurement_def (N : CylindricalNetwork) (u v : N.V) :
    boundaryMeasurement N u v =
      ∑ k ∈ Finset.range (Fintype.card N.V), walkWeightSumOfLen N k u v := rfl

theorem boundaryMeasurement_nonneg (N : CylindricalNetwork) (u v : N.V) :
    0 ≤ boundaryMeasurement N u v :=
  Finset.sum_nonneg fun k _ ↦ walkWeightSumOfLen_nonneg N k u v

theorem boundaryMeasurement_pos_of_walk (N : CylindricalNetwork) {u v : N.V}
    (p : DirectedWalk N.src N.dst u v) :
    0 < boundaryMeasurement N u v := by
  have hk_mem : p.length ∈ Finset.range (Fintype.card N.V) :=
    Finset.mem_range.2 (p.length_lt_card N.acyclic)
  have hle1 : p.weight N.weight ≤ walkWeightSumOfLen N p.length u v :=
    weight_le_walkWeightSumOfLen N p
  have hle2 : walkWeightSumOfLen N p.length u v ≤ boundaryMeasurement N u v :=
    Finset.single_le_sum (fun k _ ↦ walkWeightSumOfLen_nonneg N k u v) hk_mem
  exact lt_of_lt_of_le (p.weight_pos N.weight) (hle1.trans hle2)

/-- Coherent boundary circle orientation (`Definition 2.6`): both boundary circles `S¹ × {a}` and
`S¹ × {b}` are oriented in the same direction (both positively or both negatively) with respect to
the cyclic ordering of sources and sinks around each circle. -/
@[expose]
def IsCoherentBoundaryOrder {m n : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V) : Prop :=
  ∃ (θ_src θ_snk : ℝ),
    ((∀ i₁ i₂ : Fin m, i₁ < i₂ →
        Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs i₁)).1 : Circle) : ℂ) <
          Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs i₂)).1 : Circle) : ℂ)) ∧
     (∀ j₁ j₂ : Fin n, j₁ < j₂ →
        Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks j₁)).1 : Circle) : ℂ) <
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks j₂)).1 : Circle) : ℂ))) ∨
    ((∀ i₁ i₂ : Fin m, i₁ < i₂ →
        Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs i₂)).1 : Circle) : ℂ) <
          Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs i₁)).1 : Circle) : ℂ)) ∧
     (∀ j₁ j₂ : Fin n, j₁ < j₂ →
        Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks j₂)).1 : Circle) : ℂ) <
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks j₁)).1 : Circle) : ℂ)))

/-- **Definition 2.6**: The `m × n` boundary measurement matrix `M := {M_{ij}}` of `N` with
respect to ordered sources `srcs` and ordered sinks `snks`. -/
@[expose]
def boundaryMatrix {m n : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ boundaryMeasurement N (srcs i) (snks j)

/-- Definitional unfolding of `boundaryMatrix`. -/
theorem boundaryMatrix_def {m n : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V) :
    boundaryMatrix N srcs snks =
      Matrix.of fun i j ↦ boundaryMeasurement N (srcs i) (snks j) := rfl

@[simp, grind =]
theorem boundaryMatrix_apply {m n : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V) (i : Fin m) (j : Fin n) :
    boundaryMatrix N srcs snks i j = boundaryMeasurement N (srcs i) (snks j) := rfl

theorem boundaryMatrix_isNonneg {m n : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V) :
    IsNonnegMatrix (boundaryMatrix N srcs snks) :=
  fun i j ↦ boundaryMeasurement_nonneg N (srcs i) (snks j)

end CylindricalNetwork

/-- `M` is a boundary measurement matrix for some cylindrical network `N` (`Definition 2.6`). -/
@[expose]
def IsBoundaryMeasurementMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (N : CylindricalNetwork) (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V),
    (∀ i : Fin m, N.IsSource (srcs i)) ∧
    (∀ j : Fin n, N.IsSink (snks j)) ∧
    (∀ v : N.V, N.IsSource v → v ∈ Set.range srcs) ∧
    (∀ v : N.V, N.IsSink v → v ∈ Set.range snks) ∧
    CylindricalNetwork.IsCoherentBoundaryOrder N srcs snks ∧
    M = CylindricalNetwork.boundaryMatrix N srcs snks

end NetworkDefinition

section ExamplesAndCuts

/-- Straight segment arc in `Circle × [a, b]` connecting `(Circle.exp θ₁, z₁)` to
`(Circle.exp θ₂, z₂)`. -/
@[expose]
noncomputable def straightCylinderArc {a b : ℝ} (_hab : a < b) (θ₁ θ₂ : ℝ)
    (z₁ z₂ : Set.Icc a b) : C(Set.Icc (0 : ℝ) 1, Circle × Set.Icc a b) where
  toFun t :=
    (Circle.exp ((1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂),
     ⟨(1 - (t : ℝ)) * (z₁ : ℝ) + (t : ℝ) * (z₂ : ℝ),
      by
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
        obtain ⟨hz1a, _⟩ := Set.mem_Icc.mp z₁.2
        obtain ⟨hz2a, _⟩ := Set.mem_Icc.mp z₂.2
        nlinarith,
      by
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
        obtain ⟨_, hz1b⟩ := Set.mem_Icc.mp z₁.2
        obtain ⟨_, hz2b⟩ := Set.mem_Icc.mp z₂.2
        nlinarith⟩)
  continuous_toFun := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
    · exact Circle.exp.continuous.comp (by fun_prop)
    · fun_prop

@[simp]
theorem straightCylinderArc_apply_fst {a b : ℝ} (hab : a < b) (θ₁ θ₂ : ℝ)
    (z₁ z₂ : Set.Icc a b) (t : Set.Icc (0 : ℝ) 1) :
    (straightCylinderArc hab θ₁ θ₂ z₁ z₂ t).1 =
      Circle.exp ((1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂) := rfl

@[simp]
theorem straightCylinderArc_apply_snd {a b : ℝ} (hab : a < b) (θ₁ θ₂ : ℝ)
    (z₁ z₂ : Set.Icc a b) (t : Set.Icc (0 : ℝ) 1) :
    ((straightCylinderArc hab θ₁ θ₂ z₁ z₂ t).2 : ℝ) =
      (1 - (t : ℝ)) * (z₁ : ℝ) + (t : ℝ) * (z₂ : ℝ) := rfl

private lemma circleExp_injective_of_Ico {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (h : Circle.exp x = Circle.exp y) : x = y := by
  have hpi : (1 : ℝ) - 0 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  exact Circle.exp_injOn_Ico hpi ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ h

private lemma arg_circleExp_eq_of_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Complex.arg ((Circle.exp x : Circle) : ℂ) = x := by
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  exact Circle.arg_exp (by linarith) (by linarith)

/-- **Remark 3.2 (`identityNetwork`)**: The canonical `m`-strand cylindrical network on
`Circle × [0, 1]` with `m` parallel edges of weight `1`, realizing `I_m` as a perfect network. -/
@[expose]
noncomputable def identityNetwork (m : ℕ) : CylindricalNetwork where
  V := Fin m ⊕ Fin m
  E := Fin m
  src := Sum.inl
  dst := Sum.inr
  weight _ := ⟨1, zero_lt_one⟩
  a := 0
  b := 1
  hab := zero_lt_one
  embedV :=
    ⟨fun v ↦ match v with
      | Sum.inl r =>
          (Circle.exp ((r : ℝ) / ((m : ℝ) + 1)), ⟨0, le_rfl, zero_le_one⟩)
      | Sum.inr r =>
          (Circle.exp ((r : ℝ) / ((m : ℝ) + 1)), ⟨1, zero_le_one, le_rfl⟩),
     by
      intro u v huv
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      cases u with
      | inl r₁ =>
          cases v with
          | inl r₂ =>
              have hc := congrArg Prod.fst huv
              dsimp at hc
              have hr1 : (r₁ : ℝ) < (m : ℝ) + 1 := by
                have : (r₁ : ℝ) < (m : ℝ) := Nat.cast_lt.mpr r₁.isLt; linarith
              have hr2 : (r₂ : ℝ) < (m : ℝ) + 1 := by
                have : (r₂ : ℝ) < (m : ℝ) := Nat.cast_lt.mpr r₂.isLt; linarith
              have heq := circleExp_injective_of_Ico
                (div_nonneg (Nat.cast_nonneg _) hm_pos.le) ((div_lt_one hm_pos).mpr hr1)
                (div_nonneg (Nat.cast_nonneg _) hm_pos.le) ((div_lt_one hm_pos).mpr hr2) hc
              have hcast : (r₁ : ℝ) = (r₂ : ℝ) := (div_left_inj₀ hm_pos.ne').mp heq
              exact congrArg Sum.inl (Fin.ext (Nat.cast_injective hcast))
          | inr r₂ =>
              have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
              norm_num at hz
      | inr r₁ =>
          cases v with
          | inl r₂ =>
              have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
              norm_num at hz
          | inr r₂ =>
              have hc := congrArg Prod.fst huv
              dsimp at hc
              have hr1 : (r₁ : ℝ) < (m : ℝ) + 1 := by
                have : (r₁ : ℝ) < (m : ℝ) := Nat.cast_lt.mpr r₁.isLt; linarith
              have hr2 : (r₂ : ℝ) < (m : ℝ) + 1 := by
                have : (r₂ : ℝ) < (m : ℝ) := Nat.cast_lt.mpr r₂.isLt; linarith
              have heq := circleExp_injective_of_Ico
                (div_nonneg (Nat.cast_nonneg _) hm_pos.le) ((div_lt_one hm_pos).mpr hr1)
                (div_nonneg (Nat.cast_nonneg _) hm_pos.le) ((div_lt_one hm_pos).mpr hr2) hc
              have hcast : (r₁ : ℝ) = (r₂ : ℝ) := (div_left_inj₀ hm_pos.ne').mp heq
              exact congrArg Sum.inr (Fin.ext (Nat.cast_injective hcast))⟩
  embedE r :=
    straightCylinderArc zero_lt_one
      ((r : ℝ) / ((m : ℝ) + 1)) ((r : ℝ) / ((m : ℝ) + 1))
      ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩
  embedE_zero r := by ext <;> dsimp [straightCylinderArc] <;> simp
  embedE_one r := by ext <;> dsimp [straightCylinderArc] <;> simp
  embedE_interior r t ht0 ht1 := by
    rintro ⟨u, hu⟩
    have hz := congrArg (fun p ↦ (p.2 : ℝ)) hu
    dsimp [straightCylinderArc] at hz
    cases u <;> change _ = _ at hz <;> simp at hz <;> linarith
  embedE_disjoint {r₁ r₂} hne t₁ t₂ _ _ _ _ heq := by
    apply hne
    have hc := congrArg Prod.fst heq
    dsimp [straightCylinderArc] at hc
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : (1 - (t₁ : ℝ)) * ((r₁ : ℝ) / ((m : ℝ) + 1)) +
        (t₁ : ℝ) * ((r₁ : ℝ) / ((m : ℝ) + 1)) = (r₁ : ℝ) / ((m : ℝ) + 1) := by ring
    have h2 : (1 - (t₂ : ℝ)) * ((r₂ : ℝ) / ((m : ℝ) + 1)) +
        (t₂ : ℝ) * ((r₂ : ℝ) / ((m : ℝ) + 1)) = (r₂ : ℝ) / ((m : ℝ) + 1) := by ring
    rw [h1, h2] at hc
    have hr1 : (r₁ : ℝ) < (m : ℝ) + 1 := by
      have : (r₁ : ℝ) < (m : ℝ) := Nat.cast_lt.mpr r₁.isLt; linarith
    have hr2 : (r₂ : ℝ) < (m : ℝ) + 1 := by
      have : (r₂ : ℝ) < (m : ℝ) := Nat.cast_lt.mpr r₂.isLt; linarith
    have hdiv := circleExp_injective_of_Ico
      (div_nonneg (Nat.cast_nonneg _) hm_pos.le) ((div_lt_one hm_pos).mpr hr1)
      (div_nonneg (Nat.cast_nonneg _) hm_pos.le) ((div_lt_one hm_pos).mpr hr2) hc
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hm_pos.ne').mp hdiv))
  embedE_strictMono _ s₁ s₂ hlt := by
    simp only [straightCylinderArc_apply_snd, mul_zero, mul_one, zero_add]
    exact Subtype.mk_lt_mk.mp hlt
  boundary_in v hv e := by
    cases v with
    | inl _ => simp
    | inr _ => dsimp at hv; norm_num at hv
  boundary_out v hv e := by
    cases v with
    | inl _ => dsimp at hv; norm_num at hv
    | inr _ => simp
  interior_in v hva hvb := by
    cases v <;> dsimp at hva hvb <;> linarith
  interior_out v hva hvb := by
    cases v <;> dsimp at hva hvb <;> linarith
  acyclic v p := by
    cases p with
    | nil => rfl
    | cons _ q => cases q

@[simp]
theorem identityNetwork_a (m : ℕ) : (identityNetwork m).a = 0 := rfl

@[simp]
theorem identityNetwork_b (m : ℕ) : (identityNetwork m).b = 1 := rfl

theorem identityNetwork_embedV_inl (m : ℕ) (r : Fin m) :
    ((identityNetwork m).embedV (Sum.inl r)).2 = ⟨0, le_rfl, zero_le_one⟩ := rfl

theorem identityNetwork_embedV_inr (m : ℕ) (r : Fin m) :
    ((identityNetwork m).embedV (Sum.inr r)).2 = ⟨1, zero_le_one, le_rfl⟩ := rfl

theorem identityNetwork_isPerfect (m : ℕ) : (identityNetwork m).IsPerfect := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    dsimp [identityNetwork] at v
    cases v with
    | inl r =>
        have hin : (identityNetwork m).inDegree (Sum.inl r) = 0 := by
          simp [CylindricalNetwork.inDegree, identityNetwork]
        have hout : (identityNetwork m).outDegree (Sum.inl r) = 1 := by
          dsimp [CylindricalNetwork.outDegree, identityNetwork]
          simp [Finset.filter_eq']
        simp [CylindricalNetwork.degree, hin, hout]
    | inr r => dsimp [CylindricalNetwork.IsSource, identityNetwork] at hv; norm_num at hv
  · intro v hv
    dsimp [identityNetwork] at v
    cases v with
    | inl r => dsimp [CylindricalNetwork.IsSink, identityNetwork] at hv; norm_num at hv
    | inr r =>
        have hin : (identityNetwork m).inDegree (Sum.inr r) = 1 := by
          dsimp [CylindricalNetwork.inDegree, identityNetwork]
          simp [Finset.filter_eq']
        have hout : (identityNetwork m).outDegree (Sum.inr r) = 0 := by
          simp [CylindricalNetwork.outDegree, identityNetwork]
        simp [CylindricalNetwork.degree, hin, hout]
  · intro v ⟨hva, hvb⟩
    dsimp [identityNetwork] at v hva hvb
    cases v with
    | inl r => change (0 : ℝ) < 0 at hva; linarith
    | inr r => change (1 : ℝ) < 1 at hvb; linarith

/-- **Remark 3.2**: The identity matrix `1 : Matrix (Fin m) (Fin m) ℝ` is the boundary measurement
matrix of `identityNetwork m` under the canonical coherent source/sink orderings. -/
theorem isBoundaryMeasurementMatrix_one (m : ℕ) :
    IsBoundaryMeasurementMatrix (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let srcs : Fin m ↪ (identityNetwork m).V :=
    { toFun := fun r ↦ Sum.inl r, inj' := fun _ _ h ↦ Sum.inl.inj h }
  let snks : Fin m ↪ (identityNetwork m).V :=
    { toFun := fun r ↦ Sum.inr r, inj' := fun _ _ h ↦ Sum.inr.inj h }
  refine ⟨identityNetwork m, srcs, snks, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; change ((0 : ℝ) = 0); rfl
  · intro j; change ((1 : ℝ) = 1); rfl
  · intro v hv
    dsimp [identityNetwork] at v
    cases v with
    | inl r => exact ⟨r, rfl⟩
    | inr r => dsimp [CylindricalNetwork.IsSource, identityNetwork] at hv; norm_num at hv
  · intro v hv
    dsimp [identityNetwork] at v
    cases v with
    | inl r => dsimp [CylindricalNetwork.IsSink, identityNetwork] at hv; norm_num at hv
    | inr r => exact ⟨r, rfl⟩
  · refine ⟨0, 0, Or.inl ?_⟩
    simp only [neg_zero, Circle.exp_zero, one_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have harg : ∀ r : Fin m,
        Complex.arg (((identityNetwork m).embedV (srcs r)).1 : ℂ) =
          (r : ℝ) / ((m : ℝ) + 1) := by
      intro r
      have hr : (r : ℝ) < (m : ℝ) + 1 := by
        have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr r.isLt; linarith
      have hr1 : Complex.arg (((identityNetwork m).embedV (srcs r)).1 : ℂ) =
          Complex.arg ((Circle.exp ((r : ℝ) / ((m : ℝ) + 1)) : Circle) : ℂ) := rfl
      rw [hr1]
      exact arg_circleExp_eq_of_Ico
        (div_nonneg (Nat.cast_nonneg _) hm_pos.le) ((div_lt_one hm_pos).mpr hr)
    refine ⟨fun i₁ i₂ hlt ↦ ?_, fun j₁ j₂ hlt ↦ ?_⟩
    · rw [harg i₁, harg i₂]
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hm_pos
    · have harg' : ∀ r : Fin m,
          Complex.arg (((identityNetwork m).embedV (snks r)).1 : ℂ) =
            (r : ℝ) / ((m : ℝ) + 1) := by
        intro r
        have hr : (r : ℝ) < (m : ℝ) + 1 := by
          have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr r.isLt; linarith
        have hr1 : Complex.arg (((identityNetwork m).embedV (snks r)).1 : ℂ) =
            Complex.arg ((Circle.exp ((r : ℝ) / ((m : ℝ) + 1)) : Circle) : ℂ) := rfl
        rw [hr1]
        exact arg_circleExp_eq_of_Ico
          (div_nonneg (Nat.cast_nonneg _) hm_pos.le) ((div_lt_one hm_pos).mpr hr)
      rw [harg' j₁, harg' j₂]
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hm_pos
  · ext i j
    simp only [CylindricalNetwork.boundaryMatrix, Matrix.of_apply,
      CylindricalNetwork.boundaryMeasurement]
    have hcard : Fintype.card (identityNetwork m).V = 2 * m := by
      change Fintype.card (Fin m ⊕ Fin m) = 2 * m
      simp [two_mul]
    rw [hcard]
    have h0 :
        CylindricalNetwork.walkWeightSumOfLen (identityNetwork m) 0 (srcs i) (snks j) = 0 := by
      change CylindricalNetwork.walkWeightSumOfLen (identityNetwork m) 0
        (Sum.inl i) (Sum.inr j) = 0
      simp [CylindricalNetwork.walkWeightSumOfLen]
    have h1 : CylindricalNetwork.walkWeightSumOfLen (identityNetwork m) 1 (srcs i) (snks j) =
        if i = j then 1 else 0 := by
      change (∑ e ∈ Finset.univ.filter fun e : Fin m ↦ Sum.inl e = (Sum.inl i : Fin m ⊕ Fin m),
        (1 : ℝ) * (if (Sum.inr e : Fin m ⊕ Fin m) = Sum.inr j then 1 else 0)) =
        if i = j then 1 else 0
      simp only [Finset.sum_filter, Sum.inl.injEq, Sum.inr.injEq, mul_ite, mul_one, mul_zero]
      by_cases hij : i = j
      · subst hij
        simp [eq_comm]
      · simp [hij]
    have hge2 : ∀ k : ℕ,
        CylindricalNetwork.walkWeightSumOfLen (identityNetwork m) (k + 2) (srcs i) (snks j) =
          0 := by
      intro k
      change (∑ e ∈ Finset.univ.filter fun e : Fin m ↦ Sum.inl e = (Sum.inl i : Fin m ⊕ Fin m),
        (1 : ℝ) * CylindricalNetwork.walkWeightSumOfLen (identityNetwork m) (k + 1)
          (Sum.inr e) (Sum.inr j)) = 0
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hinner : CylindricalNetwork.walkWeightSumOfLen (identityNetwork m) (k + 1)
          (Sum.inr e) (Sum.inr j) = 0 := by
        change (∑ e' ∈ Finset.univ.filter fun e' : Fin m ↦ Sum.inl e' = (Sum.inr e : Fin m ⊕ Fin m),
          (1 : ℝ) * CylindricalNetwork.walkWeightSumOfLen (identityNetwork m) k
            (Sum.inr e') (Sum.inr j)) = 0
        simp
      rw [hinner, mul_zero]
    have h2m : 2 * m = (2 * (m - 1)) + 2 := by
      have hi : i.val < m := i.isLt; omega
    rw [h2m, Finset.sum_range_succ', Finset.sum_range_succ', h0, h1]
    have hrest : ∑ x ∈ Finset.range (2 * (m - 1)),
        CylindricalNetwork.walkWeightSumOfLen (identityNetwork m) (x + 2) (srcs i) (snks j) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ hge2 x
    rw [hrest]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private noncomputable def emptyTwoVertexNetwork : CylindricalNetwork where
  V := Fin 2
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  weight := Empty.elim
  a := 0
  b := 1
  hab := zero_lt_one
  embedV :=
    ⟨fun v ↦ (1, ⟨(v.val : ℝ), Nat.cast_nonneg _, by
      have hv : v.val ≤ 1 := Nat.le_of_lt_succ v.isLt
      exact_mod_cast hv⟩),
     by
      intro u v huv
      have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
      dsimp at hz
      exact Fin.ext (Nat.cast_injective hz)⟩
  embedE := Empty.elim
  embedE_zero := fun e ↦ e.elim
  embedE_one := fun e ↦ e.elim
  embedE_interior := fun e ↦ e.elim
  embedE_disjoint := fun {e₁} ↦ e₁.elim
  embedE_strictMono := fun e ↦ e.elim
  boundary_in := fun _ _ e ↦ e.elim
  boundary_out := fun _ _ e ↦ e.elim
  interior_in := fun v hva hvb ↦ False.elim (by
    change 0 < (v.val : ℝ) at hva; change (v.val : ℝ) < 1 at hvb
    fin_cases v <;> simp at hva hvb)
  interior_out := fun v hva hvb ↦ False.elim (by
    change 0 < (v.val : ℝ) at hva; change (v.val : ℝ) < 1 at hvb
    fin_cases v <;> simp at hva hvb)
  acyclic := fun _ p ↦ match p with | .nil => rfl | .cons e _ => e.elim

private noncomputable def emptyTwoVertexSrcs : Fin 1 ↪ emptyTwoVertexNetwork.V :=
  { toFun := fun _ ↦ (0 : Fin 2), inj' := fun a b _ ↦ Subsingleton.elim a b }

private noncomputable def emptyTwoVertexSnks : Fin 1 ↪ emptyTwoVertexNetwork.V :=
  { toFun := fun _ ↦ (1 : Fin 2), inj' := fun a b _ ↦ Subsingleton.elim a b }

/-- Counterexample showing that `Lemma 2.7` requires no isolated
boundary vertices: the `1 × 1` zero matrix `[0]` is the boundary measurement matrix of a
cylindrical network with one source, one sink, and zero edges, whereas every perfect network with
one source and one sink has strictly positive `(0, 0)` boundary measurement. -/
theorem exists_nonperfect_without_perfect_lift :
    IsBoundaryMeasurementMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) ∧
    ∀ (N : CylindricalNetwork) (srcs : Fin 1 ↪ N.V) (snks : Fin 1 ↪ N.V),
      N.IsPerfect →
      (∀ i, N.IsSource (srcs i)) → (∀ j, N.IsSink (snks j)) →
      (∀ v, N.IsSource v → v ∈ Set.range srcs) →
      (∀ v, N.IsSink v → v ∈ Set.range snks) →
      (0 : Matrix (Fin 1) (Fin 1) ℝ) ≠ N.boundaryMatrix srcs snks := by
  refine ⟨⟨emptyTwoVertexNetwork, emptyTwoVertexSrcs, emptyTwoVertexSnks,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    change ((0 : Fin 2).val : ℝ) = 0; simp
  · intro j; fin_cases j
    change ((1 : Fin 2).val : ℝ) = 1; simp
  · intro v hv
    dsimp [emptyTwoVertexNetwork] at v
    change (v.val : ℝ) = 0 at hv
    fin_cases v
    · exact ⟨0, rfl⟩
    · simp at hv
  · intro v hv
    dsimp [emptyTwoVertexNetwork] at v
    change (v.val : ℝ) = 1 at hv
    fin_cases v
    · simp at hv
    · exact ⟨0, rfl⟩
  · refine ⟨0, 0, Or.inl ?_⟩
    refine ⟨fun i₁ i₂ h ↦ ?_, fun j₁ j₂ h ↦ ?_⟩ <;> omega
  · ext i j; fin_cases i; fin_cases j
    simp only [Matrix.zero_apply, CylindricalNetwork.boundaryMatrix, Matrix.of_apply,
      CylindricalNetwork.boundaryMeasurement]
    have hcard : Fintype.card emptyTwoVertexNetwork.V = 2 := rfl
    rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have h0 : ∀ x : Fin 1,
        emptyTwoVertexNetwork.walkWeightSumOfLen 0
          (emptyTwoVertexSrcs x) (emptyTwoVertexSnks x) = 0 := by
      intro x
      change (if (0 : Fin 2) = 1 then (1 : ℝ) else 0) = 0
      simp
    have h1 : ∀ x : Fin 1,
        emptyTwoVertexNetwork.walkWeightSumOfLen 1
          (emptyTwoVertexSrcs x) (emptyTwoVertexSnks x) = 0 := by
      intro x
      change (∑ e ∈ Finset.univ.filter fun e : Empty ↦ Empty.elim e = (0 : Fin 2),
        (Empty.elim e : ℝ) * (if (Empty.elim e : Fin 2) = 1 then 1 else 0)) = 0
      simp
    rw [h0, h1]
    norm_num
  · intro N srcs snks hperf hsrc hsnk hsrc_surj hsnk_surj hmat
    have hex_walk : ∀ (k : ℕ) (v : N.V),
        (v = srcs 0 ∨ N.IsInterior v) →
        (∃ (w : N.V) (p : DirectedWalk N.src N.dst v w), p.length = k) ∨
        (∃ p : DirectedWalk N.src N.dst v (snks 0), p.length ≤ k) := by
      intro k
      induction k with
      | zero => intro v _; exact Or.inl ⟨v, .nil, rfl⟩
      | succ k ih =>
          intro v hv_case
          have hout_pos : 0 < N.outDegree v := by
            rcases hv_case with rfl | hv_int
            · have hdeg := hperf.1 (srcs 0) (hsrc 0)
              have hin0 : N.inDegree (srcs 0) = 0 := by
                rw [CylindricalNetwork.inDegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro e _; exact N.boundary_in (srcs 0) (hsrc 0) e
              dsimp [CylindricalNetwork.degree] at hdeg
              omega
            · obtain ⟨e, he⟩ := N.interior_out v hv_int.1 hv_int.2
              exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩⟩
          obtain ⟨e, he_mem⟩ := Finset.card_pos.mp hout_pos
          have he_src : N.src e = v := (Finset.mem_filter.1 he_mem).2
          have hdst_not_src : ¬ N.IsSource (N.dst e) :=
            fun hs ↦ N.boundary_in (N.dst e) hs e rfl
          by_cases hdst_snk : N.IsSink (N.dst e)
          · obtain ⟨j, hj⟩ := hsnk_surj (N.dst e) hdst_snk
            fin_cases j
            have hj0 : N.dst e = snks 0 := hj.symm
            cases he_src
            let p₁ : DirectedWalk N.src N.dst (N.src e) (snks 0) :=
              Eq.ndrec (motive := fun x ↦ DirectedWalk N.src N.dst (N.src e) x)
                (.cons e .nil) hj0
            have hp₁_len : p₁.length = 1 := by
              have hlen : ∀ (x : N.V) (hx : N.dst e = x),
                  (Eq.ndrec (motive := fun y ↦ DirectedWalk N.src N.dst (N.src e) y)
                    (.cons e .nil) hx).length = 1 := by
                rintro _ rfl; rfl
              exact hlen (snks 0) hj0
            exact Or.inr ⟨p₁, by omega⟩
          · have hdst_int : N.IsInterior (N.dst e) := by
              have hb := (N.embedV (N.dst e)).2.2
              exact ⟨lt_of_le_of_ne hb.1 (Ne.symm hdst_not_src), lt_of_le_of_ne hb.2 hdst_snk⟩
            rcases ih (N.dst e) (Or.inr hdst_int) with ⟨w, p, hp⟩ | ⟨p, hp⟩
            · cases he_src
              exact Or.inl ⟨w, .cons e p, by simp [DirectedWalk.length, hp]⟩
            · cases he_src
              exact Or.inr ⟨.cons e p, by simp [DirectedWalk.length]; omega⟩
    rcases hex_walk (Fintype.card N.V) (srcs 0) (Or.inl rfl) with ⟨w, p, hp⟩ | ⟨p, _⟩
    · have hlt := p.length_lt_card N.acyclic
      omega
    · have hpos := N.boundaryMeasurement_pos_of_walk p
      have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = N.boundaryMatrix srcs snks 0 0 :=
        congrFun (congrFun hmat 0) 0
      simp only [Matrix.zero_apply, CylindricalNetwork.boundaryMatrix, Matrix.of_apply] at h0
      linarith

end ExamplesAndCuts

end Papers.arxiv_2503_19275

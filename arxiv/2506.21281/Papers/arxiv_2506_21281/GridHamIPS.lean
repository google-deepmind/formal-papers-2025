module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denise Graafsma, Bodo Manthey, Alexander
   Skopalik, "Playing Snake on a Graph", arXiv:2506.21281, https://arxiv.org/abs/2506.21281.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21281.GridHamCyclic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Stage 3 Reduction: Non-Induced Max-Degree-3 Unit-Grid to Induced Grid Hamiltonian Cycle

This module formalizes the polynomial-time reduction `UnitGridHamCycle ≤ₚ GridHamCycle`
via a 9×9 Itai–Papadimitriou–Szwarcfiter expansion replacing every vertex by a 3×3 block and
every edge by an asymmetric 14-vertex tentacle anchored to its even-parity endpoint.

## Main definitions

* `Papers.arxiv_2506_21281.ipsExpand`: polynomial-time 9×9 IPS expansion from `UnitGridGraph`
  to `GridGraphInstance`.

## Main results

* `Papers.arxiv_2506_21281.computableInPolyTime_ipsExpand`: native polynomial-time computation.
* `Papers.arxiv_2506_21281.ipsExpand_mem_GridHamCycle_iff`: exact Hamiltonian-cycle equivalence.
* `Papers.arxiv_2506_21281.polyTimeReducible_UnitGridHamCycle_GridHamCycle`:
  `UnitGridHamCycle ≤ₚ GridHamCycle`.
-/

public section

namespace Papers.arxiv_2506_21281

open SimpleGraph Cslib.Complexity Cslib.Orthogonal Turing.MultiTapeTM

/-! ### IPS 9×9 expansion geometry and polytime reduction -/

/-- The 9 offsets of the 3×3 vertex block `{-1, 0, 1}²`. -/
@[expose] def blockOffsets : List (ℤ × ℤ) :=
  [(-1, -1), (0, -1), (1, -1), (-1, 0), (0, 0), (1, 0), (-1, 1), (0, 1), (1, 1)]

/-- The 14 offsets of the asymmetric IPS tentacle from an even block toward `(1, 0)`. -/
@[expose] def tentacleBase : List (ℤ × ℤ) :=
  [(2, 0), (3, 0), (4, 0), (5, 0), (6, 0),
   (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1),
   (5, -2), (6, -2), (7, -2)]

/-- Undirected edge membership test in a `UnitGridGraph`. -/
@[expose] def UnitGridGraph.hasEdge (H : UnitGridGraph) (u v : ℤ × ℤ) : Bool :=
  H.edges.contains (u, v) || H.edges.contains (v, u)

/-- Polynomial-time well-formedness and size (`≥ 3`) check for `UnitGridGraph`. -/
@[expose] def UnitGridGraph.wfCheck (H : UnitGridGraph) : Bool :=
  decide (3 ≤ H.verts.length) &&
  (H.verts == dedupFirst H.verts) &&
  (H.edges.all fun e => H.verts.contains e.1 && H.verts.contains e.2 && isUnitStep e.1 e.2) &&
  (H.verts.all fun u =>
    decide ((H.verts.filter fun v => H.hasEdge u v).length ≤ 3))

/-- `H.wfCheck = true` iff `H.WellFormed ∧ 3 ≤ H.verts.length`. -/
theorem UnitGridGraph.wfCheck_eq_true_iff (H : UnitGridGraph) :
    H.wfCheck = true ↔ H.WellFormed ∧ 3 ≤ H.verts.length := by
  simp only [UnitGridGraph.wfCheck, UnitGridGraph.wellFormed_iff,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
    isUnitStep_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨h3, hded⟩, hedg⟩, hdeg⟩
    have hnd : H.verts.Nodup := hded ▸ nodup_dedupFirst H.verts
    refine ⟨⟨hnd, fun e he => ?_, fun u hu => ?_⟩, h3⟩
    · have h := hedg e he
      exact ⟨h.1.1, h.1.2, h.2⟩
    · have h := hdeg u hu
      convert h using 2
      apply List.filter_congr
      intro v _
      simp [UnitGridGraph.hasEdge]
  · rintro ⟨⟨hnd, hedg, hdeg⟩, h3⟩
    refine ⟨⟨⟨h3, (dedupFirst_eq_self hnd).symm⟩, fun e he => ?_⟩, fun u hu => ?_⟩
    · have h := hedg e he
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · have h := hdeg u hu
      convert h using 2
      apply List.filter_congr
      intro v _
      simp [UnitGridGraph.hasEdge]

/-- Vertices of the 3×3 block placed at `9 * u`. -/
@[expose] def ipsBlock (u : ℤ × ℤ) : List (ℤ × ℤ) :=
  blockOffsets.map fun δ => (9 * u.1 + δ.1, 9 * u.2 + δ.2)

/-- Vertices of the rotated 14-vertex tentacle anchored at even vertex `b` in direction `k`. -/
@[expose] def ipsTentacle (b : ℤ × ℤ) (k : Fin 4) : List (ℤ × ℤ) :=
  tentacleBase.map fun δ =>
    let r := rot90 k δ
    (9 * b.1 + r.1, 9 * b.2 + r.2)

/-- The 9×9 IPS expansion reducing `UnitGridHamCycle` to `GridHamCycle`. Non-well-formed inputs
are mapped to the trivial 1-vertex non-Hamiltonian grid graph `[(0, 0)]`. -/
@[expose] def ipsExpand (H : UnitGridGraph) : GridGraphInstance :=
  if H.wfCheck then
    H.verts.flatMap ipsBlock ++
      (H.verts.filter isEvenPt).flatMap fun b =>
        ([0, 1, 2, 3] : List (Fin 4)).flatMap fun k =>
          if H.hasEdge b (ptAdd b (dirVec k)) then ipsTentacle b k else []
  else
    [(0, 0)]

/-! ### Polynomial-time computability of `ipsExpand` -/

/-- `ipsExpand` is computable in native polynomial time. -/
theorem computableInPolyTime_ipsExpand :
    ComputableInPolyTime ipsExpand encUnitGridGraph encGridGraphInstance := by
  rw [encGridGraphInstance_eq_encRoute]; unfold encRoute
  have hv : ComputableInPolyTime UnitGridGraph.verts encUnitGridGraph (encList encPoint) :=
    computableInPolyTime_unitGrid_verts
  have he : ComputableInPolyTime UnitGridGraph.edges encUnitGridGraph
      (encList (encPair encPoint encPoint)) := computableInPolyTime_unitGrid_edges
  have hhasEdge : ComputableInPolyTime
      (fun x : UnitGridGraph × ((ℤ × ℤ) × (ℤ × ℤ)) => x.1.hasEdge x.2.1 x.2.2)
      (encPair encUnitGridGraph (encPair encPoint encPoint)) encBool := by
    have hf1 : ComputableInPolyTime
        (fun x : UnitGridGraph × ((ℤ × ℤ) × (ℤ × ℤ)) => x.1.edges)
        (encPair encUnitGridGraph (encPair encPoint encPoint))
        (encList (encPair encPoint encPoint)) := he.comp (ComputableInPolyTime.fst _ _)
    have hf2 : ComputableInPolyTime
        (fun x : UnitGridGraph × ((ℤ × ℤ) × (ℤ × ℤ)) => (x.2.1, x.2.2))
        (encPair encUnitGridGraph (encPair encPoint encPoint))
        (encPair encPoint encPoint) := ComputableInPolyTime.snd _ _
    have hf3 : ComputableInPolyTime
        (fun x : UnitGridGraph × ((ℤ × ℤ) × (ℤ × ℤ)) => (x.2.2, x.2.1))
        (encPair encUnitGridGraph (encPair encPoint encPoint))
        (encPair encPoint encPoint) :=
      ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.bool_or.comp
      ((ComputableInPolyTime.contains hf1 hf2).prod (ComputableInPolyTime.contains hf1 hf3))
  have hwf : ComputableInPolyTime UnitGridGraph.wfCheck encUnitGridGraph encBool := by
    have h3 : ComputableInPolyTime (fun H : UnitGridGraph => decide (3 ≤ H.verts.length))
        encUnitGridGraph encBool :=
      (by fun_prop : ComputableInPolyTime (fun n : ℕ => decide (3 ≤ n)) encUnary encBool).comp
        ((ComputableInPolyTime.length encPoint).comp hv)
    have hded : ComputableInPolyTime (fun H : UnitGridGraph => dedupFirst H.verts)
        encUnitGridGraph (encList encPoint) := (computableInPolyTime_dedupFirst encPoint).comp hv
    have hnd : ComputableInPolyTime (fun H : UnitGridGraph => H.verts == dedupFirst H.verts)
        encUnitGridGraph encBool := by
      have heq : (fun H : UnitGridGraph => H.verts == dedupFirst H.verts) =
          fun H => decide (H.verts = dedupFirst H.verts) := by
        funext H; exact Bool.eq_iff_iff.mpr (by simp)
      rw [heq]; fun_prop
    have hedge_all : ComputableInPolyTime
        (fun H : UnitGridGraph =>
          H.edges.all fun e => H.verts.contains e.1 && H.verts.contains e.2 && isUnitStep e.1 e.2)
        encUnitGridGraph encBool := by
      have hp : ComputableInPolyTime
          (fun x : UnitGridGraph × ((ℤ × ℤ) × (ℤ × ℤ)) =>
            x.1.verts.contains x.2.1 && x.1.verts.contains x.2.2 && isUnitStep x.2.1 x.2.2)
          (encPair encUnitGridGraph (encPair encPoint encPoint)) encBool := by
        have hV := hv.comp (ComputableInPolyTime.fst encUnitGridGraph (encPair encPoint encPoint))
        have hp1 := (ComputableInPolyTime.fst encPoint encPoint).comp
          (ComputableInPolyTime.snd encUnitGridGraph (encPair encPoint encPoint))
        have hp2 := (ComputableInPolyTime.snd encPoint encPoint).comp
          (ComputableInPolyTime.snd encUnitGridGraph (encPair encPoint encPoint))
        have hus := computableInPolyTime_isUnitStep.comp
          (ComputableInPolyTime.snd encUnitGridGraph (encPair encPoint encPoint))
        exact ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp
            ((ComputableInPolyTime.contains hV hp1).prod
              (ComputableInPolyTime.contains hV hp2))).prod hus)
      exact ComputableInPolyTime.allWithInput he hp
    have hdeg_all : ComputableInPolyTime
        (fun H : UnitGridGraph =>
          H.verts.all fun u => decide ((H.verts.filter fun v => H.hasEdge u v).length ≤ 3))
        encUnitGridGraph encBool := by
      let pred : (UnitGridGraph × (ℤ × ℤ)) → (ℤ × ℤ) → Bool := fun x v => x.1.hasEdge x.2 v
      have hp_inner : ComputableInPolyTime (fun p : (UnitGridGraph × (ℤ × ℤ)) × (ℤ × ℤ) =>
          pred p.1 p.2) (encPair (encPair encUnitGridGraph encPoint) encPoint) encBool :=
        hhasEdge.comp
          (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
            (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
              (ComputableInPolyTime.snd _ _)))
      have hflt : ComputableInPolyTime
          (fun x : UnitGridGraph × (ℤ × ℤ) => x.1.verts.filter (pred x))
          (encPair encUnitGridGraph encPoint) (encList encPoint) :=
        ComputableInPolyTime.filterWithInput
          (hv.comp (ComputableInPolyTime.fst encUnitGridGraph encPoint)) hp_inner
      have hpred : ComputableInPolyTime
          (fun x : UnitGridGraph × (ℤ × ℤ) =>
            decide ((x.1.verts.filter fun v => x.1.hasEdge x.2 v).length ≤ 3))
          (encPair encUnitGridGraph encPoint) encBool :=
        (by fun_prop : ComputableInPolyTime (fun n : ℕ => decide (n ≤ 3)) encUnary encBool).comp
          ((ComputableInPolyTime.length encPoint).comp hflt)
      exact ComputableInPolyTime.allWithInput hv hpred
    unfold UnitGridGraph.wfCheck
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (h3.prod hnd)).prod hedge_all)).prod hdeg_all)
  have hblocks : ComputableInPolyTime (fun H : UnitGridGraph => H.verts.flatMap ipsBlock)
      encUnitGridGraph (encList encPoint) := by
    have hib : ComputableInPolyTime ipsBlock encPoint (encList encPoint) := by
      unfold ipsBlock encPoint; fun_prop
    exact (ComputableInPolyTime.flatMapWithInput (list := UnitGridGraph.verts)
      (f := fun (_ : UnitGridGraph) p => ipsBlock p) hv
      (hib.comp (ComputableInPolyTime.snd encUnitGridGraph encPoint)))
  have htent_dir : ∀ k : Fin 4, ComputableInPolyTime
      (fun x : UnitGridGraph × (ℤ × ℤ) =>
        if x.1.hasEdge x.2 (ptAdd x.2 (dirVec k)) then ipsTentacle x.2 k else [])
      (encPair encUnitGridGraph encPoint) (encList encPoint) := by
    intro k
    have hstep : ComputableInPolyTime (fun p : ℤ × ℤ => ptAdd p (dirVec k)) encPoint encPoint := by
      simp only [ptAdd_eq]; unfold encPoint; fun_prop
    have hcond := hhasEdge.comp
      ((ComputableInPolyTime.fst encUnitGridGraph encPoint).prod
        ((ComputableInPolyTime.snd encUnitGridGraph encPoint).prod
          (hstep.comp (ComputableInPolyTime.snd encUnitGridGraph encPoint))))
    have htk : ComputableInPolyTime (fun x : UnitGridGraph × (ℤ × ℤ) => ipsTentacle x.2 k)
        (encPair encUnitGridGraph encPoint) (encList encPoint) :=
      (by unfold ipsTentacle encPoint; fun_prop :
        ComputableInPolyTime (fun b : ℤ × ℤ => ipsTentacle b k)
          encPoint (encList encPoint)).comp (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.ite hcond htk (ComputableInPolyTime.const [])
  have htent_b : ComputableInPolyTime
      (fun x : UnitGridGraph × (ℤ × ℤ) =>
        ([0, 1, 2, 3] : List (Fin 4)).flatMap fun k =>
          if x.1.hasEdge x.2 (ptAdd x.2 (dirVec k)) then ipsTentacle x.2 k else [])
      (encPair encUnitGridGraph encPoint) (encList encPoint) := by
    have heq : (fun x : UnitGridGraph × (ℤ × ℤ) =>
        ([0, 1, 2, 3] : List (Fin 4)).flatMap fun k =>
          if x.1.hasEdge x.2 (ptAdd x.2 (dirVec k)) then ipsTentacle x.2 k else []) =
        fun x =>
          ((if x.1.hasEdge x.2 (ptAdd x.2 (dirVec 0)) then ipsTentacle x.2 0 else []) ++
           (if x.1.hasEdge x.2 (ptAdd x.2 (dirVec 1)) then ipsTentacle x.2 1 else [])) ++
          ((if x.1.hasEdge x.2 (ptAdd x.2 (dirVec 2)) then ipsTentacle x.2 2 else []) ++
           (if x.1.hasEdge x.2 (ptAdd x.2 (dirVec 3)) then ipsTentacle x.2 3 else [])) := by
      funext x; simp [List.flatMap, List.append_assoc]
    rw [heq]
    have h0 := htent_dir 0; have h1 := htent_dir 1; have h2 := htent_dir 2; have h3 := htent_dir 3
    fun_prop
  have hevens : ComputableInPolyTime (fun H : UnitGridGraph => H.verts.filter isEvenPt)
      encUnitGridGraph (encList encPoint) :=
    (ComputableInPolyTime.filter computableInPolyTime_isEvenPt).comp hv
  have htents : ComputableInPolyTime
      (fun H : UnitGridGraph =>
        (H.verts.filter isEvenPt).flatMap fun b =>
          ([0, 1, 2, 3] : List (Fin 4)).flatMap fun k =>
            if H.hasEdge b (ptAdd b (dirVec k)) then ipsTentacle b k else [])
      encUnitGridGraph (encList encPoint) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun (H : UnitGridGraph) (b : ℤ × ℤ) =>
        ([0, 1, 2, 3] : List (Fin 4)).flatMap fun k =>
          if H.hasEdge b (ptAdd b (dirVec k)) then ipsTentacle b k else [])
      hevens htent_b
  have hbody : ComputableInPolyTime
      (fun H : UnitGridGraph =>
        H.verts.flatMap ipsBlock ++
          (H.verts.filter isEvenPt).flatMap fun b =>
            ([0, 1, 2, 3] : List (Fin 4)).flatMap fun k =>
              if H.hasEdge b (ptAdd b (dirVec k)) then ipsTentacle b k else [])
      encUnitGridGraph (encList encPoint) := by
    fun_prop
  exact ComputableInPolyTime.ite hwf hbody (ComputableInPolyTime.const [(0, 0)])

/-! ### Geometric separation and exact cut structure -/

private theorem block_block_sep {u v : ℤ × ℤ} (huv : u ≠ v)
    {p q : ℤ × ℤ} (hp : p ∈ ipsBlock u) (hq : q ∈ ipsBlock v) :
    2 ≤ (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := by
  rcases List.mem_map.mp hp with ⟨δ₁, hδ1, rfl⟩
  rcases List.mem_map.mp hq with ⟨δ₂, hδ2, rfl⟩
  have hb : ∀ δ ∈ blockOffsets, -1 ≤ δ.1 ∧ δ.1 ≤ 1 ∧ -1 ≤ δ.2 ∧ δ.2 ≤ 1 := by decide
  have h1 := hb δ₁ hδ1
  have h2 := hb δ₂ hδ2
  have hne : u.1 ≠ v.1 ∨ u.2 ≠ v.2 := by
    by_contra h; push Not at h; exact huv (Prod.ext h.1 h.2)
  omega

private theorem tentacle_sep_finite :
    ∀ (dx : Fin 5) (dy : Fin 5) (k1 k2 : Fin 4),
      let ox : ℤ := (dx.1 : ℤ) - 2
      let oy : ℤ := (dy.1 : ℤ) - 2
      ((ox + oy) % 2 = 0) →
      (ox ≠ 0 ∨ oy ≠ 0 ∨ k1 ≠ k2) →
      ∀ δ₁ ∈ tentacleBase, ∀ δ₂ ∈ tentacleBase,
        let r1 := rot90 k1 δ₁
        let r2 := rot90 k2 δ₂
        2 ≤ (r1.1 - (9 * ox + r2.1)).natAbs + (r1.2 - (9 * oy + r2.2)).natAbs := by
  decide

private theorem tentacle_tentacle_sep {b1 b2 : ℤ × ℤ} {k1 k2 : Fin 4}
    (hb1 : isEvenPt b1 = true) (hb2 : isEvenPt b2 = true) (hne : b1 ≠ b2 ∨ k1 ≠ k2)
    {p q : ℤ × ℤ} (hp : p ∈ ipsTentacle b1 k1) (hq : q ∈ ipsTentacle b2 k2) :
    2 ≤ (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := by
  rcases List.mem_map.mp hp with ⟨δ₁, hδ1, rfl⟩
  rcases List.mem_map.mp hq with ⟨δ₂, hδ2, rfl⟩
  have hbox : ∀ (k : Fin 4), ∀ δ ∈ tentacleBase,
      -7 ≤ (rot90 k δ).1 ∧ (rot90 k δ).1 ≤ 7 ∧ -7 ≤ (rot90 k δ).2 ∧ (rot90 k δ).2 ≤ 7 := by
    decide
  have hr1 := hbox k1 δ₁ hδ1
  have hr2 := hbox k2 δ₂ hδ2
  set ox : ℤ := b2.1 - b1.1
  set oy : ℤ := b2.2 - b1.2
  have hshift :
      (9 * b1.1 + (rot90 k1 δ₁).1 - (9 * b2.1 + (rot90 k2 δ₂).1)).natAbs +
      (9 * b1.2 + (rot90 k1 δ₁).2 - (9 * b2.2 + (rot90 k2 δ₂).2)).natAbs =
      ((rot90 k1 δ₁).1 - (9 * ox + (rot90 k2 δ₂).1)).natAbs +
      ((rot90 k1 δ₁).2 - (9 * oy + (rot90 k2 δ₂).2)).natAbs := by
    congr 1 <;> congr 1 <;> omega
  rw [hshift]
  by_cases hfar : ox ≤ -3 ∨ 3 ≤ ox ∨ oy ≤ -3 ∨ 3 ≤ oy
  · omega
  · have hev : (ox + oy) % 2 = 0 := by
      have h1 := (isEvenPt_eq_true_iff b1).mp hb1
      have h2 := (isEvenPt_eq_true_iff b2).mp hb2
      omega
    have hne' : ox ≠ 0 ∨ oy ≠ 0 ∨ k1 ≠ k2 := by
      rcases hne with hbne | hk
      · by_contra h; push Not at h
        exact hbne (Prod.ext (by omega) (by omega))
      · exact Or.inr (Or.inr hk)
    let dx : Fin 5 := ⟨(ox + 2).toNat, by omega⟩
    let dy : Fin 5 := ⟨(oy + 2).toNat, by omega⟩
    have hdx : (dx.1 : ℤ) - 2 = ox := by dsimp [dx]; omega
    have hdy : (dy.1 : ℤ) - 2 = oy := by dsimp [dy]; omega
    have hfin := tentacle_sep_finite dx dy k1 k2 (by rw [hdx, hdy]; exact hev)
      (by rw [hdx, hdy]; exact hne') δ₁ hδ1 δ₂ hδ2
    simpa only [hdx, hdy] using hfin

private theorem tentacle_block_sep_finite :
    ∀ (dx : Fin 3) (dy : Fin 3) (k : Fin 4),
      let ux : ℤ := (dx.1 : ℤ) - 1
      let uy : ℤ := (dy.1 : ℤ) - 1
      ((ux, uy) ≠ (0, 0) ∧ (ux, uy) ≠ dirVec k) →
      ∀ δt ∈ tentacleBase, ∀ δb ∈ blockOffsets,
        let r := rot90 k δt
        2 ≤ (r.1 - (9 * ux + δb.1)).natAbs + (r.2 - (9 * uy + δb.2)).natAbs := by
  decide

private theorem tentacle_block_sep {b u : ℤ × ℤ} {k : Fin 4}
    (hu0 : u ≠ b) (hu1 : u ≠ ptAdd b (dirVec k))
    {p q : ℤ × ℤ} (hp : p ∈ ipsTentacle b k) (hq : q ∈ ipsBlock u) :
    2 ≤ (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := by
  rcases List.mem_map.mp hp with ⟨δt, hδt, rfl⟩
  rcases List.mem_map.mp hq with ⟨δb, hδb, rfl⟩
  have hboxt : ∀ (k : Fin 4), ∀ δ ∈ tentacleBase,
      -7 ≤ (rot90 k δ).1 ∧ (rot90 k δ).1 ≤ 7 ∧ -7 ≤ (rot90 k δ).2 ∧ (rot90 k δ).2 ≤ 7 := by
    decide
  have hboxb : ∀ δ ∈ blockOffsets, -1 ≤ δ.1 ∧ δ.1 ≤ 1 ∧ -1 ≤ δ.2 ∧ δ.2 ≤ 1 := by decide
  have ht := hboxt k δt hδt
  have hb := hboxb δb hδb
  set ux : ℤ := u.1 - b.1
  set uy : ℤ := u.2 - b.2
  have hshift :
      (9 * b.1 + (rot90 k δt).1 - (9 * u.1 + δb.1)).natAbs +
      (9 * b.2 + (rot90 k δt).2 - (9 * u.2 + δb.2)).natAbs =
      ((rot90 k δt).1 - (9 * ux + δb.1)).natAbs +
      ((rot90 k δt).2 - (9 * uy + δb.2)).natAbs := by
    congr 1 <;> congr 1 <;> omega
  rw [hshift]
  by_cases hfar : ux ≤ -2 ∨ 2 ≤ ux ∨ uy ≤ -2 ∨ 2 ≤ uy
  · omega
  · let dx : Fin 3 := ⟨(ux + 1).toNat, by omega⟩
    let dy : Fin 3 := ⟨(uy + 1).toNat, by omega⟩
    have hdx : (dx.1 : ℤ) - 1 = ux := by dsimp [dx]; omega
    have hdy : (dy.1 : ℤ) - 1 = uy := by dsimp [dy]; omega
    have hne0 : (ux, uy) ≠ (0, 0) := by
      intro h; simp only [Prod.mk.injEq] at h
      exact hu0 (Prod.ext (by omega) (by omega))
    have hne1 : (ux, uy) ≠ dirVec k := by
      intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact hu1 (Prod.ext (by simp only [ptAdd_fst]; omega) (by simp only [ptAdd_snd]; omega))
    have hfin := tentacle_block_sep_finite dx dy k
      ⟨by rw [hdx, hdy]; exact hne0, by rw [hdx, hdy]; exact hne1⟩ δt hδt δb hδb
    simpa only [hdx, hdy] using hfin

private theorem tentacle_block_w_adj_unique_finite :
    ∀ (k : Fin 4), ∀ δt ∈ tentacleBase, ∀ δb ∈ blockOffsets,
      let r := rot90 k δt
      let d := dirVec k
      (r.1 - (9 * d.1 + δb.1)).natAbs + (r.2 - (9 * d.2 + δb.2)).natAbs = 1 →
      δt = (7, -1) ∧ δb = rot90 k (-1, -1) := by
  decide

private theorem tentacle_block_w_disj_finite :
    ∀ (k : Fin 4), ∀ δt ∈ tentacleBase, ∀ δb ∈ blockOffsets,
      rot90 k δt ≠ (9 * (dirVec k).1 + δb.1, 9 * (dirVec k).2 + δb.2) := by
  decide

private theorem tentacle_block_b_disj_finite :
    ∀ (k : Fin 4), ∀ δt ∈ tentacleBase, ∀ δb ∈ blockOffsets,
      rot90 k δt ≠ δb := by
  decide

private theorem tentacle_block_disj {b u : ℤ × ℤ} {k : Fin 4}
    {p : ℤ × ℤ} (hp : p ∈ ipsTentacle b k) (hq : p ∈ ipsBlock u) : False := by
  by_cases hu0 : u = b
  · subst hu0
    rcases List.mem_map.mp hp with ⟨δt, hδt, rfl⟩
    rcases List.mem_map.mp hq with ⟨δb, hδb, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    exact tentacle_block_b_disj_finite k δt hδt δb hδb (Prod.ext (by omega) (by omega))
  · by_cases hu1 : u = ptAdd b (dirVec k)
    · subst hu1
      rcases List.mem_map.mp hp with ⟨δt, hδt, rfl⟩
      rcases List.mem_map.mp hq with ⟨δb, hδb, hEq⟩
      rw [ptAdd_eq] at hEq
      simp only [Prod.mk.injEq] at hEq
      exact tentacle_block_w_disj_finite k δt hδt δb hδb (Prod.ext (by omega) (by omega))
    · have hsep := tentacle_block_sep hu0 hu1 hp hq
      omega

private theorem tentacle_block_w_adj_unique {b : ℤ × ℤ} {k : Fin 4}
    {p q : ℤ × ℤ} (hp : p ∈ ipsTentacle b k) (hq : q ∈ ipsBlock (ptAdd b (dirVec k)))
    (hadj : intGridGraph.Adj p q) :
    p = (9 * b.1 + (rot90 k (7, -1)).1, 9 * b.2 + (rot90 k (7, -1)).2) ∧
    q = (9 * (ptAdd b (dirVec k)).1 + (rot90 k (-1, -1)).1,
         9 * (ptAdd b (dirVec k)).2 + (rot90 k (-1, -1)).2) := by
  rcases List.mem_map.mp hp with ⟨δt, hδt, rfl⟩
  rcases List.mem_map.mp hq with ⟨δb, hδb, rfl⟩
  change (9 * b.1 + (rot90 k δt).1 - (9 * (b.1 + (dirVec k).1) + δb.1)).natAbs +
         (9 * b.2 + (rot90 k δt).2 - (9 * (b.2 + (dirVec k).2) + δb.2)).natAbs = 1 at hadj
  have hadj' :
      ((rot90 k δt).1 - (9 * (dirVec k).1 + δb.1)).natAbs +
      ((rot90 k δt).2 - (9 * (dirVec k).2 + δb.2)).natAbs = 1 := by
    have h1 : 9 * b.1 + (rot90 k δt).1 - (9 * (b.1 + (dirVec k).1) + δb.1) =
        (rot90 k δt).1 - (9 * (dirVec k).1 + δb.1) := by omega
    have h2 : 9 * b.2 + (rot90 k δt).2 - (9 * (b.2 + (dirVec k).2) + δb.2) =
        (rot90 k δt).2 - (9 * (dirVec k).2 + δb.2) := by omega
    rwa [h1, h2] at hadj
  rcases tentacle_block_w_adj_unique_finite k δt hδt δb hδb hadj' with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

/-! ### Forward local gadget paths (`decide`-verified) -/

private def blockPathAdj : List (ℤ × ℤ) :=
  [(1, -1), (0, -1), (-1, -1), (-1, 0), (-1, 1), (0, 1), (0, 0), (1, 0), (1, 1)]

private def blockPathOpp : List (ℤ × ℤ) :=
  [(1, -1), (0, -1), (-1, -1), (-1, 0), (0, 0), (1, 0), (1, 1), (0, 1), (-1, 1)]

private def blockPath (k1 k2 : Fin 4) : List (ℤ × ℤ) :=
  let diff := (k2.1 + 4 - k1.1) % 4
  if diff = 1 then blockPathAdj.map (rot90 k1)
  else if diff = 2 then blockPathOpp.map (rot90 k1)
  else (blockPathAdj.map (rot90 k2)).reverse

private def tentacleDetour : List (ℤ × ℤ) :=
  [(2, -1), (3, -1), (4, -1), (5, -1), (5, -2), (6, -2), (7, -2),
   (7, -1), (6, -1), (6, 0), (5, 0), (4, 0), (3, 0), (2, 0)]

private def tentacleTransit : List (ℤ × ℤ) :=
  [(2, -1), (2, 0), (3, 0), (3, -1), (4, -1), (4, 0), (5, 0),
   (6, 0), (6, -1), (5, -1), (5, -2), (6, -2), (7, -2), (7, -1)]

private def spliceDetours (k1 k2 : Fin 4) (hasE : Fin 4 → Bool) :
    List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => []
  | [a] => [a]
  | a :: b :: t =>
    let ins : List (ℤ × ℤ) :=
      (([0, 1, 2, 3] : List (Fin 4)).flatMap fun r =>
        if r != k1 && r != k2 && hasE r then
          if a == rot90 r (1, -1) && b == rot90 r (1, 0) then tentacleDetour.map (rot90 r)
          else if a == rot90 r (1, 0) && b == rot90 r (1, -1) then
            (tentacleDetour.map (rot90 r)).reverse
          else []
        else [])
    a :: ins ++ spliceDetours k1 k2 hasE (b :: t)

private def expandEvenLocal (k1 k2 : Fin 4) (hasE : Fin 4 → Bool) : List (ℤ × ℤ) :=
  spliceDetours k1 k2 hasE (blockPath k1 k2)

private def oddBlockLocal (k1 k2 : Fin 4) : List (ℤ × ℤ) :=
  blockPath ⟨(k1.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩
    ⟨(k2.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩

private def maskToFn (m : Fin 16) (r : Fin 4) : Bool := (m.1 / 2 ^ r.1) % 2 == 1

private def expandEvenLocalCheck (k1 k2 : Fin 4) (m : Fin 16) : Bool :=
  let P := expandEvenLocal k1 k2 (maskToFn m)
  decide P.Nodup &&
  isUnitChain P &&
  (P.head? == some (rot90 k1 (1, -1))) &&
  (P.getLast? == some (rot90 k2 (1, -1))) &&
  blockOffsets.all (fun δ => P.contains δ) &&
  ([0, 1, 2, 3] : List (Fin 4)).all (fun r =>
    !(r != k1 && r != k2 && maskToFn m r) ||
    tentacleBase.all (fun δ => P.contains (rot90 r δ))) &&
  P.all (fun p =>
    blockOffsets.contains p ||
    ([0, 1, 2, 3] : List (Fin 4)).any (fun r =>
      r != k1 && r != k2 && maskToFn m r && (tentacleBase.map (rot90 r)).contains p))

private theorem expandEvenLocalCheck_ok :
    ∀ (k1 k2 : Fin 4) (m : Fin 16), k1 ≠ k2 → expandEvenLocalCheck k1 k2 m = true := by
  decide

private theorem expandEvenLocal_ok (k1 k2 : Fin 4) (m : Fin 16) (hk : k1 ≠ k2) :
    let P := expandEvenLocal k1 k2 (maskToFn m)
    P.Nodup ∧
    isUnitChain P = true ∧
    P.head? = some (rot90 k1 (1, -1)) ∧
    P.getLast? = some (rot90 k2 (1, -1)) ∧
    (∀ δ ∈ blockOffsets, δ ∈ P) ∧
    (∀ r : Fin 4, r ≠ k1 → r ≠ k2 → maskToFn m r = true →
      ∀ δ ∈ tentacleBase, rot90 r δ ∈ P) ∧
    (∀ p ∈ P, p ∈ blockOffsets ∨
      (([0, 1, 2, 3] : List (Fin 4)).any fun r =>
        r != k1 && r != k2 && maskToFn m r && (tentacleBase.map (rot90 r)).contains p) = true) := by
  have h := expandEvenLocalCheck_ok k1 k2 m hk
  simp only [expandEvenLocalCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  refine ⟨h1, h2, h3, h4, h5, fun r hr1 hr2 hmr δ hδ => ?_, h7⟩
  have hr_mem : r ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases r <;> decide
  rcases h6 r hr_mem with hfalse | hgood
  · rcases hfalse with (hfalse | hfalse) | hfalse
    · exact absurd hfalse hr1
    · exact absurd hfalse hr2
    · rw [hmr] at hfalse; exact Bool.noConfusion hfalse
  · exact hgood δ hδ

private theorem flatMap_unitChain {α : Type*} (seg : α → List (ℤ × ℤ))
    (entryPt exitPt : α → ℤ × ℤ)
    (hseg : ∀ a, isUnitChain (seg a) = true ∧ (seg a).head? = some (entryPt a) ∧
      (seg a).getLast? = some (exitPt a))
    (l : List α) (hne : l ≠ [])
    (hlink : ∀ (idx : ℕ) (hi : idx + 1 < l.length),
      intGridGraph.Adj (exitPt l[idx]) (entryPt l[idx + 1])) :
    isUnitChain (l.flatMap seg) = true ∧
    (l.flatMap seg).head? = some (entryPt (l.head hne)) ∧
    (l.flatMap seg).getLast? = some (exitPt (l.getLast hne)) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.head_cons,
        List.getLast_singleton]
      exact hseg a
    | cons b t' =>
      have ht_ne : (b :: t') ≠ [] := List.cons_ne_nil _ _
      rcases ih ht_ne (fun idx hi => hlink (idx + 1) (by simpa using Nat.succ_lt_succ hi)) with
        ⟨ht_ch, ht_hd, ht_last⟩
      have ha_hd := (hseg a).2.1
      have ha_last := (hseg a).2.2
      have ha_ne : seg a ≠ [] := by intro h; rw [h] at ha_hd; simp at ha_hd
      have ht_flat_ne : (b :: t').flatMap seg ≠ [] := by intro h; rw [h] at ht_hd; simp at ht_hd
      rw [List.flatMap_cons (x := a)]
      simp only [List.head_cons, List.getLast_cons ht_ne]
      refine ⟨isUnitChain_append (hseg a).1 ht_ch ha_last ht_hd (hlink 0 (by simp)), ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil _ ha_ne]; exact ha_hd
      · rw [List.getLast?_append_of_ne_nil _ ht_flat_ne]; exact ht_last

private theorem oddBlockLocal_ok :
    ∀ (k1 k2 : Fin 4), k1 ≠ k2 →
      let P := oddBlockLocal k1 k2
      P.Nodup ∧
      isUnitChain P = true ∧
      P.head? = some (rot90 k1 (-1, -1)) ∧
      P.getLast? = some (rot90 k2 (-1, -1)) ∧
      (∀ p ∈ P, p ∈ blockOffsets) ∧
      (∀ p ∈ blockOffsets, p ∈ P) := by
  decide

private theorem tentacleTransit_ok :
    ∀ (k : Fin 4),
      let P := tentacleTransit.map (rot90 k)
      P.Nodup ∧
      isUnitChain P = true ∧
      P.head? = some (rot90 k (2, -1)) ∧
      P.getLast? = some (rot90 k (7, -1)) ∧
      (∀ p ∈ P, p ∈ tentacleBase.map (rot90 k)) ∧
      (∀ p ∈ tentacleBase.map (rot90 k), p ∈ P) := by
  decide

private theorem exists_mask (f : Fin 4 → Bool) : ∃ m : Fin 16, maskToFn m = f := by
  let v := (f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat + 8 * (f 3).toNat
  have hv : v < 16 := by
    dsimp [v]; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide
  refine ⟨⟨v, hv⟩, funext fun r => ?_⟩
  fin_cases r <;>
    (dsimp [maskToFn, v]; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> rfl)

/-! ### Correctness of `ipsExpand` -/

private theorem mem_ipsExpand_iff {H : UnitGridGraph} (hwf : H.wfCheck = true) (p : ℤ × ℤ) :
    p ∈ ipsExpand H ↔
      (∃ u ∈ H.verts, p ∈ ipsBlock u) ∨
      (∃ b ∈ H.verts, isEvenPt b = true ∧ ∃ k : Fin 4,
        H.hasEdge b (ptAdd b (dirVec k)) = true ∧ p ∈ ipsTentacle b k) := by
  simp only [ipsExpand, hwf, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro (⟨u, hu, hp⟩ | ⟨b, ⟨hb, hbe⟩, k, _, hp⟩)
    · exact Or.inl ⟨u, hu, hp⟩
    · split_ifs at hp with hE
      · exact Or.inr ⟨b, hb, hbe, k, hE, hp⟩
      · simp at hp
  · rintro (⟨u, hu, hp⟩ | ⟨b, hb, hbe, k, hE, hp⟩)
    · exact Or.inl ⟨u, hu, hp⟩
    · right
      refine ⟨b, ⟨hb, hbe⟩, k, ?_, ?_⟩
      · fin_cases k <;> decide
      · simp [hE, hp]

private theorem mod_pred_succ_eq {n i : ℕ} (hi : i < n) : ((i + n - 1) % n + 1) % n = i := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega),
    Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem mod_succ_pred_eq {n i : ℕ} (hi : i < n) : ((i + 1) % n + n - 1) % n = i := by
  by_cases h : i + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have : i + 1 + n - 1 = i + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hi1 : i + 1 = n := by omega
    rw [hi1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private noncomputable def dirOfAdj (u v : ℤ × ℤ) (h : intGridGraph.Adj u v) : Fin 4 :=
  Classical.choose (dirVec_of_adj h)

private theorem ptAdd_dirOfAdj {u v : ℤ × ℤ} (h : intGridGraph.Adj u v) :
    v = ptAdd u (dirVec (dirOfAdj u v h)) :=
  Classical.choose_spec (dirVec_of_adj h)

private noncomputable def ipsSegAux (H : UnitGridGraph) (u pr nx : ℤ × ℤ)
    (hpr : intGridGraph.Adj pr u) (hnx : intGridGraph.Adj u nx) : List (ℤ × ℤ) :=
  if isEvenPt u then
    let k1 := dirOfAdj u pr (intGridGraph.symm.symm _ _ hpr)
    let k2 := dirOfAdj u nx hnx
    let blk := (expandEvenLocal k1 k2 (fun r => H.hasEdge u (ptAdd u (dirVec r)))).map
      fun δ => (9 * u.1 + δ.1, 9 * u.2 + δ.2)
    let tr := (tentacleTransit.map (rot90 k2)).map fun δ => (9 * u.1 + δ.1, 9 * u.2 + δ.2)
    blk ++ tr
  else
    let k1 := dirOfAdj pr u hpr
    let k2 := dirOfAdj nx u (intGridGraph.symm.symm _ _ hnx)
    let blk := (oddBlockLocal k1 k2).map fun δ => (9 * u.1 + δ.1, 9 * u.2 + δ.2)
    let tr := (tentacleTransit.map (rot90 k2)).reverse.map
      fun δ => (9 * nx.1 + δ.1, 9 * nx.2 + δ.2)
    blk ++ tr

private noncomputable def ipsEntryAux (u pr : ℤ × ℤ) (hpr : intGridGraph.Adj pr u) : ℤ × ℤ :=
  if isEvenPt u then
    let k1 := dirOfAdj u pr (intGridGraph.symm.symm _ _ hpr)
    (9 * u.1 + (rot90 k1 (1, -1)).1, 9 * u.2 + (rot90 k1 (1, -1)).2)
  else
    let k1 := dirOfAdj pr u hpr
    (9 * u.1 + (rot90 k1 (-1, -1)).1, 9 * u.2 + (rot90 k1 (-1, -1)).2)

private noncomputable def ipsExitAux (u nx : ℤ × ℤ) (hnx : intGridGraph.Adj u nx) : ℤ × ℤ :=
  if isEvenPt u then
    let k2 := dirOfAdj u nx hnx
    (9 * u.1 + (rot90 k2 (7, -1)).1, 9 * u.2 + (rot90 k2 (7, -1)).2)
  else
    let k2 := dirOfAdj nx u (intGridGraph.symm.symm _ _ hnx)
    (9 * nx.1 + (rot90 k2 (2, -1)).1, 9 * nx.2 + (rot90 k2 (2, -1)).2)

private theorem ipsSegAux_props (H : UnitGridGraph) {u pr nx : ℤ × ℤ}
    (hpr : intGridGraph.Adj pr u) (hnx : intGridGraph.Adj u nx) (hne : pr ≠ nx) :
    let S := ipsSegAux H u pr nx hpr hnx
    S.Nodup ∧
    isUnitChain S = true ∧
    S.head? = some (ipsEntryAux u pr hpr) ∧
    S.getLast? = some (ipsExitAux u nx hnx) ∧
    (∀ p, p ∈ S ↔
      p ∈ ipsBlock u ∨
      (if isEvenPt u then
        let k1 := dirOfAdj u pr (intGridGraph.symm.symm _ _ hpr)
        let k2 := dirOfAdj u nx hnx
        p ∈ ipsTentacle u k2 ∨
        ∃ r : Fin 4, r ≠ k1 ∧ r ≠ k2 ∧ H.hasEdge u (ptAdd u (dirVec r)) = true ∧
          p ∈ ipsTentacle u r
      else
        let k2 := dirOfAdj nx u (intGridGraph.symm.symm _ _ hnx)
        p ∈ ipsTentacle nx k2)) := by
  dsimp only
  by_cases hev : isEvenPt u = true
  · set k1 := dirOfAdj u pr (intGridGraph.symm.symm _ _ hpr)
    set k2 := dirOfAdj u nx hnx
    have hk12 : k1 ≠ k2 := by
      intro hEq
      have h1 : pr = ptAdd u (dirVec k1) := ptAdd_dirOfAdj (intGridGraph.symm.symm _ _ hpr)
      have h2 : nx = ptAdd u (dirVec k2) := ptAdd_dirOfAdj hnx
      exact hne (h1.trans (by rw [hEq]; exact h2.symm))
    obtain ⟨m, hm⟩ := exists_mask (fun r => H.hasEdge u (ptAdd u (dirVec r)))
    have hloc := expandEvenLocal_ok k1 k2 m hk12
    rw [hm] at hloc
    rcases hloc with ⟨hbl_nd, hbl_ch, hbl_hd, hbl_last, hbl_B, hbl_T, hbl_sub⟩
    rcases tentacleTransit_ok k2 with ⟨htr_nd, htr_ch, htr_hd, htr_last, htr_sub, htr_sup⟩
    set blk := (expandEvenLocal k1 k2 (fun r => H.hasEdge u (ptAdd u (dirVec r)))).map
      fun δ => (9 * u.1 + δ.1, 9 * u.2 + δ.2)
    set tr := (tentacleTransit.map (rot90 k2)).map fun δ => (9 * u.1 + δ.1, 9 * u.2 + δ.2)
    have hseg_eq : ipsSegAux H u pr nx hpr hnx = blk ++ tr := by
      simp [ipsSegAux, hev, k1, k2, blk, tr]
    have hblk_mem : ∀ p, p ∈ blk ↔
        p ∈ ipsBlock u ∨ ∃ r : Fin 4, r ≠ k1 ∧ r ≠ k2 ∧
          H.hasEdge u (ptAdd u (dirVec r)) = true ∧ p ∈ ipsTentacle u r := by
      intro p; constructor
      · intro hp
        rcases List.mem_map.mp hp with ⟨δ, hδ, rfl⟩
        rcases hbl_sub δ hδ with hB | hany
        · exact Or.inl (List.mem_map.mpr ⟨δ, hB, rfl⟩)
        · rw [List.any_eq_true] at hany
          rcases hany with ⟨r, _, hcond⟩
          simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at hcond
          rcases List.mem_map.mp hcond.2 with ⟨δ₀, hδ0, rfl⟩
          exact Or.inr ⟨r, hcond.1.1.1, hcond.1.1.2, hcond.1.2, List.mem_map.mpr ⟨δ₀, hδ0, rfl⟩⟩
      · rintro (hB | ⟨r, hr1, hr2, hrE, hrT⟩)
        · rcases List.mem_map.mp hB with ⟨δ, hδ, rfl⟩
          exact List.mem_map.mpr ⟨δ, hbl_B δ hδ, rfl⟩
        · rcases List.mem_map.mp hrT with ⟨δ, hδ, rfl⟩
          exact List.mem_map.mpr ⟨rot90 r δ, hbl_T r hr1 hr2 hrE δ hδ, rfl⟩
    have htr_mem' : ∀ p, p ∈ tr ↔ p ∈ ipsTentacle u k2 := by
      intro p
      constructor
      · intro hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp (htr_sub q hq)
        exact List.mem_map.mpr ⟨δ, hδ, rfl⟩
      · intro hp
        rcases List.mem_map.mp hp with ⟨δ, hδ, rfl⟩
        exact List.mem_map.mpr ⟨rot90 k2 δ, htr_sup _ (List.mem_map.mpr ⟨δ, hδ, rfl⟩), rfl⟩
    have hnd_seg : (blk ++ tr).Nodup := by
      refine List.nodup_append.mpr
        ⟨shift_nodup (9 * u.1, 9 * u.2) hbl_nd, shift_nodup (9 * u.1, 9 * u.2) htr_nd, ?_⟩
      intro p hp q hq hEq; subst hEq
      have hpt := (htr_mem' p).mp hq
      rcases (hblk_mem p).mp hp with hB | ⟨r, _, hr2, _, hpr⟩
      · exact tentacle_block_disj hpt hB
      · have hsep := tentacle_tentacle_sep hev hev (Or.inr hr2) hpr hpt; omega
    have hblk_ne : blk ≠ [] := by
      intro h; simp only [blk, List.map_eq_nil_iff] at h; rw [h] at hbl_hd; simp at hbl_hd
    have htr_ne : tr ≠ [] := by
      intro h; simp only [tr, List.map_eq_nil_iff] at h; rw [h] at htr_hd; simp at htr_hd
    have hseam_mid : intGridGraph.Adj
        (9 * u.1 + (rot90 k2 (1, -1)).1, 9 * u.2 + (rot90 k2 (1, -1)).2)
        (9 * u.1 + (rot90 k2 (2, -1)).1, 9 * u.2 + (rot90 k2 (2, -1)).2) := by
      have hrot : ∀ k : Fin 4,
          ((rot90 k (1, -1)).1 - (rot90 k (2, -1)).1).natAbs +
          ((rot90 k (1, -1)).2 - (rot90 k (2, -1)).2).natAbs = 1 := by decide
      have := hrot k2
      change ((9 * u.1 + (rot90 k2 (1, -1)).1) - (9 * u.1 + (rot90 k2 (2, -1)).1)).natAbs +
             ((9 * u.2 + (rot90 k2 (1, -1)).2) - (9 * u.2 + (rot90 k2 (2, -1)).2)).natAbs = 1
      omega
    have hchain_seg : isUnitChain (blk ++ tr) = true :=
      isUnitChain_append (shift_unitChain (9 * u.1, 9 * u.2) hbl_ch)
        (shift_unitChain (9 * u.1, 9 * u.2) htr_ch)
        (by simp only [blk, List.getLast?_map, hbl_last, Option.map_some])
        (by simp only [tr, List.head?_map, htr_hd, Option.map_some])
        hseam_mid
    rw [hseg_eq]
    refine ⟨hnd_seg, hchain_seg, ?_, ?_, fun p => ?_⟩
    · rw [List.head?_append_of_ne_nil _ hblk_ne]
      simp only [blk, ipsEntryAux, hev, ↓reduceIte, k1, List.head?_map, hbl_hd, Option.map_some]
    · rw [List.getLast?_append_of_ne_nil _ htr_ne]
      simp only [tr, ipsExitAux, hev, ↓reduceIte, k2, List.getLast?_map, htr_last, Option.map_some]
    · simp only [hev, ↓reduceIte, List.mem_append, hblk_mem, htr_mem']
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
  · have hev_f : isEvenPt u = false := Bool.eq_false_iff.mpr hev
    set k1 := dirOfAdj pr u hpr
    set k2 := dirOfAdj nx u (intGridGraph.symm.symm _ _ hnx)
    have hk12 : k1 ≠ k2 := by
      intro hEq
      have h12 : ptAdd pr (dirVec k1) = ptAdd nx (dirVec k2) :=
        (ptAdd_dirOfAdj hpr).symm.trans (ptAdd_dirOfAdj (intGridGraph.symm.symm _ _ hnx))
      rw [hEq] at h12
      simp only [ptAdd_eq, Prod.mk.injEq] at h12
      exact hne (Prod.ext (by omega) (by omega))
    rcases oddBlockLocal_ok k1 k2 hk12 with ⟨hbl_nd, hbl_ch, hbl_hd, hbl_last, hbl_sub, hbl_sup⟩
    rcases tentacleTransit_ok k2 with ⟨htr_nd, htr_ch, htr_hd, htr_last, htr_sub, htr_sup⟩
    set blk := (oddBlockLocal k1 k2).map fun δ => (9 * u.1 + δ.1, 9 * u.2 + δ.2)
    set tr := (tentacleTransit.map (rot90 k2)).reverse.map
      fun δ => (9 * nx.1 + δ.1, 9 * nx.2 + δ.2)
    have hseg_eq : ipsSegAux H u pr nx hpr hnx = blk ++ tr := by
      simp [ipsSegAux, hev_f, k1, k2, blk, tr]
    have hblk_mem : ∀ p, p ∈ blk ↔ p ∈ ipsBlock u := by
      intro p
      simp only [blk, ipsBlock, List.mem_map]
      constructor
      · rintro ⟨δ, hδ, rfl⟩; exact ⟨δ, hbl_sub δ hδ, rfl⟩
      · rintro ⟨δ, hδ, rfl⟩; exact ⟨δ, hbl_sup δ hδ, rfl⟩
    have htr_mem' : ∀ p, p ∈ tr ↔ p ∈ ipsTentacle nx k2 := by
      intro p
      constructor
      · intro hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        rw [List.mem_reverse] at hq
        obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp (htr_sub q hq)
        exact List.mem_map.mpr ⟨δ, hδ, rfl⟩
      · intro hp
        rcases List.mem_map.mp hp with ⟨δ, hδ, rfl⟩
        exact List.mem_map.mpr
          ⟨rot90 k2 δ, List.mem_reverse.mpr (htr_sup _ (List.mem_map.mpr ⟨δ, hδ, rfl⟩)), rfl⟩
    have hnd_seg : (blk ++ tr).Nodup := by
      refine List.nodup_append.mpr
        ⟨shift_nodup (9 * u.1, 9 * u.2) hbl_nd,
          shift_nodup (9 * nx.1, 9 * nx.2) (List.nodup_reverse.mpr htr_nd), ?_⟩
      intro p hp q hq hEq; subst hEq
      exact tentacle_block_disj ((htr_mem' p).mp hq) ((hblk_mem p).mp hp)
    have hblk_ne : blk ≠ [] := by
      intro h; simp only [blk, List.map_eq_nil_iff] at h; rw [h] at hbl_hd; simp at hbl_hd
    have htr_ne : tr ≠ [] := by
      intro h
      simp only [tr, List.map_eq_nil_iff, List.reverse_eq_nil_iff] at h
      rw [h] at htr_hd; simp at htr_hd
    have hu_eq : u = ptAdd nx (dirVec k2) := ptAdd_dirOfAdj (intGridGraph.symm.symm _ _ hnx)
    have hseam_mid : intGridGraph.Adj
        (9 * u.1 + (rot90 k2 (-1, -1)).1, 9 * u.2 + (rot90 k2 (-1, -1)).2)
        (9 * nx.1 + (rot90 k2 (7, -1)).1, 9 * nx.2 + (rot90 k2 (7, -1)).2) := by
      have hrot : ∀ k : Fin 4,
          ((9 * (dirVec k).1 + (rot90 k (-1, -1)).1) - (rot90 k (7, -1)).1).natAbs +
          ((9 * (dirVec k).2 + (rot90 k (-1, -1)).2) - (rot90 k (7, -1)).2).natAbs = 1 := by
        decide
      have := hrot k2
      rw [hu_eq]
      change ((9 * (nx.1 + (dirVec k2).1) + (rot90 k2 (-1, -1)).1) -
              (9 * nx.1 + (rot90 k2 (7, -1)).1)).natAbs +
             ((9 * (nx.2 + (dirVec k2).2) + (rot90 k2 (-1, -1)).2) -
              (9 * nx.2 + (rot90 k2 (7, -1)).2)).natAbs = 1
      omega
    have hchain_seg : isUnitChain (blk ++ tr) = true :=
      isUnitChain_append (shift_unitChain (9 * u.1, 9 * u.2) hbl_ch)
        (shift_unitChain (9 * nx.1, 9 * nx.2) (isUnitChain_reverse htr_ch))
        (by simp only [blk, List.getLast?_map, hbl_last, Option.map_some])
        (by simp only [tr, List.head?_map, List.head?_reverse, htr_last, Option.map_some])
        hseam_mid
    rw [hseg_eq]
    refine ⟨hnd_seg, hchain_seg, ?_, ?_, fun p => ?_⟩
    · rw [List.head?_append_of_ne_nil _ hblk_ne]
      simp only [blk, ipsEntryAux, hev_f, Bool.false_eq_true, ↓reduceIte, k1, List.head?_map,
        hbl_hd, Option.map_some]
    · rw [List.getLast?_append_of_ne_nil _ htr_ne]
      simp only [tr, ipsExitAux, hev_f, Bool.false_eq_true, ↓reduceIte, k2, List.getLast?_map,
        List.getLast?_reverse, htr_hd, Option.map_some]
    · simp only [hev_f, Bool.false_eq_true, ↓reduceIte, List.mem_append, hblk_mem, htr_mem']

private theorem ipsSeam_adj {u v : ℤ × ℤ} (huv : intGridGraph.Adj u v) :
    intGridGraph.Adj (ipsExitAux u v huv) (ipsEntryAux v u huv) := by
  by_cases hev : isEvenPt u = true
  · have hvev : isEvenPt v = false := by
      have hne := isEvenPt_ne_of_adj huv
      rw [hev] at hne
      exact Bool.eq_false_iff.mpr fun ht => hne ht.symm
    set k2 := dirOfAdj u v huv
    have hv : v = ptAdd u (dirVec k2) := ptAdd_dirOfAdj huv
    have hrot : ∀ k : Fin 4,
        ((rot90 k (7, -1)).1 - (9 * (dirVec k).1 + (rot90 k (-1, -1)).1)).natAbs +
        ((rot90 k (7, -1)).2 - (9 * (dirVec k).2 + (rot90 k (-1, -1)).2)).natAbs = 1 := by
      decide
    have := hrot k2
    dsimp only [ipsExitAux, ipsEntryAux]
    simp only [hev, hvev, ↓reduceIte, Bool.false_eq_true]
    change ((9 * u.1 + (rot90 k2 (7, -1)).1) -
            (9 * v.1 + (rot90 k2 (-1, -1)).1)).natAbs +
           ((9 * u.2 + (rot90 k2 (7, -1)).2) -
            (9 * v.2 + (rot90 k2 (-1, -1)).2)).natAbs = 1
    rw [hv]; simp only [ptAdd_fst, ptAdd_snd]; omega
  · have hevf : isEvenPt u = false := Bool.eq_false_iff.mpr hev
    have hvev : isEvenPt v = true := by
      have hne := isEvenPt_ne_of_adj huv
      rw [hevf] at hne
      exact Bool.eq_true_of_not_eq_false (Ne.symm hne)
    set k2 := dirOfAdj v u (intGridGraph.symm.symm _ _ huv)
    have hrot : ∀ k : Fin 4,
        ((rot90 k (2, -1)).1 - (rot90 k (1, -1)).1).natAbs +
        ((rot90 k (2, -1)).2 - (rot90 k (1, -1)).2).natAbs = 1 := by decide
    have := hrot k2
    dsimp only [ipsExitAux, ipsEntryAux]
    simp only [hevf, hvev, ↓reduceIte, Bool.false_eq_true]
    change ((9 * v.1 + (rot90 k2 (2, -1)).1) -
            (9 * v.1 + (rot90 k2 (1, -1)).1)).natAbs +
           ((9 * v.2 + (rot90 k2 (2, -1)).2) -
            (9 * v.2 + (rot90 k2 (1, -1)).2)).natAbs = 1
    omega

/-- Forward direction: a Hamiltonian cycle of `H` lifts to a Hamiltonian cycle of `ipsExpand H`. -/
private theorem ipsExpand_mem_of_mem {H : UnitGridGraph} (hH : H ∈ UnitGridHamCycle) :
    ipsExpand H ∈ GridHamCycle := by
  rw [mem_UnitGridHamCycle_iff_cyclic] at hH
  rcases hH with ⟨hwf, h3, L, hL_nd, hL3, hL_mem, hL_step⟩
  have hwf_b : H.wfCheck = true := (UnitGridGraph.wfCheck_eq_true_iff H).mpr ⟨hwf, h3⟩
  rw [mem_GridHamCycle_iff_cyclic]
  let n := L.length
  have hn3 : 3 ≤ n := hL3
  have hprev_adj : ∀ i : Fin n,
      intGridGraph.Adj (L[(i.1 + n - 1) % n]'(Nat.mod_lt _ (by omega))) L[i.1] := fun i => by
    have hst := hL_step ((i.1 + n - 1) % n) (Nat.mod_lt _ (by omega))
    have hmod : ((i.1 + n - 1) % n + 1) % L.length = i.1 := mod_pred_succ_eq i.2
    simpa only [hmod] using hst.1
  have hnext_adj : ∀ i : Fin n,
      intGridGraph.Adj L[i.1] (L[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega))) := fun i =>
    (hL_step i.1 i.2).1
  have hprev_ne_next : ∀ i : Fin n,
      L[(i.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)) ≠
      L[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega)) := fun i hEq => by
    have hidx : (i.1 + n - 1) % n = (i.1 + 1) % n :=
      congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nd
        (a₁ := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩)
        (a₂ := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) hEq)
    by_cases h0 : i.1 = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)] at hidx
      omega
    · have h1 : (i.1 + n - 1) % n = i.1 - 1 := by
        have : i.1 + n - 1 = (i.1 - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hidx
      by_cases hlast : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at hidx; omega
      · have : i.1 + 1 = n := by omega
        rw [this, Nat.mod_self] at hidx; omega
  let seg (i : Fin n) : List (ℤ × ℤ) :=
    ipsSegAux H L[i.1] (L[(i.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)))
      (L[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega))) (hprev_adj i) (hnext_adj i)
  let entryPt (i : Fin n) : ℤ × ℤ :=
    ipsEntryAux L[i.1] (L[(i.1 + n - 1) % n]'(Nat.mod_lt _ (by omega))) (hprev_adj i)
  let exitPt (i : Fin n) : ℤ × ℤ :=
    ipsExitAux L[i.1] (L[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega))) (hnext_adj i)
  have hseg_props : ∀ i : Fin n,
      (seg i).Nodup ∧
      isUnitChain (seg i) = true ∧
      (seg i).head? = some (entryPt i) ∧
      (seg i).getLast? = some (exitPt i) ∧
      (∀ p, p ∈ seg i ↔
        p ∈ ipsBlock L[i.1] ∨
        (if isEvenPt L[i.1] then
          let k1 := dirOfAdj L[i.1] (L[(i.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)))
            (intGridGraph.symm.symm _ _ (hprev_adj i))
          let k2 := dirOfAdj L[i.1] (L[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega))) (hnext_adj i)
          p ∈ ipsTentacle L[i.1] k2 ∨
          ∃ r : Fin 4, r ≠ k1 ∧ r ≠ k2 ∧ H.hasEdge L[i.1] (ptAdd L[i.1] (dirVec r)) = true ∧
            p ∈ ipsTentacle L[i.1] r
        else
          let nx := L[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega))
          let k2 := dirOfAdj nx L[i.1] (intGridGraph.symm.symm _ _ (hnext_adj i))
          p ∈ ipsTentacle nx k2)) :=
    fun i => ipsSegAux_props H (hprev_adj i) (hnext_adj i) (hprev_ne_next i)
  let C : List (ℤ × ℤ) := (List.finRange n).flatMap seg
  have hseg_disj : ∀ i j : Fin n, i ≠ j → ∀ p, p ∈ seg i → p ∉ seg j := by
    intro i j hij p hpi hpj
    have hLij : L[i.1] ≠ L[j.1] := fun h => hij (List.nodup_iff_injective_getElem.mp hL_nd h)
    have classify : ∀ (m : Fin n), p ∈ seg m →
        p ∈ ipsBlock L[m.1] ∨
        ∃ (b : ℤ × ℤ) (k : Fin 4), isEvenPt b = true ∧ p ∈ ipsTentacle b k ∧
          ((b = L[m.1] ∧ (ptAdd b (dirVec k) = L[(m.1 + 1) % n]'(Nat.mod_lt _ (by omega)) ∨
             (ptAdd b (dirVec k) ≠ L[(m.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)) ∧
              ptAdd b (dirVec k) ≠ L[(m.1 + 1) % n]'(Nat.mod_lt _ (by omega))))) ∨
           (isEvenPt L[m.1] = false ∧ b = L[(m.1 + 1) % n]'(Nat.mod_lt _ (by omega)) ∧
             ptAdd b (dirVec k) = L[m.1])) := by
      intro m hpm
      rcases ((hseg_props m).2.2.2.2 p).mp hpm with hB | hT
      · exact Or.inl hB
      · right
        by_cases hevm : isEvenPt L[m.1] = true
        · simp only [hevm, ↓reduceIte] at hT
          rcases hT with hT2 | ⟨r, hr1, hr2, _, hTr⟩
          · set k2 := dirOfAdj L[m.1] (L[(m.1 + 1) % n]'(Nat.mod_lt _ (by omega))) (hnext_adj m)
            exact ⟨L[m.1], k2, hevm, hT2, Or.inl ⟨rfl, Or.inl (ptAdd_dirOfAdj _).symm⟩⟩
          · refine ⟨L[m.1], r, hevm, hTr, Or.inl ⟨rfl, Or.inr ⟨?_, ?_⟩⟩⟩
            · intro hEq
              have h1 := ptAdd_dirOfAdj (intGridGraph.symm.symm _ _ (hprev_adj m))
              exact hr1 (ptAdd_dirVec_inj (hEq.trans h1))
            · intro hEq
              have h2 := ptAdd_dirOfAdj (hnext_adj m)
              exact hr2 (ptAdd_dirVec_inj (hEq.trans h2))
        · have hevmf : isEvenPt L[m.1] = false := Bool.eq_false_iff.mpr hevm
          simp only [hevmf, Bool.false_eq_true, ↓reduceIte] at hT
          set nxm := L[(m.1 + 1) % n]'(Nat.mod_lt _ (by omega))
          set k2 := dirOfAdj nxm L[m.1] (intGridGraph.symm.symm _ _ (hnext_adj m))
          have hnxev : isEvenPt nxm = true := by
            have := isEvenPt_ne_of_adj (hnext_adj m); rw [hevmf] at this
            exact Bool.eq_true_of_not_eq_false (Ne.symm this)
          exact ⟨nxm, k2, hnxev, hT, Or.inr ⟨hevmf, rfl, (ptAdd_dirOfAdj _).symm⟩⟩
    have hno2 : ∀ a b : Fin n, (a.1 + 1) % n = b.1 → (b.1 + 1) % n = a.1 → False := by
      intro a b hab hba
      have h2mod : (a.1 + 2) % n = a.1 := by
        have htmp : ((a.1 + 1) % n + 1) % n = (a.1 + 2) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [← htmp, hab, hba]
      by_cases ha2 : a.1 + 2 < n
      · rw [Nat.mod_eq_of_lt ha2] at h2mod; omega
      · have hsub : a.1 + 2 = (a.1 + 2 - n) + n := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2mod; omega
    have hprev_of_next : ∀ a b : Fin n, (a.1 + 1) % n = b.1 → a.1 = (b.1 + n - 1) % n :=
      fun a b hab => (hab ▸ mod_succ_pred_eq a.2).symm
    rcases classify i hpi with hBi | ⟨bi, ki, hbiev, hTi, hci⟩
    · rcases classify j hpj with hBj | ⟨_, _, _, hTj, _⟩
      · have := block_block_sep hLij hBi hBj; omega
      · exact tentacle_block_disj hTj hBi
    · rcases classify j hpj with hBj | ⟨bj, kj, hbjev, hTj, hcj⟩
      · exact tentacle_block_disj hTi hBj
      · have hbk_eq : bi = bj ∧ ki = kj := by
          by_contra hne
          have := tentacle_tentacle_sep hbiev hbjev (by tauto) hTi hTj
          omega
        rcases hbk_eq with ⟨rfl, rfl⟩
        rcases hci with ⟨rfl, h1 | ⟨hn1, _⟩⟩ | ⟨_, hbi_eq, hw_eq⟩
        · rcases hcj with ⟨hEq, _⟩ | ⟨_, hbj_eq, hwj_eq⟩
          · exact hLij hEq
          · exact hno2 j i
              (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nd
                (a₁ := ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) (a₂ := i) hbj_eq.symm))
              (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nd
                (a₁ := j) (a₂ := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)
                (hwj_eq.symm.trans h1))).symm
        · rcases hcj with ⟨hEq, _⟩ | ⟨_, hbj_eq, hwj_eq⟩
          · exact hLij hEq
          · have hji := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nd
              (a₁ := ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) (a₂ := i) hbj_eq.symm)
            exact hn1 (hwj_eq.trans (by simp [hprev_of_next j i hji]))
        · rcases hcj with ⟨hbj_eq, h1 | ⟨hn1, _⟩⟩ | ⟨_, hbj_eq, _⟩
          · have h1' := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nd
              (a₁ := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) (a₂ := j) (hbi_eq.symm.trans hbj_eq))
            have h2' := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nd
              (a₁ := i) (a₂ := ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) (hw_eq.symm.trans h1))
            exact hno2 i j h1' h2'.symm
          · have hij' := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nd
              (a₁ := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) (a₂ := j) (hbi_eq.symm.trans hbj_eq))
            exact hn1 (hw_eq.trans (by simp [hprev_of_next i j hij']))
          · have hmod : (i.1 + 1) % n = (j.1 + 1) % n := congrArg Fin.val
              (List.nodup_iff_injective_getElem.mp hL_nd
                (a₁ := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)
                (a₂ := ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) (hbi_eq.symm.trans hbj_eq))
            have : i.1 = j.1 := by
              by_cases hi1 : i.1 + 1 < n <;> by_cases hj1 : j.1 + 1 < n
              · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod; omega
              · have : j.1 + 1 = n := by omega
                rw [Nat.mod_eq_of_lt hi1, this, Nat.mod_self] at hmod; omega
              · have : i.1 + 1 = n := by omega
                rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod; omega
              · omega
            exact hij (Fin.ext this)
  have hC_nd : C.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (hseg_props i).1, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab p hpa hpb
    have hne : (List.finRange n)[a]'ha ≠ (List.finRange n)[b]'hb := by
      intro h; simp at h; omega
    exact hseg_disj _ _ hne p hpa hpb
  have hC_mem : ∀ p, p ∈ C ↔ p ∈ (ipsExpand H).verts := by
    intro p
    rw [GridGraphInstance.mem_verts_iff, mem_ipsExpand_iff hwf_b]
    simp only [C, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hpi⟩
      rcases ((hseg_props i).2.2.2.2 p).mp hpi with hB | hT
      · exact Or.inl ⟨L[i.1], (hL_mem _).mp (List.getElem_mem _), hB⟩
      · by_cases hev : isEvenPt L[i.1] = true
        · simp only [hev, ↓reduceIte] at hT
          rcases hT with hT2 | ⟨r, _, _, hrE, hTr⟩
          · set k2 := dirOfAdj L[i.1] (L[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega))) (hnext_adj i)
            have hE : H.hasEdge L[i.1] (ptAdd L[i.1] (dirVec k2)) = true := by
              rw [← ptAdd_dirOfAdj (hnext_adj i)]
              simp only [UnitGridGraph.hasEdge, Bool.or_eq_true, List.contains_iff_mem]
              exact (hL_step i.1 i.2).2
            exact Or.inr ⟨L[i.1], (hL_mem _).mp (List.getElem_mem _), hev, k2, hE, hT2⟩
          · exact Or.inr ⟨L[i.1], (hL_mem _).mp (List.getElem_mem _), hev, r, hrE, hTr⟩
        · have hevf : isEvenPt L[i.1] = false := Bool.eq_false_iff.mpr hev
          simp only [hevf, Bool.false_eq_true, ↓reduceIte] at hT
          set nx := L[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega))
          set k2 := dirOfAdj nx L[i.1] (intGridGraph.symm.symm _ _ (hnext_adj i))
          have hnxev : isEvenPt nx = true := by
            have := isEvenPt_ne_of_adj (hnext_adj i); rw [hevf] at this
            exact Bool.eq_true_of_not_eq_false (Ne.symm this)
          have hE : H.hasEdge nx (ptAdd nx (dirVec k2)) = true := by
            rw [← ptAdd_dirOfAdj (intGridGraph.symm.symm _ _ (hnext_adj i))]
            simp only [UnitGridGraph.hasEdge, Bool.or_eq_true, List.contains_iff_mem]
            exact (hL_step i.1 i.2).2.symm
          exact Or.inr ⟨nx, (hL_mem _).mp (List.getElem_mem _), hnxev, k2, hE, hT⟩
    · rintro (⟨u, huV, hB⟩ | ⟨b, hbV, hbev, k, hE, hT⟩)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hL_mem u).mpr huV)
        exact ⟨⟨i, hi⟩, ((hseg_props ⟨i, hi⟩).2.2.2.2 p).mpr (Or.inl hB)⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hL_mem b).mpr hbV)
        set k1 := dirOfAdj L[i] (L[(i + n - 1) % n]'(Nat.mod_lt _ (by omega)))
          (intGridGraph.symm.symm _ _ (hprev_adj ⟨i, hi⟩))
        set k2 := dirOfAdj L[i] (L[(i + 1) % n]'(Nat.mod_lt _ (by omega))) (hnext_adj ⟨i, hi⟩)
        by_cases hk2 : k = k2
        · subst hk2
          refine ⟨⟨i, hi⟩, ((hseg_props ⟨i, hi⟩).2.2.2.2 p).mpr (Or.inr ?_)⟩
          simp only [hbev, ↓reduceIte]; exact Or.inl hT
        · by_cases hk1 : k = k1
          · subst hk1
            let j : Fin n := ⟨(i + n - 1) % n, Nat.mod_lt _ (by omega)⟩
            have hji : (j.1 + 1) % n = i := mod_pred_succ_eq hi
            have hjev : isEvenPt L[j.1] = false := by
              have hne := isEvenPt_ne_of_adj (hprev_adj ⟨i, hi⟩)
              rw [hbev] at hne
              exact Bool.eq_false_iff.mpr fun ht => hne ht
            refine ⟨j, ((hseg_props j).2.2.2.2 p).mpr (Or.inr ?_)⟩
            simp only [hjev, Bool.false_eq_true, ↓reduceIte]
            have hLj_eq : L[(j.1 + 1) % n]'(Nat.mod_lt _ (by omega)) = L[i] := by simp [hji]
            have hkj : dirOfAdj (L[(j.1 + 1) % n]'(Nat.mod_lt _ (by omega))) L[j.1]
                (intGridGraph.symm.symm _ _ (hnext_adj j)) = k1 := by
              apply ptAdd_dirVec_inj (u := L[i])
              have h1 := ptAdd_dirOfAdj (intGridGraph.symm.symm _ _ (hnext_adj j))
              have h2 := ptAdd_dirOfAdj (intGridGraph.symm.symm _ _ (hprev_adj ⟨i, hi⟩))
              have h1' : L[j.1] = ptAdd L[i]
                  (dirVec (dirOfAdj (L[(j.1 + 1) % n]'(Nat.mod_lt _ (by omega))) L[j.1]
                    (intGridGraph.symm.symm _ _ (hnext_adj j)))) := by
                simpa only [hLj_eq] using h1
              exact h1'.symm.trans h2
            simpa only [hLj_eq, hkj] using hT
          · refine ⟨⟨i, hi⟩, ((hseg_props ⟨i, hi⟩).2.2.2.2 p).mpr (Or.inr ?_)⟩
            simp only [hbev, ↓reduceIte]
            exact Or.inr ⟨k, hk1, hk2, hE, hT⟩
  have hseam : ∀ i : Fin n,
      intGridGraph.Adj (exitPt i) (entryPt ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hj_prev : (j.1 + n - 1) % n = i.1 := mod_succ_pred_eq i.2
    have hLj_prev : L[(j.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)) = L[i.1] := by simp [hj_prev]
    have heq_ent : entryPt j = ipsEntryAux L[j.1] L[i.1] (hnext_adj i) := by
      dsimp only [entryPt]
      congr 1
    rw [heq_ent]
    exact ipsSeam_adj (hnext_adj i)
  have hfr_ne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  rcases flatMap_unitChain seg entryPt exitPt
      (fun a => ⟨(hseg_props a).2.1, (hseg_props a).2.2.1, (hseg_props a).2.2.2.1⟩)
      (List.finRange n) hfr_ne (fun idx hi => by
        simp only [List.length_finRange] at hi
        simp only [List.getElem_finRange]
        have hmod : (idx + 1) % n = idx + 1 := Nat.mod_eq_of_lt hi
        simpa [hmod] using hseam ⟨idx, by omega⟩) with ⟨hC_ch, hC_hd, hC_last⟩
  have hC_len : 3 ≤ C.length := by
    have hge1 : ∀ i : Fin n, 1 ≤ (seg i).length := fun i => by
      have hhd := (hseg_props i).2.2.1
      cases h : seg i with
      | nil => rw [h] at hhd; simp at hhd
      | cons _ _ => simp
    have hflat_le : ∀ l : List (Fin n), l.length ≤ (l.flatMap seg).length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.length_cons, List.flatMap_cons, List.length_append]
        have := hge1 a; omega
    have h1 := hflat_le (List.finRange n)
    rw [List.length_finRange] at h1
    exact le_trans hn3 h1
  refine ⟨C, hC_nd, hC_len, hC_mem, fun i hi => ?_⟩
  by_cases hlt : i + 1 < C.length
  · simpa only [Nat.mod_eq_of_lt hlt] using (isUnitChain_iff C).mp hC_ch i hlt
  · have hi_eq : i + 1 = C.length := by omega
    have hm0 : (i + 1) % C.length = 0 := by rw [hi_eq, Nat.mod_self]
    simp only [hm0]
    have hC_ne : C ≠ [] := by intro h; simp [h] at hC_len
    have hhead_fr : (List.finRange n).head hfr_ne = ⟨0, by omega⟩ := by
      rw [List.head_eq_getElem hfr_ne]; simp
    have hlast_fr : (List.finRange n).getLast hfr_ne = ⟨n - 1, by omega⟩ := by
      rw [List.getLast_eq_getElem hfr_ne]; simp
    have hCi : C[i]'hi = exitPt ⟨n - 1, by omega⟩ := by
      have h1 : C.getLast? = some (C[i]'hi) := by
        rw [List.getLast?_eq_some_getLast hC_ne, List.getLast_eq_getElem hC_ne]
        congr 1; congr 1; omega
      rw [hlast_fr] at hC_last
      exact Option.some.inj (h1.symm.trans hC_last)
    have hC0 : C[0]'(by omega) = entryPt ⟨0, by omega⟩ := by
      have h1 : C.head? = some (C[0]'(by omega)) := by
        rw [List.head?_eq_some_head hC_ne, List.head_eq_getElem hC_ne]
      rw [hhead_fr] at hC_hd
      exact Option.some.inj (h1.symm.trans hC_hd)
    rw [hCi, hC0]
    have hm : (n - 1 + 1) % n = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simpa [hm] using hseam ⟨n - 1, by omega⟩

/-- Backward direction: a Hamiltonian cycle of `ipsExpand H` contracts to a Hamiltonian cycle
of `H`. -/
private theorem mem_of_ipsExpand_mem {H : UnitGridGraph} (hG : ipsExpand H ∈ GridHamCycle) :
    H ∈ UnitGridHamCycle := by
  by_cases hwf_b : H.wfCheck = true
  · have ⟨hwf, h3⟩ := (UnitGridGraph.wfCheck_eq_true_iff H).mp hwf_b
    rw [mem_GridHamCycle_iff_cyclic] at hG
    rcases hG with ⟨C, hC_nd, hC3, hC_mem, hC_step⟩
    rw [mem_UnitGridHamCycle_iff_cyclic]
    refine ⟨hwf, h3, ?_⟩
    have hmem_C : ∀ p, p ∈ C ↔
        (∃ u ∈ H.verts, p ∈ ipsBlock u) ∨
        (∃ b ∈ H.verts, isEvenPt b = true ∧ ∃ k : Fin 4,
          H.hasEdge b (ptAdd b (dirVec k)) = true ∧ p ∈ ipsTentacle b k) := by
      intro p
      rw [hC_mem, GridGraphInstance.mem_verts_iff, mem_ipsExpand_iff hwf_b]
    let owner (p : ℤ × ℤ) : ℤ × ℤ :=
      if hB : ∃ u ∈ H.verts, p ∈ ipsBlock u then Classical.choose hB
      else if hT : ∃ b ∈ H.verts, isEvenPt b = true ∧ ∃ k : Fin 4,
          H.hasEdge b (ptAdd b (dirVec k)) = true ∧ p ∈ ipsTentacle b k then
        Classical.choose hT
      else (0, 0)
    have hown_block : ∀ {u : ℤ × ℤ}, u ∈ H.verts → ∀ {p}, p ∈ ipsBlock u → owner p = u := by
      intro u hu p hp
      have hB : ∃ v ∈ H.verts, p ∈ ipsBlock v := ⟨u, hu, hp⟩
      simp only [owner, hB, ↓reduceDIte]
      have hspec := Classical.choose_spec hB
      by_contra hne
      have := block_block_sep hne hspec.2 hp; omega
    have hown_tent : ∀ {b : ℤ × ℤ}, b ∈ H.verts → isEvenPt b = true → ∀ {k : Fin 4},
        H.hasEdge b (ptAdd b (dirVec k)) = true → ∀ {p}, p ∈ ipsTentacle b k → owner p = b := by
      intro b hb hbev k hE p hp
      have hnotB : ¬ ∃ u ∈ H.verts, p ∈ ipsBlock u := by
        rintro ⟨u, _, hpu⟩; exact tentacle_block_disj hp hpu
      have hT : ∃ b' ∈ H.verts, isEvenPt b' = true ∧ ∃ k' : Fin 4,
          H.hasEdge b' (ptAdd b' (dirVec k')) = true ∧ p ∈ ipsTentacle b' k' :=
        ⟨b, hb, hbev, k, hE, hp⟩
      simp only [owner, hnotB, hT, ↓reduceDIte]
      rcases Classical.choose_spec hT with ⟨_, hb'ev, k', _, hp'⟩
      by_contra hne
      have := tentacle_tentacle_sep hb'ev hbev (Or.inl hne) hp' hp; omega
    have hown_mem : ∀ p ∈ C, owner p ∈ H.verts := by
      intro p hp
      rcases (hmem_C p).mp hp with ⟨u, hu, hB⟩ | ⟨b, hb, hbev, k, hE, hT⟩
      · rwa [hown_block hu hB]
      · rwa [hown_tent hb hbev hE hT]
    have hsurj : ∀ u ∈ H.verts, ∃ p ∈ C, owner p = u := by
      intro u hu
      have h0 : (9 * u.1, 9 * u.2) ∈ ipsBlock u :=
        List.mem_map.mpr ⟨(0, 0), by decide, by simp⟩
      exact ⟨(9 * u.1, 9 * u.2), (hmem_C _).mpr (Or.inl ⟨u, hu, h0⟩), hown_block hu h0⟩
    have hcross : ∀ {p q : ℤ × ℤ}, p ∈ C → q ∈ C → intGridGraph.Adj p q →
        owner p ≠ owner q →
        (intGridGraph.Adj (owner p) (owner q) ∧
          ((owner p, owner q) ∈ H.edges ∨ (owner q, owner p) ∈ H.edges)) ∧
        ∃ (b w : ℤ × ℤ) (k : Fin 4),
          isEvenPt b = true ∧
          ((b = owner p ∧ w = owner q) ∨ (b = owner q ∧ w = owner p)) ∧
          w = ptAdd b (dirVec k) ∧
          s(p, q) = s((9 * b.1 + (rot90 k (7, -1)).1, 9 * b.2 + (rot90 k (7, -1)).2),
                      (9 * w.1 + (rot90 k (-1, -1)).1, 9 * w.2 + (rot90 k (-1, -1)).2)) := by
      intro p q hp hq hadj hne
      have bridge_case : ∀ {b w : ℤ × ℤ} {k : Fin 4} {x y : ℤ × ℤ},
          b ∈ H.verts → isEvenPt b = true → H.hasEdge b (ptAdd b (dirVec k)) = true →
          x ∈ ipsTentacle b k → w ∈ H.verts → y ∈ ipsBlock w →
          intGridGraph.Adj x y → b ≠ w →
          (intGridGraph.Adj b w ∧ ((b, w) ∈ H.edges ∨ (w, b) ∈ H.edges)) ∧
          w = ptAdd b (dirVec k) ∧
          x = (9 * b.1 + (rot90 k (7, -1)).1, 9 * b.2 + (rot90 k (7, -1)).2) ∧
          y = (9 * w.1 + (rot90 k (-1, -1)).1, 9 * w.2 + (rot90 k (-1, -1)).2) := by
        intro b w k x y _ _ hE hx _ hy hxy hbw
        have hw_eq : w = ptAdd b (dirVec k) := by
          by_contra hnw
          have := tentacle_block_sep hbw.symm hnw hx hy
          change (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1 at hxy
          omega
        subst hw_eq
        rcases tentacle_block_w_adj_unique hx hy hxy with ⟨rfl, rfl⟩
        have hE' : (b, ptAdd b (dirVec k)) ∈ H.edges ∨ (ptAdd b (dirVec k), b) ∈ H.edges := by
          simpa [UnitGridGraph.hasEdge, Bool.or_eq_true, List.contains_iff_mem] using hE
        have hadj_bw : intGridGraph.Adj b (ptAdd b (dirVec k)) := by
          have hd : ∀ k : Fin 4, (dirVec k).1.natAbs + (dirVec k).2.natAbs = 1 := by decide
          have := hd k
          change (b.1 - (b.1 + (dirVec k).1)).natAbs + (b.2 - (b.2 + (dirVec k).2)).natAbs = 1
          omega
        exact ⟨⟨hadj_bw, hE'⟩, rfl, rfl, rfl⟩
      rcases (hmem_C p).mp hp with ⟨u, hu, hpB⟩ | ⟨b, hb, hbev, k, hE, hpT⟩
      · rw [hown_block hu hpB] at hne ⊢
        rcases (hmem_C q).mp hq with ⟨v, hv, hqB⟩ | ⟨b, hb, hbev, k, hE, hqT⟩
        · rw [hown_block hv hqB] at hne
          have := block_block_sep hne hpB hqB
          change (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 at hadj; omega
        · rw [hown_tent hb hbev hE hqT] at hne ⊢
          rcases bridge_case hb hbev hE hqT hu hpB (intGridGraph.symm.symm _ _ hadj) hne.symm with
            ⟨⟨hbw, hEb⟩, hw, rfl, rfl⟩
          exact ⟨⟨intGridGraph.symm.symm _ _ hbw, hEb.symm⟩,
            b, u, k, hbev, Or.inr ⟨rfl, rfl⟩, hw, Sym2.eq_swap⟩
      · rw [hown_tent hb hbev hE hpT] at hne ⊢
        rcases (hmem_C q).mp hq with ⟨w, hw, hqB⟩ | ⟨b', hb', hb'ev, k', hE', hqT⟩
        · rw [hown_block hw hqB] at hne ⊢
          rcases bridge_case hb hbev hE hpT hw hqB hadj hne with
            ⟨hbw, hw_eq, rfl, rfl⟩
          exact ⟨hbw, b, w, k, hbev, Or.inl ⟨rfl, rfl⟩, hw_eq, rfl⟩
        · rw [hown_tent hb' hb'ev hE' hqT] at hne
          have := tentacle_tentacle_sep hbev hb'ev (Or.inl hne) hpT hqT
          change (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 at hadj; omega
    have hcut2 : ∀ u ∈ H.verts, cutCount C (fun p => decide (owner p = u)) = 2 := by
      intro u hu
      obtain ⟨pu, hpu, hpu_own⟩ := hsurj u hu
      have hother : ∃ v ∈ H.verts, v ≠ u := by
        by_contra hall; push Not at hall
        have hsub : H.verts.toFinset ⊆ ({u} : Finset (ℤ × ℤ)) := fun v hv =>
          Finset.mem_singleton.mpr (hall v (List.mem_toFinset.mp hv))
        have hle := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hwf.1, Finset.card_singleton] at hle; omega
      obtain ⟨v, hv, hvu⟩ := hother
      obtain ⟨pv, hpv, hpv_own⟩ := hsurj v hv
      have hparity := cutCount_eq_two_mul_exitCount (L := C)
        (P := fun p => decide (owner p = u)) ⟨pu, hpu, by simp [hpu_own]⟩
        ⟨pv, hpv, by simp [hpv_own, hvu]⟩
      let cutS := Finset.univ.filter fun i : Fin C.length =>
        decide (owner C[i.1] = u) ≠
        decide (owner (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) = u)
      let nbrS := (H.verts.filter fun w => decide ((u, w) ∈ H.edges ∨ (w, u) ∈ H.edges)).toFinset
      let other (i : Fin C.length) : ℤ × ℤ :=
        if owner C[i.1] = u then
          owner (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)))
        else owner C[i.1]
      have hmaps : ∀ i ∈ cutS, other i ∈ nbrS := by
        intro i hi
        simp only [cutS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hne : owner C[i.1] ≠ owner (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
          fun h => hi (by simp [h])
        have hcr := hcross (List.getElem_mem _) (List.getElem_mem _) (hC_step i.1 i.2) hne
        simp only [nbrS, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        by_cases hp_u : owner C[i.1] = u
        · simp only [other, hp_u, ↓reduceIte]
          exact ⟨hown_mem _ (List.getElem_mem _), hp_u ▸ hcr.1.2⟩
        · have hq_u : owner (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) = u := by
            by_contra hq_ne; exact hi (by simp [hp_u, hq_ne])
          simp only [other, hp_u, ↓reduceIte]
          exact ⟨hown_mem _ (List.getElem_mem _), hq_u ▸ hcr.1.2.symm⟩
      have hinj : Set.InjOn other cutS := by
        intro i hi j hj hEq
        simp only [Finset.mem_coe, cutS, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        have hnei : owner C[i.1] ≠ owner (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
          fun h => hi (by simp [h])
        have hnej : owner C[j.1] ≠ owner (C[(j.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
          fun h => hj (by simp [h])
        have hcri := hcross (List.getElem_mem _) (List.getElem_mem _) (hC_step i.1 i.2) hnei
        have hcrj := hcross (List.getElem_mem _) (List.getElem_mem _) (hC_step j.1 j.2) hnej
        rcases hcri.2 with ⟨bi, wi, ki, hbi_ev, hbw_i, hwi_eq, hsi⟩
        rcases hcrj.2 with ⟨bj, wj, kj, hbj_ev, hbw_j, hwj_eq, hsj⟩
        have hset_i : ({owner C[i.1],
            owner (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)))} : Finset (ℤ × ℤ)) =
            {u, other i} := by
          by_cases hp_u : owner C[i.1] = u
          · simp only [other, hp_u, ↓reduceIte]
          · have hq_u : owner (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) = u := by
              by_contra hq_ne; exact hi (by simp [hp_u, hq_ne])
            simp only [other, hp_u, hq_u, ↓reduceIte]
            exact Finset.pair_comm _ _
        have hset_j : ({owner C[j.1],
            owner (C[(j.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)))} : Finset (ℤ × ℤ)) =
            {u, other j} := by
          by_cases hp_u : owner C[j.1] = u
          · simp only [other, hp_u, ↓reduceIte]
          · have hq_u : owner (C[(j.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) = u := by
              by_contra hq_ne; exact hj (by simp [hp_u, hq_ne])
            simp only [other, hp_u, hq_u, ↓reduceIte]
            exact Finset.pair_comm _ _
        have hpair_eq : ({bi, wi} : Finset (ℤ × ℤ)) = {bj, wj} := by
          have hi' : ({bi, wi} : Finset (ℤ × ℤ)) =
              {owner C[i.1], owner (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)))} := by
            rcases hbw_i with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Finset.pair_comm _ _
          have hj' : ({bj, wj} : Finset (ℤ × ℤ)) =
              {owner C[j.1], owner (C[(j.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)))} := by
            rcases hbw_j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Finset.pair_comm _ _
          rw [hi', hj', hset_i, hset_j, hEq]
        have hwi_odd : isEvenPt wi = false := by
          have hadj_bw : intGridGraph.Adj bi wi := by
            rcases hbw_i with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hcri.1.1
            · exact intGridGraph.symm.symm _ _ hcri.1.1
          have := isEvenPt_ne_of_adj hadj_bw; rw [hbi_ev] at this
          exact Bool.eq_false_iff.mpr fun ht => this ht.symm
        have hwj_odd : isEvenPt wj = false := by
          have hadj_bw : intGridGraph.Adj bj wj := by
            rcases hbw_j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hcrj.1.1
            · exact intGridGraph.symm.symm _ _ hcrj.1.1
          have := isEvenPt_ne_of_adj hadj_bw; rw [hbj_ev] at this
          exact Bool.eq_false_iff.mpr fun ht => this ht.symm
        have hbi_eq : bi = bj := by
          have hmem1 : bi ∈ ({bj, wj} : Finset (ℤ × ℤ)) := by rw [← hpair_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
          rcases hmem1 with rfl | rfl
          · rfl
          · rw [hwj_odd] at hbi_ev; exact Bool.noConfusion hbi_ev
        have hwi_eq' : wi = wj := by
          have hmem2 : wi ∈ ({bj, wj} : Finset (ℤ × ℤ)) := by rw [← hpair_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with rfl | rfl
          · rw [hbj_ev] at hwi_odd; exact Bool.noConfusion hwi_odd
          · rfl
        subst hbi_eq; subst hwi_eq'
        have hki_eq : ki = kj := ptAdd_dirVec_inj (hwi_eq.symm.trans hwj_eq)
        subst hki_eq
        exact cyclic_no_dup_undir_edge hC_nd hC3 i j (hsi.trans hsj.symm)
      have hcard_le : cutS.card ≤ nbrS.card := Finset.card_le_card_of_injOn other hmaps hinj
      have hnbr_le : nbrS.card ≤ 3 :=
        (List.toFinset_card_le _).trans (hwf.2.2 u hu)
      change cutS.card = 2
      change cutS.card = 2 * exitCount C (fun p => decide (owner p = u)) ∧ _ at hparity
      omega
    exact cyclic_quotient_of_cutCount_two hwf.1 h3 hown_mem hsurj hcut2 fun i hi hne =>
      (hcross (List.getElem_mem hi) (List.getElem_mem _) (hC_step i hi) hne).1
  · exfalso
    have h1 : ipsExpand H = [(0, 0)] := by simp [ipsExpand, hwf_b]
    rw [h1] at hG
    have h4 := (even_card_and_four_le_of_mem_GridHamCycle hG).2
    have hlen : (GridGraphInstance.verts [(0, 0)]).length = 1 := by
      change (dedupFirst [(0, 0)]).length = 1; decide
    omega

/-- `ipsExpand H ∈ GridHamCycle ↔ H ∈ UnitGridHamCycle`. -/
theorem ipsExpand_mem_GridHamCycle_iff (H : UnitGridGraph) :
    ipsExpand H ∈ GridHamCycle ↔ H ∈ UnitGridHamCycle :=
  ⟨mem_of_ipsExpand_mem, ipsExpand_mem_of_mem⟩

/-- Stage 3 polynomial-time reduction: `UnitGridHamCycle ≤ₚ GridHamCycle`. -/
theorem polyTimeReducible_UnitGridHamCycle_GridHamCycle :
    PolyTimeReducible encUnitGridGraph encGridGraphInstance UnitGridHamCycle GridHamCycle :=
  ⟨ipsExpand, computableInPolyTime_ipsExpand, fun H => (ipsExpand_mem_GridHamCycle_iff H).symm⟩

end Papers.arxiv_2506_21281

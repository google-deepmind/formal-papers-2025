module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Bleiler, Shanyan Chen, Emma O'Neil,
   J. Eliot Reich, Julia Rezvani, Elijah Whitham-Powell, Ali Al-Bayaty, Jerzy Jegier, Sonia
   Yang, Marek Perkowski, "Visualizing the state space and transformations of higher order
   quantum logics via toric geometry", arXiv:2510.01455 (v3), https://arxiv.org/abs/2510.01455v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic
public import PaperLib.Topology.ComplexProjectiveSpace.Projectivization
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

/-!
# Toric Geometry of Quantum State Spaces

This module formalizes Section 1.1 and the toric state-space decomposition of Section 1.2 of
Bleiler, Chen, O'Neil, Reich, Rezvani, Whitham-Powell, Al-Bayaty, Jegier, Yang, and Perkowski
(`arXiv:2510.01455v3`), constructing the `n`-torus `Tⁿ = (S¹)ⁿ`, the identification of
`(ℂⁿ⁺¹ \ {0}) / ℂˣ` with `ℂPⁿ = S²ⁿ⁺¹ / U(1)`, the right-hand Hopf map `S³ → ℂP¹`, the
computational basis and Born measurement probabilities, the smooth/holomorphic toric action of
`Tⁿ` on `ℂPⁿ`, the coincidence of toric orbits with quantum measurement equivalence classes,
the homeomorphism `ℂPⁿ / Tⁿ ≃ₜ Δⁿ`, and the isotropy classification of orbits.

## Main declarations

* `Papers.arxiv_2510_01455.Torus`, `torusZeroSubsingleton`, `torusOneMulEquiv`: the `n`-torus
  `Tⁿ = (S¹)ⁿ` as a compact abelian topological group.
* `Papers.arxiv_2510_01455.ofNeZeroQuotientHomeomorph`: homeomorphism identifying
  `(ℂⁿ⁺¹ \ {0}) / ℂˣ` with `ℂPⁿ = S²ⁿ⁺¹ / U(1)`.
* `Papers.arxiv_2510_01455.hopfMap`, `hopfMap_ratio_eq`: the right-hand Hopf map `S³ → ℂP¹` and
  its affine ratio formula `(z₀, z₁) ↦ z₁⁻¹ z₀`.
* `Papers.arxiv_2510_01455.basisState`, `basisState_injective`, `isOrthogonal_basisState`,
  `fubiniStudyDist_basisState`: computational basis `|0⟩, …, |n⟩` in `ℂPⁿ`, orthogonality, and
  Fubini–Study distance `π / 2`.
* `Papers.arxiv_2510_01455.bornProb`, `bornProbSimplex`, `bornProb_mem_stdSimplex`,
  `measurementEquiv`: Born measurement probabilities `|z_k|²` into the standard simplex and
  measurement equivalence on `ℂPⁿ`.
* `Papers.arxiv_2510_01455.instSMulTorusCP`, `instMulActionTorusCP`,
  `instContinuousSMulTorusCP`, `contMDiff_const_torusSMul`, `contMDiff_torusExpSMul`,
  `polarToricPoint`, `exists_polarToricPoint`: holomorphic/smooth `Tⁿ`-action on `ℂPⁿ` and
  normalized polar-toric coordinates.
* `Papers.arxiv_2510_01455.cpn_orbit_iff_measurementEquiv`,
  `orbitRel_torus_eq_measurementEquiv`, `orbitQuotientSimplexHomeomorph`,
  `cp1_orbit_iff_measurementEquiv`, `cp1_orbit_pole_or_circle`,
  `orbit_singleton_iff_basisState`, `stabilizer_eq_bot_iff_pos_bornProb`,
  `orbitHomeomorphTorus`: coincidence of `Tⁿ`-orbits with measurement equivalence classes,
  orbit-space homeomorphism onto the standard `n`-simplex, and isotropy classification.

## Source correspondence

* `manuscript.tex` Section 1.1 (`arXiv:2510.01455v3`, lines 127–171): `Torus` (Definition 1.1),
  `ofNeZeroQuotientHomeomorph` (Definition 1.4), `hopfMap` and `hopfMap_ratio_eq` (lines 155–158),
  and smooth/holomorphic toric action `contMDiff_const_torusSMul`, `contMDiff_torusExpSMul`
  (Definitions 1.2 & 1.5).
* `manuscript.tex` Section 1.2 (`arXiv:2510.01455v3`, lines 192–243): `basisState`
  (Definition 1.6), `cp1_orbit_iff_measurementEquiv` (Proposition 1.7), `instSMulTorusCP`
  (Definition 1.8), `cpn_orbit_iff_measurementEquiv` (Theorem 1.9),
  `orbitQuotientSimplexHomeomorph`, and `cp1_orbit_pole_or_circle`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Convexity Filter Metric Set TauCeti TauCeti.ComplexProjectiveSpace Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2510_01455

/-! ### 1. Tori, Complex Projective Space, and the Hopf Map -/

section ToriAndHopf

/-- The `n`-torus `Tⁿ = (S¹)ⁿ` as a compact abelian topological group. -/
@[expose]
def Torus (n : ℕ) : Type := Fin n → Circle

theorem torus_def (n : ℕ) : Torus n = (Fin n → Circle) := by rfl

/-- Commutative group structure on `Torus n` inherited coordinatewise from `Circle`. -/
instance instCommGroupTorus (n : ℕ) : CommGroup (Torus n) :=
  inferInstanceAs (CommGroup (Fin n → Circle))

/-- Product topology on `Torus n` inherited from `Fin n → Circle`. -/
instance instTopologicalSpaceTorus (n : ℕ) : TopologicalSpace (Torus n) :=
  inferInstanceAs (TopologicalSpace (Fin n → Circle))

/-- Topological group structure on `Torus n`. -/
instance instIsTopologicalGroupTorus (n : ℕ) : IsTopologicalGroup (Torus n) :=
  inferInstanceAs (IsTopologicalGroup (Fin n → Circle))

/-- Compactness of `Torus n`. -/
instance instCompactSpaceTorus (n : ℕ) : CompactSpace (Torus n) :=
  inferInstanceAs (CompactSpace (Fin n → Circle))

/-- Hausdorff separation on `Torus n`. -/
instance instT2SpaceTorus (n : ℕ) : T2Space (Torus n) :=
  inferInstanceAs (T2Space (Fin n → Circle))

/-- Function coercion evaluating an element of `Torus n` at an index `Fin n`. -/
instance instCoeFunTorus (n : ℕ) : CoeFun (Torus n) (fun _ ↦ Fin n → Circle) where coe t := t

@[ext] theorem torus_ext {n : ℕ} {s t : Torus n} (h : ∀ j, s j = t j) : s = t := funext h
@[simp] theorem torus_mul_apply {n : ℕ} (s t : Torus n) (j : Fin n) :
    (s * t) j = s j * t j := by rfl
@[simp] theorem torus_one_apply {n : ℕ} (j : Fin n) : (1 : Torus n) j = 1 := by rfl
@[simp] theorem torus_inv_apply {n : ℕ} (t : Torus n) (j : Fin n) : (t⁻¹) j = (t j)⁻¹ := by rfl

/-- The `0`-torus `T⁰` is a subsingleton. -/
theorem torusZeroSubsingleton : Subsingleton (Torus 0) := ⟨fun _ _ ↦ torus_ext fun i ↦ i.elim0⟩

/-- The `1`-torus `T¹` is continuously isomorphic as a group to `Circle`. -/
def torusOneMulEquiv : Torus 1 ≃ₜ* Circle where
  toFun t := t 0
  invFun c _ := c
  left_inv t := torus_ext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ ↦ continuous_id

@[simp, grind =] theorem torusOneMulEquiv_apply (t : Torus 1) :
    torusOneMulEquiv t = t 0 := by rfl
@[simp, grind =] theorem torusOneMulEquiv_symm_apply (c : Circle) (i : Fin 1) :
    (torusOneMulEquiv.symm c) i = c := by rfl

/-- Scalar multiplication of `ℂˣ` on nonzero vectors in `ℂⁿ⁺¹`. -/
scoped instance instSMulUnitsNeZero (n : ℕ) :
    SMul ℂˣ {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0} where
  smul c v := ⟨c • v.1, (smul_ne_zero_iff_ne c).2 v.2⟩

/-- Multiplicative group action of `ℂˣ` on nonzero vectors in `ℂⁿ⁺¹`. -/
scoped instance instMulActionUnitsNeZero (n : ℕ) :
    MulAction ℂˣ {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0} where
  one_smul v := Subtype.ext (one_smul ℂˣ v.1)
  mul_smul c d v := Subtype.ext (mul_smul c d v.1)

private def ofNeZeroQuotientToCP (n : ℕ) :
    Quotient (MulAction.orbitRel ℂˣ {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0}) →
      ComplexProjectiveSpace n :=
  Quotient.lift (ofNeZeroSubtype n) fun a b hab ↦ by
    rw [ofNeZeroSubtype_apply, ofNeZeroSubtype_apply]
    refine (ofNeZero_eq_ofNeZero_iff_units a.2 b.2).2 ?_
    obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.1 hab
    exact ⟨c, congrArg Subtype.val hc⟩

private lemma ofNeZeroQuotientToCP_mk (n : ℕ)
    (v : {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0}) :
    ofNeZeroQuotientToCP n
      (Quotient.mk (MulAction.orbitRel ℂˣ {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0}) v) =
      ofNeZeroSubtype n v := rfl

private lemma bijective_ofNeZeroQuotientToCP (n : ℕ) :
    Function.Bijective (ofNeZeroQuotientToCP n) := by
  let s := MulAction.orbitRel ℂˣ {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0}
  refine ⟨fun q₁ q₂ h ↦ ?_, fun p ↦ ?_⟩
  · induction q₁, q₂ using Quotient.inductionOn₂ with | h a b =>
      apply Quotient.sound
      change a ∈ MulAction.orbit ℂˣ b
      refine MulAction.mem_orbit_iff.2 ?_
      change ofNeZeroSubtype n a = ofNeZeroSubtype n b at h
      rw [ofNeZeroSubtype_apply, ofNeZeroSubtype_apply] at h
      obtain ⟨c, hc⟩ := (ofNeZero_eq_ofNeZero_iff_units a.2 b.2).1 h
      exact ⟨c, Subtype.ext hc⟩
  · obtain ⟨v, rfl⟩ := ofNeZeroSubtype_surjective n p
    exact ⟨Quotient.mk s v, ofNeZeroQuotientToCP_mk n v⟩

/-- Homeomorphism identifying `(ℂⁿ⁺¹ \ {0}) / ℂˣ` with `ℂPⁿ = S²ⁿ⁺¹ / U(1)`. -/
def ofNeZeroQuotientHomeomorph (n : ℕ) :
    Quotient (MulAction.orbitRel ℂˣ {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0}) ≃ₜ
      ComplexProjectiveSpace n :=
  let e := Equiv.ofBijective (ofNeZeroQuotientToCP n) (bijective_ofNeZeroQuotientToCP n)
  { toEquiv := e
    continuous_toFun := by
      change Continuous (ofNeZeroQuotientToCP n)
      exact continuous_quot_lift _ (continuous_ofNeZeroSubtype n)
    continuous_invFun := ((isOpenQuotientMap_ofNeZeroSubtype n).isQuotientMap.continuous_iff).2
      (continuous_quot_mk.congr fun v ↦ by
        let q := Quotient.mk (MulAction.orbitRel ℂˣ _) v
        change q = e.symm (ofNeZeroQuotientToCP n q)
        exact (e.symm_apply_apply q).symm) }

@[simp, grind =]
theorem ofNeZeroQuotientHomeomorph_mk (n : ℕ)
    (v : {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0}) :
    ofNeZeroQuotientHomeomorph n
      (Quotient.mk (MulAction.orbitRel ℂˣ {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0}) v) =
      ofNeZero v.1 v.2 := by
  let s := MulAction.orbitRel ℂˣ {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0}
  change Equiv.ofBijective (ofNeZeroQuotientToCP n) (bijective_ofNeZeroQuotientToCP n)
    (Quotient.mk s v) = ofNeZero v.1 v.2
  rw [Equiv.ofBijective_apply]
  exact (ofNeZeroQuotientToCP_mk n v).trans (ofNeZeroSubtype_apply v)

/-- The right-hand Hopf map `S³ → ℂP¹` descending the unit sphere of `ℂ²` to `ℂP¹`. -/
def hopfMap : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → ComplexProjectiveSpace 1 :=
  ComplexProjectiveSpace.mk 1

theorem hopfMap_def : hopfMap = ComplexProjectiveSpace.mk 1 := by rfl

/-- A sphere vector `z` maps into `affineOpen 1` under `hopfMap` if and only if `z₁ ≠ 0`. -/
@[grind =]
theorem hopfMap_mem_affineOpen_iff (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfMap z ∈ affineOpen 1 ↔ z.1 1 ≠ 0 := mk_mem_affineOpen_iff 1 z

/-- In the right-hand Hopf chart, `ratio 1 0 (hopfMap z)` computes `z₁⁻¹ * z₀` (in particular on
`affineOpen 1`, where `z₁ ≠ 0`). -/
@[simp, grind =]
theorem hopfMap_ratio_eq (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ratio 1 0 (hopfMap z) = (z.1 1)⁻¹ * z.1 0 := by
  rw [hopfMap_def, ratio_mk, div_eq_inv_mul]

end ToriAndHopf

/-! ### 2. Computational Basis, Born Probabilities, Toric Action, and Orbits -/

section ToricActionAndOrbits

/-- The `k`-th computational basis state `|k⟩ ∈ ℂPⁿ` for `k : Fin (n + 1)`. -/
def basisState (n : ℕ) (k : Fin (n + 1)) : ComplexProjectiveSpace n :=
  ComplexProjectiveSpace.mk n ⟨EuclideanSpace.single k 1, by simp⟩

theorem basisState_def (n : ℕ) (k : Fin (n + 1)) :
    basisState n k = ComplexProjectiveSpace.mk n ⟨EuclideanSpace.single k 1, by simp⟩ := by rfl

/-- Distinct computational basis states are projectively orthogonal. -/
theorem isOrthogonal_basisState {n : ℕ} {j k : Fin (n + 1)} (hjk : j ≠ k) :
    IsOrthogonal (basisState n j) (basisState n k) := by
  rw [basisState_def, basisState_def, isOrthogonal_mk_iff]
  simp [EuclideanSpace.inner_single_right, hjk]

/-- Distinct computational basis states lie at Fubini–Study distance `π / 2`. -/
@[simp]
theorem fubiniStudyDist_basisState {n : ℕ} {j k : Fin (n + 1)} (hjk : j ≠ k) :
    fubiniStudyDist (basisState n j) (basisState n k) = Real.pi / 2 :=
  fubiniStudyDist_eq_pi_div_two_iff.2 (isOrthogonal_basisState hjk)

/-- The computational basis map `k ↦ basisState n k` is injective. -/
theorem basisState_injective (n : ℕ) : Function.Injective (basisState n) := fun _ _ h ↦ by
  by_contra hne; exact (isOrthogonal_basisState hne).ne h

/-- Born measurement probability `|z_k|²` of observing computational basis state `|k⟩` in `p`. -/
def bornProb {n : ℕ} (p : ComplexProjectiveSpace n) (k : Fin (n + 1)) : ℝ :=
  ComplexProjectiveSpace.lift n (fun v ↦ ‖v.1 k‖ ^ 2)
    (fun c v ↦ by simp [TauCeti.Sphere.coe_sphere_smul, norm_eq_of_mem_sphere c]) p

theorem bornProb_def {n : ℕ} (p : ComplexProjectiveSpace n) (k : Fin (n + 1)) :
    bornProb p k = ComplexProjectiveSpace.lift n (fun v ↦ ‖v.1 k‖ ^ 2)
      (fun c v ↦ by simp [TauCeti.Sphere.coe_sphere_smul, norm_eq_of_mem_sphere c]) p := by rfl

@[simp, grind =]
theorem bornProb_mk {n : ℕ} (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (k : Fin (n + 1)) : bornProb (ComplexProjectiveSpace.mk n v) k = ‖v.1 k‖ ^ 2 :=
  ComplexProjectiveSpace.lift_mk n _ _ v

/-- Every Born measurement probability `bornProb p k` is non-negative. -/
theorem bornProb_nonneg {n : ℕ} (p : ComplexProjectiveSpace n) (k : Fin (n + 1)) :
    0 ≤ bornProb p k := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v =>
    rw [bornProb_mk]; exact sq_nonneg _

/-- The Born measurement probabilities across `Fin (n + 1)` sum to `1`. -/
@[simp]
theorem sum_bornProb {n : ℕ} (p : ComplexProjectiveSpace n) :
    ∑ k : Fin (n + 1), bornProb p k = 1 := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v =>
    simp only [bornProb_mk]
    have h2 := congrArg (· ^ 2)
      ((EuclideanSpace.norm_eq v.1).symm.trans (mem_sphere_zero_iff_norm.1 v.2))
    simpa [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖v.1 i‖)] using h2

/-- Every Born measurement probability is bounded above by `1`. -/
theorem bornProb_le_one {n : ℕ} (p : ComplexProjectiveSpace n) (k : Fin (n + 1)) :
    bornProb p k ≤ 1 := by
  rw [← sum_bornProb p]
  exact Finset.single_le_sum (fun j _ ↦ bornProb_nonneg p j) (Finset.mem_univ k)

@[simp]
theorem bornProb_basisState (n : ℕ) (j k : Fin (n + 1)) :
    bornProb (basisState n j) k = if k = j then 1 else 0 := by
  rw [basisState_def, bornProb_mk]; by_cases hkj : k = j <;> simp [hkj]

/-- Continuity of the `k`-th Born measurement probability on `ℂPⁿ`. -/
@[continuity, fun_prop]
theorem continuous_bornProb_apply {n : ℕ} (k : Fin (n + 1)) :
    Continuous (fun p : ComplexProjectiveSpace n ↦ bornProb p k) :=
  ((isOpenQuotientMap_mk n).isQuotientMap.continuous_iff).2
    ((by fun_prop : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      ‖v.1 k‖ ^ 2).congr fun v ↦ (bornProb_mk v k).symm)

/-- Continuity of the Born probability vector map `p ↦ bornProb p`. -/
@[continuity, fun_prop]
theorem continuous_bornProb (n : ℕ) : Continuous (bornProb (n := n)) :=
  continuous_pi fun k ↦ continuous_bornProb_apply k

/-- The Born probability vector of any `p : ℂPⁿ` lies in the standard `n`-simplex weight range. -/
theorem bornProb_mem_stdSimplex {n : ℕ} (p : ComplexProjectiveSpace n) :
    bornProb p ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑t.weights) :=
  (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).2 ⟨bornProb_nonneg p, sum_bornProb p⟩

/-- Born probability map into `Convexity.StdSimplex ℝ (Fin (n + 1))`. -/
def bornProbSimplex {n : ℕ} (p : ComplexProjectiveSpace n) :
    Convexity.StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (bornProb p)
  nonneg k := by simpa using bornProb_nonneg p k
  total := by simp [Finsupp.sum_fintype]

@[simp, grind =]
theorem bornProbSimplex_weights {n : ℕ} (p : ComplexProjectiveSpace n) (k : Fin (n + 1)) :
    (bornProbSimplex p).weights k = bornProb p k := by rfl

/-- Continuity of the simplex-valued Born probability map `bornProbSimplex`. -/
@[continuity, fun_prop]
theorem continuous_bornProbSimplex (n : ℕ) : Continuous (bornProbSimplex (n := n)) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff.2
    ((continuous_bornProb n).congr fun p ↦ (Finsupp.coe_equivFunOnFinite_symm (bornProb p)).symm)

/-- Quantum measurement equivalence on `ℂPⁿ`: identical Born probabilities across `|0⟩, …, |n⟩`. -/
def measurementEquiv (n : ℕ) : Setoid (ComplexProjectiveSpace n) where
  r p q := ∀ k : Fin (n + 1), bornProb p k = bornProb q k
  iseqv := ⟨fun _ _ ↦ rfl, fun h k ↦ (h k).symm, fun h₁ h₂ k ↦ (h₁ k).trans (h₂ k)⟩

theorem measurementEquiv_def (n : ℕ) (p q : ComplexProjectiveSpace n) :
    (measurementEquiv n).r p q = ∀ k : Fin (n + 1), bornProb p k = bornProb q k := by rfl

@[simp, grind =]
theorem measurementEquiv_iff {n : ℕ} {p q : ComplexProjectiveSpace n} :
    (measurementEquiv n).r p q ↔ ∀ k : Fin (n + 1), bornProb p k = bornProb q k := by rfl

/-- Coordinatewise torus action on `EuclideanSpace ℂ (Fin (n + 1))`. -/
def torusVec {n : ℕ} (t : Torus n) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cases (v 0) (fun j ↦ (t j : ℂ) * v j.succ))

@[simp] theorem torusVec_zero {n : ℕ} (t : Torus n) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    torusVec t v 0 = v 0 := by rfl
@[simp] theorem torusVec_succ {n : ℕ} (t : Torus n)
    (v : EuclideanSpace ℂ (Fin (n + 1))) (j : Fin n) :
    torusVec t v j.succ = (t j : ℂ) * v j.succ := by rfl

private lemma norm_torusVec {n : ℕ} (t : Torus n) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖torusVec t v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [Circle.norm_coe]

private lemma torusVec_smul {n : ℕ} (t : Torus n) (c : ℂ)
    (v : EuclideanSpace ℂ (Fin (n + 1))) : torusVec t (c • v) = c • torusVec t v := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [mul_left_comm]

/-- Coordinatewise torus action on the unit sphere `S²ⁿ⁺¹`. -/
def torusSphere {n : ℕ} (t : Torus n)
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨torusVec t v.1, by
    rw [mem_sphere_zero_iff_norm, norm_torusVec]; exact mem_sphere_zero_iff_norm.1 v.2⟩

private lemma torusSphere_smul {n : ℕ} (t : Torus n) (c : Metric.sphere (0 : ℂ) 1)
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    torusSphere t (c • v) = c • torusSphere t v :=
  Subtype.ext (torusVec_smul t (c : ℂ) v.1)

/-- Toric action of `Torus n` on `ℂPⁿ`: `(t₀, …, t_{n-1}) • [z₀ : z₁ : …] = [z₀ : t₀ z₁ : …]`. -/
instance instSMulTorusCP (n : ℕ) : SMul (Torus n) (ComplexProjectiveSpace n) where
  smul t := ComplexProjectiveSpace.lift n (fun v ↦ ComplexProjectiveSpace.mk n (torusSphere t v))
    fun c v ↦ by rw [torusSphere_smul, mk_smul]

@[simp, grind =]
theorem torusSMul_mk {n : ℕ} (t : Torus n)
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    t • ComplexProjectiveSpace.mk n v = ComplexProjectiveSpace.mk n (torusSphere t v) :=
  ComplexProjectiveSpace.lift_mk n _ _ v

/-- Multiplicative group action of `Torus n` on `ℂPⁿ`. -/
instance instMulActionTorusCP (n : ℕ) : MulAction (Torus n) (ComplexProjectiveSpace n) where
  one_smul p := by
    induction p using ComplexProjectiveSpace.inductionOn with | h v =>
      rw [torusSMul_mk]
      refine congrArg (ComplexProjectiveSpace.mk n) (Subtype.ext (PiLp.ext fun i ↦ ?_))
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [torusSphere]
  mul_smul s t p := by
    induction p using ComplexProjectiveSpace.inductionOn with | h v =>
      rw [torusSMul_mk, torusSMul_mk, torusSMul_mk]
      refine congrArg (ComplexProjectiveSpace.mk n) (Subtype.ext (PiLp.ext fun i ↦ ?_))
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [torusSphere, mul_assoc]

/-- Joint continuity of the `Torus n` action on `ℂPⁿ`. -/
instance instContinuousSMulTorusCP (n : ℕ) :
    ContinuousSMul (Torus n) (ComplexProjectiveSpace n) where
  continuous_smul := by
    have hq := ((IsOpenQuotientMap.id (X := Torus n)).prodMap
      (isOpenQuotientMap_mk n)).isQuotientMap
    rw [hq.continuous_iff]
    have hcont : Continuous
        (fun p : Torus n × Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
          torusSphere p.1 p.2) := by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℂ)).comp
        (continuous_pi fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i)) _
      · exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) 0).comp
          (continuous_subtype_val.comp continuous_snd)
      · exact (continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) j.succ).comp
            (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_mk n).comp hcont).congr fun p ↦ (torusSMul_mk p.1 p.2).symm

@[simp, grind =]
theorem bornProb_torusSMul {n : ℕ} (t : Torus n) (p : ComplexProjectiveSpace n)
    (k : Fin (n + 1)) : bornProb (t • p) k = bornProb p k := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v =>
    rw [torusSMul_mk, bornProb_mk, bornProb_mk]
    refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [torusSphere, Circle.norm_coe]

private def torusExt {n : ℕ} (t : Torus n) : Fin (n + 1) → ℂ :=
  Fin.cases 1 (fun j ↦ (t j : ℂ))

private lemma torusExt_ne_zero {n : ℕ} (t : Torus n) (i : Fin (n + 1)) : torusExt t i ≠ 0 :=
  Fin.cases (by simp [torusExt]) (fun j ↦ ne_zero_of_mem_unit_sphere (t j)) i

private lemma torusSMul_ofNeZero {n : ℕ} (t : Torus n)
    {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    t • ofNeZero v hv =
      ofNeZero (torusVec t v) (by rwa [← norm_ne_zero_iff, norm_torusVec, norm_ne_zero_iff]) := by
  rw [ofNeZero_def, torusSMul_mk, ofNeZero_def]
  congr 1; ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;>
    simp [torusSphere, NormedSpace.normalize, norm_torusVec, Complex.real_smul, mul_left_comm]

private lemma ratio_torusSMul {n : ℕ} (t : Torus n) (k i : Fin (n + 1))
    (p : ComplexProjectiveSpace n) :
    ratio k i (t • p) = (torusExt t i / torusExt t k) * ratio k i p := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v =>
    rw [torusSMul_mk, ratio_mk, ratio_mk]
    refine Fin.cases ?_ (fun j ↦ ?_) k <;> refine Fin.cases ?_ (fun l ↦ ?_) i <;>
      simp [torusExt, torusSphere] <;> ring

private lemma torusSMul_mem_affineOpen_iff {n : ℕ} (t : Torus n) (k : Fin (n + 1))
    (p : ComplexProjectiveSpace n) : t • p ∈ affineOpen k ↔ p ∈ affineOpen k := by
  rw [mem_affineOpen_iff, mem_affineOpen_iff, ratio_torusSMul]
  exact mul_ne_zero_iff_left (div_ne_zero (torusExt_ne_zero t k) (torusExt_ne_zero t k))

private lemma affineChart_torusSMul {n : ℕ} (t : Torus n) (k : Fin (n + 1))
    (z : Fin n → ℂ) (j : Fin n) :
    affineChart k (t • (affineChart k).symm z) j =
      (torusExt t (k.succAbove j) / torusExt t k) * z j := by
  rw [affineChart_apply, ratio_torusSMul, affineChart_symm_apply, ← affineChart_apply]; simp

/-- For each fixed `t : Torus n`, `p ↦ t • p` is holomorphic on `ℂPⁿ` for every `r : ℕ∞ω`. -/
theorem contMDiff_const_torusSMul {n : ℕ} (t : Torus n) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) r
      (fun p : ComplexProjectiveSpace n ↦ t • p) := by
  intro p
  obtain ⟨k, hp⟩ := exists_mem_affineOpen p
  let L : (Fin n → ℂ) → (Fin n → ℂ) :=
    fun z j ↦ (torusExt t (k.succAbove j) / torusExt t k) * z j
  have hL : ContDiff ℂ r L := contDiff_pi.2 fun j ↦ contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).contDiff
  have hchart_p : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) r (affineChart k) p :=
    (contMDiffOn_affineChart k r).contMDiffAt ((isOpen_affineOpen k).mem_nhds hp)
  have hcomp : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) r
      (fun q ↦ (affineChart k).symm (L (affineChart k q))) p :=
    (contMDiff_affineChart_symm k r (L (affineChart k p))).comp p (hL.comp_contMDiffAt hchart_p)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_affineOpen k).mem_nhds hp] with q hq
  have htq : t • q ∈ (affineChart k).source :=
    (affineChart_source k).symm ▸ (torusSMul_mem_affineOpen_iff t k q).2 hq
  have hq' : q ∈ (affineChart k).source := (affineChart_source k).symm ▸ hq
  have hchart : L (affineChart k q) = affineChart k (t • q) := by
    ext j
    have hinv : (affineChart k).symm (affineChart k q) = q := (affineChart k).left_inv hq'
    simpa [L, hinv] using (affineChart_torusSMul t k (affineChart k q) j).symm
  rw [hchart, (affineChart k).left_inv htq]

/-- Real smooth manifold instance on `ℂPⁿ` obtained by restricting scalars from `ℂ` to `ℝ`. -/
local instance instIsManifoldRealCP (n : ℕ) (r : ℕ∞ω) :
    IsManifold 𝓘(ℝ, Fin n → ℂ) r (ComplexProjectiveSpace n) :=
  (ComplexProjectiveSpace.instIsManifold r).restrictScalars ℝ

/-- Exponential parametrization `ℝⁿ → Torus n`. -/
def torusExp {n : ℕ} (θ : Fin n → ℝ) : Torus n := fun j ↦ Circle.exp (θ j)

theorem torusExp_def {n : ℕ} (θ : Fin n → ℝ) : torusExp θ = fun j ↦ Circle.exp (θ j) := by rfl

@[simp, grind =]
theorem torusExp_apply {n : ℕ} (θ : Fin n → ℝ) (j : Fin n) :
    torusExp θ j = Circle.exp (θ j) := by rfl

/-- Continuity of the exponential map `torusExp : ℝⁿ → Torus n`. -/
@[continuity, fun_prop]
theorem continuous_torusExp (n : ℕ) : Continuous (torusExp (n := n)) :=
  continuous_pi fun j ↦ Circle.exp.continuous.comp (continuous_apply j)

private def expExt {n : ℕ} (θ : Fin n → ℝ) : Fin (n + 1) → ℂ :=
  Fin.cases 1 (fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I))

private def expExtInv {n : ℕ} (θ : Fin n → ℝ) : Fin (n + 1) → ℂ :=
  Fin.cases 1 (fun j ↦ Complex.exp (-(θ j : ℂ) * Complex.I))

private lemma expExt_eq_torusExt {n : ℕ} (θ : Fin n → ℝ) (i : Fin (n + 1)) :
    expExt θ i = torusExt (torusExp θ) i := by
  refine Fin.cases rfl (fun j ↦ ?_) i; simp [expExt, torusExt, Circle.coe_exp]

private lemma expExtInv_eq_inv {n : ℕ} (θ : Fin n → ℝ) (i : Fin (n + 1)) :
    expExtInv θ i = (torusExt (torusExp θ) i)⁻¹ := by
  refine Fin.cases (by simp [expExtInv, torusExt]) (fun j ↦ ?_) i
  simp [expExtInv, torusExt, Circle.coe_exp, ← Complex.exp_neg]

private lemma contDiff_expExt {n : ℕ} (r : ℕ∞ω) (i : Fin (n + 1)) :
    ContDiff ℝ r (fun θ : Fin n → ℝ ↦ expExt θ i) := by
  refine Fin.cases (by simpa [expExt] using contDiff_const) (fun j ↦ ?_) i
  exact ((Complex.ofRealCLM.contDiff.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff).mul
    contDiff_const).cexp

private lemma contDiff_expExtInv {n : ℕ} (r : ℕ∞ω) (i : Fin (n + 1)) :
    ContDiff ℝ r (fun θ : Fin n → ℝ ↦ expExtInv θ i) := by
  refine Fin.cases (by simpa [expExtInv] using contDiff_const) (fun j ↦ ?_) i
  exact ((Complex.ofRealCLM.contDiff.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff).neg.mul
    contDiff_const).cexp

/-- Joint real smoothness/analyticity of `(θ, p) ↦ torusExp θ • p`. -/
theorem contMDiff_torusExpSMul (n : ℕ) (r : ℕ∞ω) :
    ContMDiff (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) r
      (fun x : (Fin n → ℝ) × ComplexProjectiveSpace n ↦ torusExp x.1 • x.2) := by
  rintro ⟨θ₀, p₀⟩
  obtain ⟨k, hp₀⟩ := exists_mem_affineOpen p₀
  let H : (Fin n → ℝ) × (Fin n → ℂ) → (Fin n → ℂ) :=
    fun x j ↦ expExt x.1 (k.succAbove j) * expExtInv x.1 k * x.2 j
  have hH_diff : ContDiff ℝ r H :=
    contDiff_pi.2 fun j ↦ (((contDiff_expExt r (k.succAbove j)).comp contDiff_fst).mul
      ((contDiff_expExtInv r k).comp contDiff_fst)).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).contDiff.comp
        contDiff_snd)
  have hchart_k : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) r (affineChart k) p₀ := by
    have hc := ((contMDiffOn_affineChart k r).restrictScalars ℝ).contMDiffAt
      ((isOpen_affineOpen k).mem_nhds hp₀)
    rwa [modelWithCornersSelf_restrictScalars] at hc
  have hsymm_k : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) r (affineChart k).symm := by
    have hs := (contMDiff_affineChart_symm k r).restrictScalars ℝ
    rwa [modelWithCornersSelf_restrictScalars] at hs
  have hprod : ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℂ))
      (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℂ)) r
      (Prod.map id (affineChart k)) (θ₀, p₀) := (contMDiff_id θ₀).prodMap hchart_k
  have hH_at : ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) r
      (H ∘ Prod.map id (affineChart k)) (θ₀, p₀) :=
    (contMDiffAt_prod_modelWithCornersSelf_iff.2
      (hH_diff.contDiffAt.contMDiffAt :
        ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) r H _)).comp
      (θ₀, p₀) hprod
  have hcomp : ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) r
      (fun x : (Fin n → ℝ) × ComplexProjectiveSpace n ↦
        (affineChart k).symm (H (Prod.map id (affineChart k) x))) (θ₀, p₀) :=
    (hsymm_k (H (Prod.map id (affineChart k) (θ₀, p₀)))).comp (θ₀, p₀) hH_at
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds univ_mem ((isOpen_affineOpen k).mem_nhds hp₀)] with ⟨θ, q⟩ ⟨_, hq⟩
  have htq : torusExp θ • q ∈ (affineChart k).source :=
    (affineChart_source k).symm ▸ (torusSMul_mem_affineOpen_iff (torusExp θ) k q).2 hq
  have hq' : q ∈ (affineChart k).source := (affineChart_source k).symm ▸ hq
  have hchart : H (θ, affineChart k q) = affineChart k (torusExp θ • q) := by
    ext j
    have hinv : (affineChart k).symm (affineChart k q) = q := (affineChart k).left_inv hq'
    have hact := affineChart_torusSMul (torusExp θ) k (affineChart k q) j
    rw [hinv] at hact; rw [hact]
    simp [H, expExt_eq_torusExt, expExtInv_eq_inv, div_eq_mul_inv]
  dsimp only
  rw [Prod.map_apply, id_eq, hchart, (affineChart k).left_inv htq]

/-- Polar-toric vector `(x₀, t₀ x₁, …, t_{n-1} xₙ) ∈ ℂⁿ⁺¹`. -/
def polarToricVec {n : ℕ} (x : Fin (n + 1) → ℝ) (t : Torus n) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cases (x 0 : ℂ) (fun j ↦ (t j : ℂ) * (x j.succ : ℂ)))

theorem polarToricVec_def {n : ℕ} (x : Fin (n + 1) → ℝ) (t : Torus n) :
    polarToricVec x t =
      WithLp.toLp 2 (Fin.cases (x 0 : ℂ) (fun j ↦ (t j : ℂ) * (x j.succ : ℂ))) := by rfl

@[simp] theorem polarToricVec_zero {n : ℕ} (x : Fin (n + 1) → ℝ) (t : Torus n) :
    polarToricVec x t 0 = (x 0 : ℂ) := by rfl
@[simp] theorem polarToricVec_succ {n : ℕ} (x : Fin (n + 1) → ℝ)
    (t : Torus n) (j : Fin n) : polarToricVec x t j.succ = (t j : ℂ) * (x j.succ : ℂ) := by rfl

/-- Continuity of `t ↦ polarToricVec x t` for fixed amplitude vector `x`. -/
@[continuity, fun_prop]
theorem continuous_polarToricVec {n : ℕ} (x : Fin (n + 1) → ℝ) :
    Continuous (fun t : Torus n ↦ polarToricVec x t) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℂ)).comp (continuous_pi fun i ↦ ?_)
  refine Fin.cases continuous_const (fun a ↦ ?_) i
  exact (continuous_subtype_val.comp (continuous_apply a)).mul continuous_const

private lemma norm_polarToricVec_sq {n : ℕ} (x : Fin (n + 1) → ℝ) (t : Torus n) :
    ‖polarToricVec x t‖ ^ 2 = ∑ i : Fin (n + 1), x i ^ 2 := by
  have h2 := congrArg (· ^ 2) (EuclideanSpace.norm_eq (polarToricVec x t))
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at h2
  rw [h2, Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [Circle.norm_coe]

/-- When `∑ i, x i ^ 2 = 1`, the polar-toric vector `polarToricVec x t` has unit norm. -/
theorem norm_polarToricVec_eq_one {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∑ i : Fin (n + 1), x i ^ 2 = 1) (t : Torus n) : ‖polarToricVec x t‖ = 1 := by
  nlinarith [norm_nonneg (polarToricVec x t), norm_polarToricVec_sq x t, hx]

private lemma polarToricVec_ne_zero {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∑ i : Fin (n + 1), x i ^ 2 = 1) (t : Torus n) : polarToricVec x t ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_polarToricVec_eq_one hx t]; exact one_ne_zero

/-- Normalized polar-toric point `[x₀ : t₀ x₁ : … : t_{n-1} xₙ] ∈ ℂPⁿ`. -/
def polarToricPoint {n : ℕ} (x : Fin (n + 1) → ℝ) (t : Torus n) : ComplexProjectiveSpace n :=
  if h : polarToricVec x t = 0 then basePoint n else ofNeZero (polarToricVec x t) h

theorem polarToricPoint_def {n : ℕ} (x : Fin (n + 1) → ℝ) (t : Torus n) :
    polarToricPoint x t =
      if h : polarToricVec x t = 0 then basePoint n else ofNeZero (polarToricVec x t) h := by rfl

/-- When `∑ i, x i ^ 2 = 1`, `polarToricPoint x t` equals the sphere projection of
`polarToricVec x t`. -/
theorem polarToricPoint_eq_mk {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∑ i : Fin (n + 1), x i ^ 2 = 1) (t : Torus n) :
    polarToricPoint x t =
      ComplexProjectiveSpace.mk n
        ⟨polarToricVec x t, mem_sphere_zero_iff_norm.2 (norm_polarToricVec_eq_one hx t)⟩ := by
  have hne := polarToricVec_ne_zero hx t
  rw [polarToricPoint_def, dite_eq_right hne]
  exact ofNeZero_coe_sphere
    ⟨polarToricVec x t, mem_sphere_zero_iff_norm.2 (norm_polarToricVec_eq_one hx t)⟩

@[simp]
theorem smul_polarToricPoint {n : ℕ} (s : Torus n) (x : Fin (n + 1) → ℝ) (t : Torus n) :
    s • polarToricPoint x t = polarToricPoint x (s * t) := by
  by_cases h : polarToricVec x t = 0
  · have hx0 : ∀ i, x i = 0 := by
      have hsq : ∑ i : Fin (n + 1), x i ^ 2 = 0 := by rw [← norm_polarToricVec_sq x t, h]; simp
      intro i
      exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j)).1
        hsq i (Finset.mem_univ i))
    have hst : polarToricVec x (s * t) = 0 := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [hx0]
    have hbase : s • basePoint n = basePoint n := by
      rw [basePoint_def, torusSMul_mk]
      refine congrArg (ComplexProjectiveSpace.mk n) (Subtype.ext (PiLp.ext fun i ↦ ?_))
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [torusSphere]
    rw [polarToricPoint_def, dite_eq_left h, hbase, polarToricPoint_def, dite_eq_left hst]
  · have hst : polarToricVec x (s * t) ≠ 0 := fun h0 ↦ h <| norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by
      rw [norm_polarToricVec_sq, ← norm_polarToricVec_sq x (s * t), h0]; simp
    rw [polarToricPoint_def, dite_eq_right h, polarToricPoint_def, dite_eq_right hst,
      torusSMul_ofNeZero s h]
    congr 1; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [mul_assoc]

@[simp]
theorem bornProb_polarToricPoint {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∑ i : Fin (n + 1), x i ^ 2 = 1) (t : Torus n) (k : Fin (n + 1)) :
    bornProb (polarToricPoint x t) k = x k ^ 2 := by
  rw [polarToricPoint_eq_mk hx t, bornProb_mk]
  refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [Circle.norm_coe]

private def unitCirclePhase (z : ℂ) : Circle :=
  if hz : z = 0 then 1
  else ⟨z / (‖z‖ : ℂ), (mem_sphere_zero_iff_norm (a := z / (‖z‖ : ℂ))).2 <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.2 hz)]⟩

private lemma norm_mul_unitCirclePhase (z : ℂ) : (‖z‖ : ℂ) * (unitCirclePhase z : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [unitCirclePhase, hz, ↓reduceDIte]
    exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))

/-- Every state `p : ℂPⁿ` admits a normalized polar-toric representation `p = polarToricPoint x t`
with `x_i ≥ 0`, `∑ x_i² = 1`, and `t : Torus n`. -/
theorem exists_polarToricPoint {n : ℕ} (p : ComplexProjectiveSpace n) :
    ∃ (x : Fin (n + 1) → ℝ) (t : Torus n),
      (∀ i, 0 ≤ x i) ∧ ∑ i : Fin (n + 1), x i ^ 2 = 1 ∧ p = polarToricPoint x t := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v =>
    let x : Fin (n + 1) → ℝ := fun i ↦ ‖v.1 i‖
    have hx_sum : ∑ i : Fin (n + 1), x i ^ 2 = 1 := by
      simpa [x] using sum_bornProb (ComplexProjectiveSpace.mk n v)
    let c : Circle := (unitCirclePhase (v.1 0))⁻¹
    let t : Torus n := fun j ↦ c * unitCirclePhase (v.1 j.succ)
    refine ⟨x, t, fun i ↦ norm_nonneg _, hx_sum, ?_⟩
    rw [polarToricPoint_eq_mk hx_sum t, ComplexProjectiveSpace.mk_eq_mk_iff]
    refine ⟨⟨(c⁻¹ : Circle), (c⁻¹).2⟩, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change ((c⁻¹ : Circle) : ℂ) * (x 0 : ℂ) = v.1 0
      simp only [c, inv_inv]; rw [mul_comm]; exact norm_mul_unitCirclePhase (v.1 0)
    · change ((c⁻¹ : Circle) : ℂ) * ((t j : ℂ) * (x j.succ : ℂ)) = v.1 j.succ
      have hc_inv : ((c⁻¹ : Circle) : ℂ) * (c : ℂ) = 1 := by
        rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
      calc ((c⁻¹ : Circle) : ℂ) * ((t j : ℂ) * (x j.succ : ℂ))
          = (((c⁻¹ : Circle) : ℂ) * (c : ℂ)) *
              ((x j.succ : ℂ) * (unitCirclePhase (v.1 j.succ) : ℂ)) := by
            simp only [t, Circle.coe_mul]; ring
        _ = v.1 j.succ := by rw [hc_inv, one_mul, norm_mul_unitCirclePhase]

/-- Orbit–measurement equivalence on `ℂPⁿ`: two states lie in the same `Torus n`-orbit if and only
if they have identical Born probabilities across the computational basis. -/
theorem cpn_orbit_iff_measurementEquiv {n : ℕ} (p q : ComplexProjectiveSpace n) :
    q ∈ MulAction.orbit (Torus n) p ↔ ∀ i : Fin (n + 1), bornProb p i = bornProb q i := by
  constructor
  · rintro ⟨t, rfl⟩ i; exact (bornProb_torusSMul t p i).symm
  · intro hprob
    obtain ⟨x, t, hx0, hx1, rfl⟩ := exists_polarToricPoint p
    obtain ⟨y, s, hy0, hy1, rfl⟩ := exists_polarToricPoint q
    have hxy : x = y := funext fun i ↦ (sq_eq_sq₀ (hx0 i) (hy0 i)).1 <| by
      simpa [bornProb_polarToricPoint hx1, bornProb_polarToricPoint hy1] using hprob i
    subst hxy
    refine ⟨s * t⁻¹, ?_⟩
    change (s * t⁻¹) • polarToricPoint x t = polarToricPoint x s
    rw [smul_polarToricPoint, mul_assoc, inv_mul_cancel, mul_one]

/-- The orbit equivalence relation of `Torus n` on `ℂPⁿ` coincides with `measurementEquiv n`. -/
theorem orbitRel_torus_eq_measurementEquiv (n : ℕ) :
    MulAction.orbitRel (Torus n) (ComplexProjectiveSpace n) = measurementEquiv n := by
  ext p q
  rw [MulAction.orbitRel_apply, cpn_orbit_iff_measurementEquiv, measurementEquiv_iff]
  exact forall_congr' fun _ ↦ eq_comm

private def orbitQuotientToSimplex (n : ℕ) :
    MulAction.orbitRel.Quotient (Torus n) (ComplexProjectiveSpace n) →
      Convexity.StdSimplex ℝ (Fin (n + 1)) :=
  Quotient.lift bornProbSimplex fun a b hab ↦ Convexity.StdSimplex.ext <| Finsupp.ext fun k ↦
    (orbitRel_torus_eq_measurementEquiv n ▸ hab : (measurementEquiv n).r a b) k

private lemma orbitQuotientToSimplex_mk (n : ℕ) (p : ComplexProjectiveSpace n) :
    orbitQuotientToSimplex n
      (Quotient.mk (MulAction.orbitRel (Torus n) (ComplexProjectiveSpace n)) p) =
      bornProbSimplex p := rfl

/-- Canonical homeomorphism `ℂPⁿ / Tⁿ ≃ₜ Δⁿ` identifying the torus orbit space of `ℂPⁿ` with the
standard `n`-simplex. -/
def orbitQuotientSimplexHomeomorph (n : ℕ) :
    MulAction.orbitRel.Quotient (Torus n) (ComplexProjectiveSpace n) ≃ₜ
      Convexity.StdSimplex ℝ (Fin (n + 1)) :=
  let s := MulAction.orbitRel (Torus n) (ComplexProjectiveSpace n)
  let mkQ : ComplexProjectiveSpace n → MulAction.orbitRel.Quotient (Torus n)
      (ComplexProjectiveSpace n) := Quotient.mk s
  let invFun : Convexity.StdSimplex ℝ (Fin (n + 1)) →
      MulAction.orbitRel.Quotient (Torus n) (ComplexProjectiveSpace n) :=
    fun w ↦ mkQ (polarToricPoint (fun i ↦ Real.sqrt (w.weights i)) 1)
  have hleft : Function.LeftInverse invFun (orbitQuotientToSimplex n) := by
    intro q
    induction q using Quotient.inductionOn with | h p =>
      apply Quotient.sound
      change s.r (polarToricPoint (fun i ↦ Real.sqrt ((orbitQuotientToSimplex n (mkQ p)).weights i))
        1) p
      rw [orbitQuotientToSimplex_mk]
      change (MulAction.orbitRel (Torus n) (ComplexProjectiveSpace n)).r
        (polarToricPoint (fun i ↦ Real.sqrt ((bornProbSimplex p).weights i)) 1) p
      rw [orbitRel_torus_eq_measurementEquiv, measurementEquiv_iff]
      intro k
      have hsum : ∑ i : Fin (n + 1), Real.sqrt ((bornProbSimplex p).weights i) ^ 2 = 1 := by
        simp [Real.sq_sqrt (bornProb_nonneg p _)]
      rw [bornProb_polarToricPoint hsum, bornProbSimplex_weights,
        Real.sq_sqrt (bornProb_nonneg p k)]
  have hright : Function.RightInverse invFun (orbitQuotientToSimplex n) := by
    intro w
    ext k
    have hsum : ∑ i : Fin (n + 1), Real.sqrt (w.weights i) ^ 2 = 1 := by
      simp [Real.sq_sqrt (w.weights_nonneg _)]
    change (orbitQuotientToSimplex n (mkQ (polarToricPoint (fun i ↦ Real.sqrt (w.weights i))
      1))).weights k = w.weights k
    rw [orbitQuotientToSimplex_mk, bornProbSimplex_weights,
      bornProb_polarToricPoint hsum, Real.sq_sqrt (w.weights_nonneg k)]
  let _ : T2Space (Convexity.StdSimplex ℝ (Fin (n + 1))) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  (continuous_quot_lift _ (continuous_bornProbSimplex n)).homeoOfEquivCompactToT2
    (f := ⟨orbitQuotientToSimplex n, invFun, hleft, hright⟩)

@[simp, grind =]
theorem orbitQuotientSimplexHomeomorph_mk (n : ℕ) (p : ComplexProjectiveSpace n) :
    orbitQuotientSimplexHomeomorph n
      (Quotient.mk (MulAction.orbitRel (Torus n) (ComplexProjectiveSpace n)) p) =
      bornProbSimplex p :=
  by exact orbitQuotientToSimplex_mk n p

/-- Orbit–measurement equivalence on the Bloch sphere `ℂP¹`: two qubit states lie in the same
`Torus 1`-orbit if and only if they induce identical Born probabilities on `|0⟩` and `|1⟩`. -/
theorem cp1_orbit_iff_measurementEquiv (p q : ComplexProjectiveSpace 1) :
    q ∈ MulAction.orbit (Torus 1) p ↔
      bornProb p 0 = bornProb q 0 ∧ bornProb p 1 = bornProb q 1 := by
  rw [cpn_orbit_iff_measurementEquiv, Fin.forall_fin_two]

private lemma eq_basisState_of_bornProb_eq_one {n : ℕ} {p : ComplexProjectiveSpace n}
    {k : Fin (n + 1)} (hk : bornProb p k = 1) : p = basisState n k := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v =>
    rw [bornProb_mk] at hk
    have hnorm_k : ‖v.1 k‖ = 1 := by nlinarith [norm_nonneg (v.1 k)]
    have hother : ∀ j : Fin (n + 1), j ≠ k → v.1 j = 0 := by
      have hsum : ∑ j : Fin (n + 1), ‖v.1 j‖ ^ 2 = 1 := by
        have h := sum_bornProb (ComplexProjectiveSpace.mk n v)
        simp_rw [bornProb_mk] at h
        exact h
      have hrest : ∑ j ∈ Finset.univ.erase k, ‖v.1 j‖ ^ 2 = 0 := by
        linarith [Finset.add_sum_erase Finset.univ (fun j ↦ ‖v.1 j‖ ^ 2) (Finset.mem_univ k)]
      intro j hjk
      exact norm_eq_zero.1 (sq_eq_zero_iff.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖v.1 i‖).1
          hrest j (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩)))
    rw [basisState_def, ComplexProjectiveSpace.mk_eq_mk_iff]
    refine ⟨⟨v.1 k, mem_sphere_zero_iff_norm.2 hnorm_k⟩, Subtype.ext (PiLp.ext fun j ↦ ?_)⟩
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, hother j hjk]

@[simp]
theorem orbit_basisState (n : ℕ) (k : Fin (n + 1)) :
    MulAction.orbit (Torus n) (basisState n k) = {basisState n k} := by
  ext q
  rw [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hq ↦ ⟨1, hq ▸ one_smul _ _⟩⟩
  rw [← ht]
  refine eq_basisState_of_bornProb_eq_one ?_
  rw [bornProb_torusSMul, bornProb_basisState]
  simp

/-- Orbit-singleton characterization: `MulAction.orbit (Torus n) p = {basisState n k}` iff
`p = basisState n k`. -/
theorem orbit_singleton_iff_basisState {n : ℕ} (p : ComplexProjectiveSpace n) :
    (∃ k : Fin (n + 1), MulAction.orbit (Torus n) p = {basisState n k}) ↔
      ∃ k : Fin (n + 1), p = basisState n k := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ orbit_basisState n k⟩⟩
  have hp : p ∈ MulAction.orbit (Torus n) p := MulAction.mem_orbit_self p
  rwa [hk, Set.mem_singleton_iff] at hp

private def negOneCircle : Circle := ⟨-1, mem_sphere_zero_iff_norm.2 (by simp)⟩

private lemma negOneCircle_ne_one : negOneCircle ≠ 1 := fun h ↦ by
  have h1 : (-1 : ℂ) = 1 := congrArg Subtype.val h; norm_num at h1

/-- Isotropy characterization: the `Torus n`-stabilizer of `p : ℂPⁿ` is trivial iff all Born
probabilities `bornProb p i` are strictly positive. -/
theorem stabilizer_eq_bot_iff_pos_bornProb {n : ℕ} (p : ComplexProjectiveSpace n) :
    MulAction.stabilizer (Torus n) p = ⊥ ↔ ∀ i : Fin (n + 1), 0 < bornProb p i := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v =>
    simp only [bornProb_mk, sq_pos_iff, norm_ne_zero_iff]
    constructor
    · intro hstab i hvi
      refine Fin.cases (fun hv0 ↦ ?_) (fun j hvj ↦ ?_) i hvi
      · have hn_pos : 0 < n := by
          by_contra hn0
          obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn0
          have hsum := sum_bornProb (ComplexProjectiveSpace.mk 0 v)
          simp_rw [bornProb_mk] at hsum
          simp [hv0] at hsum
        let t : Torus n := fun _ ↦ negOneCircle
        have ht_mem : t ∈ MulAction.stabilizer (Torus n) (ComplexProjectiveSpace.mk n v) := by
          rw [MulAction.mem_stabilizer_iff, torusSMul_mk, ComplexProjectiveSpace.mk_eq_mk_iff]
          refine ⟨negOneCircle, Subtype.ext (PiLp.ext fun k ↦ ?_)⟩
          refine Fin.cases ?_ (fun l ↦ ?_) k
          · change (negOneCircle : ℂ) * v.1 0 = v.1 0; simp [hv0]
          · change (negOneCircle : ℂ) * v.1 l.succ = (t l : ℂ) * v.1 l.succ; simp [t]
        rw [hstab, Subgroup.mem_bot] at ht_mem
        exact negOneCircle_ne_one (congrArg (fun s : Torus n ↦ s ⟨0, hn_pos⟩) ht_mem)
      · let t : Torus n := fun k ↦ if k = j then negOneCircle else 1
        have ht_mem : t ∈ MulAction.stabilizer (Torus n) (ComplexProjectiveSpace.mk n v) := by
          rw [MulAction.mem_stabilizer_iff, torusSMul_mk, ComplexProjectiveSpace.mk_eq_mk_iff]
          refine ⟨1, Subtype.ext (PiLp.ext fun k ↦ ?_)⟩
          refine Fin.cases ?_ (fun l ↦ ?_) k
          · change ((1 : Circle) : ℂ) * v.1 0 = v.1 0; simp
          · by_cases hlj : l = j
            · subst hlj; change ((1 : Circle) : ℂ) * v.1 l.succ = (t l : ℂ) * v.1 l.succ
              simp [t, hvj]
            · change ((1 : Circle) : ℂ) * v.1 l.succ = (t l : ℂ) * v.1 l.succ; simp [t, hlj]
        rw [hstab, Subgroup.mem_bot] at ht_mem
        have htj := congrArg (fun s : Torus n ↦ s j) ht_mem
        simp only [t, ↓reduceIte, torus_one_apply] at htj
        exact negOneCircle_ne_one htj
    · intro hpos
      rw [Subgroup.eq_bot_iff_forall]
      intro t ht
      rw [MulAction.mem_stabilizer_iff, torusSMul_mk, ComplexProjectiveSpace.mk_eq_mk_iff] at ht
      obtain ⟨c, hc⟩ := ht
      have hc0 := congrArg (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
        w.1 0) hc
      have hc1 : (c : ℂ) = 1 := by
        simpa [TauCeti.Sphere.coe_sphere_smul, torusSphere, hpos 0] using hc0
      refine torus_ext fun j ↦ Circle.coe_injective ?_
      have hcj := congrArg (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
        w.1 j.succ) hc
      have htj : (t j : ℂ) = 1 := by
        simpa [TauCeti.Sphere.coe_sphere_smul, torusSphere, hc1, hpos j.succ, eq_comm] using hcj
      exact htj.trans Circle.coe_one.symm

/-- For an interior state `p : ℂPⁿ` (`∀ i, 0 < bornProb p i`), `MulAction.orbit (Torus n) p` is
homeomorphic to `Torus n`. -/
def orbitHomeomorphTorus {n : ℕ} {p : ComplexProjectiveSpace n}
    (hp : ∀ i : Fin (n + 1), 0 < bornProb p i) :
    MulAction.orbit (Torus n) p ≃ₜ Torus n :=
  let toOrb : Torus n → MulAction.orbit (Torus n) p := fun t ↦ ⟨t • p, MulAction.mem_orbit p t⟩
  have hcont : Continuous toOrb := (continuous_id.smul continuous_const).subtype_mk _
  have hbij : Function.Bijective toOrb := by
    refine ⟨fun s t hst ↦ ?_, fun ⟨q, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩
    have hval : s • p = t • p := congrArg Subtype.val hst
    have hsmul : (t⁻¹ * s) • p = p := by
      rw [mul_smul, hval, inv_smul_smul]
    have hmem : t⁻¹ * s ∈ MulAction.stabilizer (Torus n) p := hsmul
    rw [(stabilizer_eq_bot_iff_pos_bornProb p).2 hp, Subgroup.mem_bot] at hmem
    exact (eq_of_inv_mul_eq_one hmem).symm
  (hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toOrb hbij)).symm

/-- Bloch sphere orbit decomposition: every `T¹`-orbit in `ℂP¹` is `{|0⟩}`, `{|1⟩}`, or
homeomorphic to `Circle`. -/
theorem cp1_orbit_pole_or_circle (p : ComplexProjectiveSpace 1) :
    MulAction.orbit (Torus 1) p = {basisState 1 0} ∨
      MulAction.orbit (Torus 1) p = {basisState 1 1} ∨
      Nonempty (MulAction.orbit (Torus 1) p ≃ₜ Circle) := by
  have hsum : bornProb p 0 + bornProb p 1 = 1 := by
    have h := sum_bornProb p; rwa [Fin.sum_univ_two] at h
  by_cases h1 : bornProb p 1 = 0
  · left; have hp0 : p = basisState 1 0 := eq_basisState_of_bornProb_eq_one (by linarith)
    rw [hp0, orbit_basisState]
  · by_cases h0 : bornProb p 0 = 0
    · right; left; have hp1 : p = basisState 1 1 := eq_basisState_of_bornProb_eq_one (by linarith)
      rw [hp1, orbit_basisState]
    · right; right
      have hpos : ∀ i : Fin 2, 0 < bornProb p i := Fin.forall_fin_two.2
        ⟨lt_of_le_of_ne (bornProb_nonneg p 0) (Ne.symm h0),
         lt_of_le_of_ne (bornProb_nonneg p 1) (Ne.symm h1)⟩
      exact ⟨(orbitHomeomorphTorus hpos).trans torusOneMulEquiv⟩

end ToricActionAndOrbits

end Papers.arxiv_2510_01455

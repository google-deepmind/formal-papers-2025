module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Odd-Sphere Equivariant Antipodal Counterexample (`arXiv:2503.00446`, Section 4)

Formalizes the Section 4 counterexample (`main.tex`, lines 495–501) explaining why the Bosio–
Meersseman argument (`[BM06, Lemma 3.4]`, equivariant isotopy to the identity on odd-dimensional
unit spheres `S^{2a-1} ⊂ ℂ^a` for `T^a`) does not carry over literally to real moment-angle
manifolds: for every odd `a`, the antipodal map `w ↦ -w` on `S^{a-1} ⊂ ℝ^a` is a
`(Fin a → ℤˣ)`-equivariant `C^∞` diffeomorphism of topological degree `-1`, hence not homotopic
(nor smoothly or equivariantly isotopic) to the identity.

## Formalization notes

None in the odd-sphere antipodal counterexample.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Metric
open scoped ContDiff Manifold

section OddSphereCounterexample

/-- Coordinate sign-change action of `Fin a → ℤˣ` on `EuclideanSpace ℝ (Fin a)`:
`(ε • w) i = (ε i : ℝ) * w i`. -/
def signSmulEuclidean {a : ℕ} (ε : Fin a → ℤˣ) (w : EuclideanSpace ℝ (Fin a)) :
    EuclideanSpace ℝ (Fin a) :=
  WithLp.toLp 2 fun i ↦ ((ε i : ℤ) : ℝ) * w i

@[simp]
theorem signSmulEuclidean_apply {a : ℕ} (ε : Fin a → ℤˣ) (w : EuclideanSpace ℝ (Fin a))
    (i : Fin a) : signSmulEuclidean ε w i = ((ε i : ℤ) : ℝ) * w i := by
  rfl

theorem norm_signSmulEuclidean {a : ℕ} (ε : Fin a → ℤˣ) (w : EuclideanSpace ℝ (Fin a)) :
    ‖signSmulEuclidean ε w‖ = ‖w‖ := by
  have hsq : ‖signSmulEuclidean ε w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [signSmulEuclidean_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have habs : |((ε i : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    rw [habs, one_mul]
  nlinarith [norm_nonneg (signSmulEuclidean ε w), norm_nonneg w]

/-- Coordinate sign-change action of `Fin a → ℤˣ` on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin a)) 1`. -/
def signSmulSphere {a : ℕ} (ε : Fin a → ℤˣ)
    (w : sphere (0 : EuclideanSpace ℝ (Fin a)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin a)) 1 :=
  ⟨signSmulEuclidean ε w.1, by
    rw [mem_sphere_zero_iff_norm, norm_signSmulEuclidean]
    exact mem_sphere_zero_iff_norm.mp w.2⟩

@[simp]
theorem signSmulSphere_coe {a : ℕ} (ε : Fin a → ℤˣ)
    (w : sphere (0 : EuclideanSpace ℝ (Fin a)) 1) :
    (signSmulSphere ε w : EuclideanSpace ℝ (Fin a)) = signSmulEuclidean ε w.1 := by
  rfl

theorem signSmulSphere_one {a : ℕ} (w : sphere (0 : EuclideanSpace ℝ (Fin a)) 1) :
    signSmulSphere 1 w = w := by
  ext i; simp [signSmulSphere]

theorem signSmulSphere_mul {a : ℕ} (ε η : Fin a → ℤˣ)
    (w : sphere (0 : EuclideanSpace ℝ (Fin a)) 1) :
    signSmulSphere (ε * η) w = signSmulSphere ε (signSmulSphere η w) := by
  ext i; simp [signSmulSphere, mul_assoc]

/-- The antipodal map `w ↦ -w` on the unit sphere `S^{a-1}` (`0 < a`) as a `C^∞` diffeomorphism. -/
def sphereAntipodalDiffeomorph (a : ℕ) (ha : 0 < a) :
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin a)) = (a - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    sphere (0 : EuclideanSpace ℝ (Fin a)) 1 ≃ₘ^∞⟮𝓡 (a - 1), 𝓡 (a - 1)⟯
      sphere (0 : EuclideanSpace ℝ (Fin a)) 1 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin a)) = (a - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  exact
    { toFun := fun w ↦ -w
      invFun := fun w ↦ -w
      left_inv := neg_neg
      right_inv := neg_neg
      contMDiff_toFun := contMDiff_neg_sphere
      contMDiff_invFun := contMDiff_neg_sphere }

@[simp]
theorem sphereAntipodalDiffeomorph_apply (a : ℕ) (ha : 0 < a)
    (w : sphere (0 : EuclideanSpace ℝ (Fin a)) 1) :
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin a)) = (a - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    sphereAntipodalDiffeomorph a ha w = -w := by
  rfl

/-- The antipodal map on `S^{a-1}` commutes with the coordinate sign-change action of
`Fin a → ℤˣ`. -/
theorem sphereAntipodal_signEquivariant {a : ℕ} (ε : Fin a → ℤˣ)
    (w : sphere (0 : EuclideanSpace ℝ (Fin a)) 1) :
    -(signSmulSphere ε w) = signSmulSphere ε (-w) := by
  ext i; simp [signSmulSphere]

/-- Nontriviality of `EuclideanSpace ℝ (Fin a)` when `a` is odd. -/
theorem nontrivial_euclideanSpace_of_odd {a : ℕ} (ha : Odd a) :
    Nontrivial (EuclideanSpace ℝ (Fin a)) := by
  have ha_pos : 0 < a := by rcases ha with ⟨k, rfl⟩; omega
  exact ⟨⟨0, EuclideanSpace.single ⟨0, ha_pos⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin a) ↦ v ⟨0, ha_pos⟩) h
    simp at h0⟩⟩

/-- For odd `a`, the antipodal map on `S^{a-1} ⊂ ℝ^a` has topological degree `-1`. -/
theorem sphereDegree_sphereAntipodal_odd {a : ℕ} (ha : Odd a) :
    let : Nontrivial (EuclideanSpace ℝ (Fin a)) := nontrivial_euclideanSpace_of_odd ha
    (ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin a))).sphereDegree = -1 := by
  dsimp only
  exact (@ContinuousMap.sphereDegree_sphereAntipodal _ _ _ _
    (nontrivial_euclideanSpace_of_odd ha)).trans (by
      rw [finrank_euclideanSpace_fin]
      exact ha.neg_one_pow)

/-- For odd `a`, the antipodal map on `S^{a-1} ⊂ ℝ^a` is not homotopic to the identity map, hence
cannot be smoothly or `(Fin a → ℤˣ)`-equivariantly isotopic to the identity. -/
theorem not_homotopic_sphereAntipodal_id_odd {a : ℕ} (ha : Odd a) :
    let : Nontrivial (EuclideanSpace ℝ (Fin a)) := nontrivial_euclideanSpace_of_odd ha
    ¬ (ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin a))).Homotopic
      (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin a)) 1)) := by
  let : Nontrivial (EuclideanSpace ℝ (Fin a)) := nontrivial_euclideanSpace_of_odd ha
  rw [ContinuousMap.homotopic_sphereAntipodal_id_iff, finrank_euclideanSpace_fin]
  exact Nat.not_even_iff_odd.mpr ha

/-- For odd `a`, the antipodal map on `S^{a-1} ⊂ ℝ^a` is a `(Fin a → ℤˣ)`-equivariant `C^∞`
diffeomorphism of degree `-1` which is not homotopic (hence not smoothly or equivariantly
isotopic) to the identity. -/
theorem oddSphere_antipodal_counterexample {a : ℕ} (ha : Odd a) :
    let : Nontrivial (EuclideanSpace ℝ (Fin a)) := nontrivial_euclideanSpace_of_odd ha
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin a)) = (a - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; rcases ha with ⟨k, rfl⟩; omega⟩
    (∀ (ε : Fin a → ℤˣ) (w : sphere (0 : EuclideanSpace ℝ (Fin a)) 1),
      sphereAntipodalDiffeomorph a ha.pos (signSmulSphere ε w) =
        signSmulSphere ε (sphereAntipodalDiffeomorph a ha.pos w)) ∧
    (ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin a))).sphereDegree = -1 ∧
    ¬ (ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin a))).Homotopic
      (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin a)) 1)) :=
  ⟨fun ε w ↦ sphereAntipodal_signEquivariant ε w, sphereDegree_sphereAntipodal_odd ha,
    not_homotopic_sphereAntipodal_id_odd ha⟩

end OddSphereCounterexample

end Papers.arxiv_2503_00446

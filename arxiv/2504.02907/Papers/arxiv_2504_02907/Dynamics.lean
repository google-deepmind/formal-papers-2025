module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Thomas, "Circular Isoptics in
   Flatland", arXiv:2504.02907, https://arxiv.org/abs/2504.02907. Original paper copyright (c)
   2025 Alexander Thomas, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2504_02907.SupportChord
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Constant-Angle Circle Dynamics and Disk Rigidity

Dynamical system formulation and disk-rigidity theorems for Alexander Thomas, *Circular isoptics in
Flatland* (`arXiv:2504.02907v1`), Section 2:

- **Constant-angle rebound dynamical system**: `ConstantAngleState`, `constantAngleStep α`, and the
  support-line state map `tangentChordState`, modeling a point $P_k = r e(\phi_k)$ on the circle
  $C = \partial B(0, r)$ together with the inward chord-radius angle $\beta_k$ of the tangent ray
  $t_k$, mapped via $(\phi_k, \beta_k) \mapsto (\phi_k + \pi - 2\beta_k, \alpha - \beta_k)$.
- **Observation 2.1**: the angle sequence $(\beta_k)$ satisfies
  $\beta_k + \beta_{k+1} = \alpha$ and is $2$-periodic ($\beta_{k+2} = \beta_k$), so the signed
  distance $r \sin(\beta_k)$ from the center $O$ to the tangent line $P_k P_{k+1}$ is $2$-periodic.
- **Observation 2.2**: the second iterate $T^2$ acts on points of $C$ as a rotation around $O$ by
  angle $2\alpha$ (clockwise by $2\alpha$, i.e., `planarRotation (-2 * α)`).
- **Proposition 2.3**: if $\alpha / \pi$ is irrational, every compact convex body $S$ with circular
  isoptic $C$ of angle $\alpha$ is a disk.
- **Proposition 2.4**: if $\alpha = \frac{p}{q} \pi$ with $\gcd(p, q) = 1$, $0 < p < q$, and
  $q - p$ even, every compact convex body $S$ with circular isoptic $C$ of angle $\alpha$ is a
  disk.

## Main declarations

- `Papers.arxiv_2504_02907.ConstantAngleState`, `Papers.arxiv_2504_02907.constantAngleStep`,
  `Papers.arxiv_2504_02907.tangentChordState`,
  `Papers.arxiv_2504_02907.iterate_tangentChordState`: state, step map, and support-chord orbit
  conjugacy of the constant-angle rebound dynamical system on a circle.
- `Papers.arxiv_2504_02907.chordAngle_iterate_add_two`,
  `Papers.arxiv_2504_02907.chordDistance_iterate_add_two`: $2$-periodicity of the chord angle and
  chord-to-center distance (Observation 2.1).
- `Papers.arxiv_2504_02907.point_iterate_two`: $T^2$ is a rotation around the center by angle
  $2\alpha$ (Observation 2.2).
- `Papers.arxiv_2504_02907.isCircularIsoptic_imp_isDisk_of_irrational`: rigidity for irrational
  multiples of $\pi$ (Proposition 2.3).
- `Papers.arxiv_2504_02907.isCircularIsoptic_imp_isDisk_of_even_sub`: rigidity for rational
  angles $\frac{p}{q}\pi$ with $q - p$ even (Proposition 2.4).

## Source correspondence

Source: `Circular-isoptics-final.tex` (`arXiv:2504.02907v1`).

- Section 2 (`\section{Dynamical viewpoint}`, lines 231–415): `ConstantAngleState`,
  `constantAngleStep`, `tangentChordState`, `iterate_tangentChordState`,
  `chordAngle_iterate_add_two`, `point_iterate_two`,
  `isCircularIsoptic_imp_isDisk_of_irrational`, `isCircularIsoptic_imp_isDisk_of_even_sub`.
-/

public section

open Set Real
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2504_02907

/-! ### Constant-angle rebound dynamical system on a circle -/

/-- State of the constant-angle rebound dynamical system on a circle centered at the origin,
recorded by the polar angle `posAngle` of the boundary point $P_k = r e(\phi_k)$ and the inward
chord-radius angle `chordAngle` $\beta_k$ between the tangent chord $P_k P_{k+1}$ and $P_k O$. -/
@[ext]
structure ConstantAngleState where
  /-- Polar angle $\phi_k \in \mathbb{R}$ of the circle point $P_k = r e(\phi_k)$. -/
  posAngle : ℝ
  /-- Inward angle $\beta_k \in \mathbb{R}$ between the chord $P_k P_{k+1}$ and the radius
  $P_k O$. -/
  chordAngle : ℝ

namespace ConstantAngleState

/-- The boundary point $P_k = r e(\phi_k)$ on the circle of radius `r` centered at the origin. -/
noncomputable def point (r : ℝ) (s : ConstantAngleState) : Plane :=
  r • ConvexBody.planarUnitVec s.posAngle

/-- Definitional unfolding of `point`. -/
theorem point_def (r : ℝ) (s : ConstantAngleState) :
    s.point r = r • ConvexBody.planarUnitVec s.posAngle := by rfl

/-- Unit tangent direction $t_k = e(\phi_k + \pi - \beta_k)$ along the chord $P_k P_{k+1}$. -/
noncomputable def chordDirection (s : ConstantAngleState) : Plane :=
  ConvexBody.planarUnitVec (s.posAngle + Real.pi - s.chordAngle)

/-- Outward unit normal angle $\psi_k = \phi_k + \pi / 2 - \beta_k$ of the chord $P_k P_{k+1}$. -/
noncomputable def normalAngle (s : ConstantAngleState) : ℝ :=
  s.posAngle + Real.pi / 2 - s.chordAngle

/-- Definitional unfolding of `normalAngle`. -/
theorem normalAngle_def (s : ConstantAngleState) :
    s.normalAngle = s.posAngle + Real.pi / 2 - s.chordAngle := by rfl

/-- Signed distance $r \sin(\beta_k)$ from the origin to the chord line $P_k P_{k+1}$. -/
noncomputable def chordDistance (r : ℝ) (s : ConstantAngleState) : ℝ :=
  r * Real.sin s.chordAngle

/-- Definitional unfolding of `chordDistance`. -/
theorem chordDistance_def (r : ℝ) (s : ConstantAngleState) :
    s.chordDistance r = r * Real.sin s.chordAngle := by rfl

/-- The point `s.point r` lies on `Metric.sphere 0 r` whenever `0 ≤ r`. -/
theorem point_mem_sphere {r : ℝ} (hr : 0 ≤ r) (s : ConstantAngleState) :
    s.point r ∈ Metric.sphere (0 : Plane) r := by
  rw [point_def r s, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr,
    ConvexBody.norm_planarUnitVec, mul_one]

/-- The chord direction has Euclidean norm `1`. -/
theorem norm_chordDirection (s : ConstantAngleState) : ‖s.chordDirection‖ = 1 := by
  dsimp [chordDirection]
  exact ConvexBody.norm_planarUnitVec (s.posAngle + Real.pi - s.chordAngle)

/-- The inner product of `s.chordDirection` with the inward radial vector
`-planarUnitVec s.posAngle` is `cos s.chordAngle`. -/
theorem inner_chordDirection_inward_radial (s : ConstantAngleState) :
    inner ℝ s.chordDirection (-ConvexBody.planarUnitVec s.posAngle) = Real.cos s.chordAngle := by
  rw [chordDirection, inner_neg_right, ConvexBody.inner_planarUnitVec_planarUnitVec,
    show s.posAngle + Real.pi - s.chordAngle - s.posAngle = Real.pi - s.chordAngle by ring,
    Real.cos_pi_sub, neg_neg]

end ConstantAngleState

/-- One step $T_\alpha : (P_k, \beta_k) \mapsto (P_{k+1}, \beta_{k+1})$ of the constant-angle
rebound dynamical system with rebound angle `α`. -/
noncomputable def constantAngleStep (α : ℝ) (s : ConstantAngleState) : ConstantAngleState where
  posAngle := s.posAngle + Real.pi - 2 * s.chordAngle
  chordAngle := α - s.chordAngle

/-- Definitional unfolding of `constantAngleStep`. -/
theorem constantAngleStep_def (α : ℝ) (s : ConstantAngleState) :
    constantAngleStep α s =
      ⟨s.posAngle + Real.pi - 2 * s.chordAngle, α - s.chordAngle⟩ := by rfl

/-- The next circle point $P_{k+1}$ lies along the chord ray from $P_k$ in direction
`s.chordDirection` at signed distance $2 r \cos(\beta_k)$. -/
theorem point_constantAngleStep_sub_point (r α : ℝ) (s : ConstantAngleState) :
    (constantAngleStep α s).point r - s.point r =
      (2 * r * Real.cos s.chordAngle) • s.chordDirection := by
  rw [ConstantAngleState.point_def, ConstantAngleState.point_def, constantAngleStep_def,
    ConstantAngleState.chordDirection]
  apply plane_eq_of_coords
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      ConvexBody.planarUnitVec_zero_coord,
      show s.posAngle + Real.pi - 2 * s.chordAngle =
        (s.posAngle - 2 * s.chordAngle) + Real.pi by ring,
      show s.posAngle + Real.pi - s.chordAngle =
        (s.posAngle - s.chordAngle) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_sub]
    have h1 : Real.cos (2 * s.chordAngle) = 2 * Real.cos s.chordAngle ^ 2 - 1 :=
      Real.cos_two_mul s.chordAngle
    have h2 : Real.sin (2 * s.chordAngle) = 2 * Real.sin s.chordAngle * Real.cos s.chordAngle :=
      Real.sin_two_mul s.chordAngle
    rw [h1, h2]
    ring
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      ConvexBody.planarUnitVec_one_coord,
      show s.posAngle + Real.pi - 2 * s.chordAngle =
        (s.posAngle - 2 * s.chordAngle) + Real.pi by ring,
      show s.posAngle + Real.pi - s.chordAngle =
        (s.posAngle - s.chordAngle) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_sub]
    have h1 : Real.cos (2 * s.chordAngle) = 2 * Real.cos s.chordAngle ^ 2 - 1 :=
      Real.cos_two_mul s.chordAngle
    have h2 : Real.sin (2 * s.chordAngle) = 2 * Real.sin s.chordAngle * Real.cos s.chordAngle :=
      Real.sin_two_mul s.chordAngle
    rw [h1, h2]
    ring

/-- Outward normal angle of `constantAngleStep α s` equals `s.normalAngle + π - α`. -/
@[simp]
theorem ConstantAngleState.normalAngle_constantAngleStep (α : ℝ) (s : ConstantAngleState) :
    (constantAngleStep α s).normalAngle = s.normalAngle + Real.pi - α := by
  rw [ConstantAngleState.normalAngle_def, constantAngleStep_def α s,
    ConstantAngleState.normalAngle_def s]
  dsimp
  ring

/-- The outward unit normal to the chord advances by angle $\pi - \alpha$ at each step of
`constantAngleStep α`. -/
theorem planarUnitVec_normalAngle_constantAngleStep (α : ℝ) (s : ConstantAngleState) :
    ConvexBody.planarUnitVec (constantAngleStep α s).normalAngle =
      ConvexBody.planarUnitVec (s.normalAngle + Real.pi - α) := by
  rw [ConstantAngleState.normalAngle_constantAngleStep α s]

/-! ### Periodicity and second-iterate rotation -/

/-- The sum of two consecutive chord-radius angles equals `α`. -/
theorem chordAngle_constantAngleStep_add (α : ℝ) (s : ConstantAngleState) :
    (constantAngleStep α s).chordAngle + s.chordAngle = α := by
  rw [constantAngleStep_def α s]
  dsimp
  ring

/-- Second iterate of `constantAngleStep α` in coordinates. -/
theorem iterate_two_constantAngleStep (α : ℝ) (s : ConstantAngleState) :
    (constantAngleStep α)^[2] s = ⟨s.posAngle + 2 * Real.pi - 2 * α, s.chordAngle⟩ := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    constantAngleStep_def α s, constantAngleStep_def]
  ext <;> dsimp <;> ring

/-- The chord-angle sequence $(\beta_k)$ is $2$-periodic, i.e., $\beta_{k+2} = \beta_k$ for all
$k \ge 0$. -/
theorem chordAngle_iterate_add_two (α : ℝ) (s : ConstantAngleState) (k : ℕ) :
    ((constantAngleStep α)^[k + 2] s).chordAngle = ((constantAngleStep α)^[k] s).chordAngle := by
  rw [add_comm k 2, Function.iterate_add_apply,
    iterate_two_constantAngleStep α ((constantAngleStep α)^[k] s)]

/-- Explicit parity formula for iterates of the chord-radius angle under `constantAngleStep α`. -/
theorem chordAngle_iterate_even_odd (α : ℝ) (s : ConstantAngleState) (m : ℕ) :
    (Even m → ((constantAngleStep α)^[m] s).chordAngle = s.chordAngle) ∧
    (Odd m → ((constantAngleStep α)^[m] s).chordAngle = α - s.chordAngle) := by
  have hev : ∀ k : ℕ, ((constantAngleStep α)^[k + k] s).chordAngle = s.chordAngle := fun k ↦ by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + (n + 1) = (n + n) + 2 by omega, chordAngle_iterate_add_two, ih]
  have hod : ∀ k : ℕ, ((constantAngleStep α)^[2 * k + 1] s).chordAngle = α - s.chordAngle :=
    fun k ↦ by
      induction k with
      | zero => simp [constantAngleStep_def]
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, chordAngle_iterate_add_two, ih]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ hev k, fun ⟨k, hk⟩ ↦ hk ▸ hod k⟩

/-- The signed distance $r \sin(\beta_k)$ from the origin to the chord line $P_k P_{k+1}$ is
$2$-periodic. -/
theorem chordDistance_iterate_add_two (r α : ℝ) (s : ConstantAngleState) (k : ℕ) :
    ((constantAngleStep α)^[k + 2] s).chordDistance r =
      ((constantAngleStep α)^[k] s).chordDistance r := by
  simp only [ConstantAngleState.chordDistance, chordAngle_iterate_add_two]

/-- The second iterate of `constantAngleStep α` acts on circle points as a clockwise rotation
around the origin by angle $2\alpha$, i.e., `planarRotation (-2 * α)`. -/
theorem point_iterate_two (r α : ℝ) (s : ConstantAngleState) :
    ((constantAngleStep α)^[2] s).point r = planarRotation (-2 * α) (s.point r) := by
  rw [iterate_two_constantAngleStep, ConstantAngleState.point_def, ConstantAngleState.point_def,
    map_smul, planarRotation_planarUnitVec]
  congr 1
  dsimp only
  rw [show s.posAngle + -2 * α = s.posAngle - 2 * α by ring,
    show s.posAngle + 2 * Real.pi - 2 * α = (s.posAngle - 2 * α) + 2 * Real.pi by ring,
    ConvexBody.planarUnitVec_add_two_pi]

/-! ### Support-chord semi-conjugacy and orbit invariance for circular isoptics -/

/-- The constant-angle dynamical state associated to the supporting line of `S` with outward unit
normal `planarUnitVec ψ` on `Metric.sphere 0 r`. -/
noncomputable def tangentChordState (S : ConvexBody Plane) (r ψ : ℝ) : ConstantAngleState where
  posAngle := ψ - Real.pi / 2 + chordAngle S r ψ
  chordAngle := chordAngle S r ψ

/-- Definitional unfolding of `tangentChordState`. -/
theorem tangentChordState_def (S : ConvexBody Plane) (r ψ : ℝ) :
    tangentChordState S r ψ = ⟨ψ - Real.pi / 2 + chordAngle S r ψ, chordAngle S r ψ⟩ := (rfl)

/-- Outward normal angle of `tangentChordState S r ψ` equals `ψ`. -/
@[simp]
theorem normalAngle_tangentChordState (S : ConvexBody Plane) (r ψ : ℝ) :
    (tangentChordState S r ψ).normalAngle = ψ := by
  dsimp [ConstantAngleState.normalAngle, tangentChordState]
  ring

/-- When `IsCircularIsoptic S 0 r α` (`0 < α < π`), one step of `constantAngleStep α` shifts the
normal angle of `tangentChordState S r ψ` by `π - α`. -/
theorem constantAngleStep_tangentChordState {S : ConvexBody Plane} {r α : ℝ}
    (hiso : IsCircularIsoptic S 0 r α) (hα0 : 0 < α) (hαpi : α < Real.pi) (ψ : ℝ) :
    constantAngleStep α (tangentChordState S r ψ) =
      tangentChordState S r (ψ + Real.pi - α) := by
  have hsum := chordAngle_add_chordAngle_sub_eq hiso hα0 hαpi ψ
  ext <;> dsimp [constantAngleStep, tangentChordState] <;> linarith

/-- Iterating `constantAngleStep α` on `tangentChordState S r ψ` shifts the normal angle by
`k * (π - α)` while remaining tangent to `S` at every step `k`. -/
theorem iterate_tangentChordState {S : ConvexBody Plane} {r α : ℝ}
    (hiso : IsCircularIsoptic S 0 r α) (hα0 : 0 < α) (hαpi : α < Real.pi) (ψ : ℝ) (k : ℕ) :
    (constantAngleStep α)^[k] (tangentChordState S r ψ) =
      tangentChordState S r (ψ + (k : ℝ) * (Real.pi - α)) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, constantAngleStep_tangentChordState hiso hα0 hαpi]
    congr 1
    push_cast; ring

/-- Every iterate `(constantAngleStep α)^[k] (tangentChordState S r ψ)` defines a supporting line
of `S` at signed distance `chordDistance r` from the origin. -/
theorem innerSupportFun_iterate_tangentChordState {S : ConvexBody Plane} {r α : ℝ}
    (hiso : IsCircularIsoptic S 0 r α) (hα0 : 0 < α) (hαpi : α < Real.pi) (ψ : ℝ) (k : ℕ) :
    S.innerSupportFun
        (ConvexBody.planarUnitVec
          ((constantAngleStep α)^[k] (tangentChordState S r ψ)).normalAngle) =
      ((constantAngleStep α)^[k] (tangentChordState S r ψ)).chordDistance r := by
  have hiso' := hiso
  rw [isCircularIsoptic_def] at hiso'
  rcases hiso' with ⟨hr, hsub, _⟩
  rw [iterate_tangentChordState hiso hα0 hαpi ψ k, normalAngle_tangentChordState,
    innerSupportFun_eq_mul_sin_chordAngle hr hsub, ConstantAngleState.chordDistance_def]
  rfl

private lemma chordAngle_add_two_pi_sub_two_mul {S : ConvexBody Plane} {r α : ℝ}
    (hiso : IsCircularIsoptic S 0 r α) (hα0 : 0 < α) (hαpi : α < Real.pi) (ψ : ℝ) :
    chordAngle S r (ψ + (2 * Real.pi - 2 * α)) = chordAngle S r ψ := by
  have hiter := congr_arg ConstantAngleState.chordAngle
    (iterate_tangentChordState hiso hα0 hαpi ψ 2)
  have hper := chordAngle_iterate_add_two α (tangentChordState S r ψ) 0
  rw [zero_add, hiter] at hper
  dsimp [tangentChordState] at hper
  rwa [show ψ + 2 * (Real.pi - α) = ψ + (2 * Real.pi - 2 * α) by ring] at hper

private lemma chordAngle_add_int_mul_two_pi {S : ConvexBody Plane} {r : ℝ}
    (ψ : ℝ) (n : ℤ) :
    chordAngle S r (ψ + n * (2 * Real.pi)) = chordAngle S r ψ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc,
      chordAngle_periodic S r, ih]
  | pred k ih =>
    have hstep := chordAngle_periodic S r (ψ + ((-k : ℤ) - 1) * (2 * Real.pi))
    have heq : ψ + ((-k : ℤ) - 1) * (2 * Real.pi) + 2 * Real.pi =
        ψ + (-k : ℤ) * (2 * Real.pi) := by ring
    rw [heq, ih] at hstep
    rw [Int.cast_sub, Int.cast_one, ← hstep]

private lemma chordAngle_add_nat_mul_pi_sub {S : ConvexBody Plane} {r α : ℝ}
    (hiso : IsCircularIsoptic S 0 r α) (hα0 : 0 < α) (hαpi : α < Real.pi) (ψ : ℝ) (m : ℕ) :
    (Even m → chordAngle S r (ψ + m * (Real.pi - α)) = chordAngle S r ψ) ∧
    (Odd m → chordAngle S r (ψ + m * (Real.pi - α)) = α - chordAngle S r ψ) := by
  have hiter := congr_arg ConstantAngleState.chordAngle
    (iterate_tangentChordState hiso hα0 hαpi ψ m)
  have hpar := chordAngle_iterate_even_odd α (tangentChordState S r ψ) m
  rw [hiter] at hpar
  exact hpar

/-! ### Disk rigidity for irrational and even-parity rational angles -/

/-- If $\alpha \in (0, \pi)$ is an irrational multiple of $\pi$, then any compact convex body $S$
having circular isoptic `Metric.sphere O r` of angle $\alpha$ is a disk. -/
theorem isCircularIsoptic_imp_isDisk_of_irrational {S : ConvexBody Plane} {O : Plane} {r α : ℝ}
    (hiso : IsCircularIsoptic S O r α) (hα0 : 0 < α) (hαpi : α < Real.pi)
    (hirr : Irrational (α / Real.pi)) :
    IsDisk S := by
  set S₀ := (-O) +ᵥ S
  have hiso₀ : IsCircularIsoptic S₀ 0 r α := hiso.translate_origin
  have hiso₀' := hiso₀
  rw [isCircularIsoptic_def] at hiso₀'
  rcases hiso₀' with ⟨hr, hsub, _⟩
  set a : ℝ := 2 * Real.pi - 2 * α
  set b : ℝ := 2 * Real.pi
  have hirr_ab : Irrational (a / b) := by
    have hdiv : a / b = 1 - α / Real.pi := by
      dsimp [a, b]
      field_simp [Real.pi_ne_zero]
    rw [hdiv]
    intro ⟨q, hq⟩
    exact hirr ⟨1 - q, by push_cast; linarith⟩
  have hdense : Dense (AddSubgroup.closure ({a, b} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr hirr_ab
  have hinv_closure : ∀ g ∈ AddSubgroup.closure ({a, b} : Set ℝ),
      ∀ ψ : ℝ, chordAngle S₀ r (ψ + g) = chordAngle S₀ r ψ := by
    intro g hg
    induction hg using AddSubgroup.closure_induction with
    | mem x hx =>
      intro ψ
      rcases hx with rfl | rfl
      · exact chordAngle_add_two_pi_sub_two_mul hiso₀ hα0 hαpi ψ
      · exact chordAngle_periodic S₀ r ψ
    | zero =>
      intro ψ; simp
    | add x y _ _ ihx ihy =>
      intro ψ
      rw [← add_assoc, ihy, ihx]
    | neg x _ ihx =>
      intro ψ
      have h := ihx (ψ - x)
      rw [sub_add_cancel] at h
      exact h.symm
  have hconst : ∀ ψ : ℝ, chordAngle S₀ r ψ = chordAngle S₀ r 0 := by
    intro ψ
    have hsub_closed : closure (AddSubgroup.closure ({a, b} : Set ℝ) : Set ℝ) ⊆
        {g : ℝ | chordAngle S₀ r (0 + g) = chordAngle S₀ r 0} :=
      closure_minimal (fun g hg ↦ hinv_closure g hg 0)
        (isClosed_eq ((continuous_chordAngle S₀ r).comp (continuous_const.add continuous_id))
          continuous_const)
    simpa using hsub_closed (hdense ψ)
  have hhalf : chordAngle S₀ r 0 = α / 2 := by
    have hsum := chordAngle_add_chordAngle_sub_eq hiso₀ hα0 hαpi 0
    rw [hconst (0 + Real.pi - α)] at hsum
    linarith
  have hsupp_const : ∀ ψ : ℝ,
      S₀.innerSupportFun (ConvexBody.planarUnitVec ψ) = r * Real.sin (α / 2) := by
    intro ψ
    rw [innerSupportFun_eq_mul_sin_chordAngle hr hsub ψ, hconst ψ, hhalf]
  have hρ_nn : 0 ≤ r * Real.sin (α / 2) :=
    mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hS₀_set : (S₀ : Set Plane) = Metric.closedBall (0 : Plane) (r * Real.sin (α / 2)) :=
    eq_closedBall_of_innerSupportFun_eq hρ_nn fun ψ ↦ by
      rw [inner_zero_left, zero_add]
      exact hsupp_const ψ
  rw [isDisk_def]
  refine ⟨O, r * Real.sin (α / 2), hρ_nn, ?_⟩
  ext x
  have hx0 : -O + x ∈ (S₀ : Set Plane) ↔ x ∈ (S : Set Plane) := by
    change -O + x ∈ (-O) +ᵥ S ↔ x ∈ S
    rw [ConvexBody.mem_vadd, neg_neg, add_neg_cancel_left]
  rw [← hx0, hS₀_set, Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right,
    dist_eq_norm, show -O + x = x - O by abel]

/-- If $\alpha = \frac{p}{q} \pi$ with coprime natural numbers $0 < p < q$ and $q - p$ even, then
any compact convex body $S$ having circular isoptic `Metric.sphere O r` of angle $\alpha$ is a
disk. -/
theorem isCircularIsoptic_imp_isDisk_of_even_sub {S : ConvexBody Plane} {O : Plane} {r α : ℝ}
    (hiso : IsCircularIsoptic S O r α) (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (hcop : Nat.Coprime p q) (heven : Even (q - p)) (hα : α = (p : ℝ) / (q : ℝ) * Real.pi) :
    IsDisk S := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα0 : 0 < α := by
    rw [hα]
    exact mul_pos (div_pos (Nat.cast_pos.mpr hp) hq_pos) Real.pi_pos
  have hαpi : α < Real.pi := by
    rw [hα]
    have hpq_real : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
    calc (p : ℝ) / (q : ℝ) * Real.pi < 1 * Real.pi :=
          mul_lt_mul_of_pos_right ((div_lt_one hq_pos).mpr hpq_real) Real.pi_pos
      _ = Real.pi := one_mul _
  have hq_odd : Odd q := by
    by_contra hnot_odd
    rw [Nat.not_odd_iff_even] at hnot_odd
    rcases heven with ⟨k, hk⟩
    rcases hnot_odd with ⟨m, hm⟩
    have hp_even : Even p := ⟨m - k, by omega⟩
    have h2 : 2 ∣ Nat.gcd p q := Nat.dvd_gcd (even_iff_two_dvd.mp hp_even)
      (even_iff_two_dvd.mp ⟨m, hm⟩)
    rw [hcop.gcd_eq_one] at h2
    omega
  set S₀ := (-O) +ᵥ S
  have hiso₀ : IsCircularIsoptic S₀ 0 r α := hiso.translate_origin
  have hiso₀' := hiso₀
  rw [isCircularIsoptic_def] at hiso₀'
  rcases hiso₀' with ⟨hr, hsub, _⟩
  rcases heven with ⟨k, hk⟩
  have hdiff_real : (q : ℝ) - (p : ℝ) = 2 * (k : ℝ) := by
    have hnat : q = p + 2 * k := by omega
    exact_mod_cast (show (q : ℤ) - (p : ℤ) = 2 * (k : ℤ) by omega)
  have hhalf : ∀ ψ : ℝ, chordAngle S₀ r ψ = α / 2 := by
    intro ψ
    have h1 := (chordAngle_add_nat_mul_pi_sub hiso₀ hα0 hαpi ψ q).2 hq_odd
    have hshift : ψ + (q : ℝ) * (Real.pi - α) = ψ + (k : ℤ) * (2 * Real.pi) := by
      have hqα : (q : ℝ) * α = (p : ℝ) * Real.pi := by
        rw [hα]
        field_simp [hq_pos.ne']
      calc ψ + (q : ℝ) * (Real.pi - α)
          = ψ + ((q : ℝ) * Real.pi - (q : ℝ) * α) := by ring
        _ = ψ + ((q : ℝ) - (p : ℝ)) * Real.pi := by rw [hqα]; ring
        _ = ψ + (k : ℤ) * (2 * Real.pi) := by rw [hdiff_real]; push_cast; ring
    rw [hshift, chordAngle_add_int_mul_two_pi] at h1
    linarith
  have hsupp_const : ∀ ψ : ℝ,
      S₀.innerSupportFun (ConvexBody.planarUnitVec ψ) = r * Real.sin (α / 2) := by
    intro ψ
    rw [innerSupportFun_eq_mul_sin_chordAngle hr hsub ψ, hhalf ψ]
  have hρ_nn : 0 ≤ r * Real.sin (α / 2) :=
    mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hS₀_set : (S₀ : Set Plane) = Metric.closedBall (0 : Plane) (r * Real.sin (α / 2)) :=
    eq_closedBall_of_innerSupportFun_eq hρ_nn fun ψ ↦ by
      rw [inner_zero_left, zero_add]
      exact hsupp_const ψ
  rw [isDisk_def]
  refine ⟨O, r * Real.sin (α / 2), hρ_nn, ?_⟩
  ext x
  have hx0 : -O + x ∈ (S₀ : Set Plane) ↔ x ∈ (S : Set Plane) := by
    change -O + x ∈ (-O) +ᵥ S ↔ x ∈ S
    rw [ConvexBody.mem_vadd, neg_neg, add_neg_cancel_left]
  rw [← hx0, hS₀_set, Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right,
    dist_eq_norm, show -O + x = x - O by abel]

end Papers.arxiv_2504_02907

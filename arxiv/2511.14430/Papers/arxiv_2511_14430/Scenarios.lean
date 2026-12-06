module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishan Saxena, Bernd Westphal, Martin
   Fränzle, "Abstract Scene Graphs: Formalizing and Monitoring Spatial Properties of Automated
   Driving Functions", arXiv:2511.14430v1, https://arxiv.org/abs/2511.14430, DOI:
   https://doi.org/10.4204/EPTCS.436.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_14430.SceneGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Spatial Property Scenarios over Euclidean $\mathbb{R}^2$

This module formalizes the automotive multi-sorted Object Model over Euclidean plane geometry
`EuclideanSpace ℝ (Fin 2)` and the two NHTSA pre-crash spatial property case studies (parallel
parking exit and static obstacle avoidance on a two-lane urban road with oncoming traffic) as
phase-indexed Abstract Scene Graphs under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_14430.citySpeedLimitKmh`, `Papers.arxiv_2511_14430.AutoClass`,
  `Papers.arxiv_2511_14430.AutoBasic`, `Papers.arxiv_2511_14430.AutoAttr`,
  `Papers.arxiv_2511_14430.AutoRel`, `Papers.arxiv_2511_14430.automotiveLang`,
  `Papers.arxiv_2511_14430.automotiveOM`, `Papers.arxiv_2511_14430.automotiveInterp`:
  automotive Object Model and semantic interpretation over `EuclideanSpace ℝ (Fin 2)` positions,
  real kinematics, Euclidean pairwise `Metric.dist`, and 2D infrastructure footprint sets.
- `Papers.arxiv_2511_14430.rectRegion`, `Papers.arxiv_2511_14430.horizontalStripRegion`,
  `Papers.arxiv_2511_14430.interior_horizontalStripRegion`,
  `Papers.arxiv_2511_14430.disjoint_interior_adjacent_strips`: 2D Euclidean footprints for
  parallel parking bays, lanes, and roads, with exact topological interior characterization.
- `Papers.arxiv_2511_14430.p1Phase1ASG`, `Papers.arxiv_2511_14430.p1Phase2ASG`,
  `Papers.arxiv_2511_14430.p1Phase3ASG`, `Papers.arxiv_2511_14430.p1Trajectory`,
  `Papers.arxiv_2511_14430.p1_trajectory_satisfies_all_phases`,
  `Papers.arxiv_2511_14430.p1Phase1_and_p1Phase2_exclusive`,
  `Papers.arxiv_2511_14430.not_satisfies_p1Phase2_unsafeGap`,
  `Papers.arxiv_2511_14430.not_satisfies_p1Phase2_unsafeSpeed`: three-phase parallel parking-exit
  Abstract Scene Graphs, graph automorphism rigidity, concrete Euclidean $\mathbb{R}^2$ trajectory
  non-vacuity, phase exclusivity, and safety rejection of unsafe distance or excessive speed.
- `Papers.arxiv_2511_14430.p2Phase1ASG`, `Papers.arxiv_2511_14430.p2Phase2ASG`,
  `Papers.arxiv_2511_14430.p2Phase3ASG`, `Papers.arxiv_2511_14430.p2Phase4ASG`,
  `Papers.arxiv_2511_14430.p2Phase5ASG`, `Papers.arxiv_2511_14430.p2Maneuver`,
  `Papers.arxiv_2511_14430.p2_maneuver_satisfies_all_phases`,
  `Papers.arxiv_2511_14430.p2Phase3_and_p2Phase1_interior_exclusive`,
  `Papers.arxiv_2511_14430.p2Phase3_and_p2Phase5_interior_exclusive`: five-phase obstacle-in-lane
  overtaking and lane-return Abstract Scene Graphs, graph rigidity across all five phases, concrete
  five-snapshot Euclidean $\mathbb{R}^2$ maneuver non-vacuity, safety threshold sharpness, and
  lane-interior phase separation.

## Source correspondence

- `sections/nhtsa_scenarios.tex` (Section 3): `citySpeedLimitKmh`, `automotiveOM`,
  `automotiveInterp`.
- `sections/nhtsa_scenarios.tex` (Section 3, Figure 2(a)): `P1Node`, `p1Phase1ASG`, `p1Phase2ASG`,
  `p1Phase3ASG`, `p1Trajectory`, `p1_trajectory_satisfies_all_phases`.
- `sections/nhtsa_scenarios.tex` (Section 3, Figure 2(b)) and `sections/appendix.tex`
  (Appendix, Figure 4, Table 1, Figures 5(a)–(b)): `AutoClass`, `AutoAttr`, `AutoRel`,
  `P2Node`, `p2Phase1ASG`, `p2Phase2ASG`, `p2Phase3ASG`, `p2Phase4ASG`, `p2Phase5ASG`,
  `p2Maneuver`, `p2_maneuver_satisfies_all_phases`.
-/

public section

namespace Papers.arxiv_2511_14430

/-! ### 1. Euclidean $\mathbb{R}^2$ Geometry and Urban Infrastructure Regions -/

/-- Standing urban two-lane road speed limit of $30\;\mathrm{km}/\mathrm{h}$. -/
@[expose] def citySpeedLimitKmh : ℝ := 30

lemma citySpeedLimitKmh_def : citySpeedLimitKmh = 30 := rfl

/-- The standing urban speed limit is strictly positive. -/
theorem citySpeedLimitKmh_pos : 0 < citySpeedLimitKmh := by norm_num [citySpeedLimitKmh]

/-- Squared Euclidean distance between `!₂[x₁, y₁]` and `!₂[x₂, y₂]` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem euclideanPlane_dist_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]

/-- Euclidean distance between points with equal $y$-coordinate equals $|x_1 - x_2|$. -/
theorem euclideanPlane_dist_of_same_y (x₁ x₂ y : ℝ) :
    dist (!₂[x₁, y] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y] = |x₁ - x₂| := by
  rw [← Real.sqrt_sq dist_nonneg, euclideanPlane_dist_sq, sub_self, zero_pow two_ne_zero,
    add_zero, Real.sqrt_sq_eq_abs]

/-- Euclidean distance between points with equal $x$-coordinate equals $|y_1 - y_2|$. -/
theorem euclideanPlane_dist_of_same_x (x y₁ y₂ : ℝ) :
    dist (!₂[x, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x, y₂] = |y₁ - y₂| := by
  rw [← Real.sqrt_sq dist_nonneg, euclideanPlane_dist_sq, sub_self, zero_pow two_ne_zero,
    zero_add, Real.sqrt_sq_eq_abs]

private lemma le_euclideanPlane_dist_iff {c : ℝ} (hc : 0 ≤ c) (x₁ y₁ x₂ y₂ : ℝ) :
    c ≤ dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] ↔
      c ^ 2 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [← sq_le_sq₀ hc dist_nonneg, euclideanPlane_dist_sq]

private lemma euclideanPlane_dist_lt_iff {c : ℝ} (hc : 0 ≤ c) (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] < c ↔
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 < c ^ 2 := by
  rw [← sq_lt_sq₀ dist_nonneg hc, euclideanPlane_dist_sq]

private lemma le_dist_of_sq {c x₁ y₁ x₂ y₂ : ℝ} (hc : 0 ≤ c)
    (h : c ^ 2 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    c ≤ dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] :=
  (le_euclideanPlane_dist_iff hc x₁ y₁ x₂ y₂).mpr h

/-- Closed rectangular footprint $[x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}]$ in
`EuclideanSpace ℝ (Fin 2)`, modeling bounded roadside bays such as parallel parking spots. -/
@[expose] def rectRegion (xMin xMax yMin yMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | xMin ≤ p 0 ∧ p 0 ≤ xMax ∧ yMin ≤ p 1 ∧ p 1 ≤ yMax }

lemma rectRegion_def (xMin xMax yMin yMax : ℝ) :
    rectRegion xMin xMax yMin yMax =
      { p | xMin ≤ p 0 ∧ p 0 ≤ xMax ∧ yMin ≤ p 1 ∧ p 1 ≤ yMax } := rfl

@[simp, grind =] lemma mem_rectRegion_iff {xMin xMax yMin yMax : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rectRegion xMin xMax yMin yMax ↔
      xMin ≤ p 0 ∧ p 0 ≤ xMax ∧ yMin ≤ p 1 ∧ p 1 ≤ yMax := Iff.rfl

private lemma mem_rectRegion_of_bounds {xMin xMax yMin yMax x y : ℝ}
    (h : xMin ≤ x ∧ x ≤ xMax ∧ yMin ≤ y ∧ y ≤ yMax) :
    (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈ rectRegion xMin xMax yMin yMax := by
  simpa only [mem_rectRegion_iff, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- Horizontal strip footprint $\mathbb{R} \times [y_{\min}, y_{\max}]$ in
`EuclideanSpace ℝ (Fin 2)`, modeling straight traffic lanes and multi-lane road corridors. -/
@[expose] def horizontalStripRegion (yMin yMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | yMin ≤ p 1 ∧ p 1 ≤ yMax }

lemma horizontalStripRegion_def (yMin yMax : ℝ) :
    horizontalStripRegion yMin yMax = { p | yMin ≤ p 1 ∧ p 1 ≤ yMax } := rfl

@[simp, grind =] lemma mem_horizontalStripRegion_iff {yMin yMax : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ horizontalStripRegion yMin yMax ↔ yMin ≤ p 1 ∧ p 1 ≤ yMax := Iff.rfl

private lemma mem_strip_of_bounds {yMin yMax x y : ℝ} (h : yMin ≤ y ∧ y ≤ yMax) :
    (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈ horizontalStripRegion yMin yMax := by
  simpa only [mem_horizontalStripRegion_iff, Matrix.cons_val_one, Matrix.cons_val_zero] using h

/-- Inclusion of horizontal strips when lateral bounds are nested. -/
theorem horizontalStripRegion_mono {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    horizontalStripRegion a₁ b₁ ⊆ horizontalStripRegion a₂ b₂ :=
  fun _ hp ↦ ⟨ha.trans hp.1, hp.2.trans hb⟩

private lemma norm_vertical_offset (δ : ℝ) :
    ‖(!₂[0, δ] : EuclideanSpace ℝ (Fin 2))‖ = |δ| := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    PiLp.toLp_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

/-- Exact topological interior of a closed horizontal strip $\mathbb{R} \times [y_{\min}, y_{\max}]$
in `EuclideanSpace ℝ (Fin 2)` is the open strip $\mathbb{R} \times (y_{\min}, y_{\max})$. -/
theorem interior_horizontalStripRegion (yMin yMax : ℝ) :
    interior (horizontalStripRegion yMin yMax) = { p | yMin < p 1 ∧ p 1 < yMax } := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hnorm : ‖(!₂[0, ε / 2] : EuclideanSpace ℝ (Fin 2))‖ < ε := by
      rw [norm_vertical_offset, abs_of_pos (half_pos hε)]; linarith
    have hplus : p + !₂[0, ε / 2] ∈ horizontalStripRegion yMin yMax := by
      apply hball; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hnorm
    have hminus : p - !₂[0, ε / 2] ∈ horizontalStripRegion yMin yMax := by
      apply hball; rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hnorm
    have h1 : yMin ≤ p 1 - ε / 2 := hminus.1
    have h2 : p 1 + ε / 2 ≤ yMax := hplus.2
    exact ⟨by linarith, by linarith⟩
  · refine interior_maximal (fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩) ?_
    change IsOpen ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) ⁻¹' Set.Ioo yMin yMax)
    exact isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

@[simp, grind =] lemma mem_interior_horizontalStripRegion_iff {yMin yMax : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ interior (horizontalStripRegion yMin yMax) ↔ yMin < p 1 ∧ p 1 < yMax := by
  rw [interior_horizontalStripRegion]; rfl

/-- Adjacent horizontal lane strips sharing a boundary line $y = b$ have disjoint topological
interiors in `EuclideanSpace ℝ (Fin 2)`. -/
theorem disjoint_interior_adjacent_strips (a b c : ℝ) :
    Disjoint (interior (horizontalStripRegion a b)) (interior (horizontalStripRegion b c)) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_interior_horizontalStripRegion_iff] at hp₁ hp₂
  exact lt_asymm hp₁.2 hp₂.1

/-! ### 2. Automotive Object Model and Multi-Sorted Euclidean $\mathbb{R}^2$ Interpretation -/

/-- Object classes in the automotive Object Model, partitioning active traffic participants
(`vehicle`, `staticObj`) and traffic environment infrastructure (`lane`, `parkingSpot`, `road`). -/
inductive AutoClass : Type
  /-- Dynamic road vehicle (`ego`, following vehicle, or oncoming traffic). -/ | vehicle : AutoClass
  /-- Stationary obstacle participant blocking a lane. -/ | staticObj : AutoClass
  /-- Traffic lane environment entity. -/ | lane : AutoClass
  /-- Roadside parallel parking bay environment entity. -/ | parkingSpot : AutoClass
  /-- Road corridor environment entity containing lanes. -/ | road : AutoClass
  deriving DecidableEq, Repr

/-- `AutoClass` has five object classes. -/
instance instFintypeAutoClass : Fintype AutoClass where
  elems := {.vehicle, .staticObj, .lane, .parkingSpot, .road}
  complete c := by cases c <;> simp

/-- Classification of automotive object classes into participants and environment entities. -/
@[expose] def autoRole : AutoClass → EntityRole
  | .vehicle | .staticObj => .participant
  | .lane | .parkingSpot | .road => .environment

@[simp, grind =] lemma autoRole_vehicle : autoRole .vehicle = .participant := rfl
@[simp, grind =] lemma autoRole_staticObj : autoRole .staticObj = .participant := rfl
@[simp, grind =] lemma autoRole_lane : autoRole .lane = .environment := rfl
@[simp, grind =] lemma autoRole_parkingSpot : autoRole .parkingSpot = .environment := rfl
@[simp, grind =] lemma autoRole_road : autoRole .road = .environment := rfl

/-- Basic attribute sorts in the automotive Object Model. -/
inductive AutoBasic : Type
  /-- Planar 2D position sort (`EuclideanSpace ℝ (Fin 2)` in metres). -/ | position : AutoBasic
  /-- Signed longitudinal velocity sort (`ℝ` in $\mathrm{km}/\mathrm{h}$). -/ | velocity : AutoBasic
  /-- Signed acceleration sort (`ℝ` in $\mathrm{m}/\mathrm{s}^2$). -/ | acceleration : AutoBasic
  /-- Euclidean pairwise separation distance sort (`ℝ` in metres). -/ | distance : AutoBasic
  /-- Planar spatial footprint sort (`Set (EuclideanSpace ℝ (Fin 2))`). -/ | region : AutoBasic
  deriving DecidableEq, Repr

/-- `AutoBasic` has five basic value sorts. -/
instance instFintypeAutoBasic : Fintype AutoBasic where
  elems := {.position, .velocity, .acceleration, .distance, .region}
  complete t := by cases t <;> simp

/-- Typed attributes associated with each automotive `AutoClass`. -/
inductive AutoAttr : AutoClass → Type
  /-- Planar position of a vehicle in `EuclideanSpace ℝ (Fin 2)`. -/ | vehPos : AutoAttr .vehicle
  /-- Signed velocity of a vehicle in $\mathrm{km}/\mathrm{h}$. -/ | vehVel : AutoAttr .vehicle
  /-- Signed acceleration of a vehicle in $\mathrm{m}/\mathrm{s}^2$. -/ | vehAcc : AutoAttr .vehicle
  /-- Planar position of a static obstacle. -/ | obsPos : AutoAttr .staticObj
  /-- Velocity of a static obstacle in $\mathrm{km}/\mathrm{h}$. -/ | obsVel : AutoAttr .staticObj
  /-- Planar geometric footprint of a lane. -/ | laneRegion : AutoAttr .lane
  /-- Planar geometric footprint of a parking spot. -/ | spotRegion : AutoAttr .parkingSpot
  /-- Planar geometric footprint of a road. -/ | roadRegion : AutoAttr .road
  deriving DecidableEq

/-- Every `AutoClass` has finitely many typed attributes. -/
instance instFintypeAutoAttr : ∀ c, Fintype (AutoAttr c)
  | .vehicle => { elems := {.vehPos, .vehVel, .vehAcc}, complete := fun a ↦ by cases a <;> simp }
  | .staticObj => { elems := {.obsPos, .obsVel}, complete := fun a ↦ by cases a <;> simp }
  | .lane => { elems := {.laneRegion}, complete := fun a ↦ by cases a; simp }
  | .parkingSpot => { elems := {.spotRegion}, complete := fun a ↦ by cases a; simp }
  | .road => { elems := {.roadRegion}, complete := fun a ↦ by cases a; simp }

/-- Basic value sort of each typed attribute in `AutoAttr`. -/
@[expose, reducible] def autoAttrType : ∀ {c : AutoClass}, AutoAttr c → AutoBasic
  | _, .vehPos | _, .obsPos => .position
  | _, .vehVel | _, .obsVel => .velocity
  | _, .vehAcc => .acceleration
  | _, .laneRegion | _, .spotRegion | _, .roadRegion => .region

/-- Spatial relationship edge labels in the automotive Object Model. -/
inductive AutoRel : Type
  /-- Traffic participant is located in a lane or parking spot. -/ | isIn : AutoRel
  /-- Roadside parking spot is spatially adjacent to a driving lane. -/ | nextTo : AutoRel
  /-- Traffic lane forms part of a road corridor. -/ | isPartOf : AutoRel
  /-- First participant is spatially in front of the second participant. -/ | inFrontOf : AutoRel
  deriving DecidableEq, Repr

/-- `AutoRel` has four relationship labels. -/
instance instFintypeAutoRel : Fintype AutoRel where
  elems := {.isIn, .nextTo, .isPartOf, .inFrontOf}
  complete r := by cases r <;> simp

/-- Compatibility relation specifying allowed directed edge endpoints for each `AutoRel`. -/
@[expose] def autoAllowedRel : AutoRel → AutoClass → AutoClass → Prop
  | .isIn, c₁, c₂ => (c₁ = .vehicle ∨ c₁ = .staticObj) ∧ (c₂ = .lane ∨ c₂ = .parkingSpot)
  | .nextTo, c₁, c₂ => c₁ = .parkingSpot ∧ c₂ = .lane
  | .isPartOf, c₁, c₂ => c₁ = .lane ∧ c₂ = .road
  | .inFrontOf, c₁, c₂ => (c₁ = .vehicle ∨ c₁ = .staticObj) ∧ (c₂ = .vehicle ∨ c₂ = .staticObj)

/-- Multi-sorted function symbols of the automotive signature over `AutoClass ⊕ AutoBasic`. -/
inductive AutoFuncSym : (n : ℕ) → (Fin n → AutoClass ⊕ AutoBasic) → (AutoClass ⊕ AutoBasic) → Type
  /-- Standstill constant $0$. -/ | zeroVel : AutoFuncSym 0 Fin.elim0 (Sum.inr .velocity)
  /-- Speed limit $30$. -/ | speedLimitVel : AutoFuncSym 0 Fin.elim0 (Sum.inr .velocity)
  /-- Zero acceleration $0$. -/ | zeroAcc : AutoFuncSym 0 Fin.elim0 (Sum.inr .acceleration)
  /-- Distance $0\;\mathrm{m}$. -/ | dist0 : AutoFuncSym 0 Fin.elim0 (Sum.inr .distance)
  /-- Clearance $2\;\mathrm{m}$. -/ | dist2 : AutoFuncSym 0 Fin.elim0 (Sum.inr .distance)
  /-- Obstacle gap $5\;\mathrm{m}$. -/ | dist5 : AutoFuncSym 0 Fin.elim0 (Sum.inr .distance)
  /-- Exit gap $15\;\mathrm{m}$. -/ | dist15 : AutoFuncSym 0 Fin.elim0 (Sum.inr .distance)
  /-- Return gap $20\;\mathrm{m}$. -/ | dist20 : AutoFuncSym 0 Fin.elim0 (Sum.inr .distance)
  /-- Overtake gap $30\;\mathrm{m}$. -/ | dist30 : AutoFuncSym 0 Fin.elim0 (Sum.inr .distance)
  /-- Vehicle position. -/ | getVehPos : AutoFuncSym 1 ![Sum.inl .vehicle] (Sum.inr .position)
  /-- Vehicle velocity. -/ | getVehVel : AutoFuncSym 1 ![Sum.inl .vehicle] (Sum.inr .velocity)
  /-- Vehicle accel. -/ | getVehAcc : AutoFuncSym 1 ![Sum.inl .vehicle] (Sum.inr .acceleration)
  /-- Obstacle pos. -/ | getObsPos : AutoFuncSym 1 ![Sum.inl .staticObj] (Sum.inr .position)
  /-- Obstacle vel. -/ | getObsVel : AutoFuncSym 1 ![Sum.inl .staticObj] (Sum.inr .velocity)
  /-- Lane region. -/ | getLaneRegion : AutoFuncSym 1 ![Sum.inl .lane] (Sum.inr .region)
  /-- Spot region. -/ | getSpotRegion : AutoFuncSym 1 ![Sum.inl .parkingSpot] (Sum.inr .region)
  /-- Road region. -/ | getRoadRegion : AutoFuncSym 1 ![Sum.inl .road] (Sum.inr .region)
  /-- Vehicle-vehicle Euclidean distance. -/
  | distVehVeh : AutoFuncSym 2 ![Sum.inl .vehicle, Sum.inl .vehicle] (Sum.inr .distance)
  /-- Vehicle-obstacle Euclidean distance. -/
  | distVehObs : AutoFuncSym 2 ![Sum.inl .vehicle, Sum.inl .staticObj] (Sum.inr .distance)
  /-- Obstacle-vehicle Euclidean distance. -/
  | distObsVeh : AutoFuncSym 2 ![Sum.inl .staticObj, Sum.inl .vehicle] (Sum.inr .distance)
  /-- Obstacle-obstacle Euclidean distance. -/
  | distObsObs : AutoFuncSym 2 ![Sum.inl .staticObj, Sum.inl .staticObj] (Sum.inr .distance)

/-- Multi-sorted predicate symbols of the automotive signature over `AutoClass ⊕ AutoBasic`. -/
inductive AutoPredSym : (n : ℕ) → (Fin n → AutoClass ⊕ AutoBasic) → Type
  /-- Standstill velocity ($v = 0$). -/ | velEqZero : AutoPredSym 1 ![Sum.inr .velocity]
  /-- Forward urban speed ($0 < v \le 30$). -/
  | drivingAheadVel : AutoPredSym 1 ![Sum.inr .velocity]
  /-- Nonnegative urban speed ($0 \le v \le 30$). -/
  | nonnegWithinLimitVel : AutoPredSym 1 ![Sum.inr .velocity]
  /-- Oncoming urban velocity ($-30 \le v < 0$). -/
  | oncomingVel : AutoPredSym 1 ![Sum.inr .velocity]
  /-- Distance $\ge$ comparison. -/ | distGe : AutoPredSym 2 ![Sum.inr .distance, Sum.inr .distance]
  /-- Distance $\le$ comparison. -/ | distLe : AutoPredSym 2 ![Sum.inr .distance, Sum.inr .distance]
  /-- Point-in-region ($p \in R$). -/
  | memRegion : AutoPredSym 2 ![Sum.inr .position, Sum.inr .region]
  /-- Region subset ($R_1 \subseteq R_2$). -/
  | subsetRegion : AutoPredSym 2 ![Sum.inr .region, Sum.inr .region]
  /-- Vehicle in lane footprint. -/ | vehInLane : AutoPredSym 2 ![Sum.inl .vehicle, Sum.inl .lane]
  /-- Vehicle in parking spot. -/
  | vehInSpot : AutoPredSym 2 ![Sum.inl .vehicle, Sum.inl .parkingSpot]
  /-- Obstacle in lane footprint. -/
  | obsInLane : AutoPredSym 2 ![Sum.inl .staticObj, Sum.inl .lane]
  /-- Obstacle in parking spot. -/
  | obsInSpot : AutoPredSym 2 ![Sum.inl .staticObj, Sum.inl .parkingSpot]
  /-- Lane subset of road. -/ | laneSubRoad : AutoPredSym 2 ![Sum.inl .lane, Sum.inl .road]

/-- Multi-sorted first-order language of the automotive Object Model. -/
@[expose, reducible] def automotiveLang : FirstOrder.MSLanguage (AutoClass ⊕ AutoBasic) :=
  ⟨AutoFuncSym, AutoPredSym⟩

/-- Multi-sorted automotive `ObjectModel` formalizing vehicles, static obstacles, lanes, parking
spots, and roads together with typed spatial relationships and first-order signature. -/
@[expose, reducible] def automotiveOM : ObjectModel where
  ObjClass := AutoClass
  BasicType := AutoBasic
  Attr := AutoAttr
  attrType := autoAttrType
  lang := automotiveLang
  RelType := AutoRel
  allowedRels := { p | autoAllowedRel p.1 p.2.1 p.2.2 }
  role := autoRole

/-- In `automotiveOM`, `AutoRel.inFrontOf` is allowed precisely between two traffic participants. -/
theorem automotiveOM_allowedRel_inFrontOf_iff (c₁ c₂ : AutoClass) :
    automotiveOM.allowedRel .inFrontOf c₁ c₂ ↔
      automotiveOM.IsParticipant c₁ ∧ automotiveOM.IsParticipant c₂ := by
  cases c₁ <;> cases c₂ <;> simp [autoAllowedRel, autoRole]

/-- Euclidean semantic value domains for `AutoBasic`: `EuclideanSpace ℝ (Fin 2)` for planar
positions, `ℝ` for velocities, accelerations, and distances, and `Set (EuclideanSpace ℝ (Fin 2))`
for 2D spatial regions. -/
@[expose, reducible] def autoValDom : AutoBasic → Type
  | .position => EuclideanSpace ℝ (Fin 2)
  | .velocity | .acceleration | .distance => ℝ
  | .region => Set (EuclideanSpace ℝ (Fin 2))

@[grind =] lemma autoValDom_position :
    autoValDom .position = EuclideanSpace ℝ (Fin 2) := rfl
@[grind =] lemma autoValDom_velocity : autoValDom .velocity = ℝ := rfl
@[grind =] lemma autoValDom_acceleration : autoValDom .acceleration = ℝ := rfl
@[grind =] lemma autoValDom_distance : autoValDom .distance = ℝ := rfl
@[grind =] lemma autoValDom_region :
    autoValDom .region = Set (EuclideanSpace ℝ (Fin 2)) := rfl

/-- Typed attribute record for an object of class `c` over `autoValDom`. -/
abbrev AutoRec (c : AutoClass) : Type := automotiveOM.AttributeRecord autoValDom c

/-- Tarski multi-sorted `MSStructure` interpreting `automotiveLang` over `autoValDom` and typed
attribute records, evaluating pairwise participant distances via `Metric.dist` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose, instance_reducible] noncomputable def automotiveMSStruct :
    automotiveOM.lang.MSStructure
      (Sum.elim (automotiveOM.AttributeRecord autoValDom) autoValDom) where
  funMap {_ _ _} sym x :=
    match sym with
    | .zeroVel => (0 : ℝ) | .speedLimitVel => citySpeedLimitKmh | .zeroAcc => (0 : ℝ)
    | .dist0 => (0 : ℝ) | .dist2 => (2 : ℝ) | .dist5 => (5 : ℝ)
    | .dist15 => (15 : ℝ) | .dist20 => (20 : ℝ) | .dist30 => (30 : ℝ)
    | .getVehPos => (x 0 : AutoRec .vehicle) .vehPos
    | .getVehVel => (x 0 : AutoRec .vehicle) .vehVel
    | .getVehAcc => (x 0 : AutoRec .vehicle) .vehAcc
    | .getObsPos => (x 0 : AutoRec .staticObj) .obsPos
    | .getObsVel => (x 0 : AutoRec .staticObj) .obsVel
    | .getLaneRegion => (x 0 : AutoRec .lane) .laneRegion
    | .getSpotRegion => (x 0 : AutoRec .parkingSpot) .spotRegion
    | .getRoadRegion => (x 0 : AutoRec .road) .roadRegion
    | .distVehVeh =>
      let u₁ : AutoRec .vehicle := x 0; let u₂ : AutoRec .vehicle := x 1
      (dist (u₁ .vehPos) (u₂ .vehPos) : ℝ)
    | .distVehObs =>
      let u₁ : AutoRec .vehicle := x 0; let u₂ : AutoRec .staticObj := x 1
      (dist (u₁ .vehPos) (u₂ .obsPos) : ℝ)
    | .distObsVeh =>
      let u₁ : AutoRec .staticObj := x 0; let u₂ : AutoRec .vehicle := x 1
      (dist (u₁ .obsPos) (u₂ .vehPos) : ℝ)
    | .distObsObs =>
      let u₁ : AutoRec .staticObj := x 0; let u₂ : AutoRec .staticObj := x 1
      (dist (u₁ .obsPos) (u₂ .obsPos) : ℝ)
  relMap {_ _} r :=
    match r with
    | .velEqZero => { x | let v : ℝ := x 0; v = 0 }
    | .drivingAheadVel => { x | let v : ℝ := x 0; 0 < v ∧ v ≤ citySpeedLimitKmh }
    | .nonnegWithinLimitVel => { x | let v : ℝ := x 0; 0 ≤ v ∧ v ≤ citySpeedLimitKmh }
    | .oncomingVel => { x | let v : ℝ := x 0; v < 0 ∧ -citySpeedLimitKmh ≤ v }
    | .distGe => { x | let d₁ : ℝ := x 0; let d₂ : ℝ := x 1; d₂ ≤ d₁ }
    | .distLe => { x | let d₁ : ℝ := x 0; let d₂ : ℝ := x 1; d₁ ≤ d₂ }
    | .memRegion =>
      { x | let p : EuclideanSpace ℝ (Fin 2) := x 0
            let s : Set (EuclideanSpace ℝ (Fin 2)) := x 1; p ∈ s }
    | .subsetRegion =>
      { x | let s₁ : Set (EuclideanSpace ℝ (Fin 2)) := x 0
            let s₂ : Set (EuclideanSpace ℝ (Fin 2)) := x 1; s₁ ⊆ s₂ }
    | .vehInLane => { x | let u : AutoRec .vehicle := x 0; let l : AutoRec .lane := x 1
                          u .vehPos ∈ l .laneRegion }
    | .vehInSpot => { x | let u : AutoRec .vehicle := x 0; let s : AutoRec .parkingSpot := x 1
                          u .vehPos ∈ s .spotRegion }
    | .obsInLane => { x | let u : AutoRec .staticObj := x 0; let l : AutoRec .lane := x 1
                          u .obsPos ∈ l .laneRegion }
    | .obsInSpot => { x | let u : AutoRec .staticObj := x 0; let s : AutoRec .parkingSpot := x 1
                          u .obsPos ∈ s .spotRegion }
    | .laneSubRoad => { x | let l : AutoRec .lane := x 0; let r : AutoRec .road := x 1
                            l .laneRegion ⊆ r .roadRegion }

/-- Canonical semantic interpretation of `automotiveOM` over `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, reducible] noncomputable def automotiveInterp : automotiveOM.Interpretation :=
  ObjectModel.Interpretation.ofAttributeRecords automotiveOM autoValDom automotiveMSStruct

/-- Builds a typed `vehicle` attribute record from 2D position, velocity, and acceleration. -/
@[expose] def mkVehicleRecord (pos : EuclideanSpace ℝ (Fin 2)) (vel acc : ℝ) :
    automotiveInterp.ObjDom .vehicle
  | .vehPos => pos | .vehVel => vel | .vehAcc => acc

/-- Builds a typed `staticObj` attribute record from 2D position and velocity. -/
@[expose] def mkStaticObjRecord (pos : EuclideanSpace ℝ (Fin 2)) (vel : ℝ) :
    automotiveInterp.ObjDom .staticObj
  | .obsPos => pos | .obsVel => vel

/-- Builds a typed `lane` attribute record from its 2D planar region. -/
@[expose] def mkLaneRecord (reg : Set (EuclideanSpace ℝ (Fin 2))) : automotiveInterp.ObjDom .lane
  | .laneRegion => reg

/-- Builds a typed `parkingSpot` attribute record from its 2D planar region. -/
@[expose] def mkParkingSpotRecord (reg : Set (EuclideanSpace ℝ (Fin 2))) :
    automotiveInterp.ObjDom .parkingSpot
  | .spotRegion => reg

/-- Builds a typed `road` attribute record from its 2D planar region. -/
@[expose] def mkRoadRecord (reg : Set (EuclideanSpace ℝ (Fin 2))) : automotiveInterp.ObjDom .road
  | .roadRegion => reg

@[simp, grind =] lemma mkVehicleRecord_pos (pos : EuclideanSpace ℝ (Fin 2)) (vel acc : ℝ) :
    mkVehicleRecord pos vel acc .vehPos = pos := rfl
@[simp, grind =] lemma mkVehicleRecord_vel (pos : EuclideanSpace ℝ (Fin 2)) (vel acc : ℝ) :
    mkVehicleRecord pos vel acc .vehVel = vel := rfl
@[simp, grind =] lemma mkVehicleRecord_acc (pos : EuclideanSpace ℝ (Fin 2)) (vel acc : ℝ) :
    mkVehicleRecord pos vel acc .vehAcc = acc := rfl
@[simp, grind =] lemma mkStaticObjRecord_pos (pos : EuclideanSpace ℝ (Fin 2)) (vel : ℝ) :
    mkStaticObjRecord pos vel .obsPos = pos := rfl
@[simp, grind =] lemma mkStaticObjRecord_vel (pos : EuclideanSpace ℝ (Fin 2)) (vel : ℝ) :
    mkStaticObjRecord pos vel .obsVel = vel := rfl
@[simp, grind =] lemma mkLaneRecord_region (reg : Set (EuclideanSpace ℝ (Fin 2))) :
    mkLaneRecord reg .laneRegion = reg := rfl
@[simp, grind =] lemma mkParkingSpotRecord_region (reg : Set (EuclideanSpace ℝ (Fin 2))) :
    mkParkingSpotRecord reg .spotRegion = reg := rfl
@[simp, grind =] lemma mkRoadRecord_region (reg : Set (EuclideanSpace ℝ (Fin 2))) :
    mkRoadRecord reg .roadRegion = reg := rfl

/-- Pairwise vehicle distance `AutoFuncSym.distVehVeh` evaluates to Euclidean `Metric.dist`. -/
@[simp] lemma automotiveInterp_evalBinary_distVehVeh (u₁ u₂ : automotiveInterp.ObjDom .vehicle) :
    automotiveInterp.evalBinaryFunc AutoFuncSym.distVehVeh u₁ u₂ =
      dist (u₁ .vehPos) (u₂ .vehPos) := rfl

/-- Vehicle-to-obstacle distance `AutoFuncSym.distVehObs` evaluates to Euclidean `Metric.dist`. -/
@[simp] lemma automotiveInterp_evalBinary_distVehObs
    (u₁ : automotiveInterp.ObjDom .vehicle) (u₂ : automotiveInterp.ObjDom .staticObj) :
    automotiveInterp.evalBinaryFunc AutoFuncSym.distVehObs u₁ u₂ =
      dist (u₁ .vehPos) (u₂ .obsPos) := rfl

/-! ### 3. Graph Construction and Private Rigidity Helpers -/

/-- Builds a `DirectedHeteroGraph automotiveOM` from vertex-pair edge types `E` and typing maps. -/
abbrev mkAutoGraph {V : Type} (E : V → V → Type) (nt : V → AutoClass)
    (et : ∀ {u v : V}, E u v → AutoRel)
    (ea : ∀ {u v : V} (e : E u v), automotiveOM.allowedRel (et e) (nt u) (nt v)) :
    DirectedHeteroGraph automotiveOM :=
  @DirectedHeteroGraph.mk automotiveOM V ⟨E⟩ nt @et @ea

private lemma iso_fix_of_unique_type {OM : ObjectModel} {G : DirectedHeteroGraph OM}
    (iso : G.Iso G) (u : G.Node) (hu : ∀ v : G.Node, G.nodeType v = G.nodeType u → v = u) :
    iso.nodeEquiv u = u :=
  hu (iso.nodeEquiv u) (iso.nodeType_map u)

private lemma iso_ne_of_edge_to_fixed {OM : ObjectModel} {G : DirectedHeteroGraph OM}
    (iso : G.Iso G) {u₁ u₂ v : G.Node} (e : u₁ ⟶ v) (hempty : IsEmpty (u₂ ⟶ v))
    (hv : iso.nodeEquiv v = v) : iso.nodeEquiv u₁ ≠ u₂ :=
  fun hu ↦ hempty.false (Quiver.Hom.cast hu hv (iso.edgeEquiv u₁ v e))

private lemma iso_no_swap_of_asym_edge {OM : ObjectModel} {G : DirectedHeteroGraph OM}
    (iso : G.Iso G) {a b : G.Node} (e : a ⟶ b) (hempty : IsEmpty (b ⟶ a)) :
    ¬ (iso.nodeEquiv a = b ∧ iso.nodeEquiv b = a) :=
  fun ⟨ha, hb⟩ ↦ hempty.false (Quiver.Hom.cast ha hb (iso.edgeEquiv a b e))

private lemma iso_fix_pair_of_two_of_type {OM : ObjectModel} {G : DirectedHeteroGraph OM}
    (iso : G.Iso G) {a b : G.Node} (hab : a ≠ b) (hba : G.nodeType b = G.nodeType a)
    (htype : ∀ x : G.Node, G.nodeType x = G.nodeType a → x = a ∨ x = b)
    (h_no_swap : ¬ (iso.nodeEquiv a = b ∧ iso.nodeEquiv b = a)) :
    iso.nodeEquiv a = a ∧ iso.nodeEquiv b = b := by
  rcases htype (iso.nodeEquiv a) (iso.nodeType_map a) with ha | ha
  · rcases htype (iso.nodeEquiv b) ((iso.nodeType_map b).trans hba) with hb | hb
    · exact False.elim (hab (iso.nodeEquiv.injective (ha.trans hb.symm)))
    · exact ⟨ha, hb⟩
  · rcases htype (iso.nodeEquiv b) ((iso.nodeType_map b).trans hba) with hb | hb
    · exact False.elim (h_no_swap ⟨ha, hb⟩)
    · exact False.elim (hab (iso.nodeEquiv.injective (ha.trans hb.symm)))

private lemma subsingleton_iso_of_node_id {OM : ObjectModel} {G : DirectedHeteroGraph OM}
    (h_sub : ∀ u v : G.Node, Subsingleton (u ⟶ v))
    (h_id : ∀ iso : G.Iso G, ∀ u : G.Node, iso.nodeEquiv u = u) :
    Subsingleton (G.Iso G) := by
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  have h_node : ∀ u : G.Node, e₁.nodeEquiv u = e₂.nodeEquiv u :=
    fun u ↦ (h_id e₁ u).trans (h_id e₂ u).symm
  refine DirectedHeteroGraph.Iso.ext h_node (fun u v _ ↦ ?_)
  have := h_sub (e₁.nodeEquiv u) (e₁.nodeEquiv v)
  exact Subsingleton.elim _ _

/-! ### 4. Parallel Parking-Exit Scenario (Three Phases over Euclidean $\mathbb{R}^2$) -/

/-- Object vertices in the parallel parking-exit scenario: `ego` vehicle, approaching `behindVeh`
vehicle in the lane, `drivingLane`, and roadside `parkingBay`. -/
inductive P1Node : Type
  /-- Automated driving ego-vehicle exiting the parking spot. -/ | ego : P1Node
  /-- Approaching vehicle travelling from behind on the driving lane. -/ | behindVeh : P1Node
  /-- Urban driving lane adjacent to the parking bay. -/ | drivingLane : P1Node
  /-- Parallel roadside parking bay. -/ | parkingBay : P1Node
  deriving DecidableEq, Repr

/-- `P1Node` has four vertices. -/
instance instFintypeP1Node : Fintype P1Node where
  elems := {.ego, .behindVeh, .drivingLane, .parkingBay}
  complete u := by cases u <;> simp

/-- Object class assignment for `P1Node`. -/
@[expose, reducible] def p1NodeType : P1Node → AutoClass
  | .ego | .behindVeh => .vehicle | .drivingLane => .lane | .parkingBay => .parkingSpot

/-- Directed edges of parking-exit phase 1 (`ego` in `parkingBay`, `parkingBay` next to
`drivingLane`, `behindVeh` in `drivingLane`). -/
inductive P1Phase1Edge : P1Node → P1Node → Type
  /-- `ego --isIn--> parkingBay`. -/ | egoInBay : P1Phase1Edge .ego .parkingBay
  /-- `parkingBay --nextTo--> drivingLane`. -/
  | bayNextToLane : P1Phase1Edge .parkingBay .drivingLane
  /-- `behindVeh --isIn--> drivingLane`. -/ | behindInLane : P1Phase1Edge .behindVeh .drivingLane
  deriving DecidableEq

/-- Directed heterogeneous graph for parking-exit phase 1 (standing still in parking bay). -/
@[expose, reducible] def p1Phase1Graph : DirectedHeteroGraph automotiveOM :=
  mkAutoGraph P1Phase1Edge p1NodeType
    (fun | .egoInBay | .behindInLane => .isIn | .bayNextToLane => .nextTo)
    (fun e ↦ by cases e <;> simp [autoAllowedRel, p1NodeType])

/-- Abstract Scene Graph for parking-exit phase 1: `ego` stands still ($v_{\mathrm{ego}} = 0$) with
planar position inside `parkingBay`. -/
@[expose, reducible] def p1Phase1ASG : AbstractSceneGraph automotiveOM where
  graph := p1Phase1Graph
  preds :=
    { p1Phase1Graph.unaryAttrEqFormula .ego AutoFuncSym.getVehVel AutoFuncSym.zeroVel,
      p1Phase1Graph.binaryObjFormula .ego .parkingBay AutoPredSym.vehInSpot }

/-- Directed edges of parking-exit phases 2 and 3 (`parkingBay` next to `drivingLane`, both
vehicles in `drivingLane`, and `ego` spatially in front of `behindVeh`). -/
inductive P1ActiveEdge : P1Node → P1Node → Type
  /-- `parkingBay --nextTo--> drivingLane`. -/
  | bayNextToLane : P1ActiveEdge .parkingBay .drivingLane
  /-- `ego --isIn--> drivingLane`. -/ | egoInLane : P1ActiveEdge .ego .drivingLane
  /-- `behindVeh --isIn--> drivingLane`. -/ | behindInLane : P1ActiveEdge .behindVeh .drivingLane
  /-- `ego --inFrontOf--> behindVeh`. -/ | egoInFrontBehind : P1ActiveEdge .ego .behindVeh
  deriving DecidableEq

/-- Directed heterogeneous graph for parking-exit phase 2 (turning into driving lane). -/
@[expose, reducible] def p1Phase2Graph : DirectedHeteroGraph automotiveOM :=
  mkAutoGraph P1ActiveEdge p1NodeType
    (fun | .bayNextToLane => .nextTo | .egoInLane | .behindInLane => .isIn
         | .egoInFrontBehind => .inFrontOf)
    (fun e ↦ by cases e <;> simp [autoAllowedRel, p1NodeType])

/-- Abstract Scene Graph for parking-exit phase 2: `ego` turns into `drivingLane` within the city
speed limit ($0 < v_{\mathrm{ego}} \le 30$), approaching traffic obeys $0 \le v_{\mathrm{behind}}
\le 30$, and Euclidean distance satisfies $\mathrm{dist}(\mathrm{ego}, \mathrm{behindVeh}) \ge
15\;\mathrm{m}$. -/
@[expose, reducible] def p1Phase2ASG : AbstractSceneGraph automotiveOM where
  graph := p1Phase2Graph
  preds :=
    { p1Phase2Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
      p1Phase2Graph.unaryAttrRelFormula .behindVeh
        AutoFuncSym.getVehVel AutoPredSym.nonnegWithinLimitVel,
      p1Phase2Graph.binaryFuncRelFormula .ego .behindVeh
        AutoFuncSym.distVehVeh AutoFuncSym.dist15 AutoPredSym.distGe }

/-- Directed heterogeneous graph for parking-exit phase 3 (driving ahead on lane). -/
@[expose, reducible] def p1Phase3Graph : DirectedHeteroGraph automotiveOM := p1Phase2Graph

/-- Abstract Scene Graph for parking-exit phase 3: `ego` has joined `drivingLane` completely
($\mathrm{pos}(\mathrm{ego}) \in \mathrm{region}(\mathrm{drivingLane})$) and drives ahead within
the city speed limit ($0 < v_{\mathrm{ego}} \le 30$). -/
@[expose, reducible] def p1Phase3ASG : AbstractSceneGraph automotiveOM where
  graph := p1Phase3Graph
  preds :=
    { p1Phase3Graph.binaryObjFormula .ego .drivingLane AutoPredSym.vehInLane,
      p1Phase3Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel }

/-- Graph automorphism rigidity of `p1Phase1ASG.graph`. -/
instance instSubsingletonP1Phase1GraphIso :
    Subsingleton (p1Phase1ASG.graph.Iso p1Phase1ASG.graph) := by
  refine subsingleton_iso_of_node_id
    (fun _ _ ↦ ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩) (fun iso u ↦ ?_)
  have hbay := iso_fix_of_unique_type iso .parkingBay (fun v hv ↦ by
    cases v <;> first | rfl | cases hv)
  have hlane := iso_fix_of_unique_type iso .drivingLane (fun v hv ↦ by
    cases v <;> first | rfl | cases hv)
  have hego_ne : iso.nodeEquiv .ego ≠ .behindVeh :=
    iso_ne_of_edge_to_fixed iso P1Phase1Edge.egoInBay ⟨fun e ↦ by cases e⟩ hbay
  have hveh := iso_fix_pair_of_two_of_type iso (a := .ego) (b := .behindVeh) P1Node.noConfusion rfl
    (fun x hx ↦ by cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hx)
    (fun h ↦ hego_ne h.1)
  cases u with
  | ego => exact hveh.1 | behindVeh => exact hveh.2
  | drivingLane => exact hlane | parkingBay => exact hbay

/-- Graph automorphism rigidity of `p1Phase2ASG.graph`. -/
instance instSubsingletonP1Phase2GraphIso :
    Subsingleton (p1Phase2ASG.graph.Iso p1Phase2ASG.graph) := by
  refine subsingleton_iso_of_node_id
    (fun _ _ ↦ ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩) (fun iso u ↦ ?_)
  have hbay := iso_fix_of_unique_type iso .parkingBay (fun v hv ↦ by
    cases v <;> first | rfl | cases hv)
  have hlane := iso_fix_of_unique_type iso .drivingLane (fun v hv ↦ by
    cases v <;> first | rfl | cases hv)
  have hveh := iso_fix_pair_of_two_of_type iso (a := .ego) (b := .behindVeh) P1Node.noConfusion rfl
    (fun x hx ↦ by cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hx)
    (iso_no_swap_of_asym_edge iso P1ActiveEdge.egoInFrontBehind ⟨fun e ↦ by cases e⟩)
  cases u with
  | ego => exact hveh.1 | behindVeh => exact hveh.2
  | drivingLane => exact hlane | parkingBay => exact hbay

/-- Graph automorphism rigidity of `p1Phase3ASG.graph`. -/
instance instSubsingletonP1Phase3GraphIso :
    Subsingleton (p1Phase3ASG.graph.Iso p1Phase3ASG.graph) :=
  instSubsingletonP1Phase2GraphIso

/-- Concrete 2D parallel parking bay footprint $[0, 6] \times [-3, 0] \subseteq \mathbb{R}^2$. -/
@[expose] def p1ParkingBayRegion : Set (EuclideanSpace ℝ (Fin 2)) := rectRegion 0 6 (-3) 0

/-- Concrete 2D urban driving lane footprint $\mathbb{R} \times [0, 3.5] \subseteq \mathbb{R}^2$. -/
@[expose] def p1DrivingLaneRegion : Set (EuclideanSpace ℝ (Fin 2)) := horizontalStripRegion 0 3.5

/-- Euclidean $\mathbb{R}^2$ snapshot for parking-exit phase 1 (`ego` parked at $(3, -1.5)$,
$v = 0$, `behindVeh` at $(-20, 1.75)$, $v = 20$). -/
@[expose] noncomputable def p1Step1Attrs : ∀ u : P1Node, automotiveInterp.ObjDom (p1NodeType u)
  | .ego => mkVehicleRecord !₂[3, -1.5] 0 0 | .behindVeh => mkVehicleRecord !₂[-20, 1.75] 20 0
  | .drivingLane => mkLaneRecord p1DrivingLaneRegion
  | .parkingBay => mkParkingSpotRecord p1ParkingBayRegion

/-- Euclidean $\mathbb{R}^2$ snapshot for parking-exit phase 2 (`ego` exiting at $(5, 0.5)$,
$v = 12$, `behindVeh` at $(-12, 1.75)$, $v = 20$, separation $\sqrt{17^2 + 1.25^2} > 15$). -/
@[expose] noncomputable def p1Step2Attrs : ∀ u : P1Node, automotiveInterp.ObjDom (p1NodeType u)
  | .ego => mkVehicleRecord !₂[5, 0.5] 12 1.5 | .behindVeh => mkVehicleRecord !₂[-12, 1.75] 20 0
  | .drivingLane => mkLaneRecord p1DrivingLaneRegion
  | .parkingBay => mkParkingSpotRecord p1ParkingBayRegion

/-- Euclidean $\mathbb{R}^2$ snapshot for parking-exit phase 3 (`ego` centered on `drivingLane` at
$(12, 1.75)$, $v = 25$, `behindVeh` at $(-5, 1.75)$, $v = 22$). -/
@[expose] noncomputable def p1Step3Attrs : ∀ u : P1Node, automotiveInterp.ObjDom (p1NodeType u)
  | .ego => mkVehicleRecord !₂[12, 1.75] 25 0.5 | .behindVeh => mkVehicleRecord !₂[-5, 1.75] 22 0
  | .drivingLane => mkLaneRecord p1DrivingLaneRegion
  | .parkingBay => mkParkingSpotRecord p1ParkingBayRegion

/-- Three-step Euclidean $\mathbb{R}^2$ trajectory realizing the full parking-exit maneuver. -/
@[expose]
noncomputable def p1Trajectory : Fin 3 → ∀ u : P1Node, automotiveInterp.ObjDom (p1NodeType u)
  | 0 => p1Step1Attrs | 1 => p1Step2Attrs | 2 => p1Step3Attrs

/-- Complete `ConcreteTrafficScene` induced by each step of `p1Trajectory`. -/
@[expose] noncomputable def p1Scene (k : Fin 3) : ConcreteTrafficScene automotiveInterp :=
  ConcreteTrafficScene.ofTotal automotiveInterp P1Node p1NodeType (p1Trajectory k)

/-- Every concrete traffic scene along `p1Trajectory` is attribute-complete. -/
theorem p1Scene_isComplete (k : Fin 3) : (p1Scene k).IsComplete :=
  ConcreteTrafficScene.isComplete_ofTotal automotiveInterp P1Node p1NodeType (p1Trajectory k)

/-- Step 1 of `p1Trajectory` satisfies `p1Phase1ASG` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem satisfies_p1Phase1_step1 : p1Phase1ASG.SatisfiesAttrs automotiveInterp p1Step1Attrs := by
  rintro φ (rfl | rfl)
  · exact (p1Phase1Graph.realize_unaryAttrEqFormula automotiveInterp p1Step1Attrs _ _ _).mpr rfl
  · exact (p1Phase1Graph.realize_binaryObjFormula automotiveInterp p1Step1Attrs _ _ _).mpr
      (mem_rectRegion_of_bounds (by norm_num))

/-- Step 2 of `p1Trajectory` satisfies `p1Phase2ASG` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem satisfies_p1Phase2_step2 : p1Phase2ASG.SatisfiesAttrs automotiveInterp p1Step2Attrs := by
  rintro φ (rfl | rfl | rfl)
  · exact (p1Phase2Graph.realize_unaryAttrRelFormula automotiveInterp p1Step2Attrs _ _ _).mpr
      (by change 0 < (12 : ℝ) ∧ (12 : ℝ) ≤ citySpeedLimitKmh; norm_num [citySpeedLimitKmh])
  · exact (p1Phase2Graph.realize_unaryAttrRelFormula automotiveInterp p1Step2Attrs _ _ _).mpr
      (by change 0 ≤ (20 : ℝ) ∧ (20 : ℝ) ≤ citySpeedLimitKmh; norm_num [citySpeedLimitKmh])
  · exact (p1Phase2Graph.realize_binaryFuncRelFormula
      automotiveInterp p1Step2Attrs _ _ _ _ _).mpr
      (le_dist_of_sq (c := 15) (by norm_num) (by norm_num))

/-- Step 3 of `p1Trajectory` satisfies `p1Phase3ASG` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem satisfies_p1Phase3_step3 : p1Phase3ASG.SatisfiesAttrs automotiveInterp p1Step3Attrs := by
  rintro φ (rfl | rfl)
  · exact (p1Phase3Graph.realize_binaryObjFormula automotiveInterp p1Step3Attrs _ _ _).mpr
      (mem_strip_of_bounds (by norm_num))
  · exact (p1Phase3Graph.realize_unaryAttrRelFormula automotiveInterp p1Step3Attrs _ _ _).mpr
      (by change 0 < (25 : ℝ) ∧ (25 : ℝ) ≤ citySpeedLimitKmh; norm_num [citySpeedLimitKmh])

/-- Joint Euclidean $\mathbb{R}^2$ non-vacuity of the three-phase parking-exit maneuver. -/
theorem p1_trajectory_satisfies_all_phases :
    p1Phase1ASG.SatisfiesAttrs automotiveInterp (p1Trajectory 0) ∧
    p1Phase2ASG.SatisfiesAttrs automotiveInterp (p1Trajectory 1) ∧
    p1Phase3ASG.SatisfiesAttrs automotiveInterp (p1Trajectory 2) ∧
    (∀ k : Fin 3, p1Trajectory k .parkingBay .spotRegion = p1ParkingBayRegion ∧
      p1Trajectory k .drivingLane .laneRegion = p1DrivingLaneRegion) := by
  refine ⟨satisfies_p1Phase1_step1, satisfies_p1Phase2_step2, satisfies_p1Phase3_step3, ?_⟩
  intro k; fin_cases k <;> exact ⟨rfl, rfl⟩

/-- Phase exclusivity between parking-exit phase 1 and phase 2: no valuation can simultaneously
satisfy `p1Phase1ASG` ($v_{\mathrm{ego}} = 0$) and `p1Phase2ASG` ($v_{\mathrm{ego}} > 0$). -/
theorem p1Phase1_and_p1Phase2_exclusive
    (ρ : ∀ u : P1Node, automotiveInterp.ObjDom (p1NodeType u)) :
    ¬ (p1Phase1ASG.SatisfiesAttrs automotiveInterp ρ ∧
      p1Phase2ASG.SatisfiesAttrs automotiveInterp ρ) := by
  rintro ⟨h₁, h₂⟩
  have hv0 : ρ .ego .vehVel = 0 :=
    (p1Phase1Graph.realize_unaryAttrEqFormula automotiveInterp ρ _ _ _).mp (h₁ _ (Or.inl rfl))
  have hvpos : 0 < ρ .ego .vehVel ∧ ρ .ego .vehVel ≤ citySpeedLimitKmh :=
    (p1Phase2Graph.realize_unaryAttrRelFormula automotiveInterp ρ _ _ _).mp (h₂ _ (Or.inl rfl))
  linarith [hvpos.1]

/-- Phase exclusivity between parking-exit phase 1 and phase 3: no valuation can simultaneously
satisfy `p1Phase1ASG` ($v_{\mathrm{ego}} = 0$) and `p1Phase3ASG` ($v_{\mathrm{ego}} > 0$). -/
theorem p1Phase1_and_p1Phase3_exclusive
    (ρ : ∀ u : P1Node, automotiveInterp.ObjDom (p1NodeType u)) :
    ¬ (p1Phase1ASG.SatisfiesAttrs automotiveInterp ρ ∧
      p1Phase3ASG.SatisfiesAttrs automotiveInterp ρ) := by
  rintro ⟨h₁, h₃⟩
  have hv0 : ρ .ego .vehVel = 0 :=
    (p1Phase1Graph.realize_unaryAttrEqFormula automotiveInterp ρ _ _ _).mp (h₁ _ (Or.inl rfl))
  have hvpos : 0 < ρ .ego .vehVel ∧ ρ .ego .vehVel ≤ citySpeedLimitKmh :=
    (p1Phase3Graph.realize_unaryAttrRelFormula automotiveInterp ρ _ _ _).mp (h₃ _ (Or.inr rfl))
  linarith [hvpos.1]

/-- Structural non-isomorphism between `p1Phase1ASG.graph` and `p1Phase2ASG.graph`. -/
theorem not_isomorphic_p1Phase1Graph_p1Phase2Graph :
    ¬ p1Phase1ASG.graph.Isomorphic p1Phase2ASG.graph := by
  rw [DirectedHeteroGraph.isomorphic_iff]
  rintro ⟨iso⟩
  have hbay : iso.nodeEquiv .parkingBay = .parkingBay := by
    have h := iso.nodeType_map .parkingBay
    revert h; cases iso.nodeEquiv .parkingBay <;> intro h <;> first | rfl | cases h
  have e : P1ActiveEdge (iso.nodeEquiv .ego) (iso.nodeEquiv .parkingBay) :=
    iso.edgeEquiv .ego .parkingBay P1Phase1Edge.egoInBay
  rw [hbay] at e
  revert e; cases iso.nodeEquiv .ego <;> intro e <;> cases e

/-- General safety rejection for `p1Phase2ASG` when Euclidean gap is below $15\;\mathrm{m}$. -/
theorem not_satisfies_p1Phase2_of_dist_lt_15
    (ρ : ∀ u : P1Node, automotiveInterp.ObjDom (p1NodeType u))
    (hdist : dist (ρ .ego .vehPos) (ρ .behindVeh .vehPos) < 15) :
    ¬ p1Phase2ASG.SatisfiesAttrs automotiveInterp ρ := by
  intro h
  have hge : (15 : ℝ) ≤ dist (ρ .ego .vehPos) (ρ .behindVeh .vehPos) :=
    (p1Phase2Graph.realize_binaryFuncRelFormula automotiveInterp ρ _ _ _ _ _).mp
      (h _ (Or.inr (Or.inr rfl)))
  linarith

/-- General speed-limit rejection for `p1Phase2ASG` when $v_{\mathrm{ego}} > 30$. -/
theorem not_satisfies_p1Phase2_of_speed_gt_limit
    (ρ : ∀ u : P1Node, automotiveInterp.ObjDom (p1NodeType u))
    (hvel : citySpeedLimitKmh < ρ .ego .vehVel) :
    ¬ p1Phase2ASG.SatisfiesAttrs automotiveInterp ρ := by
  intro h
  have hv : 0 < ρ .ego .vehVel ∧ ρ .ego .vehVel ≤ citySpeedLimitKmh :=
    (p1Phase2Graph.realize_unaryAttrRelFormula automotiveInterp ρ _ _ _).mp (h _ (Or.inl rfl))
  linarith [hv.2]

/-- Unsafe parking-exit configuration with Euclidean gap $\sqrt{10^2 + 1.25^2} < 15\;\mathrm{m}$. -/
@[expose] noncomputable def p1UnsafeGapAttrs : ∀ u : P1Node, automotiveInterp.ObjDom (p1NodeType u)
  | .ego => mkVehicleRecord !₂[5, 0.5] 12 1.5 | .behindVeh => mkVehicleRecord !₂[-5, 1.75] 20 0
  | .drivingLane => mkLaneRecord p1DrivingLaneRegion
  | .parkingBay => mkParkingSpotRecord p1ParkingBayRegion

/-- `p1UnsafeGapAttrs` is rejected by `p1Phase2ASG`. -/
theorem not_satisfies_p1Phase2_unsafeGap :
    ¬ p1Phase2ASG.SatisfiesAttrs automotiveInterp p1UnsafeGapAttrs := by
  apply not_satisfies_p1Phase2_of_dist_lt_15
  simp only [p1UnsafeGapAttrs, mkVehicleRecord_pos]
  rw [euclideanPlane_dist_lt_iff (by norm_num)]; norm_num

/-- Unsafe parking-exit configuration exceeding $30\;\mathrm{km}/\mathrm{h}$ ($v = 35$). -/
@[expose]
noncomputable def p1UnsafeSpeedAttrs : ∀ u : P1Node, automotiveInterp.ObjDom (p1NodeType u)
  | .ego => mkVehicleRecord !₂[5, 0.5] 35 2.0 | .behindVeh => mkVehicleRecord !₂[-12, 1.75] 20 0
  | .drivingLane => mkLaneRecord p1DrivingLaneRegion
  | .parkingBay => mkParkingSpotRecord p1ParkingBayRegion

/-- `p1UnsafeSpeedAttrs` is rejected by `p1Phase2ASG`. -/
theorem not_satisfies_p1Phase2_unsafeSpeed :
    ¬ p1Phase2ASG.SatisfiesAttrs automotiveInterp p1UnsafeSpeedAttrs := by
  apply not_satisfies_p1Phase2_of_speed_gt_limit
  norm_num [p1UnsafeSpeedAttrs, mkVehicleRecord, citySpeedLimitKmh]

/-! ### 5. Obstacle-in-Lane Overtaking Scenario (Five Phases over Euclidean $\mathbb{R}^2$) -/

/-- Six distinct object vertices in the obstacle-in-lane overtaking scenario: `ego` vehicle, static
`obstacle`, `oncoming` vehicle, original driving lane `origLane`, opposite lane `oppLane`, and the
enclosing two-lane `road`. -/
inductive P2Node : Type
  /-- Automated driving ego-vehicle performing obstacle avoidance. -/ | ego : P2Node
  /-- Stationary obstacle blocking `origLane`. -/ | obstacle : P2Node
  /-- Oncoming traffic vehicle travelling on `oppLane`. -/ | oncoming : P2Node
  /-- Original driving lane containing the obstacle. -/ | origLane : P2Node
  /-- Opposite traffic lane used for passing the obstacle. -/ | oppLane : P2Node
  /-- Two-lane city road containing both `origLane` and `oppLane`. -/ | road : P2Node
  deriving DecidableEq, Repr

/-- `P2Node` has six vertices. -/
instance instFintypeP2Node : Fintype P2Node where
  elems := {.ego, .obstacle, .oncoming, .origLane, .oppLane, .road}
  complete u := by cases u <;> simp

/-- Object class assignment for `P2Node`. -/
@[expose, reducible] def p2NodeType : P2Node → AutoClass
  | .ego | .oncoming => .vehicle | .obstacle => .staticObj
  | .origLane | .oppLane => .lane | .road => .road

/-- Directed edges of obstacle-avoidance phase 1 (approach on `origLane`). -/
inductive P2Phase1Edge : P2Node → P2Node → Type
  /-- `origLane --isPartOf--> road`. -/ | origPartRoad : P2Phase1Edge .origLane .road
  /-- `oppLane --isPartOf--> road`. -/ | oppPartRoad : P2Phase1Edge .oppLane .road
  /-- `ego --isIn--> origLane`. -/ | egoInOrig : P2Phase1Edge .ego .origLane
  /-- `obstacle --isIn--> origLane`. -/ | obsInOrig : P2Phase1Edge .obstacle .origLane
  /-- `oncoming --isIn--> oppLane`. -/ | oncInOpp : P2Phase1Edge .oncoming .oppLane
  /-- `obstacle --inFrontOf--> ego`. -/ | obsInFrontEgo : P2Phase1Edge .obstacle .ego
  deriving DecidableEq

/-- Directed heterogeneous graph for obstacle-avoidance phase 1 (approaching obstacle). -/
@[expose, reducible] def p2Phase1Graph : DirectedHeteroGraph automotiveOM :=
  mkAutoGraph P2Phase1Edge p2NodeType
    (fun | .origPartRoad | .oppPartRoad => .isPartOf
         | .egoInOrig | .obsInOrig | .oncInOpp => .isIn | .obsInFrontEgo => .inFrontOf)
    (fun e ↦ by cases e <;> simp [autoAllowedRel, p2NodeType])

/-- Abstract Scene Graph for obstacle-avoidance phase 1 (approach): `ego` approaches static
`obstacle` ($v_{\mathrm{obs}} = 0$) in `origLane` with $0 < v_{\mathrm{ego}} \le 30$, oncoming
traffic on `oppLane` satisfies $-30 \le v_{\mathrm{onc}} < 0$, Euclidean separation satisfies
$\mathrm{dist}(\mathrm{ego}, \mathrm{obstacle}) \ge 5\;\mathrm{m}$, and all footprints satisfy
2D geometric containment. -/
@[expose, reducible] def p2Phase1ASG : AbstractSceneGraph automotiveOM where
  graph := p2Phase1Graph
  preds :=
    { p2Phase1Graph.unaryAttrEqFormula .obstacle AutoFuncSym.getObsVel AutoFuncSym.zeroVel,
      p2Phase1Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
      p2Phase1Graph.unaryAttrRelFormula .oncoming AutoFuncSym.getVehVel AutoPredSym.oncomingVel,
      p2Phase1Graph.binaryFuncRelFormula .ego .obstacle
        AutoFuncSym.distVehObs AutoFuncSym.dist5 AutoPredSym.distGe,
      p2Phase1Graph.binaryObjFormula .ego .origLane AutoPredSym.vehInLane,
      p2Phase1Graph.binaryObjFormula .obstacle .origLane AutoPredSym.obsInLane,
      p2Phase1Graph.binaryObjFormula .oncoming .oppLane AutoPredSym.vehInLane,
      p2Phase1Graph.binaryObjFormula .origLane .road AutoPredSym.laneSubRoad,
      p2Phase1Graph.binaryObjFormula .oppLane .road AutoPredSym.laneSubRoad }

/-- Directed edges of obstacle-avoidance phase 2 (`ego` changing lane from `origLane` to
`oppLane`). -/
inductive P2Phase2Edge : P2Node → P2Node → Type
  /-- `origLane --isPartOf--> road`. -/ | origPartRoad : P2Phase2Edge .origLane .road
  /-- `oppLane --isPartOf--> road`. -/ | oppPartRoad : P2Phase2Edge .oppLane .road
  /-- `ego --isIn--> origLane`. -/ | egoInOrig : P2Phase2Edge .ego .origLane
  /-- `ego --isIn--> oppLane`. -/ | egoInOpp : P2Phase2Edge .ego .oppLane
  /-- `obstacle --isIn--> origLane`. -/ | obsInOrig : P2Phase2Edge .obstacle .origLane
  /-- `oncoming --isIn--> oppLane`. -/ | oncInOpp : P2Phase2Edge .oncoming .oppLane
  /-- `oncoming --inFrontOf--> ego`. -/ | oncInFrontEgo : P2Phase2Edge .oncoming .ego
  deriving DecidableEq

/-- Directed heterogeneous graph for obstacle-avoidance phase 2 (lane-change into `oppLane`). -/
@[expose, reducible] def p2Phase2Graph : DirectedHeteroGraph automotiveOM :=
  mkAutoGraph P2Phase2Edge p2NodeType
    (fun | .origPartRoad | .oppPartRoad => .isPartOf
         | .egoInOrig | .egoInOpp | .obsInOrig | .oncInOpp => .isIn
         | .oncInFrontEgo => .inFrontOf)
    (fun e ↦ by cases e <;> simp [autoAllowedRel, p2NodeType])

/-- Abstract Scene Graph for obstacle-avoidance phase 2 (lane-change): `ego` transitions into
`oppLane` maintaining $\mathrm{dist}(\mathrm{ego}, \mathrm{oncoming}) \ge 30\;\mathrm{m}$ and
$\mathrm{dist}(\mathrm{ego}, \mathrm{obstacle}) \ge 5\;\mathrm{m}$. -/
@[expose, reducible] def p2Phase2ASG : AbstractSceneGraph automotiveOM where
  graph := p2Phase2Graph
  preds :=
    { p2Phase2Graph.unaryAttrEqFormula .obstacle AutoFuncSym.getObsVel AutoFuncSym.zeroVel,
      p2Phase2Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
      p2Phase2Graph.unaryAttrRelFormula .oncoming AutoFuncSym.getVehVel AutoPredSym.oncomingVel,
      p2Phase2Graph.binaryFuncRelFormula .ego .oncoming
        AutoFuncSym.distVehVeh AutoFuncSym.dist30 AutoPredSym.distGe,
      p2Phase2Graph.binaryFuncRelFormula .ego .obstacle
        AutoFuncSym.distVehObs AutoFuncSym.dist5 AutoPredSym.distGe }

/-- Directed edges of obstacle-avoidance phase 3 (`ego` passing obstacle on `oppLane`). -/
inductive P2Phase3Edge : P2Node → P2Node → Type
  /-- `origLane --isPartOf--> road`. -/ | origPartRoad : P2Phase3Edge .origLane .road
  /-- `oppLane --isPartOf--> road`. -/ | oppPartRoad : P2Phase3Edge .oppLane .road
  /-- `ego --isIn--> oppLane`. -/ | egoInOpp : P2Phase3Edge .ego .oppLane
  /-- `obstacle --isIn--> origLane`. -/ | obsInOrig : P2Phase3Edge .obstacle .origLane
  /-- `oncoming --isIn--> oppLane`. -/ | oncInOpp : P2Phase3Edge .oncoming .oppLane
  /-- `oncoming --inFrontOf--> ego`. -/ | oncInFrontEgo : P2Phase3Edge .oncoming .ego
  deriving DecidableEq

/-- Directed heterogeneous graph for obstacle-avoidance phase 3 (pass-by on `oppLane`). -/
@[expose, reducible] def p2Phase3Graph : DirectedHeteroGraph automotiveOM :=
  mkAutoGraph P2Phase3Edge p2NodeType
    (fun | .origPartRoad | .oppPartRoad => .isPartOf
         | .egoInOpp | .obsInOrig | .oncInOpp => .isIn | .oncInFrontEgo => .inFrontOf)
    (fun e ↦ by cases e <;> simp [autoAllowedRel, p2NodeType])

/-- Abstract Scene Graph for obstacle-avoidance phase 3 (pass-by): `ego` is completely on `oppLane`
($\mathrm{pos}(\mathrm{ego}) \in \mathrm{region}(\mathrm{oppLane})$), maintaining Euclidean
distances $\mathrm{dist}(\mathrm{ego}, \mathrm{oncoming}) \ge 30\;\mathrm{m}$ and lateral clearance
$\mathrm{dist}(\mathrm{ego}, \mathrm{obstacle}) \ge 2\;\mathrm{m}$. -/
@[expose, reducible] def p2Phase3ASG : AbstractSceneGraph automotiveOM where
  graph := p2Phase3Graph
  preds :=
    { p2Phase3Graph.unaryAttrEqFormula .obstacle AutoFuncSym.getObsVel AutoFuncSym.zeroVel,
      p2Phase3Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
      p2Phase3Graph.unaryAttrRelFormula .oncoming AutoFuncSym.getVehVel AutoPredSym.oncomingVel,
      p2Phase3Graph.binaryFuncRelFormula .ego .oncoming
        AutoFuncSym.distVehVeh AutoFuncSym.dist30 AutoPredSym.distGe,
      p2Phase3Graph.binaryFuncRelFormula .ego .obstacle
        AutoFuncSym.distVehObs AutoFuncSym.dist2 AutoPredSym.distGe,
      p2Phase3Graph.binaryObjFormula .ego .oppLane AutoPredSym.vehInLane }

/-- Directed edges of obstacle-avoidance phase 4 (`ego` ahead of `obstacle`, returning from
`oppLane` to `origLane`). -/
inductive P2Phase4Edge : P2Node → P2Node → Type
  /-- `origLane --isPartOf--> road`. -/ | origPartRoad : P2Phase4Edge .origLane .road
  /-- `oppLane --isPartOf--> road`. -/ | oppPartRoad : P2Phase4Edge .oppLane .road
  /-- `ego --isIn--> oppLane`. -/ | egoInOpp : P2Phase4Edge .ego .oppLane
  /-- `ego --isIn--> origLane`. -/ | egoInOrig : P2Phase4Edge .ego .origLane
  /-- `obstacle --isIn--> origLane`. -/ | obsInOrig : P2Phase4Edge .obstacle .origLane
  /-- `oncoming --isIn--> oppLane`. -/ | oncInOpp : P2Phase4Edge .oncoming .oppLane
  /-- `ego --inFrontOf--> obstacle`. -/ | egoInFrontObs : P2Phase4Edge .ego .obstacle
  /-- `oncoming --inFrontOf--> ego`. -/ | oncInFrontEgo : P2Phase4Edge .oncoming .ego
  deriving DecidableEq

/-- Directed heterogeneous graph for obstacle-avoidance phase 4 (lane-return to `origLane`). -/
@[expose, reducible] def p2Phase4Graph : DirectedHeteroGraph automotiveOM :=
  mkAutoGraph P2Phase4Edge p2NodeType
    (fun | .origPartRoad | .oppPartRoad => .isPartOf
         | .egoInOpp | .egoInOrig | .obsInOrig | .oncInOpp => .isIn
         | .egoInFrontObs | .oncInFrontEgo => .inFrontOf)
    (fun e ↦ by cases e <;> simp [autoAllowedRel, p2NodeType])

/-- Abstract Scene Graph for obstacle-avoidance phase 4 (lane-return): `ego` has passed `obstacle`
by at least $5\;\mathrm{m}$ ($\mathrm{dist}(\mathrm{ego}, \mathrm{obstacle}) \ge 5\;\mathrm{m}$)
and returns toward `origLane` while maintaining $\mathrm{dist}(\mathrm{ego}, \mathrm{oncoming}) \ge
20\;\mathrm{m}$. -/
@[expose, reducible] def p2Phase4ASG : AbstractSceneGraph automotiveOM where
  graph := p2Phase4Graph
  preds :=
    { p2Phase4Graph.unaryAttrEqFormula .obstacle AutoFuncSym.getObsVel AutoFuncSym.zeroVel,
      p2Phase4Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
      p2Phase4Graph.unaryAttrRelFormula .oncoming AutoFuncSym.getVehVel AutoPredSym.oncomingVel,
      p2Phase4Graph.binaryFuncRelFormula .ego .obstacle
        AutoFuncSym.distVehObs AutoFuncSym.dist5 AutoPredSym.distGe,
      p2Phase4Graph.binaryFuncRelFormula .ego .oncoming
        AutoFuncSym.distVehVeh AutoFuncSym.dist20 AutoPredSym.distGe }

/-- Directed edges of obstacle-avoidance phase 5 (`ego` back on `origLane` ahead of `obstacle`). -/
inductive P2Phase5Edge : P2Node → P2Node → Type
  /-- `origLane --isPartOf--> road`. -/ | origPartRoad : P2Phase5Edge .origLane .road
  /-- `oppLane --isPartOf--> road`. -/ | oppPartRoad : P2Phase5Edge .oppLane .road
  /-- `ego --isIn--> origLane`. -/ | egoInOrig : P2Phase5Edge .ego .origLane
  /-- `obstacle --isIn--> origLane`. -/ | obsInOrig : P2Phase5Edge .obstacle .origLane
  /-- `oncoming --isIn--> oppLane`. -/ | oncInOpp : P2Phase5Edge .oncoming .oppLane
  /-- `ego --inFrontOf--> obstacle`. -/ | egoInFrontObs : P2Phase5Edge .ego .obstacle
  deriving DecidableEq

/-- Directed heterogeneous graph for obstacle-avoidance phase 5 (continuing ahead on `origLane`). -/
@[expose, reducible] def p2Phase5Graph : DirectedHeteroGraph automotiveOM :=
  mkAutoGraph P2Phase5Edge p2NodeType
    (fun | .origPartRoad | .oppPartRoad => .isPartOf
         | .egoInOrig | .obsInOrig | .oncInOpp => .isIn | .egoInFrontObs => .inFrontOf)
    (fun e ↦ by cases e <;> simp [autoAllowedRel, p2NodeType])

/-- Abstract Scene Graph for obstacle-avoidance phase 5 (move ahead): `ego` is completely back on
`origLane` ($\mathrm{pos}(\mathrm{ego}) \in \mathrm{region}(\mathrm{origLane})$) and drives ahead
with $0 < v_{\mathrm{ego}} \le 30$ past the static `obstacle` ($v_{\mathrm{obs}} = 0$). -/
@[expose, reducible] def p2Phase5ASG : AbstractSceneGraph automotiveOM where
  graph := p2Phase5Graph
  preds :=
    { p2Phase5Graph.unaryAttrEqFormula .obstacle AutoFuncSym.getObsVel AutoFuncSym.zeroVel,
      p2Phase5Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
      p2Phase5Graph.binaryObjFormula .ego .origLane AutoPredSym.vehInLane }

/-! ### 6. Graph Rigidity of All Five Obstacle-Avoidance Phases -/

private lemma p2_subsingleton_iso {E : P2Node → P2Node → Type}
    (h_sub : ∀ u v : P2Node, Subsingleton (E u v))
    {et : ∀ {u v : P2Node}, E u v → AutoRel}
    {ea : ∀ {u v : P2Node} (e : E u v),
      automotiveOM.allowedRel (et e) (p2NodeType u) (p2NodeType v)}
    (e_obs : E .obstacle .origLane) (h_opp_empty : IsEmpty (E .obstacle .oppLane))
    (h_veh_no_swap : ∀ iso : (mkAutoGraph E p2NodeType et ea).Iso (mkAutoGraph E p2NodeType et ea),
      iso.nodeEquiv .origLane = .origLane →
        ¬ (iso.nodeEquiv .ego = .oncoming ∧ iso.nodeEquiv .oncoming = .ego)) :
    Subsingleton ((mkAutoGraph E p2NodeType et ea).Iso (mkAutoGraph E p2NodeType et ea)) := by
  refine subsingleton_iso_of_node_id h_sub (fun iso u ↦ ?_)
  have hobs := iso_fix_of_unique_type iso .obstacle (fun v hv ↦ by
    cases v <;> first | rfl | cases hv)
  have hroad := iso_fix_of_unique_type iso .road (fun v hv ↦ by
    cases v <;> first | rfl | cases hv)
  have horig_ne : iso.nodeEquiv .origLane ≠ .oppLane := fun horig ↦
    h_opp_empty.false (@Quiver.Hom.cast P2Node ⟨E⟩ _ _ _ _ hobs horig
      (iso.edgeEquiv .obstacle .origLane e_obs))
  have hlanes := iso_fix_pair_of_two_of_type iso (a := .origLane) (b := .oppLane)
    P2Node.noConfusion rfl
    (fun x hx ↦ by cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hx)
    (fun h ↦ horig_ne h.1)
  have hveh := iso_fix_pair_of_two_of_type iso (a := .ego) (b := .oncoming)
    P2Node.noConfusion rfl
    (fun x hx ↦ by cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hx)
    (h_veh_no_swap iso hlanes.1)
  cases u with
  | ego => exact hveh.1 | oncoming => exact hveh.2 | obstacle => exact hobs
  | origLane => exact hlanes.1 | oppLane => exact hlanes.2 | road => exact hroad

/-- Graph automorphism rigidity of `p2Phase1ASG.graph`. -/
instance instSubsingletonP2Phase1GraphIso :
    Subsingleton (p2Phase1ASG.graph.Iso p2Phase1ASG.graph) :=
  p2_subsingleton_iso (fun _ _ ↦ ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩)
    P2Phase1Edge.obsInOrig ⟨fun e ↦ by cases e⟩
    (fun iso horig h ↦ iso_ne_of_edge_to_fixed (u₂ := .oncoming) iso P2Phase1Edge.egoInOrig
      ⟨fun e ↦ by cases e⟩ horig h.1)

/-- Graph automorphism rigidity of `p2Phase2ASG.graph`. -/
instance instSubsingletonP2Phase2GraphIso :
    Subsingleton (p2Phase2ASG.graph.Iso p2Phase2ASG.graph) :=
  p2_subsingleton_iso (fun _ _ ↦ ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩)
    P2Phase2Edge.obsInOrig ⟨fun e ↦ by cases e⟩
    (fun iso _ h ↦ iso_no_swap_of_asym_edge iso P2Phase2Edge.oncInFrontEgo
      ⟨fun e ↦ by cases e⟩ ⟨h.2, h.1⟩)

/-- Graph automorphism rigidity of `p2Phase3ASG.graph`. -/
instance instSubsingletonP2Phase3GraphIso :
    Subsingleton (p2Phase3ASG.graph.Iso p2Phase3ASG.graph) :=
  p2_subsingleton_iso (fun _ _ ↦ ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩)
    P2Phase3Edge.obsInOrig ⟨fun e ↦ by cases e⟩
    (fun iso _ h ↦ iso_no_swap_of_asym_edge iso P2Phase3Edge.oncInFrontEgo
      ⟨fun e ↦ by cases e⟩ ⟨h.2, h.1⟩)

/-- Graph automorphism rigidity of `p2Phase4ASG.graph`. -/
instance instSubsingletonP2Phase4GraphIso :
    Subsingleton (p2Phase4ASG.graph.Iso p2Phase4ASG.graph) :=
  p2_subsingleton_iso (fun _ _ ↦ ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩)
    P2Phase4Edge.obsInOrig ⟨fun e ↦ by cases e⟩
    (fun iso _ h ↦ iso_no_swap_of_asym_edge iso P2Phase4Edge.oncInFrontEgo
      ⟨fun e ↦ by cases e⟩ ⟨h.2, h.1⟩)

/-- Graph automorphism rigidity of `p2Phase5ASG.graph`. -/
instance instSubsingletonP2Phase5GraphIso :
    Subsingleton (p2Phase5ASG.graph.Iso p2Phase5ASG.graph) :=
  p2_subsingleton_iso (fun _ _ ↦ ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩)
    P2Phase5Edge.obsInOrig ⟨fun e ↦ by cases e⟩
    (fun iso horig h ↦ iso_ne_of_edge_to_fixed (u₂ := .oncoming) iso P2Phase5Edge.egoInOrig
      ⟨fun e ↦ by cases e⟩ horig h.1)

/-! ### 7. Joint Five-Phase Euclidean $\mathbb{R}^2$ Maneuver Non-Vacuity -/

/-- Original driving lane footprint $\mathbb{R} \times [0, 3.5] \subseteq \mathbb{R}^2$. -/
@[expose] def p2OrigLaneRegion : Set (EuclideanSpace ℝ (Fin 2)) := horizontalStripRegion 0 3.5

/-- Opposite oncoming lane footprint $\mathbb{R} \times [3.5, 7] \subseteq \mathbb{R}^2$. -/
@[expose] def p2OppLaneRegion : Set (EuclideanSpace ℝ (Fin 2)) := horizontalStripRegion 3.5 7

/-- Two-lane city road footprint $\mathbb{R} \times [0, 7] \subseteq \mathbb{R}^2$. -/
@[expose] def p2RoadRegion : Set (EuclideanSpace ℝ (Fin 2)) := horizontalStripRegion 0 7

/-- The union of `p2OrigLaneRegion` and `p2OppLaneRegion` equals `p2RoadRegion`. -/
theorem p2OrigLane_union_oppLane_eq_road :
    p2OrigLaneRegion ∪ p2OppLaneRegion = p2RoadRegion := by
  ext p
  simp only [Set.mem_union, p2OrigLaneRegion, p2OppLaneRegion, p2RoadRegion,
    mem_horizontalStripRegion_iff]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact (le_total (p 1) 3.5).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, h1⟩)

/-- Parameterized Euclidean $\mathbb{R}^2$ valuation on `P2Node` for given `ego` and `oncoming`
positions, static `obstacle` at $(50, 1.75)$ ($v = 0$), `ego` speed $25\;\mathrm{km}/\mathrm{h}$,
and `oncoming` velocity $-25\;\mathrm{km}/\mathrm{h}$. -/
@[expose] noncomputable def mkP2Snapshot (egoPos oncPos : EuclideanSpace ℝ (Fin 2)) :
    ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u)
  | .ego => mkVehicleRecord egoPos 25 0 | .obstacle => mkStaticObjRecord !₂[50, 1.75] 0
  | .oncoming => mkVehicleRecord oncPos (-25) 0 | .origLane => mkLaneRecord p2OrigLaneRegion
  | .oppLane => mkLaneRecord p2OppLaneRegion | .road => mkRoadRecord p2RoadRegion

/-- Phase 1 snapshot: `ego` at $(40, 1.75)$, `oncoming` at $(98, 5.25)$. -/
@[expose] noncomputable def p2Step1Attrs : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u) :=
  mkP2Snapshot !₂[40, 1.75] !₂[98, 5.25]

/-- Phase 2 snapshot: `ego` crossing lane boundary at $(44, 3.5)$, `oncoming` at $(92, 5.25)$. -/
@[expose] noncomputable def p2Step2Attrs : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u) :=
  mkP2Snapshot !₂[44, 3.5] !₂[92, 5.25]

/-- Phase 3 snapshot: `ego` passing obstacle on `oppLane` at $(50, 5.25)$, `oncoming` at
$(86, 5.25)$. -/
@[expose] noncomputable def p2Step3Attrs : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u) :=
  mkP2Snapshot !₂[50, 5.25] !₂[86, 5.25]

/-- Phase 4 snapshot: `ego` returning across lane boundary at $(56, 3.5)$, `oncoming` at
$(80, 5.25)$. -/
@[expose] noncomputable def p2Step4Attrs : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u) :=
  mkP2Snapshot !₂[56, 3.5] !₂[80, 5.25]

/-- Phase 5 snapshot: `ego` back on `origLane` at $(62, 1.75)$, `oncoming` at $(74, 5.25)$. -/
@[expose] noncomputable def p2Step5Attrs : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u) :=
  mkP2Snapshot !₂[62, 1.75] !₂[74, 5.25]

/-- Five-snapshot concrete Euclidean $\mathbb{R}^2$ maneuver realizing all five phases of the
obstacle-in-lane avoidance specification. -/
@[expose]
noncomputable def p2Maneuver : Fin 5 → ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u)
  | 0 => p2Step1Attrs | 1 => p2Step2Attrs | 2 => p2Step3Attrs
  | 3 => p2Step4Attrs | 4 => p2Step5Attrs

/-- Complete `ConcreteTrafficScene` induced by each snapshot of `p2Maneuver`. -/
@[expose] noncomputable def p2Scene (k : Fin 5) : ConcreteTrafficScene automotiveInterp :=
  ConcreteTrafficScene.ofTotal automotiveInterp P2Node p2NodeType (p2Maneuver k)

/-- Every concrete traffic scene along `p2Maneuver` is attribute-complete. -/
theorem p2Scene_isComplete (k : Fin 5) : (p2Scene k).IsComplete :=
  ConcreteTrafficScene.isComplete_ofTotal automotiveInterp P2Node p2NodeType (p2Maneuver k)

private lemma holds_ego_vel_25 : 0 < (25 : ℝ) ∧ (25 : ℝ) ≤ citySpeedLimitKmh := by
  norm_num [citySpeedLimitKmh]

private lemma holds_onc_vel_neg25 : (-25 : ℝ) < 0 ∧ -citySpeedLimitKmh ≤ (-25 : ℝ) := by
  norm_num [citySpeedLimitKmh]

/-- Snapshot 1 of `p2Maneuver` satisfies `p2Phase1ASG` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem satisfies_p2Phase1_step1 : p2Phase1ASG.SatisfiesAttrs automotiveInterp p2Step1Attrs := by
  rintro φ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact (p2Phase1Graph.realize_unaryAttrEqFormula automotiveInterp p2Step1Attrs _ _ _).mpr rfl
  · exact (p2Phase1Graph.realize_unaryAttrRelFormula automotiveInterp p2Step1Attrs _ _ _).mpr
      holds_ego_vel_25
  · exact (p2Phase1Graph.realize_unaryAttrRelFormula automotiveInterp p2Step1Attrs _ _ _).mpr
      holds_onc_vel_neg25
  · exact (p2Phase1Graph.realize_binaryFuncRelFormula automotiveInterp p2Step1Attrs _ _ _ _ _).mpr
      (le_dist_of_sq (c := 5) (by norm_num) (by norm_num))
  · exact (p2Phase1Graph.realize_binaryObjFormula automotiveInterp p2Step1Attrs _ _ _).mpr
      (mem_strip_of_bounds (by norm_num))
  · exact (p2Phase1Graph.realize_binaryObjFormula automotiveInterp p2Step1Attrs _ _ _).mpr
      (mem_strip_of_bounds (by norm_num))
  · exact (p2Phase1Graph.realize_binaryObjFormula automotiveInterp p2Step1Attrs _ _ _).mpr
      (mem_strip_of_bounds (by norm_num))
  · exact (p2Phase1Graph.realize_binaryObjFormula automotiveInterp p2Step1Attrs _ _ _).mpr
      (horizontalStripRegion_mono (le_refl 0) (by norm_num))
  · exact (p2Phase1Graph.realize_binaryObjFormula automotiveInterp p2Step1Attrs _ _ _).mpr
      (horizontalStripRegion_mono (by norm_num) (le_refl 7))

/-- Snapshot 2 of `p2Maneuver` satisfies `p2Phase2ASG` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem satisfies_p2Phase2_step2 : p2Phase2ASG.SatisfiesAttrs automotiveInterp p2Step2Attrs := by
  rintro φ (rfl | rfl | rfl | rfl | rfl)
  · exact (p2Phase2Graph.realize_unaryAttrEqFormula automotiveInterp p2Step2Attrs _ _ _).mpr rfl
  · exact (p2Phase2Graph.realize_unaryAttrRelFormula automotiveInterp p2Step2Attrs _ _ _).mpr
      holds_ego_vel_25
  · exact (p2Phase2Graph.realize_unaryAttrRelFormula automotiveInterp p2Step2Attrs _ _ _).mpr
      holds_onc_vel_neg25
  · exact (p2Phase2Graph.realize_binaryFuncRelFormula automotiveInterp p2Step2Attrs _ _ _ _ _).mpr
      (le_dist_of_sq (c := 30) (by norm_num) (by norm_num))
  · exact (p2Phase2Graph.realize_binaryFuncRelFormula automotiveInterp p2Step2Attrs _ _ _ _ _).mpr
      (le_dist_of_sq (c := 5) (by norm_num) (by norm_num))

/-- Snapshot 3 of `p2Maneuver` satisfies `p2Phase3ASG` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem satisfies_p2Phase3_step3 : p2Phase3ASG.SatisfiesAttrs automotiveInterp p2Step3Attrs := by
  rintro φ (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact (p2Phase3Graph.realize_unaryAttrEqFormula automotiveInterp p2Step3Attrs _ _ _).mpr rfl
  · exact (p2Phase3Graph.realize_unaryAttrRelFormula automotiveInterp p2Step3Attrs _ _ _).mpr
      holds_ego_vel_25
  · exact (p2Phase3Graph.realize_unaryAttrRelFormula automotiveInterp p2Step3Attrs _ _ _).mpr
      holds_onc_vel_neg25
  · exact (p2Phase3Graph.realize_binaryFuncRelFormula automotiveInterp p2Step3Attrs _ _ _ _ _).mpr
      (le_dist_of_sq (c := 30) (by norm_num) (by norm_num))
  · exact (p2Phase3Graph.realize_binaryFuncRelFormula automotiveInterp p2Step3Attrs _ _ _ _ _).mpr
      (le_dist_of_sq (c := 2) (by norm_num) (by norm_num))
  · exact (p2Phase3Graph.realize_binaryObjFormula automotiveInterp p2Step3Attrs _ _ _).mpr
      (mem_strip_of_bounds (by norm_num))

/-- Snapshot 4 of `p2Maneuver` satisfies `p2Phase4ASG` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem satisfies_p2Phase4_step4 : p2Phase4ASG.SatisfiesAttrs automotiveInterp p2Step4Attrs := by
  rintro φ (rfl | rfl | rfl | rfl | rfl)
  · exact (p2Phase4Graph.realize_unaryAttrEqFormula automotiveInterp p2Step4Attrs _ _ _).mpr rfl
  · exact (p2Phase4Graph.realize_unaryAttrRelFormula automotiveInterp p2Step4Attrs _ _ _).mpr
      holds_ego_vel_25
  · exact (p2Phase4Graph.realize_unaryAttrRelFormula automotiveInterp p2Step4Attrs _ _ _).mpr
      holds_onc_vel_neg25
  · exact (p2Phase4Graph.realize_binaryFuncRelFormula automotiveInterp p2Step4Attrs _ _ _ _ _).mpr
      (le_dist_of_sq (c := 5) (by norm_num) (by norm_num))
  · exact (p2Phase4Graph.realize_binaryFuncRelFormula automotiveInterp p2Step4Attrs _ _ _ _ _).mpr
      (le_dist_of_sq (c := 20) (by norm_num) (by norm_num))

/-- Snapshot 5 of `p2Maneuver` satisfies `p2Phase5ASG` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem satisfies_p2Phase5_step5 : p2Phase5ASG.SatisfiesAttrs automotiveInterp p2Step5Attrs := by
  rintro φ (rfl | rfl | rfl)
  · exact (p2Phase5Graph.realize_unaryAttrEqFormula automotiveInterp p2Step5Attrs _ _ _).mpr rfl
  · exact (p2Phase5Graph.realize_unaryAttrRelFormula automotiveInterp p2Step5Attrs _ _ _).mpr
      holds_ego_vel_25
  · exact (p2Phase5Graph.realize_binaryObjFormula automotiveInterp p2Step5Attrs _ _ _).mpr
      (mem_strip_of_bounds (by norm_num))

/-- Joint five-phase Euclidean $\mathbb{R}^2$ maneuver non-vacuity: `p2Maneuver` sequentially
satisfies `p2Phase1ASG` through `p2Phase5ASG` with strictly increasing `ego` $x$-coordinate and
strictly decreasing `oncoming` $x$-coordinate. -/
theorem p2_maneuver_satisfies_all_phases :
    p2Phase1ASG.SatisfiesAttrs automotiveInterp (p2Maneuver 0) ∧
    p2Phase2ASG.SatisfiesAttrs automotiveInterp (p2Maneuver 1) ∧
    p2Phase3ASG.SatisfiesAttrs automotiveInterp (p2Maneuver 2) ∧
    p2Phase4ASG.SatisfiesAttrs automotiveInterp (p2Maneuver 3) ∧
    p2Phase5ASG.SatisfiesAttrs automotiveInterp (p2Maneuver 4) ∧
    StrictMono (fun k : Fin 5 ↦ p2Maneuver k .ego .vehPos 0) ∧
    StrictAnti (fun k : Fin 5 ↦ p2Maneuver k .oncoming .vehPos 0) := by
  refine ⟨satisfies_p2Phase1_step1, satisfies_p2Phase2_step2, satisfies_p2Phase3_step3,
    satisfies_p2Phase4_step4, satisfies_p2Phase5_step5, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) |
        (dsimp [p2Maneuver, p2Step1Attrs, p2Step2Attrs, p2Step3Attrs, p2Step4Attrs, p2Step5Attrs,
          mkP2Snapshot, mkVehicleRecord]; norm_num)
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) |
        (dsimp [p2Maneuver, p2Step1Attrs, p2Step2Attrs, p2Step3Attrs, p2Step4Attrs, p2Step5Attrs,
          mkP2Snapshot, mkVehicleRecord]; norm_num)

/-! ### 8. Safety Threshold Sharpness and Topological Lane-Interior Phase Separation -/

/-- General rejection for `p2Phase2ASG` when oncoming Euclidean distance is below $30$. -/
theorem not_satisfies_p2Phase2_of_onc_dist_lt_30
    (ρ : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u))
    (hdist : dist (ρ .ego .vehPos) (ρ .oncoming .vehPos) < 30) :
    ¬ p2Phase2ASG.SatisfiesAttrs automotiveInterp ρ := by
  intro h
  have hge : (30 : ℝ) ≤ dist (ρ .ego .vehPos) (ρ .oncoming .vehPos) :=
    (p2Phase2Graph.realize_binaryFuncRelFormula automotiveInterp ρ _ _ _ _ _).mp
      (h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  linarith

/-- General rejection for `p2Phase3ASG` when oncoming Euclidean distance is below $30$. -/
theorem not_satisfies_p2Phase3_of_onc_dist_lt_30
    (ρ : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u))
    (hdist : dist (ρ .ego .vehPos) (ρ .oncoming .vehPos) < 30) :
    ¬ p2Phase3ASG.SatisfiesAttrs automotiveInterp ρ := by
  intro h
  have hge : (30 : ℝ) ≤ dist (ρ .ego .vehPos) (ρ .oncoming .vehPos) :=
    (p2Phase3Graph.realize_binaryFuncRelFormula automotiveInterp ρ _ _ _ _ _).mp
      (h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  linarith

/-- General rejection for `p2Phase3ASG` when obstacle clearance is below $2\;\mathrm{m}$. -/
theorem not_satisfies_p2Phase3_of_obs_dist_lt_2
    (ρ : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u))
    (hdist : dist (ρ .ego .vehPos) (ρ .obstacle .obsPos) < 2) :
    ¬ p2Phase3ASG.SatisfiesAttrs automotiveInterp ρ := by
  intro h
  have hge : (2 : ℝ) ≤ dist (ρ .ego .vehPos) (ρ .obstacle .obsPos) :=
    (p2Phase3Graph.realize_binaryFuncRelFormula automotiveInterp ρ _ _ _ _ _).mp
      (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  linarith

/-- General rejection for `p2Phase4ASG` when oncoming Euclidean distance is below $20$. -/
theorem not_satisfies_p2Phase4_of_onc_dist_lt_20
    (ρ : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u))
    (hdist : dist (ρ .ego .vehPos) (ρ .oncoming .vehPos) < 20) :
    ¬ p2Phase4ASG.SatisfiesAttrs automotiveInterp ρ := by
  intro h
  have hge : (20 : ℝ) ≤ dist (ρ .ego .vehPos) (ρ .oncoming .vehPos) :=
    (p2Phase4Graph.realize_binaryFuncRelFormula automotiveInterp ρ _ _ _ _ _).mp
      (h _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  linarith

/-- General rejection across `p2Phase3ASG` when the obstacle is non-stationary ($v \neq 0$). -/
theorem not_satisfies_p2Phase3_of_moving_obstacle
    (ρ : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u))
    (hvel : ρ .obstacle .obsVel ≠ 0) :
    ¬ p2Phase3ASG.SatisfiesAttrs automotiveInterp ρ := by
  intro h
  exact hvel ((p2Phase3Graph.realize_unaryAttrEqFormula automotiveInterp ρ _ _ _).mp
    (h _ (Or.inl rfl)))

/-- Unsafe phase-2 configuration (`oncoming` at $(70, 5.25)$, distance $< 30\;\mathrm{m}$). -/
@[expose] noncomputable def p2UnsafePhase2OncomingAttrs :
    ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u) :=
  mkP2Snapshot !₂[44, 3.5] !₂[70, 5.25]

/-- `p2UnsafePhase2OncomingAttrs` fails `p2Phase2ASG`. -/
theorem not_satisfies_p2Phase2_unsafeOncoming :
    ¬ p2Phase2ASG.SatisfiesAttrs automotiveInterp p2UnsafePhase2OncomingAttrs := by
  apply not_satisfies_p2Phase2_of_onc_dist_lt_30
  simp only [p2UnsafePhase2OncomingAttrs, mkP2Snapshot, mkVehicleRecord_pos]
  rw [euclideanPlane_dist_lt_iff (by norm_num)]; norm_num

/-- Unsafe phase-3 configuration (`oncoming` at $(75, 5.25)$, distance $25 < 30$). -/
@[expose] noncomputable def p2UnsafePhase3OncomingAttrs :
    ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u) :=
  mkP2Snapshot !₂[50, 5.25] !₂[75, 5.25]

/-- `p2UnsafePhase3OncomingAttrs` fails `p2Phase3ASG`. -/
theorem not_satisfies_p2Phase3_unsafeOncoming :
    ¬ p2Phase3ASG.SatisfiesAttrs automotiveInterp p2UnsafePhase3OncomingAttrs := by
  apply not_satisfies_p2Phase3_of_onc_dist_lt_30
  simp only [p2UnsafePhase3OncomingAttrs, mkP2Snapshot, mkVehicleRecord_pos]
  rw [euclideanPlane_dist_of_same_y]; norm_num

/-- Unsafe phase-3 lateral configuration (`ego` at $(50, 3.6)$, gap $1.85 < 2\;\mathrm{m}$). -/
@[expose] noncomputable def p2UnsafePhase3LateralAttrs :
    ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u) :=
  mkP2Snapshot !₂[50, 3.6] !₂[86, 5.25]

/-- `p2UnsafePhase3LateralAttrs` fails `p2Phase3ASG` due to insufficient lateral clearance. -/
theorem not_satisfies_p2Phase3_unsafeLateral :
    ¬ p2Phase3ASG.SatisfiesAttrs automotiveInterp p2UnsafePhase3LateralAttrs := by
  apply not_satisfies_p2Phase3_of_obs_dist_lt_2
  simp only [p2UnsafePhase3LateralAttrs, mkP2Snapshot, mkVehicleRecord_pos, mkStaticObjRecord_pos]
  rw [euclideanPlane_dist_of_same_x]; norm_num

/-- Unsafe phase-4 configuration (`oncoming` at $(70, 5.25)$, distance $< 20\;\mathrm{m}$). -/
@[expose] noncomputable def p2UnsafePhase4OncomingAttrs :
    ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u) :=
  mkP2Snapshot !₂[56, 3.5] !₂[70, 5.25]

/-- `p2UnsafePhase4OncomingAttrs` fails `p2Phase4ASG`. -/
theorem not_satisfies_p2Phase4_unsafeOncoming :
    ¬ p2Phase4ASG.SatisfiesAttrs automotiveInterp p2UnsafePhase4OncomingAttrs := by
  apply not_satisfies_p2Phase4_of_onc_dist_lt_20
  simp only [p2UnsafePhase4OncomingAttrs, mkP2Snapshot, mkVehicleRecord_pos]
  rw [euclideanPlane_dist_lt_iff (by norm_num)]; norm_num

/-- Concrete non-static obstacle configuration ($v_{\mathrm{obs}} = 2 \neq 0$). -/
@[expose]
noncomputable def p2MovingObstacleAttrs : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u)
  | .ego => mkVehicleRecord !₂[50, 5.25] 25 0 | .obstacle => mkStaticObjRecord !₂[50, 1.75] 2
  | .oncoming => mkVehicleRecord !₂[86, 5.25] (-25) 0 | .origLane => mkLaneRecord p2OrigLaneRegion
  | .oppLane => mkLaneRecord p2OppLaneRegion | .road => mkRoadRecord p2RoadRegion

/-- `p2MovingObstacleAttrs` fails `p2Phase3ASG` because `obstacle` has nonzero velocity. -/
theorem not_satisfies_p2Phase3_movingObstacle :
    ¬ p2Phase3ASG.SatisfiesAttrs automotiveInterp p2MovingObstacleAttrs :=
  not_satisfies_p2Phase3_of_moving_obstacle p2MovingObstacleAttrs
    (by norm_num [p2MovingObstacleAttrs, mkStaticObjRecord])

/-- Wrong-lane rejection: `p2Step5Attrs` (`ego` on `origLane` at $y = 1.75$) fails `p2Phase3ASG`. -/
theorem not_satisfies_p2Phase3_step5 :
    ¬ p2Phase3ASG.SatisfiesAttrs automotiveInterp p2Step5Attrs := by
  intro h
  have hmem : (!₂[62, 1.75] : EuclideanSpace ℝ (Fin 2)) ∈ p2OppLaneRegion :=
    (p2Phase3Graph.realize_binaryObjFormula automotiveInterp p2Step5Attrs _ _ _).mp
      (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  simp only [p2OppLaneRegion, mem_horizontalStripRegion_iff, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hmem
  linarith [hmem.1]

/-- Wrong-lane rejection: `p2Step3Attrs` (`ego` on `oppLane` at $y = 5.25$) fails `p2Phase5ASG`. -/
theorem not_satisfies_p2Phase5_step3 :
    ¬ p2Phase5ASG.SatisfiesAttrs automotiveInterp p2Step3Attrs := by
  intro h
  have hmem : (!₂[50, 5.25] : EuclideanSpace ℝ (Fin 2)) ∈ p2OrigLaneRegion :=
    (p2Phase5Graph.realize_binaryObjFormula automotiveInterp p2Step3Attrs _ _ _).mp
      (h _ (Or.inr (Or.inr rfl)))
  simp only [p2OrigLaneRegion, mem_horizontalStripRegion_iff, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hmem
  linarith [hmem.2]

/-- The topological interiors of `p2OrigLaneRegion` and `p2OppLaneRegion` in
`EuclideanSpace ℝ (Fin 2)` are disjoint. -/
theorem disjoint_interior_p2OrigLane_p2OppLane :
    Disjoint (interior p2OrigLaneRegion) (interior p2OppLaneRegion) :=
  disjoint_interior_adjacent_strips 0 3.5 7

private lemma not_mem_both_lanes_of_interior {p : EuclideanSpace ℝ (Fin 2)}
    (hint : p ∈ interior p2OrigLaneRegion ∪ interior p2OppLaneRegion)
    (hm_orig : p ∈ p2OrigLaneRegion) (hm_opp : p ∈ p2OppLaneRegion) : False := by
  rw [p2OrigLaneRegion, mem_horizontalStripRegion_iff] at hm_orig
  rw [p2OppLaneRegion, mem_horizontalStripRegion_iff] at hm_opp
  rcases hint with hi | hi
  · rw [p2OrigLaneRegion, mem_interior_horizontalStripRegion_iff] at hi; linarith [hi.2, hm_opp.1]
  · rw [p2OppLaneRegion, mem_interior_horizontalStripRegion_iff] at hi; linarith [hi.1, hm_orig.2]

/-- Topological lane-interior phase separation between `p2Phase3ASG` and `p2Phase1ASG`: on the
two-lane urban road (`origLane = p2OrigLaneRegion`, `oppLane = p2OppLaneRegion`), no valuation
whose `ego` position lies in the topological interior of either lane can simultaneously satisfy
`p2Phase3ASG` and `p2Phase1ASG`. -/
theorem p2Phase3_and_p2Phase1_interior_exclusive
    (ρ : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u))
    (horig : ρ .origLane .laneRegion = p2OrigLaneRegion)
    (hopp : ρ .oppLane .laneRegion = p2OppLaneRegion)
    (hint : ρ .ego .vehPos ∈ interior p2OrigLaneRegion ∪ interior p2OppLaneRegion) :
    ¬ (p2Phase3ASG.SatisfiesAttrs automotiveInterp ρ ∧
      p2Phase1ASG.SatisfiesAttrs automotiveInterp ρ) := fun ⟨h₃, h₁⟩ ↦
  not_mem_both_lanes_of_interior hint
    (horig ▸ (p2Phase1Graph.realize_binaryObjFormula automotiveInterp ρ _ _ _).mp
      (h₁ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (hopp ▸ (p2Phase3Graph.realize_binaryObjFormula automotiveInterp ρ _ _ _).mp
      (h₃ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- Topological lane-interior phase separation between `p2Phase3ASG` and `p2Phase5ASG`: on the
two-lane urban road (`origLane = p2OrigLaneRegion`, `oppLane = p2OppLaneRegion`), no valuation
whose `ego` position lies in the topological interior of either lane can simultaneously satisfy
`p2Phase3ASG` and `p2Phase5ASG`. -/
theorem p2Phase3_and_p2Phase5_interior_exclusive
    (ρ : ∀ u : P2Node, automotiveInterp.ObjDom (p2NodeType u))
    (horig : ρ .origLane .laneRegion = p2OrigLaneRegion)
    (hopp : ρ .oppLane .laneRegion = p2OppLaneRegion)
    (hint : ρ .ego .vehPos ∈ interior p2OrigLaneRegion ∪ interior p2OppLaneRegion) :
    ¬ (p2Phase3ASG.SatisfiesAttrs automotiveInterp ρ ∧
      p2Phase5ASG.SatisfiesAttrs automotiveInterp ρ) := fun ⟨h₃, h₅⟩ ↦
  not_mem_both_lanes_of_interior hint
    (horig ▸ (p2Phase5Graph.realize_binaryObjFormula automotiveInterp ρ _ _ _).mp
      (h₅ _ (Or.inr (Or.inr rfl))))
    (hopp ▸ (p2Phase3Graph.realize_binaryObjFormula automotiveInterp ρ _ _ _).mp
      (h₃ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- Graph-structural phase separation between `p2Phase1ASG.graph` and `p2Phase3ASG.graph`. -/
theorem not_isomorphic_p2Phase1Graph_p2Phase3Graph :
    ¬ p2Phase1ASG.graph.Isomorphic p2Phase3ASG.graph := by
  rw [DirectedHeteroGraph.isomorphic_iff]
  rintro ⟨iso⟩
  have hobs : iso.nodeEquiv .obstacle = .obstacle := by
    have h := iso.nodeType_map .obstacle
    revert h; cases iso.nodeEquiv .obstacle <;> intro h <;> first | rfl | cases h
  have hego_type := iso.nodeType_map .ego
  have e : P2Phase3Edge (iso.nodeEquiv .obstacle) (iso.nodeEquiv .ego) :=
    iso.edgeEquiv .obstacle .ego P2Phase1Edge.obsInFrontEgo
  rw [hobs] at e
  revert hego_type e; rcases iso.nodeEquiv .ego with _ | _ | _ | _ | _ | _ <;>
    intro hego_type e
  · cases e
  · cases e
  · cases e
  · cases hego_type
  · cases e
  · cases e

/-- Graph-structural phase separation between `p2Phase3ASG.graph` and `p2Phase5ASG.graph`. -/
theorem not_isomorphic_p2Phase3Graph_p2Phase5Graph :
    ¬ p2Phase3ASG.graph.Isomorphic p2Phase5ASG.graph := by
  intro h
  rcases h.symm with ⟨iso⟩
  have hobs : iso.nodeEquiv .obstacle = .obstacle := by
    have ht := iso.nodeType_map .obstacle
    revert ht; cases iso.nodeEquiv .obstacle <;> intro ht <;> first | rfl | cases ht
  have e : P2Phase3Edge (iso.nodeEquiv .ego) (iso.nodeEquiv .obstacle) :=
    iso.edgeEquiv .ego .obstacle P2Phase5Edge.egoInFrontObs
  rw [hobs] at e
  revert e; cases iso.nodeEquiv .ego <;> intro e <;> cases e

end Papers.arxiv_2511_14430

/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

/- Source paper attribution (adapted work):
Stephen Woodcock, "Let's Make a Deal: Sleeping Beauty and Monty Hall
Are the Same 'Paradox'", Mathematics 13 (2025), 3758, doi:10.3390/math13233758.
Source © 2025 Stephen Woodcock, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This is an independent Lean translation and mathematical analysis, not an author endorsement.
-/

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Defs

/-!
# The six-face experiment for Monty Hall and Sleeping Beauty

We use the order of columns and rows in Tables 1 and 2, rather than assuming the
conditional probabilities. Source die faces are numbered from one; Lean indices start
at zero. All conditional chances use the uniform distribution on the stated finite
sample space. In particular, an impossible observation is not assigned probability zero.
-/

@[expose] public section

namespace Papers.woodcock_sleeping_beauty

/-- The written order A, B, C. -/
abbrev Door := Fin 3

/-- Die faces in the printed order 1, ..., 6 (represented by 0, ..., 5). -/
abbrev Face := Fin 6

/-- The two goats are distinguishable to the host but not to the contestant. -/
inductive Prize
  | car | monday | tuesday
  deriving DecidableEq

/-- The independently named hidden day labels of Table 2. -/
inductive Day
  | sunday | monday | tuesday
  deriving DecidableEq

/-- Table 1: the prize behind each door for each face. -/
def prize (f : Face) (d : Door) : Prize :=
  match f.val, d.val with
  | 0, 0 | 1, 0 | 2, 1 | 3, 1 | 4, 2 | 5, 2 => .car
  | 0, 1 | 1, 2 | 2, 0 | 3, 2 | 4, 0 | 5, 1 => .monday
  | _, _ => .tuesday

/-- Identification of labels in Table 2 with those in Table 1. -/
def dayOfPrize : Prize → Day
  | .car => .sunday
  | .monday => .monday
  | .tuesday => .tuesday

/-- Table 2, transcribed independently in the printed order of doors A, B and C. -/
def day (f : Face) (d : Door) : Day :=
  match d.val, f.val with
  | 0, 0 | 0, 1 | 1, 2 | 1, 3 | 2, 4 | 2, 5 => .sunday
  | 0, 2 | 0, 4 | 1, 0 | 1, 5 | 2, 1 | 2, 3 => .monday
  | _, _ => .tuesday

/-- Entry-by-entry comparison of the two independently entered source tables. -/
theorem table_labels : ∀ (f : Face) (d : Door), day f d = dayOfPrize (prize f d) := by
  decide +kernel

/-- Find the door carrying the host's chosen label, checking doors in the printed order. -/
def locate {α : Type*} [DecidableEq α] (row : Door → α) (x : α) : Door :=
  if row 0 = x then 0 else if row 1 = x then 1 else 2

/-- If forced, reveal the only unselected goat. If either goat is possible, reveal Monday. -/
def host (f : Face) (choice : Door) : Door :=
  locate (prize f) (if prize f choice = .monday then .tuesday else .monday)

/-- The simulation with the day labels: reveal Monday unless it was selected, then Tuesday. -/
def revealDay (f : Face) (choice : Door) : Door :=
  locate (day f) (if day f choice = .monday then .tuesday else .monday)

/-- No two die faces encode the same arrangement, and each row has three distinct prizes. -/
theorem distinct_placements :
    (∀ f g : Face, (∀ d : Door, prize f d = prize g d) → f = g) ∧
    (∀ (f : Face) (d o : Door), d ≠ o → prize f d ≠ prize f o) := by decide +kernel

/-- The host opens neither the chosen door nor the car; the day procedure makes exactly
the same observation for every possible input. -/
theorem host_rule :
    ∀ (f : Face) (d : Door), host f d ≠ d ∧ prize f (host f d) ≠ .car ∧
      host f d = revealDay f d := by decide +kernel

/-- Observation-preserving bijection: the two tables yield the same die roll, not
merely the same success rate. -/
def observationEquiv (d o : Door) :
    {f : Face // host f d = o} ≃ {f : Face // revealDay f d = o} where
  toFun f := ⟨f.val, (host_rule f.val d).2.2.symm.trans f.property⟩
  invFun f := ⟨f.val, (host_rule f.val d).2.2.trans f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Worlds compatible with one's own initial choice and the subsequent reveal. -/
def seen (d o : Door) : Finset Face := Finset.univ.filter fun f ↦ host f d = o

/-- Even means even in the source's one-based die numbering. -/
def evenFaces : Finset Face := Finset.univ.filter fun f : Face ↦ (f.val + 1) % 2 = 0

/-- The question in §2.1: ask even on opening the first of the two unselected doors,
odd on opening the second. Equivalently, ask for the parity excluded when the initial
choice was correct, as 'latent_choice' verifies for every permissible observation. -/
def asked (d o : Door) : Finset Face :=
  if o = 0 ∨ (d = 0 ∧ o = 1) then evenFaces else Finset.univ \ evenFaces

/-- Conditioning on an observed set in a finite uniform model. No value for an empty frame. -/
def chance {α : Type*} [DecidableEq α] (sample target : Finset α) : Option ℚ :=
  if sample.card = 0 then none else some ((sample ∩ target).card / (sample.card : ℚ))

/-- The subset of rolls in an observation frame with a specified prize behind a specified door. -/
def withPrize (d o whereAt : Door) (p : Prize) : Finset Face :=
  (seen d o).filter fun f ↦ prize f whereAt = p

/-- Before a door is opened parity is fair. Given the contestant's nonempty frame, the
requested parity has probability 1/3 and there are three compatible die faces. -/
theorem contestant_frames :
    chance Finset.univ evenFaces = some (1 / 2) ∧
    ∀ d o : Door, d ≠ o → (seen d o).card = 3 ∧
      chance (seen d o) (asked d o) = some (1 / 3) := by decide +kernel

/-- Opening the chosen door is impossible, so its conditional chance is undefined. -/
theorem impossible_frame : ∀ d : Door, chance (seen d d) evenFaces = none := by decide +kernel

/-- The only remaining unopened door (on an admissible choice/reveal pair). -/
def switchDoor (d o : Door) : Door :=
  if d ≠ 0 ∧ o ≠ 0 then 0 else if d ≠ 1 ∧ o ≠ 1 then 1 else 2

/-- Switching really opens the third door and loses exactly when staying wins. -/
theorem switching_wins_iff :
    ∀ (f : Face) (d : Door), let o := host f d
      switchDoor d o ≠ d ∧ switchDoor d o ≠ o ∧
        (prize f (switchDoor d o) = .car ↔ prize f d ≠ .car) := by decide +kernel

/-- Staying wins exactly on the car choices; because the host never opens the car,
switching wins on their complement. The 1/3 versus 2/3 holds in every observation. -/
theorem stay_or_switch :
    ∀ d o : Door, d ≠ o →
      chance (seen d o) (withPrize d o d .car) = some (1 / 3) ∧
      chance (seen d o) (withPrize d o (switchDoor d o) .car) = some (2 / 3) := by decide +kernel

/-- Conditional on a correct initial choice the asked event is impossible; conditional
on an incorrect initial choice it has probability 1/2. Both conditioning sets are nonempty. -/
theorem latent_choice :
    ∀ d o : Door, d ≠ o →
      chance (withPrize d o d .car) (asked d o) = some 0 ∧
      chance (seen d o \ withPrize d o d .car) (asked d o) = some (1 / 2) := by decide +kernel

/-- §3/Figure 1: a spectator who only learns that the contents of a specified door
are not the car retains both possible goat labels, without using the contestant's choice. -/
def contentsOnly (o : Door) : Finset Face := Finset.univ.filter fun f ↦ prize f o ≠ .car

/-- All five frames in Figure 1, from the actual table (A chosen, B opened). -/
theorem figure_one :
    (seen 0 1 = {0, 4, 5}) ∧ (contentsOnly 1 = {0, 1, 4, 5}) ∧
    chance (contentsOnly 1) evenFaces = some (1 / 2) ∧
    chance (withPrize 0 1 1 .monday) evenFaces = some (1 / 2) ∧
    chance (withPrize 0 1 1 .tuesday) evenFaces = some 0 := by decide +kernel

/-- The closing sentence of the A/B example in §3 says odd. In its own three-face
sample space the probability 1/3 is for even, and the probability for odd is 2/3. -/
theorem figure_one_parity :
    chance (seen 0 1) evenFaces = some (1 / 3) ∧
    chance (seen 0 1) (Finset.univ \ evenFaces) = some (2 / 3) := by decide +kernel

/-- The values conditioned on the revealed goat in Figure 1 do not universally
generalize. With source labels and numbering unchanged they hold just when B is revealed. -/
theorem revealed_goat_scope :
    ∀ d o : Door, d ≠ o →
      ((chance (withPrize d o o .monday) (asked d o) = some (1 / 2) ∧
        chance (withPrize d o o .tuesday) (asked d o) = some 0) ↔ o = 1) := by decide +kernel

/-- Explicit contrasting frame: choose A and open C. The asked parity is odd; it
holds on the Tuesday-goat world (die face 3), and on neither Monday-goat world. -/
theorem contrasting_frame :
    seen 0 2 = {1, 2, 3} ∧ withPrize 0 2 2 .tuesday = {2} ∧
    chance (withPrize 0 2 2 .tuesday) (asked 0 2) = some 1 ∧
    chance (withPrize 0 2 2 .monday) (asked 0 2) = some 0 := by decide +kernel

/-- Sample uniformly a fair coin (0 = heads) and independently a day (0 = Monday).
The occurrence of an awakening excludes the single heads/Tuesday outcome. -/
abbrev Snapshot := Fin 2 × Fin 2

/-- The awakenings in the standard two-day experiment. -/
def awake : Finset Snapshot := Finset.univ.filter fun w ↦ w.1 = 1 ∨ w.2 = 0

/-- The heads histories in the coin/day sample space. -/
def heads : Finset Snapshot := Finset.univ.filter fun w ↦ w.1 = 0

/-- The Monday histories; this event and knowing only that one was awakened differ. -/
def monday : Finset Snapshot := Finset.univ.filter fun w ↦ w.2 = 0

/-- §4: distinguish the outside observer's day, the fact of awakening, and an awakening
known to be on Tuesday. The first two denominators describe different experiments. -/
theorem awakening_frames :
    awake.card = 3 ∧
    chance (Finset.univ : Finset Snapshot) heads = some (1 / 2) ∧
    chance monday heads = some (1 / 2) ∧ chance awake heads = some (1 / 3) ∧
    chance (awake \ monday) heads = some 0 ∧ chance awake monday = some (2 / 3) := by
  decide +kernel

/-- Read heads as the parity asked for; independently retain the hidden day actually shown. -/
def snapshotCode (d o : Door) (f : Face) : Snapshot :=
  (if f ∈ asked d o then 0 else 1, if day f o = .monday then 0 else 1)

/-- An exact coding of the ordinary awakenings: all observed worlds code awakenings
and every awakening has a unique observed preimage, preserving day as well as event. -/
def CodesAwakenings (d o : Door) : Prop :=
  (∀ f : Face, host f d = o → snapshotCode d o f ∈ awake) ∧
    ∀ w : Snapshot, w ∈ awake → ∃ f : Face, host f d = o ∧ snapshotCode d o f = w ∧
      ∀ g : Face, host g d = o → snapshotCode d o g = w → g = f

/-- Tables 1–2 are always related by 'observationEquiv'. The stronger coding which also
retains the actual weekday and the fair coin/day awakening model works precisely on the
two observations whose opened door is B. Do not identify the two statements. -/
theorem weekday_preserving_code :
    ∀ d o : Door, d ≠ o → (CodesAwakenings d o ↔ o = 1) := by
  unfold CodesAwakenings
  decide +kernel

end Papers.woodcock_sleeping_beauty

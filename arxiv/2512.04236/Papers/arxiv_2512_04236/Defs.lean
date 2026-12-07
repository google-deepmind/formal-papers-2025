module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lambert, David Simmons, Jiajie Zheng,
   "McMullen's game for equicontinuously-twisted badly approximable points in continued
   fractions and beta expansions", arXiv:2512.04236 (v1), https://arxiv.org/abs/2512.04236.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.MeasureTheory.Geometric.MetricSchmidtDim
public import PaperLib.MeasureTheory.Geometric.McMullenGame
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-! # Dynamical Systems, Twisted Badly Approximable Sets, and Game Preliminaries

Core definitions, canonical-carrier bridges, and game-theoretic preliminaries for
`arXiv:2512.04236v1` (*McMullen's game for equicontinuously-twisted badly approximable points in
continued fractions and beta expansions*, by David Lambert, David Simmons, and Jiajie Zheng).

## Main declarations

- `UnitInterval`: the compact unit interval `Set.Icc (0 : ℝ) 1` equipped with the Euclidean
  subspace metric.
- `systemIMap`, `systemIIMap`: System I (`x ↦ γ x mod 1`, bridging to `Dynamics.betaMap`) and
  System II (`x ↦ 0` if `x = 0` else `1/x mod 1`, bridging to `GenContFract.gaussMap`) on
  `UnitInterval`.
- `shrinkingTargetSet`, `recurrentSet`, `twistedBadlyApprox`: the sets `𝔄(y)`, `ℜ`, and
  `𝔅𝔄((f_n)_n) = {x ∈ X : 0 < liminf_{n → ∞} edist(T^[n] x, f n x)}` on any metric space `X`,
  defined via `ℝ≥0∞`-valued `Filter.liminf` of `edist` (avoiding real-valued totalization artifacts
  on unbounded metric spaces), together with `mem_twistedBadlyApprox_iff`.
- `badlyApproxUnitInterval`, `badlyApproxUnitInterval_eq_compl_shrinkingTargetSet_zero`: the set
  `𝔅𝔄 ⊆ [0, 1]` of badly approximable numbers on `[0, 1]`, bridged to `TauCeti.BadlyApproximable`
  and shown equal to `(𝔄(0))ᶜ` under `systemIIMap`.
- `secgameprop1`, `secgameprop2`, `secgameprop3`, `secgameprop4`, `secgameprop4_Icc`,
  `secgameprop4_real`, `secgameprop4_euclidean`: the four game-theoretic propositions of Section 1
  (`secgame`), instantiated from
  `PaperLib.MeasureTheory.Geometric.{MetricSchmidtGame,MetricSchmidtDim,McMullenGame}`.
- `IsOrderVertex`, `IsStarVertex`, `starVerticesUpTo`: `$n$-th order vertices` (`T^[n] z = 0`)
  and `$*$-vertices` (`T^[n-1] z = f (n - 1) c`) from Section 2.1 (`secproof1`).

## Source correspondence

- `main-4.tex`:
  - System I (`main-4.tex:158-160`), System II (`main-4.tex:162-167`), `𝔅𝔄` (`main-4.tex:171-177`),
    `𝔄(y)` (`main-4.tex:153`), `ℜ` (`main-4.tex:148`), `𝔅𝔄((f_n)_n)` (`main-4.tex:213-215`).
  - Section 1 (`secgame`, `main-4.tex:226-283`): `secgameprop1` (`main-4.tex:249-251`),
    `secgameprop2` (`main-4.tex:253-255`), Ahlfors Hausdorff dimension proposition
    (`main-4.tex:263-265`), McMullen-to-Schmidt transfer (`main-4.tex:280-282`).
  - Section 2.1 (`secproof1`, `main-4.tex:308-334`): order-$n$ vertices and $*$-vertices.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details and
`Errata.lean` for concrete counterexamples.
-/

public section

namespace Papers.arxiv_2512_04236

open Filter Function Metric MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Unit interval carrier and basic projections -/

/-- The compact unit interval `[0, 1]` (`Set.Icc (0 : ℝ) 1`) with the induced Euclidean metric. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- Zero element of `UnitInterval`. -/
def unitZero : UnitInterval := ⟨0, le_rfl, zero_le_one⟩

@[simp, grind =] theorem coe_unitZero : (unitZero : ℝ) = 0 := by rfl

/-- One element of `UnitInterval`. -/
def unitOne : UnitInterval := ⟨1, zero_le_one, le_rfl⟩

@[simp, grind =] theorem coe_unitOne : (unitOne : ℝ) = 1 := by rfl

/-- Fractional part `Int.fract y` packaged as an element of `UnitInterval`. -/
noncomputable def fractToUnit (y : ℝ) : UnitInterval :=
  ⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩

theorem fractToUnit_def (y : ℝ) :
    fractToUnit y = ⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩ := by rfl

@[simp, grind =] theorem coe_fractToUnit (y : ℝ) : (fractToUnit y : ℝ) = Int.fract y := by rfl

theorem coe_fractToUnit_lt_one (y : ℝ) : (fractToUnit y : ℝ) < 1 := Int.fract_lt_one y

theorem dist_unitInterval_eq (x y : UnitInterval) : dist x y = |(x : ℝ) - (y : ℝ)| := by rfl

/-! ### System I ($\beta$-transformation $x \mapsto \gamma x \bmod 1$) -/

/-- System I map `T_γ : [0, 1] → [0, 1]` sending `x` to `Int.fract (γ * x)` (`Dynamics.betaMap γ`),
corresponding to `System I` (`main-4.tex:158-160`). -/
noncomputable def systemIMap (γ : ℝ) (x : UnitInterval) : UnitInterval :=
  ⟨Dynamics.betaMap γ (x : ℝ),
   (Dynamics.betaMap_mem_Ico γ (x : ℝ)).1,
   (Dynamics.betaMap_mem_Ico γ (x : ℝ)).2.le⟩

theorem systemIMap_def (γ : ℝ) (x : UnitInterval) :
    systemIMap γ x = ⟨Dynamics.betaMap γ (x : ℝ),
      (Dynamics.betaMap_mem_Ico γ (x : ℝ)).1,
      (Dynamics.betaMap_mem_Ico γ (x : ℝ)).2.le⟩ := by rfl

@[simp, grind =] theorem coe_systemIMap (γ : ℝ) (x : UnitInterval) :
    (systemIMap γ x : ℝ) = Dynamics.betaMap γ (x : ℝ) := by rfl

theorem coe_systemIMap_eq_fract (γ : ℝ) (x : UnitInterval) :
    (systemIMap γ x : ℝ) = Int.fract (γ * (x : ℝ)) := by rfl

@[simp, grind =] theorem systemIMap_zero (γ : ℝ) : systemIMap γ unitZero = unitZero := by
  ext; simp

/-- At an integer base `γ : ℕ`, `systemIMap γ` sends the right endpoint `1` to `0`. -/
@[simp, grind =] theorem systemIMap_natCast_one (γ : ℕ) :
    systemIMap (γ : ℝ) unitOne = unitZero := by
  ext; simp [Dynamics.betaMap_apply, Int.fract_natCast]

/-- Iterates of `systemIMap γ` commute with coercion to `ℝ` and `Dynamics.betaMap γ`. -/
@[simp, grind =] theorem coe_iterate_systemIMap (γ : ℝ) (n : ℕ) (x : UnitInterval) :
    ((systemIMap γ)^[n] x : ℝ) = (Dynamics.betaMap γ)^[n] (x : ℝ) := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (systemIMap γ x),
      coe_systemIMap]

/-- Every positive iterate of `systemIMap γ` takes values strictly below `1`. -/
theorem coe_iterate_systemIMap_lt_one (γ : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : UnitInterval) :
    ((systemIMap γ)^[n] x : ℝ) < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coe_iterate_systemIMap, Function.iterate_succ_apply']
  exact (Dynamics.betaMap_mem_Ico γ _).2

/-! ### System II (Gauss map $x \mapsto 1/x \bmod 1$ with $0 \mapsto 0$) -/

/-- System II map `T : [0, 1] → [0, 1]` sending `0 ↦ 0` and `x ↦ Int.fract (1 / x)`
(`GenContFract.gaussMap`), corresponding to `System II` (`main-4.tex:162-167`). -/
noncomputable def systemIIMap (x : UnitInterval) : UnitInterval :=
  ⟨GenContFract.gaussMap (x : ℝ),
   GenContFract.gaussMap_nonneg (x : ℝ),
   (GenContFract.gaussMap_lt_one (x : ℝ)).le⟩

theorem systemIIMap_def (x : UnitInterval) :
    systemIIMap x = ⟨GenContFract.gaussMap (x : ℝ),
      GenContFract.gaussMap_nonneg (x : ℝ),
      (GenContFract.gaussMap_lt_one (x : ℝ)).le⟩ := by rfl

@[simp, grind =] theorem coe_systemIIMap (x : UnitInterval) :
    (systemIIMap x : ℝ) = GenContFract.gaussMap (x : ℝ) := by rfl

theorem coe_systemIIMap_eq_ite (x : UnitInterval) :
    (systemIIMap x : ℝ) = if (x : ℝ) = 0 then 0 else Int.fract (1 / (x : ℝ)) := by
  split_ifs with h0
  · simp [h0]
  · simp [GenContFract.gaussMap_eq_fract_inv, one_div]

@[simp, grind =] theorem systemIIMap_zero : systemIIMap unitZero = unitZero := by
  ext; simp

@[simp, grind =] theorem systemIIMap_one : systemIIMap unitOne = unitZero := by
  ext; simp

/-- Iterates of `systemIIMap` commute with coercion to `ℝ` and `GenContFract.gaussMap`. -/
@[simp, grind =] theorem coe_iterate_systemIIMap (n : ℕ) (x : UnitInterval) :
    (systemIIMap^[n] x : ℝ) = GenContFract.gaussMap^[n] (x : ℝ) := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (systemIIMap x),
      coe_systemIIMap]

/-- Every positive iterate of `systemIIMap` lies in `[0, 1)`. -/
theorem coe_iterate_systemIIMap_lt_one {n : ℕ} (hn : 1 ≤ n) (x : UnitInterval) :
    (systemIIMap^[n] x : ℝ) < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coe_iterate_systemIIMap, Function.iterate_succ_apply']
  exact GenContFract.gaussMap_lt_one _

/-! ### Recurrence, shrinking-target, and $(f_n)$-twisted badly approximable sets -/

section DynamicalSets
variable {X : Type*} [MetricSpace X]

/-- The Poincaré recurrent set `ℜ = {x ∈ X : liminf_{n → ∞} edist(T^[n] x, x) = 0}`
(`main-4.tex:148`), defined on any metric space via `ℝ≥0∞`-valued `Filter.liminf` of `edist` along
`atTop` over positive indices (`n + 1`, equivalent to `n → ∞`). -/
def recurrentSet (T : X → X) : Set X :=
  {x : X | Filter.liminf (fun n : ℕ ↦ edist (T^[n + 1] x) x) atTop = 0}

theorem recurrentSet_def (T : X → X) :
    recurrentSet T = {x : X | Filter.liminf (fun n : ℕ ↦ edist (T^[n + 1] x) x) atTop = 0} := by
  rfl

/-- The shrinking-target accumulation set `𝔄(y) = {x ∈ X : liminf_{n → ∞} edist(T^[n] x, y) = 0}`
(`main-4.tex:153`), defined on any metric space via `ℝ≥0∞`-valued `Filter.liminf` of `edist`. -/
def shrinkingTargetSet (T : X → X) (y : X) : Set X :=
  {x : X | Filter.liminf (fun n : ℕ ↦ edist (T^[n] x) y) atTop = 0}

theorem shrinkingTargetSet_def (T : X → X) (y : X) :
    shrinkingTargetSet T y =
      {x : X | Filter.liminf (fun n : ℕ ↦ edist (T^[n] x) y) atTop = 0} := by rfl

/-- The `(f_n)_n`-twisted badly approximable set
`𝔅𝔄((f_n)_n) = {x ∈ X : 0 < liminf_{n → ∞} edist(T^[n] x, f n x)}` (`main-4.tex:213-215`),
defined on any metric space via `ℝ≥0∞`-valued `Filter.liminf` of `edist`. -/
def twistedBadlyApprox (T : X → X) (f : ℕ → X → X) : Set X :=
  {x : X | 0 < Filter.liminf (fun n : ℕ ↦ edist (T^[n] x) (f n x)) atTop}

theorem twistedBadlyApprox_def (T : X → X) (f : ℕ → X → X) :
    twistedBadlyApprox T f =
      {x : X | 0 < Filter.liminf (fun n : ℕ ↦ edist (T^[n] x) (f n x)) atTop} := by rfl

/-- On any metric space (bounded or unbounded), `x ∈ twistedBadlyApprox T f` iff
`dist (T^[n] x) (f n x)` is eventually bounded below by a positive real constant `c > 0`. -/
theorem mem_twistedBadlyApprox_iff {T : X → X} {f : ℕ → X → X} {x : X} :
    x ∈ twistedBadlyApprox T f ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ dist (T^[n] x) (f n x) := by
  rw [twistedBadlyApprox_def, Set.mem_ofPred_eq]
  constructor
  · intro hpos
    obtain ⟨a, ha0, haL⟩ := exists_between hpos
    have ha_top : a ≠ ⊤ := ne_top_of_lt haL
    refine ⟨a.toReal, ENNReal.toReal_pos ha0.ne' ha_top, ?_⟩
    refine (eventually_lt_of_lt_liminf haL).mono fun n hn ↦ ?_
    have hle : ENNReal.ofReal a.toReal ≤ ENNReal.ofReal (dist (T^[n] x) (f n x)) := by
      simpa [edist_dist, ENNReal.ofReal_toReal ha_top] using hn.le
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hle
  · rintro ⟨c, hc, hev⟩
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
    have hev' : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal c ≤ edist (T^[n] x) (f n x) :=
      hev.mono fun n hn ↦ by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hn
    exact lt_of_lt_of_le hc_pos (le_liminf_of_le (h := hev'))

/-- Explicit `∃ N, ∀ n ≥ N` characterization of `twistedBadlyApprox` on any metric space. -/
theorem mem_twistedBadlyApprox_iff_exists_nat {T : X → X} {f : ℕ → X → X} {x : X} :
    x ∈ twistedBadlyApprox T f ↔
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c ≤ dist (T^[n] x) (f n x) := by
  rw [mem_twistedBadlyApprox_iff]
  simp only [Filter.eventually_atTop]

/-- On any metric space, `x ∈ (shrinkingTargetSet T y)ᶜ` iff `x ∈ twistedBadlyApprox T`
for the constant sequence `f_n ≡ y` (`main-4.tex:216`). -/
theorem compl_shrinkingTargetSet_eq_twistedBadlyApprox_const (T : X → X) (y : X) :
    (shrinkingTargetSet T y)ᶜ = twistedBadlyApprox T (fun _ _ ↦ y) := by
  ext x
  simp only [Set.mem_compl_iff, shrinkingTargetSet_def, twistedBadlyApprox_def, Set.mem_ofPred_eq,
    pos_iff_ne_zero]

/-- On any metric space, `(recurrentSet T)ᶜ` equals `twistedBadlyApprox T` for the
identity twist `f_n = id` (`main-4.tex:216`). -/
theorem compl_recurrentSet_eq_twistedBadlyApprox_id (T : X → X) :
    (recurrentSet T)ᶜ = twistedBadlyApprox T (fun _ x ↦ x) := by
  ext x
  have hsh : Filter.liminf (fun n : ℕ ↦ edist (T^[n + 1] x) x) atTop =
      Filter.liminf (fun n : ℕ ↦ edist (T^[n] x) x) atTop :=
    Filter.liminf_nat_add (fun n : ℕ ↦ edist (T^[n] x) x) 1
  simp only [Set.mem_compl_iff, recurrentSet_def, twistedBadlyApprox_def, Set.mem_ofPred_eq, hsh,
    pos_iff_ne_zero]

private example :
    recurrentSet (fun x : ℝ ↦ x + 1) = ∅ ∧
      shrinkingTargetSet (fun x : ℝ ↦ x + 1) 0 = ∅ ∧
      twistedBadlyApprox (fun x : ℝ ↦ x + 1) (fun _ _ ↦ 0) = Set.univ := by
  have hiter : ∀ (n : ℕ) (x : ℝ), (fun t : ℝ ↦ t + 1)^[n] x = x + n := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ k ih => intro x; rw [Function.iterate_succ_apply, ih]; push_cast; ring
  have hba0 : twistedBadlyApprox (fun x : ℝ ↦ x + 1) (fun _ _ ↦ 0) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, mem_twistedBadlyApprox_iff_exists_nat]
    refine ⟨1, zero_lt_one, ⌈|x|⌉₊ + 1, fun n hn ↦ ?_⟩
    rw [hiter, Real.dist_eq, sub_zero]
    have h1 : |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil |x|
    have h2 : (⌈|x|⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have h3 : (1 : ℝ) ≤ x + (n : ℝ) := by linarith [neg_abs_le x]
    rw [abs_of_nonneg (by linarith)]
    exact h3
  have hrec : recurrentSet (fun x : ℝ ↦ x + 1) = ∅ := by
    rw [← Set.compl_univ_iff, compl_recurrentSet_eq_twistedBadlyApprox_id]
    ext x
    simp only [Set.mem_univ, iff_true, mem_twistedBadlyApprox_iff_exists_nat]
    refine ⟨1, zero_lt_one, 1, fun n hn ↦ ?_⟩
    rw [hiter, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast hn
  have hst : shrinkingTargetSet (fun x : ℝ ↦ x + 1) 0 = ∅ := by
    rw [← Set.compl_univ_iff, compl_shrinkingTargetSet_eq_twistedBadlyApprox_const]
    exact hba0
  exact ⟨hrec, hst, hba0⟩

end DynamicalSets

/-! ### Badly approximable numbers on `[0, 1]` and System II (`main-4.tex:171-177`) -/

/-- The set `𝔅𝔄 ⊆ [0, 1]` of badly approximable points in `[0, 1]` as written in
`main-4.tex:172` (interpreting `q ∈ ℕ` in denominators `p / q` with the standard positive
denominator convention `q ≥ 1`):
`{x ∈ [0, 1] : ∃ c > 0, ∀ q : ℕ, 0 < q → ∀ p : ℤ, c / q^2 < |x - p / q|}`. -/
def badlyApproxUnitInterval : Set UnitInterval :=
  {x : UnitInterval | ∃ c : ℝ, 0 < c ∧
    ∀ q : ℕ, 0 < q → ∀ p : ℤ, c / (q : ℝ) ^ 2 < |(x : ℝ) - (p : ℝ) / (q : ℝ)|}

theorem badlyApproxUnitInterval_def :
    badlyApproxUnitInterval = {x : UnitInterval | ∃ c : ℝ, 0 < c ∧
      ∀ q : ℕ, 0 < q → ∀ p : ℤ, c / (q : ℝ) ^ 2 < |(x : ℝ) - (p : ℝ) / (q : ℝ)|} := by rfl

/-- Bridge to `TauCeti.BadlyApproximable`: `x ∈ badlyApproxUnitInterval` iff `(x : ℝ)` is
`TauCeti.BadlyApproximable`. -/
theorem mem_badlyApproxUnitInterval_iff_badlyApproximable {x : UnitInterval} :
    x ∈ badlyApproxUnitInterval ↔ TauCeti.BadlyApproximable (x : ℝ) := by
  rw [badlyApproxUnitInterval_def, Set.mem_ofPred_eq, TauCeti.badlyApproximable_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun q hq ↦ ?_⟩
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    let p : ℤ := round ((q : ℝ) * (x : ℝ))
    have hlt := h q hq p
    have hid : (q : ℝ) * |(q : ℝ) * (x : ℝ) - (p : ℝ)| =
        (q : ℝ) ^ 2 * |(x : ℝ) - (p : ℝ) / (q : ℝ)| := by
      have : (q : ℝ) * (x : ℝ) - (p : ℝ) = (q : ℝ) * ((x : ℝ) - (p : ℝ) / (q : ℝ)) := by
        field_simp [hq_pos.ne']
      rw [this, abs_mul, abs_of_pos hq_pos]; ring
    rw [hid]
    exact ((div_lt_iff₀' (pow_pos hq_pos 2)).mp hlt).le
  · rintro ⟨c, hc, h⟩
    refine ⟨c / 2, half_pos hc, fun q hq p ↦ ?_⟩
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [div_lt_iff₀' (pow_pos hq_pos 2)]
    have hid : (q : ℝ) ^ 2 * |(x : ℝ) - (p : ℝ) / (q : ℝ)| =
        (q : ℝ) * |(q : ℝ) * (x : ℝ) - (p : ℝ)| := by
      have : (q : ℝ) * (x : ℝ) - (p : ℝ) = (q : ℝ) * ((x : ℝ) - (p : ℝ) / (q : ℝ)) := by
        field_simp [hq_pos.ne']
      rw [this, abs_mul, abs_of_pos hq_pos]; ring
    rw [hid]
    have hround : |(q : ℝ) * (x : ℝ) - round ((q : ℝ) * (x : ℝ))| ≤
        |(q : ℝ) * (x : ℝ) - (p : ℝ)| := by
      have h1 : |(q : ℝ) * (x : ℝ) - round ((q : ℝ) * (x : ℝ))| ≤ 1 / 2 := abs_sub_round _
      by_cases heq : round ((q : ℝ) * (x : ℝ)) = p
      · rw [heq]
      · have hdiff : (1 : ℝ) ≤ |(round ((q : ℝ) * (x : ℝ)) : ℝ) - (p : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr heq)
        have htri : |(round ((q : ℝ) * (x : ℝ)) : ℝ) - (p : ℝ)| ≤
            |(q : ℝ) * (x : ℝ) - round ((q : ℝ) * (x : ℝ))| +
              |(q : ℝ) * (x : ℝ) - (p : ℝ)| := by
          have := abs_sub_le (round ((q : ℝ) * (x : ℝ)) : ℝ) ((q : ℝ) * (x : ℝ)) (p : ℝ)
          rwa [abs_sub_comm ((round ((q : ℝ) * (x : ℝ)) : ℝ)) ((q : ℝ) * (x : ℝ))] at this
        linarith
    calc c / 2 < c := half_lt_self hc
      _ ≤ (q : ℝ) * |(q : ℝ) * (x : ℝ) - round ((q : ℝ) * (x : ℝ))| := h q hq
      _ ≤ (q : ℝ) * |(q : ℝ) * (x : ℝ) - (p : ℝ)| :=
          mul_le_mul_of_nonneg_left hround hq_pos.le

/-- Classical Diophantine identity (`main-4.tex:175-177`): in System II, the set `𝔅𝔄` of badly
approximable numbers in `[0, 1]` coincides with
`(𝔄(0))ᶜ = {x ∈ [0, 1] : liminf dist(T^n x, 0) > 0}`. -/
theorem badlyApproxUnitInterval_eq_compl_shrinkingTargetSet_zero :
    badlyApproxUnitInterval = (shrinkingTargetSet systemIIMap unitZero)ᶜ := by
  ext x
  rw [mem_badlyApproxUnitInterval_iff_badlyApproximable,
    TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients,
    Real.hasBoundedPartialQuotients_iff,
    compl_shrinkingTargetSet_eq_twistedBadlyApprox_const,
    mem_twistedBadlyApprox_iff_exists_nat]
  constructor
  · rintro ⟨hirr, M, hM⟩
    have hx_lt1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun h1 ↦ hirr ⟨1, by simpa using h1.symm⟩
    have hx_Ico : (x : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨x.2.1, hx_lt1⟩
    refine ⟨1 / ((M : ℝ) + 2), by positivity, 0, fun n _ ↦ ?_⟩
    rw [dist_unitInterval_eq, coe_iterate_systemIIMap, coe_unitZero, sub_zero,
      abs_of_nonneg (GenContFract.iterate_gaussMap_mem_Ico hx_Ico n).1]
    have hfr : Int.fract (x : ℝ) = (x : ℝ) := Int.fract_eq_self.mpr hx_Ico
    have hyn_ne0 : GenContFract.gaussMap^[n] (x : ℝ) ≠ 0 := by
      simpa [hfr] using GenContFract.Irrational.iterate_gaussMap_fract_ne_zero hirr n
    have hyn_pos : 0 < GenContFract.gaussMap^[n] (x : ℝ) :=
      lt_of_le_of_ne (GenContFract.iterate_gaussMap_mem_Ico hx_Ico n).1 hyn_ne0.symm
    have hnt : ¬(GenContFract.of (x : ℝ)).TerminatedAt n := hirr.not_of_terminatedAt n
    have hpq_cast := Real.cast_partialQuotient_of_not_terminatedAt hnt
    have hgd := GenContFract.Irrational.of_partDens_get?_eq_gaussDigit_iterate hirr n
    rw [hfr] at hgd
    rw [hgd, Option.getD_some] at hpq_cast
    have hgd_le : (GenContFract.gaussDigit (GenContFract.gaussMap^[n] (x : ℝ)) : ℝ) ≤ M := by
      rw [← hpq_cast]; exact_mod_cast hM n
    have hinv_lt : (GenContFract.gaussMap^[n] (x : ℝ))⁻¹ < (M : ℝ) + 1 := by
      have hlt := Int.lt_floor_add_one (GenContFract.gaussMap^[n] (x : ℝ))⁻¹
      rw [← GenContFract.gaussDigit_eq_floor_inv] at hlt
      linarith
    have hM2 : (GenContFract.gaussMap^[n] (x : ℝ))⁻¹ ≤ (M : ℝ) + 2 := by linarith
    rw [one_div, inv_le_comm₀ (by positivity) hyn_pos]
    exact hM2
  · rintro ⟨c, hc, N, hN⟩
    have hpos_ev : ∀ n ≥ N, 0 < GenContFract.gaussMap^[n] (x : ℝ) := fun n hn ↦ by
      have h := hN n hn
      have hnn : 0 ≤ GenContFract.gaussMap^[n] (x : ℝ) := by
        cases n with
        | zero => exact x.2.1
        | succ k => rw [Function.iterate_succ_apply']; exact GenContFract.gaussMap_nonneg _
      rw [dist_unitInterval_eq, coe_iterate_systemIIMap, coe_unitZero, sub_zero,
        abs_of_nonneg hnn] at h
      exact lt_of_lt_of_le hc h
    have hx_lt1 : (x : ℝ) < 1 := by
      by_contra hge
      have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hge)
      have h1 : GenContFract.gaussMap^[N + 1] (x : ℝ) = 0 := by
        rw [hx1, Function.iterate_succ_apply, GenContFract.gaussMap_one]
        have h0 : ∀ k, GenContFract.gaussMap^[k] (0 : ℝ) = 0 := fun k ↦ by
          induction k with | zero => rfl | succ j ih => simp [Function.iterate_succ_apply', ih]
        exact h0 N
      exact (hpos_ev (N + 1) (by omega)).ne' h1
    have hx_Ico : (x : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨x.2.1, hx_lt1⟩
    have hirr : Irrational (x : ℝ) := by
      rw [GenContFract.irrational_iff_forall_one_le_cfDigit hx_Ico]
      intro m hm
      have hpos_all : ∀ k, 0 < GenContFract.gaussMap^[k] (x : ℝ) := fun k ↦ by
        by_contra hk0
        have h0 : GenContFract.gaussMap^[k] (x : ℝ) = 0 :=
          le_antisymm (not_lt.mp hk0) (GenContFract.iterate_gaussMap_mem_Ico hx_Ico k).1
        have hzero_ge : ∀ j, GenContFract.gaussMap^[j + k] (x : ℝ) = 0 := fun j ↦ by
          rw [Function.iterate_add_apply, h0]
          induction j with | zero => rfl | succ r ihr => simp [Function.iterate_succ_apply', ihr]
        have hN0 := hzero_ge N
        exact (hpos_ev (N + k) (by omega)).ne' hN0
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact (GenContFract.one_le_cfDigit_succ_iff hx_Ico j).mpr (hpos_all j)
    let B : ℕ := max (Nat.ceil c⁻¹) ((Finset.range (N + 1)).sup (x : ℝ).partialQuotient)
    refine ⟨hirr, B, fun k ↦ ?_⟩
    by_cases hk : k < N + 1
    · exact le_trans (Finset.le_sup (f := (x : ℝ).partialQuotient) (Finset.mem_range.mpr hk))
        (le_max_right _ _)
    · have hkN : N ≤ k := by omega
      have hnt : ¬(GenContFract.of (x : ℝ)).TerminatedAt k := hirr.not_of_terminatedAt k
      have hpq_cast := Real.cast_partialQuotient_of_not_terminatedAt hnt
      have hfr : Int.fract (x : ℝ) = (x : ℝ) := Int.fract_eq_self.mpr hx_Ico
      have hgd := GenContFract.Irrational.of_partDens_get?_eq_gaussDigit_iterate hirr k
      rw [hfr] at hgd
      rw [hgd, Option.getD_some] at hpq_cast
      have hyk_ge : c ≤ GenContFract.gaussMap^[k] (x : ℝ) := by
        have h := hN k hkN
        rwa [dist_unitInterval_eq, coe_iterate_systemIIMap, coe_unitZero, sub_zero,
          abs_of_nonneg (GenContFract.iterate_gaussMap_mem_Ico hx_Ico k).1] at h
      have hinv_le : (GenContFract.gaussMap^[k] (x : ℝ))⁻¹ ≤ c⁻¹ :=
        inv_anti₀ hc hyk_ge
      have hfloor_le : ((x : ℝ).partialQuotient k : ℝ) ≤ c⁻¹ := by
        rw [hpq_cast, GenContFract.gaussDigit_eq_floor_inv]
        exact (Int.floor_le _).trans hinv_le
      exact le_trans (Nat.cast_le.mp (hfloor_le.trans (Nat.le_ceil c⁻¹))) (le_max_left _ _)

/-! ### Section 1 (`secgame`): Propositions on Schmidt's game and McMullen's game -/

/-- Proposition 1 (`secgameprop1`, `main-4.tex:249-251`): every winning set in Schmidt's game on a
metric space `X` is dense in `X`. -/
theorem secgameprop1 {X : Type*} [MetricSpace X] {S : Set X}
    (hS : MetricSchmidtGame.IsWinning S) : Dense S :=
  hS.dense

/-- Proposition 2 (`secgameprop2`, `main-4.tex:253-255`): for every `α ∈ (0, 1)`, the countable
intersection of `α`-winning sets on a complete metric space `X` is `α`-winning. -/
theorem secgameprop2 {X : Type*} [MetricSpace X] [CompleteSpace X] {ι : Sort*} [Countable ι]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {E : ι → Set X}
    (hE : ∀ i, MetricSchmidtGame.IsAlphaWinning α (E i)) :
    MetricSchmidtGame.IsAlphaWinning α (⋂ i, E i) :=
  MetricSchmidtGame.IsAlphaWinning.iInter hα0 hα1.le hE

/-- Proposition 3 (`main-4.tex:263-265`): on a nonempty complete metric space `X` carrying an
Ahlfors `s`-regular probability measure (`s > 0`, up to scale `R₀ > 0`), every winning set `S ⊆ X`
has Hausdorff dimension `s` (and local Hausdorff dimension `s` on every nonempty open set). -/
theorem secgameprop3 {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
    [BorelSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} (hs : 0 < s)
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ)
    {S : Set X} (hS : MetricSchmidtGame.IsWinning S) :
    dimH S = ENNReal.ofReal s :=
  hS.dimH_eq_of_isAhlforsRegularUpTo hs hμ (measure_ne_top μ Set.univ)

/-- Proposition 4 (`main-4.tex:280-282`): on `[0, 1]` (`UnitInterval`), if `S ⊆ [0, 1]` is
`β`-absolute winning in McMullen's game for all `β ∈ (0, 1/3)`, then `S` is `α`-winning in
Schmidt's game for all `α ∈ (0, 1/2)` (see also `secgameprop4_Icc`, `secgameprop4_real`, and
`secgameprop4_euclidean` for `[a, b]`, `ℝ`, and `ℝ^d`). -/
theorem secgameprop4 {S : Set UnitInterval} (hS : McMullenGame.IsAbsWinning S)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    MetricSchmidtGame.IsAlphaWinning α S :=
  McMullenGame.isAlphaWinning_of_isAbsWinning_unitInterval hS hα0 hα1

/-- Proposition 4 (`main-4.tex:280-282`) on any nondegenerate compact interval `[a, b]`
(`a < b`). -/
theorem secgameprop4_Icc {a b : ℝ} (hab : a < b) {S : Set (Set.Icc a b)}
    (hS : McMullenGame.IsAbsWinning S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    MetricSchmidtGame.IsAlphaWinning α S :=
  McMullenGame.isAlphaWinning_of_isAbsWinning_Icc hab hS hα0 hα1

/-- Proposition 4 (`main-4.tex:280-282`) on `ℝ`. -/
theorem secgameprop4_real {S : Set ℝ} (hS : McMullenGame.IsAbsWinning S)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    MetricSchmidtGame.IsAlphaWinning α S :=
  McMullenGame.isAlphaWinning_of_isAbsWinning_real hS hα0 hα1

/-- Proposition 4 (`main-4.tex:280-282`) on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`, `d ≥ 1`). -/
theorem secgameprop4_euclidean {d : ℕ} (hd : 0 < d) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : McMullenGame.IsAbsWinning S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    MetricSchmidtGame.IsAlphaWinning α S :=
  McMullenGame.isAlphaWinning_of_isAbsWinning_euclidean hd hS hα0 hα1

/-! ### Section 2.1 (`secproof1`): Order-$n$ vertices and $*$-vertices -/

/-- A point `z ∈ [0, 1]` is an `$n$-th order vertex` (`vertex^(n)`, `main-4.tex:310`) of
`T : [0, 1] → [0, 1]` if `z ∈ T^{-n}(0)`, i.e., `T^[n] z = 0`. -/
def IsOrderVertex (T : UnitInterval → UnitInterval) (n : ℕ) (z : UnitInterval) : Prop :=
  T^[n] z = unitZero

theorem isOrderVertex_def (T : UnitInterval → UnitInterval) (n : ℕ) (z : UnitInterval) :
    IsOrderVertex T n z = (T^[n] z = unitZero) := by rfl

@[simp, grind =] theorem isOrderVertex_iff {T : UnitInterval → UnitInterval} {n : ℕ}
    {z : UnitInterval} : IsOrderVertex T n z ↔ T^[n] z = unitZero := .rfl

/-- A point `z ∈ [0, 1]` is an `$n$-th order $*$-vertex` (`*-vertex^(n)`, `main-4.tex:319`) with
respect to `T`, twist `f`, and level centers `c : ℕ → UnitInterval` (for `n ≥ 1`) if
`T^[n - 1] z = f (n - 1) (c (n - 1))`. -/
def IsStarVertex (T : UnitInterval → UnitInterval) (f : ℕ → UnitInterval → UnitInterval)
    (c : ℕ → UnitInterval) (n : ℕ) (z : UnitInterval) : Prop :=
  1 ≤ n ∧ T^[n - 1] z = f (n - 1) (c (n - 1))

theorem isStarVertex_def (T : UnitInterval → UnitInterval) (f : ℕ → UnitInterval → UnitInterval)
    (c : ℕ → UnitInterval) (n : ℕ) (z : UnitInterval) :
    IsStarVertex T f c n z = (1 ≤ n ∧ T^[n - 1] z = f (n - 1) (c (n - 1))) := by rfl

@[simp, grind =] theorem isStarVertex_iff {T : UnitInterval → UnitInterval}
    {f : ℕ → UnitInterval → UnitInterval} {c : ℕ → UnitInterval} {n : ℕ} {z : UnitInterval} :
    IsStarVertex T f c n z ↔ 1 ≤ n ∧ T^[n - 1] z = f (n - 1) (c (n - 1)) := .rfl

/-- The collection `𝒮^(n)` (`main-4.tex:320`) of all `$*$-vertices` of order `1 ≤ k ≤ n`. -/
def starVerticesUpTo (T : UnitInterval → UnitInterval) (f : ℕ → UnitInterval → UnitInterval)
    (c : ℕ → UnitInterval) (n : ℕ) : Set UnitInterval :=
  {z : UnitInterval | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsStarVertex T f c k z}

theorem starVerticesUpTo_def (T : UnitInterval → UnitInterval)
    (f : ℕ → UnitInterval → UnitInterval) (c : ℕ → UnitInterval) (n : ℕ) :
    starVerticesUpTo T f c n =
      {z : UnitInterval | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsStarVertex T f c k z} := by rfl

@[simp, grind =] theorem mem_starVerticesUpTo_iff {T : UnitInterval → UnitInterval}
    {f : ℕ → UnitInterval → UnitInterval} {c : ℕ → UnitInterval} {n : ℕ} {z : UnitInterval} :
    z ∈ starVerticesUpTo T f c n ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsStarVertex T f c k z := .rfl

@[simp, grind =] theorem starVerticesUpTo_zero (T : UnitInterval → UnitInterval)
    (f : ℕ → UnitInterval → UnitInterval) (c : ℕ → UnitInterval) :
    starVerticesUpTo T f c 0 = ∅ := by
  ext z; simp

theorem starVerticesUpTo_succ (T : UnitInterval → UnitInterval)
    (f : ℕ → UnitInterval → UnitInterval) (c : ℕ → UnitInterval) (n : ℕ) :
    starVerticesUpTo T f c (n + 1) =
      starVerticesUpTo T f c n ∪ {z | IsStarVertex T f c (n + 1) z} := by
  ext z
  simp only [mem_starVerticesUpTo_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk1, hkn1, hz⟩
    rcases Nat.eq_or_lt_of_le hkn1 with rfl | hlt
    · exact Or.inr hz
    · exact Or.inl ⟨k, hk1, Nat.lt_succ_iff.mp hlt, hz⟩
  · rintro (⟨k, hk1, hkn, hz⟩ | hz)
    · exact ⟨k, hk1, Nat.le_succ_of_le hkn, hz⟩
    · exact ⟨n + 1, Nat.succ_pos n, le_rfl, hz⟩

end Papers.arxiv_2512_04236

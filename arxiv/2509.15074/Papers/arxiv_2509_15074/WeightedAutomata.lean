module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler, "Weighted
   Automata for Exact Inference in Discrete Probabilistic Programs", arXiv:2509.15074,
   https://arxiv.org/abs/2509.15074. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15074.Semirings
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Linear Weighted Automata, Probability Generating Automata, and Basic Distributions

Formalizes the PGA layer of Section 2 (`sec:wa`, `main.tex:607-701`) of Geißler & Winkler,
*"Weighted Automata for Exact Inference in Discrete Probabilistic Programs"* (`arXiv:2509.15074`):

- `LinSubset`, `LinEntry`, `FinLinAut`: `ℝ₊V`-automata over `MvPowerSeries V ℝ≥0∞` (Example 2).
- `seriesMass`, `IsPGF`, `IsPGA`, `DistPGA`: probability generating functions and automata
  (Definition 2, `def:pga`).
- Parikh image `parikh`, non-commutative word-lifting `wordBehavior`, Parikh projection
  `coeff_behavior_eq_tsum_wordBehavior`, and exact variable-stripped mass reduction
  `mass_behavior_eq_stripVars`.
- Variable relabeling `mapVars` and injective pushforward `mapSeries`.
- Basic distribution PGAs (`fig:basicDistrAutomata`): `geomPGA`, `bernPGA`, `diracPGA`,
  `unifPGA`, and Example 1's concrete power series `exampleFPS`.

## Main definitions

- `LinSubset`, `LinEntry`, `FinLinAut`: concrete finite `ℝ₊V`-automata.
- `FinLinAut.IsPGF`, `FinLinAut.IsPGA`, `DistPGA`: PGFs, PGAs, and 1-variable distribution PGAs.
- `FinLinAut.parikh`, `FinLinAut.wordBehavior`, `FinLinAut.stripVars`: Parikh & word bridges.
- `geomPGA`, `bernPGA`, `diracPGA`, `unifPGA`: basic distribution PGAs.

## Main results

- `FinLinAut.coeff_behavior_eq_tsum_wordBehavior`: Parikh projection of word-level weights.
- `FinLinAut.mass_behavior_eq_stripVars`: exact mass equals variable-stripped automaton behavior.
- `geomPGA_coeff_behavior`, `bernPGA_behavior`, `diracPGA_behavior`, `unifPGA_behavior`: exact
  behaviors of the four basic distribution automata (`main.tex:637`).
- `exampleFPS_mass`: Example 1's joint power series has total mass `1`.
-/

public section

namespace Papers.arxiv_2509_15074

open scoped ENNReal NNReal BigOperators

/-! ### `ℝ₊V`-automata, PGFs, and PGAs (Example 2 & Definition 2 `def:pga`) -/

/-- The subset `ℝ₊V = {r X | r ∈ ℝ₊, X ∈ V} ∪ ℝ₊ ⊆ ℝ₊^∞⟪ℕ^V⟫` (`main.tex:612`). -/
def LinSubset (V : Type) : Set (MvPowerSeries V ℝ≥0∞) :=
  {f | (∃ r : ℝ≥0, f = MvPowerSeries.C (r : ℝ≥0∞)) ∨
    (∃ (r : ℝ≥0) (X : V), f = MvPowerSeries.C (r : ℝ≥0∞) * MvPowerSeries.X X)}

theorem zero_mem_linSubset (V : Type) : (0 : MvPowerSeries V ℝ≥0∞) ∈ LinSubset V :=
  Or.inl ⟨0, by simp⟩

theorem linSubset_nonempty (V : Type) : (LinSubset V).Nonempty :=
  ⟨0, zero_mem_linSubset V⟩

/-- A single entry of an `ℝ₊V`-automaton: weight `r ∈ ℝ₊` and optional variable label `X ∈ V`
(`none` represents a scalar / ε-transition `r`, `some X` represents `r · X`). -/
@[ext]
structure LinEntry (V : Type) where
  /-- Nonnegative finite real weight `r ∈ ℝ₊`. -/
  weight : ℝ≥0
  /-- Optional variable symbol (`none` for ε-label, `some X` for variable `X`). -/
  var : Option V

namespace LinEntry

variable {V : Type}

/-- Zero entry (weight `0`, no variable). -/
@[expose] def zero : LinEntry V := ⟨0, none⟩

/-- Scalar / ε-transition entry `r ∈ ℝ₊`. -/
@[expose] def eps (r : ℝ≥0) : LinEntry V := ⟨r, none⟩

/-- Variable-labeled entry `r · X`. -/
@[expose] def ofVar (r : ℝ≥0) (X : V) : LinEntry V := ⟨r, some X⟩

@[simp] theorem zero_weight : (zero : LinEntry V).weight = 0 := rfl
@[simp] theorem zero_var : (zero : LinEntry V).var = none := rfl
@[simp] theorem eps_weight (r : ℝ≥0) : (eps r : LinEntry V).weight = r := rfl
@[simp] theorem eps_var (r : ℝ≥0) : (eps r : LinEntry V).var = none := rfl
@[simp] theorem ofVar_weight (r : ℝ≥0) (X : V) : (ofVar r X).weight = r := rfl
@[simp] theorem ofVar_var (r : ℝ≥0) (X : V) : (ofVar r X).var = some X := rfl

/-- Embedding of `LinEntry V` into `MvPowerSeries V ℝ≥0∞`. -/
@[expose] noncomputable def toSeries (e : LinEntry V) : MvPowerSeries V ℝ≥0∞ :=
  match e.var with
  | none => MvPowerSeries.C (e.weight : ℝ≥0∞)
  | some X => MvPowerSeries.C (e.weight : ℝ≥0∞) * MvPowerSeries.X X

theorem toSeries_eq_of_var_none {e : LinEntry V} (h : e.var = none) :
    e.toSeries = MvPowerSeries.C (e.weight : ℝ≥0∞) := by simp [toSeries, h]

theorem toSeries_eq_of_var_some {e : LinEntry V} {X : V} (h : e.var = some X) :
    e.toSeries = MvPowerSeries.C (e.weight : ℝ≥0∞) * MvPowerSeries.X X := by simp [toSeries, h]

theorem toSeries_mem_linSubset (e : LinEntry V) : e.toSeries ∈ LinSubset V := by
  cases hv : e.var with
  | none => exact Or.inl ⟨e.weight, by simp [toSeries, hv]⟩
  | some X => exact Or.inr ⟨e.weight, X, by simp [toSeries, hv]⟩

@[simp] theorem toSeries_zero : (zero : LinEntry V).toSeries = 0 := by
  simp [zero, toSeries]

@[simp] theorem toSeries_eps (r : ℝ≥0) :
    (eps r : LinEntry V).toSeries = MvPowerSeries.C (r : ℝ≥0∞) := by
  simp [eps, toSeries]

@[simp] theorem toSeries_ofVar (r : ℝ≥0) (X : V) :
    (ofVar r X).toSeries = MvPowerSeries.C (r : ℝ≥0∞) * MvPowerSeries.X X := by
  simp [ofVar, toSeries]

/-- Coefficient of `e.toSeries` at valuation `σ`. -/
theorem coeff_toSeries (e : LinEntry V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ e.toSeries = by
      classical
      exact match e.var with
        | none => if σ = 0 then (e.weight : ℝ≥0∞) else 0
        | some X => if σ = Finsupp.single X 1 then (e.weight : ℝ≥0∞) else 0 := by
  classical
  cases hv : e.var with
  | none =>
    simp [toSeries, hv, MvPowerSeries.coeff_C]
  | some X =>
    simp only [toSeries, hv, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
    split_ifs <;> simp

theorem toSeries_eq_zero_iff (e : LinEntry V) : e.toSeries = 0 ↔ e.weight = 0 := by
  classical
  constructor
  · intro h
    cases hv : e.var with
    | none =>
      have hc := congrArg (MvPowerSeries.coeff 0) h
      simp only [coeff_toSeries, hv, ite_true, map_zero, ENNReal.coe_eq_zero] at hc
      exact hc
    | some X =>
      have hc := congrArg (MvPowerSeries.coeff (Finsupp.single X 1)) h
      simp only [coeff_toSeries, hv, ite_true, map_zero, ENNReal.coe_eq_zero] at hc
      exact hc
  · intro hw
    ext σ
    cases hv : e.var <;> simp [coeff_toSeries, hv, hw]

/-- An entry is normalized iff its series is supported on `{0}` (`weight = 0 ∨ var = none`). -/
@[expose] def IsNormalized (e : LinEntry V) : Prop :=
  e.weight = 0 ∨ e.var = none

theorem isNormalized_iff_coeff (e : LinEntry V) :
    e.IsNormalized ↔ ∀ σ : V →₀ ℕ, σ ≠ 0 → MvPowerSeries.coeff σ e.toSeries = 0 := by
  classical
  constructor
  · intro h σ hσ
    rcases h with hw | hv
    · have h0 : e.toSeries = 0 := (toSeries_eq_zero_iff e).mpr hw
      rw [h0, map_zero]
    · simp [coeff_toSeries, hv, hσ]
  · intro h
    cases hv : e.var with
    | none => exact Or.inr hv
    | some X =>
      left
      have hne : Finsupp.single X 1 ≠ (0 : V →₀ ℕ) := by simp
      have hc := h (Finsupp.single X 1) hne
      simpa [coeff_toSeries, hv] using hc

/-- Scaling a `LinEntry` by a nonnegative real scalar `c ∈ ℝ₊`. -/
@[expose] def scale (c : ℝ≥0) (e : LinEntry V) : LinEntry V :=
  ⟨c * e.weight, e.var⟩

@[simp] theorem toSeries_scale (c : ℝ≥0) (e : LinEntry V) :
    (e.scale c).toSeries = MvPowerSeries.C (c : ℝ≥0∞) * e.toSeries := by
  cases hv : e.var with
  | none =>
    simp only [scale, toSeries, hv, ENNReal.coe_mul]
    rw [map_mul]
  | some X =>
    simp only [scale, toSeries, hv, ENNReal.coe_mul]
    rw [map_mul, mul_assoc]

theorem isNormalized_zero : (zero (V := V)).IsNormalized := Or.inl rfl

theorem isNormalized_eps (r : ℝ≥0) : (eps r : LinEntry V).IsNormalized := Or.inr rfl

theorem isNormalized_scale (c : ℝ≥0) {e : LinEntry V} (he : e.IsNormalized) :
    (e.scale c).IsNormalized := by
  rcases he with hw | hv
  · exact Or.inl (by simp [scale, hw])
  · exact Or.inr hv

end LinEntry

/-- A concrete finite `ℝ₊V`-automaton with state set `Fin numStates` (`numStates > 0`), bridging
directly to `WeightedAutomaton (MvPowerSeries V ℝ≥0∞) (LinSubset V) (Fin numStates)`. -/
structure FinLinAut (V : Type) where
  /-- Number of states `|Q| > 0`. -/
  numStates : ℕ
  /-- The state set is nonempty. -/
  numStates_pos : 0 < numStates
  /-- Transition entries `M_{q,r} ∈ ℝ₊V`. -/
  trans : Fin numStates → Fin numStates → LinEntry V
  /-- Initial weight entries `I_q ∈ ℝ₊V`. -/
  init : Fin numStates → LinEntry V
  /-- Final weight entries `F_q ∈ ℝ₊V`. -/
  final : Fin numStates → LinEntry V

namespace FinLinAut

variable {V : Type}

/-- Convert a `FinLinAut V` to a `WeightedAutomaton` over `MvPowerSeries V ℝ≥0∞` with subset
`LinSubset V`. -/
noncomputable def toWeightedAutomaton (A : FinLinAut V) :
    WeightedAutomaton (MvPowerSeries V ℝ≥0∞) (LinSubset V) (Fin A.numStates) where
  nonempty := ⟨⟨0, A.numStates_pos⟩⟩
  trans q r := (A.trans q r).toSeries
  init q := (A.init q).toSeries
  final q := (A.final q).toSeries
  trans_mem q r := (A.trans q r).toSeries_mem_linSubset
  init_mem q := (A.init q).toSeries_mem_linSubset
  final_mem q := (A.final q).toSeries_mem_linSubset

@[simp] theorem toWeightedAutomaton_trans (A : FinLinAut V) (q r : Fin A.numStates) :
    A.toWeightedAutomaton.trans q r = (A.trans q r).toSeries := by rfl

@[simp] theorem toWeightedAutomaton_init (A : FinLinAut V) (q : Fin A.numStates) :
    A.toWeightedAutomaton.init q = (A.init q).toSeries := by rfl

@[simp] theorem toWeightedAutomaton_final (A : FinLinAut V) (q : Fin A.numStates) :
    A.toWeightedAutomaton.final q = (A.final q).toSeries := by rfl

/-- Behavior `‖𝒜‖ ∈ ℝ₊^∞⟪ℕ^V⟫` of a `FinLinAut V`. -/
@[expose] noncomputable def behavior (A : FinLinAut V) : MvPowerSeries V ℝ≥0∞ :=
  A.toWeightedAutomaton.behavior

theorem behavior_eq_toWeightedAutomaton (A : FinLinAut V) :
    A.behavior = A.toWeightedAutomaton.behavior := rfl

/-- Normalization of a `FinLinAut V` (`main.tex:604`): all initial and final weights are scalar
(supported on `{0}`). -/
@[expose] def IsNormalized (A : FinLinAut V) : Prop :=
  (∀ q, (A.init q).IsNormalized) ∧ (∀ q, (A.final q).IsNormalized)

/-- Size `|𝒜|` of a `FinLinAut V`: number of transitions with non-zero weight (`main.tex:1083`). -/
@[expose] noncomputable def size (A : FinLinAut V) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
    (A.trans p.1 p.2).weight ≠ 0).card

theorem size_eq_card (A : FinLinAut V) :
    A.size = by
      classical
      exact (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
        (A.trans p.1 p.2).weight ≠ 0).card := rfl

theorem size_eq_card_ne_zero (A : FinLinAut V) :
    A.size = by
      classical
      exact (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
        (A.trans p.1 p.2).toSeries ≠ 0).card := by
  classical
  rw [size_eq_card A]
  congr 1
  ext p
  simp [LinEntry.toSeries_eq_zero_iff]

/-- Total mass `∑_{σ ∈ ℕ^V} f(σ) ∈ ℝ₊^∞` of a formal power series. -/
@[expose] noncomputable def seriesMass (f : MvPowerSeries V ℝ≥0∞) : ℝ≥0∞ :=
  ∑' σ : V →₀ ℕ, MvPowerSeries.coeff σ f

theorem seriesMass_eq_tsum (f : MvPowerSeries V ℝ≥0∞) :
    seriesMass f = ∑' σ : V →₀ ℕ, MvPowerSeries.coeff σ f := rfl

/-- A formal power series is a PGF (`main.tex:626`) iff its total mass is at most `1`. -/
@[expose] def IsPGF (f : MvPowerSeries V ℝ≥0∞) : Prop :=
  seriesMass f ≤ 1

/-- Definition 2 (`def:pga`, `main.tex:629-632`): a `FinLinAut V` is a PGA iff its behavior is a
PGF, i.e., `∑_{σ ∈ ℕ^V} ‖𝒜‖(σ) ≤ 1`. -/
@[expose] def IsPGA (A : FinLinAut V) : Prop :=
  IsPGF A.behavior

/-- Mass of the behavior of `A`. -/
@[expose] noncomputable def mass (A : FinLinAut V) : ℝ≥0∞ :=
  seriesMass A.behavior

theorem mass_eq_seriesMass (A : FinLinAut V) : A.mass = seriesMass A.behavior := rfl

theorem mass_eq_tsum (A : FinLinAut V) :
    A.mass = ∑' σ : V →₀ ℕ, MvPowerSeries.coeff σ A.behavior := rfl

theorem isPGA_iff (A : FinLinAut V) : A.IsPGA ↔ A.mass ≤ 1 :=
  (Iff.rfl : IsPGF A.behavior ↔ seriesMass A.behavior ≤ 1)

/-- Relabel all variable symbols along a map `f : V → W`. -/
@[expose] def mapVars {W : Type} (f : V → W) (A : FinLinAut V) : FinLinAut W where
  numStates := A.numStates
  numStates_pos := A.numStates_pos
  trans q r := ⟨(A.trans q r).weight, (A.trans q r).var.map f⟩
  init q := ⟨(A.init q).weight, (A.init q).var.map f⟩
  final q := ⟨(A.final q).weight, (A.final q).var.map f⟩

theorem isNormalized_mapVars {W : Type} (f : V → W) {A : FinLinAut V} (hA : A.IsNormalized) :
    (A.mapVars f).IsNormalized := by
  constructor
  · intro q
    rcases hA.1 q with hw | hv
    · exact Or.inl hw
    · exact Or.inr (by simp [mapVars, hv])
  · intro q
    rcases hA.2 q with hw | hv
    · exact Or.inl hw
    · exact Or.inr (by simp [mapVars, hv])

@[simp] theorem numStates_mapVars {W : Type} (f : V → W) (A : FinLinAut V) :
    (A.mapVars f).numStates = A.numStates := rfl

@[simp] theorem size_mapVars {W : Type} (f : V → W) (A : FinLinAut V) :
    (A.mapVars f).size = A.size := by
  rw [size_eq_card (A.mapVars f), size_eq_card A]
  rfl

/-! ### Variable-stripped `ℝ₊`-automaton and word-lifting semantics -/

/-- The variable-stripped `ℝ₊`-automaton `𝒜'` obtained from `𝒜` by dropping all variable symbols
from `trans`, `init`, and `final` (`main.tex:649`). -/
@[expose] def stripVars (A : FinLinAut V) : WeightedAutomaton ℝ≥0∞ Set.univ (Fin A.numStates) where
  nonempty := ⟨⟨0, A.numStates_pos⟩⟩
  trans q r := ((A.trans q r).weight : ℝ≥0∞)
  init q := ((A.init q).weight : ℝ≥0∞)
  final q := ((A.final q).weight : ℝ≥0∞)
  trans_mem _ _ := trivial
  init_mem _ := trivial
  final_mem _ := trivial

@[simp] theorem stripVars_trans (A : FinLinAut V) (q r : Fin A.numStates) :
    A.stripVars.trans q r = ((A.trans q r).weight : ℝ≥0∞) := rfl

@[simp] theorem stripVars_init (A : FinLinAut V) (q : Fin A.numStates) :
    A.stripVars.init q = ((A.init q).weight : ℝ≥0∞) := rfl

@[simp] theorem stripVars_final (A : FinLinAut V) (q : Fin A.numStates) :
    A.stripVars.final q = ((A.final q).weight : ℝ≥0∞) := rfl

/-- Parikh image `Ψ(w) = λ X. |w|_X ∈ ℕ^V` of a word `w ∈ V*` (`main.tex:743`). -/
noncomputable def parikh (w : List V) : V →₀ ℕ :=
  (w.map fun X => Finsupp.single X 1).sum

@[simp] theorem parikh_nil : parikh ([] : List V) = 0 := by
  simp [parikh]

@[simp] theorem parikh_cons (X : V) (w : List V) :
    parikh (X :: w) = Finsupp.single X 1 + parikh w := by
  simp [parikh]

@[simp] theorem parikh_append (u v : List V) :
    parikh (u ++ v) = parikh u + parikh v := by
  simp [parikh, List.map_append, List.sum_append]

theorem parikh_singleton (X : V) :
    parikh [X] = Finsupp.single X 1 := by
  simp [parikh]

theorem parikh_apply [DecidableEq V] (w : List V) (X : V) :
    parikh w X = w.count X := by
  induction w with
  | nil => simp
  | cons Y ws ih =>
    simp only [parikh_cons, Finsupp.add_apply, Finsupp.single_apply, ih, List.count_cons,
      beq_iff_eq]
    by_cases h : Y = X
    · subst h; simp [add_comm]
    · simp [h]

theorem parikh_eq_iff_perm (u v : List V) : parikh u = parikh v ↔ u.Perm v := by
  classical
  rw [List.perm_iff_count]
  constructor
  · intro h X
    simpa [parikh_apply] using DFunLike.congr_fun h X
  · intro h
    ext X
    simpa [parikh_apply] using h X

/-- Non-commutative word-level entry associated to a `LinEntry V` in `FPS ℝ≥0∞ (FreeMonoid V)`. -/
@[expose] noncomputable def entryWordSeries (e : LinEntry V) : FPS ℝ≥0∞ (FreeMonoid V) :=
  ⟨fun w => by
    classical
    exact match e.var with
      | none => if w = 1 then (e.weight : ℝ≥0∞) else 0
      | some X => if w = FreeMonoid.of X then (e.weight : ℝ≥0∞) else 0⟩

theorem coeff_entryWordSeries_of_var_none {e : LinEntry V} (h : e.var = none) (w : FreeMonoid V) :
    (entryWordSeries e).coeff w = by
      classical exact if w = 1 then (e.weight : ℝ≥0∞) else 0 := by
  classical simp [entryWordSeries, h]

theorem coeff_entryWordSeries_of_var_some {e : LinEntry V} {X : V} (h : e.var = some X)
    (w : FreeMonoid V) :
    (entryWordSeries e).coeff w = by
      classical exact if w = FreeMonoid.of X then (e.weight : ℝ≥0∞) else 0 := by
  classical simp [entryWordSeries, h]

@[simp] theorem entryWordSeries_zero : entryWordSeries (LinEntry.zero : LinEntry V) = 0 := by
  classical ext w; simp [entryWordSeries, LinEntry.zero]

/-- Word-level transition matrix `M̂` over `FPS ℝ≥0∞ (FreeMonoid V)`. -/
@[expose] noncomputable def wordTrans (A : FinLinAut V) :
    Matrix (Fin A.numStates) (Fin A.numStates) (FPS ℝ≥0∞ (FreeMonoid V)) :=
  fun q r => entryWordSeries (A.trans q r)

/-- Word-level weighted automaton lifting `A` to `FPS ℝ≥0∞ (FreeMonoid V)`. -/
@[expose] noncomputable def toWordAutomaton (A : FinLinAut V) :
    WeightedAutomaton (FPS ℝ≥0∞ (FreeMonoid V)) Set.univ (Fin A.numStates) where
  nonempty := ⟨⟨0, A.numStates_pos⟩⟩
  trans := A.wordTrans
  init q := entryWordSeries (A.init q)
  final q := entryWordSeries (A.final q)
  trans_mem _ _ := trivial
  init_mem _ := trivial
  final_mem _ := trivial

/-- Word-level behavior `‖𝒜̂‖(w) ∈ ℝ≥0∞` for `w ∈ V*`. -/
@[expose] noncomputable def wordBehavior (A : FinLinAut V) (w : List V) : ℝ≥0∞ :=
  A.toWordAutomaton.behavior.coeff (FreeMonoid.ofList w)

theorem wordBehavior_eq (A : FinLinAut V) (w : List V) :
    A.wordBehavior w = A.toWordAutomaton.behavior.coeff (FreeMonoid.ofList w) := rfl

/-- The Parikh projection `Ψ_* : FPS ℝ≥0∞ (FreeMonoid V) →+* MvPowerSeries V ℝ≥0∞`. -/
noncomputable def parikhProj (f : FPS ℝ≥0∞ (FreeMonoid V)) : MvPowerSeries V ℝ≥0∞ :=
  fun σ => ∑' w : {w : List V // parikh w = σ}, f.coeff (FreeMonoid.ofList w.1)

theorem coeff_parikhProj (f : FPS ℝ≥0∞ (FreeMonoid V)) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (parikhProj f) =
      ∑' w : {w : List V // parikh w = σ}, f.coeff (FreeMonoid.ofList w.1) := by
  rfl

theorem parikhProj_zero : parikhProj (0 : FPS ℝ≥0∞ (FreeMonoid V)) = 0 := by
  ext σ; simp [coeff_parikhProj]

theorem parikhProj_one : parikhProj (1 : FPS ℝ≥0∞ (FreeMonoid V)) = 1 := by
  classical
  ext σ
  rw [coeff_parikhProj, MvPowerSeries.coeff_one]
  by_cases hσ : σ = 0
  · subst hσ
    have hnil : ∀ w : {w : List V // parikh w = 0},
        (1 : FPS ℝ≥0∞ (FreeMonoid V)).coeff (FreeMonoid.ofList w.1) =
        if w = ⟨[], parikh_nil⟩ then 1 else 0 := by
      intro ⟨w, hw⟩
      rw [FPS.coeff_one]
      have : FreeMonoid.ofList w = 1 ↔ w = [] := by
        cases w <;> simp
      simp only [this, Subtype.mk.injEq]
    simp_rw [hnil]
    rw [tsum_ite_eq]
    simp
  · simp only [hσ, ite_false]
    refine tsum_eq_zero_iff.mpr fun ⟨w, hw⟩ => ?_
    rw [FPS.coeff_one]
    have hne : FreeMonoid.ofList w ≠ 1 := by
      intro h
      have hw0 : w = [] := by
        have := congrArg FreeMonoid.toList h
        simpa using this
      subst hw0
      exact hσ (parikh_nil.symm.trans hw).symm
    simp [hne]

theorem parikhProj_add (f g : FPS ℝ≥0∞ (FreeMonoid V)) :
    parikhProj (f + g) = parikhProj f + parikhProj g := by
  ext σ
  simp only [coeff_parikhProj, map_add, FPS.coeff_add]
  exact tsum_add

theorem parikhProj_infSum {I : Type} (F : I → FPS ℝ≥0∞ (FreeMonoid V)) :
    parikhProj (OmegaContinuousSemiring.infSum F) =
      OmegaContinuousSemiring.infSum (fun i => parikhProj (F i)) := by
  ext σ
  simp only [coeff_parikhProj, coeff_infSum_mvPowerSeries, FPS.coeff_infSum, infSum_ennreal]
  exact OmegaContinuousSemiring.infSum_comm (S := ℝ≥0∞)
    (fun (w : {w : List V // parikh w = σ}) (i : I) => (F i).coeff (FreeMonoid.ofList w.1))

theorem parikhProj_mul (f g : FPS ℝ≥0∞ (FreeMonoid V)) :
    parikhProj (f * g) = parikhProj f * parikhProj g := by
  classical
  ext σ
  rw [coeff_parikhProj, MvPowerSeries.coeff_mul]
  simp_rw [coeff_parikhProj, FPS.coeff_mul, infSum_ennreal]
  have hlhs :
      (∑' w : {w : List V // parikh w = σ},
        ∑' p : {p : FreeMonoid V × FreeMonoid V // p.1 * p.2 = FreeMonoid.ofList w.1},
          f.coeff p.1.1 * g.coeff p.1.2) =
      ∑' uv : {uv : List V × List V // parikh uv.1 + parikh uv.2 = σ},
        f.coeff (FreeMonoid.ofList uv.1.1) * g.coeff (FreeMonoid.ofList uv.1.2) := by
    rw [← tsum_sigma' (f := fun (x : Σ w : {w : List V // parikh w = σ},
        {p : FreeMonoid V × FreeMonoid V // p.1 * p.2 = FreeMonoid.ofList w.1}) =>
      f.coeff x.2.1.1 * g.coeff x.2.1.2)]
    let e : (Σ w : {w : List V // parikh w = σ},
          {p : FreeMonoid V × FreeMonoid V // p.1 * p.2 = FreeMonoid.ofList w.1}) ≃
        {uv : List V × List V // parikh uv.1 + parikh uv.2 = σ} :=
      { toFun := fun ⟨⟨w, hw⟩, ⟨⟨u, v⟩, huv⟩⟩ =>
          ⟨(FreeMonoid.toList u, FreeMonoid.toList v), by
            have hlist : FreeMonoid.toList u ++ FreeMonoid.toList v = w := by
              have := congrArg FreeMonoid.toList huv
              simpa using this
            rw [← parikh_append, hlist, hw]⟩
        invFun := fun ⟨⟨u, v⟩, huv⟩ =>
          ⟨⟨u ++ v, by rw [parikh_append, huv]⟩,
            ⟨(FreeMonoid.ofList u, FreeMonoid.ofList v), rfl⟩⟩
        left_inv := fun ⟨⟨w, hw⟩, ⟨⟨u, v⟩, huv⟩⟩ => by
          have hlist : FreeMonoid.toList u ++ FreeMonoid.toList v = w := by
            have := congrArg FreeMonoid.toList huv
            simpa using this
          subst hlist
          rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    exact Equiv.tsum_eq e (fun uv : {uv : List V × List V // parikh uv.1 + parikh uv.2 = σ} =>
      f.coeff (FreeMonoid.ofList uv.1.1) * g.coeff (FreeMonoid.ofList uv.1.2))
  rw [hlhs]
  have hrhs :
      (∑ ab ∈ Finset.antidiagonal σ,
        (∑' u : {u : List V // parikh u = ab.1}, f.coeff (FreeMonoid.ofList u.1)) *
        (∑' v : {v : List V // parikh v = ab.2}, g.coeff (FreeMonoid.ofList v.1))) =
      ∑' ab : {ab : (V →₀ ℕ) × (V →₀ ℕ) // ab ∈ Finset.antidiagonal σ},
        ∑' uv : {u : List V // parikh u = ab.1.1} × {v : List V // parikh v = ab.1.2},
          f.coeff (FreeMonoid.ofList uv.1.1) * g.coeff (FreeMonoid.ofList uv.2.1) := by
    symm
    rw [tsum_fintype,
      Finset.sum_coe_sort (Finset.antidiagonal σ)
        (fun ab =>
          ∑' uv : {u : List V // parikh u = ab.1} × {v : List V // parikh v = ab.2},
            f.coeff (FreeMonoid.ofList uv.1.1) * g.coeff (FreeMonoid.ofList uv.2.1))]
    refine Finset.sum_congr rfl fun ab _ => ?_
    exact (OmegaContinuousSemiring.infSum_mul_infSum (S := ℝ≥0∞)
      (fun u : {u : List V // parikh u = ab.1} => f.coeff (FreeMonoid.ofList u.1))
      (fun v : {v : List V // parikh v = ab.2} => g.coeff (FreeMonoid.ofList v.1))).symm
  rw [hrhs, ← tsum_sigma' (f := fun (x : Σ ab : {ab : (V →₀ ℕ) × (V →₀ ℕ) //
        ab ∈ Finset.antidiagonal σ},
      {u : List V // parikh u = ab.1.1} × {v : List V // parikh v = ab.1.2}) =>
    f.coeff (FreeMonoid.ofList x.2.1.1) * g.coeff (FreeMonoid.ofList x.2.2.1))]
  let e2 : (Σ ab : {ab : (V →₀ ℕ) × (V →₀ ℕ) // ab ∈ Finset.antidiagonal σ},
        {u : List V // parikh u = ab.1.1} × {v : List V // parikh v = ab.1.2}) ≃
      {uv : List V × List V // parikh uv.1 + parikh uv.2 = σ} :=
    { toFun := fun ⟨⟨⟨a, b⟩, hab⟩, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩ =>
        ⟨(u, v), by rw [hu, hv, Finset.mem_antidiagonal.mp hab]⟩
      invFun := fun ⟨⟨u, v⟩, huv⟩ =>
        ⟨⟨(parikh u, parikh v), Finset.mem_antidiagonal.mpr huv⟩, ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩⟩
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩
        dsimp only at hu hv ⊢
        cases hu; cases hv; rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  exact (Equiv.tsum_eq e2 _).symm

theorem parikhProj_entryWordSeries (e : LinEntry V) :
    parikhProj (entryWordSeries e) = e.toSeries := by
  classical
  ext σ
  rw [coeff_parikhProj, LinEntry.coeff_toSeries]
  cases hv : e.var with
  | none =>
    by_cases hσ : σ = 0
    · subst hσ
      have heq : ∀ w : {w : List V // parikh w = 0},
          (entryWordSeries e).coeff (FreeMonoid.ofList w.1) =
          if w = ⟨[], parikh_nil⟩ then (e.weight : ℝ≥0∞) else 0 := by
        intro ⟨w, hw⟩
        simp only [entryWordSeries, hv, Subtype.mk.injEq]
        have : FreeMonoid.ofList w = 1 ↔ w = [] := by cases w <;> simp
        simp only [this]
      simp_rw [heq]
      rw [tsum_ite_eq]
      simp
    · simp only [hσ, ite_false]
      refine tsum_eq_zero_iff.mpr fun ⟨w, hw⟩ => ?_
      simp only [entryWordSeries, hv]
      have hne : FreeMonoid.ofList w ≠ 1 := by
        intro h
        have hw0 : w = [] := by
          have := congrArg FreeMonoid.toList h
          simpa using this
        subst hw0
        exact hσ (parikh_nil.symm.trans hw).symm
      simp [hne]
  | some X =>
    by_cases hσ : σ = Finsupp.single X 1
    · subst hσ
      have heq : ∀ w : {w : List V // parikh w = Finsupp.single X 1},
          (entryWordSeries e).coeff (FreeMonoid.ofList w.1) =
          if w = ⟨[X], parikh_singleton X⟩ then (e.weight : ℝ≥0∞) else 0 := by
        intro ⟨w, hw⟩
        simp only [entryWordSeries, hv, Subtype.mk.injEq]
        have : FreeMonoid.ofList w = FreeMonoid.of X ↔ w = [X] := by
          constructor
          · intro h; simpa using congrArg FreeMonoid.toList h
          · rintro rfl; rfl
        simp only [this]
      simp_rw [heq]
      rw [tsum_ite_eq]
      simp
    · simp only [hσ, ite_false]
      refine tsum_eq_zero_iff.mpr fun ⟨w, hw⟩ => ?_
      simp only [entryWordSeries, hv]
      have hne : FreeMonoid.ofList w ≠ FreeMonoid.of X := by
        intro h
        have hwx : w = [X] := by simpa using congrArg FreeMonoid.toList h
        subst hwx
        exact hσ (hw.symm.trans (parikh_singleton X))
      simp [hne]

theorem parikhProj_matrix_pow {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q (FPS ℝ≥0∞ (FreeMonoid V))) (n : ℕ) (q r : Q) :
    parikhProj ((M ^ n) q r) = ((M.map parikhProj) ^ n) q r := by
  induction n generalizing q r with
  | zero =>
    by_cases h : q = r
    · subst h; simp [parikhProj_one]
    · simp [h, parikhProj_zero]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply, Matrix.map_apply]
    have hsum : ∀ (s : Finset Q) (f : Q → FPS ℝ≥0∞ (FreeMonoid V)),
        parikhProj (∑ u ∈ s, f u) = ∑ u ∈ s, parikhProj (f u) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [parikhProj_zero]
      | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, parikhProj_add, ihs]
    rw [hsum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [parikhProj_mul, ih]

/-- Every coefficient `‖𝒜‖(σ)` equals the sum of word-level path weights over all words `w` with
Parikh image `Ψ(w) = σ`. -/
theorem coeff_behavior_eq_tsum_wordBehavior (A : FinLinAut V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ A.behavior =
      ∑' w : {w : List V // parikh w = σ}, A.wordBehavior w.1 := by
  unfold wordBehavior
  rw [← coeff_parikhProj A.toWordAutomaton.behavior σ]
  congr 1
  unfold behavior
  rw [WeightedAutomaton.behavior_eq_sum, WeightedAutomaton.behavior_eq_sum]
  have hsum : ∀ {α : Type} (s : Finset α) (f : α → FPS ℝ≥0∞ (FreeMonoid V)),
      parikhProj (∑ a ∈ s, f a) = ∑ a ∈ s, parikhProj (f a) := by
    intro α s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [parikhProj_zero]
    | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, parikhProj_add, ihs]
  rw [hsum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [parikhProj_mul, parikhProj_mul]
  have hinit : A.toWeightedAutomaton.init q = parikhProj (A.toWordAutomaton.init q) :=
    (parikhProj_entryWordSeries (A.init q)).symm
  have hfinal : A.toWeightedAutomaton.final r = parikhProj (A.toWordAutomaton.final r) :=
    (parikhProj_entryWordSeries (A.final r)).symm
  rw [hinit, hfinal]
  congr 1
  congr 1
  rw [matStar_apply, matStar_apply]
  have hnat : ∀ (F : ℕ → FPS ℝ≥0∞ (FreeMonoid V)),
      parikhProj (OmegaContinuousSemiring.natInfSum F) =
      OmegaContinuousSemiring.natInfSum (fun n => parikhProj (F n)) := by
    intro F
    ext τ
    rw [coeff_parikhProj, coeff_natInfSum_mvPowerSeries]
    simp_rw [FPS.coeff_natInfSum, natInfSum_ennreal, coeff_parikhProj]
    exact OmegaContinuousSemiring.infSum_comm (S := ℝ≥0∞)
      (fun (w : {w : List V // parikh w = τ}) (n : ℕ) => (F n).coeff (FreeMonoid.ofList w.1))
  rw [hnat]
  congr 1
  funext n
  rw [parikhProj_matrix_pow]
  have hmap : A.toWordAutomaton.trans.map parikhProj = A.toWeightedAutomaton.trans :=
    Matrix.ext fun u v => parikhProj_entryWordSeries (A.trans u v)
  rw [hmap]

/-- Total probability mass of `f * g` equals `seriesMass f * seriesMass g`. -/
theorem seriesMass_mul (f g : MvPowerSeries V ℝ≥0∞) :
    seriesMass (f * g) = seriesMass f * seriesMass g := by
  classical
  unfold seriesMass
  simp_rw [MvPowerSeries.coeff_mul]
  have hprod : (∑' σ : V →₀ ℕ, MvPowerSeries.coeff σ f) *
      (∑' τ : V →₀ ℕ, MvPowerSeries.coeff τ g) =
      ∑' p : (V →₀ ℕ) × (V →₀ ℕ), MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g :=
    OmegaContinuousSemiring.infSum_mul_infSum (S := ℝ≥0∞)
      (fun a => MvPowerSeries.coeff a f) (fun b => MvPowerSeries.coeff b g)
  rw [hprod, ← tsum_fiberwise
    (fun p : (V →₀ ℕ) × (V →₀ ℕ) => MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g)
    (fun p : (V →₀ ℕ) × (V →₀ ℕ) => p.1 + p.2)]
  congr 1
  funext σ
  let e : ↥(Finset.antidiagonal σ) ≃
      ↥((fun p : (V →₀ ℕ) × (V →₀ ℕ) => p.1 + p.2) ⁻¹' {σ}) :=
    { toFun := fun ⟨p, hp⟩ => ⟨p, Finset.mem_antidiagonal.mp hp⟩
      invFun := fun ⟨p, hp⟩ => ⟨p, Finset.mem_antidiagonal.mpr hp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.tsum_eq e, tsum_fintype,
    ← Finset.sum_coe_sort (Finset.antidiagonal σ)
      (fun p => MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g)]
  rfl

@[simp] theorem seriesMass_zero : seriesMass (0 : MvPowerSeries V ℝ≥0∞) = 0 := by
  simp [seriesMass]

@[simp] theorem seriesMass_one : seriesMass (1 : MvPowerSeries V ℝ≥0∞) = 1 := by
  classical
  unfold seriesMass
  simp_rw [MvPowerSeries.coeff_one]
  exact tsum_ite_eq 0 1

theorem seriesMass_add (f g : MvPowerSeries V ℝ≥0∞) :
    seriesMass (f + g) = seriesMass f + seriesMass g := by
  simp only [seriesMass, map_add]
  exact tsum_add

theorem seriesMass_infSum {I : Type} (F : I → MvPowerSeries V ℝ≥0∞) :
    seriesMass (OmegaContinuousSemiring.infSum F) = ∑' i, seriesMass (F i) := by
  unfold seriesMass
  simp_rw [coeff_infSum_mvPowerSeries]
  exact OmegaContinuousSemiring.infSum_comm (S := ℝ≥0∞)
    (fun σ i => MvPowerSeries.coeff σ (F i))

theorem seriesMass_natInfSum (F : ℕ → MvPowerSeries V ℝ≥0∞) :
    seriesMass (OmegaContinuousSemiring.natInfSum F) = ∑' n : ℕ, seriesMass (F n) := by
  unfold seriesMass
  simp_rw [coeff_natInfSum_mvPowerSeries]
  exact OmegaContinuousSemiring.infSum_comm (S := ℝ≥0∞)
    (fun σ n => MvPowerSeries.coeff σ (F n))

theorem seriesMass_finsetSum {α : Type*} (s : Finset α) (F : α → MvPowerSeries V ℝ≥0∞) :
    seriesMass (∑ a ∈ s, F a) = ∑ a ∈ s, seriesMass (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, seriesMass_add, ih]

theorem seriesMass_toSeries (e : LinEntry V) :
    seriesMass e.toSeries = (e.weight : ℝ≥0∞) := by
  classical
  unfold seriesMass
  simp_rw [LinEntry.coeff_toSeries]
  cases hv : e.var with
  | none => simp
  | some X => simp

theorem seriesMass_matrix_pow {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q (MvPowerSeries V ℝ≥0∞)) (n : ℕ) (q r : Q) :
    seriesMass ((M ^ n) q r) = ((M.map seriesMass) ^ n) q r := by
  induction n generalizing q r with
  | zero =>
    by_cases h : q = r
    · subst h; simp
    · simp [h]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply, Matrix.map_apply]
    rw [seriesMass_finsetSum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [seriesMass_mul, ih]

/-- Exact mass reduction (`main.tex:650`): the total probability mass `∑_{σ ∈ ℕ^V} ‖𝒜‖(σ)` of any
`ℝ₊V`-automaton `𝒜` equals the behavior `‖𝒜'‖` of the variable-stripped `ℝ₊`-automaton `𝒜'`. -/
theorem mass_behavior_eq_stripVars (A : FinLinAut V) :
    A.mass = A.stripVars.behavior := by
  unfold mass behavior
  rw [WeightedAutomaton.behavior_eq_sum, WeightedAutomaton.behavior_eq_sum]
  rw [seriesMass_finsetSum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [seriesMass_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [seriesMass_mul, seriesMass_mul, toWeightedAutomaton_init, toWeightedAutomaton_final,
    seriesMass_toSeries, seriesMass_toSeries, stripVars_init, stripVars_final]
  congr 1
  congr 1
  rw [matStar_apply, matStar_apply, seriesMass_natInfSum, natInfSum_ennreal]
  congr 1
  funext n
  rw [seriesMass_matrix_pow A.toWeightedAutomaton.trans n q r]
  have hmap : A.toWeightedAutomaton.trans.map seriesMass = A.stripVars.trans := by
    ext u v
    exact seriesMass_toSeries (A.trans u v)
  rw [hmap]

/-- Total mass also equals the sum of word behaviors over all `w ∈ V*`. -/
theorem mass_eq_tsum_wordBehavior (A : FinLinAut V) :
    A.mass = ∑' w : List V, A.wordBehavior w := by
  unfold mass seriesMass
  simp_rw [coeff_behavior_eq_tsum_wordBehavior]
  exact tsum_fiberwise A.wordBehavior parikh

/-- `seriesMass (C c * f) = c * seriesMass f`. -/
theorem seriesMass_C_mul (c : ℝ≥0∞) (f : MvPowerSeries V ℝ≥0∞) :
    seriesMass (MvPowerSeries.C c * f) = c * seriesMass f := by
  unfold seriesMass
  simp_rw [MvPowerSeries.coeff_C_mul]
  exact ENNReal.tsum_mul_left

/-- Pushforward of an `MvPowerSeries V ℝ≥0∞` along an injective variable map `f : V → W`. -/
noncomputable def mapSeries {W : Type} {f : V → W} (_hf : Function.Injective f)
    (g : MvPowerSeries V ℝ≥0∞) : MvPowerSeries W ℝ≥0∞ :=
  fun τ => by
    classical
    exact if h : ∃ σ : V →₀ ℕ, Finsupp.mapDomain f σ = τ then
      MvPowerSeries.coeff h.choose g
    else 0

theorem coeff_mapSeries_mapDomain {W : Type} {f : V → W} (hf : Function.Injective f)
    (g : MvPowerSeries V ℝ≥0∞) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain f σ) (mapSeries hf g) =
      MvPowerSeries.coeff σ g := by
  classical
  have hex : ∃ σ' : V →₀ ℕ, Finsupp.mapDomain f σ' = Finsupp.mapDomain f σ := ⟨σ, rfl⟩
  have hch : hex.choose = σ := Finsupp.mapDomain_injective hf hex.choose_spec
  change (if h : ∃ σ' : V →₀ ℕ, Finsupp.mapDomain f σ' = Finsupp.mapDomain f σ then
    MvPowerSeries.coeff h.choose g else 0) = MvPowerSeries.coeff σ g
  simp only [hex, dite_true, hch]

theorem coeff_mapSeries_of_not_mem {W : Type} {f : V → W} (hf : Function.Injective f)
    (g : MvPowerSeries V ℝ≥0∞) {τ : W →₀ ℕ} (hτ : ∀ σ : V →₀ ℕ, Finsupp.mapDomain f σ ≠ τ) :
    MvPowerSeries.coeff τ (mapSeries hf g) = 0 := by
  classical
  have hnot : ¬ ∃ σ : V →₀ ℕ, Finsupp.mapDomain f σ = τ := by
    rintro ⟨σ, hσ⟩; exact hτ σ hσ
  change (if h : ∃ σ : V →₀ ℕ, Finsupp.mapDomain f σ = τ then
    MvPowerSeries.coeff h.choose g else 0) = 0
  simp only [hnot, dite_false]

private theorem exists_mapDomain_of_le {W : Type} {f : V → W} (hf : Function.Injective f)
    {τ : W →₀ ℕ} {σ : V →₀ ℕ} (hle : τ ≤ Finsupp.mapDomain f σ) :
    ∃ σ' : V →₀ ℕ, Finsupp.mapDomain f σ' = τ := by
  refine ⟨Finsupp.comapDomain f τ hf.injOn, ?_⟩
  ext w
  by_cases hw : ∃ v : V, f v = w
  · rcases hw with ⟨v, rfl⟩
    rw [Finsupp.mapDomain_apply_of_injective hf, Finsupp.comapDomain_apply]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hw]
    have h0 : (Finsupp.mapDomain f σ) w = 0 := Finsupp.mapDomain_of_notMem_range _ _ hw
    have hle' : τ w ≤ (Finsupp.mapDomain f σ) w := hle w
    omega

theorem mapSeries_zero {W : Type} {f : V → W} (hf : Function.Injective f) :
    mapSeries hf (0 : MvPowerSeries V ℝ≥0∞) = 0 := by
  classical
  ext τ
  by_cases h : ∃ σ, Finsupp.mapDomain f σ = τ
  · rcases h with ⟨σ, rfl⟩; simp [coeff_mapSeries_mapDomain]
  · push Not at h; simp [coeff_mapSeries_of_not_mem hf _ h]

theorem mapSeries_one {W : Type} {f : V → W} (hf : Function.Injective f) :
    mapSeries hf (1 : MvPowerSeries V ℝ≥0∞) = 1 := by
  classical
  ext τ
  by_cases h : ∃ σ, Finsupp.mapDomain f σ = τ
  · rcases h with ⟨σ, rfl⟩
    rw [coeff_mapSeries_mapDomain, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    have h0 : Finsupp.mapDomain f σ = 0 ↔ σ = 0 := by
      rw [← Finsupp.mapDomain_zero (f := f)]
      exact (Finsupp.mapDomain_injective hf).eq_iff
    simp [h0]
  · push Not at h
    rw [coeff_mapSeries_of_not_mem hf _ h, MvPowerSeries.coeff_one]
    have hne : τ ≠ 0 := fun h0 => h 0 (by simp [h0])
    simp [hne]

theorem mapSeries_add {W : Type} {f : V → W} (hf : Function.Injective f)
    (g₁ g₂ : MvPowerSeries V ℝ≥0∞) :
    mapSeries hf (g₁ + g₂) = mapSeries hf g₁ + mapSeries hf g₂ := by
  classical
  ext τ
  by_cases h : ∃ σ, Finsupp.mapDomain f σ = τ
  · rcases h with ⟨σ, rfl⟩; simp [coeff_mapSeries_mapDomain]
  · push Not at h; simp [coeff_mapSeries_of_not_mem hf _ h]

theorem mapSeries_infSum {W I : Type} {f : V → W} (hf : Function.Injective f)
    (F : I → MvPowerSeries V ℝ≥0∞) :
    mapSeries hf (OmegaContinuousSemiring.infSum F) =
      OmegaContinuousSemiring.infSum (fun i => mapSeries hf (F i)) := by
  classical
  ext τ
  by_cases h : ∃ σ, Finsupp.mapDomain f σ = τ
  · rcases h with ⟨σ, rfl⟩; simp [coeff_mapSeries_mapDomain]
  · push Not at h; simp [coeff_mapSeries_of_not_mem hf _ h]

theorem mapSeries_mul {W : Type} {f : V → W} (hf : Function.Injective f)
    (g₁ g₂ : MvPowerSeries V ℝ≥0∞) :
    mapSeries hf (g₁ * g₂) = mapSeries hf g₁ * mapSeries hf g₂ := by
  classical
  ext τ
  by_cases h : ∃ σ, Finsupp.mapDomain f σ = τ
  · rcases h with ⟨σ, rfl⟩
    rw [coeff_mapSeries_mapDomain, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_nbij (fun p => (Finsupp.mapDomain f p.1, Finsupp.mapDomain f p.2))
      ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp ⊢
      rw [← Finsupp.mapDomain_add, hp]
    · intro p₁ _ p₂ _ hp
      simp only [Prod.mk.injEq] at hp
      exact Prod.ext (Finsupp.mapDomain_injective hf hp.1)
        (Finsupp.mapDomain_injective hf hp.2)
    · intro p hp
      have hadd : p.1 + p.2 = Finsupp.mapDomain f σ := Finset.mem_antidiagonal.mp hp
      obtain ⟨a, ha⟩ := exists_mapDomain_of_le hf (hadd ▸ le_self_add)
      obtain ⟨b, hb⟩ := exists_mapDomain_of_le hf (hadd ▸ le_add_self)
      refine ⟨(a, b), ?_, Prod.ext ha hb⟩
      rw [Finset.mem_coe, Finset.mem_antidiagonal]
      apply Finsupp.mapDomain_injective hf
      rw [Finsupp.mapDomain_add, ha, hb, hadd]
    · intro p _
      rw [coeff_mapSeries_mapDomain, coeff_mapSeries_mapDomain]
  · push Not at h
    rw [coeff_mapSeries_of_not_mem hf _ h, MvPowerSeries.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases ha : ∃ a, Finsupp.mapDomain f a = p.1
    · rcases ha with ⟨a, ha⟩
      by_cases hb : ∃ b, Finsupp.mapDomain f b = p.2
      · rcases hb with ⟨b, hb⟩
        exfalso
        exact h (a + b) (by rw [Finsupp.mapDomain_add, ha, hb, Finset.mem_antidiagonal.mp hp])
      · push Not at hb
        rw [coeff_mapSeries_of_not_mem hf _ hb, mul_zero]
    · push Not at ha
      rw [coeff_mapSeries_of_not_mem hf _ ha, zero_mul]

theorem mapSeries_toSeries {W : Type} {f : V → W} (hf : Function.Injective f) (e : LinEntry V) :
    mapSeries hf e.toSeries = (LinEntry.mk e.weight (e.var.map f)).toSeries := by
  classical
  ext τ
  cases hv : e.var with
  | none =>
    simp only [Option.map_none, LinEntry.coeff_toSeries]
    by_cases h0 : τ = 0
    · subst h0
      have := coeff_mapSeries_mapDomain hf e.toSeries 0
      simpa [LinEntry.coeff_toSeries, hv] using this
    · by_cases h : ∃ σ, Finsupp.mapDomain f σ = τ
      · rcases h with ⟨σ, rfl⟩
        have hσ : σ ≠ 0 := fun h1 => h0 (by simp [h1])
        simp [coeff_mapSeries_mapDomain, LinEntry.coeff_toSeries, hv, hσ, h0]
      · push Not at h
        simp [coeff_mapSeries_of_not_mem hf _ h, h0]
  | some X =>
    simp only [Option.map_some, LinEntry.coeff_toSeries]
    by_cases h1 : τ = Finsupp.single (f X) 1
    · subst h1
      have := coeff_mapSeries_mapDomain hf e.toSeries (Finsupp.single X 1)
      simpa [Finsupp.mapDomain_single, LinEntry.coeff_toSeries, hv] using this
    · by_cases h : ∃ σ, Finsupp.mapDomain f σ = τ
      · rcases h with ⟨σ, rfl⟩
        have hσ : σ ≠ Finsupp.single X 1 := fun heq => h1 (by rw [heq, Finsupp.mapDomain_single])
        simp [coeff_mapSeries_mapDomain, LinEntry.coeff_toSeries, hv, hσ, h1]
      · push Not at h
        simp [coeff_mapSeries_of_not_mem hf _ h, h1]

theorem mapSeries_natInfSum {W : Type} {f : V → W} (hf : Function.Injective f)
    (F : ℕ → MvPowerSeries V ℝ≥0∞) :
    mapSeries hf (OmegaContinuousSemiring.natInfSum F) =
      OmegaContinuousSemiring.natInfSum (fun n => mapSeries hf (F n)) := by
  classical
  ext τ
  by_cases h : ∃ σ, Finsupp.mapDomain f σ = τ
  · rcases h with ⟨σ, rfl⟩; simp [coeff_mapSeries_mapDomain]
  · push Not at h; simp [coeff_mapSeries_of_not_mem hf _ h]

theorem mapVars_behavior_eq_mapSeries {W : Type} {f : V → W} (hf : Function.Injective f)
    (A : FinLinAut V) :
    (A.mapVars f).behavior = mapSeries hf A.behavior := by
  classical
  have hsum : ∀ {α : Type} (s : Finset α) (F : α → MvPowerSeries V ℝ≥0∞),
      mapSeries hf (∑ a ∈ s, F a) = ∑ a ∈ s, mapSeries hf (F a) := by
    intro α s F
    induction s using Finset.induction_on with
    | empty => simp [mapSeries_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapSeries_add, ih]
  have hpow : ∀ (M : Matrix (Fin A.numStates) (Fin A.numStates) (MvPowerSeries V ℝ≥0∞))
      (n : ℕ) (q r : Fin A.numStates),
      ((M.map (mapSeries hf)) ^ n) q r = mapSeries hf ((M ^ n) q r) := by
    intro M n
    induction n with
    | zero =>
      intro q r
      by_cases h : q = r
      · subst h; simp [mapSeries_one]
      · simp [h, mapSeries_zero]
    | succ n ih =>
      intro q r
      simp only [pow_succ, Matrix.mul_apply, Matrix.map_apply]
      rw [hsum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mapSeries_mul, ih]
  let W₁ : WeightedAutomaton (MvPowerSeries W ℝ≥0∞) (LinSubset W) (Fin A.numStates) :=
    { nonempty := ⟨⟨0, A.numStates_pos⟩⟩
      trans := A.toWeightedAutomaton.trans.map (mapSeries hf)
      init := fun q => mapSeries hf (A.toWeightedAutomaton.init q)
      final := fun q => mapSeries hf (A.toWeightedAutomaton.final q)
      trans_mem := fun q r => by
        rw [Matrix.map_apply, toWeightedAutomaton_trans, mapSeries_toSeries hf]
        exact (⟨(A.trans q r).weight, (A.trans q r).var.map f⟩ : LinEntry W).toSeries_mem_linSubset
      init_mem := fun q => by
        rw [toWeightedAutomaton_init, mapSeries_toSeries hf]
        exact (⟨(A.init q).weight, (A.init q).var.map f⟩ : LinEntry W).toSeries_mem_linSubset
      final_mem := fun q => by
        rw [toWeightedAutomaton_final, mapSeries_toSeries hf]
        exact (⟨(A.final q).weight, (A.final q).var.map f⟩ : LinEntry W).toSeries_mem_linSubset }
  have hA : (A.mapVars f).toWeightedAutomaton = W₁ :=
    WeightedAutomaton.ext
      (Matrix.ext fun q r => (mapSeries_toSeries hf (A.trans q r)).symm)
      (funext fun q => (mapSeries_toSeries hf (A.init q)).symm)
      (funext fun q => (mapSeries_toSeries hf (A.final q)).symm)
  have hbeh : (A.mapVars f).behavior = W₁.behavior := by
    unfold behavior
    exact congrArg
      (fun X : WeightedAutomaton (MvPowerSeries W ℝ≥0∞) (LinSubset W) (Fin A.numStates) =>
        X.behavior) hA
  rw [hbeh, WeightedAutomaton.behavior_eq_sum]
  unfold behavior
  rw [WeightedAutomaton.behavior_eq_sum, hsum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mapSeries_mul, mapSeries_mul]
  dsimp only [W₁]
  congr 1
  congr 1
  rw [matStar_apply, matStar_apply, mapSeries_natInfSum]
  congr 1; funext n
  exact hpow A.toWeightedAutomaton.trans n q r

/-- Behavior of `mapVars f A` on valuations in the image of an injective `f : V → W`. -/
theorem coeff_mapVars_behavior_of_injective {W : Type} {f : V → W} (hf : Function.Injective f)
    (A : FinLinAut V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain f σ) (A.mapVars f).behavior =
      MvPowerSeries.coeff σ A.behavior := by
  rw [mapVars_behavior_eq_mapSeries hf A, coeff_mapSeries_mapDomain]

/-- Behavior of `mapVars f A` vanishes off the image of an injective `f : V → W`. -/
theorem coeff_mapVars_behavior_of_not_mem {W : Type} {f : V → W} (hf : Function.Injective f)
    (A : FinLinAut V) {τ : W →₀ ℕ} (hτ : ∀ σ : V →₀ ℕ, Finsupp.mapDomain f σ ≠ τ) :
    MvPowerSeries.coeff τ (A.mapVars f).behavior = 0 := by
  rw [mapVars_behavior_eq_mapSeries hf A, coeff_mapSeries_of_not_mem hf A.behavior hτ]

end FinLinAut

/-! ### Normalized 1-Variable Distribution PGAs and Basic Distributions (`fig:basicDistrAutomata`)
-/

/-- A PGA-definable probability distribution on `ℕ` (normalized 1-variable PGA of total mass `1`,
matching `main.tex:711, 884`). -/
structure DistPGA where
  /-- Underlying normalized 1-variable `ℝ₊{•}`-automaton. -/
  aut : FinLinAut Unit
  /-- Normalization witness (`main.tex:884`). -/
  normalized : aut.IsNormalized
  /-- Proper probability distribution: total mass equals `1` (`main.tex:884`). -/
  mass_eq_one : aut.mass = 1

namespace DistPGA

/-- Embedding of a 1-variable distribution PGA onto variable `X ∈ V` (`𝒜_{D_X}`). -/
@[expose] def onVar {V : Type} (D : DistPGA) (X : V) : FinLinAut V :=
  D.aut.mapVars (fun _ => X)

theorem onVar_isNormalized {V : Type} (D : DistPGA) (X : V) :
    (D.onVar X).IsNormalized :=
  FinLinAut.isNormalized_mapVars _ D.normalized

theorem onVar_mass {V : Type} (D : DistPGA) (X : V) :
    (D.onVar X).mass = 1 := by
  rw [FinLinAut.mass_behavior_eq_stripVars]
  have hbeh : (D.onVar X).stripVars.behavior = D.aut.stripVars.behavior := by
    rw [WeightedAutomaton.behavior_eq_sum, WeightedAutomaton.behavior_eq_sum]
    rfl
  rw [hbeh, ← FinLinAut.mass_behavior_eq_stripVars]
  exact D.mass_eq_one

@[simp] theorem onVar_size {V : Type} (D : DistPGA) (X : V) :
    (D.onVar X).size = D.aut.size := rfl

/-- Probability weight `D(n) = ‖𝒜_D‖(X^n) ∈ ℝ≥0∞` assigned to `n ∈ ℕ`. -/
@[expose] noncomputable def prob (D : DistPGA) (n : ℕ) : ℝ≥0∞ :=
  MvPowerSeries.coeff (Finsupp.single () n) D.aut.behavior

theorem prob_eq_coeff (D : DistPGA) (n : ℕ) :
    D.prob n = MvPowerSeries.coeff (Finsupp.single () n) D.aut.behavior := rfl

theorem tsum_prob (D : DistPGA) : ∑' n : ℕ, D.prob n = 1 := by
  let e : ℕ ≃ (Unit →₀ ℕ) :=
    { toFun := fun n => Finsupp.single () n
      invFun := fun σ => σ ()
      left_inv := fun n => by simp
      right_inv := fun σ => by ext; simp }
  change (∑' n : ℕ, MvPowerSeries.coeff (e n) D.aut.behavior) = 1
  rw [Equiv.tsum_eq e (fun σ => MvPowerSeries.coeff σ D.aut.behavior)]
  exact D.mass_eq_one

/-- Canonical `PMF ℕ` induced by a `DistPGA`. -/
noncomputable def pmf (D : DistPGA) : PMF ℕ :=
  ⟨D.prob, D.tsum_prob ▸ CompleteLattice.summable.hasSum⟩

@[simp] theorem pmf_apply (D : DistPGA) (n : ℕ) : D.pmf n = D.prob n := by rfl

end DistPGA

/-! ### Basic distribution PGAs (`fig:basicDistrAutomata`, `main.tex:636-638, 661-701`) -/

/-- Geometric distribution PGA `𝒜_{Geom_X(p)}` (`fig:basicDistrAutomata`): 1 state, initial weight
`1`, final weight `p`, self-loop `(1 - p) X`. -/
@[expose] def geomPGA {V : Type} (p : ℝ≥0) (X : V) : FinLinAut V where
  numStates := 1
  numStates_pos := Nat.one_pos
  trans _ _ := LinEntry.ofVar (1 - p) X
  init _ := LinEntry.eps 1
  final _ := LinEntry.eps p

/-- Dirac distribution PGA `𝒜_{Dirac_X(n)}` (`fig:basicDistrAutomata`): `n + 1` states `0, …, n`,
initial `0`, final `n`, transitions `i --X--> i + 1`. -/
@[expose] def diracPGA {V : Type} (n : ℕ) (X : V) : FinLinAut V where
  numStates := n + 1
  numStates_pos := Nat.succ_pos n
  trans q r := if q.1 + 1 = r.1 then LinEntry.ofVar 1 X else LinEntry.zero
  init q := if q.1 = 0 then LinEntry.eps 1 else LinEntry.zero
  final q := if q.1 = n then LinEntry.eps 1 else LinEntry.zero

/-- Discrete uniform distribution PGA `𝒜_{Unif_X(m)}` (`fig:basicDistrAutomata`, `m > 0`):
`m` states `0, …, m - 1`, initial `0`, final weight `1 / m` on all states, edges `i --X--> i+1`. -/
noncomputable def unifPGA {V : Type} (m : ℕ) (hm : 0 < m) (X : V) : FinLinAut V where
  numStates := m
  numStates_pos := hm
  trans q r := if q.1 + 1 = r.1 then LinEntry.ofVar 1 X else LinEntry.zero
  init q := if q.1 = 0 then LinEntry.eps 1 else LinEntry.zero
  final _ := LinEntry.eps ((m : ℝ≥0)⁻¹)

theorem geomPGA_isNormalized {V : Type} (p : ℝ≥0) (X : V) : (geomPGA p X).IsNormalized :=
  ⟨fun _ => Or.inr rfl, fun _ => Or.inr rfl⟩

theorem diracPGA_isNormalized {V : Type} (n : ℕ) (X : V) : (diracPGA n X).IsNormalized := by
  constructor
  · intro q; by_cases h : q.1 = 0 <;> simp [diracPGA, h, LinEntry.IsNormalized, LinEntry.eps,
      LinEntry.zero]
  · intro q; by_cases h : q.1 = n <;> simp [diracPGA, h, LinEntry.IsNormalized, LinEntry.eps,
      LinEntry.zero]

theorem unifPGA_isNormalized {V : Type} (m : ℕ) (hm : 0 < m) (X : V) :
    (unifPGA m hm X).IsNormalized := by
  constructor
  · intro q; by_cases h : q.1 = 0 <;> simp [unifPGA, h, LinEntry.IsNormalized, LinEntry.eps,
      LinEntry.zero]
  · intro _; exact Or.inr rfl

/-- Exact behavior of `geomPGA p X`: `‖𝒜_{Geom_X(p)}‖ = ∑_{i ≥ 0} (1 - p)^i · p · X^i`
(`main.tex:637`). -/
theorem geomPGA_coeff_behavior {V : Type} (p : ℝ≥0) (X : V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (geomPGA p X).behavior = by
      classical
      exact if σ = Finsupp.single X (σ X) then
        (((1 - p : ℝ≥0) : ℝ≥0∞) ^ (σ X)) * (p : ℝ≥0∞)
      else 0 := by
  classical
  let M : Matrix (Fin 1) (Fin 1) (MvPowerSeries V ℝ≥0∞) := (geomPGA p X).toWeightedAutomaton.trans
  have hpow : ∀ n : ℕ, (M ^ n) 0 0 =
      (MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.X X) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
      simp [M, geomPGA]
  have hbeh : (geomPGA p X).behavior =
      (OmegaContinuousSemiring.natInfSum fun n => (M ^ n) 0 0) * MvPowerSeries.C (p : ℝ≥0∞) := by
    unfold FinLinAut.behavior
    rw [WeightedAutomaton.behavior_eq_sum]
    change (∑ q : Fin 1, ∑ r : Fin 1,
        (geomPGA p X).toWeightedAutomaton.init q * matStar M q r *
        (geomPGA p X).toWeightedAutomaton.final r) = _
    simp only [Fin.sum_univ_one, FinLinAut.toWeightedAutomaton_init,
      FinLinAut.toWeightedAutomaton_final, geomPGA, LinEntry.toSeries_eps, ENNReal.coe_one,
      map_one, one_mul]
    rw [matStar_apply]
  rw [hbeh, MvPowerSeries.coeff_mul_C, coeff_natInfSum_mvPowerSeries]
  simp_rw [hpow]
  have hterm : ∀ n : ℕ,
      MvPowerSeries.coeff σ ((MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.X X) ^ n) =
      if σ = Finsupp.single X n then ((1 - p : ℝ≥0) : ℝ≥0∞) ^ n else 0 := by
    intro n
    rw [mul_pow, ← map_pow, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
    split_ifs <;> simp only [mul_one, mul_zero]
  simp_rw [hterm]
  have htsum : (∑' n : ℕ, if σ = Finsupp.single X n then ((1 - p : ℝ≥0) : ℝ≥0∞) ^ n else 0) =
      if σ = Finsupp.single X (σ X) then ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (σ X) else 0 := by
    split_ifs with hσ
    · have hite : ∀ n : ℕ,
          (if σ = Finsupp.single X n then ((1 - p : ℝ≥0) : ℝ≥0∞) ^ n else 0) =
          if n = σ X then ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (σ X) else 0 := by
        intro n
        by_cases hn : n = σ X
        · subst hn
          have htrue : (σ = Finsupp.single X (σ X)) ↔ True := iff_true_intro hσ
          simp only [htrue, ite_true]
        · have hne : σ ≠ Finsupp.single X n := by
            intro h
            have := DFunLike.congr_fun h X
            simp at this
            exact hn this.symm
          simp only [hne, hn, ite_false]
      simp_rw [hite, tsum_ite_eq]
    · refine tsum_eq_zero_iff.mpr fun n => ?_
      have hne : σ ≠ Finsupp.single X n := by
        intro h
        have hval : σ X = n := by simpa using DFunLike.congr_fun h X
        exact hσ (hval ▸ h)
      simp only [hne, ite_false]
  rw [htsum]
  split_ifs <;> simp only [zero_mul]

/-- Mass of `geomPGA p X` is `1` whenever `0 < p ≤ 1`. -/
theorem geomPGA_mass {V : Type} {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p ≤ 1) (X : V) :
    (geomPGA p X).mass = 1 := by
  rw [FinLinAut.mass_behavior_eq_stripVars]
  let M : Matrix (Fin 1) (Fin 1) ℝ≥0∞ := (geomPGA p X).stripVars.trans
  have hpow : ∀ n : ℕ, (M ^ n) 0 0 = ((1 - p : ℝ≥0) : ℝ≥0∞) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
      rfl
  have hbeh : (geomPGA p X).stripVars.behavior = (∑' n : ℕ, (M ^ n) 0 0) * (p : ℝ≥0∞) := by
    rw [WeightedAutomaton.behavior_eq_sum]
    change (∑ q : Fin 1, ∑ r : Fin 1,
        (geomPGA p X).stripVars.init q * matStar M q r * (geomPGA p X).stripVars.final r) = _
    simp only [Fin.sum_univ_one, FinLinAut.stripVars_init, FinLinAut.stripVars_final, geomPGA,
      LinEntry.eps, ENNReal.coe_one, one_mul]
    rw [matStar_apply, natInfSum_ennreal]
  rw [hbeh]
  simp_rw [hpow, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - ((1 - p : ℝ≥0) : ℝ≥0∞) = (p : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
    congr 1
    exact tsub_tsub_cancel_of_le hp1
  rw [hsub, ENNReal.inv_mul_cancel (by exact_mod_cast hp0.ne') ENNReal.coe_ne_top]

/-- Powers of the strictly upper-bidiagonal shift matrix `i --a--> i + 1` on `Fin m`. -/
theorem shiftMatrix_pow {S : Type*} [Semiring S] {m : ℕ} (a : S) (k : ℕ) (q r : Fin m) :
    ((Matrix.of fun (i j : Fin m) => if i.1 + 1 = j.1 then a else 0) ^ k) q r =
      if q.1 + k = r.1 then a ^ k else 0 := by
  induction k generalizing q r with
  | zero =>
    by_cases h : q = r
    · subst h; simp
    · have hne : q.1 ≠ r.1 := fun heq => h (Fin.ext heq)
      simp [h, hne]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    by_cases hqr : q.1 + (k + 1) = r.1
    · simp only [hqr, ite_true]
      have hlt : q.1 + k < m := by omega
      let u₀ : Fin m := ⟨q.1 + k, hlt⟩
      rw [Finset.sum_eq_single u₀]
      · have h1 : q.1 + k = u₀.1 := rfl
        have h2 : u₀.1 + 1 = r.1 := by dsimp [u₀]; omega
        simp [h1, h2, pow_succ]
      · intro u _ hu
        have hne : q.1 + k ≠ u.1 := fun h => hu (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ u₀) h
    · simp only [hqr, ite_false]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases h1 : q.1 + k = u.1
      · have h2 : u.1 + 1 ≠ r.1 := by omega
        simp [h1, h2]
      · simp [h1]

/-- Exact behavior of `diracPGA n X`: `‖𝒜_{Dirac_X(n)}‖ = X^n` (`main.tex:637`). -/
theorem diracPGA_behavior {V : Type} (n : ℕ) (X : V) :
    (diracPGA n X).behavior = MvPowerSeries.X X ^ n := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPowerSeries V ℝ≥0∞) :=
    (diracPGA n X).toWeightedAutomaton.trans
  have hmat : M = Matrix.of fun (i j : Fin (n + 1)) =>
      if i.1 + 1 = j.1 then (MvPowerSeries.X X : MvPowerSeries V ℝ≥0∞) else 0 := by
    ext i j
    by_cases h : i.1 + 1 = j.1 <;> simp [M, FinLinAut.toWeightedAutomaton, diracPGA, h]
  have hterm : ∀ k : ℕ,
      (∑ q : Fin (n + 1), ∑ r : Fin (n + 1),
        (diracPGA n X).toWeightedAutomaton.init q * (M ^ k) q r *
        (diracPGA n X).toWeightedAutomaton.final r) =
      if k = n then MvPowerSeries.X X ^ n else 0 := by
    intro k
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [Finset.sum_eq_single (Fin.last n)]
      · rw [hmat, shiftMatrix_pow]
        simp only [FinLinAut.toWeightedAutomaton, diracPGA, Fin.val_zero, Fin.val_last,
          zero_add, ite_true, LinEntry.toSeries_eps, ENNReal.coe_one, map_one, one_mul, mul_one]
        by_cases hk : k = n
        · subst hk; simp
        · simp [hk]
      · intro r _ hr
        have hne : r.1 ≠ n := fun h => hr (Fin.ext h)
        simp [FinLinAut.toWeightedAutomaton, diracPGA, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q _ hq
      simp [FinLinAut.toWeightedAutomaton, diracPGA, hq]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold FinLinAut.behavior
  rw [WeightedAutomaton.behavior_eq_natInfSum]
  ext σ
  rw [coeff_natInfSum_mvPowerSeries]
  let term : ℕ → ℝ≥0∞ := fun k => MvPowerSeries.coeff σ
    (∑ q : Fin (n + 1), ∑ r : Fin (n + 1),
      (diracPGA n X).toWeightedAutomaton.init q * (M ^ k) q r *
      (diracPGA n X).toWeightedAutomaton.final r)
  change (∑' k : ℕ, term k) = _
  have hite : ∀ k : ℕ, term k =
      if k = n then MvPowerSeries.coeff σ (MvPowerSeries.X X ^ n) else 0 := by
    intro k
    simp only [term, hterm k]
    split_ifs <;> simp
  simp_rw [hite, tsum_ite_eq]

theorem diracPGA_mass {V : Type} (n : ℕ) (X : V) :
    (diracPGA n X).mass = 1 := by
  classical
  unfold FinLinAut.mass FinLinAut.seriesMass
  rw [diracPGA_behavior]
  simp_rw [MvPowerSeries.coeff_X_pow]
  exact tsum_ite_eq (Finsupp.single X n) 1

/-- Exact behavior of `unifPGA m hm X`: `‖𝒜_{Unif_X(m)}‖ = ∑_{i=0}^{m-1} (1/m) · X^i`
(`main.tex:637`). -/
theorem unifPGA_behavior {V : Type} (m : ℕ) (hm : 0 < m) (X : V) :
    (unifPGA m hm X).behavior =
      ∑ i : Fin m, MvPowerSeries.C (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.X X ^ i.1 := by
  let M : Matrix (Fin m) (Fin m) (MvPowerSeries V ℝ≥0∞) :=
    (unifPGA m hm X).toWeightedAutomaton.trans
  have hmat : M = Matrix.of fun (i j : Fin m) =>
      if i.1 + 1 = j.1 then (MvPowerSeries.X X : MvPowerSeries V ℝ≥0∞) else 0 := by
    ext i j
    by_cases h : i.1 + 1 = j.1 <;> simp [M, FinLinAut.toWeightedAutomaton, unifPGA, h]
  have hterm : ∀ k : ℕ,
      (∑ q : Fin m, ∑ r : Fin m,
        (unifPGA m hm X).toWeightedAutomaton.init q * (M ^ k) q r *
        (unifPGA m hm X).toWeightedAutomaton.final r) =
      if h : k < m then
        MvPowerSeries.C (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.X X ^ k
      else 0 := by
    intro k
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · by_cases hk : k < m
      · simp only [hk, dite_true]
        rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
        · rw [hmat, shiftMatrix_pow]
          simp [FinLinAut.toWeightedAutomaton, unifPGA, mul_comm]
        · intro r _ hr
          rw [hmat, shiftMatrix_pow]
          have hne : k ≠ r.1 := fun h => hr (Fin.ext h.symm)
          simp [FinLinAut.toWeightedAutomaton, unifPGA, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hk, dite_false]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hmat, shiftMatrix_pow]
        have hne : k ≠ r.1 := by omega
        simp [FinLinAut.toWeightedAutomaton, unifPGA, hne]
    · intro q _ hq
      have hne : q.1 ≠ 0 := fun h => hq (Fin.ext h)
      simp [FinLinAut.toWeightedAutomaton, unifPGA, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold FinLinAut.behavior
  rw [WeightedAutomaton.behavior_eq_natInfSum]
  ext σ
  rw [coeff_natInfSum_mvPowerSeries]
  let term : ℕ → ℝ≥0∞ := fun k => MvPowerSeries.coeff σ
    (∑ q : Fin m, ∑ r : Fin m,
      (unifPGA m hm X).toWeightedAutomaton.init q * (M ^ k) q r *
      (unifPGA m hm X).toWeightedAutomaton.final r)
  change (∑' k : ℕ, term k) = _
  have hzero : ∀ k : ℕ, k ∉ Finset.range m → term k = 0 := by
    intro k hk
    have hnot : ¬ k < m := by simpa using hk
    dsimp only [term]
    rw [hterm k]
    simp [hnot]
  rw [tsum_eq_sum (s := Finset.range m) hzero, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [term]
  rw [hterm i.1]
  simp [i.2]

theorem unifPGA_mass {V : Type} (m : ℕ) (hm : 0 < m) (X : V) :
    (unifPGA m hm X).mass = 1 := by
  classical
  unfold FinLinAut.mass
  rw [unifPGA_behavior, FinLinAut.seriesMass_finsetSum]
  have hterm : ∀ i : Fin m,
      FinLinAut.seriesMass
        (MvPowerSeries.C (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.X X ^ i.1) =
      (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro i
    rw [FinLinAut.seriesMass_C_mul]
    have hX : FinLinAut.seriesMass (MvPowerSeries.X X ^ i.1 : MvPowerSeries V ℝ≥0∞) = 1 := by
      unfold FinLinAut.seriesMass
      simp_rw [MvPowerSeries.coeff_X_pow]
      exact tsum_ite_eq (Finsupp.single X i.1) 1
    rw [hX, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
    ENNReal.coe_one]

/-- Geometric distribution `DistPGA` for `0 < p ≤ 1`. -/
def DistPGA.geom (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p ≤ 1) : DistPGA where
  aut := geomPGA p ()
  normalized := geomPGA_isNormalized p ()
  mass_eq_one := geomPGA_mass hp0 hp1 ()

/-- Dirac distribution `DistPGA` at `n : ℕ`. -/
def DistPGA.dirac (n : ℕ) : DistPGA where
  aut := diracPGA n ()
  normalized := diracPGA_isNormalized n ()
  mass_eq_one := diracPGA_mass n ()

/-- Discrete uniform distribution `DistPGA` on `{0, …, m - 1}` for `m > 0`. -/
noncomputable def DistPGA.unif (m : ℕ) (hm : 0 < m) : DistPGA where
  aut := unifPGA m hm ()
  normalized := unifPGA_isNormalized m hm ()
  mass_eq_one := unifPGA_mass m hm ()

theorem geomPGA_trans {V : Type} (p : ℝ≥0) (X : V) (q r : Fin 1) :
    (geomPGA p X).trans q r = LinEntry.ofVar (1 - p) X := rfl

theorem diracPGA_trans {V : Type} (n : ℕ) (X : V) (q r : Fin (n + 1)) :
    (diracPGA n X).trans q r = if q.1 + 1 = r.1 then LinEntry.ofVar 1 X else LinEntry.zero := rfl

theorem diracPGA_init {V : Type} (n : ℕ) (X : V) (q : Fin (n + 1)) :
    (diracPGA n X).init q = if q.1 = 0 then LinEntry.eps 1 else LinEntry.zero := rfl

theorem diracPGA_final {V : Type} (n : ℕ) (X : V) (q : Fin (n + 1)) :
    (diracPGA n X).final q = if q.1 = n then LinEntry.eps 1 else LinEntry.zero := rfl

end Papers.arxiv_2509_15074

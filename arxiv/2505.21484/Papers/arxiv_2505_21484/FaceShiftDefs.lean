module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TOM HUTCHCROFT, NICOLAS MONOD, OMER TAMUZ,
   "A fixed-point theorem for face maps, or deletion-tolerant random finite sets",
   arXiv:2505.21484v2 (arXiv:2505.21484), https://arxiv.org/abs/2505.21484, DOI:
   https://doi.org/10.1017/s0305004126101868. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Coordinate Deletion Maps, Face Relations, and Joint Ergodicity

Foundational definitions, iteration identities, and joint ergodicity reductions for Section 6
(`\label{sec:Finetti}`, lines 592--678) of Tom Hutchcroft, Nicolas Monod, and Omer Tamuz,
*A fixed-point theorem for face maps, or deletion-tolerant random finite sets*, `arXiv:2505.21484v2`
(`arXiv:2505.21484`; compiled source `sums.tex`).

On the sequence space `ℕ+ → X` over an arbitrary measurable space `(X, Σ)`, the coordinate deletion
maps `faceShift i` delete the `i`-th coordinate and shift higher coordinates down by one. These maps
satisfy the simplicial face relations `s j ∘ s i = s i ∘ s (j + 1)` for `i ≤ j`. We formalize
face-invariant, i.i.d., and jointly ergodic probability measures on `ℕ+ → X`, establish preimage
and iteration identities for arbitrary representations of the face relations, and prove Claim 6.2
showing that joint ergodicity under all generators reduces to ergodicity of the first generator.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_21484.faceShift`,
  `Papers.arxiv_2505_21484.faceShift_comp_faceShift`,
  `Papers.arxiv_2505_21484.SatisfiesFaceRelations`,
  `Papers.arxiv_2505_21484.satisfiesFaceRelations_faceShift` — coordinate deletion maps on
  `ℕ+ → X` and the simplicial face relations.
- `Papers.arxiv_2505_21484.preimage_eq_of_preimage_one_eq`,
  `Papers.arxiv_2505_21484.preimage_eq_of_preimage_two_eq`,
  `Papers.arxiv_2505_21484.iterate_one_comp_of_lt`,
  `Papers.arxiv_2505_21484.iterate_one_comp_of_ge` — preimage invariance propagation and iterate
  commutation identities for representations of the face relations.
- `Papers.arxiv_2505_21484.IsFaceInvariant`, `Papers.arxiv_2505_21484.IsIIDMeasure`,
  `Papers.arxiv_2505_21484.IsIIDMeasure.isFaceInvariant`,
  `Papers.arxiv_2505_21484.IsJointlyErgodic`, `Papers.arxiv_2505_21484.IsFaceErgodic` —
  face invariance, i.i.d. product laws, and joint ergodicity.
- `Papers.arxiv_2505_21484.ergodic_one_of_isJointlyErgodic`,
  `Papers.arxiv_2505_21484.isJointlyErgodic_iff_ergodic_one`,
  `Papers.arxiv_2505_21484.ergodic_faceShift_one_of_isFaceInvariant_of_isFaceErgodic` —
  equivalence of joint ergodicity under all face maps with ergodicity of the first generator.

## Source correspondence

- Equation `eq:deletion` (`sums.tex`, lines 597--606): `Papers.arxiv_2505_21484.faceShift`,
  `Papers.arxiv_2505_21484.faceShift_comp_faceShift`,
  `Papers.arxiv_2505_21484.SatisfiesFaceRelations`,
  `Papers.arxiv_2505_21484.satisfiesFaceRelations_faceShift`.
- Invariant, IID, and ergodic measure definitions (`sums.tex`, line 608):
  `Papers.arxiv_2505_21484.IsFaceInvariant`, `Papers.arxiv_2505_21484.IsIIDMeasure`,
  `Papers.arxiv_2505_21484.IsIIDMeasure.isFaceInvariant`,
  `Papers.arxiv_2505_21484.IsJointlyErgodic`, `Papers.arxiv_2505_21484.IsFaceErgodic`.
- Claim 6.2 (`sums.tex`, lines 674--678):
  `Papers.arxiv_2505_21484.preimage_eq_of_preimage_one_eq`,
  `Papers.arxiv_2505_21484.ergodic_one_of_isJointlyErgodic`,
  `Papers.arxiv_2505_21484.isJointlyErgodic_iff_ergodic_one`,
  `Papers.arxiv_2505_21484.ergodic_faceShift_one_of_isFaceInvariant_of_isFaceErgodic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21484

open Filter Function MeasureTheory ProbabilityTheory

/-! ## Coordinate Deletion Maps and Simplicial Face Relations -/

section FaceShift

variable {X : Type*}

/-- The `i`-th coordinate deletion map on `ℕ+ → X`, keeping coordinates `n < i` unchanged and
shifting coordinates `n ≥ i` down by one. -/
def faceShift (i : ℕ+) (ω : ℕ+ → X) (n : ℕ+) : X :=
  if n < i then ω n else ω (n + 1)

/-- Unapplied definitional equation for `faceShift`. -/
theorem faceShift_def (i : ℕ+) :
    faceShift (X := X) i = fun ω n ↦ if n < i then ω n else ω (n + 1) := by
  rfl

/-- Pointwise evaluation formula for `faceShift`. -/
theorem faceShift_apply (i : ℕ+) (ω : ℕ+ → X) (n : ℕ+) :
    faceShift i ω n = if n < i then ω n else ω (n + 1) := by
  rfl

/-- Coordinates strictly before `i` are unchanged by `faceShift i`. -/
@[simp, grind =]
theorem faceShift_apply_lt {i n : ℕ+} (h : n < i) (ω : ℕ+ → X) :
    faceShift i ω n = ω n := by
  rw [faceShift_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- Coordinates at or beyond `i` are shifted forward by one under `faceShift i`. -/
@[simp, grind =]
theorem faceShift_apply_ge {i n : ℕ+} (h : i ≤ n) (ω : ℕ+ → X) :
    faceShift i ω n = ω (n + 1) := by
  rw [faceShift_apply, ite_eq_right_iff.mpr (fun hn ↦ absurd hn (not_lt.mpr h))]

/-- The first deletion map `faceShift 1` shifts every coordinate forward by one. -/
theorem faceShift_one_apply (ω : ℕ+ → X) (n : ℕ+) :
    faceShift 1 ω n = ω (n + 1) :=
  faceShift_apply_ge one_le ω

/-- Deleting the `(m + 1)`-st coordinate leaves any cylinder event depending only on the first `m`
coordinates strictly invariant under preimage. -/
theorem faceShift_preimage_prefix_eq {M : ℕ+} {m : ℕ}
    (hm : (M : ℕ) = m + 1) (Y : ℕ+ → Set X) :
    faceShift (X := X) M ⁻¹'
        (⋂ k ∈ Finset.range m, (fun ω ↦ ω (Nat.succPNat k)) ⁻¹' Y (Nat.succPNat k)) =
      ⋂ k ∈ Finset.range m, (fun ω ↦ ω (Nat.succPNat k)) ⁻¹' Y (Nat.succPNat k) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_iInter]
  refine forall₂_congr fun k hk ↦ ?_
  have hk_lt : Nat.succPNat k < M := by
    change k + 1 < (M : ℕ)
    rw [hm]
    exact Nat.add_lt_add_right (Finset.mem_range.mp hk) 1
  rw [faceShift_apply_lt hk_lt]

/-- Each deletion map `faceShift i` is measurable with respect to the product σ-algebra on
`ℕ+ → X`. -/
@[fun_prop]
theorem measurable_faceShift [MeasurableSpace X] (i : ℕ+) :
    Measurable (faceShift (X := X) i) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  by_cases h : n < i
  · have h_eq : (fun ω : ℕ+ → X ↦ faceShift i ω n) = fun ω ↦ ω n := by
      funext ω; exact faceShift_apply_lt h ω
    rw [h_eq]; exact measurable_pi_apply n
  · have h_eq : (fun ω : ℕ+ → X ↦ faceShift i ω n) = fun ω ↦ ω (n + 1) := by
      funext ω; exact faceShift_apply_ge (not_lt.mp h) ω
    rw [h_eq]; exact measurable_pi_apply (n + 1)

/-- The deletion maps satisfy the simplicial face relations `s j ∘ s i = s i ∘ s (j + 1)`
whenever `i ≤ j`. -/
theorem faceShift_comp_faceShift {i j : ℕ+} (hij : i ≤ j) :
    faceShift (X := X) j ∘ faceShift i = faceShift i ∘ faceShift (j + 1) := by
  funext ω n
  dsimp only [Function.comp_apply]
  by_cases hni : n < i
  · have hnj : n < j := hni.trans_le hij
    have hnj1 : n < j + 1 := PNat.lt_add_one_iff.mpr hnj.le
    rw [faceShift_apply_lt hnj, faceShift_apply_lt hni, faceShift_apply_lt hni,
      faceShift_apply_lt hnj1]
  · have hin : i ≤ n := not_lt.mp hni
    have hin1 : i ≤ n + 1 := hin.trans (PNat.lt_add_one_iff.mpr le_rfl).le
    by_cases hnj : n < j
    · have hnj1 : n + 1 < j + 1 :=
        show (n : ℕ) + 1 < (j : ℕ) + 1 from Nat.add_lt_add_right hnj 1
      rw [faceShift_apply_lt hnj, faceShift_apply_ge hin, faceShift_apply_ge hin,
        faceShift_apply_lt hnj1]
    · have hjn : j ≤ n := not_lt.mp hnj
      have hj1n1 : j + 1 ≤ n + 1 :=
        show (j : ℕ) + 1 ≤ (n : ℕ) + 1 from Nat.add_le_add_right hjn 1
      rw [faceShift_apply_ge hjn, faceShift_apply_ge hin1, faceShift_apply_ge hin,
        faceShift_apply_ge hj1n1]

end FaceShift

/-- Predicate asserting that a sequence of self-maps `s : ℕ+ → Θ → Θ` satisfies the simplicial
face relations `s j ∘ s i = s i ∘ s (j + 1)` for all `i ≤ j`. -/
def SatisfiesFaceRelations {Θ : Type*} (s : ℕ+ → Θ → Θ) : Prop :=
  ∀ ⦃i j : ℕ+⦄, i ≤ j → s j ∘ s i = s i ∘ s (j + 1)

/-- Unapplied definitional equation for `SatisfiesFaceRelations`. -/
theorem satisfiesFaceRelations_def {Θ : Type*} :
    SatisfiesFaceRelations (Θ := Θ) =
      fun s ↦ ∀ ⦃i j : ℕ+⦄, i ≤ j → s j ∘ s i = s i ∘ s (j + 1) := by
  rfl

/-- Logical characterization of `SatisfiesFaceRelations`. -/
@[simp, grind =]
theorem satisfiesFaceRelations_iff {Θ : Type*} {s : ℕ+ → Θ → Θ} :
    SatisfiesFaceRelations s ↔ ∀ ⦃i j : ℕ+⦄, i ≤ j → s j ∘ s i = s i ∘ s (j + 1) := by
  rfl

/-- Pointwise evaluation of the simplicial face relations. -/
theorem SatisfiesFaceRelations.comp_eq {Θ : Type*} {s : ℕ+ → Θ → Θ}
    (hs : SatisfiesFaceRelations s) {i j : ℕ+} (hij : i ≤ j) (θ : Θ) :
    s j (s i θ) = s i (s (j + 1) θ) :=
  congrFun (satisfiesFaceRelations_iff.mp hs hij) θ

/-- The coordinate deletion maps `faceShift` on `ℕ+ → X` satisfy the simplicial face relations. -/
theorem satisfiesFaceRelations_faceShift (X : Type*) :
    SatisfiesFaceRelations (faceShift (X := X)) :=
  satisfiesFaceRelations_iff.mpr fun _ _ hij ↦ faceShift_comp_faceShift hij

/-! ## Iteration and Preimage Identities for Face Maps -/

section FaceIterations

/-- Under the face relations, any set strictly invariant under `s 1` is strictly invariant under
every `s i`. -/
theorem preimage_eq_of_preimage_one_eq {Θ : Type*} {s : ℕ+ → Θ → Θ}
    (hs : SatisfiesFaceRelations s) {E : Set Θ} (h1 : s 1 ⁻¹' E = E) (i : ℕ+) :
    s i ⁻¹' E = E := by
  induction i with
  | one => exact h1
  | succ j ih =>
      calc
        s (j + 1) ⁻¹' E = s (j + 1) ⁻¹' (s 1 ⁻¹' E) := by rw [h1]
        _ = (s 1 ∘ s (j + 1)) ⁻¹' E := by rw [Set.preimage_comp]
        _ = (s j ∘ s 1) ⁻¹' E := by rw [satisfiesFaceRelations_iff.mp hs (one_le (a := j))]
        _ = s 1 ⁻¹' (s j ⁻¹' E) := by rw [Set.preimage_comp]
        _ = s 1 ⁻¹' E := by rw [ih]
        _ = E := h1

/-- Under the face relations, any set strictly invariant under `s 2` is strictly invariant under
every `s i` with `2 ≤ i`. -/
theorem preimage_eq_of_preimage_two_eq {Θ : Type*} {s : ℕ+ → Θ → Θ}
    (hs : SatisfiesFaceRelations s) {E : Set Θ} (h2 : s 2 ⁻¹' E = E) {i : ℕ+}
    (hi : 2 ≤ i) : s i ⁻¹' E = E := by
  have hk : ∀ k : ℕ, s (Nat.succPNat (k + 1)) ⁻¹' E = E := by
    intro k
    induction k with
    | zero => exact h2
    | succ k ih =>
        let m : ℕ+ := Nat.succPNat (k + 1)
        have hm2 : (2 : ℕ+) ≤ m := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
        have hm1 : Nat.succPNat (k + 1 + 1) = m + 1 := PNat.coe_inj.mp (by
          change k + 1 + 1 + 1 = (m : ℕ) + 1
          simp [m])
        rw [hm1]
        calc
          s (m + 1) ⁻¹' E = s (m + 1) ⁻¹' (s 2 ⁻¹' E) := by rw [h2]
          _ = (s 2 ∘ s (m + 1)) ⁻¹' E := by rw [Set.preimage_comp]
          _ = (s m ∘ s 2) ⁻¹' E := by rw [satisfiesFaceRelations_iff.mp hs hm2]
          _ = s 2 ⁻¹' (s m ⁻¹' E) := by rw [Set.preimage_comp]
          _ = s 2 ⁻¹' E := by rw [ih]
          _ = E := h2
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, i = Nat.succPNat (k + 1) := by
    refine ⟨(i : ℕ) - 2, PNat.coe_inj.mp ?_⟩
    have hi2 : 2 ≤ (i : ℕ) := hi
    change (i : ℕ) = ((i : ℕ) - 2 + 1) + 1
    omega
  rw [hk_eq]
  exact hk k

/-- Under the face relations, applying `(s 1)^[k]` after `s i` for `k < i - 1` shifts the index of
`s i` down by `k`: `(s 1)^[k] (s i θ) = s (i - k) ((s 1)^[k] θ)`. -/
theorem iterate_one_comp_of_lt {Θ : Type*} {s : ℕ+ → Θ → Θ}
    (hs : SatisfiesFaceRelations s) {i : ℕ+} {k : ℕ} (hk : k < i.natPred) (θ : Θ) :
    (s 1)^[k] (s i θ) =
      s ⟨(i : ℕ) - k, Nat.sub_pos_of_lt (by
        have hpred : i.natPred + 1 = (i : ℕ) := PNat.natPred_add_one i
        omega)⟩ ((s 1)^[k] θ) := by
  induction k with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
      rfl
  | succ k ih =>
      have hk' : k < i.natPred := (Nat.lt_succ_self k).trans hk
      have ihk := ih hk'
      have hpred : i.natPred + 1 = (i : ℕ) := PNat.natPred_add_one i
      let m : ℕ+ := ⟨(i : ℕ) - (k + 1), by omega⟩
      have hm_succ : m + 1 = ⟨(i : ℕ) - k, Nat.sub_pos_of_lt (by omega)⟩ :=
        PNat.coe_inj.mp (by
          change (i : ℕ) - (k + 1) + 1 = (i : ℕ) - k
          omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk, ← hm_succ]
      exact (hs.comp_eq (one_le (a := m)) ((s 1)^[k] θ)).symm

/-- Under the face relations, applying `(s 1)^[n - 1]` after `s i` for `i ≤ n` absorbs `s i` into
an extra iterate of `s 1`: `(s 1)^[n - 1] (s i θ) = (s 1)^[n] θ`. -/
theorem iterate_one_comp_of_ge {Θ : Type*} {s : ℕ+ → Θ → Θ}
    (hs : SatisfiesFaceRelations s) {i n : ℕ+} (hin : i ≤ n) (θ : Θ) :
    (s 1)^[n.natPred] (s i θ) = (s 1)^[(n + 1).natPred] θ := by
  have hbase : (s 1)^[i.natPred] (s i θ) = (s 1)^[i.natPred + 1] θ := by
    by_cases hi1 : i = 1
    · subst hi1
      simp [PNat.natPred]
    · have hi_pred : i.natPred + 1 = (i : ℕ) := PNat.natPred_add_one i
      have hne : (i : ℕ) ≠ 1 := fun h ↦ hi1 (PNat.coe_inj.mp h)
      have hi1_lt : 1 < (i : ℕ) := lt_of_le_of_ne i.pos hne.symm
      have hk0 : i.natPred - 1 < i.natPred := by omega
      have hprev := iterate_one_comp_of_lt hs hk0 θ
      have hidx2 :
          (⟨(i : ℕ) - (i.natPred - 1), Nat.sub_pos_of_lt (by omega)⟩ : ℕ+) = (2 : ℕ+) :=
        PNat.coe_inj.mp (by
          simp only [PNat.mk_coe, PNat.val_ofNat]
          omega)
      rw [hidx2] at hprev
      have hsucc : i.natPred = (i.natPred - 1) + 1 := by omega
      rw [hsucc, Function.iterate_succ_apply', hprev, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact (hs.comp_eq (le_refl (1 : ℕ+)) ((s 1)^[i.natPred - 1] θ)).symm
  have hle : i.natPred ≤ n.natPred := PNat.natPred_le_natPred.mpr hin
  let r : ℕ := n.natPred - i.natPred
  have hn_eq : n.natPred = r + i.natPred := (Nat.sub_add_cancel hle).symm
  have hn1_eq : (n + 1).natPred = r + (i.natPred + 1) := by
    have hn_pred : n.natPred + 1 = (n : ℕ) := PNat.natPred_add_one n
    have hn1_pred : (n + 1).natPred + 1 = ((n + 1 : ℕ+) : ℕ) := PNat.natPred_add_one (n + 1)
    have hn_coe : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := rfl
    omega
  rw [hn_eq, Function.iterate_add_apply, hbase, ← Function.iterate_add_apply, ← hn1_eq]

end FaceIterations

/-! ## Face-Invariant, IID, and Jointly Ergodic Measures -/

section MeasureDefs

variable {X : Type*} [MeasurableSpace X]

/-- A measure `μ` on `ℕ+ → X` is face-invariant if every deletion map `faceShift i` is
measure-preserving with respect to `μ`. -/
def IsFaceInvariant (μ : Measure (ℕ+ → X)) : Prop :=
  ∀ i : ℕ+, MeasurePreserving (faceShift i) μ μ

/-- Unapplied definitional equation for `IsFaceInvariant`. -/
theorem isFaceInvariant_def :
    IsFaceInvariant (X := X) = fun μ ↦ ∀ i : ℕ+, MeasurePreserving (faceShift i) μ μ := by
  rfl

/-- Logical characterization of `IsFaceInvariant`. -/
@[simp, grind =]
theorem isFaceInvariant_iff {μ : Measure (ℕ+ → X)} :
    IsFaceInvariant μ ↔ ∀ i : ℕ+, MeasurePreserving (faceShift i) μ μ := by
  rfl

/-- Access the measure-preserving property of `faceShift i` from face-invariance. -/
theorem IsFaceInvariant.measurePreserving {μ : Measure (ℕ+ → X)} (hμ : IsFaceInvariant μ)
    (i : ℕ+) : MeasurePreserving (faceShift i) μ μ :=
  isFaceInvariant_iff.mp hμ i

/-- Face-invariance is equivalent to `μ (faceShift i ⁻¹' E) = μ E` for every measurable set `E`
and every `i : ℕ+`. -/
theorem isFaceInvariant_iff_preimage {μ : Measure (ℕ+ → X)} :
    IsFaceInvariant μ ↔
      ∀ i : ℕ+, ∀ ⦃E : Set (ℕ+ → X)⦄, MeasurableSet E → μ (faceShift i ⁻¹' E) = μ E := by
  refine ⟨fun h i E hE ↦ (h.measurePreserving i).measure_preimage hE.nullMeasurableSet,
    fun h ↦ isFaceInvariant_iff.mpr fun i ↦ ?_⟩
  refine ⟨measurable_faceShift i, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply (measurable_faceShift i) hE, h i hE]

/-- A measure `μ` on `ℕ+ → X` is i.i.d. if it is the infinite product measure `Measure.infinitePi`
of a constant family of copies of some probability measure `η` on `X`. -/
def IsIIDMeasure (μ : Measure (ℕ+ → X)) : Prop :=
  ∃ (η : Measure X) (_ : IsProbabilityMeasure η), μ = Measure.infinitePi (fun _ : ℕ+ ↦ η)

/-- Unapplied definitional equation for `IsIIDMeasure`. -/
theorem isIIDMeasure_def :
    IsIIDMeasure (X := X) =
      fun μ ↦ ∃ (η : Measure X) (_ : IsProbabilityMeasure η),
        μ = Measure.infinitePi (fun _ : ℕ+ ↦ η) := by
  rfl

/-- Logical characterization of `IsIIDMeasure`. -/
@[simp, grind =]
theorem isIIDMeasure_iff {μ : Measure (ℕ+ → X)} :
    IsIIDMeasure μ ↔
      ∃ (η : Measure X) (_ : IsProbabilityMeasure η), μ = Measure.infinitePi (fun _ : ℕ+ ↦ η) := by
  rfl

/-- Any constant infinite product of a probability measure is an i.i.d. measure. -/
theorem isIIDMeasure_infinitePi (η : Measure X) [IsProbabilityMeasure η] :
    IsIIDMeasure (Measure.infinitePi (fun _ : ℕ+ ↦ η)) :=
  isIIDMeasure_iff.mpr ⟨η, inferInstance, rfl⟩

/-- Every i.i.d. measure is a probability measure. -/
theorem IsIIDMeasure.isProbabilityMeasure {μ : Measure (ℕ+ → X)} (hμ : IsIIDMeasure μ) :
    IsProbabilityMeasure μ := by
  rcases isIIDMeasure_iff.mp hμ with ⟨η, _, rfl⟩
  infer_instance

/-- Every i.i.d. measure on `ℕ+ → X` is invariant under all deletion maps `faceShift i`. -/
theorem IsIIDMeasure.isFaceInvariant {μ : Measure (ℕ+ → X)} (hμ : IsIIDMeasure μ) :
    IsFaceInvariant μ := by
  rcases isIIDMeasure_iff.mp hμ with ⟨η, _, rfl⟩
  refine isFaceInvariant_iff.mpr fun i ↦ ⟨measurable_faceShift i, ?_⟩
  let idx : ℕ+ → ℕ+ := fun n ↦ if n < i then n else n + 1
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    dsimp only [idx] at hab
    split_ifs at hab with ha hb hb
    · exact hab
    · exfalso
      have h1 : (a : ℕ) < (b : ℕ) + 1 :=
        lt_of_lt_of_le (ha.trans_le (not_lt.mp hb)) (Nat.le_succ _)
      exact h1.ne (congrArg PNat.val hab)
    · exfalso
      have h1 : (b : ℕ) < (a : ℕ) + 1 :=
        lt_of_lt_of_le (hb.trans_le (not_lt.mp ha)) (Nat.le_succ _)
      exact h1.ne (congrArg PNat.val hab).symm
    · exact add_right_cancel hab
  have hface : (faceShift (X := X) i) = fun ω n ↦ ω (idx n) := by
    funext ω n
    dsimp only [idx]
    split_ifs with hni
    · exact faceShift_apply_lt hni ω
    · exact faceShift_apply_ge (not_lt.mp hni) ω
  rw [hface]
  exact Measure.map_infinitePi_infinitePi_of_inj hidx_inj

/-- A measure `μ` on `Θ` is jointly ergodic under a family of self-maps `s : ℕ+ → Θ → Θ` if
every measurable set strictly invariant under all `s i` has measure `0` or `1`. -/
def IsJointlyErgodic {Θ : Type*} [MeasurableSpace Θ] (s : ℕ+ → Θ → Θ) (μ : Measure Θ) : Prop :=
  ∀ ⦃E : Set Θ⦄, MeasurableSet E → (∀ i : ℕ+, s i ⁻¹' E = E) → μ E = 0 ∨ μ E = 1

/-- Unapplied definitional equation for `IsJointlyErgodic`. -/
theorem isJointlyErgodic_def {Θ : Type*} [MeasurableSpace Θ] :
    IsJointlyErgodic (Θ := Θ) =
      fun s μ ↦
        ∀ ⦃E : Set Θ⦄, MeasurableSet E → (∀ i : ℕ+, s i ⁻¹' E = E) → μ E = 0 ∨ μ E = 1 := by
  rfl

/-- Logical characterization of `IsJointlyErgodic`. -/
@[simp, grind =]
theorem isJointlyErgodic_iff {Θ : Type*} [MeasurableSpace Θ] {s : ℕ+ → Θ → Θ} {μ : Measure Θ} :
    IsJointlyErgodic s μ ↔
      ∀ ⦃E : Set Θ⦄, MeasurableSet E → (∀ i : ℕ+, s i ⁻¹' E = E) → μ E = 0 ∨ μ E = 1 := by
  rfl

/-- A measure `μ` on `ℕ+ → X` is face-ergodic if it is jointly ergodic under all deletion maps
`faceShift i`. -/
def IsFaceErgodic (μ : Measure (ℕ+ → X)) : Prop :=
  IsJointlyErgodic faceShift μ

/-- Unapplied definitional equation for `IsFaceErgodic`. -/
theorem isFaceErgodic_def :
    IsFaceErgodic (X := X) = IsJointlyErgodic faceShift := by
  rfl

/-- Logical characterization of `IsFaceErgodic`. -/
@[simp, grind =]
theorem isFaceErgodic_iff {μ : Measure (ℕ+ → X)} :
    IsFaceErgodic μ ↔ IsJointlyErgodic faceShift μ := by
  rfl

end MeasureDefs

/-! ## Joint Ergodicity and Ergodicity of the First Generator -/

section JointErgodicity

/-- On a probability space, a measure-preserving map `T` is ergodic if and only if every
measurable set strictly invariant under `T` has probability `0` or `1`. -/
theorem ergodic_iff_prob_eq_zero_or_one {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {T : Θ → Θ} (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔ ∀ ⦃E : Set Θ⦄, MeasurableSet E → T ⁻¹' E = E → μ E = 0 ∨ μ E = 1 := by
  refine ⟨fun h E hE hinv ↦ h.prob_eq_zero_or_one hE.nullMeasurableSet (by rw [hinv]),
    fun h ↦ Ergodic.of_preimage_eq hT fun E hE hinv ↦ ?_⟩
  rcases h hE hinv with h0 | h1
  · exact eventuallyEmptyOrUniv_iff.2 (Or.inr (ae_iff.mpr (by simp [h0])))
  · exact eventuallyEmptyOrUniv_iff.2 (Or.inl ((mem_ae_iff_prob_eq_one hE).2 h1))

/-- On a probability space, a family of measure-preserving maps satisfying the face relations that
is jointly ergodic has an ergodic first generator `s 1`. -/
theorem ergodic_one_of_isJointlyErgodic {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {s : ℕ+ → Θ → Θ}
    (hmp : ∀ i : ℕ+, MeasurePreserving (s i) μ μ) (hs : SatisfiesFaceRelations s)
    (herg : IsJointlyErgodic s μ) : Ergodic (s 1) μ :=
  (ergodic_iff_prob_eq_zero_or_one (hmp 1)).mpr fun _ hE h1 ↦
    isJointlyErgodic_iff.mp herg hE (preimage_eq_of_preimage_one_eq hs h1)

/-- On a probability space, a measure-preserving family satisfying the face relations is jointly
ergodic if and only if `s 1` is ergodic. -/
theorem isJointlyErgodic_iff_ergodic_one {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {s : ℕ+ → Θ → Θ}
    (hmp : ∀ i : ℕ+, MeasurePreserving (s i) μ μ) (hs : SatisfiesFaceRelations s) :
    IsJointlyErgodic s μ ↔ Ergodic (s 1) μ := by
  refine ⟨ergodic_one_of_isJointlyErgodic μ hmp hs, fun herg1 ↦ ?_⟩
  exact isJointlyErgodic_iff.mpr fun _ hE hinv ↦
    (ergodic_iff_prob_eq_zero_or_one (hmp 1)).mp herg1 hE (hinv 1)

/-- A face-invariant, face-ergodic probability measure on `ℕ+ → X` is ergodic for `faceShift 1`. -/
theorem ergodic_faceShift_one_of_isFaceInvariant_of_isFaceErgodic {X : Type*} [MeasurableSpace X]
    (μ : Measure (ℕ+ → X)) [IsProbabilityMeasure μ]
    (hinv : IsFaceInvariant μ) (herg : IsFaceErgodic μ) :
    Ergodic (faceShift (X := X) 1) μ :=
  ergodic_one_of_isJointlyErgodic μ hinv.measurePreserving (satisfiesFaceRelations_faceShift X)
    (isFaceErgodic_iff.mp herg)

/-- A face-invariant probability measure on `ℕ+ → X` is face-ergodic if and only if `faceShift 1`
is ergodic. -/
theorem isFaceErgodic_iff_ergodic_faceShift_one {X : Type*} [MeasurableSpace X]
    (μ : Measure (ℕ+ → X)) [IsProbabilityMeasure μ] (hinv : IsFaceInvariant μ) :
    IsFaceErgodic μ ↔ Ergodic (faceShift (X := X) 1) μ :=
  isFaceErgodic_iff.trans
    (isJointlyErgodic_iff_ergodic_one μ hinv.measurePreserving
      (satisfiesFaceRelations_faceShift X))

end JointErgodicity

end Papers.arxiv_2505_21484

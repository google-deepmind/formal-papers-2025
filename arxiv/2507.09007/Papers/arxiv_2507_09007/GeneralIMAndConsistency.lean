module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2507_09007.CredalAndApproximation
public import Papers.arxiv_2507_09007.MarginalAndBeyond

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# General IM Construction, Normalization, Atom-at-Zero Analysis, and Pointwise Consistency

Formalization of **Appendix H** (`imreview.tex:1389-1415`, `arXiv:2507.09007v2`):

1. **Normalization sufficient condition** (`imreview.tex:1398`):
   `isPossibilityContour_functionalIMContour_of_max_indep` proves that if `ρ w θ ≤ c` for all
   `(w, θ)` and `θ ↦ ρ z θ` attains `c` on `τ '' 𝓜`, then `functionalIMContour 𝓜 τ ρ z` is a
   normalized possibility contour (`IsPossibilityContour`).
   `not_isPossibilityContour_functionalIMContour_of_unattained_sup` confirms that a mere supremum
   `sup_θ ρ(z, θ) = 1` without attainment need not yield normalization.
2. **Atom-at-zero vs. validity and consistency** (`imreview.tex:1400, 1414`):
   - `atom_at_zero_preserves_stronglyValid_and_stochasticallyLe` exhibits an explicit ranking
     `ρ ≡ 0` whose distribution has atom mass `1` at `0` (bounding `π_z(θ)` away from `0` at
     `π_z(θ) ≡ 1`), yet `functionalIMContour` remains strongly valid and stochastically no smaller
     than `uniformMeasure 0 1`—refuting the literal claim in `imreview.tex:1400`.
   - `not_consistent_of_atom_at_zero` shows that a persistent non-vanishing atom at `0` instead
     obstructs consistency (`imreview.tex:1403, 1414`).
3. **Pointwise consistency of product-likelihood general IMs** (`imreview.tex:1402-1414`):
   `prodRelRanking`, `prodRelRanking_le_exp_sum_log`, the i.i.d. WLLN on finite prefixes of
   `Measure.infinitePi`, `tendsto_prob_functionalIMContour_prodRelRanking_zero` (with explicit
   sample-size-indexed $G_{P',n}$ repairing `imreview.tex:1413`), and the non-vacuous Gaussian
   location instantiation `consistent_gaussianLocation_functionalIMContour`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) for the two localized discrepancies in Appendix H
(`imreview.tex:1400` and `imreview.tex:1413`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Normalization Sufficient Condition (`imreview.tex:1398`) -/

section Normalization

variable {Z TT : Type*}

/-- **Normalization Sufficient Condition for General IMs (`imreview.tex:1398`)**: if `ρ` has a
data-independent upper bound `c : ℝ` (`∀ w θ, ρ w θ ≤ c`) and `θ ↦ ρ z θ` attains `c` at some
`θ₀ ∈ τ '' 𝓜`, then `functionalIMContour 𝓜 τ ρ z` is a normalized possibility contour. -/
theorem isPossibilityContour_functionalIMContour_of_max_indep [MeasurableSpace Z]
    (𝓜 : Set (ProbabilityMeasure Z)) (τ : ProbabilityMeasure Z → TT) (ρ : Z → TT → ℝ)
    (z : Z) (c : ℝ) (hc_ub : ∀ (w : Z) (θ : TT), ρ w θ ≤ c)
    (hc_att : ∃ θ₀ : TT, (∃ P ∈ 𝓜, τ P = θ₀) ∧ ρ z θ₀ = c) :
    IsPossibilityContour (functionalIMContour 𝓜 τ ρ z) := by
  refine ⟨fun θ ↦ ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [functionalIMContour_def]
      exact Real.sSup_nonneg (by rintro _ ⟨P, _, rfl⟩; exact measureReal_nonneg)
    · rw [functionalIMContour_def]
      by_cases hne : ({P ∈ 𝓜 | τ P = θ} : Set (ProbabilityMeasure Z)).Nonempty
      · exact csSup_le (hne.image _) (by rintro _ ⟨P, _, rfl⟩; exact measureReal_le_one)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sSup_empty]
        exact zero_le_one
  · obtain ⟨θ₀, ⟨P₀, hP₀_mem, hP₀_τ⟩, hρ_att⟩ := hc_att
    have : Nonempty TT := ⟨θ₀⟩
    have hval_θ₀ : functionalIMContour 𝓜 τ ρ z θ₀ = 1 := by
      rw [functionalIMContour_def]
      refine le_antisymm ?_ ?_
      · exact csSup_le ⟨_, ⟨P₀, ⟨hP₀_mem, hP₀_τ⟩, rfl⟩⟩
          (by rintro _ ⟨P, _, rfl⟩; exact measureReal_le_one)
      · have hle : (P₀ : Measure Z).real {w : Z | ρ w θ₀ ≤ ρ z θ₀} ≤
            sSup ((fun P : ProbabilityMeasure Z ↦
              (P : Measure Z).real {w : Z | ρ w θ₀ ≤ ρ z θ₀}) '' {P ∈ 𝓜 | τ P = θ₀}) :=
          le_csSup ⟨1, by rintro _ ⟨P, _, rfl⟩; exact measureReal_le_one⟩
            ⟨P₀, ⟨hP₀_mem, hP₀_τ⟩, rfl⟩
        have huniv : {w : Z | ρ w θ₀ ≤ ρ z θ₀} = Set.univ := by
          ext w; simp only [mem_ofPred_eq, mem_univ, iff_true, hρ_att]; exact hc_ub w θ₀
        simpa [huniv] using hle
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨θ, rfl⟩
        rw [functionalIMContour_def]
        by_cases hne : ({P ∈ 𝓜 | τ P = θ} : Set (ProbabilityMeasure Z)).Nonempty
        · exact csSup_le (hne.image _) (by rintro _ ⟨P, _, rfl⟩; exact measureReal_le_one)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sSup_empty]
          exact zero_le_one)
    · rw [← hval_θ₀]
      refine le_csSup ⟨1, by
        rintro _ ⟨θ, rfl⟩
        rw [functionalIMContour_def]
        by_cases hne : ({P ∈ 𝓜 | τ P = θ} : Set (ProbabilityMeasure Z)).Nonempty
        · exact csSup_le (hne.image _) (by rintro _ ⟨P, _, rfl⟩; exact measureReal_le_one)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sSup_empty]
          exact zero_le_one⟩ (mem_range_self θ₀)

/-- Corollary for possibility-contour rankings (`imreview.tex:1398`): if `ρ w` is a possibility
contour for every `w` and `ρ z` attains `1` at some `θ₀ ∈ τ '' 𝓜`, then
`functionalIMContour 𝓜 τ ρ z` is a possibility contour. -/
theorem isPossibilityContour_functionalIMContour_of_isPossibilityContour [MeasurableSpace Z]
    (𝓜 : Set (ProbabilityMeasure Z)) (τ : ProbabilityMeasure Z → TT) (ρ : Z → TT → ℝ)
    (z : Z) (hρ : ∀ w : Z, IsPossibilityContour (ρ w))
    (h_att : ∃ θ₀ : TT, (∃ P ∈ 𝓜, τ P = θ₀) ∧ ρ z θ₀ = 1) :
    IsPossibilityContour (functionalIMContour 𝓜 τ ρ z) :=
  isPossibilityContour_functionalIMContour_of_max_indep 𝓜 τ ρ z 1
    (fun w θ ↦ ((hρ w).1 θ).2) h_att

/-- **Non-attainment counterexample (`imreview.tex:1398`)**: when `sSup_θ ρ(z, θ) = 1` holds for
every `z` without attaining `1`, `functionalIMContour 𝓜 τ ρ 0` can vanish identically and fail
`IsPossibilityContour`. -/
theorem not_isPossibilityContour_functionalIMContour_of_unattained_sup :
    ∃ (𝓜 : Set (ProbabilityMeasure ℝ)) (τ : ProbabilityMeasure ℝ → ℕ) (ρ : ℝ → ℕ → ℝ),
      (∀ w : ℝ, IsPossibilityContour (ρ w)) ∧
      ¬ IsPossibilityContour (functionalIMContour 𝓜 τ ρ 0) := by
  let P_nat : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨Measure.dirac ((n : ℝ) + 1), inferInstance⟩
  let 𝓜 : Set (ProbabilityMeasure ℝ) := Set.range P_nat
  let τ : ProbabilityMeasure ℝ → ℕ := fun P ↦ sInf {n : ℕ | P = P_nat n}
  let ρ : ℝ → ℕ → ℝ := fun w n ↦ if w = (n : ℝ) + 1 then 1 else 1 - 1 / ((n : ℝ) + 2)
  have hτ : ∀ n : ℕ, τ (P_nat n) = n := fun n ↦ by
    refine le_antisymm (Nat.sInf_le rfl) (le_csInf ⟨n, rfl⟩ fun k hk ↦ ?_)
    have hdir : Measure.dirac ((n : ℝ) + 1) = Measure.dirac ((k : ℝ) + 1) := by
      simpa [P_nat] using congr_arg (fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ)) hk
    by_contra hlt
    have hne : (n : ℝ) + 1 ≠ (k : ℝ) + 1 := fun heq ↦
      hlt (Nat.cast_injective (by linarith : (n : ℝ) = k)).le
    have hsingle := congr_arg (fun μ : Measure ℝ ↦ μ {(n : ℝ) + 1}) hdir
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_of_mem (mem_singleton _),
      indicator_of_notMem (fun hmem ↦ hne (mem_singleton_iff.mp hmem).symm)] at hsingle
    exact one_ne_zero hsingle
  refine ⟨𝓜, τ, ρ, fun w ↦ ⟨fun n ↦ ?_, ?_⟩, ?_⟩
  · dsimp only [ρ]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
      exact ⟨by linarith, by linarith [div_nonneg zero_le_one hpos.le]⟩
  · refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨n, rfl⟩
      dsimp only [ρ]
      split_ifs
      · exact le_rfl
      · have : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
        linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      have hle : ρ w N ≤ sSup (Set.range (ρ w)) :=
        le_csSup ⟨1, by
          rintro _ ⟨k, rfl⟩
          dsimp only [ρ]; split_ifs
          · exact le_rfl
          · have : 0 ≤ 1 / ((k : ℝ) + 2) := by positivity
            linarith⟩ (mem_range_self N)
      have h1 : 1 - ε ≤ ρ w N := by
        dsimp only [ρ]; split_ifs
        · linarith
        · have hk1 : (1 : ℝ) / ((N : ℝ) + 2) < 1 / ((N : ℝ) + 1) := by
            gcongr; linarith
          linarith [hN, hk1]
      linarith
  · intro hcont
    have hzero : ∀ n : ℕ, functionalIMContour 𝓜 τ ρ 0 n = 0 := fun n ↦ by
      rw [functionalIMContour_def]
      refine le_antisymm (csSup_le ?_ ?_) (Real.sSup_nonneg ?_)
      · exact ⟨_, ⟨P_nat n, ⟨mem_range_self n, hτ n⟩, rfl⟩⟩
      · rintro _ ⟨P, ⟨⟨k, rfl⟩, hk⟩, rfl⟩
        rw [hτ k] at hk; subst hk
        have hneq : (0 : ℝ) ≠ (k : ℝ) + 1 := by positivity
        have h0 : ρ 0 k = 1 - 1 / ((k : ℝ) + 2) := ite_eq_right hneq
        have hlt : (1 : ℝ) - 1 / ((k : ℝ) + 2) < 1 := by
          have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
          linarith
        have hsub : {w : ℝ | ρ w k ≤ ρ 0 k} ⊆ ({(k : ℝ) + 1} : Set ℝ)ᶜ := by
          intro w hw hwk
          rw [mem_singleton_iff] at hwk; subst hwk
          simp only [mem_ofPred_eq, ρ, ↓reduceIte, h0] at hw
          linarith
        have h0meas : (P_nat k : Measure ℝ) {w : ℝ | ρ w k ≤ ρ 0 k} = 0 :=
          measure_mono_null hsub (by simp [P_nat])
        dsimp only
        rw [measureReal_def, h0meas, ENNReal.toReal_zero]
      · rintro _ ⟨P, _, rfl⟩; exact measureReal_nonneg
    have hsup := hcont.2
    rw [show Set.range (functionalIMContour 𝓜 τ ρ 0) = {0} from by
      ext y; simp [hzero, eq_comm], csSup_singleton] at hsup
    norm_num at hsup

end Normalization

/-! ### 2. Atom-at-Zero vs. Strong Validity and Consistency (`imreview.tex:1400, 1414`) -/

section AtomAtZero

/-- **Counterexample to Literal Atom-at-Zero Validity Claim (`imreview.tex:1400`)**:
with `ρ(z, ()) ≡ 0`, the distribution of `ρ(Z, ())` has an atom of mass `1` at `0` so that
`π_z(()) = 1` is bounded away from `0`; nevertheless, `π` is a normalized possibility contour,
strongly valid, and `π_Z(())` stochastically dominates `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem atom_at_zero_preserves_stronglyValid_and_stochasticallyLe :
    let P₀ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
    let 𝓜 : Set (ProbabilityMeasure ℝ) := {P₀}
    let τ : ProbabilityMeasure ℝ → Unit := fun _ ↦ ()
    let ρ : ℝ → Unit → ℝ := fun _ _ ↦ 0
    let π := functionalIMContour 𝓜 τ ρ
    (P₀ : Measure ℝ).real {z : ℝ | ρ z () = 0} = 1 ∧
      (∀ z : ℝ, π z () = 1) ∧
      (∀ z : ℝ, IsPossibilityContour (π z)) ∧
      (∀ α ∈ Icc (0 : ℝ) 1, (P₀ : Measure ℝ).real {z : ℝ | π z () ≤ α} ≤ α) ∧
      StochasticallyLe (TauCeti.Probability.uniformMeasure 0 1)
        ((P₀ : Measure ℝ).map fun z ↦ π z ()) := by
  intro P₀ 𝓜 τ ρ π
  have hpi : ∀ z : ℝ, π z () = 1 := fun z ↦ by
    dsimp only [π]
    rw [functionalIMContour_def]
    simp [𝓜, τ, ρ]
  refine ⟨by simp [ρ], hpi, fun z ↦ ⟨fun _ ↦ ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp [hpi z]
  · simp [hpi z]
  · simp only [show Set.range (π z) = {1} from by ext y; simp [hpi z, eq_comm], csSup_singleton]
  · intro α ⟨hα0, hα1⟩
    by_cases h1 : α = 1
    · subst h1; exact measureReal_le_one
    · have hemp : {z : ℝ | π z () ≤ α} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, hpi z]
        exact lt_of_le_of_ne hα1 h1
      rw [hemp, measureReal_empty]; exact hα0
  · intro t
    have hmap : ((P₀ : Measure ℝ).map fun z ↦ π z ()) = Measure.dirac (1 : ℝ) := by
      simp_rw [hpi]
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hmap]
    by_cases ht : t ≤ 1
    · rw [Measure.dirac_apply' _ measurableSet_Ici, indicator_of_mem ht]
      exact prob_le_one
    · have hzero : (TauCeti.Probability.uniformMeasure 0 1) (Ici t) = 0 := by
        rw [TauCeti.Probability.uniformMeasure_apply]
        have hinter : Ici t ∩ Ioc (0 : ℝ) 1 = ∅ :=
          eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ ↦ ht (hx1.trans hx2.2)
        rw [hinter, measure_empty, mul_zero]
      rw [hzero]; exact bot_le

/-- **Why No-Atom-at-Zero Is Required for Consistency (`imreview.tex:1403, 1414`)**:
if `ρ_n ≥ 0` and for some `c > 0` every `n` admits `Q_n ∈ 𝓜_n` with `τ_n Q_n = θ` assigning mass at
least `c` to `{w | ρ_n w θ ≤ 0}`, then `c ≤ π_{n, z}(θ)` for all `z`, blocking convergence of
`π_{n, Z^n}(θ)` to `0` in probability. -/
theorem not_consistent_of_atom_at_zero {Z TT : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (θ : TT)
    (𝓜_n : ∀ n : ℕ, Set (ProbabilityMeasure (Fin n → Z)))
    (τ_n : ∀ n : ℕ, ProbabilityMeasure (Fin n → Z) → TT)
    (ρ_n : ∀ n : ℕ, (Fin n → Z) → TT → ℝ)
    (hnn : ∀ n w, 0 ≤ ρ_n n w θ)
    (hatom : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ Q ∈ 𝓜_n n, τ_n n Q = θ ∧
      c ≤ (Q : Measure (Fin n → Z)).real {w | ρ_n n w θ ≤ 0}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ,
      (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Z | ε < functionalIMContour (𝓜_n n) (τ_n n) (ρ_n n) z θ} = 1 := by
  obtain ⟨c, hc_pos, hQ⟩ := hatom
  refine ⟨c / 2, half_pos hc_pos, fun n ↦ ?_⟩
  obtain ⟨Q, hQ_mem, hQ_τ, hcQ⟩ := hQ n
  have huniv : {z : Fin n → Z |
      c / 2 < functionalIMContour (𝓜_n n) (τ_n n) (ρ_n n) z θ} = Set.univ := by
    ext z
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    have hsub : {w : Fin n → Z | ρ_n n w θ ≤ 0} ⊆ {w : Fin n → Z | ρ_n n w θ ≤ ρ_n n z θ} :=
      fun w hw ↦ hw.trans (hnn n z)
    have hleQ : c ≤ (Q : Measure (Fin n → Z)).real {w | ρ_n n w θ ≤ ρ_n n z θ} :=
      hcQ.trans (measureReal_mono hsub)
    have hle_sup : (Q : Measure (Fin n → Z)).real {w | ρ_n n w θ ≤ ρ_n n z θ} ≤
        functionalIMContour (𝓜_n n) (τ_n n) (ρ_n n) z θ := by
      rw [functionalIMContour_def]
      exact le_csSup ⟨1, by rintro _ ⟨R, _, rfl⟩; exact measureReal_le_one⟩
        ⟨Q, ⟨hQ_mem, hQ_τ⟩, rfl⟩
    linarith
  simp [huniv]

end AtomAtZero

/-! ### 3. Pointwise Consistency of General Product-Likelihood IMs (`imreview.tex:1402-1414`) -/

section PointwiseConsistency

/-- Product-likelihood relative ranking function
`ρ_n(z^n, θ) = (∏_{i=1}^n f(z_i, θ)) / sup_ϑ (∏_{i=1}^n f(z_i, ϑ))` (`imreview.tex:1405`). -/
def prodRelRanking {Z TT : Type*} (f : Z → TT → ℝ) (n : ℕ) (z : Fin n → Z) (θ : TT) : ℝ :=
  (∏ i : Fin n, f (z i) θ) / sSup (Set.range fun ϑ : TT ↦ ∏ i : Fin n, f (z i) ϑ)

lemma prodRelRanking_def {Z TT : Type*} (f : Z → TT → ℝ) (n : ℕ) (z : Fin n → Z) (θ : TT) :
    prodRelRanking f n z θ =
      (∏ i : Fin n, f (z i) θ) / sSup (Set.range fun ϑ : TT ↦ ∏ i : Fin n, f (z i) ϑ) := by
  rfl

/-- Nonnegativity of `prodRelRanking` when `f ≥ 0`. -/
lemma prodRelRanking_nonneg {Z TT : Type*} {f : Z → TT → ℝ}
    (hf : ∀ x ϑ, 0 ≤ f x ϑ) (n : ℕ) (z : Fin n → Z) (θ : TT) :
    0 ≤ prodRelRanking f n z θ := by
  rw [prodRelRanking_def]
  exact div_nonneg (Finset.prod_nonneg fun i _ ↦ hf (z i) θ)
    (Real.sSup_nonneg (by rintro _ ⟨ϑ, rfl⟩; exact Finset.prod_nonneg fun i _ ↦ hf (z i) ϑ))

/-- Upper bound `prodRelRanking ≤ 1` when `f ≥ 0` and the product likelihood is bounded above. -/
lemma prodRelRanking_le_one {Z TT : Type*} {f : Z → TT → ℝ}
    (hf : ∀ x ϑ, 0 ≤ f x ϑ) (n : ℕ) (z : Fin n → Z) (θ : TT)
    (hbdd : BddAbove (Set.range fun ϑ : TT ↦ ∏ i : Fin n, f (z i) ϑ)) :
    prodRelRanking f n z θ ≤ 1 := by
  have hsup_nn : 0 ≤ sSup (Set.range fun ϑ : TT ↦ ∏ i : Fin n, f (z i) ϑ) :=
    Real.sSup_nonneg (by rintro _ ⟨ϑ, rfl⟩; exact Finset.prod_nonneg fun i _ ↦ hf (z i) ϑ)
  rw [prodRelRanking_def]
  rcases hsup_nn.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (le_csSup hbdd (mem_range_self θ))

/-- Product-ratio upper bound on `prodRelRanking` under `0 ≤ f`, `0 < f(·, θ₀)`, and bounded
product likelihood. -/
theorem prodRelRanking_le_prod_div {Z TT : Type*} {f : Z → TT → ℝ}
    (hf : ∀ x ϑ, 0 ≤ f x ϑ) {n : ℕ} {z : Fin n → Z} {θ θ₀ : TT}
    (hpos₀ : ∀ i : Fin n, 0 < f (z i) θ₀)
    (hbdd : BddAbove (Set.range fun ϑ : TT ↦ ∏ i : Fin n, f (z i) ϑ)) :
    prodRelRanking f n z θ ≤ ∏ i : Fin n, f (z i) θ / f (z i) θ₀ := by
  rw [prodRelRanking_def, Finset.prod_div_distrib]
  have hden₀ : 0 < ∏ i : Fin n, f (z i) θ₀ := Finset.prod_pos fun i _ ↦ hpos₀ i
  have hnum : 0 ≤ ∏ i : Fin n, f (z i) θ := Finset.prod_nonneg fun i _ ↦ hf (z i) θ
  have hle : ∏ i : Fin n, f (z i) θ₀ ≤
      sSup (Set.range fun ϑ : TT ↦ ∏ i : Fin n, f (z i) ϑ) :=
    le_csSup hbdd (mem_range_self θ₀)
  exact div_le_div_of_nonneg_left hnum hden₀ hle

/-- **Likelihood Ratio Exponential Bound (`imreview.tex:1409`)**:
for any reference parameter `θ₀`,
`prodRelRanking f n z θ ≤ exp(∑ i, (log f(z_i, θ) - log f(z_i, θ₀)))` whenever all factors
`f(z_i, θ)` and `f(z_i, θ₀)` are positive and the product likelihood is bounded above. -/
theorem prodRelRanking_le_exp_sum_log {Z TT : Type*} {f : Z → TT → ℝ}
    (hf : ∀ x ϑ, 0 ≤ f x ϑ) {n : ℕ} {z : Fin n → Z} {θ θ₀ : TT}
    (hpos₀ : ∀ i : Fin n, 0 < f (z i) θ₀) (hpos : ∀ i : Fin n, 0 < f (z i) θ)
    (hbdd : BddAbove (Set.range fun ϑ : TT ↦ ∏ i : Fin n, f (z i) ϑ)) :
    prodRelRanking f n z θ ≤
      Real.exp (∑ i : Fin n, (Real.log (f (z i) θ) - Real.log (f (z i) θ₀))) := by
  refine (prodRelRanking_le_prod_div hf hpos₀ hbdd).trans_eq ?_
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Real.exp_sub, Real.exp_log (hpos i), Real.exp_log (hpos₀ i)]

/-- Projection of the countable i.i.d. product measure onto the first `n` coordinates equals
`Measure.pi fun _ : Fin n ↦ P`. -/
private lemma map_infinitePi_prefix_eq_pi {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ P).map (fun (ω : ℕ → Z) (i : Fin n) ↦ ω i) =
      Measure.pi fun _ : Fin n ↦ P := by
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

/-- **Weak Law Upper-Tail Vanishing for Product Measures (`imreview.tex:1410-1411`)**:
for i.i.d. `P`-integrable `g : Z → ℝ` with `∫ x, g x ∂P < c`,
`(P^{\otimes n}){ n⁻¹ ∑_{i=1}^n g(Z_i) > c } → 0` as `n → ∞`. -/
theorem tendsto_measureReal_pi_avg_gt_zero {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {g : Z → ℝ}
    (hg_int : Integrable g P) {c : ℝ} (hc : ∫ x, g x ∂P < c) :
    Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ P).real
          {z : Fin n → Z | c < (n : ℝ)⁻¹ * ∑ i : Fin n, g (z i)})
      atTop (𝓝 0) := by
  let μ : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ ↦ P
  let g' := hg_int.aemeasurable.mk g
  have hg'_meas : Measurable g' := hg_int.aemeasurable.measurable_mk
  let X : ℕ → (ℕ → Z) → ℝ := fun m ω ↦ g' (ω m)
  have hmp : ∀ m : ℕ, MeasurePreserving (fun ω : ℕ → Z ↦ ω m) μ P := fun m ↦
    ⟨measurable_pi_apply m, Measure.infinitePi_map_eval _ m⟩
  have hX_meas : ∀ m : ℕ, Measurable (X m) := fun m ↦ hg'_meas.comp (measurable_pi_apply m)
  have hg'_int : Integrable g' P := hg_int.congr hg_int.aemeasurable.ae_eq_mk
  have hX0_int : Integrable (X 0) μ := (hmp 0).integrable_comp_of_integrable hg'_int
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) X) := fun i j hij ↦
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ ↦ g') fun _ ↦ hg'_meas).indepFun hij
  have hident : ∀ m : ℕ, IdentDistrib (X m) (X 0) μ μ := fun m ↦
    { aemeasurable_fst := (hX_meas m).aemeasurable
      aemeasurable_snd := (hX_meas 0).aemeasurable
      map_eq := by
        change (μ.map (g' ∘ fun ω ↦ ω m)) = μ.map (g' ∘ fun ω ↦ ω 0)
        rw [← Measure.map_map hg'_meas (measurable_pi_apply m),
          ← Measure.map_map hg'_meas (measurable_pi_apply 0),
          Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
  have hexp : μ[X 0] = ∫ x, g x ∂P := by
    rw [show μ[X 0] = ∫ ω, g' (ω 0) ∂μ from rfl,
      ← integral_map (measurable_pi_apply 0).aemeasurable hg'_meas.aestronglyMeasurable,
      (hmp 0).map_eq]
    exact integral_congr_ae hg_int.aemeasurable.ae_eq_mk.symm
  have hslln : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n)
      atTop (𝓝 (∫ x, g x ∂P)) := by
    rw [← hexp]
    exact strong_law_ae_real X hX0_int hindep hident
  have hinmeas : TendstoInMeasure μ
      (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) atTop (fun _ ↦ ∫ x, g x ∂P) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦
      ((Finset.measurable_sum _ fun i _ ↦ hX_meas i).div_const _).aestronglyMeasurable) hslln
  let δ : ℝ := c - ∫ x, g x ∂P
  have hδ : 0 < δ := sub_pos.mpr hc
  have htend_enn := hinmeas (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  have hreal : Tendsto (fun n : ℕ ↦
      μ.real {ω : ℕ → Z | δ ≤ dist ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) (∫ x, g x ∂P)})
      atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn).congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [← measureReal_def]
    congr 1; ext ω
    simp [edist_dist]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreal
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hproj : (μ.map (fun (ω : ℕ → Z) (i : Fin n) ↦ ω i)) = Measure.pi fun _ : Fin n ↦ P :=
    map_infinitePi_prefix_eq_pi P n
  have hAE_n : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ P), ∀ i : Fin n, g (z i) = g' (z i) :=
    ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable <| by
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq]
      exact hg_int.aemeasurable.ae_eq_mk
  have hpi_eq : (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Z | c < (n : ℝ)⁻¹ * ∑ i : Fin n, g (z i)} =
      (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Z | c < (n : ℝ)⁻¹ * ∑ i : Fin n, g' (z i)} := by
    refine measureReal_congr ?_
    filter_upwards [hAE_n] with z hz
    rw [Finset.sum_congr rfl fun i _ ↦ hz i]
  rw [hpi_eq, ← hproj]
  have hmeasS : MeasurableSet {z : Fin n → Z | c < (n : ℝ)⁻¹ * ∑ i : Fin n, g' (z i)} :=
    measurableSet_lt measurable_const <|
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        hg'_meas.comp (measurable_pi_apply i))
  rw [measureReal_def, Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
    hmeasS, ← measureReal_def]
  refine measureReal_mono fun ω hω ↦ ?_
  change c < (n : ℝ)⁻¹ * ∑ i : Fin n, g' (ω i) at hω
  change δ ≤ dist ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) (∫ x, g x ∂P)
  have hsum : ∑ i : Fin n, g' (ω i) = ∑ i ∈ Finset.range n, X i ω :=
    Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n
  rw [hsum, ← div_eq_inv_mul] at hω
  have hle : δ ≤ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - ∫ x, g x ∂P := by
    dsimp only [δ]; linarith
  exact hle.trans (le_abs_self _) |>.trans_eq (Real.dist_eq _ _).symm

/-- **Pointwise Consistency of General Product-Likelihood IMs (`imreview.tex:1408-1414`)**:
for i.i.d. sampling `Z^n ~ P^{\otimes n}`, positive `f(·, Θ)` and `f(·, θ)` `P`-a.e.,
`P`-integrable log-likelihood ratio `x ↦ log f(x, θ) - log f(x, Θ)` with strictly negative
expectation, and vanishing uniform `n`-sample CDF tail bound
`sup_{Q ∈ 𝓜_n : τ_n Q = θ} G_{Q, n}(exp(-nγ)) → 0` (`imreview.tex:1413` repaired with explicit
sample-size index `n`), we have `π_{Z^n}(θ) → 0` in `P^{\otimes n}`-probability as `n → ∞`. -/
theorem tendsto_prob_functionalIMContour_prodRelRanking_zero {Z TT : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (Θ θ : TT) (f : Z → TT → ℝ)
    (𝓜_n : ∀ n : ℕ, Set (ProbabilityMeasure (Fin n → Z)))
    (τ_n : ∀ n : ℕ, ProbabilityMeasure (Fin n → Z) → TT)
    (hf_nn : ∀ x ϑ, 0 ≤ f x ϑ)
    (hf_pos_Θ : ∀ᵐ x ∂P, 0 < f x Θ)
    (hf_pos_θ : ∀ᵐ x ∂P, 0 < f x θ)
    (hbdd : ∀ n : ℕ, 1 ≤ n →
      ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ P),
        BddAbove (Set.range fun ϑ : TT ↦ ∏ i : Fin n, f (z i) ϑ))
    (hint : Integrable (fun x ↦ Real.log (f x θ) - Real.log (f x Θ)) P)
    (hneg : ∫ x, (Real.log (f x θ) - Real.log (f x Θ)) ∂P < 0)
    (hG_unif : ∀ γ : ℝ, 0 < γ →
      Tendsto (fun n : ℕ ↦ sSup ((fun Q : ProbabilityMeasure (Fin n → Z) ↦
          (Q : Measure (Fin n → Z)).real
            {w : Fin n → Z | prodRelRanking f n w θ ≤ Real.exp (-(n : ℝ) * γ)}) ''
          {Q ∈ 𝓜_n n | τ_n n Q = θ}))
        atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ P).real
          {z : Fin n → Z | ε < functionalIMContour (𝓜_n n) (τ_n n) (prodRelRanking f n) z θ})
      atTop (𝓝 0) := by
  let g : Z → ℝ := fun x ↦ Real.log (f x θ) - Real.log (f x Θ)
  let γ : ℝ := -(∫ x, g x ∂P) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hlt : ∫ x, g x ∂P < -γ := by dsimp only [γ]; linarith
  have hwlln := tendsto_measureReal_pi_avg_gt_zero P hint hlt
  have hG_ev : ∀ᶠ n : ℕ in atTop,
      sSup ((fun Q : ProbabilityMeasure (Fin n → Z) ↦
          (Q : Measure (Fin n → Z)).real
            {w : Fin n → Z | prodRelRanking f n w θ ≤ Real.exp (-(n : ℝ) * γ)}) ''
          {Q ∈ 𝓜_n n | τ_n n Q = θ}) ≤ ε :=
    (hG_unif γ hγ_pos).eventually (Iic_mem_nhds hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwlln
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, hG_ev] with n hn hGn
  have hAE : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ P),
      (∀ i : Fin n, 0 < f (z i) Θ) ∧ (∀ i : Fin n, 0 < f (z i) θ) ∧
        BddAbove (Set.range fun ϑ : TT ↦ ∏ i : Fin n, f (z i) ϑ) := by
    have h1 : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ P), ∀ i : Fin n, 0 < f (z i) Θ :=
      ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable <| by
        rw [(measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq]; exact hf_pos_Θ
    have h2 : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ P), ∀ i : Fin n, 0 < f (z i) θ :=
      ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable <| by
        rw [(measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq]; exact hf_pos_θ
    exact h1.and (h2.and (hbdd n hn))
  have hmono : (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Z | ε < functionalIMContour (𝓜_n n) (τ_n n) (prodRelRanking f n) z θ} ≤
      (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Z | -γ < (n : ℝ)⁻¹ * ∑ i : Fin n, g (z i)} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hAE] with z ⟨hzΘ, hzθ, hzbdd⟩ hz
    change ε < functionalIMContour (𝓜_n n) (τ_n n) (prodRelRanking f n) z θ at hz
    by_contra hle
    push Not at hle
    have hsum_le : ∑ i : Fin n, g (z i) ≤ -(n : ℝ) * γ := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc ∑ i : Fin n, g (z i) = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, g (z i)) := by
            field_simp [hn_pos.ne']
        _ ≤ (n : ℝ) * (-γ) := mul_le_mul_of_nonneg_left hle hn_pos.le
        _ = -(n : ℝ) * γ := by ring
    have hrank_le : prodRelRanking f n z θ ≤ Real.exp (-(n : ℝ) * γ) :=
      (prodRelRanking_le_exp_sum_log hf_nn hzΘ hzθ hzbdd).trans (Real.exp_le_exp.mpr hsum_le)
    have hpi_le : functionalIMContour (𝓜_n n) (τ_n n) (prodRelRanking f n) z θ ≤
        sSup ((fun Q : ProbabilityMeasure (Fin n → Z) ↦
          (Q : Measure (Fin n → Z)).real
            {w : Fin n → Z | prodRelRanking f n w θ ≤ Real.exp (-(n : ℝ) * γ)}) ''
          {Q ∈ 𝓜_n n | τ_n n Q = θ}) := by
      rw [functionalIMContour_def]
      by_cases hne : ({Q ∈ 𝓜_n n | τ_n n Q = θ} : Set (ProbabilityMeasure (Fin n → Z))).Nonempty
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨Q, hQ, rfl⟩
        have hsub : {w : Fin n → Z | prodRelRanking f n w θ ≤ prodRelRanking f n z θ} ⊆
            {w : Fin n → Z | prodRelRanking f n w θ ≤ Real.exp (-(n : ℝ) * γ)} :=
          fun w hw ↦ le_trans hw hrank_le
        exact (measureReal_mono hsub).trans <|
          le_csSup ⟨1, by rintro _ ⟨R, _, rfl⟩; exact measureReal_le_one⟩ ⟨Q, hQ, rfl⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sSup_empty]
        exact Real.sSup_nonneg (by rintro _ ⟨Q, _, rfl⟩; exact measureReal_nonneg)
    linarith [hpi_le.trans hGn]
  exact hmono

/-- **Non-vacuous Witness of Pointwise Consistency (`imreview.tex:1405-1414`)**:
for the unit-variance Gaussian location family on `ℝ`, the product-likelihood general IM is
pointwise consistent at every false parameter `θ ≠ Θ`. -/
theorem consistent_gaussianLocation_functionalIMContour (Θ θ : ℝ) (hneq : θ ≠ Θ) {ε : ℝ}
    (hε : 0 < ε) :
    let f : ℝ → ℝ → ℝ := fun x ϑ ↦ gaussianPDFReal ϑ 1 x
    let 𝓜_n : ∀ n : ℕ, Set (ProbabilityMeasure (Fin n → ℝ)) := fun n ↦
      Set.range fun ϑ : ℝ ↦ ⟨Measure.pi fun _ : Fin n ↦ gaussianReal ϑ 1, inferInstance⟩
    let τ_n : ∀ n : ℕ, ProbabilityMeasure (Fin n → ℝ) → ℝ := fun n Q ↦
      if h : 0 < n then ∫ w : Fin n → ℝ, w ⟨0, h⟩ ∂(Q : Measure (Fin n → ℝ)) else 0
    Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ gaussianReal Θ 1).real
          {z : Fin n → ℝ | ε < functionalIMContour (𝓜_n n) (τ_n n) (prodRelRanking f n) z θ})
      atTop (𝓝 0) := by
  intro f 𝓜_n τ_n
  have hf_nn : ∀ x ϑ, 0 ≤ f x ϑ := fun x ϑ ↦ gaussianPDFReal_nonneg _ _ _
  have hf_pos : ∀ x ϑ, 0 < f x ϑ := fun x ϑ ↦ gaussianPDFReal_pos _ _ _ one_ne_zero
  have hlog_eq : ∀ (x ϑ : ℝ), Real.log (f x ϑ) =
      -Real.log (√(2 * Real.pi)) - (x - ϑ) ^ 2 / 2 := fun x ϑ ↦ by
    dsimp only [f]
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one]
    rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
      (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    ring
  let g : ℝ → ℝ := fun x ↦ Real.log (f x θ) - Real.log (f x Θ)
  have hg_simp : ∀ x : ℝ, g x = (θ - Θ) * (x - Θ) - (θ - Θ) ^ 2 / 2 := fun x ↦ by
    dsimp only [g]
    rw [hlog_eq x θ, hlog_eq x Θ]
    ring
  have hgauss_int : ∀ ϑ : ℝ, Integrable (fun x : ℝ ↦ x) (gaussianReal ϑ 1) := fun ϑ ↦
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hid_int : Integrable (fun x : ℝ ↦ x - Θ) (gaussianReal Θ 1) :=
    (hgauss_int Θ).sub (integrable_const Θ)
  have hint : Integrable g (gaussianReal Θ 1) := by
    rw [show g = fun x ↦ (θ - Θ) * (x - Θ) - (θ - Θ) ^ 2 / 2 from funext hg_simp]
    exact (hid_int.const_mul (θ - Θ)).sub (integrable_const _)
  have hid_mean : ∫ x : ℝ, (x - Θ) ∂(gaussianReal Θ 1) = 0 := by
    rw [integral_sub (hgauss_int Θ) (integrable_const Θ), integral_id_gaussianReal, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, sub_self]
  have hneg : ∫ x : ℝ, g x ∂(gaussianReal Θ 1) < 0 := by
    simp_rw [hg_simp]
    rw [integral_sub (hid_int.const_mul (θ - Θ)) (integrable_const _), integral_const_mul,
      hid_mean, mul_zero, zero_sub, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, neg_lt_zero]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)) two_pos
  have hτ_eq : ∀ {n : ℕ} (hn : 0 < n) (ϑ : ℝ),
      τ_n n ⟨Measure.pi fun _ : Fin n ↦ gaussianReal ϑ 1, inferInstance⟩ = ϑ := fun {n} hn ϑ ↦ by
    dsimp only [τ_n]
    simp only [hn, ↓reduceDIte, ProbabilityMeasure.coe_mk]
    have himap := integral_map (μ := Measure.pi fun _ : Fin n ↦ gaussianReal ϑ 1)
      (φ := fun w : Fin n → ℝ ↦ w ⟨0, hn⟩) (f := fun x : ℝ ↦ x)
      (measurable_pi_apply (⟨0, hn⟩ : Fin n)).aemeasurable
      (measurable_id (α := ℝ)).aestronglyMeasurable
    rw [← himap, (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal ϑ 1) ⟨0, hn⟩).map_eq]
    exact integral_id_gaussianReal
  have hG_unif : ∀ γ : ℝ, 0 < γ →
      Tendsto (fun n : ℕ ↦ sSup ((fun Q : ProbabilityMeasure (Fin n → ℝ) ↦
          (Q : Measure (Fin n → ℝ)).real
            {w : Fin n → ℝ | prodRelRanking f n w θ ≤ Real.exp (-(n : ℝ) * γ)}) ''
          {Q ∈ 𝓜_n n | τ_n n Q = θ}))
        atTop (𝓝 0) := fun γ hγ ↦ by
    let g₁ : ℝ → ℝ := fun x ↦ x - θ
    let g₂ : ℝ → ℝ := fun x ↦ θ - x
    have hg₁_int : Integrable g₁ (gaussianReal θ 1) :=
      (hgauss_int θ).sub (integrable_const θ)
    have hg₂_int : Integrable g₂ (gaussianReal θ 1) :=
      (integrable_const θ).sub (hgauss_int θ)
    have hg₁_mean : ∫ x : ℝ, g₁ x ∂(gaussianReal θ 1) = 0 := by
      dsimp only [g₁]
      rw [integral_sub (hgauss_int θ) (integrable_const θ),
        integral_id_gaussianReal, integral_const]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, sub_self]
    have hg₂_mean : ∫ x : ℝ, g₂ x ∂(gaussianReal θ 1) = 0 := by
      dsimp only [g₂]
      rw [integral_sub (integrable_const θ) (hgauss_int θ),
        integral_id_gaussianReal, integral_const]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, sub_self]
    let c : ℝ := √(2 * γ) / 2
    have hsqrt_pos : 0 < √(2 * γ) := Real.sqrt_pos.mpr (by linarith)
    have hc_pos : 0 < c := div_pos hsqrt_pos two_pos
    have ht1 := tendsto_measureReal_pi_avg_gt_zero (gaussianReal θ 1) hg₁_int
      (by rw [hg₁_mean]; exact hc_pos)
    have ht2 := tendsto_measureReal_pi_avg_gt_zero (gaussianReal θ 1) hg₂_int
      (by rw [hg₂_mean]; exact hc_pos)
    have hsum : Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ gaussianReal θ 1).real
          {w : Fin n → ℝ | c < (n : ℝ)⁻¹ * ∑ i : Fin n, g₁ (w i)} +
        (Measure.pi fun _ : Fin n ↦ gaussianReal θ 1).real
          {w : Fin n → ℝ | c < (n : ℝ)⁻¹ * ∑ i : Fin n, g₂ (w i)}) atTop (𝓝 0) := by
      simpa using ht1.add ht2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ Real.sSup_nonneg
        (by rintro _ ⟨Q, _, rfl⟩; exact measureReal_nonneg)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsingleton : ∀ Q ∈ 𝓜_n n, τ_n n Q = θ →
        (Q : Measure (Fin n → ℝ)) = Measure.pi fun _ : Fin n ↦ gaussianReal θ 1 := by
      rintro Q ⟨ϑ, hϑ⟩ hτ
      have hQ_eq : (Q : Measure (Fin n → ℝ)) = Measure.pi fun _ : Fin n ↦ gaussianReal ϑ 1 := by
        simpa using congr_arg (fun R : ProbabilityMeasure (Fin n → ℝ) ↦
          (R : Measure (Fin n → ℝ))) hϑ.symm
      have hn0 : 0 < n := hn
      have hτ_val : τ_n n Q = ϑ := by
        dsimp only [τ_n]
        simp only [hn0, ↓reduceDIte, hQ_eq]
        have himap := integral_map (μ := Measure.pi fun _ : Fin n ↦ gaussianReal ϑ 1)
          (φ := fun w : Fin n → ℝ ↦ w ⟨0, hn0⟩) (f := fun x : ℝ ↦ x)
          (measurable_pi_apply (⟨0, hn0⟩ : Fin n)).aemeasurable
          (measurable_id (α := ℝ)).aestronglyMeasurable
        rw [← himap, (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal ϑ 1) ⟨0, hn0⟩).map_eq]
        exact integral_id_gaussianReal
      rw [hQ_eq, ← hτ, hτ_val]
    have hset_sub : {w : Fin n → ℝ | prodRelRanking f n w θ ≤ Real.exp (-(n : ℝ) * γ)} ⊆
        {w : Fin n → ℝ | c < (n : ℝ)⁻¹ * ∑ i : Fin n, g₁ (w i)} ∪
        {w : Fin n → ℝ | c < (n : ℝ)⁻¹ * ∑ i : Fin n, g₂ (w i)} := by
      intro w hw
      simp only [mem_ofPred_eq] at hw
      let wbar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, w i
      have hprod_id : ∀ ϑ : ℝ, (∏ i : Fin n, f (w i) ϑ) / (∏ i : Fin n, f (w i) wbar) =
          Real.exp (-(n : ℝ) * (wbar - ϑ) ^ 2 / 2) := fun ϑ ↦ by
        have hmean_zero : ∑ i : Fin n, (w i - wbar) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          dsimp only [wbar]
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
          field_simp [hn_ne]; ring
        have hquad : ∑ i : Fin n, (w i - ϑ) ^ 2 =
            ∑ i : Fin n, (w i - wbar) ^ 2 + (n : ℝ) * (wbar - ϑ) ^ 2 := by
          calc ∑ i : Fin n, (w i - ϑ) ^ 2
              = ∑ i : Fin n, ((w i - wbar) + (wbar - ϑ)) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
            _ = ∑ i : Fin n, ((w i - wbar) ^ 2 + 2 * (wbar - ϑ) * (w i - wbar) +
                  (wbar - ϑ) ^ 2) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
            _ = ∑ i : Fin n, (w i - wbar) ^ 2 +
                  2 * (wbar - ϑ) * ∑ i : Fin n, (w i - wbar) +
                  (n : ℝ) * (wbar - ϑ) ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
                  Finset.card_fin, nsmul_eq_mul]
            _ = ∑ i : Fin n, (w i - wbar) ^ 2 + (n : ℝ) * (wbar - ϑ) ^ 2 := by
                rw [hmean_zero]; ring
        have hsum_log : ∑ i : Fin n, (Real.log (f (w i) ϑ) - Real.log (f (w i) wbar)) =
            -(n : ℝ) * (wbar - ϑ) ^ 2 / 2 := by
          have h1 : ∀ i : Fin n, Real.log (f (w i) ϑ) - Real.log (f (w i) wbar) =
              ((w i - wbar) ^ 2 - (w i - ϑ) ^ 2) / 2 := fun i ↦ by
            rw [hlog_eq (w i) ϑ, hlog_eq (w i) wbar]; ring
          rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← Finset.sum_div, Finset.sum_sub_distrib,
            hquad]
          ring
        rw [← hsum_log, Real.exp_sum, ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [Real.exp_sub, Real.exp_log (hf_pos _ _), Real.exp_log (hf_pos _ _)]
      have hsup_eq : sSup (Set.range fun ϑ : ℝ ↦ ∏ i : Fin n, f (w i) ϑ) =
          ∏ i : Fin n, f (w i) wbar := by
        refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
          (le_csSup ⟨∏ i : Fin n, f (w i) wbar, ?_⟩ (mem_range_self wbar))
        · rintro _ ⟨ϑ, rfl⟩
          have hwbar_pos : 0 < ∏ i : Fin n, f (w i) wbar := Finset.prod_pos fun i _ ↦ hf_pos _ _
          have hle1 : (∏ i : Fin n, f (w i) ϑ) / (∏ i : Fin n, f (w i) wbar) ≤ 1 := by
            rw [hprod_id ϑ, Real.exp_le_one_iff]
            have : 0 ≤ (n : ℝ) * (wbar - ϑ) ^ 2 / 2 := by positivity
            linarith
          exact (div_le_one hwbar_pos).mp hle1
        · rintro _ ⟨ϑ, rfl⟩
          have hwbar_pos : 0 < ∏ i : Fin n, f (w i) wbar := Finset.prod_pos fun i _ ↦ hf_pos _ _
          have hle1 : (∏ i : Fin n, f (w i) ϑ) / (∏ i : Fin n, f (w i) wbar) ≤ 1 := by
            rw [hprod_id ϑ, Real.exp_le_one_iff]
            have : 0 ≤ (n : ℝ) * (wbar - ϑ) ^ 2 / 2 := by positivity
            linarith
          exact (div_le_one hwbar_pos).mp hle1
      have hrank_eq : prodRelRanking f n w θ = Real.exp (-(n : ℝ) * (wbar - θ) ^ 2 / 2) := by
        rw [prodRelRanking_def, hsup_eq, hprod_id θ]
      rw [hrank_eq, Real.exp_le_exp] at hw
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq : 2 * γ ≤ (wbar - θ) ^ 2 := by nlinarith
      have hsq' : (√(2 * γ)) ^ 2 ≤ |wbar - θ| ^ 2 := by
        rw [Real.sq_sqrt (by linarith), sq_abs]; exact hsq
      have habs : √(2 * γ) ≤ |wbar - θ| :=
        le_of_sq_le_sq hsq' (abs_nonneg _)
      have havg₁ : (n : ℝ)⁻¹ * ∑ i : Fin n, g₁ (w i) = wbar - θ := by
        simp only [g₁, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_sub]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        dsimp only [wbar]; field_simp [hn_ne]
      have havg₂ : (n : ℝ)⁻¹ * ∑ i : Fin n, g₂ (w i) = θ - wbar := by
        simp only [g₂, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_sub]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        dsimp only [wbar]; field_simp [hn_ne]
      simp only [mem_union, mem_ofPred_eq, havg₁, havg₂]
      rcases le_abs.mp habs with hpos_d | hneg_d
      · exact Or.inl (by dsimp only [c]; linarith)
      · exact Or.inr (by dsimp only [c]; linarith)
    let Qθ : ProbabilityMeasure (Fin n → ℝ) :=
      ⟨Measure.pi fun _ : Fin n ↦ gaussianReal θ 1, inferInstance⟩
    refine csSup_le ⟨_, ⟨Qθ, ⟨⟨θ, rfl⟩, hτ_eq hn θ⟩, rfl⟩⟩ ?_
    rintro _ ⟨Q, ⟨hQm, hQτ⟩, rfl⟩
    dsimp only
    rw [hsingleton Q hQm hQτ]
    exact (measureReal_mono hset_sub).trans (measureReal_union_le _ _)
  have hbdd : ∀ n : ℕ, 1 ≤ n →
      ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ gaussianReal Θ 1),
        BddAbove (Set.range fun ϑ : ℝ ↦ ∏ i : Fin n, f (z i) ϑ) := fun n _ ↦
    Eventually.of_forall fun z ↦ ⟨((√(2 * Real.pi))⁻¹) ^ n, by
      rintro _ ⟨ϑ, rfl⟩
      have hprod_le :
          ∀ s : Finset (Fin n), ∏ i ∈ s, f (z i) ϑ ≤ ((√(2 * Real.pi))⁻¹) ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          refine mul_le_mul ?_ ih (Finset.prod_nonneg fun i _ ↦ hf_nn (z i) ϑ) (by positivity)
          dsimp only [f]
          rw [gaussianPDFReal_def]
          simp only [NNReal.coe_one, mul_one]
          exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
            (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (z a - ϑ)]))
      simpa using hprod_le Finset.univ⟩
  exact tendsto_prob_functionalIMContour_prodRelRanking_zero (gaussianReal Θ 1) Θ θ f 𝓜_n τ_n
    hf_nn (Eventually.of_forall fun x ↦ hf_pos x Θ)
    (Eventually.of_forall fun x ↦ hf_pos x θ) hbdd hint hneg hG_unif hε

end PointwiseConsistency

end Papers.arxiv_2507_09007

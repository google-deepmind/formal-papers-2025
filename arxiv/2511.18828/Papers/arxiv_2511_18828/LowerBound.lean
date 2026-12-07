module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, "Solving a Research Problem
   in Mathematical Statistics with AI Assistance", arXiv:2511.18828v3,
   https://arxiv.org/abs/2511.18828v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18828.SmoothPerturbations

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Minimax Lower Bounds for Density Estimation under Wasserstein Contamination

Two-hypothesis Kullback–Leibler and Markov minimax lower bounds for pointwise density estimation on
`ℝ^p` under `ℓ_q^r` Wasserstein contaminations (`arXiv:2511.18828`, Sections 2.2 and 3.2),
establishing the unconditional `ℝ≥0∞`-valued minimax lower bounds
`stat_eminimaxRisk_lower_bound` (`n ^ (-2s / (2s + p))`) and
`contam_eminimaxRisk_lower_bound` (`ε ^ (2s / (s + 1 + p / r))`) over all measurable estimators
`{g // Measurable g}`, together with their finite-risk real-valued corollaries.

## Main theorems

* `markov_sq_event_le_epointwiseSquaredRisk`, `two_hypotheses_epointwiseSquaredRisk_lower_bound`,
  `two_hypotheses_eminimaxRisk_lower_bound`: unconditional two-hypothesis `ℝ≥0∞` Markov and
  Bretagnolle–Huber minimax lower-bound reductions over all measurable estimators.
* `klDiv_statAltDensity_le`, `stat_prob_minimax_lower_bound`,
  `stat_epointwiseSquaredRisk_lower_bound`, `stat_eminimaxRisk_lower_bound`,
  `stat_minimaxRisk_lower_bound_of_ne_top`: `n ^ (-2s / (2s + p))` minimax lower-bound branch.
* `contam_box_transport_cost_le`, `contam_prob_minimax_lower_bound`,
  `contam_epointwiseSquaredRisk_lower_bound`, `contam_eminimaxRisk_lower_bound`,
  `contam_minimaxRisk_lower_bound_of_ne_top`: `ε ^ (2s / (s + 1 + p / r))` minimax lower-bound
  branch.
* `stat_eminimaxRisk_lower_bound_of_pos`, `genContam_box_transport_cost_le`,
  `genContam_eminimaxRisk_lower_bound_of_pos`, `holder_stat_eminimaxRisk_lower_bound`,
  `holder_contam_eminimaxRisk_lower_bound`: general-dilation minimax lower bounds covering every
  `M > 0` and the `(s', L')`-Hölder contamination model (`0 < s' ≤ s`, `0 < L'`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_18828

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Two-hypothesis probability and Markov risk reductions -/

private lemma klDiv_pi_fin_const {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    klDiv (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) =
      (n : ℝ≥0∞) * klDiv P Q := by
  induction n with
  | zero =>
    have heq : (Measure.pi fun _ : Fin 0 ↦ P) = Measure.pi fun _ : Fin 0 ↦ Q := by
      ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hsu : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
        simp [hsu]
    simp [heq]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    have hmpP : (Measure.pi fun _ : Fin (n + 1) ↦ P).map e =
        P.prod (Measure.pi fun _ : Fin n ↦ P) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) 0).map_eq
    have hmpQ : (Measure.pi fun _ : Fin (n + 1) ↦ Q).map e =
        Q.prod (Measure.pi fun _ : Fin n ↦ Q) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) 0).map_eq
    have hmpP' : (P.prod (Measure.pi fun _ : Fin n ↦ P)).map e.symm =
        Measure.pi fun _ : Fin (n + 1) ↦ P :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) 0).symm.map_eq
    have hmpQ' : (Q.prod (Measure.pi fun _ : Fin n ↦ Q)).map e.symm =
        Measure.pi fun _ : Fin (n + 1) ↦ Q :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) 0).symm.map_eq
    have hkl : klDiv (Measure.pi fun _ : Fin (n + 1) ↦ P)
        (Measure.pi fun _ : Fin (n + 1) ↦ Q) =
        klDiv (P.prod (Measure.pi fun _ : Fin n ↦ P))
          (Q.prod (Measure.pi fun _ : Fin n ↦ Q)) := by
      refine le_antisymm ?_ ?_
      · rw [← hmpP', ← hmpQ']
        exact klDiv_map_le (P.prod (Measure.pi fun _ : Fin n ↦ P))
          (Q.prod (Measure.pi fun _ : Fin n ↦ Q)) e.symm.measurable
      · rw [← hmpP, ← hmpQ]
        exact klDiv_map_le (Measure.pi fun _ : Fin (n + 1) ↦ P)
          (Measure.pi fun _ : Fin (n + 1) ↦ Q) e.measurable
    rw [hkl, TauCeti.klDiv_prod_prod, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

private lemma two_hypotheses_bretagnolleHuber_le_max {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ δ : ℝ} (hsep : 2 * δ ≤ |θ₀ - θ₁|) (hfin : klDiv P₁ P₀ ≠ ∞)
    (fHat : X → ℝ) (hmeas : MeasurableSet {x | δ ≤ |fHat x - θ₀|}) :
    (1 / 4 : ℝ) * Real.exp (-(klDiv P₁ P₀).toReal) ≤
      max (P₀.real {x | δ ≤ |fHat x - θ₀|}) (P₁.real {x | δ ≤ |fHat x - θ₁|}) := by
  have hsub : {x | δ ≤ |fHat x - θ₀|}ᶜ ⊆ {x | δ ≤ |fHat x - θ₁|} := by
    intro x hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hx ⊢
    have htri : |θ₀ - θ₁| ≤ |fHat x - θ₀| + |fHat x - θ₁| := by
      rw [abs_sub_comm (fHat x) θ₀]
      exact abs_sub_le θ₀ (fHat x) θ₁
    linarith
  have hbh :=
    half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add (μ := P₁) (ν := P₀) hfin hmeas
  have hmono : P₁.real {x | δ ≤ |fHat x - θ₀|}ᶜ ≤ P₁.real {x | δ ≤ |fHat x - θ₁|} :=
    measureReal_mono hsub
  linarith [le_max_left (P₀.real {x | δ ≤ |fHat x - θ₀|}) (P₁.real {x | δ ≤ |fHat x - θ₁|}),
    le_max_right (P₀.real {x | δ ≤ |fHat x - θ₀|}) (P₁.real {x | δ ≤ |fHat x - θ₁|})]

private lemma two_hypotheses_prob_minimax_lower_bound {p n : ℕ} {s L M : ℝ}
    {q : ℝ≥0∞} {r ε : ℝ} (x₀ : EuclideanSpace ℝ (Fin p))
    (pair₀ pair₁ : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ))
    (hpair₀ : IsWassersteinContaminated s L M q r ε pair₀.1 pair₀.2)
    (hpair₁ : IsWassersteinContaminated s L M q r ε pair₁.1 pair₁.2)
    {δ α : ℝ} (hα : 0 ≤ α)
    (hsep : 2 * δ ≤ |pair₀.1 x₀ - pair₁.1 x₀|)
    (hkl : (n : ℝ≥0∞) * klDiv (densityMeasure pair₁.2) (densityMeasure pair₀.2) ≤
      ENNReal.ofReal α) :
    (1 / 4 : ℝ) * Real.exp (-α) ≤
      ⨅ fHat : {g : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ // Measurable g},
        ⨆ pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) //
            IsWassersteinContaminated s L M q r ε pair.1 pair.2},
          (Measure.pi fun _ : Fin n ↦ densityMeasure pair.1.2).real
            {X | δ ≤ |fHat.1 X - pair.1.1 x₀|} := by
  let P₀ := Measure.pi fun _ : Fin n ↦ densityMeasure pair₀.2
  let P₁ := Measure.pi fun _ : Fin n ↦ densityMeasure pair₁.2
  have : IsProbabilityMeasure (densityMeasure pair₀.2) :=
    isProbabilityMeasure_densityMeasure hpair₀.2.2.2.1
  have : IsProbabilityMeasure (densityMeasure pair₁.2) :=
    isProbabilityMeasure_densityMeasure hpair₁.2.2.2.1
  have hkl_pi : klDiv P₁ P₀ ≤ ENNReal.ofReal α := by
    simpa [P₀, P₁, klDiv_pi_fin_const] using hkl
  have hfin : klDiv P₁ P₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_pi
  have htoReal : (klDiv P₁ P₀).toReal ≤ α := by
    simpa [ENNReal.toReal_ofReal hα] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_pi
  have : Nonempty {g : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ // Measurable g} :=
    ⟨⟨fun _ ↦ 0, measurable_const⟩⟩
  refine le_ciInf fun fHat ↦ ?_
  have hbdd : BddAbove (range fun pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) ×
      (EuclideanSpace ℝ (Fin p) → ℝ) // IsWassersteinContaminated s L M q r ε pair.1 pair.2} ↦
      (Measure.pi fun _ : Fin n ↦ densityMeasure pair.1.2).real
        {X | δ ≤ |fHat.1 X - pair.1.1 x₀|}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨pair, rfl⟩
    have : IsProbabilityMeasure (densityMeasure pair.1.2) :=
      isProbabilityMeasure_densityMeasure pair.2.2.2.2.1
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hbh := two_hypotheses_bretagnolleHuber_le_max P₀ P₁ hsep hfin fHat.1
    (measurableSet_le measurable_const (continuous_abs.measurable.comp (fHat.2.sub_const _)))
  have hexp : (1 / 4 : ℝ) * Real.exp (-α) ≤
      max (P₀.real {X | δ ≤ |fHat.1 X - pair₀.1 x₀|})
        (P₁.real {X | δ ≤ |fHat.1 X - pair₁.1 x₀|}) := by
    nlinarith [Real.exp_le_exp.mpr (neg_le_neg htoReal)]
  exact hexp.trans (max_le (le_ciSup hbdd ⟨pair₀, hpair₀⟩) (le_ciSup hbdd ⟨pair₁, hpair₁⟩))

/-- Markov inequality bound: for any measurable estimator `fHat` and density pair `(f, fTilde)`,
`δ ^ 2 * P(δ ≤ |fHat X - f x₀|)` is bounded above by `epointwiseSquaredRisk fHat f fTilde x₀`. -/
theorem markov_sq_event_le_epointwiseSquaredRisk {p n : ℕ}
    {fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ} (hfHat : Measurable fHat)
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ} (hfTilde : IsProbDensity fTilde)
    (x₀ : EuclideanSpace ℝ (Fin p)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ENNReal.ofReal
        (δ ^ 2 *
          (Measure.pi fun _ : Fin n ↦ densityMeasure fTilde).real
            {X | δ ≤ |fHat X - f x₀|}) ≤
      epointwiseSquaredRisk fHat f fTilde x₀ := by
  set P := Measure.pi fun _ : Fin n ↦ densityMeasure fTilde
  have : ∀ _ : Fin n, IsProbabilityMeasure (densityMeasure fTilde) := fun _ ↦
    isProbabilityMeasure_densityMeasure hfTilde
  have hsub : {X | δ ≤ |fHat X - f x₀|} ⊆
      {X | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((fHat X - f x₀) ^ 2)} := fun X hX ↦ by
    simp only [mem_ofPred_eq] at hX ⊢
    exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by rwa [abs_of_nonneg hδ]))
  have hmeas_sq : Measurable (fun X ↦ ENNReal.ofReal ((fHat X - f x₀) ^ 2)) :=
    ((hfHat.sub_const _).pow_const 2).ennreal_ofReal
  rw [ENNReal.ofReal_mul (sq_nonneg δ), measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P _)]
  refine (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans ?_
  rw [epointwiseSquaredRisk_def]
  exact mul_meas_ge_le_lintegral₀ hmeas_sq.aemeasurable (ENNReal.ofReal (δ ^ 2))

private lemma two_hypotheses_epointwiseSquaredRisk_lower_bound_pred {p n : ℕ} (hn : 1 ≤ n)
    {Θ : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) → Prop}
    (hΘ_dens : ∀ pair, Θ pair → IsProbDensity pair.2) (x₀ : EuclideanSpace ℝ (Fin p))
    (pair₀ pair₁ : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ))
    (hpair₀ : Θ pair₀) (hpair₁ : Θ pair₁) {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hsep : 2 * δ ≤ |pair₀.1 x₀ - pair₁.1 x₀|)
    (hkl : (n : ℝ≥0∞) * klDiv (densityMeasure pair₁.2) (densityMeasure pair₀.2) ≤
      ENNReal.ofReal α)
    {fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ} (hfHat : Measurable fHat) :
    ENNReal.ofReal (δ ^ 2 * ((1 / 4 : ℝ) * Real.exp (-α))) ≤
      ⨆ pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) //
          Θ pair},
        epointwiseSquaredRisk fHat pair.1.1 pair.1.2 x₀ := by
  let P₀ := Measure.pi fun _ : Fin n ↦ densityMeasure pair₀.2
  let P₁ := Measure.pi fun _ : Fin n ↦ densityMeasure pair₁.2
  have : IsProbabilityMeasure (densityMeasure pair₀.2) :=
    isProbabilityMeasure_densityMeasure (hΘ_dens pair₀ hpair₀)
  have : IsProbabilityMeasure (densityMeasure pair₁.2) :=
    isProbabilityMeasure_densityMeasure (hΘ_dens pair₁ hpair₁)
  have hkl_coord_fin : klDiv (densityMeasure pair₁.2) (densityMeasure pair₀.2) ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr (by omega))] at hkl
    simp at hkl
  have hfin : klDiv P₁ P₀ ≠ ∞ := by
    dsimp [P₀, P₁]
    rw [klDiv_pi_fin_const]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hkl_coord_fin
  have htoReal : (klDiv P₁ P₀).toReal ≤ α := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    dsimp [P₀, P₁]
    rw [klDiv_pi_fin_const, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hα,
      ← le_div_iff₀' hn'] at hle
    exact (mul_le_mul_of_nonneg_left hle hn'.le).trans_eq (mul_div_cancel₀ α hn'.ne')
  have hbh := two_hypotheses_bretagnolleHuber_le_max P₀ P₁ hsep hfin fHat
    (measurableSet_le measurable_const (continuous_abs.measurable.comp (hfHat.sub_const _)))
  have hexp : (1 / 4 : ℝ) * Real.exp (-α) ≤
      max (P₀.real {X | δ ≤ |fHat X - pair₀.1 x₀|}) (P₁.real {X | δ ≤ |fHat X - pair₁.1 x₀|}) := by
    nlinarith [Real.exp_le_exp.mpr (neg_le_neg htoReal)]
  have hmax : δ ^ 2 * ((1 / 4 : ℝ) * Real.exp (-α)) ≤
      max (δ ^ 2 * P₀.real {X | δ ≤ |fHat X - pair₀.1 x₀|})
        (δ ^ 2 * P₁.real {X | δ ≤ |fHat X - pair₁.1 x₀|}) := by
    rw [← mul_max_of_nonneg _ _ (sq_nonneg δ)]
    exact mul_le_mul_of_nonneg_left hexp (sq_nonneg δ)
  rcases le_max_iff.mp hmax with h0 | h1
  · exact (ENNReal.ofReal_le_ofReal h0).trans
      ((markov_sq_event_le_epointwiseSquaredRisk hfHat (hΘ_dens pair₀ hpair₀) x₀ hδ).trans
        (le_iSup (fun pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) ×
            (EuclideanSpace ℝ (Fin p) → ℝ) // Θ pair} ↦
          epointwiseSquaredRisk fHat pair.1.1 pair.1.2 x₀) ⟨pair₀, hpair₀⟩))
  · exact (ENNReal.ofReal_le_ofReal h1).trans
      ((markov_sq_event_le_epointwiseSquaredRisk hfHat (hΘ_dens pair₁ hpair₁) x₀ hδ).trans
        (le_iSup (fun pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) ×
            (EuclideanSpace ℝ (Fin p) → ℝ) // Θ pair} ↦
          epointwiseSquaredRisk fHat pair.1.1 pair.1.2 x₀) ⟨pair₁, hpair₁⟩))

/-- Two-hypothesis `ℝ≥0∞` worst-case squared-risk lower bound for any measurable estimator `fHat`
with no integrability or boundedness side conditions. -/
theorem two_hypotheses_epointwiseSquaredRisk_lower_bound {p n : ℕ} (hn : 1 ≤ n) {s L M : ℝ}
    {q : ℝ≥0∞} {r ε : ℝ} (x₀ : EuclideanSpace ℝ (Fin p))
    (pair₀ pair₁ : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ))
    (hpair₀ : IsWassersteinContaminated s L M q r ε pair₀.1 pair₀.2)
    (hpair₁ : IsWassersteinContaminated s L M q r ε pair₁.1 pair₁.2)
    {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hsep : 2 * δ ≤ |pair₀.1 x₀ - pair₁.1 x₀|)
    (hkl : (n : ℝ≥0∞) * klDiv (densityMeasure pair₁.2) (densityMeasure pair₀.2) ≤
      ENNReal.ofReal α)
    {fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ} (hfHat : Measurable fHat) :
    ENNReal.ofReal (δ ^ 2 * ((1 / 4 : ℝ) * Real.exp (-α))) ≤
      ⨆ pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) //
          IsWassersteinContaminated s L M q r ε pair.1 pair.2},
        epointwiseSquaredRisk fHat pair.1.1 pair.1.2 x₀ :=
  two_hypotheses_epointwiseSquaredRisk_lower_bound_pred hn (fun _ h ↦ h.2.2.2.1) x₀
    pair₀ pair₁ hpair₀ hpair₁ hδ hα hsep hkl hfHat

/-- Two-hypothesis `ℝ≥0∞` minimax squared-risk lower bound over all measurable estimators
`{g // Measurable g}` without any regularity or nonempty-subtype side conditions. -/
theorem two_hypotheses_eminimaxRisk_lower_bound {p n : ℕ} (hn : 1 ≤ n) {s L M : ℝ}
    {q : ℝ≥0∞} {r ε : ℝ} (x₀ : EuclideanSpace ℝ (Fin p))
    (pair₀ pair₁ : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ))
    (hpair₀ : IsWassersteinContaminated s L M q r ε pair₀.1 pair₀.2)
    (hpair₁ : IsWassersteinContaminated s L M q r ε pair₁.1 pair₁.2)
    {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hsep : 2 * δ ≤ |pair₀.1 x₀ - pair₁.1 x₀|)
    (hkl : (n : ℝ≥0∞) * klDiv (densityMeasure pair₁.2) (densityMeasure pair₀.2) ≤
      ENNReal.ofReal α) :
    ENNReal.ofReal (δ ^ 2 * ((1 / 4 : ℝ) * Real.exp (-α))) ≤
      eminimaxRisk p n s L M q r ε x₀ := by
  rw [eminimaxRisk_def]
  exact le_iInf fun fHat ↦
    two_hypotheses_epointwiseSquaredRisk_lower_bound hn x₀ pair₀ pair₁ hpair₀ hpair₁
      hδ hα hsep hkl fHat.2

/-! ### Two-hypothesis statistical minimax lower bound (`n ^ (-2s / (2s + p))`) -/

/-- Perturbation amplitude `τ_n > 0` for the statistical minimax lower bound branch. -/
@[expose] noncomputable def statPertAmp (p : ℕ) (s L : ℝ) : ℝ :=
  min ((L / 2) / perturbationHolderConst p s) ((lowerBaseMin p s L / 2) / perturbationSupBound p)

lemma statPertAmp_pos {p : ℕ} {s L : ℝ} (hL : 0 < L) : 0 < statPertAmp p s L :=
  lt_min (div_pos (half_pos hL) (perturbationHolderConst_pos p s))
    (div_pos (half_pos (lowerBaseMin_pos p s L)) (perturbationSupBound_pos p))

/-- Bandwidth prefactor `c_n ∈ (0, 1]` ensuring `n * KL(P₁ ‖ P₀) ≤ 1 / 2`. -/
noncomputable def statBandwidthScale (p : ℕ) (s L : ℝ) : ℝ :=
  min 1 ((lowerBaseMin p s L / (2 * statPertAmp p s L ^ 2 *
    max 1 (∫ y : EuclideanSpace ℝ (Fin p), perturbationBump p y ^ 2))) ^ ((2 * s + (p : ℝ))⁻¹))

lemma statBandwidthScale_pos {p : ℕ} {s L : ℝ} (hL : 0 < L) : 0 < statBandwidthScale p s L :=
  lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos (lowerBaseMin_pos p s L)
    (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos (statPertAmp_pos hL)))
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))) _)

lemma statBandwidthScale_le_one (p : ℕ) (s L : ℝ) : statBandwidthScale p s L ≤ 1 := min_le_left _ _

/-- Optimal statistical bandwidth `h_n = c_n * n ^ (-1 / (2s + p))`. -/
@[expose] noncomputable def statBandwidth (p n : ℕ) (s L : ℝ) : ℝ :=
  statBandwidthScale p s L * (n : ℝ) ^ (-((2 * s + (p : ℝ))⁻¹))

lemma statBandwidth_pos {p n : ℕ} (hn : 1 ≤ n) {s L : ℝ} (hL : 0 < L) :
    0 < statBandwidth p n s L :=
  mul_pos (statBandwidthScale_pos hL)
    (Real.rpow_pos_of_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)) _)

lemma statBandwidth_le_one {p n : ℕ} (hn : 1 ≤ n) {s L : ℝ} (hs : 0 < s) :
    statBandwidth p n s L ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (mul_le_mul (statBandwidthScale_le_one p s L)
    (Real.rpow_le_one_of_one_le_of_nonpos hn1
      (neg_nonpos.mpr (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * s + p))))
    (Real.rpow_nonneg (zero_le_one.trans hn1) _) zero_le_one).trans_eq (mul_one _)

/-- Alternative hypothesis density `f₁` for the statistical minimax lower bound branch. -/
@[expose] noncomputable def statAltDensity (p n : ℕ) (s L : ℝ) (x₀ : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  lowerBaseDensity p s L x₀ x +
    localizedPerturbation p s (statPertAmp p s L) (statBandwidth p n s L) x₀ x

/-- Positive prefactor `c₁ > 0` in the statistical rate lower bound `c₁ * n ^ (-2s / (2s + p))`. -/
noncomputable def statRiskConst (p : ℕ) (s L : ℝ) : ℝ :=
  (statPertAmp p s L * statBandwidthScale p s L ^ s / 2) ^ 2 * ((1 / 4 : ℝ) * Real.exp (-(1 / 2)))

lemma statRiskConst_pos {p : ℕ} {s L : ℝ} (hL : 0 < L) : 0 < statRiskConst p s L :=
  mul_pos (sq_pos_of_pos (half_pos (mul_pos (statPertAmp_pos hL)
    (Real.rpow_pos_of_pos (statBandwidthScale_pos hL) _))))
    (mul_pos (by norm_num) (Real.exp_pos _))

lemma lowerBase_and_perturbed_regular {p : ℕ} {s L τ h : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hτ : 0 < τ) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hamp : τ * perturbationSupBound p ≤ lowerBaseMin p s L / 2)
    (hhol : τ * perturbationHolderConst p s ≤ L / 2) (x₀ : EuclideanSpace ℝ (Fin p)) :
    IsProbDensity (lowerBaseDensity p s L x₀) ∧
      IsHolderSmooth s L (lowerBaseDensity p s L x₀) ∧
      IsProbDensity (fun x ↦ lowerBaseDensity p s L x₀ x + localizedPerturbation p s τ h x₀ x) ∧
      IsHolderSmooth s L
        (fun x ↦ lowerBaseDensity p s L x₀ x + localizedPerturbation p s τ h x₀ x) := by
  obtain ⟨_, _, hcd, hlip⟩ := isHolderSmooth_lowerBaseDensity p hs hL x₀
  refine ⟨isProbDensity_lowerBaseDensity p s L x₀, ⟨hs, hL, hcd, fun x y ↦ (hlip x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))⟩,
    isProbDensity_lowerBaseDensity_add_localizedPerturbation hs hτ.le hh0 hh1 hamp x₀, ?_⟩
  convert isHolderSmooth_add (isHolderSmooth_lowerBaseDensity p hs hL x₀)
    (isHolderSmooth_localizedPerturbation hs hτ hh0 hhol x₀) using 1; exact (add_halves L).symm

private lemma two_point_sep_localized {p : ℕ} (hp : 1 ≤ p) {s τ h : ℝ} (hτ : 0 < τ) (hh : 0 < h)
    (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) :
    2 * (τ * h ^ s / 2) ≤ |f₀ x₀ - (f₀ x₀ + localizedPerturbation p s τ h x₀ x₀)| := by
  rw [abs_sub_comm, add_sub_cancel_left, localizedPerturbation_self hp,
    abs_of_pos (mul_pos hτ (Real.rpow_pos_of_pos hh s))]; ring_nf; exact le_rfl

private lemma klDiv_scale_alg {p n : ℕ} (hn : 1 ≤ n) {s τ m : ℝ} (hs : 0 < s) (hτ : 0 < τ)
    (hm : 0 < m) :
    let Iψ := ∫ y : EuclideanSpace ℝ (Fin p), perturbationBump p y ^ 2
    let c := min 1 ((m / (2 * τ ^ 2 * max 1 Iψ)) ^ ((2 * s + (p : ℝ))⁻¹))
    let h := c * (n : ℝ) ^ (-((2 * s + (p : ℝ))⁻¹))
    τ ^ 2 * h ^ (2 * s + (p : ℝ)) * Iψ / m ≤ 1 / (2 * (n : ℝ)) := by
  intro Iψ c h
  have hn' : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  set Mψ := max 1 Iψ
  have hMψ_pos : 0 < Mψ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h2sp : 0 < 2 * s + (p : ℝ) :=
    add_pos_of_pos_of_nonneg (mul_pos zero_lt_two hs) (Nat.cast_nonneg p)
  have hc_pos : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos
    (div_pos hm (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hτ)) hMψ_pos)) _)
  have hc_pow : c ^ (2 * s + (p : ℝ)) ≤ m / (2 * τ ^ 2 * Mψ) := by
    have h1 := Real.rpow_le_rpow hc_pos.le (min_le_right (1 : ℝ) _) h2sp.le
    rwa [← Real.rpow_mul (div_nonneg hm.le (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
      hMψ_pos.le)), inv_mul_cancel₀ h2sp.ne', Real.rpow_one] at h1
  have hh_pow : h ^ (2 * s + (p : ℝ)) = c ^ (2 * s + (p : ℝ)) * (n : ℝ)⁻¹ := by
    dsimp only [h]
    rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hn'.le _),
      ← Real.rpow_mul hn'.le, neg_mul, inv_mul_cancel₀ h2sp.ne', Real.rpow_neg_one]
  rw [hh_pow]
  have hnum : τ ^ 2 * (c ^ (2 * s + (p : ℝ)) * (n : ℝ)⁻¹) * Iψ ≤ (m / 2) * (n : ℝ)⁻¹ :=
    (mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hc_pow (inv_nonneg.mpr hn'.le)) (sq_nonneg _))
        (le_max_right (1 : ℝ) Iψ) (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg hm.le (by positivity))
          (inv_nonneg.mpr hn'.le)))).trans_eq
      (by dsimp only [Mψ]; field_simp [hτ.ne', hMψ_pos.ne'])
  exact (div_le_div_of_nonneg_right hnum hm.le).trans_eq (by field_simp [hm.ne'])

theorem klDiv_statAltDensity_le {p n : ℕ} (hn : 1 ≤ n) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    klDiv (densityMeasure (statAltDensity p n s L x₀))
        (densityMeasure (lowerBaseDensity p s L x₀)) ≤ ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
  have hamp : statPertAmp p s L * perturbationSupBound p ≤ lowerBaseMin p s L / 2 :=
    (le_div_iff₀ (perturbationSupBound_pos p)).mp (min_le_right _ _)
  exact (klDiv_densityMeasure_add_localizedPerturbation_le hs (statPertAmp_pos hL).le
    (statBandwidth_pos hn hL) (statBandwidth_le_one hn hs) hamp x₀).trans
    (ENNReal.ofReal_le_ofReal (klDiv_scale_alg hn hs (statPertAmp_pos hL) (lowerBaseMin_pos p s L)))

theorem isWassersteinContaminated_stat_hypotheses {p n : ℕ} (hn : 1 ≤ n) {s L M r ε : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε : 0 ≤ ε)
    (hM : baseUpperBound p + lowerBaseMin p s L / 2 ≤ M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    IsWassersteinContaminated s L M q r ε
        (lowerBaseDensity p s L x₀) (lowerBaseDensity p s L x₀) ∧
      IsWassersteinContaminated s L M q r ε
        (statAltDensity p n s L x₀) (statAltDensity p n s L x₀) := by
  have hτ : 0 < statPertAmp p s L := statPertAmp_pos hL
  have hamp : statPertAmp p s L * perturbationSupBound p ≤ lowerBaseMin p s L / 2 :=
    (le_div_iff₀ (perturbationSupBound_pos p)).mp (min_le_right _ _)
  obtain ⟨hf₀_dens, hf₀_hol, hf₁_dens, hf₁_hol⟩ := lowerBase_and_perturbed_regular hs hL hτ
    (statBandwidth_pos hn hL) (statBandwidth_le_one hn hs) hamp
    ((le_div_iff₀ (perturbationHolderConst_pos p s)).mp (min_le_left _ _)) x₀
  exact ⟨isWassersteinContaminated_self hr hε hf₀_dens hf₀_hol fun x ↦
      (lowerBaseDensity_le_baseUpperBound p s L x₀ x).trans (by linarith [lowerBaseMin_pos p s L]),
    isWassersteinContaminated_self hr hε hf₁_dens hf₁_hol fun x ↦
      (lowerBaseDensity_add_localizedPerturbation_le hs hτ.le
        (statBandwidth_pos hn hL) (statBandwidth_le_one hn hs) hamp x₀ x).trans hM⟩

private lemma stat_two_hypotheses_data {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {s L : ℝ}
    (hs : 0 < s) (hL : 0 < L) (x₀ : EuclideanSpace ℝ (Fin p)) :
    2 * (statPertAmp p s L * statBandwidth p n s L ^ s / 2) ≤
        |lowerBaseDensity p s L x₀ x₀ - statAltDensity p n s L x₀ x₀| ∧
      (n : ℝ≥0∞) * klDiv (densityMeasure (statAltDensity p n s L x₀))
          (densityMeasure (lowerBaseDensity p s L x₀)) ≤ ENNReal.ofReal (1 / 2) ∧
      (statPertAmp p s L * statBandwidth p n s L ^ s / 2) ^ 2 *
          ((1 / 4 : ℝ) * Real.exp (-(1 / 2))) =
        statRiskConst p s L * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  refine ⟨two_point_sep_localized hp (statPertAmp_pos hL) (statBandwidth_pos hn hL) _ x₀, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (klDiv_statAltDensity_le hn hs hL x₀) bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le]; congr 1; field_simp [hn'.ne']
  · unfold statBandwidth statRiskConst
    rw [Real.mul_rpow (statBandwidthScale_pos hL).le (Real.rpow_nonneg hn'.le _),
      ← Real.rpow_mul hn'.le, div_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2,
      ← Real.rpow_mul hn'.le,
      show -((2 * s + (p : ℝ))⁻¹) * s * (2 : ℕ) = -(2 * s / (2 * s + (p : ℝ))) by norm_num; ring]
    ring

/-- Two-hypothesis error-probability minimax lower bound for the statistical branch
`h_n ~ n ^ (-1 / (2s + p))`. -/
theorem stat_prob_minimax_lower_bound {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {s L M r ε : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε : 0 ≤ ε)
    (hM : baseUpperBound p + lowerBaseMin p s L / 2 ≤ M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    (1 / 4 : ℝ) * Real.exp (-(1 / 2)) ≤
      ⨅ fHat : {g : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ // Measurable g},
        ⨆ pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) //
            IsWassersteinContaminated s L M q r ε pair.1 pair.2},
          (Measure.pi fun _ : Fin n ↦ densityMeasure pair.1.2).real
            {X | statPertAmp p s L * statBandwidth p n s L ^ s / 2 ≤ |fHat.1 X - pair.1.1 x₀|} := by
  have ⟨hθ₀, hθ₁⟩ := isWassersteinContaminated_stat_hypotheses (q := q) hn hs hL hr hε hM x₀
  obtain ⟨hsep, hkl, -⟩ := stat_two_hypotheses_data hp hn hs hL x₀
  exact two_hypotheses_prob_minimax_lower_bound x₀
    (lowerBaseDensity p s L x₀, lowerBaseDensity p s L x₀)
    (statAltDensity p n s L x₀, statAltDensity p n s L x₀) hθ₀ hθ₁ (by norm_num) hsep hkl

/-- Unconditional worst-case `ℝ≥0∞` squared-risk lower bound
`ENNReal.ofReal (statRiskConst p s L * n ^ (-2s / (2s +
  p)))` for any measurable estimator `fHat`. -/
theorem stat_epointwiseSquaredRisk_lower_bound {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L M r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε : 0 ≤ ε)
    (hM : baseUpperBound p + lowerBaseMin p s L / 2 ≤ M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    {fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ} (hfHat : Measurable fHat) :
    ENNReal.ofReal (statRiskConst p s L * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ))))) ≤
      ⨆ pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) //
          IsWassersteinContaminated s L M q r ε pair.1 pair.2},
        epointwiseSquaredRisk fHat pair.1.1 pair.1.2 x₀ := by
  have ⟨hθ₀, hθ₁⟩ := isWassersteinContaminated_stat_hypotheses (q := q) hn hs hL hr hε hM x₀
  obtain ⟨hsep, hkl, hsq⟩ := stat_two_hypotheses_data hp hn hs hL x₀
  rw [← hsq]
  exact two_hypotheses_epointwiseSquaredRisk_lower_bound hn x₀
    (lowerBaseDensity p s L x₀, lowerBaseDensity p s L x₀)
    (statAltDensity p n s L x₀, statAltDensity p n s L x₀) hθ₀ hθ₁
    (div_nonneg (mul_nonneg (statPertAmp_pos hL).le
      (Real.rpow_nonneg (statBandwidth_pos hn hL).le _)) zero_le_two)
    (by norm_num) hsep hkl hfHat

/-- Unconditional minimax `ℝ≥0∞` squared-risk lower bound
`ENNReal.ofReal (statRiskConst p s L * n ^ (-2s / (2s + p))) ≤ eminimaxRisk ...`
over all measurable estimators `{g // Measurable g}`. -/
theorem stat_eminimaxRisk_lower_bound {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {s L M r ε : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε : 0 ≤ ε)
    (hM : baseUpperBound p + lowerBaseMin p s L / 2 ≤ M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ENNReal.ofReal (statRiskConst p s L * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ))))) ≤
      eminimaxRisk p n s L M q r ε x₀ := by
  rw [eminimaxRisk_def]
  exact le_iInf fun fHat ↦
    stat_epointwiseSquaredRisk_lower_bound hp hn hs hL hr hε hM x₀ fHat.2

/-- Real-valued statistical minimax squared-risk lower bound
`statRiskConst p s L * n ^ (-2s / (2s + p)) ≤ minimaxRisk ...`, whenever `eminimaxRisk ≠ ⊤`. -/
theorem stat_minimaxRisk_lower_bound_of_ne_top {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L M r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε : 0 ≤ ε)
    (hM : baseUpperBound p + lowerBaseMin p s L / 2 ≤ M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    (hfin : eminimaxRisk p n s L M q r ε x₀ ≠ ⊤) :
    statRiskConst p s L * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) ≤
      minimaxRisk p n s L M q r ε x₀ := by
  have hnonneg : 0 ≤ statRiskConst p s L * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) :=
    mul_nonneg (statRiskConst_pos hL).le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [minimaxRisk_def, ← ENNReal.toReal_ofReal hnonneg]
  exact ENNReal.toReal_mono hfin (stat_eminimaxRisk_lower_bound hp hn hs hL hr hε hM x₀)

/-! ### Two-hypothesis Wasserstein contamination lower bound (`ε ^ (2s / (s + 1 + p / r))`) -/

/-- Perturbation amplitude `τ_ε > 0` for the Wasserstein contamination lower bound branch. -/
@[expose] noncomputable def contamPertAmp (p : ℕ) (s L : ℝ) : ℝ := statPertAmp p s L

lemma contamPertAmp_pos {p : ℕ} {s L : ℝ} (hL : 0 < L) : 0 < contamPertAmp p s L :=
  statPertAmp_pos hL

/-- Dimensionless `L^r(ℓ_q)` action integral `∫ ‖toLpVec q (perturbationField p y)‖^r dy`. -/
noncomputable def perturbationFieldAction (p : ℕ) (q : ℝ≥0∞) (r : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin p), ‖toLpVec q (perturbationField p y)‖ ^ r

private lemma integrable_perturbationField_norm_rpow (p : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖toLpVec q (perturbationField p y)‖ ^ r)
      volume := by
  have hcont_toLp : Continuous (toLpVec q (p := p)) :=
    (WithLp.linearEquiv q ℝ (Fin p → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearEquiv.continuous
  refine ((hcont_toLp.comp (contDiff_perturbationField p).continuous).norm.rpow_const
    fun _ ↦ Or.inr (zero_lt_one.trans_le hr).le).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_perturbationField p)
      fun y hy ↦ subset_closure (Function.mem_support.mpr fun h0 ↦ by
        have h0' : toLpVec q (perturbationField p y) = 0 := by
          rw [← toLpVec_ofLpVec q 0]; exact congrArg (toLpVec q) h0
        simp [Function.mem_support, h0', (zero_lt_one.trans_le hr).ne'] at hy))

/-- Dynamic-transport prefactor `C_W > 0` bounding `W_{q,r}^r(f₁, f₀) / (τ^r h^{r(s+1)+p})`. -/
noncomputable def contamTransportConst (p : ℕ) (s L : ℝ) (q : ℝ≥0∞) (r : ℝ) : ℝ :=
  (2 : ℝ) ^ (r - 1) / (lowerBaseMin p s L) ^ (r - 1) *
    max 1 (perturbationFieldAction p q r) * (contamPertAmp p s L) ^ r

lemma contamTransportConst_pos {p : ℕ} {s L : ℝ} (hL : 0 < L) (q : ℝ≥0∞)
    (r : ℝ) : 0 < contamTransportConst p s L q r :=
  mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (Real.rpow_pos_of_pos (lowerBaseMin_pos p s L) _))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    (Real.rpow_pos_of_pos (contamPertAmp_pos hL) _)

/-- Bandwidth prefactor `c_ε ∈ (0, 1]` ensuring `W_{q,r}(f₁, f₀) ≤ ε`. -/
noncomputable def contamBandwidthScale (p : ℕ) (s L : ℝ) (q : ℝ≥0∞) (r : ℝ) : ℝ :=
  min 1 ((min 1 ((contamTransportConst p s L q r)⁻¹)) ^ ((s + 1 + (p : ℝ) / r)⁻¹))

lemma contamBandwidthScale_pos {p : ℕ} {s L : ℝ} (hL : 0 < L) (q : ℝ≥0∞)
    (r : ℝ) : 0 < contamBandwidthScale p s L q r :=
  lt_min zero_lt_one (Real.rpow_pos_of_pos
    (lt_min zero_lt_one (inv_pos.mpr (contamTransportConst_pos hL q r))) _)

lemma contamBandwidthScale_le_one (p : ℕ) (s L : ℝ) (q : ℝ≥0∞) (r : ℝ) :
    contamBandwidthScale p s L q r ≤ 1 := min_le_left _ _

/-- Optimal contamination bandwidth `h_ε = c_ε * ε ^ (1 / (s + 1 + p / r))`. -/
@[expose] noncomputable def contamBandwidth (p : ℕ) (s L : ℝ) (q : ℝ≥0∞)
    (r ε : ℝ) : ℝ :=
  contamBandwidthScale p s L q r * ε ^ ((s + 1 + (p : ℝ) / r)⁻¹)

lemma contamBandwidth_pos {p : ℕ} {s L : ℝ} (hL : 0 < L)
    (q : ℝ≥0∞) (r : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < contamBandwidth p s L q r ε :=
  mul_pos (contamBandwidthScale_pos hL q r) (Real.rpow_pos_of_pos hε _)

lemma contamBandwidth_le_one {p : ℕ} {s : ℝ} (hs : 0 < s) (L : ℝ)
    (q : ℝ≥0∞) {r ε : ℝ} (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    contamBandwidth p s L q r ε ≤ 1 := by
  unfold contamBandwidth
  exact (mul_le_mul (contamBandwidthScale_le_one p s L q r)
    (Real.rpow_le_one hε0.le hε1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ s + 1 + p / r)))
    (Real.rpow_nonneg hε0.le _) zero_le_one).trans_eq (mul_one _)

/-- Alternative density `f₁ = f₀ + ∇ · U_ε` for the Wasserstein contamination branch. -/
@[expose] noncomputable def contamAltDensity (p : ℕ) (s L : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  lowerBaseDensity p s L x₀ x +
    localizedPerturbation p s (contamPertAmp p s L) (contamBandwidth p s L q r ε) x₀ x

/-- Rescaled divergence-generating vector field `U_ε` on `x₀ + [-1, 1]^p` for `contamAltDensity`. -/
@[expose] noncomputable def contamAltField (p : ℕ) (s L : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  localizedPerturbationField p s (contamPertAmp p s L) (contamBandwidth p s L q r ε) x₀ x

/-- Positive prefactor `c₂ > 0` in the contamination rate lower bound
`c₂ * ε ^ (2s / (s + 1 + p/r))`. -/
noncomputable def contamRiskConst (p : ℕ) (s L : ℝ) (q : ℝ≥0∞) (r : ℝ) : ℝ :=
  (contamPertAmp p s L * contamBandwidthScale p s L q r ^ s / 2) ^ 2 * (1 / 4 : ℝ)

lemma contamRiskConst_pos {p : ℕ} {s L : ℝ} (hL : 0 < L) (q : ℝ≥0∞) (r : ℝ) :
    0 < contamRiskConst p s L q r :=
  mul_pos (sq_pos_of_pos (half_pos (mul_pos (contamPertAmp_pos hL)
    (Real.rpow_pos_of_pos (contamBandwidthScale_pos hL q r) _)))) (by norm_num)

private lemma box_transport_cost_alg {p : ℕ} {s τ m : ℝ} (hs : 0 < s) (hτ : 0 < τ) (hm : 0 < m)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    let CW := (2 : ℝ) ^ (r - 1) / m ^ (r - 1) * max 1 (perturbationFieldAction p q r) * τ ^ r
    let c := min 1 ((min 1 CW⁻¹) ^ ((s + 1 + (p : ℝ) / r)⁻¹))
    let h := c * ε ^ ((s + 1 + (p : ℝ) / r)⁻¹)
    (2 : ℝ) ^ (r - 1) / m ^ (r - 1) *
        ∫ x : EuclideanSpace ℝ (Fin p),
          ‖toLpVec q (localizedPerturbationField p s τ h x₀ x)‖ ^ r ≤
      ε ^ r := by
  intro CW c h
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  set C₀ := (2 : ℝ) ^ (r - 1) / m ^ (r - 1)
  have hC₀_pos : 0 < C₀ := div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hm _)
  have hCW_pos : 0 < CW :=
    mul_pos (mul_pos hC₀_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
      (Real.rpow_pos_of_pos hτ _)
  have hc0 : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos
    (lt_min zero_lt_one (inv_pos.mpr hCW_pos)) _)
  have hh0 : 0 < h := mul_pos hc0 (Real.rpow_pos_of_pos hε _)
  have hpoint : (fun x : EuclideanSpace ℝ (Fin p) ↦
        ‖toLpVec q (localizedPerturbationField p s τ h x₀ x)‖ ^ r) =
      fun x ↦ (τ * h ^ (s + 1)) ^ r * ‖toLpVec q (perturbationField p (h⁻¹ • (x - x₀)))‖ ^ r :=
    funext fun x ↦ by
      have hcoeff : 0 < τ * h ^ (s + 1) := mul_pos hτ (Real.rpow_pos_of_pos hh0 (s + 1))
      change ‖(τ * h ^ (s + 1)) • toLpVec q (perturbationField p (h⁻¹ • (x - x₀)))‖ ^ r = _
      rw [norm_smul, Real.norm_of_nonneg hcoeff.le, Real.mul_rpow hcoeff.le (norm_nonneg _)]
  rw [hpoint, integral_const_mul_comp_smul_sub (inv_pos.mpr hh0) x₀
    (integrable_perturbationField_norm_rpow p q hr)]
  have hdenom : 0 < s + 1 + (p : ℝ) / r := by positivity
  have hc_pow₁ : c ^ (s + 1 + (p : ℝ) / r) ≤ min 1 CW⁻¹ := by
    have h1 := Real.rpow_le_rpow hc0.le (min_le_right (1 : ℝ) _) hdenom.le
    rwa [← Real.rpow_mul (le_min zero_le_one (inv_nonneg.mpr hCW_pos.le)),
      inv_mul_cancel₀ hdenom.ne', Real.rpow_one] at h1
  have hc_pow_r : c ^ (r * (s + 1) + (p : ℝ)) ≤ CW⁻¹ := by
    rw [show r * (s + 1) + (p : ℝ) = (s + 1 + (p : ℝ) / r) * r by field_simp [hr_pos.ne'],
      Real.rpow_mul hc0.le]
    exact (Real.rpow_le_rpow (Real.rpow_nonneg hc0.le _) hc_pow₁ hr_pos.le).trans
      ((Real.rpow_le_rpow_of_exponent_ge (lt_min zero_lt_one (inv_pos.mpr hCW_pos))
        (min_le_left (1 : ℝ) _) hr).trans ((Real.rpow_one _).le.trans (min_le_right (1 : ℝ) _)))
  have hh_pow : h ^ (r * (s + 1) + (p : ℝ)) = c ^ (r * (s + 1) + (p : ℝ)) * ε ^ r := by
    dsimp only [h]
    rw [Real.mul_rpow hc0.le (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le]
    congr 2; field_simp [hdenom.ne', hr_pos.ne']
  change C₀ * (((τ * h ^ (s + 1)) ^ r * (h⁻¹) ^ (-(p : ℝ))) * perturbationFieldAction p q r) ≤ ε ^ r
  rw [show C₀ * (((τ * h ^ (s + 1)) ^ r * (h⁻¹) ^ (-(p : ℝ))) * perturbationFieldAction p q r) =
      (C₀ * perturbationFieldAction p q r * τ ^ r) * (c ^ (r * (s + 1) + (p : ℝ)) * ε ^ r) by
    rw [Real.mul_rpow hτ.le (Real.rpow_nonneg hh0.le _), ← Real.rpow_mul hh0.le,
      Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le, neg_neg, mul_assoc (τ ^ r),
      ← Real.rpow_add hh0, mul_comm (s + 1) r, hh_pow]; ring]
  exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) _) hC₀_pos.le) (Real.rpow_nonneg hτ.le r))
      (mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg hε.le _))).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc_pow_r (Real.rpow_nonneg hε.le r)) hCW_pos.le)).trans_eq
    (by change CW * (CW⁻¹ * ε ^ r) = ε ^ r
        rw [← mul_assoc, mul_inv_cancel₀ hCW_pos.ne', one_mul])

/-- Dynamic-formulation transportation cost bound on the box `x₀ + [-1, 1]^p`:
`(2 / c_I)^{r-1} ∫ ‖U_ε(x)‖_q^r dx ≤ ε^r`, pairing directly with Benamou–Brenier. -/
theorem contam_box_transport_cost_le {p : ℕ} {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    (2 : ℝ) ^ (r - 1) / (lowerBaseMin p s L) ^ (r - 1) *
        ∫ x : EuclideanSpace ℝ (Fin p), ‖toLpVec q (contamAltField p s L q r ε x₀ x)‖ ^ r ≤
      ε ^ r :=
  box_transport_cost_alg hs (contamPertAmp_pos hL) (lowerBaseMin_pos p s L) q hr hε x₀

theorem isWassersteinContaminated_contam_hypotheses {p : ℕ} {s L M r ε : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : baseUpperBound p ≤ M) {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q (lowerBaseDensity p s L x₀))
      (lpDensityMeasure q (contamAltDensity p s L q r ε x₀)) ≤ ENNReal.ofReal ε) :
    IsWassersteinContaminated s L M q r ε
        (lowerBaseDensity p s L x₀) (lowerBaseDensity p s L x₀) ∧
      IsWassersteinContaminated s L M q r ε
        (contamAltDensity p s L q r ε x₀) (lowerBaseDensity p s L x₀) := by
  obtain ⟨hf₀_dens, hf₀_hol, hf₁_dens, hf₁_hol⟩ := lowerBase_and_perturbed_regular hs hL
    (contamPertAmp_pos hL) (contamBandwidth_pos hL q r hε0)
    (contamBandwidth_le_one hs L q hr hε0 hε1)
    ((le_div_iff₀ (perturbationSupBound_pos p)).mp (min_le_right _ _))
    ((le_div_iff₀ (perturbationHolderConst_pos p s)).mp (min_le_left _ _)) x₀
  have hf₀_bdd : ∀ x, lowerBaseDensity p s L x₀ x ≤ M := fun x ↦
    (lowerBaseDensity_le_baseUpperBound p s L x₀ x).trans hM
  refine ⟨isWassersteinContaminated_self hr hε0.le hf₀_dens hf₀_hol hf₀_bdd,
    hr, hε0.le, hf₁_dens, hf₀_dens, hf₁_hol, hf₀_bdd, ?_⟩
  rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact hW

private lemma contam_two_hypotheses_data {p n : ℕ} (hp : 1 ≤ p) {s L r ε : ℝ}
    (hL : 0 < L) (hε0 : 0 < ε) {q : ℝ≥0∞} (x₀ : EuclideanSpace ℝ (Fin p)) :
    2 * (contamPertAmp p s L * contamBandwidth p s L q r ε ^ s / 2) ≤
        |lowerBaseDensity p s L x₀ x₀ - contamAltDensity p s L q r ε x₀ x₀| ∧
      (n : ℝ≥0∞) * klDiv (densityMeasure (lowerBaseDensity p s L x₀))
          (densityMeasure (lowerBaseDensity p s L x₀)) ≤ ENNReal.ofReal 0 ∧
      (contamPertAmp p s L * contamBandwidth p s L q r ε ^ s / 2) ^ 2 *
          ((1 / 4 : ℝ) * Real.exp (-0)) =
        contamRiskConst p s L q r * ε ^ (2 * s / (s + 1 + (p : ℝ) / r)) := by
  have : IsProbabilityMeasure (densityMeasure (lowerBaseDensity p s L x₀)) :=
    isProbabilityMeasure_densityMeasure (isProbDensity_lowerBaseDensity p s L x₀)
  refine ⟨two_point_sep_localized hp (contamPertAmp_pos hL) (contamBandwidth_pos hL q r hε0) _ x₀,
    by simp, ?_⟩
  unfold contamBandwidth contamRiskConst
  rw [Real.mul_rpow (contamBandwidthScale_pos hL q r).le (Real.rpow_nonneg hε0.le _),
    ← Real.rpow_mul hε0.le, div_pow, mul_pow, mul_pow, ← Real.rpow_natCast (ε ^ _) 2,
    ← Real.rpow_mul hε0.le,
    show (s + 1 + (p : ℝ) / r)⁻¹ * s * (2 : ℕ) = 2 * s / (s + 1 + (p : ℝ) / r) by norm_num; ring,
    neg_zero, Real.exp_zero, mul_one]; ring

/-- Two-hypothesis error-probability minimax lower bound for the contamination branch
`h_ε ~ ε ^ (1 / (s + 1 + p / r))` with `f̃₀ = f̃₁ = f₀` (`klDiv = 0`). -/
theorem contam_prob_minimax_lower_bound {p n : ℕ} (hp : 1 ≤ p) {s L M r ε : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : baseUpperBound p ≤ M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q (lowerBaseDensity p s L x₀))
      (lpDensityMeasure q (contamAltDensity p s L q r ε x₀)) ≤ ENNReal.ofReal ε) :
    (1 / 4 : ℝ) ≤
      ⨅ fHat : {g : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ // Measurable g},
        ⨆ pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) //
            IsWassersteinContaminated s L M q r ε pair.1 pair.2},
          (Measure.pi fun _ : Fin n ↦ densityMeasure pair.1.2).real
            {X | contamPertAmp p s L * contamBandwidth p s L q r ε ^ s / 2 ≤
              |fHat.1 X - pair.1.1 x₀|} := by
  have ⟨hθ₀, hθ₁⟩ := isWassersteinContaminated_contam_hypotheses (q := q) hs hL hr hε0 hε1 hM x₀ hW
  obtain ⟨hsep, hkl, -⟩ := contam_two_hypotheses_data (n := n) (q := q) hp hL hε0 x₀
  simpa only [neg_zero, Real.exp_zero, mul_one] using two_hypotheses_prob_minimax_lower_bound x₀
    (lowerBaseDensity p s L x₀, lowerBaseDensity p s L x₀)
    (contamAltDensity p s L q r ε x₀, lowerBaseDensity p s L x₀) hθ₀ hθ₁ le_rfl hsep hkl

/-- Unconditional worst-case `ℝ≥0∞` squared-risk lower bound
`ENNReal.ofReal (contamRiskConst p s L q r * ε ^ (2s / (s + 1 + p/r)))`
for any measurable estimator `fHat`. -/
theorem contam_epointwiseSquaredRisk_lower_bound {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L M r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : baseUpperBound p ≤ M) {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q (lowerBaseDensity p s L x₀))
      (lpDensityMeasure q (contamAltDensity p s L q r ε x₀)) ≤ ENNReal.ofReal ε)
    {fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ} (hfHat : Measurable fHat) :
    ENNReal.ofReal (contamRiskConst p s L q r * ε ^ (2 * s / (s + 1 + (p : ℝ) / r))) ≤
      ⨆ pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) //
          IsWassersteinContaminated s L M q r ε pair.1 pair.2},
        epointwiseSquaredRisk fHat pair.1.1 pair.1.2 x₀ := by
  have ⟨hθ₀, hθ₁⟩ := isWassersteinContaminated_contam_hypotheses (q := q) hs hL hr hε0 hε1 hM x₀ hW
  obtain ⟨hsep, hkl, hsq⟩ := contam_two_hypotheses_data (n := n) (q := q) hp hL hε0 x₀
  rw [← hsq]
  exact two_hypotheses_epointwiseSquaredRisk_lower_bound hn x₀
    (lowerBaseDensity p s L x₀, lowerBaseDensity p s L x₀)
    (contamAltDensity p s L q r ε x₀, lowerBaseDensity p s L x₀) hθ₀ hθ₁
    (div_nonneg (mul_nonneg (contamPertAmp_pos hL).le
      (Real.rpow_nonneg (contamBandwidth_pos hL q r hε0).le _)) (zero_le_two : (0 : ℝ) ≤ 2))
    le_rfl hsep hkl hfHat

/-- Unconditional minimax `ℝ≥0∞` squared-risk lower bound
`ENNReal.ofReal (contamRiskConst p s L q r * ε ^ (2s / (s + 1 + p/r))) ≤ eminimaxRisk ...`
over all measurable estimators `{g // Measurable g}`. -/
theorem contam_eminimaxRisk_lower_bound {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {s L M r ε : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : baseUpperBound p ≤ M) {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q (lowerBaseDensity p s L x₀))
      (lpDensityMeasure q (contamAltDensity p s L q r ε x₀)) ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (contamRiskConst p s L q r * ε ^ (2 * s / (s + 1 + (p : ℝ) / r))) ≤
      eminimaxRisk p n s L M q r ε x₀ := by
  rw [eminimaxRisk_def]
  exact le_iInf fun fHat ↦
    contam_epointwiseSquaredRisk_lower_bound hp hn hs hL hr hε0 hε1 hM x₀ hW fHat.2

/-- Real-valued contamination minimax squared-risk lower bound
`contamRiskConst p s L q r * ε ^ (2s / (s + 1 + p/r)) ≤ minimaxRisk ...`, whenever
`eminimaxRisk ≠ ⊤`. -/
theorem contam_minimaxRisk_lower_bound_of_ne_top {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L M r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : baseUpperBound p ≤ M) {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q (lowerBaseDensity p s L x₀))
      (lpDensityMeasure q (contamAltDensity p s L q r ε x₀)) ≤ ENNReal.ofReal ε)
    (hfin : eminimaxRisk p n s L M q r ε x₀ ≠ ⊤) :
    contamRiskConst p s L q r * ε ^ (2 * s / (s + 1 + (p : ℝ) / r)) ≤
      minimaxRisk p n s L M q r ε x₀ := by
  have hnonneg : 0 ≤ contamRiskConst p s L q r * ε ^ (2 * s / (s + 1 + (p : ℝ) / r)) :=
    mul_nonneg (contamRiskConst_pos hL q r).le (Real.rpow_nonneg hε0.le _)
  rw [minimaxRisk_def, ← ENNReal.toReal_ofReal hnonneg]
  exact ENNReal.toReal_mono hfin (contam_eminimaxRisk_lower_bound hp hn hs hL hr hε0 hε1 hM x₀ hW)

/-! ### General-dilation lower bounds (arbitrary `M > 0` and `(s', L')`-Hölder class) -/

/-- Two-hypothesis `ℝ≥0∞` minimax squared-risk lower bound for the `(s', L')`-Hölder
contamination model over all measurable estimators `{g // Measurable g}`. -/
theorem two_hypotheses_holderEminimaxRisk_lower_bound {p n : ℕ} (hn : 1 ≤ n) {s L s' L' : ℝ}
    {q : ℝ≥0∞} {r ε : ℝ} (x₀ : EuclideanSpace ℝ (Fin p))
    (pair₀ pair₁ : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ))
    (hpair₀ : IsHolderWassersteinContaminated s L s' L' q r ε pair₀.1 pair₀.2)
    (hpair₁ : IsHolderWassersteinContaminated s L s' L' q r ε pair₁.1 pair₁.2)
    {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hsep : 2 * δ ≤ |pair₀.1 x₀ - pair₁.1 x₀|)
    (hkl : (n : ℝ≥0∞) * klDiv (densityMeasure pair₁.2) (densityMeasure pair₀.2) ≤
      ENNReal.ofReal α) :
    ENNReal.ofReal (δ ^ 2 * ((1 / 4 : ℝ) * Real.exp (-α))) ≤
      holderEminimaxRisk p n s L s' L' q r ε x₀ := by
  rw [holderEminimaxRisk_def]
  exact le_iInf fun fHat ↦
    two_hypotheses_epointwiseSquaredRisk_lower_bound_pred hn (fun _ h ↦ h.2.2.2.1) x₀
      pair₀ pair₁ hpair₀ hpair₁ hδ hα hsep hkl fHat.2

lemma dilatedBase_and_perturbed_regular {p : ℕ} {s L τ h₀ h : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hτ : 0 < τ) (hh₀ : lowerBaseScale p s L ≤ h₀) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hamp : τ * perturbationSupBound p ≤ dilatedBaseMin p h₀ / 2)
    (hhol : τ * perturbationHolderConst p s ≤ L / 2) (x₀ : EuclideanSpace ℝ (Fin p)) :
    IsProbDensity (dilatedBaseDensity p h₀ x₀) ∧
      IsHolderSmooth s L (dilatedBaseDensity p h₀ x₀) ∧
      IsProbDensity
        (fun x ↦ dilatedBaseDensity p h₀ x₀ x + localizedPerturbation p s τ h x₀ x) ∧
      IsHolderSmooth s L
        (fun x ↦ dilatedBaseDensity p h₀ x₀ x + localizedPerturbation p s τ h x₀ x) := by
  have hh₀1 : 1 ≤ h₀ := (one_le_lowerBaseScale p s L).trans hh₀
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le zero_lt_one hh₀1
  obtain ⟨_, _, hcd, hlip⟩ := isHolderSmooth_dilatedBaseDensity p hs hL hh₀ x₀
  refine ⟨isProbDensity_dilatedBaseDensity p hh₀_pos x₀, ⟨hs, hL, hcd, fun x y ↦ (hlip x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))⟩,
    isProbDensity_dilatedBaseDensity_add_localizedPerturbation hs hτ.le hh₀1 hh0 hh1 hamp x₀, ?_⟩
  convert isHolderSmooth_add (isHolderSmooth_dilatedBaseDensity p hs hL hh₀ x₀)
    (isHolderSmooth_localizedPerturbation hs hτ hh0 hhol x₀) using 1; exact (add_halves L).symm

/-- Spatial dilation `h₀ ≥ 1` making `dilatedBaseDensity p h₀ x₀` `(s, L / 2)`-Hölder smooth and
uniformly bounded above by `M / 2` for every `M > 0`. -/
@[expose] noncomputable def genScale (p : ℕ) (s L M : ℝ) : ℝ :=
  max (lowerBaseScale p s L) ((2 * baseUpperBound p / M) ^ ((p : ℝ)⁻¹))
lemma lowerBaseScale_le_genScale (p : ℕ) (s L M : ℝ) :
    lowerBaseScale p s L ≤ genScale p s L M := le_max_left _ _
lemma bound_le_genScale (p : ℕ) (s L M : ℝ) :
    (2 * baseUpperBound p / M) ^ ((p : ℝ)⁻¹) ≤ genScale p s L M := le_max_right _ _
lemma one_le_genScale (p : ℕ) (s L M : ℝ) : 1 ≤ genScale p s L M :=
  (one_le_lowerBaseScale p s L).trans (lowerBaseScale_le_genScale p s L M)
lemma genScale_pos (p : ℕ) (s L M : ℝ) : 0 < genScale p s L M :=
  lt_of_lt_of_le zero_lt_one (one_le_genScale p s L M)

/-- Spatial dilation `h₀ ≥ 1` making `dilatedBaseDensity p h₀ x₀` simultaneously `(s, L / 2)`-
and `(s', L' / 2)`-Hölder smooth. -/
@[expose] noncomputable def holderScale (p : ℕ) (s L s' L' : ℝ) : ℝ :=
  max (lowerBaseScale p s L) (lowerBaseScale p s' L')
lemma lowerBaseScale_le_holderScale_left (p : ℕ) (s L s' L' : ℝ) :
    lowerBaseScale p s L ≤ holderScale p s L s' L' := le_max_left _ _
lemma lowerBaseScale_le_holderScale_right (p : ℕ) (s L s' L' : ℝ) :
    lowerBaseScale p s' L' ≤ holderScale p s L s' L' := le_max_right _ _
lemma one_le_holderScale (p : ℕ) (s L s' L' : ℝ) : 1 ≤ holderScale p s L s' L' :=
  (one_le_lowerBaseScale p s L).trans (lowerBaseScale_le_holderScale_left p s L s' L')
lemma holderScale_pos (p : ℕ) (s L s' L' : ℝ) : 0 < holderScale p s L s' L' :=
  lt_of_lt_of_le zero_lt_one (one_le_holderScale p s L s' L')

/-! #### General-dilation statistical branch -/

/-- Bandwidth prefactor `c_n ∈ (0, 1]` for general base dilation `h₀` and amplitude `τ`. -/
noncomputable def genStatBandwidthScale (p : ℕ) (s h₀ τ : ℝ) : ℝ :=
  min 1 ((dilatedBaseMin p h₀ / (2 * τ ^ 2 *
    max 1 (∫ y : EuclideanSpace ℝ (Fin p), perturbationBump p y ^ 2))) ^ ((2 * s + (p : ℝ))⁻¹))
lemma genStatBandwidthScale_pos {p : ℕ} {s h₀ τ : ℝ} (hh₀ : 0 < h₀) (hτ : 0 < τ) :
    0 < genStatBandwidthScale p s h₀ τ :=
  lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos (dilatedBaseMin_pos p hh₀)
    (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hτ))
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))) _)
lemma genStatBandwidthScale_le_one (p : ℕ) (s h₀ τ : ℝ) :
    genStatBandwidthScale p s h₀ τ ≤ 1 := min_le_left _ _

/-- Optimal statistical bandwidth `h_n = c_n * n ^ (-1 / (2s + p))` for general `(h₀, τ)`. -/
@[expose] noncomputable def genStatBandwidth (p n : ℕ) (s h₀ τ : ℝ) : ℝ :=
  genStatBandwidthScale p s h₀ τ * (n : ℝ) ^ (-((2 * s + (p : ℝ))⁻¹))
lemma genStatBandwidth_pos {p n : ℕ} (hn : 1 ≤ n) {s h₀ τ : ℝ} (hh₀ : 0 < h₀) (hτ : 0 < τ) :
    0 < genStatBandwidth p n s h₀ τ :=
  mul_pos (genStatBandwidthScale_pos hh₀ hτ)
    (Real.rpow_pos_of_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)) _)
lemma genStatBandwidth_le_one {p n : ℕ} (hn : 1 ≤ n) {s h₀ τ : ℝ} (hs : 0 < s) :
    genStatBandwidth p n s h₀ τ ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (mul_le_mul (genStatBandwidthScale_le_one p s h₀ τ)
    (Real.rpow_le_one_of_one_le_of_nonpos hn1
      (neg_nonpos.mpr (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * s + p))))
    (Real.rpow_nonneg (zero_le_one.trans hn1) _) zero_le_one).trans_eq (mul_one _)

/-- Positive prefactor in the general-dilation statistical lower bound for `(h₀, τ)`. -/
noncomputable def genStatRiskConstOf (p : ℕ) (s h₀ τ : ℝ) : ℝ :=
  (τ * genStatBandwidthScale p s h₀ τ ^ s / 2) ^ 2 * ((1 / 4 : ℝ) * Real.exp (-(1 / 2)))
lemma genStatRiskConstOf_pos {p : ℕ} {s h₀ τ : ℝ} (hh₀ : 0 < h₀) (hτ : 0 < τ) :
    0 < genStatRiskConstOf p s h₀ τ :=
  mul_pos (sq_pos_of_pos (half_pos (mul_pos hτ
    (Real.rpow_pos_of_pos (genStatBandwidthScale_pos hh₀ hτ) _))))
    (mul_pos (by norm_num) (Real.exp_pos _))

private lemma klDiv_genStatAlt_le {p n : ℕ} (hn : 1 ≤ n) {s h₀ τ : ℝ} (hs : 0 < s)
    (hh₀ : 1 ≤ h₀) (hτ : 0 < τ) (hamp : τ * perturbationSupBound p ≤ dilatedBaseMin p h₀ / 2)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    klDiv (densityMeasure (fun x ↦ dilatedBaseDensity p h₀ x₀ x +
          localizedPerturbation p s τ (genStatBandwidth p n s h₀ τ) x₀ x))
        (densityMeasure (dilatedBaseDensity p h₀ x₀)) ≤ ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le zero_lt_one hh₀
  exact (klDiv_densityMeasure_dilatedBase_add_localizedPerturbation_le hs hτ.le hh₀
    (genStatBandwidth_pos hn hh₀_pos hτ) (genStatBandwidth_le_one hn hs) hamp x₀).trans
    (ENNReal.ofReal_le_ofReal (klDiv_scale_alg hn hs hτ (dilatedBaseMin_pos p hh₀_pos)))

private lemma genStat_two_hypotheses_data {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {s h₀ τ : ℝ}
    (hs : 0 < s) (hh₀ : 1 ≤ h₀) (hτ : 0 < τ)
    (hamp : τ * perturbationSupBound p ≤ dilatedBaseMin p h₀ / 2)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    2 * (τ * genStatBandwidth p n s h₀ τ ^ s / 2) ≤
        |dilatedBaseDensity p h₀ x₀ x₀ - (dilatedBaseDensity p h₀ x₀ x₀ +
          localizedPerturbation p s τ (genStatBandwidth p n s h₀ τ) x₀ x₀)| ∧
      (n : ℝ≥0∞) * klDiv (densityMeasure (fun x ↦ dilatedBaseDensity p h₀ x₀ x +
            localizedPerturbation p s τ (genStatBandwidth p n s h₀ τ) x₀ x))
          (densityMeasure (dilatedBaseDensity p h₀ x₀)) ≤ ENNReal.ofReal (1 / 2) ∧
      (τ * genStatBandwidth p n s h₀ τ ^ s / 2) ^ 2 * ((1 / 4 : ℝ) * Real.exp (-(1 / 2))) =
        genStatRiskConstOf p s h₀ τ * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le zero_lt_one hh₀
  refine ⟨two_point_sep_localized hp hτ (genStatBandwidth_pos hn hh₀_pos hτ) _ x₀, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left
      (klDiv_genStatAlt_le hn hs hh₀ hτ hamp x₀) bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le]; congr 1; field_simp [hn'.ne']
  · unfold genStatBandwidth genStatRiskConstOf
    rw [Real.mul_rpow (genStatBandwidthScale_pos hh₀_pos hτ).le (Real.rpow_nonneg hn'.le _),
      ← Real.rpow_mul hn'.le, div_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2,
      ← Real.rpow_mul hn'.le,
      show -((2 * s + (p : ℝ))⁻¹) * s * (2 : ℕ) = -(2 * s / (2 * s + (p : ℝ))) by norm_num; ring]
    ring

/-- Perturbation amplitude `τ_n > 0` for the arbitrary-`M > 0` statistical lower bound branch. -/
@[expose] noncomputable def statGenPertAmp (p : ℕ) (s L M : ℝ) : ℝ :=
  min ((L / 2) / perturbationHolderConst p s)
    ((dilatedBaseMin p (genScale p s L M) / 2) / perturbationSupBound p)
lemma statGenPertAmp_pos {p : ℕ} {s L M : ℝ} (hL : 0 < L) : 0 < statGenPertAmp p s L M :=
  lt_min (div_pos (half_pos hL) (perturbationHolderConst_pos p s))
    (div_pos (half_pos (dilatedBaseMin_pos p (genScale_pos p s L M))) (perturbationSupBound_pos p))

/-- Positive prefactor in the arbitrary-`M > 0` statistical minimax lower bound. -/
noncomputable def genStatRiskConst (p : ℕ) (s L M : ℝ) : ℝ :=
  genStatRiskConstOf p s (genScale p s L M) (statGenPertAmp p s L M)
lemma genStatRiskConst_pos {p : ℕ} {s L M : ℝ} (hL : 0 < L) : 0 < genStatRiskConst p s L M :=
  genStatRiskConstOf_pos (genScale_pos p s L M) (statGenPertAmp_pos hL)

/-- Unconditional minimax `ℝ≥0∞` statistical lower bound for every density envelope `M > 0`. -/
theorem stat_eminimaxRisk_lower_bound_of_pos {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L M r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε : 0 ≤ ε) (hM : 0 < M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ENNReal.ofReal (genStatRiskConst p s L M * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ))))) ≤
      eminimaxRisk p n s L M q r ε x₀ := by
  set h₀ := genScale p s L M; set τ := statGenPertAmp p s L M
  set h := genStatBandwidth p n s h₀ τ
  have hh₀1 : 1 ≤ h₀ := one_le_genScale p s L M; have hh₀_pos : 0 < h₀ := genScale_pos p s L M
  have hτ : 0 < τ := statGenPertAmp_pos hL
  have hh0 : 0 < h := genStatBandwidth_pos hn hh₀_pos hτ
  have hh1 : h ≤ 1 := genStatBandwidth_le_one hn hs
  have hamp : τ * perturbationSupBound p ≤ dilatedBaseMin p h₀ / 2 :=
    (le_div_iff₀ (perturbationSupBound_pos p)).mp (min_le_right _ _)
  have hhol : τ * perturbationHolderConst p s ≤ L / 2 :=
    (le_div_iff₀ (perturbationHolderConst_pos p s)).mp (min_le_left _ _)
  obtain ⟨hf₀_dens, hf₀_hol, hf₁_dens, hf₁_hol⟩ := dilatedBase_and_perturbed_regular hs hL hτ
    (lowerBaseScale_le_genScale p s L M) hh0 hh1 hamp hhol x₀
  have hθ₀ : IsWassersteinContaminated s L M q r ε
      (dilatedBaseDensity p h₀ x₀) (dilatedBaseDensity p h₀ x₀) :=
    isWassersteinContaminated_self hr hε hf₀_dens hf₀_hol fun x ↦
      (dilatedBaseDensity_le_of_le p hp hM (bound_le_genScale p s L M) x₀ x).trans (by linarith)
  have hθ₁ : IsWassersteinContaminated s L M q r ε
      (fun x ↦ dilatedBaseDensity p h₀ x₀ x + localizedPerturbation p s τ h x₀ x)
      (fun x ↦ dilatedBaseDensity p h₀ x₀ x + localizedPerturbation p s τ h x₀ x) :=
    isWassersteinContaminated_self hr hε hf₁_dens hf₁_hol fun x ↦
      dilatedBaseDensity_add_localizedPerturbation_le hp hs hτ.le hM
        (bound_le_genScale p s L M) hh0 hh1 hamp x₀ x
  obtain ⟨hsep, hkl, hsq⟩ := genStat_two_hypotheses_data hp hn hs hh₀1 hτ hamp x₀
  change ENNReal.ofReal (genStatRiskConstOf p s h₀ τ * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ))))) ≤ _
  rw [← hsq]
  exact two_hypotheses_eminimaxRisk_lower_bound hn x₀
    (dilatedBaseDensity p h₀ x₀, dilatedBaseDensity p h₀ x₀)
    (fun x ↦ dilatedBaseDensity p h₀ x₀ x + localizedPerturbation p s τ h x₀ x,
      fun x ↦ dilatedBaseDensity p h₀ x₀ x + localizedPerturbation p s τ h x₀ x)
    hθ₀ hθ₁ (div_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg hh0.le _)) zero_le_two)
    (by norm_num) hsep hkl

/-- Real-valued statistical minimax lower bound for every `M > 0`, whenever `eminimaxRisk ≠ ⊤`. -/
theorem stat_minimaxRisk_lower_bound_of_pos_of_ne_top {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L M r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε : 0 ≤ ε) (hM : 0 < M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    (hfin : eminimaxRisk p n s L M q r ε x₀ ≠ ⊤) :
    genStatRiskConst p s L M * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) ≤
      minimaxRisk p n s L M q r ε x₀ := by
  have hnn : 0 ≤ genStatRiskConst p s L M * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) :=
    mul_nonneg (genStatRiskConst_pos hL).le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [minimaxRisk_def, ← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono hfin (stat_eminimaxRisk_lower_bound_of_pos hp hn hs hL hr hε hM x₀)

/-- Perturbation amplitude `τ_n > 0` for the `(s', L')`-Hölder statistical lower bound branch. -/
@[expose] noncomputable def holderStatPertAmp (p : ℕ) (s L s' L' : ℝ) : ℝ :=
  min (min ((L / 2) / perturbationHolderConst p s) ((L' / 2) / perturbationHolderConst p s'))
    ((dilatedBaseMin p (holderScale p s L s' L') / 2) / perturbationSupBound p)
lemma holderStatPertAmp_pos {p : ℕ} {s L s' L' : ℝ} (hL : 0 < L) (hL' : 0 < L') :
    0 < holderStatPertAmp p s L s' L' :=
  lt_min (lt_min (div_pos (half_pos hL) (perturbationHolderConst_pos p s))
      (div_pos (half_pos hL') (perturbationHolderConst_pos p s')))
    (div_pos (half_pos (dilatedBaseMin_pos p (holderScale_pos p s L s' L')))
      (perturbationSupBound_pos p))

/-- Positive prefactor in the `(s', L')`-Hölder statistical minimax lower bound. -/
noncomputable def holderStatRiskConst (p : ℕ) (s L s' L' : ℝ) : ℝ :=
  genStatRiskConstOf p s (holderScale p s L s' L') (holderStatPertAmp p s L s' L')
lemma holderStatRiskConst_pos {p : ℕ} {s L s' L' : ℝ} (hL : 0 < L) (hL' : 0 < L') :
    0 < holderStatRiskConst p s L s' L' :=
  genStatRiskConstOf_pos (holderScale_pos p s L s' L') (holderStatPertAmp_pos hL hL')

/-- Unconditional minimax `ℝ≥0∞` statistical lower bound for the `(s', L')`-Hölder contamination
model (`0 < s' ≤ s`, `0 < L'`). -/
theorem holder_stat_eminimaxRisk_lower_bound {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L s' L' r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hs'0 : 0 < s') (hs' : s' ≤ s)
    (hL' : 0 < L') (hr : 1 ≤ r) (hε : 0 ≤ ε) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    ENNReal.ofReal
        (holderStatRiskConst p s L s' L' * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ))))) ≤
      holderEminimaxRisk p n s L s' L' q r ε x₀ := by
  set h₀ := holderScale p s L s' L'; set τ := holderStatPertAmp p s L s' L'
  set h := genStatBandwidth p n s h₀ τ
  have hh₀1 : 1 ≤ h₀ := one_le_holderScale p s L s' L'
  have hh₀_pos : 0 < h₀ := holderScale_pos p s L s' L'
  have hτ : 0 < τ := holderStatPertAmp_pos hL hL'
  have hh0 : 0 < h := genStatBandwidth_pos hn hh₀_pos hτ
  have hh1 : h ≤ 1 := genStatBandwidth_le_one hn hs
  have hamp : τ * perturbationSupBound p ≤ dilatedBaseMin p h₀ / 2 :=
    (le_div_iff₀ (perturbationSupBound_pos p)).mp (min_le_right _ _)
  have hhol : τ * perturbationHolderConst p s ≤ L / 2 :=
    (le_div_iff₀ (perturbationHolderConst_pos p s)).mp ((min_le_left _ _).trans (min_le_left _ _))
  have hhol' : τ * perturbationHolderConst p s' ≤ L' / 2 :=
    (le_div_iff₀ (perturbationHolderConst_pos p s')).mp
      ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hf₀_dens, hf₀_hol, hf₁_dens, hf₁_hol⟩ := dilatedBase_and_perturbed_regular hs hL hτ
    (lowerBaseScale_le_holderScale_left p s L s' L') hh0 hh1 hamp hhol x₀
  have hf₀_hol'_half := isHolderSmooth_dilatedBaseDensity p hs'0 hL'
    (lowerBaseScale_le_holderScale_right p s L s' L') x₀
  have hf₀_hol' : IsHolderSmooth s' L' (dilatedBaseDensity p h₀ x₀) := by
    obtain ⟨_, _, hcd', hlip'⟩ := hf₀_hol'_half
    exact ⟨hs'0, hL', hcd', fun x y ↦ (hlip' x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have hf₁_hol' : IsHolderSmooth s' L'
      (fun x ↦ dilatedBaseDensity p h₀ x₀ x + localizedPerturbation p s τ h x₀ x) := by
    convert isHolderSmooth_add hf₀_hol'_half
      (isHolderSmooth_localizedPerturbation_of_le hs'0 hs' hτ hh0 hh1 hhol' x₀) using 1
    exact (add_halves L').symm
  have hθ₀ := isHolderWassersteinContaminated_self (q := q) hr hε hf₀_dens hf₀_hol hf₀_hol'
  have hθ₁ := isHolderWassersteinContaminated_self (q := q) hr hε hf₁_dens hf₁_hol hf₁_hol'
  obtain ⟨hsep, hkl, hsq⟩ := genStat_two_hypotheses_data hp hn hs hh₀1 hτ hamp x₀
  change ENNReal.ofReal
    (genStatRiskConstOf p s h₀ τ * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ))))) ≤ _
  rw [← hsq]
  exact two_hypotheses_holderEminimaxRisk_lower_bound hn x₀
    (dilatedBaseDensity p h₀ x₀, dilatedBaseDensity p h₀ x₀)
    (fun x ↦ dilatedBaseDensity p h₀ x₀ x + localizedPerturbation p s τ h x₀ x,
      fun x ↦ dilatedBaseDensity p h₀ x₀ x + localizedPerturbation p s τ h x₀ x)
    hθ₀ hθ₁ (div_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg hh0.le _)) zero_le_two)
    (by norm_num) hsep hkl

/-- Real-valued statistical minimax lower bound for the `(s', L')`-Hölder contamination model,
whenever `holderEminimaxRisk ≠ ⊤`. -/
theorem holder_stat_minimaxRisk_lower_bound_of_ne_top {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L s' L' r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hs'0 : 0 < s') (hs' : s' ≤ s)
    (hL' : 0 < L') (hr : 1 ≤ r) (hε : 0 ≤ ε) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (x₀ : EuclideanSpace ℝ (Fin p))
    (hfin : holderEminimaxRisk p n s L s' L' q r ε x₀ ≠ ⊤) :
    holderStatRiskConst p s L s' L' * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) ≤
      holderMinimaxRisk p n s L s' L' q r ε x₀ := by
  have hnn : 0 ≤ holderStatRiskConst p s L s' L' * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) :=
    mul_nonneg (holderStatRiskConst_pos hL hL').le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [holderMinimaxRisk_def, ← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono hfin
    (holder_stat_eminimaxRisk_lower_bound hp hn hs hL hs'0 hs' hL' hr hε x₀)

/-! #### General-dilation contamination branch (`h₀ ≥ 1`) -/

/-- Perturbation amplitude `τ_ε > 0` for the general-dilation contamination lower bound branch. -/
@[expose] noncomputable def genContamPertAmp (p : ℕ) (s L h₀ : ℝ) : ℝ :=
  min ((L / 2) / perturbationHolderConst p s)
    ((dilatedBaseMin p h₀ / 2) / perturbationSupBound p)
lemma genContamPertAmp_pos {p : ℕ} {s L h₀ : ℝ} (hL : 0 < L) (hh₀ : 0 < h₀) :
    0 < genContamPertAmp p s L h₀ :=
  lt_min (div_pos (half_pos hL) (perturbationHolderConst_pos p s))
    (div_pos (half_pos (dilatedBaseMin_pos p hh₀)) (perturbationSupBound_pos p))

/-- Dynamic-transport prefactor for general base dilation `h₀`. -/
noncomputable def genContamTransportConst (p : ℕ) (s L h₀ : ℝ) (q : ℝ≥0∞) (r : ℝ) : ℝ :=
  (2 : ℝ) ^ (r - 1) / (dilatedBaseMin p h₀) ^ (r - 1) *
    max 1 (perturbationFieldAction p q r) * (genContamPertAmp p s L h₀) ^ r
lemma genContamTransportConst_pos {p : ℕ} {s L h₀ : ℝ} (hL : 0 < L) (hh₀ : 0 < h₀)
    (q : ℝ≥0∞) (r : ℝ) : 0 < genContamTransportConst p s L h₀ q r :=
  mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (Real.rpow_pos_of_pos (dilatedBaseMin_pos p hh₀) _))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    (Real.rpow_pos_of_pos (genContamPertAmp_pos hL hh₀) _)

/-- Bandwidth prefactor `c_ε ∈ (0, 1]` for general base dilation `h₀`. -/
noncomputable def genContamBandwidthScale (p : ℕ) (s L h₀ : ℝ) (q : ℝ≥0∞) (r : ℝ) : ℝ :=
  min 1 ((min 1 ((genContamTransportConst p s L h₀ q r)⁻¹)) ^ ((s + 1 + (p : ℝ) / r)⁻¹))
lemma genContamBandwidthScale_pos {p : ℕ} {s L h₀ : ℝ} (hL : 0 < L) (hh₀ : 0 < h₀)
    (q : ℝ≥0∞) (r : ℝ) : 0 < genContamBandwidthScale p s L h₀ q r :=
  lt_min zero_lt_one (Real.rpow_pos_of_pos
    (lt_min zero_lt_one (inv_pos.mpr (genContamTransportConst_pos hL hh₀ q r))) _)
lemma genContamBandwidthScale_le_one (p : ℕ) (s L h₀ : ℝ) (q : ℝ≥0∞) (r : ℝ) :
    genContamBandwidthScale p s L h₀ q r ≤ 1 := min_le_left _ _

/-- Optimal contamination bandwidth `h_ε = c_ε * ε ^ (1 / (s + 1 + p / r))` at scale `h₀`. -/
@[expose] noncomputable def genContamBandwidth (p : ℕ) (s L h₀ : ℝ) (q : ℝ≥0∞)
    (r ε : ℝ) : ℝ :=
  genContamBandwidthScale p s L h₀ q r * ε ^ ((s + 1 + (p : ℝ) / r)⁻¹)
lemma genContamBandwidth_pos {p : ℕ} {s L h₀ : ℝ} (hL : 0 < L) (hh₀ : 0 < h₀)
    (q : ℝ≥0∞) (r : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < genContamBandwidth p s L h₀ q r ε :=
  mul_pos (genContamBandwidthScale_pos hL hh₀ q r) (Real.rpow_pos_of_pos hε _)
lemma genContamBandwidth_le_one {p : ℕ} {s : ℝ} (hs : 0 < s) (L h₀ : ℝ)
    (q : ℝ≥0∞) {r ε : ℝ} (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    genContamBandwidth p s L h₀ q r ε ≤ 1 := by
  unfold genContamBandwidth
  exact (mul_le_mul (genContamBandwidthScale_le_one p s L h₀ q r)
    (Real.rpow_le_one hε0.le hε1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ s + 1 + p / r)))
    (Real.rpow_nonneg hε0.le _) zero_le_one).trans_eq (mul_one _)

/-- Alternative density `f₁ = f₀ + ∇ · U_ε` at base scale `h₀` for the contamination branch. -/
@[expose] noncomputable def genContamAltDensity (p : ℕ) (s L h₀ : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  dilatedBaseDensity p h₀ x₀ x +
    localizedPerturbation p s (genContamPertAmp p s L h₀)
      (genContamBandwidth p s L h₀ q r ε) x₀ x

/-- Rescaled divergence-generating vector field `U_ε` on `x₀ + [-1, 1]^p` at base scale `h₀`. -/
@[expose] noncomputable def genContamAltField (p : ℕ) (s L h₀ : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  localizedPerturbationField p s (genContamPertAmp p s L h₀)
    (genContamBandwidth p s L h₀ q r ε) x₀ x

/-- Positive prefactor `c₂(h₀) > 0` in the general-dilation contamination lower bound. -/
noncomputable def genContamRiskConst (p : ℕ) (s L h₀ : ℝ) (q : ℝ≥0∞) (r : ℝ) : ℝ :=
  (genContamPertAmp p s L h₀ * genContamBandwidthScale p s L h₀ q r ^ s / 2) ^ 2 * (1 / 4 : ℝ)
lemma genContamRiskConst_pos {p : ℕ} {s L h₀ : ℝ} (hL : 0 < L) (hh₀ : 0 < h₀)
    (q : ℝ≥0∞) (r : ℝ) : 0 < genContamRiskConst p s L h₀ q r :=
  mul_pos (sq_pos_of_pos (half_pos (mul_pos (genContamPertAmp_pos hL hh₀)
    (Real.rpow_pos_of_pos (genContamBandwidthScale_pos hL hh₀ q r) _)))) (by norm_num)

/-- Dynamic-formulation transportation cost bound on `x₀ + [-1, 1]^p` for general base dilation
`h₀ > 0`, pairing directly with Benamou–Brenier. -/
theorem genContam_box_transport_cost_le {p : ℕ} {s L h₀ : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hh₀ : 0 < h₀) (q : ℝ≥0∞) [Fact (1 ≤ q)] {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    (2 : ℝ) ^ (r - 1) / (dilatedBaseMin p h₀) ^ (r - 1) *
        ∫ x : EuclideanSpace ℝ (Fin p),
          ‖toLpVec q (genContamAltField p s L h₀ q r ε x₀ x)‖ ^ r ≤
      ε ^ r :=
  box_transport_cost_alg hs (genContamPertAmp_pos hL hh₀) (dilatedBaseMin_pos p hh₀) q hr hε x₀

private lemma genContam_two_hypotheses_data {p n : ℕ} (hp : 1 ≤ p) {s L h₀ r ε : ℝ}
    (hL : 0 < L) (hh₀ : 0 < h₀) (hε0 : 0 < ε) {q : ℝ≥0∞} (x₀ : EuclideanSpace ℝ (Fin p)) :
    2 * (genContamPertAmp p s L h₀ * genContamBandwidth p s L h₀ q r ε ^ s / 2) ≤
        |dilatedBaseDensity p h₀ x₀ x₀ - genContamAltDensity p s L h₀ q r ε x₀ x₀| ∧
      (n : ℝ≥0∞) * klDiv (densityMeasure (dilatedBaseDensity p h₀ x₀))
          (densityMeasure (dilatedBaseDensity p h₀ x₀)) ≤ ENNReal.ofReal 0 ∧
      (genContamPertAmp p s L h₀ * genContamBandwidth p s L h₀ q r ε ^ s / 2) ^ 2 *
          ((1 / 4 : ℝ) * Real.exp (-0)) =
        genContamRiskConst p s L h₀ q r * ε ^ (2 * s / (s + 1 + (p : ℝ) / r)) := by
  have : IsProbabilityMeasure (densityMeasure (dilatedBaseDensity p h₀ x₀)) :=
    isProbabilityMeasure_densityMeasure (isProbDensity_dilatedBaseDensity p hh₀ x₀)
  refine ⟨two_point_sep_localized hp (genContamPertAmp_pos hL hh₀)
      (genContamBandwidth_pos hL hh₀ q r hε0) _ x₀, by simp, ?_⟩
  unfold genContamBandwidth genContamRiskConst
  rw [Real.mul_rpow (genContamBandwidthScale_pos hL hh₀ q r).le (Real.rpow_nonneg hε0.le _),
    ← Real.rpow_mul hε0.le, div_pow, mul_pow, mul_pow, ← Real.rpow_natCast (ε ^ _) 2,
    ← Real.rpow_mul hε0.le,
    show (s + 1 + (p : ℝ) / r)⁻¹ * s * (2 : ℕ) = 2 * s / (s + 1 + (p : ℝ) / r) by norm_num; ring,
    neg_zero, Real.exp_zero, mul_one]; ring

theorem isWassersteinContaminated_genContam_hypotheses {p : ℕ} (hp : 1 ≤ p)
    {s L M h₀ r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 0 < M) (hh₀_L : lowerBaseScale p s L ≤ h₀)
    (hh₀_M : (2 * baseUpperBound p / M) ^ ((p : ℝ)⁻¹) ≤ h₀)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q (dilatedBaseDensity p h₀ x₀))
      (lpDensityMeasure q (genContamAltDensity p s L h₀ q r ε x₀)) ≤ ENNReal.ofReal ε) :
    IsWassersteinContaminated s L M q r ε
        (dilatedBaseDensity p h₀ x₀) (dilatedBaseDensity p h₀ x₀) ∧
      IsWassersteinContaminated s L M q r ε
        (genContamAltDensity p s L h₀ q r ε x₀) (dilatedBaseDensity p h₀ x₀) := by
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le (lowerBaseScale_pos p s L) hh₀_L
  obtain ⟨hf₀_dens, hf₀_hol, hf₁_dens, hf₁_hol⟩ := dilatedBase_and_perturbed_regular hs hL
    (genContamPertAmp_pos hL hh₀_pos) hh₀_L (genContamBandwidth_pos hL hh₀_pos q r hε0)
    (genContamBandwidth_le_one hs L h₀ q hr hε0 hε1)
    ((le_div_iff₀ (perturbationSupBound_pos p)).mp (min_le_right _ _))
    ((le_div_iff₀ (perturbationHolderConst_pos p s)).mp (min_le_left _ _)) x₀
  have hf₀_bdd : ∀ x, dilatedBaseDensity p h₀ x₀ x ≤ M := fun x ↦
    (dilatedBaseDensity_le_of_le p hp hM hh₀_M x₀ x).trans (by linarith)
  refine ⟨isWassersteinContaminated_self hr hε0.le hf₀_dens hf₀_hol hf₀_bdd,
    hr, hε0.le, hf₁_dens, hf₀_dens, hf₁_hol, hf₀_bdd, ?_⟩
  rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact hW

theorem isHolderWassersteinContaminated_genContam_hypotheses {p : ℕ}
    {s L s' L' h₀ r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hs' : 0 < s') (hL' : 0 < L')
    (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hh₀_L : lowerBaseScale p s L ≤ h₀) (hh₀_L' : lowerBaseScale p s' L' ≤ h₀)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q (dilatedBaseDensity p h₀ x₀))
      (lpDensityMeasure q (genContamAltDensity p s L h₀ q r ε x₀)) ≤ ENNReal.ofReal ε) :
    IsHolderWassersteinContaminated s L s' L' q r ε
        (dilatedBaseDensity p h₀ x₀) (dilatedBaseDensity p h₀ x₀) ∧
      IsHolderWassersteinContaminated s L s' L' q r ε
        (genContamAltDensity p s L h₀ q r ε x₀) (dilatedBaseDensity p h₀ x₀) := by
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le (lowerBaseScale_pos p s L) hh₀_L
  obtain ⟨hf₀_dens, hf₀_hol, hf₁_dens, hf₁_hol⟩ := dilatedBase_and_perturbed_regular hs hL
    (genContamPertAmp_pos hL hh₀_pos) hh₀_L (genContamBandwidth_pos hL hh₀_pos q r hε0)
    (genContamBandwidth_le_one hs L h₀ q hr hε0 hε1)
    ((le_div_iff₀ (perturbationSupBound_pos p)).mp (min_le_right _ _))
    ((le_div_iff₀ (perturbationHolderConst_pos p s)).mp (min_le_left _ _)) x₀
  have hf₀_hol' : IsHolderSmooth s' L' (dilatedBaseDensity p h₀ x₀) := by
    obtain ⟨_, _, hcd', hlip'⟩ := isHolderSmooth_dilatedBaseDensity p hs' hL' hh₀_L' x₀
    exact ⟨hs', hL', hcd', fun x y ↦ (hlip' x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  refine ⟨isHolderWassersteinContaminated_self hr hε0.le hf₀_dens hf₀_hol hf₀_hol',
    hr, hε0.le, hf₁_dens, hf₀_dens, hf₁_hol, hf₀_hol', ?_⟩
  rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact hW

/-- Unconditional minimax `ℝ≥0∞` contamination lower bound at general base dilation `h₀` for any
density envelope `M > 0`. -/
theorem genContam_eminimaxRisk_lower_bound_of_scale {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L M h₀ r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 0 < M) (hh₀_L : lowerBaseScale p s L ≤ h₀)
    (hh₀_M : (2 * baseUpperBound p / M) ^ ((p : ℝ)⁻¹) ≤ h₀)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q (dilatedBaseDensity p h₀ x₀))
      (lpDensityMeasure q (genContamAltDensity p s L h₀ q r ε x₀)) ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (genContamRiskConst p s L h₀ q r * ε ^ (2 * s / (s + 1 + (p : ℝ) / r))) ≤
      eminimaxRisk p n s L M q r ε x₀ := by
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le (lowerBaseScale_pos p s L) hh₀_L
  have ⟨hθ₀, hθ₁⟩ := isWassersteinContaminated_genContam_hypotheses (q := q) hp hs hL hr
    hε0 hε1 hM hh₀_L hh₀_M x₀ hW
  obtain ⟨hsep, hkl, hsq⟩ := genContam_two_hypotheses_data (n := n) (q := q) hp hL hh₀_pos hε0 x₀
  rw [← hsq]
  exact two_hypotheses_eminimaxRisk_lower_bound hn x₀
    (dilatedBaseDensity p h₀ x₀, dilatedBaseDensity p h₀ x₀)
    (genContamAltDensity p s L h₀ q r ε x₀, dilatedBaseDensity p h₀ x₀) hθ₀ hθ₁
    (div_nonneg (mul_nonneg (genContamPertAmp_pos hL hh₀_pos).le
      (Real.rpow_nonneg (genContamBandwidth_pos hL hh₀_pos q r hε0).le _))
      (zero_le_two : (0 : ℝ) ≤ 2))
    le_rfl hsep hkl

/-- Unconditional minimax `ℝ≥0∞` contamination lower bound for every density envelope `M > 0`,
evaluated at the canonical scale `genScale p s L M`. -/
theorem genContam_eminimaxRisk_lower_bound_of_pos {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L M r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 0 < M) {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q (dilatedBaseDensity p (genScale p s L M) x₀))
      (lpDensityMeasure q (genContamAltDensity p s L (genScale p s L M) q r ε x₀)) ≤
        ENNReal.ofReal ε) :
    ENNReal.ofReal
        (genContamRiskConst p s L (genScale p s L M) q r *
          ε ^ (2 * s / (s + 1 + (p : ℝ) / r))) ≤
      eminimaxRisk p n s L M q r ε x₀ :=
  genContam_eminimaxRisk_lower_bound_of_scale hp hn hs hL hr hε0 hε1 hM
    (lowerBaseScale_le_genScale p s L M) (bound_le_genScale p s L M) x₀ hW

/-- Unconditional minimax `ℝ≥0∞` contamination lower bound at general base dilation `h₀` for the
`(s', L')`-Hölder contamination model. -/
theorem holder_contam_eminimaxRisk_lower_bound_of_scale {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L s' L' h₀ r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hs' : 0 < s') (hL' : 0 < L')
    (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hh₀_L : lowerBaseScale p s L ≤ h₀) (hh₀_L' : lowerBaseScale p s' L' ≤ h₀)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p))
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q (dilatedBaseDensity p h₀ x₀))
      (lpDensityMeasure q (genContamAltDensity p s L h₀ q r ε x₀)) ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (genContamRiskConst p s L h₀ q r * ε ^ (2 * s / (s + 1 + (p : ℝ) / r))) ≤
      holderEminimaxRisk p n s L s' L' q r ε x₀ := by
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le (lowerBaseScale_pos p s L) hh₀_L
  have ⟨hθ₀, hθ₁⟩ := isHolderWassersteinContaminated_genContam_hypotheses (q := q) hs hL hs' hL'
    hr hε0 hε1 hh₀_L hh₀_L' x₀ hW
  obtain ⟨hsep, hkl, hsq⟩ := genContam_two_hypotheses_data (n := n) (q := q) hp hL hh₀_pos hε0 x₀
  rw [← hsq]
  exact two_hypotheses_holderEminimaxRisk_lower_bound hn x₀
    (dilatedBaseDensity p h₀ x₀, dilatedBaseDensity p h₀ x₀)
    (genContamAltDensity p s L h₀ q r ε x₀, dilatedBaseDensity p h₀ x₀) hθ₀ hθ₁
    (div_nonneg (mul_nonneg (genContamPertAmp_pos hL hh₀_pos).le
      (Real.rpow_nonneg (genContamBandwidth_pos hL hh₀_pos q r hε0).le _))
      (zero_le_two : (0 : ℝ) ≤ 2))
    le_rfl hsep hkl

/-- Unconditional minimax `ℝ≥0∞` contamination lower bound for the `(s', L')`-Hölder contamination
model, evaluated at the canonical scale `holderScale p s L s' L'`. -/
theorem holder_contam_eminimaxRisk_lower_bound {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L s' L' r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hs' : 0 < s') (hL' : 0 < L')
    (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (x₀ : EuclideanSpace ℝ (Fin p))
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q (dilatedBaseDensity p (holderScale p s L s' L') x₀))
      (lpDensityMeasure q
        (genContamAltDensity p s L (holderScale p s L s' L') q r ε x₀)) ≤
        ENNReal.ofReal ε) :
    ENNReal.ofReal
        (genContamRiskConst p s L (holderScale p s L s' L') q r *
          ε ^ (2 * s / (s + 1 + (p : ℝ) / r))) ≤
      holderEminimaxRisk p n s L s' L' q r ε x₀ :=
  holder_contam_eminimaxRisk_lower_bound_of_scale hp hn hs hL hs' hL' hr hε0 hε1
    (lowerBaseScale_le_holderScale_left p s L s' L')
    (lowerBaseScale_le_holderScale_right p s L s' L') x₀ hW

end Papers.arxiv_2511_18828

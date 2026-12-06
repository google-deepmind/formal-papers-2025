module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolyn Mayer, Anand Ganti, Uzoma Onunkwo,
   Tzvetan Metodi, Benjamin Anker, Jacek Skryzalin, "Rare Event Simulation of Quantum
   Error-Correcting Circuits", arXiv:2509.13678 (v4), https://arxiv.org/abs/2509.13678, DOI:
   https://doi.org/10.22331/q-2026-10-15-2237. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2509_13678.BennettRatio
public import Papers.arxiv_2509_13678.CircuitEvents
public import Papers.arxiv_2509_13678.SplittingMethod

/-!
# Circuit-Noise Metropolis Markov Chain

Formalizes Section 3 (`circuits.tex:12-37`) of Mayer et al.,
*Rare Event Simulation of Quantum Error-Correcting Circuits* (`arXiv:2509.13678v4`):

1. **Circuit Metropolis transition matrix** (`circuits.tex:12-21`): `circuitMatrix`, entry
   characterizations (`circuitMatrix_apply_self`, `circuitMatrix_apply_step`,
   `circuitMatrix_apply_of_no_step`), and row-stochasticity (`isStochasticMatrix_circuitMatrix`).
2. **Detailed balance, stationarity, irreducibility, and reversibility**
   (`circuits.tex:5, 22-37`): `isReversibleMeasure_circuitMatrix`, explicit single-move ratio
   `circuitMatrix_detailedBalance_ratio`, `isStationaryMeasure_circuitMatrix`,
   `isReversible_circuitKernel`, step-connected irreducibility
   (`isIrreducible_circuitMatrix_of_stepConnected`), positive-diagonal holding probability
   (`exists_pos_self_circuitMatrix_of_notMem_empty`), positive-diagonal aperiodicity and
   primitivity (`isAperiodic_circuitMatrix_of_pos_self`), and non-monotone irreducibility witness
   `not_isIrreducible_circuitMatrix_two`.
3. **Regime boundary and clamped Metropolis extension** (`circuits.tex:14`): regime-boundary
   witness `not_isStochasticMatrix_circuitMatrix_of_large_p` (`p = 2/3, q = 1`), clamped
   `circuitMetropolisMatrix` valid for all `0 < p g < 1`
   (`isStochasticMatrix_circuitMetropolisMatrix`, `isReversibleMeasure_circuitMetropolisMatrix`,
   `isStationaryMeasure_circuitMetropolisMatrix`), and agreement
   `circuitMetropolisMatrix_eq_circuitMatrix_of_le_one`.

## Domain and Regime Notes

* `circuits.tex:14`: Case 1 uses the acceptance expression `(Pr(g) / (1 - Pr(g))) * Pr_g(f)`,
  matching the low-noise rare-event regime `splitting.tex:8` where
  `(Pr(g) / (1 - Pr(g))) * Pr_g(f) ≤ 1` (e.g., `Pr(g) ≤ 1/2` with `Pr_g(f) ≤ 1`).
  `isStochasticMatrix_circuitMatrix` carries `(Pr(g) / (1 - Pr(g))) * Pr_g(f) ≤ 1` as an
  explicit low-`p` domain guard, `not_isStochasticMatrix_circuitMatrix_of_large_p` illustrates the
  regime boundary at `p = 2/3, q = 1`, and `circuitMetropolisMatrix` provides the clamped
  Metropolis extension valid across all `0 < p g < 1`.
-/

public section

open scoped BigOperators ENNReal Matrix NNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_13678

open scoped Papers.arxiv_2509_13678

section Helpers

private lemma circuitEventToOption_inj {G : Type*} {F : G → Type*}
    {A B : CircuitEvent G F} (h : circuitEventToOption A = circuitEventToOption B) : A = B := by
  ext ⟨gx, fx⟩
  rw [← circuitEventToOption_eq_some_iff, ← circuitEventToOption_eq_some_iff, h]

private lemma circuitStep_cases {G : Type*} {F : G → Type*} [DecidableEq G]
    [∀ g, DecidableEq (F g)] (E : CircuitEvent G F) (g : G) (f : F g) :
    let E' := circuitStep E ⟨g, f⟩
    (g ∉ E.activeGates ∧ (⟨g, f⟩ : Σ x, F x) ∈ E'.pairs ∧ circuitStep E' ⟨g, f⟩ = E) ∨
    ((⟨g, f⟩ : Σ x, F x) ∈ E.pairs ∧ g ∉ E'.activeGates ∧ circuitStep E' ⟨g, f⟩ = E) ∨
    (∃ h : F g, (⟨g, h⟩ : Σ x, F x) ∈ E.pairs ∧ f ≠ h ∧
      g ∈ E.activeGates ∧ (⟨g, f⟩ : Σ x, F x) ∉ E.pairs ∧
      g ∈ E'.activeGates ∧ (⟨g, h⟩ : Σ x, F x) ∉ E'.pairs ∧
      circuitStep E' ⟨g, h⟩ = E) := by
  intro E'
  have hother : ∀ (A : CircuitEvent G F) (e : Σ x, F x) {x : G}, x ≠ e.1 →
      circuitEventToOption (circuitStep A e) x = circuitEventToOption A x :=
    fun A e {x} hx ↦ by simp [circuitEventToOption_circuitStep, Function.update_of_ne hx]
  have hstep_back : ∀ f' : F g,
      (if circuitEventToOption E' g = some f' then none else some f') =
        circuitEventToOption E g →
      circuitStep E' ⟨g, f'⟩ = E := fun f' hself ↦
    circuitEventToOption_inj (funext fun x ↦ (eq_or_ne x g).elim
      (fun hx ↦ by subst hx; simp [circuitEventToOption_circuitStep, hself])
      (fun hx ↦ (hother E' ⟨g, f'⟩ hx).trans (hother E ⟨g, f⟩ hx)))
  by_cases hg : g ∉ E.activeGates
  · have hcur : circuitEventToOption E g = none := (circuitEventToOption_eq_none_iff E g).mpr hg
    have hopt' : circuitEventToOption E' g = some f := by
      simp [E', circuitEventToOption_circuitStep, hcur]
    exact Or.inl ⟨hg, (circuitEventToOption_eq_some_iff E' g f).mp hopt',
      hstep_back f (by simp [hopt', hcur])⟩
  · rw [not_not] at hg
    obtain ⟨h, hh⟩ := mem_activeGates.mp hg
    by_cases hfh : f = h
    · subst h
      have hcur : circuitEventToOption E g = some f :=
        (circuitEventToOption_eq_some_iff E g f).mpr hh
      have hopt' : circuitEventToOption E' g = none := by
        simp [E', circuitEventToOption_circuitStep, hcur]
      exact Or.inr (Or.inl ⟨hh, (circuitEventToOption_eq_none_iff E' g).mp hopt',
        hstep_back f (by simp [hopt', hcur])⟩)
    · have hcur : circuitEventToOption E g = some h :=
        (circuitEventToOption_eq_some_iff E g h).mpr hh
      have hne_opt : circuitEventToOption E g ≠ some f := by
        rw [hcur]; exact fun hs ↦ hfh (Option.some.inj hs).symm
      have hopt' : circuitEventToOption E' g = some f := by
        simp [E', circuitEventToOption_circuitStep, hne_opt]
      have hmem' : (⟨g, f⟩ : Σ x, F x) ∈ E'.pairs :=
        (circuitEventToOption_eq_some_iff E' g f).mp hopt'
      have hne_opt' : circuitEventToOption E' g ≠ some h := by
        rw [hopt']; exact fun hs ↦ hfh (Option.some.inj hs)
      exact Or.inr (Or.inr ⟨h, hh, hfh, hg, fun hm ↦ hfh (E.unique_fault g f h hm hh),
        mem_activeGates.mpr ⟨f, hmem'⟩, fun hm ↦ hfh (E'.unique_fault g f h hmem' hm),
        hstep_back h (by simp [hne_opt', hcur])⟩)

private lemma circuitAccept_reverse_bal {G : Type*} {F : G → Type*} [Fintype G] [DecidableEq G]
    [∀ g, DecidableEq (F g)] (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (hp1 : ∀ g, p g < 1) (E : CircuitEvent G F) (e : Σ g : G, F g) :
    ∃ e' : Σ g : G, F g, circuitStep (circuitStep E e) e' = E ∧
      circuitProb p q E * circuitAccept p q E e =
        circuitProb p q (circuitStep E e) * circuitAccept p q (circuitStep E e) e' := by
  cases e with | mk g f =>
  have h1pg : 1 - p g ≠ 0 := (sub_pos.mpr (hp1 g)).ne'
  have hrat := circuitProb_circuitStep_ratio p q E g f
  rcases circuitStep_cases E g f with
    ⟨hg, hmem', hrev⟩ | ⟨hgf, hg', hrev⟩ | ⟨h, hgh, hne, hg, hnot, hg', hnot', hrev⟩
  · refine ⟨⟨g, f⟩, hrev, ?_⟩
    rw [circuitAccept_case1 hg, circuitAccept_case2_1 hmem']
    have h1 := hrat.1 hg; field_simp [h1pg]; linarith
  · refine ⟨⟨g, f⟩, hrev, ?_⟩
    rw [circuitAccept_case2_1 hgf, circuitAccept_case1 hg']
    have h1 := hrat.2.1 hgf; field_simp [h1pg]; linarith
  · refine ⟨⟨g, h⟩, hrev, ?_⟩
    rw [circuitAccept_case2_2 hg hnot, circuitAccept_case2_2 hg' hnot']
    linarith [hrat.2.2 h hgh hne]

private lemma circuitMetropolisAccept_reverse_bal {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1) (hq0 : ∀ g f, 0 < q g f)
    (E : CircuitEvent G F) (e : Σ g : G, F g) :
    ∃ e' : Σ g : G, F g, circuitStep (circuitStep E e) e' = E ∧
      circuitProb p q E * circuitMetropolisAccept p q E e =
        circuitProb p q (circuitStep E e) * circuitMetropolisAccept p q (circuitStep E e) e' := by
  have hmin : ∀ {α : ℝ}, 0 < α → min 1 α = α * min 1 α⁻¹ := fun {α} hα ↦ by
    rcases le_total α 1 with hle | hge
    · rw [min_eq_right hle, min_eq_left ((one_le_inv₀ hα).mpr hle), mul_one]
    · rw [min_eq_left hge, min_eq_right (inv_le_one_of_one_le₀ hge), mul_inv_cancel₀ hα.ne']
  cases e with | mk g f =>
  have hpg : 0 < p g := hp0 g
  have h1pg : 0 < 1 - p g := sub_pos.mpr (hp1 g)
  have hqf : 0 < q g f := hq0 g f
  have hrat := circuitProb_circuitStep_ratio p q E g f
  rcases circuitStep_cases E g f with
    ⟨hg, hmem', hrev⟩ | ⟨hgf, hg', hrev⟩ | ⟨h, hgh, hne, hg, hnot, hg', hnot', hrev⟩
  · refine ⟨⟨g, f⟩, hrev, ?_⟩
    rw [circuitMetropolisAccept_case1 hg, circuitMetropolisAccept_case2_1 hmem',
      hmin (mul_pos (div_pos hpg h1pg) hqf), ← mul_assoc]
    congr 1
    · field_simp; linarith [hrat.1 hg]
    · congr 1; field_simp
  · refine ⟨⟨g, f⟩, hrev, ?_⟩
    rw [circuitMetropolisAccept_case2_1 hgf, circuitMetropolisAccept_case1 hg',
      hmin (div_pos h1pg (mul_pos hpg hqf)), ← mul_assoc]
    congr 1
    · field_simp; linarith [hrat.2.1 hgf]
    · congr 1; field_simp
  · refine ⟨⟨g, h⟩, hrev, ?_⟩
    rw [circuitMetropolisAccept_case2_2 hg hnot, circuitMetropolisAccept_case2_2 hg' hnot']
    linarith [hrat.2.2 h hgh hne]

end Helpers

section CircuitMetropolis

variable {G : Type*} {F : G → Type*} [Fintype G] [DecidableEq G]
  [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]

private noncomputable def stepMetropolisMatrix
    (acc : CircuitEvent G F → (Σ g : G, F g) → ℝ)
    (ℱ : Finset (CircuitEvent G F)) : Matrix ℱ ℱ ℝ :=
  fun E E' ↦
    if E = E' then
      1 - (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ *
        ∑ e : Σ g : G, F g, if circuitStep E.1 e ∈ ℱ then acc E.1 e else 0
    else if hex : ∃ e : Σ g : G, F g, circuitStep E.1 e = E'.1 then
      (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * acc E.1 (Classical.choose hex)
    else 0

private lemma stepMetropolisMatrix_apply_step
    {acc : CircuitEvent G F → (Σ g : G, F g) → ℝ}
    {ℱ : Finset (CircuitEvent G F)} {E E' : ℱ} {e : Σ g : G, F g}
    (hstep : circuitStep E.1 e = E'.1) :
    stepMetropolisMatrix acc ℱ E E' =
      (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * acc E.1 e := by
  have hne : E ≠ E' := fun h ↦ circuitStep_ne_self E.1 e (by simpa [h] using hstep)
  have hex : ∃ e₀, circuitStep E.1 e₀ = E'.1 := ⟨e, hstep⟩
  simp only [stepMetropolisMatrix, hne, ↓reduceIte]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  congr 2
  exact circuitStep_injective E.1 ((Classical.choose_spec hex).trans hstep.symm)

private lemma stepMetropolisMatrix_apply_of_no_step
    {acc : CircuitEvent G F → (Σ g : G, F g) → ℝ}
    {ℱ : Finset (CircuitEvent G F)} {E E' : ℱ} (hne : E ≠ E')
    (hno : ¬ ∃ e : Σ g : G, F g, circuitStep E.1 e = E'.1) :
    stepMetropolisMatrix acc ℱ E E' = 0 := by
  simp [stepMetropolisMatrix, hne, hno]

private lemma isStochasticMatrix_stepMetropolisMatrix [Nonempty G] [∀ g, Nonempty (F g)]
    {acc : CircuitEvent G F → (Σ g : G, F g) → ℝ} (ℱ : Finset (CircuitEvent G F))
    (hacc : ∀ E e, 0 ≤ acc E e ∧ acc E e ≤ 1) :
    IsStochasticMatrix (stepMetropolisMatrix acc ℱ) := by
  classical
  have : Nonempty (Σ g : G, F g) := ⟨⟨Classical.arbitrary G, Classical.arbitrary _⟩⟩
  have hMpos : (0 : ℝ) < Fintype.card (Σ g : G, F g) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_off (E : ℱ) :
      ∑ E' ∈ Finset.univ.erase E, stepMetropolisMatrix acc ℱ E E' =
        (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ *
          ∑ e : Σ g : G, F g, if circuitStep E.1 e ∈ ℱ then acc E.1 e else 0 := by
    have hLHS : ∑ E' ∈ Finset.univ.erase E, stepMetropolisMatrix acc ℱ E E' =
        ∑ E' ∈ Finset.univ.filter (fun E' : ℱ ↦ ∃ e, circuitStep E.1 e = E'.1),
          stepMetropolisMatrix acc ℱ E E' := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase E)
        (fun E' : ℱ ↦ ∃ e, circuitStep E.1 e = E'.1),
        Finset.sum_eq_zero (fun E' hE' ↦ stepMetropolisMatrix_apply_of_no_step
          (Finset.ne_of_mem_erase (Finset.mem_filter.mp hE').1).symm
          (Finset.mem_filter.mp hE').2), add_zero]
      refine Finset.sum_congr (Finset.ext fun E' ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨And.right, fun ⟨e, he⟩ ↦
        ⟨fun hEq ↦ circuitStep_ne_self E.1 e (by simpa [hEq] using he), ⟨e, he⟩⟩⟩
    rw [hLHS, Finset.mul_sum]
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun e he ↦ (⟨circuitStep E.1 e, (Finset.mem_filter.mp he).2⟩ : ℱ))
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, rfl⟩⟩)
      (fun e₁ _ e₂ _ h ↦ circuitStep_injective E.1 (congrArg Subtype.val h))
      (fun E' hE' ↦ let ⟨e, he⟩ := (Finset.mem_filter.mp hE').2
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ E'.2⟩, Subtype.ext he⟩)
      (fun e _ ↦ (stepMetropolisMatrix_apply_step (acc := acc) (ℱ := ℱ) (e := e) rfl).symm)
  refine ⟨fun E E' ↦ ?_, fun E ↦ ?_⟩
  · by_cases hEq : E = E'
    · subst hEq
      simp only [stepMetropolisMatrix, ↓reduceIte]
      have hle : ∑ e : Σ g : G, F g,
          (if circuitStep E.1 e ∈ ℱ then acc E.1 e else 0) ≤
          (Fintype.card (Σ g : G, F g) : ℝ) := by
        calc
          _ ≤ ∑ _e : Σ g : G, F g, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ by
            split_ifs
            · exact (hacc E.1 e).2
            · exact zero_le_one
          _ = Fintype.card (Σ g : G, F g) := by simp
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hMpos.le)
      rw [inv_mul_cancel₀ hMpos.ne'] at hmul
      linarith
    · by_cases hex : ∃ e, circuitStep E.1 e = E'.1
      · obtain ⟨e, he⟩ := hex
        rw [stepMetropolisMatrix_apply_step he]
        exact mul_nonneg (inv_nonneg.mpr hMpos.le) (hacc E.1 e).1
      · rw [stepMetropolisMatrix_apply_of_no_step hEq hex]
  · rw [← Finset.add_sum_erase Finset.univ (stepMetropolisMatrix acc ℱ E) (Finset.mem_univ E),
      hsum_off]
    simp [stepMetropolisMatrix]

private lemma isReversibleMeasure_stepMetropolisMatrix
    (p : G → ℝ) (q : (g : G) → F g → ℝ)
    {acc : CircuitEvent G F → (Σ g : G, F g) → ℝ}
    (ℱ : Finset (CircuitEvent G F))
    (hbal : ∀ (E : CircuitEvent G F) (e : Σ g : G, F g),
      ∃ e' : Σ g : G, F g, circuitStep (circuitStep E e) e' = E ∧
        circuitProb p q E * acc E e =
          circuitProb p q (circuitStep E e) * acc (circuitStep E e) e') :
    IsReversibleMeasure (stepMetropolisMatrix acc ℱ) (condSubDist ℱ (circuitProb p q)) := by
  intro E E'
  by_cases hEq : E = E'
  · subst hEq; rfl
  · by_cases hex : ∃ e : Σ g : G, F g, circuitStep E.1 e = E'.1
    · obtain ⟨e, he⟩ := hex
      obtain ⟨e', he_rev, hprod⟩ := hbal E.1 e
      rw [he] at he_rev hprod
      rw [stepMetropolisMatrix_apply_step he, stepMetropolisMatrix_apply_step he_rev]
      simp only [condSubDist_apply]
      have h1 : (circuitProb p q E.1 / ∑ E'' ∈ ℱ, circuitProb p q E'') *
          ((Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * acc E.1 e) =
          (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * (circuitProb p q E.1 * acc E.1 e) /
            ∑ E'' ∈ ℱ, circuitProb p q E'' := by ring
      rw [h1, hprod]
      ring
    · have hex' : ¬ ∃ e' : Σ g : G, F g, circuitStep E'.1 e' = E.1 := by
        rintro ⟨e', he'⟩
        obtain ⟨e, _, he_rev⟩ := circuitStep_reverse E'.1 e'
        exact hex ⟨e, he' ▸ he_rev⟩
      rw [stepMetropolisMatrix_apply_of_no_step hEq hex,
        stepMetropolisMatrix_apply_of_no_step (Ne.symm hEq) hex']
      ring

/-! ### 1. Circuit Metropolis transition matrix & detailed balance (`circuits.tex:12-36`) -/

/-- Circuit-noise Metropolis transition matrix on `↥ℱ` (`circuits.tex:7-21`). -/
noncomputable def circuitMatrix (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (ℱ : Finset (CircuitEvent G F)) : Matrix ℱ ℱ ℝ :=
  fun E E' ↦
    if E = E' then
      1 - (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ *
        ∑ e : Σ g : G, F g, if circuitStep E.1 e ∈ ℱ then circuitAccept p q E.1 e else 0
    else if hex : ∃ e : Σ g : G, F g, circuitStep E.1 e = E'.1 then
      (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * circuitAccept p q E.1 (Classical.choose hex)
    else 0

theorem circuitMatrix_apply_self (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (ℱ : Finset (CircuitEvent G F)) (E : ℱ) :
    circuitMatrix p q ℱ E E =
      1 - (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ *
        ∑ e : Σ g : G, F g, if circuitStep E.1 e ∈ ℱ then circuitAccept p q E.1 e else 0 := by
  simp [circuitMatrix]

theorem circuitMatrix_apply_step {p : G → ℝ} {q : (g : G) → F g → ℝ}
    {ℱ : Finset (CircuitEvent G F)} {E E' : ℱ} {e : Σ g : G, F g}
    (hstep : circuitStep E.1 e = E'.1) :
    circuitMatrix p q ℱ E E' =
      (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * circuitAccept p q E.1 e :=
  stepMetropolisMatrix_apply_step hstep

theorem circuitMatrix_apply_of_no_step {p : G → ℝ} {q : (g : G) → F g → ℝ}
    {ℱ : Finset (CircuitEvent G F)} {E E' : ℱ} (hne : E ≠ E')
    (hno : ¬ ∃ e : Σ g : G, F g, circuitStep E.1 e = E'.1) :
    circuitMatrix p q ℱ E E' = 0 :=
  stepMetropolisMatrix_apply_of_no_step hne hno

/-- Row-stochasticity of `circuitMatrix` under `0 ≤ p g < 1`, `0 ≤ q g f ≤ 1`, and the Case 1
boundedness hypothesis `p g / (1 - p g) * q g f ≤ 1` (automatically satisfied when `p g ≤ 1/2`
and `q g f ≤ 1`). -/
theorem isStochasticMatrix_circuitMatrix [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1) :
    IsStochasticMatrix (circuitMatrix p q ℱ) := by
  refine isStochasticMatrix_stepMetropolisMatrix ℱ fun E e ↦ ?_
  by_cases h1 : e.1 ∉ E.activeGates
  · rw [circuitAccept_case1 h1]
    exact ⟨mul_nonneg (div_nonneg (hp0 e.1) (sub_nonneg.mpr (hp1 e.1).le)) (hq0 e.1 e.2),
      hcase1 e.1 e.2⟩
  · by_cases h2 : e ∈ E.pairs
    · rw [circuitAccept_case2_1 h2]; exact ⟨zero_le_one, le_rfl⟩
    · rw [circuitAccept_case2_2 (not_not.mp h1) h2]; exact ⟨hq0 e.1 e.2, hq1 e.1 e.2⟩

/-- **Detailed balance (`circuits.tex:5, 22-36`)**: `circuitMatrix p q ℱ` satisfies the detailed
balance equations (`IsReversibleMeasure`) with respect to `condSubDist ℱ (circuitProb p q)`. -/
theorem isReversibleMeasure_circuitMatrix (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (ℱ : Finset (CircuitEvent G F)) (hp1 : ∀ g, p g < 1) :
    IsReversibleMeasure (circuitMatrix p q ℱ) (condSubDist ℱ (circuitProb p q)) :=
  isReversibleMeasure_stepMetropolisMatrix p q ℱ (circuitAccept_reverse_bal p q hp1)

/-- Explicit detailed-balance transition ratio
`\Pr(E') / \Pr(E) = \Pr(E'|E) / \Pr(E|E')` (`circuits.tex:28, 34`) for any single-move
transition `circuitStep E.1 e = E'.1` in `ℱ`. -/
theorem circuitMatrix_detailedBalance_ratio {p : G → ℝ} {q : (g : G) → F g → ℝ}
    (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1) (hq0 : ∀ g f, 0 < q g f)
    {E E' : ℱ} {e : Σ g : G, F g} (hstep : circuitStep E.1 e = E'.1) :
    circuitProb p q E'.1 / circuitProb p q E.1 =
      circuitMatrix p q ℱ E E' / circuitMatrix p q ℱ E' E := by
  have : Nonempty (Σ g : G, F g) := ⟨e⟩
  obtain ⟨e', hrev, hbal⟩ := circuitAccept_reverse_bal p q hp1 E.1 e
  rw [hstep] at hrev hbal
  rw [circuitMatrix_apply_step hstep, circuitMatrix_apply_step hrev]
  have hMpos : (0 : ℝ) < Fintype.card (Σ g : G, F g) := Nat.cast_pos.mpr Fintype.card_pos
  have hprob_pos : 0 < circuitProb p q E.1 := circuitProb_pos hp0 hp1 hq0 E.1
  have hacc_pos : 0 < circuitAccept p q E'.1 e' := by
    by_cases h1 : e'.1 ∉ E'.1.activeGates
    · rw [circuitAccept_case1 h1]
      exact mul_pos (div_pos (hp0 e'.1) (sub_pos.mpr (hp1 e'.1))) (hq0 e'.1 e'.2)
    · by_cases h2 : e' ∈ E'.1.pairs
      · rw [circuitAccept_case2_1 h2]; exact zero_lt_one
      · rw [circuitAccept_case2_2 (not_not.mp h1) h2]; exact hq0 e'.1 e'.2
  have hden_ne : (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * circuitAccept p q E'.1 e' ≠ 0 :=
    (mul_pos (inv_pos.mpr hMpos) hacc_pos).ne'
  rw [div_eq_div_iff hprob_pos.ne' hden_ne, mul_left_comm, ← hbal]
  ring

/-- Stationarity (`circuits.tex:5`): `condSubDist ℱ (circuitProb p q)` is stationary for
`circuitMatrix p q ℱ`. -/
theorem isStationaryMeasure_circuitMatrix [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1) :
    IsStationaryMeasure (circuitMatrix p q ℱ) (condSubDist ℱ (circuitProb p q)) :=
  (isReversibleMeasure_circuitMatrix p q ℱ hp1).isStationaryMeasure
    (isStochasticMatrix_circuitMatrix ℱ (fun g ↦ (hp0 g).le) hp1
      (fun g f ↦ (hq0 g f).le) hq1 hcase1)

/-- Kernel reversibility and invariance for `circuitMatrix p q ℱ` (`circuits.tex:5, 22-36`). -/
theorem isReversible_circuitKernel [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} (ℱ : Finset (CircuitEvent G F)) (hℱ : ℱ.Nonempty)
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1) :
    let hS := isStochasticMatrix_circuitMatrix ℱ (fun g ↦ (hp0 g).le) hp1
      (fun g f ↦ (hq0 g f).le) hq1 hcase1
    let hπ : ∀ E ∈ ℱ, 0 < circuitProb p q E :=
      fun E _ ↦ circuitProb_pos hp0 hp1 hq0 E
    let hsum : 0 < ∑ E ∈ ℱ, circuitProb p q E := Finset.sum_pos (fun E hE ↦ hπ E hE) hℱ
    let μ := (isProbDist_condSubDist (fun E hE ↦ (hπ E hE).le) hsum).toPMF.toMeasure
    (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).IsReversible μ ∧
      (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).Invariant μ := by
  intro hS hπ hsum μ
  have hrev :
      (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).IsReversible μ := by
    rw [Matrix.rowStochastic.isReversible_toKernel_iff_isSymm_diagonal_mul,
      ← isReversibleMeasure_iff_isSymm_diagonal_mul]
    intro E E'
    have hprob := isProbDist_condSubDist (fun X hX ↦ (hπ X hX).le) hsum
    have hval (X : ℱ) : ((μ {X}).toNNReal : ℝ) = condSubDist ℱ (circuitProb p q) X := by
      simp only [μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        IsProbDist.toPMF_apply]
      rw [show (ENNReal.ofReal (condSubDist ℱ (circuitProb p q) X)).toNNReal =
          Real.toNNReal (condSubDist ℱ (circuitProb p q) X) from rfl,
        Real.coe_toNNReal _ (hprob.nonneg X)]
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, IsStochasticMatrix.coe_toRowStochastic_apply, hval]
    exact isReversibleMeasure_circuitMatrix p q ℱ hp1 E E'
  exact ⟨hrev, hrev.invariant⟩

/-- If `ℱ` is connected under single-move `circuitStep` transitions, then `circuitMatrix p q ℱ`
is irreducible (`circuits.tex:12-37`). -/
theorem isIrreducible_circuitMatrix_of_stepConnected [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1)
    (hconn : ∀ A B : ℱ,
      Relation.ReflTransGen
        (fun X Y : ℱ ↦ ∃ e : Σ g : G, F g, circuitStep X.1 e = Y.1) A B) :
    (circuitMatrix p q ℱ).IsIrreducible := by
  have hS := isStochasticMatrix_circuitMatrix ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 hcase1
  rw [Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg]
  have : Nonempty (Σ g : G, F g) := ⟨⟨Classical.arbitrary G, Classical.arbitrary _⟩⟩
  have hMpos : (0 : ℝ) < Fintype.card (Σ g : G, F g) := Nat.cast_pos.mpr Fintype.card_pos
  have hacc_pos (E : CircuitEvent G F) (e : Σ g : G, F g) :
      0 < circuitAccept p q E e := by
    by_cases h1 : e.1 ∉ E.activeGates
    · rw [circuitAccept_case1 h1]
      exact mul_pos (div_pos (hp0 e.1) (sub_pos.mpr (hp1 e.1))) (hq0 e.1 e.2)
    · by_cases h2 : e ∈ E.pairs
      · rw [circuitAccept_case2_1 h2]; exact zero_lt_one
      · rw [circuitAccept_case2_2 (not_not.mp h1) h2]; exact hq0 e.1 e.2
  have hstep_pos {A B : ℱ} (e : Σ g : G, F g) (he : circuitStep A.1 e = B.1) :
      0 < circuitMatrix p q ℱ A B := by
    rw [circuitMatrix_apply_step he]
    exact mul_pos (inv_pos.mpr hMpos) (hacc_pos A.1 e)
  have hreach : ∀ {A B : ℱ},
      Relation.ReflTransGen
        (fun X Y : ℱ ↦ ∃ e : Σ g : G, F g, circuitStep X.1 e = Y.1) A B →
      ∃ k : ℕ, 0 < (circuitMatrix p q ℱ ^ k) A B := by
    intro A B h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | @tail b c _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨e, he⟩ := hstep
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun D _ ↦ mul_nonneg ((hS.pow k).nonneg A D) (hS.nonneg D c))
        ⟨b, Finset.mem_univ b, mul_pos hk (hstep_pos e he)⟩
  intro A B
  by_cases hAB : A = B
  · subst hAB
    by_cases hstep_in : ∃ e : Σ g : G, F g, circuitStep A.1 e ∈ ℱ
    · obtain ⟨e, he⟩ := hstep_in
      let C : ℱ := ⟨circuitStep A.1 e, he⟩
      obtain ⟨e', _, hrev⟩ := circuitStep_reverse A.1 e
      have h1 : 0 < circuitMatrix p q ℱ A C := hstep_pos e rfl
      have h2 : 0 < circuitMatrix p q ℱ C A := hstep_pos e' hrev
      refine ⟨2, zero_lt_two, ?_⟩
      rw [pow_two, Matrix.mul_apply]
      exact Finset.sum_pos' (fun D _ ↦ mul_nonneg (hS.nonneg A D) (hS.nonneg D A))
        ⟨C, Finset.mem_univ C, mul_pos h1 h2⟩
    · have hself : circuitMatrix p q ℱ A A = 1 := by
        rw [circuitMatrix_apply_self]
        have hzero : ∑ e : Σ g : G, F g,
            (if circuitStep A.1 e ∈ ℱ then circuitAccept p q A.1 e else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          have hnot : circuitStep A.1 e ∉ ℱ := fun hm ↦ hstep_in ⟨e, hm⟩
          simp [hnot]
        rw [hzero, mul_zero, sub_zero]
      exact ⟨1, zero_lt_one, by rw [pow_one, hself]; exact zero_lt_one⟩
  · obtain ⟨k, hk⟩ := hreach (hconn A B)
    rcases k with _ | k
    · rw [pow_zero, Matrix.one_apply_ne hAB] at hk
      exact absurd hk (lt_irrefl 0)
    · exact ⟨k + 1, Nat.succ_pos k, hk⟩

/-- **Positive QEC holding probability (`circuits.tex:12-37`)**: if `ℱ` is nonempty and
`emptyCircuitEvent ∉ ℱ`, then a minimum-cardinality failing event `E₀ ∈ ℱ` has positive holding
probability `0 < circuitMatrix p q ℱ E₀ E₀`. -/
theorem exists_pos_self_circuitMatrix_of_notMem_empty
    {p : G → ℝ} {q : (g : G) → F g → ℝ} (ℱ : Finset (CircuitEvent G F))
    (hq1 : ∀ g f, q g f ≤ 1) (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1)
    (hℱ : ℱ.Nonempty) (hnot : emptyCircuitEvent ∉ ℱ) :
    ∃ E₀ : ℱ, 0 < circuitMatrix p q ℱ E₀ E₀ := by
  obtain ⟨E₀_val, hE₀_mem, hE₀_min⟩ :=
    Finset.exists_min_image ℱ (fun E : CircuitEvent G F ↦ E.pairs.card) hℱ
  let E₀ : ℱ := ⟨E₀_val, hE₀_mem⟩
  have hne_ev : E₀_val ≠ emptyCircuitEvent := fun h ↦ hnot (h ▸ hE₀_mem)
  have hne : E₀_val.pairs.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ hne_ev (CircuitEvent.ext (by simp [h]))
  obtain ⟨e₀, he₀⟩ := hne
  have : Nonempty (Σ g : G, F g) := ⟨e₀⟩
  have he₀' : e₀ ∈ E₀.1.pairs := he₀
  have hlt : (circuitStep E₀.1 e₀).pairs.card < E₀_val.pairs.card := by
    rw [circuitStep_pairs_of_mem he₀']
    exact Finset.card_erase_lt_of_mem he₀
  have hnot_mem : circuitStep E₀.1 e₀ ∉ ℱ := by
    intro hmem
    have hle : E₀_val.pairs.card ≤ (circuitStep E₀.1 e₀).pairs.card := hE₀_min _ hmem
    exact Nat.not_lt.mpr hle hlt
  have hacc_le (e : Σ g : G, F g) : circuitAccept p q E₀.1 e ≤ 1 := by
    by_cases h1 : e.1 ∉ E₀.1.activeGates
    · rw [circuitAccept_case1 h1]
      exact hcase1 e.1 e.2
    · by_cases h2 : e ∈ E₀.1.pairs
      · rw [circuitAccept_case2_1 h2]
      · rw [circuitAccept_case2_2 (not_not.mp h1) h2]
        exact hq1 e.1 e.2
  refine ⟨E₀, ?_⟩
  rw [circuitMatrix_apply_self]
  set S : ℝ :=
    ∑ e : Σ g : G, F g, if circuitStep E₀.1 e ∈ ℱ then circuitAccept p q E₀.1 e else 0
  have hMpos : (0 : ℝ) < Fintype.card (Σ g : G, F g) := Nat.cast_pos.mpr Fintype.card_pos
  have hle_sum : S ≤ ∑ _e ∈ Finset.univ.erase e₀, (1 : ℝ) := by
    dsimp only [S]
    rw [← Finset.add_sum_erase Finset.univ
      (fun e : Σ g : G, F g ↦
        if circuitStep E₀.1 e ∈ ℱ then circuitAccept p q E₀.1 e else 0)
      (Finset.mem_univ e₀)]
    have hzero :
        (if circuitStep E₀.1 e₀ ∈ ℱ then circuitAccept p q E₀.1 e₀ else 0) = 0 :=
      ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot_mem
    rw [hzero, zero_add]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    split_ifs
    · exact hacc_le e
    · exact zero_le_one
  have hcard_lt : ((Finset.univ.erase e₀ : Finset (Σ g : G, F g)).card : ℝ) <
      (Fintype.card (Σ g : G, F g) : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ]
    exact_mod_cast Nat.sub_lt Fintype.card_pos zero_lt_one
  have hlt_sum : S < (Fintype.card (Σ g : G, F g) : ℝ) := by
    calc
      S ≤ ∑ _e ∈ Finset.univ.erase e₀, (1 : ℝ) := hle_sum
      _ = ((Finset.univ.erase e₀ : Finset (Σ g : G, F g)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ < (Fintype.card (Σ g : G, F g) : ℝ) := hcard_lt
  have hmul : (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * S < 1 := by
    calc
      (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * S
        < (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * (Fintype.card (Σ g : G, F g) : ℝ) :=
          mul_lt_mul_of_pos_left hlt_sum (inv_pos.mpr hMpos)
      _ = 1 := inv_mul_cancel₀ hMpos.ne'
  linarith

/-- **Aperiodicity via positive self-loop holding probability**: if `circuitMatrix p q ℱ` is
irreducible and at least one state `E₀ : ℱ` has positive holding probability `0 < P E₀ E₀`, then
the chain is aperiodic and primitive. -/
theorem isAperiodic_circuitMatrix_of_pos_self [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1)
    (hirr : (circuitMatrix p q ℱ).IsIrreducible)
    (E₀ : ℱ) (hself : 0 < circuitMatrix p q ℱ E₀ E₀) :
    (circuitMatrix p q ℱ).IsAperiodic ∧ (circuitMatrix p q ℱ).IsPrimitive := by
  let P := circuitMatrix p q ℱ
  have hS := isStochasticMatrix_circuitMatrix ℱ hp0 hp1 hq0 hq1 hcase1
  have hdiag : ∀ k : ℕ, 0 < (P ^ k) E₀ E₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun D _ ↦ mul_nonneg ((hS.pow k).nonneg E₀ D) (hS.nonneg D E₀))
        ⟨E₀, Finset.mem_univ E₀, mul_pos ih hself⟩
  have hap : P.IsAperiodic := by
    rw [Matrix.isAperiodic_iff]
    intro E
    obtain ⟨m, _, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg).mp hirr E E₀
    obtain ⟨n, _, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg).mp hirr E₀ E
    refine ⟨m + n, fun k hk ↦ ?_⟩
    rw [show k = m + (k - m - n + n) by omega, pow_add, Matrix.mul_apply]
    refine Finset.sum_pos' (fun D _ ↦
        mul_nonneg ((hS.pow m).nonneg E D) ((hS.pow (k - m - n + n)).nonneg D E))
      ⟨E₀, Finset.mem_univ E₀, mul_pos hm ?_⟩
    rw [pow_add, Matrix.mul_apply]
    exact Finset.sum_pos' (fun D _ ↦
        mul_nonneg ((hS.pow (k - m - n)).nonneg E₀ D) ((hS.pow n).nonneg D E))
      ⟨E₀, Finset.mem_univ E₀, mul_pos (hdiag (k - m - n)) hn⟩
  exact ⟨hap, (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hirr, hap⟩⟩

/-! ### 2. Regime boundaries & clamped Metropolis extension (`circuits.tex:14`) -/

/-- **Regime-boundary witness (`circuits.tex:14`)**: outside the low-`p` domain
`p g / (1 - p g) * q g f ≤ 1` (here `G = Unit`, `F _ = Unit`, `p _ = 2/3`, `q _ _ = 1`,
`ℱ = Finset.univ`), the Case 1 acceptance expression equals `2 > 1` and the diagonal entry
`circuitMatrix p q ℱ ∅ ∅ = -1 < 0`, witnessing why the low-`p` domain guard is needed for
row-stochasticity. -/
theorem not_isStochasticMatrix_circuitMatrix_of_large_p :
    let G := Unit
    let F : G → Type := fun _ ↦ Unit
    let p : G → ℝ := fun _ ↦ 2 / 3
    let q : (g : G) → F g → ℝ := fun _ _ ↦ 1
    let ℱ : Finset (CircuitEvent G F) := Finset.univ
    let E₀ : ℱ := ⟨emptyCircuitEvent, Finset.mem_univ _⟩
    1 < circuitAccept p q emptyCircuitEvent ⟨(), ()⟩ ∧
      circuitMatrix p q ℱ E₀ E₀ < 0 ∧
      ¬ IsStochasticMatrix (circuitMatrix p q ℱ) := by
  intro G F p q ℱ E₀
  have hacc : circuitAccept p q emptyCircuitEvent ⟨(), ()⟩ = 2 := by
    rw [circuitAccept_case1 (by simp [CircuitEvent.activeGates_def])]
    norm_num [p, q]
  have hdiag : circuitMatrix p q ℱ E₀ E₀ = -1 := by
    rw [circuitMatrix_apply_self]
    have hcard : Fintype.card (Σ _ : G, F ()) = 1 := by simp [G, F]
    have huniv : (Finset.univ : Finset (Σ g : G, F g)) = {⟨(), ()⟩} := by
      ext ⟨u, v⟩; cases u; cases v; simp
    rw [huniv, Finset.sum_singleton, hcard]
    simp only [ℱ, Finset.mem_univ, ↓reduceIte, E₀, hacc]; norm_num
  refine ⟨by linarith, by linarith, fun hS ↦ ?_⟩
  linarith [hS.nonneg E₀ E₀]

/-- Sharpness witness for circuit-noise irreducibility: for `G = Fin 2`, `F _ = Unit`, and the
non-monotone failing set `ℱ = {e0, e1}` of single-gate fault events, `circuitMatrix p q ℱ`
is stochastic and reversible yet not irreducible. -/
theorem not_isIrreducible_circuitMatrix_two {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) :
    let G := Fin 2
    let F : G → Type := fun _ ↦ Unit
    let pVec : G → ℝ := fun _ ↦ p
    let q : (g : G) → F g → ℝ := fun _ _ ↦ 1
    let e0 : CircuitEvent G F := optionToCircuitEvent (fun g ↦ if g = 0 then some () else none)
    let e1 : CircuitEvent G F := optionToCircuitEvent (fun g ↦ if g = 1 then some () else none)
    let ℱ : Finset (CircuitEvent G F) := {e0, e1}
    let P := circuitMatrix pVec q ℱ
    IsStochasticMatrix P ∧
      IsReversibleMeasure P (condSubDist ℱ (circuitProb pVec q)) ∧
      ¬ P.IsIrreducible := by
  intro G F pVec q e0 e1 ℱ P
  have hp1 : ∀ g : G, pVec g < 1 := fun _ ↦ by dsimp [pVec]; linarith
  have hcase1 : ∀ g f, pVec g / (1 - pVec g) * q g f ≤ 1 := fun _ _ ↦ by
    dsimp [pVec, q]; rw [mul_one, div_le_one (by linarith)]; linarith
  have hS : IsStochasticMatrix P :=
    isStochasticMatrix_circuitMatrix ℱ (fun _ ↦ hp0.le) hp1 (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ le_rfl) hcase1
  refine ⟨hS, isReversibleMeasure_circuitMatrix pVec q ℱ hp1, fun hirr ↦ ?_⟩
  have he0_0 : circuitEventToOption e0 0 = some () :=
    (circuitEventToOption_eq_some_iff e0 0 ()).mpr (by simp [e0])
  have he0_1 : circuitEventToOption e0 1 = none :=
    (circuitEventToOption_eq_none_iff e0 1).mpr (by simp [e0, mem_activeGates])
  have he1_0 : circuitEventToOption e1 0 = none :=
    (circuitEventToOption_eq_none_iff e1 0).mpr (by simp [e1, mem_activeGates])
  have he1_1 : circuitEventToOption e1 1 = some () :=
    (circuitEventToOption_eq_some_iff e1 1 ()).mpr (by simp [e1])
  let E₀ : ℱ := ⟨e0, Finset.mem_insert_self e0 {e1}⟩
  let E₁ : ℱ := ⟨e1, Finset.mem_insert_of_mem (Finset.mem_singleton_self e1)⟩
  have hE01 : E₀ ≠ E₁ := fun h ↦ by
    have h0 := congrFun (congrArg circuitEventToOption (congrArg Subtype.val h)) 0
    dsimp [E₀, E₁] at h0; rw [he0_0, he1_0] at h0; cases h0
  have hmem_ne : ∀ X ∈ ℱ, circuitEventToOption X 0 ≠ circuitEventToOption X 1 := by
    intro X hX; simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> simp [he0_0, he0_1, he1_0, he1_1]
  have hstep_not : ∀ (E : ℱ) (e : Σ g : G, F g), circuitStep E.1 e ∉ ℱ := by
    rintro ⟨E, hE⟩ ⟨g, u⟩ hmem; cases u
    refine hmem_ne _ hmem ?_
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl
    · revert g; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        simp [circuitEventToOption_circuitStep, he0_0, he0_1]
    · revert g; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        simp [circuitEventToOption_circuitStep, he1_0, he1_1]
  have hP_one : P = 1 := by
    ext E E'
    by_cases hEq : E = E'
    · subst hEq; rw [Matrix.one_apply_eq]; dsimp only [P]; rw [circuitMatrix_apply_self]
      rw [Finset.sum_eq_zero fun e _ ↦ by simp [hstep_not E e], mul_zero, sub_zero]
    · rw [Matrix.one_apply_ne hEq]
      exact circuitMatrix_apply_of_no_step hEq fun ⟨e, he⟩ ↦ hstep_not E e (he ▸ E'.2)
  obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg).mp hirr E₀ E₁
  rw [hP_one, one_pow, Matrix.one_apply_ne hE01] at hk
  exact lt_irrefl 0 hk

/-- Clamped Metropolis-Hastings transition matrix on `↥ℱ` valid for all `0 < p g < 1`. -/
noncomputable def circuitMetropolisMatrix (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (ℱ : Finset (CircuitEvent G F)) : Matrix ℱ ℱ ℝ :=
  fun E E' ↦
    if E = E' then
      1 - (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ *
        ∑ e : Σ g : G, F g,
          if circuitStep E.1 e ∈ ℱ then circuitMetropolisAccept p q E.1 e else 0
    else if hex : ∃ e : Σ g : G, F g, circuitStep E.1 e = E'.1 then
      (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * circuitMetropolisAccept p q E.1 (Classical.choose hex)
    else 0

theorem circuitMetropolisMatrix_apply_step {p : G → ℝ} {q : (g : G) → F g → ℝ}
    {ℱ : Finset (CircuitEvent G F)} {E E' : ℱ} {e : Σ g : G, F g}
    (hstep : circuitStep E.1 e = E'.1) :
    circuitMetropolisMatrix p q ℱ E E' =
      (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * circuitMetropolisAccept p q E.1 e :=
  stepMetropolisMatrix_apply_step hstep

/-- `circuitMetropolisMatrix` is row-stochastic for all `0 < p g < 1` and `0 ≤ q g f ≤ 1`. -/
theorem isStochasticMatrix_circuitMetropolisMatrix [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1) :
    IsStochasticMatrix (circuitMetropolisMatrix p q ℱ) := by
  refine isStochasticMatrix_stepMetropolisMatrix ℱ fun E e ↦ ?_
  by_cases h1 : e.1 ∉ E.activeGates
  · rw [circuitMetropolisAccept_case1 h1]
    exact ⟨le_min zero_le_one
      (mul_nonneg (div_nonneg (hp0 e.1).le (sub_nonneg.mpr (hp1 e.1).le)) (hq0 e.1 e.2)),
      min_le_left _ _⟩
  · by_cases h2 : e ∈ E.pairs
    · rw [circuitMetropolisAccept_case2_1 h2]
      exact ⟨le_min zero_le_one
        (div_nonneg (sub_nonneg.mpr (hp1 e.1).le) (mul_nonneg (hp0 e.1).le (hq0 e.1 e.2))),
        min_le_left _ _⟩
    · rw [circuitMetropolisAccept_case2_2 (not_not.mp h1) h2]
      exact ⟨hq0 e.1 e.2, hq1 e.1 e.2⟩

/-- Detailed balance (`IsReversibleMeasure`) for the clamped `circuitMetropolisMatrix` across all
`0 < p g < 1`. -/
theorem isReversibleMeasure_circuitMetropolisMatrix {p : G → ℝ} {q : (g : G) → F g → ℝ}
    (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1) (hq0 : ∀ g f, 0 < q g f) :
    IsReversibleMeasure (circuitMetropolisMatrix p q ℱ) (condSubDist ℱ (circuitProb p q)) :=
  isReversibleMeasure_stepMetropolisMatrix p q ℱ
    (circuitMetropolisAccept_reverse_bal p q hp0 hp1 hq0)

/-- Stationarity of `condSubDist ℱ (circuitProb p q)` for the clamped `circuitMetropolisMatrix`
across all `0 < p g < 1`, `0 < q g f ≤ 1`. -/
theorem isStationaryMeasure_circuitMetropolisMatrix [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1) :
    IsStationaryMeasure (circuitMetropolisMatrix p q ℱ) (condSubDist ℱ (circuitProb p q)) :=
  (isReversibleMeasure_circuitMetropolisMatrix ℱ hp0 hp1 hq0).isStationaryMeasure
    (isStochasticMatrix_circuitMetropolisMatrix ℱ hp0 hp1 (fun g f ↦ (hq0 g f).le) hq1)

/-- When `(p g / (1 - p g)) * q g f ≤ 1` for all `g, f`, `circuitMetropolisMatrix` coincides
entrywise with `circuitMatrix`. -/
theorem circuitMetropolisMatrix_eq_circuitMatrix_of_le_one
    {p : G → ℝ} {q : (g : G) → F g → ℝ} (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1) (hq0 : ∀ g f, 0 < q g f)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1) :
    circuitMetropolisMatrix p q ℱ = circuitMatrix p q ℱ := by
  have hacc : circuitMetropolisAccept p q = circuitAccept p q := funext fun E ↦ funext fun e ↦
    circuitMetropolisAccept_eq_circuitAccept_of_le_one
      (hp0 e.1) (hp1 e.1) (hq0 e.1 e.2) (hcase1 e.1 e.2)
  change stepMetropolisMatrix (circuitMetropolisAccept p q) ℱ =
    stepMetropolisMatrix (circuitAccept p q) ℱ
  rw [hacc]

end CircuitMetropolis

attribute [nolint defsWithUnderscore]
  circuitMatrix circuitMetropolisMatrix

end Papers.arxiv_2509_13678

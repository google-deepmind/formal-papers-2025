module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2510_12531.SkellamProcesses

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# Interacting Skellam-Type Vector Processes: Kolmogorov ODE and Complex PGFs

First part of the Section 2 analysis of the two-group interacting Skellam-type vector point
process $(N_1, N_2)$ of Cinque and Orsingher (*Interacting point processes*, `arXiv:2510.12531`),
proved under standard Lean axioms directly from `IsInteractingSkellamProcess`:
- instantaneous PGF exponents (`interactingSkellamExponentComplex`, `interactingSkellamExponent`)
  and Kolmogorov state equation `(2.2)` (`hasDerivWithinAt_interactingSkellam_pmf`,
  `hasDerivAt_interactingSkellam_pmf`);
- joint complex PGF ODE `(2.3)` and explicit marginal/increment PGFs `(2.4)`–`(2.5)` on the unit
  torus (`hasDerivWithinAt_interactingSkellam_complexPGF`,
  `hasDerivAt_interactingSkellam_complexPGF`, `interactingSkellam_complexPGF_eval`,
  `interactingSkellam_complexPGF_sub`).

## Source correspondence

- Equation `(2.2)`, lines 212–218.
- Equations `(2.3)`–`(2.5)`, lines 219–240.

## Formalization Notes

- Equation `(2.2)` (line 217): subscript `p_{h-1+k+1}(t)` repaired to `p_{h-1,k+1}(t)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. Exponents and Kolmogorov state equation `(2.2)` -/

lemma interactingSkellamStep_eq :
    interactingSkellamStep 0 = (1, 1) ∧ interactingSkellamStep 1 = (-1, -1) ∧
    interactingSkellamStep 2 = (1, -1) ∧ interactingSkellamStep 3 = (-1, 1) ∧
    interactingSkellamStep 4 = (1, 0) ∧ interactingSkellamStep 5 = (0, 1) ∧
    interactingSkellamStep 6 = (-1, 0) ∧ interactingSkellamStep 7 = (0, -1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma interactingSkellamRate_eq (l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ : ℝ → ℝ) (s : ℝ) :
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 0 s = l₁ s * l₂ s ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 1 s = m₁ s * m₂ s ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 2 s = l₁ s * m₂ s + e₂₁ s ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 3 s = m₁ s * l₂ s + e₁₂ s ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 4 s = l₁ s * d₂ s ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 5 s = d₁ s * l₂ s ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 6 s = m₁ s * d₂ s ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 7 s = d₁ s * m₂ s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Complex instantaneous PGF exponent
$R_{\mathbb{C}}(s, z_1, z_2) = \sum_{j=0}^{7} r_j(s)\bigl(1 - z_1^{d_{j,1}} z_2^{d_{j,2}}\bigr)$
of the two-group interacting Skellam-type process. -/
def interactingSkellamExponentComplex
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) (s : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  ∑ j : Fin 8, (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j s : ℂ) *
    (1 - z₁ ^ (interactingSkellamStep j).1 * z₂ ^ (interactingSkellamStep j).2)

lemma interactingSkellamExponentComplex_def
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) (s : ℝ) (z₁ z₂ : ℂ) :
    interactingSkellamExponentComplex lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ s z₁ z₂ =
      ∑ j : Fin 8, (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j s : ℂ) *
        (1 - z₁ ^ (interactingSkellamStep j).1 * z₂ ^ (interactingSkellamStep j).2) := by rfl

/-- Explicit eight-direction expansion of `interactingSkellamExponentComplex`. -/
theorem interactingSkellamExponentComplex_eq
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) (s : ℝ) (z₁ z₂ : ℂ) :
    interactingSkellamExponentComplex lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ s z₁ z₂ =
      (lam₁ s * lam₂ s : ℂ) * (1 - z₁ * z₂) + (mu₁ s * mu₂ s : ℂ) * (1 - 1 / (z₁ * z₂)) +
        (lam₁ s * mu₂ s + eta₂₁ s : ℂ) * (1 - z₁ / z₂) +
        (mu₁ s * lam₂ s + eta₁₂ s : ℂ) * (1 - z₂ / z₁) +
        (lam₁ s * delta₂ s : ℂ) * (1 - z₁) + (delta₁ s * lam₂ s : ℂ) * (1 - z₂) +
        (mu₁ s * delta₂ s : ℂ) * (1 - 1 / z₁) + (delta₁ s * mu₂ s : ℂ) * (1 - 1 / z₂) := by
  rcases interactingSkellamStep_eq with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rcases interactingSkellamRate_eq lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ s with
    ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  rw [interactingSkellamExponentComplex_def, Fin.sum_univ_eight,
    h0, h1, h2, h3, h4, h5, h6, h7, r0, r1, r2, r3, r4, r5, r6, r7]
  simp only [zpow_one, zpow_neg, zpow_zero, div_eq_mul_inv, mul_inv, one_mul, mul_one,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Real instantaneous PGF exponent
$R(s, u, v) = \sum_{j=0}^{7} r_j(s)\bigl(1 - u^{d_{j,1}} v^{d_{j,2}}\bigr)$
of the two-group interacting Skellam-type process. -/
def interactingSkellamExponent
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) (s u v : ℝ) : ℝ :=
  ∑ j : Fin 8, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j s *
    (1 - u ^ (interactingSkellamStep j).1 * v ^ (interactingSkellamStep j).2)

lemma interactingSkellamExponent_def
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) (s u v : ℝ) :
    interactingSkellamExponent lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ s u v =
      ∑ j : Fin 8, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j s *
        (1 - u ^ (interactingSkellamStep j).1 * v ^ (interactingSkellamStep j).2) := by rfl

/-- Explicit eight-direction expansion of `interactingSkellamExponent`. -/
theorem interactingSkellamExponent_eq
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) (s u v : ℝ) :
    interactingSkellamExponent lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ s u v =
      lam₁ s * lam₂ s * (1 - u * v) + mu₁ s * mu₂ s * (1 - 1 / (u * v)) +
        (lam₁ s * mu₂ s + eta₂₁ s) * (1 - u / v) + (mu₁ s * lam₂ s + eta₁₂ s) * (1 - v / u) +
        lam₁ s * delta₂ s * (1 - u) + delta₁ s * lam₂ s * (1 - v) +
        mu₁ s * delta₂ s * (1 - 1 / u) + delta₁ s * mu₂ s * (1 - 1 / v) := by
  rcases interactingSkellamStep_eq with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rcases interactingSkellamRate_eq lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ s with
    ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  rw [interactingSkellamExponent_def, Fin.sum_univ_eight,
    h0, h1, h2, h3, h4, h5, h6, h7, r0, r1, r2, r3, r4, r5, r6, r7]
  simp only [zpow_one, zpow_neg, zpow_zero, div_eq_mul_inv, mul_inv, one_mul, mul_one]
  ring

/-- On real arguments $(u, v)$, `interactingSkellamExponentComplex` casts
`interactingSkellamExponent`. -/
theorem interactingSkellamExponentComplex_ofReal
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) (s u v : ℝ) :
    interactingSkellamExponentComplex lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ s u v =
      (interactingSkellamExponent lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ s u v : ℂ) := by
  rw [interactingSkellamExponentComplex_def, interactingSkellamExponent_def]; push_cast; rfl

section ProcessODE

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
  {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ}

lemma interactingSkellamRate_continuousOn
    (hc_l₁ : ContinuousOn lam₁ (Ici 0)) (hc_l₂ : ContinuousOn lam₂ (Ici 0))
    (hc_m₁ : ContinuousOn mu₁ (Ici 0)) (hc_m₂ : ContinuousOn mu₂ (Ici 0))
    (hc_d₁ : ContinuousOn delta₁ (Ici 0)) (hc_d₂ : ContinuousOn delta₂ (Ici 0))
    (hc_e₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_e₂₁ : ContinuousOn eta₂₁ (Ici 0)) (j : Fin 8) :
    ContinuousOn
      (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j) (Ici 0) := by
  fin_cases j
  · exact hc_l₁.mul hc_l₂
  · exact hc_m₁.mul hc_m₂
  · exact (hc_l₁.mul hc_m₂).add hc_e₂₁
  · exact (hc_m₁.mul hc_l₂).add hc_e₁₂
  · exact hc_l₁.mul hc_d₂
  · exact hc_d₁.mul hc_l₂
  · exact hc_m₁.mul hc_d₂
  · exact hc_d₁.mul hc_m₂

private lemma hasDerivAt_of_hasDerivWithinAt_Ici {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hderiv : ∀ τ ≥ 0, HasDerivWithinAt f (g τ) (Ici τ) τ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt f (g t) t := by
  let F : ℝ → ℝ := fun τ ↦ f 0 + cumulativeRate g 0 τ
  have hF_cont : ContinuousOn F (Ici 0) := continuousOn_const.add
    (continuousOn_cumulativeRate fun τ _ ↦ integrableOn_Ioc_of_continuousOn_Ici hg_cont τ)
  have heq : ∀ τ ≥ 0, f τ = F τ := fun τ hτ ↦ by
    have h0 := eq_const_of_hasDerivWithinAt_Ici_zero (f := fun y ↦ f y - F y) hτ
      ((hf_cont.sub hF_cont).mono Icc_subset_Ici_self) fun x hx ↦
        ((hderiv x hx.1).sub ((hasDerivWithinAt_cumulativeRate hg_cont hx.1).const_add (f 0))
          |>.congr_deriv (sub_self (g x)))
    have hF0 : F 0 = f 0 := by simp [F]
    linarith
  refine ((hasDerivAt_cumulativeRate hg_cont ht).const_add (f 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ (hτ : 0 < τ) using heq τ hτ.le

private lemma hasDerivAt_of_hasDerivWithinAt_Ici_complex {f g : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hderiv : ∀ τ ≥ 0, HasDerivWithinAt f (g τ) (Ici τ) τ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt f (g t) t := by
  have hre := hasDerivAt_of_hasDerivWithinAt_Ici (Complex.continuous_re.comp_continuousOn hf_cont)
    (Complex.continuous_re.comp_continuousOn hg_cont)
    (fun τ hτ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt τ (hderiv τ hτ)) ht
  have him := hasDerivAt_of_hasDerivWithinAt_Ici (Complex.continuous_im.comp_continuousOn hf_cont)
    (Complex.continuous_im.comp_continuousOn hg_cont)
    (fun τ hτ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt τ (hderiv τ hτ)) ht
  exact ((hre.ofReal_comp.add (him.ofReal_comp.mul_const Complex.I)).congr_deriv
    (Complex.re_add_im (g t))).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ (Complex.re_add_im (f τ)).symm)

private lemma continuousOn_Ici_of_left_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} (hleft : ∀ τ > 0, Tendsto f (𝓝[<] τ) (𝓝 (f τ)))
    (hright : ∀ τ ≥ 0, HasDerivWithinAt f (g τ) (Ici τ) τ) : ContinuousOn f (Ici 0) := by
  intro τ (hτ : 0 ≤ τ)
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · exact (hright 0 le_rfl).continuousWithinAt
  · refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, ← nhdsWithin_univ, ← Iio_union_Ici (a := τ), nhdsWithin_union]
    exact (hleft τ hpos).sup (hright τ hτ).continuousWithinAt

private lemma hasDerivWithinAt_shift_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {d : E} {t : ℝ} (hd : HasDerivWithinAt (fun δ ↦ f (t + δ)) d (Ici 0) 0) :
    HasDerivWithinAt f d (Ici t) t := by
  have hd' : HasDerivWithinAt (fun δ ↦ f (t + δ)) d (Ici 0) ((fun x ↦ x - t) t) := by
    dsimp only; rwa [sub_self]
  have hsub : HasDerivWithinAt (fun x : ℝ ↦ x - t) 1 (Ici t) t := by
    simpa only [id_eq] using (hasDerivWithinAt_id t (Ici t)).sub_const t
  have hcomp : HasDerivWithinAt (fun x ↦ f (t + (x - t))) d (Ici t) t :=
    (hd'.scomp (h := fun x ↦ x - t) t hsub
      fun τ (hτ : t ≤ τ) ↦ sub_nonneg.mpr hτ).congr_deriv (one_smul ℝ d)
  refine hcomp.congr_of_eventuallyEq_of_mem (Eventually.of_forall fun τ ↦ ?_) self_mem_Ici
  dsimp only; rw [add_sub_cancel]

private lemma setIntegral_iUnion_fintype_disjoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ : Type*} [Fintype κ] {A : κ → Set Ω}
    (hmA : ∀ j, MeasurableSet (A j)) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    {f : Ω → E} (hf : Integrable f P) :
    (∫ ω in ⋃ j : κ, A j, f ω ∂P) = ∑ j : κ, ∫ ω in A j, f ω ∂P := by
  classical
  have hfin : ∀ s : Finset κ, (∫ ω in ⋃ j ∈ s, A j, f ω ∂P) = ∑ j ∈ s, ∫ ω in A j, f ω ∂P := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
        setIntegral_union (Set.disjoint_iUnion₂_right.mpr fun b hb ↦
          hdisj (fun hab : a = b ↦ ha (hab ▸ hb)))
          (s.measurableSet_biUnion fun b _ ↦ hmA b) hf.integrableOn hf.integrableOn, ih]
  simpa using hfin Finset.univ

lemma hasIndepIncrements_interactingSkellam_centered
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) :
    HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N₁ t ω - n₁, N₂ t ω - n₂)) P := by
  rcases (isInteractingSkellamProcess_iff ..).mp hproc with ⟨_, _, _, hind, _⟩
  intro k grid hmono
  refine (hind k grid hmono).congr fun i ↦ Eventually.of_forall fun ω ↦ ?_
  ext <;> dsimp <;> ring

private lemma indepFun_eval_sub
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    {s τ : ℝ} (hs : 0 ≤ s) (hsτ : s ≤ τ) :
    IndepFun (fun ω ↦ (N₁ s ω, N₂ s ω))
      (fun ω ↦ (N₁ τ ω - N₁ s ω, N₂ τ ω - N₂ s ω)) P := by
  rcases (isInteractingSkellamProcess_iff ..).mp hproc with ⟨_, hm, h0, _⟩
  let s_nn : ℝ≥0 := ⟨s, hs⟩
  let τ_nn : ℝ≥0 := ⟨τ, hs.trans hsτ⟩
  let I : Finset ℝ≥0 := {s_nn}
  have hmX : ∀ u : ℝ≥0, Measurable (fun ω ↦ (N₁ u ω - n₁, N₂ u ω - n₂)) := fun u ↦
    (((hm u.2).1.sub measurable_const).prodMk ((hm u.2).2.sub measurable_const))
  have h0X : ∀ᵐ ω ∂P, (N₁ (0 : ℝ≥0) ω - n₁, N₂ (0 : ℝ≥0) ω - n₂) = 0 := by
    filter_upwards [h0] with ω ⟨h1, h2⟩; change (N₁ 0 ω - n₁, N₂ 0 ω - n₂) = (0, 0)
    rw [h1, h2, sub_self, sub_self]
  have hind := (hasIndepIncrements_interactingSkellam_centered hproc).indepFun_finset_sub hmX h0X I
    (by simp [I]) (show s_nn ≤ τ_nn from hsτ)
  let g₁ : (I → ℤ × ℤ) → ℤ × ℤ := fun f ↦
    ((f ⟨s_nn, Finset.mem_singleton_self _⟩).1 + n₁, (f ⟨s_nn, Finset.mem_singleton_self _⟩).2 + n₂)
  have hmg₁ : Measurable g₁ :=
    (((measurable_fst.comp (measurable_pi_apply _)).add measurable_const).prodMk
      ((measurable_snd.comp (measurable_pi_apply _)).add measurable_const))
  refine (hind.comp hmg₁ measurable_id).congr (Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun ω ↦ ?_)
  · exact Prod.ext (sub_add_cancel (N₁ s ω) n₁) (sub_add_cancel (N₂ s ω) n₂)
  · exact Prod.ext (sub_sub_sub_cancel_right (N₁ τ ω) (N₁ s ω) n₁)
      (sub_sub_sub_cancel_right (N₂ τ ω) (N₂ s ω) n₂)

private lemma integral_inc_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) {f : Ω → E} (hf : Integrable f P) :
    MeasurableSet {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω} ∧
      (∀ j : Fin 8, MeasurableSet {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
        N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2}) ∧
      MeasurableSet {ω | (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω) ≠ (0, 0) ∧
        ∀ j : Fin 8, (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω) ≠ interactingSkellamStep j} ∧
      (∫ ω, f ω ∂P) =
        (∫ ω in {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω}, f ω ∂P) +
        (∑ j : Fin 8, ∫ ω in {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
          N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2}, f ω ∂P) +
        ∫ ω in {ω | (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω) ≠ (0, 0) ∧
          ∀ j : Fin 8, (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω) ≠ interactingSkellamStep j},
          f ω ∂P := by
  rcases (isInteractingSkellamProcess_iff ..).mp hproc with ⟨_, hm, _⟩
  have hm_t := hm ht; have hm_td := hm (by linarith : 0 ≤ t + δ)
  let D : Ω → ℤ × ℤ := fun ω ↦ (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω)
  have hmD : Measurable D := (hm_td.1.sub hm_t.1).prodMk (hm_td.2.sub hm_t.2)
  let A0 : Set Ω := {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω}
  let Aj : Fin 8 → Set Ω := fun j ↦ {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
    N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2}
  let Aoth : Set Ω := {ω | D ω ≠ (0, 0) ∧ ∀ j : Fin 8, D ω ≠ interactingSkellamStep j}
  have hmA0 : MeasurableSet A0 := by
    rw [show A0 = D ⁻¹' {(0, 0)} by ext ω; simp [A0, D, sub_eq_zero]]
    exact hmD (measurableSet_singleton _)
  have hmAj : ∀ j, MeasurableSet (Aj j) := fun j ↦ by
    rw [show Aj j = D ⁻¹' {interactingSkellamStep j} by ext ω; simp [Aj, D, Prod.ext_iff]]
    exact hmD (measurableSet_singleton _)
  have hmAoth : MeasurableSet Aoth := by
    rw [show Aoth = (A0 ∪ ⋃ j : Fin 8, Aj j)ᶜ by
      ext ω; dsimp only [Aoth, D]; simp [A0, Aj, sub_eq_zero, Prod.ext_iff]]
    exact (hmA0.union (MeasurableSet.iUnion hmAj)).compl
  have hdisj_j : Pairwise fun i j ↦ Disjoint (Aj i) (Aj j) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω hi hj ↦ hij (interactingSkellamStep_injective
      (Prod.ext (hi.1.symm.trans hj.1) (hi.2.symm.trans hj.2)))
  have hdisj_0 : Disjoint A0 (⋃ j : Fin 8, Aj j) :=
    Set.disjoint_left.mpr fun ω h0 hj ↦ by
      rcases Set.mem_iUnion.mp hj with ⟨j, hj'⟩
      exact interactingSkellamStep_ne_zero j (Prod.ext
        (hj'.1.symm.trans (sub_eq_zero.mpr h0.1)) (hj'.2.symm.trans (sub_eq_zero.mpr h0.2)))
  have hdisj_rem : Disjoint (A0 ∪ ⋃ j : Fin 8, Aj j) Aoth :=
    Set.disjoint_left.mpr fun ω h01 hrem ↦ h01.elim
      (fun h0 ↦ hrem.1 (Prod.ext (sub_eq_zero.mpr h0.1) (sub_eq_zero.mpr h0.2))) fun hj ↦ by
        rcases Set.mem_iUnion.mp hj with ⟨j, hj'⟩; exact hrem.2 j (Prod.ext hj'.1 hj'.2)
  have huniv : (A0 ∪ ⋃ j : Fin 8, Aj j) ∪ Aoth = Set.univ := by
    ext ω; simp only [mem_union, mem_univ, iff_true]
    by_cases hin : ω ∈ A0 ∪ ⋃ j : Fin 8, Aj j
    · exact Or.inl hin
    · right; simp only [A0, Aj, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hin
      exact ⟨fun h0 ↦ hin.1 ⟨sub_eq_zero.mp (congrArg Prod.fst h0),
        sub_eq_zero.mp (congrArg Prod.snd h0)⟩,
        fun j hj ↦ hin.2 j ⟨congrArg Prod.fst hj, congrArg Prod.snd hj⟩⟩
  refine ⟨hmA0, hmAj, hmAoth, ?_⟩
  rw [← setIntegral_univ, ← huniv,
    setIntegral_union hdisj_rem hmAoth hf.integrableOn hf.integrableOn,
    setIntegral_union hdisj_0 (MeasurableSet.iUnion hmAj) hf.integrableOn hf.integrableOn,
    setIntegral_iUnion_fintype_disjoint hmAj hdisj_j hf]

/-- Right-derivative Kolmogorov forward state equation for
$p_{h,k}(t) = P(N_1(t) = h, N_2(t) = k)$ on $[0, \infty)$. -/
theorem hasDerivWithinAt_interactingSkellam_pmf
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (h k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k})
      (-(interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t) *
          P.real {ω | N₁ t ω = h ∧ N₂ t ω = k} +
        lam₁ t * lam₂ t * P.real {ω | N₁ t ω = h - 1 ∧ N₂ t ω = k - 1} +
        mu₁ t * mu₂ t * P.real {ω | N₁ t ω = h + 1 ∧ N₂ t ω = k + 1} +
        lam₁ t * delta₂ t * P.real {ω | N₁ t ω = h - 1 ∧ N₂ t ω = k} +
        delta₁ t * lam₂ t * P.real {ω | N₁ t ω = h ∧ N₂ t ω = k - 1} +
        mu₁ t * delta₂ t * P.real {ω | N₁ t ω = h + 1 ∧ N₂ t ω = k} +
        delta₁ t * mu₂ t * P.real {ω | N₁ t ω = h ∧ N₂ t ω = k + 1} +
        (lam₁ t * mu₂ t + eta₂₁ t) * P.real {ω | N₁ t ω = h - 1 ∧ N₂ t ω = k + 1} +
        (mu₁ t * lam₂ t + eta₁₂ t) * P.real {ω | N₁ t ω = h + 1 ∧ N₂ t ω = k - 1})
      (Ici t) t := by
  have hother := hproc.hasDerivWithinAt_other ht
  rcases (isInteractingSkellamProcess_iff P N₁ N₂ n₁ n₂
    lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁).mp hproc with ⟨hP, hm, _, _, _, hstep_d⟩
  let p : ℤ → ℤ → ℝ → ℝ := fun a b τ ↦ P.real {ω | N₁ τ ω = a ∧ N₂ τ ω = b}
  let Erem : ℝ → Set Ω := fun δ ↦ {ω | (N₁ (t + δ) ω = h ∧ N₂ (t + δ) ω = k) ∧
    (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω) ≠ (0, 0) ∧
    ∀ j : Fin 8, (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω) ≠ interactingSkellamStep j}
  have hrem_d : HasDerivWithinAt (fun δ ↦ P.real (Erem δ)) 0 (Ici 0) 0 := by
    have hrem0 : P.real (Erem 0) = 0 := by
      rw [show Erem 0 = ∅ by ext ω; simp [Erem], measureReal_empty]
    have hother0 : P.real {ω | (N₁ (t + 0) ω - N₁ t ω, N₂ (t + 0) ω - N₂ t ω) ≠ (0, 0) ∧
        ∀ j : Fin 8, (N₁ (t + 0) ω - N₁ t ω, N₂ (t + 0) ω - N₂ t ω) ≠
          interactingSkellamStep j} = 0 := by
      rw [show {ω : Ω | (N₁ (t + 0) ω - N₁ t ω, N₂ (t + 0) ω - N₂ t ω) ≠ (0, 0) ∧
          ∀ j : Fin 8, (N₁ (t + 0) ω - N₁ t ω, N₂ (t + 0) ω - N₂ t ω) ≠
            interactingSkellamStep j} = ∅ by ext ω; simp, measureReal_empty]
    exact hasDerivWithinAt_Ici_of_squeeze hrem0.symm (hother0.trans hrem0.symm)
      (fun _ _ ↦ measureReal_nonneg) (fun δ _ ↦ measureReal_mono fun _ hω ↦ hω.2)
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)) hother
  have hsum_d := (((hstep_d ht).2.const_mul (p h k t)).add
    (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦ ((hstep_d ht).1 j).const_mul
      (p (h - (interactingSkellamStep j).1) (k - (interactingSkellamStep j).2) t))).add hrem_d
  have hdecomp : ∀ δ ≥ 0, p h k (t + δ) =
      p h k t * P.real {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω} +
        (∑ j : Fin 8, p (h - (interactingSkellamStep j).1) (k - (interactingSkellamStep j).2) t *
          P.real {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
            N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2}) + P.real (Erem δ) := by
    intro δ hδ
    have hm_td := hm (by linarith : 0 ≤ t + δ)
    let E : Set Ω := {ω | N₁ (t + δ) ω = h ∧ N₂ (t + δ) ω = k}
    have hmE : MeasurableSet E :=
      (hm_td.1 (measurableSet_singleton h)).inter (hm_td.2 (measurableSet_singleton k))
    have hsplit_all := integral_inc_split hproc ht hδ ((integrable_const (1 : ℝ)).indicator hmE)
    rcases hsplit_all with ⟨hmA0, hmAj, hmAoth, hsplit⟩
    have hind_int : ∀ {S : Set Ω}, MeasurableSet S →
        (∫ ω in S, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) = P.real (E ∩ S) := fun {S} _ ↦ by
      rw [setIntegral_indicator hmE, setIntegral_const, smul_eq_mul, mul_one, inter_comm]
    rw [integral_indicator hmE, setIntegral_const, smul_eq_mul, mul_one,
      hind_int hmA0, hind_int hmAoth] at hsplit
    have hind_mul := indepFun_iff_measure_inter_preimage_eq_mul.mp
      (indepFun_eval_sub hproc ht (by linarith : t ≤ t + δ))
    have hfac : ∀ (a b d₁ d₂ : ℤ) (S : Set Ω),
        S = (fun ω ↦ (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω)) ⁻¹' {(d₁, d₂)} →
        h = a + d₁ → k = b + d₂ → P.real (E ∩ S) = p a b t * P.real S := by
      intro a b d₁ d₂ S hS ha hb
      have hset : E ∩ S = (fun ω ↦ (N₁ t ω, N₂ t ω)) ⁻¹' {(a, b)} ∩
          (fun ω ↦ (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω)) ⁻¹' {(d₁, d₂)} := by
        rw [hS]; ext ω
        simp only [E, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, Prod.ext_iff]
        omega
      rw [hset, measureReal_def, hind_mul _ _ (measurableSet_singleton _)
        (measurableSet_singleton _), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        ← hS]
      congr 1; dsimp [p]; congr 1; ext ω; simp [Prod.ext_iff]
    have h0 := hfac h k 0 0 {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω}
      (by ext ω; simp [sub_eq_zero]) (by omega) (by omega)
    have hj : ∀ j : Fin 8, P.real (E ∩ {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
        N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2}) =
      p (h - (interactingSkellamStep j).1) (k - (interactingSkellamStep j).2) t *
        P.real {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
          N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2} := fun j ↦
      hfac (h - (interactingSkellamStep j).1) (k - (interactingSkellamStep j).2)
        (interactingSkellamStep j).1 (interactingSkellamStep j).2
        {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
          N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2}
        (by ext ω; simp [Prod.ext_iff]) (by omega) (by omega)
    change P.real E = _
    rw [hsplit, h0]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hind_int (hmAj j), hj j]
  have hd_zero := hsum_d.congr_of_eventuallyEq_of_mem
    (by filter_upwards [self_mem_nhdsWithin] with δ hδ using hdecomp δ hδ) self_mem_Ici
  rcases interactingSkellamStep_eq with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
  rcases interactingSkellamRate_eq lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t with
    ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  refine (hasDerivWithinAt_shift_Ici hd_zero).congr_deriv ?_
  rw [Fin.sum_univ_eight, s0, s1, s2, s3, s4, s5, s6, s7, r0, r1, r2, r3, r4, r5, r6, r7]
  dsimp only [p]; simp only [sub_neg_eq_add, sub_zero]; ring

private lemma continuousOn_interactingSkellam_pmf
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) (h k : ℤ) :
    ContinuousOn (fun τ ↦ P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k}) (Ici 0) := by
  rcases (isInteractingSkellamProcess_iff P N₁ N₂ n₁ n₂
    lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁).mp hproc with ⟨hP, hm, _, _, hleft, _⟩
  refine continuousOn_Ici_of_left_of_hasDerivWithinAt (fun τ hτ ↦ ?_)
    (fun τ hτ ↦ hasDerivWithinAt_interactingSkellam_pmf hproc h k hτ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (hleft hτ)
  filter_upwards [Ioo_mem_nhdsLT hτ] with s hs
  have hle : ∀ u v : ℝ, (∀ ω, N₁ τ ω - N₁ s ω = 0 → N₂ τ ω - N₂ s ω = 0 →
      N₁ u ω = h → N₂ u ω = k → N₁ v ω = h ∧ N₂ v ω = k) →
      P.real {ω | N₁ u ω = h ∧ N₂ u ω = k} ≤ P.real {ω | N₁ v ω = h ∧ N₂ v ω = k} +
        P.real {ω | N₁ τ ω - N₁ s ω ≠ 0 ∨ N₂ τ ω - N₂ s ω ≠ 0} := fun u v huv ↦ by
    refine (measureReal_mono (s₁ := {ω | N₁ u ω = h ∧ N₂ u ω = k})
      (s₂ := {ω | N₁ v ω = h ∧ N₂ v ω = k} ∪ {ω | N₁ τ ω - N₁ s ω ≠ 0 ∨ N₂ τ ω - N₂ s ω ≠ 0})
      fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_cases hj : N₁ τ ω - N₁ s ω ≠ 0 ∨ N₂ τ ω - N₂ s ω ≠ 0
    · exact Or.inr hj
    · push Not at hj; exact Or.inl (huv ω hj.1 hj.2 hω.1 hω.2)
  have hle1 := hle s τ fun _ h1 h2 hs1 hs2 ↦ ⟨by omega, by omega⟩
  have hle2 := hle τ s fun _ h1 h2 hτ1 hτ2 ↦ ⟨by omega, by omega⟩
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Two-sided Kolmogorov forward state equation on $(0, \infty)$ when all rate functions are
continuous on $[0, \infty)$. -/
theorem hasDerivAt_interactingSkellam_pmf
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (h k : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k})
      (-(interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t) *
          P.real {ω | N₁ t ω = h ∧ N₂ t ω = k} +
        lam₁ t * lam₂ t * P.real {ω | N₁ t ω = h - 1 ∧ N₂ t ω = k - 1} +
        mu₁ t * mu₂ t * P.real {ω | N₁ t ω = h + 1 ∧ N₂ t ω = k + 1} +
        lam₁ t * delta₂ t * P.real {ω | N₁ t ω = h - 1 ∧ N₂ t ω = k} +
        delta₁ t * lam₂ t * P.real {ω | N₁ t ω = h ∧ N₂ t ω = k - 1} +
        mu₁ t * delta₂ t * P.real {ω | N₁ t ω = h + 1 ∧ N₂ t ω = k} +
        delta₁ t * mu₂ t * P.real {ω | N₁ t ω = h ∧ N₂ t ω = k + 1} +
        (lam₁ t * mu₂ t + eta₂₁ t) * P.real {ω | N₁ t ω = h - 1 ∧ N₂ t ω = k + 1} +
        (mu₁ t * lam₂ t + eta₁₂ t) * P.real {ω | N₁ t ω = h + 1 ∧ N₂ t ω = k - 1}) t := by
  have hp_cont := fun a b ↦ continuousOn_interactingSkellam_pmf hproc a b
  have htot_cont : ContinuousOn
      (interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) (Ici 0) := by
    rw [show interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ =
        fun s ↦ ∑ j : Fin 8,
          interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j s from
      funext (interactingSkellamTotalRate_def _ _ _ _ _ _ _ _)]
    exact continuousOn_finsetSum _ fun j _ ↦ interactingSkellamRate_continuousOn
      hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁ j
  refine hasDerivAt_of_hasDerivWithinAt_Ici (hp_cont h k) ?_
    (fun τ hτ ↦ hasDerivWithinAt_interactingSkellam_pmf hproc h k hτ) ht
  exact (((((((((htot_cont.neg.mul (hp_cont h k)).add
    ((hc_lam₁.mul hc_lam₂).mul (hp_cont (h - 1) (k - 1)))).add
    ((hc_mu₁.mul hc_mu₂).mul (hp_cont (h + 1) (k + 1)))).add
    ((hc_lam₁.mul hc_delta₂).mul (hp_cont (h - 1) k))).add
    ((hc_delta₁.mul hc_lam₂).mul (hp_cont h (k - 1)))).add
    ((hc_mu₁.mul hc_delta₂).mul (hp_cont (h + 1) k))).add
    ((hc_delta₁.mul hc_mu₂).mul (hp_cont h (k + 1)))).add
    (((hc_lam₁.mul hc_mu₂).add hc_eta₂₁).mul (hp_cont (h - 1) (k + 1)))).add
    (((hc_mu₁.mul hc_lam₂).add hc_eta₁₂).mul (hp_cont (h + 1) (k - 1))))

/-! ### 2. Joint complex PGF differential equation `(2.3)` and explicit PGF `(2.4)`–`(2.5)` -/

private lemma integrable_torus_prod [IsFiniteMeasure P] {X Y : Ω → ℤ}
    (hX : Measurable X) (hY : Measurable Y) {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) :
    Integrable (fun ω ↦ z₁ ^ (X ω) * z₂ ^ (Y ω)) P := by
  refine (integrable_const (1 : ℝ)).mono'
    (((Measurable.of_discrete (f := fun k : ℤ ↦ z₁ ^ k)).comp hX).mul
      ((Measurable.of_discrete (f := fun k : ℤ ↦ z₂ ^ k)).comp hY)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, norm_zpow, norm_zpow, hz₁, hz₂, one_zpow, one_zpow, mul_one]

private lemma interactingSkellam_complexPGF_mul_inc
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    {s τ : ℝ} (hs : 0 ≤ s) (hsτ : s ≤ τ) {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) :
    (∫ ω, z₁ ^ (N₁ τ ω) * z₂ ^ (N₂ τ ω) ∂P) =
      (∫ ω, z₁ ^ (N₁ s ω) * z₂ ^ (N₂ s ω) ∂P) *
        (∫ ω, z₁ ^ (N₁ τ ω - N₁ s ω) * z₂ ^ (N₂ τ ω - N₂ s ω) ∂P) := by
  rcases (isInteractingSkellamProcess_iff P N₁ N₂ n₁ n₂
    lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁).mp hproc with ⟨hP, hm, _, _, _, _⟩
  have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (hz₁.symm ▸ one_ne_zero)
  have hz₂_ne : z₂ ≠ 0 := norm_ne_zero_iff.mp (hz₂.symm ▸ one_ne_zero)
  have hind := (indepFun_eval_sub hproc hs hsτ).comp
    (Measurable.of_discrete (f := fun p : ℤ × ℤ ↦ z₁ ^ p.1 * z₂ ^ p.2))
    (Measurable.of_discrete (f := fun p : ℤ × ℤ ↦ z₁ ^ p.1 * z₂ ^ p.2))
  have hcongr : (fun ω ↦ z₁ ^ (N₁ τ ω) * z₂ ^ (N₂ τ ω)) =
      fun ω ↦ (z₁ ^ (N₁ s ω) * z₂ ^ (N₂ s ω)) *
        (z₁ ^ (N₁ τ ω - N₁ s ω) * z₂ ^ (N₂ τ ω - N₂ s ω)) := by
    ext ω
    rw [show z₁ ^ (N₁ τ ω) = z₁ ^ (N₁ s ω) * z₁ ^ (N₁ τ ω - N₁ s ω) by
        rw [← zpow_add₀ hz₁_ne, add_sub_cancel],
      show z₂ ^ (N₂ τ ω) = z₂ ^ (N₂ s ω) * z₂ ^ (N₂ τ ω - N₂ s ω) by
        rw [← zpow_add₀ hz₂_ne, add_sub_cancel]]
    ring
  rw [hcongr]
  exact hind.integral_mul_eq_mul_integral
    (integrable_torus_prod (hm hs).1 (hm hs).2 hz₁ hz₂).aestronglyMeasurable
    (integrable_torus_prod ((hm (hs.trans hsτ)).1.sub (hm hs).1)
      ((hm (hs.trans hsτ)).2.sub (hm hs).2) hz₁ hz₂).aestronglyMeasurable

/-- Right-derivative PGF differential equation for the joint complex Laurent PGF of
$(N_1(t), N_2(t))$ on the unit torus $\|z_1\| = \|z_2\| = 1$. -/
theorem hasDerivWithinAt_interactingSkellam_complexPGF
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ ω, z₁ ^ (N₁ τ ω) * z₂ ^ (N₂ τ ω) ∂P)
      (-interactingSkellamExponentComplex lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t z₁ z₂ *
        ∫ ω, z₁ ^ (N₁ t ω) * z₂ ^ (N₂ t ω) ∂P)
      (Ici t) t := by
  have hother := hproc.hasDerivWithinAt_other ht
  rcases (isInteractingSkellamProcess_iff P N₁ N₂ n₁ n₂
    lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁).mp hproc with ⟨hP, hm, _, _, _, hstep_d⟩
  let Aoth : ℝ → Set Ω := fun δ ↦
    {ω | (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω) ≠ (0, 0) ∧
      ∀ j : Fin 8, (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω) ≠ interactingSkellamStep j}
  let rem : ℝ → ℂ := fun δ ↦
    ∫ ω in Aoth δ, z₁ ^ (N₁ (t + δ) ω - N₁ t ω) * z₂ ^ (N₂ (t + δ) ω - N₂ t ω) ∂P
  have hrem_d : HasDerivWithinAt rem 0 (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hrem0 : rem 0 = 0 := by simp [rem, show Aoth 0 = ∅ by ext ω; simp [Aoth]]
    have hoth0 : P.real (Aoth 0) = 0 := by simp [show Aoth 0 = ∅ by ext ω; simp [Aoth]]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (hasDerivWithinAt_iff_tendsto_slope.mp hother)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ.1 (Ne.symm hδ.2)
    rw [slope_def_module, slope_def_field, hrem0, hoth0, sub_zero, sub_zero, sub_zero,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ_pos, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ_pos.le)
    simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const (μ := P) (s := Aoth δ)
      (measure_lt_top P (Aoth δ)) (C := (1 : ℝ))
      (f := fun ω ↦ z₁ ^ (N₁ (t + δ) ω - N₁ t ω) * z₂ ^ (N₂ (t + δ) ω - N₂ t ω))
      (fun ω _ ↦ by rw [norm_mul, norm_zpow, norm_zpow, hz₁, hz₂, one_zpow, one_zpow, mul_one])
  have hpsi_d := (((hstep_d ht).2.ofReal_comp).add
    (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((hstep_d ht).1 j).ofReal_comp.mul_const
        (z₁ ^ (interactingSkellamStep j).1 * z₂ ^ (interactingSkellamStep j).2))).add hrem_d
  have hpsi_eq : ∀ δ ≥ 0,
      (∫ ω, z₁ ^ (N₁ (t + δ) ω - N₁ t ω) * z₂ ^ (N₂ (t + δ) ω - N₂ t ω) ∂P) =
        (P.real {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω} : ℂ) +
          (∑ j : Fin 8, (P.real {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
              N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2} : ℂ) *
            (z₁ ^ (interactingSkellamStep j).1 * z₂ ^ (interactingSkellamStep j).2)) +
          rem δ := fun δ hδ ↦ by
    have hm_t := hm ht; have hm_td := hm (by linarith : 0 ≤ t + δ)
    have hf_int : Integrable (fun ω ↦ z₁ ^ (N₁ (t + δ) ω - N₁ t ω) *
        z₂ ^ (N₂ (t + δ) ω - N₂ t ω)) P :=
      integrable_torus_prod (hm_td.1.sub hm_t.1) (hm_td.2.sub hm_t.2) hz₁ hz₂
    rcases integral_inc_split hproc ht hδ hf_int with ⟨hmA0, hmAj, _, hsplit⟩
    rw [hsplit]
    congr 2
    · rw [setIntegral_congr_fun hmA0 (g := fun _ ↦ (1 : ℂ)) (fun ω hω ↦ by
        simp [sub_eq_zero.mpr hω.1, sub_eq_zero.mpr hω.2]),
        setIntegral_const, Complex.real_smul, mul_one]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [setIntegral_congr_fun (hmAj j)
        (g := fun _ ↦ z₁ ^ (interactingSkellamStep j).1 * z₂ ^ (interactingSkellamStep j).2)
        (fun ω hω ↦ by dsimp; rw [hω.1, hω.2]), setIntegral_const, Complex.real_smul]
  let Gt : ℂ := ∫ ω, z₁ ^ (N₁ t ω) * z₂ ^ (N₂ t ω) ∂P
  have hd_mul : HasDerivWithinAt (fun δ ↦ ∫ ω, z₁ ^ (N₁ (t + δ) ω) * z₂ ^ (N₂ (t + δ) ω) ∂P) _
      (Ici 0) 0 := (hpsi_d.const_mul Gt).congr_of_eventuallyEq_of_mem
    (by filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 ≤ δ)
        exact (interactingSkellam_complexPGF_mul_inc hproc ht (by linarith) hz₁ hz₂).trans
          (congrArg (Gt * ·) (hpsi_eq δ hδ)))
    self_mem_Ici
  refine (hasDerivWithinAt_shift_Ici hd_mul).congr_deriv ?_
  rw [interactingSkellamTotalRate_def, interactingSkellamExponentComplex_def]
  push_cast
  rw [add_zero, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  have hsum_eq : (∑ x : Fin 8,
      (-(interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ x t : ℂ) +
        (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ x t : ℂ) *
          (z₁ ^ (interactingSkellamStep x).1 * z₂ ^ (interactingSkellamStep x).2))) =
      -(∑ j : Fin 8,
        (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j t : ℂ) *
          (1 - z₁ ^ (interactingSkellamStep j).1 * z₂ ^ (interactingSkellamStep j).2)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq, mul_comm]

private lemma continuousOn_interactingSkellam_complexPGF
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) :
    ContinuousOn (fun τ ↦ ∫ ω, z₁ ^ (N₁ τ ω) * z₂ ^ (N₂ τ ω) ∂P) (Ici 0) := by
  rcases (isInteractingSkellamProcess_iff P N₁ N₂ n₁ n₂
    lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁).mp hproc with ⟨hP, hm, _, _, hleft, _⟩
  refine continuousOn_Ici_of_left_of_hasDerivWithinAt (fun τ hτ ↦ ?_)
    (fun τ hτ ↦ hasDerivWithinAt_interactingSkellam_complexPGF hproc hz₁ hz₂ hτ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using (hleft hτ).const_mul (2 : ℝ))
  filter_upwards [Ioo_mem_nhdsLT hτ] with s hs
  have hs0 : 0 ≤ s := hs.1.le
  have hint_s := integrable_torus_prod (P := P) (hm hs0).1 (hm hs0).2 hz₁ hz₂
  have hint_τ := integrable_torus_prod (P := P) (hm hτ.le).1 (hm hτ.le).2 hz₁ hz₂
  rw [← integral_sub hint_s hint_τ]
  let J : Set Ω := {ω | N₁ τ ω - N₁ s ω ≠ 0 ∨ N₂ τ ω - N₂ s ω ≠ 0}
  have hmJ : MeasurableSet J :=
    (((hm hτ.le).1.sub (hm hs0).1) (measurableSet_singleton 0)).compl.union
      (((hm hτ.le).2.sub (hm hs0).2) (measurableSet_singleton 0)).compl
  have hcompl_zero : ∫ ω in Jᶜ,
      (z₁ ^ (N₁ s ω) * z₂ ^ (N₂ s ω) - z₁ ^ (N₁ τ ω) * z₂ ^ (N₂ τ ω)) ∂P = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
      simp only [J, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hω
      rw [show N₁ s ω = N₁ τ ω by omega, show N₂ s ω = N₂ τ ω by omega, sub_self]
  have hsub_int : Integrable (fun ω ↦ z₁ ^ (N₁ s ω) * z₂ ^ (N₂ s ω) -
      z₁ ^ (N₁ τ ω) * z₂ ^ (N₂ τ ω)) P := hint_s.sub hint_τ
  rw [← integral_add_compl hmJ hsub_int, hcompl_zero, add_zero]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top P J) fun ω _ ↦
    (norm_sub_le _ _).trans_eq (by simp [norm_zpow, hz₁, hz₂]; norm_num)

/-- Two-sided PGF differential equation on $(0, \infty)$ when all rate functions are continuous
on $[0, \infty)$. -/
theorem hasDerivAt_interactingSkellam_complexPGF
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ∫ ω, z₁ ^ (N₁ τ ω) * z₂ ^ (N₂ τ ω) ∂P)
      (-interactingSkellamExponentComplex lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t z₁ z₂ *
        ∫ ω, z₁ ^ (N₁ t ω) * z₂ ^ (N₂ t ω) ∂P) t := by
  have hG_cont := continuousOn_interactingSkellam_complexPGF hproc hz₁ hz₂
  have hR_cont : ContinuousOn (fun s ↦ interactingSkellamExponentComplex
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ s z₁ z₂) (Ici 0) := by
    rw [show (fun s ↦ interactingSkellamExponentComplex
        lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ s z₁ z₂) = fun s ↦ ∑ j : Fin 8,
          (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j s : ℂ) *
            (1 - z₁ ^ (interactingSkellamStep j).1 * z₂ ^ (interactingSkellamStep j).2) from
      funext fun s ↦ interactingSkellamExponentComplex_def _ _ _ _ _ _ _ _ s z₁ z₂]
    exact continuousOn_finsetSum _ fun j _ ↦
      (Complex.continuous_ofReal.comp_continuousOn (interactingSkellamRate_continuousOn
        hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁ j)).mul
        continuousOn_const
  exact hasDerivAt_of_hasDerivWithinAt_Ici_complex hG_cont (hR_cont.neg.mul hG_cont)
    (fun τ hτ ↦ hasDerivWithinAt_interactingSkellam_complexPGF hproc hz₁ hz₂ hτ) ht

lemma integral_interactingSkellamExponentComplex_eq
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    {s t : ℝ} (hs : 0 ≤ s) (z₁ z₂ : ℂ) :
    (∫ r in Ioc s t,
      interactingSkellamExponentComplex lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ r z₁ z₂) =
      ∑ j : Fin 8, (cumulativeRate
        (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j) s t : ℂ) *
          (1 - z₁ ^ (interactingSkellamStep j).1 * z₂ ^ (interactingSkellamStep j).2) := by
  have hint : ∀ j : Fin 8, IntegrableOn
      (fun r ↦ (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j r : ℂ) *
        (1 - z₁ ^ (interactingSkellamStep j).1 * z₂ ^ (interactingSkellamStep j).2))
      (Ioc s t) := fun j ↦
    (((integrableOn_Ioc_of_continuousOn_Ici (interactingSkellamRate_continuousOn hc_lam₁ hc_lam₂
      hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁ j) t).mono_set
      (Ioc_subset_Ioc_left hs)).ofReal).mul_const _
  simp_rw [interactingSkellamExponentComplex_def]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, cumulativeRate_def]
  exact congrArg (· * _) integral_ofReal

/-- Explicit joint complex Laurent PGF on the unit torus $\|z_1\| = \|z_2\| = 1$, proved directly
from `IsInteractingSkellamProcess` via `eq_const_of_hasDerivWithinAt_Ici_zero_complex`. -/
theorem interactingSkellam_complexPGF_eval
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, z₁ ^ (N₁ t ω) * z₂ ^ (N₂ t ω) ∂P) =
      z₁ ^ n₁ * z₂ ^ n₂ *
        Complex.exp (-∫ r in Ioc 0 t,
          interactingSkellamExponentComplex
            lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ r z₁ z₂) := by
  rcases (isInteractingSkellamProcess_iff P N₁ N₂ n₁ n₂
    lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁).mp hproc with ⟨hP, _, h0, _, _, _⟩
  let G : ℝ → ℂ := fun τ ↦ ∫ ω, z₁ ^ (N₁ τ ω) * z₂ ^ (N₂ τ ω) ∂P
  let J : ℝ → ℂ := fun τ ↦ ∑ j : Fin 8,
    (cumulativeRate
      (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j) 0 τ : ℂ) *
      (1 - z₁ ^ (interactingSkellamStep j).1 * z₂ ^ (interactingSkellamStep j).2)
  have hJ_cont : ContinuousOn J (Ici 0) :=
    continuousOn_finsetSum _ fun j _ ↦ (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_cumulativeRate fun τ _ ↦ integrableOn_Ioc_of_continuousOn_Ici
        (interactingSkellamRate_continuousOn hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂
          hc_eta₁₂ hc_eta₂₁ j) τ)).mul continuousOn_const
  have hJ_d : ∀ τ ≥ 0, HasDerivWithinAt J
      (interactingSkellamExponentComplex lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ τ z₁ z₂)
      (Ici τ) τ := fun τ hτ ↦ by
    rw [interactingSkellamExponentComplex_def]
    exact HasDerivWithinAt.fun_sum fun j _ ↦
      ((hasDerivWithinAt_cumulativeRate (interactingSkellamRate_continuousOn hc_lam₁ hc_lam₂ hc_mu₁
        hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁ j) hτ).ofReal_comp).mul_const _
  let H : ℝ → ℂ := fun τ ↦ G τ * Complex.exp (J τ)
  have hHt0 : H t = H 0 := eq_const_of_hasDerivWithinAt_Ici_zero_complex ht
    (((continuousOn_interactingSkellam_complexPGF hproc hz₁ hz₂).mul
      (Complex.continuous_exp.comp_continuousOn hJ_cont)).mono Icc_subset_Ici_self)
    fun τ hτ ↦ ((hasDerivWithinAt_interactingSkellam_complexPGF hproc hz₁ hz₂ hτ.1).mul
      (hJ_d τ hτ.1).cexp).congr_deriv (by ring)
  have hG0 : G 0 = z₁ ^ n₁ * z₂ ^ n₂ := by
    dsimp [G]
    rw [integral_congr_ae (by filter_upwards [h0] with ω ⟨h1, h2⟩; rw [h1, h2]),
      integral_const, probReal_univ, one_smul]
  have hmul : G t * Complex.exp (J t) = z₁ ^ n₁ * z₂ ^ n₂ := by
    simpa [H, show J 0 = 0 by simp [J], hG0] using hHt0
  rw [integral_interactingSkellamExponentComplex_eq hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
    hc_delta₂ hc_eta₁₂ hc_eta₂₁ le_rfl z₁ z₂]
  calc G t = (G t * Complex.exp (J t)) * Complex.exp (-J t) := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = z₁ ^ n₁ * z₂ ^ n₂ * Complex.exp (-J t) := by rw [hmul]

/-- Explicit increment joint complex Laurent PGF on the unit torus $\|z_1\| = \|z_2\| = 1$ for
$0 \le s \le t$. -/
theorem interactingSkellam_complexPGF_sub
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ ω, z₁ ^ (N₁ t ω - N₁ s ω) * z₂ ^ (N₂ t ω - N₂ s ω) ∂P) =
      Complex.exp (-∫ r in Ioc s t,
        interactingSkellamExponentComplex
          lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ r z₁ z₂) := by
  have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (hz₁.symm ▸ one_ne_zero)
  have hz₂_ne : z₂ ≠ 0 := norm_ne_zero_iff.mp (hz₂.symm ▸ one_ne_zero)
  have hGt := interactingSkellam_complexPGF_eval hproc hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
    hc_delta₂ hc_eta₁₂ hc_eta₂₁ hz₁ hz₂ (hs.trans hst)
  have hGs := interactingSkellam_complexPGF_eval hproc hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
    hc_delta₂ hc_eta₁₂ hc_eta₂₁ hz₁ hz₂ hs
  have hfact := interactingSkellam_complexPGF_mul_inc hproc hs hst hz₁ hz₂
  have hGs_ne : (∫ ω, z₁ ^ (N₁ s ω) * z₂ ^ (N₂ s ω) ∂P) ≠ 0 := by
    rw [hGs]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hz₁_ne) (zpow_ne_zero _ hz₂_ne))
      (Complex.exp_ne_zero _)
  apply mul_left_cancel₀ hGs_ne
  rw [← hfact, hGt, hGs, mul_assoc (z₁ ^ n₁ * z₂ ^ n₂), ← Complex.exp_add]
  congr 2
  rw [integral_interactingSkellamExponentComplex_eq hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
      hc_delta₂ hc_eta₁₂ hc_eta₂₁ le_rfl z₁ z₂,
    integral_interactingSkellamExponentComplex_eq hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
      hc_delta₂ hc_eta₁₂ hc_eta₂₁ le_rfl z₁ z₂,
    integral_interactingSkellamExponentComplex_eq hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
      hc_delta₂ hc_eta₁₂ hc_eta₂₁ hs z₁ z₂,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← cumulativeRate_add hs hst (integrableOn_Ioc_of_continuousOn_Ici
    (interactingSkellamRate_continuousOn hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂
      hc_eta₁₂ hc_eta₂₁ j) t)]
  push_cast; ring

end ProcessODE

end Papers.arxiv_2510_12531

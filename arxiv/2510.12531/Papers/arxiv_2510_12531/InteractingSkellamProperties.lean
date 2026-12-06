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

public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2510_12531.InteractingSkellamDecomposition

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2510_12531.FiniteJumpProcesses
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.Distributions.Skellam.Transforms
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# Event Counting, Covariance, and Joint PMF of Interacting Skellam Processes

Formalizes Section 2 Remarks 2.1–2.3 of Cinque and Orsingher (*Interacting point processes*,
`arXiv:2510.12531v1`, lines 283–318) under standard Lean axioms:

- **Remark 2.1 (`(2.11)`, event counting)**: `isNonhomogeneousPoissonProcess_sum_of_iIndepFun`,
  `isNonhomogeneousPoissonProcess_fourSkellam_totalJump`,
  `hasDerivWithinAt_fourSkellam_totalJump`, `exists_tenPoisson_interactingSkellam`,
  `IsInteractingSkellamProcess.hasDerivWithinAt_ne`,
  `isNonhomogeneousPoissonProcess_of_interactingSkellam_jumpCount`, and
  `identDistrib_finset_interactingSkellam_jumpCount`.
- **Remark 2.2 (`(2.12)`, covariance)**: `IsNonhomogeneousSkellamProcess.memLp_two_eval`,
  `IsNonhomogeneousSkellamProcess.variance_eval`,
  `IsNonhomogeneousSkellamProcess.covariance_eval`, `IsInteractingSkellamProcess.memLp_two_fst`,
  `IsInteractingSkellamProcess.memLp_two_snd`, `IsInteractingSkellamProcess.covariance_eval`, and
  `IsInteractingSkellamProcess.covariance_eq_self`.
- **Remark 2.3 (`(2.13)`, repaired joint PMF)**: `interactingSkellam_pmf_hasSum_skellamMeasure`
  and `interactingSkellam_pmf_hasSum_besselI`.

## Source correspondence

- Remarks 2.1–2.3 and Eq. `(2.11)`–`(2.13)`,
  lines 283–318.

## Formalization Notes

- Remark 2.3 (`(2.13)`, lines 311–316): indices $(h, k)$ range over $\mathbb{Z} \times \mathbb{Z}$
  rather than $\mathbb{N}^2$, initial state $(n_1, n_2)$ shifts $(m, n)$ to $(m - n_1, n - n_2)$,
  parity $(m - h - n_1) + (n - k - n_2) \in 2\mathbb{Z}$ is required, and the exponents on
  $\Lambda_3^+/\Lambda_3^-$ and $\Lambda_4^+/\Lambda_4^-$ are
  $((m - h - n_1) \pm (n - k - n_2))/4$ rather than $((m - h) \pm (n - k))/2$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
  {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ}

private lemma proc_prob (h : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ delta₁
    delta₂ eta₁₂ eta₂₁) : IsProbabilityMeasure P := ((isInteractingSkellamProcess_iff ..).mp h).1

private lemma proc_meas (h : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ delta₁
    delta₂ eta₁₂ eta₂₁) {t : ℝ} (ht : 0 ≤ t) : Measurable (N₁ t) ∧ Measurable (N₂ t) :=
  ((isInteractingSkellamProcess_iff ..).mp h).2.1 ht

private lemma proc_zero (h : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ delta₁
    delta₂ eta₁₂ eta₂₁) : ∀ᵐ ω ∂P, N₁ 0 ω = n₁ ∧ N₂ 0 ω = n₂ :=
  ((isInteractingSkellamProcess_iff ..).mp h).2.2.1

private lemma rate_nonneg (hl₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hl₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hm₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hm₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hd₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hd₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (he₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (he₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (j : Fin 8) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j r := by
  rcases interactingSkellamRate_eq lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ r with
    ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  fin_cases j <;> (dsimp; first
    | exact r0.symm ▸ mul_nonneg (hl₁ r hr) (hl₂ r hr)
    | exact r1.symm ▸ mul_nonneg (hm₁ r hr) (hm₂ r hr)
    | exact r2.symm ▸ add_nonneg (mul_nonneg (hl₁ r hr) (hm₂ r hr)) (he₂₁ r hr)
    | exact r3.symm ▸ add_nonneg (mul_nonneg (hm₁ r hr) (hl₂ r hr)) (he₁₂ r hr)
    | exact r4.symm ▸ mul_nonneg (hl₁ r hr) (hd₂ r hr)
    | exact r5.symm ▸ mul_nonneg (hd₁ r hr) (hl₂ r hr)
    | exact r6.symm ▸ mul_nonneg (hm₁ r hr) (hd₂ r hr)
    | exact r7.symm ▸ mul_nonneg (hd₁ r hr) (hm₂ r hr))

private lemma totalRate_continuousOn
    (hc_l₁ : ContinuousOn lam₁ (Ici 0)) (hc_l₂ : ContinuousOn lam₂ (Ici 0))
    (hc_m₁ : ContinuousOn mu₁ (Ici 0)) (hc_m₂ : ContinuousOn mu₂ (Ici 0))
    (hc_d₁ : ContinuousOn delta₁ (Ici 0)) (hc_d₂ : ContinuousOn delta₂ (Ici 0))
    (hc_e₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_e₂₁ : ContinuousOn eta₂₁ (Ici 0)) :
    ContinuousOn (interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
      (Ici 0) := by
  rw [show interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ = fun s ↦
      ∑ j : Fin 8, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j s from
    funext (interactingSkellamTotalRate_def _ _ _ _ _ _ _ _)]
  exact continuousOn_finsetSum _ fun j _ ↦ interactingSkellamRate_continuousOn
    hc_l₁ hc_l₂ hc_m₁ hc_m₂ hc_d₁ hc_d₂ hc_e₁₂ hc_e₂₁ j

private lemma totalRate_nonneg_of_proc
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t := by
  have := proc_prob hproc
  have hd := (((isInteractingSkellamProcess_iff ..).mp hproc).2.2.2.2.2 ht).2
  have hne : (𝓝[Ici (0 : ℝ) \ {0}] 0).NeBot := by
    rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, ne_comm]]
    exact nhdsWithin_Ioi_neBot le_rfl
  suffices -(interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t) ≤ 0 by
    linarith
  refine le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hd) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [slope_def_field, show {ω | N₁ (t + 0) ω = N₁ t ω ∧ N₂ (t + 0) ω = N₂ t ω} = Set.univ by
      ext ω; simp, probReal_univ]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr measureReal_le_one) (sub_nonneg.mpr hδ.1)

private lemma hasDerivWithinAt_poisson_events {N : ℝ → Ω → ℕ} {r : ℝ → ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N r) (hr_nn : ∀ x ≥ 0, 0 ≤ r x)
    (hr_cont : ContinuousOn r (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω = N t ω}) (-(r t)) (Ici 0) 0 ∧
      HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω - N t ω = 1}) (r t) (Ici 0) 0 ∧
      HasDerivWithinAt (fun δ ↦ P.real {ω | 2 ≤ N (t + δ) ω - N t ω}) 0 (Ici 0) 0 := by
  have := hN.isProbabilityMeasure
  let q : ℝ → ℝ := fun δ ↦ cumulativeRate r t (t + δ)
  have hq0 : q 0 = 0 := by simp [q]
  have hq_nn : ∀ δ ≥ 0, 0 ≤ q δ := fun δ _ ↦ cumulativeRate_nonneg_of_nonnegOn hr_nn ht (t + δ)
  have hq_d := hasDerivWithinAt_cumulativeRate_add hr_cont ht
  have hexp_d : HasDerivWithinAt (fun δ ↦ Real.exp (-q δ)) (-(r t)) (Ici 0) 0 := by
    simpa [hq0] using hq_d.neg.exp
  have h1_d : HasDerivWithinAt (fun δ ↦ q δ * Real.exp (-q δ)) (r t) (Ici 0) 0 := by
    simpa [Pi.mul_def, hq0] using hq_d.mul hexp_d
  have h2_d : HasDerivWithinAt (fun δ ↦ 1 - (1 + q δ) * Real.exp (-q δ)) 0 (Ici 0) 0 :=
    ((((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).add hq_d).congr_deriv
      (zero_add _)).mul hexp_d).const_sub (1 : ℝ) |>.congr_deriv (by simp [hq0])
  have hprob : ∀ {δ : ℝ}, 0 ≤ δ → ∀ k : ℕ,
      P.real {ω | N (t + δ) ω - N t ω = k} = (poissonMeasure (q δ).toNNReal).real {k} :=
    fun {δ} hδ k ↦ by
      have hmD : Measurable (fun ω ↦ N (t + δ) ω - N t ω) :=
        (hN.measurable_eval (add_nonneg ht hδ)).sub (hN.measurable_eval ht)
      rw [show {ω | N (t + δ) ω - N t ω = k} = (fun ω ↦ N (t + δ) ω - N t ω) ⁻¹' {k} from rfl,
        measureReal_def, measureReal_def, ← Measure.map_apply hmD (measurableSet_singleton k),
        (hN.hasLaw_sub ht (le_add_of_nonneg_right hδ)).map_eq]
  have hstay : ∀ δ ≥ 0, P.real {ω | N (t + δ) ω = N t ω} = Real.exp (-q δ) := fun δ hδ ↦ by
    have hae : {ω | N (t + δ) ω = N t ω} =ᵐ[P] ({ω | N (t + δ) ω - N t ω = 0} : Set Ω) :=
      (hN.ae_le ht (le_add_of_nonneg_right hδ)).mono fun ω hle ↦
        ⟨fun (h : N (t + δ) ω = N t ω) ↦ Nat.sub_eq_zero_of_le h.le,
         fun h ↦ le_antisymm (Nat.sub_eq_zero_iff_le.mp h) hle⟩
    rw [measureReal_congr hae, hprob hδ 0, TauCeti.Probability.poissonMeasure_real_singleton_zero,
      Real.coe_toNNReal _ (hq_nn δ hδ)]
  have hone : ∀ δ ≥ 0, P.real {ω | N (t + δ) ω - N t ω = 1} = q δ * Real.exp (-q δ) :=
    fun δ hδ ↦ by
      rw [hprob hδ 1, poissonMeasure_real_singleton, Real.coe_toNNReal _ (hq_nn δ hδ)]
      simp [mul_comm]
  refine ⟨hexp_d.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici,
    h1_d.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici,
    h2_d.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici⟩ <;>
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 ≤ δ)
  · exact hstay δ hδ
  · exact hone δ hδ
  · let D : Ω → ℕ := fun ω ↦ N (t + δ) ω - N t ω
    have hmD : Measurable D := (hN.measurable_eval (add_nonneg ht hδ)).sub (hN.measurable_eval ht)
    rw [show {ω | 2 ≤ N (t + δ) ω - N t ω} = (D ⁻¹' {0} ∪ D ⁻¹' {1})ᶜ by ext ω; simp [D]; omega,
      measureReal_compl ((hmD (measurableSet_singleton 0)).union (hmD (measurableSet_singleton 1))),
      probReal_univ, measureReal_union (Set.disjoint_left.mpr fun ω (h0 : D ω = 0)
        (h1 : D ω = 1) ↦ by omega) (hmD (measurableSet_singleton 1)),
      show P.real (D ⁻¹' {0}) = Real.exp (-q δ) by
        rw [show D ⁻¹' {0} = {ω | N (t + δ) ω - N t ω = 0} from rfl, hprob hδ 0,
          TauCeti.Probability.poissonMeasure_real_singleton_zero, Real.coe_toNNReal _ (hq_nn δ hδ)],
      show P.real (D ⁻¹' {1}) = q δ * Real.exp (-q δ) from hone δ hδ]; ring

private lemma sum_fin10 {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]; abel

private def tenRate (l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ : ℝ → ℝ) : Fin 10 → ℝ → ℝ
  | 0 => fun r ↦ l₁ r * l₂ r | 1 => fun r ↦ m₁ r * m₂ r
  | 2 => fun r ↦ l₁ r * m₂ r | 3 => fun r ↦ m₁ r * l₂ r
  | 4 => fun r ↦ l₁ r * d₂ r | 5 => fun r ↦ d₁ r * l₂ r
  | 6 => fun r ↦ m₁ r * d₂ r | 7 => fun r ↦ d₁ r * m₂ r
  | 8 => e₂₁ | 9 => e₁₂

private def tenStep : Fin 10 → Fin 2 → ℤ
  | 0 => ![1, 1] | 1 => ![-1, -1] | 2 => ![1, -1] | 3 => ![-1, 1] | 4 => ![1, 0]
  | 5 => ![0, 1] | 6 => ![-1, 0] | 7 => ![0, -1] | 8 => ![1, -1] | 9 => ![-1, 1]

private lemma tenPoisson_isInteractingSkellam {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {n₁ n₂ : ℤ} {M : Fin 10 → ℝ → Ω₀ → ℕ}
    (hρ_nn : ∀ c, ∀ r ≥ 0, 0 ≤ tenRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ c r)
    (hρ_cont : ∀ c, ContinuousOn (tenRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ c) (Ici 0))
    (hM : ∀ c, IsNonhomogeneousPoissonProcess P₀ (M c)
      (tenRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ c))
    (hind_M : iIndepFun (fun (c : Fin 10) ω (t : ℝ≥0) ↦ M c t ω) P₀)
    (heqR : (fun x ↦ ∑ c : Fin 10, tenRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ c x) =
      interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) :
    let N₁ : ℝ → Ω₀ → ℤ := fun t ω ↦
      (n₁ + (M 4 t ω : ℤ) - (M 6 t ω : ℤ)) + ((M 0 t ω : ℤ) - (M 1 t ω : ℤ)) +
        (((M 2 t ω + M 8 t ω : ℕ) : ℤ) - ((M 3 t ω + M 9 t ω : ℕ) : ℤ))
    let N₂ : ℝ → Ω₀ → ℤ := fun t ω ↦
      (n₂ + (M 5 t ω : ℤ) - (M 7 t ω : ℤ)) + ((M 0 t ω : ℤ) - (M 1 t ω : ℤ)) -
        (((M 2 t ω + M 8 t ω : ℕ) : ℤ) - ((M 3 t ω + M 9 t ω : ℕ) : ℤ))
    IsInteractingSkellamProcess P₀ N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ := by
  intro N₁ N₂
  obtain ⟨hmX, hX0, hiiX, hleftX, hjumpX, hstayX⟩ := infinitesimal_jumps_of_iIndepFun_poisson
    tenStep ![n₁, n₂] (fun c ↦ by fin_cases c <;> decide) hρ_nn hρ_cont hM hind_M
  have hX_eq : ∀ t ω, (n₁ + ∑ c : Fin 10, (M c t ω : ℤ) * tenStep c 0 = N₁ t ω) ∧
      (n₂ + ∑ c : Fin 10, (M c t ω : ℤ) * tenStep c 1 = N₂ t ω) := fun t ω ↦ by
    constructor <;> dsimp [N₁, N₂] <;> simp [sum_fin10, tenStep] <;> ring
  rw [isInteractingSkellamProcess_iff]
  refine ⟨inferInstance, fun t ht ↦ ?_, hX0.mono fun ω hω ↦
      ⟨(hX_eq 0 ω).1.symm.trans (by simpa using congrFun hω 0),
       (hX_eq 0 ω).2.symm.trans (by simpa using congrFun hω 1)⟩,
    fun k grid hmono ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ⟨fun j ↦ ?_, ?_⟩⟩
  · exact ⟨(show N₁ t = fun ω ↦ ![n₁, n₂] 0 + ∑ c, (M c t ω : ℤ) * tenStep c 0 from funext fun ω ↦
        by simpa using (hX_eq t ω).1.symm) ▸ (measurable_pi_apply 0).comp (hmX ht),
      (show N₂ t = fun ω ↦ ![n₁, n₂] 1 + ∑ c, (M c t ω : ℤ) * tenStep c 1 from funext fun ω ↦
        by simpa using (hX_eq t ω).2.symm) ▸ (measurable_pi_apply 1).comp (hmX ht)⟩
  · let ψ : (Fin 2 → ℤ) →+ ℤ × ℤ :=
      { toFun := fun v ↦ (v 0, v 1), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    refine ((hiiX.map' (f := ψ) Measurable.of_discrete) k grid hmono).congr fun i ↦
      Eventually.of_forall fun ω ↦ Prod.ext
        (by dsimp [ψ]; rw [(hX_eq _ ω).1, (hX_eq _ ω).1])
        (by dsimp [ψ]; rw [(hX_eq _ ω).2, (hX_eq _ ω).2])
  · refine (hleftX ht).congr fun s ↦ congrArg P₀.real ?_
    ext ω; simp only [mem_ofPred_eq, ne_eq, funext_iff, Fin.forall_fin_two]; dsimp
    rw [(hX_eq t ω).1, (hX_eq s ω).1, (hX_eq t ω).2, (hX_eq s ω).2]; omega
  · let v : Fin 2 → ℤ := ![(interactingSkellamStep j).1, (interactingSkellamStep j).2]
    have hset : ∀ δ, {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
          N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2} =
        {ω | (fun t ω i ↦ ![n₁, n₂] i + ∑ c, (M c t ω : ℤ) * tenStep c i) (t + δ) ω -
          (fun t ω i ↦ ![n₁, n₂] i + ∑ c, (M c t ω : ℤ) * tenStep c i) t ω = v} := fun δ ↦ by
      ext ω; simp only [mem_ofPred_eq, funext_iff, Fin.forall_fin_two, Pi.sub_apply]; dsimp
      rw [(hX_eq _ ω).1, (hX_eq _ ω).1, (hX_eq _ ω).2, (hX_eq _ ω).2]; simp [v]
    rcases interactingSkellamStep_eq with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
    rcases interactingSkellamRate_eq lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t with
      ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
    have hrate : (∑ c : Fin 10, if tenStep c = v then tenRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂
          eta₁₂ eta₂₁ c t else 0) = interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂
        eta₁₂ eta₂₁ j t := by
      fin_cases j <;> simp [v, s0, s1, s2, s3, s4, s5, s6, s7, r0, r1, r2, r3, r4, r5, r6, r7,
        sum_fin10, tenStep, tenRate, funext_iff, Fin.forall_fin_two]
    simpa only [hset, hrate] using hjumpX ht v fun h0 ↦
      interactingSkellamStep_ne_zero j (Prod.ext (congrFun h0 0) (congrFun h0 1))
  · have hset : ∀ δ, {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω} =
        {ω | (fun t ω i ↦ ![n₁, n₂] i + ∑ c, (M c t ω : ℤ) * tenStep c i) (t + δ) ω =
          (fun t ω i ↦ ![n₁, n₂] i + ∑ c, (M c t ω : ℤ) * tenStep c i) t ω} := fun δ ↦ by
      ext ω; simp only [mem_ofPred_eq, funext_iff, Fin.forall_fin_two]; dsimp
      rw [(hX_eq _ ω).1, (hX_eq _ ω).1, (hX_eq _ ω).2, (hX_eq _ ω).2]
    simpa only [hset, ← congrFun heqR t] using hstayX ht

private lemma tenPoisson_couple {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {n₁ n₂ : ℤ} {M : Fin 10 → ℝ → Ω₀ → ℕ} {ρ : Fin 10 → ℝ → ℝ}
    (hM : ∀ c, IsNonhomogeneousPoissonProcess P₀ (M c) (ρ c)) :
    let N₁ : ℝ → Ω₀ → ℤ := fun t ω ↦
      (n₁ + (M 4 t ω : ℤ) - (M 6 t ω : ℤ)) + ((M 0 t ω : ℤ) - (M 1 t ω : ℤ)) +
        (((M 2 t ω + M 8 t ω : ℕ) : ℤ) - ((M 3 t ω + M 9 t ω : ℕ) : ℤ))
    let N₂ : ℝ → Ω₀ → ℤ := fun t ω ↦
      (n₂ + (M 5 t ω : ℤ) - (M 7 t ω : ℤ)) + ((M 0 t ω : ℤ) - (M 1 t ω : ℤ)) -
        (((M 2 t ω + M 8 t ω : ℕ) : ℤ) - ((M 3 t ω + M 9 t ω : ℕ) : ℤ))
    let N : ℝ → Ω₀ → ℕ := fun t ω ↦ ∑ c : Fin 10, M c t ω
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P₀,
      (N (t + δ) ω = N t ω → N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω) ∧
      (N (t + δ) ω - N t ω = 1 → N₁ (t + δ) ω ≠ N₁ t ω ∨ N₂ (t + δ) ω ≠ N₂ t ω) ∧
      (M 9 (t + δ) ω - M 9 t ω = 1 → N (t + δ) ω - N t ω = 1 →
        N₁ (t + δ) ω - N₁ t ω = -1 ∧ N₂ (t + δ) ω - N₂ t ω = 1) ∧
      (M 8 (t + δ) ω - M 8 t ω = 1 → N (t + δ) ω - N t ω = 1 →
        N₁ (t + δ) ω - N₁ t ω = 1 ∧ N₂ (t + δ) ω - N₂ t ω = -1) := by
  intro N₁ N₂ N t ht δ hδ
  filter_upwards [ae_all_iff.mpr fun c : Fin 10 ↦
    (hM c).ae_le ht (le_add_of_nonneg_right hδ)] with ω hle
  have h1_ex : N (t + δ) ω - N t ω = 1 → ∃ c₀ : Fin 10, M c₀ (t + δ) ω - M c₀ t ω = 1 ∧
      ∀ c : Fin 10, c ≠ c₀ → M c (t + δ) ω = M c t ω := fun h1 ↦ by
    have hadd : ∑ c : Fin 10, (M c (t + δ) ω - M c t ω) + N t ω = N (t + δ) ω := by
      dsimp [N]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ Nat.sub_add_cancel (hle c)
    have hsum1 : ∑ c : Fin 10, (M c (t + δ) ω - M c t ω) = 1 := by omega
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum1]; exact one_ne_zero)
    have hle1 : M c₀ (t + δ) ω - M c₀ t ω ≤ 1 := hsum1 ▸ Finset.single_le_sum
      (f := fun c ↦ M c (t + δ) ω - M c t ω) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₀)
    refine ⟨c₀, by omega, fun c hcc ↦ ?_⟩
    have hpair := Finset.sum_le_univ_sum_of_nonneg (s := ({c, c₀} : Finset (Fin 10)))
      (f := fun x ↦ M x (t + δ) ω - M x t ω) (fun _ ↦ Nat.zero_le _)
    rw [Finset.sum_pair hcc, hsum1] at hpair; have := hle c; omega
  have hdiff_c₀ : ∀ c₀, M c₀ (t + δ) ω - M c₀ t ω = 1 → (∀ c, c ≠ c₀ → M c (t + δ) ω = M c t ω) →
      N₁ (t + δ) ω - N₁ t ω = tenStep c₀ 0 ∧ N₂ (t + δ) ω - N₂ t ω = tenStep c₀ 1 :=
    fun c₀ _ hrest ↦ by
      have hstep0 : ∀ c, (M c (t + δ) ω : ℤ) = (M c t ω : ℤ) + (if c = c₀ then 1 else 0) :=
        fun c ↦ by by_cases h : c = c₀; · subst h; have := hle c; omega
                   · rw [hrest c h]; simp [h]
      fin_cases c₀ <;> constructor <;> simp [N₁, N₂, tenStep, hstep0]
  refine ⟨fun heq ↦ ?_, fun h1 ↦ ?_, fun hm9 h1 ↦ ?_, fun hm8 h1 ↦ ?_⟩
  · have hmc := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun c _ ↦ hle c).mp heq.symm
    exact ⟨by simp [N₁, hmc], by simp [N₂, hmc]⟩
  · obtain ⟨c₀, hc₀, hrest⟩ := h1_ex h1; have hd := hdiff_c₀ c₀ hc₀ hrest
    fin_cases c₀ <;> simp [tenStep] at hd <;> omega
  · obtain ⟨c₀, hc₀, hrest⟩ := h1_ex h1
    have : c₀ = 9 := not_ne_iff.mp fun hne ↦ by have := hrest 9 hne.symm; omega
    subst this; exact hdiff_c₀ 9 hc₀ hrest
  · obtain ⟨c₀, hc₀, hrest⟩ := h1_ex h1
    have : c₀ = 8 := not_ne_iff.mp fun hne ↦ by have := hrest 8 hne.symm; omega
    subst this; exact hdiff_c₀ 8 hc₀ hrest

end Helpers

/-! ### 1. Remark 2.1: Event Counting and Total Jump Poisson Process `(2.11)` -/

section Remark21

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ}

/-- **Sum of independent non-homogeneous Poisson processes**: for any finite family
`M : κ → ℝ → Ω → ℕ` of mutually independent non-homogeneous Poisson processes with nonnegative
locally integrable rates `r j`, the sum `∑ j, M j` is a non-homogeneous Poisson process with rate
`∑ j, r j`. -/
theorem isNonhomogeneousPoissonProcess_sum_of_iIndepFun {κ : Type*} [Fintype κ]
    [IsProbabilityMeasure P] {M : κ → ℝ → Ω → ℕ} {r : κ → ℝ → ℝ}
    (hr_nn : ∀ j, ∀ x ≥ 0, 0 ≤ r j x) (hr_int : ∀ j, ∀ t ≥ 0, IntegrableOn (r j) (Ioc 0 t))
    (hM : ∀ j, IsNonhomogeneousPoissonProcess P (M j) (r j))
    (hind : iIndepFun (fun (j : κ) ω (t : ℝ≥0) ↦ M j t ω) P) :
    IsNonhomogeneousPoissonProcess P (fun t ω ↦ ∑ j : κ, M j t ω)
      (fun t ↦ ∑ j : κ, r j t) := by
  rw [isNonhomogeneousPoissonProcess_iff]
  refine ⟨inferInstance, fun t ht ↦ Finset.measurable_sum _ fun j _ ↦ (hM j).measurable_eval ht,
    by filter_upwards [ae_all_iff.mpr fun j ↦ (hM j).ae_zero] with ω hω; simp [hω],
    fun s t hs hst ↦ (ae_all_iff.mpr fun j ↦ (hM j).ae_le hs hst).mono fun _ hω ↦
      Finset.sum_le_sum fun j _ ↦ hω j, ?_, ?_⟩
  · have hpi := hasIndepIncrements_pi_of_iIndepFun
      (fun j t ht ↦ Measurable.of_discrete.comp ((hM j).measurable_eval ht))
      (fun j ↦ (hM j).hasIndepIncrements)
      (hind.comp (fun _ f t ↦ (f t : ℤ)) fun _ ↦
        measurable_pi_iff.mpr fun t ↦ Measurable.of_discrete.comp (measurable_pi_apply t))
    let φ : (κ → ℤ) →+ ℤ :=
      { toFun := fun f ↦ ∑ j, f j, map_zero' := by simp
        map_add' := fun _ _ ↦ Finset.sum_add_distrib }
    intro n t ht
    refine ((hpi.map' (f := φ) Measurable.of_discrete) n t ht).congr fun i ↦
      Eventually.of_forall fun ω ↦ by simp [φ, Nat.cast_sum]
  · intro s t hs hst
    have hsum_law := (hind.comp (fun _ f ↦ f (⟨t, hs.trans hst⟩ : ℝ≥0) - f (⟨s, hs⟩ : ℝ≥0))
      fun _ ↦ (measurable_pi_apply (⟨t, hs.trans hst⟩ : ℝ≥0)).sub
        (measurable_pi_apply (⟨s, hs⟩ : ℝ≥0))).hasLaw_sum_poissonMeasure (s := Finset.univ)
      (r := fun j ↦ (cumulativeRate (r j) s t).toNNReal) fun j _ ↦ (hM j).hasLaw_sub hs hst
    have hrate : (∑ j : κ, (cumulativeRate (r j) s t).toNNReal) =
        (cumulativeRate (fun x ↦ ∑ j : κ, r j x) s t).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sum, Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn
        (fun x hx ↦ Finset.sum_nonneg fun j _ ↦ hr_nn j x hx) hs t)]
      simp_rw [fun j ↦ Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn (hr_nn j) hs t),
        cumulativeRate_def]
      exact (integral_finsetSum Finset.univ fun j _ ↦
        (hr_int j t (hs.trans hst)).mono_set (Ioc_subset_Ioc_left hs)).symm
    rw [hrate] at hsum_law
    exact hsum_law.congr ((ae_all_iff.mpr fun j ↦ (hM j).ae_le hs hst).mono fun _ hω ↦
      (eq_tsub_of_add_eq (by rw [← Finset.sum_add_distrib]
                             exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hω j))).symm)

/-- **Total jump counter of four independent classical Skellam processes (`Eq. (2.11)`)**: for eight
mutually independent non-homogeneous Poisson processes `(Mp i, Mm i)` (`i : Fin 4`) representing
the positive and negative jumps of the four Skellam components, `∑ i, (Mp i + Mm i)` is a
non-homogeneous Poisson process with rate `interactingSkellamTotalRate`. -/
theorem isNonhomogeneousPoissonProcess_fourSkellam_totalJump {Mp Mm : Fin 4 → ℝ → Ω → ℕ}
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r) (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r)
    (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r) (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hMp₀ : IsNonhomogeneousPoissonProcess P (Mp 0) (fun r ↦ lam₁ r * delta₂ r))
    (hMm₀ : IsNonhomogeneousPoissonProcess P (Mm 0) (fun r ↦ mu₁ r * delta₂ r))
    (hMp₁ : IsNonhomogeneousPoissonProcess P (Mp 1) (fun r ↦ delta₁ r * lam₂ r))
    (hMm₁ : IsNonhomogeneousPoissonProcess P (Mm 1) (fun r ↦ delta₁ r * mu₂ r))
    (hMp₂ : IsNonhomogeneousPoissonProcess P (Mp 2) (fun r ↦ lam₁ r * lam₂ r))
    (hMm₂ : IsNonhomogeneousPoissonProcess P (Mm 2) (fun r ↦ mu₁ r * mu₂ r))
    (hMp₃ : IsNonhomogeneousPoissonProcess P (Mp 3) (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r))
    (hMm₃ : IsNonhomogeneousPoissonProcess P (Mm 3) (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r))
    (hind : iIndepFun (fun (k : Fin 4 × Fin 2) ω (t : ℝ≥0) ↦
      if k.2 = 0 then Mp k.1 t ω else Mm k.1 t ω) P) :
    IsNonhomogeneousPoissonProcess P (fun t ω ↦ ∑ i : Fin 4, (Mp i t ω + Mm i t ω))
      (interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) := by
  have := hMp₀.isProbabilityMeasure
  let r : Fin 4 × Fin 2 → ℝ → ℝ := fun
    | (0, 0) => fun x ↦ lam₁ x * delta₂ x | (0, 1) => fun x ↦ mu₁ x * delta₂ x
    | (1, 0) => fun x ↦ delta₁ x * lam₂ x | (1, 1) => fun x ↦ delta₁ x * mu₂ x
    | (2, 0) => fun x ↦ lam₁ x * lam₂ x | (2, 1) => fun x ↦ mu₁ x * mu₂ x
    | (3, 0) => fun x ↦ lam₁ x * mu₂ x + eta₂₁ x | (3, 1) => fun x ↦ mu₁ x * lam₂ x + eta₁₂ x
  have hr_nn : ∀ k, ∀ x ≥ 0, 0 ≤ r k x := fun ⟨i, b⟩ x hx ↦ by
    fin_cases i <;> fin_cases b <;> (dsimp [r]; first
      | exact mul_nonneg (hlam₁ x hx) (hdelta₂ x hx) | exact mul_nonneg (hmu₁ x hx) (hdelta₂ x hx)
      | exact mul_nonneg (hdelta₁ x hx) (hlam₂ x hx) | exact mul_nonneg (hdelta₁ x hx) (hmu₂ x hx)
      | exact mul_nonneg (hlam₁ x hx) (hlam₂ x hx) | exact mul_nonneg (hmu₁ x hx) (hmu₂ x hx)
      | exact add_nonneg (mul_nonneg (hlam₁ x hx) (hmu₂ x hx)) (heta₂₁ x hx)
      | exact add_nonneg (mul_nonneg (hmu₁ x hx) (hlam₂ x hx)) (heta₁₂ x hx))
  have hsum := isNonhomogeneousPoissonProcess_sum_of_iIndepFun
    (M := fun (k : Fin 4 × Fin 2) t ω ↦ if k.2 = 0 then Mp k.1 t ω else Mm k.1 t ω) hr_nn
    (fun ⟨i, b⟩ t _ ↦ integrableOn_Ioc_of_continuousOn_Ici
      (by fin_cases i <;> fin_cases b <;> dsimp [r] <;> fun_prop) t)
    (fun ⟨i, b⟩ ↦ by fin_cases i <;> fin_cases b <;> (dsimp [r]; first
      | exact hMp₀ | exact hMm₀ | exact hMp₁ | exact hMm₁
      | exact hMp₂ | exact hMm₂ | exact hMp₃ | exact hMm₃)) hind
  rwa [show (fun t ω ↦ ∑ k : Fin 4 × Fin 2, if k.2 = 0 then Mp k.1 t ω else Mm k.1 t ω) =
        fun t ω ↦ ∑ i : Fin 4, (Mp i t ω + Mm i t ω) by
      funext t ω; rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two]; simp,
    show (fun x ↦ ∑ k : Fin 4 × Fin 2, r k x) =
        interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ by
      funext x; rw [Fintype.sum_prod_type, Fin.sum_univ_four]
      simp_rw [Fin.sum_univ_two]; rw [interactingSkellamTotalRate_eq]; dsimp [r]; ring] at hsum

/-- Infinitesimal jump rates of the four-Skellam total jump counter (`Eq. (2.11)`): stay rate
$-\bar{\lambda}(t)$, unit-jump rate $\bar{\lambda}(t)$, and $o(dt)$ orderliness for jumps $\ge 2$.
-/
theorem hasDerivWithinAt_fourSkellam_totalJump {Mp Mm : Fin 4 → ℝ → Ω → ℕ}
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r) (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r)
    (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r) (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hMp₀ : IsNonhomogeneousPoissonProcess P (Mp 0) (fun r ↦ lam₁ r * delta₂ r))
    (hMm₀ : IsNonhomogeneousPoissonProcess P (Mm 0) (fun r ↦ mu₁ r * delta₂ r))
    (hMp₁ : IsNonhomogeneousPoissonProcess P (Mp 1) (fun r ↦ delta₁ r * lam₂ r))
    (hMm₁ : IsNonhomogeneousPoissonProcess P (Mm 1) (fun r ↦ delta₁ r * mu₂ r))
    (hMp₂ : IsNonhomogeneousPoissonProcess P (Mp 2) (fun r ↦ lam₁ r * lam₂ r))
    (hMm₂ : IsNonhomogeneousPoissonProcess P (Mm 2) (fun r ↦ mu₁ r * mu₂ r))
    (hMp₃ : IsNonhomogeneousPoissonProcess P (Mp 3) (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r))
    (hMm₃ : IsNonhomogeneousPoissonProcess P (Mm 3) (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r))
    (hind : iIndepFun (fun (k : Fin 4 × Fin 2) ω (t : ℝ≥0) ↦
      if k.2 = 0 then Mp k.1 t ω else Mm k.1 t ω) P) {t : ℝ} (ht : 0 ≤ t) :
    let N : ℝ → Ω → ℕ := fun τ ω ↦ ∑ i : Fin 4, (Mp i τ ω + Mm i τ ω)
    let barLam := interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁
    HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω = N t ω}) (-(barLam t)) (Ici 0) 0 ∧
      HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω - N t ω = 1}) (barLam t) (Ici 0) 0 ∧
      HasDerivWithinAt (fun δ ↦ P.real {ω | 2 ≤ N (t + δ) ω - N t ω}) 0 (Ici 0) 0 :=
  hasDerivWithinAt_poisson_events
    (isNonhomogeneousPoissonProcess_fourSkellam_totalJump hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
      hc_delta₂ hc_eta₁₂ hc_eta₂₁ hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁
      hMp₀ hMm₀ hMp₁ hMm₁ hMp₂ hMm₂ hMp₃ hMm₃ hind)
    (fun x hx ↦ by
      rw [interactingSkellamTotalRate_def]
      exact Finset.sum_nonneg fun j _ ↦
        rate_nonneg hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ j hx)
    (totalRate_continuousOn hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁) ht

/-- **Canonical $10$-Poisson realization (`(2.8)` + `(2.11)`)**: simultaneously realizes an
`IsInteractingSkellamProcess` `(N₁, N₂)`, its four independent classical Skellam processes
`S₁, S₂, S₃, S₄`, the coupled total event-counting Poisson process `N` of rate
`interactingSkellamTotalRate`, and the coupled migration Poisson processes `M₁₂` (`1 → 2`, rate
`eta₁₂`) and `M₂₁` (`2 → 1`, rate `eta₂₁`). -/
theorem exists_tenPoisson_interactingSkellam (n₁ n₂ : ℤ)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r) (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r)
    (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r) (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀)
      (N₁ N₂ S₁ S₂ S₃ S₄ : ℝ → Ω₀ → ℤ) (N M₁₂ M₂₁ : ℝ → Ω₀ → ℕ),
      IsInteractingSkellamProcess P₀ N₁ N₂ n₁ n₂
        lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ ∧
      IsNonhomogeneousSkellamProcess P₀ S₁ n₁
        (fun r ↦ lam₁ r * delta₂ r) (fun r ↦ mu₁ r * delta₂ r) ∧
      IsNonhomogeneousSkellamProcess P₀ S₂ n₂
        (fun r ↦ delta₁ r * lam₂ r) (fun r ↦ delta₁ r * mu₂ r) ∧
      IsNonhomogeneousSkellamProcess P₀ S₃ 0
        (fun r ↦ lam₁ r * lam₂ r) (fun r ↦ mu₁ r * mu₂ r) ∧
      IsNonhomogeneousSkellamProcess P₀ S₄ 0
        (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r) (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r) ∧
      iIndepFun ![fun ω (t : ℝ≥0) ↦ S₁ t ω, fun ω (t : ℝ≥0) ↦ S₂ t ω,
        fun ω (t : ℝ≥0) ↦ S₃ t ω, fun ω (t : ℝ≥0) ↦ S₄ t ω] P₀ ∧
      (∀ t ω, N₁ t ω = S₁ t ω + S₃ t ω + S₄ t ω ∧ N₂ t ω = S₂ t ω + S₃ t ω - S₄ t ω) ∧
      IsNonhomogeneousPoissonProcess P₀ N
        (interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) ∧
      IsNonhomogeneousPoissonProcess P₀ M₁₂ eta₁₂ ∧
      IsNonhomogeneousPoissonProcess P₀ M₂₁ eta₂₁ ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P₀,
        (N (t + δ) ω = N t ω → N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω) ∧
        (N (t + δ) ω - N t ω = 1 → N₁ (t + δ) ω ≠ N₁ t ω ∨ N₂ (t + δ) ω ≠ N₂ t ω) ∧
        (M₁₂ (t + δ) ω - M₁₂ t ω = 1 → N (t + δ) ω - N t ω = 1 →
          N₁ (t + δ) ω - N₁ t ω = -1 ∧ N₂ (t + δ) ω - N₂ t ω = 1) ∧
        (M₂₁ (t + δ) ω - M₂₁ t ω = 1 → N (t + δ) ω - N t ω = 1 →
          N₁ (t + δ) ω - N₁ t ω = 1 ∧ N₂ (t + δ) ω - N₂ t ω = -1)) := by
  have := isProbabilityMeasure_unitPoissonLaw
  let ρ := tenRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁
  have hρ_nn : ∀ c, ∀ r ≥ 0, 0 ≤ ρ c r := fun c r hr ↦ by fin_cases c <;>
    (dsimp [ρ, tenRate]; simp only [mul_nonneg, hlam₁ r hr, hlam₂ r hr, hmu₁ r hr, hmu₂ r hr,
      hdelta₁ r hr, hdelta₂ r hr, heta₁₂ r hr, heta₂₁ r hr])
  have hρ_cont : ∀ c, ContinuousOn (ρ c) (Ici 0) := fun c ↦ by
    fin_cases c <;> dsimp [ρ, tenRate] <;> fun_prop
  have hρ_int : ∀ c, ∀ t ≥ 0, IntegrableOn (ρ c) (Ioc 0 t) := fun c t _ ↦
    integrableOn_Ioc_of_continuousOn_Ici (hρ_cont c) t
  let P₀ : Measure (Fin 10 → Measure (ℝ × ℝ)) := Measure.pi fun _ ↦ unitPoissonLaw
  let U : Fin 10 → Measure (ℝ × ℝ) → ℝ≥0 → ℕ := fun c x t ↦ unitPoissonTimeChange (ρ c) t x
  have hmU : ∀ c, Measurable (U c) := fun c ↦ measurable_pi_iff.mpr fun t ↦
    (isNonhomogeneousPoissonProcess_unitPoissonTimeChange (hρ_nn c) (hρ_int c)).measurable_eval t.2
  let M : Fin 10 → ℝ → (Fin 10 → Measure (ℝ × ℝ)) → ℕ :=
    fun c t ω ↦ unitPoissonTimeChange (ρ c) t (ω c)
  have hM : ∀ c, IsNonhomogeneousPoissonProcess P₀ (M c) (ρ c) :=
    fun c ↦ isNonhomogeneousPoissonProcess_comp_eval hρ_nn hρ_int c
  have hind_all : iIndepFun (fun c (ω : Fin 10 → Measure (ℝ × ℝ)) ↦ ω c) P₀ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hind_M : iIndepFun (fun (c : Fin 10) ω (t : ℝ≥0) ↦ M c t ω) P₀ := hind_all.comp U hmU
  let S₁ : ℝ → (Fin 10 → Measure (ℝ × ℝ)) → ℤ := fun t ω ↦ n₁ + (M 4 t ω : ℤ) - (M 6 t ω : ℤ)
  let S₂ : ℝ → (Fin 10 → Measure (ℝ × ℝ)) → ℤ := fun t ω ↦ n₂ + (M 5 t ω : ℤ) - (M 7 t ω : ℤ)
  let S₃ : ℝ → (Fin 10 → Measure (ℝ × ℝ)) → ℤ := fun t ω ↦ (M 0 t ω : ℤ) - (M 1 t ω : ℤ)
  let S₄ : ℝ → (Fin 10 → Measure (ℝ × ℝ)) → ℤ :=
    fun t ω ↦ ((M 2 t ω + M 8 t ω : ℕ) : ℤ) - ((M 3 t ω + M 9 t ω : ℕ) : ℤ)
  have hsum2 : ∀ a b : Fin 10, a ≠ b → IsNonhomogeneousPoissonProcess P₀
      (fun t ω ↦ M a t ω + M b t ω) (fun r ↦ ρ a r + ρ b r) := fun a b hab ↦ by
    simpa [Fin.sum_univ_two] using isNonhomogeneousPoissonProcess_sum_of_iIndepFun (κ := Fin 2)
      (M := fun i ↦ M (![a, b] i)) (r := fun i ↦ ρ (![a, b] i))
      (fun i ↦ hρ_nn _) (fun i ↦ hρ_int _) (fun i ↦ hM _)
      (hind_M.precomp (g := ![a, b]) fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all)
  have hind2 : ∀ a b : Fin 10, a ≠ b →
      IndepFun (fun ω (t : ℝ≥0) ↦ M a t ω) (fun ω (t : ℝ≥0) ↦ M b t ω) P₀ := fun a b hab ↦
    (hind_all.indepFun hab).comp (hmU a) (hmU b)
  have hS₁ : IsNonhomogeneousSkellamProcess P₀ S₁ n₁ (fun r ↦ lam₁ r * delta₂ r)
      (fun r ↦ mu₁ r * delta₂ r) := by simpa [S₁, ρ, tenRate] using
    isNonhomogeneousSkellamProcess_of_indep_poisson n₁ (hM 4) (hM 6) (hind2 4 6 (by decide))
  have hS₂ : IsNonhomogeneousSkellamProcess P₀ S₂ n₂ (fun r ↦ delta₁ r * lam₂ r)
      (fun r ↦ delta₁ r * mu₂ r) := by simpa [S₂, ρ, tenRate] using
    isNonhomogeneousSkellamProcess_of_indep_poisson n₂ (hM 5) (hM 7) (hind2 5 7 (by decide))
  have hS₃ : IsNonhomogeneousSkellamProcess P₀ S₃ 0 (fun r ↦ lam₁ r * lam₂ r)
      (fun r ↦ mu₁ r * mu₂ r) := by simpa [S₃, ρ, tenRate] using
    isNonhomogeneousSkellamProcess_of_indep_poisson 0 (hM 0) (hM 1) (hind2 0 1 (by decide))
  have hS₄ : IsNonhomogeneousSkellamProcess P₀ S₄ 0 (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r)
      (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r) := by
    let B₂ : Fin 2 → Set (Fin 10) := ![{2, 8}, {3, 9}]
    let g₂ : ∀ k : Fin 2, (B₂ k → Measure (ℝ × ℝ)) → (ℝ≥0 → ℕ) := fun
      | 0 => fun f t ↦ U 2 (f ⟨2, by simp [B₂]⟩) t + U 8 (f ⟨8, by simp [B₂]⟩) t
      | 1 => fun f t ↦ U 3 (f ⟨3, by simp [B₂]⟩) t + U 9 (f ⟨9, by simp [B₂]⟩) t
    have hm_u : ∀ k c (hc : c ∈ B₂ k), Measurable fun (f : B₂ k → _) ↦ U c (f ⟨c, hc⟩) :=
      fun k c hc ↦ (hmU c).comp (measurable_pi_apply (⟨c, hc⟩ : B₂ k))
    have hind₂ := (iIndepFun_fin_of_disjoint_blocks hind_all measurable_pi_apply B₂ g₂
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [B₂, Set.disjoint_left])
      fun k ↦ by
        fin_cases k <;> exact measurable_pi_iff.mpr fun t ↦
          ((measurable_pi_apply t).comp (hm_u _ _ _)).add
            ((measurable_pi_apply t).comp (hm_u _ _ _))).indepFun (by decide : (0 : Fin 2) ≠ 1)
    simpa [S₄, ρ, tenRate] using isNonhomogeneousSkellamProcess_of_indep_poisson 0
      (hsum2 2 8 (by decide)) (hsum2 3 9 (by decide))
      (hind₂.congr (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl))
  have hind_S : iIndepFun ![fun ω (t : ℝ≥0) ↦ S₁ t ω, fun ω (t : ℝ≥0) ↦ S₂ t ω,
      fun ω (t : ℝ≥0) ↦ S₃ t ω, fun ω (t : ℝ≥0) ↦ S₄ t ω] P₀ := by
    let B : Fin 4 → Set (Fin 10) := ![{4, 6}, {5, 7}, {0, 1}, {2, 8, 3, 9}]
    have hm_col : ∀ {k : Fin 4} c (hc : c ∈ B k) t,
        Measurable fun f : B k → Measure (ℝ × ℝ) ↦ (U c (f ⟨c, hc⟩) t : ℤ) :=
      fun c hc t ↦ Measurable.of_discrete.comp
        ((measurable_pi_apply t).comp ((hmU c).comp (measurable_pi_apply (⟨c, hc⟩ : B _))))
    let g : ∀ k : Fin 4, (B k → Measure (ℝ × ℝ)) → (ℝ≥0 → ℤ) := fun
      | 0 => fun f t ↦ n₁ + (U 4 (f ⟨4, by simp [B]⟩) t : ℤ) - (U 6 (f ⟨6, by simp [B]⟩) t : ℤ)
      | 1 => fun f t ↦ n₂ + (U 5 (f ⟨5, by simp [B]⟩) t : ℤ) - (U 7 (f ⟨7, by simp [B]⟩) t : ℤ)
      | 2 => fun f t ↦ (U 0 (f ⟨0, by simp [B]⟩) t : ℤ) - (U 1 (f ⟨1, by simp [B]⟩) t : ℤ)
      | 3 => fun f t ↦ ((U 2 (f ⟨2, by simp [B]⟩) t : ℤ) + (U 8 (f ⟨8, by simp [B]⟩) t : ℤ)) -
          ((U 3 (f ⟨3, by simp [B]⟩) t : ℤ) + (U 9 (f ⟨9, by simp [B]⟩) t : ℤ))
    exact (iIndepFun_fin_of_disjoint_blocks hind_all measurable_pi_apply B g
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [B, Set.disjoint_left])
      fun k ↦ by
        fin_cases k <;> exact measurable_pi_iff.mpr fun t ↦ by
          first
          | exact (measurable_const.add (hm_col _ _ t)).sub (hm_col _ _ t)
          | exact (hm_col _ _ t).sub (hm_col _ _ t)
          | exact ((hm_col _ _ t).add (hm_col _ _ t)).sub
              ((hm_col _ _ t).add (hm_col _ _ t))).congr fun k ↦
      Eventually.of_forall fun ω ↦ by fin_cases k <;> funext t <;> simp [g, S₁, S₂, S₃, S₄, M, U]
  have heqR : (fun x ↦ ∑ c : Fin 10, ρ c x) =
      interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ := by
    funext x; rw [sum_fin10, interactingSkellamTotalRate_eq]; dsimp [ρ, tenRate]; ring
  exact ⟨Fin 10 → Measure (ℝ × ℝ), inferInstance, P₀,
    fun t ω ↦ S₁ t ω + S₃ t ω + S₄ t ω, fun t ω ↦ S₂ t ω + S₃ t ω - S₄ t ω,
    S₁, S₂, S₃, S₄, fun t ω ↦ ∑ c : Fin 10, M c t ω, M 9, M 8,
    tenPoisson_isInteractingSkellam hρ_nn hρ_cont hM hind_M heqR, hS₁, hS₂, hS₃, hS₄, hind_S,
    fun _ _ ↦ ⟨rfl, rfl⟩,
    heqR ▸ isNonhomogeneousPoissonProcess_sum_of_iIndepFun hρ_nn hρ_int hM hind_M,
    by simpa [ρ, tenRate] using hM 9, by simpa [ρ, tenRate] using hM 8, tenPoisson_couple hM⟩

/-- In any `IsInteractingSkellamProcess`, the state-change probability
$P\bigl((N_1(t + \delta), N_2(t + \delta)) \ne (N_1(t), N_2(t))\bigr)$ has right-derivative
`interactingSkellamTotalRate ... t` at $\delta = 0$. -/
theorem IsInteractingSkellamProcess.hasDerivWithinAt_ne
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun δ ↦ P.real {ω | N₁ (t + δ) ω ≠ N₁ t ω ∨ N₂ (t + δ) ω ≠ N₂ t ω})
      (interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t) (Ici 0) 0 := by
  have := proc_prob hproc
  refine (((((isInteractingSkellamProcess_iff ..).mp hproc).2.2.2.2.2 ht).2.const_sub 1).congr_deriv
    (neg_neg _)).congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 ≤ δ)
  have hmA : MeasurableSet {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω} :=
    (measurableSet_eq_fun (proc_meas hproc (by linarith)).1 (proc_meas hproc ht).1).inter
      (measurableSet_eq_fun (proc_meas hproc (by linarith)).2 (proc_meas hproc ht).2)
  rw [show {ω | N₁ (t + δ) ω ≠ N₁ t ω ∨ N₂ (t + δ) ω ≠ N₂ t ω} =
      {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω}ᶜ by
        ext ω; simp only [Set.mem_compl_iff, mem_ofPred_eq]; tauto,
    measureReal_compl hmA, probReal_univ]

/-- **General `IsInteractingSkellamProcess` jump-counting characterization (`Eq. (2.11)`)**: any
orderly $\mathbb{N}$-valued counting process `N` tracking state changes of `(N₁, N₂)` is a
non-homogeneous Poisson process with rate `interactingSkellamTotalRate`. -/
theorem isNonhomogeneousPoissonProcess_of_interactingSkellam_jumpCount
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    {N : ℝ → Ω → ℕ} (hmN : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t)) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN_le : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ᵐ ω ∂P, N s ω ≤ N t ω)
    (hN_ind : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N t ω : ℤ)) P)
    (hN_left : ∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun s ↦ P.real {ω | N t ω ≠ N s ω}) (𝓝[<] t) (𝓝 0))
    (hN_stay : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω = N t ω → N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω)
    (hN_one : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω - N t ω = 1 → N₁ (t + δ) ω ≠ N₁ t ω ∨ N₂ (t + δ) ω ≠ N₂ t ω)
    (hN_two : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun δ ↦ P.real {ω | 2 ≤ N (t + δ) ω - N t ω}) 0 (Ici 0) 0) :
    IsNonhomogeneousPoissonProcess P N
      (interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) := by
  have := proc_prob hproc
  let barLam := interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁
  have hbar_cont := totalRate_continuousOn hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂
    hc_eta₁₂ hc_eta₂₁
  have hderiv : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω = N t ω}) (-(barLam t)) (Ici 0) 0 ∧
      HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω - N t ω = 1}) (barLam t) (Ici 0) 0 := by
    intro t ht
    let S0 : ℝ → Set Ω := fun δ ↦ {ω | N (t + δ) ω = N t ω}
    let S1 : ℝ → Set Ω := fun δ ↦ {ω | N (t + δ) ω - N t ω = 1}
    let S2 : ℝ → Set Ω := fun δ ↦ {ω | 2 ≤ N (t + δ) ω - N t ω}
    let A0 : ℝ → Set Ω := fun δ ↦ {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω}
    have hA0_le : ∀ δ ≥ 0, P.real (A0 δ) - P.real (S2 δ) ≤ P.real (S0 δ) := fun δ hδ ↦ by
      have hsub : A0 δ ≤ᵐ[P] (S0 δ ∪ S2 δ : Set Ω) := by
        filter_upwards [hN_le ht (le_add_of_nonneg_right hδ), hN_one ht δ hδ] with ω _ hone hA
        by_cases h0 : N (t + δ) ω = N t ω
        · exact Or.inl h0
        · by_cases h2 : 2 ≤ N (t + δ) ω - N t ω
          · exact Or.inr h2
          · exfalso; exact (hone (by omega)).elim (fun h ↦ h hA.1) (fun h ↦ h hA.2)
      have h1 : P.real (A0 δ) ≤ P.real (S0 δ ∪ S2 δ) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
      linarith [h1.trans (measureReal_union_le (S0 δ) (S2 δ))]
    have hstay_proc := (((isInteractingSkellamProcess_iff ..).mp hproc).2.2.2.2.2 ht).2
    have hS0_d : HasDerivWithinAt (fun δ ↦ P.real (S0 δ)) (-(barLam t)) (Ici 0) 0 :=
      hasDerivWithinAt_Ici_of_squeeze
        (by simp [S0, A0, show S2 0 = ∅ by ext ω; simp [S2]]) (by simp [S0, A0]) hA0_le
        (fun δ hδ ↦ ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono_ae (s := S0 δ) (t := A0 δ) (hN_stay ht δ hδ)))
        ((hstay_proc.sub (hN_two ht)).congr_deriv (sub_zero _)) hstay_proc
    have hS1_eq : ∀ δ ≥ 0, P.real (S1 δ) = 1 - P.real (S0 δ) - P.real (S2 δ) := fun δ hδ ↦ by
      let D : Ω → ℕ := fun ω ↦ N (t + δ) ω - N t ω
      have hmD : Measurable D := (hmN (by linarith)).sub (hmN ht)
      have hae0 : S0 δ =ᵐ[P] (D ⁻¹' {0} : Set Ω) :=
        (hN_le ht (le_add_of_nonneg_right hδ)).mono fun ω hle ↦
          ⟨fun (h : N (t + δ) ω = N t ω) ↦ Nat.sub_eq_zero_of_le h.le,
           fun h ↦ le_antisymm (Nat.sub_eq_zero_iff_le.mp h) hle⟩
      have hmS2 : MeasurableSet (S2 δ) := hmD (MeasurableSet.of_discrete (s := Ici 2))
      rw [show S1 δ = (D ⁻¹' {0} ∪ S2 δ)ᶜ by ext ω; simp [S1, S2, D]; omega,
        measureReal_compl ((hmD (measurableSet_singleton 0)).union hmS2), probReal_univ,
        measureReal_union (Set.disjoint_left.mpr fun ω (h0 : D ω = 0) (h2 : 2 ≤ D ω) ↦ by omega)
          hmS2, measureReal_congr hae0]; ring
    exact ⟨hS0_d, ((hS0_d.const_sub 1).sub (hN_two ht)).congr_deriv (by ring)
      |>.congr_of_eventuallyEq_of_mem
        (by filter_upwards [self_mem_nhdsWithin] with δ hδ using hS1_eq δ hδ) self_mem_Ici⟩
  let X : ℝ → Ω → (Unit → ℤ) := fun t ω _ ↦ (N t ω : ℤ)
  let φ : ℤ →+ (Unit → ℤ) := { toFun := fun n _ ↦ n, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hpg (z : ℂ) (hz : ‖z‖ = 1) :=
    mvComplexLaurentPGF_of_infinitesimal_jumps (X := X) (x₀ := (0 : Unit → ℤ))
      (J := {fun _ : Unit ↦ (1 : ℤ)}) (r := fun _ ↦ barLam) (by simp [funext_iff])
      (fun _ _ ↦ hbar_cont) (fun t ht ↦ measurable_pi_iff.mpr fun _ ↦
        Measurable.of_discrete.comp (hmN ht))
      (hN0.mono fun ω hω ↦ funext fun _ ↦ by simp [X, hω])
      (fun k grid hmono ↦ ((hN_ind.map' (f := φ) Measurable.of_discrete) k grid hmono).congr
        fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      (fun t ht ↦ (hN_left ht).congr fun s ↦ congrArg P.real (by ext ω; simp [X, funext_iff]))
      (fun t ht v hv ↦ (Finset.mem_singleton.mp hv) ▸ (hderiv ht).2.congr_of_eventuallyEq_of_mem
        (Eventually.of_forall fun δ ↦ congrArg P.real (by ext ω; simp [X, funext_iff]; omega))
        self_mem_Ici)
      (fun t ht ↦ by
        simp only [Finset.sum_singleton]
        exact (hderiv ht).1.congr_of_eventuallyEq_of_mem (Eventually.of_forall fun δ ↦
          congrArg P.real (by ext ω; simp [X, funext_iff])) self_mem_Ici)
      (z := fun _ ↦ z) fun _ ↦ hz
  rw [isNonhomogeneousPoissonProcess_iff]
  refine ⟨inferInstance, hmN, hN0, hN_le, hN_ind, fun s t hs hst ↦ ?_⟩
  let q : ℝ≥0 := (cumulativeRate barLam s t).toNNReal
  have hq : (q : ℝ) = cumulativeRate barLam s t := Real.coe_toNNReal _
    (cumulativeRate_nonneg_of_nonnegOn (fun r hr ↦ totalRate_nonneg_of_proc hproc hr) hs t)
  have hid_int : IdentDistrib (fun ω ↦ (N t ω : ℤ) - (N s ω : ℤ)) id P
      ((poissonMeasure q).map (Nat.cast : ℕ → ℤ)) :=
    identDistrib_of_complexLaurentPGF_sphere_eq ((Measurable.of_discrete.comp
      (hmN (hs.trans hst))).sub (Measurable.of_discrete.comp (hmN hs))).aemeasurable
      aemeasurable_id fun z hz ↦ by
      have hL := (hpg z hz).1 hs hst
      simp only [mvComplexLaurentPGF_apply, Finset.univ_unique, Finset.prod_singleton,
        Finset.sum_singleton, zpow_one, Pi.sub_apply, X] at hL
      rw [complexLaurentPGF_apply, hL, complexLaurentPGF_apply, integral_map
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      simp_rw [id_eq, zpow_natCast, poissonMeasure_complexPGF, hq]; congr 1; ring
  have hmap_nat : P.map (fun ω ↦ N t ω - N s ω) =
      P.map (fun ω ↦ ((N t ω : ℤ) - (N s ω : ℤ)).toNat) :=
    Measure.map_congr (by filter_upwards [hN_le hs hst] with ω hle; omega)
  have hmap_rhs : ((poissonMeasure q).map (Nat.cast : ℕ → ℤ)).map Int.toNat = poissonMeasure q := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; exact Measure.map_id
  exact ⟨((hmN (hs.trans hst)).sub (hmN hs)).aemeasurable,
    hmap_nat.trans ((hid_int.comp (Measurable.of_discrete (f := Int.toNat))).map_eq.trans hmap_rhs)⟩

/-- **Finite-dimensional equality in law (`Eq. (2.11)`)**: any orderly jump-counting process `N` of
`(N₁, N₂)` has identical finite-dimensional distributions to any `IsNonhomogeneousPoissonProcess`
of rate `interactingSkellamTotalRate`. -/
theorem identDistrib_finset_interactingSkellam_jumpCount
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    {N : ℝ → Ω → ℕ} {N' : ℝ → Ω' → ℕ}
    (hmN : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t)) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN_le : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ᵐ ω ∂P, N s ω ≤ N t ω)
    (hN_ind : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N t ω : ℤ)) P)
    (hN_left : ∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun s ↦ P.real {ω | N t ω ≠ N s ω}) (𝓝[<] t) (𝓝 0))
    (hN_stay : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω = N t ω → N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω)
    (hN_one : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω - N t ω = 1 → N₁ (t + δ) ω ≠ N₁ t ω ∨ N₂ (t + δ) ω ≠ N₂ t ω)
    (hN_two : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun δ ↦ P.real {ω | 2 ≤ N (t + δ) ω - N t ω}) 0 (Ici 0) 0)
    (hN' : IsNonhomogeneousPoissonProcess P' N'
      (interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁))
    (I : Finset ℝ≥0) :
    IdentDistrib (fun ω (t : I) ↦ N (t : ℝ) ω) (fun ω' (t : I) ↦ N' (t : ℝ) ω') P P' := by
  have hN := isNonhomogeneousPoissonProcess_of_interactingSkellam_jumpCount hproc hc_lam₁ hc_lam₂
    hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁ hmN hN0 hN_le hN_ind hN_left hN_stay
    hN_one hN_two
  exact (identDistrib_finset_of_hasIndepIncrements_init (x₀ := (0 : ℤ))
    hN.hasIndepIncrements hN'.hasIndepIncrements
    (fun t ht ↦ Measurable.of_discrete.comp (hN.measurable_eval ht))
    (fun t ht ↦ Measurable.of_discrete.comp (hN'.measurable_eval ht))
    (hN.ae_zero.mono fun ω h ↦ by simp [h]) (hN'.ae_zero.mono fun ω' h ↦ by simp [h])
    (fun s t hs hst ↦ (hN.hasLaw_int_sub hs hst).identDistrib (hN'.hasLaw_int_sub hs hst))
    I).comp (Measurable.of_discrete (f := fun g : I → ℤ ↦ fun t : I ↦ (g t).toNat))

end Remark21

/-! ### 2. Remark 2.2: Covariance of Components `(2.12)` -/

section Remark22

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {S N₁ N₂ : ℝ → Ω → ℤ} {n₀ n₁ n₂ : ℤ} {r₁ r₂ : ℝ → ℝ}
  {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ}

/-- Every evaluation $S(t)$ of a non-homogeneous classical Skellam process is square-integrable. -/
theorem IsNonhomogeneousSkellamProcess.memLp_two_eval
    (hS : IsNonhomogeneousSkellamProcess P S n₀ r₁ r₂) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ (S t ω : ℝ)) 2 P := by
  have := hS.isProbabilityMeasure
  have hmem : MemLp (Int.cast : ℤ → ℝ) 2 (TauCeti.Probability.skellamMeasure
      (cumulativeRate r₁ 0 t).toNNReal (cumulativeRate r₂ 0 t).toNNReal) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (TauCeti.Probability.integrable_pow_intCast_skellamMeasure _ _ 2)
  rw [show (fun ω ↦ (S t ω : ℝ)) = fun ω ↦ ((S t ω - n₀ : ℤ) : ℝ) + (n₀ : ℝ) by
    ext ω; push_cast; ring]
  exact ((hS.hasLaw_sub_init ht).memLp_comp hmem).add (memLp_const _)

/-- Variance of a non-homogeneous classical Skellam process at $t \ge 0$:
$\mathrm{Var}(S(t)) = \Lambda_1(0, t) + \Lambda_2(0, t)$. -/
theorem IsNonhomogeneousSkellamProcess.variance_eval
    (hS : IsNonhomogeneousSkellamProcess P S n₀ r₁ r₂)
    (hr₁ : ∀ r ≥ 0, 0 ≤ r₁ r) (hr₂ : ∀ r ≥ 0, 0 ≤ r₂ r) {t : ℝ} (ht : 0 ≤ t) :
    Var[fun ω ↦ (S t ω : ℝ); P] = cumulativeRate r₁ 0 t + cumulativeRate r₂ 0 t := by
  have := hS.isProbabilityMeasure
  have hm_sub : Measurable (fun ω ↦ S t ω - n₀) := (hS.measurable_eval ht).sub measurable_const
  let f : Ω → ℝ := fun ω ↦ ((S t ω - n₀ : ℤ) : ℝ)
  have hmf : AEStronglyMeasurable f P := (Measurable.of_discrete.comp hm_sub).aestronglyMeasurable
  rw [show (fun ω ↦ (S t ω : ℝ)) = fun ω ↦ f ω + (n₀ : ℝ) by ext ω; dsimp [f]; push_cast; ring,
    variance_add_const hmf, show f = (Int.cast : ℤ → ℝ) ∘ fun ω ↦ S t ω - n₀ from rfl,
    ← variance_map Measurable.of_discrete.aemeasurable hm_sub.aemeasurable,
    (hS.hasLaw_sub_init ht).map_eq, TauCeti.Probability.variance_intCast_skellamMeasure,
    Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn hr₁ le_rfl t),
    Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn hr₂ le_rfl t)]

/-- Autocovariance of a non-homogeneous classical Skellam process for $0 \le s \le t$:
$\mathrm{Cov}(S(s), S(t)) = \mathrm{Var}(S(s)) = \Lambda_1(0, s) + \Lambda_2(0, s)$. -/
theorem IsNonhomogeneousSkellamProcess.covariance_eval
    (hS : IsNonhomogeneousSkellamProcess P S n₀ r₁ r₂)
    (hr₁ : ∀ r ≥ 0, 0 ≤ r₁ r) (hr₂ : ∀ r ≥ 0, 0 ≤ r₂ r) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cov[fun ω ↦ (S s ω : ℝ), fun ω ↦ (S t ω : ℝ); P] =
      cumulativeRate r₁ 0 s + cumulativeRate r₂ 0 s := by
  have := hS.isProbabilityMeasure; have hs_lp := hS.memLp_two_eval hs
  let inc : Ω → ℝ := fun ω ↦ (S t ω : ℝ) - (S s ω : ℝ)
  have hinc_lp : MemLp inc 2 P := (hS.memLp_two_eval (hs.trans hst)).sub hs_lp
  have hind : IndepFun (fun ω ↦ (S s ω : ℝ)) inc P := by
    simpa [inc, Function.comp_def] using
      (indepFun_eval_sub_of_hasIndepIncrements hS.ae_zero hS.hasIndepIncrements hs hst).comp
        (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ)))
        (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ)))
  rw [show (fun ω ↦ (S t ω : ℝ)) = (fun ω ↦ (S s ω : ℝ)) + inc by ext ω; simp [inc],
    covariance_add_right hs_lp hs_lp hinc_lp, covariance_self hs_lp.aemeasurable,
    hind.covariance_eq_zero hs_lp hinc_lp, add_zero, hS.variance_eval hr₁ hr₂ hs]

section InteractingRates

variable
  (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
    lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
  (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
  (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
  (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
  (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
  (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r) (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r)
  (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r) (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
  (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)

include hproc hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁
  hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁

/-- Every evaluation $N_1(t)$ of an interacting Skellam process is square-integrable. -/
theorem IsInteractingSkellamProcess.memLp_two_fst {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ (N₁ t ω : ℝ)) 2 P :=
  (hproc.marginal_fst hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ hc_lam₁ hc_lam₂
    hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁).memLp_two_eval ht

/-- Every evaluation $N_2(t)$ of an interacting Skellam process is square-integrable. -/
theorem IsInteractingSkellamProcess.memLp_two_snd {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ (N₂ t ω : ℝ)) 2 P :=
  (hproc.marginal_snd hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ hc_lam₁ hc_lam₂
    hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁).memLp_two_eval ht

/-- **Covariance between components `(2.12)`**: for $0 \le s \le t$,
$$\mathrm{Cov}\bigl(N_1(s), N_2(t)\bigr) = \int_0^s \bigl[(\lambda_1(r) - \mu_1(r))
  (\lambda_2(r) - \mu_2(r)) - (\eta_{12}(r) + \eta_{21}(r))\bigr]\,dr,$$
proved via the four-Skellam decomposition reducing to $\mathrm{Var}(S_3(s)) - \mathrm{Var}(S_4(s))$.
-/
theorem IsInteractingSkellamProcess.covariance_eval {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cov[fun ω ↦ (N₁ s ω : ℝ), fun ω ↦ (N₂ t ω : ℝ); P] =
      ∫ r in Ioc 0 s, ((lam₁ r - mu₁ r) * (lam₂ r - mu₂ r) - (eta₁₂ r + eta₂₁ r)) := by
  obtain ⟨Ω₀, _, P₀, _, _, S₁, S₂, S₃, S₄, _, _, _, _, hS₁, hS₂, hS₃, hS₄, hind_S, _, _, _, _, _⟩ :=
    exists_tenPoisson_interactingSkellam n₁ n₂ hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂
      hc_eta₁₂ hc_eta₂₁ hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁
  have := proc_prob hproc; have := hS₁.isProbabilityMeasure; have ht : 0 ≤ t := hs.trans hst
  have hid := identDistrib_interactingSkellam_fin hproc hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂
    heta₁₂ heta₂₁ hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁
    hS₁ hS₂ hS₃ hS₄ hind_S ![⟨s, hs⟩, ⟨t, ht⟩]
  let X : Fin 4 → Ω₀ → ℝ := ![fun ω ↦ (S₁ s ω : ℝ), 0, fun ω ↦ (S₃ s ω : ℝ), fun ω ↦ (S₄ s ω : ℝ)]
  let Y : Fin 4 → Ω₀ → ℝ := ![0, fun ω ↦ (S₂ t ω : ℝ), fun ω ↦ (S₃ t ω : ℝ), fun ω ↦ -(S₄ t ω : ℝ)]
  have hmX : ∀ i, MemLp (X i) 2 P₀ := fun i ↦ by
    fin_cases i <;> [exact hS₁.memLp_two_eval hs; exact memLp_const _;
      exact hS₃.memLp_two_eval hs; exact hS₄.memLp_two_eval hs]
  have hmY : ∀ i, MemLp (Y i) 2 P₀ := fun i ↦ by
    fin_cases i <;> [exact memLp_const _; exact hS₂.memLp_two_eval ht;
      exact hS₃.memLp_two_eval ht; exact (hS₄.memLp_two_eval ht).neg]
  have hcov_eq : cov[fun ω ↦ (N₁ s ω : ℝ), fun ω ↦ (N₂ t ω : ℝ); P] =
      cov[fun ω ↦ ∑ i : Fin 4, X i ω, fun ω ↦ ∑ j : Fin 4, Y j ω; P₀] := by
    have hL := covariance_map (μ := P) Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable hid.aemeasurable_fst
      (X := fun g : Fin 2 → ℤ × ℤ ↦ ((g 0).1 : ℝ)) (Y := fun g ↦ ((g 1).2 : ℝ))
    rw [hid.map_eq, covariance_map Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable hid.aemeasurable_snd] at hL
    change cov[fun ω ↦ ((S₁ s ω + S₃ s ω + S₄ s ω : ℤ) : ℝ),
        fun ω ↦ ((S₂ t ω + S₃ t ω - S₄ t ω : ℤ) : ℝ); P₀] =
      cov[fun ω ↦ (N₁ s ω : ℝ), fun ω ↦ (N₂ t ω : ℝ); P] at hL
    simpa [Fin.sum_univ_four, X, Y, Int.cast_add, Int.cast_sub, sub_eq_add_neg] using hL.symm
  have hind_XY : ∀ i j : Fin 4, i ≠ j → IndepFun (X i) (Y j) P₀ := fun i j hij ↦ by
    have hm1 : Measurable (fun g : ℝ≥0 → ℤ ↦ if i = 1 then (0 : ℝ) else (g ⟨s, hs⟩ : ℝ)) := by
      split_ifs <;> fun_prop
    have hm2 : Measurable (fun g : ℝ≥0 → ℤ ↦
        if j = 0 then (0 : ℝ) else if j = 3 then -(g ⟨t, ht⟩ : ℝ) else (g ⟨t, ht⟩ : ℝ)) := by
      split_ifs <;> fun_prop
    exact ((hind_S.indepFun hij).comp hm1 hm2).congr
      (Eventually.of_forall fun _ ↦ by fin_cases i <;> rfl)
      (Eventually.of_forall fun _ ↦ by fin_cases j <;> rfl)
  rw [hcov_eq, covariance_fun_sum_fun_sum hmX hmY,
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i
      (fun j _ hji ↦ (hind_XY i j hji.symm).covariance_eq_zero (hmX i) (hmY j))
      (fun h ↦ absurd (Finset.mem_univ i) h), Fin.sum_univ_four]
  simp only [X, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    covariance_zero_right, covariance_zero_left, covariance_fun_neg_right, zero_add]
  have hr := fun j (r : ℝ) (hr : 0 ≤ r) ↦
    rate_nonneg hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ j hr
  rw [hS₃.covariance_eval (fun r h ↦ (interactingSkellamRate_eq ..).1 ▸ hr 0 r h)
      (fun r h ↦ (interactingSkellamRate_eq ..).2.1 ▸ hr 1 r h) hs hst,
    hS₄.covariance_eval (fun r h ↦ (interactingSkellamRate_eq ..).2.2.1 ▸ hr 2 r h)
      (fun r h ↦ (interactingSkellamRate_eq ..).2.2.2.1 ▸ hr 3 r h) hs hst,
    cumulativeRate_def, cumulativeRate_def, cumulativeRate_def, cumulativeRate_def]
  have hi0 : IntegrableOn (fun r ↦ lam₁ r * lam₂ r) (Ioc 0 s) :=
    integrableOn_Ioc_of_continuousOn_Ici (hc_lam₁.mul hc_lam₂) s
  have hi1 : IntegrableOn (fun r ↦ mu₁ r * mu₂ r) (Ioc 0 s) :=
    integrableOn_Ioc_of_continuousOn_Ici (hc_mu₁.mul hc_mu₂) s
  have hi2 : IntegrableOn (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r) (Ioc 0 s) :=
    integrableOn_Ioc_of_continuousOn_Ici ((hc_lam₁.mul hc_mu₂).add hc_eta₂₁) s
  have hi3 : IntegrableOn (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r) (Ioc 0 s) :=
    integrableOn_Ioc_of_continuousOn_Ici ((hc_mu₁.mul hc_lam₂).add hc_eta₁₂) s
  have hi01 : IntegrableOn (fun r ↦ lam₁ r * lam₂ r + mu₁ r * mu₂ r) (Ioc 0 s) := hi0.add hi1
  have hi23 : IntegrableOn (fun r ↦ (lam₁ r * mu₂ r + eta₂₁ r) +
      (mu₁ r * lam₂ r + eta₁₂ r)) (Ioc 0 s) := hi2.add hi3
  rw [← integral_add hi0 hi1, ← integral_add hi2 hi3, ← sub_eq_add_neg, ← integral_sub hi01 hi23]
  exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by ring

/-- Stationarity of the cross-covariance beyond the earlier time (`0 ≤ s ≤ t`):
$\mathrm{Cov}(N_1(s), N_2(t)) = \mathrm{Cov}(N_1(s), N_2(s))$. -/
theorem IsInteractingSkellamProcess.covariance_eq_self {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cov[fun ω ↦ (N₁ s ω : ℝ), fun ω ↦ (N₂ t ω : ℝ); P] =
      cov[fun ω ↦ (N₁ s ω : ℝ), fun ω ↦ (N₂ s ω : ℝ); P] := by
  rw [hproc.covariance_eval hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁
      hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ hs hst,
    hproc.covariance_eval hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁
      hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ hs le_rfl]

/-! ### 3. Remark 2.3: Repaired Joint Probability Mass Function `(2.13)` -/

/-- **Repaired joint PMF series `(2.13)` via `TauCeti.Probability.skellamMeasure`**: for every
$t \ge 0$ and $(m, n) \in \mathbb{Z}^2$, the joint probability $P(N_1(t) = m, N_2(t) = n)$ is
given by the convergent double series over $(h, k) \in \mathbb{Z} \times \mathbb{Z}$ with parity
constraint $2 \mid (m - h - n_1) + (n - k - n_2)$. -/
theorem interactingSkellam_pmf_hasSum_skellamMeasure {t : ℝ} (ht : 0 ≤ t) (m n : ℤ) :
    HasSum (fun p : ℤ × ℤ ↦
      if Even ((m - p.1 - n₁) + (n - p.2 - n₂)) then
        (TauCeti.Probability.skellamMeasure
            (cumulativeRate (fun r ↦ lam₁ r * delta₂ r) 0 t).toNNReal
            (cumulativeRate (fun r ↦ mu₁ r * delta₂ r) 0 t).toNNReal).real {p.1} *
          (TauCeti.Probability.skellamMeasure
            (cumulativeRate (fun r ↦ delta₁ r * lam₂ r) 0 t).toNNReal
            (cumulativeRate (fun r ↦ delta₁ r * mu₂ r) 0 t).toNNReal).real {p.2} *
          (TauCeti.Probability.skellamMeasure
            (cumulativeRate (fun r ↦ lam₁ r * lam₂ r) 0 t).toNNReal
            (cumulativeRate (fun r ↦ mu₁ r * mu₂ r) 0 t).toNNReal).real
              {((m - p.1 - n₁) + (n - p.2 - n₂)) / 2} *
          (TauCeti.Probability.skellamMeasure
            (cumulativeRate (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r) 0 t).toNNReal
            (cumulativeRate (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r) 0 t).toNNReal).real
              {((m - p.1 - n₁) - (n - p.2 - n₂)) / 2}
      else 0) (P.real {ω | N₁ t ω = m ∧ N₂ t ω = n}) := by
  obtain ⟨Ω₀, _, P₀, _, _, S₁, S₂, S₃, S₄, _, _, _, _, hS₁, hS₂, hS₃, hS₄, hind_S, _, _, _, _, _⟩ :=
    exists_tenPoisson_interactingSkellam n₁ n₂ hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂
      hc_eta₁₂ hc_eta₂₁ hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁
  have := proc_prob hproc; have := hS₁.isProbabilityMeasure
  have hid := identDistrib_interactingSkellam_eval hproc hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂
    heta₁₂ heta₂₁ hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁
    hS₁ hS₂ hS₃ hS₄ hind_S ht
  let μ : Fin 4 → Measure ℤ := ![
    TauCeti.Probability.skellamMeasure (cumulativeRate (fun r ↦ lam₁ r * delta₂ r) 0 t).toNNReal
      (cumulativeRate (fun r ↦ mu₁ r * delta₂ r) 0 t).toNNReal,
    TauCeti.Probability.skellamMeasure (cumulativeRate (fun r ↦ delta₁ r * lam₂ r) 0 t).toNNReal
      (cumulativeRate (fun r ↦ delta₁ r * mu₂ r) 0 t).toNNReal,
    TauCeti.Probability.skellamMeasure (cumulativeRate (fun r ↦ lam₁ r * lam₂ r) 0 t).toNNReal
      (cumulativeRate (fun r ↦ mu₁ r * mu₂ r) 0 t).toNNReal,
    TauCeti.Probability.skellamMeasure
      (cumulativeRate (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r) 0 t).toNNReal
      (cumulativeRate (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r) 0 t).toNNReal]
  have : ∀ i : Fin 4, IsProbabilityMeasure (μ i) := fun i ↦ by
    fin_cases i <;> dsimp [μ] <;> infer_instance
  let V : Fin 4 → Ω₀ → ℤ := ![fun ω ↦ S₁ t ω - n₁, fun ω ↦ S₂ t ω - n₂, S₃ t, S₄ t]
  let t₀ : ℝ≥0 := ⟨t, ht⟩
  have hind_V : iIndepFun V P₀ :=
    (hind_S.comp (fun i (g : ℝ≥0 → ℤ) ↦ g t₀ - ![n₁, n₂, 0, 0] i)
      fun _ ↦ (measurable_pi_apply t₀).sub measurable_const).congr fun i ↦
        Eventually.of_forall fun ω ↦ by fin_cases i <;> (simp [V, t₀]; rfl)
  have hlaw_V : ∀ i : Fin 4, HasLaw (V i) (μ i) P₀ := fun i ↦ by
    fin_cases i
    · exact hS₁.hasLaw_sub_init ht
    · exact hS₂.hasLaw_sub_init ht
    · simpa [V, μ] using hS₃.hasLaw_sub_init ht
    · simpa [V, μ] using hS₄.hasLaw_sub_init ht
  have hpi := hind_V.hasLaw_pi hlaw_V
  let F : Set (Fin 4 → ℤ) := {v | v 0 + v 2 + v 3 = m - n₁ ∧ v 1 + v 2 - v 3 = n - n₂}
  have hmV : Measurable (fun ω i ↦ V i ω) := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · exact (hS₁.measurable_eval ht).sub measurable_const
    · exact (hS₂.measurable_eval ht).sub measurable_const
    · exact hS₃.measurable_eval ht
    · exact hS₄.measurable_eval ht
  have hprob : P.real {ω | N₁ t ω = m ∧ N₂ t ω = n} = (Measure.pi μ).real F := by
    have hm1 := (proc_meas hproc ht).1.prodMk (proc_meas hproc ht).2
    have hm2 : Measurable (fun ω ↦ (S₁ t ω + S₃ t ω + S₄ t ω, S₂ t ω + S₃ t ω - S₄ t ω)) :=
      (((hS₁.measurable_eval ht).add (hS₃.measurable_eval ht)).add (hS₄.measurable_eval ht)).prodMk
        (((hS₂.measurable_eval ht).add (hS₃.measurable_eval ht)).sub (hS₄.measurable_eval ht))
    rw [show {ω | N₁ t ω = m ∧ N₂ t ω = n} = (fun ω ↦ (N₁ t ω, N₂ t ω)) ⁻¹' {(m, n)} by
          ext ω; simp [Prod.ext_iff],
      measureReal_def, ← Measure.map_apply hm1 (measurableSet_singleton _), hid.map_eq,
      Measure.map_apply hm2 (measurableSet_singleton _), ← measureReal_def,
      show (fun ω ↦ (S₁ t ω + S₃ t ω + S₄ t ω, S₂ t ω + S₃ t ω - S₄ t ω)) ⁻¹' {(m, n)} =
        (fun ω i ↦ V i ω) ⁻¹' F by ext ω; simp [F, V]; omega,
      measureReal_def, measureReal_def, ← hpi.map_eq, Measure.map_apply hmV .of_discrete]
  have hsum_v : HasSum (fun v : Fin 4 → ℤ ↦ (F.indicator (fun v ↦ (Measure.pi μ) {v}) v).toReal)
      ((Measure.pi μ).real F) :=
    (CompleteLattice.summable.hasSum_iff.mpr
      (Measure.tsum_indicator_apply_singleton (Measure.pi μ) F .of_discrete)).toReal
      (measure_ne_top _ _)
  let g : ℤ × ℤ → Fin 4 → ℤ := fun p ↦
    ![p.1, p.2, ((m - p.1 - n₁) + (n - p.2 - n₂)) / 2, ((m - p.1 - n₁) - (n - p.2 - n₂)) / 2]
  have hg_inj : Function.Injective g := fun p q hpq ↦ Prod.ext (congrFun hpq 0) (congrFun hpq 1)
  have hnot_range : ∀ v ∉ Set.range g,
      (F.indicator (fun v ↦ (Measure.pi μ) {v}) v).toReal = 0 := fun v hv ↦ by
    have hvF : v ∉ F := fun ⟨_, _⟩ ↦
      hv ⟨(v 0, v 1), by ext i; fin_cases i <;> dsimp [g] <;> omega⟩
    simp [Set.indicator_of_notMem hvF]
  rw [hprob]; refine ((hg_inj.hasSum_iff hnot_range).mpr hsum_v).congr_fun fun p ↦ ?_
  split_ifs with hev
  · have hgF : g p ∈ F := by rcases hev with ⟨q, hq⟩; refine ⟨?_, ?_⟩ <;> dsimp [g] <;> omega
    rw [Function.comp_apply, Set.indicator_of_mem hgF, Measure.pi_singleton, ENNReal.toReal_prod,
      Fin.prod_univ_four]
    simp only [g, μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, measureReal_def]
  · have hgF : g p ∉ F := fun ⟨h1, h2⟩ ↦ hev ⟨g p 2, by dsimp [g] at h1 h2 ⊢; omega⟩
    rw [Function.comp_apply, Set.indicator_of_notMem hgF, ENNReal.toReal_zero]

/-- **Repaired modified Bessel series `(2.13)`**: when all eight cumulative interaction rates on
$(0, t]$ are strictly positive, `interactingSkellam_pmf_hasSum_skellamMeasure` expands into the
modified Bessel series over $(h, k) \in \mathbb{Z} \times \mathbb{Z}$ with parity constraint and
corrected exponents $((m - h - n_1) \pm (n - k - n_2))/4$. -/
theorem interactingSkellam_pmf_hasSum_besselI {t : ℝ} (ht : 0 ≤ t)
    (h1p : 0 < cumulativeRate (fun r ↦ lam₁ r * delta₂ r) 0 t)
    (h1m : 0 < cumulativeRate (fun r ↦ mu₁ r * delta₂ r) 0 t)
    (h2p : 0 < cumulativeRate (fun r ↦ delta₁ r * lam₂ r) 0 t)
    (h2m : 0 < cumulativeRate (fun r ↦ delta₁ r * mu₂ r) 0 t)
    (h3p : 0 < cumulativeRate (fun r ↦ lam₁ r * lam₂ r) 0 t)
    (h3m : 0 < cumulativeRate (fun r ↦ mu₁ r * mu₂ r) 0 t)
    (h4p : 0 < cumulativeRate (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r) 0 t)
    (h4m : 0 < cumulativeRate (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r) 0 t) (m n : ℤ) :
    let L1p := cumulativeRate (fun r ↦ lam₁ r * delta₂ r) 0 t
    let L1m := cumulativeRate (fun r ↦ mu₁ r * delta₂ r) 0 t
    let L2p := cumulativeRate (fun r ↦ delta₁ r * lam₂ r) 0 t
    let L2m := cumulativeRate (fun r ↦ delta₁ r * mu₂ r) 0 t
    let L3p := cumulativeRate (fun r ↦ lam₁ r * lam₂ r) 0 t
    let L3m := cumulativeRate (fun r ↦ mu₁ r * mu₂ r) 0 t
    let L4p := cumulativeRate (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r) 0 t
    let L4m := cumulativeRate (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r) 0 t
    HasSum (fun p : ℤ × ℤ ↦
      if Even ((m - p.1 - n₁) + (n - p.2 - n₂)) then
        Real.exp (-(L1p + L1m + L2p + L2m + L3p + L3m + L4p + L4m)) *
          (L1p / L1m) ^ ((p.1 : ℝ) / 2) * (L2p / L2m) ^ ((p.2 : ℝ) / 2) *
          (L3p / L3m) ^ ((((m - p.1 - n₁) + (n - p.2 - n₂) : ℤ) : ℝ) / 4) *
          (L4p / L4m) ^ ((((m - p.1 - n₁) - (n - p.2 - n₂) : ℤ) : ℝ) / 4) *
          Real.besselI (p.1 : ℝ) (2 * Real.sqrt (L1p * L1m)) *
          Real.besselI (p.2 : ℝ) (2 * Real.sqrt (L2p * L2m)) *
          Real.besselI ((((m - p.1 - n₁) + (n - p.2 - n₂)) / 2 : ℤ) : ℝ)
            (2 * Real.sqrt (L3p * L3m)) *
          Real.besselI ((((m - p.1 - n₁) - (n - p.2 - n₂)) / 2 : ℤ) : ℝ)
            (2 * Real.sqrt (L4p * L4m))
      else 0) (P.real {ω | N₁ t ω = m ∧ N₂ t ω = n}) := by
  have hsum := interactingSkellam_pmf_hasSum_skellamMeasure hproc hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂
    hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁ hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁
    ht m n
  have hbess : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ z : ℤ,
      (TauCeti.Probability.skellamMeasure a.toNNReal b.toNNReal).real {z} =
        Real.exp (-(a + b)) * (a / b) ^ ((z : ℝ) / 2) *
          Real.besselI (z : ℝ) (2 * Real.sqrt (a * b)) := fun {a b} ha hb z ↦ by
    rw [skellamMeasure_real_singleton_eq_besselI (Real.toNNReal_pos.mpr ha)
        (Real.toNNReal_pos.mpr hb), Real.coe_toNNReal _ ha.le, Real.coe_toNNReal _ hb.le,
      Real.sqrt_eq_rpow, ← Real.rpow_intCast ((a / b) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (div_nonneg ha.le hb.le)]; congr 3; ring
  have hhalf : ∀ z : ℤ, Even z → ((z / 2 : ℤ) : ℝ) / 2 = (z : ℝ) / 4 := fun z ⟨q, hq⟩ ↦ by
    rw [hq, show (q + q) / 2 = q by omega]; push_cast; ring
  extract_lets L1p L1m L2p L2m L3p L3m L4p L4m
  refine hsum.congr_fun fun p ↦ ?_
  split_ifs with hev
  · rw [hbess h1p h1m p.1, hbess h2p h2m p.2,
      hbess h3p h3m (((m - p.1 - n₁) + (n - p.2 - n₂)) / 2),
      hbess h4p h4m (((m - p.1 - n₁) - (n - p.2 - n₂)) / 2), hhalf _ hev,
      hhalf _ (by obtain ⟨q, hq⟩ := hev; exact ⟨q - (n - p.2 - n₂), by omega⟩),
      show -(L1p + L1m + L2p + L2m + L3p + L3m + L4p + L4m) =
        -(L1p + L1m) + (-(L2p + L2m) + (-(L3p + L3m) + -(L4p + L4m))) by ring,
      Real.exp_add, Real.exp_add, Real.exp_add]; ring
  · rfl

end InteractingRates

end Remark22

end Papers.arxiv_2510_12531

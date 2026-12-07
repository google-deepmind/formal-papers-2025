module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.ExponentialConeApprox
public import Papers.arxiv_2510_19122.DeterministicApprox
public import Papers.arxiv_2510_19122.PerformanceBounds
public import Papers.arxiv_2510_19122.HomogeneousSelectors
public import Papers.arxiv_2510_19122.UniformOrderStats
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous Performance Guarantees for `[ECA-SP]` (Theorem 1, Corollary 3, Proposition 5)

Formalization of the homogeneous-acceptance guarantees in Section 3.3.2 (and Sections
EC.1.9–EC.1.11) of Liu, Liu, and Qi (`arXiv:2510.19122v3`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1 (`theorem_homo`)**: expected approximation gap bound for `[ECA-SP]` under i.i.d.
  uniform utilities on `[a_i, b_i]`, homogeneous acceptance probabilities `p₀ > 0`, and `γ = θ`,
  proved via Lemma 3, `exists_isFeasibleASPEps_zero_rep_of_isFeasibleRec`,
  `card_activeSupSet_eq_theta_of_isOptimalECASP`, and `expected_opt_objE_homo_ge`.
- **Corollary 3 (`corollary_homo_exact_det`, `corollary_homo_exact`)**: exactness of `[ECA-SP]`
  at `θ = 1` for both deterministic utilities (`|D| ≤ |S|`) and random uniform utilities.
- **Proposition 5 (`alphaMax`, `kConst`, `alphaMax_pos`, `kConst_neg`,
  `prop_dominate_explicit_tau`, `prop_dominate`)**: sufficient condition `0 < α < alphaMax θ p₀`
  under which `[ECA-SP]` dominates `[DIMP-LP]` for small `τ > 0` when `θ ≥ 2`, `p₀ ∈ (0, 1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ProbabilityTheory unitInterval Topology

namespace Papers.arxiv_2510_19122

/-! ### Theorem 1 and Corollary 3 -/

section HomogeneousTheorems

variable {D S Ωu Ωξ : Type*}

private lemma demand_gap_bound_homo [Fintype S] [MeasurableSpace Ωξ] {θ : ℕ} (hθ : 1 ≤ θ)
    {u : D → S → ℝ} {ξ : D → S → Ωξ → ℝ} {p₀ : unitInterval} {μξ : Measure Ωξ}
    [IsProbabilityMeasure μξ] {x : D → S → ℝ} {i : D} {ai bi : ℝ}
    (hx : ∀ j, x i j = 0 ∨ x i j = 1) (hcard : (activeSupSet x i).card = θ)
    (hu : ∀ j, ai ≤ u i j ∧ u i j ≤ bi) (hai : 0 ≤ ai)
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μξ)
    (hIndep : iIndepFun (fun j ω ↦ ξ i j ω) μξ) :
    (1 - (1 - (p₀ : ℝ)) ^ θ) * demandMaxRec u x i - valE u ξ μξ x i ≤
      ((1 - (1 - (p₀ : ℝ)) ^ θ) - (p₀ : ℝ)) * (bi - ai) := by
  classical
  let T := activeSupSet x i
  have hT_pos : 0 < T.card := by dsimp [T]; omega
  have hT_ne : T.Nonempty := Finset.card_pos.mp hT_pos
  let e₀ : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let g : Fin T.card → ℝ := fun r ↦ u i (e₀ r).1
  let ord₀ : Fin T.card ≃ T := (Tuple.sortDesc g).trans e₀
  have hanti₀ : Antitone (fun r : Fin T.card ↦ u i (ord₀ r).1) := fun r₁ r₂ hr ↦
    Tuple.antitone_sortDesc g hr
  let ord : Fin θ ≃ T := (finCongr hcard.symm).trans ord₀
  have hanti : Antitone (fun r : Fin θ ↦ u i (ord r).1) := fun r₁ r₂ hr ↦ hanti₀ hr
  have hval := valE_eq_sum_rank_homo (fun j ↦ hai.trans (hu j).1) hLaw hIndep x ord hanti
  have hmax_eq : u i (ord ⟨0, hθ⟩).1 = demandMaxRec u x i := by
    rw [demandMaxRec_eq_sup' hx hT_ne (fun j _ ↦ hai.trans (hu j).1)]
    refine le_antisymm (Finset.le_sup' (u i) (ord ⟨0, hθ⟩).2) ?_
    refine Finset.sup'_le hT_ne (u i) fun j hj ↦ ?_
    calc
      u i j = u i (ord (ord.symm ⟨j, hj⟩)).1 := by simp
      _ ≤ u i (ord ⟨0, hθ⟩).1 := hanti (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hq_eq : 1 - (1 - (p₀ : ℝ)) ^ θ = ∑ r : Fin θ, (p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1 :=
    (sum_rankProb_eq_one_sub_pow_hg (p₀ : ℝ) θ).symm
  rw [hval, hq_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ r : Fin θ,
      ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1 * demandMaxRec u x i -
          (p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1 * u i (ord r).1) ≤
        if r.1 = 0 then 0 else ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1) * (bi - ai) := by
    intro r
    have hcoeff_nn : 0 ≤ (p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1 :=
      mul_nonneg p₀.2.1 (pow_nonneg (sub_nonneg.mpr p₀.2.2) r.1)
    by_cases hr0 : r.1 = 0
    · have hr_eq : r = ⟨0, hθ⟩ := Fin.ext hr0
      simp only [↓reduceIte, hr_eq, hmax_eq, sub_self, le_rfl]
    · simp only [hr0, ↓reduceIte, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
      have hle_b : demandMaxRec u x i ≤ bi := by
        rw [← hmax_eq]; exact (hu _).2
      linarith [(hu (ord r).1).1]
  have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin θ))) fun r _ ↦ hterm_le r
  refine hsum_le.trans_eq ?_
  have hrhs :
      ∑ r : Fin θ, (if r.1 = 0 then (0 : ℝ) else (p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1 * (bi - ai)) =
        (∑ r : Fin θ, if r.1 = 0 then (0 : ℝ) else (p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1) *
          (bi - ai) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  rw [hrhs]
  congr 1
  have hsplit : (∑ r : Fin θ, (p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1) =
      (p₀ : ℝ) + ∑ r : Fin θ, if r.1 = 0 then (0 : ℝ) else (p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun r : Fin θ ↦ (p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1)
      (Finset.mem_univ ⟨0, hθ⟩)]
    simp only [pow_zero, mul_one]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ
      (fun r : Fin θ ↦ if r.1 = 0 then (0 : ℝ) else (p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1)
      (Finset.mem_univ ⟨0, hθ⟩)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hne0 : r.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
    simp [hne0]
  linarith [hsplit]

private lemma pointwise_objE_diff_homo_le [Fintype D] [Fintype S] [MeasurableSpace Ωξ]
    {θ : ℕ} (hθ : 1 ≤ θ) (hS : Fintype.card S = θ * Fintype.card D) {τ : ℝ} (hτ : 0 < τ)
    {u : D → S → ℝ} {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ)) {ξ : D → S → Ωξ → ℝ}
    {μξ : Measure Ωξ} [IsProbabilityMeasure μξ] {a b : D → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hu : ∀ i j, a i ≤ u i j ∧ u i j ≤ b i)
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μξ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μξ)
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ}
    (hx_star : IsOptimalSP θ u ξ μξ x_star)
    (hxA : IsOptimalECASP τ θ u (fun _ _ ↦ (p₀ : ℝ)) xA Y Z) :
    objE u ξ μξ x_star - objE u ξ μξ xA ≤
      (1 - (1 - (p₀ : ℝ)) ^ θ) * τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
        ((1 - (1 - (p₀ : ℝ)) ^ θ) - (p₀ : ℝ)) * ∑ i : D, (b i - a i) := by
  let q : ℝ := 1 - (1 - (p₀ : ℝ)) ^ θ
  have hq_nn : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p₀.2.2) (sub_le_self 1 p₀.2.1))
  have hcard_le : Fintype.card D ≤ Fintype.card S := by nlinarith
  have hu_nn : ∀ i j, 0 ≤ u i j := fun i j ↦ (ha i).trans (hu i j).1
  obtain ⟨x_tilde, _, hx_tilde_asp, hx_tilde_card, hx_tilde_U⟩ :=
    exists_isFeasibleASPEps_zero_rep_of_isFeasibleRec hcard_le hθ τ hu_nn
      (fun _ _ ↦ hp₀) hx_star.1
  have hxA_asp := ((isOptimalECASP_iff_isOptimalASP hτ).mp hxA).1
  have hxA_card : ∀ i : D, (activeSupSet xA i).card = θ := fun i ↦
    card_activeSupSet_eq_theta_of_isOptimalECASP hS hτ (fun _ _ ↦ hp₀) hxA i
  have hE_star : objE u ξ μξ x_star ≤ q * ∑ i : D, demandMaxRec u x_tilde i := by
    rw [objE_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := valE_le_one_sub_pow_mul_demandMaxRec (u := u) (hx_star.1.1 i)
      (card_activeSupSet_le hx_star.1 i) (fun _ _ ↦ le_rfl) p₀.2.2 (hLaw i) (hIndep i)
    exact h1.trans (mul_le_mul_of_nonneg_left (hx_tilde_U i) hq_nn)
  have hA_tilde : τ * (Fintype.card D : ℝ) * Real.log (p₀ : ℝ) +
      ∑ i : D, demandMaxRec u x_tilde i ≤ objA τ u (fun _ _ ↦ (p₀ : ℝ)) x_tilde := by
    rw [objA_def]
    calc
      τ * (Fintype.card D : ℝ) * Real.log (p₀ : ℝ) + ∑ i : D, demandMaxRec u x_tilde i
          = ∑ i : D, (τ * Real.log (p₀ : ℝ) + demandMaxRec u x_tilde i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
      _ ≤ ∑ i : D, valA τ u (fun _ _ ↦ (p₀ : ℝ)) x_tilde i :=
            Finset.sum_le_sum fun i _ ↦
              tau_log_add_demandMaxRec_le_valA hτ hp₀
                (Finset.card_pos.mp (by rw [hx_tilde_card i]; exact Nat.one_pos))
                (fun j _ ↦ hu_nn i j) (hx_tilde_asp.1.1 i) (fun _ _ ↦ le_rfl)
  have hA_opt : objA τ u (fun _ _ ↦ (p₀ : ℝ)) x_tilde ≤ objA τ u (fun _ _ ↦ (p₀ : ℝ)) xA :=
    hxA_asp.2 x_tilde hx_tilde_asp
  have hA_xA : objA τ u (fun _ _ ↦ (p₀ : ℝ)) xA ≤
      τ * (Fintype.card D : ℝ) * Real.log (p₀ : ℝ) + ∑ i : D, demandMaxRec u xA i +
        τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) := by
    rw [objA_def]
    calc
      ∑ i : D, valA τ u (fun _ _ ↦ (p₀ : ℝ)) xA i
          ≤ ∑ i : D, (τ * Real.log (p₀ : ℝ) + demandMaxRec u xA i + τ * Real.log (θ : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦
              valA_le_tau_log_add_demandMaxRec_add_tau_log_theta hτ hp₀
                (Finset.card_pos.mp (by rw [hxA_card i]; exact hθ))
                (by rw [hxA_card i]) (fun j _ ↦ hu_nn i j) (hxA_asp.1.1.1 i)
                (fun _ _ ↦ ⟨hp₀, le_rfl⟩)
      _ = τ * (Fintype.card D : ℝ) * Real.log (p₀ : ℝ) + ∑ i : D, demandMaxRec u xA i +
            τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
  have hU_chain : ∑ i : D, demandMaxRec u x_tilde i ≤
      ∑ i : D, demandMaxRec u xA i + τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) := by
    linarith
  have hgap_A : q * ∑ i : D, demandMaxRec u xA i - objE u ξ μξ xA ≤
      (q - (p₀ : ℝ)) * ∑ i : D, (b i - a i) := by
    rw [objE_def, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      demand_gap_bound_homo hθ (hxA_asp.1.1.1 i) (hxA_card i) (hu i) (ha i) (hLaw i) (hIndep i)
  calc
    objE u ξ μξ x_star - objE u ξ μξ xA
        ≤ q * ∑ i : D, demandMaxRec u x_tilde i - objE u ξ μξ xA := sub_le_sub_right hE_star _
    _ ≤ q * (∑ i : D, demandMaxRec u xA i + τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ)) -
          objE u ξ μξ xA :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left hU_chain hq_nn) _
    _ = q * τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
          (q * ∑ i : D, demandMaxRec u xA i - objE u ξ μξ xA) := by ring
    _ ≤ q * τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
          (q - (p₀ : ℝ)) * ∑ i : D, (b i - a i) := add_le_add_right hgap_A _

/-- **Theorem 1 (Section 3.3.2)**: under i.i.d. uniform utilities in `[a_i, b_i]`, `γ = θ ≥ 1`,
homogeneous acceptance probabilities `p₀ > 0`, and independent supplier acceptances, the expected
approximation gap of `[ECA-SP]` satisfies the parametric bound. -/
theorem theorem_homo [Fintype D] [Fintype S] [Nonempty D] [MeasurableSpace Ωu]
    [MeasurableSpace Ωξ] {μu : Measure Ωu} [IsProbabilityMeasure μu]
    {μξ : Measure Ωξ} [IsProbabilityMeasure μξ]
    {θ : ℕ} (hθ : 1 ≤ θ) (hS : Fintype.card S = θ * Fintype.card D)
    {τ : ℝ} (hτ : 0 < τ) {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ))
    {a b : D → ℝ} (ha : ∀ i, 0 ≤ a i) {u : Ωu → D → S → ℝ}
    (hLaw_u : ∀ i j, HasLaw (fun ωu ↦ u ωu i j) (TauCeti.Probability.uniformMeasure (a i) (b i)) μu)
    (hIndep_u : ∀ i, iIndepFun (fun j ωu ↦ u ωu i j) μu)
    {ξ : D → S → Ωξ → ℝ} (hLaw_ξ : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μξ)
    (hIndep_ξ : ∀ i, iIndepFun (fun j ωξ ↦ ξ i j ωξ) μξ)
    {x_star xA : Ωu → D → S → ℝ} {Y Z : Ωu → D → ℝ}
    (hx_star : ∀ ωu, IsOptimalSP θ (u ωu) ξ μξ (x_star ωu))
    (hxA : ∀ ωu, IsOptimalECASP τ θ (u ωu) (fun _ _ ↦ (p₀ : ℝ)) (xA ωu) (Y ωu) (Z ωu))
    (hxA_meas : ∀ i j, AEMeasurable (fun ωu ↦ xA ωu i j) μu) :
    let q : ℝ := 1 - (1 - (p₀ : ℝ)) ^ θ
    0 < (∫ ωu, objE (u ωu) ξ μξ (x_star ωu) ∂μu) ∧
      (∫ ωu, (objE (u ωu) ξ μξ (x_star ωu) - objE (u ωu) ξ μξ (xA ωu)) ∂μu) /
          (∫ ωu, objE (u ωu) ξ μξ (x_star ωu) ∂μu) ≤
        (τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
            (1 - (p₀ : ℝ) / q) * ∑ i : D, (b i - a i)) /
          (∑ i : D, a i + (((θ : ℝ) / q - 1 / (p₀ : ℝ) + 1) / ((θ : ℝ) + 1)) *
            ∑ i : D, (b i - a i)) := by
  classical
  have hS_pos : 0 < Fintype.card S := by rw [hS]; exact Nat.mul_pos hθ Fintype.card_pos
  obtain ⟨j_arb⟩ := Fintype.card_pos_iff.mp hS_pos
  have hab : ∀ i : D, a i < b i := fun i ↦ lt_of_hasLaw_uniformMeasure (hLaw_u i j_arb)
  have hu_bnd : ∀ i j, ∀ᵐ ωu ∂μu, 0 ≤ u ωu i j ∧ u ωu i j ≤ b i := fun i j ↦ by
    filter_upwards [ae_mem_Ioc_of_hasLaw_uniformMeasure (hLaw_u i j)] with ωu hωu
    exact ⟨(ha i).trans hωu.1.le, hωu.2⟩
  have hu_ae : ∀ᵐ ωu ∂μu, ∀ i j, a i ≤ u ωu i j ∧ u ωu i j ≤ b i := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    filter_upwards [ae_mem_Ioc_of_hasLaw_uniformMeasure (hLaw_u i j)] with ωu hωu
    exact ⟨hωu.1.le, hωu.2⟩
  have hu_nn : ∀ i j, ∀ᵐ ωu ∂μu, 0 ≤ u ωu i j := fun i j ↦ (hu_bnd i j).mono fun _ h ↦ h.1
  let hu_meas : ∀ i j, AEMeasurable (fun ωu ↦ u ωu i j) μu := fun i j ↦ (hLaw_u i j).aemeasurable
  have hx_star_meas : AEMeasurable (fun ωu ↦ objE (u ωu) ξ μξ (x_star ωu)) μu :=
    aemeasurable_objE_isOptimalSP θ hu_meas hu_nn hLaw_ξ hIndep_ξ hx_star
  have hx_star_int : Integrable (fun ωu ↦ objE (u ωu) ξ μξ (x_star ωu)) μu :=
    integrable_objE_of_bdd hu_bnd hLaw_ξ hx_star_meas
  have hxA_feas : ∀ ωu, IsFeasibleRec θ (xA ωu) := fun ωu ↦ (hxA ωu).1.1
  have hxA_meas' : AEMeasurable (fun ωu ↦ objE (u ωu) ξ μξ (xA ωu)) μu :=
    aemeasurable_objE_selector hu_meas hu_nn hLaw_ξ hIndep_ξ hxA_feas hxA_meas
  have hxA_int : Integrable (fun ωu ↦ objE (u ωu) ξ μξ (xA ωu)) μu :=
    integrable_objE_of_bdd hu_bnd hLaw_ξ hxA_meas'
  let q : ℝ := 1 - (1 - (p₀ : ℝ)) ^ θ
  have hq_pos : 0 < q :=
    sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr p₀.2.2) (sub_lt_self 1 hp₀) (by omega))
  have hnum_ae : ∀ᵐ ωu ∂μu, objE (u ωu) ξ μξ (x_star ωu) - objE (u ωu) ξ μξ (xA ωu) ≤
      q * τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
        (q - (p₀ : ℝ)) * ∑ i : D, (b i - a i) := by
    filter_upwards [hu_ae] with ωu hωu
    exact pointwise_objE_diff_homo_le hθ hS hτ hp₀ ha hωu hLaw_ξ hIndep_ξ (hx_star ωu) (hxA ωu)
  have hnum_ub :
      ∫ ωu, (objE (u ωu) ξ μξ (x_star ωu) - objE (u ωu) ξ μξ (xA ωu)) ∂μu ≤
        q * (τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
          (1 - (p₀ : ℝ) / q) * ∑ i : D, (b i - a i)) := by
    have hint := integral_mono_ae (hx_star_int.sub hxA_int) (integrable_const _) hnum_ae
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
    have heq : q * τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
          (q - (p₀ : ℝ)) * ∑ i : D, (b i - a i) =
        q * (τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
          (1 - (p₀ : ℝ) / q) * ∑ i : D, (b i - a i)) := by
      field_simp [hq_pos.ne']
    exact heq ▸ hint
  have hden_lb := expected_opt_objE_homo_ge hS hp₀ ha hab hLaw_u hIndep_u hLaw_ξ hIndep_ξ
    hx_star hx_star_int
  let denomE : ℝ := q * ∑ i : D, a i +
      (((θ : ℝ) - q / (p₀ : ℝ) + q) / ((θ : ℝ) + 1)) * ∑ i : D, (b i - a i)
  have hcoeff_pos : 0 < ((θ : ℝ) - q / (p₀ : ℝ) + q) / ((θ : ℝ) + 1) := by
    have h1 := denom_coeff_pos_hg hθ hp₀
    have hθ1_ne : (θ : ℝ) + 1 ≠ 0 := by positivity
    have heq : 1 - (1 - (1 - (p₀ : ℝ)) ^ (θ + 1)) / (((θ : ℝ) + 1) * (p₀ : ℝ)) =
        ((θ : ℝ) - q / (p₀ : ℝ) + q) / ((θ : ℝ) + 1) := by
      dsimp [q]
      rw [pow_succ]
      field_simp [hp₀.ne', hθ1_ne]
      ring
    linarith
  have hsum_ba_pos : 0 < ∑ i : D, (b i - a i) :=
    Finset.sum_pos (fun i _ ↦ sub_pos.mpr (hab i)) Finset.univ_nonempty
  have hden_pos : 0 < denomE :=
    add_pos_of_nonneg_of_pos (mul_nonneg hq_pos.le (Finset.sum_nonneg fun i _ ↦ ha i))
      (mul_pos hcoeff_pos hsum_ba_pos)
  have hstar_pos : 0 < ∫ ωu, objE (u ωu) ξ μξ (x_star ωu) ∂μu := hden_pos.trans_le hden_lb
  have hnum_nn : 0 ≤ τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
      (1 - (p₀ : ℝ) / q) * ∑ i : D, (b i - a i) := by
    have hdiff_nn : 0 ≤ ∫ ωu, (objE (u ωu) ξ μξ (x_star ωu) - objE (u ωu) ξ μξ (xA ωu)) ∂μu :=
      integral_nonneg fun ωu ↦ sub_nonneg.mpr ((hx_star ωu).2 (xA ωu) (hxA ωu).1.1)
    have h0 : 0 ≤ q * (τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
        (1 - (p₀ : ℝ) / q) * ∑ i : D, (b i - a i)) := hdiff_nn.trans hnum_ub
    exact nonneg_of_mul_nonneg_right h0 hq_pos
  have hden_eq : denomE = q * (∑ i : D, a i +
      (((θ : ℝ) / q - 1 / (p₀ : ℝ) + 1) / ((θ : ℝ) + 1)) * ∑ i : D, (b i - a i)) := by
    have hθ1_ne : (θ : ℝ) + 1 ≠ 0 := by positivity
    dsimp [denomE]
    field_simp [hq_pos.ne', hp₀.ne', hθ1_ne]
  refine ⟨hstar_pos, ?_⟩
  calc
    (∫ ωu, (objE (u ωu) ξ μξ (x_star ωu) - objE (u ωu) ξ μξ (xA ωu)) ∂μu) /
        (∫ ωu, objE (u ωu) ξ μξ (x_star ωu) ∂μu)
      ≤ (q * (τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
          (1 - (p₀ : ℝ) / q) * ∑ i : D, (b i - a i))) /
          (∫ ωu, objE (u ωu) ξ μξ (x_star ωu) ∂μu) :=
          div_le_div_of_nonneg_right hnum_ub hstar_pos.le
    _ ≤ (q * (τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
          (1 - (p₀ : ℝ) / q) * ∑ i : D, (b i - a i))) / denomE :=
          div_le_div_of_nonneg_left (mul_nonneg hq_pos.le hnum_nn) hden_pos hden_lb
    _ = (τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
          (1 - (p₀ : ℝ) / q) * ∑ i : D, (b i - a i)) /
          (∑ i : D, a i + (((θ : ℝ) / q - 1 / (p₀ : ℝ) + 1) / ((θ : ℝ) + 1)) *
            ∑ i : D, (b i - a i)) := by
          rw [hden_eq, mul_div_mul_left _ _ hq_pos.ne']

/-- **Corollary 3 (Section 3.3.2), deterministic exactness at `θ = 1` (`|D| ≤ |S|`)**: for any
nonnegative utilities `u`, homogeneous positive acceptance probabilities `p₀ > 0`, and `θ = 1`,
every `[ECA-SP]` optimal solution is exact for `[SP]`. -/
theorem corollary_homo_exact_det [Fintype D] [Fintype S] [MeasurableSpace Ωξ]
    (hcard : Fintype.card D ≤ Fintype.card S) {τ : ℝ} (hτ : 0 < τ)
    {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j) {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ))
    {ξ : D → S → Ωξ → ℝ} {μξ : Measure Ωξ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μξ)
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ}
    (hx_star : IsOptimalSP 1 u ξ μξ x_star)
    (hxA : IsOptimalECASP τ 1 u (fun _ _ ↦ (p₀ : ℝ)) xA Y Z) :
    objE u ξ μξ xA = objE u ξ μξ x_star := by
  have hxA_asp := ((isOptimalECASP_iff_isOptimalASP hτ).mp hxA).1
  refine le_antisymm (hx_star.2 xA hxA_asp.1.1) ?_
  obtain ⟨x_tilde, _, hx_tilde_asp, hx_tilde_card, hx_tilde_U⟩ :=
    exists_isFeasibleASPEps_zero_rep_of_isFeasibleRec hcard le_rfl τ hu (fun _ _ ↦ hp₀) hx_star.1
  have hE_star : objE u ξ μξ x_star ≤ (p₀ : ℝ) * ∑ i : D, demandMaxRec u x_tilde i := by
    rw [objE_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (card_activeSupSet_le hx_star.1 i) with h0 | h1
    · have hemp := Finset.card_eq_zero.mp h0
      rw [valE_eq_subsetValE, hemp, subsetValE_def]
      simp [mul_nonneg p₀.2.1 (demandMaxRec_nonneg u x_tilde i)]
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
      have hxj0 : x_star i j₀ = 1 := mem_activeSupSet_iff.mp (hj₀ ▸ Finset.mem_singleton_self j₀)
      have hact_star : valE u ξ μξ x_star i = (p₀ : ℝ) * u i j₀ := by
        rw [valE_eq_subsetValE, hj₀, subsetValE_def]
        have hae : (fun ω ↦ subsetMaxUtil u ξ ({j₀} : Finset S) i ω) =ᵐ[μξ]
            fun ω ↦ u i j₀ * ξ i j₀ ω := by
          filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli (hLaw i j₀)] with ω hω
          refine le_antisymm ?_ (le_subsetMaxUtil_of_mem u ξ (Finset.mem_singleton_self j₀) i ω)
          rw [subsetMaxUtil_le_iff]
          refine ⟨?_, fun k hk ↦ by rw [Finset.mem_singleton.mp hk]⟩
          rcases hω with h0' | h1'
          · simp [h0']
          · simp [h1', hu i j₀]
        rw [integral_congr_ae hae, integral_const_mul,
          TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw i j₀), mul_comm]
      have hu_le : u i j₀ ≤ demandMaxRec u x_tilde i := by
        have hle := le_demandMaxRec u x_star i j₀
        rw [hxj0, mul_one] at hle
        exact hle.trans (hx_tilde_U i)
      rw [hact_star]
      exact mul_le_mul_of_nonneg_left hu_le p₀.2.1
  have hA_tilde : τ * (Fintype.card D : ℝ) * Real.log (p₀ : ℝ) +
      ∑ i : D, demandMaxRec u x_tilde i ≤ objA τ u (fun _ _ ↦ (p₀ : ℝ)) x_tilde := by
    rw [objA_def]
    calc
      τ * (Fintype.card D : ℝ) * Real.log (p₀ : ℝ) + ∑ i : D, demandMaxRec u x_tilde i
          = ∑ i : D, (τ * Real.log (p₀ : ℝ) + demandMaxRec u x_tilde i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
      _ ≤ ∑ i : D, valA τ u (fun _ _ ↦ (p₀ : ℝ)) x_tilde i :=
            Finset.sum_le_sum fun i _ ↦
              tau_log_add_demandMaxRec_le_valA hτ hp₀
                (Finset.card_pos.mp (by rw [hx_tilde_card i]; exact Nat.one_pos))
                (fun j _ ↦ hu i j) (hx_tilde_asp.1.1 i) (fun _ _ ↦ le_rfl)
  have hxA_card : ∀ i : D, (activeSupSet xA i).card = 1 := fun i ↦ by
    refine le_antisymm (card_activeSupSet_le hxA_asp.1.1 i) ?_
    rw [Nat.succ_le_iff, Finset.card_pos]
    by_contra hemp
    have hemp' : activeSupSet xA i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hx0 : ∀ j : S, xA i j = 0 := fun j ↦ (hxA_asp.1.1.1 i j).resolve_right fun h1 ↦ by
      have hm := mem_activeSupSet_iff.mpr h1
      rw [hemp'] at hm
      exact Finset.notMem_empty j hm
    have hpos := hxA_asp.1.2 i
    simp [hx0] at hpos
  have hA_xA : objA τ u (fun _ _ ↦ (p₀ : ℝ)) xA ≤
      τ * (Fintype.card D : ℝ) * Real.log (p₀ : ℝ) + ∑ i : D, demandMaxRec u xA i := by
    rw [objA_def]
    calc
      ∑ i : D, valA τ u (fun _ _ ↦ (p₀ : ℝ)) xA i
          ≤ ∑ i : D, (τ * Real.log (p₀ : ℝ) + demandMaxRec u xA i + τ * Real.log ((1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦
              valA_le_tau_log_add_demandMaxRec_add_tau_log_theta hτ hp₀
                (Finset.card_pos.mp (by rw [hxA_card i]; exact Nat.one_pos))
                (hxA_card i).le (fun j _ ↦ hu i j) (hxA_asp.1.1.1 i)
                (fun _ _ ↦ ⟨hp₀, le_rfl⟩)
      _ = τ * (Fintype.card D : ℝ) * Real.log (p₀ : ℝ) + ∑ i : D, demandMaxRec u xA i := by
            simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero, Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
  have hU_le : ∑ i : D, demandMaxRec u x_tilde i ≤ ∑ i : D, demandMaxRec u xA i := by
    linarith [hxA_asp.2 x_tilde hx_tilde_asp]
  have hxA_val : objE u ξ μξ xA = (p₀ : ℝ) * ∑ i : D, demandMaxRec u xA i := by
    rw [objE_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (hxA_card i)
    have hact_A : valE u ξ μξ xA i = (p₀ : ℝ) * u i j₀ := by
      rw [valE_eq_subsetValE, hj₀, subsetValE_def]
      have hae : (fun ω ↦ subsetMaxUtil u ξ ({j₀} : Finset S) i ω) =ᵐ[μξ]
          fun ω ↦ u i j₀ * ξ i j₀ ω := by
        filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli (hLaw i j₀)] with ω hω
        refine le_antisymm ?_ (le_subsetMaxUtil_of_mem u ξ (Finset.mem_singleton_self j₀) i ω)
        rw [subsetMaxUtil_le_iff]
        refine ⟨?_, fun k hk ↦ by rw [Finset.mem_singleton.mp hk]⟩
        rcases hω with h0' | h1'
        · simp [h0']
        · simp [h1', hu i j₀]
      rw [integral_congr_ae hae, integral_const_mul,
        TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw i j₀), mul_comm]
    have hU_eq : demandMaxRec u xA i = u i j₀ := by
      have hT : (activeSupSet xA i).Nonempty :=
        Finset.card_pos.mp (by rw [hxA_card i]; exact one_pos)
      rw [demandMaxRec_eq_sup' (hxA_asp.1.1.1 i) hT (fun j _ ↦ hu i j)]
      refine le_antisymm ?_ (Finset.le_sup' (u i) (hj₀ ▸ Finset.mem_singleton_self j₀))
      refine Finset.sup'_le hT (u i) fun j hj ↦ ?_
      have hj_eq : j = j₀ := Finset.mem_singleton.mp (hj₀ ▸ hj)
      rw [hj_eq]
    rw [hact_A, hU_eq]
  rw [hxA_val]
  exact hE_star.trans (mul_le_mul_of_nonneg_left hU_le p₀.2.1)

/-- **Corollary 3 (Section 3.3.2), probabilistic exactness under `θ = 1`**: under the setting of
Theorem 1 with `θ = 1`, `[ECA-SP]` attains zero expected approximation gap. -/
theorem corollary_homo_exact [Fintype D] [Fintype S] [Nonempty D] [MeasurableSpace Ωu]
    [MeasurableSpace Ωξ] {μu : Measure Ωu} [IsProbabilityMeasure μu]
    {μξ : Measure Ωξ} [IsProbabilityMeasure μξ]
    (hS : Fintype.card S = Fintype.card D) {τ : ℝ} (hτ : 0 < τ)
    {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ)) {a b : D → ℝ} (ha : ∀ i, 0 ≤ a i)
    {u : Ωu → D → S → ℝ}
    (hLaw_u : ∀ i j, HasLaw (fun ωu ↦ u ωu i j) (TauCeti.Probability.uniformMeasure (a i) (b i)) μu)
    (hIndep_u : ∀ i, iIndepFun (fun j ωu ↦ u ωu i j) μu)
    {ξ : D → S → Ωξ → ℝ} (hLaw_ξ : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μξ)
    (hIndep_ξ : ∀ i, iIndepFun (fun j ωξ ↦ ξ i j ωξ) μξ)
    {x_star xA : Ωu → D → S → ℝ} {Y Z : Ωu → D → ℝ}
    (hx_star : ∀ ωu, IsOptimalSP 1 (u ωu) ξ μξ (x_star ωu))
    (hxA : ∀ ωu, IsOptimalECASP τ 1 (u ωu) (fun _ _ ↦ (p₀ : ℝ)) (xA ωu) (Y ωu) (Z ωu))
    (hxA_meas : ∀ i j, AEMeasurable (fun ωu ↦ xA ωu i j) μu) :
    0 < (∫ ωu, objE (u ωu) ξ μξ (x_star ωu) ∂μu) ∧
      (∫ ωu, (objE (u ωu) ξ μξ (x_star ωu) - objE (u ωu) ξ μξ (xA ωu)) ∂μu) /
          (∫ ωu, objE (u ωu) ξ μξ (x_star ωu) ∂μu) = 0 := by
  have hthm := theorem_homo le_rfl (by simpa using hS) hτ hp₀ ha hLaw_u hIndep_u hLaw_ξ hIndep_ξ
    hx_star hxA hxA_meas
  refine ⟨hthm.1, le_antisymm ?_ ?_⟩
  · have hq1 : 1 - (1 - (p₀ : ℝ)) ^ 1 = (p₀ : ℝ) := by ring
    have hnum0 : τ * (Fintype.card D : ℝ) * Real.log ((1 : ℕ) : ℝ) +
        (1 - (p₀ : ℝ) / (1 - (1 - (p₀ : ℝ)) ^ 1)) * ∑ i : D, (b i - a i) = 0 := by
      rw [hq1, div_self hp₀.ne']
      simp
    have hle := hthm.2
    rw [hnum0, zero_div] at hle
    exact hle
  · refine div_nonneg (integral_nonneg fun ωu ↦ sub_nonneg.mpr ?_) hthm.1.le
    exact (hx_star ωu).2 (xA ωu) (hxA ωu).1.1

end HomogeneousTheorems

/-! ### Proposition 5 (`[ECA-SP]` vs `[DIMP-LP]` dominance when `0 < α < α_max(θ, p)`) -/

section Dominance

variable {D S Ωu Ωξ : Type*}

/-- Denominator factor `K(θ, p) = (θ * (1 - q) - q / p) / (θ + 1)` from Proposition 5. -/
noncomputable def kConst (θ : ℕ) (p₀ : ℝ) : ℝ :=
  ((θ : ℝ) * (1 - (1 - (1 - p₀) ^ θ)) - (1 - (1 - p₀) ^ θ) / p₀) / ((θ : ℝ) + 1)

lemma kConst_def (θ : ℕ) (p₀ : ℝ) :
    kConst θ p₀ =
      ((θ : ℝ) * (1 - (1 - (1 - p₀) ^ θ)) - (1 - (1 - p₀) ^ θ) / p₀) / ((θ : ℝ) + 1) := rfl

/-- Upper threshold `α_max(θ, p) = ((q - p) * (θ + 1)) / (q / p - θ * (1 - p)^θ)` from
Proposition 5. -/
noncomputable def alphaMax (θ : ℕ) (p₀ : ℝ) : ℝ :=
  (((1 - (1 - p₀) ^ θ) - p₀) * ((θ : ℝ) + 1)) /
    ((1 - (1 - p₀) ^ θ) / p₀ - (θ : ℝ) * (1 - p₀) ^ θ)

lemma alphaMax_def (θ : ℕ) (p₀ : ℝ) :
    alphaMax θ p₀ =
      (((1 - (1 - p₀) ^ θ) - p₀) * ((θ : ℝ) + 1)) /
        ((1 - (1 - p₀) ^ θ) / p₀ - (θ : ℝ) * (1 - p₀) ^ θ) := rfl

/-- `K(θ, p) < 0` for all `θ ≥ 1` and `p ∈ (0, 1)`. -/
theorem kConst_neg {θ : ℕ} (hθ : 1 ≤ θ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    kConst θ p₀ < 0 := by
  let r : ℝ := 1 - p₀
  have hr_pos : 0 < r := sub_pos.mpr hp₁
  have hr_lt : r < 1 := sub_lt_self 1 hp₀
  have hq_div : (1 - r ^ θ) / p₀ = ∑ k ∈ Finset.range θ, r ^ k := by
    have h := mul_geom_sum r θ
    have h1 : r - 1 = -p₀ := by ring
    rw [h1] at h
    rw [div_eq_iff hp₀.ne']
    linarith
  have hsum_ge : (θ : ℝ) * r ^ (θ - 1) ≤ ∑ k ∈ Finset.range θ, r ^ k := by
    calc
      (θ : ℝ) * r ^ (θ - 1) = ∑ _k ∈ Finset.range θ, r ^ (θ - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range θ, r ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact pow_le_pow_of_le_one hr_pos.le hr_lt.le
              (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))
  have hpow_lt : r ^ θ < r ^ (θ - 1) := by
    have hpow_eq : r ^ θ = r ^ (θ - 1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel hθ]
    rw [hpow_eq]
    exact mul_lt_of_lt_one_right (pow_pos hr_pos _) hr_lt
  have hnum_neg : (θ : ℝ) * r ^ θ - (1 - r ^ θ) / p₀ < 0 := by
    rw [hq_div]
    have hmul : (θ : ℝ) * r ^ θ < (θ : ℝ) * r ^ (θ - 1) :=
      mul_lt_mul_of_pos_left hpow_lt (by exact_mod_cast hθ)
    linarith
  rw [kConst_def]
  have hsimp : (θ : ℝ) * (1 - (1 - r ^ θ)) - (1 - r ^ θ) / p₀ =
      (θ : ℝ) * r ^ θ - (1 - r ^ θ) / p₀ := by
    ring
  rw [show 1 - p₀ = r from rfl, hsimp]
  exact div_neg_of_neg_of_pos hnum_neg (by positivity)

/-- `α_max(θ, p) > 0` for all `θ ≥ 2` and `p ∈ (0, 1)`. -/
theorem alphaMax_pos {θ : ℕ} (hθ : 2 ≤ θ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    0 < alphaMax θ p₀ := by
  have hk := kConst_neg (by omega : 1 ≤ θ) hp₀ hp₁
  have hden_pos : 0 < (1 - (1 - p₀) ^ θ) / p₀ - (θ : ℝ) * (1 - p₀) ^ θ := by
    rw [kConst_def] at hk
    have hnum_neg := ((div_neg_iff.mp hk).resolve_left fun h ↦ by
      have hpos : (0 : ℝ) < (θ : ℝ) + 1 := by positivity
      linarith [h.2]).1
    linarith
  have hq_sub_p : 0 < (1 - (1 - p₀) ^ θ) - p₀ := by
    have hr_pos : 0 < 1 - p₀ := sub_pos.mpr hp₁
    have hr_lt : 1 - p₀ < 1 := sub_lt_self 1 hp₀
    have hpow : (1 - p₀) ^ θ < 1 - p₀ := by
      calc
        (1 - p₀) ^ θ = (1 - p₀) ^ (θ - 1) * (1 - p₀) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ < 1 * (1 - p₀) :=
          mul_lt_mul_of_pos_right (pow_lt_one₀ hr_pos.le hr_lt (by omega)) hr_pos
        _ = 1 - p₀ := one_mul _
    linarith
  rw [alphaMax_def]
  exact div_pos (mul_pos hq_sub_p (by positivity)) hden_pos

/-- **Proposition 5 (Section 3.3.2), explicit `τ` threshold**: for `θ ≥ 2`, `p₀ ∈ (0, 1)`,
`b i = (1 + α) * a i` (`a i > 0`), and `0 < α < alphaMax θ p₀`, whenever `0 < τ ≤ τ₀`, `[ECA-SP]`
outperforms `[DIMP-LP]` in expected utility. -/
theorem prop_dominate_explicit_tau [Fintype D] [Fintype S] [Nonempty D] [MeasurableSpace Ωu]
    [MeasurableSpace Ωξ] {μu : Measure Ωu} [IsProbabilityMeasure μu]
    {μξ : Measure Ωξ} [IsProbabilityMeasure μξ]
    {θ : ℕ} (hθ : 2 ≤ θ) (hS : Fintype.card S = θ * Fintype.card D)
    {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ)) (hp₁ : (p₀ : ℝ) < 1)
    {a : D → ℝ} (ha : ∀ i, 0 < a i) {α : ℝ} (hα₀ : 0 < α) (hα : α < alphaMax θ p₀)
    {u : Ωu → D → S → ℝ}
    (hLaw_u : ∀ i j,
      HasLaw (fun ωu ↦ u ωu i j) (TauCeti.Probability.uniformMeasure (a i) ((1 + α) * a i)) μu)
    (hIndep_u : ∀ i, iIndepFun (fun j ωu ↦ u ωu i j) μu)
    {ξ : D → S → Ωξ → ℝ} (hLaw_ξ : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μξ)
    (hIndep_ξ : ∀ i, iIndepFun (fun j ωξ ↦ ξ i j ωξ) μξ) :
    let q : ℝ := 1 - (1 - (p₀ : ℝ)) ^ θ
    let margin : ℝ := (q - (p₀ : ℝ)) + α * kConst θ p₀
    let τ₀ : ℝ := (∑ i : D, a i) * margin / (q * (Fintype.card D : ℝ) * Real.log (θ : ℝ))
    0 < τ₀ ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∀ {xA : Ωu → D → S → ℝ} {Y Z : Ωu → D → ℝ} {xM : Ωu → D → S → ℝ},
        (∀ ωu, IsOptimalECASP τ θ (u ωu) (fun _ _ ↦ (p₀ : ℝ)) (xA ωu) (Y ωu) (Z ωu)) →
        (∀ i j, AEMeasurable (fun ωu ↦ xA ωu i j) μu) →
        (∀ ωu, IsOptimalDIMPReduced θ (u ωu) (fun _ _ ↦ (p₀ : ℝ)) (xM ωu)) →
        (∀ i j, AEMeasurable (fun ωu ↦ xM ωu i j) μu) →
        0 ≤ ∫ ωu, (objE (u ωu) ξ μξ (xA ωu) - objE (u ωu) ξ μξ (xM ωu)) ∂μu := by
  classical
  let q : ℝ := 1 - (1 - (p₀ : ℝ)) ^ θ
  let margin : ℝ := (q - (p₀ : ℝ)) + α * kConst θ p₀
  let b : D → ℝ := fun i ↦ (1 + α) * a i
  have hq_pos : 0 < q :=
    sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr p₀.2.2) (sub_lt_self 1 hp₀) (by omega))
  have hk_neg : kConst θ p₀ < 0 := kConst_neg (by omega : 1 ≤ θ) hp₀ hp₁
  have hmargin_pos : 0 < margin := by
    have heq_alpha : alphaMax θ p₀ = -(q - (p₀ : ℝ)) / kConst θ p₀ := by
      have hθ1_pos : (0 : ℝ) < (θ : ℝ) + 1 := by positivity
      have hk_eq : kConst θ p₀ =
          -(((1 - (1 - (p₀ : ℝ)) ^ θ) / (p₀ : ℝ) - (θ : ℝ) * (1 - (p₀ : ℝ)) ^ θ) /
            ((θ : ℝ) + 1)) := by
        rw [kConst_def]
        ring
      rw [alphaMax_def, hk_eq]
      dsimp [q]
      field_simp [hθ1_pos.ne']
    rw [heq_alpha] at hα
    have h1 := mul_lt_mul_of_neg_right hα hk_neg
    have hk_ne : kConst θ p₀ ≠ 0 := hk_neg.ne
    rw [div_mul_cancel₀ _ hk_ne] at h1
    dsimp [margin]
    linarith
  have hsum_a_pos : 0 < ∑ i : D, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hlogθ_pos : 0 < Real.log (θ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < θ))
  have hD_pos : (0 : ℝ) < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hden_pos : 0 < q * (Fintype.card D : ℝ) * Real.log (θ : ℝ) :=
    mul_pos (mul_pos hq_pos hD_pos) hlogθ_pos
  let τ₀ : ℝ := (∑ i : D, a i) * margin / (q * (Fintype.card D : ℝ) * Real.log (θ : ℝ))
  have hτ₀_pos : 0 < τ₀ := div_pos (mul_pos hsum_a_pos hmargin_pos) hden_pos
  refine ⟨hτ₀_pos, fun {τ} hτ hτ_le {xA} {Y} {Z} {xM} hxA hxA_meas hxM hxM_meas ↦ ?_⟩
  have hab : ∀ i : D, a i < b i := fun i ↦ by dsimp [b]; nlinarith [ha i]
  have hu_bnd : ∀ i j, ∀ᵐ ωu ∂μu, 0 ≤ u ωu i j ∧ u ωu i j ≤ b i := fun i j ↦ by
    filter_upwards [ae_mem_Ioc_of_hasLaw_uniformMeasure (hLaw_u i j)] with ωu hωu
    exact ⟨(ha i).le.trans hωu.1.le, hωu.2⟩
  have hu_ae : ∀ᵐ ωu ∂μu, ∀ i j, a i ≤ u ωu i j ∧ u ωu i j ≤ b i := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    filter_upwards [ae_mem_Ioc_of_hasLaw_uniformMeasure (hLaw_u i j)] with ωu hωu
    exact ⟨hωu.1.le, hωu.2⟩
  let hu_meas : ∀ i j, AEMeasurable (fun ωu ↦ u ωu i j) μu := fun i j ↦ (hLaw_u i j).aemeasurable
  have hu_nn : ∀ i j, ∀ᵐ ωu ∂μu, 0 ≤ u ωu i j := fun i j ↦ (hu_bnd i j).mono fun _ h ↦ h.1
  obtain ⟨x_star, hx_star, _⟩ :=
    exists_aemeasurable_isOptimalSP θ hu_meas hu_nn hLaw_ξ hIndep_ξ
  have hx_star_meas : AEMeasurable (fun ωu ↦ objE (u ωu) ξ μξ (x_star ωu)) μu :=
    aemeasurable_objE_isOptimalSP θ hu_meas hu_nn hLaw_ξ hIndep_ξ hx_star
  have hx_star_int : Integrable (fun ωu ↦ objE (u ωu) ξ μξ (x_star ωu)) μu :=
    integrable_objE_of_bdd hu_bnd hLaw_ξ hx_star_meas
  have hxA_int : Integrable (fun ωu ↦ objE (u ωu) ξ μξ (xA ωu)) μu :=
    integrable_objE_of_bdd hu_bnd hLaw_ξ
      (aemeasurable_objE_selector hu_meas hu_nn hLaw_ξ hIndep_ξ (fun ω ↦ (hxA ω).1.1) hxA_meas)
  have hxM_int : Integrable (fun ωu ↦ objE (u ωu) ξ μξ (xM ωu)) μu :=
    integrable_objE_of_bdd hu_bnd hLaw_ξ
      (aemeasurable_objE_selector hu_meas hu_nn hLaw_ξ hIndep_ξ
        (fun ω ↦ (hxM ω).2.1) hxM_meas)
  have hstar_lb := expected_opt_objE_homo_ge hS hp₀ (fun i ↦ (ha i).le) hab
    hLaw_u hIndep_u hLaw_ξ hIndep_ξ hx_star hx_star_int
  have hM_ub_ae : ∀ᵐ ωu ∂μu, objE (u ωu) ξ μξ (xM ωu) ≤ ∑ i : D, (p₀ : ℝ) * b i := by
    filter_upwards [hu_ae] with ωu hωu
    exact objE_le_of_isFeasibleRec_one
      (fun i j ↦ ⟨(ha i).le.trans (hωu i j).1, (hωu i j).2⟩) (fun i ↦ (ha i).le.trans (hab i).le)
      hLaw_ξ (hxM ωu).1
  have hM_ub : ∫ ωu, objE (u ωu) ξ μξ (xM ωu) ∂μu ≤ ∑ i : D, (p₀ : ℝ) * b i := by
    have h := integral_mono_ae hxM_int (integrable_const _) hM_ub_ae
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
  have hgap_ae : ∀ᵐ ωu ∂μu, objE (u ωu) ξ μξ (x_star ωu) - objE (u ωu) ξ μξ (xA ωu) ≤
      q * τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
        (q - (p₀ : ℝ)) * ∑ i : D, (b i - a i) := by
    filter_upwards [hu_ae] with ωu hωu
    exact pointwise_objE_diff_homo_le (by omega : 1 ≤ θ) hS hτ hp₀ (fun i ↦ (ha i).le) hωu
      hLaw_ξ hIndep_ξ (hx_star ωu) (hxA ωu)
  have hgap_ub : ∫ ωu, (objE (u ωu) ξ μξ (x_star ωu) - objE (u ωu) ξ μξ (xA ωu)) ∂μu ≤
      q * τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
        (q - (p₀ : ℝ)) * ∑ i : D, (b i - a i) := by
    have h := integral_mono_ae (hx_star_int.sub hxA_int) (integrable_const _) hgap_ae
    simpa only [Pi.sub_apply, integral_const, probReal_univ, smul_eq_mul, one_mul] using h
  have hcomb :
      q * ∑ i : D, a i +
          (((θ : ℝ) - q / (p₀ : ℝ) + q) / ((θ : ℝ) + 1)) * ∑ i : D, (b i - a i) -
          ∑ i : D, (p₀ : ℝ) * b i -
          (q * τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
            (q - (p₀ : ℝ)) * ∑ i : D, (b i - a i)) ≤
        ∫ ωu, (objE (u ωu) ξ μξ (xA ωu) - objE (u ωu) ξ μξ (xM ωu)) ∂μu := by
    rw [integral_sub hxA_int hxM_int]
    rw [integral_sub hx_star_int hxA_int] at hgap_ub
    linarith
  have hsum_ba_eq : ∑ i : D, (b i - a i) = α * ∑ i : D, a i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [b]; ring
  have hsum_pb_eq : ∑ i : D, (p₀ : ℝ) * b i = (p₀ : ℝ) * (1 + α) * ∑ i : D, a i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [b]; ring
  have hident :
      q * ∑ i : D, a i +
          (((θ : ℝ) - q / (p₀ : ℝ) + q) / ((θ : ℝ) + 1)) * ∑ i : D, (b i - a i) -
          ∑ i : D, (p₀ : ℝ) * b i -
          (q * τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) +
            (q - (p₀ : ℝ)) * ∑ i : D, (b i - a i)) =
        (∑ i : D, a i) * margin - τ * (q * (Fintype.card D : ℝ) * Real.log (θ : ℝ)) := by
    rw [hsum_ba_eq, hsum_pb_eq]
    have hθ1_ne : (θ : ℝ) + 1 ≠ 0 := by positivity
    dsimp [margin, kConst, q]
    field_simp [hθ1_ne]
    ring
  have htau_le : τ * (q * (Fintype.card D : ℝ) * Real.log (θ : ℝ)) ≤ (∑ i : D, a i) * margin := by
    exact (le_div_iff₀ hden_pos).mp hτ_le
  linarith

/-- **Proposition 5 (Section 3.3.2), `𝓝[>] 0` filter form**: as `τ → 0⁺`, `[ECA-SP]` dominates
`[DIMP-LP]` in expected utility whenever `θ ≥ 2`, `p₀ ∈ (0, 1)`, and `0 < α < alphaMax θ p₀`. -/
theorem prop_dominate [Fintype D] [Fintype S] [Nonempty D] [MeasurableSpace Ωu]
    [MeasurableSpace Ωξ] {μu : Measure Ωu} [IsProbabilityMeasure μu]
    {μξ : Measure Ωξ} [IsProbabilityMeasure μξ]
    {θ : ℕ} (hθ : 2 ≤ θ) (hS : Fintype.card S = θ * Fintype.card D)
    {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ)) (hp₁ : (p₀ : ℝ) < 1)
    {a : D → ℝ} (ha : ∀ i, 0 < a i) {α : ℝ} (hα₀ : 0 < α) (hα : α < alphaMax θ p₀)
    {u : Ωu → D → S → ℝ}
    (hLaw_u : ∀ i j,
      HasLaw (fun ωu ↦ u ωu i j) (TauCeti.Probability.uniformMeasure (a i) ((1 + α) * a i)) μu)
    (hIndep_u : ∀ i, iIndepFun (fun j ωu ↦ u ωu i j) μu)
    {ξ : D → S → Ωξ → ℝ} (hLaw_ξ : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μξ)
    (hIndep_ξ : ∀ i, iIndepFun (fun j ωξ ↦ ξ i j ωξ) μξ) :
    ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ {xA : Ωu → D → S → ℝ} {Y Z : Ωu → D → ℝ} {xM : Ωu → D → S → ℝ},
        (∀ ωu, IsOptimalECASP τ θ (u ωu) (fun _ _ ↦ (p₀ : ℝ)) (xA ωu) (Y ωu) (Z ωu)) →
        (∀ i j, AEMeasurable (fun ωu ↦ xA ωu i j) μu) →
        (∀ ωu, IsOptimalDIMPReduced θ (u ωu) (fun _ _ ↦ (p₀ : ℝ)) (xM ωu)) →
        (∀ i j, AEMeasurable (fun ωu ↦ xM ωu i j) μu) →
        0 ≤ ∫ ωu, (objE (u ωu) ξ μξ (xA ωu) - objE (u ωu) ξ μξ (xM ωu)) ∂μu := by
  obtain ⟨hτ₀, hdom⟩ := prop_dominate_explicit_tau hθ hS hp₀ hp₁ ha hα₀ hα hLaw_u hIndep_u
    hLaw_ξ hIndep_ξ
  filter_upwards [Ioc_mem_nhdsGT hτ₀] with τ hτ
  exact hdom hτ.1 hτ.2

end Dominance

end Papers.arxiv_2510_19122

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

public import Papers.arxiv_2510_12531.PoissonRenewal
public import Papers.arxiv_2510_12531.TimeChanged

import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2510_12531.CaputoRegularity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Renewal Inter-Arrival Sequence for Time-Changed Point Processes (Remark 4.1)

Formalizes the full i.i.d. renewal waiting-time sequence of Remark 4.1
(`CinqueOrsingher_InteractingPointProcesses_03.tex`, lines 913–917) of Cinque and Orsingher
(*Interacting point processes*, `arXiv:2510.12531v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- pathwise time-changed jump-time representation `T_{f,k} = H(T_k)` a.s.
  (`nthJumpTime_timeChanged_ae_eq`) and inter-arrival representation
  (`interArrivalTime_timeChanged_ae_eq`);
- full i.i.d. renewal property of the inter-arrival times $(J_{f,k})_{k \in \mathbb{N}}$ of
  `timeChangedProcess N H` (`iIndepFun_interArrivalTime_timeChanged`,
  `identDistrib_interArrivalTime_timeChanged`);
- common survival law $(P \otimes Q)\{J_{f,k} > t\} = \tilde{l}(t, \bar{\lambda})$ and `(4.4)`
  Volterra and Caputo–Bernstein eigenfunction equations for every $k \in \mathbb{N}$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

section TimeChangedRenewal

private lemma nthJumpTime_timeChanged_eq {Ω Ω' : Type*} {N : ℝ → Ω → ℕ} {H : ℝ → Ω' → ℝ}
    {z : Ω × Ω'} {k : ℕ}
    (hmono : MonotoneOn (fun s ↦ N s z.1) (Ici 0))
    (hrc : ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r z.1 = N x z.1)
    (h0N : N 0 z.1 = 0) (hunbN : ∃ t ≥ 0, k ≤ N t z.1)
    (hstrictH : StrictMonoOn (fun x ↦ H x z.2) (Ici 0))
    (hcadH : IsCadlag (fun x : ℝ≥0 ↦ H (x : ℝ) z.2))
    (h0H : H 0 z.2 = 0) (hunbH : ∀ t ≥ 0, ∃ x ≥ 0, t ≤ H x z.2)
    (hcont_left : 1 ≤ k → ∀ m : ℕ, ∃ n : ℕ,
      H (nthJumpTime N k z.1) z.2 - (1 : ℝ) / ((m : ℝ) + 1) <
        H (nthJumpTime N k z.1 * (1 - (1 : ℝ) / ((n : ℝ) + 2))) z.2) :
    nthJumpTime (timeChangedProcess N H) k z = H (nthJumpTime N k z.1) z.2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [nthJumpTime_zero, h0H]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hT_pos : 0 < nthJumpTime N k z.1 := nthJumpTime_pos_of_pos hmono hrc h0N hk1 hunbN
    have hNT : k ≤ N (nthJumpTime N k z.1) z.1 := le_eval_nthJumpTime hmono hrc hunbN
    have hs_nn : 0 ≤ H (nthJumpTime N k z.1) z.2 := by
      rw [← h0H]
      exact hstrictH.monotoneOn (mem_Ici.mpr le_rfl) hT_pos.le hT_pos.le
    have hT_le_L : nthJumpTime N k z.1 ≤
        inverseSubordinator H (H (nthJumpTime N k z.1) z.2) z.2 := by
      by_contra hlt
      push Not at hlt
      have hx_nn : 0 ≤ inverseSubordinator H (H (nthJumpTime N k z.1) z.2) z.2 :=
        inverseSubordinator_nonneg H _ z.2
      have hHx : H (inverseSubordinator H (H (nthJumpTime N k z.1) z.2) z.2) z.2 <
          H (nthJumpTime N k z.1) z.2 :=
        hstrictH hx_nn hT_pos.le hlt
      have hltx := (lt_inversePath_iff_of_isCadlag hstrictH.monotoneOn hcadH
        (hunbH _ hs_nn) hx_nn).mpr hHx
      exact lt_irrefl _ hltx
    have hmem_set : H (nthJumpTime N k z.1) z.2 ∈
        {s : ℝ | 0 ≤ s ∧ k ≤ timeChangedProcess N H s z} := by
      refine ⟨hs_nn, ?_⟩
      rw [timeChangedProcess_def]
      exact hNT.trans (hmono hT_pos.le (inverseSubordinator_nonneg H _ z.2) hT_le_L)
    refine le_antisymm ?_ ?_
    · rw [nthJumpTime_def]
      exact csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem_set
    · rw [nthJumpTime_def]
      refine le_csInf ⟨H (nthJumpTime N k z.1) z.2, hmem_set⟩ fun s ⟨hs0, hks⟩ ↦ ?_
      rw [timeChangedProcess_def] at hks
      have hTL : nthJumpTime N k z.1 ≤ inverseSubordinator H s z.2 :=
        (nthJumpTime_le_iff hmono hrc hunbN (inverseSubordinator_nonneg H s z.2)).mpr hks
      by_contra hslt
      push Not at hslt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hslt)
      obtain ⟨n, hn⟩ := hcont_left hk1 m
      let y : ℝ := nthJumpTime N k z.1 * (1 - (1 : ℝ) / ((n : ℝ) + 2))
      have hy0 : 0 ≤ y := mul_nonneg hT_pos.le (by
        have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith)
      have hy_lt : y < nthJumpTime N k z.1 := by
        have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
        nlinarith
      have hsy : s ≤ H y z.2 := by
        rw [← nthJumpTime_def] at hm
        have : s < H y z.2 := by dsimp only [y]; linarith
        exact this.le
      have hLy : inverseSubordinator H s z.2 ≤ y :=
        (inversePath_le_iff_of_isCadlag hstrictH.monotoneOn hcadH (hunbH s hs0) hy0).mpr hsy
      exact not_le.mpr hy_lt (hTL.trans hLy)

theorem nthJumpTime_timeChanged_ae_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) :
    ∀ᵐ z ∂(P.prod Q), ∀ k : ℕ,
      nthJumpTime (timeChangedProcess N H) k z = H (nthJumpTime N k z.1) z.2 := by
  have := hN.isProbabilityMeasure
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hne' : 0 < b ∨ ν (Ioi 0) ≠ 0 := hne.elim Or.inl fun h ↦ Or.inr (h ▸ ENNReal.top_ne_zero)
  rw [ae_all_iff]
  intro k
  rcases eq_or_ne k 0 with rfl | hk0
  · exact Eventually.of_forall fun z ↦ by
      simp [nthJumpTime_zero, hH.1.isLevyProcess.zero_apply z.2]
  · obtain ⟨T', hT'_meas, hT'_ae⟩ :=
      aemeasurable_nthJumpTime_of_isNonhomogeneousPoissonProcess hN hlam hmono k
    let G : Set (Ω × Ω') := {z | ∀ m : ℕ, ∃ n : ℕ,
      H (max (T' z.1) 0) z.2 - (1 : ℝ) / ((m : ℝ) + 1) <
        H (max (T' z.1) 0 * (1 - (1 : ℝ) / ((n : ℝ) + 2))) z.2}
    have hmG : MeasurableSet G := by
      rw [show G = ⋂ m : ℕ, ⋃ n : ℕ, {z : Ω × Ω' |
          H (max (T' z.1) 0) z.2 - (1 : ℝ) / ((m : ℝ) + 1) <
            H (max (T' z.1) 0 * (1 - (1 : ℝ) / ((n : ℝ) + 2))) z.2} by ext z; simp [G]]
      refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun n ↦ measurableSet_lt ?_ ?_
      · rw [show (fun z : Ω × Ω' ↦ H (max (T' z.1) 0) z.2 - (1 : ℝ) / ((m : ℝ) + 1)) =
            fun z ↦ H (max (max (T' z.1) 0) 0) z.2 - (1 : ℝ) / ((m : ℝ) + 1) by ext z; simp]
        exact (hH.1.isLevyProcess.measurable_uncurry.comp (measurable_snd.prodMk
          ((hT'_meas.comp measurable_fst).max measurable_const))).sub measurable_const
      · rw [show (fun z : Ω × Ω' ↦ H (max (T' z.1) 0 * (1 - (1 : ℝ) / ((n : ℝ) + 2))) z.2) =
            fun z ↦ H (max (max (T' z.1) 0 * (1 - (1 : ℝ) / ((n : ℝ) + 2))) 0) z.2 by
            ext z
            have h1 : 0 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 2) := by
              have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
              linarith
            rw [max_eq_left (mul_nonneg (le_max_right _ _) h1)]]
        exact hH.1.isLevyProcess.measurable_uncurry.comp (measurable_snd.prodMk
          (((hT'_meas.comp measurable_fst).max measurable_const).mul measurable_const))
    have hGc : (P.prod Q) Gᶜ = 0 := by
      rw [Measure.prod_apply hmG.compl]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hmono, hrc, hN.ae_zero,
        ae_unboundedAbove_of_isNonhomogeneousPoissonProcess hN hlam hmono, hT'_ae]
        with ω hωm hωrc hω0 hωu hT'ω
      have hpos : 0 < max (T' ω) 0 := by
        rw [← hT'ω, max_eq_left (nthJumpTime_nonneg N k ω)]
        exact nthJumpTime_pos_of_pos hωm hωrc hω0 (Nat.pos_of_ne_zero hk0) (hωu k)
      have hq_ae : ∀ᵐ ω' ∂Q, (ω, ω') ∈ G := by
        filter_upwards [hH.1.isLevyProcess.ae_continuousAt hpos] with ω' hcont
        intro m
        have htend : Tendsto (fun n : ℕ ↦ H (max (T' ω) 0 * (1 - (1 : ℝ) / ((n : ℝ) + 2))) ω')
            atTop (𝓝 (H (max (T' ω) 0) ω')) := by
          refine hcont.tendsto.comp ?_
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
          simpa using (tendsto_const_nhds (x := max (T' ω) 0)).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
        have hlt : H (max (T' ω) 0) ω' - (1 : ℝ) / ((m : ℝ) + 1) < H (max (T' ω) 0) ω' := by
          have : (0 : ℝ) < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
          linarith
        exact (htend.eventually (eventually_gt_nhds hlt)).exists
      rw [preimage_compl]
      exact ae_iff.mp hq_ae
    have hG_ae : ∀ᵐ z ∂(P.prod Q), z ∈ G := ae_iff.mpr hGc
    filter_upwards [
      (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).ae
        (hmono.and (hrc.and (hN.ae_zero.and
          ((ae_unboundedAbove_of_isNonhomogeneousPoissonProcess hN hlam hmono).and hT'_ae)))),
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).ae
        ((hH.ae_strictMonoOn hne).and (hH.ae_unboundedAbove hne')),
      hG_ae]
      with z ⟨hz_mono, hz_rc, hz0, hzu, hzT⟩ ⟨hzH_strict, hzH_unb⟩ hzG
    refine nthJumpTime_timeChanged_eq hz_mono hz_rc hz0 (hzu k) hzH_strict
      (hH.1.isLevyProcess.isCadlag z.2) (hH.1.isLevyProcess.zero_apply z.2) hzH_unb fun _ m ↦ ?_
    have hmax : max (T' z.1) 0 = nthJumpTime N k z.1 := by
      rw [← hzT, max_eq_left (nthJumpTime_nonneg N k z.1)]
    simpa [hmax] using hzG m

theorem interArrivalTime_timeChanged_ae_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) :
    ∀ᵐ z ∂(P.prod Q), ∀ k : ℕ,
      interArrivalTime (timeChangedProcess N H) k z =
        H (nthJumpTime N (k + 1) z.1) z.2 - H (nthJumpTime N k z.1) z.2 := by
  filter_upwards [nthJumpTime_timeChanged_ae_eq hN hlam hmono hrc hH hne] with z hz k
  rw [interArrivalTime_def, hz (k + 1), hz k]

private lemma lintegral_pi_prod {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∀ {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ w : Fin n → ℝ, (∏ i : Fin n, f i (w i)) ∂(Measure.pi fun _ : Fin n ↦ μ) =
        ∏ i : Fin n, ∫⁻ x : ℝ, f i x ∂μ
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    let g : ℝ × (Fin n → ℝ) → ℝ≥0∞ :=
      fun p ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
    have hcomp : (fun w : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), f i (w i)) =
        fun w ↦ g (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0 w) := by
      ext w
      dsimp only [g, MeasurableEquiv.piFinSuccAbove]
      rw [Fin.prod_univ_succ]
      rfl
    have hg_meas : Measurable g :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod Finset.univ fun j _ ↦
          (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
    rw [hcomp, hmp.lintegral_comp hg_meas]
    dsimp only [g]
    rw [lintegral_prod_mul (f := f 0) (g := fun v : Fin n → ℝ ↦ ∏ j : Fin n, f j.succ (v j))
        (hf 0).aemeasurable
        (Finset.measurable_prod Finset.univ fun j _ ↦
          (hf j.succ).comp (measurable_pi_apply j)).aemeasurable,
      lintegral_pi_prod (fun j ↦ f j.succ) (fun j ↦ hf j.succ),
      Fin.prod_univ_succ]

private lemma measure_inter_interArrivalTime_timeChanged {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {n : ℕ} (B : Fin n → Set ℝ) (hB : ∀ i, MeasurableSet (B i)) :
    (P.prod Q) (⋂ i : Fin n, interArrivalTime (timeChangedProcess N H) i.1 ⁻¹' B i) =
      ∏ i : Fin n, ∫⁻ w : ℝ, Q {ω' | H (max w 0) ω' ∈ B i} ∂(expMeasure lam_bar) := by
  have := hN.isProbabilityMeasure
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have := isProbabilityMeasure_expMeasure hlam
  obtain ⟨T', hT'_meas, hT'0, hT'_mono, hT'_ae⟩ :=
    exists_measurable_monotone_nthJumpTime hN hlam hmono
  have hT'_nn : ∀ k ω, 0 ≤ T' k ω := fun k ω ↦ by
    rw [← hT'0 ω]; exact hT'_mono ω (Nat.zero_le k)
  let Z : Fin n → Ω × Ω' → ℝ := fun i z ↦ H (T' (i.1 + 1) z.1) z.2 - H (T' i.1 z.1) z.2
  have hmZ : ∀ i : Fin n, Measurable (Z i) := fun i ↦ by
    have heq : Z i = fun z : Ω × Ω' ↦ H (max (T' (i.1 + 1) z.1) 0) z.2 -
        H (max (T' i.1 z.1) 0) z.2 := funext fun z ↦ by
      dsimp only [Z]
      rw [max_eq_left (hT'_nn (i.1 + 1) z.1), max_eq_left (hT'_nn i.1 z.1)]
    rw [heq]
    exact (hH.1.isLevyProcess.measurable_uncurry.comp (measurable_snd.prodMk
      ((hT'_meas (i.1 + 1)).comp measurable_fst))).sub
      (hH.1.isLevyProcess.measurable_uncurry.comp (measurable_snd.prodMk
        ((hT'_meas i.1).comp measurable_fst)))
  have hae_set : (⋂ i : Fin n, interArrivalTime (timeChangedProcess N H) i.1 ⁻¹' B i : Set (Ω × Ω'))
      =ᵐ[P.prod Q] ⋂ i : Fin n, Z i ⁻¹' B i := by
    have hae_Z : ∀ᵐ z ∂(P.prod Q), ∀ i : Fin n,
        interArrivalTime (timeChangedProcess N H) i.1 z = Z i z := by
      have hae_T := Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q) |>.ae
        (ae_all_iff.mpr fun k ↦ hT'_ae k)
      filter_upwards [interArrivalTime_timeChanged_ae_eq hN hlam hmono hrc hH hne, hae_T]
        with z hz hTz i
      rw [hz i.1]
      dsimp only [Z]
      rw [hTz (i.1 + 1), hTz i.1]
    filter_upwards [hae_Z] with z hz
    simp [Set.mem_iInter, hz]
  rw [measure_congr hae_set,
    Measure.prod_apply (MeasurableSet.iInter fun i ↦ (hB i).preimage (hmZ i))]
  have hQ_eq : ∀ z₁ : Ω, Q (Prod.mk z₁ ⁻¹' ⋂ i : Fin n, Z i ⁻¹' B i) =
      ∏ i : Fin n, Q {ω' | H (T' (i.1 + 1) z₁ - T' i.1 z₁) ω' ∈ B i} := by
    intro z₁
    have hpre : Prod.mk z₁ ⁻¹' ⋂ i : Fin n, Z i ⁻¹' B i =
        ⋂ i : Fin n, (fun ω' ↦ H (T' (i.1 + 1) z₁) ω' - H (T' i.1 z₁) ω') ⁻¹' B i := by
      ext ω'; simp [Z]
    rw [hpre]
    let t : Fin (n + 1) → ℝ≥0 := fun j ↦ ⟨T' j.1 z₁, hT'_nn j.1 z₁⟩
    have ht_mono : Monotone t := fun _ _ h ↦ hT'_mono z₁ h
    have hind := hH.1.isLevyProcess.hasIndepIncrements n t ht_mono
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind
    have hind_univ := hind Finset.univ fun i _ ↦ hB i
    simp only [Finset.mem_univ, iInter_true] at hind_univ
    change Q (⋂ i : Fin n, (fun ω' ↦ H (t i.succ : ℝ) ω' - H (t i.castSucc : ℝ) ω') ⁻¹' B i) = _
    rw [hind_univ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hm1 : Measurable (fun ω' ↦ H (t i.succ : ℝ) ω' - H (t i.castSucc : ℝ) ω') :=
      (hH.1.isLevyProcess.measurable_eval (t i.succ).2).sub
        (hH.1.isLevyProcess.measurable_eval (t i.castSucc).2)
    have hdiff_nn : 0 ≤ (t i.succ : ℝ) - (t i.castSucc : ℝ) :=
      sub_nonneg.mpr (ht_mono i.castSucc_le_succ)
    have hmap : Measure.map (fun ω' ↦ H (t i.succ : ℝ) ω' - H (t i.castSucc : ℝ) ω') Q =
        Measure.map (H ((t i.succ : ℝ) - (t i.castSucc : ℝ))) Q :=
      hH.1.isLevyProcess.map_sub_eq (t i.castSucc).2 (ht_mono i.castSucc_le_succ)
    rw [← Measure.map_apply hm1 (hB i), hmap,
      Measure.map_apply (hH.1.isLevyProcess.measurable_eval hdiff_nn) (hB i)]
    rfl
  simp_rw [hQ_eq]
  let ψ : Fin n → ℝ → ℝ≥0∞ := fun i w ↦ Q {ω' | H (max w 0) ω' ∈ B i}
  have hm_ψ : ∀ i : Fin n, Measurable (ψ i) := fun i ↦ by
    classical
    have heq : ψ i = fun w ↦ ∫⁻ ω',
        (if H (max w 0) ω' ∈ B i then (1 : ℝ≥0∞) else 0) ∂Q := by
      ext w; dsimp only [ψ]
      change Q (H (max w 0) ⁻¹' B i) = _
      rw [← lintegral_indicator_one ((hB i).preimage
        (hH.1.isLevyProcess.measurable_eval (le_max_right w 0)))]
      exact lintegral_congr_ae (ae_of_all _ fun ω' ↦ by simp [Set.indicator_apply])
    rw [heq]
    refine Measurable.lintegral_prod_right (Measurable.ite ?_ measurable_const measurable_const)
    have hpre_eq : {p : ℝ × Ω' | H (max p.1 0) p.2 ∈ B i} =
        (fun p : ℝ × Ω' ↦ H (max (max p.1 0) 0) p.2) ⁻¹' B i := by
      ext p; simp
    rw [hpre_eq]
    exact (hB i).preimage (hH.1.isLevyProcess.measurable_uncurry.comp
      (measurable_snd.prodMk (measurable_fst.max measurable_const)))
  have hlint_congr : (∫⁻ z₁, (∏ i : Fin n, Q {ω' | H (T' (i.1 + 1) z₁ - T' i.1 z₁) ω' ∈ B i}) ∂P) =
      ∫⁻ z₁, (∏ i : Fin n, ψ i (T' (i.1 + 1) z₁ - T' i.1 z₁)) ∂P := by
    refine lintegral_congr_ae (ae_of_all _ fun z₁ ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
    have hnn : 0 ≤ T' (i.1 + 1) z₁ - T' i.1 z₁ := sub_nonneg.mpr (hT'_mono z₁ (Nat.le_succ i.1))
    dsimp only [ψ]
    rw [max_eq_left hnn]
  let fW : Ω → (Fin n → ℝ) := fun ω i ↦ T' (i.1 + 1) ω - T' i.1 ω
  have hm_fW : Measurable fW :=
    Measurable.of_eval fun i ↦ (hT'_meas (i.1 + 1)).sub (hT'_meas i.1)
  have hfW_ae : (fun ω (i : Fin n) ↦ interArrivalTime N i.1 ω) =ᵐ[P] fW := by
    filter_upwards [ae_all_iff.mpr hT'_ae] with ω hT
    ext i
    simp [fW, interArrivalTime_def, hT (i.1 + 1), hT i.1]
  have hlaw := (hasLaw_interArrivalTime_fin_of_isNonhomogeneousPoissonProcess
    hN hlam hmono hrc n).map_eq
  rw [Measure.map_congr hfW_ae] at hlaw
  have hmap_lhs : ∫⁻ z₁, (∏ i : Fin n, ψ i (T' (i.1 + 1) z₁ - T' i.1 z₁)) ∂P =
      ∫⁻ w : Fin n → ℝ, (∏ i : Fin n, ψ i (w i)) ∂(Measure.map fW P) :=
    (lintegral_map (Finset.measurable_prod Finset.univ fun i _ ↦
      (hm_ψ i).comp (measurable_pi_apply i)) hm_fW).symm
  rw [hlint_congr, hmap_lhs, hlaw, lintegral_pi_prod ψ hm_ψ]

theorem aemeasurable_interArrivalTime_timeChanged {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (k : ℕ) :
    AEMeasurable (interArrivalTime (timeChangedProcess N H) k) (P.prod Q) := by
  have := hN.isProbabilityMeasure
  have := hH.1.isLevyProcess.isProbabilityMeasure
  obtain ⟨T', hT'_meas, hT'0, hT'_mono, hT'_ae⟩ :=
    exists_measurable_monotone_nthJumpTime hN hlam hmono
  have hT'_nn : ∀ m ω, 0 ≤ T' m ω := fun m ω ↦ by rw [← hT'0 ω]; exact hT'_mono ω (Nat.zero_le m)
  let Z : Ω × Ω' → ℝ := fun z ↦ H (T' (k + 1) z.1) z.2 - H (T' k z.1) z.2
  have hmZ : Measurable Z := by
    have heq : Z = fun z : Ω × Ω' ↦ H (max (T' (k + 1) z.1) 0) z.2 -
        H (max (T' k z.1) 0) z.2 := funext fun z ↦ by
      dsimp only [Z]
      rw [max_eq_left (hT'_nn (k + 1) z.1), max_eq_left (hT'_nn k z.1)]
    rw [heq]
    exact (hH.1.isLevyProcess.measurable_uncurry.comp (measurable_snd.prodMk
      ((hT'_meas (k + 1)).comp measurable_fst))).sub
      (hH.1.isLevyProcess.measurable_uncurry.comp (measurable_snd.prodMk
        ((hT'_meas k).comp measurable_fst)))
  refine ⟨Z, hmZ, ?_⟩
  have hae_T := Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q) |>.ae
    (ae_all_iff.mpr fun m ↦ hT'_ae m)
  filter_upwards [interArrivalTime_timeChanged_ae_eq hN hlam hmono hrc hH hne, hae_T]
    with z hz hTz
  rw [hz k]
  dsimp only [Z]
  rw [hTz (k + 1), hTz k]

theorem identDistrib_interArrivalTime_timeChanged {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (k : ℕ) :
    IdentDistrib (interArrivalTime (timeChangedProcess N H) k)
      (interArrivalTime (timeChangedProcess N H) 0) (P.prod Q) (P.prod Q) := by
  have := hN.isProbabilityMeasure
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hm_k := aemeasurable_interArrivalTime_timeChanged hN hlam hmono hrc hH hne k
  have hm_0 := aemeasurable_interArrivalTime_timeChanged hN hlam hmono hrc hH hne 0
  refine ⟨hm_k, hm_0, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm_k hs, Measure.map_apply_of_aemeasurable hm_0 hs]
  have hval : ∀ m : ℕ, (P.prod Q) (interArrivalTime (timeChangedProcess N H) m ⁻¹' s) =
      ∫⁻ w : ℝ, Q {ω' | H (max w 0) ω' ∈ s} ∂(expMeasure lam_bar) := by
    intro m
    let sets : Fin (m + 1) → Set ℝ := fun i ↦
      if i = ⟨m, Nat.lt_succ_self m⟩ then s else Set.univ
    have hsets : ∀ i, MeasurableSet (sets i) := fun i ↦ by
      dsimp only [sets]; split_ifs <;> [exact hs; exact MeasurableSet.univ]
    have hinter : interArrivalTime (timeChangedProcess N H) m ⁻¹' s =
        ⋂ i : Fin (m + 1), interArrivalTime (timeChangedProcess N H) i.1 ⁻¹' sets i := by
      ext z
      simp only [mem_preimage, mem_iInter, sets]
      constructor
      · intro h i; split_ifs with hi
        · subst hi; exact h
        · trivial
      · intro h; simpa using h ⟨m, Nat.lt_succ_self m⟩
    rw [hinter, measure_inter_interArrivalTime_timeChanged hN hlam hmono hrc hH hne sets hsets,
      Finset.prod_eq_single ⟨m, Nat.lt_succ_self m⟩]
    · simp [sets]
    · intro i _ hi
      have hne_i : sets i = Set.univ := by simp [sets, hi]
      rw [hne_i]
      simp [isProbabilityMeasure_expMeasure hlam]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hval k, hval 0]

theorem iIndepFun_interArrivalTime_timeChanged {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) :
    iIndepFun (fun k z ↦ interArrivalTime (timeChangedProcess N H) k z) (P.prod Q) := by
  have := hN.isProbabilityMeasure
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have := isProbabilityMeasure_expMeasure hlam
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · let M : ℕ := S.max' hSne + 1
    have hltM : ∀ k ∈ S, k < M := fun k hk ↦ Nat.lt_succ_of_le (Finset.le_max' S k hk)
    let setsM : Fin M → Set ℝ := fun i ↦ if i.1 ∈ S then sets i.1 else Set.univ
    have hsetsM : ∀ i : Fin M, MeasurableSet (setsM i) := fun i ↦ by
      dsimp only [setsM]; split_ifs with hi
      · exact hsets i.1 hi
      · exact MeasurableSet.univ
    have hinter_eq : (⋂ k ∈ S, interArrivalTime (timeChangedProcess N H) k ⁻¹' sets k) =
        ⋂ i : Fin M, interArrivalTime (timeChangedProcess N H) i.1 ⁻¹' setsM i := by
      ext z
      simp only [mem_iInter, mem_preimage, setsM]
      constructor
      · intro h i; split_ifs with hi
        · exact h i.1 hi
        · trivial
      · intro h k hk; simpa [hk] using h ⟨k, hltM k hk⟩
    have hterm : ∀ k ∈ S, (P.prod Q) (interArrivalTime (timeChangedProcess N H) k ⁻¹' sets k) =
        ∫⁻ w : ℝ, Q {ω' | H (max w 0) ω' ∈ sets k} ∂(expMeasure lam_bar) := by
      intro k hk
      let setsK : Fin (k + 1) → Set ℝ := fun i ↦
        if i = ⟨k, Nat.lt_succ_self k⟩ then sets k else Set.univ
      have hsetsK : ∀ i, MeasurableSet (setsK i) := fun i ↦ by
        dsimp only [setsK]; split_ifs <;> [exact hsets k hk; exact MeasurableSet.univ]
      have hk_eq : interArrivalTime (timeChangedProcess N H) k ⁻¹' sets k =
          ⋂ i : Fin (k + 1), interArrivalTime (timeChangedProcess N H) i.1 ⁻¹' setsK i := by
        ext z
        simp only [mem_preimage, mem_iInter, setsK]
        constructor
        · intro h i; split_ifs with hi
          · subst hi; exact h
          · trivial
        · intro h; simpa using h ⟨k, Nat.lt_succ_self k⟩
      rw [hk_eq, measure_inter_interArrivalTime_timeChanged hN hlam hmono hrc hH hne setsK hsetsK,
        Finset.prod_eq_single ⟨k, Nat.lt_succ_self k⟩]
      · simp [setsK]
      · intro i _ hi
        have hne_i : setsK i = Set.univ := by simp [setsK, hi]
        rw [hne_i]; simp
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hinter_eq, measure_inter_interArrivalTime_timeChanged hN hlam hmono hrc hH hne setsM hsetsM,
      Finset.prod_congr rfl hterm]
    have hrewrite : ∀ i : Fin M,
        (∫⁻ w : ℝ, Q {ω' | H (max w 0) ω' ∈ setsM i} ∂(expMeasure lam_bar)) =
          if i.1 ∈ S then ∫⁻ w : ℝ, Q {ω' | H (max w 0) ω' ∈ sets i.1} ∂(expMeasure lam_bar)
          else 1 := fun i ↦ by
      dsimp only [setsM]; split_ifs with hi
      · rfl
      · simp
    rw [Finset.prod_congr rfl (fun i _ ↦ hrewrite i), ← Finset.prod_filter]
    exact (Finset.prod_bij (fun (k : ℕ) (hk : k ∈ S) ↦ ⟨k, hltM k hk⟩)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
      (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm

theorem timeChanged_interArrivalTime_zero_tail_eq_laplace {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    (P.prod Q).real {z | t < interArrivalTime (timeChangedProcess N H) 0 z} =
      inverseSubordinatorLaplace H Q t lam_bar := by
  have := hN.isProbabilityMeasure
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hne' : 0 < b ∨ ν (Ioi 0) ≠ 0 := hne.elim Or.inl fun h ↦ Or.inr (h ▸ ENNReal.top_ne_zero)
  have hae_eq : ({z : Ω × Ω' | t < interArrivalTime (timeChangedProcess N H) 0 z} : Set (Ω × Ω'))
      =ᵐ[P.prod Q] {z | timeChangedProcess N H t z = 0} := by
    filter_upwards [
      (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).ae
        (hmono.and (hrc.and (ae_unboundedAbove_of_isNonhomogeneousPoissonProcess hN hlam hmono))),
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).ae
        ((hH.ae_continuousOn_inverseSubordinator hne).and
          ((hH.ae_strictMonoOn hne).and (hH.ae_unboundedAbove hne')))]
      with z ⟨hz_mono, hz_rc, hzu⟩ ⟨hLz_cont, hHz_strict, hLz_unb⟩
    have hLz_mono := inversePath_monotoneOn (fun x ↦ H x z.2) hLz_unb
    have htc_mono : MonotoneOn (fun s ↦ timeChangedProcess N H s z) (Ici 0) :=
      fun r hr s hs hrs ↦ hz_mono (inverseSubordinator_nonneg H r z.2)
        (inverseSubordinator_nonneg H s z.2) (hLz_mono hr hs hrs)
    have htc_rc : ∀ x ≥ 0, ∀ᶠ s in 𝓝[Ici x] x,
        timeChangedProcess N H s z = timeChangedProcess N H x z := fun x hx ↦
      ((tendsto_nhdsWithin_iff.mpr
        ⟨((hLz_cont.continuousWithinAt hx).mono (Ici_subset_Ici.mpr hx)).tendsto,
          by filter_upwards [self_mem_nhdsWithin] with s (hxs : x ≤ s)
             exact hLz_mono hx (hx.trans hxs) hxs⟩).eventually
        (hz_rc _ (inverseSubordinator_nonneg H x z.2)))
    have htc_unb : ∃ s ≥ 0, 1 ≤ timeChangedProcess N H s z := by
      obtain ⟨r, hr0, hr1⟩ := hzu 1
      have hHs0 : 0 ≤ H r z.2 := by
        rw [← hH.1.isLevyProcess.zero_apply z.2]
        exact hHz_strict.monotoneOn (mem_Ici.mpr le_rfl) hr0 hr0
      have hr_le : r ≤ inverseSubordinator H (H r z.2) z.2 := by
        by_contra hlt
        push Not at hlt
        have hx0 := inverseSubordinator_nonneg H (H r z.2) z.2
        have hHx : H (inverseSubordinator H (H r z.2) z.2) z.2 < H r z.2 :=
          hHz_strict hx0 hr0 hlt
        exact lt_irrefl _ ((lt_inversePath_iff_of_isCadlag hHz_strict.monotoneOn
          (hH.1.isLevyProcess.isCadlag z.2) (hLz_unb _ hHs0) hx0).mpr hHx)
      refine ⟨H r z.2, hHs0, ?_⟩
      rw [timeChangedProcess_def]
      exact hr1.trans (hz_mono hr0 (inverseSubordinator_nonneg H _ z.2) hr_le)
    simp only [interArrivalTime_def, zero_add, nthJumpTime_zero, sub_zero]
    rw [lt_nthJumpTime_iff htc_mono htc_rc htc_unb ht]
    omega
  rw [measureReal_congr hae_eq,
    timeChanged_pmf_eq_expectation hmN (fun r _ ↦ hH.1.measurable_inverseSubordinator r) ht 0,
    inverseSubordinatorLaplace_def]
  refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
  have hr0 := inverseSubordinator_nonneg H t ω'
  dsimp only
  rw [measureReal_def, show {ω | N (inverseSubordinator H t ω') ω = 0} =
      N (inverseSubordinator H t ω') ⁻¹' {0} from rfl,
    ← Measure.map_apply (hN.measurable_eval hr0) (measurableSet_singleton 0),
    (hN.hasLaw_eval hr0).map_eq, ← measureReal_def,
    TauCeti.Probability.poissonMeasure_real_singleton_zero]
  have hcr : cumulativeRate (fun _ ↦ lam_bar) 0 (inverseSubordinator H t ω') =
      lam_bar * inverseSubordinator H t ω' := by
    rw [cumulativeRate_def, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le hr0, sub_zero, mul_comm]
  rw [hcr, Real.coe_toNNReal _ (mul_nonneg hlam.le hr0), neg_mul]

/-- **Remark 4.1 (Common waiting-time survival distribution for $J_{f,k}$)**:
for every $k \in \mathbb{N}$ and $t \ge 0$,
$(P \otimes Q)\{J_{f,k} > t\} = \tilde{l}(t, \bar{\lambda})$. -/
theorem timeChanged_interArrivalTime_tail_eq_laplace {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (P.prod Q).real {z | t < interArrivalTime (timeChangedProcess N H) k z} =
      inverseSubordinatorLaplace H Q t lam_bar := by
  have hid := identDistrib_interArrivalTime_timeChanged hN hlam hmono hrc hH hne k
  have hmap : (P.prod Q).real {z | t < interArrivalTime (timeChangedProcess N H) k z} =
      (P.prod Q).real {z | t < interArrivalTime (timeChangedProcess N H) 0 z} := by
    rw [measureReal_def, measureReal_def,
      show {z | t < interArrivalTime (timeChangedProcess N H) k z} =
        interArrivalTime (timeChangedProcess N H) k ⁻¹' Ioi t from rfl,
      show {z | t < interArrivalTime (timeChangedProcess N H) 0 z} =
        interArrivalTime (timeChangedProcess N H) 0 ⁻¹' Ioi t from rfl,
      ← Measure.map_apply_of_aemeasurable hid.aemeasurable_fst measurableSet_Ioi,
      ← Measure.map_apply_of_aemeasurable hid.aemeasurable_snd measurableSet_Ioi,
      hid.map_eq]
  rw [hmap]
  exact timeChanged_interArrivalTime_zero_tail_eq_laplace hN hlam hmN hmono hrc hH hne ht

private lemma timeChanged_interArrivalTime_tail_setup {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (k : ℕ) :
    (∀ {τ : ℝ}, 0 ≤ τ →
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z} =
        inverseSubordinatorLaplace H Q τ lam_bar) ∧
      (P.prod Q).real {z | 0 < interArrivalTime (timeChangedProcess N H) k z} = 1 := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hS : ∀ {τ : ℝ}, 0 ≤ τ →
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z} =
        inverseSubordinatorLaplace H Q τ lam_bar :=
    fun hr ↦ timeChanged_interArrivalTime_tail_eq_laplace hN hlam hmN hmono hrc hH hne k hr
  exact ⟨hS, (hS le_rfl).trans (inverseSubordinatorLaplace_zero hH.1.isLevyProcess.zero_apply _)⟩

/-- **Remark 4.1 (Volterra eigenfunction equation `(4.4)` for every $J_{f,k}$)**. -/
theorem volterra_timeChanged_interArrivalTime_tail {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}
    S 0 = 1 ∧
      b * (S t - 1) + ∫ s in Ioc 0 t, (S (t - s) - 1) * bernsteinTail 0 ν s =
        -lam_bar * ∫ s in Ioc 0 t, S s := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  obtain ⟨hS, hS0⟩ :=
    timeChanged_interArrivalTime_tail_setup hN hlam hmN hmono hrc hH hne k
  refine ⟨hS0, ?_⟩
  have h1 : ∫ s in Ioc 0 t, ((P.prod Q).real
        {z | t - s < interArrivalTime (timeChangedProcess N H) k z} - 1) *
        bernsteinTail 0 ν s =
      ∫ s in Ioc 0 t,
        (inverseSubordinatorLaplace H Q (t - s) lam_bar - 1) * bernsteinTail 0 ν s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hS (sub_nonneg.mpr hs.2)]
  have h2 : ∫ s in Ioc 0 t,
        (P.prod Q).real {z | s < interArrivalTime (timeChangedProcess N H) k z} =
      ∫ s in Ioc 0 t, inverseSubordinatorLaplace H Q s lam_bar :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hS hs.1.le
  dsimp only; rw [hS ht, h1, h2]
  exact volterra_inverseSubordinatorLaplace hH hne hlam.le ht

/-- **Remark 4.1 (locally-AC Caputo–Bernstein eigenfunction equation `(4.4)` for every
inter-arrival time $J_{f,k}$)**. -/
theorem bernsteinCaputoDeriv_timeChanged_interArrivalTime_tail_of_ac {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (k : ℕ)
    {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt (fun τ : ℝ ↦
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}
    S 0 = 1 ∧ bernsteinCaputoDeriv 0 b ν S t = -lam_bar * S t := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  let S : ℝ → ℝ := fun τ ↦
    (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}
  obtain ⟨hS, hS0⟩ :=
    timeChanged_interArrivalTime_tail_setup hN hlam hmN hmono hrc hH hne k
  have hS_cont : ContinuousOn S (Ici 0) :=
    (continuousOn_inverseSubordinatorLaplace hH hne hlam.le).congr fun r hr ↦ hS hr
  refine ⟨hS0, bernsteinCaputoDeriv_eq_of_volterra_of_ac 0 b hH.2.2.1
    (hS_cont.continuousWithinAt le_rfl) hu_deriv hu'_cont hu'_int
    ((continuousOn_const.mul hS_cont).congr fun _ _ ↦ rfl :
      ContinuousOn (fun τ ↦ -lam_bar * S τ) (Ici 0)) (fun T hT ↦ ?_) ht⟩
  dsimp only [S]; rw [hS0, integral_const_mul]
  exact (volterra_timeChanged_interArrivalTime_tail hN hlam hmN hmono hrc hH hne k hT).2

/-- **Remark 4.1 (Laplace-uniqueness Caputo–Bernstein eigenfunction equation `(4.4)` for every
inter-arrival time $J_{f,k}$)**. -/
theorem bernsteinCaputoDeriv_timeChanged_interArrivalTime_tail {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    (k : ℕ)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ : ℝ ↦
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ : ℝ ↦
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv 0 b ν (fun τ : ℝ ↦
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}
    S 0 = 1 ∧ bernsteinCaputoDeriv 0 b ν S t = -lam_bar * S t := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  let S : ℝ → ℝ := fun τ ↦
    (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}
  obtain ⟨hS, hS0⟩ :=
    timeChanged_interArrivalTime_tail_setup hN hlam hmN hmono hrc hH hne k
  have hS_eq : Set.EqOn S (fun τ ↦ inverseSubordinatorLaplace H Q τ lam_bar) (Ici 0) :=
    fun _ hr ↦ hS hr
  have hD_eq : ∀ r > 0, bernsteinCaputoDeriv 0 b ν S r =
      bernsteinCaputoDeriv 0 b ν (fun τ ↦ inverseSubordinatorLaplace H Q τ lam_bar) r :=
    fun r hr ↦ by
      rw [bernsteinCaputoDeriv_def, bernsteinCaputoDeriv_def, integral_Ioc_eq_integral_Ioo,
        (hS_eq.eventuallyEq_of_mem (Ici_mem_nhds hr)).deriv_eq, integral_Ioc_eq_integral_Ioo]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [(hS_eq.eventuallyEq_of_mem (Ici_mem_nhds (sub_pos.mpr hs.2))).deriv_eq]
  refine ⟨hS0, ?_⟩
  change bernsteinCaputoDeriv 0 b ν S t = -lam_bar * S t
  dsimp only [S]; rw [hD_eq t ht, hS ht.le]
  exact bernsteinCaputoDeriv_inverseSubordinatorLaplace hH hne hs₀ hlam.le
    (fun r hr ↦ (hu_diff r hr).congr_of_eventuallyEq
      (hS_eq.symm.eventuallyEq_of_mem (Ici_mem_nhds hr)))
    (hu'_int.congr_fun (fun r (hr : 0 < r) ↦ by
      dsimp only; rw [(hS_eq.eventuallyEq_of_mem (Ici_mem_nhds hr)).deriv_eq]) measurableSet_Ioi)
    (hD_cont.congr fun r hr ↦ (hD_eq r hr).symm) ht

end TimeChangedRenewal

end Papers.arxiv_2510_12531

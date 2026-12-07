module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Georgios Pantazis, Sergio
   Grammatico, Michael M. Zavlanos, Karl H. Johansson, "Wasserstein Distributionally Robust Nash
   Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach", arXiv:2511.14048,
   https://arxiv.org/abs/2511.14048. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14048.DualSaddleGame
public import Papers.arxiv_2511_14048.LagrangianFormulation

/-!
# Optimal-Transport Duality Reformulation and Lagrangian DRNE Equivalence

This module formalizes Lemma 2, Definition 3, and Remark 4 in Section 2 of Zifan Wang, Georgios
Pantazis, Sergio Grammatico, Michael M. Zavlanos, and Karl H. Johansson, *Wasserstein
Distributionally Robust Nash Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach*
(`arXiv:2511.14048v2`), in Lean with standard axioms:

1. **Optimal-transport duality reformulation (Lemma 2)**: the finite-sum empirical envelope
   `lagrangianAgentCost` equals the supremum of `penalizedTransportObj` over
   `transportRegularMeasures` (`le_lagrangianAgentCost_of_probMeasure`,
   `sSup_penalizedTransportObj_eq_lagrangianAgentCost`,
   `isGreatest_penalizedTransportObj_lagrangianAgentCost`,
   `sSup_penalizedWassersteinObj_one_eq_lagrangianAgentCost`).
2. **Lagrangian DRNE and penalized equilibrium equivalence (Definition 3)**: `IsLagrangianDRNE`,
   `IsPenalizedTransportNE`, `IsPenalizedWassersteinNE`, and game-level equilibrium equivalence
   (`isPenalizedTransportNE_iff_isLagrangianDRNE`, `isPenalizedWassersteinNE_one_iff`).
3. **Dual-parameter consistency (Remark 4)**: recovery of `IsLagrangianDRNE` and
   `IsWassersteinDRNE` from Kantorovich–Rubinstein dual saddle equilibria
   (`isLagrangianDRNE_of_isDualSaddleNE`, `eq_and_isWassersteinDRNE_of_isDualSaddleNE_of_unique`).

## Main declarations

- `Papers.arxiv_2511_14048.le_lagrangianAgentCost_of_probMeasure`,
  `Papers.arxiv_2511_14048.sSup_penalizedTransportObj_eq_lagrangianAgentCost`,
  `Papers.arxiv_2511_14048.isGreatest_penalizedTransportObj_lagrangianAgentCost`,
  `Papers.arxiv_2511_14048.sSup_penalizedWassersteinObj_one_eq_lagrangianAgentCost`.
- `Papers.arxiv_2511_14048.IsLagrangianDRNE`,
  `Papers.arxiv_2511_14048.IsPenalizedTransportNE`,
  `Papers.arxiv_2511_14048.IsPenalizedWassersteinNE`,
  `Papers.arxiv_2511_14048.isPenalizedTransportNE_iff_isLagrangianDRNE`,
  `Papers.arxiv_2511_14048.isLagrangianDRNE_of_isDualSaddleNE`,
  `Papers.arxiv_2511_14048.eq_and_isWassersteinDRNE_of_isDualSaddleNE_of_unique`.

## Source correspondence

Source file: `ifacconf.tex` (`\label{sec:1_problem}`, lines
195–245):

- Lemma 2 (`\label{lem:DR_reformulation}`, lines 201–208): `le_lagrangianAgentCost_of_probMeasure`,
  `sSup_penalizedTransportObj_eq_lagrangianAgentCost`,
  `isGreatest_penalizedTransportObj_lagrangianAgentCost`,
  `sSup_penalizedWassersteinObj_one_eq_lagrangianAgentCost`.
- Definition 3 & Remark 4 (lines 226–243): `IsLagrangianDRNE`, `IsPenalizedTransportNE`,
  `IsPenalizedWassersteinNE`, `isPenalizedTransportNE_iff_isLagrangianDRNE`,
  `isLagrangianDRNE_of_isDualSaddleNE`, `eq_and_isWassersteinDRNE_of_isDualSaddleNE_of_unique`.

## Formalization Notes

In `arXiv:2511.14048v2` (`ifacconf.tex`, lines 196–208), `\label{eq:obj0}` penalizes the unpowered
$p$-Wasserstein distance $W_p$, whereas `\label{lem:DR_reformulation}` cites Sinha et al. (2017)
for linear optimal-transport penalization (coinciding with $W_1$ at $p = 1$). See
`Papers.arxiv_2511_14048.LagrangianCounterexample` and `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_14048

/-- **Upper bound of transport-penalized expectation by empirical Lagrangian envelope**: for any
Borel probability measure `Q` supported on `Ξ i` with `Integrable (f i x) Q` and finite transport
discrepancy from `empiricalDist ξSample i`, `penalizedTransportObj f c ξSample lam i x Q ≤
lagrangianAgentCost f c Ξ ξSample lam i x`. -/
theorem le_lagrangianAgentCost_of_probMeasure {N n m : ℕ} {K : Fin N → ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ} {i : Fin N} {x : JointDecision N n}
    (hK : 0 < K i) (hlam : 0 ≤ lam i)
    (hc_meas : Measurable (Function.uncurry c)) (hc_nonneg : ∀ ξ ζ, 0 ≤ c ξ ζ)
    (hbdd : ∀ k : Fin (K i),
      BddAbove ((fun ξ ↦ lagrangianInnerObj f c lam i x ξ (ξSample i k)) '' Ξ i))
    {Q : Measure (UncertaintyVec m)} (hQ : Q ∈ transportRegularMeasures f c Ξ ξSample i x) :
    penalizedTransportObj f c ξSample lam i x Q ≤ lagrangianAgentCost f c Ξ ξSample lam i x := by
  rcases hQ with ⟨hQ_prob, hQ_supp, hf_int, hot_fin⟩
  have hP_prob : IsProbabilityMeasure (empiricalDist ξSample i) :=
    isProbabilityMeasure_empiricalDist ξSample hK
  let cRev : UncertaintyVec m × UncertaintyVec m → ℝ := fun z ↦ c z.2 z.1
  have hcRev_meas : Measurable cRev := hc_meas.comp measurable_swap
  let T : ℝ := (otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat) (empiricalDist ξSample i) Q).toReal
  have hT_nonneg : 0 ≤ T := ENNReal.toReal_nonneg
  rw [penalizedTransportObj_def, lagrangianAgentCost_def]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let δ' : ℝ := δ / (lam i + 1)
  have hδ' : 0 < δ' := div_pos hδ (by linarith)
  have hlt : otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat) (empiricalDist ξSample i) Q <
      ENNReal.ofReal (T + δ') := by
    have heq : ENNReal.ofReal T =
        otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat) (empiricalDist ξSample i) Q :=
      ENNReal.ofReal_toReal hot_fin
    rw [← heq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  rw [otDiscrepancy_def] at hlt
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.transportCost_lt_iff.mp hlt
  have hint_c : Integrable cRev π := by
    refine ⟨hcRev_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hae_enorm : (fun z ↦ ‖cRev z‖ₑ) = fun z ↦ ENNReal.ofReal (c z.2 z.1) := by
      funext z; rw [Real.eNorm_eq_ofReal (hc_nonneg z.2 z.1)]
    rw [hae_enorm]
    exact hπ_lt.trans_le le_top
  have hint_c_le : ∫ z, cRev z ∂π ≤ T + δ' := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all π fun z ↦ hc_nonneg z.2 z.1)
      hint_c.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hπ_lt.le
  let env : UncertaintyVec m → ℝ := lagrangianEnvelope f c Ξ lam i x
  have hint_f : Integrable (fun z : UncertaintyVec m × UncertaintyVec m ↦ f i x z.2) π :=
    hπ.integrable_comp_snd hf_int
  have hint_env_P : Integrable env (empiricalDist ξSample i) :=
    integrable_empiricalDist ξSample i env
  have hint_env : Integrable (fun z : UncertaintyVec m × UncertaintyVec m ↦ env z.1) π :=
    hπ.integrable_comp_fst hint_env_P
  have hae_fst : ∀ᵐ z ∂π, ∃ k : Fin (K i), ξSample i k = z.1 :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae (empiricalDist_ae_mem_range ξSample i)
  have hae_snd : ∀ᵐ z ∂π, z.2 ∈ Ξ i :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_iff.mpr hQ_supp)
  have hae_le : ∀ᵐ z ∂π, f i x z.2 - lam i * cRev z ≤ env z.1 := by
    filter_upwards [hae_fst, hae_snd] with z ⟨k, hk⟩ hz2
    dsimp only [cRev, env]
    rw [← hk, ← lagrangianInnerObj_def]
    exact le_lagrangianEnvelope hz2 (hbdd k)
  have hint_mono : ∫ z, (f i x z.2 - lam i * cRev z) ∂π ≤ ∫ z, env z.1 ∂π :=
    integral_mono_ae (hint_f.sub (hint_c.const_mul (lam i))) hint_env hae_le
  rw [integral_sub hint_f (hint_c.const_mul (lam i)), integral_const_mul,
    hπ.integral_comp_snd hf_int.aestronglyMeasurable,
    hπ.integral_comp_fst hint_env_P.aestronglyMeasurable] at hint_mono
  have hmul_le : lam i * ∫ z, cRev z ∂π ≤ lam i * (T + δ') :=
    mul_le_mul_of_nonneg_left hint_c_le hlam
  have hlam_δ : lam i * δ' ≤ δ := by
    have hle1 : lam i / (lam i + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc
      lam i * δ' = (lam i / (lam i + 1)) * δ := by dsimp [δ']; ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hle1 hδ.le
      _ = δ := one_mul δ
  linarith [hint_mono, hmul_le, hlam_δ]

/-- For any candidate sample response `ξCand : Fin (K i) → UncertaintyVec m` in `Ξ i`, the uniform
discrete measure `uniformProbMeasure ξCand` lies in `transportRegularMeasures` and achieves at
least `(K i : ℝ)⁻¹ * ∑ k, lagrangianInnerObj f c lam i x (ξCand k) (ξSample i k)`. -/
theorem uniformProbMeasure_mem_and_le_penalizedTransportObj {N n m : ℕ} {K : Fin N → ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ} {i : Fin N} {x : JointDecision N n}
    (hK : 0 < K i) (hlam : 0 ≤ lam i) (hc_nonneg : ∀ ξ ζ, 0 ≤ c ξ ζ)
    (ξCand : Fin (K i) → UncertaintyVec m) (hCand : ∀ k, ξCand k ∈ Ξ i) :
    MeasureTheory.uniformProbMeasure ξCand ∈ transportRegularMeasures f c Ξ ξSample i x ∧
      (K i : ℝ)⁻¹ * ∑ k : Fin (K i), lagrangianInnerObj f c lam i x (ξCand k) (ξSample i k) ≤
        penalizedTransportObj f c ξSample lam i x (MeasureTheory.uniformProbMeasure ξCand) := by
  classical
  have : Nonempty (Fin (K i)) := Fin.pos_iff_nonempty.mp hK
  let Q := MeasureTheory.uniformProbMeasure ξCand
  have hQ_prob : IsProbabilityMeasure Q := MeasureTheory.isProbabilityMeasure_uniformProbMeasure _
  have hQ_supp : Q (Ξ i)ᶜ = 0 := by
    dsimp only [Q]
    rw [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Set.indicator_of_notMem, hCand k]
  have hf_int : Integrable (f i x) Q := by
    dsimp only [Q]
    rw [MeasureTheory.uniformProbMeasure_def]
    exact MeasureTheory.integrable_finiteProbMeasure _ _ _
  let w : Fin (K i) → ℝ := fun _ ↦ (K i : ℝ)⁻¹
  let W : Fin (K i) → Fin (K i) → ℝ := fun k l ↦ if k = l then w k else 0
  have hW : MeasureTheory.IsDiscreteCoupling w w W :=
    MeasureTheory.isDiscreteCoupling_diag fun _ ↦ by positivity
  let π := MeasureTheory.discreteCouplingMeasure (ξSample i) ξCand W
  have hπ : TauCeti.IsCoupling π (empiricalDist ξSample i) Q := by
    have hQ_eq : Q = MeasureTheory.finiteProbMeasure ξCand w := by
      dsimp only [Q, w]
      rw [MeasureTheory.uniformProbMeasure_def, Fintype.card_fin]
    rw [empiricalDist_eq_finiteProbMeasure, hQ_eq]
    exact MeasureTheory.isCoupling_discreteCouplingMeasure (ξSample i) ξCand hW
  have hcost_le : otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat) (empiricalDist ξSample i) Q ≤
      ENNReal.ofReal ((K i : ℝ)⁻¹ * ∑ k : Fin (K i), c (ξCand k) (ξSample i k)) := by
    rw [otDiscrepancy_def]
    refine (TauCeti.transportCost_le_lintegral hπ _).trans_eq ?_
    rw [MeasureTheory.lintegral_discreteCouplingMeasure]
    have hsum_diag : (∑ k : Fin (K i), ∑ l : Fin (K i),
        ENNReal.ofReal (W k l) * ENNReal.ofReal (c (ξCand l) (ξSample i k))) =
        ∑ k : Fin (K i), ENNReal.ofReal ((K i : ℝ)⁻¹ * c (ξCand k) (ξSample i k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp only [W, w, ite_true, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg (K i)))]
      · intro l _ hlk; simp [W, Ne.symm hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum_diag, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
      mul_nonneg (by positivity) (hc_nonneg _ _)), Finset.mul_sum]
  have hot_fin : otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat) (empiricalDist ξSample i) Q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcost_le
  refine ⟨⟨hQ_prob, hQ_supp, hf_int, hot_fin⟩, ?_⟩
  have htoReal_le : (otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat) (empiricalDist ξSample i) Q).toReal ≤
      (K i : ℝ)⁻¹ * ∑ k : Fin (K i), c (ξCand k) (ξSample i k) :=
    ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hc_nonneg _ _)) hcost_le
  have hint_Q : ∫ ξ, f i x ξ ∂Q = (K i : ℝ)⁻¹ * ∑ k : Fin (K i), f i x (ξCand k) := by
    dsimp only [Q]
    rw [MeasureTheory.integral_uniformProbMeasure, Fintype.card_fin, smul_eq_mul]
  rw [penalizedTransportObj_def, hint_Q]
  have hmul_le : lam i *
      (otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat) (empiricalDist ξSample i) Q).toReal ≤
      lam i * ((K i : ℝ)⁻¹ * ∑ k : Fin (K i), c (ξCand k) (ξSample i k)) :=
    mul_le_mul_of_nonneg_left htoReal_le hlam
  have halg : (K i : ℝ)⁻¹ * ∑ k : Fin (K i), lagrangianInnerObj f c lam i x (ξCand k) (ξSample i k)
      = (K i : ℝ)⁻¹ * (∑ k : Fin (K i), f i x (ξCand k)) -
        lam i * ((K i : ℝ)⁻¹ * ∑ k : Fin (K i), c (ξCand k) (ξSample i k)) := by
    simp only [lagrangianInnerObj_def, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  linarith [halg, hmul_le]

/-- **Exact optimal-transport Lagrangian duality reformulation**: over all regular Borel probability
measures `Q` supported on `Ξ i`, the supremum of `penalizedTransportObj` equals the finite-sum
empirical Lagrangian cost `lagrangianAgentCost`. -/
theorem sSup_penalizedTransportObj_eq_lagrangianAgentCost {N n m : ℕ} {K : Fin N → ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ} {i : Fin N} {x : JointDecision N n}
    (hK : 0 < K i) (hξ_ne : (Ξ i).Nonempty) (hlam : 0 ≤ lam i)
    (hc_meas : Measurable (Function.uncurry c)) (hc_nonneg : ∀ ξ ζ, 0 ≤ c ξ ζ)
    (hbdd : ∀ k : Fin (K i),
      BddAbove ((fun ξ ↦ lagrangianInnerObj f c lam i x ξ (ξSample i k)) '' Ξ i)) :
    sSup (penalizedTransportObj f c ξSample lam i x ''
        transportRegularMeasures f c Ξ ξSample i x) =
      lagrangianAgentCost f c Ξ ξSample lam i x := by
  classical
  obtain ⟨ξ₀, hξ₀⟩ := hξ_ne
  have hmem₀ := (uniformProbMeasure_mem_and_le_penalizedTransportObj (f := f) (c := c) (Ξ := Ξ)
    (ξSample := ξSample) (lam := lam) (i := i) (x := x) hK hlam hc_nonneg (fun _ ↦ ξ₀)
    (fun _ ↦ hξ₀)).1
  have hupper : ∀ r ∈ penalizedTransportObj f c ξSample lam i x ''
      transportRegularMeasures f c Ξ ξSample i x,
      r ≤ lagrangianAgentCost f c Ξ ξSample lam i x := by
    rintro _ ⟨Q, hQ, rfl⟩
    exact le_lagrangianAgentCost_of_probMeasure hK hlam hc_meas hc_nonneg hbdd hQ
  have hbdd_sup : BddAbove (penalizedTransportObj f c ξSample lam i x ''
      transportRegularMeasures f c Ξ ξSample i x) :=
    ⟨lagrangianAgentCost f c Ξ ξSample lam i x, hupper⟩
  refine le_antisymm (csSup_le ⟨_, ⟨_, hmem₀, rfl⟩⟩ hupper) ?_
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hnear : ∀ k : Fin (K i), ∃ ξ ∈ Ξ i,
      lagrangianEnvelope f c Ξ lam i x (ξSample i k) - η <
        lagrangianInnerObj f c lam i x ξ (ξSample i k) := fun k ↦ by
    have hne_img : ((fun ξ ↦ lagrangianInnerObj f c lam i x ξ (ξSample i k)) '' Ξ i).Nonempty :=
      ⟨_, ⟨ξ₀, hξ₀, rfl⟩⟩
    have hlt_sup : lagrangianEnvelope f c Ξ lam i x (ξSample i k) - η <
        sSup ((fun ξ ↦ lagrangianInnerObj f c lam i x ξ (ξSample i k)) '' Ξ i) := by
      rw [← lagrangianEnvelope_def]; exact sub_lt_self _ hη
    obtain ⟨_, ⟨ξ, hξ_mem, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne_img hlt_sup
    exact ⟨ξ, hξ_mem, hlt⟩
  choose ξCand hCand_mem hCand_lt using hnear
  obtain ⟨hQ_mem, hQ_ge⟩ := uniformProbMeasure_mem_and_le_penalizedTransportObj (f := f) (c := c)
    (Ξ := Ξ) (ξSample := ξSample) (lam := lam) (i := i) (x := x) hK hlam hc_nonneg
    ξCand hCand_mem
  have hQ_le_sup : penalizedTransportObj f c ξSample lam i x
      (MeasureTheory.uniformProbMeasure ξCand) ≤
      sSup (penalizedTransportObj f c ξSample lam i x ''
        transportRegularMeasures f c Ξ ξSample i x) :=
    le_csSup hbdd_sup ⟨_, hQ_mem, rfl⟩
  have hsum_le : (K i : ℝ)⁻¹ * ∑ k : Fin (K i),
      (lagrangianEnvelope f c Ξ lam i x (ξSample i k) - η) ≤
      (K i : ℝ)⁻¹ * ∑ k : Fin (K i), lagrangianInnerObj f c lam i x (ξCand k) (ξSample i k) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ (hCand_lt k).le) (by positivity)
  have hK_ne : (K i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsplit : (K i : ℝ)⁻¹ * ∑ k : Fin (K i),
      (lagrangianEnvelope f c Ξ lam i x (ξSample i k) - η) =
      lagrangianAgentCost f c Ξ ξSample lam i x - η := by
    rw [lagrangianAgentCost_eq_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hK_ne]
  linarith [hsplit, hsum_le, hQ_ge, hQ_le_sup]

/-- **Exact attainment of the transport-penalized maximum**: when each sample `k` attains its inner
maximum on `Ξ i` at `ξStar k ∈ Ξ i`, the discrete probability measure
`uniformProbMeasure ξStar` attains the global maximum `lagrangianAgentCost` over
`transportRegularMeasures`. -/
theorem isGreatest_penalizedTransportObj_lagrangianAgentCost {N n m : ℕ} {K : Fin N → ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ} {i : Fin N} {x : JointDecision N n}
    (hK : 0 < K i) (hlam : 0 ≤ lam i)
    (hc_meas : Measurable (Function.uncurry c)) (hc_nonneg : ∀ ξ ζ, 0 ≤ c ξ ζ)
    {ξStar : Fin (K i) → UncertaintyVec m} (hStar_mem : ∀ k, ξStar k ∈ Ξ i)
    (hStar_max : ∀ k, IsMaxOn (fun ξ ↦ lagrangianInnerObj f c lam i x ξ (ξSample i k))
      (Ξ i) (ξStar k)) :
    MeasureTheory.uniformProbMeasure ξStar ∈ transportRegularMeasures f c Ξ ξSample i x ∧
      penalizedTransportObj f c ξSample lam i x (MeasureTheory.uniformProbMeasure ξStar) =
        lagrangianAgentCost f c Ξ ξSample lam i x ∧
      IsGreatest (penalizedTransportObj f c ξSample lam i x ''
          transportRegularMeasures f c Ξ ξSample i x)
        (lagrangianAgentCost f c Ξ ξSample lam i x) := by
  have hbdd : ∀ k : Fin (K i),
      BddAbove ((fun ξ ↦ lagrangianInnerObj f c lam i x ξ (ξSample i k)) '' Ξ i) := fun k ↦
    ⟨lagrangianInnerObj f c lam i x (ξStar k) (ξSample i k),
      fun _ ⟨ξ, hξ, hξr⟩ ↦ hξr ▸ isMaxOn_iff.mp (hStar_max k) ξ hξ⟩
  obtain ⟨hmem, hge⟩ := uniformProbMeasure_mem_and_le_penalizedTransportObj (f := f) (c := c)
    (Ξ := Ξ) (ξSample := ξSample) (lam := lam) (i := i) (x := x) hK hlam hc_nonneg
    ξStar hStar_mem
  have hle := le_lagrangianAgentCost_of_probMeasure hK hlam hc_meas hc_nonneg hbdd hmem
  have hsum_eq : (K i : ℝ)⁻¹ * ∑ k : Fin (K i),
      lagrangianInnerObj f c lam i x (ξStar k) (ξSample i k) =
      lagrangianAgentCost f c Ξ ξSample lam i x := by
    rw [lagrangianAgentCost_eq_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦
      (lagrangianEnvelope_eq_of_isMaxOn (hStar_mem k) (hStar_max k)).symm
  have heq : penalizedTransportObj f c ξSample lam i x (MeasureTheory.uniformProbMeasure ξStar) =
      lagrangianAgentCost f c Ξ ξSample lam i x :=
    le_antisymm hle (hsum_eq ▸ hge)
  refine ⟨hmem, heq, ⟨⟨_, hmem, heq⟩, fun _ ⟨Q, hQ, hQr⟩ ↦ ?_⟩⟩
  exact hQr ▸ le_lagrangianAgentCost_of_probMeasure hK hlam hc_meas hc_nonneg hbdd hQ

/-- **Specialization of the Lagrangian reformulation to $p = 1$**: at exponent `p = 1`, the
supremum of `penalizedWassersteinObj` over `wassersteinRegularMeasures` equals
`lagrangianAgentCost`. -/
theorem sSup_penalizedWassersteinObj_one_eq_lagrangianAgentCost {N n m : ℕ} {K : Fin N → ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ} {i : Fin N} {x : JointDecision N n}
    (hK : 0 < K i) (hξ_ne : (Ξ i).Nonempty) (hlam : 0 ≤ lam i)
    (hc_meas : Measurable (Function.uncurry c)) (hc_nonneg : ∀ ξ ζ, 0 ≤ c ξ ζ)
    (hbdd : ∀ k : Fin (K i),
      BddAbove ((fun ξ ↦ lagrangianInnerObj f c lam i x ξ (ξSample i k)) '' Ξ i)) :
    sSup (penalizedWassersteinObj f c 1 ξSample lam i x ''
        wassersteinRegularMeasures f c 1 Ξ ξSample i x) =
      lagrangianAgentCost f c Ξ ξSample lam i x := by
  have himg : penalizedWassersteinObj f c 1 ξSample lam i x ''
      wassersteinRegularMeasures f c 1 Ξ ξSample i x =
      penalizedTransportObj f c ξSample lam i x ''
        transportRegularMeasures f c Ξ ξSample i x := by
    rw [wassersteinRegularMeasures_one]
    ext y; simp only [Set.mem_image, penalizedWassersteinObj_one]
  rw [himg]
  exact sSup_penalizedTransportObj_eq_lagrangianAgentCost hK hξ_ne hlam hc_meas hc_nonneg hbdd

/-- Distributionally robust Nash equilibrium of the finite-sum Lagrangian relaxation game $(G_L)$
with penalty parameter vector `lam : Fin N → ℝ`, defined directly via
`GameTheory.IsCostNashEquilibriumOn` on `lagrangianAgentCost`. -/
def IsLagrangianDRNE {N n m : ℕ} {K : Fin N → ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (xStar : JointDecision N n) : Prop :=
  GameTheory.IsCostNashEquilibriumOn X
    (fun i x ↦ lagrangianAgentCost f c Ξ ξSample lam i (WithLp.toLp 2 x))
    (WithLp.ofLp xStar)

/-- Definitional unfolding of `IsLagrangianDRNE`. -/
theorem isLagrangianDRNE_def {N n m : ℕ} {K : Fin N → ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (xStar : JointDecision N n) :
    IsLagrangianDRNE X f c Ξ ξSample lam xStar =
      GameTheory.IsCostNashEquilibriumOn X
        (fun i x ↦ lagrangianAgentCost f c Ξ ξSample lam i (WithLp.toLp 2 x))
        (WithLp.ofLp xStar) := rfl

@[simp, grind =]
theorem isLagrangianDRNE_iff {N n m : ℕ} {K : Fin N → ℕ} {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ} {xStar : JointDecision N n} :
    IsLagrangianDRNE X f c Ξ ξSample lam xStar ↔
      xStar ∈ jointStrategySet X ∧
        ∀ i : Fin N, ∀ x_i ∈ X i,
          lagrangianAgentCost f c Ξ ξSample lam i xStar ≤
            lagrangianAgentCost f c Ξ ξSample lam i (updateDecision xStar i x_i) := by
  rw [isLagrangianDRNE_def, GameTheory.isCostNashEquilibriumOn_iff, mem_jointStrategySet_iff]
  rfl

/-- Nash equilibrium of the measure-level transport-penalized game: `xStar ∈ jointStrategySet X`
and no player can reduce `⨆ Q ∈ transportRegularMeasures, penalizedTransportObj Q` in `EReal`. -/
def IsPenalizedTransportNE {N n m : ℕ} {K : Fin N → ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (xStar : JointDecision N n) : Prop :=
  xStar ∈ jointStrategySet X ∧
    ∀ i : Fin N, ∀ x_i ∈ X i,
      (⨆ Q ∈ transportRegularMeasures f c Ξ ξSample i xStar,
        ((penalizedTransportObj f c ξSample lam i xStar Q : ℝ) : EReal)) ≤
      (⨆ Q ∈ transportRegularMeasures f c Ξ ξSample i (updateDecision xStar i x_i),
        ((penalizedTransportObj f c ξSample lam i (updateDecision xStar i x_i) Q : ℝ) : EReal))

/-- Definitional unfolding of `IsPenalizedTransportNE`. -/
theorem isPenalizedTransportNE_def {N n m : ℕ} {K : Fin N → ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (xStar : JointDecision N n) :
    IsPenalizedTransportNE X f c Ξ ξSample lam xStar = (xStar ∈ jointStrategySet X ∧
      ∀ i : Fin N, ∀ x_i ∈ X i,
        (⨆ Q ∈ transportRegularMeasures f c Ξ ξSample i xStar,
          ((penalizedTransportObj f c ξSample lam i xStar Q : ℝ) : EReal)) ≤
        (⨆ Q ∈ transportRegularMeasures f c Ξ ξSample i (updateDecision xStar i x_i),
          ((penalizedTransportObj f c ξSample lam i (updateDecision xStar i x_i) Q : ℝ) :
            EReal))) := rfl

@[simp, grind =]
theorem isPenalizedTransportNE_iff {N n m : ℕ} {K : Fin N → ℕ} {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ} {xStar : JointDecision N n} :
    IsPenalizedTransportNE X f c Ξ ξSample lam xStar ↔ xStar ∈ jointStrategySet X ∧
      ∀ i : Fin N, ∀ x_i ∈ X i,
        (⨆ Q ∈ transportRegularMeasures f c Ξ ξSample i xStar,
          ((penalizedTransportObj f c ξSample lam i xStar Q : ℝ) : EReal)) ≤
        (⨆ Q ∈ transportRegularMeasures f c Ξ ξSample i (updateDecision xStar i x_i),
          ((penalizedTransportObj f c ξSample lam i (updateDecision xStar i x_i) Q : ℝ) :
            EReal)) := Iff.rfl

/-- Nash equilibrium of the measure-level $p$-Wasserstein penalized game $(G_L)$. -/
def IsPenalizedWassersteinNE {N n m : ℕ} {K : Fin N → ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (p : ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (xStar : JointDecision N n) : Prop :=
  xStar ∈ jointStrategySet X ∧ ∀ i : Fin N, ∀ x_i ∈ X i,
    (⨆ Q ∈ wassersteinRegularMeasures f c p Ξ ξSample i xStar,
      ((penalizedWassersteinObj f c p ξSample lam i xStar Q : ℝ) : EReal)) ≤
    (⨆ Q ∈ wassersteinRegularMeasures f c p Ξ ξSample i (updateDecision xStar i x_i),
      ((penalizedWassersteinObj f c p ξSample lam i (updateDecision xStar i x_i) Q : ℝ) : EReal))

/-- Definitional unfolding of `IsPenalizedWassersteinNE`. -/
theorem isPenalizedWassersteinNE_def {N n m : ℕ} {K : Fin N → ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (p : ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (xStar : JointDecision N n) :
    IsPenalizedWassersteinNE X f c p Ξ ξSample lam xStar = (xStar ∈ jointStrategySet X ∧
      ∀ i : Fin N, ∀ x_i ∈ X i,
        (⨆ Q ∈ wassersteinRegularMeasures f c p Ξ ξSample i xStar,
          ((penalizedWassersteinObj f c p ξSample lam i xStar Q : ℝ) : EReal)) ≤
        (⨆ Q ∈ wassersteinRegularMeasures f c p Ξ ξSample i (updateDecision xStar i x_i),
          ((penalizedWassersteinObj f c p ξSample lam i (updateDecision xStar i x_i) Q : ℝ) :
            EReal))) := rfl

@[simp, grind =]
theorem isPenalizedWassersteinNE_iff {N n m : ℕ} {K : Fin N → ℕ} {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {p : ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ} {xStar : JointDecision N n} :
    IsPenalizedWassersteinNE X f c p Ξ ξSample lam xStar ↔ xStar ∈ jointStrategySet X ∧
      ∀ i : Fin N, ∀ x_i ∈ X i,
        (⨆ Q ∈ wassersteinRegularMeasures f c p Ξ ξSample i xStar,
          ((penalizedWassersteinObj f c p ξSample lam i xStar Q : ℝ) : EReal)) ≤
        (⨆ Q ∈ wassersteinRegularMeasures f c p Ξ ξSample i (updateDecision xStar i x_i),
          ((penalizedWassersteinObj f c p ξSample lam i (updateDecision xStar i x_i) Q : ℝ) :
            EReal)) := Iff.rfl

/-- Coercion bridge between `⨆ a ∈ s, (g a : EReal)` and `((sSup (g '' s) : ℝ) : EReal)` on a
nonempty bounded-above domain. -/
theorem iSup_coe_eq_coe_sSup {α : Type*} {s : Set α} {g : α → ℝ}
    (hne : s.Nonempty) (hbdd : BddAbove (g '' s)) :
    (⨆ a ∈ s, ((g a : ℝ) : EReal)) = ((sSup (g '' s) : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun a ha ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨a, ha, rfl⟩)) ?_
  obtain ⟨a₀, ha₀⟩ := hne
  have hle : ∀ r ∈ g '' s, (r : EReal) ≤ ⨆ a ∈ s, ((g a : ℝ) : EReal) := fun _ ⟨a, ha, hr⟩ ↦
    hr ▸ le_iSup₂ (f := fun a (_ : a ∈ s) ↦ ((g a : ℝ) : EReal)) a ha
  by_cases htop : (⨆ a ∈ s, ((g a : ℝ) : EReal)) = ⊤
  · rw [htop]; exact le_top
  · have hbot : (⨆ a ∈ s, ((g a : ℝ) : EReal)) ≠ ⊥ := fun hb ↦
      EReal.coe_ne_bot _ (le_bot_iff.mp
        (hb ▸ le_iSup₂ (f := fun a (_ : a ∈ s) ↦ ((g a : ℝ) : EReal)) a₀ ha₀))
    lift (⨆ a ∈ s, ((g a : ℝ) : EReal)) to ℝ using ⟨htop, hbot⟩ with u hu
    rw [EReal.coe_le_coe_iff]
    exact csSup_le ⟨_, ⟨a₀, ha₀, rfl⟩⟩ fun r hr ↦ EReal.coe_le_coe_iff.mp (hu ▸ hle r hr)

/-- **Game-level Nash equilibrium equivalence**: under the hypotheses of the transport-cost
Lagrangian reformulation, `IsPenalizedTransportNE` (and `IsPenalizedWassersteinNE` at `p = 1`) is
equivalent to `IsLagrangianDRNE`. -/
theorem isPenalizedTransportNE_iff_isLagrangianDRNE {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)} {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ} {xStar : JointDecision N n}
    (hK : ∀ i, 0 < K i) (hξ_ne : ∀ i, (Ξ i).Nonempty) (hlam : ∀ i, 0 ≤ lam i)
    (hc_meas : Measurable (Function.uncurry c)) (hc_nonneg : ∀ ξ ζ, 0 ≤ c ξ ζ)
    (hbdd : ∀ i, ∀ x_i ∈ X i, ∀ k : Fin (K i),
      BddAbove ((fun ξ ↦ lagrangianInnerObj f c lam i
        (updateDecision xStar i x_i) ξ (ξSample i k)) '' Ξ i)) :
    IsPenalizedTransportNE X f c Ξ ξSample lam xStar ↔
      IsLagrangianDRNE X f c Ξ ξSample lam xStar := by
  rw [isPenalizedTransportNE_iff, isLagrangianDRNE_iff]
  refine and_congr_right fun hxStar ↦ forall_congr' fun i ↦ forall₂_congr fun x_i hxi ↦ ?_
  have heq_for : ∀ y_i ∈ X i,
      (⨆ Q ∈ transportRegularMeasures f c Ξ ξSample i (updateDecision xStar i y_i),
        ((penalizedTransportObj f c ξSample lam i (updateDecision xStar i y_i) Q : ℝ) : EReal)) =
      ((lagrangianAgentCost f c Ξ ξSample lam i (updateDecision xStar i y_i) : ℝ) : EReal) := by
    intro y_i hyi
    obtain ⟨ξ₀, hξ₀⟩ := hξ_ne i
    have hne_reg : (transportRegularMeasures f c Ξ ξSample i
        (updateDecision xStar i y_i)).Nonempty :=
      ⟨_, (uniformProbMeasure_mem_and_le_penalizedTransportObj (hK i) (hlam i) hc_nonneg
        (fun _ ↦ ξ₀) (fun _ ↦ hξ₀)).1⟩
    have hbdd_reg : BddAbove (penalizedTransportObj f c ξSample lam i (updateDecision xStar i y_i)
        '' transportRegularMeasures f c Ξ ξSample i (updateDecision xStar i y_i)) :=
      ⟨lagrangianAgentCost f c Ξ ξSample lam i (updateDecision xStar i y_i),
        fun _ ⟨_, hQ, hQr⟩ ↦ hQr ▸ le_lagrangianAgentCost_of_probMeasure (hK i) (hlam i)
          hc_meas hc_nonneg (hbdd i y_i hyi) hQ⟩
    rw [iSup_coe_eq_coe_sSup hne_reg hbdd_reg,
      sSup_penalizedTransportObj_eq_lagrangianAgentCost (hK i) (hξ_ne i) (hlam i) hc_meas
        hc_nonneg (hbdd i y_i hyi)]
  have heq_star : (⨆ Q ∈ transportRegularMeasures f c Ξ ξSample i xStar,
      ((penalizedTransportObj f c ξSample lam i xStar Q : ℝ) : EReal)) =
      ((lagrangianAgentCost f c Ξ ξSample lam i xStar : ℝ) : EReal) := by
    simpa only [updateDecision_eq_self] using
      heq_for (xStar i) (mem_jointStrategySet_iff.mp hxStar i)
  rw [heq_star, heq_for x_i hxi, EReal.coe_le_coe_iff]

/-- At `p = 1`, `IsPenalizedWassersteinNE` is equivalent to `IsPenalizedTransportNE`. -/
@[grind =]
theorem isPenalizedWassersteinNE_one_iff {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)} {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ} {xStar : JointDecision N n} :
    IsPenalizedWassersteinNE X f c 1 Ξ ξSample lam xStar ↔
      IsPenalizedTransportNE X f c Ξ ξSample lam xStar := by
  simp only [isPenalizedWassersteinNE_iff, isPenalizedTransportNE_iff,
    wassersteinRegularMeasures_one, penalizedWassersteinObj_one]

/-- Connection between `dualSaddleObj` and `lagrangianAgentCost` for the $\ell^1$ norm ground cost
`c ξ ζ = ∑ j : Fin m, |ξ j - ζ j|`. -/
theorem dualSaddleObj_eq_add_lagrangianAgentCost {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (ε lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) :
    dualSaddleObj f Ξ ξSample ε i x (lam i) =
      lam i * ε i +
        lagrangianAgentCost f (fun u v ↦ ∑ j : Fin m, |u j - v j|) Ξ ξSample lam i x := by
  rw [dualSaddleObj_def, lagrangianAgentCost_eq_sum]; rfl

/-- **Dual-parameter consistency of Lagrangian DRNE**: if `(xTilde, lamTilde)` is an
`IsDualSaddleNE` of the $\ell^1$ 1-Wasserstein dual reformulation and for every unilateral deviation
`x_i ∈ X i` the inner envelope at `lamTilde i` remains bounded above, then `xTilde` is an
`IsLagrangianDRNE` of $(G_L)$ at penalty vector `lam = lamTilde` with $\ell^1$ ground cost. -/
theorem isLagrangianDRNE_of_isDualSaddleNE {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)} {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {ε : Fin N → ℝ} {xTilde : JointDecision N n} {lamTilde : Fin N → ℝ}
    (hDual : IsDualSaddleNE X f Ξ ξSample ε xTilde lamTilde)
    (hbdd_dev : ∀ i, ∀ x_i ∈ X i, ∀ k : Fin (K i),
      BddAbove ((fun ξ ↦ f i (updateDecision xTilde i x_i) ξ -
        lamTilde i * ∑ j : Fin m, |ξ j - ξSample i k j|) '' Ξ i)) :
    IsLagrangianDRNE X f (fun u v ↦ ∑ j : Fin m, |u j - v j|) Ξ ξSample lamTilde xTilde := by
  rw [isDualSaddleNE_iff] at hDual
  rcases hDual with ⟨hxTilde, hlam0, _, hmin⟩
  rw [isLagrangianDRNE_iff]
  refine ⟨hxTilde, fun i x_i hxi ↦ ?_⟩
  have hineq := hmin i x_i hxi (lamTilde i) (hlam0 i) (hbdd_dev i x_i hxi)
  rw [dualSaddleObj_eq_add_lagrangianAgentCost,
    dualSaddleObj_eq_add_lagrangianAgentCost] at hineq
  linarith

/-- **Exact coincidence under uniqueness**: when `(xTilde, lamTilde)` is an `IsDualSaddleNE` and
`IsLagrangianDRNE` of $(G_L)$ with $\ell^1$ ground cost at penalty parameter `lamTilde` is unique,
any `IsLagrangianDRNE` `xStar` coincides with `xTilde` and is a distributionally robust Nash
equilibrium (`IsWassersteinDRNE`) of $(G)$ for the $\ell^1$ 1-Wasserstein ambiguity ball. -/
theorem eq_and_isWassersteinDRNE_of_isDualSaddleNE_of_unique {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)} {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {ε : Fin N → ℝ} {xTilde xStar : JointDecision N n} {lamTilde : Fin N → ℝ}
    (hK : ∀ i, 0 < K i) (hξ : ∀ i k, ξSample i k ∈ Ξ i) (hε : ∀ i, 0 < ε i)
    (hf_int : ∀ i, ∀ x_i ∈ X i, ∀ Q ∈ wassersteinAmbiguitySet
      (fun u v ↦ ∑ j : Fin m, |u j - v j|) 1 (Ξ i) (empiricalDist ξSample i) (ε i),
      Integrable (f i (updateDecision xTilde i x_i)) Q)
    (hDual : IsDualSaddleNE X f Ξ ξSample ε xTilde lamTilde)
    (hbdd_dev : ∀ i, ∀ x_i ∈ X i, ∀ k : Fin (K i),
      BddAbove ((fun ξ ↦ f i (updateDecision xTilde i x_i) ξ -
        lamTilde i * ∑ j : Fin m, |ξ j - ξSample i k j|) '' Ξ i))
    (hStar : IsLagrangianDRNE X f (fun u v ↦ ∑ j : Fin m, |u j - v j|) Ξ ξSample lamTilde xStar)
    (huniq : ∀ y₁ y₂, IsLagrangianDRNE X f (fun u v ↦ ∑ j : Fin m, |u j - v j|) Ξ ξSample lamTilde
        y₁ →
      IsLagrangianDRNE X f (fun u v ↦ ∑ j : Fin m, |u j - v j|) Ξ ξSample lamTilde y₂ → y₁ = y₂) :
    xStar = xTilde ∧
      IsWassersteinDRNE X f
        (fun i ↦ wassersteinAmbiguitySet (fun u v ↦ ∑ j : Fin m, |u j - v j|) 1 (Ξ i)
          (empiricalDist ξSample i) (ε i)) xStar := by
  have hTilde_lag := isLagrangianDRNE_of_isDualSaddleNE hDual hbdd_dev
  have heq : xStar = xTilde := huniq xStar xTilde hStar hTilde_lag
  exact ⟨heq, heq ▸ isWassersteinDRNE_of_isDualSaddleNE hK hξ hε hf_int hDual⟩

end Papers.arxiv_2511_14048

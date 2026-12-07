module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canchen Jiang, Ariel Liebman, Bo Jie, Hao
   Wang, "Dynamic Rolling Horizon Optimization for Network-Constrained V2X Value Stacking of
   Electric Vehicles Under Uncertainties", arXiv:2502.09290, https://arxiv.org/abs/2502.09290,
   DOI: https://doi.org/10.1016/j.renene.2025.122668. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09290.EvaluationAndBaselines

/-!
# Section 6 Market Tariff Scenarios and Strict V2X Separation Witnesses

Lean 4 formalization of the Section 6 market tariff profiles (Australian NEM TOU and TPT, US
NYISO / ISO-NE three-tier TOU), the concrete `I = 6, N = 300, H = 24` residential community
parameter instantiation and feasibility witness (`main.tex`,
Section 6, lines 552, 572, 576, 629), V2B priority dominance over the Without-V2B ablation
baseline (Sections 5.1, 6.1, 6.3, 6.5), and concrete network-constrained (`I = 2, N = 1, H = 2`)
witnesses proving that coupled V2X value stacking strictly outperforms every feasible trajectory of
all eight nonempty baseline models under both TOU and TPT pricing
(`v2x_strictly_beats_baselines_TOU_witness`, `v2x_strictly_beats_baselines_TPT_witness`) for
Canchen Jiang, Ariel Liebman, Bo Jie, and Hao Wang, *Dynamic Rolling Horizon Optimization for
Network-Constrained V2X Value Stacking of Electric Vehicles Under Uncertainties*
(`arXiv:2502.09290v2`).

## Main declarations

- **Section 6 market tariffs and community parameter instantiation**:
  `Papers.arxiv_2502_09290.nemTOUPrice`, `Papers.arxiv_2502_09290.nemTOUPrice_bounds`,
  `Papers.arxiv_2502_09290.nemTPTEnergyPrice`, `Papers.arxiv_2502_09290.nemTPTPeakPrice`,
  `Papers.arxiv_2502_09290.usIsoTOUPrice`, `Papers.arxiv_2502_09290.usIsoTOUPrice_bounds`,
  `Papers.arxiv_2502_09290.sec6CommunityParams`,
  `Papers.arxiv_2502_09290.isPhysical_sec6CommunityParams`,
  `Papers.arxiv_2502_09290.isPhysical_sec6CommunityParams_markets`,
  `Papers.arxiv_2502_09290.exists_communityFeasible_sec6CommunityParams`.
- **V2B priority dominance over Without-V2B**:
  `Papers.arxiv_2502_09290.v2bShiftFromWithoutV2B`,
  `Papers.arxiv_2502_09290.v2x_dominates_withoutV2B_TOU`,
  `Papers.arxiv_2502_09290.v2x_dominates_withoutV2B_TPT`.
- **Strict baseline-separation witnesses under TOU and TPT**:
  `Papers.arxiv_2502_09290.v2x_strictly_beats_baselines_TOU_witness`,
  `Papers.arxiv_2502_09290.v2x_strictly_beats_baselines_TPT_witness`, proving that there exist
  physical parameters with Mid-Market Rate local pricing under which all eight baseline feasible
  sets (`ChargeOnly`, `WithoutV2G`, `WithoutET`, `WithoutV2B`, `V2BAlone`, `V2BAloneNetwork`,
  `V2GAlone`, `ETAlone`) are nonempty and coupled V2X value stacking strictly beats every feasible
  baseline trajectory.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09290v2`), Section 5.1
(lines 523–530) and Section 6 (lines 552, 572, 576, 590, 613–615, 629, 748–768, 886).
-/

@[expose] public section

namespace Papers.arxiv_2502_09290

/-! ### Section 6 market tariff scenarios and community parameter instantiation -/

section MarketTariffs

/-- 24-hour NEM TOU retail tariff profile (Section 6, lines 572, 629): peak AU\$ `0.32` on 0-based
slots `14..20` (`15..21` 1-based) and off-peak AU\$ `0.20` otherwise. -/
def nemTOUPrice (t : Fin 24) : ℝ :=
  if 14 ≤ t.val ∧ t.val ≤ 20 then 0.32 else 0.20

lemma nemTOUPrice_def (t : Fin 24) :
    nemTOUPrice t = if 14 ≤ t.val ∧ t.val ≤ 20 then 0.32 else 0.20 := rfl

@[simp, grind =]
lemma nemTOUPrice_apply (t : Fin 24) :
    nemTOUPrice t = if 14 ≤ t.val ∧ t.val ≤ 20 then 0.32 else 0.20 := rfl

/-- Nonnegativity and bounds `[0.20, 0.32]` for `nemTOUPrice`. -/
theorem nemTOUPrice_bounds (t : Fin 24) :
    0 ≤ nemTOUPrice t ∧ 0.20 ≤ nemTOUPrice t ∧ nemTOUPrice t ≤ 0.32 := by
  rw [nemTOUPrice_apply]; split_ifs <;> norm_num

/-- NEM TPT volumetric energy price AU\$ `0.20` (Section 6, line 572). -/
def nemTPTEnergyPrice : ℝ := 0.20

lemma nemTPTEnergyPrice_def : nemTPTEnergyPrice = 0.20 := rfl

@[simp, grind =]
lemma nemTPTEnergyPrice_eq : nemTPTEnergyPrice = 0.20 := rfl

/-- NEM TPT peak demand price AU\$ `0.80` (Section 6, line 572). -/
def nemTPTPeakPrice : ℝ := 0.80

lemma nemTPTPeakPrice_def : nemTPTPeakPrice = 0.80 := rfl

@[simp, grind =]
lemma nemTPTPeakPrice_eq : nemTPTPeakPrice = 0.80 := rfl

/-- 24-hour NYISO / ISO-NE three-tier TOU tariff profile (Section 6, line 572): peak US\$ `0.32`
on slots `14..20`, shoulder US\$ `0.11` on `7..13` and `21`, and off-peak US\$ `0.02` elsewhere. -/
def usIsoTOUPrice (t : Fin 24) : ℝ :=
  if 14 ≤ t.val ∧ t.val ≤ 20 then 0.32
  else if (7 ≤ t.val ∧ t.val ≤ 13) ∨ t.val = 21 then 0.11 else 0.02

lemma usIsoTOUPrice_def (t : Fin 24) :
    usIsoTOUPrice t = if 14 ≤ t.val ∧ t.val ≤ 20 then 0.32
      else if (7 ≤ t.val ∧ t.val ≤ 13) ∨ t.val = 21 then 0.11 else 0.02 := rfl

@[simp, grind =]
lemma usIsoTOUPrice_apply (t : Fin 24) :
    usIsoTOUPrice t = if 14 ≤ t.val ∧ t.val ≤ 20 then 0.32
      else if (7 ≤ t.val ∧ t.val ≤ 13) ∨ t.val = 21 then 0.11 else 0.02 := rfl

/-- Nonnegativity and bounds `[0.02, 0.32]` for `usIsoTOUPrice`. -/
theorem usIsoTOUPrice_bounds (t : Fin 24) :
    0 ≤ usIsoTOUPrice t ∧ 0.02 ≤ usIsoTOUPrice t ∧ usIsoTOUPrice t ≤ 0.32 := by
  rw [usIsoTOUPrice_apply]; split_ifs <;> norm_num

/-- Concrete Section 6 residential community parameter profile (`I = 6` communities, `N = 300` EVs
partitioned as `50` EVs per EVPL, `H = 24` hourly slots, `50` kWh battery capacity, `25` kWh
initial SOC, HVAC `C = 3.3`, `R = 1.35`, `T_{\mathrm{Pref}} = 25`°C, and NEM TPT rates)
parameterized by the retail TOU profile `tou`. -/
def sec6CommunityParams (tou : Fin 24 → ℝ) : CommunityParams 6 300 24 where
  dt := 1; evGroup u := ⟨u.val / 50, by omega⟩
  arrivalSlot _ := ⟨17, by decide⟩; departureSlot _ := ⟨23, by decide⟩
  initSoc _ := 25; desSoc _ := 45; minSoc _ := 5; maxSoc _ := 50
  maxCharge _ := 10; maxDischarge _ := 10; chargeEff _ := 0.95; dischargeEff _ := 0.95
  alphaB := 0.01; bdLoad _ _ := 10; outTemp _ _ := 28; initTemp _ := 25; prefTemp _ := 25
  capAC _ := 3.3; resAC _ := 1.35; modeAC _ := 1; minAC _ := 0; maxAC _ := 5; betaAC _ := 1
  minTemp _ := 20; maxTemp _ := 28; maxRenew _ _ := 5; maxGrid _ := 200
  touPrice := tou; tptEnergyPrice := nemTPTEnergyPrice; tptPeakPrice := nemTPTPeakPrice

lemma sec6CommunityParams_def (tou : Fin 24 → ℝ) : sec6CommunityParams tou =
    { dt := 1, evGroup := fun u ↦ ⟨u.val / 50, by omega⟩,
      arrivalSlot := fun _ ↦ ⟨17, by decide⟩, departureSlot := fun _ ↦ ⟨23, by decide⟩,
      initSoc := fun _ ↦ 25, desSoc := fun _ ↦ 45, minSoc := fun _ ↦ 5, maxSoc := fun _ ↦ 50,
      maxCharge := fun _ ↦ 10, maxDischarge := fun _ ↦ 10, chargeEff := fun _ ↦ 0.95,
      dischargeEff := fun _ ↦ 0.95, alphaB := 0.01, bdLoad := fun _ _ ↦ 10,
      outTemp := fun _ _ ↦ 28, initTemp := fun _ ↦ 25, prefTemp := fun _ ↦ 25,
      capAC := fun _ ↦ 3.3, resAC := fun _ ↦ 1.35, modeAC := fun _ ↦ 1, minAC := fun _ ↦ 0,
      maxAC := fun _ ↦ 5, betaAC := fun _ ↦ 1, minTemp := fun _ ↦ 20, maxTemp := fun _ ↦ 28,
      maxRenew := fun _ _ ↦ 5, maxGrid := fun _ ↦ 200, touPrice := tou,
      tptEnergyPrice := nemTPTEnergyPrice, tptPeakPrice := nemTPTPeakPrice } := rfl

@[simp, grind =]
lemma sec6CommunityParams_touPrice (tou : Fin 24 → ℝ) (t : Fin 24) :
    (sec6CommunityParams tou).touPrice t = tou t := rfl

/-- Physical admissibility of `sec6CommunityParams tou` for any nonnegative TOU tariff profile,
showing also that every community EVPL is nonempty. -/
theorem isPhysical_sec6CommunityParams {tou : Fin 24 → ℝ} (htou : ∀ t : Fin 24, 0 ≤ tou t) :
    IsPhysicalCommunityParams (sec6CommunityParams tou) ∧
      ∀ i : Fin 6, ∃ u : Fin 300, u ∈ evSet (sec6CommunityParams tou) i := by
  refine ⟨?_, fun i ↦ ⟨⟨50 * i.val, by omega⟩, ?_⟩⟩
  · rw [isPhysicalCommunityParams_iff]
    refine ⟨by norm_num [sec6CommunityParams_def], by norm_num [sec6CommunityParams_def],
      fun _ ↦ by norm_num [sec6CommunityParams_def], fun _ ↦ ?_,
      by norm_num [sec6CommunityParams_def], by norm_num [sec6CommunityParams_def], htou⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩ <;> norm_num [sec6CommunityParams_def]
  · rw [mem_evSet_iff]; ext; change (50 * i.val) / 50 = i.val; omega

/-- Physical admissibility for the Section 6 NEM TOU/TPT and NYISO/ISO-NE TOU scenarios. -/
theorem isPhysical_sec6CommunityParams_markets :
    IsPhysicalCommunityParams (sec6CommunityParams nemTOUPrice) ∧
      IsPhysicalCommunityParams (sec6CommunityParams usIsoTOUPrice) :=
  ⟨(isPhysical_sec6CommunityParams fun t ↦ (nemTOUPrice_bounds t).1).1,
   (isPhysical_sec6CommunityParams fun t ↦ (usIsoTOUPrice_bounds t).1).1⟩

/-- Full-scale (`I = 6, N = 300, H = 24`) operational feasibility witness for
`sec6CommunityParams tou`, satisfying EV charging (`25` to `45` kWh over slots `17..23`),
building RC thermal dynamics (maintaining `25`°C against `28`°C outdoor temperature), PV local
consumption, and grid bounds. -/
theorem exists_communityFeasible_sec6CommunityParams (tou : Fin 24 → ℝ) :
    ∃ V : CommunityVars 6 300 24, IsCommunityFeasible (sec6CommunityParams tou) V := by
  let P := sec6CommunityParams tou
  let c : ℝ := 20 / (7 * 0.95)
  let pEVc : Fin 300 → Fin 24 → ℝ := fun _ t ↦ if 17 ≤ t.val ∧ t.val ≤ 23 then c else 0
  let bEV : Fin 300 → Fin 24 → ℝ := fun _ t ↦
    if t.val < 17 then 25 else 25 + ((t.val - 16 : ℕ) : ℝ) * (0.95 * c)
  let pAC : Fin 6 → Fin 24 → ℝ := fun _ _ ↦ 3 / 1.35
  let pEVEx : Fin 6 → Fin 24 → ℝ := fun i t ↦ ∑ u ∈ evSet P i, -pEVc u t
  let V : CommunityVars 6 300 24 :=
    { pEVc := pEVc, pEVd := 0, bEV := bEV, xBin := 0, pEVEx := pEVEx, pAC := pAC,
      tInB := fun _ _ ↦ 25, pRenew := 0,
      pGrid := fun i t ↦ 10 + pAC i t - pEVEx i t,
      pRcEx := fun i t ↦ pEVEx i t - (10 + pAC i t) }
  refine ⟨V, ?_⟩
  have hcard : ∀ i : Fin 6, (evSet P i).card ≤ 50 := fun i ↦ by
    let f : Fin 50 → Fin 300 := fun k ↦ ⟨50 * i.val + k.val, by omega⟩
    have hsub : evSet P i ⊆ Finset.univ.image f := fun u hu ↦ by
      rw [mem_evSet_iff] at hu
      have hdiv : u.val / 50 = i.val := congrArg Fin.val hu
      refine Finset.mem_image.mpr ⟨⟨u.val % 50, Nat.mod_lt _ (by decide)⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp [f]; omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hpEVEx_bounds : ∀ i t, -50 * c ≤ pEVEx i t ∧ pEVEx i t ≤ 0 := fun i t ↦ by
    dsimp [pEVEx]
    have hle0 : ∑ u ∈ evSet P i, -pEVc u t ≤ 0 :=
      Finset.sum_nonpos fun u _ ↦ by dsimp [pEVc, c]; split_ifs <;> norm_num
    have hge : -50 * c ≤ ∑ u ∈ evSet P i, -pEVc u t := by
      have h1 : ∑ u ∈ evSet P i, (-c) ≤ ∑ u ∈ evSet P i, -pEVc u t :=
        Finset.sum_le_sum fun u _ ↦ by dsimp [pEVc, c]; split_ifs <;> linarith
      have h2 : ∑ u ∈ evSet P i, (-c) = -((evSet P i).card : ℝ) * c := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hc_nn : 0 ≤ c := by dsimp [c]; norm_num
      have hcard_r : ((evSet P i).card : ℝ) ≤ 50 := by exact_mod_cast hcard i
      nlinarith
    exact ⟨hge, hle0⟩
  rw [isCommunityFeasible_iff]
  refine ⟨fun u t hp ↦ ?_, fun u ↦ ?_, fun u t ↦ ?_, fun u t ↦ ?_, fun u t ↦ ?_,
    fun _ _ ↦ Optimization.isBinary_zero, fun u t hnp ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
    fun i t ↦ ?_, fun _ _ ↦ by norm_num [P, sec6CommunityParams_def, V],
    fun _ _ ↦ by norm_num [P, sec6CommunityParams_def, V], fun i t ↦ ?_,
    fun i t ↦ ?_, fun i t ↦ ?_⟩
  · rw [isParked_iff] at hp
    have ht17 : 17 ≤ t.val := hp.1; have ht23 : t.val ≤ 23 := hp.2
    simp only [V, evSocPrev_apply, sec6CommunityParams_def]
    by_cases h17 : t = ⟨17, by decide⟩
    · subst h17; norm_num [bEV, pEVc, c]
    · have hgt17 : 17 < t.val := lt_of_le_of_ne ht17 (fun h ↦ h17 (Fin.ext h.symm))
      have hne0 : t.val ≠ 0 := by omega
      have hnot_lt : ¬ t.val < 17 := by omega
      have hprev_not_lt : ¬ t.val - 1 < 17 := by omega
      have hsub : ((t.val - 16 : ℕ) : ℝ) = ((t.val - 1 - 16 : ℕ) : ℝ) + 1 := by
        have : t.val - 16 = (t.val - 1 - 16) + 1 := by omega
        exact_mod_cast this
      simp only [h17, hne0, or_false, ↓reduceDIte, ↓reduceIte, bEV, hnot_lt, hprev_not_lt, pEVc,
        ht17, ht23, true_and, Pi.zero_apply]
      rw [hsub]; ring
  · dsimp [V, bEV, P, sec6CommunityParams_def, c]; norm_num
  · dsimp [V, bEV, P, sec6CommunityParams_def, c]
    split_ifs with hlt
    · norm_num
    · have hle : ((t.val - 16 : ℕ) : ℝ) ≤ 7 := by
        have : t.val - 16 ≤ 7 := by omega
        exact_mod_cast this
      have hge : (0 : ℝ) ≤ ((t.val - 16 : ℕ) : ℝ) := Nat.cast_nonneg _
      constructor <;> nlinarith
  · dsimp [V, pEVc, P, sec6CommunityParams_def, c]; split_ifs <;> norm_num
  · dsimp [V, P, sec6CommunityParams_def]; norm_num
  · rw [isParked_iff] at hnp
    simp only [sec6CommunityParams_def, Fin.le_def] at hnp
    dsimp [V, pEVc]; exact ⟨ite_eq_right hnp, rfl⟩
  · dsimp [V, pEVEx, P]; simp
  · rw [hvacRcStep_apply, Dynamics.rcStep_apply, tempPrev_apply]
    dsimp [V, pAC, P, sec6CommunityParams_def]; split_ifs <;> norm_num
  · dsimp [V, pAC, P, sec6CommunityParams_def]; norm_num
  · obtain ⟨hge, hle⟩ := hpEVEx_bounds i t
    dsimp [V, pAC, P, sec6CommunityParams_def, c] at *
    constructor <;> linarith
  · dsimp [V, pAC, P, sec6CommunityParams_def]; norm_num
  · dsimp [V, P, sec6CommunityParams_def]; ring

end MarketTariffs

/-! ### V2B priority dominance over the Without-V2B baseline -/

section WithoutV2BDominance

variable {I N H : ℕ}

/-- Slotwise scaling factor `α ∈ [0, 1]` that shrinks aggregate peer-to-peer energy trading volume
whenever prioritizing V2B reduces communities' residual surplus `max (pRcEx i t) 0` below the
Without-V2B peer-to-peer volume `∑ i, pETs i t`. -/
noncomputable def withoutV2BTradeScale (X : StackingVars I N H) (t : Fin H) : ℝ :=
  if ∑ i : Fin I, X.pETs i t = 0 then 0
  else min 1 ((∑ i : Fin I, min (max (X.comm.pRcEx i t) 0) (X.pETs i t)) /
    (∑ i : Fin I, X.pETs i t))

lemma withoutV2BTradeScale_def (X : StackingVars I N H) (t : Fin H) :
    withoutV2BTradeScale X t =
      if ∑ i : Fin I, X.pETs i t = 0 then 0
      else min 1 ((∑ i : Fin I, min (max (X.comm.pRcEx i t) 0) (X.pETs i t)) /
        (∑ i : Fin I, X.pETs i t)) := rfl

@[simp, grind =] lemma withoutV2BTradeScale_apply (X : StackingVars I N H) (t : Fin H) :
    withoutV2BTradeScale X t =
      if ∑ i : Fin I, X.pETs i t = 0 then 0
      else min 1 ((∑ i : Fin I, min (max (X.comm.pRcEx i t) 0) (X.pETs i t)) /
        (∑ i : Fin I, X.pETs i t)) := rfl

/-- Scaled local energy-trading sales under `v2bShiftFromWithoutV2B`. -/
noncomputable def withoutV2BScaledETs (X : StackingVars I N H) (i : Fin I) (t : Fin H) : ℝ :=
  if ∑ j : Fin I, min (max (X.comm.pRcEx j t) 0) (X.pETs j t) = 0 then 0
  else min (max (X.comm.pRcEx i t) 0) (X.pETs i t) *
    ((withoutV2BTradeScale X t * ∑ j : Fin I, X.pETs j t) /
      (∑ j : Fin I, min (max (X.comm.pRcEx j t) 0) (X.pETs j t)))

lemma withoutV2BScaledETs_def (X : StackingVars I N H) (i : Fin I) (t : Fin H) :
    withoutV2BScaledETs X i t =
      if ∑ j : Fin I, min (max (X.comm.pRcEx j t) 0) (X.pETs j t) = 0 then 0
      else min (max (X.comm.pRcEx i t) 0) (X.pETs i t) *
        ((withoutV2BTradeScale X t * ∑ j : Fin I, X.pETs j t) /
          (∑ j : Fin I, min (max (X.comm.pRcEx j t) 0) (X.pETs j t))) := rfl

/-- Scaled local energy-trading purchases under `v2bShiftFromWithoutV2B`. -/
noncomputable def withoutV2BScaledETb (X : StackingVars I N H) (i : Fin I) (t : Fin H) : ℝ :=
  withoutV2BTradeScale X t * X.pETb i t

lemma withoutV2BScaledETb_def (X : StackingVars I N H) (i : Fin I) (t : Fin H) :
    withoutV2BScaledETb X i t = withoutV2BTradeScale X t * X.pETb i t := rfl

/-- Canonical V2B-prioritized reallocation constructed from a `WithoutV2B` trajectory `X`:
behind-the-meter building deficit is served first from local EVPL surplus (`pV2B`), feasible
peer-to-peer energy trading is scaled proportionally across net-surplus/net-deficit communities so
market clearing holds, and any remaining community surplus is exported to `pV2G`. -/
noncomputable def v2bShiftFromWithoutV2B (S : StackingParams I N H)
    (X : StackingVars I N H) : StackingVars I N H where
  comm :=
    { X.comm with
      pGrid := fun i t ↦ max (-X.comm.pRcEx i t) 0 - withoutV2BScaledETb X i t }
  feeder := X.feeder
  pV2B := v2bPriorityTarget S X
  pV2G := fun i t ↦ max (X.comm.pRcEx i t) 0 - withoutV2BScaledETs X i t
  pETs := withoutV2BScaledETs X
  pETb := withoutV2BScaledETb X
  yBin := fun i t ↦ @ite ℝ (X.comm.pRcEx i t ≤ 0) (Classical.propDecidable _) 1 0

lemma v2bShiftFromWithoutV2B_def (S : StackingParams I N H) (X : StackingVars I N H) :
    v2bShiftFromWithoutV2B S X =
      { comm := { X.comm with
          pGrid := fun i t ↦ max (-X.comm.pRcEx i t) 0 - withoutV2BScaledETb X i t }
        feeder := X.feeder, pV2B := v2bPriorityTarget S X,
        pV2G := fun i t ↦ max (X.comm.pRcEx i t) 0 - withoutV2BScaledETs X i t,
        pETs := withoutV2BScaledETs X, pETb := withoutV2BScaledETb X,
        yBin := fun i t ↦ @ite ℝ (X.comm.pRcEx i t ≤ 0) (Classical.propDecidable _) 1 0 } := rfl

private noncomputable def withoutV2BNetShift (S : StackingParams I N H)
    (X : StackingVars I N H) (t : Fin H) : ℝ :=
  ∑ i : Fin I, min (max (X.comm.pEVEx i t) 0)
    (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) -
    (1 - withoutV2BTradeScale X t) * ∑ i : Fin I, X.pETs i t

private lemma withoutV2B_trade_props {S : StackingParams I N H} {X : StackingVars I N H}
    (hX : IsWithoutV2BFeasible S X) (t : Fin H) :
    0 ≤ withoutV2BTradeScale X t ∧ withoutV2BTradeScale X t ≤ 1 ∧
    (∑ i : Fin I, withoutV2BScaledETs X i t = ∑ i : Fin I, withoutV2BScaledETb X i t) ∧
    (∀ i : Fin I, 0 ≤ withoutV2BScaledETs X i t ∧
      withoutV2BScaledETs X i t ≤ min (max (X.comm.pRcEx i t) 0) (X.pETs i t) ∧
      0 ≤ withoutV2BScaledETb X i t ∧ withoutV2BScaledETb X i t ≤ X.pETb i t ∧
      withoutV2BScaledETb X i t ≤ max (-X.comm.pRcEx i t) 0 ∧
      max (X.comm.pRcEx i t) 0 - withoutV2BScaledETs X i t ≤ X.pV2G i t) ∧
    (∑ i : Fin I, (max (-X.comm.pRcEx i t) 0 - withoutV2BScaledETb X i t) =
      ∑ i : Fin I, X.comm.pGrid i t - withoutV2BNetShift S X t) ∧
    (∑ i : Fin I, (max (X.comm.pRcEx i t) 0 - withoutV2BScaledETs X i t) =
      ∑ i : Fin I, X.pV2G i t - withoutV2BNetShift S X t) ∧
    0 ≤ withoutV2BNetShift S X t := by
  let s : Fin I → ℝ := fun i ↦ min (max (X.comm.pRcEx i t) 0) (X.pETs i t)
  let S_et : ℝ := ∑ i : Fin I, X.pETs i t
  let S_s : ℝ := ∑ i : Fin I, s i
  let v : Fin I → ℝ := fun i ↦
    min (max (X.comm.pEVEx i t) 0) (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)
  have hets_nn : ∀ i, 0 ≤ X.pETs i t := fun i ↦ (hX.2.2.2.2.2.2.1 i t).1
  have hetb_nn : ∀ i, 0 ≤ X.pETb i t := fun i ↦ (hX.2.2.2.2.2.2.2.1 i t).1
  have hv2g_nn : ∀ i, 0 ≤ X.pV2G i t := fun i ↦ (hX.2.2.2.2.2.1 i t).1
  have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ le_min (le_max_right _ _) (hets_nn i)
  have hSet_nn : 0 ≤ S_et := Finset.sum_nonneg fun i _ ↦ hets_nn i
  have hSs_nn : 0 ≤ S_s := Finset.sum_nonneg fun i _ ↦ hs_nn i
  have hSs_le_Set : S_s ≤ S_et := Finset.sum_le_sum fun i _ ↦ min_le_right _ _
  have hbal : S_et = ∑ i : Fin I, X.pETb i t := by
    simpa [etMarketBalance_iff, S_et] using hX.2.2.2.2.2.2.2.2.1 t
  have hα_eq : withoutV2BTradeScale X t * S_et = S_s := by
    rw [withoutV2BTradeScale_apply]
    change (if S_et = 0 then 0 else min 1 (S_s / S_et)) * S_et = S_s
    by_cases h0 : S_et = 0
    · have hSs0 : S_s = 0 := le_antisymm (hSs_le_Set.trans h0.le) hSs_nn
      simp [h0, hSs0]
    · have hpos : 0 < S_et := lt_of_le_of_ne hSet_nn (Ne.symm h0)
      have hdiv_le : S_s / S_et ≤ 1 := (div_le_one hpos).mpr hSs_le_Set
      rw [ite_eq_right h0, min_eq_right hdiv_le, div_mul_cancel₀ _ h0]
  have hα_bounds : 0 ≤ withoutV2BTradeScale X t ∧ withoutV2BTradeScale X t ≤ 1 := by
    rw [withoutV2BTradeScale_apply]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_min zero_le_one (div_nonneg hSs_nn hSet_nn), min_le_left _ _⟩
  have hscaled_ets : ∀ i, withoutV2BScaledETs X i t = s i := fun i ↦ by
    dsimp [withoutV2BScaledETs]
    change (if S_s = 0 then 0 else s i * ((withoutV2BTradeScale X t * S_et) / S_s)) = s i
    by_cases h0 : S_s = 0
    · have hsi0 : s i = 0 := le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ hs_nn j) (Finset.mem_univ i)).trans h0.le) (hs_nn i)
      simp [h0, hsi0]
    · rw [ite_eq_right h0, hα_eq, div_self h0, mul_one]
  have hbal_scaled :
      ∑ i : Fin I, withoutV2BScaledETs X i t = ∑ i : Fin I, withoutV2BScaledETb X i t := by
    calc
      ∑ i : Fin I, withoutV2BScaledETs X i t = S_s := Finset.sum_congr rfl fun i _ ↦ hscaled_ets i
      _ = withoutV2BTradeScale X t * S_et := hα_eq.symm
      _ = withoutV2BTradeScale X t * ∑ i : Fin I, X.pETb i t := by rw [hbal]
      _ = ∑ i : Fin I, withoutV2BScaledETb X i t := by
        dsimp [withoutV2BScaledETb]; rw [Finset.mul_sum]
  have hpt : ∀ i : Fin I,
      max (-X.comm.pRcEx i t) 0 = X.comm.pGrid i t + X.pETb i t - v i ∧
      max (X.comm.pRcEx i t) 0 = X.pV2G i t + X.pETs i t - v i ∧
      X.pETb i t ≤ max (-X.comm.pRcEx i t) 0 ∧
      max (X.comm.pRcEx i t) 0 - s i ≤ X.pV2G i t ∧
      X.pETs i t - s i ≤ v i ∧ 0 ≤ v i := fun i ↦ by
    have hpv := hX.1.pv_balance i t; have hrc := hX.1.rc_export_eq i t
    have hcomp := hX.2.2.2.2.2.2.2.2.2.1 i t; have hsp := hX.2.2.2.2.2.2.2.2.2.2 i t
    have hgrid_nn := (hX.1.grid_bounds i t).1
    have hv2g_i := hv2g_nn i; have hets_i := hets_nn i; have hetb_i := hetb_nn i
    dsimp [s, v]
    rcases le_or_gt (X.comm.pEVEx i t) 0 with hle | hp
    · simp only [not_lt.mpr hle, ↓reduceIte] at hsp
      have hv2g0 : X.pV2G i t = 0 := by linarith [hsp.1]
      have hets0 : X.pETs i t = 0 := by linarith [hsp.1]
      have hrc_le : X.comm.pRcEx i t ≤ 0 := by linarith
      rw [max_eq_right hle, min_eq_left hpv, max_eq_right hrc_le,
        max_eq_left (neg_nonneg.mpr hrc_le), min_eq_left hets_i]
      exact ⟨by linarith [hsp.2], by linarith, by linarith [hsp.2], by linarith, by linarith,
        le_rfl⟩
    · simp only [hp, ↓reduceIte] at hsp
      have hetb0 : X.pETb i t = 0 := by
        rcases mul_eq_zero.mp hcomp with h1 | h2
        · linarith [hsp.1]
        · exact h2
      rw [max_eq_left hp.le]
      rcases le_or_gt (X.comm.pEVEx i t) (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)
        with hdef | hsur
      · have hrc_le : X.comm.pRcEx i t ≤ 0 := by linarith
        rw [min_eq_left hdef, max_eq_right hrc_le, max_eq_left (neg_nonneg.mpr hrc_le),
          min_eq_left hets_i]
        exact ⟨by linarith [hsp.2], by linarith [hsp.1], by linarith, by linarith,
          by linarith [hsp.1], hp.le⟩
      · have hrc_pos : 0 < X.comm.pRcEx i t := by linarith
        rw [min_eq_right hsur.le, max_eq_left hrc_pos.le,
          max_eq_right (neg_nonpos.mpr hrc_pos.le)]
        rcases le_or_gt (X.comm.pRcEx i t) (X.pETs i t) with hrc_ets | hets_rc
        · rw [min_eq_left hrc_ets]
          exact ⟨by linarith [hsp.2], by linarith [hsp.1], by linarith, by linarith,
            by linarith [hsp.1], hpv⟩
        · rw [min_eq_right hets_rc.le]
          exact ⟨by linarith [hsp.2], by linarith [hsp.1], by linarith,
            by linarith [hsp.1], by linarith, hpv⟩
  have h1mα : (1 - withoutV2BTradeScale X t) * S_et = S_et - S_s := by linarith [hα_eq]
  have hshift_nn : 0 ≤ withoutV2BNetShift S X t := by
    dsimp [withoutV2BNetShift]
    change 0 ≤ ∑ i : Fin I, v i - (1 - withoutV2BTradeScale X t) * S_et
    rw [h1mα]
    have hsum_le : S_et - S_s ≤ ∑ i : Fin I, v i := by
      have heq : S_et - S_s = ∑ i : Fin I, (X.pETs i t - s i) := by
        simp [S_et, S_s, Finset.sum_sub_distrib]
      rw [heq]; exact Finset.sum_le_sum fun i _ ↦ (hpt i).2.2.2.2.1
    linarith
  have hsum_grid : ∑ i : Fin I, (max (-X.comm.pRcEx i t) 0 - withoutV2BScaledETb X i t) =
      ∑ i : Fin I, X.comm.pGrid i t - withoutV2BNetShift S X t := by
    have h1 : ∑ i : Fin I, max (-X.comm.pRcEx i t) 0 =
        ∑ i : Fin I, X.comm.pGrid i t + ∑ i : Fin I, X.pETb i t - ∑ i : Fin I, v i := by
      calc
        ∑ i : Fin I, max (-X.comm.pRcEx i t) 0 =
            ∑ i : Fin I, (X.comm.pGrid i t + X.pETb i t - v i) :=
          Finset.sum_congr rfl fun i _ ↦ (hpt i).1
        _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h2 : ∑ i : Fin I, withoutV2BScaledETb X i t = S_s := by
      rw [← hbal_scaled]; exact Finset.sum_congr rfl fun i _ ↦ hscaled_ets i
    rw [Finset.sum_sub_distrib, h1, h2]; dsimp [withoutV2BNetShift]
    change _ = ∑ i : Fin I, X.comm.pGrid i t -
      (∑ i : Fin I, v i - (1 - withoutV2BTradeScale X t) * S_et)
    linarith [hbal, h1mα]
  have hsum_v2g : ∑ i : Fin I, (max (X.comm.pRcEx i t) 0 - withoutV2BScaledETs X i t) =
      ∑ i : Fin I, X.pV2G i t - withoutV2BNetShift S X t := by
    have h1 : ∑ i : Fin I, max (X.comm.pRcEx i t) 0 =
        ∑ i : Fin I, X.pV2G i t + S_et - ∑ i : Fin I, v i := by
      calc
        ∑ i : Fin I, max (X.comm.pRcEx i t) 0 =
            ∑ i : Fin I, (X.pV2G i t + X.pETs i t - v i) :=
          Finset.sum_congr rfl fun i _ ↦ (hpt i).2.1
        _ = _ := by simp [S_et, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h2 : ∑ i : Fin I, withoutV2BScaledETs X i t = S_s :=
      Finset.sum_congr rfl fun i _ ↦ hscaled_ets i
    rw [Finset.sum_sub_distrib, h1, h2]; dsimp [withoutV2BNetShift]
    change _ = ∑ i : Fin I, X.pV2G i t -
      (∑ i : Fin I, v i - (1 - withoutV2BTradeScale X t) * S_et)
    linarith [h1mα]
  refine ⟨hα_bounds.1, hα_bounds.2, hbal_scaled, fun i ↦ ?_, hsum_grid, hsum_v2g, hshift_nn⟩
  have hsc_i := hscaled_ets i
  have hetb_le : withoutV2BScaledETb X i t ≤ X.pETb i t := by
    dsimp [withoutV2BScaledETb]
    exact mul_le_of_le_one_left (hetb_nn i) hα_bounds.2
  exact ⟨by rw [hsc_i]; exact hs_nn i, by rw [hsc_i], mul_nonneg hα_bounds.1 (hetb_nn i),
    hetb_le, hetb_le.trans (hpt i).2.2.1, by rw [hsc_i]; exact (hpt i).2.2.2.1⟩

private lemma v2bShiftFromWithoutV2B_feasible {S : StackingParams I N H} {X : StackingVars I N H}
    (hS : IsPhysicalStackingParams S) (hX : IsWithoutV2BFeasible S X)
    (hcap : ∀ i t, min (max (X.comm.pEVEx i t) 0)
      (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) ≤ S.maxV2B i)
    (hgrid : ∀ i t, -X.comm.pRcEx i t ≤ S.comm.maxGrid i)
    (hM : ∀ i t, |X.comm.pRcEx i t| ≤ S.bigM) :
    let X' := v2bShiftFromWithoutV2B S X
    IsVSCoupledFeasible S X' ∧
      (∀ i t, X'.pV2B i t = min (max (X.comm.pEVEx i t) 0)
        (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)) := by
  intro X'; have hC := hX.1
  have hcomm' : IsCommunityFeasible S.comm X'.comm := by
    rw [isCommunityFeasible_iff]
    refine ⟨fun u t hp ↦ hC.ev_soc_step hp, fun u ↦ hC.ev_soc_departure u,
      fun u t ↦ hC.ev_soc_bounds u t, fun u t ↦ hC.ev_charge_bounds u t,
      fun u t ↦ hC.ev_discharge_bounds u t, fun u t ↦ hC.xBin_isBinary u t,
      fun u t hnp ↦ hC.unparked_zero hnp, fun i t ↦ hC.ev_export_eq i t,
      fun i t ↦ hC.hvac_step i t, fun i t ↦ hC.ac_bounds i t, fun i t ↦ hC.temp_bounds i t,
      fun i t ↦ hC.renew_bounds i t, fun i t ↦ ?_, fun i t ↦ hC.pv_balance i t,
      fun i t ↦ hC.rc_export_eq i t⟩
    obtain ⟨_, _, _, hpt, _, _, _⟩ := withoutV2B_trade_props hX t
    obtain ⟨_, _, hetb_nn, _, hetb_le_max, _⟩ := hpt i
    have hmax_le : max (-X.comm.pRcEx i t) 0 ≤ S.comm.maxGrid i :=
      max_le (hgrid i t) (hS.comm_physical.maxGrid_nonneg i)
    dsimp [X', v2bShiftFromWithoutV2B]
    exact ⟨by linarith, by linarith⟩
  have hbigM : IsBigMV2XBalance S X' := by
    rw [isBigMV2XBalance_iff]; intro i t; have hMi := hM i t
    obtain ⟨_, _, _, hpt, _, _, _⟩ := withoutV2B_trade_props hX t
    obtain ⟨hets_nn, hets_le, hetb_nn, _, hetb_le_max, _⟩ := hpt i
    by_cases hrc : X.comm.pRcEx i t ≤ 0
    · have habs : -X.comm.pRcEx i t ≤ S.bigM := by simpa [abs_of_nonpos hrc] using hMi
      have hets0 : withoutV2BScaledETs X i t = 0 := by
        have hle0 : min (max (X.comm.pRcEx i t) 0) (X.pETs i t) = 0 := by
          rw [max_eq_right hrc, min_eq_left (hX.2.2.2.2.2.2.1 i t).1]
        linarith
      dsimp [X', v2bShiftFromWithoutV2B]
      simp only [hrc, ↓reduceIte, max_eq_right hrc, max_eq_left (neg_nonneg.mpr hrc), hets0]
      exact ⟨Optimization.isBinary_one, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
    · have hpos : 0 < X.comm.pRcEx i t := lt_of_not_ge hrc
      have habs : X.comm.pRcEx i t ≤ S.bigM := by simpa [abs_of_pos hpos] using hMi
      have hetb0 : withoutV2BScaledETb X i t = 0 := by
        have : max (-X.comm.pRcEx i t) 0 = 0 := max_eq_right (neg_nonpos.mpr hpos.le)
        linarith
      have hets_le_rc : withoutV2BScaledETs X i t ≤ X.comm.pRcEx i t :=
        hets_le.trans ((min_le_left _ _).trans (by rw [max_eq_left hpos.le]))
      dsimp [X', v2bShiftFromWithoutV2B]
      simp only [hrc, ↓reduceIte, max_eq_left hpos.le, max_eq_right (neg_nonpos.mpr hpos.le), hetb0]
      exact ⟨Optimization.isBinary_zero, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
  have hcoup : IsV2BPriorityCoupled S X' := by
    rw [isV2BPriorityCoupled_iff]; intro i t; rfl
  have hvs : IsVSFeasible S X' := by
    rw [isVSFeasible_iff]
    refine ⟨hcomm', hX.2.1, hX.2.2.1,
      fun i t ↦ hcoup.pV2B_bounds (hS.maxV2B_nonneg i) (hC.pv_balance i t),
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun t ↦ ?_, hbigM⟩
    · obtain ⟨_, _, _, hpt, _, _, _⟩ := withoutV2B_trade_props hX t
      obtain ⟨_, hets_le, _, _, _, hv2g_le⟩ := hpt i
      have hmax_ge : withoutV2BScaledETs X i t ≤ max (X.comm.pRcEx i t) 0 :=
        hets_le.trans (min_le_left _ _)
      have hvb := (hX.2.2.2.2.2.1 i t).2
      dsimp [X', v2bShiftFromWithoutV2B]; exact ⟨by linarith, hv2g_le.trans hvb⟩
    · obtain ⟨_, _, _, hpt, _, _, _⟩ := withoutV2B_trade_props hX t
      obtain ⟨hets_nn, hets_le, _, _, _, _⟩ := hpt i
      have hets_cap := (hX.2.2.2.2.2.2.1 i t).2
      dsimp [X', v2bShiftFromWithoutV2B]
      exact ⟨hets_nn, (hets_le.trans (min_le_right _ _)).trans hets_cap⟩
    · obtain ⟨_, _, _, hpt, _, _, _⟩ := withoutV2B_trade_props hX t
      obtain ⟨_, _, hetb_nn, hetb_le, _, _⟩ := hpt i
      have hetb_cap := (hX.2.2.2.2.2.2.2.1 i t).2
      dsimp [X', v2bShiftFromWithoutV2B]
      exact ⟨hetb_nn, hetb_le.trans hetb_cap⟩
    · obtain ⟨_, _, hbal_sc, _, _, _, _⟩ := withoutV2B_trade_props hX t
      simp [etMarketBalance_iff, X', v2bShiftFromWithoutV2B, hbal_sc]
  refine ⟨⟨hvs, hcoup⟩, fun i t ↦ ?_⟩
  change v2bPriorityTarget S X i t = _
  rw [v2bPriorityTarget_eq_min_max (hS.maxV2B_nonneg i) (hC.pv_balance i t),
    min_eq_right (hcap i t)]

/-- Behind-the-meter V2B dominance over the `WithoutV2B` baseline under TOU pricing
(Sections 5.1, 6.1, 6.3, 6.5): redirecting local EVPL surplus to building load via
`v2bShiftFromWithoutV2B` yields a coupled V2X value-stacking schedule whose slotwise and horizon
TOU costs never exceed those of `X` whenever `v2gPrice t ≤ touPrice t`. -/
theorem v2x_dominates_withoutV2B_TOU {S : StackingParams I N H} {X : StackingVars I N H}
    (hS : IsPhysicalStackingParams S) (hX : IsWithoutV2BFeasible S X)
    (hcap : ∀ i t, min (max (X.comm.pEVEx i t) 0)
      (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) ≤ S.maxV2B i)
    (hgrid : ∀ i t, -X.comm.pRcEx i t ≤ S.comm.maxGrid i)
    (hM : ∀ i t, |X.comm.pRcEx i t| ≤ S.bigM)
    (hprice : ∀ t : Fin H, S.v2gPrice t ≤ S.comm.touPrice t) :
    let X' := v2bShiftFromWithoutV2B S X
    IsVSCoupledFeasible S X' ∧
      (∀ i t, X'.pV2B i t = min (max (X.comm.pEVEx i t) 0)
        (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)) ∧
      (∀ t : Fin H, slotCostTOU S X' t ≤ slotCostTOU S X t) ∧
      horizonCostTOU S X' ≤ horizonCostTOU S X := by
  intro X'; obtain ⟨hvs, hpv2b⟩ := v2bShiftFromWithoutV2B_feasible hS hX hcap hgrid hM
  have hslot : ∀ t : Fin H, slotCostTOU S X' t ≤ slotCostTOU S X t := fun t ↦ by
    obtain ⟨_, _, _, _, hsum_grid, hsum_v2g, hshift_nn⟩ := withoutV2B_trade_props hX t
    have hdiff : slotCostTOU S X t - slotCostTOU S X' t =
        (S.comm.touPrice t - S.v2gPrice t) * withoutV2BNetShift S X t * S.comm.dt := by
      simp only [slotCostTOU_apply, gridCostAtTOU_apply, batteryDegradationCostAt_apply,
        discomfortCostAt_apply, v2gRevenueAt_apply, X', v2bShiftFromWithoutV2B]
      have hg1 : ∑ i : Fin I, S.comm.touPrice t *
          (max (-X.comm.pRcEx i t) 0 - withoutV2BScaledETb X i t) * S.comm.dt =
          S.comm.touPrice t * S.comm.dt *
            ∑ i : Fin I, (max (-X.comm.pRcEx i t) 0 - withoutV2BScaledETb X i t) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hg2 : ∑ i : Fin I, S.comm.touPrice t * X.comm.pGrid i t * S.comm.dt =
          S.comm.touPrice t * S.comm.dt * ∑ i : Fin I, X.comm.pGrid i t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hv1 : ∑ i : Fin I, S.v2gPrice t *
          (max (X.comm.pRcEx i t) 0 - withoutV2BScaledETs X i t) * S.comm.dt =
          S.v2gPrice t * S.comm.dt *
            ∑ i : Fin I, (max (X.comm.pRcEx i t) 0 - withoutV2BScaledETs X i t) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hv2 : ∑ i : Fin I, S.v2gPrice t * X.pV2G i t * S.comm.dt =
          S.v2gPrice t * S.comm.dt * ∑ i : Fin I, X.pV2G i t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hg1, hg2, hv1, hv2, hsum_grid, hsum_v2g]; ring
    have hnn : 0 ≤ (S.comm.touPrice t - S.v2gPrice t) * withoutV2BNetShift S X t * S.comm.dt :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (hprice t)) hshift_nn) hS.comm_physical.dt_pos.le
    linarith
  exact ⟨hvs, hpv2b, hslot,
    by simp only [horizonCostTOU_apply]; exact Finset.sum_le_sum fun t _ ↦ hslot t⟩

/-- Behind-the-meter V2B dominance over the `WithoutV2B` baseline under TPT pricing
(Sections 5.1, 6.1, 6.3, 6.5): redirecting local EVPL surplus to building load via
`v2bShiftFromWithoutV2B` reduces or preserves aggregate peak demand and total horizon TPT cost
whenever `v2gPrice t ≤ tptEnergyPrice`. -/
theorem v2x_dominates_withoutV2B_TPT [Nonempty (Fin H)]
    {S : StackingParams I N H} {X : StackingVars I N H}
    (hS : IsPhysicalStackingParams S) (hX : IsWithoutV2BFeasible S X)
    (hcap : ∀ i t, min (max (X.comm.pEVEx i t) 0)
      (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) ≤ S.maxV2B i)
    (hgrid : ∀ i t, -X.comm.pRcEx i t ≤ S.comm.maxGrid i)
    (hM : ∀ i t, |X.comm.pRcEx i t| ≤ S.bigM)
    (hprice : ∀ t : Fin H, S.v2gPrice t ≤ S.comm.tptEnergyPrice) :
    let X' := v2bShiftFromWithoutV2B S X
    IsVSCoupledFeasible S X' ∧
      (∀ i t, X'.pV2B i t = min (max (X.comm.pEVEx i t) 0)
        (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)) ∧
      tptPeakDemand X'.comm ≤ tptPeakDemand X.comm ∧
      horizonCostTPT S X' ≤ horizonCostTPT S X := by
  intro X'; obtain ⟨hvs, hpv2b⟩ := v2bShiftFromWithoutV2B_feasible hS hX hcap hgrid hM
  have hpeak : tptPeakDemand X'.comm ≤ tptPeakDemand X.comm := by
    rw [tptPeakDemand_apply]
    refine Finset.sup'_le _ _ fun t _ ↦ ?_
    obtain ⟨_, _, _, _, hsum_grid, _, hshift_nn⟩ := withoutV2B_trade_props hX t
    have hle : ∑ i : Fin I, X'.comm.pGrid i t ≤ ∑ i : Fin I, X.comm.pGrid i t := by
      dsimp [X', v2bShiftFromWithoutV2B]; linarith
    exact hle.trans (le_tptPeakDemand X.comm t)
  have hcost : horizonCostTPT S X' ≤ horizonCostTPT S X := by
    have hpeak_cost : S.comm.tptPeakPrice * tptPeakDemand X'.comm ≤
        S.comm.tptPeakPrice * tptPeakDemand X.comm :=
      mul_le_mul_of_nonneg_left hpeak hS.comm_physical.tptPeakPrice_nonneg
    have hvol :
        (∑ t : Fin H, S.comm.tptEnergyPrice * ∑ i : Fin I, X'.comm.pGrid i t * S.comm.dt -
          ∑ t : Fin H, ∑ i : Fin I, S.v2gPrice t * X'.pV2G i t * S.comm.dt) ≤
        (∑ t : Fin H, S.comm.tptEnergyPrice * ∑ i : Fin I, X.comm.pGrid i t * S.comm.dt -
          ∑ t : Fin H, ∑ i : Fin I, S.v2gPrice t * X.pV2G i t * S.comm.dt) := by
      rw [← sub_nonneg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun t _ ↦ ?_
      obtain ⟨_, _, _, _, hsum_grid, hsum_v2g, hshift_nn⟩ := withoutV2B_trade_props hX t
      have hg1 : S.comm.tptEnergyPrice * ∑ i : Fin I, X'.comm.pGrid i t * S.comm.dt =
          S.comm.tptEnergyPrice * S.comm.dt *
            ∑ i : Fin I, (max (-X.comm.pRcEx i t) 0 - withoutV2BScaledETb X i t) := by
        dsimp [X', v2bShiftFromWithoutV2B]
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hg2 : S.comm.tptEnergyPrice * ∑ i : Fin I, X.comm.pGrid i t * S.comm.dt =
          S.comm.tptEnergyPrice * S.comm.dt * ∑ i : Fin I, X.comm.pGrid i t := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hv1 : ∑ i : Fin I, S.v2gPrice t * X'.pV2G i t * S.comm.dt =
          S.v2gPrice t * S.comm.dt *
            ∑ i : Fin I, (max (X.comm.pRcEx i t) 0 - withoutV2BScaledETs X i t) := by
        dsimp [X', v2bShiftFromWithoutV2B]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hv2 : ∑ i : Fin I, S.v2gPrice t * X.pV2G i t * S.comm.dt =
          S.v2gPrice t * S.comm.dt * ∑ i : Fin I, X.pV2G i t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hg1, hg2, hv1, hv2, hsum_grid, hsum_v2g]
      have hnn : 0 ≤
          (S.comm.tptEnergyPrice - S.v2gPrice t) * withoutV2BNetShift S X t * S.comm.dt :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr (hprice t)) hshift_nn) hS.comm_physical.dt_pos.le
      linarith
    simp only [horizonCostTPT_apply, totalGridCostTPT_eq_sum_energy_add_peak, tptEnergyCostAt_apply,
      batteryDegradationCostAt_apply, discomfortCostAt_apply, v2gRevenueAt_apply,
      Finset.sum_sub_distrib, X', v2bShiftFromWithoutV2B] at *
    linarith
  exact ⟨hvs, hpv2b, hpeak, hcost⟩

end WithoutV2BDominance

/-! ### Strict baseline-separation witnesses under TOU and TPT pricing -/

section SeparationWitnesses

private def sepParams : StackingParams 2 1 2 where
  comm :=
    { dt := 1, evGroup := fun _ ↦ 0, arrivalSlot := fun _ ↦ 0, departureSlot := fun _ ↦ 1,
      initSoc := fun _ ↦ 10, desSoc := fun _ ↦ 10, minSoc := fun _ ↦ 0, maxSoc := fun _ ↦ 20,
      maxCharge := fun _ ↦ 6, maxDischarge := fun _ ↦ 6, chargeEff := fun _ ↦ 1,
      dischargeEff := fun _ ↦ 1, alphaB := 0,
      bdLoad := fun i t ↦ if t.val = 0 then (if i.val = 0 then 2 else 9) else 0,
      outTemp := fun _ _ ↦ 25, initTemp := fun _ ↦ 25, prefTemp := fun _ ↦ 25, capAC := fun _ ↦ 1,
      resAC := fun _ ↦ 1, modeAC := fun _ ↦ 1, minAC := fun _ ↦ 0, maxAC := fun _ ↦ 0,
      betaAC := fun _ ↦ 0, minTemp := fun _ ↦ 20, maxTemp := fun _ ↦ 30,
      maxRenew := fun _ _ ↦ 0, maxGrid := fun _ ↦ 20,
      touPrice := fun t ↦ if t.val = 0 then 0.30 else 0,
      tptEnergyPrice := 0.20, tptPeakPrice := 0.80 }
  feeder :=
    { branchR := fun _ ↦ 0, branchX := fun _ ↦ 0, qLoad := fun _ _ ↦ 0,
      minP := fun _ ↦ -100, maxP := fun _ ↦ 100, minQ := fun _ ↦ -100, maxQ := fun _ ↦ 100,
      minV := fun _ ↦ 0, maxV := fun _ ↦ 2, vSubstation := fun _ ↦ 1 }
  v2gPrice := fun t ↦ if t.val = 0 then 0.22 else 0
  etPrice := fun t ↦ if t.val = 0 then 0.26 else 0
  maxV2B := fun _ ↦ 10; maxV2G := fun _ ↦ 10; maxETs := fun _ ↦ 2; maxETb := fun _ ↦ 2
  bigM := 100

private def sepWitnessVS : StackingVars 2 1 2 where
  comm :=
    { pEVc := fun _ t ↦ if t.val = 0 then 0 else 6,
      pEVd := fun _ t ↦ if t.val = 0 then 6 else 0,
      bEV := fun _ t ↦ if t.val = 0 then 4 else 10,
      xBin := fun _ t ↦ if t.val = 0 then 1 else 0,
      pEVEx := fun i t ↦ if i.val = 0 then (if t.val = 0 then 6 else -6) else 0,
      pAC := 0, tInB := fun _ _ ↦ 25, pRenew := 0,
      pGrid := fun i t ↦ if t.val = 0 then (if i.val = 0 then 0 else 7)
        else (if i.val = 0 then 6 else 0),
      pRcEx := fun i t ↦ if t.val = 0 then (if i.val = 0 then 4 else -9)
        else (if i.val = 0 then -6 else 0) }
  feeder :=
    { pFlow := fun k t ↦ if t.val = 0 then (if k.val = 0 then 5 else if k.val = 1 then 9 else 0)
        else (if k.val = 0 then 6 else 0),
      qFlow := 0, voltage := fun _ _ ↦ 1 }
  pV2B := fun i t ↦ if t.val = 0 ∧ i.val = 0 then 2 else 0
  pV2G := fun i t ↦ if t.val = 0 ∧ i.val = 0 then 2 else 0
  pETs := fun i t ↦ if t.val = 0 ∧ i.val = 0 then 2 else 0
  pETb := fun i t ↦ if t.val = 0 ∧ i.val = 1 then 2 else 0
  yBin := fun i t ↦ if t.val = 0 ∧ i.val = 0 then 0 else 1

private def sepWitnessCh : StackingVars 2 1 2 where
  comm :=
    { pEVc := 0, pEVd := 0, bEV := fun _ _ ↦ 10, xBin := 0, pEVEx := 0, pAC := 0,
      tInB := fun _ _ ↦ 25, pRenew := 0,
      pGrid := fun i t ↦ if t.val = 0 then (if i.val = 0 then 2 else 9) else 0,
      pRcEx := fun i t ↦ if t.val = 0 then (if i.val = 0 then -2 else -9) else 0 }
  feeder :=
    { pFlow := fun k t ↦ if t.val = 0 then (if k.val = 0 then 11 else if k.val = 1 then 9 else 0)
        else 0,
      qFlow := 0, voltage := fun _ _ ↦ 1 }
  pV2B := 0; pV2G := 0; pETs := 0; pETb := 0; yBin := fun _ _ ↦ 1

private lemma sepWitness_coupled (W : StackingVars 2 1 2)
    (h1 : W.comm.bEV 0 0 = 10 + W.comm.pEVc 0 0 - W.comm.pEVd 0 0 ∧
      W.comm.bEV 0 1 = W.comm.bEV 0 0 + W.comm.pEVc 0 1 - W.comm.pEVd 0 1)
    (h2 : W.comm.bEV 0 1 = 10 ∧ 0 ≤ W.comm.bEV 0 0 ∧ W.comm.bEV 0 0 ≤ 20)
    (h3 : ∀ t : Fin 2, 0 ≤ W.comm.pEVc 0 t ∧ W.comm.pEVc 0 t ≤ 6 * (1 - W.comm.xBin 0 t) ∧
      0 ≤ W.comm.pEVd 0 t ∧ W.comm.pEVd 0 t ≤ 6 * W.comm.xBin 0 t ∧
      Optimization.IsBinary (W.comm.xBin 0 t))
    (h4 : ∀ t : Fin 2, W.comm.pEVEx 0 t = W.comm.pEVd 0 t - W.comm.pEVc 0 t ∧
      W.comm.pEVEx 1 t = 0)
    (h5 : W.comm.pAC = 0 ∧ W.comm.tInB = (fun _ _ ↦ 25) ∧ W.comm.pRenew = 0 ∧
      W.feeder.qFlow = 0 ∧ W.feeder.voltage = fun _ _ ↦ 1)
    (h6 : ∀ (i : Fin 2) (t : Fin 2),
      0 ≤ W.comm.pGrid i t ∧ W.comm.pGrid i t ≤ 20 ∧
      W.comm.pRcEx i t = W.comm.pEVEx i t - sepParams.comm.bdLoad i t ∧
      W.feeder.pFlow i.succ t = W.feeder.pFlow i.castSucc t + W.comm.pRcEx i t ∧
      0 ≤ W.pV2B i t ∧ W.pV2B i t ≤ 10 ∧ 0 ≤ W.pV2G i t ∧ W.pV2G i t ≤ 10 ∧
      0 ≤ W.pETs i t ∧ W.pETs i t ≤ 2 ∧ 0 ≤ W.pETb i t ∧ W.pETb i t ≤ 2 ∧
      W.pV2B i t = v2bPriorityTarget sepParams W i t)
    (h7 : ∀ (k : Fin 3) (t : Fin 2), -100 ≤ W.feeder.pFlow k t ∧ W.feeder.pFlow k t ≤ 100)
    (h8 : ∀ t : Fin 2, W.pETs 0 t + W.pETs 1 t = W.pETb 0 t + W.pETb 1 t)
    (h9 : IsBigMV2XBalance sepParams W) : IsVSCoupledFeasible sepParams W := by
  rcases h5 with ⟨hac, htin, hren, hqf, hvo⟩
  rw [isVSCoupledFeasible_iff, isVSFeasible_iff, isCommunityFeasible_iff, isDistFlowFeeder_iff,
    isSubstationAnchored_iff]
  refine ⟨⟨⟨fun u t _ ↦ ?_, fun u ↦ ?_, fun u t ↦ ?_, fun u t ↦ ?_, fun u t ↦ ?_, fun u t ↦ ?_,
    fun u t hnp ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
    fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_⟩,
    ⟨fun i t ↦ ?_, fun k t ↦ ?_, fun i t ↦ ?_, fun k t ↦ ?_, fun i t ↦ ?_, fun k t ↦ ?_⟩,
    fun t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun t ↦ ?_, h9⟩,
    fun i t ↦ ?_⟩
  · fin_cases u; fin_cases t
    · simpa [sepParams, evSocPrev_apply] using h1.1
    · simpa [sepParams, evSocPrev_apply] using h1.2
  · fin_cases u; exact h2.1
  · fin_cases u; fin_cases t
    · exact ⟨h2.2.1, h2.2.2⟩
    · simp [sepParams, h2.1]; norm_num
  · fin_cases u; exact ⟨(h3 t).1, (h3 t).2.1⟩
  · fin_cases u; exact ⟨(h3 t).2.2.1, (h3 t).2.2.2.1⟩
  · fin_cases u; exact (h3 t).2.2.2.2
  · fin_cases u; fin_cases t <;> exact absurd (by simp [isParked_iff, sepParams]) hnp
  · fin_cases i
    · simpa [evSet_def, sepParams] using (h4 t).1
    · simpa [evSet_def, sepParams] using (h4 t).2
  · fin_cases i <;> fin_cases t <;>
      simp [hvacRcStep_apply, Dynamics.rcStep_apply, tempPrev_apply, sepParams, hac, htin]
  · fin_cases i <;> fin_cases t <;> simp [sepParams, hac]
  · fin_cases i <;> fin_cases t <;> norm_num [sepParams, htin]
  · fin_cases i <;> fin_cases t <;> simp [sepParams, hren]
  · exact ⟨(h6 i t).1, (h6 i t).2.1⟩
  · fin_cases i <;> fin_cases t <;> norm_num [sepParams, hac, hren]
  · simpa [hac, hren] using (h6 i t).2.2.1
  · exact (h6 i t).2.2.2.1
  · exact h7 k t
  · fin_cases i <;> fin_cases t <;> simp [sepParams, hqf]
  · fin_cases k <;> fin_cases t <;> norm_num [sepParams, hqf]
  · fin_cases i <;> fin_cases t <;> simp [sepParams, hvo]
  · fin_cases k <;> fin_cases t <;> norm_num [sepParams, hvo]
  · fin_cases t <;> simp [sepParams, hvo]
  · exact ⟨(h6 i t).2.2.2.2.1, (h6 i t).2.2.2.2.2.1⟩
  · exact ⟨(h6 i t).2.2.2.2.2.2.1, (h6 i t).2.2.2.2.2.2.2.1⟩
  · exact ⟨(h6 i t).2.2.2.2.2.2.2.2.1, (h6 i t).2.2.2.2.2.2.2.2.2.1⟩
  · exact ⟨(h6 i t).2.2.2.2.2.2.2.2.2.2.1, (h6 i t).2.2.2.2.2.2.2.2.2.2.2.1⟩
  · simpa [etMarketBalance_iff, Fin.sum_univ_two] using h8 t
  · exact (h6 i t).2.2.2.2.2.2.2.2.2.2.2.2

private lemma sepParams_props : IsPhysicalStackingParams sepParams ∧ IsMidMarketETPrice sepParams ∧
    IsVSCoupledFeasible sepParams sepWitnessVS ∧ IsChargeOnlyFeasible sepParams sepWitnessCh ∧
    horizonCostTOU sepParams sepWitnessVS = 1.66 ∧
    horizonCostTPT sepParams sepWitnessVS = 7.76 := by
  have hphys : IsPhysicalStackingParams sepParams := by
    rw [isPhysicalStackingParams_iff, isPhysicalCommunityParams_iff, isPhysicalFeederParams_iff]
    refine ⟨⟨by norm_num [sepParams], by norm_num [sepParams], fun _ ↦ by norm_num [sepParams],
      fun i ↦ ?_, by norm_num [sepParams], by norm_num [sepParams],
      fun t ↦ by fin_cases t <;> norm_num [sepParams]⟩,
      ⟨fun _ ↦ by norm_num [sepParams], fun _ ↦ by norm_num [sepParams],
        fun _ ↦ by norm_num [sepParams]⟩, fun _ ↦ by norm_num [sepParams], by norm_num [sepParams]⟩
    fin_cases i <;> refine ⟨by norm_num [sepParams], by norm_num [sepParams],
      by norm_num [sepParams], by norm_num [sepParams], by norm_num [sepParams],
      by norm_num [sepParams], by norm_num [sepParams], by norm_num [sepParams],
      fun t ↦ by fin_cases t <;> norm_num [sepParams]⟩
  have hmmr : IsMidMarketETPrice sepParams := fun t ↦ by
    fin_cases t <;> norm_num [sepParams, midMarketRate_apply]
  have hvs : IsVSCoupledFeasible sepParams sepWitnessVS := by
    refine sepWitness_coupled sepWitnessVS (by norm_num [sepWitnessVS])
      (by norm_num [sepWitnessVS]) (fun t ↦ ?_) (fun t ↦ ?_) ⟨rfl, rfl, rfl, rfl, rfl⟩
      (fun i t ↦ ?_) (fun k t ↦ ?_) (fun t ↦ ?_) ?_
    · fin_cases t <;> simp [Optimization.isBinary_iff, sepWitnessVS]
    · fin_cases t <;> norm_num [sepWitnessVS]
    · fin_cases i <;> fin_cases t
      · simp [v2bPriorityTarget_apply, sepParams, sepWitnessVS]; norm_num
      · norm_num [v2bPriorityTarget_apply, sepParams, sepWitnessVS]
      · norm_num [v2bPriorityTarget_apply, sepParams, sepWitnessVS]
      · norm_num [v2bPriorityTarget_apply, sepParams, sepWitnessVS]
    · fin_cases k <;> fin_cases t <;> norm_num [sepWitnessVS]
    · fin_cases t <;> norm_num [sepWitnessVS]
    · rw [isBigMV2XBalance_iff]; intro i t; fin_cases i <;> fin_cases t
      · simp [Optimization.isBinary_iff, sepParams, sepWitnessVS]; norm_num
      · simp [Optimization.isBinary_iff, sepParams, sepWitnessVS]; norm_num
      · simp [Optimization.isBinary_iff, sepParams, sepWitnessVS]; norm_num
      · simp [Optimization.isBinary_iff, sepParams, sepWitnessVS]
  have hch : IsChargeOnlyFeasible sepParams sepWitnessCh := by
    refine ⟨sepWitness_coupled sepWitnessCh (by norm_num [sepWitnessCh])
      (by norm_num [sepWitnessCh]) (fun t ↦ ?_) (fun t ↦ ?_) ⟨rfl, rfl, rfl, rfl, rfl⟩
      (fun i t ↦ ?_) (fun k t ↦ ?_) (fun t ↦ ?_) ?_, rfl, rfl, rfl, rfl, rfl⟩
    · fin_cases t <;> simp [Optimization.isBinary_iff, sepWitnessCh]
    · fin_cases t <;> norm_num [sepWitnessCh]
    · fin_cases i <;> fin_cases t <;> norm_num [v2bPriorityTarget_apply, sepParams, sepWitnessCh]
    · fin_cases k <;> fin_cases t <;> norm_num [sepWitnessCh]
    · fin_cases t <;> norm_num [sepWitnessCh]
    · rw [isBigMV2XBalance_iff]; intro i t; fin_cases i <;> fin_cases t
      · simp [Optimization.isBinary_iff, sepParams, sepWitnessCh]; norm_num
      · simp [Optimization.isBinary_iff, sepParams, sepWitnessCh]
      · simp [Optimization.isBinary_iff, sepParams, sepWitnessCh]; norm_num
      · simp [Optimization.isBinary_iff, sepParams, sepWitnessCh]
  have htou : horizonCostTOU sepParams sepWitnessVS = 1.66 := by
    simp only [horizonCostTOU_apply, slotCostTOU_apply, gridCostAtTOU_apply,
      batteryDegradationCostAt_apply, discomfortCostAt_apply, v2gRevenueAt_apply,
      Fin.sum_univ_two]
    norm_num [sepParams, sepWitnessVS]
  have htpt : horizonCostTPT sepParams sepWitnessVS = 7.76 := by
    have hpeak : tptPeakDemand sepWitnessVS.comm = 7 := by
      refine le_antisymm ?_ ?_
      · rw [tptPeakDemand_apply]; refine Finset.sup'_le _ _ fun t _ ↦ ?_
        rw [Fin.sum_univ_two]; fin_cases t <;> norm_num [sepWitnessVS]
      · have h0 := le_tptPeakDemand sepWitnessVS.comm 0
        have heq : ∑ i : Fin 2, sepWitnessVS.comm.pGrid i 0 = 7 := by
          rw [Fin.sum_univ_two]; norm_num [sepWitnessVS]
        linarith
    have hexp : horizonCostTPT sepParams sepWitnessVS =
        0.2 * 13 + 0.8 * tptPeakDemand sepWitnessVS.comm - 0.22 * 2 := by
      simp only [horizonCostTPT_apply, totalGridCostTPT_eq_sum_energy_add_peak,
        tptEnergyCostAt_apply, batteryDegradationCostAt_apply, discomfortCostAt_apply,
        v2gRevenueAt_apply, Fin.sum_univ_two]
      norm_num [sepParams, sepWitnessVS]; ring
    rw [hexp, hpeak]; norm_num
  exact ⟨hphys, hmmr, hvs, hch, htou, htpt⟩

private lemma sepParams_comm_facts {C : CommunityVars 2 1 2}
    (hC : IsCommunityFeasible sepParams.comm C) :
    C.pEVEx 0 0 ≤ 6 ∧ C.pEVEx 1 0 = 0 ∧ C.pEVEx 1 1 = 0 ∧
      C.pEVEx 0 0 + C.pEVEx 0 1 = 0 ∧
      (∀ i t, C.pAC i t = 0) ∧ (∀ i t, C.pRenew i t = 0) ∧
      C.pRcEx 0 0 = C.pEVEx 0 0 - 2 ∧ C.pRcEx 1 0 = -9 ∧
      C.pRcEx 0 1 = C.pEVEx 0 1 ∧ C.pRcEx 1 1 = 0 := by
  obtain ⟨h0d, h1d⟩ := hC.ev_discharge_bounds 0 0
  have hd : C.pEVd 0 0 ≤ 6 := h1d.trans (by
    have := (hC.xBin_isBinary 0 0).le_one; simp only [sepParams]; linarith)
  have hc0 := (hC.ev_charge_bounds 0 0).1
  have hb := hC.ev_soc_departure 0
  have hs0 := hC.ev_soc_step (u := 0) (t := 0) (by simp [isParked_iff, sepParams])
  have hs1 := hC.ev_soc_step (u := 0) (t := 1) (by simp [isParked_iff, sepParams])
  simp only [evSocPrev_apply, sepParams] at hs0 hs1 hb; norm_num at hs0 hs1 hb
  have he0 : evSet sepParams.comm 0 = {0} := by ext u; fin_cases u; simp [mem_evSet_iff, sepParams]
  have he1 : evSet sepParams.comm 1 = ∅ := by ext u; fin_cases u; simp [mem_evSet_iff, sepParams]
  have hev00 := hC.ev_export_eq 0 0; have hev10 := hC.ev_export_eq 1 0
  have hev01 := hC.ev_export_eq 0 1; have hev11 := hC.ev_export_eq 1 1
  rw [he0, Finset.sum_singleton] at hev00 hev01; rw [he1, Finset.sum_empty] at hev10 hev11
  have hac : ∀ i t, C.pAC i t = 0 := fun i t ↦
    le_antisymm (by have := hC.ac_bounds i t; simp only [sepParams] at this; linarith)
      (by have := hC.ac_bounds i t; simp only [sepParams] at this; linarith)
  have hr : ∀ i t, C.pRenew i t = 0 := fun i t ↦
    le_antisymm (by have := hC.renew_bounds i t; simp only [sepParams] at this; linarith)
      (hC.renew_bounds i t).1
  have hrc00 := hC.rc_export_eq 0 0; have hrc10 := hC.rc_export_eq 1 0
  have hrc01 := hC.rc_export_eq 0 1; have hrc11 := hC.rc_export_eq 1 1
  simp only [hac, hr, hev10, hev11, sepParams] at hrc00 hrc10 hrc01 hrc11
  norm_num at hrc00 hrc10 hrc01 hrc11
  exact ⟨by linarith, hev10, hev11, by linarith, hac, hr,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma sepParams_bounds {X : StackingVars 2 1 2} :
    let g0 := X.comm.pGrid 0 0 + X.comm.pGrid 1 0
    let g1 := X.comm.pGrid 0 1 + X.comm.pGrid 1 1
    let v0 := X.pV2G 0 0 + X.pV2G 1 0
    (IsWithoutV2GFeasible sepParams X →
      2.1 ≤ 0.3 * g0 - 0.22 * v0 ∧ 7.8 ≤ 0.2 * (g0 + g1) + 0.8 * g0 - 0.22 * v0) ∧
    (IsWithoutETFeasible sepParams X →
      1.82 ≤ 0.3 * g0 - 0.22 * v0 ∧ 8.52 ≤ 0.2 * (g0 + g1) + 0.8 * g0 - 0.22 * v0) ∧
    (IsWithoutV2BFeasible sepParams X →
      1.82 ≤ 0.3 * g0 - 0.22 * v0 ∧ 9.32 ≤ 0.2 * (g0 + g1) + 0.8 * g0 - 0.22 * v0) ∧
    (IsV2BAloneFeasible sepParams X →
      2.7 ≤ 0.3 * g0 - 0.22 * v0 ∧ 9.4 ≤ 0.2 * (g0 + g1) + 0.8 * g0 - 0.22 * v0) := by
  intro g0 g1 v0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hev0, _, _, hev_sum, _, _, hrc00, hrc10, hrc01, hrc11⟩ :=
      sepParams_comm_facts h.1.1.community
    have hc10 := ((h.1.1.conditional_balance 1 0).2 (by linarith)).2
    have hv2g0 : X.pV2G 0 0 = 0 := by rw [h.2]; rfl
    have hv2g1 : X.pV2G 1 0 = 0 := by rw [h.2]; rfl
    have hg00 := (h.1.1.community.grid_bounds 0 0).1
    have hg01 := (h.1.1.community.grid_bounds 0 1).1
    have hg11 := (h.1.1.community.grid_bounds 1 1).1
    have hetb10 := (h.1.1.etb_bounds 1 0).2; simp only [sepParams] at hetb10
    have het0 := h.1.1.et_balance 0; have het1 := h.1.1.et_balance 1
    rw [etMarketBalance_iff] at het0 het1; simp only [Fin.sum_univ_two] at het0 het1
    have hets10 : X.pETs 1 0 = 0 := by
      have := ((h.1.1.conditional_balance 1 0).2 (by linarith)).1
      linarith [(h.1.1.v2g_bounds 1 0).1, (h.1.1.ets_bounds 1 0).1]
    have hets11 : X.pETs 1 1 = 0 := by
      have := ((h.1.1.conditional_balance 1 1).2 (by linarith)).1
      linarith [(h.1.1.v2g_bounds 1 1).1, (h.1.1.ets_bounds 1 1).1]
    have hetb00 := (h.1.1.etb_bounds 0 0).1; have hetb11 := (h.1.1.etb_bounds 1 1).1
    have hc11 := ((h.1.1.conditional_balance 1 1).2 (by linarith)).2
    have hetb10_nn := (h.1.1.etb_bounds 1 0).1
    have hets00_cap := (h.1.1.ets_bounds 0 0).2; simp only [sepParams] at hets00_cap
    obtain ⟨hbal0_eq, hg0_ge⟩ :
        X.comm.pGrid 0 0 + X.pETb 0 0 - X.pETs 0 0 = 2 - X.comm.pEVEx 0 0 ∧ 7 ≤ g0 := by
      dsimp [g0]
      rcases le_or_gt (X.comm.pRcEx 0 0) 0 with hle | hgt
      · have := ((h.1.1.conditional_balance 0 0).2 hle).2
        have := ((h.1.1.conditional_balance 0 0).2 hle).1
        exact ⟨by linarith, by linarith⟩
      · have := ((h.1.1.conditional_balance 0 0).1 hgt).1
        have := ((h.1.1.conditional_balance 0 0).1 hgt).2
        exact ⟨by linarith, by linarith⟩
    have hbal1 : 0 ≤ X.comm.pGrid 0 1 + X.comm.pGrid 1 1 + X.comm.pEVEx 0 1 := by
      rcases le_or_gt (X.comm.pRcEx 0 1) 0 with hle | hgt
      · have := ((h.1.1.conditional_balance 0 1).2 hle).2
        have hets01 : X.pETs 0 1 = 0 := by
          have := ((h.1.1.conditional_balance 0 1).2 hle).1
          linarith [(h.1.1.v2g_bounds 0 1).1, (h.1.1.ets_bounds 0 1).1]
        linarith
      · have := ((h.1.1.conditional_balance 0 1).1 hgt).1
        have hv01 : X.pV2G 0 1 = 0 := by rw [h.2]; rfl
        have hetb01 := (h.1.1.etb_bounds 0 1).1
        linarith
    have hg_sum : 11 ≤ g0 + g1 := by dsimp [g0, g1]; linarith
    dsimp [g0, g1, v0] at *; exact ⟨by linarith, by linarith⟩
  · obtain ⟨hev0, _, _, hev_sum, _, _, hrc00, hrc10, hrc01, _⟩ :=
      sepParams_comm_facts h.1.1.community
    have hc10 := ((h.1.1.conditional_balance 1 0).2 (by linarith)).2
    have hc10v := ((h.1.1.conditional_balance 1 0).2 (by linarith)).1
    have hets00 : X.pETs 0 0 = 0 := by rw [h.2.1]; rfl
    have hets10 : X.pETs 1 0 = 0 := by rw [h.2.1]; rfl
    have hetb10 : X.pETb 1 0 = 0 := by rw [h.2.2]; rfl
    have hetb00 : X.pETb 0 0 = 0 := by rw [h.2.2]; rfl
    have hetb01 : X.pETb 0 1 = 0 := by rw [h.2.2]; rfl
    have hg00 := (h.1.1.community.grid_bounds 0 0).1
    have hg01 := (h.1.1.community.grid_bounds 0 1).1
    have hg11 := (h.1.1.community.grid_bounds 1 1).1
    have hv10 := (h.1.1.v2g_bounds 1 0).1; have hv00 := (h.1.1.v2g_bounds 0 0).1
    have hv0_bounds : X.pV2G 0 0 ≤ 4 ∧ 2 ≤ X.comm.pGrid 0 0 + X.comm.pGrid 0 1 := by
      rcases le_or_gt (X.comm.pRcEx 0 0) 0 with hle | hgt
      · have := ((h.1.1.conditional_balance 0 0).2 hle).1
        have := ((h.1.1.conditional_balance 0 0).2 hle).2
        have : 0 ≤ X.comm.pGrid 0 1 + X.comm.pEVEx 0 1 := by
          rcases le_or_gt (X.comm.pRcEx 0 1) 0 with hle1 | hgt1
          · have := ((h.1.1.conditional_balance 0 1).2 hle1).2; linarith
          · linarith
        exact ⟨by linarith, by linarith⟩
      · have := ((h.1.1.conditional_balance 0 0).1 hgt).1
        have hle1 : X.comm.pRcEx 0 1 ≤ 0 := by linarith
        have := ((h.1.1.conditional_balance 0 1).2 hle1).2
        exact ⟨by linarith, by linarith⟩
    dsimp [g0, g1, v0] at *; exact ⟨by linarith, by linarith⟩
  · obtain ⟨hev0, hev10, hev11, hev_sum, hac, hr, _, _, _, _⟩ := sepParams_comm_facts h.1
    have hs00 := h.2.2.2.2.2.2.2.2.2.2 0 0; have hs10 := h.2.2.2.2.2.2.2.2.2.2 1 0
    have hs01 := h.2.2.2.2.2.2.2.2.2.2 0 1; have hs11 := h.2.2.2.2.2.2.2.2.2.2 1 1
    have het0 := h.2.2.2.2.2.2.2.2.1 0; have het1 := h.2.2.2.2.2.2.2.2.1 1
    rw [etMarketBalance_iff] at het0 het1; simp only [Fin.sum_univ_two] at het0 het1
    have hv00_nn := (h.2.2.2.2.2.1 0 0).1; have hv10_nn := (h.2.2.2.2.2.1 1 0).1
    have hv01_nn := (h.2.2.2.2.2.1 0 1).1; have hv11_nn := (h.2.2.2.2.2.1 1 1).1
    have hets00_nn := (h.2.2.2.2.2.2.1 0 0).1; have hets10_nn := (h.2.2.2.2.2.2.1 1 0).1
    have hets01_nn := (h.2.2.2.2.2.2.1 0 1).1; have hets11_nn := (h.2.2.2.2.2.2.1 1 1).1
    have hets00_cap := (h.2.2.2.2.2.2.1 0 0).2
    have hetb00_nn := (h.2.2.2.2.2.2.2.1 0 0).1; have hetb10_nn := (h.2.2.2.2.2.2.2.1 1 0).1
    have hetb01_nn := (h.2.2.2.2.2.2.2.1 0 1).1; have hetb11_nn := (h.2.2.2.2.2.2.2.1 1 1).1
    have hcomp00 := h.2.2.2.2.2.2.2.2.2.1 0 0
    have hg00 := (h.1.grid_bounds 0 0).1; have hg01 := (h.1.grid_bounds 0 1).1
    have hg11 := (h.1.grid_bounds 1 1).1
    simp only [hev10, hac, hr, sepParams, lt_self_iff_false, ↓reduceIte] at hs00 hs10
    simp only [hev11, hac, hr, sepParams, lt_self_iff_false, ↓reduceIte] at hs01 hs11 hets00_cap
    norm_num at hs00 hs10 hs01 hs11 hets00_cap; dsimp [g0, g1, v0] at *
    split_ifs at hs00 with hp0
    · have hetb00_z : X.pETb 0 0 = 0 := by
        rcases mul_eq_zero.mp hcomp00 with h1 | h2
        · linarith [hs00.1]
        · exact h2
      have hnp1 : ¬ 0 < X.comm.pEVEx 0 1 := by linarith
      simp only [hnp1, ↓reduceIte] at hs01
      exact ⟨by linarith, by linarith⟩
    · split_ifs at hs01 with hp1
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
  · obtain ⟨_, _, _, hev_sum, _, _, hrc00, hrc10, hrc01, _⟩ := sepParams_comm_facts h.1
    have hg00_eq := h.2.2.2.2.2.2.2 0 0; have hg10_eq := h.2.2.2.2.2.2.2 1 0
    have hg01_eq := h.2.2.2.2.2.2.2 0 1
    have hg00 := (h.1.grid_bounds 0 0).1; have hg11 := (h.1.grid_bounds 1 1).1
    have hv2g0 : X.pV2G 0 0 = 0 := by rw [h.2.2.1]; rfl
    have hv2g1 : X.pV2G 1 0 = 0 := by rw [h.2.2.1]; rfl
    dsimp [g0, g1, v0] at *; exact ⟨by linarith, by linarith⟩

/-- Strict TOU separation witness: there exist physical parameters `S` with Mid-Market Rate local
pricing and a coupled V2X value-stacking trajectory `X_vs` under which all eight baseline feasible
sets are nonempty and `horizonCostTOU S X_vs` is strictly lower than every feasible trajectory of
all eight baseline models. -/
theorem v2x_strictly_beats_baselines_TOU_witness :
    ∃ (S : StackingParams 2 1 2) (X_vs : StackingVars 2 1 2),
      IsPhysicalStackingParams S ∧ IsMidMarketETPrice S ∧ IsVSCoupledFeasible S X_vs ∧
      (∃ X, IsChargeOnlyFeasible S X) ∧
      (∀ X, IsChargeOnlyFeasible S X → horizonCostTOU S X_vs < horizonCostTOU S X) ∧
      (∀ X, IsWithoutV2GFeasible S X → horizonCostTOU S X_vs < horizonCostTOU S X) ∧
      (∀ X, IsWithoutETFeasible S X → horizonCostTOU S X_vs < horizonCostTOU S X) ∧
      (∀ X, IsWithoutV2BFeasible S X → horizonCostTOU S X_vs < horizonCostTOU S X) ∧
      (∀ X, IsV2BAloneFeasible S X → horizonCostTOU S X_vs < horizonCostTOU S X) ∧
      (∀ X, IsV2BAloneNetworkFeasible S X → horizonCostTOU S X_vs < horizonCostTOU S X) ∧
      (∀ X, IsV2GAloneFeasible S X → horizonCostTOU S X_vs < horizonCostTOU S X) ∧
      (∀ X, IsETAloneFeasible S X → horizonCostTOU S X_vs < horizonCostTOU S X) := by
  obtain ⟨hphys, hmmr, hvs, hch, htou, _⟩ := sepParams_props
  have hcost_eq : ∀ X : StackingVars 2 1 2, horizonCostTOU sepParams X =
      0.3 * (X.comm.pGrid 0 0 + X.comm.pGrid 1 0) -
        0.22 * (X.pV2G 0 0 + X.pV2G 1 0) := fun X ↦ by
    simp only [horizonCostTOU_apply, slotCostTOU_apply, gridCostAtTOU_apply,
      batteryDegradationCostAt_apply, discomfortCostAt_apply, v2gRevenueAt_apply,
      Fin.sum_univ_two]
    norm_num [sepParams]; ring
  refine ⟨sepParams, sepWitnessVS, hphys, hmmr, hvs, ⟨sepWitnessCh, hch⟩,
    fun X h ↦ by
      rw [htou, hcost_eq]
      linarith [((sepParams_bounds (X := X)).2.2.2 h.v2bAloneNetwork.v2bAlone).1],
    fun X h ↦ by rw [htou, hcost_eq]; linarith [((sepParams_bounds (X := X)).1 h).1],
    fun X h ↦ by rw [htou, hcost_eq]; linarith [((sepParams_bounds (X := X)).2.1 h).1],
    fun X h ↦ by rw [htou, hcost_eq]; linarith [((sepParams_bounds (X := X)).2.2.1 h).1],
    fun X h ↦ by rw [htou, hcost_eq]; linarith [((sepParams_bounds (X := X)).2.2.2 h).1],
    fun X h ↦ by rw [htou, hcost_eq]; linarith [((sepParams_bounds (X := X)).2.2.2 h.v2bAlone).1],
    fun X h ↦ by
      rw [htou, hcost_eq]; linarith [((sepParams_bounds (X := X)).2.2.1 (h.withoutV2B hphys)).1],
    fun X h ↦ by
      rw [htou, hcost_eq]; linarith [((sepParams_bounds (X := X)).2.2.1 (h.withoutV2B hphys)).1]⟩

/-- Strict TPT separation witness: there exist physical parameters `S` with Mid-Market Rate local
pricing and a coupled V2X value-stacking trajectory `X_vs` under which all eight baseline feasible
sets are nonempty and `horizonCostTPT S X_vs` is strictly lower than every feasible trajectory of
all eight baseline models. -/
theorem v2x_strictly_beats_baselines_TPT_witness :
    ∃ (S : StackingParams 2 1 2) (X_vs : StackingVars 2 1 2),
      IsPhysicalStackingParams S ∧ IsMidMarketETPrice S ∧ IsVSCoupledFeasible S X_vs ∧
      (∃ X, IsChargeOnlyFeasible S X) ∧
      (∀ X, IsChargeOnlyFeasible S X → horizonCostTPT S X_vs < horizonCostTPT S X) ∧
      (∀ X, IsWithoutV2GFeasible S X → horizonCostTPT S X_vs < horizonCostTPT S X) ∧
      (∀ X, IsWithoutETFeasible S X → horizonCostTPT S X_vs < horizonCostTPT S X) ∧
      (∀ X, IsWithoutV2BFeasible S X → horizonCostTPT S X_vs < horizonCostTPT S X) ∧
      (∀ X, IsV2BAloneFeasible S X → horizonCostTPT S X_vs < horizonCostTPT S X) ∧
      (∀ X, IsV2BAloneNetworkFeasible S X → horizonCostTPT S X_vs < horizonCostTPT S X) ∧
      (∀ X, IsV2GAloneFeasible S X → horizonCostTPT S X_vs < horizonCostTPT S X) ∧
      (∀ X, IsETAloneFeasible S X → horizonCostTPT S X_vs < horizonCostTPT S X) := by
  obtain ⟨hphys, hmmr, hvs, hch, _, htpt⟩ := sepParams_props
  have hcost_ge : ∀ X : StackingVars 2 1 2,
      0.2 * ((X.comm.pGrid 0 0 + X.comm.pGrid 1 0) + (X.comm.pGrid 0 1 + X.comm.pGrid 1 1)) +
        0.8 * (X.comm.pGrid 0 0 + X.comm.pGrid 1 0) - 0.22 * (X.pV2G 0 0 + X.pV2G 1 0) ≤
        horizonCostTPT sepParams X := fun X ↦ by
    have hp : X.comm.pGrid 0 0 + X.comm.pGrid 1 0 ≤ tptPeakDemand X.comm := by
      simpa only [Fin.sum_univ_two] using le_tptPeakDemand X.comm 0
    have hexp : horizonCostTPT sepParams X =
        0.2 * ((X.comm.pGrid 0 0 + X.comm.pGrid 1 0) + (X.comm.pGrid 0 1 + X.comm.pGrid 1 1)) +
          0.8 * tptPeakDemand X.comm - 0.22 * (X.pV2G 0 0 + X.pV2G 1 0) := by
      simp only [horizonCostTPT_apply, totalGridCostTPT_eq_sum_energy_add_peak,
        tptEnergyCostAt_apply, batteryDegradationCostAt_apply, discomfortCostAt_apply,
        v2gRevenueAt_apply, Fin.sum_univ_two]
      norm_num [sepParams]; ring
    rw [hexp]; linarith
  refine ⟨sepParams, sepWitnessVS, hphys, hmmr, hvs, ⟨sepWitnessCh, hch⟩,
    fun X h ↦ by
      rw [htpt]
      linarith [hcost_ge X, ((sepParams_bounds (X := X)).2.2.2 h.v2bAloneNetwork.v2bAlone).2],
    fun X h ↦ by rw [htpt]; linarith [hcost_ge X, ((sepParams_bounds (X := X)).1 h).2],
    fun X h ↦ by rw [htpt]; linarith [hcost_ge X, ((sepParams_bounds (X := X)).2.1 h).2],
    fun X h ↦ by rw [htpt]; linarith [hcost_ge X, ((sepParams_bounds (X := X)).2.2.1 h).2],
    fun X h ↦ by rw [htpt]; linarith [hcost_ge X, ((sepParams_bounds (X := X)).2.2.2 h).2],
    fun X h ↦ by rw [htpt]; linarith [hcost_ge X, ((sepParams_bounds (X := X)).2.2.2 h.v2bAlone).2],
    fun X h ↦ by
      rw [htpt]; linarith [hcost_ge X, ((sepParams_bounds (X := X)).2.2.1 (h.withoutV2B hphys)).2],
    fun X h ↦ by
      rw [htpt]; linarith [hcost_ge X, ((sepParams_bounds (X := X)).2.2.1 (h.withoutV2B hphys)).2]⟩

end SeparationWitnesses

end Papers.arxiv_2502_09290

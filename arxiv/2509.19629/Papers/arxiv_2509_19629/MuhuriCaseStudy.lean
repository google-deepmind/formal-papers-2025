module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nahid Sultana, M. M. Rizvi, G. M. Wali Ullah,
and Micah Nehring, "A Multiobjective Optimization Framework for Irrigation Water Allocation",
arXiv:2509.19629, https://arxiv.org/abs/2509.19629v3. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical models, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import Papers.arxiv_2509_19629.Scalarization
public import Papers.arxiv_2509_19629.TradeoffTheory

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Muhuri Irrigation Project Case Studies, Full EFD Trade-Off Frontier, and Discrepancy Witnesses

Formalizes the Muhuri Irrigation Project (MIP) 10-crop, 12-month case studies (Section 6
`\label{NuExp}`, Case Study 6.1 `\label{ex1}`, Tables `\label{table:ex1a}`–`\label{table:ex1c}`;
Section 7 `\label{MOP}`, Case Study 7.1 `\label{ex2}`), the complete `[0, 1200]` GL Pareto
trade-off frontier, and intended-domain discrepancy witnesses from
`MOPWA.tex` (`arXiv:2509.19629`):

- **Calibrated domain (`Fin 10` crops × `Fin 12` months)**: `IsMuhuriCalibratedBasin`, Tables 1–3
  (`muhuriTable1Alloc`–`muhuriTable3Alloc`), and target-capped repair `muhuriTable3RepairedAlloc`.
- **Universal calibrated theorems**: proves `theoreticalMaxEFD = 1200` GL,
  `35 / theoreticalMaxEFD < 3 / 100`, the `88800000` AUD profit drop from Table 1 to Table 2,
  Table 1-to-Table 2 optimality transfer, and universal Pareto domination of Table 3.
- **Benchmark basin & `[0, 1200]` GL frontier**: `muhuriBenchmarkBasin` and `muhuriParetoAlloc`
  establish exact reported profits (`1496800000`, `1408000000`, `274200000` AUD), strict unique
  optimality of Tables 1–2, strong LP duality, `tradeoffProfit S δ = 1408000000 + 74000 * δ`, full
  `[0, 1200]` GL coverage, `(P_w^k)` recovery, and all three concrete discrepancy counterexamples.

## Main declarations

* `Papers.arxiv_2509_19629.IsMuhuriCalibratedBasin`,
  `Papers.arxiv_2509_19629.muhuriTable1Alloc`,
  `Papers.arxiv_2509_19629.muhuriTable2Alloc`, `Papers.arxiv_2509_19629.muhuriTable3Alloc`,
  `Papers.arxiv_2509_19629.muhuriTable3RepairedAlloc`.
* `Papers.arxiv_2509_19629.IsMuhuriCalibratedBasin.theoreticalMaxEFD_eq`,
  `Papers.arxiv_2509_19629.IsMuhuriCalibratedBasin.ullahNehring_efd_ratio_lt`,
  `Papers.arxiv_2509_19629.IsMuhuriCalibratedBasin.netBenefit_table1_sub_table2`,
  `Papers.arxiv_2509_19629.IsMuhuriCalibratedBasin.table2_opt_of_table1_boxOpt`,
  `Papers.arxiv_2509_19629.IsMuhuriCalibratedBasin.table3_not_efficient`,
  `Papers.arxiv_2509_19629.IsMuhuriCalibratedBasin.table3_not_boxEfficient`.
* `Papers.arxiv_2509_19629.muhuriBenchmarkBasin`,
  `Papers.arxiv_2509_19629.isMuhuriCalibratedBasin_muhuriBenchmarkBasin`,
  `Papers.arxiv_2509_19629.isBoxModel1Opt_muhuriBenchmark_table1`,
  `Papers.arxiv_2509_19629.netBenefit_muhuriBenchmark_lt_table1_of_ne`,
  `Papers.arxiv_2509_19629.isBoxModel1TargetOpt_muhuriBenchmark_table2`,
  `Papers.arxiv_2509_19629.netBenefit_muhuriBenchmark_lt_table2_of_ne`,
  `Papers.arxiv_2509_19629.muhuriBenchmark_exists_isModel1Opt_and_dual`.
* `Papers.arxiv_2509_19629.muhuriParetoAlloc`,
  `Papers.arxiv_2509_19629.isModel3EfficientOn_muhuriParetoAlloc`,
  `Papers.arxiv_2509_19629.tradeoffProfit_muhuriBenchmark_eq`,
  `Papers.arxiv_2509_19629.muhuriBenchmark_efd_image_efficient`,
  `Papers.arxiv_2509_19629.muhuriParetoAlloc_exists_repairedOpt`.
* `Papers.arxiv_2509_19629.muhuriBenchmark_table3_not_isModel3Efficient`,
  `Papers.arxiv_2509_19629.muhuriBenchmark_printed_subproblems_discrepancy`,
  `Papers.arxiv_2509_19629.muhuriBenchmark_algOne_filtering_discrepancy`.

## Source correspondence

* `MOPWA.tex` (`arXiv:2509.19629`), Section 5 (`\label{Moo}`,
  `\label{eqmathemodel1}`–`\label{eqmathemodel3}`), Section 6
  (`\label{NuExp}`, `\label{table:ex1a}`–`\label{table:ex1c}`),
  Section 7, and Appendix.

## Formalization Notes

Formalizes intended-domain counterexamples and repairs for three discrepancies (`arXiv:2509.19629`):
(1) Table 3 (`\label{table:ex1c}`, `E_m = 200` GL) solves Model 2 and is weakly efficient, but is
Pareto-dominated in Model 3 by `E_m = 100` GL (`88800000` AUD higher profit at zero EFD); (2)
printed unshifted `f₁` in `\eqref{nchep1}`–`\eqref{nchep2}` leaves `(P_w^2)` empty at equal weights
and minimizes profit in `(P_w^1)`, whereas utopia-shifted `(-f₁, f₂)` recovers the Pareto front;
and (3) Algorithm 1 Step 4(b)(i) (`x̄₁ = x̄₂`) can retain a dominated weakly efficient point before
global filtering, while line 566 ("discarding any non-dominated points") inverts Step 4(b)(ii).
-/

@[expose] public section

namespace Papers.arxiv_2509_19629

open Multiobjective LinearProgramming

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) = _; ring

private lemma sum_fin12 (f : Fin 12 → ℝ) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
    (f 10 + (f 11 + 0))))))))))) = _; ring

private lemma sum_const_fin12 (c : ℝ) : ∑ _ : Fin 12, c = 12 * c := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

private lemma biObjective_lt_of_lt_of_le {C M : Type*} [Fintype C] [Fintype M]
    (b : IrrigationBasin C M) {p q : (C → ℝ) × (M → ℝ)}
    (hnb : b.netBenefit q < b.netBenefit p) (hefd : b.envFlowDeficit p.2 ≤ b.envFlowDeficit q.2) :
    b.biObjective p < b.biObjective q := by
  rw [Pi.lt_def, Pi.le_def, Fin.forall_fin_two, b.biObjective_zero, b.biObjective_zero,
    b.biObjective_one, b.biObjective_one]
  exact ⟨⟨neg_le_neg hnb.le, hefd⟩, 0, by rw [b.biObjective_zero, b.biObjective_zero]; linarith⟩

private lemma isModel3WeaklyEfficientOn_of_efd_zero {C M : Type*} [Fintype C] [Fintype M]
    (b : IrrigationBasin C M) {S : Set ((C → ℝ) × (M → ℝ))} {p : (C → ℝ) × (M → ℝ)}
    (hp : p ∈ S) (hefd : b.envFlowDeficit p.2 = 0) :
    b.IsModel3WeaklyEfficientOn S p := by
  rw [b.isModel3WeaklyEfficientOn_iff]
  refine isWeaklyEfficient_of_isMinOn_coord 1 hp fun q _ ↦ ?_
  simp only [b.biObjective_one, hefd]; exact b.envFlowDeficit_nonneg q.2

private lemma isBoxModel2Opt_of_efd_zero {C M : Type*} [Fintype C] [Fintype M]
    (b : IrrigationBasin C M) {a c : ℝ} {p : (C → ℝ) × (M → ℝ)}
    (hp : p ∈ b.boxFeasibleSet a c) (hefd : b.envFlowDeficit p.2 = 0) :
    b.IsBoxModel2Opt a c p := by
  rw [b.isBoxModel2Opt_iff]; refine ⟨hp, fun q _ ↦ ?_⟩
  change b.envFlowDeficit p.2 ≤ b.envFlowDeficit q.2; rw [hefd]; exact b.envFlowDeficit_nonneg q.2

/-! ### Muhuri Case Study calibration and Table 1–3 allocations -/

section MuhuriCalibrationAndTables

/-- Calibration predicate for the Muhuri Irrigation Project case studies (`Fin 10` crops × `Fin 12`
months): `totalArea = 23076`, `totalPump = 50`, `minArea = 1000`, `pumpCost = 100000`,
`surfCost = 26000`, and `targetEnvFlow m = 100`. -/
def IsMuhuriCalibratedBasin (b : IrrigationBasin (Fin 10) (Fin 12)) : Prop :=
  b.totalArea = 23076 ∧ b.totalPump = 50 ∧ b.minArea = 1000 ∧
    b.pumpCost = 100000 ∧ b.surfCost = 26000 ∧ ∀ m : Fin 12, b.targetEnvFlow m = 100
theorem isMuhuriCalibratedBasin_def (b : IrrigationBasin (Fin 10) (Fin 12)) :
    IsMuhuriCalibratedBasin b =
      (b.totalArea = 23076 ∧ b.totalPump = 50 ∧ b.minArea = 1000 ∧
        b.pumpCost = 100000 ∧ b.surfCost = 26000 ∧ ∀ m : Fin 12, b.targetEnvFlow m = 100) := rfl
@[simp, grind =]
theorem isMuhuriCalibratedBasin_iff {b : IrrigationBasin (Fin 10) (Fin 12)} :
    IsMuhuriCalibratedBasin b ↔
      b.totalArea = 23076 ∧ b.totalPump = 50 ∧ b.minArea = 1000 ∧
        b.pumpCost = 100000 ∧ b.surfCost = 26000 ∧ ∀ m : Fin 12, b.targetEnvFlow m = 100 := Iff.rfl

/-- Crop area vector `X_c` (in ha) reported in Tables 1 and 2 (`23076` ha total across 10 crops). -/
def muhuriCropsTable1 : Fin 10 → ℝ :=
  ![1000, 1000, 1000, 1000, 2076, 1000, 1000, 5000, 5000, 5000]
theorem muhuriCropsTable1_def :
    muhuriCropsTable1 = ![1000, 1000, 1000, 1000, 2076, 1000, 1000, 5000, 5000, 5000] := rfl
/-- Uniform minimum-area crop vector `X_c = 1000` ha reported in Table 3 (`10000` ha total). -/
def muhuriCropsTable3 : Fin 10 → ℝ := fun _ ↦ 1000
theorem muhuriCropsTable3_def : muhuriCropsTable3 = fun _ ↦ 1000 := rfl
@[simp, grind =] theorem muhuriCropsTable3_apply (c : Fin 10) : muhuriCropsTable3 c = 1000 := rfl
/-- Zero monthly environmental flow vector `Env.Flow_m = 0` GL reported in Table 1. -/
def muhuriFlowTable1 : Fin 12 → ℝ := 0
theorem muhuriFlowTable1_def : muhuriFlowTable1 = 0 := rfl
@[simp, grind =] theorem muhuriFlowTable1_apply (m : Fin 12) : muhuriFlowTable1 m = 0 := rfl
/-- Target-matching monthly environmental flow vector `Env.Flow_m = 100` GL reported in Table 2. -/
def muhuriFlowTable2 : Fin 12 → ℝ := fun _ ↦ 100
theorem muhuriFlowTable2_def : muhuriFlowTable2 = fun _ ↦ 100 := rfl
@[simp, grind =] theorem muhuriFlowTable2_apply (m : Fin 12) : muhuriFlowTable2 m = 100 := rfl
/-- Surplus monthly environmental flow vector `Env.Flow_m = 200` GL reported in Table 3. -/
def muhuriFlowTable3 : Fin 12 → ℝ := fun _ ↦ 200
theorem muhuriFlowTable3_def : muhuriFlowTable3 = fun _ ↦ 200 := rfl
@[simp, grind =] theorem muhuriFlowTable3_apply (m : Fin 12) : muhuriFlowTable3 m = 200 := rfl

/-- Full decision pair `(X_c, Env.Flow_m)` reported in Table 1 for Model 1. -/
def muhuriTable1Alloc : (Fin 10 → ℝ) × (Fin 12 → ℝ) := (muhuriCropsTable1, muhuriFlowTable1)
theorem muhuriTable1Alloc_def : muhuriTable1Alloc = (muhuriCropsTable1, muhuriFlowTable1) := rfl
@[simp, grind =] theorem muhuriTable1Alloc_fst : muhuriTable1Alloc.1 = muhuriCropsTable1 := rfl
@[simp, grind =] theorem muhuriTable1Alloc_snd : muhuriTable1Alloc.2 = muhuriFlowTable1 := rfl
/-- Full decision pair `(X_c, Env.Flow_m)` reported in Table 2 under target flow constraint. -/
def muhuriTable2Alloc : (Fin 10 → ℝ) × (Fin 12 → ℝ) := (muhuriCropsTable1, muhuriFlowTable2)
theorem muhuriTable2Alloc_def : muhuriTable2Alloc = (muhuriCropsTable1, muhuriFlowTable2) := rfl
@[simp, grind =] theorem muhuriTable2Alloc_fst : muhuriTable2Alloc.1 = muhuriCropsTable1 := rfl
@[simp, grind =] theorem muhuriTable2Alloc_snd : muhuriTable2Alloc.2 = muhuriFlowTable2 := rfl
/-- Full decision pair `(X_c, Env.Flow_m)` reported in Table 3 (`X_c = 1000`, `E_m = 200`). -/
def muhuriTable3Alloc : (Fin 10 → ℝ) × (Fin 12 → ℝ) := (muhuriCropsTable3, muhuriFlowTable3)
theorem muhuriTable3Alloc_def : muhuriTable3Alloc = (muhuriCropsTable3, muhuriFlowTable3) := rfl
@[simp, grind =] theorem muhuriTable3Alloc_fst : muhuriTable3Alloc.1 = muhuriCropsTable3 := rfl
@[simp, grind =] theorem muhuriTable3Alloc_snd : muhuriTable3Alloc.2 = muhuriFlowTable3 := rfl
/-- Target-capped repair of Table 3 (`X_c = 1000`, `E_m = 100`). -/
def muhuriTable3RepairedAlloc : (Fin 10 → ℝ) × (Fin 12 → ℝ) :=
  (muhuriCropsTable3, muhuriFlowTable2)
theorem muhuriTable3RepairedAlloc_def :
    muhuriTable3RepairedAlloc = (muhuriCropsTable3, muhuriFlowTable2) := rfl
@[simp, grind =]
theorem muhuriTable3RepairedAlloc_fst : muhuriTable3RepairedAlloc.1 = muhuriCropsTable3 := rfl
@[simp, grind =]
theorem muhuriTable3RepairedAlloc_snd : muhuriTable3RepairedAlloc.2 = muhuriFlowTable2 := rfl

/-- The crop areas in Tables 1 and 2 exhaust the exact Muhuri cultivable land budget `23076` ha. -/
theorem sum_muhuriCropsTable1 : ∑ c : Fin 10, muhuriCropsTable1 c = 23076 := by
  rw [sum_fin10, muhuriCropsTable1_def]; norm_num

/-- Every crop area in Tables 1 and 2 lies within `[1000, 5000]` ha. -/
theorem muhuriCropsTable1_bounds (c : Fin 10) :
    1000 ≤ muhuriCropsTable1 c ∧ muhuriCropsTable1 c ≤ 5000 := by
  rw [muhuriCropsTable1_def]; fin_cases c <;> norm_num

/-- The crop areas in Table 3 sum to `10000` ha. -/
theorem sum_muhuriCropsTable3 : ∑ c : Fin 10, muhuriCropsTable3 c = 10000 := by
  simp only [muhuriCropsTable3_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; norm_num

/-- Every crop area in Table 3 lies within `[1000, 5000]` ha. -/
theorem muhuriCropsTable3_bounds (c : Fin 10) :
    1000 ≤ muhuriCropsTable3 c ∧ muhuriCropsTable3 c ≤ 5000 := by
  rw [muhuriCropsTable3_apply]; norm_num

end MuhuriCalibrationAndTables

/-! ### Universal theorems over all Muhuri-calibrated basins -/

section UniversalCalibratedTheorems

variable {b : IrrigationBasin (Fin 10) (Fin 12)}

/-- Groundwater pumping (`100000` AUD/GL) strictly exceeds surface conveyance (`26000` AUD/GL) with
marginal pumping penalty `74000` AUD/GL in every Muhuri-calibrated basin. -/
theorem IsMuhuriCalibratedBasin.surfCost_lt_pumpCost (hb : IsMuhuriCalibratedBasin b) :
    b.surfCost < b.pumpCost ∧ b.pumpCost - b.surfCost = 74000 := by
  rcases hb with ⟨-, -, -, hpump, hsurf, -⟩; rw [hpump, hsurf]; norm_num

/-- In every Muhuri-calibrated basin, `b.targetEnvFlow` equals `muhuriFlowTable2`. -/
theorem IsMuhuriCalibratedBasin.targetEnvFlow_eq_table2 (hb : IsMuhuriCalibratedBasin b) :
    b.targetEnvFlow = muhuriFlowTable2 :=
  funext fun m ↦ (hb.2.2.2.2.2 m).trans (muhuriFlowTable2_apply m).symm

/-- Every Muhuri-calibrated basin has theoretical maximum annual EFD equal to `1200` GL. -/
theorem IsMuhuriCalibratedBasin.theoreticalMaxEFD_eq (hb : IsMuhuriCalibratedBasin b) :
    b.theoreticalMaxEFD = 1200 := by
  rw [b.theoreticalMaxEFD_def]
  have htar : ∀ m : Fin 12, max (b.targetEnvFlow m) 0 = 100 := fun m ↦ by
    rw [hb.2.2.2.2.2 m]; norm_num
  simp only [htar, sum_const_fin12]; norm_num

/-- `35` GL represents strictly less than `3%` of the `1200` GL theoretical annual deficit range. -/
theorem IsMuhuriCalibratedBasin.ullahNehring_efd_ratio_lt (hb : IsMuhuriCalibratedBasin b) :
    35 / b.theoreticalMaxEFD < 3 / 100 := by rw [hb.theoreticalMaxEFD_eq]; norm_num

/-- Table 1 (`E_m = 0`) attains the full `1200` GL annual environmental flow deficiency. -/
theorem IsMuhuriCalibratedBasin.envFlowDeficit_table1 (hb : IsMuhuriCalibratedBasin b) :
    b.envFlowDeficit muhuriFlowTable1 = 1200 := by
  rw [muhuriFlowTable1_def, b.envFlowDeficit_zero, hb.theoreticalMaxEFD_eq]

/-- Table 2 (`E_m = 100`) achieves zero annual environmental flow deficiency. -/
theorem IsMuhuriCalibratedBasin.envFlowDeficit_table2 (hb : IsMuhuriCalibratedBasin b) :
    b.envFlowDeficit muhuriFlowTable2 = 0 := by
  rw [b.envFlowDeficit_eq_zero_iff]; intro m; rw [hb.2.2.2.2.2 m, muhuriFlowTable2_apply]

/-- Table 3 (`E_m = 200`) achieves zero annual environmental flow deficiency. -/
theorem IsMuhuriCalibratedBasin.envFlowDeficit_table3 (hb : IsMuhuriCalibratedBasin b) :
    b.envFlowDeficit muhuriFlowTable3 = 0 := by
  rw [b.envFlowDeficit_eq_zero_iff]; intro m; rw [hb.2.2.2.2.2 m, muhuriFlowTable3_apply]; norm_num

/-- Across every Muhuri-calibrated basin, enforcing `E_m = 100` GL in Table 2 reduces net benefit
by `88800000` AUD relative to Table 1 (`E_m = 0`). -/
theorem IsMuhuriCalibratedBasin.netBenefit_table1_sub_table2 (hb : IsMuhuriCalibratedBasin b) :
    b.netBenefit muhuriTable1Alloc - b.netBenefit muhuriTable2Alloc = 88800000 := by
  rw [muhuriTable1Alloc_def, muhuriTable2Alloc_def, b.netBenefit_sub_eq_of_eq_crops,
    hb.surfCost_lt_pumpCost.2]
  simp only [muhuriFlowTable2_apply, muhuriFlowTable1_apply, sum_const_fin12]; norm_num

/-- Equivalence between Table 1 profit `1496800000` AUD and Table 2 profit `1408000000` AUD. -/
theorem IsMuhuriCalibratedBasin.netBenefit_table1_eq_iff_table2_eq
    (hb : IsMuhuriCalibratedBasin b) :
    b.netBenefit muhuriTable1Alloc = 1496800000 ↔ b.netBenefit muhuriTable2Alloc = 1408000000 := by
  have hdiff := hb.netBenefit_table1_sub_table2; constructor <;> intro h <;> linarith

/-- **Universal Table 1 to Table 2 optimality transfer** under `\eqref{tarcon}`. -/
theorem IsMuhuriCalibratedBasin.table2_opt_of_table1_boxOpt (hb : IsMuhuriCalibratedBasin b)
    (h1 : b.IsBoxModel1Opt 5000 300 muhuriTable1Alloc)
    (h2 : muhuriTable2Alloc ∈ b.boxFeasibleSet 5000 300 ∩ b.targetConstrainedSet) :
    b.IsBoxModel1TargetOpt 5000 300 muhuriTable2Alloc ∧
      b.IsBoxModel2Opt 5000 300 muhuriTable2Alloc ∧
      b.IsModel3EfficientOn (b.boxFeasibleSet 5000 300) muhuriTable2Alloc := by
  have hrep_eq : (muhuriTable1Alloc.1, b.targetEnvFlow) = muhuriTable2Alloc := by
    rw [muhuriTable1Alloc_fst, hb.targetEnvFlow_eq_table2, muhuriTable2Alloc_def]
  have htar_opt : b.IsBoxModel1TargetOpt 5000 300 muhuriTable2Alloc := by
    rw [← hrep_eq]
    exact b.isBoxModel1TargetOpt_of_isBoxModel1Opt_replace hb.surfCost_lt_pumpCost.1.le h1
      (hrep_eq.symm ▸ h2)
  exact ⟨htar_opt, isBoxModel2Opt_of_efd_zero b h2.1 hb.envFlowDeficit_table2,
    b.isBoxModel3Efficient_of_isBoxModel1TargetOpt htar_opt⟩

/-- Capping Table 3's river release from `200` to `100` GL/month (`muhuriTable3RepairedAlloc`)
raises net agricultural benefit by `88800000` AUD in every Muhuri-calibrated basin. -/
theorem IsMuhuriCalibratedBasin.netBenefit_table3Repaired_sub_table3
    (hb : IsMuhuriCalibratedBasin b) :
    b.netBenefit muhuriTable3RepairedAlloc - b.netBenefit muhuriTable3Alloc = 88800000 := by
  rw [muhuriTable3RepairedAlloc_def, muhuriTable3Alloc_def, b.netBenefit_sub_eq_of_eq_crops,
    hb.surfCost_lt_pumpCost.2]
  simp only [muhuriFlowTable3_apply, muhuriFlowTable2_apply, sum_const_fin12]; norm_num

private lemma table3Repaired_mem_target_of_table3_mem (hb : IsMuhuriCalibratedBasin b)
    (h3 : muhuriTable3Alloc ∈ b.feasibleSet) :
    muhuriTable3RepairedAlloc ∈ b.targetConstrainedSet ∧
      muhuriTable3Alloc ∈ b.targetConstrainedSet := by
  rcases b.mem_feasibleSet_iff.mp h3 with ⟨hpump, hmin, htot, hX, -⟩
  have hpump' : ∑ m : Fin 12,
      b.pumpedWater muhuriTable3RepairedAlloc.1 muhuriTable3RepairedAlloc.2 m ≤ b.totalPump := by
    rw [b.sum_pumpedWater_eq] at hpump ⊢
    have hle : ∑ m : Fin 12, muhuriFlowTable2 m ≤ ∑ m : Fin 12, muhuriFlowTable3 m :=
      Finset.sum_le_sum fun m _ ↦ by rw [muhuriFlowTable2_apply, muhuriFlowTable3_apply]; norm_num
    simp only [muhuriTable3Alloc_fst, muhuriTable3Alloc_snd] at hpump
    simp only [muhuriTable3RepairedAlloc_fst, muhuriTable3RepairedAlloc_snd]; linarith
  have hrep_feas := b.mem_feasibleSet_iff.mpr ⟨hpump', hmin, htot, hX, fun m ↦ by
    rw [muhuriTable3RepairedAlloc_snd, muhuriFlowTable2_apply]; norm_num⟩
  refine ⟨⟨hrep_feas, fun m ↦ ?_⟩, ⟨h3, fun m ↦ ?_⟩⟩
  · rw [hb.2.2.2.2.2 m, muhuriTable3RepairedAlloc_snd, muhuriFlowTable2_apply]
  · rw [hb.2.2.2.2.2 m, muhuriTable3Alloc_snd, muhuriFlowTable3_apply]; norm_num

private lemma biObjective_table3Repaired_lt_table3 (hb : IsMuhuriCalibratedBasin b) :
    b.biObjective muhuriTable3RepairedAlloc < b.biObjective muhuriTable3Alloc := by
  refine biObjective_lt_of_lt_of_le b (by linarith [hb.netBenefit_table3Repaired_sub_table3]) ?_
  rw [muhuriTable3RepairedAlloc_snd, muhuriTable3Alloc_snd, hb.envFlowDeficit_table2,
    hb.envFlowDeficit_table3]

/-- **Universal refutation and repair of Table 3** on `feasibleSet` and `targetConstrainedSet`. -/
theorem IsMuhuriCalibratedBasin.table3_not_efficient (hb : IsMuhuriCalibratedBasin b)
    (h3 : muhuriTable3Alloc ∈ b.feasibleSet) :
    muhuriTable3RepairedAlloc ∈ b.targetConstrainedSet ∧ b.IsModel2Opt muhuriTable3Alloc ∧
      b.IsModel3WeaklyEfficientOn b.feasibleSet muhuriTable3Alloc ∧
      b.IsModel3WeaklyEfficientOn b.targetConstrainedSet muhuriTable3Alloc ∧
      ¬ b.IsModel3EfficientOn b.feasibleSet muhuriTable3Alloc ∧
      ¬ b.IsModel3EfficientOn b.targetConstrainedSet muhuriTable3Alloc := by
  obtain ⟨hrep_tar, h3_tar⟩ := table3Repaired_mem_target_of_table3_mem hb h3
  have hm2 := (b.isModel2Opt_iff_mem_targetConstrainedSet ⟨muhuriTable3Alloc, h3_tar⟩).mpr h3_tar
  have hweak_feas := isModel3WeaklyEfficientOn_of_efd_zero b h3 hb.envFlowDeficit_table3
  have hlt := biObjective_table3Repaired_lt_table3 hb
  exact ⟨hrep_tar, hm2, hweak_feas, hweak_feas.of_subset b.targetConstrainedSet_subset h3_tar,
    fun hEff ↦ hEff.not_lt hrep_tar.1 hlt, fun hEff ↦ hEff.not_lt hrep_tar hlt⟩

/-- **Box-constrained universal refutation and repair of Table 3** on `boxFeasibleSet 5000 300`. -/
theorem IsMuhuriCalibratedBasin.table3_not_boxEfficient (hb : IsMuhuriCalibratedBasin b)
    (h3 : muhuriTable3Alloc ∈ b.boxFeasibleSet 5000 300) :
    muhuriTable3RepairedAlloc ∈ b.boxFeasibleSet 5000 300 ∩ b.targetConstrainedSet ∧
      b.IsBoxModel2Opt 5000 300 muhuriTable3Alloc ∧
      b.IsModel3WeaklyEfficientOn (b.boxFeasibleSet 5000 300) muhuriTable3Alloc ∧
      ¬ b.IsModel3EfficientOn (b.boxFeasibleSet 5000 300) muhuriTable3Alloc ∧
      ¬ b.IsModel3EfficientOn
        (b.boxFeasibleSet 5000 300 ∩ b.targetConstrainedSet) muhuriTable3Alloc := by
  have h3' := b.mem_boxFeasibleSet_iff.mp h3
  obtain ⟨hrep_tar, -⟩ := table3Repaired_mem_target_of_table3_mem hb h3'.1
  have hrep_box : muhuriTable3RepairedAlloc ∈ b.boxFeasibleSet 5000 300 :=
    b.mem_boxFeasibleSet_iff.mpr ⟨hrep_tar.1, h3'.2.1, fun m ↦ by
      rw [muhuriTable3RepairedAlloc_snd, muhuriFlowTable2_apply]; norm_num⟩
  have hlt := biObjective_table3Repaired_lt_table3 hb
  exact ⟨⟨hrep_box, hrep_tar⟩, isBoxModel2Opt_of_efd_zero b h3 hb.envFlowDeficit_table3,
    isModel3WeaklyEfficientOn_of_efd_zero b h3 hb.envFlowDeficit_table3,
    fun hEff ↦ hEff.not_lt hrep_box hlt, fun hEff ↦ hEff.not_lt ⟨hrep_box, hrep_tar⟩ hlt⟩

end UniversalCalibratedTheorems

/-! ### Non-degenerate intended-domain Muhuri benchmark basin -/

section MuhuriBenchmarkBasin

/-- Net marginal returns per hectare (AUD/ha) across the 10 Muhuri crops at pumping cost. -/
def muhuriBenchmarkMargins : Fin 10 → ℝ :=
  ![600, 700, 800, 995, 5000, 1200, 1300, 80000, 85000, 94905]
theorem muhuriBenchmarkMargins_def :
    muhuriBenchmarkMargins = ![600, 700, 800, 995, 5000, 1200, 1300, 80000, 85000, 94905] := rfl

/-- Seasonal monthly river inflow hydrograph (in GL) for `muhuriBenchmarkBasin` (`2450` GL/year). -/
def muhuriBenchmarkInflow : Fin 12 → ℝ :=
  ![100, 100, 120, 150, 200, 300, 350, 350, 300, 220, 150, 110]
theorem muhuriBenchmarkInflow_def :
    muhuriBenchmarkInflow = ![100, 100, 120, 150, 200, 300, 350, 350, 300, 220, 150, 110] := rfl

/-- Calibrated Muhuri benchmark basin reproducing Table 1–3 feasibility and reported profits. -/
noncomputable def muhuriBenchmarkBasin : IrrigationBasin (Fin 10) (Fin 12) where
  price c := (1000 + 100 * (c.1 : ℝ)) + 100 + muhuriBenchmarkMargins c
  surfCost := 26000
  cropCoeff _ _ := 13 / 24
  evap _ := 2 / 1000
  rain _ := 1 / 1000
  pumpCost := 100000
  varCost c := 1000 + 100 * (c.1 : ℝ)
  inflow := muhuriBenchmarkInflow
  targetEnvFlow _ := 100
  totalPump := 50
  totalArea := 23076
  minArea := 1000

/-- `muhuriBenchmarkBasin` satisfies all Muhuri Irrigation Project calibration constants. -/
theorem isMuhuriCalibratedBasin_muhuriBenchmarkBasin :
    IsMuhuriCalibratedBasin muhuriBenchmarkBasin := ⟨rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩

/-- Every month of `muhuriBenchmarkInflow` is strictly positive and annual runoff is `2450` GL. -/
theorem sum_muhuriBenchmarkInflow :
    (∀ m : Fin 12, 0 < muhuriBenchmarkInflow m) ∧ ∑ m : Fin 12, muhuriBenchmarkInflow m = 2450 :=
  ⟨fun m ↦ by rw [muhuriBenchmarkInflow_def]; fin_cases m <;> norm_num,
    by rw [sum_fin12, muhuriBenchmarkInflow_def]; norm_num⟩

/-- Annual net crop water demand per hectare in `muhuriBenchmarkBasin` equals `1 / 1000` GL/ha. -/
theorem annualWaterFactor_muhuriBenchmarkBasin (c : Fin 10) :
    muhuriBenchmarkBasin.annualWaterFactor c = 1 / 1000 := by
  rw [muhuriBenchmarkBasin.annualWaterFactor_def]
  change ∑ _ : Fin 12, ((13 / 24 : ℝ) * (2 / 1000) - 1 / 1000) = 1 / 1000
  rw [sum_const_fin12]; norm_num

/-- Net marginal return per hectare of crop `c` equals `muhuriBenchmarkMargins c`. -/
theorem cropNetMargin_muhuriBenchmarkBasin (c : Fin 10) :
    muhuriBenchmarkBasin.cropNetMargin c = muhuriBenchmarkMargins c := by
  rw [muhuriBenchmarkBasin.cropNetMargin_def, ← muhuriBenchmarkBasin.annualWaterFactor_def,
    annualWaterFactor_muhuriBenchmarkBasin]
  change (1000 + 100 * (c.1 : ℝ)) + 100 + muhuriBenchmarkMargins c -
    (1000 + 100 * (c.1 : ℝ)) - 100000 * (1 / 1000) = muhuriBenchmarkMargins c; ring

private lemma sum_pumpedWater_muhuriBenchmark_eq (X : Fin 10 → ℝ) (E : Fin 12 → ℝ) :
    ∑ m : Fin 12, muhuriBenchmarkBasin.pumpedWater X E m =
      (1 / 1000) * (∑ c : Fin 10, X c) - 2450 + ∑ m : Fin 12, E m := by
  rw [muhuriBenchmarkBasin.sum_pumpedWater_eq]
  have hw : ∑ c : Fin 10, muhuriBenchmarkBasin.annualWaterFactor c * X c =
      (1 / 1000) * ∑ c : Fin 10, X c := by
    simp only [annualWaterFactor_muhuriBenchmarkBasin, ← Finset.mul_sum]
  have hin : ∑ m : Fin 12, muhuriBenchmarkBasin.inflow m = 2450 := sum_muhuriBenchmarkInflow.2
  rw [hw, hin]

private lemma mem_boxFeasibleSet_muhuriBenchmark {X : Fin 10 → ℝ} {E : Fin 12 → ℝ}
    (hpump : (1 / 1000 : ℝ) * (∑ c : Fin 10, X c) - 2450 + (∑ m : Fin 12, E m) ≤ 50)
    (hX : ∀ c, 1000 ≤ X c ∧ X c ≤ 5000) (htot : ∑ c : Fin 10, X c ≤ 23076)
    (hE : ∀ m, 0 ≤ E m ∧ E m ≤ 300) :
    (X, E) ∈ muhuriBenchmarkBasin.boxFeasibleSet 5000 300 := by
  rcases isMuhuriCalibratedBasin_muhuriBenchmarkBasin with ⟨hA, hP, hM, -, -, -⟩
  rw [muhuriBenchmarkBasin.mem_boxFeasibleSet_iff, muhuriBenchmarkBasin.mem_feasibleSet_iff,
    sum_pumpedWater_muhuriBenchmark_eq, hP, hM, hA]
  exact ⟨⟨hpump, fun c ↦ (hX c).1, htot, fun c ↦ by linarith [(hX c).1], fun m ↦ (hE m).1⟩,
    fun c ↦ (hX c).2, fun m ↦ (hE m).2⟩

private lemma netBenefit_muhuriBenchmark_eq (p : (Fin 10 → ℝ) × (Fin 12 → ℝ)) :
    muhuriBenchmarkBasin.netBenefit p =
      (∑ c : Fin 10, muhuriBenchmarkMargins c * p.1 c) + 181300000 -
        74000 * ∑ m : Fin 12, p.2 m := by
  rw [muhuriBenchmarkBasin.netBenefit_eq_affine,
    isMuhuriCalibratedBasin_muhuriBenchmarkBasin.surfCost_lt_pumpCost.2]
  have hm : ∑ c : Fin 10, muhuriBenchmarkBasin.cropNetMargin c * p.1 c =
      ∑ c : Fin 10, muhuriBenchmarkMargins c * p.1 c := by
    simp only [cropNetMargin_muhuriBenchmarkBasin]
  have hin : ∑ m : Fin 12, muhuriBenchmarkBasin.inflow m = 2450 := sum_muhuriBenchmarkInflow.2
  rw [hm, hin]; ring

/-- `muhuriTable1Alloc` belongs to `muhuriBenchmarkBasin.boxFeasibleSet 5000 300`. -/
theorem muhuriTable1Alloc_mem_boxFeasibleSet :
    muhuriTable1Alloc ∈ muhuriBenchmarkBasin.boxFeasibleSet 5000 300 := by
  rw [muhuriTable1Alloc_def]
  refine mem_boxFeasibleSet_muhuriBenchmark ?_ muhuriCropsTable1_bounds
    sum_muhuriCropsTable1.le fun m ↦ by rw [muhuriFlowTable1_apply]; norm_num
  rw [sum_muhuriCropsTable1]; simp only [muhuriFlowTable1_apply, sum_const_fin12]; norm_num

/-- `muhuriTable2Alloc` lies in both `boxFeasibleSet 5000 300` and `targetConstrainedSet`. -/
theorem muhuriTable2Alloc_mem_boxTargetSet :
    muhuriTable2Alloc ∈
      muhuriBenchmarkBasin.boxFeasibleSet 5000 300 ∩ muhuriBenchmarkBasin.targetConstrainedSet := by
  have hbox : muhuriTable2Alloc ∈ muhuriBenchmarkBasin.boxFeasibleSet 5000 300 := by
    rw [muhuriTable2Alloc_def]
    refine mem_boxFeasibleSet_muhuriBenchmark ?_ muhuriCropsTable1_bounds
      sum_muhuriCropsTable1.le fun m ↦ by rw [muhuriFlowTable2_apply]; norm_num
    rw [sum_muhuriCropsTable1]; simp only [muhuriFlowTable2_apply, sum_const_fin12]; norm_num
  refine ⟨hbox, (muhuriBenchmarkBasin.mem_boxFeasibleSet_iff.mp hbox).1, fun m ↦ ?_⟩
  rw [isMuhuriCalibratedBasin_muhuriBenchmarkBasin.2.2.2.2.2 m, muhuriTable2Alloc_snd,
    muhuriFlowTable2_apply]

/-- `muhuriTable3Alloc` lies in both `boxFeasibleSet 5000 300` and `targetConstrainedSet`. -/
theorem muhuriTable3Alloc_mem_boxTargetSet :
    muhuriTable3Alloc ∈
      muhuriBenchmarkBasin.boxFeasibleSet 5000 300 ∩ muhuriBenchmarkBasin.targetConstrainedSet := by
  have hbox : muhuriTable3Alloc ∈ muhuriBenchmarkBasin.boxFeasibleSet 5000 300 := by
    rw [muhuriTable3Alloc_def]
    refine mem_boxFeasibleSet_muhuriBenchmark ?_ muhuriCropsTable3_bounds
      (by rw [sum_muhuriCropsTable3]; norm_num) fun m ↦ by rw [muhuriFlowTable3_apply]; norm_num
    rw [sum_muhuriCropsTable3]; simp only [muhuriFlowTable3_apply, sum_const_fin12]; norm_num
  refine ⟨hbox, (muhuriBenchmarkBasin.mem_boxFeasibleSet_iff.mp hbox).1, fun m ↦ ?_⟩
  rw [isMuhuriCalibratedBasin_muhuriBenchmarkBasin.2.2.2.2.2 m, muhuriTable3Alloc_snd,
    muhuriFlowTable3_apply]; norm_num

/-- Exact reported Table 1 profit on `muhuriBenchmarkBasin`: `1496800000` AUD. -/
theorem netBenefit_muhuriBenchmark_table1 :
    muhuriBenchmarkBasin.netBenefit muhuriTable1Alloc = 1496800000 := by
  rw [netBenefit_muhuriBenchmark_eq, muhuriTable1Alloc_fst, muhuriTable1Alloc_snd, sum_fin10,
    muhuriBenchmarkMargins_def, muhuriCropsTable1_def]
  simp only [muhuriFlowTable1_apply, sum_const_fin12]; norm_num

/-- Exact reported Table 2 profit on `muhuriBenchmarkBasin`: `1408000000` AUD. -/
theorem netBenefit_muhuriBenchmark_table2 :
    muhuriBenchmarkBasin.netBenefit muhuriTable2Alloc = 1408000000 :=
  (isMuhuriCalibratedBasin_muhuriBenchmarkBasin.netBenefit_table1_eq_iff_table2_eq).mp
    netBenefit_muhuriBenchmark_table1

/-- Exact reported Table 3 profit on `muhuriBenchmarkBasin`: `274200000` AUD. -/
theorem netBenefit_muhuriBenchmark_table3 :
    muhuriBenchmarkBasin.netBenefit muhuriTable3Alloc = 274200000 := by
  rw [netBenefit_muhuriBenchmark_eq, muhuriTable3Alloc_fst, muhuriTable3Alloc_snd, sum_fin10,
    muhuriBenchmarkMargins_def]
  simp only [muhuriCropsTable3_apply, muhuriFlowTable3_apply, sum_const_fin12]; norm_num

private lemma crop_lagrangian_term_nonpos {X : Fin 10 → ℝ}
    (hmin : ∀ c, 1000 ≤ X c) (hmax : ∀ c, X c ≤ 5000) (c : Fin 10) :
    (muhuriBenchmarkMargins c - 5000) * (X c - muhuriCropsTable1 c) ≤ 0 := by
  rw [muhuriBenchmarkMargins_def, muhuriCropsTable1_def]; fin_cases c
  · change (600 - 5000) * (X 0 - 1000) ≤ 0; linarith [hmin 0]
  · change (700 - 5000) * (X 1 - 1000) ≤ 0; linarith [hmin 1]
  · change (800 - 5000) * (X 2 - 1000) ≤ 0; linarith [hmin 2]
  · change (995 - 5000) * (X 3 - 1000) ≤ 0; linarith [hmin 3]
  · change (5000 - 5000) * (X 4 - 2076) ≤ 0; linarith
  · change (1200 - 5000) * (X 5 - 1000) ≤ 0; linarith [hmin 5]
  · change (1300 - 5000) * (X 6 - 1000) ≤ 0; linarith [hmin 6]
  · change (80000 - 5000) * (X 7 - 5000) ≤ 0; linarith [hmax 7]
  · change (85000 - 5000) * (X 8 - 5000) ≤ 0; linarith [hmax 8]
  · change (94905 - 5000) * (X 9 - 5000) ≤ 0; linarith [hmax 9]

private lemma crop_lagrangian_bound_and_eq {X : Fin 10 → ℝ}
    (hmin : ∀ c, 1000 ≤ X c) (hmax : ∀ c, X c ≤ 5000) (htot : ∑ c : Fin 10, X c ≤ 23076) :
    (∑ c : Fin 10, muhuriBenchmarkMargins c * X c ≤
      ∑ c : Fin 10, muhuriBenchmarkMargins c * muhuriCropsTable1 c) ∧
      (∑ c : Fin 10, muhuriBenchmarkMargins c * X c =
        ∑ c : Fin 10, muhuriBenchmarkMargins c * muhuriCropsTable1 c → X = muhuriCropsTable1) := by
  have hlag : (∑ c : Fin 10, muhuriBenchmarkMargins c * X c) -
      (∑ c : Fin 10, muhuriBenchmarkMargins c * muhuriCropsTable1 c) =
      (∑ c : Fin 10, (muhuriBenchmarkMargins c - 5000) * (X c - muhuriCropsTable1 c)) +
        5000 * ((∑ c : Fin 10, X c) - 23076) := by
    rw [← Finset.sum_sub_distrib, ← sum_muhuriCropsTable1, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hterms : ∀ c ∈ (Finset.univ : Finset (Fin 10)),
      (muhuriBenchmarkMargins c - 5000) * (X c - muhuriCropsTable1 c) ≤ 0 :=
    fun c _ ↦ crop_lagrangian_term_nonpos hmin hmax c
  have hsum_le := Finset.sum_nonpos hterms
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hsum_zero : ∑ c : Fin 10,
      (muhuriBenchmarkMargins c - 5000) * (X c - muhuriCropsTable1 c) = 0 := by linarith
  have htot_eq : ∑ c : Fin 10, X c = 23076 := by linarith
  have hall_zero : ∀ c : Fin 10,
      (muhuriBenchmarkMargins c - 5000) * (X c - muhuriCropsTable1 c) = 0 := fun c ↦ by
    have hneg : ∑ i : Fin 10,
        -((muhuriBenchmarkMargins i - 5000) * (X i - muhuriCropsTable1 i)) = 0 := by
      rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
    exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun i hi ↦ neg_nonneg.mpr (hterms i hi)).mp hneg c (Finset.mem_univ c))
  have hc_ne : ∀ c : Fin 10, c ≠ 4 → X c = muhuriCropsTable1 c := fun c hc ↦
    sub_eq_zero.mp ((mul_eq_zero.mp (hall_zero c)).resolve_left
      (by rw [muhuriBenchmarkMargins_def]; fin_cases c <;> first | exact (hc rfl).elim | norm_num))
  have hc0 := hc_ne 0 (by decide); have hc1 := hc_ne 1 (by decide); have hc2 := hc_ne 2 (by decide)
  have hc3 := hc_ne 3 (by decide); have hc5 := hc_ne 5 (by decide); have hc6 := hc_ne 6 (by decide)
  have hc7 := hc_ne 7 (by decide); have hc8 := hc_ne 8 (by decide); have hc9 := hc_ne 9 (by decide)
  have hc4 : X 4 = muhuriCropsTable1 4 := by
    have hsum1 := sum_muhuriCropsTable1; rw [sum_fin10] at htot_eq hsum1; linarith
  ext c; fin_cases c <;> assumption

/-- **`muhuriTable1Alloc` is globally optimal for Box Model 1** on `muhuriBenchmarkBasin`. -/
theorem isBoxModel1Opt_muhuriBenchmark_table1 :
    muhuriBenchmarkBasin.IsBoxModel1Opt 5000 300 muhuriTable1Alloc := by
  rcases isMuhuriCalibratedBasin_muhuriBenchmarkBasin with ⟨hA, -, hM, -, -, -⟩
  rw [muhuriBenchmarkBasin.isBoxModel1Opt_iff]
  refine ⟨muhuriTable1Alloc_mem_boxFeasibleSet, fun p hp ↦ ?_⟩
  rcases (muhuriBenchmarkBasin.mem_feasibleSet_iff.mp
    (muhuriBenchmarkBasin.mem_boxFeasibleSet_iff.mp hp).1) with ⟨-, hmin, htot, -, hE⟩
  rw [hM] at hmin; rw [hA] at htot
  change muhuriBenchmarkBasin.netBenefit p ≤ muhuriBenchmarkBasin.netBenefit muhuriTable1Alloc
  rw [netBenefit_muhuriBenchmark_eq p, netBenefit_muhuriBenchmark_eq muhuriTable1Alloc,
    muhuriTable1Alloc_fst, (by simp : ∑ m : Fin 12, muhuriTable1Alloc.2 m = 0)]
  linarith [(crop_lagrangian_bound_and_eq hmin
    (muhuriBenchmarkBasin.mem_boxFeasibleSet_iff.mp hp).2.1 htot).1,
    Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦ hE m]

/-- **Strict uniqueness of `muhuriTable1Alloc` for Box Model 1** on `muhuriBenchmarkBasin`. -/
theorem netBenefit_muhuriBenchmark_lt_table1_of_ne
    {p : (Fin 10 → ℝ) × (Fin 12 → ℝ)} (hp : p ∈ muhuriBenchmarkBasin.boxFeasibleSet 5000 300)
    (hne : p ≠ muhuriTable1Alloc) :
    muhuriBenchmarkBasin.netBenefit p < 1496800000 := by
  rcases isMuhuriCalibratedBasin_muhuriBenchmarkBasin with ⟨hA, -, hM, -, -, -⟩
  refine lt_of_le_of_ne ((isBoxModel1Opt_muhuriBenchmark_table1.2 hp).trans_eq
    netBenefit_muhuriBenchmark_table1) fun heq ↦ hne ?_
  have heq' := heq.trans netBenefit_muhuriBenchmark_table1.symm
  rcases (muhuriBenchmarkBasin.mem_feasibleSet_iff.mp
    (muhuriBenchmarkBasin.mem_boxFeasibleSet_iff.mp hp).1) with ⟨-, hmin, htot, -, hE⟩
  rw [hM] at hmin; rw [hA] at htot
  rw [netBenefit_muhuriBenchmark_eq p, netBenefit_muhuriBenchmark_eq muhuriTable1Alloc,
    muhuriTable1Alloc_fst, (by simp : ∑ m : Fin 12, muhuriTable1Alloc.2 m = 0)] at heq'
  obtain ⟨hcrop_le, hcrop_eq⟩ := crop_lagrangian_bound_and_eq hmin
    (muhuriBenchmarkBasin.mem_boxFeasibleSet_iff.mp hp).2.1 htot
  have hE_sum : 0 ≤ ∑ m : Fin 12, p.2 m := Finset.sum_nonneg fun m _ ↦ hE m
  have hallE := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hE m).mp (by linarith)
  exact Prod.ext (hcrop_eq (by linarith))
    (funext fun m ↦ (hallE m (Finset.mem_univ m)).trans (muhuriFlowTable1_apply m).symm)

/-- **`muhuriTable2Alloc` solves Target-Constrained Box Model 1, Box Model 2, and Model 3**. -/
theorem isBoxModel1TargetOpt_muhuriBenchmark_table2 :
    muhuriBenchmarkBasin.IsBoxModel1TargetOpt 5000 300 muhuriTable2Alloc ∧
      muhuriBenchmarkBasin.IsBoxModel2Opt 5000 300 muhuriTable2Alloc ∧
      muhuriBenchmarkBasin.IsModel3EfficientOn
        (muhuriBenchmarkBasin.boxFeasibleSet 5000 300) muhuriTable2Alloc :=
  isMuhuriCalibratedBasin_muhuriBenchmarkBasin.table2_opt_of_table1_boxOpt
    isBoxModel1Opt_muhuriBenchmark_table1 muhuriTable2Alloc_mem_boxTargetSet

/-- **Strict uniqueness of `muhuriTable2Alloc` for Target-Constrained Box Model 1**. -/
theorem netBenefit_muhuriBenchmark_lt_table2_of_ne {p : (Fin 10 → ℝ) × (Fin 12 → ℝ)}
    (hp : p ∈ muhuriBenchmarkBasin.boxFeasibleSet 5000 300 ∩
      muhuriBenchmarkBasin.targetConstrainedSet) (hne : p ≠ muhuriTable2Alloc) :
    muhuriBenchmarkBasin.netBenefit p < 1408000000 := by
  rcases isMuhuriCalibratedBasin_muhuriBenchmarkBasin with ⟨hA, hP, hM, -, -, hT⟩
  refine lt_of_le_of_ne ((isBoxModel1TargetOpt_muhuriBenchmark_table2.1.2 hp).trans_eq
    netBenefit_muhuriBenchmark_table2) fun heq ↦ hne ?_
  have hp0_box : (p.1, muhuriFlowTable1) ∈ muhuriBenchmarkBasin.boxFeasibleSet 5000 300 := by
    rcases muhuriBenchmarkBasin.mem_boxFeasibleSet_iff.mp hp.1 with ⟨hfeas, hmax, -⟩
    rcases muhuriBenchmarkBasin.mem_feasibleSet_iff.mp hfeas with ⟨hpump, hmin, htot, -, hE⟩
    rw [sum_pumpedWater_muhuriBenchmark_eq, hP] at hpump; rw [hM] at hmin; rw [hA] at htot
    refine mem_boxFeasibleSet_muhuriBenchmark ?_ (fun c ↦ ⟨hmin c, hmax c⟩) htot
      fun m ↦ by rw [muhuriFlowTable1_apply]; norm_num
    simp only [muhuriFlowTable1_apply, sum_const_fin12]
    linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦ hE m]
  have hdiff := muhuriBenchmarkBasin.netBenefit_sub_eq_of_eq_crops p.1 muhuriFlowTable1 p.2
  rw [isMuhuriCalibratedBasin_muhuriBenchmarkBasin.surfCost_lt_pumpCost.2] at hdiff
  simp only [muhuriFlowTable1_apply, sub_zero] at hdiff
  have htar : ∀ m : Fin 12, 100 ≤ p.2 m := fun m ↦ (hT m) ▸ hp.2.2 m
  have h1200 : (1200 : ℝ) = ∑ _ : Fin 12, (100 : ℝ) := by rw [sum_const_fin12]; norm_num
  have hsum_ge := h1200.trans_le (Finset.sum_le_sum fun m _ ↦ htar m)
  have hp0_le :=
    (isBoxModel1Opt_muhuriBenchmark_table1.2 hp0_box).trans_eq netBenefit_muhuriBenchmark_table1
  have hp_eq : muhuriBenchmarkBasin.netBenefit (p.1, p.2) = 1408000000 := heq
  have hp0_t1 : (p.1, muhuriFlowTable1) = muhuriTable1Alloc := by
    by_contra hne0; exact (netBenefit_muhuriBenchmark_lt_table1_of_ne hp0_box hne0).ne (by linarith)
  have hp1_eq : p.1 = muhuriCropsTable1 := congrArg Prod.fst hp0_t1
  refine Prod.ext (hp1_eq.trans muhuriTable2Alloc_fst.symm) ?_
  have hsub_zero : ∑ m : Fin 12, (p.2 m - 100) = 0 := by
    rw [Finset.sum_sub_distrib, ← h1200]; linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sub_nonneg.mpr (htar m)).mp hsub_zero
  exact funext fun m ↦ (sub_eq_zero.mp (hall m (Finset.mem_univ m))).trans
    (muhuriFlowTable2_apply m).symm

/-- **Strong LP duality instantiation on `muhuriBenchmarkBasin`**: Model 1 attains both an optimal
primal allocation `pStar` and an optimal inequality-LP dual certificate `yStar` with zero gap. -/
theorem muhuriBenchmark_exists_isModel1Opt_and_dual :
    ∃ pStar, muhuriBenchmarkBasin.IsModel1Opt pStar ∧
      let _ : DecidableEq (Fin 10) := Classical.decEq (Fin 10)
      ∃ yStar, IsIneqDualOptimal muhuriBenchmarkBasin.model1LPRows
        muhuriBenchmarkBasin.model1LPRhs muhuriBenchmarkBasin.model1LPCost yStar ∧
        muhuriBenchmarkBasin.model1LPCost ⬝ᵥ Sum.elim pStar.1 pStar.2 =
          muhuriBenchmarkBasin.model1LPRhs ⬝ᵥ yStar :=
  muhuriBenchmarkBasin.exists_isModel1Opt_and_dual_of_nonempty
    ⟨muhuriTable1Alloc, (muhuriBenchmarkBasin.boxFeasibleSet_subset 5000 300)
      muhuriTable1Alloc_mem_boxFeasibleSet⟩

end MuhuriBenchmarkBasin

/-! ### Complete `[0, 1200]` GL Pareto trade-off frontier and `(P_w^k)` scalarization recovery -/

section MuhuriParetoFrontier

/-- Parametric family of Pareto-optimal allocations across EFD budget `δ ∈ [0, 1200]` GL. -/
noncomputable def muhuriParetoAlloc (δ : ℝ) : (Fin 10 → ℝ) × (Fin 12 → ℝ) :=
  (muhuriCropsTable1, fun _ ↦ 100 - δ / 12)
theorem muhuriParetoAlloc_def (δ : ℝ) :
    muhuriParetoAlloc δ = (muhuriCropsTable1, fun _ ↦ 100 - δ / 12) := rfl
@[simp, grind =]
theorem muhuriParetoAlloc_fst (δ : ℝ) : (muhuriParetoAlloc δ).1 = muhuriCropsTable1 := rfl
@[simp, grind =]
theorem muhuriParetoAlloc_snd (δ : ℝ) (m : Fin 12) :
    (muhuriParetoAlloc δ).2 m = 100 - δ / 12 := rfl

/-- **Fundamental linear trade-off upper bound**: every `q ∈ boxFeasibleSet 5000 300` satisfies
`f₁(q) ≤ 1408000000 + 74000 * f₂(q.2)`. -/
theorem netBenefit_muhuriBenchmark_le_affine_efd {q : (Fin 10 → ℝ) × (Fin 12 → ℝ)}
    (hq : q ∈ muhuriBenchmarkBasin.boxFeasibleSet 5000 300) :
    muhuriBenchmarkBasin.netBenefit q ≤
      1408000000 + 74000 * muhuriBenchmarkBasin.envFlowDeficit q.2 := by
  have h1 := muhuriBenchmarkBasin.netBenefit_le_boxModel1Opt_of_mem
    isBoxModel1Opt_muhuriBenchmark_table1 hq
  rw [netBenefit_muhuriBenchmark_table1,
    isMuhuriCalibratedBasin_muhuriBenchmarkBasin.surfCost_lt_pumpCost.2] at h1
  have hflow_ge : 1200 - muhuriBenchmarkBasin.envFlowDeficit q.2 ≤ ∑ m : Fin 12, q.2 m := by
    rw [muhuriBenchmarkBasin.envFlowDeficit_def]
    have h1200 : (1200 : ℝ) = ∑ _ : Fin 12, (100 : ℝ) := by rw [sum_const_fin12]; norm_num
    rw [h1200, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [isMuhuriCalibratedBasin_muhuriBenchmarkBasin.2.2.2.2.2 m]
    linarith [le_max_left (100 - q.2 m) (0 : ℝ)]
  linarith

/-- For `δ ∈ [0, 1200]` GL, `muhuriParetoAlloc δ` lies in `boxFeasibleSet 5000 300` with EFD `δ`
and net benefit `1408000000 + 74000 * δ` AUD. -/
theorem muhuriParetoAlloc_mem_and_values {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1200) :
    muhuriParetoAlloc δ ∈ muhuriBenchmarkBasin.boxFeasibleSet 5000 300 ∧
      muhuriBenchmarkBasin.envFlowDeficit (muhuriParetoAlloc δ).2 = δ ∧
      muhuriBenchmarkBasin.netBenefit (muhuriParetoAlloc δ) = 1408000000 + 74000 * δ := by
  rcases hδ with ⟨hδ0, hδ1200⟩; refine ⟨?_, ?_, ?_⟩
  · rw [muhuriParetoAlloc_def]
    refine mem_boxFeasibleSet_muhuriBenchmark ?_ muhuriCropsTable1_bounds
      sum_muhuriCropsTable1.le fun _ ↦ ⟨by linarith, by linarith⟩
    rw [sum_muhuriCropsTable1, sum_const_fin12]; linarith
  · rw [muhuriBenchmarkBasin.envFlowDeficit_def]
    have hterm : ∀ m : Fin 12,
        max (muhuriBenchmarkBasin.targetEnvFlow m - (muhuriParetoAlloc δ).2 m) 0 = δ / 12 := by
      intro m; rw [isMuhuriCalibratedBasin_muhuriBenchmarkBasin.2.2.2.2.2 m, muhuriParetoAlloc_snd]
      have hsub : 100 - (100 - δ / 12) = δ / 12 := by ring
      rw [hsub, max_eq_left (by linarith)]
    simp only [hterm, sum_const_fin12]; ring
  · have hdiff := muhuriBenchmarkBasin.netBenefit_sub_eq_of_eq_crops muhuriCropsTable1
      (fun _ ↦ 100 - δ / 12) muhuriFlowTable2
    rw [← muhuriParetoAlloc_def, ← muhuriTable2Alloc_def, netBenefit_muhuriBenchmark_table2,
      isMuhuriCalibratedBasin_muhuriBenchmarkBasin.surfCost_lt_pumpCost.2] at hdiff
    simp only [muhuriFlowTable2_apply, sum_const_fin12] at hdiff; linarith

/-- Every `muhuriParetoAlloc δ` (`δ ∈ [0, 1200]`) is Pareto efficient for Model 3 on
`muhuriBenchmarkBasin.boxFeasibleSet 5000 300`. -/
theorem isModel3EfficientOn_muhuriParetoAlloc {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1200) :
    muhuriBenchmarkBasin.IsModel3EfficientOn
      (muhuriBenchmarkBasin.boxFeasibleSet 5000 300) (muhuriParetoAlloc δ) := by
  obtain ⟨hmem, hefd, hnb⟩ := muhuriParetoAlloc_mem_and_values hδ
  rw [muhuriBenchmarkBasin.isModel3EfficientOn_iff, isEfficient_iff_eq_of_le]
  refine ⟨hmem, fun q hq hle ↦ ?_⟩
  have h0 := hle 0
  rw [muhuriBenchmarkBasin.biObjective_zero, muhuriBenchmarkBasin.biObjective_zero, hnb] at h0
  have h1 := hle 1
  rw [muhuriBenchmarkBasin.biObjective_one, muhuriBenchmarkBasin.biObjective_one, hefd] at h1
  have hub := netBenefit_muhuriBenchmark_le_affine_efd hq
  have heq_efd : muhuriBenchmarkBasin.envFlowDeficit q.2 = δ := by linarith
  have heq_nb : muhuriBenchmarkBasin.netBenefit q = 1408000000 + 74000 * δ := by linarith
  ext i; fin_cases i
  · change -muhuriBenchmarkBasin.netBenefit q =
      -muhuriBenchmarkBasin.netBenefit (muhuriParetoAlloc δ); rw [heq_nb, hnb]
  · change muhuriBenchmarkBasin.envFlowDeficit q.2 =
      muhuriBenchmarkBasin.envFlowDeficit (muhuriParetoAlloc δ).2; rw [heq_efd, hefd]

/-- Closed-form evaluation `tradeoffProfit S δ = 1408000000 + 74000 * δ` on `[0, 1200]`. -/
theorem tradeoffProfit_muhuriBenchmark_eq {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1200) :
    muhuriBenchmarkBasin.tradeoffProfit
      (muhuriBenchmarkBasin.boxFeasibleSet 5000 300) δ = 1408000000 + 74000 * δ := by
  obtain ⟨hmem, hefd, hnb⟩ := muhuriParetoAlloc_mem_and_values hδ
  have hbud : muhuriParetoAlloc δ ∈
      muhuriBenchmarkBasin.efdBudgetSet (muhuriBenchmarkBasin.boxFeasibleSet 5000 300) δ :=
    ⟨hmem, hefd.le⟩
  obtain ⟨pStar, hpStar, hmax, h_eq⟩ := muhuriBenchmarkBasin.exists_isMaxOn_efdBudgetSet
    (muhuriBenchmarkBasin.isCompact_boxFeasibleSet 5000 300) ⟨_, hbud⟩
  have hge : muhuriBenchmarkBasin.netBenefit (muhuriParetoAlloc δ) ≤
      muhuriBenchmarkBasin.netBenefit pStar := hmax hbud
  linarith [netBenefit_muhuriBenchmark_le_affine_efd hpStar.1, hpStar.2]

/-- **Complete `[0, 1200]` GL Pareto-frontier coverage** on `boxFeasibleSet 5000 300`. -/
theorem muhuriBenchmark_efd_image_efficient :
    (fun p : (Fin 10 → ℝ) × (Fin 12 → ℝ) ↦ muhuriBenchmarkBasin.envFlowDeficit p.2) ''
      {p | muhuriBenchmarkBasin.IsModel3EfficientOn
        (muhuriBenchmarkBasin.boxFeasibleSet 5000 300) p} = Set.Icc (0 : ℝ) 1200 := by
  ext δ; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨?_, fun hδ ↦ ⟨muhuriParetoAlloc δ, isModel3EfficientOn_muhuriParetoAlloc hδ,
    (muhuriParetoAlloc_mem_and_values hδ).2.1⟩⟩
  rintro ⟨p, hEff, rfl⟩
  have hpE := (muhuriBenchmarkBasin.mem_feasibleSet_iff.mp
    (muhuriBenchmarkBasin.mem_boxFeasibleSet_iff.mp hEff.mem).1).2.2.2.2
  exact ⟨muhuriBenchmarkBasin.envFlowDeficit_nonneg p.2,
    (muhuriBenchmarkBasin.envFlowDeficit_le_theoreticalMax hpE).trans_eq
      isMuhuriCalibratedBasin_muhuriBenchmarkBasin.theoreticalMaxEFD_eq⟩

/-- **Repaired `(P_w^k)` completeness across `[0, 1200]` GL** at `(u₁, u₂) = (1500000000, -1)`. -/
theorem muhuriParetoAlloc_exists_repairedOpt {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1200) :
    ∃ w ∈ weightSimplex, ∀ k : Fin 2, muhuriBenchmarkBasin.IsRepairedSubproblemOpt
      (muhuriBenchmarkBasin.boxFeasibleSet 5000 300) w 1500000000 (-1) k (muhuriParetoAlloc δ) := by
  have hu₁ : ∀ p ∈ muhuriBenchmarkBasin.boxFeasibleSet 5000 300,
      muhuriBenchmarkBasin.netBenefit p < 1500000000 := fun p hp ↦ by
    linarith [(isBoxModel1Opt_muhuriBenchmark_table1.2 hp).trans_eq
      netBenefit_muhuriBenchmark_table1]
  have hu₂ : ∀ p ∈ muhuriBenchmarkBasin.boxFeasibleSet 5000 300,
      (-1 : ℝ) < muhuriBenchmarkBasin.envFlowDeficit p.2 := fun p _ ↦
    lt_of_lt_of_le (by norm_num) (muhuriBenchmarkBasin.envFlowDeficit_nonneg p.2)
  obtain ⟨w, hw, hopt⟩ :=
    muhuriBenchmarkBasin.exists_weightSimplex_repairedSubproblemOpt_of_isEfficient hu₁ hu₂
      (isModel3EfficientOn_muhuriParetoAlloc hδ)
  exact ⟨w, hw, fun k ↦ (hopt k).1⟩

end MuhuriParetoFrontier

/-! ### Concrete discrepancy counterexamples on `muhuriBenchmarkBasin` -/

section DiscrepancyWitnesses

/-- **Discrepancy Witness 1 (Table 3 surplus-flow domination)** on `muhuriBenchmarkBasin`. -/
theorem muhuriBenchmark_table3_not_isModel3Efficient :
    muhuriTable3Alloc ∈
        muhuriBenchmarkBasin.boxFeasibleSet 5000 300 ∩ muhuriBenchmarkBasin.targetConstrainedSet ∧
      muhuriBenchmarkBasin.IsBoxModel2Opt 5000 300 muhuriTable3Alloc ∧
      muhuriBenchmarkBasin.IsModel3WeaklyEfficientOn
        (muhuriBenchmarkBasin.boxFeasibleSet 5000 300) muhuriTable3Alloc ∧
      ¬ muhuriBenchmarkBasin.IsModel3EfficientOn
        (muhuriBenchmarkBasin.boxFeasibleSet 5000 300) muhuriTable3Alloc ∧
      ¬ muhuriBenchmarkBasin.IsModel3EfficientOn
        muhuriBenchmarkBasin.feasibleSet muhuriTable3Alloc := by
  have hmem := muhuriTable3Alloc_mem_boxTargetSet
  have hbox := isMuhuriCalibratedBasin_muhuriBenchmarkBasin.table3_not_boxEfficient hmem.1
  have hfeas := isMuhuriCalibratedBasin_muhuriBenchmarkBasin.table3_not_efficient hmem.2.1
  exact ⟨hmem, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, hfeas.2.2.2.2.1⟩

/-- Minimum-profit feasible allocation `(muhuriCropsTable3, fun _ ↦ 415 / 2)` (`267540000` AUD). -/
noncomputable def muhuriAntiIdealAlloc : (Fin 10 → ℝ) × (Fin 12 → ℝ) :=
  (muhuriCropsTable3, fun _ ↦ 415 / 2)
theorem muhuriAntiIdealAlloc_def :
    muhuriAntiIdealAlloc = (muhuriCropsTable3, fun _ ↦ 415 / 2) := rfl
@[simp, grind =]
theorem muhuriAntiIdealAlloc_fst : muhuriAntiIdealAlloc.1 = muhuriCropsTable3 := rfl
@[simp, grind =]
theorem muhuriAntiIdealAlloc_snd (m : Fin 12) : muhuriAntiIdealAlloc.2 m = 415 / 2 := rfl

/-- Every feasible allocation on `muhuriBenchmarkBasin` satisfies `267540000 ≤ netBenefit p`. -/
theorem netBenefit_muhuriBenchmark_ge_of_mem_feasibleSet {p : (Fin 10 → ℝ) × (Fin 12 → ℝ)}
    (hp : p ∈ muhuriBenchmarkBasin.feasibleSet) :
    267540000 ≤ muhuriBenchmarkBasin.netBenefit p := by
  rcases isMuhuriCalibratedBasin_muhuriBenchmarkBasin with ⟨-, hP, hM, -, -, -⟩
  rw [muhuriBenchmarkBasin.mem_feasibleSet_iff, sum_pumpedWater_muhuriBenchmark_eq, hP, hM] at hp
  rcases hp with ⟨hpump, hmin, -, -, -⟩; rw [netBenefit_muhuriBenchmark_eq]
  have h2 : 271240000 ≤ ∑ c : Fin 10, (muhuriBenchmarkMargins c + 74) * p.1 c :=
    (by rw [sum_fin10, muhuriBenchmarkMargins_def]; norm_num :
      (271240000 : ℝ) = ∑ c : Fin 10, (muhuriBenchmarkMargins c + 74) * 1000).trans_le
      (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hmin c)
        (by rw [muhuriBenchmarkMargins_def]; fin_cases c <;> norm_num))
  have h3 : ∑ c : Fin 10, (muhuriBenchmarkMargins c + 74) * p.1 c =
      (∑ c : Fin 10, muhuriBenchmarkMargins c * p.1 c) + 74 * ∑ c : Fin 10, p.1 c := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- **Discrepancy Witness 2 (Printed `(P_w^1)` / `(P_w^2)` vs utopia-shifted scalarization)**. -/
theorem muhuriBenchmark_printed_subproblems_discrepancy :
    let S := muhuriBenchmarkBasin.boxFeasibleSet 5000 300
    muhuriAntiIdealAlloc ∈ S ∧ muhuriBenchmarkBasin.netBenefit muhuriAntiIdealAlloc = 267540000 ∧
      ![1 / 2, 1 / 2] ∈ weightSimplex ∧
      muhuriBenchmarkBasin.printedSubproblem2Sector S ![1 / 2, 1 / 2] = ∅ ∧
      muhuriBenchmarkBasin.IsPrintedSubproblem1Opt S ![1 / 2, 1 / 2] muhuriAntiIdealAlloc ∧
      IsMinOn muhuriBenchmarkBasin.netBenefit S muhuriAntiIdealAlloc ∧
      ¬ muhuriBenchmarkBasin.IsModel3EfficientOn S muhuriAntiIdealAlloc ∧
      ∀ w ∈ weightSimplex,
        weightedConstraintSector S w 0 muhuriBenchmarkBasin.biObjective 0 = ∅ := by
  intro S; have hb := isMuhuriCalibratedBasin_muhuriBenchmarkBasin
  have hmem : muhuriAntiIdealAlloc ∈ S := by
    rw [muhuriAntiIdealAlloc_def]
    refine mem_boxFeasibleSet_muhuriBenchmark ?_ muhuriCropsTable3_bounds
      (by rw [sum_muhuriCropsTable3]; norm_num) fun _ ↦ by norm_num
    rw [sum_muhuriCropsTable3, sum_const_fin12]; norm_num
  have hnb_anti : muhuriBenchmarkBasin.netBenefit muhuriAntiIdealAlloc = 267540000 := by
    rw [netBenefit_muhuriBenchmark_eq, muhuriAntiIdealAlloc_fst, sum_fin10,
      muhuriBenchmarkMargins_def]
    simp only [muhuriCropsTable3_apply, muhuriAntiIdealAlloc_snd, sum_const_fin12]; norm_num
  have hlt_all : ∀ p ∈ S, (![(1 : ℝ) / 2, 1 / 2] : Fin 2 → ℝ) 1 *
      muhuriBenchmarkBasin.envFlowDeficit p.2 <
      (![(1 : ℝ) / 2, 1 / 2] : Fin 2 → ℝ) 0 * muhuriBenchmarkBasin.netBenefit p := fun p hp ↦ by
    have hp_feas := (muhuriBenchmarkBasin.mem_boxFeasibleSet_iff.mp hp).1
    have hpE := (muhuriBenchmarkBasin.mem_feasibleSet_iff.mp hp_feas).2.2.2.2
    have hefd_le :=
      (muhuriBenchmarkBasin.envFlowDeficit_le_theoreticalMax hpE).trans_eq hb.theoreticalMaxEFD_eq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [netBenefit_muhuriBenchmark_ge_of_mem_feasibleSet hp_feas]
  have hminS : IsMinOn muhuriBenchmarkBasin.netBenefit S muhuriAntiIdealAlloc := fun p hp ↦ by
    change muhuriBenchmarkBasin.netBenefit muhuriAntiIdealAlloc ≤ muhuriBenchmarkBasin.netBenefit p
    rw [hnb_anti]; exact netBenefit_muhuriBenchmark_ge_of_mem_feasibleSet
      (muhuriBenchmarkBasin.mem_boxFeasibleSet_iff.mp hp).1
  have hefd_anti : muhuriBenchmarkBasin.envFlowDeficit muhuriAntiIdealAlloc.2 = 0 := by
    rw [muhuriBenchmarkBasin.envFlowDeficit_eq_zero_iff]; intro m
    rw [hb.2.2.2.2.2 m, muhuriAntiIdealAlloc_snd]; norm_num
  have hdom := biObjective_lt_of_lt_of_le muhuriBenchmarkBasin
    (p := muhuriTable2Alloc) (q := muhuriAntiIdealAlloc)
    (by rw [hnb_anti, netBenefit_muhuriBenchmark_table2]; norm_num)
    (by rw [muhuriTable2Alloc_snd, hb.envFlowDeficit_table2, hefd_anti])
  refine ⟨hmem, hnb_anti, by rw [mem_weightSimplex_iff]; norm_num,
    muhuriBenchmarkBasin.printedSubproblem2_sector_empty_of_lt hlt_all,
    ⟨⟨hmem, (hlt_all _ hmem).le⟩, fun _ hp ↦ mul_le_mul_of_nonneg_left (hminS hp.1) (by norm_num)⟩,
    hminS, fun hEff ↦ hEff.not_lt muhuriTable2Alloc_mem_boxTargetSet.1 hdom, fun w hw ↦ ?_⟩
  rw [mem_weightSimplex_iff] at hw
  exact muhuriBenchmarkBasin.unshifted_neg_sector1_empty_of_pos hw.1 hw.2.1 fun p hp ↦
    lt_of_lt_of_le (by norm_num) (netBenefit_muhuriBenchmark_ge_of_mem_feasibleSet
      (muhuriBenchmarkBasin.mem_boxFeasibleSet_iff.mp hp).1)

/-- Weakly efficient surplus-release allocation `(muhuriCropsTable1, fun _ ↦ 150)`. -/
def muhuriWeakFilterAlloc : (Fin 10 → ℝ) × (Fin 12 → ℝ) := (muhuriCropsTable1, fun _ ↦ 150)
theorem muhuriWeakFilterAlloc_def :
    muhuriWeakFilterAlloc = (muhuriCropsTable1, fun _ ↦ 150) := rfl
@[simp, grind =]
theorem muhuriWeakFilterAlloc_fst : muhuriWeakFilterAlloc.1 = muhuriCropsTable1 := rfl
@[simp, grind =]
theorem muhuriWeakFilterAlloc_snd (m : Fin 12) : muhuriWeakFilterAlloc.2 m = 150 := rfl

/-- Weight vector `![1 / 136400001, 136400000 / 136400001] ∈ weightSimplex`. -/
noncomputable def muhuriWeakFilterWeights : Fin 2 → ℝ := ![1 / 136400001, 136400000 / 136400001]
theorem muhuriWeakFilterWeights_def :
    muhuriWeakFilterWeights = ![1 / 136400001, 136400000 / 136400001] := rfl

private lemma isRepairedOpt_one_of_efd_zero {S : Set ((Fin 10 → ℝ) × (Fin 12 → ℝ))}
    {w : Fin 2 → ℝ} (hw1 : 0 < w 1) {p : (Fin 10 → ℝ) × (Fin 12 → ℝ)}
    (hsec : p ∈ muhuriBenchmarkBasin.repairedSector S w 1500000000 (-1) 1)
    (hefd : muhuriBenchmarkBasin.envFlowDeficit p.2 = 0) :
    muhuriBenchmarkBasin.IsRepairedSubproblemOpt S w 1500000000 (-1) 1 p := by
  rw [muhuriBenchmarkBasin.isRepairedSubproblemOpt_one_iff hw1]; refine ⟨hsec, fun q _ ↦ ?_⟩
  change muhuriBenchmarkBasin.envFlowDeficit p.2 ≤ muhuriBenchmarkBasin.envFlowDeficit q.2
  rw [hefd]; exact muhuriBenchmarkBasin.envFlowDeficit_nonneg q.2

/-- **Discrepancy Witness 3 (Algorithm 1 Step 4(b) tied and dominated pair filtering)**. -/
theorem muhuriBenchmark_algOne_filtering_discrepancy :
    let S := muhuriBenchmarkBasin.boxFeasibleSet 5000 300
    let w := muhuriWeakFilterWeights
    let pWeak := muhuriWeakFilterAlloc
    w ∈ weightSimplex ∧ pWeak ∈ S ∧ muhuriBenchmarkBasin.envFlowDeficit pWeak.2 = 0 ∧
      muhuriBenchmarkBasin.netBenefit pWeak = 1363600000 ∧
      muhuriBenchmarkBasin.IsRepairedSubproblemOpt S w 1500000000 (-1) 0 pWeak ∧
      muhuriBenchmarkBasin.IsRepairedSubproblemOpt S w 1500000000 (-1) 1 pWeak ∧
      muhuriBenchmarkBasin.IsAlgOnePairSpec S w 1500000000 (-1) (.both pWeak pWeak) ∧
      muhuriBenchmarkBasin.IsModel3WeaklyEfficientOn S pWeak ∧
      ¬ muhuriBenchmarkBasin.IsModel3EfficientOn S pWeak ∧
      muhuriBenchmarkBasin.IsRepairedSubproblemOpt S w 1500000000 (-1) 1 muhuriTable2Alloc ∧
      muhuriBenchmarkBasin.IsAlgOnePairSpec S w 1500000000 (-1) (.both pWeak muhuriTable2Alloc) ∧
      pWeak ≠ muhuriTable2Alloc ∧
      muhuriBenchmarkBasin.biObjective muhuriTable2Alloc <
        muhuriBenchmarkBasin.biObjective pWeak ∧
      IrrigationBasin.algOnePairCandidates muhuriBenchmarkBasin (.both pWeak muhuriTable2Alloc) =
        [muhuriTable2Alloc] ∧
      muhuriBenchmarkBasin.IsModel3EfficientOn S muhuriTable2Alloc := by
  intro S w pWeak; have hb := isMuhuriCalibratedBasin_muhuriBenchmarkBasin
  have hw : w ∈ weightSimplex := by
    change muhuriWeakFilterWeights ∈ weightSimplex
    rw [mem_weightSimplex_iff, muhuriWeakFilterWeights_def]; norm_num
  obtain ⟨hw0, hw1, -⟩ := mem_weightSimplex_iff.mp hw
  have hpWeak_mem : pWeak ∈ S := by
    change muhuriWeakFilterAlloc ∈ muhuriBenchmarkBasin.boxFeasibleSet 5000 300
    rw [muhuriWeakFilterAlloc_def]
    refine mem_boxFeasibleSet_muhuriBenchmark ?_ muhuriCropsTable1_bounds
      sum_muhuriCropsTable1.le fun _ ↦ by norm_num
    rw [sum_muhuriCropsTable1, sum_const_fin12]; norm_num
  have hefd_weak : muhuriBenchmarkBasin.envFlowDeficit pWeak.2 = 0 := by
    rw [muhuriBenchmarkBasin.envFlowDeficit_eq_zero_iff]; intro m; rw [hb.2.2.2.2.2 m]
    change (100 : ℝ) ≤ muhuriWeakFilterAlloc.2 m; rw [muhuriWeakFilterAlloc_snd]; norm_num
  have hnb_weak : muhuriBenchmarkBasin.netBenefit pWeak = 1363600000 := by
    have hdiff := muhuriBenchmarkBasin.netBenefit_sub_eq_of_eq_crops muhuriCropsTable1
      muhuriFlowTable1 (fun _ ↦ 150)
    rw [← muhuriTable1Alloc_def, ← muhuriWeakFilterAlloc_def, netBenefit_muhuriBenchmark_table1,
      hb.surfCost_lt_pumpCost.2] at hdiff
    simp only [muhuriFlowTable1_apply, sub_zero, sum_const_fin12] at hdiff
    change muhuriBenchmarkBasin.netBenefit muhuriWeakFilterAlloc = 1363600000; linarith
  have hopt0 : muhuriBenchmarkBasin.IsRepairedSubproblemOpt S w 1500000000 (-1) 0 pWeak := by
    rw [muhuriBenchmarkBasin.isRepairedSubproblemOpt_zero_iff hw0]
    refine ⟨muhuriBenchmarkBasin.mem_repairedSector_zero_iff.mpr ⟨hpWeak_mem, ?_⟩, fun q hq ↦ ?_⟩
    · rw [hefd_weak, hnb_weak]
      change muhuriWeakFilterWeights 1 * (0 - -1) ≤
        muhuriWeakFilterWeights 0 * (1500000000 - 1363600000)
      rw [muhuriWeakFilterWeights_def]; norm_num
    · have hsec : muhuriWeakFilterWeights 1 * (muhuriBenchmarkBasin.envFlowDeficit q.2 - -1) ≤
          muhuriWeakFilterWeights 0 * (1500000000 - muhuriBenchmarkBasin.netBenefit q) :=
        (muhuriBenchmarkBasin.mem_repairedSector_zero_iff.mp hq).2
      rw [muhuriWeakFilterWeights_def] at hsec
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsec
      change muhuriBenchmarkBasin.netBenefit q ≤ muhuriBenchmarkBasin.netBenefit pWeak
      rw [hnb_weak]; linarith [muhuriBenchmarkBasin.envFlowDeficit_nonneg q.2]
  have hopt1_weak := isRepairedOpt_one_of_efd_zero hw1
    (muhuriBenchmarkBasin.mem_repairedSector_one_iff.mpr ⟨hpWeak_mem, by
      rw [hefd_weak, hnb_weak]
      change muhuriWeakFilterWeights 0 * (1500000000 - 1363600000) ≤
        muhuriWeakFilterWeights 1 * (0 - -1)
      rw [muhuriWeakFilterWeights_def]; norm_num⟩) hefd_weak
  have hopt1_t2 := isRepairedOpt_one_of_efd_zero hw1
    (muhuriBenchmarkBasin.mem_repairedSector_one_iff.mpr ⟨muhuriTable2Alloc_mem_boxTargetSet.1, by
      rw [muhuriTable2Alloc_snd, hb.envFlowDeficit_table2, netBenefit_muhuriBenchmark_table2]
      change muhuriWeakFilterWeights 0 * (1500000000 - 1408000000) ≤
        muhuriWeakFilterWeights 1 * (0 - -1)
      rw [muhuriWeakFilterWeights_def]; norm_num⟩) hb.envFlowDeficit_table2
  have hlt_bi := biObjective_lt_of_lt_of_le muhuriBenchmarkBasin (p := muhuriTable2Alloc)
    (q := pWeak) (by rw [hnb_weak, netBenefit_muhuriBenchmark_table2]; norm_num)
    (by rw [muhuriTable2Alloc_snd, hb.envFlowDeficit_table2, hefd_weak])
  have hne : pWeak ≠ muhuriTable2Alloc := fun heq ↦ by
    have hm : muhuriWeakFilterAlloc.2 0 = muhuriTable2Alloc.2 0 :=
      congrFun (congrArg Prod.snd heq) 0
    rw [muhuriWeakFilterAlloc_snd, muhuriTable2Alloc_snd, muhuriFlowTable2_apply] at hm
    norm_num at hm
  have hcands :
      IrrigationBasin.algOnePairCandidates muhuriBenchmarkBasin (.both pWeak muhuriTable2Alloc) =
        [muhuriTable2Alloc] := by
    classical
    have h10 : muhuriBenchmarkBasin.biObjective muhuriTable2Alloc ≤
        muhuriBenchmarkBasin.biObjective pWeak ∧
      muhuriBenchmarkBasin.biObjective muhuriTable2Alloc ≠
        muhuriBenchmarkBasin.biObjective pWeak := ⟨hlt_bi.le, hlt_bi.ne⟩
    have h01 : ¬ (muhuriBenchmarkBasin.biObjective pWeak ≤
        muhuriBenchmarkBasin.biObjective muhuriTable2Alloc ∧
      muhuriBenchmarkBasin.biObjective pWeak ≠
        muhuriBenchmarkBasin.biObjective muhuriTable2Alloc) := fun h ↦ (not_le_of_gt hlt_bi) h.1
    change (if _ then [] else [pWeak]) ++ (if _ then [] else [muhuriTable2Alloc]) = _
    rw [ite_eq_left_iff.mpr fun h ↦ (h h10).elim, ite_eq_right_iff.mpr fun h ↦ (h01 h).elim,
      List.nil_append]
  exact ⟨hw, hpWeak_mem, hefd_weak, hnb_weak, hopt0, hopt1_weak, ⟨hopt0, hopt1_weak⟩,
    isModel3WeaklyEfficientOn_of_efd_zero muhuriBenchmarkBasin hpWeak_mem hefd_weak,
    fun hEff ↦ hEff.not_lt muhuriTable2Alloc_mem_boxTargetSet.1 hlt_bi,
    hopt1_t2, ⟨hopt0, hopt1_t2⟩, hne, hlt_bi, hcands,
    isBoxModel1TargetOpt_muhuriBenchmark_table2.2.2⟩

end DiscrepancyWitnesses

end Papers.arxiv_2509_19629

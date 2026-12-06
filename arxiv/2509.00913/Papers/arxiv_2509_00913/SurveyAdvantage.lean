module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v1), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00913.AllQubitFixing
public import Papers.arxiv_2509_00913.DirectedSurveyAndAlgorithms
public import Papers.arxiv_2509_00913.GeneralizedHypercube
public import Papers.arxiv_2509_00913.SurveyedLatticeGraphs
public import Papers.arxiv_2509_00913.SurveyedTreesAndExpanders

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Runtime Advantage Classification, Scaling Invariance, and Graph Survey Synthesis

This module formalizes Section II.C (`main.tex:275-299`), Section III.C (Definitions III.4–III.5),
Section IV Tables II–V, Section VIII item 2 (`GN graph (No)` cancellation), Section S.4
edge-weight scaling (`main.tex:1227`), and the Theorem 3 simple-graph counterexample from Shetty
et al., *"Do quantum linear solvers offer advantage for networks-based system of linear
equations?"* (`arXiv:2509.00913v1`).

## Main declarations

* `Papers.arxiv_2509_00913.resistorNetwork_scale_laplacianMatrix`,
  `Papers.arxiv_2509_00913.resistorNetwork_const_laplacianMatrix_eq_smul`,
  `Papers.arxiv_2509_00913.matrixSparsity_resistorNetwork_const`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_resistorNetwork_const`,
  `Papers.arxiv_2509_00913.matrixSparsity_resistorNetwork_eq_of_pos`:
  uniform positive edge-weight invariance of sparsity and condition number, and sparsity
  preservation under arbitrary positive edge weights (Section S.4).
* `Papers.arxiv_2509_00913.twinExtensionGraph_fin2_counterexample`:
  concrete `K_2` counterexample for Theorem 3 when $u_1, \dots, u_k$ repeat.
* `Papers.arxiv_2509_00913.HasHhlAaAdvantage`, `Papers.arxiv_2509_00913.HasPsiHhlAdvantage`,
  `Papers.arxiv_2509_00913.HasPhaseRandomisationAdvantage`,
  `Papers.arxiv_2509_00913.HasCksOneAdvantage`, `Papers.arxiv_2509_00913.HasNoCksOneAdvantage`,
  `Papers.arxiv_2509_00913.HasDreamQlsAdvantage`,
  `Papers.arxiv_2509_00913.HasNoDreamQlsAdvantage`:
  asymptotic runtime advantage predicates, monotonicity across solvers, and Section II.C exponent
  thresholds (`hasHhlAdvantage_of_sublinear`, `hasHhlAdvantage_of_polylog`,
  `hasPsiHhlAdvantage_of_sublinear`, `hasPhaseRandomisationAdvantage_of_subquad`,
  `hasCksOneAdvantage_of_subquad`, `hasDreamQlsAdvantage_of_div_subquad`,
  `hasDreamQlsAdvantage_of_self`).
* `Papers.arxiv_2509_00913.hypercube_advantage`,
  `Papers.arxiv_2509_00913.modifiedMggGraph_advantage`,
  `Papers.arxiv_2509_00913.sudokuGraph_connected`,
  `Papers.arxiv_2509_00913.sudokuGraph_hasHhlAdvantage_of_polylog`,
  `Papers.arxiv_2509_00913.exists_expanderFamily_advantage`,
  `Papers.arxiv_2509_00913.completeGraph_advantage`,
  `Papers.arxiv_2509_00913.turanGraph_two_advantage`,
  `Papers.arxiv_2509_00913.directedHypercubeGraph_advantage`,
  `Papers.arxiv_2509_00913.exists_infinite_primes_mod_four_eq_three`,
  `Papers.arxiv_2509_00913.directedPaleyGraph_advantage`,
  `Papers.arxiv_2509_00913.gnNoSink_dream_cancellation`,
  `Papers.arxiv_2509_00913.gnc_and_gnSink_tableV_regimes`:
  Tables II–V advantage classifications for hypercube, modified MGG, Sudoku, spectral expanders,
  complete, Turán, directed hypercube, directed Paley, and GN/GNC/GNR regimes.

## Source correspondence

* Sections II.C (`main.tex:275-299`), III.C (Definitions III.4–III.5), IV (Tables II–V),
  VIII item 2 (`main.tex:989`), and S.4 (`main.tex:1227`).
-/

public section

open scoped Matrix
open Filter

namespace Papers.arxiv_2509_00913

/-! ### 1. Section S.4 Uniform Edge-Weight Scaling & Theorem 3 Counterexample -/

section UniformWeightScaling

open ElectricalNetwork SimpleGraph

/-- Scaling a `ResistorNetwork` by `0 ≤ a` multiplies its Laplacian matrix by `a`. -/
theorem resistorNetwork_scale_laplacianMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) {a : ℝ} (ha : 0 ≤ a) :
    (N.scale a ha).laplacianMatrix = a • N.laplacianMatrix := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, ResistorNetwork.laplacianMatrix_apply,
    ResistorNetwork.laplacianMatrix_apply]
  simp_rw [ResistorNetwork.scale_conductance]
  split_ifs <;> simp [Finset.mul_sum]

/-- Replacing uniform unit edge weights by constant resistance `R > 0` scales `G.lapMatrix ℝ`
by `R⁻¹`. -/
theorem resistorNetwork_const_laplacianMatrix_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : ℝ} (hR : 0 < R) :
    (G.resistorNetwork R).laplacianMatrix = R⁻¹ • G.lapMatrix ℝ := by
  have hsc : G.resistorNetwork R = (G.resistorNetwork 1).scale R⁻¹ (inv_nonneg.mpr hR.le) := by
    ext x y
    rw [ResistorNetwork.scale_conductance, SimpleGraph.resistorNetwork_conductance,
      SimpleGraph.resistorNetwork_conductance]
    by_cases hxy : G.Adj x y
    · simp [hxy, hR]
    · simp [hxy]
  rw [hsc, resistorNetwork_scale_laplacianMatrix, simpleGraph_lapMatrix_eq_resistorNetwork]

/-- Uniform positive edge weights leave `matrixSparsity` unchanged (Section S.4). -/
theorem matrixSparsity_resistorNetwork_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : ℝ} (hR : 0 < R) :
    matrixSparsity (G.resistorNetwork R).laplacianMatrix = matrixSparsity (G.lapMatrix ℝ) := by
  rw [resistorNetwork_const_laplacianMatrix_eq_smul G hR,
    matrixSparsity_smul (inv_ne_zero hR.ne')]

/-- Uniform positive edge weights leave `finiteConditionNumber` unchanged (Section S.4). -/
theorem finiteConditionNumber_resistorNetwork_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : ℝ} (hR : 0 < R) :
    finiteConditionNumber (G.resistorNetwork R).laplacianMatrix =
      finiteConditionNumber (G.lapMatrix ℝ) := by
  rw [resistorNetwork_const_laplacianMatrix_eq_smul G hR,
    finiteConditionNumber_smul (inv_ne_zero hR.ne')]

/-- Assigning arbitrary positive edge conductances along edges of `G` preserves `matrixSparsity`
(Section S.4 `main.tex:1227`). -/
theorem matrixSparsity_resistorNetwork_eq_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsupp : ∀ u v, 0 < N.conductance u v ↔ G.Adj u v) :
    matrixSparsity N.laplacianMatrix = matrixSparsity (G.lapMatrix ℝ) := by
  have hG : N.supportGraph = G := SimpleGraph.ext (funext₂ fun u v ↦ propext (hsupp u v))
  classical
  rw [matrixSparsity_def, matrixSparsity_def]
  congr 1; ext v
  rw [rowNonzeros_laplacianMatrix_resistorNetwork, rowNonzeros_lapMatrix_simpleGraph, hG]
  simp

end UniformWeightScaling

section NewGraphCounterexample

open ElectricalNetwork SimpleGraph

/-- **Counterexample for Theorem 3 (`main.tex:966–969`)**: on $G = K_2$
(`⊤ : SimpleGraph (Fin 2)`) with $k = 2$ and repeated tuple $u_0 = u_1 = 0$, the simple twin-vertex
extension has twin degree `1` and eigenvector `unitDemand (Sum.inr 0) (Sum.inr 1)` of eigenvalue
`1 ≠ 2`. -/
theorem twinExtensionGraph_fin2_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let u : Fin 2 → Fin 2 := fun _ ↦ 0
    let H := twinExtensionGraph G (Finset.univ.image u)
    let b := unitDemand (Sum.inr 0 : Fin 2 ⊕ Fin 2) (Sum.inr 1)
    ¬ Function.Injective u ∧ H.degree (Sum.inr 0) = 1 ∧
      (H.lapMatrix ℝ).mulVec b = (1 : ℝ) • b ∧ (H.lapMatrix ℝ).mulVec b ≠ (2 : ℝ) • b := by
  intro G u H b
  have hnot : ¬ Function.Injective u := fun hinj ↦ by
    have h01 : (0 : Fin 2) = 1 := hinj rfl
    exact absurd h01 (by decide)
  have hcard : (Finset.univ.image u).card = 1 := by
    have him : Finset.univ.image u = {0} := by ext x; simp [u, eq_comm]
    rw [him, Finset.card_singleton]
  have hdeg : H.degree (Sum.inr 0) = 1 := by
    rw [degree_twinExtensionGraph_inr, hcard]
  have heig : (H.lapMatrix ℝ).mulVec b = (1 : ℝ) • b := by
    simpa [H, b, hcard] using lapMatrix_twinExtensionGraph_mulVec_unitDemand G (Finset.univ.image u)
  have hne : (H.lapMatrix ℝ).mulVec b ≠ (2 : ℝ) • b := by
    rw [heig]
    intro h
    have hpt := congrFun h (Sum.inr 0)
    have hb : b (Sum.inr 0) = 1 := by simp [b, unitDemand_apply_left]
    simp only [Pi.smul_apply, smul_eq_mul, hb, mul_one] at hpt
    norm_num at hpt
  exact ⟨hnot, hdeg, heig, hne⟩

end NewGraphCounterexample

/-! ### 2. Improved-Solver Advantage Predicates and Asymptotic Thresholds (`main.tex:299`) -/

section SolverHierarchyAndThresholds

/-- Asymptotic exponential advantage for HHL-AA (`main.tex:299-300`):
$\exists \delta > 0,\ \forall^\infty n,\ (N n)^\delta \le R_{\mathrm{HHL\text{-}AA}}$. -/
@[expose, nolint defsWithUnderscore] def HasHhlAaAdvantage (N s κ : ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (N n) ^ δ ≤ hhlAaRuntimeRatio (N n) (s n) (κ n)

/-- Definitional expansion of `HasHhlAaAdvantage`. -/
theorem hasHhlAaAdvantage_iff (N s κ : ℕ → ℝ) :
    HasHhlAaAdvantage N s κ ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (N n) ^ δ ≤ hhlAaRuntimeRatio (N n) (s n) (κ n) :=
  Iff.rfl

/-- Asymptotic exponential advantage for Psi-HHL (`main.tex:299-300`). -/
@[expose, nolint defsWithUnderscore] def HasPsiHhlAdvantage (N s κ : ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (N n) ^ δ ≤ psiHhlRuntimeRatio (N n) (s n) (κ n)

/-- Definitional expansion of `HasPsiHhlAdvantage`. -/
theorem hasPsiHhlAdvantage_iff (N s κ : ℕ → ℝ) :
    HasPsiHhlAdvantage N s κ ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (N n) ^ δ ≤ psiHhlRuntimeRatio (N n) (s n) (κ n) :=
  Iff.rfl

/-- Asymptotic exponential advantage for CKS(1) and AQC(1) (`main.tex:299-300, 440`). -/
@[expose, nolint defsWithUnderscore] def HasCksOneAdvantage (N s κ : ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (N n) ^ δ ≤ cksOneRuntimeRatio (N n) (s n) (κ n)

/-- Definitional expansion of `HasCksOneAdvantage`. -/
theorem hasCksOneAdvantage_iff (N s κ : ℕ → ℝ) :
    HasCksOneAdvantage N s κ ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (N n) ^ δ ≤ cksOneRuntimeRatio (N n) (s n) (κ n) :=
  Iff.rfl

/-- No asymptotic exponential advantage for CKS(1) and AQC(1) (`Nil` in Tables III & V,
including constant or logarithmic speedups $R(\mathcal{N})_2 = o(\mathcal{N}^\delta)$). -/
@[expose, nolint defsWithUnderscore] def HasNoCksOneAdvantage (N s κ : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, cksOneRuntimeRatio (N n) (s n) (κ n) < (N n) ^ δ

/-- Definitional expansion of `HasNoCksOneAdvantage`. -/
theorem hasNoCksOneAdvantage_iff (N s κ : ℕ → ℝ) :
    HasNoCksOneAdvantage N s κ ↔
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, cksOneRuntimeRatio (N n) (s n) (κ n) < (N n) ^ δ :=
  Iff.rfl

/-- `HasNoCksOneAdvantage` implies `¬ HasCksOneAdvantage`. -/
theorem HasNoCksOneAdvantage.not_hasCksOneAdvantage {N s κ : ℕ → ℝ}
    (h : HasNoCksOneAdvantage N s κ) : ¬ HasCksOneAdvantage N s κ := by
  rintro ⟨δ, hδ, hg⟩; obtain ⟨n, h1, h2⟩ := ((h δ hδ).and hg).exists; linarith

/-- Asymptotic exponential advantage for Dream QLS (`main.tex:299-300, 440`). -/
@[expose, nolint defsWithUnderscore] def HasDreamQlsAdvantage (N s κ : ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (N n) ^ δ ≤ dreamQlsRuntimeRatio (N n) (s n) (κ n)

/-- Definitional expansion of `HasDreamQlsAdvantage`. -/
theorem hasDreamQlsAdvantage_iff (N s κ : ℕ → ℝ) :
    HasDreamQlsAdvantage N s κ ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (N n) ^ δ ≤ dreamQlsRuntimeRatio (N n) (s n) (κ n) :=
  Iff.rfl

/-- No asymptotic exponential advantage for Dream QLS (`Nil` in Tables III & V, including
constant or logarithmic speedups $R(\mathcal{N})_3 = o(\mathcal{N}^\delta)$, `main.tex:714`). -/
@[expose, nolint defsWithUnderscore] def HasNoDreamQlsAdvantage (N s κ : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, dreamQlsRuntimeRatio (N n) (s n) (κ n) < (N n) ^ δ

/-- Definitional expansion of `HasNoDreamQlsAdvantage`. -/
theorem hasNoDreamQlsAdvantage_iff (N s κ : ℕ → ℝ) :
    HasNoDreamQlsAdvantage N s κ ↔
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, dreamQlsRuntimeRatio (N n) (s n) (κ n) < (N n) ^ δ :=
  Iff.rfl

/-- `HasNoDreamQlsAdvantage` implies `¬ HasDreamQlsAdvantage`. -/
theorem HasNoDreamQlsAdvantage.not_hasDreamQlsAdvantage {N s κ : ℕ → ℝ}
    (h : HasNoDreamQlsAdvantage N s κ) : ¬ HasDreamQlsAdvantage N s κ := by
  rintro ⟨δ, hδ, hg⟩; obtain ⟨n, h1, h2⟩ := ((h δ hδ).and hg).exists; linarith

private lemma one_lt_log_of_exp_lt {x : ℝ} (hx : Real.exp 1 < x) : 1 < Real.log x := by
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx

private lemma one_le_log_log_of_exp_exp_lt {x : ℝ} (hx : Real.exp (Real.exp 1) < x) :
    1 ≤ Real.log (Real.log x) := by
  rw [← Real.log_exp 1]
  refine (Real.log_lt_log (Real.exp_pos 1) ?_).le
  rw [← Real.log_exp (Real.exp 1)]
  exact Real.log_lt_log (Real.exp_pos _) hx

/-- Pointwise dominance: `hhlAaRuntimeRatio N s κ ≤ cksOneRuntimeRatio N s κ` for `N > e^e`
and `s, κ ≥ 1`. -/
theorem hhlAaRuntimeRatio_le_cksOneRuntimeRatio {N s κ : ℝ} (hN : Real.exp (Real.exp 1) < N)
    (hs : 1 ≤ s) (hκ : 1 ≤ κ) : hhlAaRuntimeRatio N s κ ≤ cksOneRuntimeRatio N s κ := by
  have hlogN1 : 1 < Real.log N :=
    one_lt_log_of_exp_lt ((lt_trans (Real.exp_lt_exp.mpr (by simp [Real.one_lt_exp_iff])) hN))
  have hlogN_pos : 0 < Real.log N := zero_lt_one.trans hlogN1
  have hll_pos : 0 < Real.log (Real.log N) := by linarith [one_le_log_log_of_exp_exp_lt hN]
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have hprod1 : 1 < Real.log N * s * κ :=
    lt_of_lt_of_le (lt_of_lt_of_le hlogN1 (le_mul_of_one_le_right hlogN_pos.le hs))
      (le_mul_of_one_le_right (by positivity) hκ)
  have hlog_prod_pos : 0 < Real.log (Real.log N * s * κ) := Real.log_pos hprod1
  have hlog_prod_le : Real.log (Real.log N * s * κ) ≤ Real.log N * s * κ :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans hprod1)).trans (sub_le_self _ zero_le_one)
  have hk3 : Real.sqrt κ * κ = κ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rw [← Real.rpow_one κ]
    rw [← Real.rpow_add hκ_pos]; norm_num
  have hsq : Real.sqrt κ * Real.log (Real.log N * s * κ) ≤
      Real.log N * κ ^ (3 / 2 : ℝ) * s := by
    have hmul : Real.sqrt κ * (Real.log N * s * κ) = Real.log N * κ ^ (3 / 2 : ℝ) * s := by
      calc Real.sqrt κ * (Real.log N * s * κ) = Real.log N * (Real.sqrt κ * κ) * s := by ring
        _ = Real.log N * κ ^ (3 / 2 : ℝ) * s := by rw [hk3]
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hlog_prod_le (Real.sqrt_nonneg κ)
  rw [hhlAaRuntimeRatio_def, cksOneRuntimeRatio_def]
  have hN_pos : 0 < N := (Real.exp_pos _).trans hN
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hN_pos.le hlogN_pos.le)
  exact div_le_div_of_nonneg_left hll_pos.le
    (mul_pos (Real.sqrt_pos.mpr hκ_pos) hlog_prod_pos) hsq

/-- Pointwise dominance: `cksOneRuntimeRatio N s κ ≤ dreamQlsRuntimeRatio N s κ` for `N > e^e`
and `s, κ ≥ 1`. -/
theorem cksOneRuntimeRatio_le_dreamQlsRuntimeRatio {N s κ : ℝ} (hN : Real.exp (Real.exp 1) < N)
    (hs : 1 ≤ s) (hκ : 1 ≤ κ) : cksOneRuntimeRatio N s κ ≤ dreamQlsRuntimeRatio N s κ := by
  have hlogN1 : 1 < Real.log N :=
    one_lt_log_of_exp_lt ((lt_trans (Real.exp_lt_exp.mpr (by simp [Real.one_lt_exp_iff])) hN))
  have hlogN_pos : 0 < Real.log N := zero_lt_one.trans hlogN1
  have hll_pos : 0 < Real.log (Real.log N) := by linarith [one_le_log_log_of_exp_exp_lt hN]
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have hle_prod : Real.log N ≤ Real.log N * s * κ :=
    le_trans (le_mul_of_one_le_right hlogN_pos.le hs)
      (le_mul_of_one_le_right (mul_nonneg hlogN_pos.le (by linarith)) hκ)
  have hlog_le : Real.log (Real.log N) ≤ Real.log (Real.log N * s * κ) :=
    Real.log_le_log hlogN_pos hle_prod
  have hlog_prod_pos : 0 < Real.log (Real.log N * s * κ) := hll_pos.trans_le hlog_le
  have hratio : Real.log (Real.log N) / (Real.sqrt κ * Real.log (Real.log N * s * κ)) ≤
      Real.sqrt s / Real.sqrt κ := by
    have h1 : Real.log (Real.log N) / Real.log (Real.log N * s * κ) ≤ Real.sqrt s :=
      ((div_le_one hlog_prod_pos).mpr hlog_le).trans (Real.one_le_sqrt.mpr hs)
    rw [mul_comm (Real.sqrt κ), ← div_div]
    exact div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg κ)
  rw [cksOneRuntimeRatio_def, dreamQlsRuntimeRatio_def]
  have hN_pos : 0 < N := (Real.exp_pos _).trans hN
  exact mul_le_mul_of_nonneg_left hratio (div_nonneg hN_pos.le hlogN_pos.le)

/-- HHL advantage implies advantage under HHL-AA, Psi-HHL, CKS(1)/AQC(1), and Dream QLS
(`main.tex:386`). -/
theorem HasHhlAdvantage.to_improved_solvers {N s κ : ℕ → ℝ} (h : HasHhlAdvantage N s κ)
    (hN : ∀ᶠ n in atTop, Real.exp (Real.exp 1) < N n) (hs : ∀ᶠ n in atTop, 1 ≤ s n)
    (hκ : ∀ᶠ n in atTop, 1 ≤ κ n) :
    HasHhlAaAdvantage N s κ ∧ HasPsiHhlAdvantage N s κ ∧
      HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  obtain ⟨δ, hδ, h⟩ := h
  have h_aa : ∀ᶠ n in atTop, (N n) ^ δ ≤ hhlAaRuntimeRatio (N n) (s n) (κ n) := by
    filter_upwards [h, hN, hs, hκ] with n hn hNn hsn hκn
    have hN1 : Real.exp 1 < N n :=
      (Real.exp_lt_exp.mpr (by simp [Real.one_lt_exp_iff])).trans hNn
    exact hn.trans (hhlRuntimeRatio_le_hhlAaRuntimeRatio hN1 (by linarith) hκn)
  have h_psi : ∀ᶠ n in atTop, (N n) ^ δ ≤ psiHhlRuntimeRatio (N n) (s n) (κ n) := by
    filter_upwards [h_aa, hN, hs, hκ] with n hn hNn hsn hκn
    have hN1 : Real.exp 1 < N n :=
      (Real.exp_lt_exp.mpr (by simp [Real.one_lt_exp_iff])).trans hNn
    exact hn.trans (hhlAaRuntimeRatio_le_psiHhlRuntimeRatio hN1 (by linarith) hκn)
  have h_cks : ∀ᶠ n in atTop, (N n) ^ δ ≤ cksOneRuntimeRatio (N n) (s n) (κ n) := by
    filter_upwards [h_aa, hN, hs, hκ] with n hn hNn hsn hκn
    exact hn.trans (hhlAaRuntimeRatio_le_cksOneRuntimeRatio hNn hsn hκn)
  have h_dream : ∀ᶠ n in atTop, (N n) ^ δ ≤ dreamQlsRuntimeRatio (N n) (s n) (κ n) := by
    filter_upwards [h_cks, hN, hs, hκ] with n hn hNn hsn hκn
    exact hn.trans (cksOneRuntimeRatio_le_dreamQlsRuntimeRatio hNn hsn hκn)
  exact ⟨⟨δ, hδ, h_aa⟩, ⟨δ, hδ, h_psi⟩, ⟨δ, hδ, h_cks⟩, ⟨δ, hδ, h_dream⟩⟩

private lemma tendsto_rpow_div_log_pow_atTop {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ δ / (Real.log x) ^ k) atTop atTop := by
  have hlo : (fun x : ℝ ↦ (Real.log x) ^ (k : ℝ)) =o[atTop] fun x ↦ x ^ δ :=
    isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ
  have hlim : Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x ^ δ) atTop (nhds 0) :=
    hlo.tendsto_div_nhds_zero.congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
      rw [Real.rpow_natCast])
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ k / x ^ δ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (pow_pos (Real.log_pos hx) k) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) δ)
  refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, hpos⟩)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
  simp only [Function.comp_apply, inv_div]

private lemma eventually_rpow_half_le_of_div_log_pow {N R : ℕ → ℝ} {η c : ℝ} (hη : 0 < η)
    (hc : 0 < c) (hN : Tendsto N atTop atTop) (k : ℕ)
    (hbd : ∀ᶠ n in atTop, c * (N n ^ η / (Real.log (N n)) ^ k) ≤ R n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (N n) ^ δ ≤ R n := by
  refine ⟨η / 2, half_pos hη, ?_⟩
  have hlim : Tendsto (fun n ↦ c * (N n ^ (η / 2) / (Real.log (N n)) ^ k)) atTop atTop :=
    Tendsto.const_mul_atTop hc ((tendsto_rpow_div_log_pow_atTop (half_pos hη) k).comp hN)
  filter_upwards [hN.eventually_gt_atTop 1, hbd, (tendsto_atTop.mp hlim) 1] with n hN1 hbn hln
  have hN_pos : 0 < N n := zero_lt_one.trans hN1
  have hsplit : N n ^ η = N n ^ (η / 2) * N n ^ (η / 2) := by
    rw [← Real.rpow_add hN_pos, add_halves]
  have h1 : N n ^ (η / 2) ≤ c * (N n ^ η / (Real.log (N n)) ^ k) := by
    calc N n ^ (η / 2)
        ≤ N n ^ (η / 2) * (c * (N n ^ (η / 2) / (Real.log (N n)) ^ k)) :=
          le_mul_of_one_le_right (Real.rpow_pos_of_pos hN_pos _).le hln
      _ = c * (N n ^ η / (Real.log (N n)) ^ k) := by rw [hsplit]; ring
  exact h1.trans hbn

private lemma eventually_lt_rpow_of_eventually_le_one {N R : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hR : ∀ᶠ n in atTop, R n ≤ 1) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, R n < (N n) ^ δ := by
  intro δ hδ
  filter_upwards [hN.eventually_gt_atTop 1, hR] with n hN1 hRn
  exact hRn.trans_lt (Real.one_lt_rpow hN1 hδ)

/-- **Section II.C HHL advantage threshold** (`main.tex:299`): if
$\kappa^{5/2} s \le C N^{1-\delta}$ for some $\delta > 0$ and $N \to \infty$, then HHL wins. -/
theorem hasHhlAdvantage_of_sublinear {N s κ : ℕ → ℝ} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hN : Tendsto N atTop atTop) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hκ : ∀ᶠ n in atTop, 0 < κ n)
    (hbd : ∀ᶠ n in atTop, κ n ^ (5 / 2 : ℝ) * s n ≤ C * N n ^ (1 - δ)) :
    HasHhlAdvantage N s κ := by
  refine eventually_rpow_half_le_of_div_log_pow hδ (inv_pos.mpr hC) hN 2 ?_
  filter_upwards [hN.eventually_gt_atTop (Real.exp (Real.exp 1)), hs, hκ, hbd]
    with n hNn hsn hκn hbn
  have hN_pos : 0 < N n := (Real.exp_pos _).trans hNn
  have hll_ge : 1 ≤ Real.log (Real.log (N n)) := one_le_log_log_of_exp_exp_lt hNn
  have hden_pos : 0 < κ n ^ (5 / 2 : ℝ) * s n := mul_pos (Real.rpow_pos_of_pos hκn _) hsn
  have hN_eq : N n / N n ^ (1 - δ) = N n ^ δ := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos,
      add_sub_cancel, Real.rpow_one]
  have hrew : hhlRuntimeRatio (N n) (s n) (κ n) =
      (N n / (κ n ^ (5 / 2 : ℝ) * s n)) *
        (Real.log (Real.log (N n)) / (Real.log (N n)) ^ 2) := by
    rw [hhlRuntimeRatio_def]; ring
  rw [hrew]
  calc C⁻¹ * (N n ^ δ / (Real.log (N n)) ^ 2)
      = (N n / (C * N n ^ (1 - δ))) * (1 / (Real.log (N n)) ^ 2) := by
        rw [← hN_eq]; ring
    _ ≤ (N n / (κ n ^ (5 / 2 : ℝ) * s n)) *
          (Real.log (Real.log (N n)) / (Real.log (N n)) ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_left hN_pos.le hden_pos hbn)
          (div_le_div_of_nonneg_right hll_ge (sq_nonneg _))
          (by positivity) (div_nonneg hN_pos.le hden_pos.le)

/-- Asymptotic exponential advantage for the phase randomisation method (`main.tex:277, 299`). -/
@[expose, nolint defsWithUnderscore]
def HasPhaseRandomisationAdvantage (N κ : ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (N n) ^ δ ≤ phaseRandomisationRuntimeRatio (N n) (κ n)

/-- Definitional expansion of `HasPhaseRandomisationAdvantage`. -/
theorem hasPhaseRandomisationAdvantage_iff (N κ : ℕ → ℝ) :
    HasPhaseRandomisationAdvantage N κ ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (N n) ^ δ ≤ phaseRandomisationRuntimeRatio (N n) (κ n) :=
  Iff.rfl

/-- **Section II.C Psi-HHL threshold** (`main.tex:277`): if $\kappa^{1/2} s \le C N^{1-\delta}$
for $\delta > 0$, then Psi-HHL achieves asymptotic advantage. -/
theorem hasPsiHhlAdvantage_of_sublinear {N s κ : ℕ → ℝ} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hN : Tendsto N atTop atTop) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hκ : ∀ᶠ n in atTop, 0 < κ n)
    (hbd : ∀ᶠ n in atTop, κ n ^ (1 / 2 : ℝ) * s n ≤ C * N n ^ (1 - δ)) :
    HasPsiHhlAdvantage N s κ := by
  refine eventually_rpow_half_le_of_div_log_pow hδ (inv_pos.mpr hC) hN 2 ?_
  filter_upwards [hN.eventually_gt_atTop (Real.exp (Real.exp 1)), hs, hκ, hbd]
    with n hNn hsn hκn hbn
  have hN_pos : 0 < N n := (Real.exp_pos _).trans hNn
  have hll_ge : 1 ≤ Real.log (Real.log (N n)) := one_le_log_log_of_exp_exp_lt hNn
  have hden_pos : 0 < κ n ^ (1 / 2 : ℝ) * s n := mul_pos (Real.rpow_pos_of_pos hκn _) hsn
  have hN_eq : N n / N n ^ (1 - δ) = N n ^ δ := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos,
      add_sub_cancel, Real.rpow_one]
  have hrew : psiHhlRuntimeRatio (N n) (s n) (κ n) =
      (N n / (κ n ^ (1 / 2 : ℝ) * s n)) *
        (Real.log (Real.log (N n)) / (Real.log (N n)) ^ 2) := by
    rw [psiHhlRuntimeRatio_def]; ring
  rw [hrew]
  calc C⁻¹ * (N n ^ δ / (Real.log (N n)) ^ 2)
      = (N n / (C * N n ^ (1 - δ))) * (1 / (Real.log (N n)) ^ 2) := by
        rw [← hN_eq]; ring
    _ ≤ (N n / (κ n ^ (1 / 2 : ℝ) * s n)) *
          (Real.log (Real.log (N n)) / (Real.log (N n)) ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_left hN_pos.le hden_pos hbn)
          (div_le_div_of_nonneg_right hll_ge (sq_nonneg _))
          (by positivity) (div_nonneg hN_pos.le hden_pos.le)

/-- **Section II.C Phase Randomisation threshold** (`main.tex:277`): sparsity cancels against
CLS, so `κ ≤ C N^{2-δ}` with `1 < κ` (or `κ = 1` excluded at `log 1`) suffices. -/
theorem hasPhaseRandomisationAdvantage_of_subquad {N κ : ℕ → ℝ} {δ C : ℝ} (hδ : 0 < δ)
    (hC : 0 < C) (hN : Tendsto N atTop atTop) (hκ : ∀ᶠ n in atTop, 1 < κ n)
    (hbd : ∀ᶠ n in atTop, κ n ≤ C * N n ^ (2 - δ)) :
    HasPhaseRandomisationAdvantage N κ := by
  let C' := Real.sqrt C * (max (Real.log C) 0 + 2)
  have hC' : 0 < C' := by positivity
  refine eventually_rpow_half_le_of_div_log_pow (half_pos hδ) (inv_pos.mpr hC') hN 3 ?_
  filter_upwards [hN.eventually_gt_atTop (Real.exp (Real.exp 1)), hκ, hbd] with n hNn hκn hbn
  have hN1 : 1 < N n :=
    lt_trans (by have h1 : (1 : ℝ) < Real.exp 1 := by simp [Real.one_lt_exp_iff]
                 exact lt_trans h1 (Real.exp_lt_exp.mpr h1)) hNn
  have hN_pos : 0 < N n := zero_lt_one.trans hN1
  have hlogN1 : 1 < Real.log (N n) :=
    one_lt_log_of_exp_lt ((Real.exp_lt_exp.mpr (by simp [Real.one_lt_exp_iff])).trans hNn)
  have hll_ge : 1 ≤ Real.log (Real.log (N n)) := one_le_log_log_of_exp_exp_lt hNn
  have hlogκ_pos : 0 < Real.log (κ n) := Real.log_pos hκn
  have hκ_pos : 0 < κ n := zero_lt_one.trans hκn
  have hlogκ_le : Real.log (κ n) ≤ (max (Real.log C) 0 + 2) * Real.log (N n) := by
    have h1 := Real.log_le_log hκ_pos hbn
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hN_pos _).ne', Real.log_rpow hN_pos] at h1
    have h2 : Real.log C ≤ max (Real.log C) 0 * Real.log (N n) :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hlogN1.le)
    have h3 : (2 - δ) * Real.log (N n) ≤ 2 * Real.log (N n) := by nlinarith
    linarith
  have hsqrt_le : κ n ^ (1 / 2 : ℝ) ≤ Real.sqrt C * N n ^ (1 - δ / 2) := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (κ n) ≤ Real.sqrt (C * N n ^ (2 - δ)) := Real.sqrt_le_sqrt hbn
      _ = Real.sqrt C * Real.sqrt (N n ^ (2 - δ)) := Real.sqrt_mul hC.le _
      _ = Real.sqrt C * N n ^ (1 - δ / 2) := by
          rw [Real.sqrt_eq_rpow (N n ^ (2 - δ)), ← Real.rpow_mul hN_pos.le]; congr 2; ring
  have hden_le : κ n ^ (1 / 2 : ℝ) * Real.log (κ n) ≤ C' * N n ^ (1 - δ / 2) * Real.log (N n) := by
    calc κ n ^ (1 / 2 : ℝ) * Real.log (κ n)
        ≤ (Real.sqrt C * N n ^ (1 - δ / 2)) * ((max (Real.log C) 0 + 2) * Real.log (N n)) :=
          mul_le_mul hsqrt_le hlogκ_le hlogκ_pos.le (by positivity)
      _ = C' * N n ^ (1 - δ / 2) * Real.log (N n) := by dsimp [C']; ring
  have hN_eq : N n / N n ^ (1 - δ / 2) = N n ^ (δ / 2) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos,
      add_sub_cancel, Real.rpow_one]
  have hden_pos : 0 < κ n ^ (1 / 2 : ℝ) * Real.log (κ n) :=
    mul_pos (Real.rpow_pos_of_pos hκ_pos _) hlogκ_pos
  rw [phaseRandomisationRuntimeRatio_def,
    show (N n / Real.log (N n)) *
        (Real.log (Real.log (N n)) / (Real.log (N n) * κ n ^ (1 / 2 : ℝ) * Real.log (κ n))) =
      (N n / (κ n ^ (1 / 2 : ℝ) * Real.log (κ n))) *
        (Real.log (Real.log (N n)) / (Real.log (N n)) ^ 2) by ring]
  calc C'⁻¹ * (N n ^ (δ / 2) / (Real.log (N n)) ^ 3)
      = (N n / (C' * N n ^ (1 - δ / 2) * Real.log (N n))) * (1 / (Real.log (N n)) ^ 2) := by
        rw [← hN_eq]
        field_simp [hC'.ne', (zero_lt_one.trans hlogN1).ne',
          (Real.rpow_pos_of_pos hN_pos _).ne']
    _ ≤ (N n / (κ n ^ (1 / 2 : ℝ) * Real.log (κ n))) *
          (Real.log (Real.log (N n)) / (Real.log (N n)) ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_left hN_pos.le hden_pos hden_le)
          (div_le_div_of_nonneg_right hll_ge (sq_nonneg _))
          (by positivity) (div_nonneg hN_pos.le hden_pos.le)

/-- **Section II.C Dream QLS self-scaling** (`main.tex:277`): whenever $\kappa = s > 0$,
$R(\mathcal{N})_3 = \mathcal{N} / \mathrm{log}(\mathcal{N}) \to \infty$ regardless of $s$. -/
theorem hasDreamQlsAdvantage_of_self {N s : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 < s n) : HasDreamQlsAdvantage N s s := by
  refine eventually_rpow_half_le_of_div_log_pow zero_lt_one zero_lt_one hN 1 ?_
  filter_upwards [hs] with n hsn
  rw [dreamQlsRuntimeRatio_self (N n) hsn, Real.rpow_one, pow_one, one_mul]

/-- Polylogarithmic `s` and `κ` (or $s \le N^{\alpha}$ with $\alpha < 1$) imply `HasHhlAdvantage`.
-/
theorem hasHhlAdvantage_of_polylog {N s κ : ℕ → ℝ} {C₁ C₂ : ℝ} (p q : ℕ) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (hN : Tendsto N atTop atTop) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hκ : ∀ᶠ n in atTop, 0 < κ n)
    (hs_bd : ∀ᶠ n in atTop, s n ≤ C₁ * (Real.log (N n)) ^ p)
    (hκ_bd : ∀ᶠ n in atTop, κ n ≤ C₂ * (Real.log (N n)) ^ q) :
    HasHhlAdvantage N s κ := by
  have hlo :
      (fun x : ℝ ↦ (Real.log x) ^ ((3 * q + p : ℕ) : ℝ)) =o[atTop] fun x ↦ x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop _ (by norm_num)
  have hlog_bd : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (3 * q + p) ≤ x ^ (1 / 2 : ℝ) := by
    filter_upwards [(hlo.bound zero_lt_one), eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog0 : 0 ≤ Real.log x := (Real.log_pos hx1).le
    have hx0 : 0 ≤ x ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _).le
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog0 _),
      Real.norm_of_nonneg hx0, one_mul] at hx
    exact hx
  refine hasHhlAdvantage_of_sublinear (δ := 1 / 2) (C := max C₂ 1 ^ 3 * C₁)
    (by norm_num) (by positivity) hN hs hκ ?_
  filter_upwards [hN.eventually_gt_atTop (Real.exp 1), hs, hκ, hs_bd, hκ_bd,
    hN.eventually hlog_bd] with n hNn hsn hκn hsb hκb hlogb
  have hlogN1 : 1 ≤ Real.log (N n) := (one_lt_log_of_exp_lt hNn).le
  have hC2_ge : 1 ≤ max C₂ 1 := le_max_right C₂ 1
  have hκ_le : κ n ≤ max C₂ 1 * (Real.log (N n)) ^ q :=
    hκb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) q))
  have hκ_le1 : 1 ≤ max C₂ 1 * (Real.log (N n)) ^ q :=
    one_le_mul_of_one_le_of_one_le hC2_ge (one_le_pow₀ hlogN1)
  have h52 : κ n ^ (5 / 2 : ℝ) ≤ (max C₂ 1 * (Real.log (N n)) ^ q) ^ 3 := by
    calc κ n ^ (5 / 2 : ℝ)
        ≤ (max C₂ 1 * (Real.log (N n)) ^ q) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow hκn.le hκ_le (by norm_num)
      _ ≤ (max C₂ 1 * (Real.log (N n)) ^ q) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hκ_le1 (by norm_num)
      _ = (max C₂ 1 * (Real.log (N n)) ^ q) ^ 3 := Real.rpow_natCast _ 3
  have hN_eq : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [hN_eq]
  calc κ n ^ (5 / 2 : ℝ) * s n
      ≤ (max C₂ 1 * (Real.log (N n)) ^ q) ^ 3 * (C₁ * (Real.log (N n)) ^ p) :=
        mul_le_mul h52 hsb hsn.le (by positivity)
    _ = (max C₂ 1 ^ 3 * C₁) * (Real.log (N n)) ^ (3 * q + p) := by
        rw [mul_pow, ← pow_mul, mul_comm q 3, pow_add]; ring
    _ ≤ (max C₂ 1 ^ 3 * C₁) * (N n) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hlogb (by positivity)

/-- **Section II.C CKS(1)/AQC(1) advantage threshold** (`main.tex:299`): if $\kappa$ grows strictly
slower than $N^2$ ($\kappa \le C N^{2-\delta}$) and $s \le C N^{\alpha}$, CKS(1) wins. -/
theorem hasCksOneAdvantage_of_subquad {N s κ : ℕ → ℝ} {δ α C : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α)
    (hC : 0 < C) (hN : Tendsto N atTop atTop) (hs1 : ∀ᶠ n in atTop, 1 ≤ s n)
    (hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n)
    (hs_bd : ∀ᶠ n in atTop, s n ≤ C * N n ^ α)
    (hκ_bd : ∀ᶠ n in atTop, κ n ≤ C * N n ^ (2 - δ)) :
    HasCksOneAdvantage N s κ := by
  let K := Real.sqrt C * (α + 3)
  have hK : 0 < K := by positivity
  refine eventually_rpow_half_le_of_div_log_pow (half_pos hδ) (inv_pos.mpr hK) hN 2 ?_
  have hc2 : ∀ᶠ x : ℝ in atTop, C ^ 2 * Real.log x ≤ x := by
    have hlo : Real.log =o[atTop] fun x : ℝ ↦ x := by
      simpa using isLittleO_log_rpow_rpow_atTop 1 one_pos
    filter_upwards [(hlo.bound (inv_pos.mpr (sq_pos_of_pos hC))),
      eventually_gt_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_pos hx1).le,
      Real.norm_of_nonneg (zero_lt_one.trans hx1).le] at hx
    calc C ^ 2 * Real.log x ≤ C ^ 2 * ((C ^ 2)⁻¹ * x) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = x := by field_simp [hC.ne']
  filter_upwards [hN.eventually_gt_atTop (Real.exp (Real.exp 1)), hs1, hκ1, hs_bd, hκ_bd,
    hN.eventually hc2] with n hNn hsn hκn hsb hκb hc2n
  have hN1 : 1 < N n :=
    lt_trans (by have h1 : (1 : ℝ) < Real.exp 1 := by simp [Real.one_lt_exp_iff]
                 exact lt_trans h1 (Real.exp_lt_exp.mpr h1)) hNn
  have hN_pos : 0 < N n := zero_lt_one.trans hN1
  have hlogN1 : 1 < Real.log (N n) :=
    one_lt_log_of_exp_lt ((Real.exp_lt_exp.mpr (by simp [Real.one_lt_exp_iff])).trans hNn)
  have hlogN_pos : 0 < Real.log (N n) := zero_lt_one.trans hlogN1
  have hll_ge : 1 ≤ Real.log (Real.log (N n)) := one_le_log_log_of_exp_exp_lt hNn
  have hκ_pos : 0 < κ n := zero_lt_one.trans_le hκn
  have hprod1 : 1 < Real.log (N n) * s n * κ n :=
    lt_of_lt_of_le (lt_of_lt_of_le hlogN1 (le_mul_of_one_le_right hlogN_pos.le hsn))
      (le_mul_of_one_le_right (by positivity) hκn)
  have hlog_prod_pos : 0 < Real.log (Real.log (N n) * s n * κ n) := Real.log_pos hprod1
  have hprod_le : Real.log (N n) * s n * κ n ≤ N n ^ (α + 3) := by
    calc Real.log (N n) * s n * κ n
        ≤ Real.log (N n) * (C * N n ^ α) * (C * N n ^ (2 - δ)) := by
          gcongr
      _ = (C ^ 2 * Real.log (N n)) * N n ^ α * N n ^ (2 - δ) := by ring
      _ ≤ N n * N n ^ α * N n ^ (2 - δ) := by gcongr
      _ ≤ N n * N n ^ α * N n ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith))
            (by positivity)
      _ = N n ^ (α + 3) := by
          conv_lhs => left; left; rw [← Real.rpow_one (N n)]
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 1; ring
  have hlog_prod_le : Real.log (Real.log (N n) * s n * κ n) ≤ (α + 3) * Real.log (N n) := by
    calc Real.log (Real.log (N n) * s n * κ n)
        ≤ Real.log (N n ^ (α + 3)) := Real.log_le_log (zero_lt_one.trans hprod1) hprod_le
      _ = (α + 3) * Real.log (N n) := Real.log_rpow hN_pos _
  have hsqrt_le : Real.sqrt (κ n) ≤ Real.sqrt C * N n ^ (1 - δ / 2) := by
    calc Real.sqrt (κ n)
        ≤ Real.sqrt (C * N n ^ (2 - δ)) := Real.sqrt_le_sqrt hκb
      _ = Real.sqrt C * Real.sqrt (N n ^ (2 - δ)) := Real.sqrt_mul hC.le _
      _ = Real.sqrt C * N n ^ (1 - δ / 2) := by
          rw [Real.sqrt_eq_rpow (N n ^ (2 - δ)), ← Real.rpow_mul hN_pos.le]; congr 2; ring
  have hN_split : N n / N n ^ (1 - δ / 2) = N n ^ (δ / 2) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos,
      add_sub_cancel, Real.rpow_one]
  rw [cksOneRuntimeRatio_def]
  calc K⁻¹ * (N n ^ (δ / 2) / (Real.log (N n)) ^ 2)
      = (N n / Real.log (N n)) *
          (1 / ((Real.sqrt C * N n ^ (1 - δ / 2)) * ((α + 3) * Real.log (N n)))) := by
        rw [← hN_split]; dsimp [K]
        field_simp [(Real.sqrt_pos.mpr hC).ne', (show α + 3 ≠ 0 by linarith),
          hlogN_pos.ne', (Real.rpow_pos_of_pos hN_pos _).ne']
    _ ≤ (N n / Real.log (N n)) *
          (Real.log (Real.log (N n)) /
            (Real.sqrt (κ n) * Real.log (Real.log (N n) * s n * κ n))) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hN_pos.le hlogN_pos.le)
        exact div_le_div₀ (by positivity) hll_ge
          (mul_pos (Real.sqrt_pos.mpr hκ_pos) hlog_prod_pos)
          (mul_le_mul hsqrt_le hlog_prod_le hlog_prod_pos.le (by positivity))

/-- **Section II.C Dream QLS advantage threshold** (`main.tex:299`): if
$\kappa / s \le C N^{2-\delta}$ for some $\delta > 0$, then Dream QLS wins. -/
theorem hasDreamQlsAdvantage_of_div_subquad {N s κ : ℕ → ℝ} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hN : Tendsto N atTop atTop) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hκ : ∀ᶠ n in atTop, 0 < κ n)
    (hbd : ∀ᶠ n in atTop, κ n / s n ≤ C * N n ^ (2 - δ)) :
    HasDreamQlsAdvantage N s κ := by
  refine eventually_rpow_half_le_of_div_log_pow (half_pos hδ)
    (inv_pos.mpr (Real.sqrt_pos.mpr hC)) hN 1 ?_
  filter_upwards [hN.eventually_gt_atTop (Real.exp 1), hs, hκ, hbd] with n hNn hsn hκn hbn
  have hN_pos : 0 < N n := (Real.exp_pos 1).trans hNn
  have hlog_pos : 0 < Real.log (N n) := zero_lt_one.trans (one_lt_log_of_exp_lt hNn)
  have hsqrt_le : Real.sqrt (κ n) / Real.sqrt (s n) ≤ Real.sqrt C * N n ^ (1 - δ / 2) := by
    rw [← Real.sqrt_div hκn.le]
    calc Real.sqrt (κ n / s n)
        ≤ Real.sqrt (C * N n ^ (2 - δ)) := Real.sqrt_le_sqrt hbn
      _ = Real.sqrt C * Real.sqrt (N n ^ (2 - δ)) := Real.sqrt_mul hC.le _
      _ = Real.sqrt C * N n ^ (1 - δ / 2) := by
          rw [Real.sqrt_eq_rpow (N n ^ (2 - δ)), ← Real.rpow_mul hN_pos.le]; congr 2; ring
  have hinv : (Real.sqrt C)⁻¹ / N n ^ (1 - δ / 2) ≤ Real.sqrt (s n) / Real.sqrt (κ n) := by
    have h1 :
        1 / (Real.sqrt C * N n ^ (1 - δ / 2)) ≤ 1 / (Real.sqrt (κ n) / Real.sqrt (s n)) :=
      one_div_le_one_div_of_le (div_pos (Real.sqrt_pos.mpr hκn) (Real.sqrt_pos.mpr hsn)) hsqrt_le
    rw [one_div_div] at h1
    calc (Real.sqrt C)⁻¹ / N n ^ (1 - δ / 2)
        = 1 / (Real.sqrt C * N n ^ (1 - δ / 2)) := by
          field_simp [(Real.sqrt_pos.mpr hC).ne', (Real.rpow_pos_of_pos hN_pos _).ne']
      _ ≤ Real.sqrt (s n) / Real.sqrt (κ n) := h1
  have hN_split : N n / N n ^ (1 - δ / 2) = N n ^ (δ / 2) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos,
      add_sub_cancel, Real.rpow_one]
  rw [dreamQlsRuntimeRatio_def, pow_one]
  calc (Real.sqrt C)⁻¹ * (N n ^ (δ / 2) / Real.log (N n))
      = (N n / Real.log (N n)) * ((Real.sqrt C)⁻¹ / N n ^ (1 - δ / 2)) := by
        rw [← hN_split]
        field_simp [(Real.sqrt_pos.mpr hC).ne', hlog_pos.ne',
          (Real.rpow_pos_of_pos hN_pos _).ne']
    _ ≤ (N n / Real.log (N n)) * (Real.sqrt (s n) / Real.sqrt (κ n)) :=
        mul_le_mul_of_nonneg_left hinv (div_nonneg hN_pos.le hlog_pos.le)

/-- Negative HHL criterion: $c N \le \kappa^{5/2} s$ ($c > 0$) forces `HasNoHhlAdvantage`. -/
theorem hasNoHhlAdvantage_of_ge {N s κ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hN : Tendsto N atTop atTop) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hκ : ∀ᶠ n in atTop, 0 < κ n)
    (hbd : ∀ᶠ n in atTop, c * N n ≤ κ n ^ (5 / 2 : ℝ) * s n) :
    HasNoHhlAdvantage N s κ := by
  refine eventually_lt_rpow_of_eventually_le_one hN ?_
  have hlog : Tendsto (fun n ↦ Real.log (N n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN
  filter_upwards [hN.eventually_gt_atTop (Real.exp (Real.exp 1)), hs, hκ, hbd,
    hlog.eventually_ge_atTop c⁻¹] with n hNn hsn hκn hbn hlg
  have hN_pos : 0 < N n := (Real.exp_pos _).trans hNn
  have hlog_pos : 0 < Real.log (N n) :=
    zero_lt_one.trans (one_lt_log_of_exp_lt
      ((Real.exp_lt_exp.mpr (by simp [Real.one_lt_exp_iff])).trans hNn))
  have hll_le : Real.log (Real.log (N n)) ≤ Real.log (N n) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (sub_le_self _ zero_le_one)
  have hden_pos : 0 < κ n ^ (5 / 2 : ℝ) * s n := mul_pos (Real.rpow_pos_of_pos hκn _) hsn
  have hNs : N n / (κ n ^ (5 / 2 : ℝ) * s n) ≤ c⁻¹ := by
    rw [div_le_iff₀ hden_pos]
    calc N n = c⁻¹ * (c * N n) := (inv_mul_cancel_left₀ hc.ne' _).symm
      _ ≤ c⁻¹ * (κ n ^ (5 / 2 : ℝ) * s n) := mul_le_mul_of_nonneg_left hbn (inv_nonneg.mpr hc.le)
  rw [hhlRuntimeRatio_def, show (N n / Real.log (N n)) *
      (Real.log (Real.log (N n)) / (Real.log (N n) * κ n ^ (5 / 2 : ℝ) * s n)) =
      (N n / (κ n ^ (5 / 2 : ℝ) * s n)) * (Real.log (Real.log (N n)) / (Real.log (N n)) ^ 2) by
      ring]
  calc (N n / (κ n ^ (5 / 2 : ℝ) * s n)) * (Real.log (Real.log (N n)) / (Real.log (N n)) ^ 2)
      ≤ c⁻¹ * (Real.log (N n) / (Real.log (N n)) ^ 2) :=
        mul_le_mul hNs (div_le_div_of_nonneg_right hll_le (sq_nonneg _))
          (div_nonneg (by linarith [one_le_log_log_of_exp_exp_lt hNn]) (sq_nonneg _))
          (inv_nonneg.mpr hc.le)
    _ = c⁻¹ / Real.log (N n) := by
        rw [sq, div_mul_eq_div_div, div_self hlog_pos.ne', one_div]; ring
    _ ≤ 1 := (div_le_one hlog_pos).mpr hlg

/-- Negative CKS(1)/AQC(1) criterion: $c N^2 \le \kappa$ and $1 \le s$ force
`HasNoCksOneAdvantage`. -/
theorem hasNoCksOneAdvantage_of_quad_le {N s κ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hN : Tendsto N atTop atTop) (hs1 : ∀ᶠ n in atTop, 1 ≤ s n)
    (hbd : ∀ᶠ n in atTop, c * (N n) ^ 2 ≤ κ n) :
    HasNoCksOneAdvantage N s κ := by
  refine eventually_lt_rpow_of_eventually_le_one hN ?_
  have hlog : Tendsto (fun n ↦ Real.log (N n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN
  have hcN : ∀ᶠ n in atTop, 1 ≤ c * (N n) ^ 2 := by
    filter_upwards [hN.eventually_ge_atTop (max 1 (Real.sqrt c⁻¹))] with n hn
    have h2 : Real.sqrt c⁻¹ ≤ N n := (le_max_right _ _).trans hn
    have hNn0 : 0 ≤ N n := (Real.sqrt_nonneg _).trans h2
    have hsq : c⁻¹ ≤ (N n) ^ 2 := by
      have := mul_le_mul h2 h2 (Real.sqrt_nonneg _) hNn0
      rwa [Real.mul_self_sqrt (inv_nonneg.mpr hc.le), ← sq] at this
    calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ ≤ c * (N n) ^ 2 := mul_le_mul_of_nonneg_left hsq hc.le
  filter_upwards [hN.eventually_gt_atTop (Real.exp (Real.exp 1)), hs1, hbd, hcN,
    hlog.eventually_ge_atTop (Real.sqrt c)⁻¹] with n hNn hsn hbn hcn hlg
  have hN_pos : 0 < N n := (Real.exp_pos _).trans hNn
  have hlogN_pos : 0 < Real.log (N n) :=
    zero_lt_one.trans (one_lt_log_of_exp_lt
      ((Real.exp_lt_exp.mpr (by simp [Real.one_lt_exp_iff])).trans hNn))
  have hll_pos : 0 < Real.log (Real.log (N n)) := by linarith [one_le_log_log_of_exp_exp_lt hNn]
  have hκ1 : 1 ≤ κ n := hcn.trans hbn
  have hκ_pos : 0 < κ n := zero_lt_one.trans_le hκ1
  have hle_prod : Real.log (N n) ≤ Real.log (N n) * s n * κ n :=
    le_trans (le_mul_of_one_le_right hlogN_pos.le hsn)
      (le_mul_of_one_le_right (mul_nonneg hlogN_pos.le (by linarith)) hκ1)
  have hlog_le : Real.log (Real.log (N n)) ≤ Real.log (Real.log (N n) * s n * κ n) :=
    Real.log_le_log hlogN_pos hle_prod
  have hlog_prod_pos : 0 < Real.log (Real.log (N n) * s n * κ n) := hll_pos.trans_le hlog_le
  have hsqrt_ge : Real.sqrt c * N n ≤ Real.sqrt (κ n) := by
    calc Real.sqrt c * N n = Real.sqrt (c * (N n) ^ 2) := by
          rw [Real.sqrt_mul hc.le, Real.sqrt_sq hN_pos.le]
      _ ≤ Real.sqrt (κ n) := Real.sqrt_le_sqrt hbn
  have hN_le : N n / Real.sqrt (κ n) ≤ (Real.sqrt c)⁻¹ := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hκ_pos)]
    calc N n = (Real.sqrt c)⁻¹ * (Real.sqrt c * N n) := by
          field_simp [(Real.sqrt_pos.mpr hc).ne']
      _ ≤ (Real.sqrt c)⁻¹ * Real.sqrt (κ n) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (inv_nonneg.mpr (Real.sqrt_nonneg c))
  rw [cksOneRuntimeRatio_def, show (N n / Real.log (N n)) *
      (Real.log (Real.log (N n)) / (Real.sqrt (κ n) * Real.log (Real.log (N n) * s n * κ n))) =
      ((N n / Real.sqrt (κ n)) / Real.log (N n)) *
        (Real.log (Real.log (N n)) / Real.log (Real.log (N n) * s n * κ n)) by ring]
  calc ((N n / Real.sqrt (κ n)) / Real.log (N n)) *
        (Real.log (Real.log (N n)) / Real.log (Real.log (N n) * s n * κ n))
      ≤ ((Real.sqrt c)⁻¹ / Real.log (N n)) * 1 :=
        mul_le_mul (div_le_div_of_nonneg_right hN_le hlogN_pos.le)
          ((div_le_one hlog_prod_pos).mpr hlog_le)
          (div_nonneg hll_pos.le hlog_prod_pos.le)
          (div_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c)) hlogN_pos.le)
    _ ≤ 1 := by rw [mul_one]; exact (div_le_one hlogN_pos).mpr hlg

/-- Negative Dream QLS criterion: $c N^2 \le \kappa$ and $s \le C$ force
`HasNoDreamQlsAdvantage`. -/
theorem hasNoDreamQlsAdvantage_of_quad_le {N s κ : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hN : Tendsto N atTop atTop) (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hs_bd : ∀ᶠ n in atTop, s n ≤ C) (hbd : ∀ᶠ n in atTop, c * (N n) ^ 2 ≤ κ n) :
    HasNoDreamQlsAdvantage N s κ := by
  refine eventually_lt_rpow_of_eventually_le_one hN ?_
  have hlog : Tendsto (fun n ↦ Real.log (N n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN
  filter_upwards [hN.eventually_gt_atTop (Real.exp 1), hs, hs_bd, hbd,
    hlog.eventually_ge_atTop (Real.sqrt C / Real.sqrt c)] with n hNn hsn hsb hbn hlg
  have hN_pos : 0 < N n := (Real.exp_pos 1).trans hNn
  have hlogN_pos : 0 < Real.log (N n) := zero_lt_one.trans (one_lt_log_of_exp_lt hNn)
  have hκ_pos : 0 < κ n := lt_of_lt_of_le (by positivity) hbn
  have hsqrt_ge : Real.sqrt c * N n ≤ Real.sqrt (κ n) := by
    calc Real.sqrt c * N n = Real.sqrt (c * (N n) ^ 2) := by
          rw [Real.sqrt_mul hc.le, Real.sqrt_sq hN_pos.le]
      _ ≤ Real.sqrt (κ n) := Real.sqrt_le_sqrt hbn
  have hN_le : N n * Real.sqrt (s n) / Real.sqrt (κ n) ≤ Real.sqrt C / Real.sqrt c := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hκ_pos)]
    calc N n * Real.sqrt (s n) ≤ N n * Real.sqrt C :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsb) hN_pos.le
      _ = (Real.sqrt C / Real.sqrt c) * (Real.sqrt c * N n) := by
          field_simp [(Real.sqrt_pos.mpr hc).ne']
      _ ≤ (Real.sqrt C / Real.sqrt c) * Real.sqrt (κ n) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
  rw [dreamQlsRuntimeRatio_def, show (N n / Real.log (N n)) *
      (Real.sqrt (s n) / Real.sqrt (κ n)) =
      (N n * Real.sqrt (s n) / Real.sqrt (κ n)) / Real.log (N n) by ring]
  exact (div_le_one hlogN_pos).mpr (hN_le.trans hlg)

/-- Any simple graph with at least one edge (`G ≠ ⊥`) satisfies
`1 ≤ finiteConditionNumber (G.lapMatrix ℝ)`. -/
theorem one_le_finiteConditionNumber_lapMatrix_of_ne_bot {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    1 ≤ finiteConditionNumber (G.lapMatrix ℝ) := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra h
    push Not at h
    exact hG (SimpleGraph.ext
      (funext₂ fun u v ↦ propext ⟨fun hadj ↦ (h u v hadj).elim, False.elim⟩))
  obtain ⟨u₀, v₀, hadj⟩ := hex
  have _ : Nonempty V := ⟨u₀⟩
  have hM : 2 ≤ G.maxLapEigenvalue := two_le_maxLapEigenvalue_of_adj G hadj
  have hmem : G.maxLapEigenvalue ∈ spectrum ℝ (G.lapMatrix ℝ) := by
    rw [mem_spectrum_lapMatrix_iff_exists_ascLapEigenvalue]
    exact ⟨⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
      G.ascLapEigenvalue_last_eq_maxLapEigenvalue⟩
  exact one_le_finiteConditionNumber
    ⟨G.maxLapEigenvalue, hmem, fun h0 ↦ by simp only [Set.mem_singleton_iff] at h0; linarith⟩

/-- Any connected simple graph on at least two vertices satisfies
`1 ≤ finiteConditionNumber (G.lapMatrix ℝ)`. -/
theorem one_le_finiteConditionNumber_lapMatrix_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    1 ≤ finiteConditionNumber (G.lapMatrix ℝ) := by
  rw [finiteConditionNumber_lapMatrix_of_connected G hG]
  exact (one_le_div ((G.algebraicConnectivity_pos_iff_connected).mpr hG)).mpr
    G.algebraicConnectivity_le_maxLapEigenvalue

end SolverHierarchyAndThresholds

/-! ### 3. Tables II–V Advantage Classification and Solver Graduation Theorems -/

section SurveyAdvantageClassifications

/-- **Table II (`generalizedHypercube 2 n`)**: hypercubes offer exponential advantage for HHL,
CKS(1)/AQC(1), and Dream QLS. -/
theorem hypercube_advantage :
    let N := fun n : ℕ ↦ (systemSize ((generalizedHypercube 2 (n + 1)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((generalizedHypercube 2 (n + 1)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((generalizedHypercube 2 (n + 1)).lapMatrix ℝ)
    HasHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : N = fun n ↦ ((2 ^ (n + 1) : ℕ) : ℝ) := by
    ext n; change (systemSize _ : ℝ) = _; rw [systemSize_lapMatrix_generalizedHypercube]
  have hs_eq : s = fun n ↦ (((n + 1 : ℕ) + 1 : ℕ) : ℝ) := by
    ext n; dsimp [s]; rw [matrixSparsity_lapMatrix_generalizedHypercube (by decide) (by omega)]
    congr 1; omega
  have hκ_eq : κ = fun n ↦ ((n + 1 : ℕ) : ℝ) := by
    ext n; dsimp [κ]
    rw [finiteConditionNumber_lapMatrix_generalizedHypercube (by decide) (by omega)]
  have hN_tend : Tendsto N atTop atTop := by
    rw [hN_eq]
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using h2
  have h_hhl : HasHhlAdvantage N s κ :=
    generalizedHypercube_col_hasHhlAdvantage (a := 2) (by decide)
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    rw [hs_eq]; dsimp only; exact_mod_cast (by omega : 1 ≤ n + 1 + 1)
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := Eventually.of_forall fun n ↦ by
    rw [hκ_eq]; dsimp only; exact_mod_cast (by omega : 1 ≤ n + 1)
  have himp := h_hhl.to_improved_solvers (hN_tend.eventually_gt_atTop _) hs1 hκ1
  exact ⟨h_hhl, himp.2.2.1, himp.2.2.2⟩

/-- **Table II (`modifiedMggGraph`)**: bounded sparsity ($\le 9$) and bounded condition number
($\le 3200$) yield HHL, CKS(1), and Dream QLS advantage. -/
theorem modifiedMggGraph_advantage :
    let N := fun n : ℕ ↦ (systemSize ((modifiedMggGraph (n + 2)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((modifiedMggGraph (n + 2)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((modifiedMggGraph (n + 2)).lapMatrix ℝ)
    HasHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = (((n + 2 : ℕ) : ℝ) ^ 2) := fun n ↦ by
    change (systemSize _ : ℝ) = _; rw [systemSize_lapMatrix_modifiedMggGraph]; push_cast; rfl
  have hN_tend : Tendsto N atTop atTop := by
    rw [show N = fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) ^ 2) from funext hN_eq]
    exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  have hne : ∀ n, modifiedMggGraph (n + 2) ≠ ⊥ := fun n hbot ↦ by
    have : Fact (1 < n + 2) := ⟨by omega⟩
    have hadj : (modifiedMggGraph (n + 2)).Adj (0, 0) (1, 0) :=
      ⟨fun h0 ↦ one_ne_zero (congrArg Prod.fst h0).symm, 2,
        by change (0 + 2 * 0 + 1, (0 : ZMod (n + 2))) = (1, 0); simp⟩
    rw [hbot] at hadj; exact hadj
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    dsimp [s]; rw [matrixSparsity_lapMatrix_simpleGraph_of_ne_bot _ (hne n)]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hs_le : ∀ᶠ n in atTop, s n ≤ 9 * (Real.log (N n)) ^ 0 := Eventually.of_forall fun n ↦ by
    dsimp [s]; rw [pow_zero, mul_one]
    exact_mod_cast matrixSparsity_lapMatrix_modifiedMggGraph_le (n + 2)
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := Eventually.of_forall fun n ↦
    one_le_finiteConditionNumber_lapMatrix_of_ne_bot _ (hne n)
  have hκ_le : ∀ᶠ n in atTop, κ n ≤ 3200 * (Real.log (N n)) ^ 0 := Eventually.of_forall fun n ↦ by
    rw [pow_zero, mul_one]
    exact finiteConditionNumber_lapMatrix_modifiedMggGraph_le (by omega)
  have h_hhl := hasHhlAdvantage_of_polylog 0 0 (by norm_num) (by norm_num) hN_tend
    (hs1.mono fun _ h ↦ zero_lt_one.trans_le h) (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h)
    hs_le hκ_le
  have himp := h_hhl.to_improved_solvers (hN_tend.eventually_gt_atTop _) hs1 hκ1
  exact ⟨h_hhl, himp.2.2.1, himp.2.2.2⟩

/-- For `1 ≤ n`, `sudokuGraph n` is connected (`S.5.A.1 (3)`). -/
theorem sudokuGraph_connected {n : ℕ} (hn : 1 ≤ n) : (sudokuGraph n).Connected := by
  let z : Fin n := ⟨0, hn⟩
  let rt : SudokuVertex n := ((z, z), (z, z))
  have hreach (u : SudokuVertex n) : (sudokuGraph n).Reachable u rt := by
    rcases u with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have h1 : (sudokuGraph n).Reachable ((a, b), (c, d)) ((a, b), (z, z)) := by
      by_cases hcd : (c, d) = (z, z)
      · rw [hcd]
      · exact SimpleGraph.Adj.reachable ⟨fun h ↦ hcd (Prod.ext_iff.mp h).2, Or.inl rfl⟩
    have h2 : (sudokuGraph n).Reachable ((a, b), (z, z)) ((a, z), (z, z)) := by
      by_cases hb : b = z
      · rw [hb]
      · exact SimpleGraph.Adj.reachable ⟨fun h ↦ hb (congrArg (fun p ↦ p.1.2) h),
          Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have h3 : (sudokuGraph n).Reachable ((a, z), (z, z)) rt := by
      by_cases ha : a = z
      · rw [ha]
      · exact SimpleGraph.Adj.reachable ⟨fun h ↦ ha (congrArg (fun p ↦ p.1.1) h),
          Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    exact (h1.trans h2).trans h3
  exact { nonempty := ⟨rt⟩, preconnected := fun u v ↦ (hreach u).trans (hreach v).symm }

/-- **Table II (`sudokuGraph`)**: since $N = (n+2)^4$ and $s = 3(n+2)^2 - 2(n+2) \le 3\sqrt{N}$,
any polylogarithmic condition-number scaling ($\kappa \le C \log^q N$) yields HHL, CKS(1), and
Dream QLS advantage. -/
theorem sudokuGraph_hasHhlAdvantage_of_polylog {C : ℝ} (q : ℕ) (hC : 0 < C)
    (hκ_bd : ∀ᶠ n in atTop,
      finiteConditionNumber ((sudokuGraph (n + 2)).lapMatrix ℝ) ≤
        C * (Real.log (systemSize ((sudokuGraph (n + 2)).lapMatrix ℝ) : ℝ)) ^ q) :
    let N := fun n : ℕ ↦ (systemSize ((sudokuGraph (n + 2)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((sudokuGraph (n + 2)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((sudokuGraph (n + 2)).lapMatrix ℝ)
    HasHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = (((n + 2 : ℕ) : ℝ) ^ 4) := fun n ↦ by
    change (systemSize _ : ℝ) = _; rw [systemSize_eq_card, card_sudokuVertex]; push_cast; rfl
  have hN_tend : Tendsto N atTop atTop := by
    rw [show N = fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) ^ 4) from funext hN_eq]
    exact ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  have hnt (n : ℕ) : Nontrivial (SudokuVertex (n + 2)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [card_sudokuVertex]; have h4 : 16 ≤ (n + 2) ^ 4 := by
        simpa using Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 4
      omega)
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    dsimp [s]; rw [matrixSparsity_lapMatrix_sudokuGraph (by omega)]
    have hle : 2 * (n + 2) + 1 ≤ 3 * (n + 2) ^ 2 := by nlinarith
    exact_mod_cast (by omega : 1 ≤ 3 * (n + 2) ^ 2 - 2 * (n + 2))
  have hs_le : ∀ᶠ n in atTop, s n ≤ 3 * N n ^ (1 / 2 : ℝ) := Eventually.of_forall fun n ↦ by
    have hsp : s n ≤ 3 * (((n + 2 : ℕ) : ℝ) ^ 2) := by
      dsimp [s]; rw [matrixSparsity_lapMatrix_sudokuGraph (by omega)]
      have h2 : 2 * (n + 2) ≤ 3 * (n + 2) ^ 2 := by nlinarith
      rw [Nat.cast_sub h2]; push_cast; linarith [show (0 : ℝ) ≤ 2 * ((n : ℝ) + 2) by positivity]
    have hrt : N n ^ (1 / 2 : ℝ) = ((n + 2 : ℕ) : ℝ) ^ 2 := by
      rw [hN_eq, show ((n + 2 : ℕ) : ℝ) ^ 4 = (((n + 2 : ℕ) : ℝ) ^ 2) ^ (2 : ℕ) by ring,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith [hrt]
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := Eventually.of_forall fun n ↦ by
    have := hnt n
    exact one_le_finiteConditionNumber_lapMatrix_of_connected _ (sudokuGraph_connected (by omega))
  have hlo : (fun x : ℝ ↦ (Real.log x) ^ ((3 * q : ℕ) : ℝ)) =o[atTop] fun x ↦ x ^ (1 / 4 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop _ (by norm_num)
  have hlog_bd : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (3 * q) ≤ x ^ (1 / 4 : ℝ) := by
    filter_upwards [(hlo.bound zero_lt_one), eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog0 : 0 ≤ Real.log x := (Real.log_pos hx1).le
    have hx0 : 0 ≤ x ^ (1 / 4 : ℝ) := (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _).le
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog0 _),
      Real.norm_of_nonneg hx0, one_mul] at hx
    exact hx
  have hbd : ∀ᶠ n in atTop, κ n ^ (5 / 2 : ℝ) * s n ≤
      (max C 1 ^ 3 * 3) * N n ^ (1 - (1 / 4 : ℝ)) := by
    filter_upwards [hN_tend.eventually_gt_atTop (Real.exp 1), hκ1, hs1, hκ_bd, hs_le,
      hN_tend.eventually hlog_bd] with n hNn hκn hsn hκb hsb hlogb
    have hN_pos : 0 < N n := (Real.exp_pos 1).trans hNn
    have hlogN1 : 1 ≤ Real.log (N n) := (one_lt_log_of_exp_lt hNn).le
    have hκ_le : κ n ≤ max C 1 * (Real.log (N n)) ^ q :=
      hκb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) q))
    have hκ_le1 : 1 ≤ max C 1 * (Real.log (N n)) ^ q :=
      one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ hlogN1)
    have h52 : κ n ^ (5 / 2 : ℝ) ≤ (max C 1 * (Real.log (N n)) ^ q) ^ 3 :=
      (Real.rpow_le_rpow (by linarith) hκ_le (by norm_num)).trans
        ((Real.rpow_le_rpow_of_exponent_le hκ_le1 (by norm_num)).trans_eq (Real.rpow_natCast _ 3))
    calc κ n ^ (5 / 2 : ℝ) * s n
        ≤ (max C 1 * (Real.log (N n)) ^ q) ^ 3 * (3 * N n ^ (1 / 2 : ℝ)) :=
          mul_le_mul h52 hsb (by linarith) (by positivity)
      _ = (max C 1 ^ 3 * 3) * ((Real.log (N n)) ^ (3 * q) * N n ^ (1 / 2 : ℝ)) := by
          rw [mul_pow, ← pow_mul, mul_comm q 3]; ring
      _ ≤ (max C 1 ^ 3 * 3) * (N n ^ (1 / 4 : ℝ) * N n ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlogb (by positivity))
            (by positivity)
      _ = (max C 1 ^ 3 * 3) * N n ^ (1 - (1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hN_pos]; congr 2; norm_num
  have h_hhl := hasHhlAdvantage_of_sublinear (δ := 1 / 4) (by norm_num) (by positivity) hN_tend
    (hs1.mono fun _ h ↦ zero_lt_one.trans_le h) (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h) hbd
  have himp := h_hhl.to_improved_solvers (hN_tend.eventually_gt_atTop _) hs1 hκ1
  exact ⟨h_hhl, himp.2.2.1, himp.2.2.2⟩

/-- **Table II (Spectral Expander Family)**: there exists a constant-sparsity, bounded-$\kappa$
graph family of growing order achieving HHL, CKS(1)/AQC(1), and Dream QLS advantage. -/
theorem exists_expanderFamily_advantage :
    ∃ (V : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (V k))),
      Tendsto (fun k ↦ (V k : ℝ)) atTop atTop ∧
      (∀ k, 2 ≤ V k) ∧
      (∀ [∀ k, DecidableRel (G k).Adj],
        let N := fun k ↦ (systemSize ((G k).lapMatrix ℝ) : ℝ)
        let s := fun k ↦ (matrixSparsity ((G k).lapMatrix ℝ) : ℝ)
        let κ := fun k ↦ finiteConditionNumber ((G k).lapMatrix ℝ)
        HasHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ) := by
  classical
  obtain ⟨d, hd, N₀, hfam⟩ := exists_constant_sparsity_and_condition_expander_family
    (ε := 1 / 2) (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hex : ∃ (V : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (V k))),
      ∀ k, (1 / 2 : ℝ) * ((N₀ + k : ℕ) : ℝ) ≤ (V k : ℝ) ∧ 2 ≤ V k ∧
        ∀ [DecidableRel (G k).Adj],
          matrixSparsity ((G k).lapMatrix ℝ) = d + 1 ∧
          finiteConditionNumber ((G k).lapMatrix ℝ) ≤ 3 := by
    choose V hV1 hV2 G hG using fun k ↦ hfam (N₀ + k) (Nat.le_add_right _ _)
    refine ⟨V, G, fun k ↦ ⟨?_, hV2 k, fun [DecidableRel (G k).Adj] ↦ ⟨(hG k).1, ?_⟩⟩⟩
    · have h1 := (hV1 k).1
      linarith
    · have h2 := (hG k).2
      linarith
  obtain ⟨V, G, hV_spec⟩ := hex
  refine ⟨V, G, ?_, fun k ↦ (hV_spec k).2.1, ?_⟩
  · exact tendsto_atTop_mono (fun k ↦ (hV_spec k).1) (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat N₀).congr fun k ↦ Nat.add_comm k N₀)))
  · intro _ N s κ
    have hN_eq : ∀ k, N k = (V k : ℝ) := fun k ↦ by
      change (systemSize _ : ℝ) = _; rw [systemSize_def, Fintype.card_fin]
    have hN_tend : Tendsto N atTop atTop := by
      rw [show N = fun k ↦ (V k : ℝ) from funext hN_eq]
      exact tendsto_atTop_mono (fun k ↦ (hV_spec k).1) (Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.comp
          ((tendsto_add_atTop_nat N₀).congr fun k ↦ Nat.add_comm k N₀)))
    have hne (k : ℕ) : G k ≠ ⊥ := fun hbot ↦ by
      have hsp := ((hV_spec k).2.2).1
      have hlap : ∀ (G₁ G₂ : SimpleGraph (Fin (V k))) [DecidableRel G₁.Adj]
          [DecidableRel G₂.Adj], G₁ = G₂ → G₁.lapMatrix ℝ = G₂.lapMatrix ℝ :=
        fun _ _ _ _ hG ↦ by subst hG; congr! 1
      have hsp' : matrixSparsity ((⊥ : SimpleGraph (Fin (V k))).lapMatrix ℝ) = d + 1 :=
        (congrArg matrixSparsity (hlap (G k) ⊥ hbot)).symm.trans hsp
      rw [matrixSparsity_lapMatrix_bot] at hsp'; omega
    have hs1 : ∀ᶠ k in atTop, 1 ≤ s k := Eventually.of_forall fun k ↦ by
      dsimp [s]; rw [((hV_spec k).2.2).1]; exact_mod_cast (by omega : 1 ≤ d + 1)
    have hs_le : ∀ᶠ k in atTop, s k ≤ (d + 1 : ℝ) * (Real.log (N k)) ^ 0 :=
      Eventually.of_forall fun k ↦ by
        dsimp [s]; rw [((hV_spec k).2.2).1, pow_zero, mul_one]; norm_num
    have hκ1 : ∀ᶠ k in atTop, 1 ≤ κ k := Eventually.of_forall fun k ↦
      one_le_finiteConditionNumber_lapMatrix_of_ne_bot _ (hne k)
    have hκ_le : ∀ᶠ k in atTop, κ k ≤ 3 * (Real.log (N k)) ^ 0 := Eventually.of_forall fun k ↦ by
      rw [pow_zero, mul_one]; exact ((hV_spec k).2.2).2
    have h_hhl := hasHhlAdvantage_of_polylog 0 0 (by positivity) (by norm_num) hN_tend
      (hs1.mono fun _ h ↦ zero_lt_one.trans_le h) (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h)
      hs_le hκ_le
    have himp := h_hhl.to_improved_solvers (hN_tend.eventually_gt_atTop _) hs1 hκ1
    exact ⟨h_hhl, himp.2.2.1, himp.2.2.2⟩

/-- **Table III (`K_N = generalizedHypercube (n+2) 1`)**: no HHL advantage (`Nil`), yet
CKS(1)/AQC(1) and Dream QLS graduate to advantage (`Exp, Exp`). -/
theorem completeGraph_advantage :
    let N := fun n : ℕ ↦ (systemSize ((generalizedHypercube (n + 2) 1).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((generalizedHypercube (n + 2) 1).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((generalizedHypercube (n + 2) 1).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = ((n + 2 : ℕ) : ℝ) := fun n ↦ by
    change (systemSize _ : ℝ) = _; rw [systemSize_lapMatrix_generalizedHypercube, pow_one]
  have hs_eq : ∀ n, s n = ((n + 2 : ℕ) : ℝ) := fun n ↦ by
    dsimp [s]; rw [matrixSparsity_lapMatrix_generalizedHypercube (by omega) (by decide)]
    congr 1; omega
  have hκ_eq : ∀ n, κ n = 1 := fun n ↦ by
    dsimp [κ]
    rw [finiteConditionNumber_lapMatrix_generalizedHypercube (by omega) (by decide)]; norm_num
  have hN_tend : Tendsto N atTop atTop := by
    rw [show N = fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) from funext hN_eq]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    rw [hs_eq]; exact_mod_cast (by omega : 1 ≤ n + 2)
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := Eventually.of_forall fun n ↦ by rw [hκ_eq]
  refine ⟨generalizedHypercube_row_one_hasNoHhlAdvantage,
    hasCksOneAdvantage_of_subquad (δ := 1) (α := 1) (C := 1) one_pos zero_le_one one_pos
      hN_tend hs1 hκ1
      (Eventually.of_forall fun n ↦ by rw [hN_eq, hs_eq, Real.rpow_one, one_mul])
      (Eventually.of_forall fun n ↦ by
        rw [hN_eq, hκ_eq, show (2 - (1 : ℝ)) = 1 by norm_num, Real.rpow_one, one_mul]
        exact_mod_cast (by omega : 1 ≤ n + 2)),
    hasDreamQlsAdvantage_of_div_subquad (δ := 1) (C := 1) one_pos one_pos hN_tend
      (hs1.mono fun _ h ↦ zero_lt_one.trans_le h) (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h)
      (Eventually.of_forall fun n ↦ by
        rw [hN_eq, hs_eq, hκ_eq, show (2 - (1 : ℝ)) = 1 by norm_num, Real.rpow_one, one_mul]
        have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
        exact (div_le_self zero_le_one h1).trans h1)⟩

/-- **Table III (`turanGraph (n+4) 2`)**: linear sparsity and constant condition number (`≤ 3`)
give no HHL advantage (`Nil`), yet CKS(1)/AQC(1) and Dream QLS graduate (`Exp, Exp`). -/
theorem turanGraph_two_advantage :
    let N := fun n : ℕ ↦ (systemSize ((SimpleGraph.turanGraph (n + 4) 2).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((SimpleGraph.turanGraph (n + 4) 2).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((SimpleGraph.turanGraph (n + 4) 2).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = ((n + 4 : ℕ) : ℝ) := fun n ↦ by
    change (systemSize _ : ℝ) = _; rw [systemSize_def, Fintype.card_fin]
  have hN_tend : Tendsto N atTop atTop := by
    rw [show N = fun n ↦ ((n + 4 : ℕ) : ℝ) from funext hN_eq]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  have hs_eq : ∀ n, s n = (((n + 4 + 1) / 2 + 1 : ℕ) : ℝ) := fun n ↦ by
    dsimp [s]; rw [(turanGraph_two_connected_and_sparsity (by omega)).2]
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    rw [hs_eq]; exact_mod_cast (by omega : 1 ≤ (n + 4 + 1) / 2 + 1)
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := Eventually.of_forall fun n ↦ by
    have _ : Nontrivial (Fin (n + 4)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    exact one_le_finiteConditionNumber_lapMatrix_of_connected _
      (turanGraph_two_connected_and_sparsity (by omega)).1
  refine ⟨hasNoHhlAdvantage_of_ge (c := 1 / 2) (by norm_num) hN_tend
      (hs1.mono fun _ h ↦ zero_lt_one.trans_le h) (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h) ?_,
    hasCksOneAdvantage_of_subquad (δ := 1) (α := 1) (C := 3) (by norm_num) (by norm_num)
      (by norm_num) hN_tend hs1 hκ1 ?_ ?_,
    hasDreamQlsAdvantage_of_div_subquad (δ := 1) (C := 3) (by norm_num) (by norm_num) hN_tend
      (hs1.mono fun _ h ↦ zero_lt_one.trans_le h) (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h) ?_⟩
  · filter_upwards [hκ1] with n hκn
    rw [hN_eq, hs_eq]
    have h1 : (1 : ℝ) ≤ κ n ^ (5 / 2 : ℝ) := Real.one_le_rpow hκn (by norm_num)
    have h2 : (1 / 2 : ℝ) * ((n + 4 : ℕ) : ℝ) ≤ (((n + 4 + 1) / 2 + 1 : ℕ) : ℝ) := by
      have : n + 4 ≤ 2 * ((n + 4 + 1) / 2 + 1) := by omega
      linarith [show ((n + 4 : ℕ) : ℝ) ≤ 2 * (((n + 4 + 1) / 2 + 1 : ℕ) : ℝ) by exact_mod_cast this]
    calc (1 / 2 : ℝ) * ((n + 4 : ℕ) : ℝ) ≤ 1 * (((n + 4 + 1) / 2 + 1 : ℕ) : ℝ) := by linarith
      _ ≤ κ n ^ (5 / 2 : ℝ) * (((n + 4 + 1) / 2 + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  · refine Eventually.of_forall fun n ↦ ?_
    rw [hN_eq, hs_eq, Real.rpow_one]
    exact_mod_cast (by omega : (n + 4 + 1) / 2 + 1 ≤ 3 * (n + 4))
  · refine Eventually.of_forall fun n ↦ ?_
    rw [hN_eq, show (2 - (1 : ℝ)) = 1 by norm_num, Real.rpow_one]
    have hκ3 : κ n ≤ 3 := (turanGraph_two_spectral_and_condition (by omega)).2.2.2.2.2
    exact hκ3.trans (by exact_mod_cast (by omega : (3 : ℕ) ≤ 3 * (n + 4)))
  · filter_upwards [hs1, hκ1] with n hsn hκn
    rw [hN_eq, show (2 - (1 : ℝ)) = 1 by norm_num, Real.rpow_one]
    have hκ3 : κ n ≤ 3 := (turanGraph_two_spectral_and_condition (by omega)).2.2.2.2.2
    exact (div_le_self (by linarith) hsn).trans
      (hκ3.trans (by exact_mod_cast (by omega : (3 : ℕ) ≤ 3 * (n + 4))))

/-- **Table IV (`Directed Hypercube graph (Yes)`, `main.tex:642–644, 1414–1416`)**: directed
hypercubes (with their unique source and sink, as tabulated in Table IV) achieve exponential
advantage for HHL, CKS(1)/AQC(1), and Dream QLS. See
`DirectedHypercubeElimAdvantage.lean` (`directedHypercubeGraph_alg1_elim_advantage`) for the
source/sink-eliminated version after Algorithm 1. -/
theorem directedHypercubeGraph_advantage :
    let B := fun n : ℕ ↦ digraphArcIncMatrix ℝ (directedHypercubeGraph (n + 2))
    let N := fun n : ℕ ↦ (systemSize (Matrix.blockDilation (B n)) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity (Matrix.blockDilation (B n)) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber (Matrix.blockDilation (B n))
    HasHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  intro B N s κ
  have hN_eq : ∀ n, N n = ((2 ^ (n + 2) + (n + 2) * 2 ^ (n + 1) : ℕ) : ℝ) := fun n ↦ by
    change (systemSize _ : ℝ) = _
    rw [systemSize_blockDilation_directedHypercubeGraph, show n + 2 - 1 = n + 1 by omega]
  have hs_eq : ∀ n, s n = ((n + 2 : ℕ) : ℝ) := fun n ↦ by
    dsimp [s, B]; rw [matrixSparsity_blockDilation_directedHypercubeGraph (by omega),
      max_eq_left (by omega)]
  have hκ_eq : ∀ n, κ n = Real.sqrt ((n + 2 : ℕ) : ℝ) := fun n ↦ by
    dsimp [κ, B]; rw [finiteConditionNumber_blockDilation_directedHypercubeGraph (by omega)]
  have hN_ge : ∀ n, ((2 ^ (n + 2) : ℕ) : ℝ) ≤ N n := fun n ↦ by
    rw [hN_eq]; exact_mod_cast Nat.le_add_right _ _
  have hN_tend : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN_ge (by
      simpa [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge (n : ℕ) : ((n + 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N n) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
    calc ((n + 2 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (n + 2)) := (Real.log_pow 2 _).symm
      _ ≤ Real.log (N n) := Real.log_le_log h2pos (by simpa using hN_ge n)
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    rw [hs_eq]; exact_mod_cast (by omega : 1 ≤ n + 2)
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := Eventually.of_forall fun n ↦ by
    rw [hκ_eq]; exact Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n + 2))
  have hs_le : ∀ᶠ n in atTop, s n ≤ (Real.log 2)⁻¹ * (Real.log (N n)) ^ 1 :=
    Eventually.of_forall fun n ↦ by
      rw [hs_eq, pow_one, ← div_eq_inv_mul]; exact (le_div_iff₀ hlog2).mpr (hlog_ge n)
  have hκ_le : ∀ᶠ n in atTop, κ n ≤ (Real.log 2)⁻¹ * (Real.log (N n)) ^ 1 :=
    Eventually.of_forall fun n ↦ by
      rw [hκ_eq, pow_one, ← div_eq_inv_mul]
      have h1 : Real.sqrt ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) :=
        (Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀
          (by exact_mod_cast (by omega : 1 ≤ n + 2)) (by decide)⟩)
      exact h1.trans ((le_div_iff₀ hlog2).mpr (hlog_ge n))
  have h_hhl := hasHhlAdvantage_of_polylog 1 1 (inv_pos.mpr hlog2) (inv_pos.mpr hlog2)
    hN_tend (hs1.mono fun _ h ↦ zero_lt_one.trans_le h)
    (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h) hs_le hκ_le
  have himp := h_hhl.to_improved_solvers (hN_tend.eventually_gt_atTop _) hs1 hκ1
  exact ⟨h_hhl, himp.2.2.1, himp.2.2.2⟩

private lemma exists_prime_dvd_mod_four_eq_three (m : ℕ) (hm : m % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm2 : 2 ≤ m := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hp2 : p % 2 ≠ 0 := fun h ↦ by
      have h2m : 2 ∣ m := dvd_trans ⟨p / 2, by omega⟩ hpm
      omega
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
    · obtain ⟨q, hq⟩ := hpm
      have hq_pos : 0 < q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp at hq; omega
        · exact Nat.pos_of_ne_zero hq0
      have hqm : q < m := by nlinarith [hp.two_le]
      have hmod : (p * q) % 4 = ((p % 4) * (q % 4)) % 4 := Nat.mul_mod p q 4
      have hq3 : q % 4 = 3 := by
        rw [← hq, hm, hp1, one_mul, Nat.mod_mod_of_dvd _ (by decide)] at hmod; omega
      obtain ⟨r, hrp, hrq, hr3⟩ := ih q hqm hq3
      exact ⟨r, hrp, hrq.trans ⟨p, by linarith⟩, hr3⟩
    · exact ⟨p, hp, hpm, hp3⟩

/-- There exist arbitrarily large primes $p \equiv 3 \pmod{4}$. -/
theorem exists_infinite_primes_mod_four_eq_three (n : ℕ) :
    ∃ p : ℕ, n ≤ p ∧ p.Prime ∧ p % 4 = 3 := by
  let M := 4 * Nat.factorial (n + 1) - 1
  have hfac : 1 ≤ Nat.factorial (n + 1) := Nat.factorial_pos (n + 1)
  have hM3 : M % 4 = 3 := by
    have : M = 4 * (Nat.factorial (n + 1) - 1) + 3 := by omega
    omega
  obtain ⟨p, hp, hpM, hp3⟩ := exists_prime_dvd_mod_four_eq_three M hM3
  have hnp : n < p := by
    by_contra hle
    have hpf : p ∣ Nat.factorial (n + 1) := Nat.dvd_factorial hp.pos (by omega)
    have hpd4 : p ∣ 4 * Nat.factorial (n + 1) := dvd_mul_of_dvd_right hpf 4
    have hp1 : p ∣ 1 := by
      have : 1 = 4 * Nat.factorial (n + 1) - M := by omega
      rw [this]; exact Nat.dvd_sub hpd4 hpM
    exact hp.not_dvd_one hp1
  exact ⟨p, hnp.le, hp, hp3⟩

/-- **Table IV (`directedPaleyGraph`)**: along an unbounded family of primes $p_n \equiv 3 \pmod 4$,
directed Paley graphs satisfy $\kappa(H(B)) = 1$ and $s \le 2\sqrt{N'}$, yielding HHL, CKS(1), and
Dream QLS advantage. -/
theorem directedPaleyGraph_advantage :
    ∃ p : ℕ → ℕ, (∀ k, k ≤ p k ∧ (p k).Prime ∧ p k % 4 = 3) ∧
      ∀ [∀ k, NeZero (p k)],
        let N := fun k ↦ (systemSize
          (Matrix.blockDilation (digraphArcIncMatrix ℝ (directedPaleyGraph (p k)))) : ℝ)
        let s := fun k ↦ (matrixSparsity
          (Matrix.blockDilation (digraphArcIncMatrix ℝ (directedPaleyGraph (p k)))) : ℝ)
        let κ := fun k ↦ finiteConditionNumber
          (Matrix.blockDilation (digraphArcIncMatrix ℝ (directedPaleyGraph (p k))))
        HasHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  have hp_ex : ∃ p : ℕ → ℕ, ∀ k, k ≤ p k ∧ (p k).Prime ∧ p k % 4 = 3 :=
    ⟨fun k ↦ (exists_infinite_primes_mod_four_eq_three k).choose,
      fun k ↦ (exists_infinite_primes_mod_four_eq_three k).choose_spec⟩
  obtain ⟨p, hp_spec⟩ := hp_ex
  refine ⟨p, hp_spec, ?_⟩
  intro _ N s κ
  have hN_eq (k : ℕ) : N k = ((p k + p k * ((p k - 1) / 2) : ℕ) : ℝ) := by
    let _ : Fact (p k).Prime := ⟨(hp_spec k).2.1⟩
    change (systemSize
      (Matrix.blockDilation (digraphArcIncMatrix ℝ (directedPaleyGraph (p k)))) : ℝ) = _
    congr 1
    convert systemSize_blockDilation_directedPaleyGraph (p := p k) (hp_spec k).2.2
  have hs_eq (k : ℕ) : s k = ((p k - 1 : ℕ) : ℝ) := by
    let _ : Fact (p k).Prime := ⟨(hp_spec k).2.1⟩
    change (matrixSparsity
      (Matrix.blockDilation (digraphArcIncMatrix ℝ (directedPaleyGraph (p k)))) : ℝ) = _
    congr 1
    convert matrixSparsity_blockDilation_directedPaleyGraph (p := p k) (hp_spec k).2.2
  have hκ_eq (k : ℕ) : κ k = 1 := by
    let _ : Fact (p k).Prime := ⟨(hp_spec k).2.1⟩
    change finiteConditionNumber
      (Matrix.blockDilation (digraphArcIncMatrix ℝ (directedPaleyGraph (p k)))) = 1
    convert finiteConditionNumber_blockDilation_directedPaleyGraph (p := p k) (hp_spec k).2.2
  have hN_ge (k : ℕ) : ((p k : ℝ) ^ 2) / 4 ≤ N k := by
    rw [hN_eq k]
    have hk3 : 3 ≤ p k := by have := (hp_spec k).2.1.two_le; have := (hp_spec k).2.2; omega
    have hnat : (p k) ^ 2 ≤ 4 * (p k + p k * ((p k - 1) / 2)) := by
      have hdiv : p k ≤ 2 * ((p k - 1) / 2) + 2 := by omega
      nlinarith
    have hr : ((p k : ℝ) ^ 2) ≤ 4 * ((p k + p k * ((p k - 1) / 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hN_tend : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono hN_ge ?_
    have hp_tend : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by exact_mod_cast (hp_spec k).1) tendsto_natCast_atTop_atTop
    exact (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hp_tend).atTop_div_const (by norm_num))
  have hs1 : ∀ᶠ k in atTop, 1 ≤ s k := Eventually.of_forall fun k ↦ by
    rw [hs_eq k]
    have hk3 : 3 ≤ p k := by have := (hp_spec k).2.1.two_le; have := (hp_spec k).2.2; omega
    exact_mod_cast (by omega : 1 ≤ p k - 1)
  have hκ1 : ∀ᶠ k in atTop, 1 ≤ κ k := Eventually.of_forall fun k ↦ by rw [hκ_eq k]
  have hbd : ∀ᶠ k in atTop, κ k ^ (5 / 2 : ℝ) * s k ≤ 2 * N k ^ (1 - (1 / 2 : ℝ)) := by
    refine Eventually.of_forall fun k ↦ ?_
    rw [hκ_eq k, Real.one_rpow, one_mul, hs_eq k,
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hpk1 : ((p k - 1 : ℕ) : ℝ) ≤ (p k : ℝ) := by exact_mod_cast Nat.sub_le (p k) 1
    have hsqrt : (p k : ℝ) ≤ 2 * Real.sqrt (N k) := by
      have := Real.sqrt_le_sqrt (hN_ge k)
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
        show Real.sqrt 4 = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
      linarith
    linarith
  have h_hhl := hasHhlAdvantage_of_sublinear (δ := 1 / 2) (C := 2) (by norm_num) (by norm_num)
    hN_tend (hs1.mono fun _ h ↦ zero_lt_one.trans_le h)
    (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h) hbd
  have himp := h_hhl.to_improved_solvers (hN_tend.eventually_gt_atTop _) hs1 hκ1
  exact ⟨h_hhl, himp.2.2.1, himp.2.2.2⟩

/-- **Table V & Section VIII item 2 (`GN graph (No)`)**: for $\kappa = N'^2$ and $s = N'$, HHL and
CKS(1)/AQC(1) yield no advantage (`Nil, Nil`), while Dream QLS graduates (`Exp`) because
$\sqrt{s}/\sqrt{\kappa} = 1/\sqrt{N'}$. -/
theorem gnNoSink_dream_cancellation :
    let N' := fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ)
    let s := fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ)
    let κ := fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) ^ 2
    HasNoHhlAdvantage N' s κ ∧ HasNoCksOneAdvantage N' s κ ∧ HasDreamQlsAdvantage N' s κ := by
  intro N' s κ
  have hN_tend : Tendsto N' atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    dsimp [s]; exact_mod_cast (by omega : 1 ≤ n + 3)
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := Eventually.of_forall fun n ↦ by
    dsimp [κ]; have : (1 : ℝ) ≤ (n + 3 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 3)
    nlinarith
  refine ⟨hasNoHhlAdvantage_of_ge (c := 1) one_pos hN_tend
      (hs1.mono fun _ h ↦ zero_lt_one.trans_le h) (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h)
      (Eventually.of_forall fun n ↦ ?_),
    hasNoCksOneAdvantage_of_quad_le (c := 1) one_pos hN_tend hs1
      (Eventually.of_forall fun n ↦ by dsimp [κ, N']; rw [one_mul]),
    hasDreamQlsAdvantage_of_div_subquad (δ := 1) (C := 1) one_pos one_pos hN_tend
      (hs1.mono fun _ h ↦ zero_lt_one.trans_le h) (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h)
      (Eventually.of_forall fun n ↦ ?_)⟩
  · have hN1 : 1 ≤ N' n := by dsimp [N']; exact_mod_cast (by omega : 1 ≤ n + 3)
    have hκ5 : 1 ≤ κ n ^ (5 / 2 : ℝ) := Real.one_le_rpow (by dsimp [κ]; nlinarith) (by norm_num)
    calc 1 * N' n = 1 * s n := by ring
      _ ≤ κ n ^ (5 / 2 : ℝ) * s n := mul_le_mul_of_nonneg_right hκ5 (by linarith)
  · dsimp [κ, s, N']
    have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    rw [show (2 - (1 : ℝ)) = 1 by norm_num, Real.rpow_one, one_mul, sq,
      mul_div_cancel_right₀ _ hpos.ne']

/-- **Table V asymptotic regimes (`GNC`/`GNR(No)` and `GN`/`GNR(Yes)`)**:
(1) when $N' \le s$ and $1 \le \kappa \le \max(\log^3 N', 1)$, HHL fails (`Nil`) while CKS(1) and
Dream QLS graduate (`Exp, Exp`);
(2) when $\kappa = N'^2$ and $s = \log^3 N'$, all three solvers fail (`Nil, Nil, Nil`, including
`HasNoDreamQlsAdvantage`), since the Dream QLS ratio equals $\sqrt{\log N'} = o(N'^{\delta})$. -/
theorem gnc_and_gnSink_tableV_regimes (α : ℝ) (hα : 1 ≤ α) :
    (let N' := fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ)
     let s := fun n : ℕ ↦ N' n ^ α
     let κ := fun n : ℕ ↦ max (Real.log (N' n)) 1 ^ 3
     HasNoHhlAdvantage N' s κ ∧ HasCksOneAdvantage N' s κ ∧ HasDreamQlsAdvantage N' s κ) ∧
    (let N' := fun n : ℕ ↦ ((n + 4 : ℕ) : ℝ)
     let s := fun n : ℕ ↦ (Real.log (N' n)) ^ 3
     let κ := fun n : ℕ ↦ (N' n) ^ 2
     HasNoHhlAdvantage N' s κ ∧ HasNoCksOneAdvantage N' s κ ∧ HasNoDreamQlsAdvantage N' s κ ∧
       ∀ᶠ n in atTop,
         dreamQlsRuntimeRatio (N' n) (s n) (κ n) = (Real.log (N' n)) ^ (1 / 2 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro N' s κ
    have hN_tend : Tendsto N' atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
    have hN1 : ∀ n, 1 ≤ N' n := fun n ↦ by dsimp [N']; exact_mod_cast (by omega : 1 ≤ n + 3)
    have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦
      Real.one_le_rpow (hN1 n) (by linarith)
    have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := Eventually.of_forall fun n ↦
      one_le_pow₀ (le_max_right _ _)
    have hno : HasNoHhlAdvantage N' s κ := by
      refine hasNoHhlAdvantage_of_ge (c := 1) one_pos hN_tend
        (hs1.mono fun _ h ↦ zero_lt_one.trans_le h) (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h) ?_
      filter_upwards [hκ1] with n hκn
      have h52 : 1 ≤ κ n ^ (5 / 2 : ℝ) := Real.one_le_rpow hκn (by norm_num)
      have hNa : N' n ≤ s n := by dsimp [s]; exact Real.self_le_rpow_of_one_le (hN1 n) hα
      calc 1 * N' n ≤ 1 * s n := by linarith
        _ ≤ κ n ^ (5 / 2 : ℝ) * s n := mul_le_mul_of_nonneg_right h52 (by positivity)
    have hlog_le : ∀ᶠ n in atTop, κ n ≤ N' n := by
      have hlo : (fun x : ℝ ↦ (Real.log x) ^ ((3 : ℕ) : ℝ)) =o[atTop]
          fun x ↦ x ^ ((1 : ℕ) : ℝ) :=
        isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (by positivity)
      filter_upwards [hN_tend.eventually (hlo.bound zero_lt_one),
        hN_tend.eventually_gt_atTop (Real.exp 1)] with n hln hNn
      have hlog1 : 1 ≤ Real.log (N' n) := (one_lt_log_of_exp_lt hNn).le
      have hlog0 : 0 ≤ Real.log (N' n) := zero_le_one.trans hlog1
      have hN0 : 0 ≤ N' n := ((Real.exp_pos 1).trans hNn).le
      rw [Real.rpow_natCast, Real.rpow_natCast, pow_one,
        Real.norm_of_nonneg (pow_nonneg hlog0 3), Real.norm_of_nonneg hN0, one_mul] at hln
      dsimp [κ]; rw [max_eq_left hlog1]; exact hln
    have hcks := hasCksOneAdvantage_of_subquad (δ := 1) (α := α) (C := 1) one_pos (by linarith)
      one_pos hN_tend hs1 hκ1 (Eventually.of_forall fun n ↦ by dsimp [s]; rw [one_mul])
      (hlog_le.mono fun n hn ↦ by
        rw [show (2 - (1 : ℝ)) = 1 by norm_num, Real.rpow_one, one_mul]; exact hn)
    have hdrm := hasDreamQlsAdvantage_of_div_subquad (δ := 1) (C := 1) one_pos one_pos hN_tend
      (hs1.mono fun _ h ↦ zero_lt_one.trans_le h) (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h)
      (by filter_upwards [hs1, hlog_le] with n hsn hln
          rw [show (2 - (1 : ℝ)) = 1 by norm_num, Real.rpow_one, one_mul]
          exact (div_le_self (by positivity) hsn).trans hln)
    exact ⟨hno, hcks, hdrm⟩
  · intro N' s κ
    have hN_tend : Tendsto N' atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
    have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := by
      filter_upwards [hN_tend.eventually_gt_atTop (Real.exp 1)] with n hNn
      exact one_le_pow₀ (one_lt_log_of_exp_lt hNn).le
    have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := Eventually.of_forall fun n ↦ by
      dsimp [κ]; have : (1 : ℝ) ≤ N' n := by dsimp [N']; exact_mod_cast (by omega : 1 ≤ n + 4)
      nlinarith
    have heq : ∀ᶠ n in atTop,
        dreamQlsRuntimeRatio (N' n) (s n) (κ n) = (Real.log (N' n)) ^ (1 / 2 : ℝ) := by
      filter_upwards [hN_tend.eventually_gt_atTop (Real.exp 1)] with n hNn
      have hN_pos : 0 < N' n := (Real.exp_pos 1).trans hNn
      have hlog_pos : 0 < Real.log (N' n) := zero_lt_one.trans (one_lt_log_of_exp_lt hNn)
      dsimp [s, κ]
      rw [dreamQlsRuntimeRatio_def, Real.sqrt_sq hN_pos.le,
        show (Real.log (N' n)) ^ 3 = (Real.log (N' n)) ^ 2 * Real.log (N' n) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlog_pos.le,
        show (N' n / Real.log (N' n)) *
          (Real.log (N' n) * Real.sqrt (Real.log (N' n)) / N' n) =
          Real.sqrt (Real.log (N' n)) by field_simp [hN_pos.ne', hlog_pos.ne'],
        Real.sqrt_eq_rpow]
    have hno_drm : HasNoDreamQlsAdvantage N' s κ := by
      intro δ hδ
      have hlo : (fun x : ℝ ↦ (Real.log x) ^ (1 / 2 : ℝ)) =o[atTop] fun x ↦ x ^ δ :=
        isLittleO_log_rpow_rpow_atTop (1 / 2 : ℝ) hδ
      filter_upwards [heq, hN_tend.eventually_gt_atTop (Real.exp 1),
        hN_tend.eventually (hlo.bound (by norm_num : (0 : ℝ) < 1 / 2))] with n heqn hNn hbd
      have hN_pos : 0 < N' n := (Real.exp_pos 1).trans hNn
      have hlog_pos : 0 < Real.log (N' n) := zero_lt_one.trans (one_lt_log_of_exp_lt hNn)
      have hr_pos : 0 < (N' n) ^ δ := Real.rpow_pos_of_pos hN_pos δ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        Real.norm_of_nonneg hr_pos.le] at hbd
      rw [heqn]; linarith
    exact ⟨hasNoHhlAdvantage_of_ge (c := 1) one_pos hN_tend
        (hs1.mono fun _ h ↦ zero_lt_one.trans_le h) (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h)
        (by filter_upwards [hs1] with n hsn
            have hN1 : (1 : ℝ) ≤ N' n := by dsimp [N']; exact_mod_cast (by omega : 1 ≤ n + 4)
            have hκge : N' n ≤ κ n ^ (5 / 2 : ℝ) := by
              dsimp [κ]
              rw [show (N' n ^ 2) ^ (5 / 2 : ℝ) = N' n ^ (5 : ℝ) by
                rw [← Real.rpow_natCast (N' n) 2, ← Real.rpow_mul (by positivity)]
                norm_num]
              exact Real.self_le_rpow_of_one_le hN1 (by norm_num)
            calc 1 * N' n ≤ κ n ^ (5 / 2 : ℝ) * 1 := by linarith
              _ ≤ κ n ^ (5 / 2 : ℝ) * s n := mul_le_mul_of_nonneg_left hsn (by positivity)),
      hasNoCksOneAdvantage_of_quad_le (c := 1) one_pos hN_tend hs1
        (Eventually.of_forall fun n ↦ by dsimp [κ, N']; rw [one_mul]),
      hno_drm, heq⟩

end SurveyAdvantageClassifications

end Papers.arxiv_2509_00913

end

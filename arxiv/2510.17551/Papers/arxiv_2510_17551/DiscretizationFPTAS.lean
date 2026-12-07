module

/-
  Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry of
  Decompression Schedules",
  arXiv:2510.17551 (v5), https://arxiv.org/abs/2510.17551.
  Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
  Modifications: mathematical statements and proofs translated and formalized in Lean 4;
  no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.MarkovObstruction
public import Papers.arxiv_2510_17551.ProductGridDP
public import Papers.arxiv_2510_17551.BangBangAndGrid
public import Papers.arxiv_2510_17551.NumericsAndFPTAS
public import Papers.arxiv_2510_17551.DiscretizationError

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Compartment Scalarised FPTAS

Section 7 (`thm:fixed-n-fptas`, `main.tex:1610–1668`) of Benjamin Marsh,
*The Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under standard Lean
axioms.

## Main declarations

* `FiniteMenuScalarInstance`, `MenuInstance.toFiniteMenuScalarInstance`, `fptasGamma`, `fptasKappa`,
  `ValidatedUpperEnclosures`, `fptasScalarPlan`, `fptasScalarWork`, `fptasUpState_enclosure_and_l1`,
  `fixedCompartment_scalar_fptas`: `(1 + ε)`-FPTAS for fixed-compartment finite-menu scalarisation
  with transition work `A_tot * (1 + ⌈4 κ / ε⌉)^n` and `2^n` exponential scaling in `n`
  (`thm:fixed-n-fptas`; see `CappedMenuFPTAS.lean` for `cor:cap-fptas`).

## Source correspondence

* `main.tex`: Section 7, lines 1610–1668 (`thm:fixed-n-fptas`).
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

/-! ## Fixed-Compartment Scalarised FPTAS (`thm:fixed-n-fptas`) -/

section FixedCompartmentFPTAS

/-- Layered finite-menu decompression instance satisfying hypotheses (i)–(iii) of
`thm:fixed-n-fptas` (`main.tex:1610–1624`). -/
structure FiniteMenuScalarInstance where
  /-- Fixed number of compartments `n`. -/
  n : ℕ
  /-- Number of layered arcs `E` per path. -/
  E : ℕ
  /-- Number of explicitly listed actions at layer `j`. -/
  actCard : Fin E → ℕ
  /-- Nonemptiness of each layer's action menu. -/
  hact_pos : ∀ j, 0 < actCard j
  /-- Common invariant tissue pressure bound `pBar > 0`. -/
  pBar : ℝ
  /-- Positivity of `pBar`. -/
  hpBar_pos : 0 < pBar
  /-- Compulsory minimum transit time `T_0 > 0`. -/
  T0 : ℝ
  /-- Positivity of `T_0`. -/
  hT0_pos : 0 < T0
  /-- Exact initial tissue pressure vector `P_0 ∈ [0, pBar]^n`. -/
  P0 : EuclideanSpace ℝ (Fin n)
  /-- Membership `P_0 ∈ [0, pBar]^n`. -/
  hP0_box : P0 ∈ ODE.boxCube (Fin n) 0 pBar
  /-- Exact layer transition maps `F_j(a, P)`. -/
  F : (j : Fin E) → Fin (actCard j) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Forward invariance of `[0, pBar]^n` under `F_j(a, ·)`. -/
  hF_box : ∀ j a P, P ∈ ODE.boxCube (Fin n) 0 pBar → F j a P ∈ ODE.boxCube (Fin n) 0 pBar
  /-- Componentwise monotonicity of `F_j(a, ·)` on `[0, pBar]^n`. -/
  hF_mono : ∀ j a P Q, P ∈ ODE.boxCube (Fin n) 0 pBar → Q ∈ ODE.boxCube (Fin n) 0 pBar →
    (∀ i, P i ≤ Q i) → ∀ i, F j a P i ≤ F j a Q i
  /-- `ℓ₁`-nonexpansiveness of `F_j(a, ·)` on `[0, pBar]^n`. -/
  hF_nonexp : ∀ j a P Q, P ∈ ODE.boxCube (Fin n) 0 pBar → Q ∈ ODE.boxCube (Fin n) 0 pBar →
    ∑ i : Fin n, |F j a P i - F j a Q i| ≤ ∑ i : Fin n, |P i - Q i|
  /-- Exact layer duration `dur_j(a) ≥ 0`. -/
  dur : (j : Fin E) → Fin (actCard j) → ℝ
  /-- Nonnegativity of `dur_j(a)`. -/
  hdur_nn : ∀ j a, 0 ≤ dur j a
  /-- Compulsory transit lower bound `T_0 ≤ ∑ j, dur_j(π_j)` on every action sequence `π`. -/
  hT0_le : ∀ π : (j : Fin E) → Fin (actCard j), T0 ≤ ∑ j : Fin E, dur j (π j)
  /-- Exact layer running risk `r_j(a, P) ≥ 0`. -/
  r : (j : Fin E) → Fin (actCard j) → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonnegativity of `r_j(a, P)` on `[0, pBar]^n`. -/
  hr_nn : ∀ j a P, P ∈ ODE.boxCube (Fin n) 0 pBar → 0 ≤ r j a P
  /-- Componentwise monotonicity of `r_j(a, ·)` on `[0, pBar]^n`. -/
  hr_mono : ∀ j a P Q, P ∈ ODE.boxCube (Fin n) 0 pBar → Q ∈ ODE.boxCube (Fin n) 0 pBar →
    (∀ i, P i ≤ Q i) → r j a P ≤ r j a Q
  /-- Known per-layer `ℓ₁`-Lipschitz bounds `L_j ≥ 0`. -/
  L : Fin E → ℝ
  /-- Nonnegativity of `L_j`. -/
  hL_nn : ∀ j, 0 ≤ L j
  /-- Layer `ℓ₁`-Lipschitz estimate on `[0, pBar]^n`. -/
  hr_lip : ∀ j a P Q, P ∈ ODE.boxCube (Fin n) 0 pBar → Q ∈ ODE.boxCube (Fin n) 0 pBar →
    |r j a P - r j a Q| ≤ L j * ∑ i : Fin n, |P i - Q i|
  /-- Terminal risk map `Ψ`. -/
  psi : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonnegativity of `Ψ` on `[0, pBar]^n`. -/
  hpsi_nn : ∀ P, P ∈ ODE.boxCube (Fin n) 0 pBar → 0 ≤ psi P
  /-- Componentwise monotonicity of `Ψ` on `[0, pBar]^n`. -/
  hpsi_mono : ∀ P Q, P ∈ ODE.boxCube (Fin n) 0 pBar → Q ∈ ODE.boxCube (Fin n) 0 pBar →
    (∀ i, P i ≤ Q i) → psi P ≤ psi Q
  /-- Known terminal `ℓ₁`-Lipschitz bound `L_Ψ ≥ 0`. -/
  Lpsi : ℝ
  /-- Nonnegativity of `L_Ψ`. -/
  hLpsi_nn : 0 ≤ Lpsi
  /-- Terminal `ℓ₁`-Lipschitz estimate on `[0, pBar]^n`. -/
  hpsi_lip : ∀ P Q, P ∈ ODE.boxCube (Fin n) 0 pBar → Q ∈ ODE.boxCube (Fin n) 0 pBar →
    |psi P - psi Q| ≤ Lpsi * ∑ i : Fin n, |P i - Q i|

namespace FiniteMenuScalarInstance

/-- Action sequence `π` selecting an action at each layer `j : Fin inst.E`. -/
abbrev Plan (inst : FiniteMenuScalarInstance) := (j : Fin inst.E) → Fin (inst.actCard j)

/-- Total explicitly listed actions `A_tot = ∑ j, actCard j`. -/
def totalActions (inst : FiniteMenuScalarInstance) : ℕ := ∑ j : Fin inst.E, inst.actCard j

/-- Definitional equality for `totalActions`. -/
theorem totalActions_def (inst : FiniteMenuScalarInstance) :
    inst.totalActions = ∑ j : Fin inst.E, inst.actCard j := by rfl

/-- Exact duration `T(π)` of plan `π`. -/
def duration (inst : FiniteMenuScalarInstance) (π : inst.Plan) : ℝ :=
  ∑ j : Fin inst.E, inst.dur j (π j)

/-- Definitional equality for `duration`. -/
theorem duration_def (inst : FiniteMenuScalarInstance) (π : inst.Plan) :
    inst.duration π = ∑ j : Fin inst.E, inst.dur j (π j) := by rfl

/-- Exact unrounded tissue state sequence `P_0, ..., P_E` of plan `π`. -/
noncomputable def tissueSeq (inst : FiniteMenuScalarInstance) (π : inst.Plan) :
    ℕ → EuclideanSpace ℝ (Fin inst.n) :=
  exactSeq (fun j P => inst.F j (π j) P) inst.P0

/-- Definitional equality for `tissueSeq`. -/
theorem tissueSeq_def (inst : FiniteMenuScalarInstance) (π : inst.Plan) :
    inst.tissueSeq π = exactSeq (fun j P => inst.F j (π j) P) inst.P0 := by rfl

/-- Exact total risk `R(π)` of plan `π`. -/
noncomputable def exactRisk (inst : FiniteMenuScalarInstance) (π : inst.Plan) : ℝ :=
  exactPathRisk (fun j P => inst.F j (π j) P) (fun j P => inst.r j (π j) P) inst.psi inst.P0

/-- Definitional equality for `exactRisk`. -/
theorem exactRisk_def (inst : FiniteMenuScalarInstance) (π : inst.Plan) :
    inst.exactRisk π = exactPathRisk (fun j P => inst.F j (π j) P)
      (fun j P => inst.r j (π j) P) inst.psi inst.P0 := by rfl

/-- Exact scalarised objective `J_λ(π) = T(π) + λ R(π)`. -/
noncomputable def scalarCost (inst : FiniteMenuScalarInstance) (lam : ℝ) (π : inst.Plan) : ℝ :=
  inst.duration π + lam * inst.exactRisk π

/-- Definitional equality for `scalarCost`. -/
theorem scalarCost_def (inst : FiniteMenuScalarInstance) (lam : ℝ) (π : inst.Plan) :
    inst.scalarCost lam π = inst.duration π + lam * inst.exactRisk π := by rfl

/-- Every exact state `inst.tissueSeq π k` (`k ≤ E`) lies in `[0, pBar]^n`. -/
theorem tissueSeq_mem_box (inst : FiniteMenuScalarInstance) (π : inst.Plan) {k : ℕ}
    (hk : k ≤ inst.E) : inst.tissueSeq π k ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar := by
  induction k with
  | zero => exact inst.hP0_box
  | succ k ih =>
    have hk_lt : k < inst.E := hk
    rw [tissueSeq_def, exactSeq_succ _ _ hk_lt]
    exact inst.hF_box ⟨k, hk_lt⟩ (π ⟨k, hk_lt⟩) _ (ih hk_lt.le)

/-- Nonnegativity of `inst.exactRisk π` and compulsory lower bound `T_0 ≤ J_λ(π)` for `λ ≥ 0`. -/
theorem T0_le_scalarCost (inst : FiniteMenuScalarInstance) {lam : ℝ} (hlam : 0 ≤ lam)
    (π : inst.Plan) : 0 ≤ inst.exactRisk π ∧ inst.T0 ≤ inst.scalarCost lam π := by
  have hr_nn : 0 ≤ inst.exactRisk π := by
    rw [exactRisk_def, exactPathRisk_def]
    exact add_nonneg (Finset.sum_nonneg fun j _ =>
        inst.hr_nn j (π j) _ (inst.tissueSeq_mem_box π j.2.le))
      (inst.hpsi_nn _ (inst.tissueSeq_mem_box π le_rfl))
  refine ⟨hr_nn, ?_⟩
  rw [scalarCost_def, duration_def]
  exact (inst.hT0_le π).trans (le_add_of_nonneg_right (mul_nonneg hlam hr_nn))

end FiniteMenuScalarInstance

/-- Canonical instantiation of `FiniteMenuScalarInstance` from any decompression `MenuInstance m`
with `0 < m.zStart`, witnessing that all hypotheses of `thm:fixed-n-fptas` hold on bounded finite
menus (`main.tex:1638`). -/
noncomputable def MenuInstance.toFiniteMenuScalarInstance {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (hzS : 0 < m.zStart) : FiniteMenuScalarInstance := by
  classical
  have hLr_ex := exists_runningPenalty_lipschitz_box m
  let Lr : ℝ := hLr_ex.choose_spec.choose
  have hLr_nn : 0 ≤ Lr := hLr_ex.choose_spec.choose_spec.2.1
  have hLr_box : ∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBar m),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBar m),
      |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i| := by
    dsimp only [Lr]
    simpa only [reachablePressureBox_def] using hLr_ex.choose_spec.choose_spec.2.2.1
  have hLpsi_ex := exists_psi_lipschitz_box m
  let Lpsi : ℝ := hLpsi_ex.choose
  have hLpsi_nn : 0 ≤ Lpsi := hLpsi_ex.choose_spec.1
  have hLpsi_box : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBar m),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBar m),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i| := by
    dsimp only [Lpsi]
    simpa only [reachablePressureBox_def] using hLpsi_ex.choose_spec.2
  have hq_pos : 0 < qMax m := by
    rw [qMax_def]; exact m.ambientPressure_sub_w_pos m.hzMax
  have hq_le : qMax m ≤ pBar m := by rw [pBar_def]; exact le_max_right _ _
  have hpBar_pos : 0 < pBar m := hq_pos.trans_le hq_le
  have hpInit_box : m.pInit ∈ ODE.boxCube (Fin m.n) 0 (pBar m) := by
    rw [ODE.mem_boxCube_iff]; intro i
    refine ⟨m.hpInit_nonneg i, ?_⟩
    rw [pBar_def]
    exact (le_ciSup (Set.finite_range m.pInit).bddAbove i).trans (le_max_left _ _)
  let eAct : (j : Fin mi.mDepths) → Fin (mi.gCard j * mi.mCard j) ≃
      Fin (mi.gCard j) × Fin (mi.mCard j) :=
    fun _ => finProdFinEquiv.symm
  let maxDur : Fin mi.mDepths → ℝ := fun j =>
    Finset.sup' Finset.univ ⟨⟨0, Nat.mul_pos (mi.hgCard j) (mi.hmCard j)⟩, Finset.mem_univ _⟩
      (fun a => mi.layerDuration j (eAct j a))
  have hdur_nn : ∀ j a, 0 ≤ mi.layerDuration j (eAct j a) := fun j a => by
    rw [mi.layerDuration_def, m.transitDuration_def]
    exact add_nonneg (mi.hdwell_nonneg j (eAct j a).2)
      (div_nonneg (sub_nonneg.mpr (mi.hz_anti j)) m.hzDotMax.le)
  exact
    { n := m.n
      E := mi.mDepths
      actCard := fun j => mi.gCard j * mi.mCard j
      hact_pos := fun j => Nat.mul_pos (mi.hgCard j) (mi.hmCard j)
      pBar := pBar m
      hpBar_pos := hpBar_pos
      T0 := m.zStart / m.zDotMax
      hT0_pos := div_pos hzS m.hzDotMax
      P0 := m.pInit
      hP0_box := hpInit_box
      F := fun j a P => mi.layerFlow j (eAct j a) P
      hF_box := fun j a _ hP => mi.layerFlow_mem_boxCube hq_le j (eAct j a) hP
      hF_mono := fun j a _ _ _ _ hle => layerFlow_mono mi j (eAct j a) hle
      hF_nonexp := fun j a P Q _ _ => mi.layerFlow_l1_nonexpansive j (eAct j a) P Q
      dur := fun j a => mi.layerDuration j (eAct j a)
      hdur_nn := hdur_nn
      hT0_le := fun π => by
        have h1 := (mi.plan_eq_stagedDwell (fun j => eAct j (π j))).1
        rw [mi.planDuration_def, stagedDwellDuration_def] at h1
        have hnn : 0 ≤ ∑ j : Fin mi.mDepths, mi.dwellMenu j (eAct j (π j)).2 :=
          Finset.sum_nonneg fun j _ => mi.hdwell_nonneg j _
        linarith
      r := fun j a P => mi.layerRunningRisk j (eAct j a) P
      hr_nn := fun j a P _ => by
        rw [mi.layerRunningRisk_def]
        exact add_nonneg
          (intervalIntegral.integral_nonneg (mi.hdwell_nonneg j _)
            fun _ _ => m.runningPenalty_nonneg _ _)
          (intervalIntegral.integral_nonneg
            (div_nonneg (sub_nonneg.mpr (mi.hz_anti j)) m.hzDotMax.le)
            fun _ _ => m.runningPenalty_nonneg _ _)
      hr_mono := fun j a _ _ _ _ hle => layerRunningRisk_mono mi j (eAct j a) hle
      L := fun j => Lr * maxDur j
      hL_nn := fun j => mul_nonneg hLr_nn
        ((hdur_nn j ⟨0, Nat.mul_pos (mi.hgCard j) (mi.hmCard j)⟩).trans
          (Finset.le_sup' (fun a => mi.layerDuration j (eAct j a)) (Finset.mem_univ _)))
      hr_lip := fun j a P Q hP hQ =>
        (mi.layerRunningRisk_sub_le hq_le hLr_nn hLr_box j (eAct j a) hP hQ).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun b => mi.layerDuration j (eAct j b)) (Finset.mem_univ a)) hLr_nn)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      psi := m.psi
      hpsi_nn := fun P hP => m.hpsi_nonneg P fun i => (ODE.mem_boxCube_iff.mp hP i).1
      hpsi_mono := fun P Q hP _ hle =>
        m.hpsi_mono P Q (fun i => (ODE.mem_boxCube_iff.mp hP i).1) hle
      Lpsi := Lpsi
      hLpsi_nn := hLpsi_nn
      hpsi_lip := fun P Q hP hQ => hLpsi_box P hP Q hQ }

/-- Sensitivity sum `Γ = n * (∑_{j=0}^{E-1} (j + 1) L_j + (E + 1) L_Ψ)` (`main.tex:1621`). -/
noncomputable def fptasGamma (inst : FiniteMenuScalarInstance) : ℝ :=
  (inst.n : ℝ) * ((∑ j : Fin inst.E, ((j.1 + 1 : ℕ) : ℝ) * inst.L j) +
    ((inst.E + 1 : ℕ) : ℝ) * inst.Lpsi)

/-- Definitional equality for `fptasGamma`. -/
theorem fptasGamma_def (inst : FiniteMenuScalarInstance) :
    fptasGamma inst = (inst.n : ℝ) * ((∑ j : Fin inst.E, ((j.1 + 1 : ℕ) : ℝ) * inst.L j) +
      ((inst.E + 1 : ℕ) : ℝ) * inst.Lpsi) := by rfl

/-- Dimensionless complexity parameter `κ = pBar * λ * Γ / T_0` (`main.tex:1622`). -/
noncomputable def fptasKappa (inst : FiniteMenuScalarInstance) (lam : ℝ) : ℝ :=
  inst.pBar * lam * fptasGamma inst / inst.T0

/-- Definitional equality for `fptasKappa`. -/
theorem fptasKappa_def (inst : FiniteMenuScalarInstance) (lam : ℝ) :
    fptasKappa inst lam = inst.pBar * lam * fptasGamma inst / inst.T0 := by rfl

/-- Nonnegativity of `fptasGamma` and `fptasKappa` (for `lam ≥ 0`). -/
theorem fptasGamma_kappa_nonneg (inst : FiniteMenuScalarInstance) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ fptasGamma inst ∧ 0 ≤ fptasKappa inst lam := by
  have hG : 0 ≤ fptasGamma inst := by
    rw [fptasGamma_def]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (inst.hL_nn j))
        (mul_nonneg (Nat.cast_nonneg _) inst.hLpsi_nn))
  refine ⟨hG, ?_⟩
  rw [fptasKappa_def]
  exact div_nonneg (mul_nonneg (mul_nonneg inst.hpBar_pos.le hlam) hG) inst.hT0_pos.le

/-- Coordinate value of node `c : Fin (K + 1)` on `{0, pBar / K, ..., pBar}` (degenerating to the
single top node `{pBar}` when `K = 0`, i.e. when `λ Γ = 0`). -/
noncomputable def fptasUpCoord (pBar : ℝ) (K : ℕ) (c : Fin (K + 1)) : ℝ :=
  if K = 0 then pBar else pBar * (c.1 : ℝ) / (K : ℝ)

/-- Upward scalar node index `⌈x / pBar * K⌉` on `Fin (K + 1)`. -/
noncomputable def fptasUpCell (pBar : ℝ) (K : ℕ) (x : ℝ) : Fin (K + 1) :=
  if K = 0 then 0 else ⟨min K (Nat.ceil (x / pBar * K)), Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- Tissue vector `fptasUpPt pBar K s` on `[0, pBar]^n` for `s : Fin n → Fin (K + 1)`. -/
noncomputable def fptasUpPt {n : ℕ} (pBar : ℝ) (K : ℕ) (s : Fin n → Fin (K + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => fptasUpCoord pBar K (s i))

/-- Componentwise upward projection onto `Fin n → Fin (K + 1)`. -/
noncomputable def fptasUpProj {n : ℕ} (pBar : ℝ) (K : ℕ) (P : EuclideanSpace ℝ (Fin n)) :
    Fin n → Fin (K + 1) :=
  fun i => fptasUpCell pBar K (P i)

private lemma fptasUpCoord_mem_Icc {pBar : ℝ} (hpBar : 0 < pBar) (K : ℕ) (c : Fin (K + 1)) :
    fptasUpCoord pBar K c ∈ Set.Icc 0 pBar := by
  dsimp only [fptasUpCoord]; split_ifs with hK
  · exact ⟨hpBar.le, le_rfl⟩
  · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    refine ⟨div_nonneg (mul_nonneg hpBar.le (Nat.cast_nonneg _)) hKpos.le, ?_⟩
    rw [div_le_iff₀ hKpos]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.lt_succ_iff.mp c.2)) hpBar.le

private lemma fptasUpPt_mem_box {n : ℕ} {pBar : ℝ} (hpBar : 0 < pBar) (K : ℕ)
    (s : Fin n → Fin (K + 1)) : fptasUpPt pBar K s ∈ ODE.boxCube (Fin n) 0 pBar :=
  ODE.mem_boxCube_iff.mpr fun i => fptasUpCoord_mem_Icc hpBar K (s i)

private lemma fptasUpCell_spec {pBar : ℝ} (hpBar : 0 < pBar) (K : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 pBar) :
    x ≤ fptasUpCoord pBar K (fptasUpCell pBar K x) ∧
    (0 < K → fptasUpCoord pBar K (fptasUpCell pBar K x) - x ≤ pBar / (K : ℝ)) := by
  dsimp only [fptasUpCoord, fptasUpCell]
  split_ifs with hK
  · exact ⟨hx.2, fun hpos => absurd hK hpos.ne'⟩
  · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hcl_le : Nat.ceil (x / pBar * K) ≤ K :=
      Nat.ceil_le.mpr (mul_le_of_le_one_left hKpos.le ((div_le_one hpBar).mpr hx.2))
    dsimp only; rw [min_eq_right hcl_le]
    have hle : x ≤ pBar * (Nat.ceil (x / pBar * K) : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hKpos]
      calc x * (K : ℝ) = pBar * (x / pBar * (K : ℝ)) := by field_simp [hpBar.ne']
        _ ≤ pBar * (Nat.ceil (x / pBar * K) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.le_ceil _) hpBar.le
    refine ⟨hle, fun _ => ?_⟩
    have hnn_arg : 0 ≤ x / pBar * (K : ℝ) := mul_nonneg (div_nonneg hx.1 hpBar.le) hKpos.le
    have hlt := Nat.ceil_lt_add_one hnn_arg
    have hhi : pBar * (Nat.ceil (x / pBar * K) : ℝ) / (K : ℝ) ≤ x + pBar / (K : ℝ) := by
      rw [div_le_iff₀ hKpos]
      calc pBar * (Nat.ceil (x / pBar * K) : ℝ)
          ≤ pBar * (x / pBar * (K : ℝ) + 1) := mul_le_mul_of_nonneg_left hlt.le hpBar.le
        _ = (x + pBar / (K : ℝ)) * (K : ℝ) := by field_simp [hpBar.ne', hKpos.ne']
    linarith

/-- Validated upper transition and risk enclosures of coordinate error `≤ δ_F` and path risk
evaluation error `≤ η_eval` (`thm:fixed-n-fptas`, hypothesis (iv), `main.tex:1617–1618`). -/
structure ValidatedUpperEnclosures (inst : FiniteMenuScalarInstance) (δF ηEval : ℝ) where
  /-- Validated upper transition map `F_up`. -/
  FUp : (j : Fin inst.E) → Fin (inst.actCard j) →
    EuclideanSpace ℝ (Fin inst.n) → EuclideanSpace ℝ (Fin inst.n)
  /-- Forward invariance of `[0, pBar]^n` under `FUp`. -/
  hFUp_box : ∀ j a P, P ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar →
    FUp j a P ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar
  /-- Validated upper enclosure `F ≤ FUp ≤ F + δ_F` on `[0, pBar]^n`. -/
  hFUp_err : ∀ j a P, P ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar →
    ∀ i, inst.F j a P i ≤ FUp j a P i ∧ FUp j a P i ≤ inst.F j a P i + δF
  /-- Validated upper arc risk evaluation `rUp`. -/
  rUp : (j : Fin inst.E) → Fin (inst.actCard j) → EuclideanSpace ℝ (Fin inst.n) → ℝ
  /-- Upper bound `r ≤ rUp` on `[0, pBar]^n`. -/
  hrUp_ge : ∀ j a P, P ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar → inst.r j a P ≤ rUp j a P
  /-- Validated upper terminal risk evaluation `psiUp`. -/
  psiUp : EuclideanSpace ℝ (Fin inst.n) → ℝ
  /-- Upper bound `psi ≤ psiUp` on `[0, pBar]^n`. -/
  hpsiUp_ge : ∀ P, P ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar → inst.psi P ≤ psiUp P
  /-- Pathwise total direct risk evaluation error `≤ η_eval` on `[0, pBar]^n`. -/
  heval_err : ∀ (π : inst.Plan) (Pseq : ℕ → EuclideanSpace ℝ (Fin inst.n)),
    (∀ k ≤ inst.E, Pseq k ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar) →
    (∑ j : Fin inst.E, (rUp j (π j) (Pseq j.1) - inst.r j (π j) (Pseq j.1))) +
      (psiUp (Pseq inst.E) - inst.psi (Pseq inst.E)) ≤ ηEval

/-- Canonical exact `ValidatedUpperEnclosures` instance (`FUp = F`, `rUp = r`, `psiUp = psi`)
valid for every `δF ≥ 0` and `ηEval ≥ 0`. -/
def ValidatedUpperEnclosures.exact (inst : FiniteMenuScalarInstance) {δF ηEval : ℝ}
    (hδF : 0 ≤ δF) (hη : 0 ≤ ηEval) : ValidatedUpperEnclosures inst δF ηEval where
  FUp := inst.F
  hFUp_box := inst.hF_box
  hFUp_err := fun _ _ _ _ _ => ⟨le_rfl, le_add_of_nonneg_right hδF⟩
  rUp := inst.r
  hrUp_ge := fun _ _ _ _ => le_rfl
  psiUp := inst.psi
  hpsiUp_ge := fun _ _ => le_rfl
  heval_err := fun _ _ _ => by simp [hη]

/-- Discrete grid state trace `s_0, ..., s_E` in `Fin n → Fin (K + 1)` under upward rounding. -/
noncomputable def fptasUpStateSeq (inst : FiniteMenuScalarInstance) (K : ℕ) {δF ηEval : ℝ}
    (enc : ValidatedUpperEnclosures inst δF ηEval) (π : inst.Plan) :
    ℕ → (Fin inst.n → Fin (K + 1))
  | 0 => fptasUpProj inst.pBar K inst.P0
  | k + 1 => if h : k < inst.E then
      fptasUpProj inst.pBar K
        (enc.FUp ⟨k, h⟩ (π ⟨k, h⟩) (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π k)))
    else fptasUpStateSeq inst K enc π k

/-- Rounded objective `Ĵ_λ(π)` minimized by the upper tissue-grid dynamic program. -/
noncomputable def fptasRoundedScalarCost (inst : FiniteMenuScalarInstance) (lam : ℝ) (K : ℕ)
    {δF ηEval : ℝ} (enc : ValidatedUpperEnclosures inst δF ηEval) (π : inst.Plan) : ℝ :=
  inst.duration π + lam * ((∑ j : Fin inst.E,
    enc.rUp j (π j) (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π j.1))) +
    enc.psiUp (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π inst.E)))

/-- Definitional equality for `fptasRoundedScalarCost`. -/
theorem fptasRoundedScalarCost_def (inst : FiniteMenuScalarInstance) (lam : ℝ) (K : ℕ)
    {δF ηEval : ℝ} (enc : ValidatedUpperEnclosures inst δF ηEval) (π : inst.Plan) :
    fptasRoundedScalarCost inst lam K enc π =
      inst.duration π + lam * ((∑ j : Fin inst.E,
        enc.rUp j (π j) (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π j.1))) +
        enc.psiUp (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π inst.E))) := by rfl

private noncomputable def fptasScalarStep (inst : FiniteMenuScalarInstance) (lam : ℝ) (K : ℕ)
    {δF ηEval : ℝ} (enc : ValidatedUpperEnclosures inst δF ηEval) (j : Fin inst.E)
    (Vnext : (Fin inst.n → Fin (K + 1)) → ℝ) (s : Fin inst.n → Fin (K + 1))
    (a : Fin (inst.actCard j)) : ℝ :=
  inst.dur j a + lam * enc.rUp j a (fptasUpPt inst.pBar K s) +
    Vnext (fptasUpProj inst.pBar K (enc.FUp j a (fptasUpPt inst.pBar K s)))

private noncomputable def fptasScalarSuffix (inst : FiniteMenuScalarInstance) (lam : ℝ) (K : ℕ)
    {δF ηEval : ℝ} (enc : ValidatedUpperEnclosures inst δF ηEval) :
    (rem : ℕ) → (Fin inst.n → Fin (K + 1)) → ℝ
  | 0 => fun s => lam * enc.psiUp (fptasUpPt inst.pBar K s)
  | rem + 1 =>
      if h : rem < inst.E then
        let j : Fin inst.E := ⟨inst.E - (rem + 1), by omega⟩
        let Vnext := fptasScalarSuffix inst lam K enc rem
        fun s =>
          let hne : (Finset.univ : Finset (Fin (inst.actCard j))).Nonempty :=
            ⟨⟨0, inst.hact_pos j⟩, Finset.mem_univ _⟩
          let aBest := (Finset.exists_min_image Finset.univ
            (fptasScalarStep inst lam K enc j Vnext s) hne).choose
          fptasScalarStep inst lam K enc j Vnext s aBest
      else fptasScalarSuffix inst lam K enc rem

private noncomputable def fptasSufEval (inst : FiniteMenuScalarInstance) (lam : ℝ) (K : ℕ)
    {δF ηEval : ℝ} (enc : ValidatedUpperEnclosures inst δF ηEval) (π : inst.Plan) :
    (rem : ℕ) → (Fin inst.n → Fin (K + 1)) → ℝ
  | 0, st => lam * enc.psiUp (fptasUpPt inst.pBar K st)
  | rem + 1, st =>
      if h : rem < inst.E then
        let j : Fin inst.E := ⟨inst.E - (rem + 1), by omega⟩
        inst.dur j (π j) + lam * enc.rUp j (π j) (fptasUpPt inst.pBar K st) +
          fptasSufEval inst lam K enc π rem
            (fptasUpProj inst.pBar K (enc.FUp j (π j) (fptasUpPt inst.pBar K st)))
      else fptasSufEval inst lam K enc π rem st

private noncomputable def fptasBestActAt (inst : FiniteMenuScalarInstance) (lam : ℝ) (K : ℕ)
    {δF ηEval : ℝ} (enc : ValidatedUpperEnclosures inst δF ηEval) (j : Fin inst.E)
    (s : Fin inst.n → Fin (K + 1)) : Fin (inst.actCard j) :=
  let rem := inst.E - (j.1 + 1)
  let Vnext := fptasScalarSuffix inst lam K enc rem
  let hne : (Finset.univ : Finset (Fin (inst.actCard j))).Nonempty :=
    ⟨⟨0, inst.hact_pos j⟩, Finset.mem_univ _⟩
  (Finset.exists_min_image Finset.univ (fptasScalarStep inst lam K enc j Vnext s) hne).choose

private noncomputable def fptasRolloutState (inst : FiniteMenuScalarInstance) (lam : ℝ) (K : ℕ)
    {δF ηEval : ℝ} (enc : ValidatedUpperEnclosures inst δF ηEval) :
    ℕ → (Fin inst.n → Fin (K + 1))
  | 0 => fptasUpProj inst.pBar K inst.P0
  | k + 1 => if h : k < inst.E then
      let j : Fin inst.E := ⟨k, h⟩
      let s := fptasRolloutState inst lam K enc k
      let a := fptasBestActAt inst lam K enc j s
      fptasUpProj inst.pBar K (enc.FUp j a (fptasUpPt inst.pBar K s))
    else fptasRolloutState inst lam K enc k

/-- Action sequence `π̂` returned by the backward upper tissue-grid dynamic program
(`thm:fixed-n-fptas`). -/
noncomputable def fptasScalarPlan (inst : FiniteMenuScalarInstance) (lam : ℝ) (K : ℕ)
    {δF ηEval : ℝ} (enc : ValidatedUpperEnclosures inst δF ηEval) : inst.Plan :=
  fun j => fptasBestActAt inst lam K enc j (fptasRolloutState inst lam K enc j.1)

/-- Total Bellman transition evaluations of the upper tissue-grid DP across all `E` layers. -/
noncomputable def fptasScalarWork (inst : FiniteMenuScalarInstance) (K : ℕ) : ℕ :=
  ∑ j : Fin inst.E, inst.actCard j * Fintype.card (Fin inst.n → Fin (K + 1))

/-- Exact transition work identity `fptasScalarWork inst K = A_tot * (1 + K)^n`
(`main.tex:1632–1635`). -/
theorem fptasScalarWork_eq (inst : FiniteMenuScalarInstance) (K : ℕ) :
    fptasScalarWork inst K = inst.totalActions * (1 + K) ^ inst.n := by
  simp only [fptasScalarWork, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ, ← Finset.sum_mul, FiniteMenuScalarInstance.totalActions_def, add_comm K 1]

private lemma fptasScalarPlan_minimizes_rounded (inst : FiniteMenuScalarInstance) (lam : ℝ) (K : ℕ)
    {δF ηEval : ℝ} (enc : ValidatedUpperEnclosures inst δF ηEval) :
    ∀ π : inst.Plan, fptasRoundedScalarCost inst lam K enc (fptasScalarPlan inst lam K enc) ≤
      fptasRoundedScalarCost inst lam K enc π := by
  let πHat := fptasScalarPlan inst lam K enc
  have hdp_le : ∀ rem ≤ inst.E, ∀ (π : inst.Plan) (st : Fin inst.n → Fin (K + 1)),
      fptasScalarSuffix inst lam K enc rem st ≤ fptasSufEval inst lam K enc π rem st := by
    intro rem
    induction rem with
    | zero => intro _ _ _; exact le_rfl
    | succ rem ih =>
      intro hrem π st; have hlt : rem < inst.E := hrem
      simp only [fptasScalarSuffix, fptasSufEval, hlt, dite_true]
      let j : Fin inst.E := ⟨inst.E - (rem + 1), by omega⟩
      let Vnext := fptasScalarSuffix inst lam K enc rem
      let hne : (Finset.univ : Finset (Fin (inst.actCard j))).Nonempty :=
        ⟨⟨0, inst.hact_pos j⟩, Finset.mem_univ _⟩
      have hmin := (Finset.exists_min_image Finset.univ
        (fptasScalarStep inst lam K enc j Vnext st) hne).choose_spec.2 (π j) (Finset.mem_univ _)
      exact hmin.trans (add_le_add le_rfl (ih hlt.le π _))
  have hdp_hat : ∀ rem ≤ inst.E,
      fptasScalarSuffix inst lam K enc rem
        (fptasRolloutState inst lam K enc (inst.E - rem)) =
      fptasSufEval inst lam K enc πHat rem
        (fptasRolloutState inst lam K enc (inst.E - rem)) := by
    intro rem
    induction rem with
    | zero => intro _; rfl
    | succ rem ih =>
      intro hrem; have hlt : rem < inst.E := hrem
      simp only [fptasScalarSuffix, fptasSufEval, hlt, dite_true]
      let k := inst.E - (rem + 1)
      have hk_lt : k < inst.E := by omega
      have hk_succ : inst.E - rem = k + 1 := by omega
      let j : Fin inst.E := ⟨k, hk_lt⟩
      have hrem_eq : rem = inst.E - (j.1 + 1) := by dsimp only [j, k]; omega
      have hchoose_congr : ∀ {r₁ r₂ : ℕ}, r₁ = r₂ →
          (Finset.exists_min_image Finset.univ
            (fptasScalarStep inst lam K enc j (fptasScalarSuffix inst lam K enc r₁)
              (fptasRolloutState inst lam K enc k))
            ⟨⟨0, inst.hact_pos j⟩, Finset.mem_univ _⟩).choose =
          (Finset.exists_min_image Finset.univ
            (fptasScalarStep inst lam K enc j (fptasScalarSuffix inst lam K enc r₂)
              (fptasRolloutState inst lam K enc k))
            ⟨⟨0, inst.hact_pos j⟩, Finset.mem_univ _⟩).choose := by
        intro r₁ r₂ hr; subst hr; rfl
      have hchoose : (Finset.exists_min_image Finset.univ
          (fptasScalarStep inst lam K enc j (fptasScalarSuffix inst lam K enc rem)
            (fptasRolloutState inst lam K enc k))
          ⟨⟨0, inst.hact_pos j⟩, Finset.mem_univ _⟩).choose = πHat j :=
        hchoose_congr hrem_eq
      have hroll : fptasRolloutState inst lam K enc (inst.E - rem) =
          fptasUpProj inst.pBar K (enc.FUp j (πHat j)
            (fptasUpPt inst.pBar K (fptasRolloutState inst lam K enc k))) := by
        rw [hk_succ]; simp only [fptasRolloutState, hk_lt, dite_true]; rfl
      rw [hchoose]
      dsimp only [fptasScalarStep]
      rw [← hroll, ih hlt.le]
  have hsuf_eq : ∀ π : inst.Plan, ∀ rem ≤ inst.E,
      (∑ j : Fin inst.E, if j.1 < inst.E - rem then
        inst.dur j (π j) + lam * enc.rUp j (π j)
          (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π j.1)) else 0) +
      fptasSufEval inst lam K enc π rem (fptasUpStateSeq inst K enc π (inst.E - rem)) =
      fptasRoundedScalarCost inst lam K enc π := by
    intro π rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero, fptasSufEval, fptasRoundedScalarCost_def,
        FiniteMenuScalarInstance.duration_def]
      have hall : (∑ j : Fin inst.E, if j.1 < inst.E then
          inst.dur j (π j) + lam * enc.rUp j (π j)
            (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π j.1)) else 0) =
          ∑ j : Fin inst.E, (inst.dur j (π j) + lam * enc.rUp j (π j)
            (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π j.1))) :=
        Finset.sum_congr rfl fun j _ => ite_eq_left_iff.mpr fun h => absurd j.2 h
      rw [hall, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    | succ rem ih =>
      intro hrem; have hlt : rem < inst.E := hrem
      let k := inst.E - (rem + 1)
      have hk_lt : k < inst.E := by omega
      have hk_succ : inst.E - rem = k + 1 := by omega
      rw [← ih hlt.le, hk_succ, sum_lt_succ _ hk_lt]
      simp only [fptasSufEval, hlt, dite_true]
      have hst : fptasUpStateSeq inst K enc π (k + 1) =
          fptasUpProj inst.pBar K (enc.FUp ⟨k, hk_lt⟩ (π ⟨k, hk_lt⟩)
            (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π k))) := by
        simp only [fptasUpStateSeq, hk_lt, dite_true]
      rw [hst]; ring
  intro π
  have h1 := hsuf_eq πHat inst.E le_rfl
  have h2 := hsuf_eq π inst.E le_rfl
  simp only [Nat.sub_self, Nat.not_lt_zero, ite_false, Finset.sum_const_zero, zero_add] at h1 h2
  have h0_eq : fptasUpStateSeq inst K enc πHat 0 = fptasRolloutState inst lam K enc 0 := rfl
  have h0_pi : fptasUpStateSeq inst K enc π 0 = fptasRolloutState inst lam K enc 0 := rfl
  have hdp0 := hdp_hat inst.E le_rfl
  simp only [Nat.sub_self] at hdp0
  rw [← h1, ← h2, h0_eq, h0_pi, ← hdp0]
  exact hdp_le inst.E le_rfl π _

/-- Inductive enclosure and `ℓ₁` state error bound (`main.tex:1648–1650`): when both the grid
spacing and transition enclosure error are at most `δ ≥ 0`, `P_k ≤ P̂_k` and
`‖P̂_k - P_k‖₁ ≤ 2 * (k + 1) * n * δ` for all `k ≤ E`. -/
theorem fptasUpState_enclosure_and_l1 (inst : FiniteMenuScalarInstance) {K : ℕ} (hK : 0 < K)
    {δ δF ηEval : ℝ} (hδ : 0 ≤ δ) (hgrid : inst.pBar / (K : ℝ) ≤ δ) (hδF : δF ≤ δ)
    (enc : ValidatedUpperEnclosures inst δF ηEval) (π : inst.Plan) :
    ∀ k ≤ inst.E,
      (∀ i : Fin inst.n,
        inst.tissueSeq π k i ≤
          fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π k) i) ∧
      ∑ i : Fin inst.n,
        |fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π k) i - inst.tissueSeq π k i| ≤
        2 * ((k + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ := by
  have hrec : ∀ k ≤ inst.E,
      (∀ i : Fin inst.n,
        inst.tissueSeq π k i ≤
          fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π k) i) ∧
      ∑ i : Fin inst.n,
        |fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π k) i - inst.tissueSeq π k i| ≤
        (2 * (k : ℝ) + 1) * (inst.n : ℝ) * δ := by
    intro k
    induction k with
    | zero =>
      intro _
      have hP0 := ODE.mem_boxCube_iff.mp inst.hP0_box
      have hle : ∀ i, inst.P0 i ≤
          fptasUpPt inst.pBar K (fptasUpProj inst.pBar K inst.P0) i :=
        fun i => (fptasUpCell_spec inst.hpBar_pos K (hP0 i)).1
      refine ⟨hle, ?_⟩
      calc ∑ i : Fin inst.n,
              |fptasUpPt inst.pBar K (fptasUpProj inst.pBar K inst.P0) i - inst.P0 i|
          ≤ ∑ _i : Fin inst.n, δ := Finset.sum_le_sum fun i _ => by
            rw [abs_of_nonneg (sub_nonneg.mpr (hle i))]
            exact ((fptasUpCell_spec inst.hpBar_pos K (hP0 i)).2 hK).trans hgrid
        _ = (2 * ((0 : ℕ) : ℝ) + 1) * (inst.n : ℝ) * δ := by simp
    | succ k ih =>
      intro hk; have hk_lt : k < inst.E := hk
      obtain ⟨hle_k, herr_k⟩ := ih hk_lt.le
      let j : Fin inst.E := ⟨k, hk_lt⟩
      let Phat_k := fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π k)
      let P_k := inst.tissueSeq π k
      have hPk_box := inst.tissueSeq_mem_box π hk_lt.le
      have hPhat_box := fptasUpPt_mem_box inst.hpBar_pos K (fptasUpStateSeq inst K enc π k)
      have hFup_box := enc.hFUp_box j (π j) Phat_k hPhat_box
      have hFup_mem := ODE.mem_boxCube_iff.mp hFup_box
      have hstep_st : fptasUpStateSeq inst K enc π (k + 1) =
          fptasUpProj inst.pBar K (enc.FUp j (π j) Phat_k) := by
        simp only [fptasUpStateSeq, hk_lt, dite_true]; rfl
      have hstep_ex : inst.tissueSeq π (k + 1) = inst.F j (π j) P_k := by
        rw [FiniteMenuScalarInstance.tissueSeq_def, exactSeq_succ _ _ hk_lt]; rfl
      rw [hstep_st, hstep_ex]
      have hle_next : ∀ i, inst.F j (π j) P_k i ≤
          fptasUpPt inst.pBar K (fptasUpProj inst.pBar K (enc.FUp j (π j) Phat_k)) i :=
        fun i => (inst.hF_mono j (π j) P_k Phat_k hPk_box hPhat_box hle_k i).trans
          ((enc.hFUp_err j (π j) Phat_k hPhat_box i).1.trans
            (fptasUpCell_spec inst.hpBar_pos K (hFup_mem i)).1)
      refine ⟨hle_next, ?_⟩
      have h1 : ∑ i : Fin inst.n,
          |fptasUpPt inst.pBar K (fptasUpProj inst.pBar K (enc.FUp j (π j) Phat_k)) i -
            enc.FUp j (π j) Phat_k i| ≤ (inst.n : ℝ) * δ := by
        calc ∑ i : Fin inst.n,
                |fptasUpPt inst.pBar K (fptasUpProj inst.pBar K (enc.FUp j (π j) Phat_k)) i -
                  enc.FUp j (π j) Phat_k i|
            ≤ ∑ _i : Fin inst.n, δ := Finset.sum_le_sum fun i _ => by
              have hle_i : enc.FUp j (π j) Phat_k i ≤
                  fptasUpPt inst.pBar K (fptasUpProj inst.pBar K (enc.FUp j (π j) Phat_k)) i :=
                (fptasUpCell_spec inst.hpBar_pos K (hFup_mem i)).1
              rw [abs_of_nonneg (sub_nonneg.mpr hle_i)]
              exact ((fptasUpCell_spec inst.hpBar_pos K (hFup_mem i)).2 hK).trans hgrid
          _ = (inst.n : ℝ) * δ := by simp
      have h2 : ∑ i : Fin inst.n,
          |enc.FUp j (π j) Phat_k i - inst.F j (π j) Phat_k i| ≤ (inst.n : ℝ) * δ := by
        calc ∑ i : Fin inst.n, |enc.FUp j (π j) Phat_k i - inst.F j (π j) Phat_k i|
            ≤ ∑ _i : Fin inst.n, δ := Finset.sum_le_sum fun i _ => by
              have hb := enc.hFUp_err j (π j) Phat_k hPhat_box i
              rw [abs_of_nonneg (sub_nonneg.mpr hb.1)]
              linarith [hb.2]
          _ = (inst.n : ℝ) * δ := by simp
      have h3 := (inst.hF_nonexp j (π j) Phat_k P_k hPhat_box hPk_box).trans herr_k
      have htri : ∑ i : Fin inst.n,
          |fptasUpPt inst.pBar K (fptasUpProj inst.pBar K (enc.FUp j (π j) Phat_k)) i -
            inst.F j (π j) P_k i| ≤
          ∑ i : Fin inst.n,
            |fptasUpPt inst.pBar K (fptasUpProj inst.pBar K (enc.FUp j (π j) Phat_k)) i -
              enc.FUp j (π j) Phat_k i| +
          ∑ i : Fin inst.n, |enc.FUp j (π j) Phat_k i - inst.F j (π j) Phat_k i| +
          ∑ i : Fin inst.n, |inst.F j (π j) Phat_k i - inst.F j (π j) P_k i| := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by
          have ht1 := abs_sub_le
            (fptasUpPt inst.pBar K (fptasUpProj inst.pBar K (enc.FUp j (π j) Phat_k)) i)
            (enc.FUp j (π j) Phat_k i) (inst.F j (π j) P_k i)
          have ht2 := abs_sub_le (enc.FUp j (π j) Phat_k i)
            (inst.F j (π j) Phat_k i) (inst.F j (π j) P_k i)
          linarith
      push_cast
      linarith
  intro k hk
  obtain ⟨hle, herr⟩ := hrec k hk
  refine ⟨hle, herr.trans ?_⟩
  have hmul : 2 * (k : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)) hδ

/-- **Fixed-compartment scalarised FPTAS (`thm:fixed-n-fptas`, `main.tex:1610–1668`)**:
with `K = ⌈4 κ / ε⌉`, coordinate transition enclosure error `≤ ε T_0 / (4 λ Γ)` (when `λ Γ > 0`),
and path risk evaluation error `≤ ε T_0 / (2 λ)` (when `λ > 0`), the upper tissue-grid dynamic
program returns an exact action sequence `π̂` satisfying `J_λ(π̂) ≤ (1 + ε) J_λ(π^*)` for all
`π^*` in `A_tot * (1 + ⌈4 κ / ε⌉)^n` transitions, with `2^n ≤ (1 + ⌈4 κ / ε⌉)^n` if `κ > 0`. -/
theorem fixedCompartment_scalar_fptas (inst : FiniteMenuScalarInstance) {lam ε : ℝ}
    (hlam : 0 ≤ lam) (hε_pos : 0 < ε) (_hε_lt : ε < 1)
    {δF ηEval : ℝ}
    (hδF : 0 < lam * fptasGamma inst → δF ≤ ε * inst.T0 / (4 * lam * fptasGamma inst))
    (hη : 0 < lam → ηEval ≤ ε * inst.T0 / (2 * lam))
    (enc : ValidatedUpperEnclosures inst δF ηEval) :
    let K : ℕ := Nat.ceil (4 * fptasKappa inst lam / ε)
    let πHat : inst.Plan := fptasScalarPlan inst lam K enc
    (∀ πStar : inst.Plan, inst.scalarCost lam πHat ≤ (1 + ε) * inst.scalarCost lam πStar) ∧
    fptasScalarWork inst K =
      inst.totalActions * (1 + Nat.ceil (4 * fptasKappa inst lam / ε)) ^ inst.n ∧
    (0 < fptasKappa inst lam →
      2 ^ inst.n ≤ (1 + Nat.ceil (4 * fptasKappa inst lam / ε)) ^ inst.n) := by
  intro K πHat
  obtain ⟨hG_nn, _⟩ := fptasGamma_kappa_nonneg inst hlam
  have hexp : 0 < fptasKappa inst lam →
      2 ^ inst.n ≤ (1 + Nat.ceil (4 * fptasKappa inst lam / ε)) ^ inst.n := fun hκ => by
    have h1 : 1 ≤ Nat.ceil (4 * fptasKappa inst lam / ε) :=
      Nat.ceil_pos.mpr (div_pos (by linarith) hε_pos)
    exact Nat.pow_le_pow_left (by omega) inst.n
  refine ⟨fun πStar => ?_, fptasScalarWork_eq inst K, hexp⟩
  have hmin := fptasScalarPlan_minimizes_rounded inst lam K enc πStar
  have hlower_all : ∀ π : inst.Plan,
      inst.scalarCost lam π ≤ fptasRoundedScalarCost inst lam K enc π := fun π => by
    have hle_seq : ∀ k ≤ inst.E, ∀ i : Fin inst.n,
        inst.tissueSeq π k i ≤ fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc π k) i := by
      intro k
      induction k with
      | zero =>
        intro _ i
        exact (fptasUpCell_spec inst.hpBar_pos K
          (ODE.mem_boxCube_iff.mp inst.hP0_box i)).1
      | succ k ih =>
        intro hk i; have hk_lt : k < inst.E := hk
        let j : Fin inst.E := ⟨k, hk_lt⟩
        have hPk_box := inst.tissueSeq_mem_box π hk_lt.le
        have hPhat_box := fptasUpPt_mem_box inst.hpBar_pos K (fptasUpStateSeq inst K enc π k)
        have hFup_box := enc.hFUp_box j (π j) _ hPhat_box
        simp only [fptasUpStateSeq, hk_lt, dite_true]
        rw [FiniteMenuScalarInstance.tissueSeq_def, exactSeq_succ _ _ hk_lt]
        exact (inst.hF_mono j (π j) _ _ hPk_box hPhat_box (ih hk_lt.le) i).trans
          ((enc.hFUp_err j (π j) _ hPhat_box i).1.trans
            (fptasUpCell_spec inst.hpBar_pos K (ODE.mem_boxCube_iff.mp hFup_box i)).1)
    rw [FiniteMenuScalarInstance.scalarCost_def, fptasRoundedScalarCost_def,
      FiniteMenuScalarInstance.exactRisk_def, exactPathRisk_def]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
      (Finset.sum_le_sum fun j _ => ?_) ?_) hlam)
    · have hPk := inst.tissueSeq_mem_box π j.2.le
      have hPh := fptasUpPt_mem_box inst.hpBar_pos K (fptasUpStateSeq inst K enc π j.1)
      exact (inst.hr_mono j (π j) _ _ hPk hPh (hle_seq j.1 j.2.le)).trans
        (enc.hrUp_ge j (π j) _ hPh)
    · have hPE := inst.tissueSeq_mem_box π le_rfl
      have hPh := fptasUpPt_mem_box inst.hpBar_pos K (fptasUpStateSeq inst K enc π inst.E)
      exact (inst.hpsi_mono _ _ hPE hPh (hle_seq inst.E le_rfl)).trans (enc.hpsiUp_ge _ hPh)
  have hupper_star :
      fptasRoundedScalarCost inst lam K enc πStar ≤
        inst.scalarCost lam πStar + ε * inst.T0 := by
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · rw [fptasRoundedScalarCost_def, FiniteMenuScalarInstance.scalarCost_def, zero_mul, zero_mul]
      linarith [mul_pos hε_pos inst.hT0_pos]
    · have hev := enc.heval_err πStar
        (fun k => fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar k))
        (fun k _ => fptasUpPt_mem_box inst.hpBar_pos K _)
      have hev_lam : lam * (((∑ j : Fin inst.E,
            enc.rUp j (πStar j)
              (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1))) +
            enc.psiUp (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E))) -
          ((∑ j : Fin inst.E,
            inst.r j (πStar j)
              (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1))) +
            inst.psi (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E)))) ≤
          ε * inst.T0 / 2 := by
        have h1 : (((∑ j : Fin inst.E, enc.rUp j (πStar j)
              (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1))) +
            enc.psiUp (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E))) -
          ((∑ j : Fin inst.E, inst.r j (πStar j)
              (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1))) +
            inst.psi (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E)))) =
            (∑ j : Fin inst.E, (enc.rUp j (πStar j)
              (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1)) -
              inst.r j (πStar j)
              (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1)))) +
            (enc.psiUp (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E)) -
              inst.psi (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E))) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [h1]
        exact (mul_le_mul_of_nonneg_left (hev.trans (hη hlam_pos)) hlam_pos.le).trans_eq
          (by field_simp [hlam_pos.ne'])
      rcases hG_nn.eq_or_lt with hG0 | hG_pos
      · have hgrid_risk_zero : ((∑ j : Fin inst.E,
              inst.r j (πStar j)
                (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1))) +
              inst.psi (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E))) -
            inst.exactRisk πStar ≤ 0 := by
          rw [FiniteMenuScalarInstance.exactRisk_def, exactPathRisk_def]
          have hn_or_L0 : inst.n = 0 ∨ ((∀ j, inst.L j = 0) ∧ inst.Lpsi = 0) := by
            have h0 := hG0.symm; rw [fptasGamma_def, mul_eq_zero] at h0
            rcases h0 with hn0 | hsum0
            · exact Or.inl (Nat.cast_eq_zero.mp hn0)
            · right
              have hnn1 : 0 ≤ ∑ j : Fin inst.E, ((j.1 + 1 : ℕ) : ℝ) * inst.L j :=
                Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (inst.hL_nn j)
              have hnn2 : 0 ≤ ((inst.E + 1 : ℕ) : ℝ) * inst.Lpsi :=
                mul_nonneg (Nat.cast_nonneg _) inst.hLpsi_nn
              have hs1 : (∑ j : Fin inst.E, ((j.1 + 1 : ℕ) : ℝ) * inst.L j) = 0 := by linarith
              have hs2 : ((inst.E + 1 : ℕ) : ℝ) * inst.Lpsi = 0 := by linarith
              have hE1 : ((inst.E + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              refine ⟨fun j => ?_, (mul_eq_zero.mp hs2).resolve_left hE1⟩
              have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
                mul_nonneg (Nat.cast_nonneg _) (inst.hL_nn k)).mp hs1 j (Finset.mem_univ j)
              have hj1 : ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              exact (mul_eq_zero.mp hj0).resolve_left hj1
          have hr_zero : ∀ j : Fin inst.E,
              inst.r j (πStar j)
                (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1)) -
              inst.r j (πStar j) (inst.tissueSeq πStar j.1) ≤ 0 := fun j => by
            have hlip := inst.hr_lip j (πStar j)
              (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1))
              (inst.tissueSeq πStar j.1)
              (fptasUpPt_mem_box inst.hpBar_pos K _) (inst.tissueSeq_mem_box πStar j.2.le)
            rcases hn_or_L0 with hn0 | ⟨hL0, _⟩
            · have hsum_empty : (∑ i : Fin inst.n,
                  |fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1) i -
                    inst.tissueSeq πStar j.1 i|) = 0 :=
                Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
              exact (le_abs_self _).trans (hlip.trans_eq (by rw [hsum_empty, mul_zero]))
            · exact (le_abs_self _).trans (hlip.trans_eq (by rw [hL0 j, zero_mul]))
          have hp_zero : inst.psi
                (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E)) -
              inst.psi (inst.tissueSeq πStar inst.E) ≤ 0 := by
            have hlip := inst.hpsi_lip
              (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E))
              (inst.tissueSeq πStar inst.E)
              (fptasUpPt_mem_box inst.hpBar_pos K _) (inst.tissueSeq_mem_box πStar le_rfl)
            rcases hn_or_L0 with hn0 | ⟨_, hLp0⟩
            · have hsum_empty : (∑ i : Fin inst.n,
                  |fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E) i -
                    inst.tissueSeq πStar inst.E i|) = 0 :=
                Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
              exact (le_abs_self _).trans (hlip.trans_eq (by rw [hsum_empty, mul_zero]))
            · exact (le_abs_self _).trans (hlip.trans_eq (by rw [hLp0, zero_mul]))
          have hsum_r : (∑ j : Fin inst.E, inst.r j (πStar j)
                (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1))) -
              (∑ j : Fin inst.E, inst.r j (πStar j) (inst.tissueSeq πStar j.1)) ≤ 0 := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_nonpos fun j _ => hr_zero j
          change ((∑ j : Fin inst.E, inst.r j (πStar j)
                (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1))) +
              inst.psi (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E))) -
            ((∑ j : Fin inst.E, inst.r j (πStar j) (inst.tissueSeq πStar j.1)) +
              inst.psi (inst.tissueSeq πStar inst.E)) ≤ 0
          linarith
        have hlam_gr := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hgrid_risk_zero
        rw [fptasRoundedScalarCost_def, FiniteMenuScalarInstance.scalarCost_def]
        have hpos_half : 0 < ε * inst.T0 / 2 := half_pos (mul_pos hε_pos inst.hT0_pos)
        linarith
      · have hlamG_pos : 0 < lam * fptasGamma inst := mul_pos hlam_pos hG_pos
        have hκ_pos : 0 < fptasKappa inst lam := by
          rw [fptasKappa_def]
          exact div_pos (mul_pos (mul_pos inst.hpBar_pos hlam_pos) hG_pos) inst.hT0_pos
        have hK_pos : 0 < K := Nat.ceil_pos.mpr (div_pos (by linarith) hε_pos)
        let δ : ℝ := ε * inst.T0 / (4 * lam * fptasGamma inst)
        have hδ_pos : 0 < δ := div_pos (mul_pos hε_pos inst.hT0_pos) (by positivity)
        have hgrid : inst.pBar / (K : ℝ) ≤ δ := by
          have hceil : 4 * fptasKappa inst lam / ε ≤ (K : ℝ) := Nat.le_ceil _
          have hd_pos : 0 < 4 * fptasKappa inst lam / ε := div_pos (by linarith) hε_pos
          refine (div_le_div_of_nonneg_left inst.hpBar_pos.le hd_pos hceil).trans_eq ?_
          dsimp only [δ]; rw [fptasKappa_def]
          field_simp [inst.hpBar_pos.ne', hlam_pos.ne', hG_pos.ne', inst.hT0_pos.ne', hε_pos.ne']
        have henc_l1 := fptasUpState_enclosure_and_l1 inst hK_pos hδ_pos.le hgrid
          (hδF hlamG_pos) enc πStar
        have hgrid_risk : ((∑ j : Fin inst.E,
              inst.r j (πStar j)
                (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1))) +
              inst.psi (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E))) -
            inst.exactRisk πStar ≤ 2 * fptasGamma inst * δ := by
          rw [FiniteMenuScalarInstance.exactRisk_def, exactPathRisk_def]
          have hr_step : ∀ j : Fin inst.E,
              inst.r j (πStar j)
                (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1)) -
              inst.r j (πStar j) (inst.tissueSeq πStar j.1) ≤
              inst.L j * (2 * ((j.1 + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ) := fun j =>
            (le_abs_self _).trans ((inst.hr_lip j (πStar j) _ _
              (fptasUpPt_mem_box inst.hpBar_pos K _)
              (inst.tissueSeq_mem_box πStar j.2.le)).trans
              (mul_le_mul_of_nonneg_left (henc_l1 j.1 j.2.le).2 (inst.hL_nn j)))
          have hp_step : inst.psi
                (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E)) -
              inst.psi (inst.tissueSeq πStar inst.E) ≤
              inst.Lpsi * (2 * ((inst.E + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ) :=
            (le_abs_self _).trans ((inst.hpsi_lip _ _
              (fptasUpPt_mem_box inst.hpBar_pos K _)
              (inst.tissueSeq_mem_box πStar le_rfl)).trans
              (mul_le_mul_of_nonneg_left (henc_l1 inst.E le_rfl).2 inst.hLpsi_nn))
          have hsum_r : (∑ j : Fin inst.E, inst.r j (πStar j)
                (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1))) -
              (∑ j : Fin inst.E, inst.r j (πStar j) (inst.tissueSeq πStar j.1)) ≤
              ∑ j : Fin inst.E, inst.L j * (2 * ((j.1 + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_le_sum fun j _ => hr_step j
          have htot_eq : (∑ j : Fin inst.E,
                inst.L j * (2 * ((j.1 + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ)) +
              inst.Lpsi * (2 * ((inst.E + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ) =
              2 * fptasGamma inst * δ := by
            rw [fptasGamma_def]
            have hrw : ∑ j : Fin inst.E,
                inst.L j * (2 * ((j.1 + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ) =
                (2 * (inst.n : ℝ) * δ) *
                  ∑ j : Fin inst.E, ((j.1 + 1 : ℕ) : ℝ) * inst.L j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hrw]; ring
          change ((∑ j : Fin inst.E, inst.r j (πStar j)
                (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1))) +
              inst.psi (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E))) -
            ((∑ j : Fin inst.E, inst.r j (πStar j) (inst.tissueSeq πStar j.1)) +
              inst.psi (inst.tissueSeq πStar inst.E)) ≤ _
          linarith
        have hlam_gr : lam * (((∑ j : Fin inst.E,
              inst.r j (πStar j)
                (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar j.1))) +
              inst.psi (fptasUpPt inst.pBar K (fptasUpStateSeq inst K enc πStar inst.E))) -
            inst.exactRisk πStar) ≤ ε * inst.T0 / 2 := by
          refine (mul_le_mul_of_nonneg_left hgrid_risk hlam_pos.le).trans_eq ?_
          dsimp only [δ]
          field_simp [hlam_pos.ne', hG_pos.ne']
          ring
        rw [fptasRoundedScalarCost_def, FiniteMenuScalarInstance.scalarCost_def]
        linarith
  have hT0_le := (inst.T0_le_scalarCost hlam πStar).2
  have heps_mul : ε * inst.T0 ≤ ε * inst.scalarCost lam πStar :=
    mul_le_mul_of_nonneg_left hT0_le hε_pos.le
  linarith [hlower_all πHat]

end FixedCompartmentFPTAS

end Papers.arxiv_2510_17551

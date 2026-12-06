module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.ODE.Compartmental
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.MarkovObstruction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered Menus and Certified Product-Grid Dynamic Programming

Section 5 (Subsection 5.3, product-grid DP) of Benjamin Marsh, *The Algorithmic Geometry of
Decompression Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `MenuInstance`, `MenuPlan`, `MenuInstance.layerFlow`, `MenuInstance.layerDuration`,
  `MenuInstance.layerRunningRisk`, `MenuInstance.planDuration`, `MenuInstance.planTissueSeq`,
  `MenuInstance.planExactRisk`, `MenuInstance.planScalarCost`: layered finite action menus.
* `gridCoord`, `gridPoint`, `upwardCell`, `upwardGridProj`, `gridPoint_mem_boxCube`,
  `le_gridCoord_upwardCell`: upward tissue grid discretization.
* `ProductGridInstance`, `GridState`, `productGridDP`, `productGridWork`, `productGridWork_eq`,
  `productGridMinTime`, `productGridDP_exact`, `productGrid_cap_certified`: certified product-grid
  DP with exact transition work bound and unrounded cap soundness.

## Source correspondence

* `main.tex`: Section 5.3 (`cor:product-grid-dp`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-! ## Layered Menus and Certified Product-Grid Dynamic Programming -/

section ProductGridDP

/-- Layered finite action menu over depth grid `z_0 ≥ z_1 ≥ ... ≥ z_m = 0`. -/
structure MenuInstance {G : Type*} (m : DecompressionModel G) where
  /-- Number of depth layers `mDepths`. -/
  mDepths : ℕ
  /-- Depth grid `z_0 ≥ z_1 ≥ ... ≥ z_m = 0`. -/
  z : Fin (mDepths + 1) → ℝ
  hz_range : ∀ j, z j ∈ Set.Icc 0 m.zMax
  hz_anti : ∀ j : Fin mDepths, z j.succ ≤ z j.castSucc
  hz_start : z 0 = m.zStart
  hz_end : z ⟨mDepths, Nat.lt_succ_self mDepths⟩ = 0
  /-- Number of feasible gas choices `G_j` at layer `j`. -/
  gCard : Fin mDepths → ℕ
  hgCard : ∀ j, 0 < gCard j
  /-- Finite breathing gas menu at layer `j`. -/
  gasMenu : (j : Fin mDepths) → Fin (gCard j) → G
  hgas_feas : ∀ j a, m.IsFeasibleGas (z j.castSucc) (gasMenu j a)
  /-- Number of finite dwell choices `M_j` at layer `j`. -/
  mCard : Fin mDepths → ℕ
  hmCard : ∀ j, 0 < mCard j
  /-- Finite dwell menu `T_j` at layer `j`. -/
  dwellMenu : (j : Fin mDepths) → Fin (mCard j) → ℝ
  hdwell_nonneg : ∀ j d, 0 ≤ dwellMenu j d
  /-- Breathing gas used along ascent arc `z_j → z_{j+1}`. -/
  transitGas : Fin mDepths → G
  htransitGas_feas : ∀ j t, t ∈ Set.Icc (z j.succ) (z j.castSucc) → m.IsFeasibleGas t (transitGas j)

section MenuAPI

variable {G : Type*} {m : DecompressionModel G}

/-- A discrete schedule selecting `(gasIdx, dwellIdx)` at each layer `j : Fin mi.mDepths`. -/
abbrev MenuPlan (mi : MenuInstance m) :=
  (j : Fin mi.mDepths) → Fin (mi.gCard j) × Fin (mi.mCard j)

/-- Single-layer combined hold-plus-transit tissue update. -/
@[expose] noncomputable def MenuInstance.layerFlow (mi : MenuInstance m) (j : Fin mi.mDepths)
    (act : Fin (mi.gCard j) × Fin (mi.mCard j)) (P : EuclideanSpace ℝ (Fin m.n)) :
    EuclideanSpace ℝ (Fin m.n) :=
  m.transitFlow (mi.z j.castSucc) (mi.z j.succ) (mi.transitGas j)
    (m.holdFlow (mi.z j.castSucc) (mi.gasMenu j act.1) (mi.dwellMenu j act.2) P)

/-- Definitional equality for `MenuInstance.layerFlow`. -/
theorem MenuInstance.layerFlow_def (mi : MenuInstance m) (j : Fin mi.mDepths)
    (act : Fin (mi.gCard j) × Fin (mi.mCard j)) (P : EuclideanSpace ℝ (Fin m.n)) :
    mi.layerFlow j act P = m.transitFlow (mi.z j.castSucc) (mi.z j.succ) (mi.transitGas j)
      (m.holdFlow (mi.z j.castSucc) (mi.gasMenu j act.1) (mi.dwellMenu j act.2) P) := rfl

/-- Single-layer duration `τ_j + (z_j - z_{j+1}) / ż_max`. -/
@[expose] noncomputable def MenuInstance.layerDuration (mi : MenuInstance m) (j : Fin mi.mDepths)
    (act : Fin (mi.gCard j) × Fin (mi.mCard j)) : ℝ :=
  mi.dwellMenu j act.2 + m.transitDuration (mi.z j.castSucc) (mi.z j.succ)

/-- Definitional equality for `MenuInstance.layerDuration`. -/
theorem MenuInstance.layerDuration_def (mi : MenuInstance m) (j : Fin mi.mDepths)
    (act : Fin (mi.gCard j) × Fin (mi.mCard j)) :
    mi.layerDuration j act =
      mi.dwellMenu j act.2 + m.transitDuration (mi.z j.castSucc) (mi.z j.succ) := rfl

/-- Single-layer hold-plus-transit running risk increment. -/
@[expose] noncomputable def MenuInstance.layerRunningRisk (mi : MenuInstance m) (j : Fin mi.mDepths)
    (act : Fin (mi.gCard j) × Fin (mi.mCard j)) (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  m.holdRunningRisk (mi.z j.castSucc) (mi.gasMenu j act.1) (mi.dwellMenu j act.2) P +
    m.transitRunningRisk (mi.z j.castSucc) (mi.z j.succ) (mi.transitGas j)
      (m.holdFlow (mi.z j.castSucc) (mi.gasMenu j act.1) (mi.dwellMenu j act.2) P)

/-- Definitional equality for `MenuInstance.layerRunningRisk`. -/
theorem MenuInstance.layerRunningRisk_def (mi : MenuInstance m) (j : Fin mi.mDepths)
    (act : Fin (mi.gCard j) × Fin (mi.mCard j)) (P : EuclideanSpace ℝ (Fin m.n)) :
    mi.layerRunningRisk j act P =
      m.holdRunningRisk (mi.z j.castSucc) (mi.gasMenu j act.1) (mi.dwellMenu j act.2) P +
        m.transitRunningRisk (mi.z j.castSucc) (mi.z j.succ) (mi.transitGas j)
          (m.holdFlow (mi.z j.castSucc) (mi.gasMenu j act.1) (mi.dwellMenu j act.2) P) := rfl

/-- Total duration of a finite-menu plan `π`. -/
@[expose] noncomputable def MenuInstance.planDuration (mi : MenuInstance m) (π : MenuPlan mi) : ℝ :=
  ∑ j : Fin mi.mDepths, mi.layerDuration j (π j)

/-- Definitional equality for `MenuInstance.planDuration`. -/
theorem MenuInstance.planDuration_def (mi : MenuInstance m) (π : MenuPlan mi) :
    mi.planDuration π = ∑ j : Fin mi.mDepths, mi.layerDuration j (π j) := rfl

/-- Exact tissue trajectory at depth index `k ≤ mi.mDepths` along finite-menu plan `π`. -/
@[expose] noncomputable def MenuInstance.planTissueSeq (mi : MenuInstance m) (π : MenuPlan mi) :
    ℕ → EuclideanSpace ℝ (Fin m.n) :=
  exactSeq (fun j P => mi.layerFlow j (π j) P) m.pInit

/-- Definitional equality for `MenuInstance.planTissueSeq`. -/
theorem MenuInstance.planTissueSeq_def (mi : MenuInstance m) (π : MenuPlan mi) :
    mi.planTissueSeq π = exactSeq (fun j P => mi.layerFlow j (π j) P) m.pInit := rfl

/-- Exact total continuous risk `R(π)` along finite-menu plan `π`. -/
@[expose] noncomputable def MenuInstance.planExactRisk (mi : MenuInstance m) (π : MenuPlan mi) :
    ℝ :=
  exactPathRisk (fun j P => mi.layerFlow j (π j) P)
    (fun j P => mi.layerRunningRisk j (π j) P) m.psi m.pInit

/-- Definitional equality for `MenuInstance.planExactRisk`. -/
theorem MenuInstance.planExactRisk_def (mi : MenuInstance m) (π : MenuPlan mi) :
    mi.planExactRisk π = exactPathRisk (fun j P => mi.layerFlow j (π j) P)
      (fun j P => mi.layerRunningRisk j (π j) P) m.psi m.pInit := rfl

/-- Scalarized objective `T(π) + λ R(π)` along finite-menu plan `π`. -/
@[expose] noncomputable def MenuInstance.planScalarCost (mi : MenuInstance m) (lam : ℝ)
    (π : MenuPlan mi) : ℝ :=
  mi.planDuration π + lam * mi.planExactRisk π

/-- Definitional equality for `MenuInstance.planScalarCost`. -/
theorem MenuInstance.planScalarCost_def (mi : MenuInstance m) (lam : ℝ) (π : MenuPlan mi) :
    mi.planScalarCost lam π = mi.planDuration π + lam * mi.planExactRisk π := rfl

/-- `MenuInstance.layerFlow` preserves `ODE.nonnegOrthant`. -/
theorem layerFlow_mem_nonnegOrthant (mi : MenuInstance m) (j : Fin mi.mDepths)
    (act : Fin (mi.gCard j) × Fin (mi.mCard j))
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    mi.layerFlow j act P ∈ ODE.nonnegOrthant (Fin m.n) :=
  m.transitFlow_mem_nonnegOrthant (mi.hz_range j.succ).1 (mi.hz_anti j) (mi.transitGas j)
    (m.holdFlow_mem_nonnegOrthant (mi.hz_range j.castSucc).1 (mi.gasMenu j act.1)
      (mi.hdwell_nonneg j act.2) hP)

/-- Componentwise monotonicity of `MenuInstance.layerFlow`. -/
theorem layerFlow_mono (mi : MenuInstance m) (j : Fin mi.mDepths)
    (act : Fin (mi.gCard j) × Fin (mi.mCard j))
    {P P' : EuclideanSpace ℝ (Fin m.n)} (hPP' : ∀ i, P i ≤ P' i) :
    ∀ i, mi.layerFlow j act P i ≤ mi.layerFlow j act P' i :=
  m.transitFlow_mono (mi.hz_anti j) (mi.transitGas j)
    (m.holdFlow_mono (mi.z j.castSucc) (mi.gasMenu j act.1) (mi.hdwell_nonneg j act.2) hPP')

/-- Componentwise monotonicity of `MenuInstance.layerRunningRisk`. -/
theorem layerRunningRisk_mono (mi : MenuInstance m) (j : Fin mi.mDepths)
    (act : Fin (mi.gCard j) × Fin (mi.mCard j))
    {P P' : EuclideanSpace ℝ (Fin m.n)} (hPP' : ∀ i, P i ≤ P' i) :
    mi.layerRunningRisk j act P ≤ mi.layerRunningRisk j act P' :=
  add_le_add (m.holdRunningRisk_mono (mi.hz_range j.castSucc).1 (mi.gasMenu j act.1)
      (mi.hdwell_nonneg j act.2) hPP')
    (m.transitRunningRisk_mono (mi.hz_range j.succ).1 (mi.hz_anti j) (mi.transitGas j)
      (m.holdFlow_mono (mi.z j.castSucc) (mi.gasMenu j act.1) (mi.hdwell_nonneg j act.2) hPP'))

end MenuAPI

/-- Upward tissue coordinate value of bin `k : Fin K` on `[0, pBar]`. -/
noncomputable def gridCoord (pBar : ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  pBar * ((k.1 + 1 : ℕ) : ℝ) / (K : ℝ)

/-- Tissue vector `gridPoint pBar K c` associated with cell `c : Fin n → Fin K`. -/
noncomputable def gridPoint {n : ℕ} (pBar : ℝ) (K : ℕ) (c : Fin n → Fin K) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => gridCoord pBar K (c i))

/-- Upward scalar cell projection `x ↦ min (K - 1) (⌈(x / pBar) * K⌉ - 1)`. -/
noncomputable def upwardCell (pBar : ℝ) (K : ℕ) (hK : 0 < K) (x : ℝ) : Fin K :=
  ⟨min (K - 1) (Nat.ceil (x / pBar * K) - 1),
    Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hK zero_lt_one)⟩

/-- Upward tissue grid projection `Q^↑ : ℝ^n → (Fin n → Fin K)`. -/
noncomputable def upwardGridProj {n : ℕ} (pBar : ℝ) (K : ℕ) (hK : 0 < K)
    (P : EuclideanSpace ℝ (Fin n)) : Fin n → Fin K :=
  fun i => upwardCell pBar K hK (P i)

/-- Every grid point lies in `ODE.boxCube (Fin n) 0 pBar`. -/
theorem gridPoint_mem_boxCube {n : ℕ} {pBar : ℝ} (hpBar : 0 < pBar) {K : ℕ} (hK : 0 < K)
    (c : Fin n → Fin K) : gridPoint pBar K c ∈ ODE.boxCube (Fin n) 0 pBar := by
  rw [ODE.mem_boxCube_iff]; intro i
  simp only [gridPoint, PiLp.toLp_apply, gridCoord]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine ⟨div_nonneg (mul_nonneg hpBar.le (Nat.cast_nonneg _)) hKpos.le, ?_⟩
  rw [div_le_iff₀ hKpos]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (c i).2) hpBar.le

/-- Upward grid rounding satisfies `x ≤ gridCoord pBar K (upwardCell pBar K hK x)`
for `x ≤ pBar`. -/
theorem le_gridCoord_upwardCell {pBar : ℝ} (hpBar : 0 < pBar) {K : ℕ} (hK : 0 < K) {x : ℝ}
    (hx : x ≤ pBar) : x ≤ gridCoord pBar K (upwardCell pBar K hK x) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  simp only [gridCoord, upwardCell]
  by_cases hx0 : x ≤ 0
  · exact hx0.trans (div_nonneg (mul_nonneg hpBar.le (Nat.cast_nonneg _)) hKpos.le)
  · push Not at hx0
    have hcp : 1 ≤ Nat.ceil (x / pBar * K) := Nat.ceil_pos.mpr (mul_pos (div_pos hx0 hpBar) hKpos)
    have hcl : Nat.ceil (x / pBar * K) ≤ K :=
      Nat.ceil_le.mpr (mul_le_of_le_one_left hKpos.le ((div_le_one hpBar).mpr hx))
    rw [min_eq_right (Nat.sub_le_sub_right hcl 1), Nat.sub_add_cancel hcp, le_div_iff₀ hKpos]
    calc x * K = pBar * (x / pBar * K) := by field_simp
      _ ≤ pBar * ↑⌈x / pBar * ↑K⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hpBar.le

private lemma tissueCoord_mem_Icc {k p0 t pBar : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hp0 : p0 ∈ Set.Icc 0 pBar) {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 t)
    (hq_rng : ∀ s ∈ Set.Icc 0 t, q s ∈ Set.Icc 0 pBar) :
    tissueCoord k p0 q t ∈ Set.Icc 0 pBar :=
  ⟨tissueCoord_nonneg ht hk hp0.1 ((ae_restrict_mem measurableSet_Icc).mono fun s hs =>
    (hq_rng s hs).1), by
    simpa [tissueCoord_const] using tissueCoord_mono ht hk hq intervalIntegrable_const hp0.2
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs => (hq_rng s hs).2)⟩

/-- Certified finite product-grid dynamic programming instance (`cor:product-grid-dp`). -/
structure ProductGridInstance {G : Type*} (m : DecompressionModel G) extends MenuInstance m where
  /-- Upper compartment tissue bound `pBar > 0` covering `[0, pBar]^n`. -/
  pBar : ℝ
  hpBar_pos : 0 < pBar
  hpInit_le : ∀ i, m.pInit i ≤ pBar
  hpBar_ge_inert : m.ambientPressure m.zMax - m.w ≤ pBar
  /-- Number of tissue bins `K > 0` per compartment. -/
  K : ℕ
  hK : 0 < K
  /-- Risk bin width `Δr > 0`. -/
  dr : ℝ
  hdr : 0 < dr
  /-- Upper risk range `R_max ≥ 0`. -/
  rMax : ℝ
  hrMax : 0 ≤ rMax

section GridAPI

variable {G : Type*} {m : DecompressionModel G}

/-- Number of risk bins `N_r = ⌈R_max / Δr⌉ + 1`. -/
noncomputable def ProductGridInstance.Nr (pg : ProductGridInstance m) : ℕ :=
  Nat.ceil (pg.rMax / pg.dr) + 1

/-- Discrete product-grid state `(cell, riskBin)` in `(Fin m.n → Fin K) × Fin Nr`. -/
abbrev GridState (pg : ProductGridInstance m) := (Fin m.n → Fin pg.K) × Fin pg.Nr

/-- Upward tissue grid projection on `EuclideanSpace ℝ (Fin m.n)` at value level. -/
noncomputable def ProductGridInstance.upwardVec (pg : ProductGridInstance m)
    (P : EuclideanSpace ℝ (Fin m.n)) : EuclideanSpace ℝ (Fin m.n) :=
  gridPoint pg.pBar pg.K (upwardGridProj pg.pBar pg.K pg.hK P)

/-- Initial quantized tissue cell `Q_0^↑(P^0)`. -/
noncomputable def ProductGridInstance.initCell (pg : ProductGridInstance m) : Fin m.n → Fin pg.K :=
  upwardGridProj pg.pBar pg.K pg.hK m.pInit

/-- Hold step discrete transition `(c, act) ↦ (c', db_hold, τ)`. -/
noncomputable def ProductGridInstance.holdCellStep (pg : ProductGridInstance m)
    (j : Fin pg.mDepths) (c : Fin m.n → Fin pg.K)
    (act : Fin (pg.gCard j) × Fin (pg.mCard j)) : (Fin m.n → Fin pg.K) × ℕ × ℝ :=
  let P := gridPoint pg.pBar pg.K c
  let P_hold := m.holdFlow (pg.z j.castSucc) (pg.gasMenu j act.1) (pg.dwellMenu j act.2) P
  let r_hold := m.holdRunningRisk (pg.z j.castSucc) (pg.gasMenu j act.1) (pg.dwellMenu j act.2) P
  (upwardGridProj pg.pBar pg.K pg.hK P_hold, Nat.ceil (r_hold / pg.dr), pg.dwellMenu j act.2)

/-- Ascent step discrete transition `c' ↦ (c'', db_asc, Δt_asc)`. -/
noncomputable def ProductGridInstance.ascentCellStep (pg : ProductGridInstance m)
    (j : Fin pg.mDepths) (c' : Fin m.n → Fin pg.K) : (Fin m.n → Fin pg.K) × ℕ × ℝ :=
  let P' := gridPoint pg.pBar pg.K c'
  let P_next := m.transitFlow (pg.z j.castSucc) (pg.z j.succ) (pg.transitGas j) P'
  let r_asc := m.transitRunningRisk (pg.z j.castSucc) (pg.z j.succ) (pg.transitGas j) P'
  (upwardGridProj pg.pBar pg.K pg.hK P_next, Nat.ceil (r_asc / pg.dr),
    m.transitDuration (pg.z j.castSucc) (pg.z j.succ))

/-- Hold transition destination `some (c', b + db)` if within `N_r` bins. -/
noncomputable def ProductGridInstance.holdDst (pg : ProductGridInstance m) (j : Fin pg.mDepths)
    (p : GridState pg × Fin (pg.gCard j) × Fin (pg.mCard j)) : Option (GridState pg) :=
  let step := pg.holdCellStep j p.1.1 p.2
  if h : p.1.2.1 + step.2.1 < pg.Nr then some (step.1, ⟨p.1.2.1 + step.2.1, h⟩) else none

/-- Ascent transition destination `some (c'', b' + db)` if within `N_r` bins. -/
noncomputable def ProductGridInstance.ascentDst (pg : ProductGridInstance m) (j : Fin pg.mDepths)
    (s : GridState pg) : Option (GridState pg) :=
  let step := pg.ascentCellStep j s.1
  if h : s.2.1 + step.2.1 < pg.Nr then some (step.1, ⟨s.2.1 + step.2.1, h⟩) else none

/-- Forward layered Bellman DP table `productGridDP pg k s`. -/
noncomputable def productGridDP (pg : ProductGridInstance m) : ℕ → GridState pg → WithTop ℝ
  | 0 => fun s => if s = (pg.initCell, ⟨0, Nat.succ_pos _⟩) then ((0 : ℝ) : WithTop ℝ) else ⊤
  | k + 1 =>
      if h : k < pg.mDepths then
        let j : Fin pg.mDepths := ⟨k, h⟩
        let prev := productGridDP pg k
        let post (smid : GridState pg) : WithTop ℝ :=
          Finset.univ.inf fun p : GridState pg × Fin (pg.gCard j) × Fin (pg.mCard j) =>
            if pg.holdDst j p = some smid then prev p.1 + (pg.dwellMenu j p.2.2 : WithTop ℝ) else ⊤
        fun s => Finset.univ.inf fun smid : GridState pg =>
          if pg.ascentDst j smid = some s then
            post smid + (m.transitDuration (pg.z j.castSucc) (pg.z j.succ) : WithTop ℝ)
          else ⊤
      else productGridDP pg k

/-- Total transition work `productGridWork` of `productGridDP`: `G_j * M_j + 1` relaxations per
`(c, b)` state at layer `j`. -/
noncomputable def productGridWork (pg : ProductGridInstance m) : ℕ :=
  ∑ j : Fin pg.mDepths, (Fintype.card (GridState pg × Fin (pg.gCard j) × Fin (pg.mCard j)) +
    Fintype.card (GridState pg))

/-- **Exact transition work bound (`cor:product-grid-dp`)**:
`productGridWork pg = (∑ j, (G_j * M_j + 1)) * (N_r * K^n)`. -/
theorem productGridWork_eq (pg : ProductGridInstance m) :
    productGridWork pg = (∑ j : Fin pg.mDepths, (pg.gCard j * pg.mCard j + 1)) *
      (pg.Nr * pg.K ^ m.n) := by
  have hK : (∏ _i : Fin m.n, pg.K) = pg.K ^ m.n := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [productGridWork, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    hK, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Discretized state trace `(cell_k, bin_k)` of plan `π`. -/
noncomputable def ProductGridInstance.planGridTrace (pg : ProductGridInstance m)
    (π : MenuPlan pg.toMenuInstance) : ℕ → (Fin m.n → Fin pg.K) × ℕ
  | 0 => (pg.initCell, 0)
  | k + 1 =>
      if h : k < pg.mDepths then
        let st := pg.planGridTrace π k
        let hstep := pg.holdCellStep ⟨k, h⟩ st.1 (π ⟨k, h⟩)
        let astep := pg.ascentCellStep ⟨k, h⟩ hstep.1
        (astep.1, st.2 + hstep.2.1 + astep.2.1)
      else pg.planGridTrace π k

/-- Discretized rounded total risk `R_hat(π)` including `U_{Δr}(Ψ(P_hat_m))`. -/
noncomputable def ProductGridInstance.planRoundedRisk (pg : ProductGridInstance m)
    (π : MenuPlan pg.toMenuInstance) : ℝ :=
  ((pg.planGridTrace π pg.mDepths).2 : ℝ) * pg.dr +
    upwardRiskBin pg.dr (m.psi (gridPoint pg.pBar pg.K (pg.planGridTrace π pg.mDepths).1))

/-- Minimum elapsed time computed by `productGridDP` over terminal states satisfying `R_hat ≤ ρ`. -/
noncomputable def productGridMinTime (pg : ProductGridInstance m) (rho : ℝ) : WithTop ℝ :=
  Finset.univ.inf fun s : GridState pg =>
    if ((s.2.1 : ℝ) * pg.dr + upwardRiskBin pg.dr (m.psi (gridPoint pg.pBar pg.K s.1)) ≤ rho)
    then productGridDP pg pg.mDepths s else ⊤

/-- **Exact Bellman optimality (`cor:product-grid-dp`, part 1)**: `productGridDP pg k s` equals
the minimum prefix duration among discretized plans reaching `s` with cumulative bin `< N_r`. -/
theorem productGridDP_exact (pg : ProductGridInstance m) (k : ℕ) (hk : k ≤ pg.mDepths) :
    (∀ (π : MenuPlan pg.toMenuInstance) (hbin : (pg.planGridTrace π k).2 < pg.Nr),
      productGridDP pg k ((pg.planGridTrace π k).1, ⟨(pg.planGridTrace π k).2, hbin⟩) ≤
        ((∑ j : Fin pg.mDepths, if j.1 < k then pg.layerDuration j (π j) else 0) : ℝ)) ∧
    (∀ (s : GridState pg) (t : ℝ), productGridDP pg k s = (t : WithTop ℝ) →
      ∃ π : MenuPlan pg.toMenuInstance, (pg.planGridTrace π k).2 < pg.Nr ∧
        (pg.planGridTrace π k).1 = s.1 ∧ (pg.planGridTrace π k).2 = s.2.1 ∧
        (∑ j : Fin pg.mDepths, if j.1 < k then pg.layerDuration j (π j) else 0) = t) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => by simp only [ProductGridInstance.planGridTrace, productGridDP,
      Nat.not_lt_zero, ite_false, Finset.sum_const_zero, ite_true, le_rfl], fun s t ht => ?_⟩
    simp only [productGridDP] at ht
    by_cases hs : s = (pg.initCell, ⟨0, Nat.succ_pos _⟩)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hs h)] at ht
      obtain ⟨hc, hb⟩ := Prod.mk.inj hs
      refine ⟨fun j => (⟨0, pg.hgCard j⟩, ⟨0, pg.hmCard j⟩),
        by simp [ProductGridInstance.planGridTrace, ProductGridInstance.Nr], hc.symm,
        by simpa [ProductGridInstance.planGridTrace] using congrArg Fin.val hb.symm,
        by simpa using WithTop.coe_injective ht⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hs)] at ht; exact absurd ht (by simp)
  | succ k ih =>
    have hk_lt : k < pg.mDepths := hk
    obtain ⟨ih_le, ih_att⟩ := ih hk_lt.le
    set j0 : Fin pg.mDepths := ⟨k, hk_lt⟩; set prev := productGridDP pg k
    let post (smid : GridState pg) : WithTop ℝ :=
      Finset.univ.inf fun p : GridState pg × Fin (pg.gCard j0) × Fin (pg.mCard j0) =>
        if pg.holdDst j0 p = some smid then prev p.1 + (pg.dwellMenu j0 p.2.2 : WithTop ℝ) else ⊤
    have hdp_eq : ∀ s, productGridDP pg (k + 1) s = Finset.univ.inf fun smid : GridState pg =>
        if pg.ascentDst j0 smid = some s then
          post smid + (m.transitDuration (pg.z j0.castSucc) (pg.z j0.succ) : WithTop ℝ)
        else ⊤ := fun s => by dsimp only [productGridDP]; split_ifs; rfl
    refine ⟨fun π hbin => ?_, fun s t ht => ?_⟩
    · set st := pg.planGridTrace π k; set hstep := pg.holdCellStep j0 st.1 (π j0)
      set astep := pg.ascentCellStep j0 hstep.1
      have htrace : pg.planGridTrace π (k + 1) = (astep.1, st.2 + hstep.2.1 + astep.2.1) := by
        dsimp only [ProductGridInstance.planGridTrace]; split_ifs; rfl
      have hbin_fin : st.2 + hstep.2.1 + astep.2.1 < pg.Nr := by simpa [htrace] using hbin
      have hbin_mid : st.2 + hstep.2.1 < pg.Nr := by omega
      have hbin_k : st.2 < pg.Nr := by omega
      let s0 : GridState pg := (st.1, ⟨st.2, hbin_k⟩)
      let smid : GridState pg := (hstep.1, ⟨st.2 + hstep.2.1, hbin_mid⟩)
      let sfin : GridState pg := (astep.1, ⟨st.2 + hstep.2.1 + astep.2.1, hbin_fin⟩)
      have hdst_hold : pg.holdDst j0 (s0, π j0) = some smid := by
        dsimp only [ProductGridInstance.holdDst]; split_ifs with h
        · rfl
        · exact absurd hbin_mid h
      have hdst_asc : pg.ascentDst j0 smid = some sfin := by
        dsimp only [ProductGridInstance.ascentDst]; split_ifs with h
        · rfl
        · exact absurd hbin_fin h
      have hpost_le : post smid ≤ prev s0 + (pg.dwellMenu j0 (π j0).2 : WithTop ℝ) :=
        (Finset.inf_le (Finset.mem_univ (s0, π j0))).trans_eq
          (by simp only [hdst_hold, ite_true])
      have hdp_le : productGridDP pg (k + 1) sfin ≤
          post smid + (m.transitDuration (pg.z j0.castSucc) (pg.z j0.succ) : WithTop ℝ) := by
        rw [hdp_eq]
        exact (Finset.inf_le (Finset.mem_univ smid)).trans_eq (by simp only [hdst_asc, ite_true])
      have hsfin_eq : ((pg.planGridTrace π (k + 1)).1,
          (⟨(pg.planGridTrace π (k + 1)).2, hbin⟩ : Fin pg.Nr)) = sfin := by
        ext <;> simp [htrace, sfin]
      rw [hsfin_eq, sum_lt_succ _ hk_lt, MenuInstance.layerDuration,
        WithTop.coe_add, WithTop.coe_add]
      exact (hdp_le.trans (add_le_add_left hpost_le _)).trans (by
        rw [add_assoc]; exact add_le_add_left (ih_le π hbin_k) _)
    · rw [hdp_eq] at ht
      have hne_g : (Finset.univ : Finset (GridState pg)).Nonempty :=
        ⟨(pg.initCell, ⟨0, Nat.succ_pos _⟩), Finset.mem_univ _⟩
      obtain ⟨smid, -, hsmid⟩ := Finset.exists_mem_eq_inf _ hne_g fun smid =>
        if pg.ascentDst j0 smid = some s then
          post smid + (m.transitDuration (pg.z j0.castSucc) (pg.z j0.succ) : WithTop ℝ) else ⊤
      rw [hsmid] at ht
      by_cases hdst_asc : pg.ascentDst j0 smid = some s
      · rw [ite_eq_left_iff.mpr (fun h => absurd hdst_asc h)] at ht
        cases hpm : post smid with
        | top => simp [hpm] at ht
        | coe tMid =>
          have hne_p : (Finset.univ :
              Finset (GridState pg × Fin (pg.gCard j0) × Fin (pg.mCard j0))).Nonempty :=
            ⟨((pg.initCell, ⟨0, Nat.succ_pos _⟩), ⟨0, pg.hgCard j0⟩, ⟨0, pg.hmCard j0⟩),
              Finset.mem_univ _⟩
          obtain ⟨⟨s0, act⟩, -, hp_eq⟩ := Finset.exists_mem_eq_inf _ hne_p fun p =>
            if pg.holdDst j0 p = some smid then
              prev p.1 + (pg.dwellMenu j0 p.2.2 : WithTop ℝ) else ⊤
          have hpm2 : (if pg.holdDst j0 (s0, act) = some smid then
              prev s0 + (pg.dwellMenu j0 act.2 : WithTop ℝ) else ⊤) = (tMid : WithTop ℝ) :=
            hp_eq.symm.trans hpm
          by_cases hdst_hold : pg.holdDst j0 (s0, act) = some smid
          · rw [ite_eq_left_iff.mpr (fun h => absurd hdst_hold h)] at hpm2
            cases hp0 : prev s0 with
            | top => simp [hp0] at hpm2
            | coe t0 =>
              obtain ⟨π₀, hbin₀, hc₀, hb₀, hsum₀⟩ := ih_att s0 t0 hp0
              let π : MenuPlan pg.toMenuInstance := fun j =>
                if hj : j = j0 then hj ▸ act else π₀ j
              have htr_k : ∀ r ≤ k, pg.planGridTrace π r = pg.planGridTrace π₀ r := by
                intro r hr; induction r with
                | zero => rfl
                | succ r ih' =>
                  have hr_lt : r < pg.mDepths := Nat.lt_trans hr hk_lt
                  have hne : (⟨r, hr_lt⟩ : Fin pg.mDepths) ≠ j0 := fun h => by
                    have := congrArg Fin.val h; dsimp [j0] at this; omega
                  simp only [ProductGridInstance.planGridTrace, hr_lt, dite_true,
                    ih' (Nat.le_of_lt hr), π, dite_eq_right_of_eq_false (eq_false hne)]
              dsimp only [ProductGridInstance.holdDst] at hdst_hold
              split_ifs at hdst_hold with hbm
              dsimp only [ProductGridInstance.ascentDst] at hdst_asc
              split_ifs at hdst_asc with hba
              obtain ⟨rfl⟩ := Option.some.inj hdst_hold; obtain ⟨rfl⟩ := Option.some.inj hdst_asc
              have hpi_j0 : π j0 = act := by simp [π]
              have htr_succ : pg.planGridTrace π (k + 1) =
                  ((pg.ascentCellStep j0 (pg.holdCellStep j0 s0.1 act).1).1,
                    s0.2.1 + (pg.holdCellStep j0 s0.1 act).2.1 +
                      (pg.ascentCellStep j0 (pg.holdCellStep j0 s0.1 act).1).2.1) := by
                simp only [ProductGridInstance.planGridTrace, hk_lt, dite_true, htr_k k le_rfl,
                  hc₀, hb₀]
                rw [hpi_j0]
              refine ⟨π, by rw [htr_succ]; exact hba, by rw [htr_succ], by rw [htr_succ], ?_⟩
              rw [sum_lt_succ _ hk_lt]
              have hsum_k :
                  (∑ j : Fin pg.mDepths, if j.1 < k then pg.layerDuration j (π j) else 0) = t0 := by
                rw [← hsum₀]; refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs with hjk
                · have hne : j ≠ j0 := fun h => by subst h; simp [j0] at hjk
                  simp [π, hne]
                · rfl
              have he1 : t0 + pg.dwellMenu j0 act.2 = tMid :=
                WithTop.coe_injective (by simpa [hp0, WithTop.coe_add] using hpm2)
              have he2 : tMid + m.transitDuration (pg.z j0.castSucc) (pg.z j0.succ) = t :=
                WithTop.coe_injective (by simpa [hpm, WithTop.coe_add] using ht)
              rw [MenuInstance.layerDuration, hpi_j0]; linarith
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hdst_hold)] at hpm2
            exact absurd hpm2 (by simp)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hdst_asc)] at ht; exact absurd ht (by simp)

private lemma boxCube_invariant_hold (pg : ProductGridInstance m) (j : Fin pg.mDepths)
    (act : Fin (pg.gCard j) × Fin (pg.mCard j))
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 pg.pBar) :
    m.holdFlow (pg.z j.castSucc) (pg.gasMenu j act.1) (pg.dwellMenu j act.2) P ∈
      ODE.boxCube (Fin m.n) 0 pg.pBar := by
  rw [ODE.mem_boxCube_iff] at hP ⊢; intro i
  exact tissueCoord_mem_Icc (pg.hdwell_nonneg j act.2) (m.rateConst_pos i).le (hP i)
    intervalIntegrable_const fun _ _ => ⟨m.inspiredInert_nonneg _ (pg.hz_range j.castSucc).1,
      (m.inspiredInert_le (pg.hz_range j.castSucc).1 (pg.hz_range j.castSucc).2).trans
        pg.hpBar_ge_inert⟩

private lemma boxCube_invariant_transit (pg : ProductGridInstance m) (j : Fin pg.mDepths)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 pg.pBar) :
    m.transitFlow (pg.z j.castSucc) (pg.z j.succ) (pg.transitGas j) P ∈
      ODE.boxCube (Fin m.n) 0 pg.pBar := by
  rw [ODE.mem_boxCube_iff] at hP ⊢; intro i
  refine tissueCoord_mem_Icc (div_nonneg (sub_nonneg.mpr (pg.hz_anti j)) m.hzDotMax.le)
    (m.rateConst_pos i).le (hP i)
    ((continuous_transitInert m (pg.transitGas j) (pg.z j.castSucc)).intervalIntegrable _ _)
    fun s hs => ?_
  have hs1 : m.zDotMax * s ≤ pg.z j.castSucc - pg.z j.succ := (le_div_iff₀' m.hzDotMax).mp hs.2
  have hz_s : pg.z j.castSucc - m.zDotMax * s ∈ Set.Icc 0 m.zMax :=
    ⟨by linarith [(pg.hz_range j.succ).1], by
      linarith [(pg.hz_range j.castSucc).2, mul_nonneg m.hzDotMax.le hs.1]⟩
  exact ⟨m.inspiredInert_nonneg _ hz_s.1,
    (m.inspiredInert_le hz_s.1 hz_s.2).trans pg.hpBar_ge_inert⟩

private lemma natCeil_mul_eq_upwardRiskBin {dr x : ℝ} (hdr : 0 < dr) (hx : 0 ≤ x) :
    (Nat.ceil (x / dr) : ℝ) * dr = upwardRiskBin dr x := by
  have hy : 0 ≤ x / dr := div_nonneg hx hdr.le
  have hceil : Int.ceil (x / dr) = (Nat.ceil (x / dr) : ℤ) :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [Nat.ceil_lt_add_one hy],
      by exact_mod_cast Nat.le_ceil (x / dr)⟩
  rw [upwardRiskBin_def, mul_comm]; congr 1; exact_mod_cast hceil.symm

private lemma sum_double_fin {M : ℕ} (f : Fin (2 * M) → ℝ) :
    ∑ idx : Fin (2 * M), f idx =
      ∑ j : Fin M, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  let e : Fin (2 * M) ≃ Fin M × Fin 2 :=
    { toFun := fun idx => (⟨idx.1 / 2, Nat.div_lt_of_lt_mul idx.2⟩, ⟨idx.1 % 2, by omega⟩)
      invFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
      left_inv := by rintro ⟨i, hi⟩; exact Fin.ext (show 2 * (i / 2) + i % 2 = i by omega)
      right_inv := by
        rintro ⟨⟨a, ha⟩, b⟩
        fin_cases b
        · exact Prod.ext (Fin.ext (show (2 * a + 0) / 2 = a by omega))
            (Fin.ext (show (2 * a + 0) % 2 = 0 by omega))
        · exact Prod.ext (Fin.ext (show (2 * a + 1) / 2 = a by omega))
            (Fin.ext (show (2 * a + 1) % 2 = 1 by omega)) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => by simp [Fin.sum_univ_two, e]

private noncomputable def pgF2 (pg : ProductGridInstance m) (π : MenuPlan pg.toMenuInstance)
    (idx : Fin (2 * pg.mDepths)) (P : EuclideanSpace ℝ (Fin m.n)) : EuclideanSpace ℝ (Fin m.n) :=
  let j : Fin pg.mDepths := ⟨idx.1 / 2, Nat.div_lt_of_lt_mul idx.2⟩
  if idx.1 % 2 = 0 then
    m.holdFlow (pg.z j.castSucc) (pg.gasMenu j (π j).1) (pg.dwellMenu j (π j).2) P
  else m.transitFlow (pg.z j.castSucc) (pg.z j.succ) (pg.transitGas j) P

private noncomputable def pgR2 (pg : ProductGridInstance m) (π : MenuPlan pg.toMenuInstance)
    (idx : Fin (2 * pg.mDepths)) (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  let j : Fin pg.mDepths := ⟨idx.1 / 2, Nat.div_lt_of_lt_mul idx.2⟩
  if idx.1 % 2 = 0 then
    m.holdRunningRisk (pg.z j.castSucc) (pg.gasMenu j (π j).1) (pg.dwellMenu j (π j).2) P
  else m.transitRunningRisk (pg.z j.castSucc) (pg.z j.succ) (pg.transitGas j) P

private lemma pgF2_even (pg : ProductGridInstance m) (π : MenuPlan pg.toMenuInstance)
    {k : ℕ} (hk : k < pg.mDepths) (P : EuclideanSpace ℝ (Fin m.n)) :
    pgF2 pg π ⟨2 * k, by omega⟩ P = m.holdFlow (pg.z (⟨k, hk⟩ : Fin pg.mDepths).castSucc)
      (pg.gasMenu ⟨k, hk⟩ (π ⟨k, hk⟩).1) (pg.dwellMenu ⟨k, hk⟩ (π ⟨k, hk⟩).2) P := by
  have he : (⟨2 * k / 2, Nat.div_lt_of_lt_mul (by omega : 2 * k < 2 * pg.mDepths)⟩ :
      Fin pg.mDepths) = ⟨k, hk⟩ := Fin.ext (show 2 * k / 2 = k by omega)
  dsimp only [pgF2]; split_ifs with h
  · rw [he]
  · exfalso; exact h (by omega)

private lemma pgF2_odd (pg : ProductGridInstance m) (π : MenuPlan pg.toMenuInstance)
    {k : ℕ} (hk : k < pg.mDepths) (P : EuclideanSpace ℝ (Fin m.n)) :
    pgF2 pg π ⟨2 * k + 1, by omega⟩ P = m.transitFlow (pg.z (⟨k, hk⟩ : Fin pg.mDepths).castSucc)
      (pg.z (⟨k, hk⟩ : Fin pg.mDepths).succ) (pg.transitGas ⟨k, hk⟩) P := by
  have he : (⟨(2 * k + 1) / 2, Nat.div_lt_of_lt_mul (by omega : 2 * k + 1 < 2 * pg.mDepths)⟩ :
      Fin pg.mDepths) = ⟨k, hk⟩ := Fin.ext (show (2 * k + 1) / 2 = k by omega)
  dsimp only [pgF2]; split_ifs with h
  · exfalso; omega
  · rw [he]

private lemma pgR2_even (pg : ProductGridInstance m) (π : MenuPlan pg.toMenuInstance)
    {k : ℕ} (hk : k < pg.mDepths) (P : EuclideanSpace ℝ (Fin m.n)) :
    pgR2 pg π ⟨2 * k, by omega⟩ P = m.holdRunningRisk (pg.z (⟨k, hk⟩ : Fin pg.mDepths).castSucc)
      (pg.gasMenu ⟨k, hk⟩ (π ⟨k, hk⟩).1) (pg.dwellMenu ⟨k, hk⟩ (π ⟨k, hk⟩).2) P := by
  have he : (⟨2 * k / 2, Nat.div_lt_of_lt_mul (by omega : 2 * k < 2 * pg.mDepths)⟩ :
      Fin pg.mDepths) = ⟨k, hk⟩ := Fin.ext (show 2 * k / 2 = k by omega)
  dsimp only [pgR2]; split_ifs with h
  · rw [he]
  · exfalso; exact h (by omega)

private lemma pgR2_odd (pg : ProductGridInstance m) (π : MenuPlan pg.toMenuInstance)
    {k : ℕ} (hk : k < pg.mDepths) (P : EuclideanSpace ℝ (Fin m.n)) :
    pgR2 pg π ⟨2 * k + 1, by omega⟩ P =
      m.transitRunningRisk (pg.z (⟨k, hk⟩ : Fin pg.mDepths).castSucc)
        (pg.z (⟨k, hk⟩ : Fin pg.mDepths).succ) (pg.transitGas ⟨k, hk⟩) P := by
  have he : (⟨(2 * k + 1) / 2, Nat.div_lt_of_lt_mul (by omega : 2 * k + 1 < 2 * pg.mDepths)⟩ :
      Fin pg.mDepths) = ⟨k, hk⟩ := Fin.ext (show (2 * k + 1) / 2 = k by omega)
  dsimp only [pgR2]; split_ifs with h
  · exfalso; omega
  · rw [he]

/-- **Certified cap soundness (`cor:product-grid-dp`, part 2)**: every discretized plan
accepted under `R_hat(π) ≤ ρ` (for `ρ ≤ R_max`) satisfies `productGridMinTime pg ρ ≤ T(π)` and
exact continuous risk `R_exact(π) ≤ ρ` via `cap_enclosure_certificate`. -/
theorem productGrid_cap_certified (pg : ProductGridInstance m) (π : MenuPlan pg.toMenuInstance)
    {rho : ℝ} (_hrho : rho ≤ pg.rMax) (haccept : pg.planRoundedRisk π ≤ rho) :
    productGridMinTime pg rho ≤ (pg.planDuration π : WithTop ℝ) ∧ pg.planExactRisk π ≤ rho := by
  have hpsi_nn : 0 ≤ upwardRiskBin pg.dr
      (m.psi (gridPoint pg.pBar pg.K (pg.planGridTrace π pg.mDepths).1)) :=
    upwardRiskBin_nonneg pg.hdr (m.hpsi_nonneg _ fun i =>
      (ODE.mem_boxCube_iff.mp (gridPoint_mem_boxCube pg.hpBar_pos pg.hK _) i).1)
  have hbin_lt_Nr : (pg.planGridTrace π pg.mDepths).2 < pg.Nr := by
    have hbr : ((pg.planGridTrace π pg.mDepths).2 : ℝ) * pg.dr ≤ pg.rMax := by
      dsimp only [ProductGridInstance.planRoundedRisk] at haccept; linarith
    exact Nat.lt_succ_of_le (Nat.cast_le.mp (((le_div_iff₀ pg.hdr).mpr hbr).trans (Nat.le_ceil _)))
  have hmin_le : productGridMinTime pg rho ≤ (pg.planDuration π : WithTop ℝ) := by
    let s : GridState pg := ((pg.planGridTrace π pg.mDepths).1, ⟨_, hbin_lt_Nr⟩)
    have h1 : productGridMinTime pg rho ≤ productGridDP pg pg.mDepths s := by
      dsimp only [productGridMinTime]
      exact (Finset.inf_le (Finset.mem_univ s)).trans_eq
        (ite_eq_left_iff.mpr fun h => absurd haccept h)
    have hsum : (∑ j : Fin pg.mDepths, if j.1 < pg.mDepths then pg.layerDuration j (π j) else 0) =
        pg.planDuration π :=
      Finset.sum_congr rfl fun j _ => ite_eq_left_iff.mpr fun h => absurd j.2 h
    exact h1.trans (hsum ▸ (productGridDP_exact pg pg.mDepths le_rfl).1 π hbin_lt_Nr)
  refine ⟨hmin_le, ?_⟩
  let Q2 : Fin (2 * pg.mDepths + 1) → EuclideanSpace ℝ (Fin m.n) → EuclideanSpace ℝ (Fin m.n) :=
    fun _ => pg.upwardVec
  have hcert := cap_enclosure_certificate pg.hdr (ODE.boxCube (Fin m.n) 0 pg.pBar) (pgF2 pg π)
    (pgR2 pg π) m.psi Q2 m.pInit
    (ODE.mem_boxCube_iff.mpr fun i => ⟨m.hpInit_nonneg i, pg.hpInit_le i⟩)
    (fun _ P hP i => le_gridCoord_upwardCell pg.hpBar_pos pg.hK
      ((ODE.mem_boxCube_iff.mp hP) i).2)
    (fun _ _ _ => gridPoint_mem_boxCube pg.hpBar_pos pg.hK _)
    (fun idx P hP => by
      dsimp only [pgF2]; split_ifs
      exacts [boxCube_invariant_hold pg _ (π _) hP, boxCube_invariant_transit pg _ hP])
    (fun idx P P' _ _ hle i => by
      dsimp only [pgF2]; split_ifs
      exacts [m.holdFlow_mono _ _ (pg.hdwell_nonneg _ _) hle i,
        m.transitFlow_mono (pg.hz_anti _) (pg.transitGas _) hle i])
    (fun idx P P' _ _ hle => by
      dsimp only [pgR2]; split_ifs
      exacts [m.holdRunningRisk_mono (pg.hz_range _).1 _ (pg.hdwell_nonneg _ _) hle,
        m.transitRunningRisk_mono (pg.hz_range _).1 (pg.hz_anti _) (pg.transitGas _) hle])
    (fun P P' hP _ hle => m.hpsi_mono P P' (fun i => (ODE.mem_boxCube_iff.mp hP i).1) hle)
  have hexact_eq : ∀ k ≤ pg.mDepths, exactSeq (fun j P => pg.layerFlow j (π j) P) m.pInit k =
      exactSeq (pgF2 pg π) m.pInit (2 * k) := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < pg.mDepths := hk
      rw [exactSeq_succ _ _ hk_lt, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
        exactSeq_succ (pgF2 pg π) _ (by omega), exactSeq_succ (pgF2 pg π) _ (by omega),
        ih hk_lt.le, pgF2_even pg π hk_lt, pgF2_odd pg π hk_lt]; rfl
  have henc_eq : ∀ k ≤ pg.mDepths, gridPoint pg.pBar pg.K (pg.planGridTrace π k).1 =
      enclosedSeq (pgF2 pg π) Q2 m.pInit (2 * k) := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < pg.mDepths := hk
      simp only [ProductGridInstance.planGridTrace, hk_lt, dite_true]
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
        enclosedSeq_succ (pgF2 pg π) Q2 _ (by omega),
        enclosedSeq_succ (pgF2 pg π) Q2 _ (by omega), ← ih hk_lt.le,
        pgF2_even pg π hk_lt, pgF2_odd pg π hk_lt]; rfl
  have hbin_eq : ∀ k ≤ pg.mDepths, ((pg.planGridTrace π k).2 : ℝ) * pg.dr =
      ∑ j : Fin pg.mDepths, if j.1 < k then
        upwardRiskBin pg.dr (pgR2 pg π ⟨2 * j.1, by omega⟩
          (enclosedSeq (pgF2 pg π) Q2 m.pInit (2 * j.1))) +
        upwardRiskBin pg.dr (pgR2 pg π ⟨2 * j.1 + 1, by omega⟩
          (enclosedSeq (pgF2 pg π) Q2 m.pInit (2 * j.1 + 1))) else 0 := by
    intro k hk; induction k with
    | zero => simp [ProductGridInstance.planGridTrace]
    | succ k ih =>
      have hk_lt : k < pg.mDepths := hk
      simp only [ProductGridInstance.planGridTrace, hk_lt, dite_true, Nat.cast_add, add_mul]
      rw [ih hk_lt.le, sum_lt_succ _ hk_lt]
      have hr0_nn : 0 ≤ pgR2 pg π ⟨2 * k, by omega⟩
          (enclosedSeq (pgF2 pg π) Q2 m.pInit (2 * k)) := by
        rw [pgR2_even pg π hk_lt]; exact intervalIntegral.integral_nonneg
          (pg.hdwell_nonneg _ _) fun _ _ => m.runningPenalty_nonneg _ _
      have hr1_nn : 0 ≤ pgR2 pg π ⟨2 * k + 1, by omega⟩
          (enclosedSeq (pgF2 pg π) Q2 m.pInit (2 * k + 1)) := by
        rw [pgR2_odd pg π hk_lt]; exact intervalIntegral.integral_nonneg
          (div_nonneg (sub_nonneg.mpr (pg.hz_anti _)) m.hzDotMax.le)
          fun _ _ => m.runningPenalty_nonneg _ _
      have hb0 : ((pg.holdCellStep ⟨k, hk_lt⟩ (pg.planGridTrace π k).1 (π ⟨k, hk_lt⟩)).2.1 : ℝ) *
          pg.dr = upwardRiskBin pg.dr (pgR2 pg π ⟨2 * k, by omega⟩
            (enclosedSeq (pgF2 pg π) Q2 m.pInit (2 * k))) := by
        rw [← natCeil_mul_eq_upwardRiskBin pg.hdr hr0_nn, pgR2_even pg π hk_lt,
          ← henc_eq k hk_lt.le]; rfl
      have hb1 : ((pg.ascentCellStep ⟨k, hk_lt⟩ (pg.holdCellStep ⟨k, hk_lt⟩
          (pg.planGridTrace π k).1 (π ⟨k, hk_lt⟩)).1).2.1 : ℝ) * pg.dr =
          upwardRiskBin pg.dr (pgR2 pg π ⟨2 * k + 1, by omega⟩
            (enclosedSeq (pgF2 pg π) Q2 m.pInit (2 * k + 1))) := by
        rw [← natCeil_mul_eq_upwardRiskBin pg.hdr hr1_nn,
          enclosedSeq_succ (pgF2 pg π) Q2 _ (by omega : 2 * k < 2 * pg.mDepths),
          pgR2_odd pg π hk_lt, pgF2_even pg π hk_lt, ← henc_eq k hk_lt.le]; rfl
      rw [hb0, hb1]; ring
  have hR_eq : pg.planExactRisk π = exactPathRisk (pgF2 pg π) (pgR2 pg π) m.psi m.pInit := by
    simp only [MenuInstance.planExactRisk, exactPathRisk_def, hexact_eq pg.mDepths le_rfl,
      sum_double_fin]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [exactSeq_succ (pgF2 pg π) _ (by omega), ← hexact_eq j.1 j.2.le, pgR2_even pg π j.2,
      pgR2_odd pg π j.2, pgF2_even pg π j.2]; rfl
  have hRhat_eq : pg.planRoundedRisk π =
      enclosedPathRisk pg.dr (pgF2 pg π) (pgR2 pg π) m.psi Q2 m.pInit := by
    simp only [ProductGridInstance.planRoundedRisk, enclosedPathRisk_def,
      henc_eq pg.mDepths le_rfl, hbin_eq pg.mDepths le_rfl, sum_double_fin]
    congr 1; exact Finset.sum_congr rfl fun j _ => ite_eq_left_iff.mpr (fun h => absurd j.2 h)
  rw [hR_eq]; exact hcert.2.2 rho (hRhat_eq ▸ haccept)

end GridAPI

end ProductGridDP

end Papers.arxiv_2510_17551
end

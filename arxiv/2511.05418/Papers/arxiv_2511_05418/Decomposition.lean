module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Simon Camal, Arthur Lett,
   Guillaume Bontron, Jalal Kazempour, Georges Kariniotakis, "A Scenario-Spatial Decomposition
   Approach With a Performance Guarantee for the Combined Bidding of Cascaded Hydropower and
   Renewables", arXiv:2511.05418, https://arxiv.org/abs/2511.05418v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05418.Model
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scenario-Spatial Consensus Decomposition of the CHPP-vRES Bidding Problem

Formalizes Section 2.3 of Santosuosso et al. (`arXiv:2511.05418v1`), reformulating the centralized
stochastic MILP bidding problem (Eq. `(19)`) as the scenario-spatial consensus problem (Eq. `(20)`)
over the global power balancing subproblem `\Xi`, local hydropower scheduling subproblems
`\Gamma_{n,\omega}`, duplicated coupling vectors `\boldsymbol{z}^{B,H}_{n,\omega}` and
`\boldsymbol{\bar{z}}^{B,H}_{n,\omega}`, dual multipliers `\boldsymbol{\lambda}_{n,\omega}`, and
the block-projection matrix `\mathbf{A}`.

## Main declarations

- `BalancingVar`, `HydroSubVar`, `GlobalCouplingVar`, `DualMultiplier`: decomposed primal and
  dual variables `\boldsymbol{z}^B`, `\boldsymbol{z}^H_{n,\omega}`, global copies, and
  `\boldsymbol{\lambda}_{n,\omega}`.
- `CascadeVPP.IsBalancingFeasible`, `CascadeVPP.IsHydroSubFeasible`,
  `CascadeVPP.IsDecomposedFeasible`, `CascadeVPP.decomposedOptVal`: feasible sets `\Xi`,
  `\Gamma_{n,\omega}`, consensus constraints, and infimal optimal value.
- `globalCouplingVec`, `localCopyVec`, `dualVec`, `blockMaskMatrix`: `6 |T|`-dimensional
  coupling vectors and the diagonal projection matrix `\mathbf{A}` with `5 |T|` unit diagonal
  entries and `|T|` zero diagonal entries.
- `CascadeVPP.toDecomposed`, `CascadeVPP.toCentralized`,
  `CascadeVPP.centralizedFeasible_nonempty_iff_decomposedFeasible_nonempty`,
  `CascadeVPP.centralizedOptVal_eq_decomposedOptVal`: exact objective-preserving equivalence
  between the centralized MILP (Eq. `(19)`) and the decomposed consensus problem (Eq. `(20)`).

## Source correspondence

- `bare_jrnl_new_sample4.tex:374–426` (Eqs. `(20)`–`(25)`, and definition of `\mathbf{A}` in
  Section 2.4).

## Formalization Notes

- At `n = 0`, `IsHydroSubFeasible` ignores the upstream discharge copies `(qTrTildeUp, qBrTildeUp)`
  in `localInflow`, and consensus enforces `qTrTildeUp = 0` and `qBrTildeUp = 0`.
-/

public section

namespace Papers.arxiv_2511_05418

open Matrix

section DecomposedVariables

/-- Decision variables `\boldsymbol{z}^B` of the VPP power balancing subproblem. -/
@[ext]
structure BalancingVar (N T Ω : ℕ) where
  /-- Energy offer `e_{ω,t}` (MWh). -/
  e : Fin Ω → Fin T → ℝ
  /-- Positive imbalance `\delta^{E↑}_{ω,t}` (MWh). -/
  deltaUp : Fin Ω → Fin T → ℝ
  /-- Negative imbalance `\delta^{E↓}_{ω,t}` (MWh). -/
  deltaDown : Fin Ω → Fin T → ℝ
  /-- Balancing subproblem's local copy `\bar{p}^H_{n,ω,t}` of hydropower output (MW). -/
  pHBar : Fin N → Fin Ω → Fin T → ℝ

/-- Decision variables `\boldsymbol{z}^H_{n,\omega}` of the local hydropower scheduling
subproblem for plant `n` and scenario `\omega`. -/
@[ext]
structure HydroSubVar (T segCount : ℕ) where
  /-- Barrage binary safety variable `b^{br}_{n,ω,t}`. -/
  bBr : Fin T → ℝ
  /-- Operational curve segment binary variable `b^{oc}_{n,ω,t,i}`. -/
  bOc : Fin T → Fin segCount → ℝ
  /-- Net hydraulic head `h_{n,ω,t}` (m). -/
  h : Fin T → ℝ
  /-- Forebay water level `z^{fbl}_{n,ω,t}` (m). -/
  zFbl : Fin T → ℝ
  /-- Local copy `\bar{q}^{tr}_{n,ω}` of plant `n`'s turbine outflow (m³/s). -/
  qTrBar : Fin T → ℝ
  /-- Local copy `\tilde{q}^{tr}_{n-1,ω}` of upstream plant `n-1`'s turbine outflow (m³/s). -/
  qTrTildeUp : Fin T → ℝ
  /-- Local copy `\bar{q}^{br}_{n,ω}` of plant `n`'s barrage outflow (m³/s). -/
  qBrBar : Fin T → ℝ
  /-- Local copy `\tilde{q}^{br}_{n-1,ω}` of upstream plant `n-1`'s barrage outflow (m³/s). -/
  qBrTildeUp : Fin T → ℝ
  /-- Local copy `\tilde{p}^H_{n,ω}` of plant `n`'s hydropower output (MW). -/
  pHTilde : Fin T → ℝ

/-- Global coupling variables `(\boldsymbol{q}^{tr}, \boldsymbol{q}^{br}, \boldsymbol{p}^H)`
linking the balancing and hydropower subproblems. -/
@[ext]
structure GlobalCouplingVar (N T Ω : ℕ) where
  /-- Global turbine outflow `q^{tr}_{n,ω,t}` (m³/s). -/
  qTr : Fin N → Fin Ω → Fin T → ℝ
  /-- Global barrage outflow `q^{br}_{n,ω,t}` (m³/s). -/
  qBr : Fin N → Fin Ω → Fin T → ℝ
  /-- Global hydropower output `p^H_{n,ω,t}` (MW). -/
  pH : Fin N → Fin Ω → Fin T → ℝ

/-- Consensus dual variables `\boldsymbol{\lambda}_{n,\omega}` for all `(n, ω)`. Here
`tildeTrUp n ω` represents `\tilde{\lambda}^{tr}_{n-1,ω}` (the dual multiplier on plant `n`'s
upstream turbine inflow copy) and `barTr n ω` represents `\bar{\lambda}^{tr}_{n,ω}` (the dual
multiplier on plant `n`'s own turbine outflow copy), and similarly for `tildeBrUp` and `barBr`. -/
@[ext]
structure DualMultiplier (N T Ω : ℕ) where
  /-- Upstream turbine inflow dual `\tilde{\lambda}^{tr}_{n-1,ω}` (zero at `n = 0`). -/
  tildeTrUp : Fin N → Fin Ω → Fin T → ℝ
  /-- Upstream barrage inflow dual `\tilde{\lambda}^{br}_{n-1,ω}` (zero at `n = 0`). -/
  tildeBrUp : Fin N → Fin Ω → Fin T → ℝ
  /-- Own turbine outflow dual `\bar{\lambda}^{tr}_{n,ω}` (zero at `n = N - 1`). -/
  barTr : Fin N → Fin Ω → Fin T → ℝ
  /-- Own barrage outflow dual `\bar{\lambda}^{br}_{n,ω}` (zero at `n = N - 1`). -/
  barBr : Fin N → Fin Ω → Fin T → ℝ
  /-- Local hydropower output dual `\tilde{\lambda}^p_{n,ω}` on `\Gamma_{n,ω}`. -/
  tildeP : Fin N → Fin Ω → Fin T → ℝ
  /-- Balancing hydropower output dual `\bar{\lambda}^p_{n,ω}` on `\Xi`. -/
  barP : Fin N → Fin Ω → Fin T → ℝ

end DecomposedVariables

section CouplingVectorsAndMask

/-- Global coupling vector `\boldsymbol{z}^{B,H}_{n,\omega} \in \mathbb{R}^{6|\boldsymbol{T}|}`
collecting global inflows, outflows, and power variables at `(n, ω)`. -/
def globalCouplingVec {N T Ω : ℕ} (zG : GlobalCouplingVar N T Ω) (n : Fin N) (ω : Fin Ω) :
    Fin 6 × Fin T → ℝ
  | (⟨0, _⟩, t) => if _hn : 0 < n.val then
      zG.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t else 0
  | (⟨1, _⟩, t) => if _hn : 0 < n.val then
      zG.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t else 0
  | (⟨2, _⟩, t) => zG.qTr n ω t
  | (⟨3, _⟩, t) => zG.qBr n ω t
  | (⟨4, _⟩, t) => zG.pH n ω t
  | (⟨5, _⟩, t) => zG.pH n ω t

lemma globalCouplingVec_def {N T Ω : ℕ} (zG : GlobalCouplingVar N T Ω) (n : Fin N) (ω : Fin Ω)
    (p : Fin 6 × Fin T) :
    globalCouplingVec zG n ω p =
      match p with
      | (⟨0, _⟩, t) => if _hn : 0 < n.val then
          zG.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t else 0
      | (⟨1, _⟩, t) => if _hn : 0 < n.val then
          zG.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t else 0
      | (⟨2, _⟩, t) => zG.qTr n ω t
      | (⟨3, _⟩, t) => zG.qBr n ω t
      | (⟨4, _⟩, t) => zG.pH n ω t
      | (⟨5, _⟩, t) => zG.pH n ω t := by
  rcases p with ⟨k, t⟩
  fin_cases k <;> rfl

/-- Local copy vector `\boldsymbol{\bar{z}}^{B,H}_{n,\omega} \in \mathbb{R}^{6|\boldsymbol{T}|}`
collecting the balancing and hydropower local copies at `(n, ω)`. -/
def localCopyVec {N T Ω : ℕ} {sOc : Fin N → ℕ} (zB : BalancingVar N T Ω)
    (n : Fin N) (zH : HydroSubVar T (sOc n)) (ω : Fin Ω) : Fin 6 × Fin T → ℝ
  | (⟨0, _⟩, t) => zH.qTrTildeUp t
  | (⟨1, _⟩, t) => zH.qBrTildeUp t
  | (⟨2, _⟩, t) => zH.qTrBar t
  | (⟨3, _⟩, t) => zH.qBrBar t
  | (⟨4, _⟩, t) => zH.pHTilde t
  | (⟨5, _⟩, t) => zB.pHBar n ω t

lemma localCopyVec_def {N T Ω : ℕ} {sOc : Fin N → ℕ} (zB : BalancingVar N T Ω)
    (n : Fin N) (zH : HydroSubVar T (sOc n)) (ω : Fin Ω) (p : Fin 6 × Fin T) :
    localCopyVec zB n zH ω p =
      match p with
      | (⟨0, _⟩, t) => zH.qTrTildeUp t
      | (⟨1, _⟩, t) => zH.qBrTildeUp t
      | (⟨2, _⟩, t) => zH.qTrBar t
      | (⟨3, _⟩, t) => zH.qBrBar t
      | (⟨4, _⟩, t) => zH.pHTilde t
      | (⟨5, _⟩, t) => zB.pHBar n ω t := by
  rcases p with ⟨k, t⟩
  fin_cases k <;> rfl

/-- Packed dual vector `\boldsymbol{\lambda}_{n,\omega} \in \mathbb{R}^{6|\boldsymbol{T}|}` at
`(n, ω)`. -/
def dualVec {N T Ω : ℕ} (lam : DualMultiplier N T Ω) (n : Fin N) (ω : Fin Ω) :
    Fin 6 × Fin T → ℝ
  | (⟨0, _⟩, t) => lam.tildeTrUp n ω t
  | (⟨1, _⟩, t) => lam.tildeBrUp n ω t
  | (⟨2, _⟩, t) => lam.barTr n ω t
  | (⟨3, _⟩, t) => lam.barBr n ω t
  | (⟨4, _⟩, t) => lam.tildeP n ω t
  | (⟨5, _⟩, t) => lam.barP n ω t

lemma dualVec_def {N T Ω : ℕ} (lam : DualMultiplier N T Ω) (n : Fin N) (ω : Fin Ω)
    (p : Fin 6 × Fin T) :
    dualVec lam n ω p =
      match p with
      | (⟨0, _⟩, t) => lam.tildeTrUp n ω t
      | (⟨1, _⟩, t) => lam.tildeBrUp n ω t
      | (⟨2, _⟩, t) => lam.barTr n ω t
      | (⟨3, _⟩, t) => lam.barBr n ω t
      | (⟨4, _⟩, t) => lam.tildeP n ω t
      | (⟨5, _⟩, t) => lam.barP n ω t := by
  rcases p with ⟨k, t⟩
  fin_cases k <;> rfl

/-- Diagonal projection matrix `\mathbf{A} \in \mathbb{R}^{6|\boldsymbol{T}| \times
6|\boldsymbol{T}|}` with a `5|\boldsymbol{T}| \times 5|\boldsymbol{T}|` identity top-left block
and zero on the final `|\boldsymbol{T}|` diagonal entries. -/
def blockMaskMatrix (T : ℕ) : Matrix (Fin 6 × Fin T) (Fin 6 × Fin T) ℝ :=
  Matrix.diagonal fun p ↦ if p.1.val < 5 then (1 : ℝ) else 0

lemma blockMaskMatrix_def (T : ℕ) :
    blockMaskMatrix T = Matrix.diagonal fun p ↦ if p.1.val < 5 then (1 : ℝ) else 0 := by rfl

lemma blockMaskMatrix_mulVec_apply {T : ℕ} (v : Fin 6 × Fin T → ℝ) (p : Fin 6 × Fin T) :
    (blockMaskMatrix T).mulVec v p = if p.1.val < 5 then v p else 0 := by
  simp only [blockMaskMatrix, Matrix.mulVec_diagonal]
  split_ifs <;> simp

private lemma sum_fin6 (f : Fin 6 → ℝ) :
    ∑ k : Fin 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have hu : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [hu]
  simp [Finset.sum_insert, add_assoc]

/-- Closed-form expansion of `(\mathbf{A} \boldsymbol{\lambda}_{n,\omega})^\top
\boldsymbol{z}^{B,H}_{n,\omega}` in terms of the global coupling variables. -/
theorem blockMaskMatrix_dualVec_dotProduct_global {N T Ω : ℕ} (lam : DualMultiplier N T Ω)
    (zG : GlobalCouplingVar N T Ω) (n : Fin N) (ω : Fin Ω) :
    ((blockMaskMatrix T).mulVec (dualVec lam n ω)) ⬝ᵥ globalCouplingVec zG n ω =
      ∑ t : Fin T,
        (lam.tildeP n ω t * zG.pH n ω t +
         (if _hn : 0 < n.val then
            lam.tildeTrUp n ω t *
              zG.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t +
            lam.tildeBrUp n ω t *
              zG.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t
          else 0) +
         lam.barTr n ω t * zG.qTr n ω t +
         lam.barBr n ω t * zG.qBr n ω t) := by
  cases lam; cases zG
  rw [dotProduct, Fintype.sum_prod_type, sum_fin6]
  simp only [blockMaskMatrix_mulVec_apply, dualVec, globalCouplingVec]
  have h0 : (0 : Fin 6).val < 5 := by decide
  have h1 : (1 : Fin 6).val < 5 := by decide
  have h2 : (2 : Fin 6).val < 5 := by decide
  have h3 : (3 : Fin 6).val < 5 := by decide
  have h4 : (4 : Fin 6).val < 5 := by decide
  have h5 : ¬ ((5 : Fin 6).val < 5) := by decide
  simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> ring

/-- Closed-form expansion of `(\mathbf{A} \boldsymbol{\lambda}_{n,\omega})^\top
\boldsymbol{\bar{z}}^{B,H}_{n,\omega}` in terms of the local hydropower variables `zH` (independent
of `zB`). -/
theorem blockMaskMatrix_dualVec_dotProduct_local {N T Ω : ℕ} {sOc : Fin N → ℕ}
    (lam : DualMultiplier N T Ω) (zB : BalancingVar N T Ω) (n : Fin N)
    (zH : HydroSubVar T (sOc n)) (ω : Fin Ω) :
    ((blockMaskMatrix T).mulVec (dualVec lam n ω)) ⬝ᵥ localCopyVec zB n zH ω =
      ∑ t : Fin T,
        (lam.tildeP n ω t * zH.pHTilde t +
         lam.tildeTrUp n ω t * zH.qTrTildeUp t +
         lam.tildeBrUp n ω t * zH.qBrTildeUp t +
         lam.barTr n ω t * zH.qTrBar t +
         lam.barBr n ω t * zH.qBrBar t) := by
  cases lam
  rw [dotProduct, Fintype.sum_prod_type, sum_fin6]
  simp only [blockMaskMatrix_mulVec_apply, dualVec, localCopyVec]
  have h0 : (0 : Fin 6).val < 5 := by decide
  have h1 : (1 : Fin 6).val < 5 := by decide
  have h2 : (2 : Fin 6).val < 5 := by decide
  have h3 : (3 : Fin 6).val < 5 := by decide
  have h4 : (4 : Fin 6).val < 5 := by decide
  have h5 : ¬ ((5 : Fin 6).val < 5) := by decide
  simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

end CouplingVectorsAndMask

section DecomposedProblem

namespace CascadeVPP

variable {N T Ω : ℕ} {sOc : Fin N → ℕ} (M : CascadeVPP N T Ω sOc)

/-- Feasible set `\boldsymbol{\Xi}(\boldsymbol{\beta})` of the VPP power balancing subproblem,
enforcing hydropower output bounds, VPP power balance, and non-decreasing bidding curves. -/
def IsBalancingFeasible (zB : BalancingVar N T Ω) : Prop :=
  (∀ n ω t, M.SatisfiesPowerLimits (zB.pHBar n ω t) n ω t) ∧
  (∀ ω t, M.SatisfiesPowerBalance (fun n ↦ zB.pHBar n ω t) (zB.e ω t)
    (zB.deltaUp ω t) (zB.deltaDown ω t) ω t) ∧
  (∀ t, M.SatisfiesBiddingCurveMonotonicity (fun ω ↦ zB.e ω t) t)

lemma isBalancingFeasible_def (zB : BalancingVar N T Ω) :
    M.IsBalancingFeasible zB ↔
      (∀ n ω t, M.SatisfiesPowerLimits (zB.pHBar n ω t) n ω t) ∧
      (∀ ω t, M.SatisfiesPowerBalance (fun n ↦ zB.pHBar n ω t) (zB.e ω t)
        (zB.deltaUp ω t) (zB.deltaDown ω t) ω t) ∧
      (∀ t, M.SatisfiesBiddingCurveMonotonicity (fun ω ↦ zB.e ω t) t) := by rfl

/-- Feasible set `\boldsymbol{\Gamma}_{n,\omega}(\boldsymbol{\theta}_{n,\omega})` of the local
hydropower scheduling subproblem for plant `n` and scenario `\omega`, enforcing hydraulic head,
forebay dynamics, operational curves, barrage safety, McCormick cuts, and power/flow limits. -/
noncomputable def IsHydroSubFeasible [NeZero T] (n : Fin N) (ω : Fin Ω)
    (zH : HydroSubVar T (sOc n)) : Prop :=
  (∀ t : Fin T, zH.h t = zH.zFbl t - M.zTlr n) ∧
  M.SatisfiesLocalHydroPlant n ω zH.qBrTildeUp zH.qTrTildeUp zH.qBrBar zH.qTrBar zH.zFbl
    zH.pHTilde zH.bBr zH.bOc

lemma isHydroSubFeasible_def [NeZero T] (n : Fin N) (ω : Fin Ω) (zH : HydroSubVar T (sOc n)) :
    M.IsHydroSubFeasible n ω zH ↔
      (∀ t : Fin T, zH.h t = zH.zFbl t - M.zTlr n) ∧
      M.SatisfiesLocalHydroPlant n ω zH.qBrTildeUp zH.qTrTildeUp zH.qBrBar zH.qTrBar zH.zFbl
        zH.pHTilde zH.bBr zH.bOc := by rfl

/-- Full feasible set of the decomposed consensus optimization problem. -/
noncomputable def IsDecomposedFeasible [NeZero T] (zB : BalancingVar N T Ω)
    (zH : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)) (zG : GlobalCouplingVar N T Ω) : Prop :=
  M.IsBalancingFeasible zB ∧
  (∀ n ω, M.IsHydroSubFeasible n ω (zH n ω)) ∧
  (∀ n ω, globalCouplingVec zG n ω = localCopyVec zB n (zH n ω) ω)

lemma isDecomposedFeasible_def [NeZero T] (zB : BalancingVar N T Ω)
    (zH : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)) (zG : GlobalCouplingVar N T Ω) :
    M.IsDecomposedFeasible zB zH zG ↔
      M.IsBalancingFeasible zB ∧
      (∀ n ω, M.IsHydroSubFeasible n ω (zH n ω)) ∧
      (∀ n ω, globalCouplingVec zG n ω = localCopyVec zB n (zH n ω) ω) := by rfl

/-- Optimal objective value of the decomposed consensus optimization problem. -/
noncomputable def decomposedOptVal [NeZero T] : ℝ :=
  sInf {val : ℝ | ∃ zB zH zG,
    M.IsDecomposedFeasible zB zH zG ∧ val = M.objective zB.e zB.deltaUp zB.deltaDown}

lemma decomposedOptVal_def [NeZero T] :
    M.decomposedOptVal =
      sInf {val : ℝ | ∃ zB zH zG,
        M.IsDecomposedFeasible zB zH zG ∧ val = M.objective zB.e zB.deltaUp zB.deltaDown} := by rfl

/-- Canonical embedding of a centralized decision vector `z` into the decomposed consensus
variables `(zB, zH, zG)`. -/
def toDecomposed (z : CentralizedVar N T Ω sOc) :
    BalancingVar N T Ω × (∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)) ×
      GlobalCouplingVar N T Ω :=
  let zB : BalancingVar N T Ω :=
    { e := z.e
      deltaUp := z.deltaUp
      deltaDown := z.deltaDown
      pHBar := z.pH }
  let zH : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n) := fun n ω ↦
    { bBr := z.bBr n ω
      bOc := z.bOc n ω
      h := fun t ↦ M.head z.zFbl n ω t
      zFbl := z.zFbl n ω
      qTrBar := z.qTr n ω
      qTrTildeUp := if _hn : 0 < n.val then
        z.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω else 0
      qBrBar := z.qBr n ω
      qBrTildeUp := if _hn : 0 < n.val then
        z.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω else 0
      pHTilde := z.pH n ω }
  let zG : GlobalCouplingVar N T Ω :=
    { qTr := z.qTr
      qBr := z.qBr
      pH := z.pH }
  (zB, zH, zG)

lemma toDecomposed_def (z : CentralizedVar N T Ω sOc) :
    M.toDecomposed z =
      ( { e := z.e
          deltaUp := z.deltaUp
          deltaDown := z.deltaDown
          pHBar := z.pH },
        (fun n ω ↦
          { bBr := z.bBr n ω
            bOc := z.bOc n ω
            h := fun t ↦ M.head z.zFbl n ω t
            zFbl := z.zFbl n ω
            qTrBar := z.qTr n ω
            qTrTildeUp := if _hn : 0 < n.val then
              z.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω else 0
            qBrBar := z.qBr n ω
            qBrTildeUp := if _hn : 0 < n.val then
              z.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω else 0
            pHTilde := z.pH n ω }),
        { qTr := z.qTr
          qBr := z.qBr
          pH := z.pH } ) := by rfl

@[simp]
lemma toDecomposed_fst_e (z : CentralizedVar N T Ω sOc) :
    (M.toDecomposed z).1.e = z.e := by rfl

@[simp]
lemma toDecomposed_fst_deltaUp (z : CentralizedVar N T Ω sOc) :
    (M.toDecomposed z).1.deltaUp = z.deltaUp := by rfl

@[simp]
lemma toDecomposed_fst_deltaDown (z : CentralizedVar N T Ω sOc) :
    (M.toDecomposed z).1.deltaDown = z.deltaDown := by rfl

@[simp]
lemma toDecomposed_fst_pHBar (z : CentralizedVar N T Ω sOc) :
    (M.toDecomposed z).1.pHBar = z.pH := by rfl

@[simp]
lemma toDecomposed_snd_qTrBar (z : CentralizedVar N T Ω sOc) (n : Fin N) (ω : Fin Ω) :
    ((M.toDecomposed z).2.1 n ω).qTrBar = z.qTr n ω := by rfl

@[simp]
lemma toDecomposed_snd_qBrBar (z : CentralizedVar N T Ω sOc) (n : Fin N) (ω : Fin Ω) :
    ((M.toDecomposed z).2.1 n ω).qBrBar = z.qBr n ω := by rfl

@[simp]
lemma toDecomposed_snd_qTrTildeUp (z : CentralizedVar N T Ω sOc) (n : Fin N) (ω : Fin Ω) :
    ((M.toDecomposed z).2.1 n ω).qTrTildeUp =
      if _hn : 0 < n.val then
        z.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω
      else 0 := by rfl

@[simp]
lemma toDecomposed_snd_qBrTildeUp (z : CentralizedVar N T Ω sOc) (n : Fin N) (ω : Fin Ω) :
    ((M.toDecomposed z).2.1 n ω).qBrTildeUp =
      if _hn : 0 < n.val then
        z.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω
      else 0 := by rfl

@[simp]
lemma toDecomposed_snd_pHTilde (z : CentralizedVar N T Ω sOc) (n : Fin N) (ω : Fin Ω) :
    ((M.toDecomposed z).2.1 n ω).pHTilde = z.pH n ω := by rfl

/-- Canonical projection from decomposed variables `(zB, zH)` back to centralized variables `z`. -/
def toCentralized (zB : BalancingVar N T Ω)
    (zH : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)) : CentralizedVar N T Ω sOc where
  e := zB.e
  deltaUp := zB.deltaUp
  deltaDown := zB.deltaDown
  qTr := fun n ω ↦ (zH n ω).qTrBar
  qBr := fun n ω ↦ (zH n ω).qBrBar
  zFbl := fun n ω ↦ (zH n ω).zFbl
  pH := zB.pHBar
  bBr := fun n ω ↦ (zH n ω).bBr
  bOc := fun n ω ↦ (zH n ω).bOc

lemma toCentralized_def (zB : BalancingVar N T Ω)
    (zH : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)) :
    toCentralized zB zH =
      { e := zB.e
        deltaUp := zB.deltaUp
        deltaDown := zB.deltaDown
        qTr := fun n ω ↦ (zH n ω).qTrBar
        qBr := fun n ω ↦ (zH n ω).qBrBar
        zFbl := fun n ω ↦ (zH n ω).zFbl
        pH := zB.pHBar
        bBr := fun n ω ↦ (zH n ω).bBr
        bOc := fun n ω ↦ (zH n ω).bOc } := by rfl

/-- Every centralized feasible solution maps to a decomposed consensus feasible solution with the
same objective value. -/
theorem IsCentralizedFeasible.toDecomposed [NeZero T] {z : CentralizedVar N T Ω sOc}
    (hz : M.IsCentralizedFeasible z) :
    M.IsDecomposedFeasible (M.toDecomposed z).1 (M.toDecomposed z).2.1
      (M.toDecomposed z).2.2 := by
  rw [isCentralizedFeasible_def] at hz
  rcases hz with ⟨hDyn, hRamp, hOc, hBr, hTrBnd, hMc, hP, hBin, hBal, hMon⟩
  refine ⟨⟨hP, hBal, hMon⟩, ?_, ?_⟩
  · intro n ω
    refine ⟨fun t ↦ M.head_def z.zFbl n ω t, ?_⟩
    have hInflowEq :
        (fun t ↦ M.localInflow
            (fun _ ↦ ((M.toDecomposed z).2.1 n ω).qBrTildeUp)
            (fun _ ↦ ((M.toDecomposed z).2.1 n ω).qTrTildeUp) n ω t) =
          (fun t ↦ M.inflow z.qBr z.qTr n ω t) := by
      funext t
      dsimp only [CascadeVPP.toDecomposed]
      rw [inflow_def]
      split_ifs with hn
      · simp only [localInflow_def, hn, ↓reduceDIte, delayedUpstreamBr_def, delayedUpstreamTr_def]
      · simp only [localInflow_def, hn, ↓reduceDIte]
    rw [satisfiesLocalHydroPlant_def]
    refine ⟨?_, hRamp n ω, fun t ↦ ?_⟩
    · rw [hInflowEq]
      exact hDyn n ω
    · have hInVal :
          M.localInflow
            (fun _ ↦ ((M.toDecomposed z).2.1 n ω).qBrTildeUp)
            (fun _ ↦ ((M.toDecomposed z).2.1 n ω).qTrTildeUp) n ω t =
            M.inflow z.qBr z.qTr n ω t :=
        congrFun hInflowEq t
      rw [hInVal]
      dsimp only [CascadeVPP.toDecomposed]
      rw [← M.head_def z.zFbl n ω t]
      exact ⟨hOc n ω t, hBr n ω t, hTrBnd n ω t, hMc n ω t, hP n ω t,
        (hBin n ω t).1, (hBin n ω t).2⟩
  · intro n ω
    funext ⟨k, t⟩
    fin_cases k
    · simp only [globalCouplingVec, localCopyVec, CascadeVPP.toDecomposed]; split_ifs <;> rfl
    · simp only [globalCouplingVec, localCopyVec, CascadeVPP.toDecomposed]; split_ifs <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- Every decomposed consensus feasible solution projects to a centralized feasible solution with
the same objective value. -/
theorem IsDecomposedFeasible.toCentralized [NeZero T] {zB : BalancingVar N T Ω}
    {zH : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)} {zG : GlobalCouplingVar N T Ω}
    (hd : M.IsDecomposedFeasible zB zH zG) :
    M.IsCentralizedFeasible (CascadeVPP.toCentralized zB zH) := by
  rcases hd with ⟨⟨hP, hBal, hMon⟩, hSub, hCons⟩
  have hEq :
      (∀ n ω t, (zH n ω).qTrBar t = zG.qTr n ω t) ∧
      (∀ n ω t, (zH n ω).qBrBar t = zG.qBr n ω t) ∧
      (∀ n ω t, (zH n ω).pHTilde t = zB.pHBar n ω t) ∧
      (∀ n ω t (hn : 0 < n.val),
        (zH n ω).qTrTildeUp t =
          (zH ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω).qTrBar t) ∧
      (∀ n ω t (hn : 0 < n.val),
        (zH n ω).qBrTildeUp t =
          (zH ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω).qBrBar t) := by
    have hqTr : ∀ n ω t, (zH n ω).qTrBar t = zG.qTr n ω t := fun n ω t ↦ by
      have h := congrFun (hCons n ω) (⟨2, by decide⟩, t)
      simpa [globalCouplingVec, localCopyVec] using h.symm
    have hqBr : ∀ n ω t, (zH n ω).qBrBar t = zG.qBr n ω t := fun n ω t ↦ by
      have h := congrFun (hCons n ω) (⟨3, by decide⟩, t)
      simpa [globalCouplingVec, localCopyVec] using h.symm
    have hpH : ∀ n ω t, (zH n ω).pHTilde t = zB.pHBar n ω t := fun n ω t ↦ by
      have h4 := congrFun (hCons n ω) (⟨4, by decide⟩, t)
      have h5 := congrFun (hCons n ω) (⟨5, by decide⟩, t)
      simp only [globalCouplingVec, localCopyVec] at h4 h5
      linarith
    have hqTrUp : ∀ n ω t (hn : 0 < n.val),
        (zH n ω).qTrTildeUp t =
          (zH ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω).qTrBar t := by
      intro n ω t hn
      have h0 := congrFun (hCons n ω) (⟨0, by decide⟩, t)
      simp only [globalCouplingVec, localCopyVec, hn, ↓reduceDIte] at h0
      rw [← h0, hqTr]
    have hqBrUp : ∀ n ω t (hn : 0 < n.val),
        (zH n ω).qBrTildeUp t =
          (zH ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω).qBrBar t := by
      intro n ω t hn
      have h1 := congrFun (hCons n ω) (⟨1, by decide⟩, t)
      simp only [globalCouplingVec, localCopyVec, hn, ↓reduceDIte] at h1
      rw [← h1, hqBr]
    exact ⟨hqTr, hqBr, hpH, hqTrUp, hqBrUp⟩
  rcases hEq with ⟨_, _, hpH, hqTrUp, hqBrUp⟩
  have hInflowEq : ∀ n ω t,
      M.inflow (CascadeVPP.toCentralized zB zH).qBr
          (CascadeVPP.toCentralized zB zH).qTr n ω t =
        M.localInflow (fun _ ↦ (zH n ω).qBrTildeUp) (fun _ ↦ (zH n ω).qTrTildeUp) n ω t := by
    intro n ω t
    dsimp only [CascadeVPP.toCentralized]
    rw [inflow_def]
    split_ifs with hn
    · simp only [localInflow_def, hn, ↓reduceDIte, delayedUpstreamBr_def, delayedUpstreamTr_def]
      split_ifs
      · rw [hqBrUp n ω _ hn, hqTrUp n ω _ hn]
      · rw [hqBrUp n ω _ hn]
      · rw [hqTrUp n ω _ hn]
      · rfl
    · simp only [localInflow_def, hn, ↓reduceDIte]
  simp only [isHydroSubFeasible_def, satisfiesLocalHydroPlant_def] at hSub
  rw [isCentralizedFeasible_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hP, ?_, hBal, hMon⟩
  · intro n ω
    have hDyn := (hSub n ω).2.1
    have hFun :
        (fun t ↦ M.inflow (CascadeVPP.toCentralized zB zH).qBr
          (CascadeVPP.toCentralized zB zH).qTr n ω t) =
        (fun t ↦ M.localInflow (fun _ ↦ (zH n ω).qBrTildeUp)
          (fun _ ↦ (zH n ω).qTrTildeUp) n ω t) := funext (hInflowEq n ω)
    rw [hFun]
    exact hDyn
  · intro n ω
    exact (hSub n ω).2.2.1
  · intro n ω t
    rw [hInflowEq n ω t]
    exact ((hSub n ω).2.2.2 t).1
  · intro n ω t
    exact ((hSub n ω).2.2.2 t).2.1
  · intro n ω t
    exact ((hSub n ω).2.2.2 t).2.2.1
  · intro n ω t
    have hmc := ((hSub n ω).2.2.2 t).2.2.2.1
    dsimp only [CascadeVPP.toCentralized]
    rw [← hpH n ω t, head_def]
    exact hmc
  · intro n ω t
    exact ⟨((hSub n ω).2.2.2 t).2.2.2.2.2.1, ((hSub n ω).2.2.2 t).2.2.2.2.2.2⟩

/-- Nonemptiness equivalence between the centralized MILP feasible set and the decomposed consensus
feasible set. -/
theorem centralizedFeasible_nonempty_iff_decomposedFeasible_nonempty [NeZero T] :
    (∃ z : CentralizedVar N T Ω sOc, M.IsCentralizedFeasible z) ↔
      (∃ zB zH zG, M.IsDecomposedFeasible zB zH zG) :=
  ⟨fun ⟨_z, hz⟩ ↦ ⟨_, _, _, hz.toDecomposed⟩,
   fun ⟨zB, zH, _zG, hd⟩ ↦ ⟨CascadeVPP.toCentralized zB zH, hd.toCentralized⟩⟩

/-- Exact equality of optimal objective values between the centralized MILP and the
scenario-spatial consensus decomposition. -/
theorem centralizedOptVal_eq_decomposedOptVal [NeZero T] :
    M.centralizedOptVal = M.decomposedOptVal := by
  rw [centralizedOptVal_def, decomposedOptVal_def]
  congr 1
  ext val
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, _, _, hz.toDecomposed, rfl⟩
  · rintro ⟨zB, zH, zG, hd, rfl⟩
    exact ⟨CascadeVPP.toCentralized zB zH, hd.toCentralized, rfl⟩

end CascadeVPP

end DecomposedProblem

end Papers.arxiv_2511_05418

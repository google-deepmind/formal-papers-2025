module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Romero, Felipe Verástegui, Matías
   Villagra, "A Linear and Scalable Cutting-Plane Algorithm for Electricity Pricing",
   arXiv:2504.09008, https://arxiv.org/abs/2504.09008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.PolarLift
public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Power Network Modeling Framework, Polar AC-OPF, Jabr SOCP, and DC-OPF

This module formalizes the electricity market welfare-maximization framework and steady-state
power-flow regions from Section II (up to Section II.C) of Romero, Verástegui, and Villagra,
*A Linear and Scalable Cutting-Plane Algorithm for Electricity Pricing* (`arXiv:2504.09008`), in
standard Lean axioms:

1. **Power network topology, branch admittances, and nodal flow balance**: branch active/reactive
   flow vectors `BranchFlow`, branch admittance and limit parameters `BranchParams` with `2 × 2`
   complex admittance matrix `BranchParams.admittanceMatrix`, network carrier `PowerNetwork`,
   outgoing nodal sums `PowerNetwork.nodalActiveFlow` and `PowerNetwork.nodalReactiveFlow`, and
   global branch-loss conservation identities.
2. **Generator unit commitments and social-welfare maximization**: commitment tuples `GenCommitment`
   with `IsBinaryCommitment` and `IsRelaxedCommitment`, exact convex-hull characterization
   `convexHull_isBinaryCommitment_eq_isRelaxedCommitment`, welfare objective `welfareObjective`,
   nodal power balance, `IsWelfareFeasible`, `IsRelaxedWelfareFeasible`, and `optimalWelfareValue`
   monotonicity under power-flow relaxation.
3. **Full polar AC-OPF region**: trigonometric branch equations, `IsACPolarWitness`, projected
   region `acFlowRegion`, metric boundedness `isBounded_acFlowRegion`, and an explicit two-bus
   nonconvexity proof `not_convex_acFlowRegion_twoBusNet`.
4. **Jabr second-order cone relaxation and linear outer relaxation**: `JabrLiftedState`, rotated
   second-order cone bridges via `ProperCone.polarLiftVec` and
   `ProperCone.rotatedSecondOrderCone`, `jabrLiftedRegion`, `jabrFlowRegion`,
   `jabrLinearRelaxRegion`, inclusion `acFlowRegion_subset_jabrFlowRegion`, convexity,
   polyhedrality `isConvexPolyhedron_jabrLinearRelaxRegion`, and a strict relaxation witness on
   `twoBusNet`.
5. **DC-OPF linear approximation**: lossless phase-angle model `IsDCWitness` and `dcFlowRegion`,
   zero active losses and reactive flows, convexity, and polyhedrality
   `isConvexPolyhedron_dcFlowRegion` via Fourier–Motzkin cone duality.

## Main declarations

- `Papers.arxiv_2504_09008.BranchFlow`, `Papers.arxiv_2504_09008.BranchParams`,
  `Papers.arxiv_2504_09008.BranchParams.admittanceMatrix`,
  `Papers.arxiv_2504_09008.PowerNetwork`,
  `Papers.arxiv_2504_09008.PowerNetwork.sum_nodalActiveFlow`,
  `Papers.arxiv_2504_09008.PowerNetwork.sum_nodalReactiveFlow`.
- `Papers.arxiv_2504_09008.GenCommitment`, `Papers.arxiv_2504_09008.IsBinaryCommitment`,
  `Papers.arxiv_2504_09008.IsRelaxedCommitment`,
  `Papers.arxiv_2504_09008.convexHull_isBinaryCommitment_eq_isRelaxedCommitment`,
  `Papers.arxiv_2504_09008.welfareObjective`, `Papers.arxiv_2504_09008.IsWelfareFeasible`,
  `Papers.arxiv_2504_09008.optimalWelfareValue_mono_flowRegion`.
- `Papers.arxiv_2504_09008.IsACPolarWitness`, `Papers.arxiv_2504_09008.acFlowRegion`,
  `Papers.arxiv_2504_09008.isBounded_acFlowRegion`,
  `Papers.arxiv_2504_09008.not_convex_acFlowRegion_twoBusNet`.
- `Papers.arxiv_2504_09008.JabrLiftedState`, `Papers.arxiv_2504_09008.IsJabrLinearWitness`,
  `Papers.arxiv_2504_09008.IsJabrWitness`, `Papers.arxiv_2504_09008.jabrLiftedRegion`,
  `Papers.arxiv_2504_09008.jabrFlowRegion`, `Papers.arxiv_2504_09008.jabrLinearRelaxRegion`,
  `Papers.arxiv_2504_09008.acFlowRegion_subset_jabrFlowRegion`,
  `Papers.arxiv_2504_09008.convex_jabrLiftedRegion`,
  `Papers.arxiv_2504_09008.convex_jabrFlowRegion`,
  `Papers.arxiv_2504_09008.isConvexPolyhedron_jabrLinearRelaxRegion`,
  `Papers.arxiv_2504_09008.twoBusMidFlow_mem_jabrFlowRegion_and_notMem_acFlowRegion`.
- `Papers.arxiv_2504_09008.IsDCWitness`, `Papers.arxiv_2504_09008.dcLiftedRegion`,
  `Papers.arxiv_2504_09008.dcFlowRegion`, `Papers.arxiv_2504_09008.convex_dcFlowRegion`,
  `Papers.arxiv_2504_09008.isConvexPolyhedron_dcFlowRegion`.

## Source correspondence

Anchored to `arxiv_main.tex`:
- Section II (Modeling Framework, lines 150–170), Eq. (1a)–(1g): `PowerNetwork`,
  `GenCommitment`, `IsBinaryCommitment`, `IsRelaxedCommitment`,
  `convexHull_isBinaryCommitment_eq_isRelaxedCommitment`, `welfareObjective`,
  `IsActivePowerBalance`, `IsReactivePowerBalance`, `IsWelfareFeasible`, `optimalWelfareValue`.
- Eq. (2) and branch admittance matrix $Y_{km}$ (Section II.A): `BranchParams`,
  `BranchParams.admittanceMatrix`, `IsACPolarWitness`, `acFlowRegion`, `isBounded_acFlowRegion`,
  `not_convex_acFlowRegion_twoBusNet`.
- Section II.B ($\mathcal{Q}^{\text{Jabr}}$ and $\mathrm{Rel}(\mathcal{Q}^{\text{Jabr}})$):
  `JabrLiftedState`, `IsJabrLinearWitness`, `IsJabrWitness`, `jabrLiftedRegion`, `jabrFlowRegion`,
  `jabrLinearRelaxRegion`, `acFlowRegion_subset_jabrFlowRegion`, `convex_jabrLiftedRegion`,
  `convex_jabrFlowRegion`, `isConvexPolyhedron_jabrLinearRelaxRegion`,
  `twoBusMidFlow_mem_jabrFlowRegion_and_notMem_acFlowRegion`.
- Section II.C ($\mathcal{Q}^{\text{DC}}$): `IsDCWitness`, `dcLiftedRegion`, `dcFlowRegion`,
  `convex_dcFlowRegion`, `isConvexPolyhedron_dcFlowRegion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_09008

/-! ### 1. Power network topology, branch admittances, and nodal branch flows -/

/-- Two-terminal active and reactive branch flow vector indexed by branches `E`, storing
`(P_{km}, P_{mk}, Q_{km}, Q_{mk})` at each branch `e : E`. Represented as a function space into
`ℝ × ℝ × ℝ × ℝ` so real vector-space, topological, norm, convexity, and polyhedral instances
synthesize directly. -/
abbrev BranchFlow (E : Type*) : Type _ := E → ℝ × ℝ × ℝ × ℝ

namespace BranchFlow

variable {E : Type*}

/-- Constructs a `BranchFlow E` from sending/receiving active and reactive branch flow vectors. -/
@[expose] def mkFlow (pFwd pRev qFwd qRev : E → ℝ) : BranchFlow E :=
  fun e ↦ (pFwd e, pRev e, qFwd e, qRev e)

lemma mkFlow_def (pFwd pRev qFwd qRev : E → ℝ) :
    mkFlow pFwd pRev qFwd qRev = fun e ↦ (pFwd e, pRev e, qFwd e, qRev e) := by rfl

@[simp, grind =] lemma mkFlow_apply (pFwd pRev qFwd qRev : E → ℝ) (e : E) :
    mkFlow pFwd pRev qFwd qRev e = (pFwd e, pRev e, qFwd e, qRev e) := by rfl

/-- Sending-end active power flow $P_{km}$ on branch `e`. -/
@[expose] def pFwd (f : BranchFlow E) (e : E) : ℝ := (f e).1
/-- Receiving-end active power flow $P_{mk}$ on branch `e`. -/
@[expose] def pRev (f : BranchFlow E) (e : E) : ℝ := (f e).2.1
/-- Sending-end reactive power flow $Q_{km}$ on branch `e`. -/
@[expose] def qFwd (f : BranchFlow E) (e : E) : ℝ := (f e).2.2.1
/-- Receiving-end reactive power flow $Q_{mk}$ on branch `e`. -/
@[expose] def qRev (f : BranchFlow E) (e : E) : ℝ := (f e).2.2.2

@[simp, grind =] lemma pFwd_mkFlow (p₁ p₂ q₁ q₂ : E → ℝ) (e : E) :
    pFwd (mkFlow p₁ p₂ q₁ q₂) e = p₁ e := by rfl
@[simp, grind =] lemma pRev_mkFlow (p₁ p₂ q₁ q₂ : E → ℝ) (e : E) :
    pRev (mkFlow p₁ p₂ q₁ q₂) e = p₂ e := by rfl
@[simp, grind =] lemma qFwd_mkFlow (p₁ p₂ q₁ q₂ : E → ℝ) (e : E) :
    qFwd (mkFlow p₁ p₂ q₁ q₂) e = q₁ e := by rfl
@[simp, grind =] lemma qRev_mkFlow (p₁ p₂ q₁ q₂ : E → ℝ) (e : E) :
    qRev (mkFlow p₁ p₂ q₁ q₂) e = q₂ e := by rfl

@[simp] lemma pFwd_zero (e : E) : pFwd (0 : BranchFlow E) e = 0 := by rfl
@[simp] lemma pRev_zero (e : E) : pRev (0 : BranchFlow E) e = 0 := by rfl
@[simp] lemma qFwd_zero (e : E) : qFwd (0 : BranchFlow E) e = 0 := by rfl
@[simp] lemma qRev_zero (e : E) : qRev (0 : BranchFlow E) e = 0 := by rfl

@[simp] lemma pFwd_add (f₁ f₂ : BranchFlow E) (e : E) :
    pFwd (f₁ + f₂) e = pFwd f₁ e + pFwd f₂ e := by rfl
@[simp] lemma pRev_add (f₁ f₂ : BranchFlow E) (e : E) :
    pRev (f₁ + f₂) e = pRev f₁ e + pRev f₂ e := by rfl
@[simp] lemma qFwd_add (f₁ f₂ : BranchFlow E) (e : E) :
    qFwd (f₁ + f₂) e = qFwd f₁ e + qFwd f₂ e := by rfl
@[simp] lemma qRev_add (f₁ f₂ : BranchFlow E) (e : E) :
    qRev (f₁ + f₂) e = qRev f₁ e + qRev f₂ e := by rfl

@[simp] lemma pFwd_smul (a : ℝ) (f : BranchFlow E) (e : E) : pFwd (a • f) e = a * pFwd f e := by rfl
@[simp] lemma pRev_smul (a : ℝ) (f : BranchFlow E) (e : E) : pRev (a • f) e = a * pRev f e := by rfl
@[simp] lemma qFwd_smul (a : ℝ) (f : BranchFlow E) (e : E) : qFwd (a • f) e = a * qFwd f e := by rfl
@[simp] lemma qRev_smul (a : ℝ) (f : BranchFlow E) (e : E) : qRev (a • f) e = a * qRev f e := by rfl

/-- Componentwise extensionality for `BranchFlow E`. -/
theorem ext {f₁ f₂ : BranchFlow E}
    (hp₁ : ∀ e, f₁.pFwd e = f₂.pFwd e) (hp₂ : ∀ e, f₁.pRev e = f₂.pRev e)
    (hq₁ : ∀ e, f₁.qFwd e = f₂.qFwd e) (hq₂ : ∀ e, f₁.qRev e = f₂.qRev e) :
    f₁ = f₂ := by
  funext e
  exact Prod.ext (hp₁ e) (Prod.ext (hp₂ e) (Prod.ext (hq₁ e) (hq₂ e)))

end BranchFlow

/-- Physical admittance entries and operational limits of a two-terminal transmission branch:
conductances $(G_{kk}, G_{km}, G_{mk}, G_{mm})$, susceptances $(B_{kk}, B_{km}, B_{mk}, B_{mm})$,
maximum phase-angle difference $\overline{\Delta}_{km}$, and apparent current-squared bound
$\overline{i}_{km}^2$. -/
@[ext]
structure BranchParams where
  /-- Sending-end self conductance $G_{kk}$. -/ gFF : ℝ
  /-- Sending-to-receiving mutual conductance $G_{km}$. -/ gFT : ℝ
  /-- Receiving-to-sending mutual conductance $G_{mk}$. -/ gTF : ℝ
  /-- Receiving-end self conductance $G_{mm}$. -/ gTT : ℝ
  /-- Sending-end self susceptance $B_{kk}$. -/ bFF : ℝ
  /-- Sending-to-receiving mutual susceptance $B_{km}$. -/ bFT : ℝ
  /-- Receiving-to-sending mutual susceptance $B_{mk}$. -/ bTF : ℝ
  /-- Receiving-end self susceptance $B_{mm}$. -/ bTT : ℝ
  /-- Maximum branch phase-angle difference $\overline{\Delta}_{km}$. -/ maxAngleDiff : ℝ
  /-- Apparent current-squared upper bound $\overline{i}_{km}^2$. -/ maxCurrentSq : ℝ

namespace BranchParams

/-- The `2 × 2` complex branch admittance matrix
$Y_{km} = \begin{pmatrix} G_{kk} + j B_{kk} & G_{km} + j B_{km} \\
G_{mk} + j B_{mk} & G_{mm} + j B_{mm} \end{pmatrix}$. -/
def admittanceMatrix (bp : BranchParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (bp.gFF : ℂ) + Complex.I * (bp.bFF : ℂ)
    | 0, 1 => (bp.gFT : ℂ) + Complex.I * (bp.bFT : ℂ)
    | 1, 0 => (bp.gTF : ℂ) + Complex.I * (bp.bTF : ℂ)
    | 1, 1 => (bp.gTT : ℂ) + Complex.I * (bp.bTT : ℂ)

lemma admittanceMatrix_def (bp : BranchParams) :
    bp.admittanceMatrix = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (bp.gFF : ℂ) + Complex.I * (bp.bFF : ℂ)
      | 0, 1 => (bp.gFT : ℂ) + Complex.I * (bp.bFT : ℂ)
      | 1, 0 => (bp.gTF : ℂ) + Complex.I * (bp.bTF : ℂ)
      | 1, 1 => (bp.gTT : ℂ) + Complex.I * (bp.bTT : ℂ) := by rfl

@[simp, grind =] lemma admittanceMatrix_zero_zero (bp : BranchParams) :
    bp.admittanceMatrix 0 0 = (bp.gFF : ℂ) + Complex.I * (bp.bFF : ℂ) := by rfl
@[simp, grind =] lemma admittanceMatrix_zero_one (bp : BranchParams) :
    bp.admittanceMatrix 0 1 = (bp.gFT : ℂ) + Complex.I * (bp.bFT : ℂ) := by rfl
@[simp, grind =] lemma admittanceMatrix_one_zero (bp : BranchParams) :
    bp.admittanceMatrix 1 0 = (bp.gTF : ℂ) + Complex.I * (bp.bTF : ℂ) := by rfl
@[simp, grind =] lemma admittanceMatrix_one_one (bp : BranchParams) :
    bp.admittanceMatrix 1 1 = (bp.gTT : ℂ) + Complex.I * (bp.bTT : ℂ) := by rfl

end BranchParams

/-- Power network data on bus type `B`, branch type `E`, generator type `G`, and load type `L`,
recording branch endpoints `src, dst : E → B`, generator and load bus attachments, polar voltage
magnitude bounds `vMin, vMax : B → ℝ`, lifted squared-voltage bounds `vSqMin, vSqMax : B → ℝ`,
and per-branch physical parameters `branch : E → BranchParams`. -/
@[ext]
structure PowerNetwork (B E G L : Type*) where
  /-- Sending-end bus map $e \mapsto k$ for branches. -/ src : E → B
  /-- Receiving-end bus map $e \mapsto m$ for branches. -/ dst : E → B
  /-- Bus attachment map $g \mapsto k(g)$ for generators. -/ genBus : G → B
  /-- Bus attachment map $\ell \mapsto k(\ell)$ for loads. -/ loadBus : L → B
  /-- Lower voltage-magnitude bound $V_k^{\min}$ at each bus. -/ vMin : B → ℝ
  /-- Upper voltage-magnitude bound $V_k^{\max}$ at each bus. -/ vMax : B → ℝ
  /-- Lower squared-voltage bound $v_k^{(2),\min}$ at each bus. -/ vSqMin : B → ℝ
  /-- Upper squared-voltage bound $v_k^{(2),\max}$ at each bus. -/ vSqMax : B → ℝ
  /-- Admittance and limit parameters of each branch. -/ branch : E → BranchParams

namespace PowerNetwork

variable {B E G L : Type*}

/-- Canonical constructor setting $v_k^{(2),\min} = (V_k^{\min})^2$ and
$v_k^{(2),\max} = (V_k^{\max})^2$ from polar voltage-magnitude bounds. -/
@[expose] def ofPolarBounds (src dst : E → B) (genBus : G → B) (loadBus : L → B)
    (vMin vMax : B → ℝ) (branch : E → BranchParams) : PowerNetwork B E G L :=
  ⟨src, dst, genBus, loadBus, vMin, vMax, fun k ↦ (vMin k) ^ 2, fun k ↦ (vMax k) ^ 2, branch⟩

@[simp, grind =] lemma vSqMin_ofPolarBounds (src dst : E → B) (genBus : G → B) (loadBus : L → B)
    (vMin vMax : B → ℝ) (branch : E → BranchParams) (k : B) :
    (ofPolarBounds src dst genBus loadBus vMin vMax branch).vSqMin k = (vMin k) ^ 2 := by rfl

@[simp, grind =] lemma vSqMax_ofPolarBounds (src dst : E → B) (genBus : G → B) (loadBus : L → B)
    (vMin vMax : B → ℝ) (branch : E → BranchParams) (k : B) :
    (ofPolarBounds src dst genBus loadBus vMin vMax branch).vSqMax k = (vMax k) ^ 2 := by rfl

/-- Set $\mathcal{G}_k = \{g \in \mathcal{G} \mid \mathrm{genBus}(g) = k\}$ of generators attached
to bus `k`. -/
def gensAt (net : PowerNetwork B E G L) (k : B) : Set G := {g | net.genBus g = k}

@[simp, grind =] lemma mem_gensAt_iff (net : PowerNetwork B E G L) (k : B) (g : G) :
    g ∈ net.gensAt k ↔ net.genBus g = k := Iff.rfl

/-- Set $\mathcal{L}_k = \{\ell \in \mathcal{L} \mid \mathrm{loadBus}(\ell) = k\}$ of loads
attached to bus `k`. -/
def loadsAt (net : PowerNetwork B E G L) (k : B) : Set L := {l | net.loadBus l = k}

@[simp, grind =] lemma mem_loadsAt_iff (net : PowerNetwork B E G L) (k : B) (l : L) :
    l ∈ net.loadsAt k ↔ net.loadBus l = k := Iff.rfl

/-- Total outgoing active branch power $\sum_{km \in \delta(k)} P_{km}$ at bus `k`, summing
sending-end flow $P_{km}$ over branches with `src e = k` and receiving-end flow $P_{mk}$ over
branches with `dst e = k`. -/
def nodalActiveFlow [Fintype E] [DecidableEq B] (net : PowerNetwork B E G L)
    (f : BranchFlow E) (k : B) : ℝ :=
  (∑ e : E with net.src e = k, f.pFwd e) + (∑ e : E with net.dst e = k, f.pRev e)

lemma nodalActiveFlow_def [Fintype E] [DecidableEq B] (net : PowerNetwork B E G L)
    (f : BranchFlow E) (k : B) :
    net.nodalActiveFlow f k =
      (∑ e : E with net.src e = k, f.pFwd e) + (∑ e : E with net.dst e = k, f.pRev e) := by rfl

@[simp, grind =] lemma nodalActiveFlow_apply [Fintype E] [DecidableEq B]
    (net : PowerNetwork B E G L) (f : BranchFlow E) (k : B) :
    net.nodalActiveFlow f k =
      (∑ e : E with net.src e = k, f.pFwd e) + (∑ e : E with net.dst e = k, f.pRev e) := by rfl

/-- Total outgoing reactive branch power $\sum_{km \in \delta(k)} Q_{km}$ at bus `k`, summing
sending-end flow $Q_{km}$ over branches with `src e = k` and receiving-end flow $Q_{mk}$ over
branches with `dst e = k`. -/
def nodalReactiveFlow [Fintype E] [DecidableEq B] (net : PowerNetwork B E G L)
    (f : BranchFlow E) (k : B) : ℝ :=
  (∑ e : E with net.src e = k, f.qFwd e) + (∑ e : E with net.dst e = k, f.qRev e)

lemma nodalReactiveFlow_def [Fintype E] [DecidableEq B] (net : PowerNetwork B E G L)
    (f : BranchFlow E) (k : B) :
    net.nodalReactiveFlow f k =
      (∑ e : E with net.src e = k, f.qFwd e) + (∑ e : E with net.dst e = k, f.qRev e) := by rfl

@[simp, grind =] lemma nodalReactiveFlow_apply [Fintype E] [DecidableEq B]
    (net : PowerNetwork B E G L) (f : BranchFlow E) (k : B) :
    net.nodalReactiveFlow f k =
      (∑ e : E with net.src e = k, f.qFwd e) + (∑ e : E with net.dst e = k, f.qRev e) := by rfl

lemma nodalActiveFlow_zero [Fintype E] [DecidableEq B] (net : PowerNetwork B E G L)
    (k : B) : net.nodalActiveFlow 0 k = 0 := by rw [nodalActiveFlow_def net]; simp

lemma nodalReactiveFlow_zero [Fintype E] [DecidableEq B] (net : PowerNetwork B E G L)
    (k : B) : net.nodalReactiveFlow 0 k = 0 := by rw [nodalReactiveFlow_def net]; simp

/-- **Global active branch-flow conservation**: summing outgoing nodal active flows over all buses
equals the sum of branch active power losses $P_{km} + P_{mk}$ across all branches. -/
theorem sum_nodalActiveFlow [Fintype B] [Fintype E] [DecidableEq B]
    (net : PowerNetwork B E G L) (f : BranchFlow E) :
    ∑ k : B, net.nodalActiveFlow f k = ∑ e : E, (f.pFwd e + f.pRev e) := by
  simp only [nodalActiveFlow_apply, Finset.sum_add_distrib, Finset.sum_filter]
  have hsrc : (∑ k : B, ∑ e : E, if net.src e = k then f.pFwd e else 0) = ∑ e : E, f.pFwd e := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ by simp
  have hdst : (∑ k : B, ∑ e : E, if net.dst e = k then f.pRev e else 0) = ∑ e : E, f.pRev e := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ by simp
  rw [hsrc, hdst]

/-- **Global reactive branch-flow conservation**: summing outgoing nodal reactive flows over all
buses equals the sum of branch reactive injections $Q_{km} + Q_{mk}$ across all branches. -/
theorem sum_nodalReactiveFlow [Fintype B] [Fintype E] [DecidableEq B]
    (net : PowerNetwork B E G L) (f : BranchFlow E) :
    ∑ k : B, net.nodalReactiveFlow f k = ∑ e : E, (f.qFwd e + f.qRev e) := by
  simp only [nodalReactiveFlow_apply, Finset.sum_add_distrib, Finset.sum_filter]
  have hsrc : (∑ k : B, ∑ e : E, if net.src e = k then f.qFwd e else 0) = ∑ e : E, f.qFwd e := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ by simp
  have hdst : (∑ k : B, ∑ e : E, if net.dst e = k then f.qRev e else 0) = ∑ e : E, f.qRev e := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ by simp
  rw [hsrc, hdst]

end PowerNetwork

/-! ### 2. Generator binary commitments and welfare maximization problem -/

/-- Generator unit-commitment tuple $(x^{\mathrm{on}}, x^{\mathrm{su}}, x^{\mathrm{sd}})$ indexed by
generators `G`, storing on/off, start-up, and shut-down commitment variables in `ℝ × ℝ × ℝ` at each
`g : G`. -/
abbrev GenCommitment (G : Type*) : Type _ := G → ℝ × ℝ × ℝ

namespace GenCommitment

variable {G : Type*}

/-- Constructs a `GenCommitment G` from on/off, start-up, and shut-down vectors. -/
@[expose] def mkCommit (xOn xSu xSd : G → ℝ) : GenCommitment G := fun g ↦ (xOn g, xSu g, xSd g)

@[simp, grind =] lemma mkCommit_apply (xOn xSu xSd : G → ℝ) (g : G) :
    mkCommit xOn xSu xSd g = (xOn g, xSu g, xSd g) := by rfl

/-- On/off commitment variable $x_g^{\mathrm{on}}$. -/
@[expose] def xOn (x : GenCommitment G) (g : G) : ℝ := (x g).1
/-- Start-up commitment variable $x_g^{\mathrm{su}}$. -/
@[expose] def xSu (x : GenCommitment G) (g : G) : ℝ := (x g).2.1
/-- Shut-down commitment variable $x_g^{\mathrm{sd}}$. -/
@[expose] def xSd (x : GenCommitment G) (g : G) : ℝ := (x g).2.2

@[simp, grind =] lemma xOn_mkCommit (a b c : G → ℝ) (g : G) : xOn (mkCommit a b c) g = a g := by rfl
@[simp, grind =] lemma xSu_mkCommit (a b c : G → ℝ) (g : G) : xSu (mkCommit a b c) g = b g := by rfl
@[simp, grind =] lemma xSd_mkCommit (a b c : G → ℝ) (g : G) : xSd (mkCommit a b c) g = c g := by rfl
@[simp] lemma xOn_add (x y : GenCommitment G) (g : G) : xOn (x + y) g = xOn x g + xOn y g := by rfl
@[simp] lemma xSu_add (x y : GenCommitment G) (g : G) : xSu (x + y) g = xSu x g + xSu y g := by rfl
@[simp] lemma xSd_add (x y : GenCommitment G) (g : G) : xSd (x + y) g = xSd x g + xSd y g := by rfl
@[simp] lemma xOn_smul (a : ℝ) (x : GenCommitment G) (g : G) : xOn (a • x) g = a * xOn x g := by rfl
@[simp] lemma xSu_smul (a : ℝ) (x : GenCommitment G) (g : G) : xSu (a • x) g = a * xSu x g := by rfl
@[simp] lemma xSd_smul (a : ℝ) (x : GenCommitment G) (g : G) : xSd (a • x) g = a * xSd x g := by rfl

/-- Componentwise extensionality for `GenCommitment G`. -/
theorem ext {x y : GenCommitment G}
    (hOn : ∀ g, x.xOn g = y.xOn g) (hSu : ∀ g, x.xSu g = y.xSu g)
    (hSd : ∀ g, x.xSd g = y.xSd g) : x = y := by
  funext g; exact Prod.ext (hOn g) (Prod.ext (hSu g) (hSd g))

end GenCommitment

/-- Binary integrality predicate $(x^{\mathrm{on}}, x^{\mathrm{su}}, x^{\mathrm{sd}}) \in
\{0, 1\}^{3 \times \mathcal{G}}$ for generator unit commitments. -/
def IsBinaryCommitment {G : Type*} (x : GenCommitment G) : Prop :=
  ∀ g : G, (x.xOn g = 0 ∨ x.xOn g = 1) ∧ (x.xSu g = 0 ∨ x.xSu g = 1) ∧ (x.xSd g = 0 ∨ x.xSd g = 1)

lemma isBinaryCommitment_def {G : Type*} (x : GenCommitment G) :
    IsBinaryCommitment x =
      (∀ g : G, (x.xOn g = 0 ∨ x.xOn g = 1) ∧
        (x.xSu g = 0 ∨ x.xSu g = 1) ∧ (x.xSd g = 0 ∨ x.xSd g = 1)) := by rfl

@[simp, grind =] lemma isBinaryCommitment_iff {G : Type*} (x : GenCommitment G) :
    IsBinaryCommitment x ↔
      ∀ g : G, (x.xOn g = 0 ∨ x.xOn g = 1) ∧
        (x.xSu g = 0 ∨ x.xSu g = 1) ∧ (x.xSd g = 0 ∨ x.xSd g = 1) := Iff.rfl

/-- Relaxed unit-box predicate $(x^{\mathrm{on}}, x^{\mathrm{su}}, x^{\mathrm{sd}}) \in
[0, 1]^{3 \times \mathcal{G}}$ used by `RelBin(M)` under Convex Hull pricing. -/
def IsRelaxedCommitment {G : Type*} (x : GenCommitment G) : Prop :=
  ∀ g : G, x.xOn g ∈ Set.Icc 0 1 ∧ x.xSu g ∈ Set.Icc 0 1 ∧ x.xSd g ∈ Set.Icc 0 1

lemma isRelaxedCommitment_def {G : Type*} (x : GenCommitment G) :
    IsRelaxedCommitment x =
      (∀ g : G, x.xOn g ∈ Set.Icc 0 1 ∧ x.xSu g ∈ Set.Icc 0 1 ∧ x.xSd g ∈ Set.Icc 0 1) := by rfl

@[simp, grind =] lemma isRelaxedCommitment_iff {G : Type*} (x : GenCommitment G) :
    IsRelaxedCommitment x ↔
      ∀ g : G, x.xOn g ∈ Set.Icc 0 1 ∧ x.xSu g ∈ Set.Icc 0 1 ∧ x.xSd g ∈ Set.Icc 0 1 := Iff.rfl

/-- Every binary commitment tuple lies in the relaxed unit box $[0, 1]^{3 \times \mathcal{G}}$. -/
theorem IsBinaryCommitment.isRelaxedCommitment {G : Type*} {x : GenCommitment G}
    (hx : IsBinaryCommitment x) : IsRelaxedCommitment x := by
  intro g; obtain ⟨hOn, hSu, hSd⟩ := hx g
  exact ⟨by rcases hOn with h | h <;> simp [h],
    by rcases hSu with h | h <;> simp [h], by rcases hSd with h | h <;> simp [h]⟩

/-- Convexity of the relaxed unit-box commitment region `{x | IsRelaxedCommitment x}`. -/
theorem convex_isRelaxedCommitment (G : Type*) :
    Convex ℝ {x : GenCommitment G | IsRelaxedCommitment x} := by
  intro x hx y hy a b ha hb hab g
  exact ⟨convex_Icc (0 : ℝ) 1 (hx g).1 (hy g).1 ha hb hab,
    convex_Icc (0 : ℝ) 1 (hx g).2.1 (hy g).2.1 ha hb hab,
    convex_Icc (0 : ℝ) 1 (hx g).2.2 (hy g).2.2 ha hb hab⟩

/-- Polyhedrality of the relaxed commitment box `{x | IsRelaxedCommitment x}` for finite `G`. -/
theorem isConvexPolyhedron_isRelaxedCommitment (G : Type*) [Finite G] :
    TauCeti.IsConvexPolyhedron {x : GenCommitment G | IsRelaxedCommitment x} := by
  let flatten : GenCommitment G →L[ℝ] (G × Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun p ↦
      match p.2 with
      | 0 => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.proj p.1)
      | 1 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.proj p.1))
      | 2 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.proj p.1))
  have hbox : TauCeti.IsConvexPolyhedron
      (flatten.toContinuousAffineMap ⁻¹' Set.pi Set.univ fun _ : G × Fin 3 ↦ Set.Icc 0 1) :=
    (TauCeti.isConvexPolyhedron_pi_Icc (fun _ : G × Fin 3 ↦ (0 : ℝ)) fun _ ↦ 1).preimage
      flatten.toContinuousAffineMap
  convert hbox using 1
  ext x
  simp only [Set.mem_ofPred_eq, isRelaxedCommitment_iff, Set.mem_preimage, Set.mem_pi,
    Set.mem_univ, forall_true_left, Prod.forall, Fin.forall_fin_succ, Fin.isValue]
  exact ⟨fun hx g ↦ ⟨(hx g).1, (hx g).2.1, (hx g).2.2, fun i ↦ Fin.elim0 i⟩,
    fun hx g ↦ ⟨(hx g).1, (hx g).2.1, (hx g).2.2.1⟩⟩

/-- **Exact convex-hull characterization of binary unit commitments**: for any finite generator
index type `G`, the convex hull of `{x | IsBinaryCommitment x}` equals the unit-box relaxation
`{x | IsRelaxedCommitment x}`. -/
theorem convexHull_isBinaryCommitment_eq_isRelaxedCommitment (G : Type*) [Finite G] :
    convexHull ℝ {x : GenCommitment G | IsBinaryCommitment x} =
      {x : GenCommitment G | IsRelaxedCommitment x} := by
  let unflatten : (G × Fin 3 → ℝ) →ₗ[ℝ] GenCommitment G :=
    { toFun := fun y g ↦ (y (g, 0), y (g, 1), y (g, 2))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcube : convexHull ℝ (Set.pi Set.univ fun _ : G × Fin 3 ↦ ({0, 1} : Set ℝ)) =
      Set.pi Set.univ fun _ : G × Fin 3 ↦ Set.Icc (0 : ℝ) 1 := by
    rw [convexHull_pi Set.univ fun _ : G × Fin 3 ↦ ({0, 1} : Set ℝ)]
    have h01 : convexHull ℝ ({0, 1} : Set ℝ) = Set.Icc 0 1 := by
      rw [convexHull_pair, segment_eq_Icc (zero_le_one' ℝ)]
    simp [h01]
  have himg_bin : unflatten '' (Set.pi Set.univ fun _ : G × Fin 3 ↦ ({0, 1} : Set ℝ)) =
      {x : GenCommitment G | IsBinaryCommitment x} := by
    ext x
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, isBinaryCommitment_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ g ↦ hyx ▸ ⟨hy (g, 0), hy (g, 1), hy (g, 2)⟩,
      fun hx ↦ ⟨fun ⟨g, k⟩ ↦ match k with | 0 => x.xOn g | 1 => x.xSu g | 2 => x.xSd g,
        fun ⟨g, k⟩ ↦ by fin_cases k; exacts [(hx g).1, (hx g).2.1, (hx g).2.2],
        GenCommitment.ext (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩⟩
  have himg_rel : unflatten '' (Set.pi Set.univ fun _ : G × Fin 3 ↦ Set.Icc (0 : ℝ) 1) =
      {x : GenCommitment G | IsRelaxedCommitment x} := by
    ext x
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq,
      isRelaxedCommitment_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ g ↦ hyx ▸ ⟨hy (g, 0), hy (g, 1), hy (g, 2)⟩,
      fun hx ↦ ⟨fun ⟨g, k⟩ ↦ match k with | 0 => x.xOn g | 1 => x.xSu g | 2 => x.xSd g,
        fun ⟨g, k⟩ ↦ by fin_cases k; exacts [(hx g).1, (hx g).2.1, (hx g).2.2],
        GenCommitment.ext (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩⟩
  rw [← himg_bin, ← unflatten.image_convexHull, hcube, himg_rel]

/-- Generator active and reactive production vector $(p_g, q_g)_{g \in \mathcal{G}}$. -/
abbrev GenDispatch (G : Type*) : Type _ := G → ℝ × ℝ

namespace GenDispatch
variable {G : Type*}
/-- Constructs a `GenDispatch G` from active and reactive generation vectors. -/
@[expose] def mkGen (pGen qGen : G → ℝ) : GenDispatch G := fun g ↦ (pGen g, qGen g)
/-- Active power output $p_g$ of generator `g`. -/
@[expose] def pGen (d : GenDispatch G) (g : G) : ℝ := (d g).1
/-- Reactive power output $q_g$ of generator `g`. -/
@[expose] def qGen (d : GenDispatch G) (g : G) : ℝ := (d g).2
@[simp, grind =] lemma pGen_mkGen (p q : G → ℝ) (g : G) : pGen (mkGen p q) g = p g := by rfl
@[simp, grind =] lemma qGen_mkGen (p q : G → ℝ) (g : G) : qGen (mkGen p q) g = q g := by rfl
end GenDispatch

/-- Load active and reactive consumption vector $(p_\ell, q_\ell)_{\ell \in \mathcal{L}}$. -/
abbrev LoadDispatch (L : Type*) : Type _ := L → ℝ × ℝ

namespace LoadDispatch
variable {L : Type*}
/-- Constructs a `LoadDispatch L` from active and reactive load vectors. -/
@[expose] def mkLoad (pLoad qLoad : L → ℝ) : LoadDispatch L := fun l ↦ (pLoad l, qLoad l)
/-- Active power consumption $p_\ell$ of load `l`. -/
@[expose] def pLoad (d : LoadDispatch L) (l : L) : ℝ := (d l).1
/-- Reactive power consumption $q_\ell$ of load `l`. -/
@[expose] def qLoad (d : LoadDispatch L) (l : L) : ℝ := (d l).2
@[simp, grind =] lemma pLoad_mkLoad (p q : L → ℝ) (l : L) : pLoad (mkLoad p q) l = p l := by rfl
@[simp, grind =] lemma qLoad_mkLoad (p q : L → ℝ) (l : L) : qLoad (mkLoad p q) l = q l := by rfl
end LoadDispatch

/-- Joint market allocation $(f, d_G, d_L, x)$ combining branch flows, generator dispatch, load
consumption, and generator commitment variables. -/
abbrev MarketAllocation (E G L : Type*) : Type _ :=
  BranchFlow E × GenDispatch G × LoadDispatch L × GenCommitment G

/-- Social-welfare objective
$\sum_{\ell \in \mathcal{L}} \pi_\ell(p_\ell) +
\sum_{g \in \mathcal{G}} \pi_g(p_g, x_g^{\mathrm{on}}, x_g^{\mathrm{su}}, x_g^{\mathrm{sd}})$ of
the electricity market clearing problem. -/
def welfareObjective {E G L : Type*} [Fintype G] [Fintype L]
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) (alloc : MarketAllocation E G L) : ℝ :=
  (∑ l : L, πL l (alloc.2.2.1.pLoad l)) +
    (∑ g : G, πG g (alloc.2.1.pGen g, alloc.2.2.2.xOn g, alloc.2.2.2.xSu g, alloc.2.2.2.xSd g))

lemma welfareObjective_def {E G L : Type*} [Fintype G] [Fintype L]
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) (alloc : MarketAllocation E G L) :
    welfareObjective πL πG alloc = (∑ l : L, πL l (alloc.2.2.1.pLoad l)) +
      (∑ g : G, πG g (alloc.2.1.pGen g, alloc.2.2.2.xOn g,
        alloc.2.2.2.xSu g, alloc.2.2.2.xSd g)) := by rfl

@[simp, grind =] lemma welfareObjective_apply {E G L : Type*} [Fintype G] [Fintype L]
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (f : BranchFlow E) (dG : GenDispatch G) (dL : LoadDispatch L) (x : GenCommitment G) :
    welfareObjective πL πG (f, dG, dL, x) = (∑ l : L, πL l (dL.pLoad l)) +
      (∑ g : G, πG g (dG.pGen g, x.xOn g, x.xSu g, x.xSd g)) := by rfl

/-- Nodal active power balance
$\sum_{km \in \delta(k)} P_{km} = \sum_{g \in \mathcal{G}_k} p_g - \sum_{\ell \in \mathcal{L}_k}
p_\ell$ for all buses $k \in \mathcal{B}$. -/
def IsActivePowerBalance {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]
    (net : PowerNetwork B E G L) (f : BranchFlow E) (dG : GenDispatch G)
    (dL : LoadDispatch L) : Prop :=
  ∀ k : B, net.nodalActiveFlow f k =
    (∑ g : G with net.genBus g = k, dG.pGen g) - (∑ l : L with net.loadBus l = k, dL.pLoad l)

@[simp, grind =] lemma isActivePowerBalance_iff {B E G L : Type*} [Fintype E] [Fintype G]
    [Fintype L] [DecidableEq B] (net : PowerNetwork B E G L) (f : BranchFlow E)
    (dG : GenDispatch G) (dL : LoadDispatch L) :
    IsActivePowerBalance net f dG dL ↔ ∀ k : B, net.nodalActiveFlow f k =
      (∑ g : G with net.genBus g = k, dG.pGen g) -
        (∑ l : L with net.loadBus l = k, dL.pLoad l) := Iff.rfl

/-- Nodal reactive power balance
$\sum_{km \in \delta(k)} Q_{km} = \sum_{g \in \mathcal{G}_k} q_g - \sum_{\ell \in \mathcal{L}_k}
q_\ell$ for all buses $k \in \mathcal{B}$. -/
def IsReactivePowerBalance {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]
    (net : PowerNetwork B E G L) (f : BranchFlow E) (dG : GenDispatch G)
    (dL : LoadDispatch L) : Prop :=
  ∀ k : B, net.nodalReactiveFlow f k =
    (∑ g : G with net.genBus g = k, dG.qGen g) - (∑ l : L with net.loadBus l = k, dL.qLoad l)

@[simp, grind =] lemma isReactivePowerBalance_iff {B E G L : Type*} [Fintype E] [Fintype G]
    [Fintype L] [DecidableEq B] (net : PowerNetwork B E G L) (f : BranchFlow E)
    (dG : GenDispatch G) (dL : LoadDispatch L) :
    IsReactivePowerBalance net f dG dL ↔ ∀ k : B, net.nodalReactiveFlow f k =
      (∑ g : G with net.genBus g = k, dG.qGen g) -
        (∑ l : L with net.loadBus l = k, dL.qLoad l) := Iff.rfl

/-- Under nodal active power balance, total system generation minus total load equals total branch
active losses $\sum_{e \in \mathcal{E}} (P_{km} + P_{mk})$. -/
theorem IsActivePowerBalance.sum_pGen_sub_sum_pLoad {B E G L : Type*}
    [Finite B] [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]
    {net : PowerNetwork B E G L} {f : BranchFlow E} {dG : GenDispatch G} {dL : LoadDispatch L}
    (hbal : IsActivePowerBalance net f dG dL) :
    (∑ g : G, dG.pGen g) - (∑ l : L, dL.pLoad l) = ∑ e : E, (f.pFwd e + f.pRev e) := by
  cases nonempty_fintype B
  rw [← net.sum_nodalActiveFlow f]
  have hsum : ∑ k : B, net.nodalActiveFlow f k =
      (∑ k : B, ∑ g : G with net.genBus g = k, dG.pGen g) -
        (∑ k : B, ∑ l : L with net.loadBus l = k, dL.pLoad l) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hbal k
  have hG : (∑ k : B, ∑ g : G with net.genBus g = k, dG.pGen g) = ∑ g : G, dG.pGen g := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ ↦ by simp
  have hL : (∑ k : B, ∑ l : L with net.loadBus l = k, dL.pLoad l) = ∑ l : L, dL.pLoad l := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by simp
  rw [hsum, hG, hL]

/-- Feasibility predicate for the mixed-integer welfare-maximization problem over a steady-state
power-flow region `Q`, buyer feasible set `PL`, and commitment-dependent seller feasible set
`PG`. -/
def IsWelfareFeasible {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]
    (net : PowerNetwork B E G L) (Q : Set (BranchFlow E))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G))
    (alloc : MarketAllocation E G L) : Prop :=
  IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
    IsReactivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
    IsBinaryCommitment alloc.2.2.2 ∧ alloc.2.1 ∈ PG alloc.2.2.2 ∧
    alloc.2.2.1 ∈ PL ∧ alloc.1 ∈ Q

@[simp, grind =] lemma isWelfareFeasible_iff {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L]
    [DecidableEq B] (net : PowerNetwork B E G L) (Q : Set (BranchFlow E))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G))
    (alloc : MarketAllocation E G L) :
    IsWelfareFeasible net Q PL PG alloc ↔
      IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
        IsReactivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
        IsBinaryCommitment alloc.2.2.2 ∧ alloc.2.1 ∈ PG alloc.2.2.2 ∧
        alloc.2.2.1 ∈ PL ∧ alloc.1 ∈ Q := Iff.rfl

/-- Relaxed-commitment welfare feasibility (`RelBin(M)`), replacing binary commitments by the unit
box `IsRelaxedCommitment`. -/
def IsRelaxedWelfareFeasible {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]
    (net : PowerNetwork B E G L) (Q : Set (BranchFlow E))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G))
    (alloc : MarketAllocation E G L) : Prop :=
  IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
    IsReactivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
    IsRelaxedCommitment alloc.2.2.2 ∧ alloc.2.1 ∈ PG alloc.2.2.2 ∧
    alloc.2.2.1 ∈ PL ∧ alloc.1 ∈ Q

@[simp, grind =] lemma isRelaxedWelfareFeasible_iff {B E G L : Type*} [Fintype E] [Fintype G]
    [Fintype L] [DecidableEq B] (net : PowerNetwork B E G L) (Q : Set (BranchFlow E))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G))
    (alloc : MarketAllocation E G L) :
    IsRelaxedWelfareFeasible net Q PL PG alloc ↔
      IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
        IsReactivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
        IsRelaxedCommitment alloc.2.2.2 ∧ alloc.2.1 ∈ PG alloc.2.2.2 ∧
        alloc.2.2.1 ∈ PL ∧ alloc.1 ∈ Q := Iff.rfl

/-- Relaxing the power-flow region $Q_1 \subseteq Q_2$ preserves `IsWelfareFeasible`. -/
theorem IsWelfareFeasible.mono_flowRegion {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L]
    [DecidableEq B] {net : PowerNetwork B E G L} {Q₁ Q₂ : Set (BranchFlow E)}
    {PL : Set (LoadDispatch L)} {PG : GenCommitment G → Set (GenDispatch G)}
    {alloc : MarketAllocation E G L} (hQ : Q₁ ⊆ Q₂)
    (hfeas : IsWelfareFeasible net Q₁ PL PG alloc) :
    IsWelfareFeasible net Q₂ PL PG alloc :=
  ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.1, hQ hfeas.2.2.2.2.2⟩

/-- Every binary-feasible market allocation is feasible for `RelBin(M)`. -/
theorem IsWelfareFeasible.isRelaxedWelfareFeasible {B E G L : Type*} [Fintype E] [Fintype G]
    [Fintype L] [DecidableEq B] {net : PowerNetwork B E G L} {Q : Set (BranchFlow E)}
    {PL : Set (LoadDispatch L)} {PG : GenCommitment G → Set (GenDispatch G)}
    {alloc : MarketAllocation E G L} (hfeas : IsWelfareFeasible net Q PL PG alloc) :
    IsRelaxedWelfareFeasible net Q PL PG alloc :=
  ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1.isRelaxedCommitment, hfeas.2.2.2.1, hfeas.2.2.2.2.1,
    hfeas.2.2.2.2.2⟩

/-- Optimal social-welfare supremum `sSup` over all binary-feasible allocations for power-flow
region `Q`. -/
noncomputable def optimalWelfareValue {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L]
    [DecidableEq B] (net : PowerNetwork B E G L) (Q : Set (BranchFlow E))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G))
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) : ℝ :=
  sSup (welfareObjective πL πG '' {alloc | IsWelfareFeasible net Q PL PG alloc})

lemma optimalWelfareValue_def {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L]
    [DecidableEq B] (net : PowerNetwork B E G L) (Q : Set (BranchFlow E))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G))
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) :
    optimalWelfareValue net Q PL PG πL πG =
      sSup (welfareObjective πL πG '' {alloc | IsWelfareFeasible net Q PL PG alloc}) := by rfl

/-- **Optimal welfare monotonicity under power-flow relaxation**: if $Q_1 \subseteq Q_2$, the
$Q_1$-problem is feasible (`Nonempty`), and the $Q_2$-welfare objective image is bounded above
(`BddAbove`), then the optimal social welfare under $Q_1$ does not exceed that under $Q_2$. -/
theorem optimalWelfareValue_mono_flowRegion {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L]
    [DecidableEq B] {net : PowerNetwork B E G L} {Q₁ Q₂ : Set (BranchFlow E)}
    {PL : Set (LoadDispatch L)} {PG : GenCommitment G → Set (GenDispatch G)}
    {πL : L → ℝ → ℝ} {πG : G → ℝ × ℝ × ℝ × ℝ → ℝ} (hQ : Q₁ ⊆ Q₂)
    (hne : {alloc | IsWelfareFeasible net Q₁ PL PG alloc}.Nonempty)
    (hbdd : BddAbove (welfareObjective πL πG '' {alloc | IsWelfareFeasible net Q₂ PL PG alloc})) :
    optimalWelfareValue net Q₁ PL PG πL πG ≤ optimalWelfareValue net Q₂ PL PG πL πG :=
  csSup_le_csSup hbdd (hne.image _) (Set.image_mono fun _ hfeas ↦ hfeas.mono_flowRegion hQ)

/-! ### 3. Full polar AC-OPF formulation ($\mathcal{Q}^{\text{AC}}$) -/

/-- Polar AC sending-end active power flow $P_{km}$. -/
noncomputable def acActiveFwd (bp : BranchParams) (vk vm θk θm : ℝ) : ℝ :=
  bp.gFF * vk ^ 2 + bp.gFT * vk * vm * Real.cos (θk - θm) + bp.bFT * vk * vm * Real.sin (θk - θm)
/-- Polar AC receiving-end active power flow $P_{mk}$. -/
noncomputable def acActiveRev (bp : BranchParams) (vk vm θk θm : ℝ) : ℝ :=
  bp.gTT * vm ^ 2 + bp.gTF * vk * vm * Real.cos (θk - θm) - bp.bTF * vk * vm * Real.sin (θk - θm)
/-- Polar AC sending-end reactive power flow $Q_{km}$. -/
noncomputable def acReactiveFwd (bp : BranchParams) (vk vm θk θm : ℝ) : ℝ :=
  -bp.bFF * vk ^ 2 + bp.bFT * vk * vm * Real.cos (θk - θm) - bp.gFT * vk * vm * Real.sin (θk - θm)
/-- Polar AC receiving-end reactive power flow $Q_{mk}$. -/
noncomputable def acReactiveRev (bp : BranchParams) (vk vm θk θm : ℝ) : ℝ :=
  -bp.bTT * vm ^ 2 + bp.bTF * vk * vm * Real.cos (θk - θm) + bp.gTF * vk * vm * Real.sin (θk - θm)

@[simp, grind =] lemma acActiveFwd_apply (bp : BranchParams) (vk vm θk θm : ℝ) :
    acActiveFwd bp vk vm θk θm = bp.gFF * vk ^ 2 + bp.gFT * vk * vm * Real.cos (θk - θm) +
      bp.bFT * vk * vm * Real.sin (θk - θm) := by rfl
@[simp, grind =] lemma acActiveRev_apply (bp : BranchParams) (vk vm θk θm : ℝ) :
    acActiveRev bp vk vm θk θm = bp.gTT * vm ^ 2 + bp.gTF * vk * vm * Real.cos (θk - θm) -
      bp.bTF * vk * vm * Real.sin (θk - θm) := by rfl
@[simp, grind =] lemma acReactiveFwd_apply (bp : BranchParams) (vk vm θk θm : ℝ) :
    acReactiveFwd bp vk vm θk θm = -bp.bFF * vk ^ 2 + bp.bFT * vk * vm * Real.cos (θk - θm) -
      bp.gFT * vk * vm * Real.sin (θk - θm) := by rfl
@[simp, grind =] lemma acReactiveRev_apply (bp : BranchParams) (vk vm θk θm : ℝ) :
    acReactiveRev bp vk vm θk θm = -bp.bTT * vm ^ 2 + bp.bTF * vk * vm * Real.cos (θk - θm) +
      bp.gTF * vk * vm * Real.sin (θk - θm) := by rfl

/-- Polar AC-OPF witness predicate: voltage magnitudes $|V_k|$ and phase angles $\theta_k$ satisfy
bus voltage limits, branch phase-angle difference bounds, exact polar power-flow equations, and
apparent current-squared limits at both sending and receiving ends. -/
def IsACPolarWitness {B E G L : Type*} (net : PowerNetwork B E G L)
    (v θ : B → ℝ) (f : BranchFlow E) : Prop :=
  (∀ k : B, net.vMin k ≤ |v k| ∧ |v k| ≤ net.vMax k) ∧ ∀ e : E,
    let bp := net.branch e; let k := net.src e; let m := net.dst e
    |θ k - θ m| ≤ bp.maxAngleDiff ∧ f.pFwd e = acActiveFwd bp |v k| |v m| (θ k) (θ m) ∧
      f.pRev e = acActiveRev bp |v k| |v m| (θ k) (θ m) ∧
      f.qFwd e = acReactiveFwd bp |v k| |v m| (θ k) (θ m) ∧
      f.qRev e = acReactiveRev bp |v k| |v m| (θ k) (θ m) ∧
      f.pFwd e ^ 2 + f.qFwd e ^ 2 ≤ bp.maxCurrentSq * |v k| ^ 2 ∧
      f.pRev e ^ 2 + f.qRev e ^ 2 ≤ bp.maxCurrentSq * |v m| ^ 2

@[simp, grind =] lemma isACPolarWitness_iff {B E G L : Type*} (net : PowerNetwork B E G L)
    (v θ : B → ℝ) (f : BranchFlow E) :
    IsACPolarWitness net v θ f ↔
      (∀ k : B, net.vMin k ≤ |v k| ∧ |v k| ≤ net.vMax k) ∧ ∀ e : E,
        let bp := net.branch e; let k := net.src e; let m := net.dst e
        |θ k - θ m| ≤ bp.maxAngleDiff ∧ f.pFwd e = acActiveFwd bp |v k| |v m| (θ k) (θ m) ∧
          f.pRev e = acActiveRev bp |v k| |v m| (θ k) (θ m) ∧
          f.qFwd e = acReactiveFwd bp |v k| |v m| (θ k) (θ m) ∧
          f.qRev e = acReactiveRev bp |v k| |v m| (θ k) (θ m) ∧
          f.pFwd e ^ 2 + f.qFwd e ^ 2 ≤ bp.maxCurrentSq * |v k| ^ 2 ∧
          f.pRev e ^ 2 + f.qRev e ^ 2 ≤ bp.maxCurrentSq * |v m| ^ 2 := Iff.rfl

/-- Projected polar AC-OPF branch power-flow region $\mathcal{Q}^{\text{AC}} \subseteq
\mathrm{BranchFlow}(E)$. -/
def acFlowRegion {B E G L : Type*} (net : PowerNetwork B E G L) : Set (BranchFlow E) :=
  {f | ∃ v θ : B → ℝ, IsACPolarWitness net v θ f}

lemma acFlowRegion_def {B E G L : Type*} (net : PowerNetwork B E G L) :
    acFlowRegion net = {f | ∃ v θ : B → ℝ, IsACPolarWitness net v θ f} := by rfl

@[simp, grind =] lemma mem_acFlowRegion_iff {B E G L : Type*} (net : PowerNetwork B E G L)
    (f : BranchFlow E) :
    f ∈ acFlowRegion net ↔ ∃ v θ : B → ℝ, IsACPolarWitness net v θ f := Iff.rfl

/-- **Boundedness of $\mathcal{Q}^{\text{AC}}$**: on any network with finitely many branches, the
polar AC-OPF flow region `acFlowRegion net` is metrically bounded in `BranchFlow E`. -/
theorem isBounded_acFlowRegion {B E G L : Type*} [Finite E]
    (net : PowerNetwork B E G L) :
    Bornology.IsBounded (acFlowRegion net) := by
  cases nonempty_fintype E
  let M : E → ℝ := fun e ↦
    Real.sqrt (max 0 (net.branch e).maxCurrentSq) *
      max (max 0 (net.vMax (net.src e))) (max 0 (net.vMax (net.dst e)))
  let R : ℝ := ∑ e : E, M e
  have hM_nonneg : ∀ e : E, 0 ≤ M e := fun e ↦
    mul_nonneg (Real.sqrt_nonneg _) (le_max_of_le_left (le_max_left 0 _))
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun e _ ↦ hM_nonneg e
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨R, fun f hf ↦ ?_⟩
  obtain ⟨v, θ, hv, hbr⟩ := hf
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
  intro e
  obtain ⟨_, _, _, _, _, hcur1, hcur2⟩ := hbr e
  have hMe_le_R : M e ≤ R :=
    Finset.single_le_sum (fun e' _ ↦ hM_nonneg e') (Finset.mem_univ e)
  have hbound (b : B) (hb : max 0 (net.vMax b) ≤
      max (max 0 (net.vMax (net.src e))) (max 0 (net.vMax (net.dst e)))) :
      (net.branch e).maxCurrentSq * |v b| ^ 2 ≤ M e ^ 2 := by
    have hvb : |v b| ≤ max (max 0 (net.vMax (net.src e))) (max 0 (net.vMax (net.dst e))) :=
      (hv b).2.trans ((le_max_right 0 _).trans hb)
    calc
      (net.branch e).maxCurrentSq * |v b| ^ 2
          ≤ max 0 (net.branch e).maxCurrentSq * |v b| ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right 0 _) (sq_nonneg _)
      _ ≤ max 0 (net.branch e).maxCurrentSq *
            (max (max 0 (net.vMax (net.src e))) (max 0 (net.vMax (net.dst e)))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hvb 2) (le_max_left 0 _)
      _ = M e ^ 2 := by simp only [M, mul_pow, Real.sq_sqrt (le_max_left 0 _)]
  have hsq1 := hbound (net.src e) (le_max_left _ _)
  have hsq2 := hbound (net.dst e) (le_max_right _ _)
  have hp1 : |f.pFwd e| ≤ M e :=
    (sq_le_sq₀ (abs_nonneg _) (hM_nonneg e)).mp
      ((sq_abs _).trans_le ((le_add_of_nonneg_right (sq_nonneg _)).trans (hcur1.trans hsq1)))
  have hq1 : |f.qFwd e| ≤ M e :=
    (sq_le_sq₀ (abs_nonneg _) (hM_nonneg e)).mp
      ((sq_abs _).trans_le ((le_add_of_nonneg_left (sq_nonneg _)).trans (hcur1.trans hsq1)))
  have hp2 : |f.pRev e| ≤ M e :=
    (sq_le_sq₀ (abs_nonneg _) (hM_nonneg e)).mp
      ((sq_abs _).trans_le ((le_add_of_nonneg_right (sq_nonneg _)).trans (hcur2.trans hsq2)))
  have hq2 : |f.qRev e| ≤ M e :=
    (sq_le_sq₀ (abs_nonneg _) (hM_nonneg e)).mp
      ((sq_abs _).trans_le ((le_add_of_nonneg_left (sq_nonneg _)).trans (hcur2.trans hsq2)))
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (hp1.trans hMe_le_R)
    (max_le (hp2.trans hMe_le_R) (max_le (hq1.trans hMe_le_R) (hq2.trans hMe_le_R)))

/-- Concrete non-degenerate two-bus, single-branch lossless inductive power network (`Fin 2` buses,
`Unit` branch from `0` to `1`, unit voltage magnitude `vMin = vMax = 1`, susceptances `1`,
phase-angle limit `π / 2`, and current-squared limit `4`). -/
@[expose] noncomputable def twoBusNet : PowerNetwork (Fin 2) Unit Empty Empty :=
  PowerNetwork.ofPolarBounds (fun _ ↦ 0) (fun _ ↦ 1) Empty.elim Empty.elim (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦
      { gFF := 0, gFT := 0, gTF := 0, gTT := 0, bFF := 1, bFT := 1, bTF := 1, bTT := 1
        maxAngleDiff := Real.pi / 2, maxCurrentSq := 4 })

/-- Zero-angle AC-feasible branch flow `(0, 0, 0, 0)` on `twoBusNet`. -/
@[expose] def twoBusZeroFlow : BranchFlow Unit :=
  BranchFlow.mkFlow (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)

/-- Quarter-turn (`θ₀ - θ₁ = π / 2`) AC-feasible branch flow `(1, -1, -1, -1)` on `twoBusNet`. -/
@[expose] def twoBusQuarterTurnFlow : BranchFlow Unit :=
  BranchFlow.mkFlow (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ -1) (fun _ ↦ -1)

/-- Midpoint branch flow `(1/2, -1/2, -1/2, -1/2)` between `twoBusZeroFlow` and
`twoBusQuarterTurnFlow`. -/
@[expose] noncomputable def twoBusMidFlow : BranchFlow Unit :=
  (1 / 2 : ℝ) • twoBusZeroFlow + (1 / 2 : ℝ) • twoBusQuarterTurnFlow

/-- `twoBusZeroFlow` belongs to `acFlowRegion twoBusNet`. -/
theorem twoBusZeroFlow_mem_acFlowRegion : twoBusZeroFlow ∈ acFlowRegion twoBusNet := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ by simp [twoBusNet, PowerNetwork.ofPolarBounds], fun _ ↦ ?_⟩
  simp [twoBusNet, PowerNetwork.ofPolarBounds, twoBusZeroFlow,
    div_nonneg Real.pi_nonneg zero_le_two]

/-- `twoBusQuarterTurnFlow` belongs to `acFlowRegion twoBusNet`. -/
theorem twoBusQuarterTurnFlow_mem_acFlowRegion :
    twoBusQuarterTurnFlow ∈ acFlowRegion twoBusNet := by
  refine ⟨fun _ ↦ 1, ![Real.pi / 2, 0],
    fun _ ↦ by simp [twoBusNet, PowerNetwork.ofPolarBounds], fun _ ↦ ?_⟩
  have hpi : 0 ≤ Real.pi / 2 := div_nonneg Real.pi_nonneg zero_le_two
  simp only [twoBusNet, PowerNetwork.ofPolarBounds, twoBusQuarterTurnFlow,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
    abs_of_nonneg hpi, le_rfl, abs_one, BranchFlow.pFwd_mkFlow, BranchFlow.pRev_mkFlow,
    BranchFlow.qFwd_mkFlow, BranchFlow.qRev_mkFlow, acActiveFwd_apply, acActiveRev_apply,
    acReactiveFwd_apply, acReactiveRev_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- `twoBusMidFlow` does not belong to `acFlowRegion twoBusNet`, because every AC-feasible flow on
`twoBusNet` satisfies $P_{01}^2 + (Q_{01} + 1)^2 = \sin^2\theta_{01} + \cos^2\theta_{01} = 1$. -/
theorem twoBusMidFlow_notMem_acFlowRegion : twoBusMidFlow ∉ acFlowRegion twoBusNet := by
  rintro ⟨v, θ, hv, hbr⟩
  have hv0 : |v 0| = 1 := le_antisymm (hv 0).2 (hv 0).1
  have hv1 : |v 1| = 1 := le_antisymm (hv 1).2 (hv 1).1
  obtain ⟨_, hp, _, hq, _, _, _⟩ := hbr ()
  simp only [twoBusNet, PowerNetwork.ofPolarBounds, hv0, hv1, acActiveFwd_apply,
    acReactiveFwd_apply] at hp hq
  have hp' : twoBusMidFlow.pFwd () = Real.sin (θ 0 - θ 1) := by linarith
  have hq' : twoBusMidFlow.qFwd () + 1 = Real.cos (θ 0 - θ 1) := by linarith
  have hcircle : twoBusMidFlow.pFwd () ^ 2 + (twoBusMidFlow.qFwd () + 1) ^ 2 = 1 := by
    rw [hp', hq', add_comm]; exact Real.cos_sq_add_sin_sq (θ 0 - θ 1)
  have hval : twoBusMidFlow.pFwd () ^ 2 + (twoBusMidFlow.qFwd () + 1) ^ 2 = 1 / 2 := by
    simp only [twoBusMidFlow, twoBusZeroFlow, twoBusQuarterTurnFlow, BranchFlow.pFwd_add,
      BranchFlow.pFwd_smul, BranchFlow.pFwd_mkFlow, BranchFlow.qFwd_add, BranchFlow.qFwd_smul,
      BranchFlow.qFwd_mkFlow]
    norm_num
  linarith

/-- **Nonconvexity of $\mathcal{Q}^{\text{AC}}$**: the polar AC-OPF region `acFlowRegion twoBusNet`
is not convex over `ℝ`. -/
theorem not_convex_acFlowRegion_twoBusNet : ¬ Convex ℝ (acFlowRegion twoBusNet) := by
  intro hconv
  exact twoBusMidFlow_notMem_acFlowRegion
    (hconv twoBusZeroFlow_mem_acFlowRegion twoBusQuarterTurnFlow_mem_acFlowRegion
      (by norm_num) (by norm_num) (by norm_num))

/-! ### 4. Jabr second-order cone relaxation ($\mathcal{Q}^{\text{Jabr}}$) and linear relaxation -/

/-- Lifted Jabr state $(f, v^{(2)}, c, s)$ combining branch flows $f : \mathrm{BranchFlow}(E)$,
bus squared-voltage variables $v^{(2)} : B \to \mathbb{R}$, and branch bilinear cosine/sine
lifting variables $c, s : E \to \mathbb{R}$. -/
abbrev JabrLiftedState (B E : Type*) : Type _ :=
  BranchFlow E × (B → ℝ) × (E → ℝ) × (E → ℝ)

namespace JabrLiftedState
variable {B E : Type*}
/-- Branch flow component $f$ of a lifted Jabr state. -/
@[expose] def flow (w : JabrLiftedState B E) : BranchFlow E := w.1
/-- Squared-voltage vector $v^{(2)}$ of a lifted Jabr state. -/
@[expose] def vSq (w : JabrLiftedState B E) : B → ℝ := w.2.1
/-- Cosine lifting vector $c$ of a lifted Jabr state. -/
@[expose] def cLift (w : JabrLiftedState B E) : E → ℝ := w.2.2.1
/-- Sine lifting vector $s$ of a lifted Jabr state. -/
@[expose] def sLift (w : JabrLiftedState B E) : E → ℝ := w.2.2.2

@[simp, grind =] lemma flow_mk (f : BranchFlow E) (vSq : B → ℝ) (c s : E → ℝ) :
    flow (f, vSq, c, s) = f := by rfl
@[simp, grind =] lemma vSq_mk (f : BranchFlow E) (vSq : B → ℝ) (c s : E → ℝ) :
    JabrLiftedState.vSq (f, vSq, c, s) = vSq := by rfl
@[simp, grind =] lemma cLift_mk (f : BranchFlow E) (vSq : B → ℝ) (c s : E → ℝ) :
    cLift (f, vSq, c, s) = c := by rfl
@[simp, grind =] lemma sLift_mk (f : BranchFlow E) (vSq : B → ℝ) (c s : E → ℝ) :
    sLift (f, vSq, c, s) = s := by rfl
end JabrLiftedState

/-- Linear Jabr sending-end active power flow $P_{km}$. -/
def jabrActiveFwd (bp : BranchParams) (vSqK c s : ℝ) : ℝ := bp.gFF * vSqK + bp.gFT * c + bp.bFT * s
/-- Linear Jabr receiving-end active power flow $P_{mk}$. -/
def jabrActiveRev (bp : BranchParams) (vSqM c s : ℝ) : ℝ := bp.gTT * vSqM + bp.gTF * c - bp.bTF * s
/-- Linear Jabr sending-end reactive power flow $Q_{km}$. -/
def jabrReactiveFwd (bp : BranchParams) (vSqK c s : ℝ) : ℝ :=
  -bp.bFF * vSqK + bp.bFT * c - bp.gFT * s
/-- Linear Jabr receiving-end reactive power flow $Q_{mk}$. -/
def jabrReactiveRev (bp : BranchParams) (vSqM c s : ℝ) : ℝ :=
  -bp.bTT * vSqM + bp.bTF * c + bp.gTF * s

@[simp, grind =] lemma jabrActiveFwd_apply (bp : BranchParams) (vSqK c s : ℝ) :
    jabrActiveFwd bp vSqK c s = bp.gFF * vSqK + bp.gFT * c + bp.bFT * s := by rfl
@[simp, grind =] lemma jabrActiveRev_apply (bp : BranchParams) (vSqM c s : ℝ) :
    jabrActiveRev bp vSqM c s = bp.gTT * vSqM + bp.gTF * c - bp.bTF * s := by rfl
@[simp, grind =] lemma jabrReactiveFwd_apply (bp : BranchParams) (vSqK c s : ℝ) :
    jabrReactiveFwd bp vSqK c s = -bp.bFF * vSqK + bp.bFT * c - bp.gFT * s := by rfl
@[simp, grind =] lemma jabrReactiveRev_apply (bp : BranchParams) (vSqM c s : ℝ) :
    jabrReactiveRev bp vSqM c s = -bp.bTT * vSqM + bp.bTF * c + bp.gTF * s := by rfl

/-- Exact bridge between the polar AC equations and the linear Jabr equations under the polar-lift
maps `ProperCone.polarLiftDiag`, `ProperCone.polarLiftCos`, and `-ProperCone.polarLiftSin`. -/
theorem acFlows_eq_jabrFlows_polarLift (bp : BranchParams) (vk vm θk θm : ℝ) :
    let vSqK := ProperCone.polarLiftDiag vk; let vSqM := ProperCone.polarLiftDiag vm
    let c := ProperCone.polarLiftCos vk vm θk θm; let s := -ProperCone.polarLiftSin vk vm θk θm
    acActiveFwd bp vk vm θk θm = jabrActiveFwd bp vSqK c s ∧
      acActiveRev bp vk vm θk θm = jabrActiveRev bp vSqM c s ∧
      acReactiveFwd bp vk vm θk θm = jabrReactiveFwd bp vSqK c s ∧
      acReactiveRev bp vk vm θk θm = jabrReactiveRev bp vSqM c s := by
  simp only [ProperCone.polarLiftDiag_apply, ProperCone.polarLiftCos_apply,
    ProperCone.polarLiftSin_apply, neg_neg, acActiveFwd_apply, acActiveRev_apply,
    acReactiveFwd_apply, acReactiveRev_apply, jabrActiveFwd_apply, jabrActiveRev_apply,
    jabrReactiveFwd_apply, jabrReactiveRev_apply]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Linear equations and squared-voltage box bounds defining
$\mathrm{Rel}(\mathcal{Q}^{\text{Jabr}})$ before adding rotated second-order cone inequalities. -/
def IsJabrLinearWitness {B E G L : Type*} (net : PowerNetwork B E G L)
    (w : JabrLiftedState B E) : Prop :=
  (∀ k : B, net.vSqMin k ≤ w.vSq k ∧ w.vSq k ≤ net.vSqMax k) ∧ ∀ e : E,
    let bp := net.branch e; let k := net.src e; let m := net.dst e
    w.flow.pFwd e = jabrActiveFwd bp (w.vSq k) (w.cLift e) (w.sLift e) ∧
      w.flow.pRev e = jabrActiveRev bp (w.vSq m) (w.cLift e) (w.sLift e) ∧
      w.flow.qFwd e = jabrReactiveFwd bp (w.vSq k) (w.cLift e) (w.sLift e) ∧
      w.flow.qRev e = jabrReactiveRev bp (w.vSq m) (w.cLift e) (w.sLift e)

@[simp, grind =] lemma isJabrLinearWitness_iff {B E G L : Type*} (net : PowerNetwork B E G L)
    (w : JabrLiftedState B E) :
    IsJabrLinearWitness net w ↔
      (∀ k : B, net.vSqMin k ≤ w.vSq k ∧ w.vSq k ≤ net.vSqMax k) ∧ ∀ e : E,
        let bp := net.branch e; let k := net.src e; let m := net.dst e
        w.flow.pFwd e = jabrActiveFwd bp (w.vSq k) (w.cLift e) (w.sLift e) ∧
          w.flow.pRev e = jabrActiveRev bp (w.vSq m) (w.cLift e) (w.sLift e) ∧
          w.flow.qFwd e = jabrReactiveFwd bp (w.vSq k) (w.cLift e) (w.sLift e) ∧
          w.flow.qRev e = jabrReactiveRev bp (w.vSq m) (w.cLift e) (w.sLift e) := Iff.rfl

/-- Full Jabr SOCP witness predicate: `IsJabrLinearWitness` together with nonnegativity of squared
voltages $v_k^{(2)} \ge 0$, the rotated-cone Jabr inequality $c_{km}^2 + s_{km}^2 \le v_k^{(2)}
v_m^{(2)}$, and the rotated-cone apparent current-squared inequalities at both branch ends. -/
def IsJabrWitness {B E G L : Type*} (net : PowerNetwork B E G L)
    (w : JabrLiftedState B E) : Prop :=
  IsJabrLinearWitness net w ∧ (∀ k : B, 0 ≤ w.vSq k) ∧ ∀ e : E,
    let bp := net.branch e; let k := net.src e; let m := net.dst e
    w.cLift e ^ 2 + w.sLift e ^ 2 ≤ w.vSq k * w.vSq m ∧
      w.flow.pFwd e ^ 2 + w.flow.qFwd e ^ 2 ≤ bp.maxCurrentSq * w.vSq k ∧
      w.flow.pRev e ^ 2 + w.flow.qRev e ^ 2 ≤ bp.maxCurrentSq * w.vSq m

@[simp, grind =] lemma isJabrWitness_iff {B E G L : Type*} (net : PowerNetwork B E G L)
    (w : JabrLiftedState B E) :
    IsJabrWitness net w ↔ IsJabrLinearWitness net w ∧ (∀ k : B, 0 ≤ w.vSq k) ∧ ∀ e : E,
      let bp := net.branch e; let k := net.src e; let m := net.dst e
      w.cLift e ^ 2 + w.sLift e ^ 2 ≤ w.vSq k * w.vSq m ∧
        w.flow.pFwd e ^ 2 + w.flow.qFwd e ^ 2 ≤ bp.maxCurrentSq * w.vSq k ∧
        w.flow.pRev e ^ 2 + w.flow.qRev e ^ 2 ≤ bp.maxCurrentSq * w.vSq m := Iff.rfl

/-- Bridge to `ProperCone.rotatedSecondOrderCone`: for nonnegative current limits
`0 ≤ (net.branch e).maxCurrentSq`, a linear Jabr witness `w` with `0 ≤ w.vSq` satisfies the three
branch quadratic inequalities if and only if the corresponding `ProperCone.polarLiftVec` vectors
belong to `ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem isJabrWitness_iff_mem_rotatedSecondOrderCone {B E G L : Type*}
    {net : PowerNetwork B E G L} (hcur : ∀ e : E, 0 ≤ (net.branch e).maxCurrentSq)
    (w : JabrLiftedState B E) :
    IsJabrWitness net w ↔
      IsJabrLinearWitness net w ∧ (∀ k : B, 0 ≤ w.vSq k) ∧ ∀ e : E,
        let bp := net.branch e; let k := net.src e; let m := net.dst e
        ProperCone.polarLiftVec (w.cLift e) (w.sLift e) (w.vSq k) (w.vSq m) ∈
            ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) ∧
          ProperCone.polarLiftVec (w.flow.pFwd e) (w.flow.qFwd e) bp.maxCurrentSq (w.vSq k) ∈
            ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) ∧
          ProperCone.polarLiftVec (w.flow.pRev e) (w.flow.qRev e) bp.maxCurrentSq (w.vSq m) ∈
            ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  simp only [isJabrWitness_iff, ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff]
  refine ⟨fun ⟨hlin, hv, hbr⟩ ↦ ⟨hlin, hv, fun e ↦ ?_⟩,
    fun ⟨hlin, hv, hbr⟩ ↦ ⟨hlin, hv, fun e ↦ ?_⟩⟩
  · obtain ⟨hj, hc1, hc2⟩ := hbr e
    exact ⟨⟨hv _, hv _, hj⟩, ⟨hcur e, hv _, hc1⟩, ⟨hcur e, hv _, hc2⟩⟩
  · obtain ⟨⟨_, _, hj⟩, ⟨_, _, hc1⟩, ⟨_, _, hc2⟩⟩ := hbr e; exact ⟨hj, hc1, hc2⟩

/-- Lifted Jabr SOCP region in `JabrLiftedState B E`. -/
def jabrLiftedRegion {B E G L : Type*} (net : PowerNetwork B E G L) : Set (JabrLiftedState B E) :=
  {w | IsJabrWitness net w}

@[simp, grind =] lemma mem_jabrLiftedRegion_iff {B E G L : Type*} (net : PowerNetwork B E G L)
    (w : JabrLiftedState B E) : w ∈ jabrLiftedRegion net ↔ IsJabrWitness net w := Iff.rfl

/-- Projected Jabr SOCP branch power-flow region $\mathcal{Q}^{\text{Jabr}} \subseteq
\mathrm{BranchFlow}(E)$. -/
def jabrFlowRegion {B E G L : Type*} (net : PowerNetwork B E G L) : Set (BranchFlow E) :=
  JabrLiftedState.flow '' jabrLiftedRegion net

lemma jabrFlowRegion_def {B E G L : Type*} (net : PowerNetwork B E G L) :
    jabrFlowRegion net = JabrLiftedState.flow '' jabrLiftedRegion net := by rfl

@[simp, grind =] lemma mem_jabrFlowRegion_iff {B E G L : Type*} (net : PowerNetwork B E G L)
    (f : BranchFlow E) :
    f ∈ jabrFlowRegion net ↔
      ∃ vSq : B → ℝ, ∃ c s : E → ℝ, IsJabrWitness net (f, vSq, c, s) := by
  simp only [jabrFlowRegion_def, Set.mem_image, mem_jabrLiftedRegion_iff, Prod.exists]
  exact ⟨fun ⟨f', vSq, c, s, hw, hf⟩ ↦ ⟨vSq, c, s, hf ▸ hw⟩,
    fun ⟨vSq, c, s, hw⟩ ↦ ⟨f, vSq, c, s, hw, rfl⟩⟩

/-- Initial linear relaxation $\mathrm{Rel}(\mathcal{Q}^{\text{Jabr}}) \subseteq
\mathrm{JabrLiftedState}(B, E)$ used to initialize Algorithm 1 before adding cutting planes. -/
def jabrLinearRelaxRegion {B E G L : Type*} (net : PowerNetwork B E G L) :
    Set (JabrLiftedState B E) :=
  {w | IsJabrLinearWitness net w}

@[simp, grind =] lemma mem_jabrLinearRelaxRegion_iff {B E G L : Type*}
    (net : PowerNetwork B E G L) (w : JabrLiftedState B E) :
    w ∈ jabrLinearRelaxRegion net ↔ IsJabrLinearWitness net w := Iff.rfl

/-- `jabrLiftedRegion net` is contained in its linear relaxation `jabrLinearRelaxRegion net`. -/
theorem jabrLiftedRegion_subset_jabrLinearRelaxRegion {B E G L : Type*}
    (net : PowerNetwork B E G L) :
    jabrLiftedRegion net ⊆ jabrLinearRelaxRegion net := fun w hw ↦
  (mem_jabrLinearRelaxRegion_iff net w).mpr hw.1

/-- **Exact relaxation inclusion $\mathcal{Q}^{\text{AC}} \subseteq \mathcal{Q}^{\text{Jabr}}$**:
when $v_k^{(2),\min} \le (V_k^{\min})^2$, $(V_k^{\max})^2 \le v_k^{(2),\max}$, and
$0 \le V_k^{\min}$, every polar AC-feasible flow vector belongs to `jabrFlowRegion net`. -/
theorem acFlowRegion_subset_jabrFlowRegion {B E G L : Type*} {net : PowerNetwork B E G L}
    (hvMin0 : ∀ k : B, 0 ≤ net.vMin k)
    (hvMin : ∀ k : B, net.vSqMin k ≤ (net.vMin k) ^ 2)
    (hvMax : ∀ k : B, (net.vMax k) ^ 2 ≤ net.vSqMax k) :
    acFlowRegion net ⊆ jabrFlowRegion net := by
  rintro f ⟨v, θ, hv, hbr⟩
  rw [mem_jabrFlowRegion_iff]
  let vSq : B → ℝ := fun k ↦ ProperCone.polarLiftDiag |v k|
  let c : E → ℝ := fun e ↦
    ProperCone.polarLiftCos |v (net.src e)| |v (net.dst e)| (θ (net.src e)) (θ (net.dst e))
  let s : E → ℝ := fun e ↦
    -ProperCone.polarLiftSin |v (net.src e)| |v (net.dst e)| (θ (net.src e)) (θ (net.dst e))
  refine ⟨vSq, c, s, ⟨?_, ?_⟩, fun k ↦ ProperCone.polarLiftDiag_nonneg |v k|, ?_⟩
  · exact fun k ↦ ⟨(hvMin k).trans (pow_le_pow_left₀ (hvMin0 k) (hv k).1 2),
      (pow_le_pow_left₀ (abs_nonneg _) (hv k).2 2).trans (hvMax k)⟩
  · intro e
    obtain ⟨_, hp1, hp2, hq1, hq2, _, _⟩ := hbr e
    have hfl := acFlows_eq_jabrFlows_polarLift (net.branch e)
      |v (net.src e)| |v (net.dst e)| (θ (net.src e)) (θ (net.dst e))
    exact ⟨hp1.trans hfl.1, hp2.trans hfl.2.1, hq1.trans hfl.2.2.1, hq2.trans hfl.2.2.2⟩
  · intro e
    obtain ⟨_, _, _, _, _, hcur1, hcur2⟩ := hbr e
    have hcons : c e ^ 2 + s e ^ 2 = vSq (net.src e) * vSq (net.dst e) := by
      simp only [c, s, vSq, neg_sq]
      exact ProperCone.polarLiftCos_sq_add_polarLiftSin_sq
        |v (net.src e)| |v (net.dst e)| (θ (net.src e)) (θ (net.dst e))
    exact ⟨hcons.le, hcur1, hcur2⟩

/-- Specialization of `acFlowRegion_subset_jabrFlowRegion` to `PowerNetwork.ofPolarBounds`. -/
theorem acFlowRegion_subset_jabrFlowRegion_ofPolarBounds {B E G L : Type*}
    (src dst : E → B) (genBus : G → B) (loadBus : L → B) (vMin vMax : B → ℝ)
    (branch : E → BranchParams) (hvMin0 : ∀ k : B, 0 ≤ vMin k) :
    acFlowRegion (PowerNetwork.ofPolarBounds src dst genBus loadBus vMin vMax branch) ⊆
      jabrFlowRegion (PowerNetwork.ofPolarBounds src dst genBus loadBus vMin vMax branch) :=
  acFlowRegion_subset_jabrFlowRegion hvMin0 (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

/-- **Polyhedrality of $\mathrm{Rel}(\mathcal{Q}^{\text{Jabr}})$**: for finite bus and branch types,
the linear relaxation `jabrLinearRelaxRegion net` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_jabrLinearRelaxRegion {B E G L : Type*} [Finite B] [Finite E]
    (net : PowerNetwork B E G L) :
    TauCeti.IsConvexPolyhedron (jabrLinearRelaxRegion net) := by
  let vSqMap : JabrLiftedState B E →L[ℝ] (B → ℝ) :=
    (ContinuousLinearMap.fst ℝ (B → ℝ) ((E → ℝ) × (E → ℝ))).comp
      (ContinuousLinearMap.snd ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ)))
  let cMap (e : E) : JabrLiftedState B E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj e).comp
      ((ContinuousLinearMap.fst ℝ (E → ℝ) (E → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ (B → ℝ) ((E → ℝ) × (E → ℝ))).comp
          (ContinuousLinearMap.snd ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ)))))
  let sMap (e : E) : JabrLiftedState B E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj e).comp
      ((ContinuousLinearMap.snd ℝ (E → ℝ) (E → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ (B → ℝ) ((E → ℝ) × (E → ℝ))).comp
          (ContinuousLinearMap.snd ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ)))))
  let fProj (e : E) : JabrLiftedState B E →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.proj e).comp
      (ContinuousLinearMap.fst ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ)))
  let resMap : JabrLiftedState B E →L[ℝ] (E × Fin 4 → ℝ) :=
    ContinuousLinearMap.pi fun ⟨e, idx⟩ ↦
      let bp := net.branch e
      let vk := (ContinuousLinearMap.proj (net.src e)).comp vSqMap
      let vm := (ContinuousLinearMap.proj (net.dst e)).comp vSqMap
      match idx with
      | 0 => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp (fProj e) -
          (bp.gFF • vk + bp.gFT • cMap e + bp.bFT • sMap e)
      | 1 => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp (fProj e)) -
          (bp.gTT • vm + bp.gTF • cMap e - bp.bTF • sMap e)
      | 2 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp (fProj e))) -
          ((-bp.bFF) • vk + bp.bFT • cMap e - bp.gFT • sMap e)
      | 3 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp (fProj e))) -
          ((-bp.bTT) • vm + bp.bTF • cMap e + bp.gTF • sMap e)
  have hbox : TauCeti.IsConvexPolyhedron
      (vSqMap.toContinuousAffineMap ⁻¹' Set.pi Set.univ fun k ↦
        Set.Icc (net.vSqMin k) (net.vSqMax k)) :=
    (TauCeti.isConvexPolyhedron_pi_Icc net.vSqMin net.vSqMax).preimage vSqMap.toContinuousAffineMap
  have heq : TauCeti.IsConvexPolyhedron
      (resMap.toContinuousAffineMap ⁻¹' Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 0) :=
    (TauCeti.isConvexPolyhedron_pi_Icc (fun _ : E × Fin 4 ↦ (0 : ℝ)) fun _ ↦ 0).preimage
      resMap.toContinuousAffineMap
  convert hbox.inter heq using 1
  ext w
  simp only [mem_jabrLinearRelaxRegion_iff, isJabrLinearWitness_iff, Set.mem_inter_iff,
    Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.Icc_self,
    Set.mem_singleton_iff, Prod.forall, Fin.forall_fin_succ, Fin.isValue]
  exact and_congr_right' <| forall_congr' fun e ↦ by
    change (_ ∧ _ ∧ _ ∧ _) ↔
      w.flow.pFwd e - jabrActiveFwd (net.branch e) (w.vSq (net.src e)) (w.cLift e) (w.sLift e) =
          0 ∧
        w.flow.pRev e - jabrActiveRev (net.branch e) (w.vSq (net.dst e)) (w.cLift e) (w.sLift e) =
          0 ∧
        w.flow.qFwd e -
            jabrReactiveFwd (net.branch e) (w.vSq (net.src e)) (w.cLift e) (w.sLift e) = 0 ∧
        w.flow.qRev e -
            jabrReactiveRev (net.branch e) (w.vSq (net.dst e)) (w.cLift e) (w.sLift e) = 0 ∧
        ∀ i : Fin 0, resMap w (e, i.succ.succ.succ.succ) = 0
    simp only [sub_eq_zero]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4, fun i ↦ Fin.elim0 i⟩,
      fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Convexity of the linear relaxation `jabrLinearRelaxRegion net`. -/
theorem convex_jabrLinearRelaxRegion {B E G L : Type*} (net : PowerNetwork B E G L) :
    Convex ℝ (jabrLinearRelaxRegion net) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun k ↦ convex_Icc (net.vSqMin k) (net.vSqMax k) (hw₁.1 k) (hw₂.1 k) ha hb hab,
    fun e ↦ ?_⟩
  obtain ⟨hp1₁, hp2₁, hq1₁, hq2₁⟩ := hw₁.2 e; obtain ⟨hp1₂, hp2₂, hq1₂, hq2₂⟩ := hw₂.2 e
  change a * w₁.flow.pFwd e + b * w₂.flow.pFwd e =
      jabrActiveFwd (net.branch e) (a * w₁.vSq (net.src e) + b * w₂.vSq (net.src e))
        (a * w₁.cLift e + b * w₂.cLift e) (a * w₁.sLift e + b * w₂.sLift e) ∧
    a * w₁.flow.pRev e + b * w₂.flow.pRev e =
      jabrActiveRev (net.branch e) (a * w₁.vSq (net.dst e) + b * w₂.vSq (net.dst e))
        (a * w₁.cLift e + b * w₂.cLift e) (a * w₁.sLift e + b * w₂.sLift e) ∧
    a * w₁.flow.qFwd e + b * w₂.flow.qFwd e =
      jabrReactiveFwd (net.branch e) (a * w₁.vSq (net.src e) + b * w₂.vSq (net.src e))
        (a * w₁.cLift e + b * w₂.cLift e) (a * w₁.sLift e + b * w₂.sLift e) ∧
    a * w₁.flow.qRev e + b * w₂.flow.qRev e =
      jabrReactiveRev (net.branch e) (a * w₁.vSq (net.dst e) + b * w₂.vSq (net.dst e))
        (a * w₁.cLift e + b * w₂.cLift e) (a * w₁.sLift e + b * w₂.sLift e)
  rw [hp1₁, hp1₂, hp2₁, hp2₂, hq1₁, hq1₂, hq2₁, hq2₂]
  simp only [jabrActiveFwd_apply, jabrActiveRev_apply, jabrReactiveFwd_apply, jabrReactiveRev_apply]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- **Convexity of the lifted Jabr SOCP region**: when `0 ≤ (net.branch e).maxCurrentSq` for all
branches, `jabrLiftedRegion net` is convex, proved via `ProperCone.convex_rotatedQuadraticCone`. -/
theorem convex_jabrLiftedRegion {B E G L : Type*} {net : PowerNetwork B E G L}
    (hcur : ∀ e : E, 0 ≤ (net.branch e).maxCurrentSq) :
    Convex ℝ (jabrLiftedRegion net) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨convex_jabrLinearRelaxRegion net hw₁.1 hw₂.1 ha hb hab,
    fun k ↦ add_nonneg (mul_nonneg ha (hw₁.2.1 k)) (mul_nonneg hb (hw₂.2.1 k)), fun e ↦ ?_⟩
  let bp := net.branch e; let k := net.src e; let m := net.dst e
  obtain ⟨hj₁, hc1₁, hc2₁⟩ := hw₁.2.2 e; obtain ⟨hj₂, hc1₂, hc2₂⟩ := hw₂.2.2 e
  have hrotJ := ProperCone.convex_rotatedQuadraticCone
    (x := (w₁.cLift e, w₁.sLift e, w₁.vSq k, w₁.vSq m)) ⟨hw₁.2.1 k, hw₁.2.1 m, hj₁⟩
    (y := (w₂.cLift e, w₂.sLift e, w₂.vSq k, w₂.vSq m)) ⟨hw₂.2.1 k, hw₂.2.1 m, hj₂⟩ ha hb hab
  have hrotC1 := ProperCone.convex_rotatedQuadraticCone
    (x := (w₁.flow.pFwd e, w₁.flow.qFwd e, bp.maxCurrentSq, w₁.vSq k)) ⟨hcur e, hw₁.2.1 k, hc1₁⟩
    (y := (w₂.flow.pFwd e, w₂.flow.qFwd e, bp.maxCurrentSq, w₂.vSq k)) ⟨hcur e, hw₂.2.1 k, hc1₂⟩
    ha hb hab
  have hrotC2 := ProperCone.convex_rotatedQuadraticCone
    (x := (w₁.flow.pRev e, w₁.flow.qRev e, bp.maxCurrentSq, w₁.vSq m)) ⟨hcur e, hw₁.2.1 m, hc2₁⟩
    (y := (w₂.flow.pRev e, w₂.flow.qRev e, bp.maxCurrentSq, w₂.vSq m)) ⟨hcur e, hw₂.2.1 m, hc2₂⟩
    ha hb hab
  have hcur_comb : a * bp.maxCurrentSq + b * bp.maxCurrentSq = bp.maxCurrentSq := by
    rw [← add_mul, hab, one_mul]
  change (a * w₁.cLift e + b * w₂.cLift e) ^ 2 + (a * w₁.sLift e + b * w₂.sLift e) ^ 2 ≤
      (a * w₁.vSq k + b * w₂.vSq k) * (a * w₁.vSq m + b * w₂.vSq m) ∧
    (a * w₁.flow.pFwd e + b * w₂.flow.pFwd e) ^ 2 +
        (a * w₁.flow.qFwd e + b * w₂.flow.qFwd e) ^ 2 ≤
      bp.maxCurrentSq * (a * w₁.vSq k + b * w₂.vSq k) ∧
    (a * w₁.flow.pRev e + b * w₂.flow.pRev e) ^ 2 +
        (a * w₁.flow.qRev e + b * w₂.flow.qRev e) ^ 2 ≤
      bp.maxCurrentSq * (a * w₁.vSq m + b * w₂.vSq m)
  exact ⟨by simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
      hrotJ.2.2,
    by simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hcur_comb] using
      hrotC1.2.2,
    by simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hcur_comb] using
      hrotC2.2.2⟩

/-- **Convexity of $\mathcal{Q}^{\text{Jabr}}$**: when `0 ≤ (net.branch e).maxCurrentSq` for all
branches, the projected Jabr power-flow region `jabrFlowRegion net` is convex in `BranchFlow E`. -/
theorem convex_jabrFlowRegion {B E G L : Type*} {net : PowerNetwork B E G L}
    (hcur : ∀ e : E, 0 ≤ (net.branch e).maxCurrentSq) :
    Convex ℝ (jabrFlowRegion net) :=
  (convex_jabrLiftedRegion hcur).linear_image
    (LinearMap.fst ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ)))

/-- **Strict relaxation witness**: on `twoBusNet`, `twoBusMidFlow` belongs to
`jabrFlowRegion twoBusNet` yet not to `acFlowRegion twoBusNet`, demonstrating
$\mathcal{Q}^{\text{AC}} \subsetneq \mathcal{Q}^{\text{Jabr}}$. -/
theorem twoBusMidFlow_mem_jabrFlowRegion_and_notMem_acFlowRegion :
    twoBusMidFlow ∈ jabrFlowRegion twoBusNet ∧ twoBusMidFlow ∉ acFlowRegion twoBusNet := by
  have hsub : acFlowRegion twoBusNet ⊆ jabrFlowRegion twoBusNet :=
    acFlowRegion_subset_jabrFlowRegion_ofPolarBounds
      (fun _ ↦ 0) (fun _ ↦ 1) Empty.elim Empty.elim (fun _ ↦ 1) (fun _ ↦ 1) _ (fun _ ↦ zero_le_one)
  have hconv : Convex ℝ (jabrFlowRegion twoBusNet) :=
    convex_jabrFlowRegion fun _ ↦ by norm_num [twoBusNet, PowerNetwork.ofPolarBounds]
  exact ⟨hconv (hsub twoBusZeroFlow_mem_acFlowRegion)
      (hsub twoBusQuarterTurnFlow_mem_acFlowRegion) (by norm_num) (by norm_num) (by norm_num),
    twoBusMidFlow_notMem_acFlowRegion⟩

/-! ### 5. DC-OPF linear approximation ($\mathcal{Q}^{\text{DC}}$) -/

/-- DC-OPF witness predicate: phase angles $\theta : B \to \mathbb{R}$ satisfy branch phase-angle
bounds $|\theta_k - \theta_m| \le \overline{\Delta}_{km}$, lossless linear active power equations
$P_{km} = B_{km}(\theta_k - \theta_m)$ and $P_{mk} = B_{km}(\theta_m - \theta_k)$, zero reactive
flows $Q_{km} = Q_{mk} = 0$, and thermal bounds $P_{km}^2, P_{mk}^2 \le \overline{i}_{km}^2$. -/
def IsDCWitness {B E G L : Type*} (net : PowerNetwork B E G L)
    (θ : B → ℝ) (f : BranchFlow E) : Prop :=
  ∀ e : E,
    let bp := net.branch e; let k := net.src e; let m := net.dst e
    |θ k - θ m| ≤ bp.maxAngleDiff ∧ f.pFwd e = bp.bFT * (θ k - θ m) ∧
      f.pRev e = bp.bFT * (θ m - θ k) ∧ f.qFwd e = 0 ∧ f.qRev e = 0 ∧
      f.pFwd e ^ 2 ≤ bp.maxCurrentSq ∧ f.pRev e ^ 2 ≤ bp.maxCurrentSq

@[simp, grind =] lemma isDCWitness_iff {B E G L : Type*} (net : PowerNetwork B E G L)
    (θ : B → ℝ) (f : BranchFlow E) :
    IsDCWitness net θ f ↔ ∀ e : E,
      let bp := net.branch e; let k := net.src e; let m := net.dst e
      |θ k - θ m| ≤ bp.maxAngleDiff ∧ f.pFwd e = bp.bFT * (θ k - θ m) ∧
        f.pRev e = bp.bFT * (θ m - θ k) ∧ f.qFwd e = 0 ∧ f.qRev e = 0 ∧
        f.pFwd e ^ 2 ≤ bp.maxCurrentSq ∧ f.pRev e ^ 2 ≤ bp.maxCurrentSq := Iff.rfl

/-- Lifted DC-OPF region in `BranchFlow E × (B → ℝ)`. -/
def dcLiftedRegion {B E G L : Type*} (net : PowerNetwork B E G L) :
    Set (BranchFlow E × (B → ℝ)) := {p | IsDCWitness net p.2 p.1}

/-- Projected DC-OPF branch power-flow region $\mathcal{Q}^{\text{DC}} \subseteq
\mathrm{BranchFlow}(E)$. -/
def dcFlowRegion {B E G L : Type*} (net : PowerNetwork B E G L) : Set (BranchFlow E) :=
  {f | ∃ θ : B → ℝ, IsDCWitness net θ f}

lemma dcFlowRegion_def {B E G L : Type*} (net : PowerNetwork B E G L) :
    dcFlowRegion net = {f | ∃ θ : B → ℝ, IsDCWitness net θ f} := by rfl

@[simp, grind =] lemma mem_dcFlowRegion_iff {B E G L : Type*} (net : PowerNetwork B E G L)
    (f : BranchFlow E) :
    f ∈ dcFlowRegion net ↔ ∃ θ : B → ℝ, IsDCWitness net θ f := Iff.rfl

/-- Every branch flow in `dcFlowRegion net` is lossless ($P_{km} + P_{mk} = 0$) and reactive-free
($Q_{km} = Q_{mk} = 0$). -/
theorem dcFlowRegion_lossless_and_zero_reactive {B E G L : Type*}
    {net : PowerNetwork B E G L} {f : BranchFlow E} (hf : f ∈ dcFlowRegion net) (e : E) :
    f.pFwd e + f.pRev e = 0 ∧ f.qFwd e = 0 ∧ f.qRev e = 0 := by
  obtain ⟨θ, hθ⟩ := hf; obtain ⟨_, hp1, hp2, hq1, hq2, _, _⟩ := hθ e
  exact ⟨by rw [hp1, hp2]; ring, hq1, hq2⟩

/-- Convexity of the lifted DC-OPF region `dcLiftedRegion net`. -/
theorem convex_dcLiftedRegion {B E G L : Type*} (net : PowerNetwork B E G L) :
    Convex ℝ (dcLiftedRegion net) := by
  rintro ⟨f₁, θ₁⟩ h₁ ⟨f₂, θ₂⟩ h₂ a b ha hb hab e
  obtain ⟨hang₁, hp1₁, hp2₁, hq1₁, hq2₁, hc1₁, hc2₁⟩ := h₁ e
  obtain ⟨hang₂, hp1₂, hp2₂, hq1₂, hq2₂, hc1₂, hc2₂⟩ := h₂ e
  let bp := net.branch e; let k := net.src e; let m := net.dst e
  have hsq_conv {u v C : ℝ} (hu : u ^ 2 ≤ C) (hv : v ^ 2 ≤ C) : (a * u + b * v) ^ 2 ≤ C := by
    have hC0 : 0 ≤ C := (sq_nonneg u).trans hu
    have hu' : |u| ≤ Real.sqrt C := (sq_le_sq₀ (abs_nonneg u) (Real.sqrt_nonneg C)).mp
      ((sq_abs u).trans_le (hu.trans_eq (Real.sq_sqrt hC0).symm))
    have hv' : |v| ≤ Real.sqrt C := (sq_le_sq₀ (abs_nonneg v) (Real.sqrt_nonneg C)).mp
      ((sq_abs v).trans_le (hv.trans_eq (Real.sq_sqrt hC0).symm))
    have habs : |a * u + b * v| ≤ Real.sqrt C := (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact (add_le_add (mul_le_mul_of_nonneg_left hu' ha)
        (mul_le_mul_of_nonneg_left hv' hb)).trans_eq (by rw [← add_mul, hab, one_mul])
    exact (sq_abs _).symm.trans_le
      (((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg C)).mpr habs).trans_eq (Real.sq_sqrt hC0))
  have hang_comb : |(a * θ₁ k + b * θ₂ k) - (a * θ₁ m + b * θ₂ m)| ≤ bp.maxAngleDiff := by
    have heq : (a * θ₁ k + b * θ₂ k) - (a * θ₁ m + b * θ₂ m) =
        a * (θ₁ k - θ₁ m) + b * (θ₂ k - θ₂ m) := by ring
    rw [heq]; exact (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact (add_le_add (mul_le_mul_of_nonneg_left hang₁ ha)
        (mul_le_mul_of_nonneg_left hang₂ hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  change |(a * θ₁ k + b * θ₂ k) - (a * θ₁ m + b * θ₂ m)| ≤ bp.maxAngleDiff ∧
    a * f₁.pFwd e + b * f₂.pFwd e = bp.bFT * ((a * θ₁ k + b * θ₂ k) - (a * θ₁ m + b * θ₂ m)) ∧
    a * f₁.pRev e + b * f₂.pRev e = bp.bFT * ((a * θ₁ m + b * θ₂ m) - (a * θ₁ k + b * θ₂ k)) ∧
    a * f₁.qFwd e + b * f₂.qFwd e = 0 ∧ a * f₁.qRev e + b * f₂.qRev e = 0 ∧
    (a * f₁.pFwd e + b * f₂.pFwd e) ^ 2 ≤ bp.maxCurrentSq ∧
    (a * f₁.pRev e + b * f₂.pRev e) ^ 2 ≤ bp.maxCurrentSq
  exact ⟨hang_comb, by rw [hp1₁, hp1₂]; ring, by rw [hp2₁, hp2₂]; ring,
    by rw [hq1₁, hq1₂]; ring, by rw [hq2₁, hq2₂]; ring, hsq_conv hc1₁ hc1₂, hsq_conv hc2₁ hc2₂⟩

/-- **Convexity of $\mathcal{Q}^{\text{DC}}$**: `dcFlowRegion net` is convex in `BranchFlow E`. -/
theorem convex_dcFlowRegion {B E G L : Type*} (net : PowerNetwork B E G L) :
    Convex ℝ (dcFlowRegion net) := by
  let proj : BranchFlow E × (B → ℝ) →ₗ[ℝ] BranchFlow E := LinearMap.fst ℝ (BranchFlow E) (B → ℝ)
  have hEq : dcFlowRegion net = proj '' dcLiftedRegion net := by
    ext f; simp [dcFlowRegion, dcLiftedRegion, proj]
  rw [hEq]; exact (convex_dcLiftedRegion net).linear_image proj

/-- **Polyhedrality of $\mathcal{Q}^{\text{DC}}$**: for finite bus and branch types, the projected
DC-OPF region `dcFlowRegion net` is a `TauCeti.IsConvexPolyhedron`, proved via Fourier–Motzkin
duality (`Matrix.exists_mulVec_le_iff_not_exists_dual`), Minkowski–Weyl finite cone generation
(`PointedCone.DualFG.fg`), and `TauCeti.isConvexPolyhedron_pi_Icc`. -/
theorem isConvexPolyhedron_dcFlowRegion {B E G L : Type*} [Finite B] [Finite E]
    (net : PowerNetwork B E G L) :
    TauCeti.IsConvexPolyhedron (dcFlowRegion net) := by
  by_cases hne : (dcFlowRegion net).Nonempty
  · cases nonempty_fintype B; cases nonempty_fintype E; classical
    obtain ⟨f₀, θ₀, hθ₀⟩ := hne
    have hcur0 (e : E) : 0 ≤ (net.branch e).maxCurrentSq :=
      (sq_nonneg _).trans (hθ₀ e).2.2.2.2.2.1
    let M := (E ⊕ E) ⊕ (E ⊕ E)
    let diffRow (e : E) : B → ℝ := fun k ↦
      (if k = net.src e then 1 else 0) - (if k = net.dst e then 1 else 0)
    have hdiff_dot (e : E) (θ : B → ℝ) :
        dotProduct (diffRow e) θ = θ (net.src e) - θ (net.dst e) := by
      simp [diffRow, dotProduct, sub_mul]
    let D : Matrix M B ℝ := Matrix.of fun i k ↦ match i with
      | Sum.inl (Sum.inl e) => diffRow e k
      | Sum.inl (Sum.inr e) => -diffRow e k
      | Sum.inr (Sum.inl e) => (net.branch e).bFT * diffRow e k
      | Sum.inr (Sum.inr e) => -((net.branch e).bFT * diffRow e k)
    let φ : M ⊕ (B ⊕ B) → Module.Dual ℝ (M → ℝ) :=
      Sum.elim (fun i ↦ LinearMap.proj i)
        (Sum.elim (fun k ↦ LinearMap.proj k ∘ₗ D.transpose.mulVecLin)
          (fun k ↦ -(LinearMap.proj k ∘ₗ D.transpose.mulVecLin)))
    let K : PointedCone ℝ (M → ℝ) :=
      PointedCone.dual (LinearMap.id : Module.Dual ℝ (M → ℝ) →ₗ[ℝ] Module.Dual ℝ (M → ℝ))
        (Set.range φ)
    have hK_mem (lam : M → ℝ) : lam ∈ K ↔ 0 ≤ lam ∧ Matrix.mulVec D.transpose lam = 0 := by
      rw [PointedCone.mem_dual]
      refine ⟨fun h ↦ ⟨fun i ↦ by simpa [φ] using h ⟨Sum.inl i, rfl⟩,
          funext fun k ↦ le_antisymm ?_ ?_⟩, ?_⟩
      · simpa [φ, Matrix.mulVec_transpose] using h ⟨Sum.inr (Sum.inr k), rfl⟩
      · simpa [φ, Matrix.mulVec_transpose] using h ⟨Sum.inr (Sum.inl k), rfl⟩
      · rintro ⟨hnn, hD⟩ _ ⟨i | (k | k), rfl⟩
        · exact hnn i
        · simp [φ, ← Matrix.mulVec_transpose, hD]
        · simp [φ, ← Matrix.mulVec_transpose, hD]
    have hK_dfg : K.DualFG (LinearMap.id : Module.Dual ℝ (M → ℝ) →ₗ[ℝ] Module.Dual ℝ (M → ℝ)) :=
      PointedCone.DualFG.dual_of_finite LinearMap.id (Set.finite_range φ)
    obtain ⟨R, hR⟩ := hK_dfg.fg
    let rhs (f : BranchFlow E) : M → ℝ := fun i ↦ match i with
      | Sum.inl (Sum.inl e) => (net.branch e).maxAngleDiff
      | Sum.inl (Sum.inr e) => (net.branch e).maxAngleDiff
      | Sum.inr (Sum.inl e) => f.pFwd e
      | Sum.inr (Sum.inr e) => -f.pFwd e
    have hexists_iff (f : BranchFlow E) :
        (∃ θ : B → ℝ, Matrix.mulVec D θ ≤ rhs f) ↔
          ∀ r : R, -(dotProduct r.1 (rhs f)) ≤ 0 := by
      rw [D.exists_mulVec_le_iff_not_exists_dual (rhs f)]; push Not
      refine ⟨fun h r ↦ neg_nonpos.mpr ?_, fun h lam hnn hDt ↦ ?_⟩
      · have hrK : r.1 ∈ K := by rw [← hR]; exact Submodule.subset_span r.2
        exact h r.1 ((hK_mem r.1).mp hrK).1 ((hK_mem r.1).mp hrK).2
      · have hlamR : lam ∈ Submodule.span (Nonneg ℝ) (R : Set (M → ℝ)) := by
          rw [hR]; exact (hK_mem lam).mpr ⟨hnn, hDt⟩
        refine Submodule.span_induction (p := fun y _ ↦ 0 ≤ dotProduct y (rhs f))
          (fun y hy ↦ neg_nonpos.mp (h ⟨y, hy⟩)) (by simp)
          (fun y₁ y₂ _ _ ih₁ ih₂ ↦ by rw [add_dotProduct]; exact add_nonneg ih₁ ih₂)
          (fun t y _ ih ↦ by
            rw [← Nonneg.coe_smul, smul_dotProduct, smul_eq_mul]; exact mul_nonneg t.2 ih) hlamR
    let pFwdCLM (e : E) : BranchFlow E →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp (ContinuousLinearMap.proj e)
    let rayCLM (r : R) : BranchFlow E →L[ℝ] ℝ :=
      ∑ e : E, (r.1 (Sum.inr (Sum.inr e)) - r.1 (Sum.inr (Sum.inl e))) • pFwdCLM e
    let rayConst (r : R) : ℝ :=
      ∑ e : E, (r.1 (Sum.inl (Sum.inl e)) + r.1 (Sum.inl (Sum.inr e))) *
        (net.branch e).maxAngleDiff
    let rayAff (r : R) : BranchFlow E →ᴬ[ℝ] ℝ :=
      (rayCLM r).toContinuousAffineMap - ContinuousAffineMap.const ℝ (BranchFlow E) (rayConst r)
    have hrayAff (r : R) (f : BranchFlow E) : rayAff r f = -(dotProduct r.1 (rhs f)) := by
      have hclm : rayCLM r f =
          ∑ e : E, (r.1 (Sum.inr (Sum.inr e)) - r.1 (Sum.inr (Sum.inl e))) * f.pFwd e := by
        simp [rayCLM, pFwdCLM, BranchFlow.pFwd]
      have hdot : dotProduct r.1 (rhs f) =
          (∑ e : E, r.1 (Sum.inl (Sum.inl e)) * (net.branch e).maxAngleDiff +
            ∑ e : E, r.1 (Sum.inl (Sum.inr e)) * (net.branch e).maxAngleDiff) +
          (∑ e : E, r.1 (Sum.inr (Sum.inl e)) * f.pFwd e +
            -(∑ e : E, r.1 (Sum.inr (Sum.inr e)) * f.pFwd e)) := by
        rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp [rhs]
      change rayCLM r f - rayConst r = -dotProduct r.1 (rhs f)
      rw [hclm, hdot]
      simp only [rayConst, ← sub_eq_add_neg, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    let boxMap : BranchFlow E →L[ℝ] (E × Fin 4 → ℝ) :=
      ContinuousLinearMap.pi fun ⟨e, idx⟩ ↦
        let pr := ContinuousLinearMap.proj (R := ℝ) e
        match idx with
        | 0 => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp pr) +
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp pr
        | 1 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp pr))
        | 2 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp pr))
        | 3 => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp pr
    let lo : E × Fin 4 → ℝ := fun ⟨e, idx⟩ ↦
      if idx = 3 then -Real.sqrt (net.branch e).maxCurrentSq else 0
    let hi : E × Fin 4 → ℝ := fun ⟨e, idx⟩ ↦
      if idx = 3 then Real.sqrt (net.branch e).maxCurrentSq else 0
    have hpoly_box : TauCeti.IsConvexPolyhedron
        (boxMap.toContinuousAffineMap ⁻¹' Set.pi Set.univ fun p ↦ Set.Icc (lo p) (hi p)) :=
      (TauCeti.isConvexPolyhedron_pi_Icc lo hi).preimage boxMap.toContinuousAffineMap
    have hpoly_ang : TauCeti.IsConvexPolyhedron {f | ∀ r : R, rayAff r f ≤ 0} :=
      TauCeti.isConvexPolyhedron_setOf_forall rayAff
    convert hpoly_box.inter hpoly_ang using 1
    ext f
    simp only [mem_dcFlowRegion_iff, isDCWitness_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_ofPred_eq, hrayAff, ← hexists_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Prod.forall, Fin.forall_fin_succ, Fin.isValue, Pi.le_def]
    have hD_apply (θ : B → ℝ) (e : E) :
        Matrix.mulVec D θ (Sum.inl (Sum.inl e)) = θ (net.src e) - θ (net.dst e) ∧
          Matrix.mulVec D θ (Sum.inl (Sum.inr e)) = -(θ (net.src e) - θ (net.dst e)) ∧
          Matrix.mulVec D θ (Sum.inr (Sum.inl e)) =
            (net.branch e).bFT * (θ (net.src e) - θ (net.dst e)) ∧
          Matrix.mulVec D θ (Sum.inr (Sum.inr e)) =
            -((net.branch e).bFT * (θ (net.src e) - θ (net.dst e))) := by
      refine ⟨by simpa [D, Matrix.mulVec] using hdiff_dot e θ, ?_, ?_, ?_⟩
      · change dotProduct (-diffRow e) θ = _; rw [neg_dotProduct, hdiff_dot]
      · change dotProduct (fun k ↦ (net.branch e).bFT * diffRow e k) θ = _
        rw [← hdiff_dot]; simp [dotProduct, Finset.mul_sum, mul_assoc]
      · change dotProduct (fun k ↦ -((net.branch e).bFT * diffRow e k)) θ = _
        rw [← hdiff_dot]; simp [dotProduct, Finset.mul_sum, mul_assoc, Finset.sum_neg_distrib]
    constructor
    · rintro ⟨θ, hθ⟩
      refine ⟨fun e ↦ ?_, θ, fun i ↦ ?_⟩
      · obtain ⟨_, hp1, hp2, hq1, hq2, hc1, _⟩ := hθ e
        obtain ⟨h1, h2⟩ := abs_le.mp ((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
          ((sq_abs _).trans_le (hc1.trans_eq (Real.sq_sqrt (hcur0 e)).symm)))
        refine ⟨?_, ?_, ?_, ?_, fun i ↦ Fin.elim0 i⟩
        · change 0 ≤ f.pRev e + f.pFwd e ∧ f.pRev e + f.pFwd e ≤ 0; exact ⟨by linarith, by linarith⟩
        · change 0 ≤ f.qFwd e ∧ f.qFwd e ≤ 0; exact ⟨hq1.ge, hq1.le⟩
        · change 0 ≤ f.qRev e ∧ f.qRev e ≤ 0; exact ⟨hq2.ge, hq2.le⟩
        · change -Real.sqrt (net.branch e).maxCurrentSq ≤ f.pFwd e ∧
            f.pFwd e ≤ Real.sqrt (net.branch e).maxCurrentSq
          exact ⟨h1, h2⟩
      · rcases i with (e | e) | (e | e)
        · rw [(hD_apply θ e).1]; exact (abs_le.mp (hθ e).1).2
        · rw [(hD_apply θ e).2.1]; exact neg_le.mpr (abs_le.mp (hθ e).1).1
        · rw [(hD_apply θ e).2.2.1]; exact (hθ e).2.1.ge
        · rw [(hD_apply θ e).2.2.2]; exact neg_le_neg (hθ e).2.1.le
    · rintro ⟨hbox, θ, hDθ⟩
      refine ⟨θ, fun e ↦ ?_⟩
      obtain ⟨hb0, hb1, hb2, hb3, _⟩ := hbox e
      change 0 ≤ f.pRev e + f.pFwd e ∧ f.pRev e + f.pFwd e ≤ 0 at hb0
      change 0 ≤ f.qFwd e ∧ f.qFwd e ≤ 0 at hb1
      change 0 ≤ f.qRev e ∧ f.qRev e ≤ 0 at hb2
      change -Real.sqrt (net.branch e).maxCurrentSq ≤ f.pFwd e ∧
        f.pFwd e ≤ Real.sqrt (net.branch e).maxCurrentSq at hb3
      have hprev : f.pRev e = -f.pFwd e := by linarith [hb0.1, hb0.2]
      have hsq : f.pFwd e ^ 2 ≤ (net.branch e).maxCurrentSq :=
        (sq_abs _).symm.trans_le (((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr
          (abs_le.mpr ⟨hb3.1, hb3.2⟩)).trans_eq (Real.sq_sqrt (hcur0 e)))
      have ha1 := hDθ (Sum.inl (Sum.inl e)); rw [(hD_apply θ e).1] at ha1
      have ha2 := hDθ (Sum.inl (Sum.inr e)); rw [(hD_apply θ e).2.1] at ha2
      have hp1 := hDθ (Sum.inr (Sum.inl e)); rw [(hD_apply θ e).2.2.1] at hp1
      have hp2 := hDθ (Sum.inr (Sum.inr e)); rw [(hD_apply θ e).2.2.2] at hp2
      change _ ≤ (net.branch e).maxAngleDiff at ha1 ha2
      change _ ≤ f.pFwd e at hp1; change _ ≤ -f.pFwd e at hp2
      have hp_eq : f.pFwd e = (net.branch e).bFT * (θ (net.src e) - θ (net.dst e)) := by linarith
      exact ⟨abs_le.mpr ⟨neg_le.mp ha2, ha1⟩, hp_eq, by rw [hprev, hp_eq]; ring,
        le_antisymm hb1.2 hb1.1, le_antisymm hb2.2 hb2.1, hsq, by rw [hprev, neg_sq]; exact hsq⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    convert TauCeti.isConvexPolyhedron_setOf_le
      (ContinuousAffineMap.const ℝ (BranchFlow E) 1) using 1
    ext x
    simp

end Papers.arxiv_2504_09008

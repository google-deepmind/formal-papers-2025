module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Machado Pacheco, Pedro Marcolin
   Antunes, Eduardo Camponogara, Laio Oriel Seman, Vinícius Ramos Rosa, Bruno Ferreira Vieira,
   Cesar Longhi, "A relax-fix-and-exclude algorithm for an MINLP problem with multilinear
   interpolations", arXiv:2502.21249 (v2), https://arxiv.org/abs/2502.21249, DOI:
   https://doi.org/10.1007/s10898-026-01603-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_21249.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Offshore Oil Production Optimization (`arXiv:2502.21249v2`, Section 4)

Formalizes the steady-state offshore oil production optimization problem with subsea manifolds,
satellite wells, choke valves, gas-lift injection, and black-box Vertical Lift Performance (VLP)
curves, together with its structural network properties and exact reformulation as a
`MultilinearMINLP` instance under standard Lean axioms:

1. **Offshore network topology, VLP curves, and operational constraints**: component sum type
   `OilComp`, physical network model `OilNetwork`, well partition into `satelliteWells` and
   `manifoldWells`, decision state `OilState`, total oil objective `totalOilProd`, shared network
   constraints `OilBaseFeasible`, exact VLP feasibility `OilExactFeasible`, domain-bounded
   breakpoint grids `OilGrid`, and multilinearly interpolated VLP feasibility `OilInterpFeasible`.
2. **Physical and structural network theorems**: ratio-versus-bilinear mixture equivalence under
   positive liquid and oil rates, manifold total liquid conservation, inactive-well and
   inactive-manifold zero-flow theorems, manifold activation equivalence, active choke pressure
   ordering, and binary gas-lift switching bounds.
3. **Sub-grid projection and exact `MultilinearMINLP` embedding**: general sub-grid multilinear
   interpolation theorem `multilinearInterp_subRectGrid`, explicit state-vector equivalence
   `oilStateEquiv`, program construction `OilNetwork.toMultilinearMINLP`, unconditional domain
   properties `HasGridInDomain` and `IsClosed`, objective negating identity, and exact
   feasible-set equivalence `oilInterpFeasibleEquiv`.
4. **Non-degenerate offshore network witness**: concrete two-well, one-manifold offshore platform
   (`sampleOilNetwork`, `sampleOilGrid`, `sampleOilState`) with one satellite well and one
   manifold well, positive productivity indices, active lift-gas injection, non-constant nonlinear
   VLP curves, and strictly positive total oil production.

## Main declarations

- **Topology, states & feasibility**: `Papers.arxiv_2502_21249.OilComp`,
  `Papers.arxiv_2502_21249.OilNetwork`, `Papers.arxiv_2502_21249.OilState`,
  `Papers.arxiv_2502_21249.totalOilProd`, `Papers.arxiv_2502_21249.OilGrid`,
  `Papers.arxiv_2502_21249.OilBaseFeasible`, `Papers.arxiv_2502_21249.OilExactFeasible`,
  `Papers.arxiv_2502_21249.OilInterpFeasible`.
- **Structural network theorems**: `Papers.arxiv_2502_21249.mixture_bilinear_iff_ratios`,
  `Papers.arxiv_2502_21249.OilBaseFeasible.qLiq_manifold_eq_sum`,
  `Papers.arxiv_2502_21249.OilBaseFeasible.inactive_well_zero_flow`,
  `Papers.arxiv_2502_21249.OilBaseFeasible.inactive_manifold_zero_flow`,
  `Papers.arxiv_2502_21249.OilBaseFeasible.manifold_active_iff`,
  `Papers.arxiv_2502_21249.OilBaseFeasible.manifold_inactive_iff`,
  `Papers.arxiv_2502_21249.OilBaseFeasible.pDs_le_pUs_of_active`,
  `Papers.arxiv_2502_21249.OilBaseFeasible.choke_pressure_ordering`,
  `Papers.arxiv_2502_21249.OilBaseFeasible.qInj_eq_zero_of_tGL_zero`,
  `Papers.arxiv_2502_21249.OilBaseFeasible.qInj_mem_Icc_of_tGL_one`.
- **Embedding & witness**: `Papers.arxiv_2502_21249.multilinearInterp_subRectGrid`,
  `Papers.arxiv_2502_21249.oilStateEquiv`,
  `Papers.arxiv_2502_21249.OilNetwork.toMultilinearMINLP`,
  `Papers.arxiv_2502_21249.OilNetwork.oilInterpFeasible_iff_mem_origBoxFeasibleSet`,
  `Papers.arxiv_2502_21249.OilNetwork.origObj_encode_eq_neg_totalOilProd`,
  `Papers.arxiv_2502_21249.OilNetwork.oilInterpFeasibleEquiv`,
  `Papers.arxiv_2502_21249.exists_nontrivial_oilInterpFeasible_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.21249v2`):
- Section 4: platform schematic Figure 4, VLP curve $f_{\mathrm{us}}^c$, optimization model Eqs.
  (31a)–(31v), Footnote 3 inactive-well closure, and exact reformulation into Eq. (1) /
  ($\mathcal{P}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_21249

open Optimization Optimization.MultilinearInterp

/-! ### 1. Offshore network topology, VLP curves, and operational constraints -/

/-- Network component index: `Sum.inl w` denotes oil well $w \in \mathcal{W}$ and `Sum.inr m`
denotes subsea manifold $m \in \mathcal{M}$. -/
abbrev OilComp (nW nM : ℕ) : Type := Fin nW ⊕ Fin nM

/-- Physical parameters and routing topology of an offshore oil production network with `nW` oil
wells and `nM` subsea manifolds. -/
@[ext]
structure OilNetwork (nW nM : ℕ) where
  /-- Well routing: `none` for a satellite well connected directly to the platform separator, and
  `some m` for a well routed through subsea manifold `m`. -/
  wellConn : Fin nW → Option (Fin nM)
  /-- Component Vertical Lift Performance curve
  $f_{\mathrm{us}}^c(q_{\mathrm{liq}}^c, p_{\mathrm{ds}}^c, \mathrm{iglr}^c, \mathrm{gor}^c,
  \mathrm{wct}^c)$. -/
  vlpFunc : OilComp nW nM → (Fin 5 → ℝ) → ℝ
  /-- Well productivity index $\mathrm{PI}^w$. -/
  piIdx : Fin nW → ℝ
  /-- Well reservoir pressure $\overline{p}_{\mathrm{res}}^w$. -/
  pRes : Fin nW → ℝ
  /-- Maximum platform liquid processing capacity $\overline{q}_{\mathrm{liq}}^{\max}$. -/
  qLiqMax : ℝ
  /-- Maximum platform gas-lift injection capacity $\overline{q}_{\mathrm{inj}}^{\max}$. -/
  qInjMax : ℝ
  /-- Topside separator pressure $\overline{p}_{\mathrm{sep}}$. -/
  pSep : ℝ
  /-- Minimum operational lift-gas injection rate $\overline{q}_{\mathrm{inj,min}}^w$. -/
  qInjMin : Fin nW → ℝ
  /-- Maximum operational lift-gas injection rate $\overline{q}_{\mathrm{inj,max}}^w$. -/
  qInjMaxWell : Fin nW → ℝ
  /-- Deactivation pressure-drop constant $M$. -/
  bigM : ℝ

/-- Set $\mathcal{W}_{\mathrm{man}}^m$ of oil wells connected to subsea manifold `m`. -/
def OilNetwork.manifoldWells {nW nM : ℕ} (net : OilNetwork nW nM) (m : Fin nM) :
    Finset (Fin nW) :=
  Finset.univ.filter fun w ↦ net.wellConn w = some m

/-- Definitional equality for `OilNetwork.manifoldWells`. -/
lemma OilNetwork.manifoldWells_def {nW nM : ℕ} (net : OilNetwork nW nM) (m : Fin nM) :
    net.manifoldWells m = Finset.univ.filter fun w ↦ net.wellConn w = some m := by rfl

@[simp, grind =]
lemma OilNetwork.mem_manifoldWells_iff {nW nM : ℕ} {net : OilNetwork nW nM} {m : Fin nM}
    {w : Fin nW} : w ∈ net.manifoldWells m ↔ net.wellConn w = some m := by
  simp [manifoldWells_def]

/-- Set $\mathcal{W}_{\mathrm{sat}}$ of satellite wells connected directly to the platform
separator. -/
def OilNetwork.satelliteWells {nW nM : ℕ} (net : OilNetwork nW nM) : Finset (Fin nW) :=
  Finset.univ.filter fun w ↦ net.wellConn w = none

/-- Definitional equality for `OilNetwork.satelliteWells`. -/
lemma OilNetwork.satelliteWells_def {nW nM : ℕ} (net : OilNetwork nW nM) :
    net.satelliteWells = Finset.univ.filter fun w ↦ net.wellConn w = none := by rfl

@[simp, grind =]
lemma OilNetwork.mem_satelliteWells_iff {nW nM : ℕ} {net : OilNetwork nW nM} {w : Fin nW} :
    w ∈ net.satelliteWells ↔ net.wellConn w = none := by simp [satelliteWells_def]

/-- Satellite wells are disjoint from the connected wells of every subsea manifold. -/
theorem OilNetwork.disjoint_satelliteWells_manifoldWells {nW nM : ℕ} (net : OilNetwork nW nM)
    (m : Fin nM) : Disjoint net.satelliteWells (net.manifoldWells m) := by
  rw [Finset.disjoint_left]
  intro w hsat hman
  rw [net.mem_satelliteWells_iff] at hsat
  rw [net.mem_manifoldWells_iff, hsat] at hman
  cases hman

/-- Distinct subsea manifolds have disjoint connected-well sets. -/
theorem OilNetwork.disjoint_manifoldWells_of_ne {nW nM : ℕ} (net : OilNetwork nW nM)
    {m₁ m₂ : Fin nM} (hne : m₁ ≠ m₂) :
    Disjoint (net.manifoldWells m₁) (net.manifoldWells m₂) := by
  rw [Finset.disjoint_left]
  intro w h₁ h₂
  rw [net.mem_manifoldWells_iff] at h₁ h₂
  exact hne (Option.some.inj (h₁.symm.trans h₂))

/-- Every oil well is either a satellite well or routed to a unique subsea manifold:
$\mathcal{W} = \mathcal{W}_{\mathrm{sat}} \cup \bigcup_{m \in \mathcal{M}}
\mathcal{W}_{\mathrm{man}}^m$. -/
theorem OilNetwork.satelliteWells_union_biUnion_manifoldWells {nW nM : ℕ}
    (net : OilNetwork nW nM) :
    net.satelliteWells ∪ Finset.univ.biUnion net.manifoldWells = Finset.univ := by
  ext w
  simp only [Finset.mem_union, mem_satelliteWells_iff, Finset.mem_biUnion, Finset.mem_univ,
    mem_manifoldWells_iff, true_and, iff_true]
  cases net.wellConn w with
  | none => left; rfl
  | some m => right; exact ⟨m, rfl⟩

/-- Continuous flow/pressure/fraction variables and binary activation variables of an offshore oil
production network. -/
@[ext]
structure OilState (nW nM : ℕ) where
  /-- Component total liquid flow rate $q_{\mathrm{liq}}^c$. -/
  qLiq : OilComp nW nM → ℝ
  /-- Component water flow rate $q_{\mathrm{water}}^c$. -/
  qWater : OilComp nW nM → ℝ
  /-- Component oil flow rate $q_{\mathrm{oil}}^c$. -/
  qOil : OilComp nW nM → ℝ
  /-- Component produced-gas flow rate $q_{\mathrm{gas}}^c$. -/
  qGas : OilComp nW nM → ℝ
  /-- Component lift-gas injection rate $q_{\mathrm{inj}}^c$. -/
  qInj : OilComp nW nM → ℝ
  /-- Component upstream pressure $p_{\mathrm{us}}^c$. -/
  pUs : OilComp nW nM → ℝ
  /-- Component downstream pressure $p_{\mathrm{ds}}^c$. -/
  pDs : OilComp nW nM → ℝ
  /-- Component choke-valve pressure drop $\Delta p_{\mathrm{choke}}^c$. -/
  dpChoke : OilComp nW nM → ℝ
  /-- Component injected-gas-to-liquid ratio $\mathrm{iglr}^c$. -/
  iglr : OilComp nW nM → ℝ
  /-- Component gas-oil ratio $\mathrm{gor}^c$. -/
  gor : OilComp nW nM → ℝ
  /-- Component water-cut fraction $\mathrm{wct}^c$. -/
  wct : OilComp nW nM → ℝ
  /-- Component binary open/close indicator $y^c \in \{0, 1\}$. -/
  yComp : OilComp nW nM → ℝ
  /-- Well binary lift-gas operating indicator $t_{\mathrm{GL}}^w \in \{0, 1\}$. -/
  tGL : Fin nW → ℝ

/-- Indexed accessor for the `11` continuous component fields of `OilState`, ordered with the five
VLP arguments `(qLiq, pDs, iglr, gor, wct)` in `0..4` followed by
`(qWater, qOil, qGas, qInj, pUs, dpChoke)` in `5..10`. -/
def OilState.contField {nW nM : ℕ} (s : OilState nW nM) (f : Fin 11) (c : OilComp nW nM) : ℝ :=
  ![s.qLiq c, s.pDs c, s.iglr c, s.gor c, s.wct c,
    s.qWater c, s.qOil c, s.qGas c, s.qInj c, s.pUs c, s.dpChoke c] f

/-- Definitional equality for `OilState.contField`. -/
lemma OilState.contField_def {nW nM : ℕ} (s : OilState nW nM) (f : Fin 11) (c : OilComp nW nM) :
    s.contField f c = ![s.qLiq c, s.pDs c, s.iglr c, s.gor c, s.wct c,
      s.qWater c, s.qOil c, s.qGas c, s.qInj c, s.pUs c, s.dpChoke c] f := by rfl

@[simp, grind =] lemma OilState.contField_zero {nW nM : ℕ} (s : OilState nW nM)
    (c : OilComp nW nM) : s.contField 0 c = s.qLiq c := by rfl
@[simp, grind =] lemma OilState.contField_one {nW nM : ℕ} (s : OilState nW nM)
    (c : OilComp nW nM) : s.contField 1 c = s.pDs c := by rfl
@[simp, grind =] lemma OilState.contField_two {nW nM : ℕ} (s : OilState nW nM)
    (c : OilComp nW nM) : s.contField 2 c = s.iglr c := by rfl
@[simp, grind =] lemma OilState.contField_three {nW nM : ℕ} (s : OilState nW nM)
    (c : OilComp nW nM) : s.contField 3 c = s.gor c := by rfl
@[simp, grind =] lemma OilState.contField_four {nW nM : ℕ} (s : OilState nW nM)
    (c : OilComp nW nM) : s.contField 4 c = s.wct c := by rfl
@[simp, grind =] lemma OilState.contField_five {nW nM : ℕ} (s : OilState nW nM)
    (c : OilComp nW nM) : s.contField 5 c = s.qWater c := by rfl
@[simp, grind =] lemma OilState.contField_six {nW nM : ℕ} (s : OilState nW nM)
    (c : OilComp nW nM) : s.contField 6 c = s.qOil c := by rfl
@[simp, grind =] lemma OilState.contField_seven {nW nM : ℕ} (s : OilState nW nM)
    (c : OilComp nW nM) : s.contField 7 c = s.qGas c := by rfl
@[simp, grind =] lemma OilState.contField_eight {nW nM : ℕ} (s : OilState nW nM)
    (c : OilComp nW nM) : s.contField 8 c = s.qInj c := by rfl
@[simp, grind =] lemma OilState.contField_nine {nW nM : ℕ} (s : OilState nW nM)
    (c : OilComp nW nM) : s.contField 9 c = s.pUs c := by rfl
@[simp, grind =] lemma OilState.contField_ten {nW nM : ℕ} (s : OilState nW nM)
    (c : OilComp nW nM) : s.contField 10 c = s.dpChoke c := by rfl

/-- Total platform oil production $\sum_{w \in \mathcal{W}} q_{\mathrm{oil}}^w$. -/
def totalOilProd {nW nM : ℕ} (s : OilState nW nM) : ℝ := ∑ w : Fin nW, s.qOil (.inl w)

/-- Definitional equality for `totalOilProd`. -/
lemma totalOilProd_def {nW nM : ℕ} (s : OilState nW nM) :
    totalOilProd s = ∑ w : Fin nW, s.qOil (.inl w) := by rfl

@[simp, grind =]
lemma totalOilProd_apply {nW nM : ℕ} (s : OilState nW nM) :
    totalOilProd s = ∑ w : Fin nW, s.qOil (.inl w) := by rfl

/-- Domain-bounded one-dimensional breakpoint grids for all `11` continuous state fields on every
network component, with nonnegative lower breakpoints and water-cut upper breakpoints at most `1`.
-/
@[ext]
structure OilGrid (nW nM : ℕ) (dimsField : Fin 11 → OilComp nW nM → ℕ) where
  /-- Breakpoint grid for continuous field `f` on component `c`. -/
  axis : ∀ (f : Fin 11) (c : OilComp nW nM), BreakpointGrid (dimsField f c)
  /-- Nonnegativity of all minimum breakpoints ($\hat{x}_j^0 \ge 0$). -/
  minPoint_nonneg : ∀ (f : Fin 11) (c : OilComp nW nM), 0 ≤ (axis f c).minPoint
  /-- Water-cut upper bound $\hat{x}_{\mathrm{wct}^c}^{m} \le 1$. -/
  wct_maxPoint_le_one : ∀ c : OilComp nW nM, (axis 4 c).maxPoint ≤ 1

/-- Five-dimensional rectangular grid on the VLP arguments
$(q_{\mathrm{liq}}^c, p_{\mathrm{ds}}^c, \mathrm{iglr}^c, \mathrm{gor}^c, \mathrm{wct}^c)$ of
component `c`. -/
def OilGrid.vlpRectGrid {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (grids : OilGrid nW nM dimsField) (c : OilComp nW nM) :
    RectGrid 5 (fun k ↦ dimsField (Fin.castLE (by decide) k) c) :=
  ⟨fun k ↦ grids.axis (Fin.castLE (by decide) k) c⟩

/-- Definitional equality for `OilGrid.vlpRectGrid`. -/
lemma OilGrid.vlpRectGrid_def {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (grids : OilGrid nW nM dimsField) (c : OilComp nW nM) :
    grids.vlpRectGrid c = ⟨fun k ↦ grids.axis (Fin.castLE (by decide) k) c⟩ := by rfl

@[simp, grind =]
lemma OilGrid.vlpRectGrid_axis {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (grids : OilGrid nW nM dimsField) (c : OilComp nW nM) (k : Fin 5) :
    (grids.vlpRectGrid c).axis k = grids.axis (Fin.castLE (by decide) k) c := by rfl

/-- Shared operational, balance, inflow, choke, activation, and gas-lift constraints of the
offshore oil network (all constraints other than the VLP pressure-drop law). -/
def OilBaseFeasible {nW nM : ℕ} (net : OilNetwork nW nM) (s : OilState nW nM) : Prop :=
  (∀ c, 0 ≤ s.qLiq c ∧ 0 ≤ s.qWater c ∧ 0 ≤ s.qOil c ∧ 0 ≤ s.qGas c ∧ 0 ≤ s.qInj c ∧
      0 ≤ s.pUs c ∧ 0 ≤ s.pDs c ∧ 0 ≤ s.dpChoke c ∧ 0 ≤ s.iglr c ∧ 0 ≤ s.gor c ∧
      0 ≤ s.wct c ∧ s.wct c ≤ 1) ∧
    (∀ c, s.wct c * s.qLiq c = s.qWater c ∧ s.qOil c = s.qLiq c - s.qWater c ∧
      s.gor c * s.qOil c = s.qGas c ∧ s.iglr c * s.qLiq c = s.qInj c) ∧
    (∀ m, s.qOil (.inr m) = (∑ w ∈ net.manifoldWells m, s.qOil (.inl w)) ∧
      s.qWater (.inr m) = (∑ w ∈ net.manifoldWells m, s.qWater (.inl w)) ∧
      s.qGas (.inr m) = (∑ w ∈ net.manifoldWells m, s.qGas (.inl w)) ∧
      s.qInj (.inr m) = (∑ w ∈ net.manifoldWells m, s.qInj (.inl w))) ∧
    (∀ w, s.qLiq (.inl w) = net.piIdx w * (net.pRes w * s.yComp (.inl w) - s.pUs (.inl w))) ∧
    (∀ m, s.yComp (.inr m) ≤ (∑ w ∈ net.manifoldWells m, s.yComp (.inl w)) ∧
      ∀ w ∈ net.manifoldWells m, s.yComp (.inl w) ≤ s.yComp (.inr m)) ∧
    ((∑ w, s.qLiq (.inl w)) ≤ net.qLiqMax ∧ (∑ w, s.qInj (.inl w)) ≤ net.qInjMax) ∧
    ((∀ w, match net.wellConn w with
        | none => s.dpChoke (.inl w) = s.pDs (.inl w) - net.pSep
        | some m => s.dpChoke (.inl w) = s.pDs (.inl w) - s.pUs (.inr m)) ∧
      ∀ m, s.dpChoke (.inr m) = s.pDs (.inr m) - net.pSep) ∧
    (∀ c, -net.bigM * (1 - s.yComp c) ≤ s.pUs c - s.pDs c ∧ IsBinary (s.yComp c)) ∧
    (∀ w, s.tGL w * net.qInjMin w ≤ s.qInj (.inl w) ∧
      s.qInj (.inl w) ≤ s.tGL w * net.qInjMaxWell w ∧ IsBinary (s.tGL w))

/-- Definitional equality for `OilBaseFeasible`. -/
lemma oilBaseFeasible_def {nW nM : ℕ} (net : OilNetwork nW nM) (s : OilState nW nM) :
    OilBaseFeasible net s =
      ((∀ c, 0 ≤ s.qLiq c ∧ 0 ≤ s.qWater c ∧ 0 ≤ s.qOil c ∧ 0 ≤ s.qGas c ∧ 0 ≤ s.qInj c ∧
          0 ≤ s.pUs c ∧ 0 ≤ s.pDs c ∧ 0 ≤ s.dpChoke c ∧ 0 ≤ s.iglr c ∧ 0 ≤ s.gor c ∧
          0 ≤ s.wct c ∧ s.wct c ≤ 1) ∧
        (∀ c, s.wct c * s.qLiq c = s.qWater c ∧ s.qOil c = s.qLiq c - s.qWater c ∧
          s.gor c * s.qOil c = s.qGas c ∧ s.iglr c * s.qLiq c = s.qInj c) ∧
        (∀ m, s.qOil (.inr m) = (∑ w ∈ net.manifoldWells m, s.qOil (.inl w)) ∧
          s.qWater (.inr m) = (∑ w ∈ net.manifoldWells m, s.qWater (.inl w)) ∧
          s.qGas (.inr m) = (∑ w ∈ net.manifoldWells m, s.qGas (.inl w)) ∧
          s.qInj (.inr m) = (∑ w ∈ net.manifoldWells m, s.qInj (.inl w))) ∧
        (∀ w, s.qLiq (.inl w) = net.piIdx w * (net.pRes w * s.yComp (.inl w) - s.pUs (.inl w))) ∧
        (∀ m, s.yComp (.inr m) ≤ (∑ w ∈ net.manifoldWells m, s.yComp (.inl w)) ∧
          ∀ w ∈ net.manifoldWells m, s.yComp (.inl w) ≤ s.yComp (.inr m)) ∧
        ((∑ w, s.qLiq (.inl w)) ≤ net.qLiqMax ∧ (∑ w, s.qInj (.inl w)) ≤ net.qInjMax) ∧
        ((∀ w, match net.wellConn w with
            | none => s.dpChoke (.inl w) = s.pDs (.inl w) - net.pSep
            | some m => s.dpChoke (.inl w) = s.pDs (.inl w) - s.pUs (.inr m)) ∧
          ∀ m, s.dpChoke (.inr m) = s.pDs (.inr m) - net.pSep) ∧
        (∀ c, -net.bigM * (1 - s.yComp c) ≤ s.pUs c - s.pDs c ∧ IsBinary (s.yComp c)) ∧
        (∀ w, s.tGL w * net.qInjMin w ≤ s.qInj (.inl w) ∧
          s.qInj (.inl w) ≤ s.tGL w * net.qInjMaxWell w ∧ IsBinary (s.tGL w))) := by rfl

/-- Exact feasibility for the offshore oil production network using exact black-box VLP curves
$p_{\mathrm{us}}^c = f_{\mathrm{us}}^c(q_{\mathrm{liq}}^c, p_{\mathrm{ds}}^c, \mathrm{iglr}^c,
\mathrm{gor}^c, \mathrm{wct}^c)$. -/
def OilExactFeasible {nW nM : ℕ} (net : OilNetwork nW nM) (s : OilState nW nM) : Prop :=
  OilBaseFeasible net s ∧
    ∀ c, s.pUs c = net.vlpFunc c ![s.qLiq c, s.pDs c, s.iglr c, s.gor c, s.wct c]

/-- Definitional equality for `OilExactFeasible`. -/
lemma oilExactFeasible_def {nW nM : ℕ} (net : OilNetwork nW nM) (s : OilState nW nM) :
    OilExactFeasible net s = (OilBaseFeasible net s ∧
      ∀ c, s.pUs c = net.vlpFunc c ![s.qLiq c, s.pDs c, s.iglr c, s.gor c, s.wct c]) := by rfl

@[simp, grind =]
lemma oilExactFeasible_iff {nW nM : ℕ} {net : OilNetwork nW nM} {s : OilState nW nM} :
    OilExactFeasible net s ↔ OilBaseFeasible net s ∧
      ∀ c, s.pUs c = net.vlpFunc c ![s.qLiq c, s.pDs c, s.iglr c, s.gor c, s.wct c] := by rfl

/-- Feasibility for the multilinearly interpolated offshore oil production model over `grids`,
evaluating each component's VLP curve via `multilinearInterp (grids.vlpRectGrid c)`. -/
def OilInterpFeasible {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (net : OilNetwork nW nM) (grids : OilGrid nW nM dimsField) (s : OilState nW nM) : Prop :=
  OilBaseFeasible net s ∧
    (∀ f c, s.contField f c ∈ Set.Icc (grids.axis f c).minPoint (grids.axis f c).maxPoint) ∧
    ∀ c, s.pUs c = multilinearInterp (grids.vlpRectGrid c) (net.vlpFunc c)
      ![s.qLiq c, s.pDs c, s.iglr c, s.gor c, s.wct c]

/-- Definitional equality for `OilInterpFeasible`. -/
lemma oilInterpFeasible_def {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (net : OilNetwork nW nM) (grids : OilGrid nW nM dimsField) (s : OilState nW nM) :
    OilInterpFeasible net grids s = (OilBaseFeasible net s ∧
      (∀ f c, s.contField f c ∈ Set.Icc (grids.axis f c).minPoint (grids.axis f c).maxPoint) ∧
      ∀ c, s.pUs c = multilinearInterp (grids.vlpRectGrid c) (net.vlpFunc c)
        ![s.qLiq c, s.pDs c, s.iglr c, s.gor c, s.wct c]) := by rfl

@[simp, grind =]
lemma oilInterpFeasible_iff {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    {net : OilNetwork nW nM} {grids : OilGrid nW nM dimsField} {s : OilState nW nM} :
    OilInterpFeasible net grids s ↔ OilBaseFeasible net s ∧
      (∀ f c, s.contField f c ∈ Set.Icc (grids.axis f c).minPoint (grids.axis f c).maxPoint) ∧
      ∀ c, s.pUs c = multilinearInterp (grids.vlpRectGrid c) (net.vlpFunc c)
        ![s.qLiq c, s.pDs c, s.iglr c, s.gor c, s.wct c] := by rfl

/-- Every exact-VLP feasible state satisfies `OilBaseFeasible`. -/
theorem OilExactFeasible.baseFeasible {nW nM : ℕ} {net : OilNetwork nW nM} {s : OilState nW nM}
    (h : OilExactFeasible net s) : OilBaseFeasible net s := h.1

/-- Every interpolated-VLP feasible state satisfies `OilBaseFeasible`. -/
theorem OilInterpFeasible.baseFeasible {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    {net : OilNetwork nW nM} {grids : OilGrid nW nM dimsField} {s : OilState nW nM}
    (h : OilInterpFeasible net grids s) : OilBaseFeasible net s := h.1

/-! ### 2. Physical and structural properties of the offshore network -/

/-- Under strictly positive liquid and oil flow rates (`0 < s.qLiq c` and `0 < s.qOil c`), the
bilinear mixture relations hold if and only if the fraction definitions `wct = qWater / qLiq`,
`qOil = qLiq - qWater`, `gor = qGas / qOil`, and `iglr = qInj / qLiq` hold. -/
theorem mixture_bilinear_iff_ratios {nW nM : ℕ} {s : OilState nW nM} {c : OilComp nW nM}
    (hLiq : 0 < s.qLiq c) (hOil : 0 < s.qOil c) :
    (s.wct c * s.qLiq c = s.qWater c ∧ s.qOil c = s.qLiq c - s.qWater c ∧
      s.gor c * s.qOil c = s.qGas c ∧ s.iglr c * s.qLiq c = s.qInj c) ↔
    (s.wct c = s.qWater c / s.qLiq c ∧ s.qOil c = s.qLiq c - s.qWater c ∧
      s.gor c = s.qGas c / s.qOil c ∧ s.iglr c = s.qInj c / s.qLiq c) := by
  simp only [eq_div_iff hLiq.ne', eq_div_iff hOil.ne']

/-- Every base-feasible network state with positive liquid and oil flow at `c` satisfies the exact
ratio formulas for water cut, gas-oil ratio, and injected-gas-to-liquid ratio. -/
theorem OilBaseFeasible.mixture_ratios {nW nM : ℕ} {net : OilNetwork nW nM} {s : OilState nW nM}
    (h : OilBaseFeasible net s) {c : OilComp nW nM} (hLiq : 0 < s.qLiq c) (hOil : 0 < s.qOil c) :
    s.wct c = s.qWater c / s.qLiq c ∧ s.qOil c = s.qLiq c - s.qWater c ∧
      s.gor c = s.qGas c / s.qOil c ∧ s.iglr c = s.qInj c / s.qLiq c :=
  (mixture_bilinear_iff_ratios hLiq hOil).mp (h.2.1 c)

/-- Manifold total liquid conservation: the total liquid flow through subsea manifold `m` equals
the sum of total liquid flows from its connected wells. -/
theorem OilBaseFeasible.qLiq_manifold_eq_sum {nW nM : ℕ} {net : OilNetwork nW nM}
    {s : OilState nW nM} (h : OilBaseFeasible net s) (m : Fin nM) :
    s.qLiq (.inr m) = ∑ w ∈ net.manifoldWells m, s.qLiq (.inl w) := by
  have hbal := h.2.2.1 m
  have hliq_m : s.qLiq (.inr m) = s.qOil (.inr m) + s.qWater (.inr m) := by
    linarith [(h.2.1 (.inr m)).2.1]
  rw [hliq_m, hbal.1, hbal.2.1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ by linarith [(h.2.1 (.inl w)).2.1]

/-- Inactive-well zero-flow theorem: if well `w` is closed (`s.yComp (.inl w) = 0`) and has
strictly positive productivity index (`0 < net.piIdx w`), then its upstream pressure and its
liquid, water, oil, and produced-gas rates all vanish. -/
theorem OilBaseFeasible.inactive_well_zero_flow {nW nM : ℕ} {net : OilNetwork nW nM}
    {s : OilState nW nM} (h : OilBaseFeasible net s) {w : Fin nW}
    (hy0 : s.yComp (.inl w) = 0) (hpi : 0 < net.piIdx w) :
    s.pUs (.inl w) = 0 ∧ s.qLiq (.inl w) = 0 ∧ s.qWater (.inl w) = 0 ∧
      s.qOil (.inl w) = 0 ∧ s.qGas (.inl w) = 0 := by
  have hnn := h.1 (.inl w); have hipr := h.2.2.2.1 w; have hmix := h.2.1 (.inl w)
  rw [hy0, mul_zero, zero_sub, mul_neg] at hipr
  have hpUs_eq : s.pUs (.inl w) = 0 := by nlinarith [hnn.1, hnn.2.2.2.2.2.1]
  have hqLiq_eq : s.qLiq (.inl w) = 0 := by nlinarith [hnn.1, hnn.2.2.2.2.2.1]
  have hqWater_eq : s.qWater (.inl w) = 0 := by rw [← hmix.1, hqLiq_eq, mul_zero]
  have hqOil_eq : s.qOil (.inl w) = 0 := by linarith [hmix.2.1]
  exact ⟨hpUs_eq, hqLiq_eq, hqWater_eq, hqOil_eq, by rw [← hmix.2.2.1, hqOil_eq, mul_zero]⟩

/-- Inactive-manifold zero-flow theorem: if subsea manifold `m` is closed (`s.yComp (.inr m) = 0`)
and all its connected wells have positive productivity indices, then all liquid, water, oil, and
produced-gas flows through `m` vanish. -/
theorem OilBaseFeasible.inactive_manifold_zero_flow {nW nM : ℕ} {net : OilNetwork nW nM}
    {s : OilState nW nM} (h : OilBaseFeasible net s) {m : Fin nM}
    (hy0 : s.yComp (.inr m) = 0) (hpi : ∀ w ∈ net.manifoldWells m, 0 < net.piIdx w) :
    s.qLiq (.inr m) = 0 ∧ s.qWater (.inr m) = 0 ∧
      s.qOil (.inr m) = 0 ∧ s.qGas (.inr m) = 0 := by
  have hw0 : ∀ w ∈ net.manifoldWells m, s.qLiq (.inl w) = 0 ∧ s.qWater (.inl w) = 0 ∧
      s.qOil (.inl w) = 0 ∧ s.qGas (.inl w) = 0 := fun w hw ↦ by
    have hz := h.inactive_well_zero_flow
      (by linarith [(h.2.2.2.2.1 m).2 w hw, ((h.2.2.2.2.2.2.2.1 (.inl w)).2).nonneg]) (hpi w hw)
    exact ⟨hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩
  have hbal := h.2.2.1 m
  exact ⟨(h.qLiq_manifold_eq_sum m).trans (Finset.sum_eq_zero fun w hw ↦ (hw0 w hw).1),
    hbal.2.1.trans (Finset.sum_eq_zero fun w hw ↦ (hw0 w hw).2.1),
    hbal.1.trans (Finset.sum_eq_zero fun w hw ↦ (hw0 w hw).2.2.1),
    hbal.2.2.1.trans (Finset.sum_eq_zero fun w hw ↦ (hw0 w hw).2.2.2)⟩

/-- Manifold activation equivalence: subsea manifold `m` is active (`s.yComp (.inr m) = 1`) if and
only if at least one of its connected wells is active. -/
theorem OilBaseFeasible.manifold_active_iff {nW nM : ℕ} {net : OilNetwork nW nM}
    {s : OilState nW nM} (h : OilBaseFeasible net s) (m : Fin nM) :
    s.yComp (.inr m) = 1 ↔ ∃ w ∈ net.manifoldWells m, s.yComp (.inl w) = 1 := by
  have hm_act := h.2.2.2.2.1 m
  constructor
  · intro hm1; by_contra! hall
    have hsum0 : ∑ w ∈ net.manifoldWells m, s.yComp (.inl w) = 0 := Finset.sum_eq_zero fun w hw ↦
      ((h.2.2.2.2.2.2.2.1 (.inl w)).2).eq_zero_of_ne_one (hall w hw)
    linarith [hm_act.1]
  · rintro ⟨w, hw, hw1⟩
    linarith [hm_act.2 w hw, ((h.2.2.2.2.2.2.2.1 (.inr m)).2).le_one]

/-- Manifold deactivation equivalence: subsea manifold `m` is closed (`s.yComp (.inr m) = 0`) if
and only if all of its connected wells are closed. -/
theorem OilBaseFeasible.manifold_inactive_iff {nW nM : ℕ} {net : OilNetwork nW nM}
    {s : OilState nW nM} (h : OilBaseFeasible net s) (m : Fin nM) :
    s.yComp (.inr m) = 0 ↔ ∀ w ∈ net.manifoldWells m, s.yComp (.inl w) = 0 := by
  constructor
  · exact fun hm0 w hw ↦
      by linarith [(h.2.2.2.2.1 m).2 w hw, ((h.2.2.2.2.2.2.2.1 (.inl w)).2).nonneg]
  · intro hall
    have hsum0 : ∑ w ∈ net.manifoldWells m, s.yComp (.inl w) = 0 := Finset.sum_eq_zero hall
    linarith [(h.2.2.2.2.1 m).1, ((h.2.2.2.2.2.2.2.1 (.inr m)).2).nonneg]

/-- When component `c` is active (`s.yComp c = 1`), its downstream pressure does not exceed its
upstream pressure (`s.pDs c ≤ s.pUs c`). -/
theorem OilBaseFeasible.pDs_le_pUs_of_active {nW nM : ℕ} {net : OilNetwork nW nM}
    {s : OilState nW nM} (h : OilBaseFeasible net s) {c : OilComp nW nM}
    (hy1 : s.yComp c = 1) : s.pDs c ≤ s.pUs c := by
  have hbigM := (h.2.2.2.2.2.2.2.1 c).1; rw [hy1] at hbigM; linarith

/-- Choke pressure ordering across manifolds, satellite wells, and manifold wells. -/
theorem OilBaseFeasible.choke_pressure_ordering {nW nM : ℕ} {net : OilNetwork nW nM}
    {s : OilState nW nM} (h : OilBaseFeasible net s) :
    (∀ m : Fin nM, net.pSep ≤ s.pDs (.inr m)) ∧
      (∀ w ∈ net.satelliteWells, net.pSep ≤ s.pDs (.inl w)) ∧
      (∀ (m : Fin nM), ∀ w ∈ net.manifoldWells m, s.pUs (.inr m) ≤ s.pDs (.inl w)) := by
  refine ⟨fun m ↦ by linarith [(h.1 (.inr m)).2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.1.2 m],
    fun w hw ↦ ?_, fun m w hw ↦ ?_⟩
  · rw [OilNetwork.mem_satelliteWells_iff] at hw
    have hch := h.2.2.2.2.2.2.1.1 w; rw [hw] at hch; linarith [(h.1 (.inl w)).2.2.2.2.2.2.2.1]
  · rw [OilNetwork.mem_manifoldWells_iff] at hw
    have hch := h.2.2.2.2.2.2.1.1 w; rw [hw] at hch; linarith [(h.1 (.inl w)).2.2.2.2.2.2.2.1]

/-- When lift-gas injection is disabled on well `w` (`s.tGL w = 0`), its injection rate vanishes.
-/
theorem OilBaseFeasible.qInj_eq_zero_of_tGL_zero {nW nM : ℕ} {net : OilNetwork nW nM}
    {s : OilState nW nM} (h : OilBaseFeasible net s) {w : Fin nW} (ht0 : s.tGL w = 0) :
    s.qInj (.inl w) = 0 := by
  have hlo := (h.2.2.2.2.2.2.2.2 w).1; have hhi := (h.2.2.2.2.2.2.2.2 w).2.1
  rw [ht0, zero_mul] at hlo hhi; linarith

/-- When lift-gas injection is enabled on well `w` (`s.tGL w = 1`), its injection rate lies in the
operational interval `[net.qInjMin w, net.qInjMaxWell w]`. -/
theorem OilBaseFeasible.qInj_mem_Icc_of_tGL_one {nW nM : ℕ} {net : OilNetwork nW nM}
    {s : OilState nW nM} (h : OilBaseFeasible net s) {w : Fin nW} (ht1 : s.tGL w = 1) :
    s.qInj (.inl w) ∈ Set.Icc (net.qInjMin w) (net.qInjMaxWell w) := by
  have hlo := (h.2.2.2.2.2.2.2.2 w).1; have hhi := (h.2.2.2.2.2.2.2.2 w).2.1
  rw [ht1, one_mul] at hlo hhi; exact ⟨hlo, hhi⟩

/-! ### 3. Sub-grid projection and exact embedding into `MultilinearMINLP` -/

/-- Sub-grid of `G : RectGrid N dims` along an injective coordinate embedding
`emb : Fin r ↪ Fin N`. -/
def subRectGrid {N r : ℕ} {dims : Fin N → ℕ} (G : RectGrid N dims) (emb : Fin r ↪ Fin N) :
    RectGrid r (fun i ↦ dims (emb i)) :=
  ⟨fun i ↦ G.axis (emb i)⟩

/-- Definitional equality for `subRectGrid`. -/
lemma subRectGrid_def {N r : ℕ} {dims : Fin N → ℕ} (G : RectGrid N dims) (emb : Fin r ↪ Fin N) :
    subRectGrid G emb = ⟨fun i ↦ G.axis (emb i)⟩ := by rfl

@[simp, grind =]
lemma subRectGrid_axis {N r : ℕ} {dims : Fin N → ℕ} (G : RectGrid N dims) (emb : Fin r ↪ Fin N)
    (i : Fin r) : (subRectGrid G emb).axis i = G.axis (emb i) := by rfl

/-- Sub-grid projection theorem: on `G.box`, the multilinear interpolant of any function depending
only on a subset of coordinates `emb : Fin r ↪ Fin N` agrees with its multilinear interpolant on
`subRectGrid G emb`. -/
theorem multilinearInterp_subRectGrid {N r : ℕ} {dims : Fin N → ℕ}
    (G : RectGrid N dims) (emb : Fin r ↪ Fin N) (h : (Fin r → ℝ) → ℝ)
    {x : Fin N → ℝ} (hx : x ∈ G.box) :
    multilinearInterp G (fun z ↦ h (fun i ↦ z (emb i))) x =
      multilinearInterp (subRectGrid G emb) h (fun i ↦ x (emb i)) := by
  have hw_sum : ∀ j : Fin N, ∑ a : Fin (dims j + 1), (G.axis j).gridWeights (x j) a = 1 :=
    fun j ↦ (isGridWeights_gridWeights (G.axis j) (RectGrid.mem_box_iff.mp hx j)).sum_eq_one
  let proj : MultiIdx dims → MultiIdx (fun i ↦ dims (emb i)) := fun k i ↦ k (emb i)
  rw [multilinearInterp_apply, multilinearInterp_apply, ← Finset.sum_fiberwise_of_maps_to
    (g := proj) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let t : ∀ j : Fin N, Finset (Fin (dims j + 1)) := fun j ↦
    Finset.univ.filter fun a : Fin (dims j + 1) ↦ ∀ i : Fin r, emb i = j → (a : ℕ) = (u i : ℕ)
  have hfilter : Finset.univ.filter (fun k : MultiIdx dims ↦ proj k = u) =
      Fintype.piFinset t := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, t, proj]
    exact ⟨fun hku j i hij ↦ by subst hij; exact congrArg Fin.val (congrFun hku i),
      fun hk ↦ funext fun i ↦ Fin.ext (hk (emb i) i rfl)⟩
  have hval : ∀ k ∈ Fintype.piFinset t,
      h (fun i ↦ G.vertex k (emb i)) = h ((subRectGrid G emb).vertex u) := fun k hk ↦ by
    rw [← hfilter, Finset.mem_filter] at hk; congr 1; funext i
    rw [RectGrid.vertex_apply, RectGrid.vertex_apply, subRectGrid_axis, ← congrFun hk.2 i]
  rw [hfilter]
  calc
    ∑ k ∈ Fintype.piFinset t,
        prodWeights (fun j ↦ (G.axis j).gridWeights (x j)) k * h (fun i ↦ G.vertex k (emb i))
        = (∏ j : Fin N, ∑ a ∈ t j, (G.axis j).gridWeights (x j) a) *
            h ((subRectGrid G emb).vertex u) := by
      rw [Finset.prod_univ_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [prodWeights_apply, hval k hk]
    _ = prodWeights (fun i ↦ ((subRectGrid G emb).axis i).gridWeights (x (emb i))) u *
          h ((subRectGrid G emb).vertex u) := by
      congr 1
      have hsub : (∏ j ∈ Finset.univ.map emb, ∑ a ∈ t j, (G.axis j).gridWeights (x j) a) =
          ∏ j : Fin N, ∑ a ∈ t j, (G.axis j).gridWeights (x j) a := by
        refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hall : t j = Finset.univ := by
          ext a; simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact fun i hij ↦ absurd (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hij⟩) hj
        rw [hall, hw_sum j]
      rw [← hsub, Finset.prod_map, prodWeights_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hti : t (emb i) = {u i} := by
        ext a; simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ha ↦ Fin.ext (ha i rfl), by rintro rfl i' hi'; cases emb.injective hi'; rfl⟩
      rw [hti, Finset.sum_singleton, subRectGrid_axis]

private lemma isClosed_rectGrid_box {N : ℕ} {dims : Fin N → ℕ} (G : RectGrid N dims) :
    IsClosed G.box := by
  have hbox : G.box = ⋂ j : Fin N, (fun x : Fin N → ℝ ↦ x j) ⁻¹'
      Set.Icc (G.axis j).minPoint (G.axis j).maxPoint := by ext x; simp [RectGrid.mem_box_iff]
  rw [hbox]; exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_apply j)

private lemma multilinearInterp_zero_func {N : ℕ} {dims : Fin N → ℕ} (G : RectGrid N dims)
    (x : Fin N → ℝ) : multilinearInterp G (fun _ ↦ 0) x = 0 := by simp [multilinearInterp_apply]

private lemma multilinearInterp_neg_func {N : ℕ} {dims : Fin N → ℕ} (G : RectGrid N dims)
    (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    multilinearInterp G (fun z ↦ -f z) x = -multilinearInterp G f x := by
  simp [multilinearInterp_apply, Finset.sum_neg_distrib]

private lemma multilinearInterp_sub_func {N : ℕ} {dims : Fin N → ℕ} (G : RectGrid N dims)
    (f₁ f₂ : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    multilinearInterp G (fun z ↦ f₁ z - f₂ z) x =
      multilinearInterp G f₁ x - multilinearInterp G f₂ x := by
  have h : (fun z ↦ f₁ z - f₂ z) = fun z ↦ f₁ z + (-f₂ z) := by ext z; ring
  rw [h, multilinearInterp_add, multilinearInterp_neg_func, sub_eq_add_neg]

private lemma multilinearInterp_sum_func {α : Type*} {N : ℕ} {dims : Fin N → ℕ}
    (G : RectGrid N dims) (s : Finset α) (F : α → (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    multilinearInterp G (fun z ↦ ∑ a ∈ s, F a z) x = ∑ a ∈ s, multilinearInterp G (F a) x := by
  simp only [multilinearInterp_apply, Finset.mul_sum]; exact Finset.sum_comm

private lemma multilinearInterp_const_on_box {N : ℕ} {dims : Fin N → ℕ} (G : RectGrid N dims)
    (c : ℝ) {x : Fin N → ℝ} (hx : x ∈ G.box) : multilinearInterp G (fun _ ↦ c) x = c := by
  have hw := fun j ↦
    (isGridWeights_gridWeights (G.axis j) (RectGrid.mem_box_iff.mp hx j)).sum_eq_one
  rw [multilinearInterp_apply, ← Finset.sum_mul, sum_prodWeights,
    Finset.prod_eq_one fun j _ ↦ hw j, one_mul]

private lemma multilinearInterp_coord_on_box {N : ℕ} {dims : Fin N → ℕ} (G : RectGrid N dims)
    (j₀ : Fin N) {x : Fin N → ℝ} (hx : x ∈ G.box) :
    multilinearInterp G (fun z ↦ z j₀) x = x j₀ := by
  have hw := fun j ↦ isGridWeights_gridWeights (G.axis j) (RectGrid.mem_box_iff.mp hx j)
  rw [multilinearInterp_apply]; simp_rw [RectGrid.vertex_apply]
  rw [sum_prodWeights_mul_coord (fun j ↦ (hw j).sum_eq_one) j₀ (G.axis j₀).point]
  exact (hw j₀).sum_mul_point

private lemma multilinearInterp_mul_coord_on_box {N : ℕ} {dims : Fin N → ℕ}
    (G : RectGrid N dims) {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) {x : Fin N → ℝ} (hx : x ∈ G.box) :
    multilinearInterp G (fun z ↦ z j₁ * z j₂) x = x j₁ * x j₂ := by
  let emb : Fin 2 ↪ Fin N :=
    ⟨![j₁, j₂], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hfun : (fun z : Fin N → ℝ ↦ z j₁ * z j₂) =
      fun z ↦ (fun u : Fin 2 → ℝ ↦ u 0 * u 1) (fun i ↦ z (emb i)) := by ext z; rfl
  rw [hfun, multilinearInterp_subRectGrid G emb (fun u ↦ u 0 * u 1) hx]
  have hx_sub : (fun i : Fin 2 ↦ x (emb i)) ∈ (subRectGrid G emb).box :=
    RectGrid.mem_box_iff.mpr fun i ↦ RectGrid.mem_box_iff.mp hx (emb i)
  have hprod : (fun u : Fin 2 → ℝ ↦ u 0 * u 1) =
      fun u : Fin 2 → ℝ ↦ ∏ i : Fin 2, ((1 : ℝ) * u i + 0) := by ext u; simp [Fin.prod_univ_two]
  rw [hprod, multilinearInterp_of_linear_prod (subRectGrid G emb) (fun _ ↦ 1) (fun _ ↦ 0) hx_sub]
  simp only [Fin.prod_univ_two, one_mul, add_zero]; rfl

/-- Index equivalence between `(Fin 11 × OilComp nW nM)` and `Fin (11 * (nW + nM))`. -/
def contCoordEquiv (nW nM : ℕ) : Fin 11 × OilComp nW nM ≃ Fin (11 * (nW + nM)) :=
  (Equiv.prodCongr (Equiv.refl (Fin 11)) finSumFinEquiv).trans finProdFinEquiv

/-- Index equivalence between `(OilComp nW nM ⊕ Fin nW)` and `Fin ((nW + nM) + nW)`. -/
def binCoordEquiv (nW nM : ℕ) : OilComp nW nM ⊕ Fin nW ≃ Fin ((nW + nM) + nW) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin nW))).trans finSumFinEquiv

/-- Encodes the continuous variables of `s : OilState nW nM` into `Fin (11 * (nW + nM)) → ℝ`. -/
def encodeCont {nW nM : ℕ} (s : OilState nW nM) (j : Fin (11 * (nW + nM))) : ℝ :=
  s.contField ((contCoordEquiv nW nM).symm j).1 ((contCoordEquiv nW nM).symm j).2

/-- Definitional equality for `encodeCont`. -/
lemma encodeCont_def {nW nM : ℕ} (s : OilState nW nM) (j : Fin (11 * (nW + nM))) :
    encodeCont s j = s.contField ((contCoordEquiv nW nM).symm j).1
      ((contCoordEquiv nW nM).symm j).2 := by rfl

@[simp, grind =]
lemma encodeCont_apply_equiv {nW nM : ℕ} (s : OilState nW nM) (f : Fin 11)
    (c : OilComp nW nM) : encodeCont s (contCoordEquiv nW nM (f, c)) = s.contField f c := by
  simp [encodeCont_def s]

/-- Encodes the binary variables of `s : OilState nW nM` into `Fin ((nW + nM) + nW) → ℝ`. -/
def encodeBin {nW nM : ℕ} (s : OilState nW nM) (l : Fin ((nW + nM) + nW)) : ℝ :=
  Sum.elim s.yComp s.tGL ((binCoordEquiv nW nM).symm l)

/-- Definitional equality for `encodeBin`. -/
lemma encodeBin_def {nW nM : ℕ} (s : OilState nW nM) (l : Fin ((nW + nM) + nW)) :
    encodeBin s l = Sum.elim s.yComp s.tGL ((binCoordEquiv nW nM).symm l) := by rfl

@[simp, grind =]
lemma encodeBin_inl {nW nM : ℕ} (s : OilState nW nM) (c : OilComp nW nM) :
    encodeBin s (binCoordEquiv nW nM (.inl c)) = s.yComp c := by simp [encodeBin_def s]

@[simp, grind =]
lemma encodeBin_inr {nW nM : ℕ} (s : OilState nW nM) (w : Fin nW) :
    encodeBin s (binCoordEquiv nW nM (.inr w)) = s.tGL w := by simp [encodeBin_def s]

/-- Decodes continuous vector `x` and binary vector `y` back into `OilState nW nM`. -/
def decodeOilState {nW nM : ℕ} (x : Fin (11 * (nW + nM)) → ℝ)
    (y : Fin ((nW + nM) + nW) → ℝ) : OilState nW nM where
  qLiq c := x (contCoordEquiv nW nM (0, c))
  pDs c := x (contCoordEquiv nW nM (1, c))
  iglr c := x (contCoordEquiv nW nM (2, c))
  gor c := x (contCoordEquiv nW nM (3, c))
  wct c := x (contCoordEquiv nW nM (4, c))
  qWater c := x (contCoordEquiv nW nM (5, c))
  qOil c := x (contCoordEquiv nW nM (6, c))
  qGas c := x (contCoordEquiv nW nM (7, c))
  qInj c := x (contCoordEquiv nW nM (8, c))
  pUs c := x (contCoordEquiv nW nM (9, c))
  dpChoke c := x (contCoordEquiv nW nM (10, c))
  yComp c := y (binCoordEquiv nW nM (.inl c))
  tGL w := y (binCoordEquiv nW nM (.inr w))

/-- Explicit coordinate bijection between `OilState nW nM` and
`(Fin (11 * (nW + nM)) → ℝ) × (Fin ((nW + nM) + nW) → ℝ)`. -/
def oilStateEquiv (nW nM : ℕ) :
    OilState nW nM ≃ (Fin (11 * (nW + nM)) → ℝ) × (Fin ((nW + nM) + nW) → ℝ) where
  toFun s := (encodeCont s, encodeBin s)
  invFun q := decodeOilState q.1 q.2
  left_inv s := by ext c <;> simp [decodeOilState]
  right_inv := by
    rintro ⟨x, y⟩; refine Prod.ext (funext fun j ↦ ?_) (funext fun l ↦ ?_)
    · obtain ⟨⟨f, c⟩, rfl⟩ := (contCoordEquiv nW nM).surjective j
      change encodeCont (decodeOilState x y) (contCoordEquiv nW nM (f, c)) =
        x (contCoordEquiv nW nM (f, c))
      rw [encodeCont_apply_equiv]; fin_cases f <;> rfl
    · obtain ⟨b, rfl⟩ := (binCoordEquiv nW nM).surjective l; cases b <;> simp [decodeOilState]

@[simp, grind =]
lemma oilStateEquiv_apply {nW nM : ℕ} (s : OilState nW nM) :
    oilStateEquiv nW nM s = (encodeCont s, encodeBin s) := by rfl

@[simp, grind =]
lemma oilStateEquiv_symm_apply {nW nM : ℕ}
    (q : (Fin (11 * (nW + nM)) → ℝ) × (Fin ((nW + nM) + nW) → ℝ)) :
    (oilStateEquiv nW nM).symm q = decodeOilState q.1 q.2 := by rfl

/-- Flattened axis-dimension map on `Fin (11 * (nW + nM))` induced by `dimsField`. -/
abbrev oilContDims {nW nM : ℕ} (dimsField : Fin 11 → OilComp nW nM → ℕ)
    (j : Fin (11 * (nW + nM))) : ℕ :=
  dimsField ((contCoordEquiv nW nM).symm j).1 ((contCoordEquiv nW nM).symm j).2

/-- Full `(11 * (nW + nM))`-dimensional rectangular grid assembled from `OilGrid`. -/
def OilGrid.toRectGrid {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (grids : OilGrid nW nM dimsField) : RectGrid (11 * (nW + nM)) (oilContDims dimsField) :=
  ⟨fun j ↦ grids.axis ((contCoordEquiv nW nM).symm j).1 ((contCoordEquiv nW nM).symm j).2⟩

/-- Definitional equality for `OilGrid.toRectGrid`. -/
lemma OilGrid.toRectGrid_def {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (grids : OilGrid nW nM dimsField) :
    grids.toRectGrid = ⟨fun j ↦ grids.axis ((contCoordEquiv nW nM).symm j).1
      ((contCoordEquiv nW nM).symm j).2⟩ := by rfl

@[simp, grind =]
lemma OilGrid.toRectGrid_axis {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (grids : OilGrid nW nM dimsField) (j : Fin (11 * (nW + nM))) :
    grids.toRectGrid.axis j =
      grids.axis ((contCoordEquiv nW nM).symm j).1 ((contCoordEquiv nW nM).symm j).2 := by rfl

/-- Number of inequality constraint rows in `OilNetwork.toMultilinearMINLP`. -/
def oilNumConstr (nW nM : ℕ) : ℕ :=
  (2 * (6 * (nW + nM))) + ((2 * (4 * nM)) + ((2 * nW) + (nM + ((nW * nM) +
    (2 + ((nW + nM) + (2 * nW)))))))

/-- Definitional equality for `oilNumConstr`. -/
lemma oilNumConstr_def (nW nM : ℕ) :
    oilNumConstr nW nM = (2 * (6 * (nW + nM))) + ((2 * (4 * nM)) + ((2 * nW) +
      (nM + ((nW * nM) + (2 + ((nW + nM) + (2 * nW))))))) := by rfl

private abbrev OilConstrTag (nW nM : ℕ) : Type :=
  (Bool × (Fin 6 × OilComp nW nM)) ⊕ ((Bool × (Fin 4 × Fin nM)) ⊕ ((Bool × Fin nW) ⊕
    (Fin nM ⊕ ((Fin nW × Fin nM) ⊕ (Fin 2 ⊕ (OilComp nW nM ⊕ (Bool × Fin nW)))))))

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i = 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

private def sumFin {A B : Type*} {a b : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b) :
    A ⊕ B ≃ Fin (a + b) := (Equiv.sumCongr ea eb).trans finSumFinEquiv

private def prodFin {A B : Type*} {a b : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b) :
    A × B ≃ Fin (a * b) := (Equiv.prodCongr ea eb).trans finProdFinEquiv

private def oilConstrEquiv (nW nM : ℕ) : OilConstrTag nW nM ≃ Fin (oilNumConstr nW nM) :=
  sumFin (prodFin boolEquivFin2 (prodFin (Equiv.refl (Fin 6)) finSumFinEquiv))
    (sumFin (prodFin boolEquivFin2 (prodFin (Equiv.refl (Fin 4)) (Equiv.refl (Fin nM))))
      (sumFin (prodFin boolEquivFin2 (Equiv.refl (Fin nW)))
        (sumFin (Equiv.refl (Fin nM))
          (sumFin (prodFin (Equiv.refl (Fin nW)) (Equiv.refl (Fin nM)))
            (sumFin (Equiv.refl (Fin 2))
              (sumFin finSumFinEquiv (prodFin boolEquivFin2 (Equiv.refl (Fin nW)))))))))

private structure ConstraintRow (N P : ℕ) where
  func : (Fin N → ℝ) → ℝ
  bin : Fin P → ℝ
  rhs : ℝ

private def ConstraintRow.oriented {N P : ℕ} (pos : Bool) (r : ConstraintRow N P) :
    ConstraintRow N P :=
  if pos then r else ⟨fun z ↦ -r.func z, fun l ↦ -r.bin l, -r.rhs⟩

private lemma constraintRow_oriented_iff_eq {N P : ℕ} {dims : Fin N → ℕ} (G : RectGrid N dims)
    (r : ConstraintRow N P) (x : Fin N → ℝ) (y : Fin P → ℝ) :
    (∀ pos : Bool, multilinearInterp G (r.oriented pos).func x +
        ∑ l : Fin P, (r.oriented pos).bin l * y l ≤ (r.oriented pos).rhs) ↔
      multilinearInterp G r.func x + ∑ l : Fin P, r.bin l * y l = r.rhs := by
  rw [Bool.forall_bool]
  simp only [ConstraintRow.oriented, Bool.false_eq_true, ↓reduceIte, multilinearInterp_neg_func,
    neg_mul, Finset.sum_neg_distrib]
  exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

private def vlpCoordEmb {nW nM : ℕ} (c : OilComp nW nM) : Fin 5 ↪ Fin (11 * (nW + nM)) where
  toFun k := contCoordEquiv nW nM (Fin.castLE (by decide) k, c)
  inj' _ _ hk := (Fin.castLE_injective (by decide))
    (congrArg Prod.fst ((contCoordEquiv nW nM).injective hk))

@[simp]
private lemma vlpCoordEmb_apply {nW nM : ℕ} (c : OilComp nW nM) (k : Fin 5) :
    vlpCoordEmb c k = contCoordEquiv nW nM (Fin.castLE (by decide) k, c) := by rfl

private def compEqRow {nW nM : ℕ} (net : OilNetwork nW nM) (k : Fin 6) (c : OilComp nW nM) :
    ConstraintRow (11 * (nW + nM)) ((nW + nM) + nW) :=
  let idx (f : Fin 11) (c' : OilComp nW nM) := contCoordEquiv nW nM (f, c')
  match k with
  | 0 => ⟨fun z ↦ z (idx 4 c) * z (idx 0 c) - z (idx 5 c), fun _ ↦ 0, 0⟩
  | 1 => ⟨fun z ↦ z (idx 6 c) - (z (idx 0 c) - z (idx 5 c)), fun _ ↦ 0, 0⟩
  | 2 => ⟨fun z ↦ z (idx 3 c) * z (idx 6 c) - z (idx 7 c), fun _ ↦ 0, 0⟩
  | 3 => ⟨fun z ↦ z (idx 2 c) * z (idx 0 c) - z (idx 8 c), fun _ ↦ 0, 0⟩
  | 4 => ⟨fun z ↦ z (idx 9 c) - net.vlpFunc c (fun i ↦ z (vlpCoordEmb c i)), fun _ ↦ 0, 0⟩
  | 5 =>
    match c with
    | .inl w =>
      match net.wellConn w with
      | none => ⟨fun z ↦ z (idx 10 (.inl w)) - z (idx 1 (.inl w)), fun _ ↦ 0, -net.pSep⟩
      | some m =>
        ⟨fun z ↦ z (idx 10 (.inl w)) - (z (idx 1 (.inl w)) - z (idx 9 (.inr m))), fun _ ↦ 0, 0⟩
    | .inr m => ⟨fun z ↦ z (idx 10 (.inr m)) - z (idx 1 (.inr m)), fun _ ↦ 0, -net.pSep⟩

private def manifoldBalField : Fin 4 → Fin 11
  | 0 => 6 | 1 => 5 | 2 => 7 | 3 => 8

private def oilBuildRow {nW nM : ℕ} (net : OilNetwork nW nM) (tag : OilConstrTag nW nM) :
    ConstraintRow (11 * (nW + nM)) ((nW + nM) + nW) :=
  let idx (f : Fin 11) (c : OilComp nW nM) := contCoordEquiv nW nM (f, c)
  let bComp (c : OilComp nW nM) := binCoordEquiv nW nM (.inl c)
  let bGL (w : Fin nW) := binCoordEquiv nW nM (.inr w)
  match tag with
  | .inl (pos, k, c) => (compEqRow net k c).oriented pos
  | .inr (.inl (pos, r, m)) =>
    let f := manifoldBalField r
    (ConstraintRow.mk
      (fun z ↦ z (idx f (.inr m)) - ∑ w ∈ net.manifoldWells m, z (idx f (.inl w)))
      (fun _ ↦ 0) 0).oriented pos
  | .inr (.inr (.inl (pos, w))) =>
    (ConstraintRow.mk
      (fun z ↦ z (idx 0 (.inl w)) + net.piIdx w * z (idx 9 (.inl w)))
      (Pi.single (bComp (.inl w)) (-(net.piIdx w * net.pRes w))) 0).oriented pos
  | .inr (.inr (.inr (.inl m))) =>
    ⟨fun _ ↦ 0, fun l ↦ (if l = bComp (.inr m) then (1 : ℝ) else 0) -
      ∑ w ∈ net.manifoldWells m, if l = bComp (.inl w) then (1 : ℝ) else 0, 0⟩
  | .inr (.inr (.inr (.inr (.inl (w, m))))) =>
    if net.wellConn w = some m then
      ⟨fun _ ↦ 0, fun l ↦ (if l = bComp (.inl w) then (1 : ℝ) else 0) -
        (if l = bComp (.inr m) then (1 : ℝ) else 0), 0⟩
    else ⟨fun _ ↦ 0, fun _ ↦ 0, 0⟩
  | .inr (.inr (.inr (.inr (.inr (.inl capIdx))))) =>
    match capIdx with
    | 0 => ⟨fun z ↦ ∑ w : Fin nW, z (idx 0 (.inl w)), fun _ ↦ 0, net.qLiqMax⟩
    | 1 => ⟨fun z ↦ ∑ w : Fin nW, z (idx 8 (.inl w)), fun _ ↦ 0, net.qInjMax⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))) =>
    ⟨fun z ↦ z (idx 1 c) - z (idx 9 c), Pi.single (bComp c) net.bigM, net.bigM⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (isMax, w))))))) =>
    if isMax then ⟨fun z ↦ z (idx 8 (.inl w)), Pi.single (bGL w) (-net.qInjMaxWell w), 0⟩
    else ⟨fun z ↦ -z (idx 8 (.inl w)), Pi.single (bGL w) (net.qInjMin w), 0⟩

/-- Canonical `MultilinearMINLP` instance representing the offshore oil production network `net`
over domain-bounded breakpoint grids `grids`, with continuous domain `X = grids.toRectGrid.box`
and objective `-totalOilProd` (minimizing negative oil production). -/
def OilNetwork.toMultilinearMINLP {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (net : OilNetwork nW nM) (grids : OilGrid nW nM dimsField) :
    MultilinearMINLP (11 * (nW + nM)) (oilContDims dimsField)
      (oilNumConstr nW nM) ((nW + nM) + nW) where
  grid := grids.toRectGrid
  X := grids.toRectGrid.box
  objFunc z := -∑ w : Fin nW, z (contCoordEquiv nW nM (6, .inl w))
  objBin := 0
  constrFunc i := (oilBuildRow net ((oilConstrEquiv nW nM).symm i)).func
  constrBin i := (oilBuildRow net ((oilConstrEquiv nW nM).symm i)).bin
  rhs i := (oilBuildRow net ((oilConstrEquiv nW nM).symm i)).rhs

/-- Every offshore oil `MultilinearMINLP` satisfies `HasGridInDomain` ($\mathcal{B} \subseteq X$)
unconditionally. -/
theorem OilNetwork.hasGridInDomain_toMultilinearMINLP {nW nM : ℕ}
    {dimsField : Fin 11 → OilComp nW nM → ℕ} (net : OilNetwork nW nM)
    (grids : OilGrid nW nM dimsField) :
    (net.toMultilinearMINLP grids).HasGridInDomain := by
  rw [MultilinearMINLP.hasGridInDomain_iff]
  rintro x hx; rcases RectGrid.mem_gridPoints_iff.mp hx with ⟨k, rfl⟩
  exact RectGrid.vertex_mem_box _ k

/-- The continuous domain `X` of `net.toMultilinearMINLP grids` is closed unconditionally. -/
theorem OilNetwork.isClosed_X_toMultilinearMINLP {nW nM : ℕ}
    {dimsField : Fin 11 → OilComp nW nM → ℕ} (net : OilNetwork nW nM)
    (grids : OilGrid nW nM dimsField) :
    IsClosed (net.toMultilinearMINLP grids).X := by
  have hX : (net.toMultilinearMINLP grids).X = grids.toRectGrid.box := rfl
  rw [hX]
  exact isClosed_rectGrid_box grids.toRectGrid

private lemma axis_pair_eq {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (grids : OilGrid nW nM dimsField) {p q : Fin 11 × OilComp nW nM} (hpq : p = q)
    (Q : ∀ {m : ℕ}, BreakpointGrid m → Prop) :
    Q (grids.axis p.1 p.2) ↔ Q (grids.axis q.1 q.2) := by
  subst hpq; rfl

private lemma axis_point_pair_eq {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (grids : OilGrid nW nM dimsField) {p q : Fin 11 × OilComp nW nM} (hpq : p = q)
    (a : ℕ) (ha₁ : a < dimsField p.1 p.2 + 1) (ha₂ : a < dimsField q.1 q.2 + 1) :
    (grids.axis p.1 p.2).point ⟨a, ha₁⟩ = (grids.axis q.1 q.2).point ⟨a, ha₂⟩ := by
  subst hpq; rfl

/-- Membership of `encodeCont s` in `grids.toRectGrid.box` is equivalent to coordinatewise
breakpoint interval membership of `s.contField f c`. -/
theorem OilGrid.encodeCont_mem_box_iff {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (grids : OilGrid nW nM dimsField) (s : OilState nW nM) :
    encodeCont s ∈ grids.toRectGrid.box ↔
      ∀ (f : Fin 11) (c : OilComp nW nM),
        s.contField f c ∈ Set.Icc (grids.axis f c).minPoint (grids.axis f c).maxPoint := by
  rw [RectGrid.mem_box_iff]
  refine ⟨fun h f c ↦ ?_, fun h j ↦ ?_⟩
  · have hj := h (contCoordEquiv nW nM (f, c))
    rw [encodeCont_apply_equiv, OilGrid.toRectGrid_axis] at hj
    exact (axis_pair_eq grids (Equiv.symm_apply_apply _ _)
      (fun g ↦ s.contField f c ∈ Set.Icc g.minPoint g.maxPoint)).mp hj
  · obtain ⟨⟨f, c⟩, rfl⟩ := (contCoordEquiv nW nM).surjective j
    rw [encodeCont_apply_equiv, OilGrid.toRectGrid_axis]
    exact (axis_pair_eq grids (Equiv.symm_apply_apply _ _)
      (fun g ↦ s.contField f c ∈ Set.Icc g.minPoint g.maxPoint)).mpr (h f c)

/-- On `grids.toRectGrid.box`, the `MultilinearMINLP` objective equals `-totalOilProd s`. -/
theorem OilNetwork.origObj_encode_eq_neg_totalOilProd_of_mem_box {nW nM : ℕ}
    {dimsField : Fin 11 → OilComp nW nM → ℕ} (net : OilNetwork nW nM)
    (grids : OilGrid nW nM dimsField) {s : OilState nW nM}
    (hbox : encodeCont s ∈ grids.toRectGrid.box) :
    (net.toMultilinearMINLP grids).origObj (encodeCont s) (encodeBin s) = -totalOilProd s := by
  rw [(net.toMultilinearMINLP grids).origObj_apply]
  change multilinearInterp grids.toRectGrid
      (fun z ↦ -∑ w : Fin nW, z (contCoordEquiv nW nM (6, .inl w))) (encodeCont s) +
      ∑ l : Fin ((nW + nM) + nW), (0 : ℝ) * encodeBin s l = -totalOilProd s
  rw [multilinearInterp_neg_func, multilinearInterp_sum_func, totalOilProd_apply]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, neg_inj]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [multilinearInterp_coord_on_box grids.toRectGrid _ hbox, encodeCont_apply_equiv,
      OilState.contField_six]

private lemma contIdx_ne_of_field_ne {nW nM : ℕ} {f₁ f₂ : Fin 11} (hf : f₁ ≠ f₂)
    (c : OilComp nW nM) :
    contCoordEquiv nW nM (f₁, c) ≠ contCoordEquiv nW nM (f₂, c) :=
  fun h ↦ hf (congrArg Prod.fst ((contCoordEquiv nW nM).injective h))

private lemma isBinaryVec_encodeBin_iff {nW nM : ℕ} (s : OilState nW nM) :
    IsBinaryVec (encodeBin s) ↔
      (∀ c : OilComp nW nM, IsBinary (s.yComp c)) ∧ (∀ w : Fin nW, IsBinary (s.tGL w)) := by
  rw [isBinaryVec_iff]
  refine ⟨fun h ↦ ⟨fun c ↦ by simpa using h (binCoordEquiv nW nM (.inl c)),
    fun w ↦ by simpa using h (binCoordEquiv nW nM (.inr w))⟩, fun ⟨hy, ht⟩ l ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (binCoordEquiv nW nM).surjective l
  cases b with
  | inl c => simpa using hy c
  | inr w => simpa using ht w

private lemma sum_ite_eq_encodeBin {nW nM : ℕ} (s : OilState nW nM) (c : OilComp nW nM) :
    (∑ l : Fin ((nW + nM) + nW),
        (if l = binCoordEquiv nW nM (.inl c) then (1 : ℝ) else 0) * encodeBin s l) =
      s.yComp c := by simp [ite_mul, one_mul, zero_mul]

private lemma sum_pi_single_mul {P : ℕ} (i : Fin P) (a : ℝ) (y : Fin P → ℝ) :
    (∑ l : Fin P, (Pi.single i a : Fin P → ℝ) l * y l) = a * y i := by
  rw [Fintype.sum_eq_single i fun l hl ↦ by simp [Pi.single_eq_of_ne hl]]; simp

private lemma multilinearInterp_congr_rectGrid {r : ℕ} {d₁ d₂ : Fin r → ℕ}
    (G₁ : RectGrid r d₁) (G₂ : RectGrid r d₂) (hd : ∀ i, d₁ i = d₂ i)
    (hpt : ∀ (i : Fin r) (a : ℕ) (ha₁ : a < d₁ i + 1) (ha₂ : a < d₂ i + 1),
      (G₁.axis i).point ⟨a, ha₁⟩ = (G₂.axis i).point ⟨a, ha₂⟩)
    (f : (Fin r → ℝ) → ℝ) (x : Fin r → ℝ) :
    multilinearInterp G₁ f x = multilinearInterp G₂ f x := by
  have hd_eq : d₁ = d₂ := funext hd; subst hd_eq
  have hG : G₁ = G₂ := by
    cases G₁ with | mk ax₁ => cases G₂ with | mk ax₂ =>
    congr; funext i; cases h₁ : ax₁ i with | mk pt₁ sm₁ => cases h₂ : ax₂ i with | mk pt₂ sm₂ =>
    congr; funext ⟨a, ha⟩; simpa [h₁, h₂] using hpt i a ha ha
  rw [hG]

private lemma compEqRow_iff {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (net : OilNetwork nW nM) (grids : OilGrid nW nM dimsField) {s : OilState nW nM}
    (hbox : encodeCont s ∈ grids.toRectGrid.box) (k : Fin 6) (c : OilComp nW nM) :
    (∀ pos : Bool, multilinearInterp grids.toRectGrid ((compEqRow net k c).oriented pos).func
        (encodeCont s) + ∑ l, ((compEqRow net k c).oriented pos).bin l * encodeBin s l ≤
        ((compEqRow net k c).oriented pos).rhs) ↔
      match k with
      | 0 => s.wct c * s.qLiq c = s.qWater c
      | 1 => s.qOil c = s.qLiq c - s.qWater c
      | 2 => s.gor c * s.qOil c = s.qGas c
      | 3 => s.iglr c * s.qLiq c = s.qInj c
      | 4 => s.pUs c = multilinearInterp (grids.vlpRectGrid c) (net.vlpFunc c)
          ![s.qLiq c, s.pDs c, s.iglr c, s.gor c, s.wct c]
      | 5 =>
        match c with
        | .inl w =>
          match net.wellConn w with
          | none => s.dpChoke (.inl w) = s.pDs (.inl w) - net.pSep
          | some m => s.dpChoke (.inl w) = s.pDs (.inl w) - s.pUs (.inr m)
        | .inr m => s.dpChoke (.inr m) = s.pDs (.inr m) - net.pSep := by
  let G := grids.toRectGrid
  rw [constraintRow_oriented_iff_eq]
  have hbilin {f₁ f₂ f₃ : Fin 11} (hne : f₁ ≠ f₂) :
      multilinearInterp G
        (fun z ↦ z (contCoordEquiv nW nM (f₁, c)) * z (contCoordEquiv nW nM (f₂, c)) -
          z (contCoordEquiv nW nM (f₃, c))) (encodeCont s) =
        s.contField f₁ c * s.contField f₂ c - s.contField f₃ c := by
    rw [multilinearInterp_sub_func,
      multilinearInterp_mul_coord_on_box G (contIdx_ne_of_field_ne hne c) hbox,
      multilinearInterp_coord_on_box G _ hbox, encodeCont_apply_equiv, encodeCont_apply_equiv,
      encodeCont_apply_equiv]
  fin_cases k
  · dsimp [compEqRow]; rw [hbilin (by decide)]
    simp [sub_eq_zero]
  · dsimp [compEqRow]
    rw [multilinearInterp_sub_func, multilinearInterp_sub_func,
      multilinearInterp_coord_on_box G _ hbox, multilinearInterp_coord_on_box G _ hbox,
      multilinearInterp_coord_on_box G _ hbox]
    simp [sub_eq_zero]
  · dsimp [compEqRow]; rw [hbilin (by decide)]; simp [sub_eq_zero]
  · dsimp [compEqRow]; rw [hbilin (by decide)]; simp [sub_eq_zero]
  · dsimp [compEqRow]
    rw [multilinearInterp_sub_func, multilinearInterp_coord_on_box G _ hbox,
      multilinearInterp_subRectGrid G (vlpCoordEmb c) (net.vlpFunc c) hbox]
    have hvec : (fun i : Fin 5 ↦ encodeCont s (vlpCoordEmb c i)) =
        ![s.qLiq c, s.pDs c, s.iglr c, s.gor c, s.wct c] := by
      ext i; rw [vlpCoordEmb_apply, encodeCont_apply_equiv]; fin_cases i <;> rfl
    have hsubG : multilinearInterp (subRectGrid G (vlpCoordEmb c)) (net.vlpFunc c)
          (fun i : Fin 5 ↦ encodeCont s (vlpCoordEmb c i)) =
        multilinearInterp (grids.vlpRectGrid c) (net.vlpFunc c)
          (fun i : Fin 5 ↦ encodeCont s (vlpCoordEmb c i)) :=
      multilinearInterp_congr_rectGrid _ _
        (fun i ↦ by
          change oilContDims dimsField (vlpCoordEmb c i) = dimsField (Fin.castLE (by decide) i) c
          rw [vlpCoordEmb_apply]; dsimp [oilContDims]; rw [Equiv.symm_apply_apply])
        (fun i a ha₁ ha₂ ↦ axis_point_pair_eq grids (Equiv.symm_apply_apply _ _) a ha₁ ha₂) _ _
    rw [hsubG, hvec]; simp [sub_eq_zero]
  · cases c with
    | inl w =>
      cases hconn : net.wellConn w with
      | none =>
        dsimp [compEqRow]; simp only [hconn]
        rw [multilinearInterp_sub_func, multilinearInterp_coord_on_box G _ hbox,
          multilinearInterp_coord_on_box G _ hbox]
        simp only [zero_mul, Finset.sum_const_zero, add_zero, encodeCont_apply_equiv,
          OilState.contField_ten, OilState.contField_one]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      | some m =>
        dsimp [compEqRow]; simp only [hconn]
        rw [multilinearInterp_sub_func, multilinearInterp_sub_func,
          multilinearInterp_coord_on_box G _ hbox, multilinearInterp_coord_on_box G _ hbox,
          multilinearInterp_coord_on_box G _ hbox]
        simp [sub_eq_zero]
    | inr m =>
      dsimp [compEqRow]
      rw [multilinearInterp_sub_func, multilinearInterp_coord_on_box G _ hbox,
        multilinearInterp_coord_on_box G _ hbox]
      simp only [zero_mul, Finset.sum_const_zero, add_zero, encodeCont_apply_equiv,
        OilState.contField_ten, OilState.contField_one]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact feasibility equivalence: a network state `s : OilState nW nM` satisfies
`OilInterpFeasible net grids s` if and only if `(encodeCont s, encodeBin s)` belongs to
`(net.toMultilinearMINLP grids).origBoxFeasibleSet`. -/
theorem OilNetwork.oilInterpFeasible_iff_mem_origBoxFeasibleSet {nW nM : ℕ}
    {dimsField : Fin 11 → OilComp nW nM → ℕ} (net : OilNetwork nW nM)
    (grids : OilGrid nW nM dimsField) (s : OilState nW nM) :
    OilInterpFeasible net grids s ↔
      (encodeCont s, encodeBin s) ∈ (net.toMultilinearMINLP grids).origBoxFeasibleSet := by
  let G := grids.toRectGrid
  let rowOK (tag : OilConstrTag nW nM) : Prop :=
    multilinearInterp G (oilBuildRow net tag).func (encodeCont s) +
      ∑ l : Fin ((nW + nM) + nW), (oilBuildRow net tag).bin l * encodeBin s l ≤
      (oilBuildRow net tag).rhs
  rw [MultilinearMINLP.mem_origBoxFeasibleSet_iff, MultilinearMINLP.origFeasible_iff]
  change OilInterpFeasible net grids s ↔
    encodeCont s ∈ G.box ∧ encodeCont s ∈ G.box ∧ IsBinaryVec (encodeBin s) ∧
      ∀ i : Fin (oilNumConstr nW nM), rowOK ((oilConstrEquiv nW nM).symm i)
  have hidx_iff : (∀ i : Fin (oilNumConstr nW nM), rowOK ((oilConstrEquiv nW nM).symm i)) ↔
      ∀ tag : OilConstrTag nW nM, rowOK tag :=
    ⟨fun h tag ↦ by simpa [rowOK] using h (oilConstrEquiv nW nM tag),
      fun h i ↦ h ((oilConstrEquiv nW nM).symm i)⟩
  rw [and_self_left, hidx_iff]
  have hm_row (hbox : encodeCont s ∈ G.box) (r : Fin 4) (m : Fin nM) :
      (∀ pos : Bool, rowOK (.inr (.inl (pos, r, m)))) ↔
        s.contField (manifoldBalField r) (.inr m) =
          ∑ w ∈ net.manifoldWells m, s.contField (manifoldBalField r) (.inl w) := by
    dsimp [rowOK, oilBuildRow]
    rw [constraintRow_oriented_iff_eq, multilinearInterp_sub_func,
      multilinearInterp_coord_on_box G _ hbox, multilinearInterp_sum_func]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, encodeCont_apply_equiv]
    have hsum_eq : (∑ w ∈ net.manifoldWells m,
        multilinearInterp G (fun z ↦ z (contCoordEquiv nW nM (manifoldBalField r, .inl w)))
          (encodeCont s)) =
        ∑ w ∈ net.manifoldWells m, s.contField (manifoldBalField r) (.inl w) :=
      Finset.sum_congr rfl fun w _ ↦ by
        rw [multilinearInterp_coord_on_box G _ hbox, encodeCont_apply_equiv]
    rw [hsum_eq, sub_eq_zero]
  have hipr_row (hbox : encodeCont s ∈ G.box) (w : Fin nW) :
      (∀ pos : Bool, rowOK (.inr (.inr (.inl (pos, w))))) ↔
        s.qLiq (.inl w) = net.piIdx w * (net.pRes w * s.yComp (.inl w) - s.pUs (.inl w)) := by
    dsimp [rowOK, oilBuildRow]
    rw [constraintRow_oriented_iff_eq, multilinearInterp_add,
      multilinearInterp_coord_on_box G _ hbox, multilinearInterp_const_mul,
      multilinearInterp_coord_on_box G _ hbox, sum_pi_single_mul]
    simp only [encodeCont_apply_equiv, OilState.contField_zero, OilState.contField_nine,
      encodeBin_inl]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hc12a_row (m : Fin nM) : rowOK (.inr (.inr (.inr (.inl m)))) ↔
      s.yComp (.inr m) ≤ ∑ w ∈ net.manifoldWells m, s.yComp (.inl w) := by
    dsimp [rowOK, oilBuildRow]; rw [multilinearInterp_zero_func, zero_add]
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, sum_ite_eq_encodeBin]
    rw [Finset.sum_comm]; simp_rw [sum_ite_eq_encodeBin]; exact sub_nonpos
  have hc12b_row (w : Fin nW) (m : Fin nM) : rowOK (.inr (.inr (.inr (.inr (.inl (w, m)))))) ↔
      (w ∈ net.manifoldWells m → s.yComp (.inl w) ≤ s.yComp (.inr m)) := by
    dsimp [rowOK, oilBuildRow]; rw [OilNetwork.mem_manifoldWells_iff]
    by_cases hconn : net.wellConn w = some m
    · simp only [hconn, ↓reduceIte, forall_true_left, multilinearInterp_zero_func, zero_add]
      simp_rw [sub_mul, Finset.sum_sub_distrib, sum_ite_eq_encodeBin]; exact sub_nonpos
    · simp [hconn]
  have hcap_row (hbox : encodeCont s ∈ G.box) :
      (∀ capIdx : Fin 2, rowOK (.inr (.inr (.inr (.inr (.inr (.inl capIdx))))))) ↔
        ((∑ w, s.qLiq (.inl w)) ≤ net.qLiqMax ∧ (∑ w, s.qInj (.inl w)) ≤ net.qInjMax) := by
    rw [Fin.forall_fin_two]; dsimp [rowOK, oilBuildRow]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, multilinearInterp_sum_func]
    have hsum (f : Fin 11) : (∑ w : Fin nW,
        multilinearInterp G (fun z ↦ z (contCoordEquiv nW nM (f, .inl w))) (encodeCont s)) =
        ∑ w : Fin nW, s.contField f (.inl w) :=
      Finset.sum_congr rfl fun w _ ↦ by
        rw [multilinearInterp_coord_on_box G _ hbox, encodeCont_apply_equiv]
    rw [hsum 0, hsum 8]; rfl
  have hbigM_row (hbox : encodeCont s ∈ G.box) (c : OilComp nW nM) :
      rowOK (.inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))) ↔
        -net.bigM * (1 - s.yComp c) ≤ s.pUs c - s.pDs c := by
    dsimp [rowOK, oilBuildRow]
    rw [multilinearInterp_sub_func, multilinearInterp_coord_on_box G _ hbox,
      multilinearInterp_coord_on_box G _ hbox, sum_pi_single_mul]
    simp only [encodeCont_apply_equiv, OilState.contField_one, OilState.contField_nine,
      encodeBin_inl]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hgl_row (hbox : encodeCont s ∈ G.box) (w : Fin nW) :
      (∀ isMax : Bool, rowOK (.inr (.inr (.inr (.inr (.inr (.inr (.inr (isMax, w))))))))) ↔
        (s.tGL w * net.qInjMin w ≤ s.qInj (.inl w) ∧
          s.qInj (.inl w) ≤ s.tGL w * net.qInjMaxWell w) := by
    rw [Bool.forall_bool]; dsimp [rowOK, oilBuildRow]
    rw [multilinearInterp_neg_func, multilinearInterp_coord_on_box G _ hbox,
      sum_pi_single_mul, sum_pi_single_mul]
    simp only [encodeCont_apply_equiv, OilState.contField_eight, encodeBin_inr]
    exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩⟩
  constructor
  · intro hfeas; rw [oilInterpFeasible_iff] at hfeas
    have hbox : encodeCont s ∈ G.box := (grids.encodeCont_mem_box_iff s).mpr hfeas.2.1
    have hbase := hfeas.1; rw [oilBaseFeasible_def] at hbase
    refine ⟨hbox, (isBinaryVec_encodeBin_iff s).mpr
      ⟨fun c ↦ (hbase.2.2.2.2.2.2.2.1 c).2, fun w ↦ (hbase.2.2.2.2.2.2.2.2 w).2.2⟩, ?_⟩
    rintro (⟨pos, k, c⟩ | ⟨pos, r, m⟩ | ⟨pos, w⟩ | m | ⟨w, m⟩ | capIdx | c | ⟨isMax, w⟩)
    · refine (compEqRow_iff net grids hbox k c).mpr ?_ pos
      fin_cases k
      · exact (hbase.2.1 c).1
      · exact (hbase.2.1 c).2.1
      · exact (hbase.2.1 c).2.2.1
      · exact (hbase.2.1 c).2.2.2
      · exact hfeas.2.2 c
      · cases c with
        | inl w => exact hbase.2.2.2.2.2.2.1.1 w
        | inr m => exact hbase.2.2.2.2.2.2.1.2 m
    · refine (hm_row hbox r m).mpr ?_ pos
      fin_cases r
      · exact (hbase.2.2.1 m).1
      · exact (hbase.2.2.1 m).2.1
      · exact (hbase.2.2.1 m).2.2.1
      · exact (hbase.2.2.1 m).2.2.2
    · exact (hipr_row hbox w).mpr (hbase.2.2.2.1 w) pos
    · exact (hc12a_row m).mpr (hbase.2.2.2.2.1 m).1
    · exact (hc12b_row w m).mpr fun hwm ↦ (hbase.2.2.2.2.1 m).2 w hwm
    · exact (hcap_row hbox).mpr hbase.2.2.2.2.2.1 capIdx
    · exact (hbigM_row hbox c).mpr (hbase.2.2.2.2.2.2.2.1 c).1
    · exact (hgl_row hbox w).mpr
        ⟨(hbase.2.2.2.2.2.2.2.2 w).1, (hbase.2.2.2.2.2.2.2.2 w).2.1⟩ isMax
  · rintro ⟨hbox, hbin, hrows⟩
    have hcoords := (grids.encodeCont_mem_box_iff s).mp hbox
    have hbins := (isBinaryVec_encodeBin_iff s).mp hbin
    have hcEq (k : Fin 6) (c : OilComp nW nM) :=
      (compEqRow_iff net grids hbox k c).mp fun pos ↦ hrows (.inl (pos, k, c))
    have hnn (f : Fin 11) (c : OilComp nW nM) : 0 ≤ s.contField f c :=
      le_trans (grids.minPoint_nonneg f c) (hcoords f c).1
    rw [oilInterpFeasible_iff, oilBaseFeasible_def]
    refine ⟨⟨fun c ↦ ⟨hnn 0 c, hnn 5 c, hnn 6 c, hnn 7 c, hnn 8 c, hnn 9 c, hnn 1 c, hnn 10 c,
        hnn 2 c, hnn 3 c, hnn 4 c, le_trans (hcoords 4 c).2 (grids.wct_maxPoint_le_one c)⟩,
      fun c ↦ ⟨hcEq 0 c, hcEq 1 c, hcEq 2 c, hcEq 3 c⟩,
      fun m ↦ ⟨(hm_row hbox 0 m).mp (fun pos ↦ hrows (.inr (.inl (pos, 0, m)))),
        (hm_row hbox 1 m).mp (fun pos ↦ hrows (.inr (.inl (pos, 1, m)))),
        (hm_row hbox 2 m).mp (fun pos ↦ hrows (.inr (.inl (pos, 2, m)))),
        (hm_row hbox 3 m).mp (fun pos ↦ hrows (.inr (.inl (pos, 3, m))))⟩,
      fun w ↦ (hipr_row hbox w).mp (fun pos ↦ hrows (.inr (.inr (.inl (pos, w))))),
      fun m ↦ ⟨(hc12a_row m).mp (hrows (.inr (.inr (.inr (.inl m))))),
        fun w hw ↦ (hc12b_row w m).mp (hrows (.inr (.inr (.inr (.inr (.inl (w, m))))))) hw⟩,
      (hcap_row hbox).mp (fun capIdx ↦ hrows (.inr (.inr (.inr (.inr (.inr (.inl capIdx))))))),
      ⟨fun w ↦ hcEq 5 (.inl w), fun m ↦ hcEq 5 (.inr m)⟩,
      fun c ↦ ⟨(hbigM_row hbox c).mp (hrows (.inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))))),
        hbins.1 c⟩,
      fun w ↦
        let hgl := (hgl_row hbox w).mp
          fun isMax ↦ hrows (.inr (.inr (.inr (.inr (.inr (.inr (.inr (isMax, w))))))))
        ⟨hgl.1, hgl.2, hbins.2 w⟩⟩, hcoords, fun c ↦ hcEq 4 c⟩

/-- For every feasible state `s` of the interpolated offshore oil model, the `MultilinearMINLP`
objective evaluates to `-totalOilProd s`. -/
theorem OilNetwork.origObj_encode_eq_neg_totalOilProd {nW nM : ℕ}
    {dimsField : Fin 11 → OilComp nW nM → ℕ} (net : OilNetwork nW nM)
    (grids : OilGrid nW nM dimsField) {s : OilState nW nM} (h : OilInterpFeasible net grids s) :
    (net.toMultilinearMINLP grids).origObj (encodeCont s) (encodeBin s) = -totalOilProd s := by
  have hmem := (net.oilInterpFeasible_iff_mem_origBoxFeasibleSet grids s).mp h
  rw [MultilinearMINLP.mem_origBoxFeasibleSet_iff] at hmem
  exact net.origObj_encode_eq_neg_totalOilProd_of_mem_box grids hmem.1

/-- Exact equivalence between the feasible set of `OilInterpFeasible net grids` and the
original-box feasible set of `net.toMultilinearMINLP grids`. -/
def OilNetwork.oilInterpFeasibleEquiv {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (net : OilNetwork nW nM) (grids : OilGrid nW nM dimsField) :
    {s : OilState nW nM // OilInterpFeasible net grids s} ≃
      (net.toMultilinearMINLP grids).origBoxFeasibleSet where
  toFun s := ⟨oilStateEquiv nW nM s.1,
    (net.oilInterpFeasible_iff_mem_origBoxFeasibleSet grids s.1).mp s.2⟩
  invFun q := ⟨(oilStateEquiv nW nM).symm q.1, by
    have hq := q.2; rw [← (oilStateEquiv nW nM).apply_symm_apply q.1] at hq
    exact (net.oilInterpFeasible_iff_mem_origBoxFeasibleSet grids
      ((oilStateEquiv nW nM).symm q.1)).mpr hq⟩
  left_inv s := Subtype.ext ((oilStateEquiv nW nM).left_inv s.1)
  right_inv q := Subtype.ext ((oilStateEquiv nW nM).right_inv q.1)

/-! ### 4. Non-degenerate offshore oil network witness -/

/-- Concrete two-well, one-manifold offshore network (`w = 0` satellite well, `w = 1` manifold
well routed to subsea manifold `m = 0`) with positive productivity indices and nonlinear VLP
curves capturing hydrostatic head, multiphase friction-watercut interaction, and lift-gas
lightening. -/
noncomputable def sampleOilNetwork : OilNetwork 2 1 where
  wellConn := ![none, some 0]
  vlpFunc _ v := v 1 + (1 / 2) * v 0 - 2 * v 2 + (1 / 2) * v 0 * v 4 + 10
  piIdx := ![2, 1]
  pRes := ![44, 54]
  qLiqMax := 50
  qInjMax := 30
  pSep := 10
  qInjMin := ![5, 5]
  qInjMaxWell := ![15, 15]
  bigM := 100

private noncomputable def wctSampleAxis : BreakpointGrid 2 where
  point := ![0, 1 / 2, 1]
  strictMono i j hij := by (fin_cases i <;> fin_cases j <;> simp_all); norm_num

private def flowPressSampleAxis : BreakpointGrid 2 where
  point := ![0, 25, 100]
  strictMono i j hij := by (fin_cases i <;> fin_cases j <;> simp_all); norm_num

/-- Domain-bounded 3-breakpoint grids (`dims = 2` on every axis) for `sampleOilNetwork`. -/
noncomputable def sampleOilGrid : OilGrid 2 1 (fun _ _ ↦ 2) where
  axis f _ := if f = 4 then wctSampleAxis else flowPressSampleAxis
  minPoint_nonneg f _ := by
    by_cases hf : f = 4 <;>
      simp [hf, BreakpointGrid.minPoint_def, wctSampleAxis, flowPressSampleAxis]
  wct_maxPoint_le_one _ := by simp [BreakpointGrid.maxPoint_def, Fin.last, wctSampleAxis]

/-- Active steady-state operating point for `sampleOilNetwork` producing `24` units of oil (`16`
from satellite well `0` and `8` from manifold well `1`) with active lift-gas injection on both
wells. -/
noncomputable def sampleOilState : OilState 2 1 where
  qLiq := Sum.elim ![20, 10] ![10]
  qWater := Sum.elim ![4, 2] ![2]
  qOil := Sum.elim ![16, 8] ![8]
  qGas := Sum.elim ![32, 24] ![24]
  qInj := Sum.elim ![10, 10] ![10]
  pUs := Sum.elim ![34, 44] ![26]
  pDs := Sum.elim ![13, 30] ![12]
  dpChoke := Sum.elim ![3, 4] ![2]
  iglr := Sum.elim ![1 / 2, 1] ![1]
  gor := Sum.elim ![2, 3] ![3]
  wct := Sum.elim ![1 / 5, 1 / 5] ![1 / 5]
  yComp := fun _ ↦ 1
  tGL := fun _ ↦ 1

private lemma multilinearInterp_sampleVlp (c : OilComp 2 1) (x : Fin 5 → ℝ)
    (hx : x ∈ (sampleOilGrid.vlpRectGrid c).box) :
    multilinearInterp (sampleOilGrid.vlpRectGrid c) (sampleOilNetwork.vlpFunc c) x =
      sampleOilNetwork.vlpFunc c x := by
  let G := sampleOilGrid.vlpRectGrid c
  change multilinearInterp G
      (fun v : Fin 5 → ℝ ↦ v 1 + (1 / 2) * v 0 - 2 * v 2 + (1 / 2) * v 0 * v 4 + 10) x =
    x 1 + (1 / 2) * x 0 - 2 * x 2 + (1 / 2) * x 0 * x 4 + 10
  have hmul_assoc :
      (fun v : Fin 5 → ℝ ↦ v 1 + (1 / 2) * v 0 - 2 * v 2 + (1 / 2) * v 0 * v 4 + 10) =
        fun v : Fin 5 → ℝ ↦
          ((v 1 + (1 / 2) * v 0) - 2 * v 2) + (1 / 2) * (v 0 * v 4) + 10 := by ext v; ring
  rw [hmul_assoc, multilinearInterp_add, multilinearInterp_add, multilinearInterp_sub_func,
    multilinearInterp_add, multilinearInterp_coord_on_box G 1 hx,
    multilinearInterp_const_mul, multilinearInterp_coord_on_box G 0 hx,
    multilinearInterp_const_mul, multilinearInterp_coord_on_box G 2 hx,
    multilinearInterp_const_mul, multilinearInterp_mul_coord_on_box G (by decide) hx,
    multilinearInterp_const_on_box G 10 hx]
  ring

/-- `sampleOilState` is feasible for both the exact and multilinearly interpolated offshore oil
production models on `sampleOilNetwork` and achieves positive total oil production `24 > 0` with
both satellite and manifold routing, positive productivity indices, active lift-gas injection, and
non-constant VLP curves. -/
theorem sampleOilState_feasible :
    OilExactFeasible sampleOilNetwork sampleOilState ∧
      OilInterpFeasible sampleOilNetwork sampleOilGrid sampleOilState ∧
      totalOilProd sampleOilState = 24 ∧ 0 < totalOilProd sampleOilState ∧
      (∀ w : Fin 2, 0 < sampleOilNetwork.piIdx w ∧ 0 < sampleOilState.qInj (.inl w)) ∧
      sampleOilNetwork.satelliteWells = {0} ∧ sampleOilNetwork.manifoldWells 0 = {1} ∧
      (∀ c : OilComp 2 1, sampleOilNetwork.vlpFunc c ![0, 10, 0, 0, 0] ≠
        sampleOilNetwork.vlpFunc c ![20, 10, 0, 0, 0]) := by
  have hman0 : sampleOilNetwork.manifoldWells 0 = {1} := by
    ext w; fin_cases w <;> simp [sampleOilNetwork]
  have hsat : sampleOilNetwork.satelliteWells = {0} := by
    ext w; fin_cases w <;> simp [sampleOilNetwork]
  have hbase : OilBaseFeasible sampleOilNetwork sampleOilState := by
    rw [oilBaseFeasible_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (w | m)
      · fin_cases w <;> (simp [sampleOilState]; norm_num)
      · fin_cases m; simp [sampleOilState]; norm_num
    · rintro (w | m)
      · fin_cases w <;> (simp [sampleOilState]; norm_num)
      · fin_cases m; simp [sampleOilState]; norm_num
    · intro m; fin_cases m; simp [hman0, sampleOilState]
    · intro w; fin_cases w <;> (simp [sampleOilNetwork, sampleOilState]; norm_num)
    · intro m; fin_cases m; simp [hman0, sampleOilState]
    · simp [Fin.sum_univ_two, sampleOilNetwork, sampleOilState]; norm_num
    · refine ⟨fun w ↦ ?_, fun m ↦ ?_⟩
      · fin_cases w <;> (simp [sampleOilNetwork, sampleOilState]; norm_num)
      · fin_cases m; simp [sampleOilNetwork, sampleOilState]; norm_num
    · rintro (w | m)
      · fin_cases w <;> (simp [sampleOilNetwork, sampleOilState, isBinary_iff]; norm_num)
      · fin_cases m; simp [sampleOilNetwork, sampleOilState, isBinary_iff]; norm_num
    · intro w; fin_cases w <;> (simp [sampleOilNetwork, sampleOilState, isBinary_iff]; norm_num)
  have hvlp_exact : ∀ c : OilComp 2 1, sampleOilState.pUs c = sampleOilNetwork.vlpFunc c
      ![sampleOilState.qLiq c, sampleOilState.pDs c, sampleOilState.iglr c,
        sampleOilState.gor c, sampleOilState.wct c] := by
    rintro (w | m)
    · fin_cases w <;> (simp [sampleOilNetwork, sampleOilState]; norm_num)
    · fin_cases m; simp [sampleOilNetwork, sampleOilState]; norm_num
  have hcoords : ∀ (f : Fin 11) (c : OilComp 2 1), sampleOilState.contField f c ∈
      Set.Icc (sampleOilGrid.axis f c).minPoint (sampleOilGrid.axis f c).maxPoint := by
    intro f c; cases c with
    | inl w =>
      (fin_cases w <;> fin_cases f <;>
        simp [sampleOilGrid, BreakpointGrid.minPoint_def, BreakpointGrid.maxPoint_def, Fin.last,
          wctSampleAxis, flowPressSampleAxis, sampleOilState]) <;> norm_num
    | inr m =>
      (fin_cases m; fin_cases f <;>
        simp [sampleOilGrid, BreakpointGrid.minPoint_def, BreakpointGrid.maxPoint_def, Fin.last,
          wctSampleAxis, flowPressSampleAxis, sampleOilState]) <;> norm_num
  have hvlp_interp : ∀ c : OilComp 2 1, sampleOilState.pUs c =
      multilinearInterp (sampleOilGrid.vlpRectGrid c) (sampleOilNetwork.vlpFunc c)
        ![sampleOilState.qLiq c, sampleOilState.pDs c, sampleOilState.iglr c,
          sampleOilState.gor c, sampleOilState.wct c] := fun c ↦ by
    have hbox_c : ![sampleOilState.qLiq c, sampleOilState.pDs c, sampleOilState.iglr c,
        sampleOilState.gor c, sampleOilState.wct c] ∈ (sampleOilGrid.vlpRectGrid c).box := by
      rw [RectGrid.mem_box_iff]; intro k; fin_cases k
      · simpa using hcoords 0 c
      · simpa using hcoords 1 c
      · simpa using hcoords 2 c
      · simpa using hcoords 3 c
      · simpa using hcoords 4 c
    rw [multilinearInterp_sampleVlp c _ hbox_c]; exact hvlp_exact c
  have hprod : totalOilProd sampleOilState = 24 := by
    simp [totalOilProd_apply, Fin.sum_univ_two, sampleOilState]; norm_num
  refine ⟨⟨hbase, hvlp_exact⟩, ⟨hbase, hcoords, hvlp_interp⟩, hprod, by linarith, ?_, hsat,
    hman0, fun c ↦ by simp [sampleOilNetwork]⟩
  intro w; fin_cases w <;> simp [sampleOilNetwork, sampleOilState]

/-- Non-emptiness witness for `OilInterpFeasible` and `(toMultilinearMINLP).origBoxFeasibleSet` on
a non-degenerate two-well, one-manifold offshore platform with positive oil production. -/
theorem exists_nontrivial_oilInterpFeasible_witness :
    Nonempty {s : OilState 2 1 // OilInterpFeasible sampleOilNetwork sampleOilGrid s} ∧
      {s : OilState 2 1 | OilInterpFeasible sampleOilNetwork sampleOilGrid s}.Nonempty ∧
      (sampleOilNetwork.toMultilinearMINLP sampleOilGrid).origBoxFeasibleSet.Nonempty ∧
      ∃ s : OilState 2 1,
        OilInterpFeasible sampleOilNetwork sampleOilGrid s ∧ 0 < totalOilProd s := by
  have h := sampleOilState_feasible
  exact ⟨⟨⟨sampleOilState, h.2.1⟩⟩, ⟨sampleOilState, h.2.1⟩,
    ⟨(encodeCont sampleOilState, encodeBin sampleOilState),
      (sampleOilNetwork.oilInterpFeasible_iff_mem_origBoxFeasibleSet
        sampleOilGrid sampleOilState).mp h.2.1⟩,
    ⟨sampleOilState, h.2.1, h.2.2.2.1⟩⟩

attribute [nolint defsWithUnderscore]
  OilComp OilNetwork.wellConn OilNetwork.vlpFunc OilNetwork.piIdx OilNetwork.pRes
  OilNetwork.qLiqMax OilNetwork.qInjMax OilNetwork.pSep OilNetwork.qInjMin
  OilNetwork.qInjMaxWell OilNetwork.bigM OilNetwork.manifoldWells OilNetwork.satelliteWells
  OilState.qLiq OilState.qWater OilState.qOil OilState.qGas OilState.qInj OilState.pUs
  OilState.pDs OilState.dpChoke OilState.iglr OilState.gor OilState.wct OilState.yComp
  OilState.tGL OilState.contField totalOilProd OilGrid.axis OilGrid.vlpRectGrid
  OilBaseFeasible OilExactFeasible OilInterpFeasible subRectGrid contCoordEquiv
  binCoordEquiv encodeCont encodeBin decodeOilState oilStateEquiv oilContDims
  OilGrid.toRectGrid oilNumConstr OilNetwork.toMultilinearMINLP
  OilNetwork.oilInterpFeasibleEquiv sampleOilNetwork sampleOilGrid sampleOilState

end Papers.arxiv_2502_21249

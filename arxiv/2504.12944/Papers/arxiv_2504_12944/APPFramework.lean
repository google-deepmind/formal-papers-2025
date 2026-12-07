module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Fairley, Rob Shone, Peter Jacko,
   Jefferson Huang, "A Bi-Objective Markov Decision Process Design approach to redundancy
   allocation with dynamic maintenance for a parallel system", arXiv:2504.12944 (v2),
   https://arxiv.org/abs/2504.12944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.NonDominatedSorting
public import Papers.arxiv_2504_12944.LPAndIDDMP
public import Papers.arxiv_2504_12944.FullyActiveBridge

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Approximate Pareto Population (APP) Framework, Algorithms 1–4, and Rate-Scaling Invariance

Formalizes `BOMDPDesignProblem` (`MP`), `APP` (`SP1`, `SP2(x)`), Proposition 1 and Remark 1
(Sec. 3.1), the critical-component reduction (Sec. 3.2), Appendix B.2 Algorithms 1–4 (`SP1`,
`SP2`, `APP`, `NonNestedDesigns`, `NonDomSolutions`), and Sec. 4.4 rate-scaling invariance of
`arXiv:2504.12944v2`.

Source erratum: Algorithm 1 (`\label{alg:sp1}`, `main_short.tex:1132`) writes
`\varepsilon \le \ln g^f_f` with `\Delta\varepsilon < 0`; this never enters from
`\varepsilon > \ln g^f_f` and loops infinitely once entered (`raw_sp1_guard_invariant`).
`sp1Loop` and `sp1Run` repair the guard to `fdopObj P (fdopOptDesign P kc) < ε`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2504_12944

/-! ### 1. General BO-MDP Design Framework, SP1, SP2, Proposition 1, and Remark 1 -/

/-- General bi-objective MDP design master problem `(MP)` over `D` and `Policy`. -/
structure BOMDPDesignProblem (D Policy : Type*) where
  /-- Feasible design set `X`. -/
  X : Set D
  /-- Design-dependent feasible policy set `\mathcal{M}(x)`. -/
  policies : D → Set Policy
  /-- First objective `f¹(x, μ)`. -/
  f₁ : D → Policy → ℝ
  /-- Second objective `f²(x, μ)`. -/
  f₂ : D → Policy → ℝ

namespace BOMDPDesignProblem
variable {D Policy : Type*}

/-- Master-problem feasible region `{(x, μ) | x ∈ X ∧ μ ∈ policies x}` for `MP`. -/
def mpFeasible (P : BOMDPDesignProblem D Policy) : Set (D × Policy) :=
  {z | z.1 ∈ P.X ∧ z.2 ∈ P.policies z.1}
theorem mpFeasible_def (P : BOMDPDesignProblem D Policy) :
    P.mpFeasible = {z | z.1 ∈ P.X ∧ z.2 ∈ P.policies z.1} := by rfl
@[simp] theorem mem_mpFeasible_iff {P : BOMDPDesignProblem D Policy} {z : D × Policy} :
    z ∈ P.mpFeasible ↔ z.1 ∈ P.X ∧ z.2 ∈ P.policies z.1 := by rfl

/-- Restricted feasible region `{(x, μ) | x ∈ X ∧ μ ∈ H x}` for subproblem `SP1`. -/
def sp1Feasible (P : BOMDPDesignProblem D Policy) (H : D → Set Policy) : Set (D × Policy) :=
  {z | z.1 ∈ P.X ∧ z.2 ∈ H z.1}
theorem sp1Feasible_def (P : BOMDPDesignProblem D Policy) (H : D → Set Policy) :
    P.sp1Feasible H = {z | z.1 ∈ P.X ∧ z.2 ∈ H z.1} := by rfl
@[simp] theorem mem_sp1Feasible_iff {P : BOMDPDesignProblem D Policy} {H : D → Set Policy}
    {z : D × Policy} : z ∈ P.sp1Feasible H ↔ z.1 ∈ P.X ∧ z.2 ∈ H z.1 := by rfl
theorem sp1Feasible_subset_mpFeasible {P : BOMDPDesignProblem D Policy} {H : D → Set Policy}
    (hsub : ∀ x ∈ P.X, H x ⊆ P.policies x) : P.sp1Feasible H ⊆ P.mpFeasible := fun _ hz ↦
  let h := mem_sp1Feasible_iff.mp hz; mem_mpFeasible_iff.mpr ⟨h.1, hsub _ h.1 h.2⟩

/-- Bi-objective vector `(f¹(x, μ), f²(x, μ))` in `Fin 2 → ℝ`. -/
def biObj (P : BOMDPDesignProblem D Policy) (z : D × Policy) : Fin 2 → ℝ :=
  ![P.f₁ z.1 z.2, P.f₂ z.1 z.2]
theorem biObj_def (P : BOMDPDesignProblem D Policy) :
    P.biObj = fun z ↦ ![P.f₁ z.1 z.2, P.f₂ z.1 z.2] := by rfl
@[simp] theorem biObj_zero (P : BOMDPDesignProblem D Policy) (z : D × Policy) :
    P.biObj z 0 = P.f₁ z.1 z.2 := by simp [biObj_def]
@[simp] theorem biObj_one (P : BOMDPDesignProblem D Policy) (z : D × Policy) :
    P.biObj z 1 = P.f₂ z.1 z.2 := by simp [biObj_def]

/-- Mixed-objective scalarization `f_w(x, μ) = w f¹(x, μ) + (1 - w) f²(x, μ)`. -/
def weightedObj (P : BOMDPDesignProblem D Policy) (w : ℝ) (z : D × Policy) : ℝ :=
  w * P.f₁ z.1 z.2 + (1 - w) * P.f₂ z.1 z.2
theorem weightedObj_def (P : BOMDPDesignProblem D Policy) :
    P.weightedObj = fun w z ↦ w * P.f₁ z.1 z.2 + (1 - w) * P.f₂ z.1 z.2 := by rfl
@[simp] theorem weightedObj_apply (P : BOMDPDesignProblem D Policy) (w : ℝ) (z : D × Policy) :
    P.weightedObj w z = w * P.f₁ z.1 z.2 + (1 - w) * P.f₂ z.1 z.2 := by rfl
theorem weightedObj_eq_multiobjective (P : BOMDPDesignProblem D Policy) (w : ℝ) (z : D × Policy) :
    P.weightedObj w z = Multiobjective.weightedObj ![w, 1 - w] P.biObj z := by
  rw [Multiobjective.weightedObj_fin_two, biObj_zero, biObj_one, weightedObj_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem isEfficient_of_isMinOn_weightedObj {P : BOMDPDesignProblem D Policy}
    {S : Set (D × Policy)} {w : ℝ} (hw : w ∈ Set.Ioo 0 1) {z : D × Policy} (hz : z ∈ S)
    (hmin : IsMinOn (P.weightedObj w) S z) : Multiobjective.IsEfficient S P.biObj z := by
  have hwPos : ∀ i : Fin 2, 0 < (![w, 1 - w] : Fin 2 → ℝ) i :=
    fun i ↦ by fin_cases i <;> [exact hw.1; exact sub_pos.mpr hw.2]
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hz hwPos fun u hu ↦ by
    simpa [weightedObj_eq_multiobjective] using hmin hu

/-- Pareto front `\mathcal{M}^*(x)` of the fixed-design subproblem `SP2(x)`. -/
def appSP2Front (P : BOMDPDesignProblem D Policy) (x : D) : Set Policy :=
  {μ | Multiobjective.IsEfficient (P.policies x) (fun μ' ↦ P.biObj (x, μ')) μ}
theorem appSP2Front_def (P : BOMDPDesignProblem D Policy) (x : D) : P.appSP2Front x =
    {μ | Multiobjective.IsEfficient (P.policies x) (fun μ' ↦ P.biObj (x, μ')) μ} := by rfl
@[simp] theorem mem_appSP2Front_iff {P : BOMDPDesignProblem D Policy} {x : D} {μ : Policy} :
    μ ∈ P.appSP2Front x ↔
      Multiobjective.IsEfficient (P.policies x) (fun μ' ↦ P.biObj (x, μ')) μ := by rfl

/-- Overall APP candidate population `{(x, μ) ∈ mpFeasible | x ∈ XStar ∧ μ ∈ MStar x}`. -/
def appPopulation (P : BOMDPDesignProblem D Policy) (XStar : Set D) (MStar : D → Set Policy) :
    Set (D × Policy) := {z | z ∈ P.mpFeasible ∧ z.1 ∈ XStar ∧ z.2 ∈ MStar z.1}
theorem appPopulation_def (P : BOMDPDesignProblem D Policy) (XStar : Set D)
    (MStar : D → Set Policy) : P.appPopulation XStar MStar =
      {z | z ∈ P.mpFeasible ∧ z.1 ∈ XStar ∧ z.2 ∈ MStar z.1} := by rfl
@[simp] theorem mem_appPopulation_iff {P : BOMDPDesignProblem D Policy} {XStar : Set D}
    {MStar : D → Set Policy} {z : D × Policy} : z ∈ P.appPopulation XStar MStar ↔
      z ∈ P.mpFeasible ∧ z.1 ∈ XStar ∧ z.2 ∈ MStar z.1 := by rfl

/-- Final approximate Pareto front of a finite population `R` computed via `frontZero`. -/
noncomputable def appApproxFront (R : Finset (D × Policy)) (P : BOMDPDesignProblem D Policy) :
    Finset (D × Policy) := Multiobjective.frontZero R P.biObj
theorem appApproxFront_def (R : Finset (D × Policy)) (P : BOMDPDesignProblem D Policy) :
    appApproxFront R P = Multiobjective.frontZero R P.biObj := by rfl
@[simp] theorem mem_appApproxFront_iff_isEfficient {R : Finset (D × Policy)}
    {P : BOMDPDesignProblem D Policy} {z : D × Policy} : z ∈ appApproxFront R P ↔
      Multiobjective.IsEfficient (R : Set (D × Policy)) P.biObj z :=
  by rw [appApproxFront_def, Multiobjective.mem_frontZero_iff_isEfficient]

end BOMDPDesignProblem

/-- **Proposition 1 (Section 3.1, lines 386–391)**: `(1 + ε)`-optimality of `H` implies
`P.weightedObj w zSP1 ≤ (1 + ε) * P.weightedObj w zStar` for all `w ∈ [0, 1]`. -/
theorem sp1_weighted_optimal_bound {D Policy : Type*} (P : BOMDPDesignProblem D Policy)
    (H : D → Set Policy) (hsub : ∀ x ∈ P.X, H x ⊆ P.policies x) {w ε : ℝ} (hw : w ∈ Set.Icc 0 1)
    {zStar zSP1 : D × Policy} (hzStar : zStar ∈ P.mpFeasible)
    (hzStarMin : IsMinOn (P.weightedObj w) P.mpFeasible zStar) (hzSP1 : zSP1 ∈ P.sp1Feasible H)
    (hzSP1Min : IsMinOn (P.weightedObj w) (P.sp1Feasible H) zSP1)
    (hEps : ∀ w' ∈ Set.Icc 0 1, ∀ x ∈ P.X, ∀ μ ∈ P.policies x,
      ∃ μH ∈ H x, P.weightedObj w' (x, μH) ≤ (1 + ε) * P.weightedObj w' (x, μ)) :
    zSP1 ∈ P.mpFeasible ∧ P.weightedObj w zStar ≤ P.weightedObj w zSP1 ∧
      P.weightedObj w zSP1 ≤ (1 + ε) * P.weightedObj w zStar := by
  have hmp := P.sp1Feasible_subset_mpFeasible hsub hzSP1
  obtain ⟨hx, hμ⟩ := P.mem_mpFeasible_iff.mp hzStar
  obtain ⟨μH, hm, hle⟩ := hEps w hw zStar.1 hx zStar.2 hμ
  exact ⟨hmp, hzStarMin hmp, (hzSP1Min (P.mem_sp1Feasible_iff (z := (zStar.1, μH)) |>.mpr
    ⟨hx, hm⟩)).trans hle⟩

/-- `Finset.inf'` variant of Proposition 1 (`sp1_weighted_optimal_bound`). -/
theorem sp1_weighted_optimal_bound_finset {D Policy : Type*} (P : BOMDPDesignProblem D Policy)
    (H : D → Finset Policy) (hHne : ∀ x ∈ P.X, (H x).Nonempty)
    (hsub : ∀ x ∈ P.X, (H x : Set Policy) ⊆ P.policies x) {w ε : ℝ} (hw : w ∈ Set.Icc 0 1)
    {zStar zSP1 : D × Policy} (hzStar : zStar ∈ P.mpFeasible)
    (hzStarMin : IsMinOn (P.weightedObj w) P.mpFeasible zStar)
    (hzSP1 : zSP1 ∈ P.sp1Feasible fun x ↦ (H x : Set Policy))
    (hzSP1Min : IsMinOn (P.weightedObj w) (P.sp1Feasible fun x ↦ (H x : Set Policy)) zSP1)
    (hEps : ∀ w' ∈ Set.Icc 0 1, ∀ (x : D) (hx : x ∈ P.X) (μ : Policy), μ ∈ P.policies x →
      (H x).inf' (hHne x hx) (fun μ' ↦ P.weightedObj w' (x, μ')) ≤
        (1 + ε) * P.weightedObj w' (x, μ)) :
    zSP1 ∈ P.mpFeasible ∧ P.weightedObj w zStar ≤ P.weightedObj w zSP1 ∧
      P.weightedObj w zSP1 ≤ (1 + ε) * P.weightedObj w zStar := by
  refine sp1_weighted_optimal_bound P (fun x ↦ (H x : Set Policy)) hsub hw hzStar hzStarMin
    hzSP1 hzSP1Min fun w' hw' x hx μ hμ ↦ ?_
  obtain ⟨μH, hm, he⟩ := (H x).exists_mem_eq_inf' (hHne x hx) (fun μ' ↦ P.weightedObj w' (x, μ'))
  exact ⟨μH, hm, he ▸ hEps w' hw' x hx μ hμ⟩

/-- Explicit two-design, two-policy instance realizing Remark 1 for `ε`. -/
def remark1Problem (ε : ℝ) : BOMDPDesignProblem Bool Bool where
  X := Set.univ; policies _ := Set.univ
  f₁ x μ := if x then (if μ then 1 else 1 + ε) else 1 + ε
  f₂ x μ := if x then (if μ then 1 else 1 + ε) else 1 + ε
theorem remark1Problem_def (ε : ℝ) : remark1Problem ε = ⟨Set.univ, fun _ ↦ Set.univ,
    fun x μ ↦ if x then (if μ then 1 else 1 + ε) else 1 + ε,
    fun x μ ↦ if x then (if μ then 1 else 1 + ε) else 1 + ε⟩ := by rfl
theorem remark1Problem_weightedObj (ε w : ℝ) (x μ : Bool) :
    (remark1Problem ε).weightedObj w (x, μ) =
      if x then (if μ then 1 else 1 + ε) else 1 + ε := by
  rw [BOMDPDesignProblem.weightedObj_apply, remark1Problem_def]; dsimp only
  cases x <;> cases μ <;> ring

/-- **Remark 1 (`\label{sec3remark}`, lines 406–408)**: For any `ε > 0`, `(false, false)` is
optimal for `SP1` and already Pareto optimal for `SP2(false)`, yet incurs `1 + ε` loss. -/
theorem remark1_sp2_no_improvement_witness {ε : ℝ} (hε : 0 < ε) :
    let P := remark1Problem ε; let H : Bool → Set Bool := fun _ ↦ {false}
    (∀ x ∈ P.X, H x ⊆ P.policies x) ∧ (true, true) ∈ P.mpFeasible ∧
    (false, false) ∈ P.sp1Feasible H ∧ (∀ w ∈ Set.Icc 0 1,
      IsMinOn (P.weightedObj w) P.mpFeasible (true, true) ∧
      (∀ x ∈ P.X, ∀ μ ∈ P.policies x,
        ∃ μH ∈ H x, P.weightedObj w (x, μH) ≤ (1 + ε) * P.weightedObj w (x, μ)) ∧
      IsMinOn (P.weightedObj w) (P.sp1Feasible H) (false, false) ∧
      IsMinOn (fun μ ↦ P.weightedObj w (false, μ)) (P.policies false) false ∧
      false ∈ P.appSP2Front false ∧
      P.weightedObj w (false, false) = (1 + ε) * P.weightedObj w (true, true) ∧
      P.weightedObj w (true, true) < P.weightedObj w (false, false)) := by
  dsimp only; refine ⟨fun _ _ _ _ ↦ trivial, ⟨trivial, trivial⟩, ⟨trivial, rfl⟩, fun w _ ↦ ?_⟩
  simp only [isMinOn_iff, Prod.forall, BOMDPDesignProblem.mem_appSP2Front_iff,
    Multiobjective.isEfficient_iff, remark1Problem_weightedObj]
  refine ⟨?_, ?_, ?_, fun _ _ ↦ by simp, ⟨trivial, fun μ _ hlt ↦ ?_⟩, by simp, by simpa using hε⟩
  · intro x μ _; cases x <;> cases μ <;> simp <;> linarith
  · intro x _ μ _; refine ⟨false, rfl, ?_⟩; cases x <;> cases μ <;> simp <;> nlinarith
  · intro x μ hz; have hμ : μ = false := ((remark1Problem ε).mem_sp1Feasible_iff.mp hz).2
    subst hμ; cases x <;> simp
  · exact lt_irrefl _ ((show (remark1Problem ε).biObj (false, μ) = (remark1Problem ε).biObj
      (false, false) from by funext i; fin_cases i <;> simp [remark1Problem_def]) ▸ hlt)

/-! ### 2. Section 3.2 Critical-Component Single-Heuristic Reduction -/

/-- Lifting a feasible policy `π` on `d ≤ x.copyCount ≤ P.copies` (with symmetry-broken `x`
satisfying `kc`) yields a feasible `p-IDDMP` solution `(πLift, x)`. -/
theorem isIDDMPFeasible_lift_of_le {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    {d : Fin N → ℕ} (hdP : ∀ i, d i ≤ P.copies i) {π : StateActionFreq (P.withCopies d)}
    (hπ : IsDMPFeasible (P.withCopies d) π) {x : BinaryDesign P.copies}
    (hxSym : x.IsSymmetryBroken) (hxKc : kc.Satisfies x.copyCount)
    (hdx : ∀ i, d i ≤ x.copyCount i) :
    let πLift := liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hdP π
    IsIDDMPFeasible P kc πLift x ∧ bodmpBiObj P πLift = bodmpBiObj (P.withCopies d) π := by
  intro πLift
  have hLift := isDMPFeasible_liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hdP rfl rfl hπ
  refine ⟨?_, bodmpBiObj_liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hdP rfl rfl π⟩
  rw [isIDDMPFeasible_iff]; refine ⟨hLift, hxKc, hxSym, fun i j ↦ ?_⟩
  by_cases hxj : x i j = true
  · exact iddmp_link_of_eq_true hLift hxj
  · have hxf : x i j = false := Bool.eq_false_iff.mpr hxj
    have hge : d i ≤ j.val := le_trans (hdx i) ((hxSym.eq_false_iff i j).mp hxf)
    rw [hxf]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine le_of_eq (Finset.sum_eq_zero fun s₂ _ ↦ Finset.sum_eq_zero fun a₂ ha₂ ↦ ?_)
    dsimp only [πLift]; rw [liftStateActionFreq_def]; split_ifs with hs₂ ha_un <;> try rfl
    have h1 : P.copies i - d i ≤ (s₂ i).damaged := hs₂ i; have hdi := hdP i
    have h2 : a₂.start i ≤ (s₂ i).damaged - (P.copies i - d i) := by
      simpa [unembedDMPState_def] using ha_un i
    have hdam := (Finset.mem_filter.mp ha₂).2; rw [postDecision_damaged] at hdam; omega

/-- **Section 3.2 Critical-Component Reduction (line 417)**: Any knapsack-feasible sub-design
`d ≤ x.copyCount ≤ P.copies` is emulated by lifting `fullyActiveFreq` on `P.withCopies d`. -/
theorem critical_component_emulated_by_fullyActive {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) (x : BinaryDesign P.copies) (hxSym : x.IsSymmetryBroken)
    (hxKc : kc.Satisfies x.copyCount) {d : Fin N → ℕ} (hdx : ∀ i, d i ≤ x.copyCount i)
    (hc : Monotone P.usageCost) :
    have hdP : ∀ i, d i ≤ P.copies i := fun i ↦ le_trans (hdx i) (x.copyCount_le i)
    let πLift := liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hdP
      (fullyActiveFreq (P.withCopies d))
    IsIDDMPFeasible P kc πLift (dopCanonicalBin (M := P.copies) d) ∧
      IsIDDMPFeasible P kc πLift x ∧ bodmpBiObj P πLift = bodopBiObjInt P d := by
  intro hdP _; obtain ⟨hID_d, hBi⟩ := isIDDMPFeasible_lift_fullyActive P kc hdP (hxKc.anti hdx) hc
  exact ⟨hID_d, (isIDDMPFeasible_lift_of_le P kc hdP (isDMPFeasible_fullyActive _)
    hxSym hxKc hdx).1, hBi⟩

/-! ### 3. Appendix B.2 Algorithms 1–4 -/

/-- Design `x₁` is strictly nested in `x₂` when `∀ i, x₁ i ≤ x₂ i` and `∃ i, x₁ i < x₂ i`. -/
def IsStrictlyNested {N : ℕ} (x₁ x₂ : Fin N → ℕ) : Prop := (∀ i, x₁ i ≤ x₂ i) ∧ ∃ i, x₁ i < x₂ i
theorem isStrictlyNested_def {N : ℕ} :
    (IsStrictlyNested (N := N)) = fun x₁ x₂ ↦ (∀ i, x₁ i ≤ x₂ i) ∧ ∃ i, x₁ i < x₂ i := by rfl
@[simp] theorem isStrictlyNested_iff {N : ℕ} {x₁ x₂ : Fin N → ℕ} :
    IsStrictlyNested x₁ x₂ ↔ (∀ i, x₁ i ≤ x₂ i) ∧ ∃ i, x₁ i < x₂ i := by rfl
theorem isStrictlyNested_iff_lt {N : ℕ} {x₁ x₂ : Fin N → ℕ} :
    IsStrictlyNested x₁ x₂ ↔ x₁ < x₂ := by rw [isStrictlyNested_iff, Pi.lt_def, Pi.le_def]

/-- Filter `xs` to designs not strictly nested in any other (`NonNestedDesigns`). -/
def nonNestedDesigns {N : ℕ} (xs : List (ℝ × ℝ × (Fin N → ℕ))) :
    List (ℝ × ℝ × (Fin N → ℕ)) := xs.filter fun sol ↦
  !xs.any fun sol' ↦ decide ((∀ i, sol.2.2 i ≤ sol'.2.2 i) ∧ ∃ i, sol.2.2 i < sol'.2.2 i)
theorem mem_nonNestedDesigns_iff {N : ℕ} {xs : List (ℝ × ℝ × (Fin N → ℕ))}
    {sol : ℝ × ℝ × (Fin N → ℕ)} : sol ∈ nonNestedDesigns xs ↔
      sol ∈ xs ∧ ∀ sol' ∈ xs, ¬ IsStrictlyNested sol.2.2 sol'.2.2 := by
  simp [nonNestedDesigns, isStrictlyNested_iff]
theorem nonNestedDesigns_subset {N : ℕ} {xs : List (ℝ × ℝ × (Fin N → ℕ))}
    {sol : ℝ × ℝ × (Fin N → ℕ)} (h : sol ∈ nonNestedDesigns xs) : sol ∈ xs :=
  (mem_nonNestedDesigns_iff.mp h).1

theorem exists_mem_nonNestedDesigns_ge {N : ℕ} {xs : List (ℝ × ℝ × (Fin N → ℕ))}
    {sol : ℝ × ℝ × (Fin N → ℕ)} (hsol : sol ∈ xs) :
    ∃ solMax ∈ nonNestedDesigns xs, ∀ i, sol.2.2 i ≤ solMax.2.2 i := by
  classical
  let S := xs.toFinset.filter fun y ↦ ∀ i, sol.2.2 i ≤ y.2.2 i
  obtain ⟨solMax, hMaxS, hMaxCard⟩ := S.exists_max_image (fun y ↦ ∑ i : Fin N, y.2.2 i)
    ⟨sol, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hsol, fun _ ↦ le_rfl⟩⟩
  rw [Finset.mem_filter, List.mem_toFinset] at hMaxS
  refine ⟨solMax, mem_nonNestedDesigns_iff.mpr
    ⟨hMaxS.1, fun sol' hsol' ⟨hle, i₀, hlt⟩ ↦ ?_⟩, hMaxS.2⟩
  have h1 := hMaxCard sol' (Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr hsol', fun i ↦ le_trans (hMaxS.2 i) (hle i)⟩)
  have h2 := Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩; omega

theorem nonNestedDesigns_emulates_policy {N : ℕ} (P : DMPParams N)
    {xs : List (ℝ × ℝ × (Fin N → ℕ))} {sol : ℝ × ℝ × (Fin N → ℕ)} (hsol : sol ∈ xs)
    {π₁ : StateActionFreq (P.withCopies sol.2.2)}
    (hπ₁ : IsDMPFeasible (P.withCopies sol.2.2) π₁) :
    ∃ (solMax : ℝ × ℝ × (Fin N → ℕ)) (_ : solMax ∈ nonNestedDesigns xs)
      (hdom : ∀ i, sol.2.2 i ≤ solMax.2.2 i),
      let πLift := liftStateActionFreq (P₁ := P.withCopies sol.2.2)
        (P₂ := P.withCopies solMax.2.2) hdom π₁
      IsDMPFeasible (P.withCopies solMax.2.2) πLift ∧
        bodmpBiObj (P.withCopies solMax.2.2) πLift = bodmpBiObj (P.withCopies sol.2.2) π₁ :=
  let ⟨solMax, hMax, hdom⟩ := exists_mem_nonNestedDesigns_ge hsol
  ⟨solMax, hMax, hdom,
    isDMPFeasible_liftStateActionFreq (P₁ := P.withCopies sol.2.2)
      (P₂ := P.withCopies solMax.2.2) hdom rfl rfl hπ₁,
    bodmpBiObj_liftStateActionFreq (P₁ := P.withCopies sol.2.2)
      (P₂ := P.withCopies solMax.2.2) hdom rfl rfl π₁⟩

private lemma fin2_lt_iff {x y : Fin 2 → ℝ} :
    x < y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 ∧ (x 0 < y 0 ∨ x 1 < y 1) := by
  rw [Pi.lt_def, Pi.le_def, Fin.forall_fin_two, Fin.exists_fin_two, and_assoc]

/-- **Algorithm 4 (`NonDomSolutions`, lines 1184–1201)**: filter to non-dominated entries. -/
noncomputable def nonDomSolutions {α : Type*} (pop : List α) (obj : α → Fin 2 → ℝ) : List α := by
  classical
  exact pop.filter fun sol ↦ !pop.any fun sol' ↦
    decide (obj sol' 0 ≤ obj sol 0 ∧ obj sol' 1 ≤ obj sol 1 ∧
      (obj sol' 0 < obj sol 0 ∨ obj sol' 1 < obj sol 1))
theorem mem_nonDomSolutions_iff {α : Type*} {pop : List α} {obj : α → Fin 2 → ℝ} {sol : α} :
    sol ∈ nonDomSolutions pop obj ↔ sol ∈ pop ∧ ∀ sol' ∈ pop,
      ¬ (obj sol' 0 ≤ obj sol 0 ∧ obj sol' 1 ≤ obj sol 1 ∧
        (obj sol' 0 < obj sol 0 ∨ obj sol' 1 < obj sol 1)) := by
  classical
  simp [nonDomSolutions]
theorem nonDomSolutions_subset {α : Type*} {pop : List α} {obj : α → Fin 2 → ℝ} {sol : α}
    (h : sol ∈ nonDomSolutions pop obj) : sol ∈ pop := (mem_nonDomSolutions_iff.mp h).1
theorem toFinset_nonDomSolutions {α : Type*} [DecidableEq α] (pop : List α)
    (obj : α → Fin 2 → ℝ) :
    (nonDomSolutions pop obj).toFinset = Multiobjective.frontZero pop.toFinset obj := by
  ext s; simp only [List.mem_toFinset, mem_nonDomSolutions_iff,
    Multiobjective.mem_frontZero_iff, fin2_lt_iff]
theorem mem_nonDomSolutions_iff_isEfficient {α : Type*} [DecidableEq α] {pop : List α}
    {obj : α → Fin 2 → ℝ} {sol : α} : sol ∈ nonDomSolutions pop obj ↔
      Multiobjective.IsEfficient (pop.toFinset : Set α) obj sol := by
  rw [← Multiobjective.mem_frontZero_iff_isEfficient, ← toFinset_nonDomSolutions,
    List.mem_toFinset]
theorem isEfficient_of_mem_nonDomSolutions {α : Type*} {pop : List α} {obj : α → Fin 2 → ℝ}
    {sol : α} (h : sol ∈ nonDomSolutions pop obj) :
    Multiobjective.IsEfficient {x | x ∈ pop} obj sol :=
  let ⟨hm, hnd⟩ := mem_nonDomSolutions_iff.mp h
  ⟨hm, fun _ h' hlt ↦ hnd _ h' (fin2_lt_iff.mp hlt)⟩

/-- `nonDomSolutions` is nonempty whenever the input population `pop` is nonempty. -/
theorem nonDomSolutions_ne_nil {α : Type*} {pop : List α} (hpop : pop ≠ [])
    (obj : α → Fin 2 → ℝ) : nonDomSolutions pop obj ≠ [] := by
  classical
  have hne : pop.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil pop hpop
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  obtain ⟨y, hy⟩ := Multiobjective.frontZero_nonempty_of_nonempty hne obj
  rw [← toFinset_nonDomSolutions, List.mem_toFinset] at hy
  exact List.ne_nil_of_mem hy
theorem isEfficient_pair_exp_iff {α : Type*} (S : Set α) (f₁ f₂ : α → ℝ) (u : α) :
    Multiobjective.IsEfficient S (fun x ↦ ![f₁ x, Real.exp (f₂ x)]) u ↔
      Multiobjective.IsEfficient S (fun x ↦ ![f₁ x, f₂ x]) u := by
  simp only [Multiobjective.isEfficient_iff, fin2_lt_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.exp_le_exp, Real.exp_lt_exp]
theorem frontZero_pair_exp_eq {α : Type*} (R : Finset α) (f₁ f₂ : α → ℝ) :
    Multiobjective.frontZero R (fun x ↦ ![f₁ x, Real.exp (f₂ x)]) =
      Multiobjective.frontZero R (fun x ↦ ![f₁ x, f₂ x]) := by
  ext u; simp only [Multiobjective.mem_frontZero_iff_isEfficient, isEfficient_pair_exp_iff]

/-- Finite set of box- and knapsack-feasible integer designs `d ≤ P.copies`, `kc.Satisfies d`. -/
noncomputable def dopFeasibleFinset {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) :
    Finset (Fin N → ℕ) := by
  classical
  exact (Fintype.piFinset fun i : Fin N ↦ Finset.range (P.copies i + 1)).filter kc.Satisfies
@[simp] theorem mem_dopFeasibleFinset_iff {N K : ℕ} {P : DMPParams N}
    {kc : KnapsackConstraint K N} {d : Fin N → ℕ} :
    d ∈ dopFeasibleFinset P kc ↔ (∀ i, d i ≤ P.copies i) ∧ kc.Satisfies d := by
  classical
  simp [dopFeasibleFinset, Fintype.mem_piFinset]
theorem dopFeasibleFinset_nonempty {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) :
    (dopFeasibleFinset P kc).Nonempty :=
  ⟨fun _ ↦ 0, mem_dopFeasibleFinset_iff.mpr ⟨fun _ ↦ Nat.zero_le _, kc.satisfies_zero⟩⟩

/-- Global `F-DOP` optimal design minimizing `fdopObj P` over `dopFeasibleFinset P kc`. -/
noncomputable def fdopOptDesign {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) :
    Fin N → ℕ := Classical.choose ((dopFeasibleFinset P kc).exists_min_image (fdopObj P)
  (dopFeasibleFinset_nonempty P kc))
theorem fdopOptDesign_mem {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) :
    fdopOptDesign P kc ∈ dopFeasibleFinset P kc := (Classical.choose_spec
  ((dopFeasibleFinset P kc).exists_min_image (fdopObj P) (dopFeasibleFinset_nonempty P kc))).1
theorem isMinOn_fdopOptDesign {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) :
    IsMinOn (fdopObj P) (dopFeasibleFinset P kc : Set (Fin N → ℕ)) (fdopOptDesign P kc) :=
  fun d hd ↦ (Classical.choose_spec ((dopFeasibleFinset P kc).exists_min_image (fdopObj P)
    (dopFeasibleFinset_nonempty P kc))).2 d hd

/-- Output tuple `(g^o_f, ln g^f_f, x_f)` returned by `F-DOP`. -/
noncomputable def fdopSolve {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) :
    ℝ × ℝ × (Fin N → ℕ) := let d := fdopOptDesign P kc; (bodopOpObjInt P d, fdopObj P d, d)

/-- Optimal tuple `(g^o, ln g^f, x)` for `ε-δ-DOP` minimizing `edopGObj P δ` subject to
`fdopObj P d ≤ ε` over `dopFeasibleFinset P kc`. -/
noncomputable def edopSolve {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ ε : ℝ) : ℝ × ℝ × (Fin N → ℕ) := by
  classical
  let Sε := (dopFeasibleFinset P kc).filter fun d ↦ fdopObj P d ≤ ε
  let d := if hNe : Sε.Nonempty then Classical.choose (Sε.exists_min_image (edopGObj P δ) hNe)
    else fdopOptDesign P kc
  exact (bodopOpObjInt P d, fdopObj P d, d)
theorem edopSolve_mem_and_obj {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ ε : ℝ) : (edopSolve P kc δ ε).2.2 ∈ dopFeasibleFinset P kc ∧
      (edopSolve P kc δ ε).1 = bodopOpObjInt P (edopSolve P kc δ ε).2.2 ∧
      (edopSolve P kc δ ε).2.1 = fdopObj P (edopSolve P kc δ ε).2.2 := by
  classical
  dsimp only [edopSolve]; refine ⟨?_, rfl, rfl⟩; split_ifs with hNe
  · exact Finset.mem_of_mem_filter _ (Classical.choose_spec
      (Finset.exists_min_image _ (edopGObj P δ) hNe)).1
  · exact fdopOptDesign_mem P kc
theorem edopSolve_spec {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) (δ ε : ℝ)
    (hε : fdopObj P (fdopOptDesign P kc) ≤ ε) :
    fdopObj P (fdopOptDesign P kc) ≤ (edopSolve P kc δ ε).2.1 ∧
      (edopSolve P kc δ ε).2.1 ≤ ε ∧
      IsMinOn (edopGObj P δ) {d | d ∈ dopFeasibleFinset P kc ∧ fdopObj P d ≤ ε}
        (edopSolve P kc δ ε).2.2 := by
  classical
  have hNe : ((dopFeasibleFinset P kc).filter fun d ↦ fdopObj P d ≤ ε).Nonempty :=
    ⟨fdopOptDesign P kc, Finset.mem_filter.mpr ⟨fdopOptDesign_mem P kc, hε⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_min_image _ (edopGObj P δ) hNe)
  have heq : (edopSolve P kc δ ε).2.2 = Classical.choose
      (Finset.exists_min_image _ (edopGObj P δ) hNe) := by dsimp only [edopSolve]; split_ifs; rfl
  have hmem := edopSolve_mem_and_obj P kc δ ε
  exact ⟨hmem.2.2 ▸ isMinOn_fdopOptDesign P kc hmem.1,
    (hmem.2.2.trans (congrArg _ heq)) ▸ (Finset.mem_filter.mp hspec.1).2,
    fun d hd ↦ heq ▸ hspec.2 d (Finset.mem_filter.mpr hd)⟩
theorem edopSolve_isEfficient {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    {δ ε : ℝ} (hε : fdopObj P (fdopOptDesign P kc) ≤ ε)
    (haug : 0 < (1 + δ) * dopLastUsageCost P) :
    Multiobjective.IsEfficient (dopFeasibleFinset P kc : Set (Fin N → ℕ)) (bodopBiObjInt P)
      (edopSolve P kc δ ε).2.2 := by
  have hspec := edopSolve_spec P kc δ ε hε; have hmem := edopSolve_mem_and_obj P kc δ ε
  refine ⟨hmem.1, fun d hd hlt ↦ ?_⟩
  simp only [fin2_lt_iff, bodopBiObjInt_zero, bodopBiObjInt_one] at hlt
  have hmin : edopGObj P δ (edopSolve P kc δ ε).2.2 ≤ edopGObj P δ d :=
    hspec.2.2 ⟨hd, ((fdopObj_le_iff P d _).mpr hlt.2.1).trans (hmem.2.2 ▸ hspec.2.1)⟩
  rw [edopGObj_def, edopGObj_def] at hmin; rcases hlt with ⟨h0, h1, h0lt | h1lt⟩ <;> nlinarith

/-- Threshold update step `ε ↦ ln g^f(ε) + Δε` in Algorithm 1. -/
noncomputable def sp1NextEps {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε ε : ℝ) : ℝ := (edopSolve P kc δ ε).2.1 + Δε
theorem sp1NextEps_lt_of_le {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ : ℝ) {Δε ε : ℝ} (hΔ : Δε < 0) (hε : fdopObj P (fdopOptDesign P kc) ≤ ε) :
    sp1NextEps P kc δ Δε ε ≤ ε + Δε ∧ sp1NextEps P kc δ Δε ε < ε := by
  have hle := (edopSolve_spec P kc δ ε hε).2.1; rw [sp1NextEps]; exact ⟨by linarith, by linarith⟩
private lemma sp1_measure_lt {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ : ℝ) {Δε ε : ℝ} (hΔ : Δε < 0) (hε : fdopObj P (fdopOptDesign P kc) < ε) :
    Nat.ceil ((sp1NextEps P kc δ Δε ε - fdopObj P (fdopOptDesign P kc)) / (-Δε)) <
      Nat.ceil ((ε - fdopObj P (fdopOptDesign P kc)) / (-Δε)) := by
  have hpos : 0 < -Δε := neg_pos.mpr hΔ; have hle := (sp1NextEps_lt_of_le P kc δ hΔ hε.le).1
  have hcp : 0 < Nat.ceil ((ε - fdopObj P (fdopOptDesign P kc)) / (-Δε)) :=
    Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hε) hpos)
  refine lt_of_le_of_lt (Nat.ceil_le.mpr ?_) (Nat.sub_lt hcp Nat.one_pos)
  have hdiv : (sp1NextEps P kc δ Δε ε - fdopObj P (fdopOptDesign P kc)) / (-Δε) ≤
      (ε - fdopObj P (fdopOptDesign P kc)) / (-Δε) - 1 := by
    rw [← div_self hpos.ne', ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hpos.le
  rw [Nat.cast_sub hcp, Nat.cast_one]
  linarith [Nat.le_ceil ((ε - fdopObj P (fdopOptDesign P kc)) / (-Δε))]

/-- Repaired `while` loop of **Algorithm 1 (`SP1`, lines 1132–1136)**: iterates while
`fdopObj P (fdopOptDesign P kc) < ε` (and `Δε < 0`). -/
noncomputable def sp1Loop {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε ε : ℝ) : List (ℝ × ℝ × (Fin N → ℕ)) :=
  if _h : fdopObj P (fdopOptDesign P kc) < ε ∧ Δε < 0 then
    edopSolve P kc δ ε :: sp1Loop P kc δ Δε (sp1NextEps P kc δ Δε ε)
  else []
termination_by Nat.ceil ((ε - fdopObj P (fdopOptDesign P kc)) / (-Δε))
decreasing_by exact sp1_measure_lt P kc δ _h.2 _h.1

/-- Definitional unfolding equality for `sp1Loop`. -/
theorem sp1Loop_def {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε ε : ℝ) :
    sp1Loop P kc δ Δε ε =
      if fdopObj P (fdopOptDesign P kc) < ε ∧ Δε < 0 then
        edopSolve P kc δ ε :: sp1Loop P kc δ Δε (sp1NextEps P kc δ Δε ε)
      else [] := by
  conv_lhs => rw [sp1Loop]
  split_ifs <;> rfl

/-- **Algorithm 1 (`SP1`, lines 1124–1140)**: prepends `fdopSolve P kc` to `sp1Loop`. -/
noncomputable def sp1Run {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε εInit : ℝ) : List (ℝ × ℝ × (Fin N → ℕ)) := fdopSolve P kc :: sp1Loop P kc δ Δε εInit

/-- Definitional equality for `sp1Run`. -/
lemma sp1Run_def {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε εInit : ℝ) :
    sp1Run P kc δ Δε εInit = fdopSolve P kc :: sp1Loop P kc δ Δε εInit := by rfl

/-- When `fdopObj P (fdopOptDesign P kc) < ε` and `Δε < 0`, `sp1Loop` is nonempty and contains
`edopSolve P kc δ ε` at its head. -/
theorem sp1Loop_head_mem {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ : ℝ) {Δε ε : ℝ} (hε : fdopObj P (fdopOptDesign P kc) < ε) (hΔ : Δε < 0) :
    edopSolve P kc δ ε ∈ sp1Loop P kc δ Δε ε ∧ 1 ≤ (sp1Loop P kc δ Δε ε).length := by
  rw [sp1Loop_def]
  simp [hε, hΔ]

theorem sp1Loop_length_le {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) (δ Δε ε : ℝ) :
    (sp1Loop P kc δ Δε ε).length ≤ Nat.ceil ((ε - fdopObj P (fdopOptDesign P kc)) / (-Δε)) := by
  rw [sp1Loop]; split_ifs with h
  · have ih := sp1Loop_length_le P kc δ Δε (sp1NextEps P kc δ Δε ε)
    have hdec := sp1_measure_lt P kc δ h.2 h.1; rw [List.length_cons]; omega
  · exact Nat.zero_le _
termination_by Nat.ceil ((ε - fdopObj P (fdopOptDesign P kc)) / (-Δε))
decreasing_by exact sp1_measure_lt P kc δ h.2 h.1
theorem sp1Run_length_le {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε εInit : ℝ) : (sp1Run P kc δ Δε εInit).length ≤
      1 + Nat.ceil ((εInit - fdopObj P (fdopOptDesign P kc)) / (-Δε)) := by
  rw [sp1Run, List.length_cons, Nat.add_comm 1]; exact Nat.succ_le_succ (sp1Loop_length_le ..)
private theorem sp1Loop_mem {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε ε : ℝ) {sol : ℝ × ℝ × (Fin N → ℕ)} (hsol : sol ∈ sp1Loop P kc δ Δε ε) :
    sol.2.1 ≤ ε ∧ sol.2.2 ∈ dopFeasibleFinset P kc ∧
      sol.1 = bodopOpObjInt P sol.2.2 ∧ sol.2.1 = fdopObj P sol.2.2 := by
  rw [sp1Loop] at hsol; split_ifs at hsol with h
  · rcases List.mem_cons.mp hsol with rfl | htail
    · exact ⟨(edopSolve_spec P kc δ ε h.1.le).2.1, edopSolve_mem_and_obj P kc δ ε⟩
    · obtain ⟨h1, h2⟩ := sp1Loop_mem P kc δ Δε (sp1NextEps P kc δ Δε ε) htail
      exact ⟨h1.trans (sp1NextEps_lt_of_le P kc δ h.2 h.1.le).2.le, h2⟩
  · cases hsol
termination_by Nat.ceil ((ε - fdopObj P (fdopOptDesign P kc)) / (-Δε))
decreasing_by exact sp1_measure_lt P kc δ h.2 h.1

/-- Every entry produced by `sp1Loop` is Pareto efficient for `bodopBiObjInt P` over
`dopFeasibleFinset P kc` whenever `0 < (1 + δ) * dopLastUsageCost P`. -/
theorem sp1Loop_isEfficient {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    {δ Δε ε : ℝ} (haug : 0 < (1 + δ) * dopLastUsageCost P)
    {sol : ℝ × ℝ × (Fin N → ℕ)} (hsol : sol ∈ sp1Loop P kc δ Δε ε) :
    Multiobjective.IsEfficient (dopFeasibleFinset P kc : Set (Fin N → ℕ))
      (bodopBiObjInt P) sol.2.2 := by
  rw [sp1Loop] at hsol; split_ifs at hsol with h
  · rcases List.mem_cons.mp hsol with rfl | htail
    · exact edopSolve_isEfficient P kc h.1.le haug
    · exact sp1Loop_isEfficient P kc haug htail
  · cases hsol
termination_by Nat.ceil ((ε - fdopObj P (fdopOptDesign P kc)) / (-Δε))
decreasing_by exact sp1_measure_lt P kc δ h.2 h.1
theorem sp1Loop_pairwise_lfr_gt {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε ε : ℝ) : (sp1Loop P kc δ Δε ε).Pairwise (fun a b ↦ b.2.1 < a.2.1) := by
  rw [sp1Loop]; split_ifs with h
  · refine List.pairwise_cons.mpr
      ⟨fun b hb ↦ ?_, sp1Loop_pairwise_lfr_gt P kc δ Δε (sp1NextEps P kc δ Δε ε)⟩
    have hb_le := (sp1Loop_mem P kc δ Δε (sp1NextEps P kc δ Δε ε) hb).1
    rw [sp1NextEps] at hb_le; linarith [h.2]
  · exact List.Pairwise.nil
termination_by Nat.ceil ((ε - fdopObj P (fdopOptDesign P kc)) / (-Δε))
decreasing_by exact sp1_measure_lt P kc δ h.2 h.1
theorem sp1Run_mem_dopFeasibleFinset {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε εInit : ℝ) {sol : ℝ × ℝ × (Fin N → ℕ)} (hsol : sol ∈ sp1Run P kc δ Δε εInit) :
    sol.2.2 ∈ dopFeasibleFinset P kc ∧
      sol.1 = bodopOpObjInt P sol.2.2 ∧ sol.2.1 = fdopObj P sol.2.2 := by
  rw [sp1Run, List.mem_cons] at hsol; rcases hsol with rfl | htail
  · exact ⟨fdopOptDesign_mem P kc, rfl, rfl⟩
  · exact (sp1Loop_mem P kc δ Δε εInit htail).2

/-- **Raw Algorithm 1 Guard Erratum Witness (`main_short.tex:1132`)**: Under `Δε < 0` and
`ε ≤ fdopObj P (fdopOptDesign P kc)`, every iterate of `sp1NextEps` remains `≤ lfrOpt`. -/
theorem raw_sp1_guard_invariant {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ : ℝ) {Δε ε : ℝ} (hΔ : Δε < 0) (hε : ε ≤ fdopObj P (fdopOptDesign P kc)) :
    ∀ n : ℕ, (sp1NextEps P kc δ Δε)^[n] ε ≤ fdopObj P (fdopOptDesign P kc) := by
  intro n; induction n with
  | zero => exact hε
  | succ n ih =>
    classical
    rw [Function.iterate_succ_apply', sp1NextEps]; dsimp only [edopSolve]; split_ifs with hNe
    · linarith [(Finset.mem_filter.mp (Classical.choose_spec
        (Finset.exists_min_image _ (edopGObj P δ) hNe)).1).2]
    · linarith

/-- Existence of a global optimal LP frequency `πStar` for `p-DMP` by compactness. -/
theorem exists_pdmpOptFreq {N : ℕ} (P : DMPParams N) (p : ℝ) : ∃ πStar : StateActionFreq P,
    IsDMPFeasible P πStar ∧ IsMinOn (pdmpObj P p) {π | IsDMPFeasible P π} πStar := by
  have hev : ∀ s a, Continuous (fun π : StateActionFreq P ↦ π s a) :=
    fun s a ↦ (continuous_apply a).comp (continuous_apply s)
  have hF : IsClosed {π : StateActionFreq P | IsDMPFeasible P π} := by
    rw [show {π : StateActionFreq P | IsDMPFeasible P π} =
        (⋂ s, ⋂ a, {π | 0 ≤ π s a}) ∩ ({π | ∑ s, ∑ a, π s a = 1} ∩
          ⋂ s', {π | ∑ s, ∑ a, dmpRate P s a s' * π s a = 0}) by
      ext π; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, isDMPFeasible_iff]]
    exact (isClosed_iInter fun s ↦ isClosed_iInter fun a ↦ isClosed_le continuous_const
      (hev s a)).inter ((isClosed_eq (continuous_finsetSum _ fun s _ ↦
        continuous_finsetSum _ fun a _ ↦ hev s a) continuous_const).inter
        (isClosed_iInter fun s' ↦ isClosed_eq (continuous_finsetSum _ fun s _ ↦
          continuous_finsetSum _ fun a _ ↦ continuous_const.mul (hev s a)) continuous_const))
  have hC : Continuous (pdmpObj P p) := by
    rw [show pdmpObj P p = fun π ↦ ∑ s, ∑ a, pCostRate P p s a * π s a from
      funext fun π ↦ pdmpObj_def P p π]
    exact continuous_finsetSum _ fun s _ ↦ continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (hev s a)
  exact ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    hF fun _ hπ s _ a _ ↦ ⟨hπ.nonneg s a, hπ.le_one s a⟩).exists_isMinOn
    ⟨fullyActiveFreq P, isDMPFeasible_fullyActive P⟩ hC.continuousOn

/-- Every `IsDMPFeasible P π` has strictly positive system failure probability. -/
theorem bodmpFailObj_pos_of_isDMPFeasible {N : ℕ} {P : DMPParams N}
    {π : StateActionFreq P} (hπ : IsDMPFeasible P π) : 0 < bodmpFailObj P π := by
  classical
  let S := Finset.univ.filter fun s : DMPState P.copies ↦ ∃ a : FeasibleAction s, 0 < π s a
  have hSne : S.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hEmp
    have h0 : ∀ s a, π s a = 0 := fun s a ↦ le_antisymm (not_lt.mp fun hp ↦
      hEmp (Finset.mem_univ s) ⟨a, hp⟩) (hπ.nonneg s a); simpa [h0] using hπ.sum_eq_one
  obtain ⟨sMin, hsMin, hMin⟩ := S.exists_min_image (fun s ↦ ∑ i : Fin N, (s i).healthy) hSne
  obtain ⟨a₀, ha₀⟩ := (Finset.mem_filter.mp hsMin).2
  have hsum_ge : ∀ (f : ∀ s : DMPState P.copies, FeasibleAction s → ℝ), (∀ s a, 0 ≤ f s a) →
      f sMin a₀ ≤ ∑ s, ∑ a, f s a := fun f hf ↦ le_trans
    (Finset.single_le_sum (fun a _ ↦ hf sMin a) (Finset.mem_univ a₀))
    (Finset.single_le_sum (f := fun s : DMPState P.copies ↦ ∑ a : FeasibleAction s, f s a)
      (fun s _ ↦ Finset.sum_nonneg fun a _ ↦ hf s a) (Finset.mem_univ sMin))
  have hZ : ∀ i : Fin N, (sMin i).healthy = 0 := by
    by_contra hNot; push Not at hNot; obtain ⟨i₀, hi₀⟩ := hNot
    have hi₀_pos : 0 < (sMin i₀).healthy := Nat.pos_of_ne_zero hi₀
    have hpd : 0 < (postDecision sMin a₀ i₀).healthy := by simpa [postDecision_healthy]
    let s' := failStep (postDecision sMin a₀) i₀ hpd
    have hsum : ∑ i : Fin N, (s' i).healthy < ∑ i : Fin N, (sMin i).healthy := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · rcases eq_or_ne i i₀ with rfl | hi
        · simp [s', CompState.fail_healthy, postDecision_healthy]
        · simp [s', hi, postDecision_healthy]
      · simp only [s', failStep_same, CompState.fail_healthy, postDecision_healthy]; omega
    have hs'0 : ∀ a', π s' a' = 0 := fun a' ↦ le_antisymm (not_lt.mp fun hp ↦ not_lt_of_ge
      (hMin s' (Finset.mem_filter.mpr ⟨Finset.mem_univ s', a', hp⟩)) hsum) (hπ.nonneg s' a')
    have htnn : ∀ s a, 0 ≤ dmpRate P s a s' * π s a := fun s a ↦ by
      rcases eq_or_ne s s' with rfl | hne
      · rw [hs'0 a, mul_zero]
      · exact mul_nonneg (dmpRate_nonneg_of_ne P a hne.symm) (hπ.nonneg s a)
    have hrate : 0 < dmpRate P sMin a₀ s' := dmpRate_failStep P sMin a₀ i₀ hpd ▸
      mul_pos (Nat.cast_pos.mpr hi₀_pos) (P.failRate_pos i₀)
    nlinarith [hsum_ge _ htnn, hπ.balance s']
  have hfc : failCostRate P sMin a₀ = 1 := failCostRate_def P sMin a₀ ▸ ite_eq_left_iff.mpr
    fun hn ↦ absurd (fun i ↦ by simp [postDecision_healthy, hZ i]) hn
  have hle : failCostRate P sMin a₀ * π sMin a₀ ≤ bodmpFailObj P π := bodmpFailObj_def P π ▸
    hsum_ge _ fun s a ↦ mul_nonneg (by rw [failCostRate_def]; split_ifs <;> norm_num)
      (hπ.nonneg s a)
  rw [hfc, one_mul] at hle; linarith

/-- Chosen `p-DMP` optimal state-action frequency on `P`. -/
noncomputable def pdmpOptFreq {N : ℕ} (P : DMPParams N) (p : ℝ) : StateActionFreq P :=
  Classical.choose (exists_pdmpOptFreq P p)
theorem pdmpOptFreq_spec {N : ℕ} (P : DMPParams N) (p : ℝ) : IsDMPFeasible P (pdmpOptFreq P p) ∧
    IsMinOn (pdmpObj P p) {π | IsDMPFeasible P π} (pdmpOptFreq P p) :=
  Classical.choose_spec (exists_pdmpOptFreq P p)
theorem pdmpOptFreq_isEfficient {N : ℕ} (P : DMPParams N) {p : ℝ} (hp : 0 < p) :
    Multiobjective.IsEfficient {π | IsDMPFeasible P π} (bodmpBiObj P) (pdmpOptFreq P p) :=
  pdmp_optimal_isEfficient P hp (pdmpOptFreq_spec P p).1 (pdmpOptFreq_spec P p).2

/-- Unified solution record for `Population = (StaticSolutions \ NonNestedDesigns) ∪
DynamicSolutions` in **Algorithm 3 (`APP`, line 1176)**. -/
inductive APPSolution (N : ℕ) where
  /-- Static `BO-DOP` solution `(g^o, ln g^f, x)`. -/
  | static (opObj logFailObj : ℝ) (design : Fin N → ℕ)
  /-- Dynamic `p-DMP` solution `(g^o, ln g^f, designIdx, p, x)`. -/
  | dynamic (opObj logFailObj : ℝ) (designIdx : ℕ) (penalty : ℝ) (design : Fin N → ℕ)

namespace APPSolution
/-- Operational cost `g^o` of an `APPSolution`. -/
def opObj {N : ℕ} : APPSolution N → ℝ | static gO _ _ => gO | dynamic gO _ _ _ _ => gO
/-- Log-failure rate `ln g^f` of an `APPSolution`. -/
def logFailObj {N : ℕ} : APPSolution N → ℝ | static _ l _ => l | dynamic _ l _ _ _ => l
/-- Component copy-count design vector `x` of an `APPSolution`. -/
def design {N : ℕ} : APPSolution N → Fin N → ℕ | static _ _ d => d | dynamic _ _ _ _ d => d
/-- Bi-objective vector `(g^o, ln g^f)` used by `nonDomSolutions`. -/
def logBiObj {N : ℕ} (s : APPSolution N) : Fin 2 → ℝ := ![s.opObj, s.logFailObj]
/-- Bi-objective vector `(g^o, g^f)` matching `bodmpBiObj`. -/
noncomputable def biObj {N : ℕ} (s : APPSolution N) : Fin 2 → ℝ :=
  ![s.opObj, Real.exp s.logFailObj]
end APPSolution

/-- **Algorithm 2 (`SP2`, lines 1144–1159)**: penalty sweep for design `d` with budget `fuel`. -/
noncomputable def sp2PenaltyLoop {N : ℕ} (P : DMPParams N) (d : Fin N → ℕ)
    (designIdx : ℕ) (lfrStatic p Δp : ℝ) : ℕ → List (APPSolution N)
  | 0 => []
  | fuel + 1 =>
    let Pd := P.withCopies d; let π := pdmpOptFreq Pd p; let lfr := Real.log (bodmpFailObj Pd π)
    let sol := APPSolution.dynamic (bodmpOpObj Pd π) lfr designIdx p d
    if lfr = lfrStatic then [sol]
    else sol :: sp2PenaltyLoop P d designIdx lfrStatic (p * Δp) Δp fuel

theorem sp2PenaltyLoop_sound {N : ℕ} (P : DMPParams N) (d : Fin N → ℕ)
    (designIdx : ℕ) (lfrStatic p₀ Δp : ℝ) (fuel : ℕ) (hp : 0 < p₀) (hΔ : 0 < Δp)
    {sol : APPSolution N} (hsol : sol ∈ sp2PenaltyLoop P d designIdx lfrStatic p₀ Δp fuel) :
    ∃ p : ℝ, 0 < p ∧ let Pd := P.withCopies d; let π := pdmpOptFreq Pd p
      sol = APPSolution.dynamic (bodmpOpObj Pd π) (Real.log (bodmpFailObj Pd π)) designIdx p d ∧
      Multiobjective.IsEfficient {π' | IsDMPFeasible Pd π'} (bodmpBiObj Pd) π ∧
      sol.biObj = bodmpBiObj Pd π := by
  have hstep : ∀ p : ℝ, 0 < p → let Pd := P.withCopies d; let π := pdmpOptFreq Pd p
      let s := APPSolution.dynamic (bodmpOpObj Pd π) (Real.log (bodmpFailObj Pd π)) designIdx p d
      Multiobjective.IsEfficient {π' | IsDMPFeasible Pd π'} (bodmpBiObj Pd) π ∧
        s.biObj = bodmpBiObj Pd π := fun p hp' ↦ ⟨pdmpOptFreq_isEfficient _ hp', by
    funext i; fin_cases i <;> simp [APPSolution.biObj, APPSolution.opObj, APPSolution.logFailObj,
      Real.exp_log (bodmpFailObj_pos_of_isDMPFeasible (pdmpOptFreq_spec _ p).1)]⟩
  induction fuel generalizing p₀ with
  | zero => simp [sp2PenaltyLoop] at hsol
  | succ fuel ih =>
    dsimp only [sp2PenaltyLoop] at hsol; split_ifs at hsol
    · rw [List.mem_singleton] at hsol; subst hsol; exact ⟨p₀, hp, rfl, hstep p₀ hp⟩
    · rcases List.mem_cons.mp hsol with rfl | htail
      · exact ⟨p₀, hp, rfl, hstep p₀ hp⟩
      · exact ih (p₀ * Δp) (mul_pos hp hΔ) htail

/-- Dynamic solutions collected by **Algorithm 3 (`APP`)** across `nonNestedDesigns`. -/
noncomputable def appDynamicSolutions {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε εInit pMin Δp : ℝ) (sp2Fuel : ℕ) : List (APPSolution N) :=
  ((nonNestedDesigns (sp1Run P kc δ Δε εInit)).zipIdx 1).flatMap fun ⟨(_, lfrS, d), idx⟩ ↦
    sp2PenaltyLoop P d idx lfrS pMin Δp sp2Fuel

/-- Combined candidate population `(StaticSolutions \ NonNestedDesigns) ∪ DynamicSolutions`. -/
noncomputable def appPopulationList {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε εInit pMin Δp : ℝ) (sp2Fuel : ℕ) : List (APPSolution N) := by
  classical
  let staticSols := sp1Run P kc δ Δε εInit; let nonNested := nonNestedDesigns staticSols
  let nestedStatic := (staticSols.filter fun sol ↦ !decide (sol ∈ nonNested)).map
    fun sol ↦ APPSolution.static sol.1 sol.2.1 sol.2.2
  exact nestedStatic ++ appDynamicSolutions P kc δ Δε εInit pMin Δp sp2Fuel

/-- **Algorithm 3 (`APP`, lines 1163–1180)**: non-dominated front of `appPopulationList`. -/
noncomputable def appAlgorithm {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε εInit pMin Δp : ℝ) (sp2Fuel : ℕ) : List (APPSolution N) :=
  nonDomSolutions (appPopulationList P kc δ Δε εInit pMin Δp sp2Fuel) APPSolution.logBiObj

theorem appAlgorithm_isEfficient {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε εInit pMin Δp : ℝ) (sp2Fuel : ℕ) {sol : APPSolution N}
    (hsol : sol ∈ appAlgorithm P kc δ Δε εInit pMin Δp sp2Fuel) :
    let pop := appPopulationList P kc δ Δε εInit pMin Δp sp2Fuel
    sol ∈ pop ∧ Multiobjective.IsEfficient {x | x ∈ pop} APPSolution.logBiObj sol ∧
      Multiobjective.IsEfficient {x | x ∈ pop} APPSolution.biObj sol :=
  let hlog := isEfficient_of_mem_nonDomSolutions hsol
  ⟨hlog.mem, hlog, (isEfficient_pair_exp_iff _ APPSolution.opObj _ sol).mpr hlog⟩

/-- `appAlgorithm` returns a nonempty approximate Pareto front whenever `0 < sp2Fuel`. -/
theorem appAlgorithm_ne_nil {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ Δε εInit pMin Δp : ℝ) {sp2Fuel : ℕ} (hfuel : 0 < sp2Fuel) :
    appAlgorithm P kc δ Δε εInit pMin Δp sp2Fuel ≠ [] := by
  refine nonDomSolutions_ne_nil ?_ _
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hfuel.ne'
  have hfdop : fdopSolve P kc ∈ sp1Run P kc δ Δε εInit := by
    rw [sp1Run_def]; exact List.mem_cons_self
  obtain ⟨solMax, hMax, -⟩ := exists_mem_nonNestedDesigns_ge hfdop
  have hzipNe : (nonNestedDesigns (sp1Run P kc δ Δε εInit)).zipIdx 1 ≠ [] := by
    rw [ne_eq, List.zipIdx_eq_nil_iff]
    exact List.ne_nil_of_mem hMax
  obtain ⟨⟨solDyn, idx⟩, hzip⟩ := List.exists_mem_of_ne_nil _ hzipNe
  have hsp2 : sp2PenaltyLoop P solDyn.2.2 idx solDyn.2.1 pMin Δp (fuel' + 1) ≠ [] := by
    dsimp only [sp2PenaltyLoop]
    split_ifs <;> simp
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hsp2
  dsimp only [appPopulationList]
  have hym : y ∈ appDynamicSolutions P kc δ Δε εInit pMin Δp (fuel' + 1) :=
    List.mem_flatMap.mpr ⟨(solDyn, idx), hzip, hy⟩
  exact List.ne_nil_of_mem (List.mem_append_right _ hym)

/-- Every member of `appPopulationList` realizes an `IsIDDMPFeasible P kc` joint solution. -/
theorem appPopulationList_isIDDMPFeasible {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) (hc : Monotone P.usageCost) (δ Δε εInit pMin Δp : ℝ)
    (hp : 0 < pMin) (hΔ : 0 < Δp) (sp2Fuel : ℕ) {sol : APPSolution N}
    (hsol : sol ∈ appPopulationList P kc δ Δε εInit pMin Δp sp2Fuel) :
    ∃ (π : StateActionFreq P) (x : BinaryDesign P.copies),
      IsIDDMPFeasible P kc π x ∧ bodmpBiObj P π = sol.biObj := by
  classical
  dsimp only [appPopulationList] at hsol; rcases List.mem_append.mp hsol with hstat | hdyn
  · obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hstat
    obtain ⟨hmem, ho1, ho2⟩ :=
      sp1Run_mem_dopFeasibleFinset P kc δ Δε εInit (List.mem_filter.mp hraw).1
    obtain ⟨hID, hBi⟩ := isIDDMPFeasible_lift_fullyActive P kc
      (mem_dopFeasibleFinset_iff.mp hmem).1 (mem_dopFeasibleFinset_iff.mp hmem).2 hc
    refine ⟨_, dopCanonicalBin (M := P.copies) raw.2.2, hID, hBi.trans ?_⟩
    funext i; fin_cases i <;>
      simp [APPSolution.biObj, APPSolution.opObj, APPSolution.logFailObj, ho1, ho2, exp_fdopObj]
  · rw [appDynamicSolutions, List.mem_flatMap] at hdyn
    obtain ⟨⟨⟨_, _, d⟩, idx⟩, hzip, hsp2⟩ := hdyn
    have hmem := mem_dopFeasibleFinset_iff.mp (sp1Run_mem_dopFeasibleFinset P kc δ Δε εInit
      (nonNestedDesigns_subset (List.fst_mem_of_mem_zipIdx hzip))).1
    obtain ⟨p, _, rfl, -, hBi_sol⟩ :=
      sp2PenaltyLoop_sound P d idx _ pMin Δp sp2Fuel hp hΔ hsp2
    have hcnt : BinaryDesign.copyCount (dopCanonicalBin (M := P.copies) d) = d := by
      rw [← dopCopyCount_eq_copyCount, dopCopyCount_dopCanonicalBin hmem.1]
    have hlift := isIDDMPFeasible_lift_of_le P kc hmem.1 (pdmpOptFreq_spec (P.withCopies d) p).1
      ((isDOPSymmetryBroken_iff_binaryDesign _).mp (isDOPSymmetryBroken_dopCanonicalBin d))
      (hcnt.symm ▸ hmem.2) (fun i ↦ by rw [hcnt])
    exact ⟨_, dopCanonicalBin (M := P.copies) d, hlift.1, hlift.2.trans hBi_sol.symm⟩

/-! ### 4. Section 4.4 Rate-Scaling Invariance -/

/-- Expected single-repair cost `r_i / (m_i * τ_i)` under componentwise rate scaling `m`. -/
noncomputable def expectedSingleRepairCost {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (i : Fin N) : ℝ := P.repairCost i / (m i * P.repairRate i)
theorem expectedSingleRepairCost_def {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ) :
    expectedSingleRepairCost P m = fun i ↦ P.repairCost i / (m i * P.repairRate i) := by rfl
@[simp] theorem expectedSingleRepairCost_apply {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (i : Fin N) : expectedSingleRepairCost P m i = P.repairCost i / (m i * P.repairRate i) := by
  rfl
theorem expectedSingleRepairCost_eq_inv_mul {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (i : Fin N) : expectedSingleRepairCost P m i = (m i)⁻¹ * (P.repairCost i / P.repairRate i) :=
  by rw [expectedSingleRepairCost_apply]; ring
theorem expectedSingleRepairCost_scaleComponentRates {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) (i : Fin N) : expectedSingleRepairCost (scaleComponentRates P m hm)
      (fun _ ↦ 1) i = expectedSingleRepairCost P m i := by
  rw [expectedSingleRepairCost_apply, expectedSingleRepairCost_apply, one_mul]
theorem expectedSingleRepairCost_mul {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ) (c : ℝ)
    (i : Fin N) :
    expectedSingleRepairCost P (fun j ↦ c * m j) i = c⁻¹ * expectedSingleRepairCost P m i := by
  simp only [expectedSingleRepairCost_apply]; ring

@[simp] theorem bodopOpObjInt_scaleComponentRates {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) (x : Fin N → ℕ) : bodopOpObjInt (scaleComponentRates P m hm) x =
    bodopOpObjInt P x := by simp [bodopOpObjInt_def]
@[simp] theorem bodopFailObjInt_scaleComponentRates {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) (x : Fin N → ℕ) : bodopFailObjInt (scaleComponentRates P m hm) x =
    bodopFailObjInt P x := by simp [bodopFailObjInt_def]
@[simp] theorem bodopBiObjInt_scaleComponentRates {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) (x : Fin N → ℕ) : bodopBiObjInt (scaleComponentRates P m hm) x =
    bodopBiObjInt P x := by simp [bodopBiObjInt_def]
@[simp] theorem fdopObj_scaleComponentRates {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) (x : Fin N → ℕ) :
    fdopObj (scaleComponentRates P m hm) x = fdopObj P x := by simp [fdopObj_def]
@[simp] theorem edopGObj_scaleComponentRates {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) (δ : ℝ) (x : Fin N → ℕ) : edopGObj (scaleComponentRates P m hm) δ x =
    edopGObj P δ x := by simp [edopGObj_def, dopLastUsageCost_def]

/-- Proportional rate scaling `(c * m_i)` equals uniform scaling by `c > 0` after `m_i`. -/
theorem scaleComponentRates_mul_eq_scaleRates {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) {c : ℝ} (hc : 0 < c) :
    scaleComponentRates P (fun i ↦ c * m i) (fun i ↦ mul_pos hc (hm i)) =
      scaleRates (scaleComponentRates P m hm) c hc := by
  rw [scaleRates_def]; change DMPParams.mk _ _ _ _ _ _ _ = DMPParams.mk _ _ _ _ _ _ _
  congr 1 <;> funext i <;> exact mul_assoc _ _ _

/-- Proportional componentwise rate scaling `(c * m_i)` with `c > 0` preserves `IsDMPFeasible`. -/
theorem isDMPFeasible_scaleComponentRates_mul_iff {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) {c : ℝ} (hc : 0 < c) (π : StateActionFreq P) :
    IsDMPFeasible (scaleComponentRates P (fun i ↦ c * m i) (fun i ↦ mul_pos hc (hm i))) π ↔
      IsDMPFeasible (scaleComponentRates P m hm) π := by
  have hrate : ∀ (s : DMPState P.copies) (a : FeasibleAction s) (s' : DMPState P.copies),
      dmpRate (scaleComponentRates P (fun i ↦ c * m i) (fun i ↦ mul_pos hc (hm i))) s a s' =
        c * dmpRate (scaleComponentRates P m hm) s a s' := fun s a s' ↦ by
    rw [dmpRate_def, dmpRate_def, dmpTotalExitRate_def, dmpTotalExitRate_def,
      dmpOffDiagRate_def, dmpOffDiagRate_def]; dsimp only; split_ifs
    · rw [mul_neg, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_add]; congr 1 <;> split_ifs <;> ring
  rw [isDMPFeasible_iff, isDMPFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun s' ↦ ?_
  simp_rw [hrate, mul_assoc, ← Finset.mul_sum]; exact mul_eq_zero_iff_left hc.ne'

/-- Proportional componentwise rate scaling `(c * m_i)` with `c > 0` preserves `bodmpBiObj`. -/
theorem bodmpBiObj_scaleComponentRates_mul {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) {c : ℝ} (hc : 0 < c) (π : StateActionFreq P) :
    bodmpBiObj (scaleComponentRates P (fun i ↦ c * m i) (fun i ↦ mul_pos hc (hm i))) π =
      bodmpBiObj (scaleComponentRates P m hm) π := by
  rw [bodmpBiObj_def, bodmpBiObj_def, bodmpOpObj_def, bodmpOpObj_def,
    bodmpFailObj_def, bodmpFailObj_def]
  simp only [opCostRate_def, usageCostRate_def, repairCostRate_def, failCostRate_def]

/-- Proportional componentwise rate scaling `(c * m_i)` with `c > 0` preserves the full `BO-DMP`
Pareto front. -/
theorem isEfficient_bodmpBiObj_scaleComponentRates_mul_iff {N : ℕ} (P : DMPParams N)
    (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) {c : ℝ} (hc : 0 < c) (π : StateActionFreq P) :
    Multiobjective.IsEfficient {π' | IsDMPFeasible (scaleComponentRates P (fun i ↦ c * m i)
        (fun i ↦ mul_pos hc (hm i))) π'}
      (bodmpBiObj (scaleComponentRates P (fun i ↦ c * m i) (fun i ↦ mul_pos hc (hm i)))) π ↔
      Multiobjective.IsEfficient {π' | IsDMPFeasible (scaleComponentRates P m hm) π'}
        (bodmpBiObj (scaleComponentRates P m hm)) π := by
  rw [Multiobjective.isEfficient_iff, Multiobjective.isEfficient_iff]
  simp only [Set.mem_ofPred_eq, isDMPFeasible_scaleComponentRates_mul_iff P m hm hc,
    bodmpBiObj_scaleComponentRates_mul P m hm hc]

end Papers.arxiv_2504_12944

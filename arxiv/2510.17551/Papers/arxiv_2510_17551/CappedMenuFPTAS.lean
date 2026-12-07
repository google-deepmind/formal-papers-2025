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
public import Papers.arxiv_2510_17551.MarkovObstruction
public import Papers.arxiv_2510_17551.ProductGridDP
public import Papers.arxiv_2510_17551.NumericsAndFPTAS
public import Papers.arxiv_2510_17551.DiscretizationError
public import Papers.arxiv_2510_17551.DiscretizationFPTAS

import Papers.arxiv_2510_17551.Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Cap FPTAS Under Risk Repair

Section 7 (`cor:cap-fptas`, `main.tex:1670–1710`) of Benjamin Marsh,
*The Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under standard Lean
axioms.

## Main declarations

* `capFptasKappa`, `capFptasEta`, `ValidatedLowerEnclosures`, `fptasCapDP`, `fptasCapWork`,
  `capFptas_bicriteria`, `capFptas_with_repair`: downward tissue/risk dynamic program bicriteria
  guarantee and exact cap `(1 + ε)`-FPTAS under same-menu risk repair in work
  `A_tot * (1 + ⌈6 κ_cap / ε⌉)^n * (1 + ⌈3 κ_cap / ε⌉)` (`cor:cap-fptas`).
* `dwell_lengthening_risk_repair`: checkable `K_rep = 1 / β` negative dwell-derivative sufficient
  repair condition (`main.tex:1709`).

## Source correspondence

* `main.tex`: Section 7, lines 1670–1710 (`cor:cap-fptas`).
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

/-! ## Exact Cap FPTAS Under Risk Repair (`cor:cap-fptas`, `main.tex:1670–1710`) -/

section CapFPTAS

/-- Cap complexity parameter
`κ_cap = (pBar * Γ + ρ * (E + 1)) * max (1 / η₀) (K_rep / T_0)` (`cor:cap-fptas`,
`main.tex:1674–1676`). -/
noncomputable def capFptasKappa (inst : FiniteMenuScalarInstance) (ρ η₀ Krep : ℝ) : ℝ :=
  (inst.pBar * fptasGamma inst + ρ * ((inst.E + 1 : ℕ) : ℝ)) * max (1 / η₀) (Krep / inst.T0)

/-- Definitional equality for `capFptasKappa`. -/
theorem capFptasKappa_def (inst : FiniteMenuScalarInstance) (ρ η₀ Krep : ℝ) :
    capFptasKappa inst ρ η₀ Krep =
      (inst.pBar * fptasGamma inst + ρ * ((inst.E + 1 : ℕ) : ℝ)) *
        max (1 / η₀) (Krep / inst.T0) := by rfl

/-- Target cap slack tolerance `η_ε = min η₀ (ε * T_0 / K_rep)` (`main.tex:1692`). -/
noncomputable def capFptasEta (η₀ ε T0 Krep : ℝ) : ℝ :=
  min η₀ (ε * T0 / Krep)

/-- Definitional equality for `capFptasEta`. -/
theorem capFptasEta_def (η₀ ε T0 Krep : ℝ) :
    capFptasEta η₀ ε T0 Krep = min η₀ (ε * T0 / Krep) := by rfl

/-- Coordinate value of downward tissue node `c : Fin (Kp + 1)` on `{0, pBar / Kp, ..., pBar}`
(degenerating to `{0}` when `Kp = 0`). -/
noncomputable def fptasDownCoord (pBar : ℝ) (Kp : ℕ) (c : Fin (Kp + 1)) : ℝ :=
  if Kp = 0 then 0 else pBar * (c.1 : ℝ) / (Kp : ℝ)

/-- Downward scalar node index `⌊x / pBar * Kp⌋` on `Fin (Kp + 1)`. -/
noncomputable def fptasDownCell (pBar : ℝ) (Kp : ℕ) (x : ℝ) : Fin (Kp + 1) :=
  if Kp = 0 then 0 else ⟨min Kp (Nat.floor (x / pBar * Kp)), Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- Downward grid point `fptasDownPt pBar Kp s` in `[0, pBar]^n`. -/
noncomputable def fptasDownPt {n : ℕ} (pBar : ℝ) (Kp : ℕ) (s : Fin n → Fin (Kp + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => fptasDownCoord pBar Kp (s i))

/-- Componentwise downward projection onto `Fin n → Fin (Kp + 1)`. -/
noncomputable def fptasDownProj {n : ℕ} (pBar : ℝ) (Kp : ℕ) (P : EuclideanSpace ℝ (Fin n)) :
    Fin n → Fin (Kp + 1) :=
  fun i => fptasDownCell pBar Kp (P i)

private lemma fptasDownCoord_mem_Icc {pBar : ℝ} (hpBar : 0 < pBar) (Kp : ℕ) (c : Fin (Kp + 1)) :
    fptasDownCoord pBar Kp c ∈ Set.Icc 0 pBar := by
  dsimp only [fptasDownCoord]; split_ifs with hK
  · exact ⟨le_rfl, hpBar.le⟩
  · have hKpos : (0 : ℝ) < Kp := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    refine ⟨div_nonneg (mul_nonneg hpBar.le (Nat.cast_nonneg _)) hKpos.le, ?_⟩
    rw [div_le_iff₀ hKpos]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.lt_succ_iff.mp c.2)) hpBar.le

private lemma fptasDownPt_mem_box {n : ℕ} {pBar : ℝ} (hpBar : 0 < pBar) (Kp : ℕ)
    (s : Fin n → Fin (Kp + 1)) : fptasDownPt pBar Kp s ∈ ODE.boxCube (Fin n) 0 pBar :=
  ODE.mem_boxCube_iff.mpr fun i => fptasDownCoord_mem_Icc hpBar Kp (s i)

private lemma fptasDownCell_spec {pBar : ℝ} (hpBar : 0 < pBar) (Kp : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 pBar) :
    fptasDownCoord pBar Kp (fptasDownCell pBar Kp x) ≤ x ∧
    (0 < Kp → x - fptasDownCoord pBar Kp (fptasDownCell pBar Kp x) ≤ pBar / (Kp : ℝ)) := by
  dsimp only [fptasDownCoord, fptasDownCell]
  split_ifs with hK
  · exact ⟨hx.1, fun hpos => absurd hK hpos.ne'⟩
  · have hKpos : (0 : ℝ) < Kp := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hnn_arg : 0 ≤ x / pBar * (Kp : ℝ) := mul_nonneg (div_nonneg hx.1 hpBar.le) hKpos.le
    have hfl_le : Nat.floor (x / pBar * Kp) ≤ Kp :=
      Nat.floor_le_of_le (mul_le_of_le_one_left hKpos.le ((div_le_one hpBar).mpr hx.2))
    dsimp only; rw [min_eq_right hfl_le]
    have hle : pBar * (Nat.floor (x / pBar * Kp) : ℝ) / (Kp : ℝ) ≤ x := by
      rw [div_le_iff₀ hKpos]
      calc pBar * (Nat.floor (x / pBar * Kp) : ℝ)
          ≤ pBar * (x / pBar * (Kp : ℝ)) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le hnn_arg) hpBar.le
        _ = x * (Kp : ℝ) := by field_simp [hpBar.ne']
    refine ⟨hle, fun _ => ?_⟩
    have hlt := Nat.lt_floor_add_one (x / pBar * Kp)
    have hlo : x - pBar / (Kp : ℝ) ≤ pBar * (Nat.floor (x / pBar * Kp) : ℝ) / (Kp : ℝ) := by
      rw [le_div_iff₀ hKpos]
      calc (x - pBar / (Kp : ℝ)) * (Kp : ℝ)
          = pBar * (x / pBar * (Kp : ℝ) - 1) := by field_simp [hpBar.ne', hKpos.ne']
        _ ≤ pBar * (Nat.floor (x / pBar * Kp) : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith) hpBar.le
    linarith

/-- Validated lower transition and risk enclosures clamped at zero (`cor:cap-fptas`,
`main.tex:1694–1698`). -/
structure ValidatedLowerEnclosures (inst : FiniteMenuScalarInstance) (δF ηEval : ℝ) where
  /-- Validated lower transition map `FLow`. -/
  FLow : (j : Fin inst.E) → Fin (inst.actCard j) →
    EuclideanSpace ℝ (Fin inst.n) → EuclideanSpace ℝ (Fin inst.n)
  /-- Forward invariance of `[0, pBar]^n` under `FLow`. -/
  hFLow_box : ∀ j a P, P ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar →
    FLow j a P ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar
  /-- Validated lower enclosure `F - δ_F ≤ FLow ≤ F` on `[0, pBar]^n`. -/
  hFLow_err : ∀ j a P, P ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar →
    ∀ i, FLow j a P i ≤ inst.F j a P i ∧ inst.F j a P i ≤ FLow j a P i + δF
  /-- Validated lower arc risk evaluation `rLow`, clamped at zero. -/
  rLow : (j : Fin inst.E) → Fin (inst.actCard j) → EuclideanSpace ℝ (Fin inst.n) → ℝ
  /-- Bounds `0 ≤ rLow ≤ r` on `[0, pBar]^n`. -/
  hrLow_bnds : ∀ j a P, P ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar →
    0 ≤ rLow j a P ∧ rLow j a P ≤ inst.r j a P
  /-- Validated lower terminal risk evaluation `psiLow`, clamped at zero. -/
  psiLow : EuclideanSpace ℝ (Fin inst.n) → ℝ
  /-- Bounds `0 ≤ psiLow ≤ psi` on `[0, pBar]^n`. -/
  hpsiLow_bnds : ∀ P, P ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar →
    0 ≤ psiLow P ∧ psiLow P ≤ inst.psi P
  /-- Pathwise total direct risk evaluation error `≤ η_eval` on `[0, pBar]^n`. -/
  heval_err : ∀ (π : inst.Plan) (Pseq : ℕ → EuclideanSpace ℝ (Fin inst.n)),
    (∀ k ≤ inst.E, Pseq k ∈ ODE.boxCube (Fin inst.n) 0 inst.pBar) →
    (∑ j : Fin inst.E, (inst.r j (π j) (Pseq j.1) - rLow j (π j) (Pseq j.1))) +
      (inst.psi (Pseq inst.E) - psiLow (Pseq inst.E)) ≤ ηEval

/-- Canonical exact `ValidatedLowerEnclosures` instance (`FLow = F`, `rLow = r`, `psiLow = psi`). -/
def ValidatedLowerEnclosures.exact (inst : FiniteMenuScalarInstance) {δF ηEval : ℝ}
    (hδF : 0 ≤ δF) (hη : 0 ≤ ηEval) : ValidatedLowerEnclosures inst δF ηEval where
  FLow := inst.F
  hFLow_box := inst.hF_box
  hFLow_err := fun _ _ _ _ _ => ⟨le_rfl, le_add_of_nonneg_right hδF⟩
  rLow := inst.r
  hrLow_bnds := fun j a P hP => ⟨inst.hr_nn j a P hP, le_rfl⟩
  psiLow := inst.psi
  hpsiLow_bnds := fun P hP => ⟨inst.hpsi_nn P hP, le_rfl⟩
  heval_err := fun _ _ _ => by simp [hη]

/-- Discrete downward tissue state sequence `s_0, ..., s_E` in `Fin n → Fin (Kp + 1)`. -/
noncomputable def fptasDownStateSeq (inst : FiniteMenuScalarInstance) (Kp : ℕ) {δF ηEval : ℝ}
    (enc : ValidatedLowerEnclosures inst δF ηEval) (π : inst.Plan) :
    ℕ → (Fin inst.n → Fin (Kp + 1))
  | 0 => fptasDownProj inst.pBar Kp inst.P0
  | k + 1 => if h : k < inst.E then
      fptasDownProj inst.pBar Kp
        (enc.FLow ⟨k, h⟩ (π ⟨k, h⟩) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π k)))
    else fptasDownStateSeq inst Kp enc π k

/-- Cumulative downward-rounded risk bin at step `k ≤ E` along `π` (`0` at `k = 0`). -/
noncomputable def fptasDownBinSeq (inst : FiniteMenuScalarInstance) (Kp : ℕ) (dr : ℝ)
    {δF ηEval : ℝ} (enc : ValidatedLowerEnclosures inst δF ηEval) (π : inst.Plan) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < inst.E then
      fptasDownBinSeq inst Kp dr enc π k +
        Nat.floor (enc.rLow ⟨k, h⟩ (π ⟨k, h⟩)
          (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π k)) / dr)
    else fptasDownBinSeq inst Kp dr enc π k

/-- Total Bellman transition evaluations of the downward tissue-and-risk DP across all `E` layers.
-/
noncomputable def fptasCapWork (inst : FiniteMenuScalarInstance) (Kp Kr : ℕ) : ℕ :=
  ∑ j : Fin inst.E,
    inst.actCard j * Fintype.card ((Fin inst.n → Fin (Kp + 1)) × Fin (Kr + 1))

/-- Exact transition work identity
`fptasCapWork inst Kp Kr = A_tot * (1 + Kp)^n * (1 + Kr)` (`main.tex:1680–1685`). -/
theorem fptasCapWork_eq (inst : FiniteMenuScalarInstance) (Kp Kr : ℕ) :
    fptasCapWork inst Kp Kr = inst.totalActions * (1 + Kp) ^ inst.n * (1 + Kr) := by
  simp only [fptasCapWork, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, FiniteMenuScalarInstance.totalActions_def,
    add_comm Kp 1, add_comm Kr 1]
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private noncomputable def fptasCapStep (inst : FiniteMenuScalarInstance) (Kp Kr : ℕ) (dr : ℝ)
    {δF ηEval : ℝ} (enc : ValidatedLowerEnclosures inst δF ηEval) (j : Fin inst.E)
    (Wnext : ((Fin inst.n → Fin (Kp + 1)) × Fin (Kr + 1)) → WithTop ℝ)
    (sb : (Fin inst.n → Fin (Kp + 1)) × Fin (Kr + 1)) (a : Fin (inst.actCard j)) : WithTop ℝ :=
  let db := Nat.floor (enc.rLow j a (fptasDownPt inst.pBar Kp sb.1) / dr)
  if hb : sb.2.1 + db < Kr + 1 then
    (inst.dur j a : WithTop ℝ) +
      Wnext (fptasDownProj inst.pBar Kp (enc.FLow j a (fptasDownPt inst.pBar Kp sb.1)),
        ⟨sb.2.1 + db, hb⟩)
  else ⊤

private noncomputable def fptasCapSuffix (inst : FiniteMenuScalarInstance) (Kp Kr : ℕ)
    (dr ρ : ℝ) {δF ηEval : ℝ} (enc : ValidatedLowerEnclosures inst δF ηEval) :
    (rem : ℕ) → ((Fin inst.n → Fin (Kp + 1)) × Fin (Kr + 1)) → WithTop ℝ
  | 0 => fun sb =>
      let bTerm := sb.2.1 + Nat.floor (enc.psiLow (fptasDownPt inst.pBar Kp sb.1) / dr)
      if (bTerm : ℝ) * dr ≤ ρ then ((0 : ℝ) : WithTop ℝ) else ⊤
  | rem + 1 =>
      if h : rem < inst.E then
        let j : Fin inst.E := ⟨inst.E - (rem + 1), by omega⟩
        let Wnext := fptasCapSuffix inst Kp Kr dr ρ enc rem
        fun sb =>
          let hne : (Finset.univ : Finset (Fin (inst.actCard j))).Nonempty :=
            ⟨⟨0, inst.hact_pos j⟩, Finset.mem_univ _⟩
          let aBest := (Finset.exists_min_image Finset.univ
            (fptasCapStep inst Kp Kr dr enc j Wnext sb) hne).choose
          fptasCapStep inst Kp Kr dr enc j Wnext sb aBest
      else fptasCapSuffix inst Kp Kr dr ρ enc rem

/-- Backward Bellman value `fptasCapDP` from initial state `(downProj P_0, 0)` (`cor:cap-fptas`). -/
noncomputable def fptasCapDP (inst : FiniteMenuScalarInstance) (Kp Kr : ℕ) (dr ρ : ℝ)
    {δF ηEval : ℝ} (enc : ValidatedLowerEnclosures inst δF ηEval) : WithTop ℝ :=
  fptasCapSuffix inst Kp Kr dr ρ enc inst.E
    (fptasDownProj inst.pBar Kp inst.P0, ⟨0, Nat.succ_pos Kr⟩)

private lemma fptasCapSuffix_exact (inst : FiniteMenuScalarInstance) (Kp Kr : ℕ) (dr ρ : ℝ)
    {δF ηEval : ℝ} (enc : ValidatedLowerEnclosures inst δF ηEval) :
    (∀ rem ≤ inst.E, ∀ (π : inst.Plan) (s0 : Fin inst.n → Fin (Kp + 1)) (b0 : Fin (Kr + 1)),
      s0 = fptasDownStateSeq inst Kp enc π (inst.E - rem) →
      b0.1 = fptasDownBinSeq inst Kp dr enc π (inst.E - rem) →
      fptasDownBinSeq inst Kp dr enc π inst.E ≤ Kr →
      ((fptasDownBinSeq inst Kp dr enc π inst.E +
        Nat.floor (enc.psiLow (fptasDownPt inst.pBar Kp
          (fptasDownStateSeq inst Kp enc π inst.E)) / dr) : ℕ) : ℝ) * dr ≤ ρ →
      fptasCapSuffix inst Kp Kr dr ρ enc rem (s0, b0) ≤
        ((∑ j : Fin inst.E, if inst.E - rem ≤ j.1 then inst.dur j (π j) else 0 : ℝ) : WithTop ℝ)) ∧
    (∀ rem ≤ inst.E, ∀ (sb : (Fin inst.n → Fin (Kp + 1)) × Fin (Kr + 1)) (t : ℝ),
      fptasCapSuffix inst Kp Kr dr ρ enc rem sb = (t : WithTop ℝ) →
      ∀ (π0 : inst.Plan),
      fptasDownStateSeq inst Kp enc π0 (inst.E - rem) = sb.1 →
      fptasDownBinSeq inst Kp dr enc π0 (inst.E - rem) = sb.2.1 →
      ∃ π : inst.Plan,
        (∀ j : Fin inst.E, j.1 < inst.E - rem → π j = π0 j) ∧
        (∑ j : Fin inst.E, if inst.E - rem ≤ j.1 then inst.dur j (π j) else 0) = t ∧
        ((fptasDownBinSeq inst Kp dr enc π inst.E +
          Nat.floor (enc.psiLow (fptasDownPt inst.pBar Kp
            (fptasDownStateSeq inst Kp enc π inst.E)) / dr) : ℕ) : ℝ) * dr ≤ ρ) := by
  have hbin_mono : ∀ (π : inst.Plan) {a b : ℕ}, a ≤ b →
      fptasDownBinSeq inst Kp dr enc π a ≤ fptasDownBinSeq inst Kp dr enc π b := by
    intro π a b hab
    induction b with
    | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; exact le_rfl
    | succ b ih =>
      rcases Nat.of_le_succ hab with hle | rfl
      · refine (ih hle).trans ?_
        dsimp only [fptasDownBinSeq]; split_ifs
        · exact Nat.le_add_right _ _
        · exact le_rfl
      · exact le_rfl
  have hprefix_congr : ∀ {π₁ π₂ : inst.Plan} {k : ℕ}, k ≤ inst.E →
      (∀ j : Fin inst.E, j.1 < k → π₁ j = π₂ j) →
      fptasDownStateSeq inst Kp enc π₁ k = fptasDownStateSeq inst Kp enc π₂ k ∧
      fptasDownBinSeq inst Kp dr enc π₁ k = fptasDownBinSeq inst Kp dr enc π₂ k := by
    intro π₁ π₂ k
    induction k with
    | zero => intro _ _; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk h_eq; have hk_lt : k < inst.E := hk
      obtain ⟨hs, hb⟩ := ih hk_lt.le fun j hj => h_eq j (Nat.lt_succ_of_lt hj)
      have hπk := h_eq ⟨k, hk_lt⟩ (Nat.lt_succ_self k)
      simp only [fptasDownStateSeq, fptasDownBinSeq, hk_lt, dite_true, hs, hb, hπk, and_self]
  have hsum_ge_succ : ∀ (f : Fin inst.E → ℝ) {k : ℕ} (hk : k < inst.E),
      (∑ j : Fin inst.E, if k ≤ j.1 then f j else 0) =
        f ⟨k, hk⟩ + ∑ j : Fin inst.E, if k + 1 ≤ j.1 then f j else 0 := fun f {k} hk => by
    have hsp : ∀ j : Fin inst.E, (if k ≤ j.1 then f j else 0) =
        (if j = ⟨k, hk⟩ then f j else 0) + (if k + 1 ≤ j.1 then f j else 0) := fun j => by
      by_cases h1 : j = ⟨k, hk⟩
      · subst h1; simp
      · have hne : j.1 ≠ k := fun h => h1 (Fin.ext h)
        by_cases h2 : k ≤ j.1
        · have h3 : k + 1 ≤ j.1 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ k + 1 ≤ j.1 := by omega
          simp [h1, h2, h3]
    simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨?_, ?_⟩
  · intro rem
    induction rem with
    | zero =>
      intro _ π s0 b0 hs0 hb0 _ hcap
      simp only [Nat.sub_zero] at hs0 hb0 ⊢
      have hnot : ∀ j : Fin inst.E, ¬ inst.E ≤ j.1 := fun j => not_le.mpr j.2
      simp only [fptasCapSuffix, hs0, hb0, hcap, ite_true, hnot, ite_false,
        Finset.sum_const_zero, le_rfl]
    | succ rem ih =>
      intro hrem π s0 b0 hs0 hb0 hbinE hcap
      have hlt : rem < inst.E := hrem
      let k := inst.E - (rem + 1)
      have hk_lt : k < inst.E := by omega
      have hk_succ : inst.E - rem = k + 1 := by omega
      let j : Fin inst.E := ⟨k, hk_lt⟩
      simp only [fptasCapSuffix, hlt, dite_true]
      let Wnext := fptasCapSuffix inst Kp Kr dr ρ enc rem
      let hne : (Finset.univ : Finset (Fin (inst.actCard j))).Nonempty :=
        ⟨⟨0, inst.hact_pos j⟩, Finset.mem_univ _⟩
      have hmin := (Finset.exists_min_image Finset.univ
        (fptasCapStep inst Kp Kr dr enc j Wnext (s0, b0)) hne).choose_spec.2
        (π j) (Finset.mem_univ _)
      refine hmin.trans ?_
      dsimp only [fptasCapStep]
      have hb_next_eq : b0.1 + Nat.floor (enc.rLow j (π j) (fptasDownPt inst.pBar Kp s0) / dr) =
          fptasDownBinSeq inst Kp dr enc π (k + 1) := by
        have hb0' : b0.1 = fptasDownBinSeq inst Kp dr enc π k := hb0
        have hs0' : s0 = fptasDownStateSeq inst Kp enc π k := hs0
        simp only [fptasDownBinSeq, hk_lt, dite_true, ← hb0', ← hs0']; rfl
      have hb_lt : b0.1 + Nat.floor (enc.rLow j (π j) (fptasDownPt inst.pBar Kp s0) / dr) <
          Kr + 1 := by
        rw [hb_next_eq]
        exact Nat.lt_succ_of_le ((hbin_mono π (Nat.succ_le_of_lt hk_lt)).trans hbinE)
      rw [dite_eq_left hb_lt]
      have hs_next : fptasDownProj inst.pBar Kp
          (enc.FLow j (π j) (fptasDownPt inst.pBar Kp s0)) =
          fptasDownStateSeq inst Kp enc π (inst.E - rem) := by
        rw [hk_succ]; simp only [fptasDownStateSeq, hk_lt, dite_true]; rw [← hs0]
      have hstep_ih := ih hlt.le π _ ⟨_, hb_lt⟩ hs_next (by rw [hk_succ, ← hb_next_eq]) hbinE hcap
      have hsum_rw := hsum_ge_succ (fun l => inst.dur l (π l)) hk_lt
      change _ ≤ ((∑ l : Fin inst.E, if k ≤ l.1 then inst.dur l (π l) else 0 : ℝ) : WithTop ℝ)
      rw [hsum_rw, WithTop.coe_add, ← hk_succ]
      exact add_le_add le_rfl hstep_ih
  · intro rem
    induction rem with
    | zero =>
      intro _ sb t ht π0 hs0 hb0
      simp only [Nat.sub_zero] at hs0 hb0 ⊢
      simp only [fptasCapSuffix] at ht
      split_ifs at ht with hcap
      · have ht0 : t = 0 := WithTop.coe_injective ht.symm
        have hnot : ∀ j : Fin inst.E, ¬ inst.E ≤ j.1 := fun j => not_le.mpr j.2
        exact ⟨π0, fun _ _ => rfl, by simp [hnot, ht0], by rw [hs0, hb0]; exact hcap⟩
      · simp at ht
    | succ rem ih =>
      intro hrem sb t ht π0 hs0 hb0
      have hlt : rem < inst.E := hrem
      let k := inst.E - (rem + 1)
      have hk_lt : k < inst.E := by omega
      have hk_succ : inst.E - rem = k + 1 := by omega
      let j : Fin inst.E := ⟨k, hk_lt⟩
      simp only [fptasCapSuffix, hlt, dite_true] at ht
      let Wnext := fptasCapSuffix inst Kp Kr dr ρ enc rem
      let hne : (Finset.univ : Finset (Fin (inst.actCard j))).Nonempty :=
        ⟨⟨0, inst.hact_pos j⟩, Finset.mem_univ _⟩
      let aBest := (Finset.exists_min_image Finset.univ
        (fptasCapStep inst Kp Kr dr enc j Wnext sb) hne).choose
      change fptasCapStep inst Kp Kr dr enc j Wnext sb aBest = (t : WithTop ℝ) at ht
      dsimp only [fptasCapStep] at ht
      let db := Nat.floor (enc.rLow j aBest (fptasDownPt inst.pBar Kp sb.1) / dr)
      split_ifs at ht with hb_lt
      · let sbNext : (Fin inst.n → Fin (Kp + 1)) × Fin (Kr + 1) :=
          (fptasDownProj inst.pBar Kp (enc.FLow j aBest (fptasDownPt inst.pBar Kp sb.1)),
            ⟨sb.2.1 + db, hb_lt⟩)
        cases hw : Wnext sbNext with
        | top =>
          change (inst.dur j aBest : WithTop ℝ) + Wnext sbNext = (t : WithTop ℝ) at ht
          simp [hw] at ht
        | coe tRem =>
          change (inst.dur j aBest : WithTop ℝ) + Wnext sbNext = (t : WithTop ℝ) at ht
          rw [hw, ← WithTop.coe_add] at ht
          have ht_eq : inst.dur j aBest + tRem = t := WithTop.coe_injective ht
          let π1 : inst.Plan := fun l => if hl : l = j then hl ▸ aBest else π0 l
          have hπ1_j : π1 j = aBest := by simp [π1]
          have hpref1 := hprefix_congr (π₁ := π1) (π₂ := π0) hk_lt.le fun l hl => by
            have hne_j : l ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hl
            simp [π1, hne_j]
          have hs1 : fptasDownStateSeq inst Kp enc π1 (inst.E - rem) = sbNext.1 := by
            rw [hk_succ]; simp only [fptasDownStateSeq, hk_lt, dite_true]
            change fptasDownProj inst.pBar Kp
              (enc.FLow j (π1 j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π1 k))) =
              sbNext.1
            rw [hπ1_j, hpref1.1, hs0]
          have hb1 : fptasDownBinSeq inst Kp dr enc π1 (inst.E - rem) = sbNext.2.1 := by
            rw [hk_succ]; simp only [fptasDownBinSeq, hk_lt, dite_true]
            change fptasDownBinSeq inst Kp dr enc π1 k +
              Nat.floor (enc.rLow j (π1 j)
                (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π1 k)) / dr) =
              sb.2.1 + db
            rw [hπ1_j, hpref1.1, hpref1.2, hs0, hb0]
          obtain ⟨π, hπ_pref, hπ_dur, hπ_cap⟩ := ih hlt.le sbNext tRem hw π1 hs1 hb1
          have hj_lt : j.1 < inst.E - rem := by dsimp only [j]; omega
          have hπ_j : π j = aBest := by
            rw [hπ_pref j hj_lt, hπ1_j]
          refine ⟨π, fun l hl => (hπ_pref l (by omega)).trans ?_, ?_, hπ_cap⟩
          · have hne_j : l ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hl
            simp [π1, hne_j]
          · change (∑ l : Fin inst.E, if k ≤ l.1 then inst.dur l (π l) else 0) = t
            rw [hsum_ge_succ (fun l => inst.dur l (π l)) hk_lt, ← hk_succ, hπ_dur, hπ_j, ht_eq]
      · simp at ht

private lemma fptasDown_enclosure_and_risk (inst : FiniteMenuScalarInstance) (Kp : ℕ)
    {dr δ δF ηEval : ℝ} (hdr : 0 < dr) (hδ : 0 ≤ δ)
    (hgrid : 0 < fptasGamma inst → 0 < Kp ∧ inst.pBar / (Kp : ℝ) ≤ δ)
    (hδF : 0 < fptasGamma inst → δF ≤ δ)
    (enc : ValidatedLowerEnclosures inst δF ηEval) (π : inst.Plan) :
    let bTot := fptasDownBinSeq inst Kp dr enc π inst.E +
      Nat.floor
        (enc.psiLow (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π inst.E)) / dr)
    (bTot : ℝ) * dr ≤ inst.exactRisk π ∧
    inst.exactRisk π ≤ (bTot : ℝ) * dr + 2 * fptasGamma inst * δ +
      ((inst.E + 1 : ℕ) : ℝ) * dr + ηEval := by
  intro bTot
  have hle_seq : ∀ k ≤ inst.E, ∀ i : Fin inst.n,
      fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π k) i ≤
        inst.tissueSeq π k i := by
    intro k
    induction k with
    | zero =>
      intro _ i
      rw [FiniteMenuScalarInstance.tissueSeq_def]
      change fptasDownCoord inst.pBar Kp (fptasDownCell inst.pBar Kp (inst.P0 i)) ≤ inst.P0 i
      exact (fptasDownCell_spec inst.hpBar_pos Kp (ODE.mem_boxCube_iff.mp inst.hP0_box i)).1
    | succ k ih =>
      intro hk i; have hk_lt : k < inst.E := hk
      let j : Fin inst.E := ⟨k, hk_lt⟩
      have hPk_box := inst.tissueSeq_mem_box π hk_lt.le
      have hPdn_box := fptasDownPt_mem_box inst.hpBar_pos Kp (fptasDownStateSeq inst Kp enc π k)
      have hFlow_box := enc.hFLow_box j (π j) _ hPdn_box
      have hstep_ex : inst.tissueSeq π (k + 1) = inst.F j (π j) (inst.tissueSeq π k) := by
        rw [FiniteMenuScalarInstance.tissueSeq_def, exactSeq_succ _ _ hk_lt]
      simp only [fptasDownStateSeq, hk_lt, dite_true]
      rw [hstep_ex]
      exact (fptasDownCell_spec inst.hpBar_pos Kp (ODE.mem_boxCube_iff.mp hFlow_box i)).1.trans
        ((enc.hFLow_err j (π j) _ hPdn_box i).1.trans
          (inst.hF_mono j (π j) _ _ hPdn_box hPk_box (ih hk_lt.le) i))
  have hbin_bnds : ∀ k ≤ inst.E,
      ((fptasDownBinSeq inst Kp dr enc π k : ℝ) * dr ≤
        ∑ j : Fin inst.E, if j.1 < k then
          enc.rLow j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1))
        else 0) ∧
      (∑ j : Fin inst.E, if j.1 < k then
          enc.rLow j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1))
        else 0) ≤
        (fptasDownBinSeq inst Kp dr enc π k : ℝ) * dr + (k : ℝ) * dr := by
    intro k
    induction k with
    | zero => intro _; simp [fptasDownBinSeq]
    | succ k ih =>
      intro hk; have hk_lt : k < inst.E := hk
      obtain ⟨hlo_k, hhi_k⟩ := ih hk_lt.le
      let j : Fin inst.E := ⟨k, hk_lt⟩
      let x := enc.rLow j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π k))
      have hx_nn : 0 ≤ x := (enc.hrLow_bnds j (π j) _ (fptasDownPt_mem_box inst.hpBar_pos Kp _)).1
      have hfl_le : (Nat.floor (x / dr) : ℝ) * dr ≤ x :=
        (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hx_nn hdr.le)) hdr.le).trans_eq
          (div_mul_cancel₀ x hdr.ne')
      have hfl_gt : x ≤ (Nat.floor (x / dr) : ℝ) * dr + dr := by
        have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (x / dr)) hdr
        rw [div_mul_cancel₀ x hdr.ne', add_mul, one_mul] at hlt; exact hlt.le
      simp only [fptasDownBinSeq, hk_lt, dite_true]
      rw [sum_lt_succ _ hk_lt]
      push_cast
      exact ⟨by linarith, by linarith⟩
  obtain ⟨hbinE_lo, hbinE_hi⟩ := hbin_bnds inst.E le_rfl
  have hall_sum : (∑ j : Fin inst.E, if j.1 < inst.E then
      enc.rLow j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1))
    else 0) =
    ∑ j : Fin inst.E,
      enc.rLow j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1)) :=
    Finset.sum_congr rfl fun j _ => ite_eq_left_iff.mpr fun h => absurd j.2 h
  rw [hall_sum] at hbinE_lo hbinE_hi
  let psiL := enc.psiLow (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π inst.E))
  have hpsiL_bnds :=
    enc.hpsiLow_bnds _ (fptasDownPt_mem_box inst.hpBar_pos Kp
      (fptasDownStateSeq inst Kp enc π inst.E))
  have hpsi_fl_le : (Nat.floor (psiL / dr) : ℝ) * dr ≤ psiL :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hpsiL_bnds.1 hdr.le)) hdr.le).trans_eq
      (div_mul_cancel₀ psiL hdr.ne')
  have hpsi_fl_gt : psiL ≤ (Nat.floor (psiL / dr) : ℝ) * dr + dr := by
    have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (psiL / dr)) hdr
    rw [div_mul_cancel₀ psiL hdr.ne', add_mul, one_mul] at hlt; exact hlt.le
  have hexact_eq : inst.exactRisk π =
      (∑ j : Fin inst.E, inst.r j (π j) (inst.tissueSeq π j.1)) +
        inst.psi (inst.tissueSeq π inst.E) := by
    rw [FiniteMenuScalarInstance.exactRisk_def, exactPathRisk_def]
    simp_rw [FiniteMenuScalarInstance.tissueSeq_def]
  have hlow_le_grid : (∑ j : Fin inst.E,
        enc.rLow j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1))) + psiL ≤
      inst.exactRisk π := by
    rw [hexact_eq]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
    · have hPdn := fptasDownPt_mem_box inst.hpBar_pos Kp (fptasDownStateSeq inst Kp enc π j.1)
      have hPk := inst.tissueSeq_mem_box π j.2.le
      exact (enc.hrLow_bnds j (π j) _ hPdn).2.trans
        (inst.hr_mono j (π j) _ _ hPdn hPk (hle_seq j.1 j.2.le))
    · have hPdn := fptasDownPt_mem_box inst.hpBar_pos Kp (fptasDownStateSeq inst Kp enc π inst.E)
      have hPE := inst.tissueSeq_mem_box π le_rfl
      exact hpsiL_bnds.2.trans (inst.hpsi_mono _ _ hPdn hPE (hle_seq inst.E le_rfl))
  have hbTot_le : (bTot : ℝ) * dr ≤ inst.exactRisk π := by
    have h1 : (bTot : ℝ) * dr =
        (fptasDownBinSeq inst Kp dr enc π inst.E : ℝ) * dr +
          (Nat.floor (psiL / dr) : ℝ) * dr := by dsimp only [bTot, psiL]; push_cast; ring
    linarith
  refine ⟨hbTot_le, ?_⟩
  have hev := enc.heval_err π
    (fun k => fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π k))
    (fun _ _ => fptasDownPt_mem_box inst.hpBar_pos Kp _)
  have hev' : ((∑ j : Fin inst.E,
        inst.r j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1))) +
        inst.psi (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π inst.E))) -
      ((∑ j : Fin inst.E,
        enc.rLow j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1))) +
        psiL) ≤ ηEval := by
    have hrw : ((∑ j : Fin inst.E,
          inst.r j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1))) +
          inst.psi (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π inst.E))) -
        ((∑ j : Fin inst.E,
          enc.rLow j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1))) +
          psiL) =
        (∑ j : Fin inst.E, (inst.r j (π j)
            (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1)) -
          enc.rLow j (π j)
            (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1)))) +
        (inst.psi (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π inst.E)) - psiL) := by
      rw [Finset.sum_sub_distrib]; ring
    rwa [hrw]
  obtain ⟨hG_nn, _⟩ := fptasGamma_kappa_nonneg inst le_rfl
  have hgrid_gap : inst.exactRisk π - ((∑ j : Fin inst.E,
        inst.r j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1))) +
        inst.psi (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π inst.E))) ≤
      2 * fptasGamma inst * δ := by
    rcases hG_nn.eq_or_lt with hG0 | hG_pos
    · rw [← hG0, mul_zero, zero_mul]
      rw [hexact_eq]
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
      have hr0 : ∀ j : Fin inst.E,
          inst.r j (π j) (inst.tissueSeq π j.1) -
            inst.r j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1)) ≤ 0 :=
        fun j => by
          have hlip := inst.hr_lip j (π j) (inst.tissueSeq π j.1)
            (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1))
            (inst.tissueSeq_mem_box π j.2.le) (fptasDownPt_mem_box inst.hpBar_pos Kp _)
          rcases hn_or_L0 with hn0 | ⟨hL0, _⟩
          · have he : (∑ i : Fin inst.n, |inst.tissueSeq π j.1 i -
                fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1) i|) = 0 :=
              Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
            exact (le_abs_self _).trans (hlip.trans_eq (by rw [he, mul_zero]))
          · exact (le_abs_self _).trans (hlip.trans_eq (by rw [hL0 j, zero_mul]))
      have hp0 : inst.psi (inst.tissueSeq π inst.E) -
            inst.psi (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π inst.E)) ≤ 0 := by
        have hlip := inst.hpsi_lip (inst.tissueSeq π inst.E)
          (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π inst.E))
          (inst.tissueSeq_mem_box π le_rfl) (fptasDownPt_mem_box inst.hpBar_pos Kp _)
        rcases hn_or_L0 with hn0 | ⟨_, hLp0⟩
        · have he : (∑ i : Fin inst.n, |inst.tissueSeq π inst.E i -
              fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π inst.E) i|) = 0 :=
            Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
          exact (le_abs_self _).trans (hlip.trans_eq (by rw [he, mul_zero]))
        · exact (le_abs_self _).trans (hlip.trans_eq (by rw [hLp0, zero_mul]))
      have hsr : (∑ j : Fin inst.E, inst.r j (π j) (inst.tissueSeq π j.1)) -
          (∑ j : Fin inst.E, inst.r j (π j)
            (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1))) ≤ 0 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_nonpos fun j _ => hr0 j
      change ((∑ j : Fin inst.E, inst.r j (π j) (inst.tissueSeq π j.1)) +
          inst.psi (inst.tissueSeq π inst.E)) - _ ≤ 0
      linarith
    · obtain ⟨hKp_pos, hKp_sp⟩ := hgrid hG_pos
      have hδF' := hδF hG_pos
      have hl1 : ∀ k ≤ inst.E,
          ∑ i : Fin inst.n,
            |inst.tissueSeq π k i -
              fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π k) i| ≤
            (2 * (k : ℝ) + 1) * (inst.n : ℝ) * δ := by
        intro k
        induction k with
        | zero =>
          intro _
          have hP0 := ODE.mem_boxCube_iff.mp inst.hP0_box
          rw [FiniteMenuScalarInstance.tissueSeq_def]
          change ∑ i : Fin inst.n,
              |inst.P0 i -
                fptasDownPt inst.pBar Kp (fptasDownProj inst.pBar Kp inst.P0) i| ≤ _
          calc ∑ i : Fin inst.n,
                  |inst.P0 i -
                    fptasDownPt inst.pBar Kp (fptasDownProj inst.pBar Kp inst.P0) i|
              ≤ ∑ _i : Fin inst.n, δ := Finset.sum_le_sum fun i _ => by
                have hle_i :
                    fptasDownPt inst.pBar Kp (fptasDownProj inst.pBar Kp inst.P0) i ≤ inst.P0 i :=
                  (fptasDownCell_spec inst.hpBar_pos Kp (hP0 i)).1
                rw [abs_of_nonneg (sub_nonneg.mpr hle_i)]
                exact ((fptasDownCell_spec inst.hpBar_pos Kp (hP0 i)).2 hKp_pos).trans hKp_sp
            _ = (2 * ((0 : ℕ) : ℝ) + 1) * (inst.n : ℝ) * δ := by simp
        | succ k ih =>
          intro hk; have hk_lt : k < inst.E := hk
          let j : Fin inst.E := ⟨k, hk_lt⟩
          let Pdn := fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π k)
          let Pk := inst.tissueSeq π k
          have hPk_box := inst.tissueSeq_mem_box π hk_lt.le
          have hPdn_box := fptasDownPt_mem_box inst.hpBar_pos Kp (fptasDownStateSeq inst Kp enc π k)
          have hFl_box := enc.hFLow_box j (π j) Pdn hPdn_box
          have hFl_mem := ODE.mem_boxCube_iff.mp hFl_box
          have hstep_ex : inst.tissueSeq π (k + 1) = inst.F j (π j) Pk := by
            dsimp only [Pk]; rw [FiniteMenuScalarInstance.tissueSeq_def, exactSeq_succ _ _ hk_lt]
          simp only [fptasDownStateSeq, hk_lt, dite_true]
          rw [hstep_ex]
          have h1 : ∑ i : Fin inst.n,
              |inst.F j (π j) Pk i - inst.F j (π j) Pdn i| ≤
              (2 * (k : ℝ) + 1) * (inst.n : ℝ) * δ :=
            (inst.hF_nonexp j (π j) Pk Pdn hPk_box hPdn_box).trans (ih hk_lt.le)
          have h2 : ∑ i : Fin inst.n,
              |inst.F j (π j) Pdn i - enc.FLow j (π j) Pdn i| ≤ (inst.n : ℝ) * δ := by
            calc ∑ i : Fin inst.n, |inst.F j (π j) Pdn i - enc.FLow j (π j) Pdn i|
                ≤ ∑ _i : Fin inst.n, δ := Finset.sum_le_sum fun i _ => by
                  have hb := enc.hFLow_err j (π j) Pdn hPdn_box i
                  rw [abs_of_nonneg (sub_nonneg.mpr hb.1)]
                  linarith [hb.2]
              _ = (inst.n : ℝ) * δ := by simp
          have h3 : ∑ i : Fin inst.n,
              |enc.FLow j (π j) Pdn i -
                fptasDownPt inst.pBar Kp (fptasDownProj inst.pBar Kp (enc.FLow j (π j) Pdn)) i| ≤
              (inst.n : ℝ) * δ := by
            calc ∑ i : Fin inst.n,
                    |enc.FLow j (π j) Pdn i -
                      fptasDownPt inst.pBar Kp
                        (fptasDownProj inst.pBar Kp (enc.FLow j (π j) Pdn)) i|
                ≤ ∑ _i : Fin inst.n, δ := Finset.sum_le_sum fun i _ => by
                  have hle_i : fptasDownPt inst.pBar Kp
                      (fptasDownProj inst.pBar Kp (enc.FLow j (π j) Pdn)) i ≤
                      enc.FLow j (π j) Pdn i :=
                    (fptasDownCell_spec inst.hpBar_pos Kp (hFl_mem i)).1
                  rw [abs_of_nonneg (sub_nonneg.mpr hle_i)]
                  exact ((fptasDownCell_spec inst.hpBar_pos Kp (hFl_mem i)).2 hKp_pos).trans hKp_sp
              _ = (inst.n : ℝ) * δ := by simp
          have htri : ∑ i : Fin inst.n,
              |inst.F j (π j) Pk i -
                fptasDownPt inst.pBar Kp (fptasDownProj inst.pBar Kp (enc.FLow j (π j) Pdn)) i| ≤
              ∑ i : Fin inst.n, |inst.F j (π j) Pk i - inst.F j (π j) Pdn i| +
              ∑ i : Fin inst.n, |inst.F j (π j) Pdn i - enc.FLow j (π j) Pdn i| +
              ∑ i : Fin inst.n,
                |enc.FLow j (π j) Pdn i -
                  fptasDownPt inst.pBar Kp (fptasDownProj inst.pBar Kp (enc.FLow j (π j) Pdn)) i| :=
            by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun i _ => by
                have ht1 := abs_sub_le (inst.F j (π j) Pk i) (inst.F j (π j) Pdn i)
                  (fptasDownPt inst.pBar Kp (fptasDownProj inst.pBar Kp (enc.FLow j (π j) Pdn)) i)
                have ht2 := abs_sub_le (inst.F j (π j) Pdn i) (enc.FLow j (π j) Pdn i)
                  (fptasDownPt inst.pBar Kp (fptasDownProj inst.pBar Kp (enc.FLow j (π j) Pdn)) i)
                linarith
          change ∑ i : Fin inst.n,
              |inst.F j (π j) Pk i -
                fptasDownPt inst.pBar Kp (fptasDownProj inst.pBar Kp (enc.FLow j (π j) Pdn)) i| ≤ _
          push_cast; linarith
      have hl1' : ∀ k ≤ inst.E,
          ∑ i : Fin inst.n,
            |inst.tissueSeq π k i -
              fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π k) i| ≤
            2 * ((k + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ := fun k hk =>
        (hl1 k hk).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg _)) hδ)
      rw [hexact_eq]
      have hr_step : ∀ j : Fin inst.E,
          inst.r j (π j) (inst.tissueSeq π j.1) -
            inst.r j (π j) (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1)) ≤
          inst.L j * (2 * ((j.1 + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ) := fun j =>
        (le_abs_self _).trans ((inst.hr_lip j (π j) _ _
          (inst.tissueSeq_mem_box π j.2.le) (fptasDownPt_mem_box inst.hpBar_pos Kp _)).trans
          (mul_le_mul_of_nonneg_left (hl1' j.1 j.2.le) (inst.hL_nn j)))
      have hp_step : inst.psi (inst.tissueSeq π inst.E) -
            inst.psi (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π inst.E)) ≤
          inst.Lpsi * (2 * ((inst.E + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ) :=
        (le_abs_self _).trans ((inst.hpsi_lip _ _
          (inst.tissueSeq_mem_box π le_rfl) (fptasDownPt_mem_box inst.hpBar_pos Kp _)).trans
          (mul_le_mul_of_nonneg_left (hl1' inst.E le_rfl) inst.hLpsi_nn))
      have hsr : (∑ j : Fin inst.E, inst.r j (π j) (inst.tissueSeq π j.1)) -
          (∑ j : Fin inst.E, inst.r j (π j)
            (fptasDownPt inst.pBar Kp (fptasDownStateSeq inst Kp enc π j.1))) ≤
          ∑ j : Fin inst.E, inst.L j * (2 * ((j.1 + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun j _ => hr_step j
      have htot_eq : (∑ j : Fin inst.E,
            inst.L j * (2 * ((j.1 + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ)) +
          inst.Lpsi * (2 * ((inst.E + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ) =
          2 * fptasGamma inst * δ := by
        rw [fptasGamma_def]
        have hrw : ∑ j : Fin inst.E,
            inst.L j * (2 * ((j.1 + 1 : ℕ) : ℝ) * (inst.n : ℝ) * δ) =
            (2 * (inst.n : ℝ) * δ) *
              ∑ j : Fin inst.E, ((j.1 + 1 : ℕ) : ℝ) * inst.L j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hrw]; ring
      change ((∑ j : Fin inst.E, inst.r j (π j) (inst.tissueSeq π j.1)) +
          inst.psi (inst.tissueSeq π inst.E)) - _ ≤ _
      linarith
  have hbTot_expand : (bTot : ℝ) * dr + ((inst.E + 1 : ℕ) : ℝ) * dr =
      ((fptasDownBinSeq inst Kp dr enc π inst.E : ℝ) * dr + (inst.E : ℝ) * dr) +
        ((Nat.floor (psiL / dr) : ℝ) * dr + dr) := by
    dsimp only [bTot, psiL]; push_cast; ring
  linarith

/-- **Honest bicriteria guarantee without repair (`cor:cap-fptas` proof & `main.tex:1709`)**:
for any feasible cap `ρ ≥ 0` and `ε ∈ (0, 1]`, the downward tissue/risk DP on
`(1 + ⌈6 κ_cap / ε⌉)^n * (1 + ⌈3 κ_cap / ε⌉)` states returns an explicit menu plan `π̂` satisfying
`T(π̂) ≤ T(π^*)` for every cap-feasible `π^*` and `R(π̂) ≤ ρ + η_ε`. -/
theorem capFptas_bicriteria (inst : FiniteMenuScalarInstance) {ρ η₀ Krep ε : ℝ}
    (hρ : 0 ≤ ρ) (hη₀ : 0 < η₀) (hKrep : 0 < Krep) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {δF ηEval : ℝ}
    (hδF : 0 < fptasGamma inst → δF ≤ capFptasEta η₀ ε inst.T0 Krep / (6 * fptasGamma inst))
    (hη : ηEval ≤ capFptasEta η₀ ε inst.T0 Krep / 3)
    (enc : ValidatedLowerEnclosures inst δF ηEval)
    (hfeas : ∃ πFeas : inst.Plan, inst.exactRisk πFeas ≤ ρ) :
    let Kp : ℕ := Nat.ceil (6 * capFptasKappa inst ρ η₀ Krep / ε)
    let Kr : ℕ := Nat.ceil (3 * capFptasKappa inst ρ η₀ Krep / ε)
    let ηε : ℝ := capFptasEta η₀ ε inst.T0 Krep
    ∃ πHat : inst.Plan,
      inst.exactRisk πHat ≤ ρ + ηε ∧
      (∀ πStar : inst.Plan, inst.exactRisk πStar ≤ ρ → inst.duration πHat ≤ inst.duration πStar) ∧
      fptasCapWork inst Kp Kr =
        inst.totalActions * (1 + Kp) ^ inst.n * (1 + Kr) := by
  intro Kp Kr ηε
  have hηε_pos : 0 < ηε := lt_min hη₀ (div_pos (mul_pos hε_pos inst.hT0_pos) hKrep)
  let dr : ℝ := ηε / (3 * ((inst.E + 1 : ℕ) : ℝ))
  have hE1_pos : (0 : ℝ) < (inst.E + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hdr_pos : 0 < dr := div_pos hηε_pos (by positivity)
  have hinv_ηε : 1 / ηε ≤ (1 / ε) * max (1 / η₀) (Krep / inst.T0) := by
    have h1_le_inv : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr hε_le
    rcases min_cases η₀ (ε * inst.T0 / Krep) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
    · dsimp only [ηε, capFptasEta]; rw [hmin_eq]
      calc 1 / η₀ = 1 * (1 / η₀) := (one_mul _).symm
        _ ≤ (1 / ε) * max (1 / η₀) (Krep / inst.T0) :=
            mul_le_mul h1_le_inv (le_max_left _ _) (by positivity) (by positivity)
    · dsimp only [ηε, capFptasEta]; rw [hmin_eq]
      have heq : 1 / (ε * inst.T0 / Krep) = (1 / ε) * (Krep / inst.T0) := by
        field_simp [hε_pos.ne', inst.hT0_pos.ne', hKrep.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  obtain ⟨hG_nn, _⟩ := fptasGamma_kappa_nonneg inst le_rfl
  let δ : ℝ := if 0 < fptasGamma inst then ηε / (6 * fptasGamma inst) else 0
  have hδ_nn : 0 ≤ δ := by
    dsimp only [δ]; split_ifs with hG
    · exact div_nonneg hηε_pos.le (by positivity)
    · exact le_rfl
  have hgrid : 0 < fptasGamma inst → 0 < Kp ∧ inst.pBar / (Kp : ℝ) ≤ δ := fun hG_pos => by
    have h6_le : 6 * inst.pBar * fptasGamma inst / ηε ≤
        6 * capFptasKappa inst ρ η₀ Krep / ε := by
      have hnonneg_ρ : 0 ≤ ρ * ((inst.E + 1 : ℕ) : ℝ) := mul_nonneg hρ hE1_pos.le
      have hnonneg_sum : 0 ≤ 6 * (inst.pBar * fptasGamma inst + ρ * ((inst.E + 1 : ℕ) : ℝ)) := by
        have hpG := mul_nonneg inst.hpBar_pos.le hG_nn; positivity
      calc 6 * inst.pBar * fptasGamma inst / ηε
          = (6 * (inst.pBar * fptasGamma inst)) * (1 / ηε) := by ring
        _ ≤ (6 * (inst.pBar * fptasGamma inst + ρ * ((inst.E + 1 : ℕ) : ℝ))) *
              ((1 / ε) * max (1 / η₀) (Krep / inst.T0)) :=
            mul_le_mul (by linarith) hinv_ηε (by positivity) hnonneg_sum
        _ = 6 * capFptasKappa inst ρ η₀ Krep / ε := by rw [capFptasKappa_def]; ring
    have h6_pos : 0 < 6 * inst.pBar * fptasGamma inst / ηε :=
      div_pos (mul_pos (mul_pos (by norm_num) inst.hpBar_pos) hG_pos) hηε_pos
    have hKp_pos : 0 < Kp := Nat.ceil_pos.mpr (h6_pos.trans_le h6_le)
    have hceil : 6 * inst.pBar * fptasGamma inst / ηε ≤ (Kp : ℝ) := h6_le.trans (Nat.le_ceil _)
    refine ⟨hKp_pos, ?_⟩
    dsimp only [δ]; rw [ite_eq_left_iff.mpr fun h => absurd hG_pos h]
    refine (div_le_div_of_nonneg_left inst.hpBar_pos.le h6_pos hceil).trans_eq ?_
    field_simp [inst.hpBar_pos.ne', hG_pos.ne', hηε_pos.ne']
  have hδF' : 0 < fptasGamma inst → δF ≤ δ := fun hG_pos => by
    dsimp only [δ]; rw [ite_eq_left_iff.mpr fun h => absurd hG_pos h]
    exact hδF hG_pos
  have h2Gδ : 2 * fptasGamma inst * δ ≤ ηε / 3 := by
    dsimp only [δ]; split_ifs with hG
    · have heq : 2 * fptasGamma inst * (ηε / (6 * fptasGamma inst)) = ηε / 3 := by
        field_simp [hG.ne']; ring
      exact heq.le
    · simp only [mul_zero]; positivity
  have hE1_dr : ((inst.E + 1 : ℕ) : ℝ) * dr = ηε / 3 := by
    dsimp only [dr]; field_simp [hE1_pos.ne']
  have hρ_div_dr : ρ / dr ≤ (Kr : ℝ) := by
    have h3_le : 3 * ρ * ((inst.E + 1 : ℕ) : ℝ) / ηε ≤
        3 * capFptasKappa inst ρ η₀ Krep / ε := by
      have hnonneg_pG : 0 ≤ inst.pBar * fptasGamma inst := mul_nonneg inst.hpBar_pos.le hG_nn
      have hnonneg_ρ : 0 ≤ ρ * ((inst.E + 1 : ℕ) : ℝ) := mul_nonneg hρ hE1_pos.le
      have hnonneg_sum : 0 ≤ 3 * (inst.pBar * fptasGamma inst + ρ * ((inst.E + 1 : ℕ) : ℝ)) := by
        positivity
      calc 3 * ρ * ((inst.E + 1 : ℕ) : ℝ) / ηε
          = (3 * (ρ * ((inst.E + 1 : ℕ) : ℝ))) * (1 / ηε) := by ring
        _ ≤ (3 * (inst.pBar * fptasGamma inst + ρ * ((inst.E + 1 : ℕ) : ℝ))) *
              ((1 / ε) * max (1 / η₀) (Krep / inst.T0)) :=
            mul_le_mul (by linarith) hinv_ηε (by positivity) hnonneg_sum
        _ = 3 * capFptasKappa inst ρ η₀ Krep / ε := by rw [capFptasKappa_def]; ring
    have heq : ρ / dr = 3 * ρ * ((inst.E + 1 : ℕ) : ℝ) / ηε := by
      dsimp only [dr]; field_simp [hE1_pos.ne', hηε_pos.ne']
    rw [heq]; exact h3_le.trans (Nat.le_ceil _)
  have hdp_exact := fptasCapSuffix_exact inst Kp Kr dr ρ enc
  have hadmit : ∀ πStar : inst.Plan, inst.exactRisk πStar ≤ ρ →
      fptasCapDP inst Kp Kr dr ρ enc ≤ (inst.duration πStar : WithTop ℝ) := fun πStar hR => by
    have hdn := fptasDown_enclosure_and_risk inst Kp hdr_pos hδ_nn hgrid hδF' enc πStar
    have hbTot_dr : ((fptasDownBinSeq inst Kp dr enc πStar inst.E +
        Nat.floor (enc.psiLow (fptasDownPt inst.pBar Kp
          (fptasDownStateSeq inst Kp enc πStar inst.E)) / dr) : ℕ) : ℝ) * dr ≤ ρ :=
      hdn.1.trans hR
    have hbE_le_Kr : fptasDownBinSeq inst Kp dr enc πStar inst.E ≤ Kr := by
      have hb_le_tot : (fptasDownBinSeq inst Kp dr enc πStar inst.E : ℝ) ≤ ρ / dr := by
        rw [le_div_iff₀ hdr_pos]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _))
          hdr_pos.le).trans hbTot_dr
      exact Nat.cast_le.mp (hb_le_tot.trans hρ_div_dr)
    have hle := hdp_exact.1 inst.E le_rfl πStar
      (fptasDownProj inst.pBar Kp inst.P0) ⟨0, Nat.succ_pos Kr⟩
      (by simp [fptasDownStateSeq])
      (by simp [fptasDownBinSeq])
      hbE_le_Kr hbTot_dr
    have hsum_all : (∑ j : Fin inst.E, if inst.E - inst.E ≤ j.1 then inst.dur j (πStar j)
        else 0) = inst.duration πStar := by
      simp [FiniteMenuScalarInstance.duration_def]
    rwa [hsum_all] at hle
  obtain ⟨πFeas, hR_feas⟩ := hfeas
  have hdp_lt_top : fptasCapDP inst Kp Kr dr ρ enc < ⊤ :=
    (hadmit πFeas hR_feas).trans_lt (WithTop.coe_lt_top _)
  cases hval : fptasCapDP inst Kp Kr dr ρ enc with
  | top => exact absurd hval hdp_lt_top.ne
  | coe tOpt =>
    obtain ⟨πHat, -, hdur_hat, hcap_hat⟩ := hdp_exact.2 inst.E le_rfl
      (fptasDownProj inst.pBar Kp inst.P0, ⟨0, Nat.succ_pos Kr⟩) tOpt hval πFeas
      (by simp [fptasDownStateSeq])
      (by simp [fptasDownBinSeq])
    have hdur_eq : inst.duration πHat = tOpt := by
      simpa [FiniteMenuScalarInstance.duration_def] using hdur_hat
    have hdn_hat := (fptasDown_enclosure_and_risk inst Kp hdr_pos hδ_nn hgrid hδF' enc πHat).2
    have hrisk_hat : inst.exactRisk πHat ≤ ρ + ηε := by linarith
    refine ⟨πHat, hrisk_hat, fun πStar hRs => ?_, fptasCapWork_eq inst Kp Kr⟩
    have hle := hadmit πStar hRs
    rw [hval, WithTop.coe_le_coe] at hle
    linarith

/-- **Exact cap FPTAS under same-class polynomial risk repair (`cor:cap-fptas`,
`main.tex:1670–1707`)**: under a repair operator `Rep : Plan → Plan` that eliminates up to `η₀`
cap excess at added time `≤ K_rep * η`, for every `ε ∈ (0, 1)` (and `ε = 1`), repairing the
downward DP plan `π̂` yields `R(Rep π̂) ≤ ρ` and `T(Rep π̂) ≤ (1 + ε) T(π^*)` for every cap-feasible
`π^*` in work `A_tot * (1 + ⌈6 κ_cap / ε⌉)^n * (1 + ⌈3 κ_cap / ε⌉)`. -/
theorem capFptas_with_repair (inst : FiniteMenuScalarInstance) {ρ η₀ Krep ε : ℝ}
    (hρ : 0 ≤ ρ) (hη₀ : 0 < η₀) (hKrep : 0 < Krep) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {δF ηEval : ℝ}
    (hδF : 0 < fptasGamma inst → δF ≤ capFptasEta η₀ ε inst.T0 Krep / (6 * fptasGamma inst))
    (hη : ηEval ≤ capFptasEta η₀ ε inst.T0 Krep / 3)
    (enc : ValidatedLowerEnclosures inst δF ηEval)
    (Rep : inst.Plan → inst.Plan)
    (hRep : ∀ (π : inst.Plan) {η : ℝ}, 0 ≤ η → η ≤ η₀ → inst.exactRisk π ≤ ρ + η →
      inst.exactRisk (Rep π) ≤ ρ ∧ inst.duration (Rep π) ≤ inst.duration π + Krep * η)
    (hfeas : ∃ πFeas : inst.Plan, inst.exactRisk πFeas ≤ ρ) :
    let Kp : ℕ := Nat.ceil (6 * capFptasKappa inst ρ η₀ Krep / ε)
    let Kr : ℕ := Nat.ceil (3 * capFptasKappa inst ρ η₀ Krep / ε)
    ∃ πOut : inst.Plan,
      inst.exactRisk πOut ≤ ρ ∧
      (∀ πStar : inst.Plan, inst.exactRisk πStar ≤ ρ →
        inst.duration πOut ≤ (1 + ε) * inst.duration πStar) ∧
      fptasCapWork inst Kp Kr =
        inst.totalActions *
          (1 + Nat.ceil (6 * capFptasKappa inst ρ η₀ Krep / ε)) ^ inst.n *
          (1 + Nat.ceil (3 * capFptasKappa inst ρ η₀ Krep / ε)) := by
  intro Kp Kr
  obtain ⟨πHat, hrisk_hat, hdur_hat, hwork⟩ :=
    capFptas_bicriteria inst hρ hη₀ hKrep hε_pos hε_le hδF hη enc hfeas
  let ηε := capFptasEta η₀ ε inst.T0 Krep
  have hηε_nn : 0 ≤ ηε := le_min hη₀.le (div_nonneg (mul_nonneg hε_pos.le inst.hT0_pos.le) hKrep.le)
  have hηε_le_η₀ : ηε ≤ η₀ := min_le_left _ _
  have hK_ηε : Krep * ηε ≤ ε * inst.T0 := by
    have hle : ηε ≤ ε * inst.T0 / Krep := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left hle hKrep.le).trans_eq (mul_div_cancel₀ _ hKrep.ne')
  obtain ⟨hR_rep, hT_rep⟩ := hRep πHat hηε_nn hηε_le_η₀ hrisk_hat
  refine ⟨Rep πHat, hR_rep, fun πStar hRs => ?_, hwork⟩
  have hT_le := hdur_hat πStar hRs
  have hT0_le : inst.T0 ≤ inst.duration πStar := by
    rw [FiniteMenuScalarInstance.duration_def]; exact inst.hT0_le πStar
  have heps_T : ε * inst.T0 ≤ ε * inst.duration πStar :=
    mul_le_mul_of_nonneg_left hT0_le hε_pos.le
  linarith

/-- Checkable sufficient repair condition via an admissibly lengthenable dwell whose downstream
risk derivative is bounded above by `-β < 0`, yielding `K_rep = 1 / β` (`main.tex:1709`). -/
theorem dwell_lengthening_risk_repair {R_dwell : ℝ → ℝ} {τ₀ ρ η₀ β : ℝ}
    (hβ : 0 < β)
    (hcont : ContinuousOn R_dwell (Set.Icc τ₀ (τ₀ + η₀ / β)))
    (hderiv : ∀ τ ∈ Set.Ioo τ₀ (τ₀ + η₀ / β),
      ∃ d : ℝ, HasDerivWithinAt R_dwell d (Set.Ioi τ) τ ∧ d ≤ -β)
    {η : ℝ} (hη_nn : 0 ≤ η) (hη_le : η ≤ η₀) (hR₀ : R_dwell τ₀ ≤ ρ + η) :
    let Δτ : ℝ := (1 / β) * η
    Δτ = (1 / β) * η ∧ τ₀ + Δτ ∈ Set.Icc τ₀ (τ₀ + η₀ / β) ∧ R_dwell (τ₀ + Δτ) ≤ ρ := by
  intro Δτ
  have hΔτ_nn : 0 ≤ Δτ := mul_nonneg (div_nonneg zero_le_one hβ.le) hη_nn
  have hΔτ_le : Δτ ≤ η₀ / β := by dsimp only [Δτ]; rw [one_div_mul_eq_div]; gcongr
  have hmem : τ₀ + Δτ ∈ Set.Icc τ₀ (τ₀ + η₀ / β) := ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun τ => R_dwell τ + β * τ
  have hg_cont : ContinuousOn g (Set.Icc τ₀ (τ₀ + η₀ / β)) :=
    hcont.add (continuous_const.mul continuous_id).continuousOn
  have hg_anti : AntitoneOn g (Set.Icc τ₀ (τ₀ + η₀ / β)) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    by_contra hgt; push Not at hgt
    have hx_tend : Tendsto g (𝓝[Set.Icc τ₀ (τ₀ + η₀ / β)] x) (𝓝 (g x)) := (hg_cont x hx).tendsto
    have hev_lt : ∀ᶠ z in 𝓝[Set.Icc τ₀ (τ₀ + η₀ / β)] x, g z < g y :=
      (tendsto_order.1 hx_tend).2 (g y) hgt
    obtain ⟨δx, hδx_pos, hδx⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_lt)
    let x' := x + min (δx / 2) ((y - x) / 2)
    have hx'_gt : x < x' := lt_add_of_pos_right x (lt_min (half_pos hδx_pos) (by linarith))
    have hx'_lt : x' < y := by
      have hm : min (δx / 2) ((y - x) / 2) ≤ (y - x) / 2 := min_le_right _ _
      linarith
    have hx'_mem : x' ∈ Set.Icc τ₀ (τ₀ + η₀ / β) := ⟨hx.1.trans hx'_gt.le, hx'_lt.le.trans hy.2⟩
    have hgx'_lt : g x' < g y := hδx (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx'_gt)]
      have hm : min (δx / 2) ((y - x) / 2) ≤ δx / 2 := min_le_left _ _
      linarith) hx'_mem
    let ε := (g y - g x') / (2 * (y - x'))
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgx'_lt) (by linarith)
    let h : ℝ → ℝ := fun τ => g (max x' (min y τ)) - g x' - ε * (τ - x')
    have hh_cont : Continuous h := by
      have hcl : Continuous fun τ => max x' (min y τ) :=
        continuous_const.max (continuous_const.min continuous_id)
      refine ((hg_cont.comp_continuous hcl fun τ => ?_).sub continuous_const).sub
        (continuous_const.mul (continuous_id.sub continuous_const))
      exact ⟨hx'_mem.1.trans (le_max_left _ _),
        (max_le hx'_lt.le (min_le_left _ _)).trans hy.2⟩
    let S : Set ℝ := {τ ∈ Set.Icc x' y | h τ ≤ 0}
    have hx'_S : x' ∈ S := ⟨⟨le_rfl, hx'_lt.le⟩, by
      dsimp only [h]; rw [min_eq_right hx'_lt.le, max_self]; linarith⟩
    have hS_bdd : BddAbove S := ⟨y, fun _ hτ => hτ.1.2⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hh_cont continuous_const)
    let c := sSup S
    have hc_S : c ∈ S := hS_closed.csSup_mem ⟨x', hx'_S⟩ hS_bdd
    have hhy : 0 < h y := by
      dsimp only [h, ε]; rw [min_self, max_eq_right hx'_lt.le]
      field_simp [(sub_pos.mpr hx'_lt).ne']; linarith
    have hc_lt_y : c < y := lt_of_le_of_ne hc_S.1.2 fun hcy => by linarith [hcy ▸ hc_S.2]
    have hc_Ioo : c ∈ Set.Ioo τ₀ (τ₀ + η₀ / β) :=
      ⟨hx.1.trans_lt (hx'_gt.trans_le hc_S.1.1), hc_lt_y.trans_le hy.2⟩
    obtain ⟨d, hd, hd_le⟩ := hderiv c hc_Ioo
    have hdh_g : HasDerivWithinAt (fun τ => g τ - g x' - ε * (τ - x'))
        (d + β - ε) (Set.Ioi c) c := by
      have h1 := (hd.add ((hasDerivWithinAt_id c (Set.Ioi c)).const_mul β)).sub_const (g x')
      have h2 := ((hasDerivWithinAt_id c (Set.Ioi c)).sub_const x').const_mul ε
      rw [mul_one] at h1 h2
      convert h1.sub h2 using 1
      ext τ; simp [g]
    have hdh : HasDerivWithinAt h (d + β - ε) (Set.Ioi c) c :=
      hdh_g.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhdsGT hc_lt_y) fun u hu => by
        dsimp only [h]; rw [min_eq_right hu.2.le, max_eq_right (hc_S.1.1.trans hu.1.le)])
        (by dsimp only [h]; rw [min_eq_right hc_lt_y.le, max_eq_right hc_S.1.1])
    have hdh_sl := (hasDerivWithinAt_iff_tendsto_slope' (fun hc : c ∈ Set.Ioi c =>
      lt_irrefl c hc)).mp hdh
    have hslope_lt : ∀ᶠ u in 𝓝[>] c, slope h c u < 0 :=
      (tendsto_order.1 hdh_sl).2 0 (by linarith)
    obtain ⟨u, hu_Ioo, hu_sl⟩ :=
      (Filter.eventually_and.mpr ⟨Ioo_mem_nhdsGT hc_lt_y, hslope_lt⟩).exists
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hu_Ioo.1), zero_mul] at hu_sl
    have hu_S : u ∈ S := ⟨⟨hc_S.1.1.trans hu_Ioo.1.le, hu_Ioo.2.le⟩, by linarith [hc_S.2]⟩
    exact absurd (le_csSup hS_bdd hu_S) (not_le.mpr hu_Ioo.1)
  have hg_le := hg_anti ⟨le_rfl, hmem.1.trans hmem.2⟩ hmem (by linarith)
  dsimp only [g] at hg_le
  have hβ_Δτ : β * Δτ = η := by dsimp only [Δτ]; field_simp [hβ.ne']
  exact ⟨rfl, hmem, by linarith⟩

end CapFPTAS

end Papers.arxiv_2510_17551

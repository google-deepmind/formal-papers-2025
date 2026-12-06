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
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.OnlineDPP
public import Papers.arxiv_2510_17551.ValueRegularity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regime-Separated Local Lipschitz Packaging and Exit-Threshold Jump Counterexample

Continuation of Appendix A.2 (`thm:Vlip`) of Benjamin Marsh, *The Algorithmic Geometry of
Decompression Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `onlineValue_locallyLipschitz_on_regime`, `onlineValue_locallyLipschitz_avoiding_zExit`,
  `onlineValue_lipschitz_of_const_feasible`:
  `LocallyLipschitzOn` regularity of `V_λ` on subsets of `[z_exit, Z_max] × [0, P_bd]^n` or
  `[0, z_exit) × [0, P_bd]^n` (or avoiding `z_exit`) under perturbation-radius robust gas
  feasibility, plus the unconditional globally-feasible cell specialization (`thm:Vlip`).
* `vLipCounterModel`, `vLipCounterP0`, `onlineValue_vLipCounter_at_zExit_lt`,
  `onlineValue_vLipCounter_below_zExit_ge`, `not_continuousAt_vLipCounter_zExit`,
  `not_locallyLipschitzOn_vLipCounter`: single-gas (`Unit`), 1-compartment counterexample showing
  `V_λ(·, P₀)` jumps downward at `z = z_exit` under all standing assumptions.

## Source correspondence

* `main.tex`: Appendix A.2, lines 2480–2517 (`thm:Vlip`).

## Formalization notes

* `thm:Vlip` (`main.tex:2482–2517`): states local Lipschitz continuity on any compact
  `K' ⊆ [0, Z_max] × [0, P_bd]^n` with robust gas feasibility and shifts deeper comparison
  trajectories down across `z_exit`; `not_continuousAt_vLipCounter_zExit` and
  `not_locallyLipschitzOn_vLipCounter` show `V_λ` can jump at `z = z_exit` even when `G = Unit`,
  and `onlineValue_locallyLipschitz_on_regime` gives the sharp regime-separated repair.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

section
variable {G : Type*}

private lemma etj_normOversat_val (m : DecompressionModel G) (i : Fin m.n) (z p : ℝ) :
    m.normOversat i z p = max 0 ((p - m.ceiling i z) / m.ceiling i z) := rfl

private lemma etj_runningPenalty_val (m : DecompressionModel G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z P = ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i)) := rfl

private lemma etj_tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

/-- **Local Lipschitz continuity of `V_λ` on either kinematic regime (`thm:Vlip`)**: on any subset
`K' ⊆ [z_exit, Z_max] × [0, P_bd]^n` (or `K' ⊆ [0, z_exit) × [0, P_bd]^n`) satisfying the
perturbation-radius robust gas feasibility condition of `thm:Vlip`, `V_λ` is `LocallyLipschitzOn`
`K'` without supplying separate Lipschitz constants (`hphi_lip`, `hpsi_lip` furnish them). -/
theorem onlineValue_locallyLipschitz_on_regime [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {lam pBd : ℝ} (hlam : 0 ≤ lam)
    {K' : Set (ℝ × EuclideanSpace ℝ (Fin m.n))}
    (hregime : (∀ x ∈ K', x.1 ∈ Set.Icc m.zExit m.zMax ∧ x.2 ∈ ODE.boxCube (Fin m.n) 0 pBd) ∨
      (∀ x ∈ K', x.1 ∈ Set.Ico 0 m.zExit ∧ x.2 ∈ ODE.boxCube (Fin m.n) 0 pBd))
    {δ : ℝ} (hδ : 0 < δ)
    (hrob : ∀ x ∈ K', ∀ ε > 0, ∃ c : OnlineControl m x.1,
      c.cost lam x.2 ≤ onlineValue m lam x.1 x.2 + ε ∧ c.horizon ≤ tHorOnBox m lam pBd ∧
      ∀ dz : ℝ, |dz| ≤ δ → ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        max 0 (c.z t + dz) ≤ m.zMax → m.IsFeasibleGas (max 0 (c.z t + dz)) (c.g t)) :
    LocallyLipschitzOn K' (fun x : ℝ × EuclideanSpace ℝ (Fin m.n) =>
      onlineValue m lam x.1 x.2) := by
  classical
  have hphi_box : ∀ i : Fin m.n, ∃ K : ℝ≥0,
      LipschitzOnWith K (m.phi i) (Set.Icc 0 (sBarOnBox m pBd)) := fun i =>
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
      ((m.hphi_lip i).mono fun _ hx => hx.1)
  choose Kphi hKphi using hphi_box
  let Lphi : Fin m.n → ℝ := fun i => (Kphi i : ℝ)
  have hLphi_nn : ∀ i, 0 ≤ Lphi i := fun i => (Kphi i).coe_nonneg
  have hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂| :=
    fun i s₁ s₂ hs₁ hs₂ => by
      simpa only [Real.dist_eq, Lphi] using (hKphi i).dist_le_mul s₁ hs₁ s₂ hs₂
  have hbox_compact : IsCompact (ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd)) := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m.n))
      (Real.sqrt (m.n : ℝ) * pBarOnBox m pBd)).of_isClosed_subset
      (ODE.isClosed_boxCube (Fin m.n) 0 (pBarOnBox m pBd)) fun P hP => ?_
    rw [ODE.mem_boxCube_iff] at hP
    have hR : 0 ≤ Real.sqrt (m.n : ℝ) * pBarOnBox m pBd :=
      mul_nonneg (Real.sqrt_nonneg _) (pBarOnBox_nonneg m pBd)
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg P) hR,
      EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin m.n, P i ^ 2 ≤ ∑ _i : Fin m.n, pBarOnBox m pBd ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            sq_le_sq' (by linarith [(hP i).1, pBarOnBox_nonneg m pBd]) (hP i).2
      _ = (m.n : ℝ) * pBarOnBox m pBd ^ 2 := by simp
      _ = (Real.sqrt (m.n : ℝ) * pBarOnBox m pBd) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  obtain ⟨Kpsi, hKpsi⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hbox_compact
    (m.hpsi_lip.mono fun _ hP i => (ODE.mem_boxCube_iff.mp hP i).1)
  let Lpsi : ℝ := (Kpsi : ℝ)
  have hLpsi_nn : 0 ≤ Lpsi := Kpsi.coe_nonneg
  have hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i| := fun P hP Q hQ => by
    have hd := hKpsi.dist_le_mul P hP Q hQ
    rw [Real.dist_eq, dist_eq_norm] at hd
    have hl1 : ‖P - Q‖ ≤ ∑ i : Fin m.n, |P i - Q i| := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      refine (Real.sqrt_le_sqrt ((Finset.sum_sq_le_sq_sum_of_nonneg (f := fun i => |P i - Q i|)
        fun _ _ => abs_nonneg _).trans_eq' (Finset.sum_congr rfl fun i _ => by
          rw [PiLp.sub_apply, sq_abs]))).trans_eq ?_
      exact Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact hd.trans (mul_le_mul_of_nonneg_left hl1 hLpsi_nn)
  let C1 := vLipC1 m lam pBd Lpsi Lphi
  let C2 := vLipC2 m lam pBd Lpsi Lphi
  have hC1_nn : 0 ≤ C1 := by
    dsimp only [C1]; rw [vLipC1_def]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (lEll_nonneg m hlam pBd hLphi_nn)
      (by linarith [cInfty_nonneg m])) (tHorOnBox_nonneg m hlam pBd))
      (div_nonneg (ellBarOnBox_nonneg m hlam pBd) m.hzDotMax.le))
      (mul_nonneg (mul_nonneg hlam hLpsi_nn)
        (add_nonneg (cInfty_nonneg m) (div_nonneg (fMax_nonneg m pBd) m.hzDotMax.le)))
  have hC2_nn : 0 ≤ C2 := by
    dsimp only [C2]; rw [vLipC2_def]
    exact add_nonneg (div_nonneg (lEll_nonneg m hlam pBd hLphi_nn) (kMin_pos m).le)
      (mul_nonneg hlam hLpsi_nn)
  let Ltot : ℝ := C1 + C2 * (m.n : ℝ)
  have hLtot_nn : 0 ≤ Ltot := add_nonneg hC1_nn (mul_nonneg hC2_nn (Nat.cast_nonneg _))
  intro x₀ _
  refine ⟨Ltot.toNNReal, Metric.ball x₀ (δ / 2) ∩ K',
    Set.inter_comm K' _ ▸ inter_mem_nhdsWithin K' (Metric.ball_mem_nhds x₀ (half_pos hδ)), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hdz_le : |x.1 - y.1| ≤ δ := by
    have hdx : |x.1 - x₀.1| < δ / 2 := by
      have hb : dist x x₀ < δ / 2 := Metric.mem_ball.mp hx.1
      rw [Prod.dist_eq, Real.dist_eq] at hb
      exact (le_max_left _ _).trans_lt hb
    have hdy : |y.1 - x₀.1| < δ / 2 := by
      have hb : dist y x₀ < δ / 2 := Metric.mem_ball.mp hy.1
      rw [Prod.dist_eq, Real.dist_eq] at hb
      exact (le_max_left _ _).trans_lt hb
    exact (abs_sub_le x.1 x₀.1 y.1).trans (by rw [abs_sub_comm x₀.1 y.1]; linarith)
  have hrob_pair : ∀ {a b : ℝ × EuclideanSpace ℝ (Fin m.n)}, a ∈ K' →
      b.1 ≤ m.zMax → |b.1 - a.1| ≤ δ → ∀ ε > 0, ∃ c : OnlineControl m a.1,
      c.cost lam a.2 ≤ onlineValue m lam a.1 a.2 + ε ∧ c.horizon ≤ tHorOnBox m lam pBd ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t + (b.1 - a.1))) (c.g t) :=
    fun {a b} ha hb_max hab ε hε => by
      obtain ⟨c, hc1, hc2, hc3⟩ := hrob a ha ε hε
      refine ⟨c, hc1, hc2, ?_⟩
      filter_upwards [hc3 (b.1 - a.1) hab, ae_restrict_mem measurableSet_Icc] with t hf ht
      refine hf (max_le m.hzMax ?_)
      have hcz_le : c.z t ≤ a.1 :=
        (c.z_antitoneOn ⟨le_rfl, c.hhorizon⟩ ht ht.1).trans_eq c.hz_start
      linarith
  have hval_diff : |onlineValue m lam x.1 x.2 - onlineValue m lam y.1 y.2| ≤
      C1 * |x.1 - y.1| + C2 * ∑ i : Fin m.n, |x.2 i - y.2 i| := by
    rcases hregime with hge | hlt
    · exact onlineValue_lipschitz_of_robustFeasibility_ge_zExit m hlam hLpsi_nn hLpsi hLphi_nn
        hLphi (hge x hx.2).1 (hge y hy.2).1 (hge x hx.2).2 (hge y hy.2).2
        (hrob_pair hx.2 (hge y hy.2).1.2 (abs_sub_comm x.1 y.1 ▸ hdz_le))
        (hrob_pair hy.2 (hge x hx.2).1.2 hdz_le)
    · exact onlineValue_lipschitz_of_robustFeasibility_lt_zExit m hlam hLpsi_nn hLpsi hLphi_nn
        hLphi (hlt x hx.2).1 (hlt y hy.2).1 (hlt x hx.2).2 (hlt y hy.2).2
        (hrob_pair hx.2 ((hlt y hy.2).1.2.le.trans m.hzExit_le) (abs_sub_comm x.1 y.1 ▸ hdz_le))
        (hrob_pair hy.2 ((hlt x hx.2).1.2.le.trans m.hzExit_le) hdz_le)
  have hP_le : ∑ i : Fin m.n, |x.2 i - y.2 i| ≤ (m.n : ℝ) * dist x y := by
    calc ∑ i : Fin m.n, |x.2 i - y.2 i|
        ≤ ∑ _i : Fin m.n, ‖x.2 - y.2‖ := Finset.sum_le_sum fun i _ => by
          have hsq : (x.2 i - y.2 i) ^ 2 ≤ ‖x.2 - y.2‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            exact Finset.single_le_sum (f := fun j => (x.2 - y.2) j ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
      _ = (m.n : ℝ) * dist x.2 y.2 := by simp [dist_eq_norm]
      _ ≤ (m.n : ℝ) * dist x y := mul_le_mul_of_nonneg_left
          (by rw [Prod.dist_eq]; exact le_max_right _ _) (Nat.cast_nonneg _)
  have hz_le : |x.1 - y.1| ≤ dist x y := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  rw [Real.dist_eq, Real.coe_toNNReal _ hLtot_nn]
  refine hval_diff.trans ?_
  dsimp only [Ltot]
  nlinarith

/-- **Local Lipschitz continuity of `V_λ` away from `z = z_exit` (`thm:Vlip`)**: on any subset
`K' ⊆ [0, Z_max] × [0, P_bd]^n` disjoint from `{z_exit} × ℝ^n` satisfying perturbation-radius
robust gas feasibility, `V_λ` is `LocallyLipschitzOn K'`. -/
theorem onlineValue_locallyLipschitz_avoiding_zExit [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {lam pBd : ℝ} (hlam : 0 ≤ lam)
    {K' : Set (ℝ × EuclideanSpace ℝ (Fin m.n))}
    (hK' : ∀ x ∈ K', x.1 ∈ Set.Icc 0 m.zMax ∧ x.1 ≠ m.zExit ∧
      x.2 ∈ ODE.boxCube (Fin m.n) 0 pBd)
    {δ : ℝ} (hδ : 0 < δ)
    (hrob : ∀ x ∈ K', ∀ ε > 0, ∃ c : OnlineControl m x.1,
      c.cost lam x.2 ≤ onlineValue m lam x.1 x.2 + ε ∧ c.horizon ≤ tHorOnBox m lam pBd ∧
      ∀ dz : ℝ, |dz| ≤ δ → ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        max 0 (c.z t + dz) ≤ m.zMax → m.IsFeasibleGas (max 0 (c.z t + dz)) (c.g t)) :
    LocallyLipschitzOn K' (fun x : ℝ × EuclideanSpace ℝ (Fin m.n) =>
      onlineValue m lam x.1 x.2) := by
  let K_above : Set (ℝ × EuclideanSpace ℝ (Fin m.n)) := {x ∈ K' | m.zExit ≤ x.1}
  let K_below : Set (ℝ × EuclideanSpace ℝ (Fin m.n)) := {x ∈ K' | x.1 < m.zExit}
  have hlip_above : LocallyLipschitzOn K_above
      (fun x : ℝ × EuclideanSpace ℝ (Fin m.n) => onlineValue m lam x.1 x.2) :=
    onlineValue_locallyLipschitz_on_regime m hlam
      (Or.inl fun x hx => ⟨⟨hx.2, (hK' x hx.1).1.2⟩, (hK' x hx.1).2.2⟩)
      hδ (fun x hx => hrob x hx.1)
  have hlip_below : LocallyLipschitzOn K_below
      (fun x : ℝ × EuclideanSpace ℝ (Fin m.n) => onlineValue m lam x.1 x.2) :=
    onlineValue_locallyLipschitz_on_regime m hlam
      (Or.inr fun x hx => ⟨⟨(hK' x hx.1).1.1, hx.2⟩, (hK' x hx.1).2.2⟩)
      hδ (fun x hx => hrob x hx.1)
  intro x₀ hx₀
  rcases lt_or_gt_of_ne (hK' x₀ hx₀).2.1 with hlt | hgt
  · obtain ⟨K, U, hU, hKU⟩ := hlip_below ⟨hx₀, hlt⟩
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU with ⟨W, hW, hWU⟩
    have hV : W ∩ {x : ℝ × EuclideanSpace ℝ (Fin m.n) | x.1 < m.zExit} ∈ 𝓝 x₀ :=
      Filter.inter_mem hW ((isOpen_lt continuous_fst continuous_const).mem_nhds hlt)
    refine ⟨K, K' ∩ (W ∩ {x | x.1 < m.zExit}), inter_mem_nhdsWithin K' hV, ?_⟩
    exact hKU.mono fun x hx => hWU ⟨hx.2.1, ⟨hx.1, hx.2.2⟩⟩
  · obtain ⟨K, U, hU, hKU⟩ := hlip_above ⟨hx₀, hgt.le⟩
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU with ⟨W, hW, hWU⟩
    have hV : W ∩ {x : ℝ × EuclideanSpace ℝ (Fin m.n) | m.zExit < x.1} ∈ 𝓝 x₀ :=
      Filter.inter_mem hW ((isOpen_lt continuous_const continuous_fst).mem_nhds hgt)
    refine ⟨K, K' ∩ (W ∩ {x | m.zExit < x.1}), inter_mem_nhdsWithin K' hV, ?_⟩
    exact hKU.mono fun x hx => hWU ⟨hx.2.1, ⟨hx.1, hx.2.2.le⟩⟩

/-- Unconditional regime-wise Lipschitz bound when every gas in `G` is feasible throughout
`[0, Z_max]` (`thm:Vlip` specialized to a single globally feasible cell). -/
theorem onlineValue_lipschitz_of_const_feasible [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    (hfeas_all : ∀ z ∈ Set.Icc 0 m.zMax, ∀ g : G, m.IsFeasibleGas z g)
    {lam pBd Lpsi : ℝ} (hlam : 0 ≤ lam) (hLpsi_nn : 0 ≤ Lpsi)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z₁ z₂ : ℝ}
    (hreg : (z₁ ∈ Set.Icc m.zExit m.zMax ∧ z₂ ∈ Set.Icc m.zExit m.zMax) ∨
      (z₁ ∈ Set.Ico 0 m.zExit ∧ z₂ ∈ Set.Ico 0 m.zExit))
    {P₁ P₂ : EuclideanSpace ℝ (Fin m.n)}
    (hP₁ : P₁ ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP₂ : P₂ ∈ ODE.boxCube (Fin m.n) 0 pBd) :
    |onlineValue m lam z₁ P₁ - onlineValue m lam z₂ P₂| ≤
      vLipC1 m lam pBd Lpsi Lphi * |z₁ - z₂| +
        vLipC2 m lam pBd Lpsi Lphi * ∑ i : Fin m.n, |P₁ i - P₂ i| := by
  have mk_rob : ∀ {za zb : ℝ} {Pa : EuclideanSpace ℝ (Fin m.n)},
      za ∈ Set.Icc 0 m.zMax → zb ∈ Set.Icc 0 m.zMax → Pa ∈ ODE.boxCube (Fin m.n) 0 pBd →
      ∀ ε > 0, ∃ c : OnlineControl m za,
        c.cost lam Pa ≤ onlineValue m lam za Pa + ε ∧ c.horizon ≤ tHorOnBox m lam pBd ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
          m.IsFeasibleGas (max 0 (c.z t + (zb - za))) (c.g t) :=
    fun {za zb Pa} hza hzb hPa ε hε => by
      obtain ⟨c, hc1, hc2⟩ := exists_onlineControl_eps_optimal_le_tHor m hlam hza hPa hε
      refine ⟨c, hc1, hc2, (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_⟩
      have hcz_le : c.z t ≤ za :=
        (c.z_antitoneOn ⟨le_rfl, c.hhorizon⟩ ht ht.1).trans_eq c.hz_start
      exact hfeas_all _ ⟨le_max_left _ _, max_le m.hzMax (by linarith [hzb.2])⟩ (c.g t)
  rcases hreg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact onlineValue_lipschitz_of_robustFeasibility_ge_zExit m hlam hLpsi_nn hLpsi hLphi_nn
      hLphi h1 h2 hP₁ hP₂
      (mk_rob ⟨m.hzExit_pos.le.trans h1.1, h1.2⟩ ⟨m.hzExit_pos.le.trans h2.1, h2.2⟩ hP₁)
      (mk_rob ⟨m.hzExit_pos.le.trans h2.1, h2.2⟩ ⟨m.hzExit_pos.le.trans h1.1, h1.2⟩ hP₂)
  · exact onlineValue_lipschitz_of_robustFeasibility_lt_zExit m hlam hLpsi_nn hLpsi hLphi_nn
      hLphi h1 h2 hP₁ hP₂
      (mk_rob ⟨h1.1, h1.2.le.trans m.hzExit_le⟩ ⟨h2.1, h2.2.le.trans m.hzExit_le⟩ hP₁)
      (mk_rob ⟨h2.1, h2.2.le.trans m.hzExit_le⟩ ⟨h1.1, h1.2.le.trans m.hzExit_le⟩ hP₂)

/-! ## Jump Discontinuity Counterexample at `z = z_exit` (`thm:Vlip` Erratum) -/

/-- Single-gas (`Unit`), 1-compartment decompression model satisfying all standing assumptions
with uniform global gas feasibility on `[0, Z_max]`, on which `V_λ(·, P₀)` jumps downward at
`z = z_exit = 1` (`thm:Vlip` erratum). -/
@[expose, reducible] noncomputable def vLipCounterModel : DecompressionModel Unit where
  pSurf := 1
  hpSurf := zero_lt_one
  gamma := 1
  hgamma := zero_lt_one
  w := 1 / 2
  hw_pos := by norm_num
  hw_lt := by norm_num
  zMax := 2
  hzMax := by norm_num
  fO2 := fun _ => 1
  fN2 := fun _ => 0
  fHe := fun _ => 0
  hfO2_nonneg := fun _ => zero_le_one
  hfN2_nonneg := fun _ => le_rfl
  hfHe_nonneg := fun _ => le_rfl
  hfrac_sum := fun _ => by norm_num
  pMin := 1 / 4
  pMax := 3
  hpMin := by norm_num
  hpMin_le := by norm_num
  eta := 0
  heta := ⟨le_rfl, zero_le_one⟩
  endMax := 2
  hendMax := ⟨by norm_num, le_rfl⟩
  hfeasible_nonempty := fun z hz =>
    ⟨(), by linarith [hz.1], by linarith [hz.2], by norm_num⟩
  n := 1
  tau := fun _ => 1
  htau_pos := fun _ => zero_lt_one
  a := fun _ => 3
  b := fun _ => 1
  ha_pos := fun _ => by norm_num
  hb_pos := fun _ => zero_lt_one
  hb_le := fun _ => le_rfl
  pInit := WithLp.toLp 2 (fun _ => 4)
  hpInit_nonneg := fun _ => by norm_num
  zStart := 1
  hzStart := ⟨zero_le_one, by norm_num⟩
  zExit := 1
  hzExit_pos := zero_lt_one
  hzExit_le := by norm_num
  zDotMax := 1
  hzDotMax := zero_lt_one
  phi := fun _ s => s
  hphi_nonneg := fun _ _ hs => hs
  hphi_convex := fun _ => convexOn_id (convex_Ici 0)
  hphi_mono := fun _ _ _ _ _ h => h
  hphi_lip := fun _ => LipschitzWith.id.locallyLipschitz.locallyLipschitzOn
  hphi_zero := fun _ => rfl
  psi := fun P => max 0 (P 0 - 1)
  hpsi_nonneg := fun _ _ => le_max_left _ _
  hpsi_cont := (continuous_const.max
    (((EuclideanSpace.proj (0 : Fin 1)).continuous).sub continuous_const)).continuousOn
  hpsi_lip := by
    have hlip : LipschitzWith 1 (fun P : EuclideanSpace ℝ (Fin 1) => max 0 (P 0 - 1)) :=
      LipschitzWith.of_dist_le_mul fun P Q => by
        rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
        have h1 : |max 0 (P 0 - 1) - max 0 (Q 0 - 1)| ≤ |P 0 - Q 0| :=
          (abs_max_sub_max_le_max 0 (P 0 - 1) 0 (Q 0 - 1)).trans_eq (by simp)
        have h2 : (P 0 - Q 0) ^ 2 ≤ ‖P - Q‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply]
        exact h1.trans (abs_le.mpr (abs_le_of_sq_le_sq' h2 (norm_nonneg _)))
    exact hlip.locallyLipschitz.locallyLipschitzOn
  hpsi_mono := fun _ _ _ hPQ => max_le_max_left 0 (sub_le_sub_right (hPQ 0) 1)

/-- Reference initial tissue pressure `P₀ = (4)` for `vLipCounterModel`. -/
@[expose, reducible] noncomputable def vLipCounterP0 :
    EuclideanSpace ℝ (Fin vLipCounterModel.n) :=
  WithLp.toLp 2 (fun _ => 4)

private lemma vLipCounter_feas (z : ℝ) (hz : -1 / 4 ≤ z ∧ z ≤ 5 / 2) :
    vLipCounterModel.IsFeasibleGas z () :=
  ⟨by change (1 / 4 : ℝ) ≤ 1 * (1 + 1 * z - 1 / 2); linarith [hz.1],
   by change (1 : ℝ) * (1 + 1 * z - 1 / 2) ≤ 3; linarith [hz.2],
   by change ((0 + 0 * 1) / (79 / 100 : ℝ) * (1 + 1 * z - 1 / 2) + 1 / 2 - 1) / 1 ≤ 2; norm_num⟩

private lemma vLipCounter_tissueState {z0 : ℝ} (c : OnlineControl vLipCounterModel z0) (t : ℝ) :
    c.tissueState vLipCounterP0 t 0 = Real.exp (-Real.log 2 * t) * 4 := by
  have hdrv : c.drivingInput = fun _ => 0 := funext fun s => by
    rw [c.drivingInput_def]
    change (0 + 0) * (1 + 1 * c.z s - 1 / 2) = 0; ring
  have hk : vLipCounterModel.rateConst 0 = Real.log 2 := by
    change Real.log 2 / 1 = Real.log 2; ring
  rw [OnlineControl.tissueState_apply, etj_tissueCoord_val, hdrv, hk]
  have hp0 : vLipCounterP0 0 = 4 := rfl
  rw [hp0]
  simp

/-- At `z = z_exit = 1`, holding for `1` minute at `z = 1` before ascending yields
`V_10(1, P₀) ≤ 2 < 10` (`thm:Vlip` erratum). -/
theorem onlineValue_vLipCounter_at_zExit_lt :
    onlineValue vLipCounterModel 10 vLipCounterModel.zExit vLipCounterP0 ≤ 2 := by
  let arcHold : OnlineArc vLipCounterModel 1 1 :=
    { hh_nonneg := zero_le_one,
      z := fun _ => 1,
      hz_ac := (LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval,
      hz_range := fun _ _ => ⟨zero_le_one, by change (1 : ℝ) ≤ 2; norm_num⟩,
      hz_start := rfl,
      hz_first_hit := fun _ _ => zero_lt_one,
      hz_rate := Eventually.of_forall fun t =>
        ⟨(hasDerivAt_const t (1 : ℝ)).deriv.symm ▸ hasDerivAt_const t (1 : ℝ),
          (hasDerivAt_const t (1 : ℝ)).deriv ▸ Or.inl rfl⟩,
      hz_exit := Eventually.of_forall fun _ _ hlt => absurd hlt (lt_irrefl (1 : ℝ)),
      g := fun _ => (),
      hg_meas := measurable_const,
      hg_feas := Eventually.of_forall fun _ => vLipCounter_feas 1 ⟨by norm_num, by norm_num⟩ }
  obtain ⟨tailAsc, htail_hor, _⟩ := exists_noHold_onlineControl vLipCounterModel
    (z0 := (1 : ℝ)) ⟨zero_le_one, by change (1 : ℝ) ≤ 2; norm_num⟩
  let cHold : OnlineControl vLipCounterModel 1 := arcHold.concat tailAsc
  have hc_hor : cHold.horizon = 2 := by
    rw [arcHold.concat_horizon, htail_hor]
    change (1 : ℝ) + 1 / 1 = 2; norm_num
  have hP0_nn : vLipCounterP0 ∈ ODE.nonnegOrthant (Fin vLipCounterModel.n) :=
    fun _ => by change (0 : ℝ) ≤ 4; norm_num
  have hval := onlineValue_le_cost (G := Unit) (m := vLipCounterModel) (lam := 10)
    (by norm_num) hP0_nn cHold
  have hstage_one : ∀ t ∈ Set.Icc 0 cHold.horizon,
      onlineStageCost vLipCounterModel 10 (cHold.z t) (cHold.tissueState vLipCounterP0 t)
        (cHold.g t) = 1 := fun t ht => by
    rw [onlineStageCost_apply, etj_runningPenalty_val]
    have hsum : (∑ i : Fin vLipCounterModel.n,
        vLipCounterModel.phi i (vLipCounterModel.normOversat i (cHold.z t)
          (cHold.tissueState vLipCounterP0 t i))) =
        vLipCounterModel.normOversat 0 (cHold.z t) (cHold.tissueState vLipCounterP0 t 0) :=
      Fin.sum_univ_one _
    rw [hsum, etj_normOversat_val, vLipCounter_tissueState]
    have hexp_le : Real.exp (-Real.log 2 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.log_pos one_lt_two, ht.1])
    have hceil : 4 ≤ vLipCounterModel.ceiling 0 (cHold.z t) := by
      have hz_nn := (cHold.hz_range t ht).1
      change (4 : ℝ) ≤ 3 + 1 * (1 + 1 * cHold.z t); linarith
    have hceil_pos : 0 < vLipCounterModel.ceiling 0 (cHold.z t) := by linarith
    have hnp : (Real.exp (-Real.log 2 * t) * 4 - vLipCounterModel.ceiling 0 (cHold.z t)) /
        vLipCounterModel.ceiling 0 (cHold.z t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.exp_pos (-Real.log 2 * t)]) hceil_pos.le
    rw [max_eq_left hnp]; ring
  have hint_eq : ∫ t in (0 : ℝ)..cHold.horizon,
      onlineStageCost vLipCounterModel 10 (cHold.z t) (cHold.tissueState vLipCounterP0 t)
        (cHold.g t) = 2 := by
    have hcon : ∫ t in (0 : ℝ)..cHold.horizon,
        onlineStageCost vLipCounterModel 10 (cHold.z t) (cHold.tissueState vLipCounterP0 t)
          (cHold.g t) = ∫ _t in (0 : ℝ)..cHold.horizon, (1 : ℝ) :=
      intervalIntegral.integral_congr fun t ht =>
        hstage_one t (Set.uIcc_of_le cHold.hhorizon ▸ ht)
    rw [hcon, intervalIntegral.integral_const, smul_eq_mul, sub_zero, hc_hor]; ring
  have hpsi_eq : vLipCounterModel.psi (cHold.tissueState vLipCounterP0 cHold.horizon) = 0 := by
    have hts := vLipCounter_tissueState cHold cHold.horizon
    rw [hc_hor] at hts
    have hexp2 : Real.exp (-Real.log 2 * 2) * 4 = 1 := by
      rw [show -Real.log 2 * 2 = -Real.log 4 by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]; norm_num; ring,
        Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      norm_num
    change max 0 (cHold.tissueState vLipCounterP0 cHold.horizon 0 - 1) = 0
    rw [hc_hor, hts, hexp2]; norm_num
  rw [OnlineControl.cost_apply, hint_eq, hpsi_eq] at hval
  change onlineValue vLipCounterModel 10 1 vLipCounterP0 ≤ 2
  linarith

/-- For every depth `z ∈ [0, z_exit)` strictly below `z_exit = 1`, forced terminal ascent yields
`10 ≤ V_10(z, P₀)` (`thm:Vlip` erratum). -/
theorem onlineValue_vLipCounter_below_zExit_ge {z : ℝ}
    (hz : z ∈ Set.Ico 0 vLipCounterModel.zExit) :
    10 ≤ onlineValue vLipCounterModel 10 z vLipCounterP0 := by
  obtain ⟨c0, _⟩ := exists_noHold_onlineControl vLipCounterModel
    (z0 := z) ⟨hz.1, hz.2.le.trans vLipCounterModel.hzExit_le⟩
  rw [onlineValue_def]
  refine le_csInf ⟨_, c0, rfl⟩ ?_
  rintro _ ⟨c, rfl⟩
  obtain ⟨hc_T, _⟩ := onlineControl_below_zExit_affine hz.1 hz.2 c
  have hT_lt : c.horizon < 1 := by
    rw [hc_T]; change z / 1 < 1; have : z < 1 := hz.2; linarith
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..c.horizon,
      onlineStageCost vLipCounterModel 10 (c.z t) (c.tissueState vLipCounterP0 t) (c.g t) :=
    intervalIntegral.integral_nonneg c.hhorizon fun _ _ =>
      onlineStageCost_nonneg vLipCounterModel (by norm_num) _ _ _
  have hexp_gt : 2 < c.tissueState vLipCounterP0 c.horizon 0 := by
    rw [vLipCounter_tissueState]
    have hlt_exp : Real.exp (-Real.log 2) < Real.exp (-Real.log 2 * c.horizon) :=
      Real.exp_lt_exp.mpr (by nlinarith [Real.log_pos one_lt_two, hT_lt])
    have he2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
    linarith
  have hpsi_ge : 1 ≤ vLipCounterModel.psi (c.tissueState vLipCounterP0 c.horizon) := by
    change 1 ≤ max 0 (c.tissueState vLipCounterP0 c.horizon 0 - 1)
    exact (by linarith : (1 : ℝ) ≤ c.tissueState vLipCounterP0 c.horizon 0 - 1).trans
      (le_max_right _ _)
  rw [OnlineControl.cost_apply]
  linarith

/-- Discontinuity of `z ↦ V_10(z, P₀)` at `z = z_exit` on `vLipCounterModel`, even though the
unique gas `()` is globally feasible with positive perturbation margin (`thm:Vlip` erratum). -/
theorem not_continuousAt_vLipCounter_zExit :
    (∀ z ∈ Set.Icc (-1 / 4) (vLipCounterModel.zMax + 1 / 2),
      vLipCounterModel.IsFeasibleGas z ()) ∧
    ¬ ContinuousAt (fun z => onlineValue vLipCounterModel 10 z vLipCounterP0)
      vLipCounterModel.zExit := by
  refine ⟨fun z hz => vLipCounter_feas z ⟨hz.1, by have h2 : z ≤ 2 + 1 / 2 := hz.2; linarith⟩,
    fun hc => ?_⟩
  let zSeq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hz_mem : ∀ k, zSeq k ∈ Set.Ico 0 vLipCounterModel.zExit := fun k => by
    change 0 ≤ 1 - 1 / ((k : ℝ) + 2) ∧ 1 - 1 / ((k : ℝ) + 2) < 1
    have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hle1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 :=
      div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by linarith, by linarith⟩
  have hz_tend : Tendsto zSeq atTop (𝓝 vLipCounterModel.zExit) := by
    change Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1)
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hge10 : 10 ≤ onlineValue vLipCounterModel 10 vLipCounterModel.zExit vLipCounterP0 :=
    ge_of_tendsto (hc.tendsto.comp hz_tend)
      (Eventually.of_forall fun k => onlineValue_vLipCounter_below_zExit_ge (hz_mem k))
  linarith [onlineValue_vLipCounter_at_zExit_lt]

/-- Direct negation of unqualified `LocallyLipschitzOn` on the compact box
`[0, Z_max] × [0, 4]^1` for `vLipCounterModel`, despite compact domain and uniform `1/4`
depth-perturbation gas feasibility margin (`thm:Vlip` erratum). -/
theorem not_locallyLipschitzOn_vLipCounter :
    IsCompact (Set.Icc (0 : ℝ) vLipCounterModel.zMax ×ˢ
      ODE.boxCube (Fin vLipCounterModel.n) 0 4) ∧
    (∀ z ∈ Set.Icc (-1 / 4) (vLipCounterModel.zMax + 1 / 2),
      vLipCounterModel.IsFeasibleGas z ()) ∧
    ¬ LocallyLipschitzOn
      (Set.Icc (0 : ℝ) vLipCounterModel.zMax ×ˢ ODE.boxCube (Fin vLipCounterModel.n) 0 4)
      (fun x : ℝ × EuclideanSpace ℝ (Fin vLipCounterModel.n) =>
        onlineValue vLipCounterModel 10 x.1 x.2) := by
  have hbox_c : IsCompact (ODE.boxCube (Fin vLipCounterModel.n) 0 4) := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4).of_isClosed_subset
      (ODE.isClosed_boxCube (Fin 1) 0 4) fun P hP => ?_
    have hm := ODE.mem_boxCube_iff.mp hP 0
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg P) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    nlinarith [hm.1, hm.2]
  refine ⟨isCompact_Icc.prod hbox_c, not_continuousAt_vLipCounter_zExit.1, fun hlip => ?_⟩
  have hcont := hlip.continuousOn
  let x₀ : ℝ × EuclideanSpace ℝ (Fin vLipCounterModel.n) := (vLipCounterModel.zExit, vLipCounterP0)
  have hx₀_nhds : Set.Icc (0 : ℝ) vLipCounterModel.zMax ∈ 𝓝 vLipCounterModel.zExit :=
    Icc_mem_nhds zero_lt_one (by change (1 : ℝ) < 2; norm_num)
  have hP0_mem : vLipCounterP0 ∈ ODE.boxCube (Fin vLipCounterModel.n) 0 4 :=
    ODE.mem_boxCube_iff.mpr fun _ => ⟨by change (0 : ℝ) ≤ 4; norm_num, le_rfl⟩
  have hcw : ContinuousWithinAt (fun z => onlineValue vLipCounterModel 10 z vLipCounterP0)
      (Set.Icc 0 vLipCounterModel.zMax) vLipCounterModel.zExit :=
    (hcont x₀ ⟨⟨zero_le_one, by change (1 : ℝ) ≤ 2; norm_num⟩, hP0_mem⟩).comp
      (f := fun z : ℝ => (z, vLipCounterP0))
      (continuous_id.continuousWithinAt.prodMk_nhds continuousWithinAt_const)
      fun z hz => ⟨hz, hP0_mem⟩
  exact not_continuousAt_vLipCounter_zExit.2 (hcw.continuousAt hx₀_nhds)

end

end Papers.arxiv_2510_17551

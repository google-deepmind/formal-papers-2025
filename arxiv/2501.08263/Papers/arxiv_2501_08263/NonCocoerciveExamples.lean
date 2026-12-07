module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08263.AssumptionComparisons
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Non-Cocoercive Separation Examples (Appendix D.2)

Formalizes the two-player and cyclic `n`-player (`n ≥ 3`) non-cocoercive, non-monotone,
non-Lipschitz counterexamples from Appendix D.2 of Yoon–Choudhury–Loizou (`arXiv:2501.08263v2`,
`1_arxiv.tex:1546-1612`), proving that they nonetheless satisfy all standing assumptions `(CVX)`,
`(SM)`, `(QSM)`, and `(SCO)` of Theorems 1–3.
-/

public section

open scoped InnerProductSpace NNReal
open PaperLib.Optimization.FirstOrder

namespace Papers.arxiv_2501_08263

section NonCocoerciveExamples

private lemma piLp_norm_sq_eq_sum {ι : Type*} {E : ι → Type*} [Fintype ι]
    [∀ i, SeminormedAddCommGroup (E i)] (x : PiLp 2 E) : ‖x‖ ^ 2 = ∑ i : ι, ‖x.ofLp i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 E x

private lemma piLp_inner_eq_sum {ι : Type*} {E : ι → Type*} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] (x y : PiLp 2 E) :
    ⟪x, y⟫_ℝ = ∑ i : ι, ⟪x.ofLp i, y.ofLp i⟫_ℝ := by
  simpa [RCLike.inner_apply, mul_comm] using PiLp.inner_apply (𝕜 := ℝ) x y

private lemma norm_ofLp_le {ι : Type*} {E : ι → Type*} [Fintype ι]
    [∀ i, SeminormedAddCommGroup (E i)] (x : PiLp 2 E) (i : ι) : ‖x.ofLp i‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| piLp_norm_sq_eq_sum x ▸
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ i)

private lemma hasGradientAt_half_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (a : ℝ) (c x : H) :
    HasGradientAt (fun y : H ↦ (a / 2) * ‖y - c‖ ^ 2) (a • (x - c)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr <| (((hasFDerivAt_id x).sub_const c).norm_sq.const_mul
    (a / 2)).congr_fderiv (by ext v; simp; ring)

/-! ### (G) Non-Cocoercive, Non-Monotone, Non-Lipschitz Examples (`1_arxiv.tex:1546-1612`) -/

/-- Oscillatory curvature profile `φ(t) = μ + (ℓ - μ) sin² t` (`1_arxiv.tex:1556`). -/
@[expose] noncomputable def phi (μ ℓ t : ℝ) : ℝ := μ + (ℓ - μ) * Real.sin t ^ 2

/-- Definitional formula for `phi`. -/
theorem phi_def (μ ℓ t : ℝ) : phi μ ℓ t = μ + (ℓ - μ) * Real.sin t ^ 2 := rfl

/-- Lower bound `μ ≤ phi μ ℓ t` for `μ ≤ ℓ` (`1_arxiv.tex:1561`). -/
theorem phi_ge {μ ℓ : ℝ} (hμℓ : μ ≤ ℓ) (t : ℝ) : μ ≤ phi μ ℓ t := by
  rw [phi_def]; linarith [mul_nonneg (sub_nonneg.mpr hμℓ) (sq_nonneg (Real.sin t))]

/-- Upper bound `phi μ ℓ t ≤ ℓ` for `μ ≤ ℓ` (`1_arxiv.tex:1561`). -/
theorem phi_le {μ ℓ : ℝ} (hμℓ : μ ≤ ℓ) (t : ℝ) : phi μ ℓ t ≤ ℓ := by
  rw [phi_def]; linarith [mul_le_mul_of_nonneg_left (Real.sin_sq_le_one t) (sub_nonneg.mpr hμℓ)]

/-- Strict positivity `0 < phi μ ℓ t` for `0 < μ ≤ ℓ`. -/
theorem phi_pos {μ ℓ : ℝ} (hμ : 0 < μ) (hμℓ : μ ≤ ℓ) (t : ℝ) : 0 < phi μ ℓ t :=
  lt_of_lt_of_le hμ (phi_ge hμℓ t)

/-- Evaluation of `phi` at `0`. -/
@[simp] theorem phi_zero (μ ℓ : ℝ) : phi μ ℓ 0 = μ := by simp [phi_def]

/-- Evaluation of `phi` at `π / 2`. -/
@[simp] theorem phi_pi_div_two (μ ℓ : ℝ) : phi μ ℓ (Real.pi / 2) = ℓ := by simp [phi_def]

/-- Cyclic successor `(i + 1) mod n` on `Fin n` for `0 < n`. -/
@[expose] def nextPlayer {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

/-- Definitional formula for `nextPlayer`. -/
theorem nextPlayer_def {n : ℕ} (hn : 0 < n) (i : Fin n) :
    nextPlayer hn i = ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ := rfl

/-- When `2 ≤ n`, `nextPlayer hn i ≠ i`. -/
theorem nextPlayer_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : nextPlayer (by omega : 0 < n) i ≠ i := by
  intro h; have hv := congr_arg Fin.val h; dsimp only [nextPlayer] at hv
  rcases Nat.lt_or_ge (i.1 + 1) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.1 + 1 = n by omega, Nat.mod_self] at hv; omega

private noncomputable def nonCocoerciveCycleGame (n : ℕ) (hn : 2 ≤ n) (μ ℓ : ℝ) :
    MpFLGame (Fin n) (fun _ ↦ ℝ) where
  f i x := (x.ofLp i) ^ 2 / 2 * phi μ ℓ (x.ofLp (nextPlayer (by omega) i))
  grad i x := x.ofLp i * phi μ ℓ (x.ofLp (nextPlayer (by omega) i))

private lemma cycle_slice_hasGradientAt (n : ℕ) (hn : 2 ≤ n) (μ ℓ : ℝ) (i : Fin n)
    (x : PiLp 2 fun _ : Fin n ↦ ℝ) (y : ℝ) :
    HasGradientAt (fun z ↦ (nonCocoerciveCycleGame n hn μ ℓ).f i (updatePlayer x i z))
      ((nonCocoerciveCycleGame n hn μ ℓ).grad i (updatePlayer x i y)) y := by
  have hne := nextPlayer_ne hn i
  rw [show (nonCocoerciveCycleGame n hn μ ℓ).grad i (updatePlayer x i y) =
      phi μ ℓ (x.ofLp (nextPlayer (by omega) i)) • (y - 0) by
    simp [nonCocoerciveCycleGame, hne, smul_eq_mul, mul_comm]]
  exact (hasGradientAt_half_norm_sq_sub _ 0 y).congr_of_eventuallyEq
    (.of_forall fun z ↦ by simp [nonCocoerciveCycleGame, hne, Real.norm_eq_abs, sq_abs]; ring)

private lemma cycle_props (n : ℕ) (hn : 2 ≤ n) {μ ℓ : ℝ} (hμ : 0 < μ) (hμℓ : μ < ℓ) :
    HasCVX (nonCocoerciveCycleGame n hn μ ℓ) ∧ HasSM (nonCocoerciveCycleGame n hn μ ℓ) (fun _ ↦ ℓ) ∧
    IsUniqueEquilibrium (nonCocoerciveCycleGame n hn μ ℓ).f 0 ∧
    HasQSM (nonCocoerciveCycleGame n hn μ ℓ) 0 μ ∧
    HasSCO (nonCocoerciveCycleGame n hn μ ℓ) 0 ℓ := by
  have hℓ : 0 < ℓ := hμ.trans hμℓ
  have hcvx : HasCVX (nonCocoerciveCycleGame n hn μ ℓ) :=
    slice_cvx (cycle_slice_hasGradientAt n hn μ ℓ) fun i x y z ↦ by
      simp only [nonCocoerciveCycleGame, updatePlayer_self,
        updatePlayer_of_ne x (nextPlayer_ne hn i), Real.inner_apply]
      nlinarith [sq_nonneg (z - y), (phi_pos hμ hμℓ.le (x.ofLp (nextPlayer (by omega) i))).le]
  have hsm : HasSM (nonCocoerciveCycleGame n hn μ ℓ) (fun _ ↦ ℓ) :=
    slice_sm (fun _ ↦ hℓ.le) (cycle_slice_hasGradientAt n hn μ ℓ) fun i x y z ↦ by
      simp only [nonCocoerciveCycleGame, updatePlayer_self,
        updatePlayer_of_ne x (nextPlayer_ne hn i), ← sub_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (phi_pos hμ hμℓ.le _)]
      exact (mul_le_mul_of_nonneg_left (phi_le hμℓ.le _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have h0 : jointGrad (nonCocoerciveCycleGame n hn μ ℓ) 0 = 0 := by
    ext i; simp [nonCocoerciveCycleGame]
  have huniq : IsUniqueEquilibrium (nonCocoerciveCycleGame n hn μ ℓ).f 0 :=
    ⟨(isEquilibrium_iff_jointGrad_eq_zero hcvx 0).mpr h0, fun x hx ↦ by
      ext i; have hi := congr_arg (fun v : PiLp 2 fun _ : Fin n ↦ ℝ ↦ v.ofLp i)
        ((isEquilibrium_iff_jointGrad_eq_zero hcvx x).mp hx)
      simp only [WithLp.ofLp_zero, Pi.zero_apply, jointGrad_apply, nonCocoerciveCycleGame] at hi
      exact (mul_eq_zero.mp hi).resolve_right (phi_pos hμ hμℓ.le _).ne'⟩
  refine ⟨hcvx, hsm, huniq, ⟨huniq, h0, hμ, fun x ↦ ?_⟩, ⟨hℓ, fun x ↦ ?_⟩⟩
  · rw [sub_zero, piLp_inner_eq_sum, piLp_norm_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [jointGrad_apply, nonCocoerciveCycleGame, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp i), phi_ge hμℓ.le (x.ofLp (nextPlayer (by omega) i))]
  · rw [one_div, inv_mul_le_iff₀ hℓ, sub_zero, piLp_norm_sq_eq_sum, piLp_inner_eq_sum,
      Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [jointGrad_apply, nonCocoerciveCycleGame, Real.norm_eq_abs, sq_abs, Real.inner_apply]
    nlinarith [mul_nonneg (sq_nonneg (x.ofLp i)) (mul_nonneg
      (phi_pos hμ hμℓ.le (x.ofLp (nextPlayer (by omega) i))).le
      (sub_nonneg.mpr (phi_le hμℓ.le (x.ofLp (nextPlayer (by omega) i)))))]

private lemma cycle_not_lipschitzWith (n : ℕ) (hn : 2 ≤ n) {μ ℓ : ℝ} (hμℓ : μ < ℓ) (M : ℝ≥0) :
    ¬ LipschitzWith M (jointGrad (nonCocoerciveCycleGame n hn μ ℓ)) := by
  intro hlip; let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hn0 : nextPlayer (by omega) i0 = i1 := by
    simp [nextPlayer, i0, i1, Nat.mod_eq_of_lt (by omega : 1 < n)]
  let u := ((M : ℝ) * (Real.pi / 2) + 1) / (ℓ - μ)
  let x : PiLp 2 fun _ : Fin n ↦ ℝ := WithLp.toLp 2 fun i ↦ if i = i0 then u else 0
  let y : PiLp 2 fun _ : Fin n ↦ ℝ :=
    WithLp.toLp 2 fun i ↦ if i = i0 then u else if i = i1 then Real.pi / 2 else 0
  let dF := jointGrad (nonCocoerciveCycleGame n hn μ ℓ) y -
    jointGrad (nonCocoerciveCycleGame n hn μ ℓ) x
  have hcoord : u * (ℓ - μ) ≤ ‖dF‖ := (le_abs_self _).trans <| by
    have h0 := norm_ofLp_le dF i0
    rwa [show dF.ofLp i0 = u * (ℓ - μ) by
      simp [dF, nonCocoerciveCycleGame, x, y, hn0, hi01.symm]; ring, Real.norm_eq_abs] at h0
  have hxy : ‖y - x‖ = Real.pi / 2 := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [piLp_norm_sq_eq_sum, Finset.sum_eq_single i1 (fun i _ hi ↦ by
      by_cases h0 : i = i0 <;> simp [x, y, h0, hi]) (by simp)]; simp [x, y, hi01.symm]
  have hdist : ‖dF‖ ≤ (M : ℝ) * (Real.pi / 2) :=
    hxy ▸ by simpa [dF, dist_eq_norm] using hlip.dist_le_mul y x
  linarith [div_mul_cancel₀ ((M : ℝ) * (Real.pi / 2) + 1) (sub_ne_zero.mpr hμℓ.ne')]

private lemma cycle_not_isMonotoneOperator (n : ℕ) (hn : 2 ≤ n) {μ ℓ : ℝ} (hμℓ : μ < ℓ) :
    ¬ IsMonotoneOperator (jointGrad (nonCocoerciveCycleGame n hn μ ℓ)) := by
  intro hmono; let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hn0 : nextPlayer (by omega) i0 = i1 := by
    simp [nextPlayer, i0, i1, Nat.mod_eq_of_lt (by omega : 1 < n)]
  let u := (μ + (Real.pi / 2) ^ 2 * ℓ + 1) / (ℓ - μ)
  let x : PiLp 2 fun _ : Fin n ↦ ℝ := WithLp.toLp 2 fun i ↦ if i = i0 then u + 1 else 0
  let y : PiLp 2 fun _ : Fin n ↦ ℝ :=
    WithLp.toLp 2 fun i ↦ if i = i0 then u else if i = i1 then Real.pi / 2 else 0
  have hge := hmono x y
  rw [piLp_inner_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
    Finset.sum_eq_zero fun i hi ↦ by simp [x, y, Finset.ne_of_mem_erase
      (Finset.mem_of_mem_erase hi), Finset.ne_of_mem_erase hi], add_zero] at hge
  have hphi := phi_le hμℓ.le (y.ofLp (nextPlayer (by omega) i1))
  simp only [WithLp.ofLp_sub, Pi.sub_apply, jointGrad_apply, nonCocoerciveCycleGame,
    Real.inner_apply, x, y, hn0, hi01.symm, ↓reduceIte, phi_zero, phi_pi_div_two,
    zero_mul, zero_sub, add_sub_cancel_left, mul_one, neg_mul] at hge
  nlinarith [sq_nonneg (Real.pi / 2),
    mul_div_cancel₀ (μ + (Real.pi / 2) ^ 2 * ℓ + 1) (sub_ne_zero.mpr hμℓ.ne')]

/-- Two-player separation game (`1_arxiv.tex:1551-1552`):
`f₀(u, v) = (u² / 2) φ(v)` and `f₁(u, v) = (v² / 2) φ(u)`. -/
@[expose] noncomputable def nonCocoerciveTwoPlayerGame (μ ℓ : ℝ) :
    MpFLGame (Fin 2) (fun _ ↦ ℝ) where
  f i x := if i = 0 then (x.ofLp 0) ^ 2 / 2 * phi μ ℓ (x.ofLp 1)
    else (x.ofLp 1) ^ 2 / 2 * phi μ ℓ (x.ofLp 0)
  grad i x := if i = 0 then x.ofLp 0 * phi μ ℓ (x.ofLp 1) else x.ofLp 1 * phi μ ℓ (x.ofLp 0)

/-- Objective evaluation for player 0 in `nonCocoerciveTwoPlayerGame`. -/
@[simp] theorem nonCocoerciveTwoPlayerGame_f_zero (μ ℓ : ℝ) (x : PiLp 2 fun _ : Fin 2 ↦ ℝ) :
    (nonCocoerciveTwoPlayerGame μ ℓ).f 0 x = (x.ofLp 0) ^ 2 / 2 * phi μ ℓ (x.ofLp 1) := rfl

/-- Objective evaluation for player 1 in `nonCocoerciveTwoPlayerGame`. -/
@[simp] theorem nonCocoerciveTwoPlayerGame_f_one (μ ℓ : ℝ) (x : PiLp 2 fun _ : Fin 2 ↦ ℝ) :
    (nonCocoerciveTwoPlayerGame μ ℓ).f 1 x = (x.ofLp 1) ^ 2 / 2 * phi μ ℓ (x.ofLp 0) := rfl

/-- Gradient evaluation for player 0 in `nonCocoerciveTwoPlayerGame`. -/
@[simp] theorem nonCocoerciveTwoPlayerGame_grad_zero (μ ℓ : ℝ) (x : PiLp 2 fun _ : Fin 2 ↦ ℝ) :
    (nonCocoerciveTwoPlayerGame μ ℓ).grad 0 x = x.ofLp 0 * phi μ ℓ (x.ofLp 1) := rfl

/-- Gradient evaluation for player 1 in `nonCocoerciveTwoPlayerGame`. -/
@[simp] theorem nonCocoerciveTwoPlayerGame_grad_one (μ ℓ : ℝ) (x : PiLp 2 fun _ : Fin 2 ↦ ℝ) :
    (nonCocoerciveTwoPlayerGame μ ℓ).grad 1 x = x.ofLp 1 * phi μ ℓ (x.ofLp 0) := rfl

private lemma twoPlayer_eq_cycle (μ ℓ : ℝ) :
    nonCocoerciveTwoPlayerGame μ ℓ = nonCocoerciveCycleGame 2 le_rfl μ ℓ := by
  simp only [nonCocoerciveTwoPlayerGame, nonCocoerciveCycleGame, MpFLGame.mk.injEq]
  constructor <;> funext i x <;> fin_cases i <;> rfl

/-- `nonCocoerciveTwoPlayerGame μ ℓ` satisfies `(CVX)` for `0 < μ < ℓ` (`1_arxiv.tex:1564`). -/
theorem hasCVX_nonCocoerciveTwoPlayerGame {μ ℓ : ℝ} (hμ : 0 < μ) (hμℓ : μ < ℓ) :
    HasCVX (nonCocoerciveTwoPlayerGame μ ℓ) :=
  twoPlayer_eq_cycle μ ℓ ▸ (cycle_props 2 le_rfl hμ hμℓ).1

/-- `nonCocoerciveTwoPlayerGame μ ℓ` satisfies `(SM)` with `L₀ = L₁ = ℓ` (`1_arxiv.tex:1574`). -/
theorem hasSM_nonCocoerciveTwoPlayerGame {μ ℓ : ℝ} (hμ : 0 < μ) (hμℓ : μ < ℓ) :
    HasSM (nonCocoerciveTwoPlayerGame μ ℓ) (fun _ ↦ ℓ) :=
  twoPlayer_eq_cycle μ ℓ ▸ (cycle_props 2 le_rfl hμ hμℓ).2.1

/-- `0` is the unique equilibrium of `nonCocoerciveTwoPlayerGame μ ℓ` (`1_arxiv.tex:1569`). -/
theorem isUniqueEquilibrium_nonCocoerciveTwoPlayerGame {μ ℓ : ℝ} (hμ : 0 < μ) (hμℓ : μ < ℓ) :
    IsUniqueEquilibrium (nonCocoerciveTwoPlayerGame μ ℓ).f 0 :=
  twoPlayer_eq_cycle μ ℓ ▸ (cycle_props 2 le_rfl hμ hμℓ).2.2.1

/-- `nonCocoerciveTwoPlayerGame μ ℓ` satisfies `(QSM)` at `0` with `μ` (`1_arxiv.tex:1579`). -/
theorem hasQSM_nonCocoerciveTwoPlayerGame {μ ℓ : ℝ} (hμ : 0 < μ) (hμℓ : μ < ℓ) :
    HasQSM (nonCocoerciveTwoPlayerGame μ ℓ) 0 μ :=
  twoPlayer_eq_cycle μ ℓ ▸ (cycle_props 2 le_rfl hμ hμℓ).2.2.2.1

/-- `nonCocoerciveTwoPlayerGame μ ℓ` satisfies `(SCO)` at `0` with `ℓ` (`1_arxiv.tex:1584`). -/
theorem hasSCO_nonCocoerciveTwoPlayerGame {μ ℓ : ℝ} (hμ : 0 < μ) (hμℓ : μ < ℓ) :
    HasSCO (nonCocoerciveTwoPlayerGame μ ℓ) 0 ℓ :=
  twoPlayer_eq_cycle μ ℓ ▸ (cycle_props 2 le_rfl hμ hμℓ).2.2.2.2

/-- `jointGrad (nonCocoerciveTwoPlayerGame μ ℓ)` is not Lipschitz (`1_arxiv.tex:1587-1591`). -/
theorem not_lipschitzWith_nonCocoerciveTwoPlayerGame {μ ℓ : ℝ} (hμℓ : μ < ℓ) (M : ℝ≥0) :
    ¬ LipschitzWith M (jointGrad (nonCocoerciveTwoPlayerGame μ ℓ)) :=
  twoPlayer_eq_cycle μ ℓ ▸ cycle_not_lipschitzWith 2 le_rfl hμℓ M

/-- `jointGrad (nonCocoerciveTwoPlayerGame μ ℓ)` is not monotone (`1_arxiv.tex:1592-1608`). -/
theorem not_isMonotoneOperator_nonCocoerciveTwoPlayerGame {μ ℓ : ℝ} (hμℓ : μ < ℓ) :
    ¬ IsMonotoneOperator (jointGrad (nonCocoerciveTwoPlayerGame μ ℓ)) :=
  twoPlayer_eq_cycle μ ℓ ▸ cycle_not_isMonotoneOperator 2 le_rfl hμℓ

/-- `jointGrad (nonCocoerciveTwoPlayerGame μ ℓ)` is not `c`-cocoercive (`1_arxiv.tex:1586`). -/
theorem not_isCocoercive_nonCocoerciveTwoPlayerGame {μ ℓ : ℝ} (hμℓ : μ < ℓ)
    {c : ℝ} (hc : 0 ≤ c) : ¬ IsCocoercive c (jointGrad (nonCocoerciveTwoPlayerGame μ ℓ)) :=
  fun hcoco ↦ not_isMonotoneOperator_nonCocoerciveTwoPlayerGame hμℓ (hcoco.isMonotoneOperator hc)

/-- Cyclic `n`-player non-cocoercive separation game (`1_arxiv.tex:1610-1612`):
`fᵢ(x) = ((xⁱ)² / 2) φ(x^{i + 1 mod n})` for `n ≥ 3`. -/
@[expose] noncomputable def nonCocoerciveNPlayerGame (n : ℕ) (hn : 3 ≤ n) (μ ℓ : ℝ) :
    MpFLGame (Fin n) (fun _ ↦ ℝ) where
  f i x := (x.ofLp i) ^ 2 / 2 * phi μ ℓ (x.ofLp (nextPlayer (by omega) i))
  grad i x := x.ofLp i * phi μ ℓ (x.ofLp (nextPlayer (by omega) i))

/-- Objective evaluation for `nonCocoerciveNPlayerGame`. -/
@[simp] theorem nonCocoerciveNPlayerGame_f_apply (n : ℕ) (hn : 3 ≤ n) (μ ℓ : ℝ) (i : Fin n)
    (x : PiLp 2 fun _ : Fin n ↦ ℝ) : (nonCocoerciveNPlayerGame n hn μ ℓ).f i x =
      (x.ofLp i) ^ 2 / 2 * phi μ ℓ (x.ofLp (nextPlayer (by omega) i)) := rfl

/-- Gradient evaluation for `nonCocoerciveNPlayerGame`. -/
@[simp] theorem nonCocoerciveNPlayerGame_grad_apply (n : ℕ) (hn : 3 ≤ n) (μ ℓ : ℝ) (i : Fin n)
    (x : PiLp 2 fun _ : Fin n ↦ ℝ) : (nonCocoerciveNPlayerGame n hn μ ℓ).grad i x =
      x.ofLp i * phi μ ℓ (x.ofLp (nextPlayer (by omega) i)) := rfl

private lemma nPlayer_eq_cycle (n : ℕ) (hn : 3 ≤ n) (μ ℓ : ℝ) :
    nonCocoerciveNPlayerGame n hn μ ℓ = nonCocoerciveCycleGame n (by omega) μ ℓ := rfl

/-- `nonCocoerciveNPlayerGame n hn μ ℓ` satisfies `(CVX)` for `0 < μ < ℓ`. -/
theorem hasCVX_nonCocoerciveNPlayerGame (n : ℕ) (hn : 3 ≤ n) {μ ℓ : ℝ} (hμ : 0 < μ)
    (hμℓ : μ < ℓ) : HasCVX (nonCocoerciveNPlayerGame n hn μ ℓ) :=
  nPlayer_eq_cycle n hn μ ℓ ▸ (cycle_props n (by omega) hμ hμℓ).1

/-- `nonCocoerciveNPlayerGame n hn μ ℓ` satisfies `(SM)` with `Lᵢ = ℓ`. -/
theorem hasSM_nonCocoerciveNPlayerGame (n : ℕ) (hn : 3 ≤ n) {μ ℓ : ℝ} (hμ : 0 < μ)
    (hμℓ : μ < ℓ) : HasSM (nonCocoerciveNPlayerGame n hn μ ℓ) (fun _ ↦ ℓ) :=
  nPlayer_eq_cycle n hn μ ℓ ▸ (cycle_props n (by omega) hμ hμℓ).2.1

/-- `0` is the unique equilibrium of `nonCocoerciveNPlayerGame n hn μ ℓ`. -/
theorem isUniqueEquilibrium_nonCocoerciveNPlayerGame (n : ℕ) (hn : 3 ≤ n) {μ ℓ : ℝ}
    (hμ : 0 < μ) (hμℓ : μ < ℓ) : IsUniqueEquilibrium (nonCocoerciveNPlayerGame n hn μ ℓ).f 0 :=
  nPlayer_eq_cycle n hn μ ℓ ▸ (cycle_props n (by omega) hμ hμℓ).2.2.1

/-- `nonCocoerciveNPlayerGame n hn μ ℓ` satisfies `(QSM)` at `0` with `μ`. -/
theorem hasQSM_nonCocoerciveNPlayerGame (n : ℕ) (hn : 3 ≤ n) {μ ℓ : ℝ} (hμ : 0 < μ)
    (hμℓ : μ < ℓ) : HasQSM (nonCocoerciveNPlayerGame n hn μ ℓ) 0 μ :=
  nPlayer_eq_cycle n hn μ ℓ ▸ (cycle_props n (by omega) hμ hμℓ).2.2.2.1

/-- `nonCocoerciveNPlayerGame n hn μ ℓ` satisfies `(SCO)` at `0` with `ℓ`. -/
theorem hasSCO_nonCocoerciveNPlayerGame (n : ℕ) (hn : 3 ≤ n) {μ ℓ : ℝ} (hμ : 0 < μ)
    (hμℓ : μ < ℓ) : HasSCO (nonCocoerciveNPlayerGame n hn μ ℓ) 0 ℓ :=
  nPlayer_eq_cycle n hn μ ℓ ▸ (cycle_props n (by omega) hμ hμℓ).2.2.2.2

/-- `jointGrad (nonCocoerciveNPlayerGame n hn μ ℓ)` is not Lipschitz. -/
theorem not_lipschitzWith_nonCocoerciveNPlayerGame (n : ℕ) (hn : 3 ≤ n) {μ ℓ : ℝ}
    (hμℓ : μ < ℓ) (M : ℝ≥0) : ¬ LipschitzWith M (jointGrad (nonCocoerciveNPlayerGame n hn μ ℓ)) :=
  nPlayer_eq_cycle n hn μ ℓ ▸ cycle_not_lipschitzWith n (by omega) hμℓ M

/-- `jointGrad (nonCocoerciveNPlayerGame n hn μ ℓ)` is not monotone. -/
theorem not_isMonotoneOperator_nonCocoerciveNPlayerGame (n : ℕ) (hn : 3 ≤ n) {μ ℓ : ℝ}
    (hμℓ : μ < ℓ) : ¬ IsMonotoneOperator (jointGrad (nonCocoerciveNPlayerGame n hn μ ℓ)) :=
  nPlayer_eq_cycle n hn μ ℓ ▸ cycle_not_isMonotoneOperator n (by omega) hμℓ

/-- `jointGrad (nonCocoerciveNPlayerGame n hn μ ℓ)` is not `c`-cocoercive for any `c ≥ 0`. -/
theorem not_isCocoercive_nonCocoerciveNPlayerGame (n : ℕ) (hn : 3 ≤ n) {μ ℓ : ℝ}
    (hμℓ : μ < ℓ) {c : ℝ} (hc : 0 ≤ c) :
    ¬ IsCocoercive c (jointGrad (nonCocoerciveNPlayerGame n hn μ ℓ)) :=
  fun hcoco ↦ not_isMonotoneOperator_nonCocoerciveNPlayerGame n hn hμℓ (hcoco.isMonotoneOperator hc)

end NonCocoerciveExamples

end Papers.arxiv_2501_08263

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hélène Hivert and Tino Laidin,
   "Numerical analysis of the large deviation regime of a kinetic equation with a nonlocal
   Hamilton-Jacobi limit", arXiv:2509.10323 (v1), https://arxiv.org/abs/2509.10323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.KineticHopfLax
import Papers.arxiv_2509_10323.Schemes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous Velocity-Jump Paths, Kinetic Hopf–Lax Formula, and Action Reduction

Formalizes 1D trajectory profiles, dynamic programming, and the repaired three-stage action
reduction on canonical `PDE.KineticVelocityPath ℝ T`, `PDE.kineticAction`, and `PDE.kineticHopfLax`
from `PaperLib.Analysis.PDE.KineticHopfLax` (`arXiv:2509.10323v1`, Sections 4.2 and 5.1).

## Source correspondence

- Definitions 4.7–4.8,
  Equation (4.4): `PDE.KineticVelocityPath`, `PDE.kineticAction`, `PDE.kineticHopfLax`,
  `pathPos`, `pathVelProfile`, `pathPos_eq_startPos_add_intervalIntegral`,
  `continuousWithinAt_pathVelProfile`, `kineticHopfLax1D_dpp`.
- Proposition 5.1, Remark 2: `reducedContActionSet`,
  `sInf_reducedContActionSet_eq_kineticHopfLax`, `abs_vel_le_of_reducedThreeStageCost_le`,
  `exists_bounded_min_reducedContAction`, `erratum_reducedActionCont_literal`,
  `erratum_remark_actionReduc_velBound`.

## Formalization Notes

- Proposition 5.1 (`arXiv:2509.10323v1`) omits $y$ in
  $s^0 w^0 + s^1 w^1 + s^2 w^2 = x$ (and $w^0 = x/T$); `reducedThreeStageCost` and
  `reducedFreeTransportCost` restore $x - y$, and `erratum_reducedActionCont_literal` refutes $y=0$.
- Remark 2(1) claims $|w^0|, |w^1| \le |v|$, refuted at $v = 0, x \neq y$
  (`erratum_remark_actionReduc_velBound`), while `abs_vel_le_of_reducedThreeStageCost_le`
  gives $\sqrt{4M + v^2 + 2}$.
-/

namespace Papers.arxiv_2509_10323

open NumericalAnalysis PDE

public section
noncomputable section

/-- Segment duration of a monotone partition `t : Fin (m + 1) → ℝ` on `[0, T]`. -/
def rawSegDur (T : ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) (k : Fin (m + 1)) : ℝ :=
  if h : (k : ℕ) < m then t ⟨(k : ℕ) + 1, Nat.succ_lt_succ h⟩ - t k else T - t k
lemma rawSegDur_def (T : ℝ) (m : ℕ) : rawSegDur T (m := m) =
    fun (t : Fin (m + 1) → ℝ) (k : Fin (m + 1)) ↦
      if h : (k : ℕ) < m then t ⟨(k : ℕ) + 1, Nat.succ_lt_succ h⟩ - t k else T - t k := by
  funext t k; rw [rawSegDur]
@[simp, grind =] lemma rawSegDur_apply (T : ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    rawSegDur T t k =
      if h : (k : ℕ) < m then t ⟨(k : ℕ) + 1, Nat.succ_lt_succ h⟩ - t k else T - t k := by
  rw [rawSegDur]
lemma rawSegDur_castSucc {T : ℝ} {m : ℕ} (t : Fin (m + 1) → ℝ) (k : Fin m) :
    rawSegDur T t k.castSucc = t k.succ - t k.castSucc := by
  simp [rawSegDur_apply, k.isLt]; rfl
lemma rawSegDur_last {T : ℝ} {m : ℕ} (t : Fin (m + 1) → ℝ) :
    rawSegDur T t (Fin.last m) = T - t (Fin.last m) := by simp [rawSegDur_apply]
lemma rawSegDur_nonneg {T : ℝ} {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : Monotone t)
    (hlast : t (Fin.last m) ≤ T) (k : Fin (m + 1)) : 0 ≤ rawSegDur T t k := by
  rw [rawSegDur_apply]; split_ifs
  · exact sub_nonneg.mpr (ht (Fin.mk_le_mk.mpr (Nat.le_succ _)))
  · simpa [show k = Fin.last m from Fin.ext (by simp; omega)] using sub_nonneg.mpr hlast
private lemma sum_sub_fin : ∀ {n : ℕ} (u : Fin (n + 1) → ℝ),
    ∑ k : Fin n, (u k.succ - u k.castSucc) = u (Fin.last n) - u 0
  | 0, _ => by simp
  | _ + 1, u => by
    rw [Fin.sum_univ_castSucc]; simp_rw [← Fin.castSucc_succ]
    rw [sum_sub_fin (fun k ↦ u k.castSucc)]; simp
lemma sum_rawSegDur {T : ℝ} {m : ℕ} {t : Fin (m + 1) → ℝ} (ht0 : t 0 = 0) :
    ∑ k : Fin (m + 1), rawSegDur T t k = T := by
  rw [Fin.sum_univ_castSucc, rawSegDur_last,
    Finset.sum_congr rfl (fun k _ ↦ rawSegDur_castSucc t k), sum_sub_fin t, ht0]; ring

/-- Raw continuous action of a monotone partition `t` and velocity sequence `w` on `[0, T]`. -/
def rawAction (T : ℝ) {m : ℕ} (t w : Fin (m + 1) → ℝ) : ℝ :=
  1 / 2 * (∑ k : Fin m, if w k.castSucc ≠ w k.succ then (w k.succ) ^ 2 else 0) +
    (∑ k : Fin m, (t k.succ - t k.castSucc) * (if w k.castSucc ≠ 0 then 1 else 0)) +
    (T - t (Fin.last m)) * (if w (Fin.last m) ≠ 0 then 1 else 0)
lemma rawAction_def (T : ℝ) (m : ℕ) : rawAction T (m := m) = fun t w ↦
    1 / 2 * (∑ k : Fin m, if w k.castSucc ≠ w k.succ then (w k.succ) ^ 2 else 0) +
      (∑ k : Fin m, (t k.succ - t k.castSucc) * (if w k.castSucc ≠ 0 then 1 else 0)) +
      (T - t (Fin.last m)) * (if w (Fin.last m) ≠ 0 then 1 else 0) := by
  funext t w; rw [rawAction]
@[simp, grind =] lemma rawAction_apply (T : ℝ) {m : ℕ} (t w : Fin (m + 1) → ℝ) :
    rawAction T t w =
      1 / 2 * (∑ k : Fin m, if w k.castSucc ≠ w k.succ then (w k.succ) ^ 2 else 0) +
        (∑ k : Fin m, (t k.succ - t k.castSucc) * (if w k.castSucc ≠ 0 then 1 else 0)) +
        (T - t (Fin.last m)) * (if w (Fin.last m) ≠ 0 then 1 else 0) := by
  rw [rawAction]
private lemma rawAction_eq_sum_rawSegDur (T : ℝ) {m : ℕ} (t w : Fin (m + 1) → ℝ) :
    rawAction T t w = 1 / 2 * (∑ k : Fin m, if w k.castSucc ≠ w k.succ then (w k.succ) ^ 2
      else 0) + ∑ k : Fin (m + 1), (if w k ≠ 0 then (1 : ℝ) else 0) * rawSegDur T t k := by
  rw [rawAction_apply, Fin.sum_univ_castSucc, rawSegDur_last, mul_comm (T - t (Fin.last m)),
    congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ by rw [rawSegDur_castSucc, mul_comm])]; ring

private lemma segDur_eq_rawSegDur {T : ℝ} (γ : KineticVelocityPath ℝ T)
    (k : Fin (γ.numJumps + 1)) : γ.segDur k = rawSegDur T γ.jumpTime k := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [γ.segDur_last, rawSegDur_last]
  · rw [γ.segDur_castSucc, rawSegDur_castSucc]

/-- 1D unfolding of `KineticVelocityPath.endPos`. -/
lemma kineticEndPos_real_apply {T : ℝ} (γ : KineticVelocityPath ℝ T) :
    γ.endPos = γ.startPos + ∑ k : Fin (γ.numJumps + 1), γ.vel k * γ.segDur k := by
  rw [KineticVelocityPath.endPos_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm]

/-- 1D unfolding of `PDE.kineticAction`. -/
lemma kineticAction_real_apply {T : ℝ} (γ : KineticVelocityPath ℝ T) :
    kineticAction γ =
      1 / 2 * (∑ k : Fin γ.numJumps, (γ.vel k.succ) ^ 2) +
        ∑ k : Fin (γ.numJumps + 1), (if γ.vel k ≠ 0 then (1 : ℝ) else 0) * γ.segDur k := by
  rw [kineticAction_apply]
  simp only [Real.norm_eq_abs, sq_abs, abs_ne_zero]

/-- Piecewise linear position curve $\gamma(\tau)$ on $[0, T]$. -/
def pathPos {T : ℝ} (γ : KineticVelocityPath ℝ T) (τ : ℝ) : ℝ := γ.startPos +
  ∑ k : Fin (γ.numJumps + 1), γ.vel k * max 0 (min τ (γ.jumpTime k + γ.segDur k) - γ.jumpTime k)
lemma pathPos_def (T : ℝ) : pathPos (T := T) = fun γ τ ↦ γ.startPos +
    ∑ k : Fin (γ.numJumps + 1),
      γ.vel k * max 0 (min τ (γ.jumpTime k + γ.segDur k) - γ.jumpTime k) := by
  funext γ τ; rw [pathPos]
@[simp, grind =] lemma pathPos_apply {T : ℝ} (γ : KineticVelocityPath ℝ T) (τ : ℝ) :
    pathPos γ τ = γ.startPos + ∑ k : Fin (γ.numJumps + 1),
      γ.vel k * max 0 (min τ (γ.jumpTime k + γ.segDur k) - γ.jumpTime k) := by
  rw [pathPos]
lemma pathPos_zero {T : ℝ} (γ : KineticVelocityPath ℝ T) : pathPos γ 0 = γ.startPos := by
  have hz (k) : max 0 (min 0 (γ.jumpTime k + γ.segDur k) - γ.jumpTime k) = 0 :=
    max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans
      (γ.jumpTime_zero ▸ γ.strictMono_jumpTime.monotone (Fin.zero_le k))))
  have hsum : ∑ k : Fin (γ.numJumps + 1),
      γ.vel k * max 0 (min 0 (γ.jumpTime k + γ.segDur k) - γ.jumpTime k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hz k, mul_zero]
  rw [pathPos_apply, hsum, add_zero]
lemma pathPos_T {T : ℝ} (γ : KineticVelocityPath ℝ T) : pathPos γ T = γ.endPos := by
  have hle (k) : γ.jumpTime k + γ.segDur k ≤ T := by
    rw [segDur_eq_rawSegDur, rawSegDur_apply]; split_ifs with hk
    · linarith [γ.strictMono_jumpTime.monotone (Fin.le_last ⟨k + 1, Nat.succ_lt_succ hk⟩),
        γ.jumpTime_last_le]
    · linarith
  rw [pathPos_apply, kineticEndPos_real_apply]
  exact congrArg (γ.startPos + ·) (Finset.sum_congr rfl fun k _ ↦ by
    rw [min_eq_right (hle k), add_sub_cancel_left, max_eq_right (γ.segDur_nonneg k)])

/-- Piecewise constant, càdlàg velocity profile $\sigma(\tau)$ on $(0, T]$. -/
def pathVelProfile {T : ℝ} (γ : KineticVelocityPath ℝ T) (τ : ℝ) : ℝ :=
  (∑ k : Fin γ.numJumps, Set.indicator (Set.Ico (γ.jumpTime k.castSucc) (γ.jumpTime k.succ))
      (fun _ ↦ γ.vel k.castSucc) τ) +
    Set.indicator (Set.Icc (γ.jumpTime (Fin.last γ.numJumps)) T) (fun _ ↦ γ.endVel) τ
lemma pathVelProfile_def (T : ℝ) : pathVelProfile (T := T) =
    fun γ τ ↦ (∑ k : Fin γ.numJumps, Set.indicator (Set.Ico (γ.jumpTime k.castSucc)
      (γ.jumpTime k.succ)) (fun _ ↦ γ.vel k.castSucc) τ) +
      Set.indicator (Set.Icc (γ.jumpTime (Fin.last γ.numJumps)) T) (fun _ ↦ γ.endVel) τ := by
  funext γ τ; rw [pathVelProfile]
@[simp, grind =] lemma pathVelProfile_apply {T : ℝ} (γ : KineticVelocityPath ℝ T)
    (τ : ℝ) : pathVelProfile γ τ = (∑ k : Fin γ.numJumps, Set.indicator (Set.Ico
      (γ.jumpTime k.castSucc) (γ.jumpTime k.succ)) (fun _ ↦ γ.vel k.castSucc) τ) +
      Set.indicator (Set.Icc (γ.jumpTime (Fin.last γ.numJumps)) T) (fun _ ↦ γ.endVel) τ := by
  rw [pathVelProfile]
lemma pathVelProfile_T {T : ℝ} (γ : KineticVelocityPath ℝ T) :
    pathVelProfile γ T = γ.endVel := by
  have hs : ∑ k : Fin γ.numJumps, Set.indicator (Set.Ico (γ.jumpTime k.castSucc)
      (γ.jumpTime k.succ)) (fun _ ↦ γ.vel k.castSucc) T = 0 := Finset.sum_eq_zero fun k _ ↦
    Set.indicator_of_notMem (fun hm ↦ by
      linarith [hm.2, γ.strictMono_jumpTime.monotone (Fin.le_last k.succ), γ.jumpTime_last_le]) _
  rw [pathVelProfile_apply, hs, zero_add,
    Set.indicator_of_mem (Set.mem_Icc.mpr ⟨γ.jumpTime_last_le, le_rfl⟩)]

private lemma fin_sum_split {n m N : ℕ} (h : n + m = N) (g : Fin N → ℝ) :
    ∑ k : Fin N, g k = (∑ i : Fin n, g ⟨i, by omega⟩) + ∑ j : Fin m, g ⟨n + j, by omega⟩ := by
  rw [← (finCongr h).sum_comp, Fin.sum_univ_add]; rfl

private lemma intervalIntegral_ind_Ico {a b τ c : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    ∫ τ' in (0 : ℝ)..τ, Set.indicator (Set.Ico a b) (fun _ ↦ c) τ' =
      c * max 0 (min τ b - a) := by
  rw [intervalIntegral.integral_of_le hτ, MeasureTheory.setIntegral_indicator measurableSet_Ico,
    MeasureTheory.Measure.restrict_congr_set
      (Filter.EventuallyEqSet.inter (by rfl) MeasureTheory.Ico_ae_eq_Ioc),
    Set.Ioc_inter_Ioc, sup_of_le_right ha, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  by_cases h : a ≤ min τ b
  · rw [Real.volume_real_Ioc_of_le h, max_eq_right (sub_nonneg.mpr h)]
  · rw [Set.Ioc_eq_empty_of_le (not_le.mp h).le, MeasureTheory.measureReal_empty,
      max_eq_left (sub_nonpos.mpr (not_le.mp h).le)]

/-- Integral representation $\gamma(\tau) = y + \int_0^\tau \sigma(\tau')\,d\tau'$ on $[0, T]$. -/
theorem pathPos_eq_startPos_add_intervalIntegral {T : ℝ} (γ : KineticVelocityPath ℝ T)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    pathPos γ τ = γ.startPos + ∫ τ' in (0 : ℝ)..τ, pathVelProfile γ τ' := by
  rw [pathPos_apply]; congr 1
  let f (k : Fin γ.numJumps) := Set.indicator
    (Set.Ico (γ.jumpTime k.castSucc) (γ.jumpTime k.succ)) (fun _ ↦ γ.vel k.castSucc)
  let g := Set.indicator (Set.Icc (γ.jumpTime (Fin.last γ.numJumps)) T) (fun _ ↦ γ.endVel)
  have hint {s : Set ℝ} (hs : MeasurableSet s) (c : ℝ) :
      IntervalIntegrable (Set.indicator s fun _ ↦ c) MeasureTheory.volume 0 τ :=
    ⟨intervalIntegrable_const.1.indicator hs, intervalIntegrable_const.2.indicator hs⟩
  have hcongr : ∫ τ' in (0 : ℝ)..τ, g τ' = ∫ τ' in (0 : ℝ)..τ,
      Set.indicator (Set.Ico (γ.jumpTime (Fin.last γ.numJumps)) T) (fun _ ↦ γ.endVel) τ' := by
    simp only [g, intervalIntegral.integral_of_le hτ.1, MeasureTheory.setIntegral_indicator
      measurableSet_Icc, MeasureTheory.setIntegral_indicator measurableSet_Ico]
    rw [MeasureTheory.Measure.restrict_congr_set
      (Filter.EventuallyEqSet.inter (by rfl) MeasureTheory.Ico_ae_eq_Icc.symm)]
  have hint_f (k : Fin γ.numJumps) : IntervalIntegrable (f k) MeasureTheory.volume 0 τ :=
    hint measurableSet_Ico _
  have hint_sum : IntervalIntegrable (fun τ' ↦ ∑ k, f k τ') MeasureTheory.volume 0 τ := by
    rw [← show (∑ k, f k) = fun τ' ↦ ∑ k, f k τ' from funext fun _ ↦ Finset.sum_apply _ _ _]
    exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hint_f k
  rw [show pathVelProfile γ = fun τ' ↦ (∑ k, f k τ') + g τ' from funext (pathVelProfile_apply γ),
    intervalIntegral.integral_add hint_sum (hint measurableSet_Icc _),
    intervalIntegral.integral_finsetSum fun _ _ ↦ hint_f _, hcongr, Fin.sum_univ_castSucc]
  have hnn (i) : 0 ≤ γ.jumpTime i :=
    γ.jumpTime_zero ▸ γ.strictMono_jumpTime.monotone (Fin.zero_le i)
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
  · rw [show γ.jumpTime k.castSucc + γ.segDur k.castSucc = γ.jumpTime k.succ by
      rw [γ.segDur_castSucc]; ring, intervalIntegral_ind_Ico (hnn _) hτ.1]
  · rw [show γ.jumpTime (Fin.last γ.numJumps) + γ.segDur (Fin.last γ.numJumps) = T by
      rw [γ.segDur_last]; ring, γ.endVel_apply, intervalIntegral_ind_Ico (hnn _) hτ.1]

private lemma cwa_ind_Ico {a b c τ : ℝ} :
    ContinuousWithinAt (Set.indicator (Set.Ico a b) (fun _ ↦ c)) (Set.Ici τ) τ := by
  have eq_c {U} (hU : U ∈ nhdsWithin τ (Set.Ici τ)) (v : ℝ)
      (h : ∀ t ∈ U, Set.indicator (Set.Ico a b) (fun _ ↦ c) t = v)
      (h0 : Set.indicator (Set.Ico a b) (fun _ ↦ c) τ = v) :=
    continuousWithinAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem hU h) h0
  by_cases hτa : τ < a
  · exact eq_c (Ico_mem_nhdsGE hτa) 0 (fun _ ht ↦ Set.indicator_of_notMem
      (fun h ↦ by linarith [h.1, ht.2]) _) (Set.indicator_of_notMem (fun h ↦ by linarith [h.1]) _)
  · by_cases hτb : τ < b
    · exact eq_c (Ico_mem_nhdsGE hτb) c
        (fun _ ht ↦ Set.indicator_of_mem (Set.mem_Ico.mpr ⟨(not_lt.mp hτa).trans ht.1, ht.2⟩) _)
        (Set.indicator_of_mem (Set.mem_Ico.mpr ⟨not_lt.mp hτa, hτb⟩) _)
    · exact eq_c self_mem_nhdsWithin 0 (fun _ ht ↦ Set.indicator_of_notMem
        (fun h ↦ by linarith [h.2, Set.mem_Ici.mp ht]) _)
        (Set.indicator_of_notMem (fun h ↦ by linarith [h.2]) _)

/-- Right-continuity of the velocity profile $\sigma$ on $(0, T)$. -/
theorem continuousWithinAt_pathVelProfile {T : ℝ} (γ : KineticVelocityPath ℝ T)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 T) : ContinuousWithinAt (pathVelProfile γ) (Set.Ici τ) τ := by
  rw [show pathVelProfile γ = fun τ' ↦ (∑ k : Fin γ.numJumps, Set.indicator (Set.Ico
      (γ.jumpTime k.castSucc) (γ.jumpTime k.succ)) (fun _ ↦ γ.vel k.castSucc) τ') +
      Set.indicator (Set.Icc (γ.jumpTime (Fin.last γ.numJumps)) T) (fun _ ↦ γ.endVel) τ' from
    funext (pathVelProfile_apply γ)]
  exact (tendsto_finsetSum Finset.univ fun _ _ ↦ cwa_ind_Ico).add ((cwa_ind_Ico
    (a := γ.jumpTime (Fin.last γ.numJumps)) (b := T) (c := γ.endVel)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ico_mem_nhdsGE hτ.2) fun t ht ↦ by
        simp only [Set.indicator, Set.mem_Icc, Set.mem_Ico, ht.2, ht.2.le])
      (by simp only [Set.indicator, Set.mem_Icc, Set.mem_Ico, hτ.2, hτ.2.le]))

private lemma path_zero_jumps_props {T : ℝ} (γ : KineticVelocityPath ℝ T) (hN : γ.numJumps = 0) :
    γ.initVel = γ.endVel ∧ γ.endPos = γ.startPos + T * γ.endVel ∧
      kineticAction γ = (if γ.endVel ≠ 0 then T else 0) := by
  have h0 : (0 : Fin (γ.numJumps + 1)) = Fin.last γ.numJumps := Fin.ext (by omega)
  have hj0 := (congrArg γ.jumpTime h0.symm).trans γ.jumpTime_zero
  refine ⟨by rw [KineticVelocityPath.initVel_apply, KineticVelocityPath.endVel_apply, h0], ?_, ?_⟩
  · let e : Fin 1 ≃ Fin (γ.numJumps + 1) := finCongr (by omega)
    rw [kineticEndPos_real_apply, ← e.sum_comp, Fin.sum_univ_one,
      show e 0 = Fin.last γ.numJumps from Fin.ext (by simp [e]; omega), γ.segDur_last, hj0,
      sub_zero, KineticVelocityPath.endVel_apply]; ring
  · rw [kineticAction_real_apply, Finset.sum_eq_zero (fun k : Fin γ.numJumps ↦ fun _ ↦
        absurd k.isLt (by omega)),
      Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun k : Fin γ.numJumps ↦ fun _ ↦
        absurd k.isLt (by omega)), γ.segDur_last, hj0, ← KineticVelocityPath.endVel_apply]
    ring_nf; split_ifs <;> ring

private lemma ite_jump_tri (prev w u : ℝ) : (if prev ≠ u then u ^ 2 / 2 else 0) ≤
    (if prev ≠ w then w ^ 2 / 2 else 0) + (if w ≠ u then u ^ 2 / 2 else 0) := by
  by_cases h1 : prev = u
  · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte]; split_ifs <;> positivity
  · by_cases h3 : w = u
    · subst h3; simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte, not_true_eq_false,
        add_zero, le_rfl]
    · simp only [h1, h3, ne_eq, not_false_eq_true, ↓reduceIte]; split_ifs <;> linarith [sq_nonneg w]

private def consPathSpec (d w : ℝ) (hd : 0 ≤ d) {T' T : ℝ} (hsum : d + T' = T)
    (γ : KineticVelocityPath ℝ T') : { δ : KineticVelocityPath ℝ T //
      δ.startPos = γ.startPos ∧ δ.endPos = γ.endPos + d * w ∧ δ.endVel = γ.endVel ∧
      (0 < d → δ.initVel = w) ∧ ∀ prev : ℝ,
        (if prev ≠ δ.initVel then δ.initVel ^ 2 / 2 else 0) + kineticAction δ ≤
          (if prev ≠ w then w ^ 2 / 2 else 0) + d * (if w ≠ 0 then 1 else 0) +
            (if w ≠ γ.initVel then γ.initVel ^ 2 / 2 else 0) + kineticAction γ } :=
  if hd0 : d = 0 then
    let δ : KineticVelocityPath ℝ T :=
      { startPos := γ.startPos, numJumps := γ.numJumps, jumpTime := γ.jumpTime, vel := γ.vel
        jumpTime_zero := γ.jumpTime_zero, strictMono_jumpTime := γ.strictMono_jumpTime
        jumpTime_last_le := γ.jumpTime_last_le.trans (by linarith), vel_ne := γ.vel_ne }
    have hTT : T = T' := by linarith
    have hseg (k : Fin (γ.numJumps + 1)) : δ.segDur k = γ.segDur k := by
      rw [segDur_eq_rawSegDur, segDur_eq_rawSegDur]; simp [δ, rawSegDur_apply, hTT]
    ⟨δ, rfl, by
      rw [kineticEndPos_real_apply, kineticEndPos_real_apply]
      simp_rw [show δ.startPos = γ.startPos from rfl, show δ.vel = γ.vel from rfl, hseg, hd0]
      ring,
      by rw [KineticVelocityPath.endVel_apply, KineticVelocityPath.endVel_apply],
      fun h ↦ absurd h (by linarith), fun prev ↦ by
      have hact : kineticAction δ = kineticAction γ := by
        rw [kineticAction_real_apply, kineticAction_real_apply]
        simp_rw [segDur_eq_rawSegDur]; simp only [δ, rawSegDur_apply, hTT]
      have hin : δ.initVel = γ.initVel := by
        rw [KineticVelocityPath.initVel_apply, KineticVelocityPath.initVel_apply]
      rw [hact, hin, hd0, zero_mul, add_zero]
      linarith [ite_jump_tri prev w γ.initVel]⟩
  else if hw : w = γ.initVel then
    let δ : KineticVelocityPath ℝ T :=
      { startPos := γ.startPos, numJumps := γ.numJumps, vel := γ.vel
        jumpTime := fun k ↦ if k.val = 0 then 0 else d + γ.jumpTime k, jumpTime_zero := by simp
        strictMono_jumpTime := fun a b hab ↦ by
          have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0); dsimp only; split_ifs
          · exact absurd (Fin.ext (by omega)) hab.ne
          · linarith [γ.jumpTime_zero ▸ γ.strictMono_jumpTime.monotone (Fin.zero_le b)]
          · omega
          · linarith [γ.strictMono_jumpTime hab]
        jumpTime_last_le := by
          split_ifs <;> linarith [hd, γ.horizon_nonneg, γ.jumpTime_last_le]
        vel_ne := γ.vel_ne }
    have hw_vel : γ.vel 0 = w := (KineticVelocityPath.initVel_apply γ).symm.trans hw.symm
    have h_iv : δ.initVel = w := by rw [KineticVelocityPath.initVel_apply]; exact hw_vel
    have hsum_f (f : ℝ → ℝ) :
        ∑ k, f (δ.vel k) * δ.segDur k = d * f w + ∑ k, f (γ.vel k) * γ.segDur k := by
      have h0 : δ.segDur 0 = d + γ.segDur 0 := by
        rw [segDur_eq_rawSegDur, segDur_eq_rawSegDur]
        simp only [δ, rawSegDur_apply, Fin.val_zero, Nat.zero_add,
          one_ne_zero, ↓reduceIte]; split_ifs <;> linarith [γ.jumpTime_zero, hsum]
      have hs (k : Fin γ.numJumps) : δ.segDur k.succ = γ.segDur k.succ := by
        rw [segDur_eq_rawSegDur, segDur_eq_rawSegDur]
        simp only [δ, rawSegDur_apply, Fin.val_succ,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; split_ifs <;> linarith
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp_rw [show δ.vel = γ.vel from rfl, h0, hs, hw_vel]; ring
    ⟨δ, rfl, by have := hsum_f (fun x ↦ x); simp only [kineticEndPos_real_apply]
                change γ.startPos + _ = _; linarith,
      by rw [KineticVelocityPath.endVel_apply, KineticVelocityPath.endVel_apply],
      fun _ ↦ h_iv, fun prev ↦ by
      have ht := hsum_f (fun u ↦ if u ≠ 0 then 1 else 0)
      rw [kineticAction_real_apply δ, kineticAction_real_apply γ, h_iv, ht, hw,
        show δ.vel = γ.vel from rfl]
      simp; linarith⟩
  else
    let δ : KineticVelocityPath ℝ T :=
      { startPos := γ.startPos, numJumps := γ.numJumps + 1
        jumpTime := Fin.cons 0 (fun k ↦ d + γ.jumpTime k), vel := Fin.cons w γ.vel
        jumpTime_zero := by simp
        strictMono_jumpTime := fun a b hab ↦ by
          have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
          cases a using Fin.cases <;> cases b using Fin.cases
          · exact absurd hab (lt_irrefl _)
          · rename_i b'; simp only [Fin.cons_zero, Fin.cons_succ]
            linarith [γ.jumpTime_zero ▸ γ.strictMono_jumpTime.monotone (Fin.zero_le b')]
          · exact absurd hab (not_lt.mpr (Fin.zero_le _))
          · simpa using γ.strictMono_jumpTime (Fin.succ_lt_succ_iff.mp hab)
        jumpTime_last_le := by
          rw [show Fin.last (γ.numJumps + 1) = (Fin.last γ.numJumps).succ from rfl, Fin.cons_succ]
          linarith [γ.jumpTime_last_le]
        vel_ne := fun k ↦ by cases k using Fin.cases with
          | zero => simp [← KineticVelocityPath.initVel_apply, hw]
          | succ j => exact γ.vel_ne j }
    have hsum_f (f : ℝ → ℝ) :
        ∑ k, f (δ.vel k) * δ.segDur k = d * f w + ∑ k, f (γ.vel k) * γ.segDur k := by
      have hs (k : Fin (γ.numJumps + 1)) : δ.segDur k.succ = γ.segDur k := by
        by_cases hk : k.val < γ.numJumps
        · let k' : Fin γ.numJumps := ⟨k.val, hk⟩
          rw [show k = k'.castSucc from rfl, ← Fin.castSucc_succ, δ.segDur_castSucc,
            Fin.castSucc_succ, γ.segDur_castSucc]; simp [δ]
        · rw [show k.succ = Fin.last (γ.numJumps + 1) from Fin.ext (by simp; omega),
            δ.segDur_last, show k = Fin.last γ.numJumps from Fin.ext (by simp; omega),
            γ.segDur_last]; simp [δ]; linarith
      have hs0' : δ.segDur 0 = d := by
        rw [show (0 : Fin (γ.numJumps + 2)) = (0 : Fin (γ.numJumps + 1)).castSucc from rfl,
          δ.segDur_castSucc]
        simp [δ, γ.jumpTime_zero]
      rw [Fin.sum_univ_succ]; simp_rw [hs, show δ.vel 0 = w from rfl,
        show ∀ k : Fin (γ.numJumps + 1), δ.vel k.succ = γ.vel k from fun _ ↦ rfl, hs0']
      ring
    ⟨δ, rfl, by have := hsum_f (fun x ↦ x); simp only [kineticEndPos_real_apply]
                change γ.startPos + ∑ k, δ.vel k * δ.segDur k = _; linarith,
      by rw [KineticVelocityPath.endVel_apply, KineticVelocityPath.endVel_apply]; simp [δ],
      fun _ ↦ by rw [KineticVelocityPath.initVel_apply]; rfl, fun prev ↦ by
      have ht := hsum_f (fun u ↦ if u ≠ 0 then 1 else 0)
      have hsq : ∑ k : Fin (γ.numJumps + 1), (δ.vel k.succ) ^ 2 =
          γ.initVel ^ 2 + ∑ k : Fin γ.numJumps, (γ.vel k.succ) ^ 2 := by
        rw [Fin.sum_univ_succ, KineticVelocityPath.initVel_apply]; rfl
      rw [kineticAction_real_apply δ, kineticAction_real_apply γ, hsq, ht,
        show δ.initVel = w by rw [KineticVelocityPath.initVel_apply]; rfl,
        ite_eq_left_iff.mpr fun h ↦ absurd hw h]; linarith⟩

private def prependSegs (y : ℝ) : ∀ (m : ℕ) {t U : ℝ} (d w : Fin (m + 1) → ℝ)
    (_ : ∀ k, 0 ≤ d k) (_ : ∑ k, d k + t = U) (γ₂ : KineticVelocityPath ℝ t),
    { γ : KineticVelocityPath ℝ U // γ.startPos = y ∧
      γ.endPos = y + (γ₂.endPos - γ₂.startPos) + ∑ k, w k * d k ∧ γ.endVel = γ₂.endVel ∧
      (0 < d 0 → γ.initVel = w 0) ∧
      ∀ prev : ℝ, (if prev ≠ γ.initVel then γ.initVel ^ 2 / 2 else 0) + kineticAction γ ≤
        (if prev ≠ w 0 then (w 0) ^ 2 / 2 else 0) +
          1 / 2 * (∑ k : Fin m, if w k.castSucc ≠ w k.succ then (w k.succ) ^ 2 else 0) +
          (∑ k, (if w k ≠ 0 then (1 : ℝ) else 0) * d k) +
          (if w (Fin.last m) ≠ γ₂.initVel then γ₂.initVel ^ 2 / 2 else 0) + kineticAction γ₂ }
  | 0, t, U, d, w, hd, hsum, γ₂ =>
    let γ₂' : KineticVelocityPath ℝ t :=
      { startPos := y, numJumps := γ₂.numJumps, jumpTime := γ₂.jumpTime, vel := γ₂.vel
        jumpTime_zero := γ₂.jumpTime_zero, strictMono_jumpTime := γ₂.strictMono_jumpTime
        jumpTime_last_le := γ₂.jumpTime_last_le, vel_ne := γ₂.vel_ne }
    let ⟨δ, hS, hE, hV, hI, hA⟩ := consPathSpec (d 0) (w 0) (hd 0) (by simpa using hsum) γ₂'
    have hE2' : γ₂'.endPos = y + (γ₂.endPos - γ₂.startPos) := by
      rw [kineticEndPos_real_apply, kineticEndPos_real_apply]
      simp_rw [segDur_eq_rawSegDur]
      change y + ∑ k, γ₂.vel k * rawSegDur t γ₂.jumpTime k =
        y + (γ₂.startPos + ∑ k, γ₂.vel k * rawSegDur t γ₂.jumpTime k - γ₂.startPos)
      ring
    ⟨δ, hS, by rw [hE, hE2', Fin.sum_univ_one]; ring,
      hV.trans (by rw [KineticVelocityPath.endVel_apply, KineticVelocityPath.endVel_apply]),
      hI, fun prev ↦ by
      have h := hA prev
      have hact : kineticAction γ₂' = kineticAction γ₂ := by
        rw [kineticAction_real_apply, kineticAction_real_apply]
        simp_rw [segDur_eq_rawSegDur]
        rfl
      rw [show γ₂'.initVel = γ₂.initVel by
          rw [KineticVelocityPath.initVel_apply, KineticVelocityPath.initVel_apply],
        hact, mul_comm (d 0)] at h
      rw [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, Fin.last_zero]; linarith⟩
  | n + 1, t, U, d, w, hd, hsum, γ₂ =>
    let ⟨γ', hS', hE', hV', _, hA'⟩ :=
      prependSegs y n (fun k ↦ d k.succ) (fun k ↦ w k.succ) (fun k ↦ hd k.succ) rfl γ₂
    let ⟨δ, hS, hE, hV, hI, hA⟩ :=
      consPathSpec (d 0) (w 0) (hd 0) (by rw [Fin.sum_univ_succ] at hsum; linarith) γ'
    ⟨δ, hS.trans hS', by rw [hE, hE']; (conv_rhs => rw [Fin.sum_univ_succ]); ring, hV.trans hV', hI,
      fun prev ↦ by
      have h1 := hA prev; have h2 := hA' (w 0)
      have hjmp : 1 / 2 * (∑ k : Fin (n + 1), if w k.castSucc ≠ w k.succ then (w k.succ) ^ 2
          else 0) = (if w 0 ≠ w (Fin.succ 0) then (w (Fin.succ 0)) ^ 2 / 2 else 0) + 1 / 2 *
          ∑ k : Fin n, if w k.castSucc.succ ≠ w k.succ.succ then (w k.succ.succ) ^ 2 else 0 := by
        rw [Fin.sum_univ_succ]; simp only [Fin.castSucc_zero, Fin.castSucc_succ]
        by_cases hw0 : w 0 = w (Fin.succ 0) <;>
          simp only [hw0, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_add]; ring
      have hrun : ∑ k : Fin (n + 2), (if w k ≠ 0 then (1 : ℝ) else 0) * d k = d 0 *
          (if w 0 ≠ 0 then 1 else 0) + ∑ k : Fin (n + 1), (if w k.succ ≠ 0 then (1 : ℝ) else 0) *
          d k.succ := by rw [Fin.sum_univ_succ, mul_comm (d 0)]
      rw [hjmp, hrun, ← Fin.succ_last]; linarith⟩

/-- Collapse a monotone partition `0 = t₀ ≤ t₁ ≤ … ≤ tₘ ≤ T` and velocity sequence `w` into a
valid `KineticVelocityPath ℝ T` preserving terminal position/velocity with `≤` action. -/
def pathOfRaw {T : ℝ} (y : ℝ) (m : ℕ) (t w : Fin (m + 1) → ℝ)
    (ht0 : t 0 = 0) (hmono : Monotone t) (hlast : t (Fin.last m) ≤ T) : KineticVelocityPath ℝ T :=
  (prependSegs y m (rawSegDur T t) w (rawSegDur_nonneg hmono hlast)
    (by rw [sum_rawSegDur ht0, add_zero])
    (KineticVelocityPath.const le_rfl y (w (Fin.last m)))).1

private lemma pathOfRaw_spec {T : ℝ} (y : ℝ) (m : ℕ) (t w : Fin (m + 1) → ℝ)
    (ht0 : t 0 = 0) (hmono : Monotone t) (hlast : t (Fin.last m) ≤ T) :
    let γ := pathOfRaw y m t w ht0 hmono hlast
    γ.startPos = y ∧ γ.endPos = y + ∑ k, w k * rawSegDur T t k ∧ γ.endVel = w (Fin.last m) ∧
      (0 < rawSegDur T t 0 → γ.initVel = w 0) ∧ kineticAction γ ≤ rawAction T t w := by
  let p := prependSegs y m (rawSegDur T t) w (rawSegDur_nonneg hmono hlast)
    (by rw [sum_rawSegDur ht0, add_zero]) (KineticVelocityPath.const le_rfl y (w (Fin.last m)))
  refine ⟨p.2.1, ?_, p.2.2.2.1.trans (KineticVelocityPath.const_endVel le_rfl y (w (Fin.last m))),
    p.2.2.2.2.1, ?_⟩
  · have h := p.2.2.1; change (pathOfRaw y m t w ht0 hmono hlast).endPos = _ at h
    rw [KineticVelocityPath.const_endPos, KineticVelocityPath.const_startPos, zero_smul,
      add_zero] at h
    linarith
  · have h := (p.2.2.2.2.2 (w 0)).trans_eq
      (by rw [kineticAction_const, KineticVelocityPath.const_initVel, mul_zero])
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, add_zero] at h
    have hnn : 0 ≤ if w 0 ≠ p.1.initVel then p.1.initVel ^ 2 / 2 else 0 := by
      split_ifs <;> positivity
    rw [rawAction_eq_sum_rawSegDur]; change kineticAction p.1 ≤ _; linarith

lemma pathOfRaw_startPos {T : ℝ} (y : ℝ) (m : ℕ) (t w : Fin (m + 1) → ℝ)
    (ht0 : t 0 = 0) (hmono : Monotone t) (hlast : t (Fin.last m) ≤ T) :
    (pathOfRaw y m t w ht0 hmono hlast).startPos = y := (pathOfRaw_spec ..).1
lemma pathOfRaw_endPos {T : ℝ} (y : ℝ) (m : ℕ) (t w : Fin (m + 1) → ℝ)
    (ht0 : t 0 = 0) (hmono : Monotone t) (hlast : t (Fin.last m) ≤ T) :
    (pathOfRaw y m t w ht0 hmono hlast).endPos =
      y + ∑ k : Fin (m + 1), w k * rawSegDur T t k := (pathOfRaw_spec ..).2.1
lemma pathOfRaw_endVel {T : ℝ} (y : ℝ) (m : ℕ) (t w : Fin (m + 1) → ℝ)
    (ht0 : t 0 = 0) (hmono : Monotone t) (hlast : t (Fin.last m) ≤ T) :
    (pathOfRaw y m t w ht0 hmono hlast).endVel = w (Fin.last m) := (pathOfRaw_spec ..).2.2.1
lemma pathOfRaw_initVel_of_lt {T : ℝ} (y : ℝ) (m : ℕ) (t w : Fin (m + 1) → ℝ)
    (ht0 : t 0 = 0) (hmono : Monotone t) (hlast : t (Fin.last m) ≤ T)
    (h01 : ∀ h : 0 < m, t 0 < t ⟨1, Nat.succ_lt_succ h⟩) :
    (pathOfRaw y m t w ht0 hmono hlast).initVel = w 0 := by
  have hs := pathOfRaw_spec y m t w ht0 hmono hlast
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases eq_or_lt_of_le (ht0 ▸ hlast : 0 ≤ T) with rfl | hTpos
    · have hp := path_zero_jumps_props _
        ((pathOfRaw y 0 t w ht0 hmono hlast).numJumps_eq_zero_of_nonpos le_rfl)
      rw [hp.1, hs.2.2.1, Fin.last_zero]
    · exact hs.2.2.2.1 (by simp [rawSegDur_apply, ht0, hTpos])
  · exact hs.2.2.2.1 (by simp [rawSegDur_apply, hm, sub_pos.mpr (h01 hm)])
lemma kineticAction_pathOfRaw_le {T : ℝ} (y : ℝ) (m : ℕ) (t w : Fin (m + 1) → ℝ)
    (ht0 : t 0 = 0) (hmono : Monotone t) (hlast : t (Fin.last m) ≤ T) :
    kineticAction (pathOfRaw y m t w ht0 hmono hlast) ≤ rawAction T t w :=
  (pathOfRaw_spec ..).2.2.2.2

private lemma path_energy_lower_bound {φ_in : ℝ → ℝ → ℝ} {M T : ℝ}
    (hφ : ∀ x w : ℝ, |φ_in x w - w ^ 2 / 2| ≤ M) (γ : KineticVelocityPath ℝ T) :
    -M + ((γ.vel 0) ^ 2 + ∑ j : Fin γ.numJumps, (γ.vel j.succ) ^ 2) / 2 ≤
      φ_in γ.startPos γ.initVel + kineticAction γ := by
  have h0 := (abs_le.mp (hφ γ.startPos γ.initVel)).1
  have htr : 0 ≤ ∑ k, (if γ.vel k ≠ 0 then (1 : ℝ) else 0) * γ.segDur k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by split_ifs <;> norm_num) (γ.segDur_nonneg k)
  rw [kineticAction_real_apply, ← KineticVelocityPath.initVel_apply]; linarith
private lemma vel_sq_le_energy {T : ℝ} (γ : KineticVelocityPath ℝ T) (k : Fin (γ.numJumps + 1)) :
    (γ.vel k) ^ 2 ≤ (γ.vel 0) ^ 2 + ∑ j : Fin γ.numJumps, (γ.vel j.succ) ^ 2 := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin γ.numJumps) _ ↦
      sq_nonneg (γ.vel j.succ)]
  · linarith [sq_nonneg (γ.vel 0), Finset.single_le_sum
      (fun (i : Fin γ.numJumps) _ ↦ sq_nonneg (γ.vel i.succ)) (Finset.mem_univ j)]
private lemma path_cost_lower_bound {φ_in : ℝ → ℝ → ℝ} {M T : ℝ}
    (hφ : ∀ x w : ℝ, |φ_in x w - w ^ 2 / 2| ≤ M) (γ : KineticVelocityPath ℝ T) :
    -M + γ.endVel ^ 2 / 2 ≤ φ_in γ.startPos γ.initVel + kineticAction γ := by
  rw [KineticVelocityPath.endVel_apply]
  linarith [path_energy_lower_bound hφ γ, vel_sq_le_energy γ (Fin.last γ.numJumps)]

/-- Coercivity bound on every velocity of a path near the quadratic energy threshold. -/
theorem abs_vel_le_of_kineticAction_le {φ_in : ℝ → ℝ → ℝ} {M T v : ℝ}
    (hφ : ∀ x w : ℝ, |φ_in x w - w ^ 2 / 2| ≤ M) {γ : KineticVelocityPath ℝ T}
    (hbound : φ_in γ.startPos γ.initVel + kineticAction γ ≤ M + v ^ 2 / 2 + 1)
    (k : Fin (γ.numJumps + 1)) : |γ.vel k| ≤ Real.sqrt (4 * M + v ^ 2 + 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [path_energy_lower_bound hφ γ, vel_sq_le_energy γ k])

lemma kineticHopfLax1D_nonempty {T : ℝ} (hT : 0 ≤ T) (φ_in : ℝ → ℝ → ℝ) (x v : ℝ) :
    { c : ℝ | ∃ γ : KineticVelocityPath ℝ T,
      γ.endPos = x ∧ γ.endVel = v ∧ c = φ_in γ.startPos γ.initVel + kineticAction γ }.Nonempty :=
  ⟨_, KineticVelocityPath.const hT (x - T * v) v,
    by rw [KineticVelocityPath.const_endPos, smul_eq_mul]; ring,
    KineticVelocityPath.const_endVel hT _ _, rfl⟩
lemma kineticHopfLax1D_bddBelow {φ_in : ℝ → ℝ → ℝ} {M : ℝ}
    (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M) (T x v : ℝ) :
    BddBelow { c : ℝ | ∃ γ : KineticVelocityPath ℝ T,
      γ.endPos = x ∧ γ.endVel = v ∧ c = φ_in γ.startPos γ.initVel + kineticAction γ } :=
  ⟨-M + v ^ 2 / 2, fun _ ⟨γ, _, hv, hc⟩ ↦ hc ▸ hv ▸ path_cost_lower_bound hφ γ⟩
lemma kineticHopfLax1D_le_of_path {T : ℝ} {φ_in : ℝ → ℝ → ℝ} {M : ℝ}
    (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M) {γ : KineticVelocityPath ℝ T} {x v : ℝ}
    (hx : γ.endPos = x) (hv : γ.endVel = v) :
    kineticHopfLax φ_in T x v ≤ φ_in γ.startPos γ.initVel + kineticAction γ := by
  rw [kineticHopfLax_apply, ite_eq_left_iff.mpr fun h ↦ absurd γ.horizon_nonneg h]
  exact csInf_le (kineticHopfLax1D_bddBelow hφ T x v) ⟨γ, hx, hv, rfl⟩

private lemma split_path_at {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (γ : KineticVelocityPath ℝ (s + t)) :
    ∃ (γ₁ : KineticVelocityPath ℝ s) (γ₂ : KineticVelocityPath ℝ t),
      γ₁.startPos = γ.startPos ∧ γ₁.initVel = γ.initVel ∧ γ₁.endPos = γ₂.startPos ∧
      γ₁.endVel = γ₂.initVel ∧ γ₂.endPos = γ.endPos ∧ γ₂.endVel = γ.endVel ∧
      kineticAction γ₁ + kineticAction γ₂ ≤ kineticAction γ := by
  classical
  let S := Finset.univ.filter fun k : Fin (γ.numJumps + 1) ↦ γ.jumpTime k ≤ s
  have h0S : (0 : Fin (γ.numJumps + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ.jumpTime_zero ▸ hs.le⟩
  let k₀ := S.max' ⟨0, h0S⟩; have hk₀_le := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
  have hgt_s : ∀ j, k₀ < j → s < γ.jumpTime j := fun j hj ↦ not_le.mp fun hle ↦
    (not_le_of_gt hj) (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
  let n₁ := k₀.val; let m := γ.numJumps - n₁
  have hnm : n₁ + m = γ.numJumps := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k₀.isLt)
  let γ₁ : KineticVelocityPath ℝ s :=
    { startPos := γ.startPos, numJumps := n₁, jumpTime := fun i ↦ γ.jumpTime ⟨i.val, by omega⟩
      vel := fun i ↦ γ.vel ⟨i.val, by omega⟩, jumpTime_zero := γ.jumpTime_zero
      strictMono_jumpTime := fun _ _ hab ↦ γ.strictMono_jumpTime (Fin.lt_def.mpr hab)
      jumpTime_last_le := hk₀_le, vel_ne := fun k ↦ γ.vel_ne ⟨k.val, by omega⟩ }
  let γ₂ : KineticVelocityPath ℝ t :=
    { startPos := γ₁.endPos, numJumps := m, vel := fun j ↦ γ.vel ⟨n₁ + j.val, by omega⟩
      jumpTime := fun j ↦ if j.val = 0 then 0 else γ.jumpTime ⟨n₁ + j.val, by omega⟩ - s
      jumpTime_zero := by simp
      strictMono_jumpTime := fun a b hab ↦ by
        dsimp only; split_ifs with ha hb hb
        · exact absurd (Fin.ext (by omega)) hab.ne
        · exact sub_pos.mpr (hgt_s _ (Fin.lt_def.mpr (by simp only [n₁]; omega)))
        · omega
        · exact sub_lt_sub_right (γ.strictMono_jumpTime (Fin.lt_def.mpr (by simp; omega))) s
      jumpTime_last_le := by
        split_ifs
        · exact ht.le
        · exact sub_le_iff_le_add'.mpr ((congrArg γ.jumpTime (Fin.ext (by simp [hnm]) :
            (⟨n₁ + (Fin.last m).val, by omega⟩ : Fin _) = Fin.last γ.numJumps)).le.trans
            γ.jumpTime_last_le)
      vel_ne := fun j ↦ γ.vel_ne ⟨n₁ + j.val, by omega⟩ }
  have hs1 (i : Fin n₁) : γ₁.segDur i.castSucc = γ.segDur ⟨i.val, by omega⟩ := by
    rw [segDur_eq_rawSegDur, segDur_eq_rawSegDur]
    simp only [γ₁, rawSegDur_apply, Fin.val_castSucc, i.isLt, ↓reduceDIte]
    split_ifs <;> [rfl; omega]
  have hsm : γ₁.segDur (Fin.last n₁) + γ₂.segDur 0 = γ.segDur k₀ := by
    rw [segDur_eq_rawSegDur, segDur_eq_rawSegDur, segDur_eq_rawSegDur]
    simp only [γ₁, γ₂, rawSegDur_apply, Fin.val_last, lt_self_iff_false,
      ↓reduceDIte, Fin.val_zero, ↓reduceIte, sub_zero]
    by_cases hm : 0 < m
    · have h3 : (k₀ : ℕ) < γ.numJumps := by dsimp [n₁, m] at *; omega
      simp only [hm, h3, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [show (⟨n₁, by omega⟩ : Fin _) = k₀ from Fin.ext rfl]; ring
    · have h3 : ¬ (k₀ : ℕ) < γ.numJumps := by dsimp [n₁, m] at *; omega
      simp only [hm, h3, ↓reduceDIte]; rw [show (⟨n₁, by omega⟩ : Fin _) = k₀ from Fin.ext rfl]
      ring
  have hs2 (j : Fin m) : γ₂.segDur j.succ = γ.segDur ⟨n₁ + (j.val + 1), by omega⟩ := by
    rw [segDur_eq_rawSegDur, segDur_eq_rawSegDur]
    simp only [γ₂, rawSegDur_apply, Fin.val_succ, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte]
    by_cases hj : j.val + 1 < m
    · have hj2 : n₁ + (j.val + 1) < γ.numJumps := by omega
      simp only [hj, hj2, ↓reduceDIte]; rw [show (⟨n₁ + (j.val + 1 + 1), by omega⟩ : Fin _) =
        ⟨n₁ + (j.val + 1) + 1, Nat.succ_lt_succ hj2⟩ from Fin.ext (by dsimp; omega)]; ring
    · have hj2 : ¬ (n₁ + (j.val + 1) < γ.numJumps) := by omega
      simp only [hj, hj2, ↓reduceDIte]; ring
  have hsplit_seg (f : ℝ → ℝ) : (∑ i, f (γ₁.vel i) * γ₁.segDur i) +
      (∑ j, f (γ₂.vel j) * γ₂.segDur j) = ∑ k, f (γ.vel k) * γ.segDur k := by
    rw [fin_sum_split (by omega : n₁ + (m + 1) = γ.numJumps + 1), Fin.sum_univ_castSucc,
      Fin.sum_univ_succ (n := m), Fin.sum_univ_succ (n := m)]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    have H1 : (∑ i : Fin n₁, f (γ₁.vel i.castSucc) * γ₁.segDur i.castSucc) =
        ∑ i : Fin n₁, f (γ.vel ⟨i.val, by omega⟩) * γ.segDur ⟨i.val, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hs1]; rfl
    have H2 : (∑ j : Fin m, f (γ₂.vel j.succ) * γ₂.segDur j.succ) =
        ∑ j : Fin m, f (γ.vel ⟨n₁ + (j.val + 1), by omega⟩) *
          γ.segDur ⟨n₁ + (j.val + 1), by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hs2]; rfl
    rw [H1, H2, show γ₁.vel (Fin.last n₁) = γ.vel k₀ from congrArg γ.vel (Fin.ext rfl),
      show γ₂.vel 0 = γ.vel k₀ from congrArg γ.vel (Fin.ext (by simp [n₁])),
      show (⟨n₁, by omega⟩ : Fin (γ.numJumps + 1)) = k₀ from Fin.ext rfl]
    linarith [congrArg (f (γ.vel k₀) * ·) hsm]
  have hsq : (∑ i : Fin n₁, (γ₁.vel i.succ) ^ 2) + ∑ j : Fin m, (γ₂.vel j.succ) ^ 2 =
      ∑ k : Fin γ.numJumps, (γ.vel k.succ) ^ 2 := by
    rw [fin_sum_split hnm (fun k ↦ (γ.vel k.succ) ^ 2)]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ by dsimp only [γ₂]; congr 2)
  refine ⟨γ₁, γ₂, rfl,
    by rw [KineticVelocityPath.initVel_apply, KineticVelocityPath.initVel_apply]; rfl, rfl,
    by rw [KineticVelocityPath.endVel_apply, KineticVelocityPath.initVel_apply]; rfl, ?_,
    by rw [KineticVelocityPath.endVel_apply, KineticVelocityPath.endVel_apply]
       dsimp [γ₂]; exact congrArg γ.vel (Fin.ext (by simp [hnm])), ?_⟩
  · have := hsplit_seg (fun x ↦ x)
    simp only [kineticEndPos_real_apply, show γ₂.startPos = γ₁.endPos from rfl]; linarith
  · rw [kineticAction_real_apply γ₁, kineticAction_real_apply γ₂, kineticAction_real_apply γ]
    linarith [hsq, hsplit_seg (fun w ↦ if w ≠ 0 then 1 else 0)]

private lemma concat_paths {s t : ℝ} (hs : 0 < s) (γ₁ : KineticVelocityPath ℝ s)
    (γ₂ : KineticVelocityPath ℝ t) (hpos : γ₁.endPos = γ₂.startPos)
    (hvel : γ₁.endVel = γ₂.initVel) :
    ∃ γ : KineticVelocityPath ℝ (s + t), γ.startPos = γ₁.startPos ∧ γ.initVel = γ₁.initVel ∧
      γ.endPos = γ₂.endPos ∧ γ.endVel = γ₂.endVel ∧
      kineticAction γ ≤ kineticAction γ₁ + kineticAction γ₂ := by
  obtain ⟨γ, h_st, h_end, h_ev, h_iv, h_act⟩ :=
    prependSegs γ₁.startPos γ₁.numJumps γ₁.segDur γ₁.vel γ₁.segDur_nonneg (by rw [γ₁.sum_segDur]) γ₂
  have hs0 : 0 < γ₁.segDur 0 := by
    rcases Nat.eq_zero_or_pos γ₁.numJumps with h0 | hposN
    · have hl : (0 : Fin (γ₁.numJumps + 1)) = Fin.last γ₁.numJumps := Fin.ext (by simp [h0])
      rw [hl, γ₁.segDur_last, ← hl, γ₁.jumpTime_zero, sub_zero]; exact hs
    · have hc : (0 : Fin (γ₁.numJumps + 1)) = (⟨0, hposN⟩ : Fin γ₁.numJumps).castSucc := rfl
      rw [hc, γ₁.segDur_castSucc]
      exact sub_pos.mpr (γ₁.strictMono_jumpTime Fin.castSucc_lt_succ)
  have hinit1 : γ₁.vel 0 = γ₁.initVel := (KineticVelocityPath.initVel_apply γ₁).symm
  have hact : kineticAction γ ≤ kineticAction γ₁ + kineticAction γ₂ := by
    have h := h_act γ₁.initVel
    have hj : (∑ k : Fin γ₁.numJumps,
        if γ₁.vel k.castSucc ≠ γ₁.vel k.succ then (γ₁.vel k.succ) ^ 2 else 0) =
        ∑ k : Fin γ₁.numJumps, (γ₁.vel k.succ) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (γ₁.vel_ne k) hc
    have hnn : 0 ≤ if γ₁.initVel ≠ γ.initVel then γ.initVel ^ 2 / 2 else 0 := by
      split_ifs <;> positivity
    simp only [hinit1, ← KineticVelocityPath.endVel_apply, hvel, ne_eq, not_true_eq_false,
      ↓reduceIte, zero_add, add_zero] at h
    rw [hj, ← kineticAction_real_apply γ₁] at h; linarith
  exact ⟨γ, h_st, (h_iv hs0).trans hinit1,
    by rw [h_end, ← hpos]; simp only [kineticEndPos_real_apply]; ring, h_ev, hact⟩

/-- Dynamic programming principle: for all `0 ≤ s` and `0 ≤ t`,
$\varphi(s + t, x, v) = \varphi(t, \cdot, \cdot)[\varphi(s, \cdot, \cdot)](x, v)$. -/
theorem kineticHopfLax1D_dpp {φ_in : ℝ → ℝ → ℝ} {M : ℝ}
    (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x v : ℝ) : kineticHopfLax φ_in (s + t) x v = kineticHopfLax (kineticHopfLax φ_in s) t x v := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [zero_add, show kineticHopfLax φ_in 0 = φ_in from funext₂ (kineticHopfLax_zero φ_in)]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [add_zero, kineticHopfLax_zero]
  have hφs : ∀ z w : ℝ, |kineticHopfLax φ_in s z w - w ^ 2 / 2| ≤ M := fun z w ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using
      abs_kineticHopfLax_sub_norm_sq_div_two_le
        (fun a b : ℝ ↦ by simpa only [Real.norm_eq_abs, sq_abs] using hφ a b) s z w
  refine le_antisymm ?_ ?_
  · conv_rhs => rw [kineticHopfLax_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    refine le_csInf (kineticHopfLax1D_nonempty ht _ x v) fun _ ⟨γ₂, hx₂, hv₂, hc₂⟩ ↦ ?_
    have hle₁ : kineticHopfLax φ_in (s + t) x v - kineticAction γ₂ ≤
        kineticHopfLax φ_in s γ₂.startPos γ₂.initVel := by
      conv_rhs => rw [kineticHopfLax_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      refine le_csInf (kineticHopfLax1D_nonempty hs φ_in _ _) fun _ ⟨γ₁, hx₁, hv₁, hc₁⟩ ↦ ?_
      obtain ⟨γ, h_st, h_iv, h_end, h_vel, h_act⟩ := concat_paths hs_pos γ₁ γ₂ hx₁ hv₁
      have hp := kineticHopfLax1D_le_of_path hφ (h_end.trans hx₂) (h_vel.trans hv₂)
      rw [h_st, h_iv] at hp; linarith
    linarith
  · conv_rhs => rw [kineticHopfLax_apply, ite_eq_left_iff.mpr fun h ↦ absurd (add_nonneg hs ht) h]
    refine le_csInf (kineticHopfLax1D_nonempty (add_nonneg hs ht) _ x v) fun _ ⟨γ, hx, hv, hc⟩ ↦ ?_
    obtain ⟨γ₁, γ₂, h_st, h_iv, h_mid, h_mv, h_end, h_ev, h_act⟩ := split_path_at hs_pos ht_pos γ
    have h1 := kineticHopfLax1D_le_of_path hφ h_mid h_mv
    have h2 := kineticHopfLax1D_le_of_path hφs (h_end.trans hx) (h_ev.trans hv)
    rw [h_st, h_iv] at h1; linarith

/-- Free-transport reduced cost $\varphi_{\mathrm{in}}(x - T v, v) + T \mathbf{1}_{v \neq 0}$. -/
def reducedFreeTransportCost (φ_in : ℝ → ℝ → ℝ) (T x v : ℝ) : ℝ :=
  φ_in (x - T * v) v + (if v ≠ 0 then T else 0)
lemma reducedFreeTransportCost_def : reducedFreeTransportCost =
    fun φ_in T x v ↦ φ_in (x - T * v) v + (if v ≠ 0 then T else 0) := by
  funext φ_in T x v; rw [reducedFreeTransportCost]
@[simp, grind =] lemma reducedFreeTransportCost_apply (φ_in : ℝ → ℝ → ℝ) (T x v : ℝ) :
    reducedFreeTransportCost φ_in T x v = φ_in (x - T * v) v + (if v ≠ 0 then T else 0) := by
  rw [reducedFreeTransportCost]
/-- Three-stage reduced jump cost $\varphi_{\mathrm{in}}(x - (s^0 w^0 + s^1 w^1 + s^2 v), w^0)
+ \frac{1}{2}|w^1|^2 + \frac{1}{2}|v|^2 + s^0 + s^1 + s^2$. -/
def reducedThreeStageCost (φ_in : ℝ → ℝ → ℝ) (x v s0 s1 s2 w0 w1 : ℝ) : ℝ :=
  φ_in (x - (s0 * w0 + s1 * w1 + s2 * v)) w0 + w1 ^ 2 / 2 + v ^ 2 / 2 + s0 + s1 + s2
lemma reducedThreeStageCost_def : reducedThreeStageCost = fun φ_in x v s0 s1 s2 w0 w1 ↦
    φ_in (x - (s0 * w0 + s1 * w1 + s2 * v)) w0 + w1 ^ 2 / 2 + v ^ 2 / 2 + s0 + s1 + s2 := by
  funext φ_in x v s0 s1 s2 w0 w1; rw [reducedThreeStageCost]
@[simp, grind =] lemma reducedThreeStageCost_apply (φ_in : ℝ → ℝ → ℝ) (x v s0 s1 s2 w0 w1 : ℝ) :
    reducedThreeStageCost φ_in x v s0 s1 s2 w0 w1 =
      φ_in (x - (s0 * w0 + s1 * w1 + s2 * v)) w0 + w1 ^ 2 / 2 + v ^ 2 / 2 + s0 + s1 + s2 := by
  rw [reducedThreeStageCost]
/-- Set of admissible costs in the repaired three-stage action reduction. -/
def reducedContActionSet (φ_in : ℝ → ℝ → ℝ) (T x v : ℝ) : Set ℝ :=
  { c | c = reducedFreeTransportCost φ_in T x v ∨ (0 < T ∧ ∃ s0 s1 s2 w0 w1 : ℝ, 0 ≤ s0 ∧
    0 ≤ s1 ∧ 0 ≤ s2 ∧ s0 + s1 + s2 ≤ T ∧ c = reducedThreeStageCost φ_in x v s0 s1 s2 w0 w1) }
lemma reducedContActionSet_def : reducedContActionSet = fun φ_in T x v ↦
    { c | c = reducedFreeTransportCost φ_in T x v ∨ (0 < T ∧ ∃ s0 s1 s2 w0 w1 : ℝ, 0 ≤ s0 ∧
      0 ≤ s1 ∧ 0 ≤ s2 ∧ s0 + s1 + s2 ≤ T ∧
        c = reducedThreeStageCost φ_in x v s0 s1 s2 w0 w1) } := by
  funext φ_in T x v; rw [reducedContActionSet]
@[simp, grind =] lemma mem_reducedContActionSet_iff (φ_in : ℝ → ℝ → ℝ) (T x v c : ℝ) :
    c ∈ reducedContActionSet φ_in T x v ↔ c = reducedFreeTransportCost φ_in T x v ∨ (0 < T ∧
      ∃ s0 s1 s2 w0 w1 : ℝ, 0 ≤ s0 ∧ 0 ≤ s1 ∧ 0 ≤ s2 ∧ s0 + s1 + s2 ≤ T ∧
        c = reducedThreeStageCost φ_in x v s0 s1 s2 w0 w1) := Iff.rfl
lemma reducedContActionSet_nonempty (φ_in : ℝ → ℝ → ℝ) (T x v : ℝ) :
    (reducedContActionSet φ_in T x v).Nonempty := ⟨reducedFreeTransportCost φ_in T x v, Or.inl rfl⟩
lemma reducedContActionSet_bddBelow {φ_in : ℝ → ℝ → ℝ} {M : ℝ}
    (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M) {T : ℝ} (_hT : 0 ≤ T) (x v : ℝ) :
    BddBelow (reducedContActionSet φ_in T x v) := by
  refine ⟨-M + v ^ 2 / 2, ?_⟩; rintro c (rfl | ⟨_, s0, s1, s2, w0, w1, _, _, _, _, rfl⟩)
  · have := (abs_le.mp (hφ (x - T * v) v)).1; rw [reducedFreeTransportCost_apply]
    split_ifs <;> linarith
  · have := (abs_le.mp (hφ (x - (s0 * w0 + s1 * w1 + s2 * v)) w0)).1
    rw [reducedThreeStageCost_apply]; linarith [sq_nonneg w0, sq_nonneg w1]

private lemma reducedThreeStageCost_le_of_path {φ_in : ℝ → ℝ → ℝ} {T x v : ℝ}
    {γ : KineticVelocityPath ℝ T} (hN : 0 < γ.numJumps) (hx : γ.endPos = x) (hv : γ.endVel = v) :
    ∃ s0 s1 s2 w0 w1 : ℝ, 0 ≤ s0 ∧ 0 ≤ s1 ∧ 0 ≤ s2 ∧ s0 + s1 + s2 ≤ T ∧
      reducedThreeStageCost φ_in x v s0 s1 s2 w0 w1 ≤
        φ_in γ.startPos γ.initVel + kineticAction γ := by
  classical
  obtain ⟨N, hN_eq⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let idx : Fin N → Fin (γ.numJumps + 1) := fun k ↦ ⟨(k : ℕ) + 1, by omega⟩
  have hsum_all (g : Fin (γ.numJumps + 1) → ℝ) :
      ∑ j, g j = g 0 + (∑ k : Fin N, g (idx k)) + g (Fin.last γ.numJumps) := by
    let e : Fin (N + 2) ≃ Fin (γ.numJumps + 1) := finCongr (by omega)
    rw [← e.sum_comp, Fin.sum_univ_succ, Fin.sum_univ_castSucc, show e 0 = 0 from rfl,
      show e (Fin.last N).succ = Fin.last γ.numJumps from Fin.ext (by simp [e])]
    exact (add_assoc _ _ _).symm
  let I := Finset.univ.filter fun k : Fin N ↦ γ.vel (idx k) ≠ 0
  let s1 := ∑ k ∈ I, γ.segDur (idx k); let d1 := ∑ k ∈ I, γ.vel (idx k) * γ.segDur (idx k)
  let s0 := if γ.vel 0 ≠ 0 then γ.segDur 0 else 0; let w1 := d1 / s1
  let s2 := if γ.vel (Fin.last γ.numJumps) ≠ 0 then γ.segDur (Fin.last γ.numJumps) else 0
  have hs1_nn : 0 ≤ s1 := Finset.sum_nonneg fun k _ ↦ γ.segDur_nonneg (idx k)
  have htr_eq : s0 + s1 + s2 =
      ∑ j : Fin (γ.numJumps + 1), (if γ.vel j ≠ 0 then (1 : ℝ) else 0) * γ.segDur j := by
    rw [hsum_all]
    simp only [s0, s1, s2, I, Finset.sum_filter, ite_mul, one_mul, zero_mul]
  refine ⟨s0, s1, s2, γ.initVel, w1,
    by dsimp [s0]; split_ifs <;> [exact le_rfl; exact γ.segDur_nonneg 0], hs1_nn,
    by dsimp [s2]; split_ifs <;> [exact le_rfl; exact γ.segDur_nonneg _],
    htr_eq.le.trans ((Finset.sum_le_sum fun j _ ↦ by
      split_ifs <;> linarith [γ.segDur_nonneg j]).trans_eq γ.sum_segDur), ?_⟩
  have hdisp_mid : s1 * w1 = d1 := by
    by_cases hs0 : s1 = 0
    · rw [hs0, zero_mul]; symm; exact Finset.sum_eq_zero fun k hk ↦ by
        rw [le_antisymm (hs0 ▸ Finset.single_le_sum (fun j _ ↦ γ.segDur_nonneg (idx j)) hk)
          (γ.segDur_nonneg _), mul_zero]
    · exact mul_div_cancel₀ d1 hs0
  have hy_eq : x - (s0 * γ.initVel + s1 * w1 + s2 * v) = γ.startPos := by
    have hI : ∑ k : Fin N, γ.vel (idx k) * γ.segDur (idx k) = d1 := by
      simp only [d1, I, Finset.sum_filter]
      exact (Finset.sum_congr rfl fun k _ ↦ by
        by_cases hk : γ.vel (idx k) = 0 <;> simp [hk]).symm
    have hmul (u d : ℝ) : (if u ≠ 0 then d else 0) * u = u * d := by
      by_cases h : u = 0 <;> simp [h, mul_comm]
    rw [← hx, kineticEndPos_real_apply, hsum_all, hI, KineticVelocityPath.initVel_apply, ← hv,
      KineticVelocityPath.endVel_apply, hdisp_mid]
    dsimp [s0, s2]; rw [hmul, hmul]; ring
  have hw1_sq : w1 ^ 2 ≤ ∑ k ∈ I, (γ.vel (idx k)) ^ 2 := by
    by_cases hs0 : s1 = 0
    · simp only [w1, hs0, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun k ↦ γ.vel (idx k) *
          Real.sqrt (γ.segDur (idx k))) (fun k ↦ Real.sqrt (γ.segDur (idx k)))
      simp only [mul_assoc, Real.mul_self_sqrt (γ.segDur_nonneg _), mul_pow,
        Real.sq_sqrt (γ.segDur_nonneg _)] at hcs
      have h3 : ∑ k ∈ I, (γ.vel (idx k)) ^ 2 * γ.segDur (idx k) ≤
          (∑ k ∈ I, (γ.vel (idx k)) ^ 2) * s1 := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ γ.segDur_nonneg (idx j)) hk) (sq_nonneg _)
      dsimp [w1]; rw [div_pow, div_le_iff₀ (sq_pos_of_pos (lt_of_le_of_ne hs1_nn (Ne.symm hs0)))]
      nlinarith
  have hsq_sum : w1 ^ 2 + v ^ 2 ≤ ∑ j : Fin γ.numJumps, (γ.vel j.succ) ^ 2 := by
    let e : Fin (N + 1) ≃ Fin γ.numJumps := finCongr hN_eq.symm
    have hsplit : ∑ j : Fin γ.numJumps, (γ.vel j.succ) ^ 2 =
        (∑ k : Fin N, (γ.vel (idx k)) ^ 2) + v ^ 2 := by
      rw [← e.sum_comp, Fin.sum_univ_castSucc, show γ.vel (e (Fin.last N)).succ = v by
        rw [← hv, KineticVelocityPath.endVel_apply]; congr 1; ext; simp [e]; omega]; rfl
    linarith [Finset.sum_le_univ_sum_of_nonneg (s := I) fun k ↦ sq_nonneg (γ.vel (idx k))]
  rw [reducedThreeStageCost_apply, hy_eq, kineticAction_real_apply]; linarith

private lemma kineticHopfLax_le_reducedThreeStageCost_of_pos {φ_in : ℝ → ℝ → ℝ} {M T : ℝ}
    (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M) {s0 s1 s2 : ℝ} (hs0 : 0 < s0)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hsum : s0 + s1 + s2 ≤ T) (x v w0 w1 : ℝ) :
    kineticHopfLax φ_in T x v ≤ reducedThreeStageCost φ_in x v s0 s1 s2 w0 w1 := by
  let y := x - (s0 * w0 + s1 * w1 + s2 * v)
  let t : Fin 4 → ℝ := ![0, s0, s0 + s1, T - s2]; let w : Fin 4 → ℝ := ![w0, w1, 0, v]
  have hmono : Monotone t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [t] <;> linarith
  have hlast : t (Fin.last 3) ≤ T := by change T - s2 ≤ T; linarith
  let γ := pathOfRaw y 3 t w rfl hmono hlast
  have hend : γ.endPos = x := (pathOfRaw_endPos y 3 t w rfl hmono hlast).trans
    (by rw [Fin.sum_univ_four]; simp [rawSegDur_apply, t, w, y]; ring)
  have hact : kineticAction γ ≤ w1 ^ 2 / 2 + v ^ 2 / 2 + s0 + s1 + s2 := by
    refine (kineticAction_pathOfRaw_le y 3 t w rfl hmono hlast).trans ?_
    have h1 (a b : ℝ) : (if ¬a = b then b ^ 2 else 0) ≤ b ^ 2 := by
      split_ifs <;> [positivity; exact le_rfl]
    have h2 (c u : ℝ) (hc : 0 ≤ c) : (c * if ¬u = 0 then (1 : ℝ) else 0) ≤ c := by
      split_ifs <;> linarith
    have hz : (if ¬w1 = 0 then (0 : ℝ) else 0) = 0 := by simp
    rw [rawAction_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    change 1 / 2 * ((if w0 ≠ w1 then w1 ^ 2 else 0) + (if w1 ≠ 0 then (0 : ℝ) ^ 2 else 0) +
        (if (0 : ℝ) ≠ v then v ^ 2 else 0)) + ((s0 - 0) * (if w0 ≠ 0 then (1 : ℝ) else 0) +
        (s0 + s1 - s0) * (if w1 ≠ 0 then 1 else 0) + (T - s2 - (s0 + s1)) *
        (if (0 : ℝ) ≠ 0 then 1 else 0)) + (T - (T - s2)) * (if v ≠ 0 then 1 else 0) ≤ _
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, add_zero, sub_zero,
      add_sub_cancel_left, sub_sub_cancel, zero_pow two_ne_zero, hz]
    linarith [h1 w0 w1, h1 0 v, h2 s0 w0 hs0.le, h2 s1 w1 hs1, h2 s2 v hs2]
  have hst := pathOfRaw_startPos y 3 t w rfl hmono hlast
  have hin := pathOfRaw_initVel_of_lt y 3 t w rfl hmono hlast (fun _ ↦ hs0)
  have hp := kineticHopfLax1D_le_of_path hφ hend (pathOfRaw_endVel y 3 t w rfl hmono hlast)
  change kineticHopfLax φ_in T x v ≤ φ_in γ.startPos γ.initVel + kineticAction γ at hp
  rw [show γ.startPos = y from hst, show γ.initVel = w0 from hin] at hp
  rw [reducedThreeStageCost_apply]; linarith

/-- Repaired three-stage action reduction: for continuous initial data $\varphi_{\mathrm{in}}$
satisfying $|\varphi_{\mathrm{in}}(x, v) - v^2 / 2| \le M$, the kinetic Hopf–Lax infimum equals
the infimum over free transport and reduced three-stage paths. -/
theorem sInf_reducedContActionSet_eq_kineticHopfLax {φ_in : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry φ_in)) {M : ℝ}
    (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M) {T : ℝ} (hT : 0 ≤ T) (x v : ℝ) :
    sInf (reducedContActionSet φ_in T x v) = kineticHopfLax φ_in T x v := by
  refine le_antisymm ?_ ?_
  · rw [kineticHopfLax_apply, ite_eq_left_iff.mpr fun h ↦ absurd hT h]
    refine le_csInf (kineticHopfLax1D_nonempty hT φ_in x v) fun _ ⟨γ, hx, hv, hc⟩ ↦ hc ▸ ?_
    rcases Nat.eq_zero_or_pos γ.numJumps with hN | hN
    · obtain ⟨hiv, hend, hact⟩ := path_zero_jumps_props γ hN; rw [hv, hx] at hend
      exact (csInf_le (reducedContActionSet_bddBelow hφ hT x v) (Or.inl rfl)).trans_eq (by
        rw [show γ.startPos = x - T * v by linarith, hiv, hact, hv, reducedFreeTransportCost_apply])
    · have hTpos : 0 < T := by
        by_contra hle; have h0 : T = 0 := le_antisymm (not_lt.mp hle) hT; subst h0
        exact hN.ne' (γ.numJumps_eq_zero_of_nonpos le_rfl)
      obtain ⟨s0, s1, s2, w0, w1, hs0, hs1, hs2, hsum, hle⟩ :=
        reducedThreeStageCost_le_of_path (φ_in := φ_in) hN hx hv
      exact (csInf_le (reducedContActionSet_bddBelow hφ hT x v)
        (Or.inr ⟨hTpos, s0, s1, s2, w0, w1, hs0, hs1, hs2, hsum, rfl⟩)).trans hle
  · refine le_csInf (reducedContActionSet_nonempty φ_in T x v) ?_
    rintro c (rfl | ⟨hTpos, s0, s1, s2, w0, w1, hs0, hs1, hs2, hsum, rfl⟩)
    · refine (kineticHopfLax1D_le_of_path hφ
        (by rw [KineticVelocityPath.const_endPos, smul_eq_mul]; ring)
        (KineticVelocityPath.const_endVel hT (x - T * v) v)).trans_eq ?_
      rw [KineticVelocityPath.const_startPos, KineticVelocityPath.const_initVel,
        kineticAction_const, Real.norm_eq_abs]
      simp [reducedFreeTransportCost_apply, mul_comm]
    · by_cases hs0_pos : 0 < s0
      · exact kineticHopfLax_le_reducedThreeStageCost_of_pos hφ hs0_pos hs1 hs2 hsum x v w0 w1
      · obtain rfl : s0 = 0 := le_antisymm (not_lt.mp hs0_pos) hs0
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let y := x - (0 * w0 + s1 * w1 + s2 * v)
        obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp ((hcont.comp
          (continuous_id.prodMk (continuous_const (y := w0)))).continuousAt (x := y))
          (ε / 2) (half_pos hε)
        let K := |(s1 * w1 + s2 * v) / T - w0| + 1; have hK : 0 < K := by positivity
        let δ := min (T / 2) (min (ε / 2) (η / (2 * K)))
        have hδ : 0 < δ :=
          lt_min (half_pos hTpos) (lt_min (half_pos hε) (div_pos hη (by positivity)))
        let r := (T - δ) / T; have hδT : δ ≤ T / 2 := min_le_left _ _
        have hr0 : 0 ≤ r := div_nonneg (by linarith) hTpos.le
        have hr1 : r ≤ 1 := (div_le_one hTpos).mpr (by linarith)
        have hsum' : δ + r * s1 + r * s2 ≤ T := by
          have hrT : r * T = T - δ := by dsimp [r]; field_simp [hTpos.ne']
          linarith [mul_le_mul_of_nonneg_left (show s1 + s2 ≤ T by linarith) hr0]
        have hle' := kineticHopfLax_le_reducedThreeStageCost_of_pos hφ hδ
          (mul_nonneg hr0 hs1) (mul_nonneg hr0 hs2) hsum' x v w0 w1
        have hdist : dist (x - (δ * w0 + (r * s1) * w1 + (r * s2) * v)) y < η := by
          rw [Real.dist_eq, show x - (δ * w0 + (r * s1) * w1 + (r * s2) * v) - y =
              δ * ((s1 * w1 + s2 * v) / T - w0) from by
            simp only [y, r, zero_mul, zero_add]; field_simp [hTpos.ne']; ring, abs_mul,
            abs_of_pos hδ]
          have h2 : δ * K ≤ η / 2 := (mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans (min_le_right _ _)) hK.le).trans_eq (by field_simp [hK.ne'])
          linarith [mul_le_mul_of_nonneg_left
            (show |(s1 * w1 + s2 * v) / T - w0| ≤ K by simp [K]) hδ.le, half_lt_self hη]
        have hd := hη_ball hdist
        simp only [Function.comp_apply, id_eq, Function.uncurry_apply_pair, Real.dist_eq] at hd
        rw [reducedThreeStageCost_apply] at hle' ⊢
        linarith [(abs_lt.mp hd).2, mul_le_of_le_one_left hs1 hr1,
          mul_le_of_le_one_left hs2 hr1,
          show δ ≤ ε / 2 from (min_le_right _ _).trans (min_le_left _ _)]

/-- Coercivity bound on the reduced three-stage velocities $(w^0, w^1)$. -/
theorem abs_vel_le_of_reducedThreeStageCost_le {φ_in : ℝ → ℝ → ℝ} {M x v s0 s1 s2 w0 w1 : ℝ}
    (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M) (_hs0 : 0 ≤ s0) (_hs1 : 0 ≤ s1) (_hs2 : 0 ≤ s2)
    (hbound : reducedThreeStageCost φ_in x v s0 s1 s2 w0 w1 ≤ M + v ^ 2 / 2 + 1) :
    |w0| ≤ Real.sqrt (4 * M + v ^ 2 + 2) ∧ |w1| ≤ Real.sqrt (4 * M + v ^ 2 + 2) := by
  have := (abs_le.mp (hφ (x - (s0 * w0 + s1 * w1 + s2 * v)) w0)).1
  rw [reducedThreeStageCost_apply] at hbound
  exact ⟨(Real.sqrt_sq_eq_abs w0).symm ▸
      Real.sqrt_le_sqrt (by linarith [sq_nonneg w1, sq_nonneg v]),
    (Real.sqrt_sq_eq_abs w1).symm ▸
      Real.sqrt_le_sqrt (by linarith [sq_nonneg w0, sq_nonneg v])⟩

/-- Attainment and velocity coercivity for the repaired three-stage action reduction. -/
theorem exists_bounded_min_reducedContAction {φ_in : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry φ_in)) {M : ℝ}
    (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M) {T : ℝ} (hT : 0 ≤ T) (x v : ℝ) :
    (kineticHopfLax φ_in T x v = reducedFreeTransportCost φ_in T x v ∧
        |v| ≤ Real.sqrt (4 * M + v ^ 2 + 2)) ∨
      (0 < T ∧ ∃ s0 s1 s2 w0 w1 : ℝ, 0 ≤ s0 ∧ 0 ≤ s1 ∧ 0 ≤ s2 ∧ s0 + s1 + s2 ≤ T ∧
        |w0| ≤ Real.sqrt (4 * M + v ^ 2 + 2) ∧ |w1| ≤ Real.sqrt (4 * M + v ^ 2 + 2) ∧
        kineticHopfLax φ_in T x v = reducedThreeStageCost φ_in x v s0 s1 s2 w0 w1) := by
  have hM : 0 ≤ M := by linarith [(abs_le.mp (hφ 0 0)).1, (abs_le.mp (hφ 0 0)).2]
  have hv_bnd : |v| ≤ Real.sqrt (4 * M + v ^ 2 + 2) :=
    (Real.sqrt_sq_eq_abs v).symm ▸ Real.sqrt_le_sqrt (by linarith)
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · exact Or.inl ⟨by rw [kineticHopfLax_zero]; simp [reducedFreeTransportCost_apply], hv_bnd⟩
  · let R := Real.sqrt (4 * M + v ^ 2 + 2)
    let K : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ
        Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ∩ { p | p.1 + p.2.1 + p.2.2.1 ≤ T }
    have hK_cpt : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)))).inter_right (isClosed_le (by fun_prop) continuous_const)
    have h0_mem : (0, 0, 0, 0, 0) ∈ K := by dsimp [K, R]; simp [hTpos.le, Real.sqrt_nonneg]
    let obj : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ Function.uncurry φ_in (x - (p.1 * p.2.2.2.1 +
      p.2.1 * p.2.2.2.2 + p.2.2.1 * v), p.2.2.2.1) +
      (p.2.2.2.2 ^ 2 / 2 + v ^ 2 / 2 + p.1 + p.2.1 + p.2.2.1)
    have hobj_eq (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
        obj p = reducedThreeStageCost φ_in x v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
      simp only [obj, reducedThreeStageCost_apply, Function.uncurry_apply_pair]; ring
    obtain ⟨p_min, hp_mem, hp_min⟩ := hK_cpt.exists_isMinOn ⟨_, h0_mem⟩
      (((hcont.comp (by fun_prop)).add (by fun_prop)) : Continuous obj).continuousOn
    have hp_le_M : obj p_min ≤ M + v ^ 2 / 2 := by
      have h0 := (abs_le.mp (hφ x 0)).2; have hle0 := hp_min h0_mem
      dsimp only [obj] at hle0 ⊢; simp only [Function.uncurry_apply_pair] at hle0 ⊢
      norm_num at hle0; linarith
    have hp_glob (s0 s1 s2 w0 w1 : ℝ) (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
        (hsum : s0 + s1 + s2 ≤ T) : obj p_min ≤ reducedThreeStageCost φ_in x v s0 s1 s2 w0 w1 := by
      by_cases hb : reducedThreeStageCost φ_in x v s0 s1 s2 w0 w1 ≤ M + v ^ 2 / 2 + 1
      · obtain ⟨hw0, hw1⟩ := abs_vel_le_of_reducedThreeStageCost_le hφ hs0 hs1 hs2 hb
        exact (hp_min (show (s0, s1, s2, w0, w1) ∈ K from ⟨⟨⟨hs0, by linarith⟩, ⟨hs1, by linarith⟩,
          ⟨hs2, by linarith⟩, abs_le.mp hw0, abs_le.mp hw1⟩, hsum⟩)).trans_eq (hobj_eq _)
      · linarith
    have hsInf_eq :
        kineticHopfLax φ_in T x v = min (reducedFreeTransportCost φ_in T x v) (obj p_min) := by
      rw [← sInf_reducedContActionSet_eq_kineticHopfLax hcont hφ hT x v]
      let bdd := reducedContActionSet_bddBelow hφ hT x v
      refine le_antisymm (le_min (csInf_le bdd (Or.inl rfl)) (csInf_le bdd (Or.inr ⟨hTpos,
        p_min.1, p_min.2.1, p_min.2.2.1, p_min.2.2.2.1, p_min.2.2.2.2, hp_mem.1.1.1,
        hp_mem.1.2.1.1, hp_mem.1.2.2.1.1, hp_mem.2, hobj_eq p_min⟩))) (le_csInf
        (reducedContActionSet_nonempty φ_in T x v) fun c hc ↦ hc.elim (fun h ↦ h ▸ min_le_left _ _)
          fun ⟨_, s0, s1, s2, w0, w1, hs0, hs1, hs2, hsum, h⟩ ↦
            h ▸ (min_le_right _ _).trans (hp_glob s0 s1 s2 w0 w1 hs0 hs1 hs2 hsum))
    rcases le_total (reducedFreeTransportCost φ_in T x v) (obj p_min) with hfree | hjmp
    · exact Or.inl ⟨by rw [hsInf_eq, min_eq_left hfree], hv_bnd⟩
    · exact Or.inr ⟨hTpos, p_min.1, p_min.2.1, p_min.2.2.1, p_min.2.2.2.1, p_min.2.2.2.2,
        hp_mem.1.1.1, hp_mem.1.2.1.1, hp_mem.1.2.2.1.1, hp_mem.2, abs_le.mpr hp_mem.1.2.2.2.1,
        abs_le.mpr hp_mem.1.2.2.2.2, by rw [hsInf_eq, min_eq_right hjmp, hobj_eq]⟩

/-- Attainment of the minimum in `reducedContActionSet` for continuous bounded initial data. -/
theorem exists_min_reducedContActionSet {φ_in : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry φ_in)) {M : ℝ}
    (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M) {T : ℝ} (hT : 0 ≤ T) (x v : ℝ) :
    ∃ c ∈ reducedContActionSet φ_in T x v, c = kineticHopfLax φ_in T x v := by
  rcases exists_bounded_min_reducedContAction hcont hφ hT x v with ⟨heq, _⟩ |
      ⟨hTpos, s0, s1, s2, w0, w1, hs0, hs1, hs2, hsum, _, _, heq⟩
  · exact ⟨reducedFreeTransportCost φ_in T x v, Or.inl rfl, heq.symm⟩
  · exact ⟨reducedThreeStageCost φ_in x v s0 s1 s2 w0 w1,
      Or.inr ⟨hTpos, s0, s1, s2, w0, w1, hs0, hs1, hs2, hsum, rfl⟩, heq.symm⟩

private lemma abs_min_sub_min_le_max (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  let E := max |a₁ - a₂| |b₁ - b₂|
  have ha : |a₁ - a₂| ≤ E := le_max_left _ _
  have hb : |b₁ - b₂| ≤ E := le_max_right _ _
  have h1 : min a₁ b₁ ≤ min a₂ b₂ + E := by
    rw [← min_add_add_right]
    exact le_min (by linarith [min_le_left a₁ b₁, (abs_le.mp ha).2])
      (by linarith [min_le_right a₁ b₁, (abs_le.mp hb).2])
  have h2 : min a₂ b₂ ≤ min a₁ b₁ + E := by
    rw [← min_add_add_right]
    exact le_min (by linarith [min_le_left a₂ b₂, (abs_le.mp ha).1])
      (by linarith [min_le_right a₂ b₂, (abs_le.mp hb).1])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tent_bump_isKineticInitData (c : ℝ) :
    IsKineticInitData (fun y w ↦ w ^ 2 / 2 + 2 * min 1 |y - c|) 2 2 ∧
      Continuous (Function.uncurry fun y w : ℝ ↦ w ^ 2 / 2 + 2 * min 1 |y - c|) := by
  refine ⟨(isKineticInitData_iff _ 2 2).mpr ⟨by norm_num, fun y w ↦ ?_, fun w ↦ ?_⟩, ?_⟩
  · rw [show w ^ 2 / 2 + 2 * min 1 |y - c| - w ^ 2 / 2 = 2 * min 1 |y - c| from by ring,
      abs_of_nonneg (mul_nonneg zero_le_two (le_min zero_le_one (abs_nonneg _)))]
    linarith [min_le_left (1 : ℝ) |y - c|]
  · rw [lipschitzWith_iff_dist_le_mul]; intro x₁ x₂; simp only [Real.dist_eq, add_sub_cancel_left]
    have h1 := (abs_min_sub_min_le_max 1 |x₁ - c| 1 |x₂ - c|).trans (by
      simpa [sub_self, abs_zero, sub_sub_sub_cancel_right] using
        abs_abs_sub_abs_le_abs_sub (x₁ - c) (x₂ - c))
    rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two]; push_cast; linarith
  · rw [show (Function.uncurry fun y w : ℝ ↦ w ^ 2 / 2 + 2 * min 1 |y - c|) =
        fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2 + 2 * min 1 |p.1 - c| from rfl]; fun_prop

/-- Counterexample refuting the literal printed displacement constraint $s^0 w^0 + s^1 w^1 +
s^2 w^2 = x$ (and free transport $w^0 = x/T$) in `prop:ReducedActionCont`. -/
theorem erratum_reducedActionCont_literal :
    let φ_in : ℝ → ℝ → ℝ := fun y w ↦ w ^ 2 / 2 + 2 * min 1 |y - 1|
    (0 < (2 : ℝ) ∧ (∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ 2) ∧
        (∀ v : ℝ, LipschitzWith (2 : NNReal) (fun x ↦ φ_in x v - v ^ 2 / 2))) ∧
      Continuous (Function.uncurry φ_in) ∧
      kineticHopfLax φ_in 1 1 0 = 0 ∧
      2 ≤ φ_in 0 (1 / 1) + (if (1 / 1 : ℝ) ≠ 0 then 1 else 0) ∧
      (∀ s0 s1 s2 w0 w1 : ℝ, 0 ≤ s0 → 0 ≤ s1 → 0 ≤ s2 → s0 + s1 + s2 ≤ 1 →
        s0 * w0 + s1 * w1 + s2 * 0 = 1 → 2 ≤ reducedThreeStageCost φ_in 1 0 s0 s1 s2 w0 w1) := by
  intro φ_in; obtain ⟨hkin, hcont⟩ := tent_bump_isKineticInitData 1
  have hφ := (isKineticInitData_iff φ_in 2 2).mp hkin |>.2.1
  have h_le : kineticHopfLax φ_in 1 1 0 ≤ 0 := by
    refine (kineticHopfLax1D_le_of_path hφ
      ((by rw [KineticVelocityPath.const_endPos, smul_eq_mul]; ring) :
        (KineticVelocityPath.const zero_le_one (1 : ℝ) 0).endPos = 1)
      (KineticVelocityPath.const_endVel zero_le_one (1 : ℝ) 0)).trans_eq ?_
    rw [KineticVelocityPath.const_startPos, KineticVelocityPath.const_initVel,
      kineticAction_const]
    norm_num [φ_in]
  have h_ge : 0 ≤ kineticHopfLax φ_in 1 1 0 := by
    rw [kineticHopfLax_apply, ite_eq_left_iff.mpr fun h ↦ absurd zero_le_one h]
    refine le_csInf (kineticHopfLax1D_nonempty zero_le_one φ_in 1 0) fun _ ⟨γ, _, _, hc⟩ ↦ ?_
    have hnn : 0 ≤ φ_in γ.startPos γ.initVel := by positivity
    linarith [hc, kineticAction_nonneg γ]
  refine ⟨(isKineticInitData_iff φ_in 2 2).mp hkin, hcont, le_antisymm h_le h_ge,
    by norm_num [φ_in], fun s0 s1 s2 w0 w1 _ _ _ _ hdisp ↦ ?_⟩
  rw [reducedThreeStageCost_apply, show 1 - (s0 * w0 + s1 * w1 + s2 * 0) = 0 by linarith]
  norm_num [φ_in]; linarith [sq_nonneg w0, sq_nonneg w1]

/-- Counterexample refuting Remark 2(1) (`|w⁰|, |w¹| ≤ |v|` and `w⁰, w¹ ≤ v`). -/
theorem erratum_remark_actionReduc_velBound :
    let φ_in : ℝ → ℝ → ℝ := fun y w ↦ w ^ 2 / 2 + 2 * min 1 |y|
    (0 < (2 : ℝ) ∧ (∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ 2) ∧
        (∀ v : ℝ, LipschitzWith (2 : NNReal) (fun x ↦ φ_in x v - v ^ 2 / 2))) ∧
      Continuous (Function.uncurry φ_in) ∧
      kineticHopfLax φ_in 1 1 0 ≤ 3 / 2 ∧
      (∀ s0 s1 s2 w0 w1 : ℝ, 0 ≤ s0 → 0 ≤ s1 → 0 ≤ s2 → s0 + s1 + s2 ≤ 1 →
        w0 ≤ 0 → w1 ≤ 0 → 2 ≤ reducedThreeStageCost φ_in 1 0 s0 s1 s2 w0 w1) ∧
      (∀ γ : KineticVelocityPath ℝ 1, γ.endPos = 1 → γ.endVel = 0 → (∀ k, |γ.vel k| ≤ |0|) →
        2 ≤ φ_in γ.startPos γ.initVel + kineticAction γ) := by
  intro φ_in
  have hφ_eq : φ_in = fun y w ↦ w ^ 2 / 2 + 2 * min 1 |y - 0| := by ext y w; simp [φ_in]
  obtain ⟨hkin, hcont⟩ := hφ_eq ▸ tent_bump_isKineticInitData 0
  have hφ := (isKineticInitData_iff φ_in 2 2).mp hkin |>.2.1
  have hle_32 : kineticHopfLax φ_in 1 1 0 ≤ 3 / 2 := by
    rw [← sInf_reducedContActionSet_eq_kineticHopfLax hcont hφ zero_le_one]
    exact (show reducedThreeStageCost φ_in 1 0 1 0 0 1 0 = 3 / 2 by
      norm_num [reducedThreeStageCost_apply, φ_in]) ▸ csInf_le (reducedContActionSet_bddBelow hφ
        zero_le_one 1 0) (Or.inr ⟨one_pos, 1, 0, 0, 1, 0, zero_le_one, le_rfl, le_rfl, by norm_num,
          rfl⟩)
  refine ⟨(isKineticInitData_iff φ_in 2 2).mp hkin, hcont, hle_32,
    fun s0 s1 s2 w0 w1 hs0 hs1 _ _ hw0 hw1 ↦ ?_, fun γ hend _ hvel ↦ ?_⟩
  · have hy : 1 ≤ 1 - (s0 * w0 + s1 * w1 + s2 * 0) := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0 hw0, mul_nonpos_of_nonneg_of_nonpos hs1 hw1]
    rw [reducedThreeStageCost_apply]; dsimp only [φ_in]
    rw [min_eq_left (hy.trans (le_abs_self _))]; linarith [sq_nonneg w0, sq_nonneg w1]
  · have hvel0 : ∀ k, γ.vel k = 0 := fun k ↦ abs_nonpos_iff.mp (by simpa using hvel k)
    have hstart1 : γ.startPos = 1 := by simpa [kineticEndPos_real_apply, hvel0] using hend
    have hcost : φ_in γ.startPos γ.initVel = 2 := by
      rw [hstart1, KineticVelocityPath.initVel_apply, hvel0]; norm_num [φ_in]
    linarith [kineticAction_nonneg γ]

end
end
end Papers.arxiv_2509_10323
